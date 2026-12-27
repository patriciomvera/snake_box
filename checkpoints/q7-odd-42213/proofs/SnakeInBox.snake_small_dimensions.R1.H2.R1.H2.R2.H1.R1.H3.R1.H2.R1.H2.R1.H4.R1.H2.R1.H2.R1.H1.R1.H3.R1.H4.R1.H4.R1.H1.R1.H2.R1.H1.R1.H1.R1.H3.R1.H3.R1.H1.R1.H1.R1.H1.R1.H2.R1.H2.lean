import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650862661696) (lf 57349) (lf 57349)) (lf 4228259887) (lf 999917878962176198) (lf 16443416757)) (node (lf 13758505101) (lf 32988906012708) (lf 123710025162959) (lf 1157564759124345024)) (node (lf 152833727021062) (lf 35738289143840) (lf 61029808136231) (lf 3162419)) (node (lf 125906229502117) (lf 5436465223) (lf 69826438291503) (lf 3211631))) (node (node (node (lf 9463472261) (lf 123159664394326) (lf 9463472261) (lf 9463472261)) (lf 62125695688745) (lf 8255168603) (lf 16980598971)) (node (lf 1187857) (lf 16510288038) (lf 53332690051105) (lf 3293449)) (node (lf 1269907) (lf 1459212463857246212) (lf 62129454243941) (lf 3350935)) (node (lf 127004935774343) (lf 16040845519) (lf 1144046262788145326) (lf 117657408552976))) (node (node (node (lf 319495) (lf 138553901154406) (lf 319495) (lf 319495)) (lf 106114751783057) (lf 12839492374438441861196) (lf 1153060609606975708)) (node (lf 221203) (lf 8254890043) (lf 1153045214430691536) (lf 3326231)) (node (lf 14966546575) (lf 127008023044231) (lf 131957033566376) (lf 3293515)) (node (lf 128105521160359) (lf 132505178595473) (lf 141303419314353) (lf 131951596797976))) (node (node (lf 9740061023700435124228) (lf 8855301943827363070096) (lf 16980353237) (lf 1153061709118619886)) (node (lf 117108257235091) (lf 11658900736126696767532) (lf 486445941139456036) (lf 3211559)) (node (lf 29139809902597) (lf 6241755205) (lf 132507057823917) (lf 3244383)) (node (lf 4094042157) (lf 1744981) (lf 2056439) (lf 116560312827956)))) (node (node (node (node (lf 1106053) (lf 1867876) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 1108007568553951430) (lf 16577781975)) (node (lf 918828891648401540) (lf 101716973625493) (lf 15101321423) (lf 3162371)) (node (lf 1677893641) (lf 12953518256) (lf 495453140528185382) (lf 3326259)) (node (lf 1026915284316102788) (lf 7449731143) (lf 13503584176538181550126) (lf 3342703))) (node (node (node (lf 10000375941) (lf 138552827412566) (lf 10000375941) (lf 10000375941)) (lf 26941055115281) (lf 16846119067) (lf 2072701)) (node (lf 2951695233922430500872) (lf 12416622745) (lf 436900847076114464) (lf 3326221)) (node (lf 14698111123) (lf 125907840311429) (lf 62129454243881) (lf 3260741)) (node (lf 15503515783) (lf 62128917192783) (lf 62129856716849) (lf 131951059927056))) (node (node (node (lf 13355786375) (lf 139654889193596) (lf 13355786375) (lf 13355786375)) (lf 97318390276241) (lf 15101305051) (lf 2089087)) (node (lf 1220629) (lf 4501284810151336230938) (lf 15504023779) (lf 3277083)) (node (lf 1818766) (lf 647245) (lf 62129722662957) (lf 3244369)) (node (lf 8560118005452542083208) (lf 132506252353681) (lf 9445818464107209818288) (lf 105564391079976))) (node (node (lf 84122371432581) (lf 1378133375302656018) (lf 69825498701915) (lf 1148555360443678942)) (node (lf 10268876933) (lf 1432179870104240174) (lf 130307497435301) (lf 3326247)) (node (lf 55528894341157) (lf 14027432133) (lf 139104127590605) (lf 3342687)) (node (lf 4094009357) (lf 5704810516) (lf 2056419) (lf 126455917625396)))) (node (node (node (node (lf 1409359877) (lf 2080894) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 123709622493337) (lf 8523849851)) (node (lf 113809185431687) (lf 9002839869819446395028) (lf 17114587355) (lf 3252619)) (node (lf 119309428007061) (lf 140750441873584) (lf 131407143297191) (lf 3309885)) (node (lf 56627600613383) (lf 4058707078566841466894) (lf 140203907735759) (lf 3277179))) (node (node (node (lf 13221666949) (lf 131956428636256) (lf 13221666949) (lf 13221666949)) (lf 35737416572945) (lf 68725987057755) (lf 68726792364093)) (node (lf 936828446616682632) (lf 106115288703145) (lf 141302345490649) (lf 3227925)) (node (lf 14832328853) (lf 1630279) (lf 7047258153) (lf 3211591)) (node (lf 26940786663433) (lf 53331750395921) (lf 508967238012370992) (lf 98966247473176))) (node (node (lf 891803995215036551) (lf 132503030833297) (lf 123709890928845) (lf 69826438225983)) (node (lf 29138736029701) (lf 35738222026805) (lf 57731139264581) (lf 3326241)) (node (lf 53330676293649) (lf 1695949) (lf 68726792429645) (lf 3178845)) (node (lf 483373) (lf 1080987069898653840) (lf 1007667) (lf 123156577386536))) (node (node (lf 756683911430455428) (lf 1532083) (lf 69825364451415) (lf 141304358904033)) (node (lf 117110136316053) (lf 1432213954964701230) (lf 9003056068993060733092) (lf 3260715)) (node (lf 10773348927599370608644) (lf 14832738501) (lf 1135039063399170220) (lf 3342691)) (node (lf 11879686285) (lf 9003002018649834406036) (lf 1859763) (lf 1572928)))) (node (node (node (node (lf 2483200005) (lf 126458065109076) (lf 2483200005) (lf 2483200005)) (lf 1071953480082833550) (lf 123159866671256) (lf 8523833403)) (node (lf 11745222791) (lf 12349489318) (lf 17114587343) (lf 3326211)) (node (lf 118759605084296) (lf 46734412128261) (lf 9076843046387410583718) (lf 3244351)) (node (lf 11745435815) (lf 14027448463) (lf 140203773452463) (lf 98965710602256))) (node (node (node (lf 73735) (lf 131956697071716) (lf 73735) (lf 73735)) (lf 91882494649641645491191824) (lf 68725987057741) (lf 68726725247036)) (node (lf 936845489248239752) (lf 864792845361676440) (lf 1013431976714764496) (lf 3211543)) (node (lf 120956615032972) (lf 1468229558850871302) (lf 132506789404841) (lf 3162443)) (node (lf 468396903785332744) (lf 12396644407632502292496) (lf 141303419363561) (lf 117657945423896))) (node (node (lf 13745036271621) (lf 132504104607889) (lf 15101305037) (lf 69826371108926)) (node (lf 10182836929063844724740) (lf 68723839311925) (lf 59930430971973) (lf 3260709)) (node (lf 1297089473536073744) (lf 1679437) (lf 13429788193594314162220) (lf 3293533)) (node (lf 1532077) (lf 14698602707) (lf 2056437) (lf 138549740404776))) (node (node (lf 1155085) (lf 33538661834789) (lf 12913288357382577635406) (lf 141304224686273)) (node (lf 117110136283269) (lf 35738356162593) (lf 61029942616135) (lf 3211569)) (node (lf 99517145063557) (lf 14832738445) (lf 62129856897071) (lf 3260781)) (node (lf 15906218125) (lf 1761367) (lf 16980549845) (lf 125357211287616))))) (node (node (node (node (node (lf 155653) (lf 1736788) (lf 155653) (lf 155653)) (lf 7449485359) (lf 1108007568621101266) (lf 17114783975)) (node (lf 11610988677) (lf 32988906012692) (lf 140202833862871) (lf 1157564759124213952)) (node (lf 152837887770630) (lf 35738289045536) (lf 495453140528414790) (lf 3195187)) (node (lf 125905692565637) (lf 6376005711) (lf 69826438094895) (lf 3244399))) (node (node (node (lf 10000343173) (lf 125358687682646) (lf 10000343173) (lf 10000343173)) (lf 35737416622097) (lf 549490837760466970) (lf 17114816731)) (node (lf 44532435656713) (lf 16510238886) (lf 53332689952801) (lf 3326217)) (node (lf 1532059) (lf 1459221259950268420) (lf 7047274597) (lf 3178821)) (node (lf 11745419399) (lf 14966972559) (lf 1974385) (lf 123154966773776))) (node (node (node (lf 581639) (lf 139653412798566) (lf 581639) (lf 581639)) (lf 132504104607919) (lf 12839492372788973043788) (lf 1153060609606910172)) (node (lf 417811) (lf 4228341811) (lf 1859683) (lf 3162395)) (node (lf 1261710) (lf 126458200178887) (lf 1941613) (lf 3342667)) (node (lf 101716705222821) (lf 132506252353741) (lf 9445818464107210014928) (lf 138548666662936))) (node (node (lf 84122371432583) (lf 1466419) (lf 16980353229) (lf 1153061709118619870)) (node (lf 12147925139) (lf 11658900734477227950124) (lf 468429893160960036) (lf 3227943)) (node (lf 55528894308389) (lf 7315497029) (lf 139104396091597) (lf 3277151)) (node (lf 7315267629) (lf 51132995510293) (lf 2023651) (lf 117659824472116)))) (node (node (node (node (lf 1204359) (lf 1884262) (lf 1204359) (lf 1204359)) (lf 4058562945784431820814) (lf 123709622509781) (lf 2023655)) (node (lf 1216014783430647814) (lf 828761849185206420) (lf 17114603743) (lf 3187075)) (node (lf 2214797321) (lf 140750441873584) (lf 131407277777095) (lf 3178813)) (node (lf 1368103) (lf 5302181903) (lf 140203907735783) (lf 3252619))) (node (node (node (lf 11074117765) (lf 139652339056726) (lf 11074117765) (lf 11074117765)) (lf 62125695672361) (lf 9224371956933029675162) (lf 68727732019293)) (node (lf 2951695242168969052172) (lf 12953526441) (lf 53332622934048) (lf 3162383)) (node (lf 12550627475) (lf 125908377182341) (lf 7047274537) (lf 3293509)) (node (lf 1035923583082487942) (lf 53331750412305) (lf 508967238281003088) (lf 138548129792016))) (node (node (lf 11208351879) (lf 132503030833321) (lf 139103053766869) (lf 69827243663455)) (node (lf 29138736029715) (lf 12550824091) (lf 15436906723) (lf 3211553)) (node (lf 35736342700049) (lf 745549) (lf 68727060930637) (lf 3260753)) (node (lf 8560118009301034123400) (lf 1080987069898670284) (lf 9445818464106941382832) (lf 1376296))) (node (node (lf 92918464454789) (lf 1482931) (lf 53332690001999) (lf 141304359002353)) (node (lf 12147957909) (lf 1432213955031851066) (lf 9003074085041039229124) (lf 3162411)) (node (lf 55528894275589) (lf 14832771277) (lf 139104127590573) (lf 3162467)) (node (lf 7315365933) (lf 50583239688212) (lf 2056403) (lf 131953475846196)))) (node (node (node (node (lf 2483101701) (lf 117661971955796) (lf 2483101701) (lf 2483101701)) (lf 11745419407) (lf 123159866687700) (lf 8389615707)) (node (lf 11745239183) (lf 1098977826827436180) (lf 140202699579599) (lf 3260675)) (node (lf 101165338624136) (lf 140750441873584) (lf 9076870068535266394310) (lf 3326269)) (node (lf 1324083581899038726) (lf 14027448519) (lf 140203907735727) (lf 3309947))) (node (node (node (lf 13221798021) (lf 138553498501216) (lf 13221798021) (lf 13221798021)) (lf 62126769446953) (lf 68725718605909) (lf 68727664902236)) (node (lf 7674638247921714299016) (lf 106115288703129) (lf 141302345490641) (lf 3277077)) (node (lf 14832328845) (lf 56630687948871) (lf 7584161833) (lf 3227975)) (node (lf 26940786647049) (lf 62127843418129) (lf 508966138500743216) (lf 105563317338136))) (node (node (lf 1122313) (lf 106114751733905) (lf 139103322218709) (lf 69827176546398)) (node (lf 46730922074117) (lf 68723839311931) (lf 59930162520133) (lf 3178789)) (node (lf 1297071879269580816) (lf 1794253) (lf 68726792429613) (lf 3195229)) (node (lf 483375) (lf 14430150867) (lf 811059) (lf 125355600674856))) (node (node (lf 756688309476966532) (lf 1466515) (lf 69825364418639) (lf 141304358904001)) (node (lf 12147925125) (lf 1581121) (lf 9003074083391570215076) (lf 3309867)) (node (lf 99517413531813) (lf 15906480325) (lf 1957999) (lf 3178861)) (node (lf 15906250925) (lf 9002984002601856041108) (lf 1728691) (lf 116561118134336)))) (node (node (node (node (lf 4630683653) (lf 131955623329876) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 1794139) (lf 13946306041455445753914)) (node (lf 13892706439) (lf 135252279705766) (lf 9371954918371161194702) (lf 3350935)) (node (lf 972878684850651272) (lf 55530505150469) (lf 9076870068535266164902) (lf 3277119)) (node (lf 127005338443943) (lf 14966972615) (lf 131407143362735) (lf 105562780467216))) (node (node (node (lf 2617319431) (lf 138553766936676) (lf 2617319431) (lf 2617319431)) (lf 106114751783081) (lf 68725718556749) (lf 141304224768221)) (node (lf 1204243) (lf 1531963) (lf 1153045214564942040) (lf 3227927)) (node (lf 14765211796) (lf 127008023109831) (lf 132506789388457) (lf 3195211)) (node (lf 468400752277372936) (lf 12396716465226540220432) (lf 132507192074417) (lf 123155503644696))) (node (node (lf 22541666164741) (lf 8855301943827497320616) (lf 16980386013) (lf 572024230268092478)) (node (lf 10182981059645083369476) (lf 68723839311917) (lf 57731139018789) (lf 3309861)) (node (lf 1351717) (lf 5436448837) (lf 13429788191944442740780) (lf 3342685)) (node (lf 12483674284) (lf 14430134419) (lf 2007267) (lf 139649252048936))) (node (node (lf 1207006484530044932) (lf 33538661834773) (lf 123710025195735) (lf 141304224555201)) (node (lf 7822230218758660702340) (lf 35738221944865) (lf 61029808365639) (lf 3260721)) (node (lf 125906229469349) (lf 15906480269) (lf 69826572574799) (lf 3309933)) (node (lf 1062946280693858444) (lf 6376054855) (lf 16980549813) (lf 126456722931776))))) (node (node (node (node (node (lf 155655) (lf 1753174) (lf 155655) (lf 155655)) (lf 4228243495) (lf 1108004270019068102) (lf 17114783959)) (node (lf 13758472325) (lf 29140413874196) (lf 15101321431) (lf 1157564758318907584)) (node (lf 1253401) (lf 35738154827808) (lf 495453140528414758) (lf 3227955)) (node (lf 125906229436549) (lf 7449747535) (lf 13503521126143398363182) (lf 3285391))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 62126769446959) (lf 14967070875) (lf 17114816699)) (node (lf 1771031555610981269512) (lf 12953526453) (lf 53332555735073) (lf 3178765)) (node (lf 1794203) (lf 125908377247941) (lf 57731273498665) (lf 3195205)) (node (lf 15503581351) (lf 16040714383) (lf 62129856946257) (lf 125353990062096))) (node (node (node (lf 4765048839) (lf 138554572243056) (lf 4765048839) (lf 4765048839)) (lf 132503030849681) (lf 12839492374438441812044) (lf 1139548161054703836)) (node (lf 14161240211) (lf 8254906427) (lf 6913040483) (lf 3195163)) (node (lf 14899429518) (lf 117661570228358) (lf 68727060930661) (lf 3178833)) (node (lf 128105521225897) (lf 123709085556881) (lf 9445818464107210014896) (lf 139648178307096))) (node (node (lf 92918464454791) (lf 3959857203) (lf 1826911) (lf 1153061709118554334)) (node (lf 14295408787) (lf 69823350956091) (lf 486445941139210276) (lf 3260711)) (node (lf 55528088969221) (lf 7315628109) (lf 139104396091565) (lf 3293535)) (node (lf 4094009381) (lf 6174711876) (lf 2023635) (lf 123157382692916)))) (node (node (node (node (lf 9798992004) (lf 1966192) (lf 9798992004) (lf 9798992004)) (lf 11879702695) (lf 119311441764505) (lf 2023639)) (node (lf 9731956871) (lf 1098979476296319140) (lf 140202699612375) (lf 3195139)) (node (lf 18143619751945) (lf 17181450424) (lf 131407277777063) (lf 3244349)) (node (lf 25841275035655) (lf 7449862223) (lf 132507192058063) (lf 3187075))) (node (node (node (lf 13221601413) (lf 125359358771296) (lf 13221601413) (lf 13221601413)) (lf 35737416605713) (lf 1810525) (lf 68727732019261)) (node (lf 97316511015053) (lf 12953526425) (lf 53332622835744) (lf 3293455)) (node (lf 14698373275) (lf 116561924366468) (lf 7584161893) (lf 3342661)) (node (lf 1384489) (lf 62127843434513) (lf 508967238281003056) (lf 139647641436176))) (node (node (lf 13355835527) (lf 106114751766673) (lf 14832853205) (lf 69827243663423)) (node (lf 46730922074131) (lf 16845856923) (lf 1876069) (lf 3244321)) (node (lf 53328528744465) (lf 745551) (lf 68727060930605) (lf 3293521)) (node (lf 8560118009301034107016) (lf 1080978823360118928) (lf 9445818463007429755056) (lf 116559507521576))) (node (node (lf 92919001325701) (lf 12550840499) (lf 69825498701911) (lf 141304359002337)) (node (lf 14295441557) (lf 11732696719620923932718) (lf 9003074085041039229092) (lf 3195179)) (node (lf 10773132750418941878276) (lf 15906513101) (lf 130307497500845) (lf 3228003)) (node (lf 3984766962290204639244) (lf 9003002018649834406084) (lf 2056371) (lf 138550545711156)))) (node (node (node (node (lf 4630585349) (lf 123159530176596) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 119311374647448) (lf 8389615675)) (node (lf 13892722831) (lf 1098979476296204436) (lf 14967038159) (lf 3293443)) (node (lf 118757524668552) (lf 1613893) (lf 9076870068535266394278) (lf 3162431)) (node (lf 1324114368224616454) (lf 14966989007) (lf 132507191861423) (lf 83572547584016))) (node (node (node (lf 7231862348606289805445) (lf 139653010145376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695639569) (lf 53332555767885) (lf 68727664902204)) (node (lf 936845489248256140) (lf 101716973658265) (lf 141302345474265) (lf 3293461)) (node (lf 14832279693) (lf 56630687883271) (lf 132506789404901) (lf 3293511)) (node (lf 216195324652584968) (lf 62128917192721) (lf 132507192107217) (lf 1245208))) (node (node (lf 22541129293831) (lf 132504104607913) (lf 15101305045) (lf 69827176546366)) (node (lf 46732801155093) (lf 68723570860085) (lf 59930162520101) (lf 3195173)) (node (lf 1297089471455625232) (lf 1794255) (lf 13429788193594314358860) (lf 3244381)) (node (lf 163831125229612) (lf 14698586323) (lf 8188084274) (lf 126455112319016))) (node (node (lf 756688309946753158) (lf 12550824083) (lf 12913153249393756520526) (lf 141304358772929)) (node (lf 14295408773) (lf 35738356260913) (lf 9003074085041038983332) (lf 3326251)) (node (lf 95119098552453) (lf 13758931085) (lf 69826572574823) (lf 3195245)) (node (lf 11611185293) (lf 9003002017000365523092) (lf 9224480056518695862450) (lf 117660629778496)))) (node (node (node (node (lf 4630814725) (lf 138552693194836) (lf 4630814725) (lf 4630814725)) (lf 35737416622121) (lf 6376104027) (lf 17114833147)) (node (lf 13892968591) (lf 16510288050) (lf 1843297) (lf 3178761)) (node (lf 155035032051730) (lf 55531042021381) (lf 9076870067985174806694) (lf 3309887)) (node (lf 11342766215) (lf 16040714439) (lf 140203773255855) (lf 1179664))) (node (node (node (lf 4764803079) (lf 139653278580836) (lf 4764803079) (lf 4764803079)) (lf 97318524493969) (lf 12839366271999406669900) (lf 9445872513900345131228)) (node (lf 172051) (lf 4228358203) (lf 1153045214564942032) (lf 3277079)) (node (lf 14765211788) (lf 118211393151111) (lf 128108541542568) (lf 3244363)) (node (lf 468400752277356552) (lf 132506252353743) (lf 141303419347177) (lf 125354526933016))) (node (node (lf 22541666230281) (lf 8855234388183685070992) (lf 139103053717709) (lf 141304358887647)) (node (lf 10268876947) (lf 68723570810925) (lf 59930162274341) (lf 3326245)) (node (lf 29140078370853) (lf 6241787981) (lf 139104396091621) (lf 3162463)) (node (lf 1417261) (lf 14698569875) (lf 2007251) (lf 105565196386356))) (node (node (lf 9731940485) (lf 29140480991253) (lf 140202833862875) (lf 141303419248833)) (node (lf 5838675987) (lf 292768064666468384) (lf 61029808365607) (lf 3309873)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 69826572574767) (lf 3342701)) (node (lf 1433647) (lf 6308945990) (lf 16443547861) (lf 131954281152576))))) (node (node (node (node (node (lf 141838207991812) (lf 1835104) (lf 141838207991812) (lf 141838207991812)) (lf 7449468967) (lf 1108007568621101254) (lf 2089207)) (node (lf 13758734477) (lf 32988905898004) (lf 140202833862863) (lf 1157563658807279808)) (node (lf 2214797333) (lf 141300197695665) (lf 468430992672604198) (lf 3309875)) (node (lf 810742502202318980) (lf 6375989319) (lf 13503584177088541343790) (lf 3309935))) (node (node (node (lf 13221568645) (lf 131955757547606) (lf 13221568645) (lf 13221568645)) (lf 35737416605737) (lf 14698569883) (lf 1144052860663316666)) (node (lf 2951623176328392572936) (lf 12416622761) (lf 53332622934096) (lf 3260685)) (node (lf 12550627475) (lf 117111747289221) (lf 7584161895) (lf 3227973)) (node (lf 127005338427527) (lf 1712209) (lf 62129856946225) (lf 126453501706256))) (node (node (node (lf 11208302727) (lf 139654083887216) (lf 11208302727) (lf 11208302727)) (lf 106114751766697) (lf 139103322218715) (lf 1153060609204256988)) (node (lf 945853788618653843) (lf 3959840795) (lf 194620404039779) (lf 3244315)) (node (lf 1818778) (lf 126457663250566) (lf 62129722662989) (lf 3211601)) (node (lf 8560081976655523119240) (lf 132505178579089) (lf 8892402629997261095088) (lf 98967321215016))) (node (node (lf 92919001325703) (lf 3557187603) (lf 53332690034775) (lf 1153061708850118878)) (node (lf 117110136283283) (lf 69823350956079) (lf 130307766132933) (lf 3309863)) (node (lf 29140078338053) (lf 6241755149) (lf 132507057627309) (lf 3318163)) (node (lf 7315234853) (lf 6174711828) (lf 2023603) (lf 125356405981236)))) (node (node (node (node (lf 1089541) (lf 2064508) (lf 1089541) (lf 1089541)) (lf 11879702671) (lf 123709622509721) (lf 2056315)) (node (lf 96216999387271) (lf 1098979476296319124) (lf 14967070935) (lf 3227907)) (node (lf 17593863929864) (lf 17181450416) (lf 128108608413863) (lf 3277117)) (node (lf 56628003282983) (lf 6375989263) (lf 132507192058031) (lf 3219847))) (node (node (node (lf 11074183301) (lf 126458870415456) (lf 11074183301) (lf 11074183301)) (lf 62126769446957) (lf 53332555817045) (lf 68727731888189)) (node (lf 792713258540826760) (lf 12416524441) (lf 53332488618016) (lf 3178773)) (node (lf 10403094669) (lf 125358017388676) (lf 62129454227497) (lf 3162439)) (node (lf 26940786663461) (lf 62128917192781) (lf 4169459615997977296944) (lf 92369177608216))) (node (node (lf 13356032135) (lf 132504104607917) (lf 16980353243) (lf 69827243532351)) (node (lf 46732801122323) (lf 137451504287898) (lf 59930430972003) (lf 3293473)) (node (lf 53330676293657) (lf 181425459019852) (lf 62129722466349) (lf 3342673)) (node (lf 385069) (lf 1080987069898670224) (lf 1007715) (lf 117659019165736))) (node (node (lf 92919001391241) (lf 12148170899) (lf 69825498701903) (lf 141304359002305)) (node (lf 99516071190661) (lf 1432213955031851054) (lf 8707908163813707907236) (lf 3244331)) (node (lf 10773348923201055662084) (lf 14027432077) (lf 1080994217999302828) (lf 3309923)) (node (lf 11879686309) (lf 8117540287063797563540) (lf 1859795) (lf 139650057355316)))) (node (node (node (node (lf 4630618117) (lf 125358553464916) (lf 4630618117) (lf 4630618117)) (lf 16040452239) (lf 123159866687640) (lf 8523833435)) (node (lf 113811198713999) (lf 16577405095) (lf 17114587351) (lf 3318163)) (node (lf 118759605084308) (lf 55531042086981) (lf 8781695141208057757862) (lf 3211583)) (node (lf 1324114368627269638) (lf 16040730831) (lf 140203773452495) (lf 92368640737296))) (node (node (node (lf 1105927) (lf 126459138850916) (lf 1105927) (lf 1105927)) (lf 62126769446929) (lf 68725987057749) (lf 68727664771132)) (node (lf 936845489248256136) (lf 106115288604825) (lf 141302345441489) (lf 3326229)) (node (lf 10335977612) (lf 1468220762757849094) (lf 128108608659625) (lf 3342663)) (node (lf 468400752277372964) (lf 12396716473473078771788) (lf 132507192107185) (lf 116558433779736))) (node (node (lf 22541666164743) (lf 132503030800529) (lf 139103322218701) (lf 69827176415294)) (node (lf 46732801122309) (lf 35738221977645) (lf 55531981545509) (lf 3227941)) (node (lf 1297089473536073752) (lf 14631420108) (lf 13429734148748914294828) (lf 3277149)) (node (lf 1433773) (lf 14295916691) (lf 2023669) (lf 131952670539816))) (node (node (lf 756688309946753156) (lf 1482805) (lf 12913288357932669026382) (lf 141304224686305)) (node (lf 14295670933) (lf 35738356260897) (lf 1892455) (lf 3178801)) (node (lf 125905692598437) (lf 15906611405) (lf 62129856897103) (lf 3244397)) (node (lf 15906218149) (lf 9003002018649834291348) (lf 16980549861) (lf 123158187999296)))) (node (node (node (node (lf 2508919334607006007301) (lf 139652204838996) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 26941189333009) (lf 8255152219) (lf 16980599003)) (node (lf 927837190414786694) (lf 135252279705766) (lf 53332690051153) (lf 3211529)) (node (lf 155037179535378) (lf 1459221260487196741) (lf 1908841) (lf 3326271)) (node (lf 15503532199) (lf 13893165199) (lf 1080995317645164718) (lf 116557896908816))) (node (node (node (lf 122887) (lf 131956831289446) (lf 122887) (lf 122887)) (lf 132503030849705) (lf 12839492374438441861204) (lf 1153060609606975724)) (node (lf 3422724115) (lf 4094124083) (lf 1153045214564909264) (lf 3293463)) (node (lf 14765162636) (lf 127007486173319) (lf 131957033582760) (lf 3260747)) (node (lf 97318121824393) (lf 123709085573265) (lf 141303419347121) (lf 126454038577176))) (node (node (lf 9739988966106397196292) (lf 8855301943827497287824) (lf 14832804045) (lf 9445881521099734106334)) (node (lf 99516071190675) (lf 11658630518499585720364) (lf 486445941139456068) (lf 3162407)) (node (lf 55528357437477) (lf 7315529805) (lf 132507057823949) (lf 3211615)) (node (lf 3288703013) (lf 981902380739747986) (lf 2007219) (lf 1474612))) (node (node (lf 11611021453) (lf 33538661720085) (lf 15101321435) (lf 1157564759124345056)) (node (lf 5838675975) (lf 35738289143856) (lf 56631493189671) (lf 3326257)) (node (lf 99517413499013) (lf 1695823) (lf 69826438291535) (lf 3162479)) (node (lf 3288719399) (lf 9076798002144061571270) (lf 16443547829) (lf 138551351017536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x212e199846b07f9 0xa6614c85e70541 0xa2e14585df0529 0xa7214ac0f302fe) (w 0x5e414542a184d6 0x184432b484d81e6 0x21461ba8088909f 0x190e32385d90c85)) (q (w 0xffa323c0d50505 0x13d21ffc6050926 0x27a277c4ef0bb6 0x17c428a44f5842e) (w 0x15d432a48538bce 0x17942f5865e90ab 0x1574018832e90af 0x187c31e83ed07e2))) (q (q (w 0xd5a42cc3d50bf2 0xfba42dc48908fe 0xfc21f7c3f70bba 0x181420143f78bd6) (w 0x217e308863690bb 0x218609080e3026d 0x100620085e5080d 0x205a203c7850dc9)) (q (w 0x1b9640d881d0aba 0x218e15a82b30f91 0x1902432c4c50a05 0x1cea433c61d0cde) (w 0x1e143bc48698f1e 0x21ae30e86408ef3 0x12ea436c5fb10cd 0x19b4435486f8cea)))) (q (q (q (w 0x201c208880290e3 0x21d629385b090e7 0x21de403840f1009 0x1f2243cc6070539) (w 0x1eca43dc2ad055e 0x21f643d87af0556 0x200243fc60d0539 0x1844329488190f2)) (q (w 0x221624284029107 0x18fa443c6110ca9 0x5cc0ed48898c3a 0x2236291882c9117) (w 0xa3a362c78f0d89 0x91c0ed488f8bce 0x224e12a83129123 0x191244ac37b0c89))) (q (q (w 0x226621688978a86 0x200c44dc0f10fbd 0x227e2ae8642913b 0x18fa34bc6970d7d) (w 0x1f1a35fc5df0bda 0x218e43187dd056e 0x22862fd85f90fc1 0xd3c37987670e81)) (q (w 0xe2c1fe48a383aa 0x229e2fd8640914b 0x1bd2454c42d0c81 0xfc237ac1d50d36) (w 0x67414c48ab87a6 0x22be2e984e2915b 0x1aea458c62103b5 0x17e41f846bb8f16))))) (q (q (q (q (w 0xabc3e348b388c2 0x1a6c36048b58552 0x190245bc1010d83 0x158c32148b98bba) (w 0x48406348bb88c6 0x22fe07288bd84e6 0xa3a460c1990531 0x231607b88c384d6)) (q (w 0x17cc1fa48c78bf2 0x17cc20248c98526 0x233626284e29197 0xc4a467c5430c85) (w 0x1002468c2550cf2 0x185c32b48d3890a 0x17942f9829e91ab 0x2366303829e91af))) (q (q (w 0x1962379c6f303a9 0x116c45348db8aea 0xf74094842a91bb 0x13142ba85028253) (w 0x237e245814887bb 0xa3a470c60d053d 0x32471c26b0bf6 0xc12472c0e901ba)) (q (w 0x3a408d48e7846e 0x126e212849a91d3 0x23ae0a481430736 0x23b61a788690f01) (w 0x187432f48ef8b0a 0x23ce3c5868e91e3 0x15c247ac0070dde 0x15c627584f103ee)))) (q (q (q (w 0xd3c00388f30e79 0x23de3c5873c91e7 0xff247cc5cf09c1 0x113c21548fb88da) (w 0x20405848fd824a 0x1a6634d869891ff 0x1ce234dc26f018d 0x1ec1a786a50f1a)) (q (w 0x240e13885f49203 0x24161f2831509d5 0x6da483c0e311c5 0x242e297890982c6) (w 0x238a486c27103b5 0x1844319490f81e6 0x244e30f85f49223 0x17141c9856706ad))) (q (q (w 0x7cc2e145678b96 0x18940ed45c38b96 0x245e2a68634922b 0x18ca48cc3b50959) (w 0x1a3c003491b8a86 0x834187468f8d22 0x247609181468d23 0x247e40485451019)) (q (w 0x1e22490c2d90c6d 0xd8c31949238dea 0x249e486829c924b 0x9ac1464929834a) (w 0x24b60cd81da9257 0x4f2497c5450fad 0xc7440449318246 0x24d612983089267)))))) (q (q (q (q (q (w 0x24aa47ac8f503a9 0x174414149378302 0x24ee49082d91273 0x1bbc0ea493d81aa) (w 0x24fe0cf87ca8ddf 0xd3a4a0c5cf09bd 0x17b4149473d8e7a 0x2516092842a9287)) (q (w 0x242a4a3c6230922 0x354142490b8466 0x252e03f81fa9293 0x4fa4a6c3b50f39) (w 0x98c149494f80fa 0x254e2b584ec92a3 0xf924aac5d10cad 0x1a240034957886a))) (q (q (w 0x124433446898d16 0x256609283568d17 0x19824adc271059d 0xb94491495d8c3a) (w 0x194c32b82090b0a 0x258619584f092bf 0x43a4b1c5450c65 0x48409d496581a2)) (q (w 0x25a603f80b492cf 0x1b0a4b5c5d10c6d 0x98c14e46c38f1a 0x25be12880b492db) (w 0x25c63e7846d0fb5 0x1f2245fc3d7117d 0x2041e54973833e 0x2c24bac0af016e)))) (q (q (q (w 0x49409d497780d2 0x25ee06483e692f3 0x17d24bec3d30805 0x18d2165c2cd0596) (w 0x1d7a166c54d05ba 0x11e4434c34f10d2 0x25de03e897692ff 0x27a4c0c6250cd1)) (q (w 0x8c4182409f8426 0x26162be86529307 0x5240a3839f12b1 0xc541f7498790b6) (w 0x262e1c984b89313 0x13824c6c5430b59 0x2646142898f8ba6 0x194a4c9c093016d))) (q (q (w 0x1fc09f49958aea 0x18341ed8404932f 0x172428685cc9333 0x267602e879c9337) (w 0x14124cfc48b0cc5 0x1e3c39249a1898a 0xa324d1c7470e4b 0x7660ec826d0312)) (q (w 0x16824d2c15b0515 0x160445149a7873a 0x132428a49a98afe 0x26b62ba865a9357) (w 0x13924d7c5450c69 0x8c08b49b18a8a 0x3ac14549b38232 0x26de0498218936b))))) (q (q (q (q (w 0x19044dcc5ed051d 0xf941f4842d0192 0x26f60d2829a9377 0xb3a4dfc45b0c81) (w 0x102c4be49c18246 0x8c012828a9387 0x271e091813a938b 0x18fa4e4c52b1015)) (q (w 0x15d440c49cb8aba 0x12428c49cd9036 0x27462328148939f 0xa424e9c5751105) (w 0x1a4eac5db0be2 0x7cc27946998d32 0x14cc298883893af 0x276e0d4829e93b3))) (q (q (w 0xa424eec0930291 0xa6a4efc5ff030a 0x182c15049e1842a 0x27960c5829893c7) (w 0x19a24f3c5750b59 0x8c43d449e98ae6 0x84c0a449eb8466 0xac09f49ed8532)) (q (w 0x27c6262850693df 0x27ce2a1860f0c89 0xa824fac1ef04b5 0x245433049f78c0e) (w 0x1eac11a884493f3 0x11c02580ae93f7 0x203411a879c93fb 0x28062ba850893ff)))) (q (q (q (w 0xd2501c45307e1 0x13242894a05862a 0x1e6c11a87fc940f 0x198c2c989149413) (w 0x23dc3934a0b8cce 0x283619188f7869e 0x2032507c5450a96 0x180c5054a118a66)) (q (w 0x28562f484f29427 0x199a50bc9150cc5 0x622332c6650bc2 0x13d2333c02b03ea) (w 0xb442844f5874a 0x27e025809e90a3 0x27da50cc2a513ed 0x17ec4384a1b8552))) (q (q (w 0x254e2fb8952943b 0x24a24b0c5fd12c1 0x11cc45249298c16 0x26ee2fd89ba914b) (w 0x1a34ac695000d 0x1a4c003468d8d1a 0x1a4e37581d4800f 0x752375c6ed03a9)) (q (w 0x1c1413441d58de2 0x1bc638182688ddb 0x9a2381c70704d1 0x1c2413447018e02) (w 0x1c1639c834e84d3 0xd3a383c73b069d 0x1d041a747098e7e 0xd3e3a1834e8e73))))))) (q (q (q (q (q (q (w 0x131a39dc76d098d 0x1dbc263473f8ee2 0x131e3b584c68e83 0x186a3a1c7910c35) (w 0x1e3438a461b8f26 0x1aae3c686aa8e2b 0x1cba36fc78d0dbd 0x1e343ae472f8f1a)) (q (w 0x1dae3c6877e8ebb 0x1c02349c78d0d25 0x1e3438247018f1a 0x131e3c684c68e0b) (w 0x1d4a36ac78f0da9 0x1e3c3ba47538f1e 0x1a363c7868c8edb 0x1bc2375c78f0dd5))) (q (q (w 0x1e3c38346f18f1e 0x1ac63c586b08e0f 0x1b8a36bc78b0dad 0x1e2c39346e38f16) (w 0x1cce3c587328e4f 0x1cea376c78b0dd9 0x1e1436c473b8f16 0x1ca63c287288db3)) (q (w 0x1bea353c7850d4d 0x1e143a546fb8f0a 0x1e3c280068e97 0x1c220eac78503a9) (w 0x1d9c35047098f0a 0x1ab63b386ac8d43 0x1b3a35ac7670d69 0x1d9c39546cf8ece)))) (q (q (q (w 0x1cd63b387348e57 0x1d623a6c7670e99 0x1d9c3b247598ece 0x1a563b386948ecb) (w 0x1c7a39cc7670e71 0x1c8436e471f8e42 0x1ba639086e88dbb 0x1ada351c7210d45)) (q (w 0x1c8438946b78e42 0x1aa639086a88e27 0x1bfa368c7210da1 0x1c8413446ff8e42) (w 0x1c8615588ac84d3 0x21623b3c9290531 0x174c142476f86a6 0x1dd60b189908ee3))) (q (q (w 0xa023bfc16309c9 0x20223c2c163115e 0x99447a478b8a62 0xa0c0b0878d84ce) (w 0x182c28c478f850e 0x26823c9c19f0f23 0x190242cc57513ca 0x22be2fc83f10bd6)) (q (w 0x78c494c3631145 0x1fa24c8c4e109c6 0xc0a50fc7eb0aea 0x14b43f34a21846e) (w 0x14b44044a238fd6 0x205c296881a944b 0x148c296883e944f 0x162c29c88529453))))) (q (q (q (q (w 0x162c0cf85149457 0x28be0b18280945b 0x28ba518c31507e9 0xa32519c9af0ba2) (w 0x7641368a35805e 0x28de391832083b3 0xa2c51cc667027d 0x13842e786329477)) (q (w 0x28fe1d784ae947b 0x22c2520c4650811 0x22c6321864103e6 0x23d2521c9390c6d) (w 0x198a522c18f0322 0x7dc0c44a478c3a 0x17b4146828f005e 0x6da524c6430c82))) (q (q (w 0x24ac14d815b0316 0x1c2c1714a4b84d6 0x7641474a4d8d26 0x9040ed41d984da) (w 0x14c05c4a4f849a 0x6b40ad8667037a 0x294e03f81da94a3 0x235252ac5a10a39)) (q (w 0xebc1a748d588d2 0x38c0064a578752 0x296e060811e94b3 0x297652b86170ca5) (w 0xa4c2b785ed0c89 0x4fc333807f0102 0x151c2d54a5f8bf6 0x298e2f5840494c3)))) (q (q (q (w 0x40a532c09506ad 0x16ca533c0070d7a 0xbc244cc4af1132 0x2702534c6eb0e2e) (w 0x293c3108a6b84da 0x8cc1824a6d861e 0x43425283e694df 0x123c1ec88fc94e3)) (q (w 0xf6c06348fd8c3e 0x38c0908a7384de 0xa943068a4a94eb 0x1f453a800c9497) (w 0x3340208a6694ef 0x29e608781bb01a6 0x162253dc2a50611 0x19bc4084a7d8f0e))) (q (q (w 0x76c047800c94ff 0xd5a540c26d04de 0x3430f8a838122 0xa4c09a80e30c8a) (w 0x20403f856f1502 0x294405c80b700fa 0x41c1f341358bf6 0x156a540c4a514a3)) (q (w 0xd3a542c7390ef6 0x12bc256843508de 0x17ec5254a8794ae 0x9ac152829c9497) (w 0x1752545c60d1513 0x3241f44a8d89a6 0x47e08f82c8951f 0x6f426e810707d1)))))) (q (q (q (q (q (w 0x6240f783089523 0x24ac147802f1527 0x17ec0d6826b054a 0x2a5e21783e4952b) (w 0x2a6621784690955 0x135c54dc197036d 0x26142ea8575153b 0x19042a1860f0b5a)) (q (w 0x10b424f83230c86 0x3341f383e90186 0x1c9c02d80570d1e 0x2a1c39e86e914f2) (w 0x261654c83af0752 0x291a54fc2a50619 0x291a550c605092e 0x10b44674aa38c0a))) (q (q (w 0xbba552c4af0b66 0x1752175c2eb03a6 0xa9449542ef89ae 0x2aa621683e6954f) (w 0x150c5488645021a 0x18742fd8a810b66 0x140a540c14f0ff2 0x1cc41028197066e)) (q (w 0x1a5434681b70dce 0xf9406684dd09a6 0x150c322842d07ce 0x125c3344a918b5a) (w 0x16c02b8a910ae6 0x187444c83a914f2 0xa4a555c6050bf6 0x340ed80f302fe)))) (q (q (q (w 0x524091808d0126 0x125c1358a75028e 0xed455587a5155b 0x17ec30e8a811132) (w 0xc0c556879a9557 0x187444c83b51556 0x12aa555ca810bf6 0x11943838aad885e)) (q (w 0x82417886690e2e 0x181c54882bd0ae6 0x208c3fa8303060a 0x29e402d80571556) (w 0x2a0444c83a9075e 0x2a542fd86490c3a 0xfa2540c5331006 0x43453885b309ba))) (q (q (w 0xa8a538c1b70376 0x9ac5388a918316 0x53c3fa87f90c1a 0x26164c28aa494e3) (w 0x22c4149842d12f5 0xa8a4bdc5fb13ea 0x25ec415860d041a 0x26143d6826b026a)) (q (w 0xe9c1da8a7900a6 0x2a043428a71154a 0x14cc2d181ad093a 0x4d654a88030bf6) (w 0x5224bdc6210c81 0x10d451f4985811a 0x297c0fc8850947f 0x3dc322813f07ea))))) (q (q (q (q (w 0x17b4538c5fb08c2 0x2a061e985a3035a 0x3dc09f86670525 0x2a0454ac5fb08c2) (w 0x3dc52f4a81835a 0x17b454a4a5f88c2 0x19bc5504a7194e2 0x2a960f78188952b)) (q (w 0x137c27081650641 0x29c61e98a709557 0x110a09aca810269 0x195a540c7050ea2) (w 0x7ac5264aaf88ca 0x2ace23086449563 0xfc209ac1351009 0x2ad62fd846101ee))) (q (q (w 0x16ca55bc3770c81 0x27cc3294ab989ba 0x6e255dc5ab13e7 0x150c2d54abd8216) (w 0x1c7c30c82e8957f 0x23403f80ae9583 0x8cc54587f09587 0x2b1453d87f4958b)) (q (w 0x4d609a82330436 0x1002562c21b14f5 0xe342d54ac78832 0x2b2e2a284de9593) (w 0x26ba566c437095d 0x1c2c16f4acf8c22 0x18cc160869315a3 0x151421b8ad38c72)))) (q (q (q (w 0xb0437a8a5695ab 0x18e431984af0c26 0x151421b8a3c95af 0x5fc1bb81fa95b3) (w 0x76c1ab80f3027e 0x494091800d14ee 0x51c04680950126 0x1fca53bca750292)) (q (w 0x2b143ff87f915aa 0x9dc11982210456 0x1c145684ad5826a 0xea41d786130582) (w 0x57c2d986390c66 0x2b4621b8ad90a8a 0xbb456dc1d50e35 0x12b256ec2bd05db))) (q (q (w 0x295c1a785b1071a 0x184c47b8aaa95bf 0x5fc01a48f78b9e 0x76c064831500fa) (w 0x48c1f383e5001a 0x5240a3808d0126 0x1eac53c8a7500a6 0x12ac2578465076a)) (q (w 0x13842628196806b 0x15240af81b715c3 0x29e41718057039e 0x10bc56f86e90e26) (w 0xaf451f8277006a 0x1ffc0a783050606 0x2b443fc40359076 0x82456b4ae3829e)))))))) (q (q (q (q (q (q (q (w 0x2b440af85ad0606 0x2b9621b8ad90a8a 0x27d400680c91409 0x83c04683e707ca) (w 0x14c53b8149015a 0x168c0d68a7914ea 0xed43d284ab08ca 0x10dc5718ae5095e)) (q (w 0x2b7a01ac277006a 0x82437a8ad70862 0x16b416982db075e 0x53c18283030b66) (w 0x207440b87f30a8a 0x4d456a8a8b006a 0xb419740358a66 0x1e961fa820f86ea))) (q (q (w 0x27d630080f7027e 0x2b4c2168a0587a6 0x8cc110822b0a8a 0x25fa53bc80f04ee) (w 0x2b5642f86370c26 0x25fc37982bd0ca9 0x29dc4044ad78e72 0xc8253bc035026a)) (q (w 0x2b8e0de84e500b6 0x162437a82bd109d 0x82418182de95cf 0x2b8c0af8ae703a6) (w 0x1c8c3c08aab098a 0x2b7c38287070e26 0x18cc21884a5093e 0xea41d788f7135e)))) (q (q (q (w 0x23de2a285b30b5a 0x2022555c6150c6d 0xf8453b880f11ee 0x14cc09a8277006a) (w 0xa4c2f989f4806b 0x3dc53bc13f0cce 0x10dc409860115bf 0x8841158ad3085a)) (q (w 0x15140d682770466 0x53c5684ae79046 0x20a457388f715ca 0x14cc13b80351046) (w 0x63c2824035826a 0x80c32a41358af2 0x80c32c48f78402 0x1c1c3a34ad18402))) (q (q (w 0x2b9e135829295cb 0x2ba602b80410371 0xc3a551c66b1545 0x17ac2014aeb8ce6) (w 0x19e45364aed8bc2 0x29b60a6880d0f3a 0x8e42ac876d0df1 0x1fc2577c1e306be)) (q (w 0x29b6407814f14da 0x2bc638287730ab1 0x2042579c1e306be 0xeec5728a991546) (w 0x119456287f10462 0x12ac1c18317101a 0x29b440783e5095e 0x29c440d4a6d806a))))) (q (q (q (q (w 0x29c433c830e94e3 0x27d2538c21b035a 0x29c43f983d308c2 0x78c5784a71829e) (w 0x13142c2865295eb 0x7440ef89910b9e 0x1c1c37c87810472 0x8e434986f68df3)) (q (w 0x2be600d84e495ef 0x29b401a8a71101d 0x2bee57283ba94e3 0x1cb257ec1e30ab1) (w 0x2bfe00d83210d32 0x2c0613582a5051d 0x2c0e34486af01b5 0x43a582c66b11e1))) (q (q (w 0xe0c57d4b078036 0x17540ad89509613 0x187c19d835692a3 0x130c26285f51016) (w 0x183413584df0812 0x2bcc1e9835906b6 0x2bce2fd880315f6 0x2ba408186c1069d)) (q (w 0x119401a8af29617 0x1fc2579c4690706 0x162c2654b0d8462 0x19ac478826b0bea) (w 0x20441e9861d0c0a 0x132e2fd880d1006 0x2c3e16186ed0ddd 0x2bcc23280350995)))) (q (q (q (w 0x12ac5368a8b161a 0x1952265ca71095e 0xa941884a6d8b0a 0x132c4074a718ce6) (w 0x2bce53d87f08997 0x2c4e10d8b11829e 0x15442348b09095d 0x1612584c6110c66)) (q (w 0x10c56b84d50a0e 0x3340818ae90082 0x23dc584805d021e 0x1c2435e885f03c2) (w 0x154423487390f0e 0x12bc1c186110c66 0x40c00080da95af 0x1c1438486af0d7a))) (q (q (w 0x2c2402e810f017a 0x11a4257838304ee 0x2b5c30886330aa2 0x2c2626285d495af) (w 0xd456b4b158b0a 0x18cc2a883ba95af 0x2bdc37e86150e9a 0x78431c46fd8472)) (q (w 0xeea58cc553162f 0x2b5416f870f0e96 0x2c6e18b83e495ab 0x1bcc58ec74d0775) (w 0x2c861698aaa963f 0x12bc1c18b190df9 0xe0c13b8ad48dfb 0x25043194ad5895e)))))) (q (q (q (q (q (w 0x2b522a8c55106b6 0x154458c86fd03a6 0x2c7a37ecb13095e 0x2c8425785510706) (w 0x268e4d183ba95ab 0x2c6437e821d15a9 0x2bac40646fd9626 0x1bf45868ad59022)) (q (w 0x86c01a8b1315ae 0x125c40044cb8996 0x2b5e0ad8ae68dfb 0x86c2658b110955) (w 0x2c3602185068997 0x2c4610181ff1341 0x2c4e02d80d3021d 0xa2a58cc4c509c1))) (q (q (w 0xe342814b1f854a 0x2c1a592c3871647 0x17ec5804b0780b6 0x2c360208b0c964f) (w 0x2ca63ff8aa11001 0x2122595c35b0641 0x162c2e54b2d892e 0x2cc626284de965f)) (q (w 0xa4a57cc16515f1 0x2c7c3ff8b338bf6 0x17ec4954b3584d6 0x32459a4b37854a) (w 0xd2c1dd4b35821e 0x6cc59a4b39869a 0xd942724b3b82b6 0xba432a4b3d86c2)))) (q (q (q (w 0x23dc11c858503a2 0x173c38d86ff0f0e 0x1384384834f0e72 0x2cec59e8af51632) (w 0x1bfe237841d0942 0xfc05383671201 0xfe05e816514ce 0x2f401f8b3d1615)) (q (w 0x1bfc02e8229021e 0x128424f841d08de 0x68c52989fc807f 0x29d457380f3001a) (w 0xa943ff879b0bf6 0x2bdc15d82a10546 0x183410d815b03be 0xa8a1b3cad104d6))) (q (q (w 0x240613586ff8c1a 0xd9c480818b1579 0x2c521b3c035029a 0x195c3298b0f070a) (w 0x1bdc30c80bd0ed6 0x6cc11c8af7021e 0x1bde568827703be 0x1e0421787251655)) (q (w 0x194c1c285850df2 0x138427285cf160e 0x2b4457786f71632 0x2b9a37bc4ad06ba) (w 0x17459a46f98bf6 0x56c54881b88ed7 0xd9c37b805d0ed6 0x132c306826b007e))))) (q (q (q (q (w 0x17b4320403f806a 0x1bde2fd829306cf 0x2b9a3b5c36515e9 0x56c0d9810f0192) (w 0x27f62fd8901829e 0x1c1c172878114d9 0x138458c85cf1146 0x1dac4fe8781967a)) (q (w 0x132c01a841d08de 0x27f601f8227043a 0x2bf4536c6f50ef9 0x1dac17288d4957b) (w 0x173c4af4aef957a 0x2bbe57784e11632 0xb942e78abd09c1 0x2bbc1c286590ca6))) (q (q (w 0x27f4256890106ba 0x53c26580350bf6 0xfe01f8227043a 0x240617286190cad) (w 0x1ff201fc03f101d 0x211a4fec66b0cde 0x27f64fe88010cf2 0x2122577c41d12fd)) (q (w 0x27f442287ff0ce6 0x27f45458b2893fb 0x2c561b284de9617 0x2cb4594c58b0cc9) (w 0x2cd642288491082 0x2c2a59dc6011039 0x203a585c035007e 0x2cce13580c91666)))) (q (q (q (w 0xfd259fc4c51619 0x56c5994b4187a6 0x2c2c0a781b3021e 0x2bbe59e8aee9667) (w 0x1394595842f0e0d 0x1d1c392876d15fa 0x2b825a1cb3d0776 0x1a343be86e115fa)) (q (w 0x6e408780bd0d32 0x2bbc5a184ac968b 0x2d0e335880c95df 0x20425a3c80f1022) (w 0x2cd42fd8b4990d6 0xe1c59ac9f1168e 0x125c4084b47885a 0x12b41c08b349697))) (q (q (w 0x2d140d88aef168e 0x87459e8ae9085a 0x65a0d8c14f0462 0x1314577c7730dbe) (w 0x6e427284e315fa 0x2cf40d8805b160e 0x132c01a8b3315d2 0x2c2c10e814f007e)) (q (w 0x6c62a1863c807f 0x2bca585c4d50ba9 0x1a5c0814af38436 0x138c26281970dce) (w 0x12b41c286529667 0x78431a4b3588de 0x1c143574b458aa6 0x59408780bd01b6))))))) (q (q (q (q (q (q (w 0xb941804b478366 0x1e044518631169b 0x2bcc0a78b35168e 0x10c421c843704ee) (w 0x1e063088b4511ee 0x2c2a579ca191021 0x250431a4b478c56 0x1e0457987f0969f)) (q (w 0x1024288881895e7 0x17642ee86010cd2 0x204413582a315ce 0x2d3c1618b4696a3) (w 0xc8434982d30602 0x1acc39484370872 0x43c05e80db0d5e 0x594579814f043a))) (q (q (w 0x10dc13b81df0366 0x2bce05e8b0281b7 0x20443028a3916a1 0x2d4e0d4880a96a3) (w 0x325aac0330019 0x2d4c5a88b5781e6 0x2044302826b0546 0xc0431884e496a3)) (q (w 0x1c5c39182f10642 0xa8a5acc6eb0d26 0x210c34183a71336 0x12b4306826b108e) (w 0x12745a88465092e 0x150c58482f30c52 0x2d6416986150c6a 0x6b453380bb0186)))) (q (q (q (w 0x10b421b8439006a 0x6e2341c14f15d2 0xc02d8b071666 0x89c0a78ae90d06) (w 0x36c3c0821b043a 0x36e01a84cb007e 0x1a0e10d8ad50fe1 0x23e62a988f91689)) (q (w 0xfc3c080db0d05 0xfe40480350996 0x2c5a06dc0190371 0x2cd417844cb83c6) (w 0x228c37587170d07 0x1e061828303057a 0x2b9c42e80f70831 0x1a1a4cdc5d90bd6))) (q (q (w 0x2b5633186690b16 0xa8c5a981ab1336 0x27c4408860504d6 0x2c1e232897f070e) (w 0x6ac4cd858b0cd1 0x125c13582a316a6 0x3dc573499b8c0a 0x2cce40f8601162f)) (q (w 0x266e599899b1019 0x12b457d838113e2 0x6ec0ad805d160e 0x7f41738205036e) (w 0x6b424e81050f02 0xb6c314830305e6 0x10e4218862f060a 0x2ba45704781860a))))) (q (q (q (q (w 0x101c0af81eb036e 0x2b8638b871b0dd6 0xc0c18282bd1499 0x65c374872c960f) (w 0x2cf45748b1915c6 0x2c1c0af81eb036e 0x16c0de4ae3860a 0x2ce42564b0782ca)) (q (w 0x11e42564b33883a 0x2ccc221834906ba 0x1c443ae874b0eb2 0x174171870b0e1e) (w 0x73c17382050376 0xc1418182bd04ee 0x1e0613b878115c6 0x65c37086830e0d))) (q (q (w 0x2c6427085cf15d2 0x29340af81eb036e 0x10d421b82bd15c2 0x30c2ea4683885e) (w 0x1a0e13b868295c3 0x19ac41f81a916ad 0x17ec30e8ae70c82 0x2ec1518811101e)) (q (w 0x56c344860d04d6 0x6dc4d0870b00ae 0xb9c10282e314f2 0x9dc34181cf0412) (w 0xc1418182bd085a 0xfc3c08437160e 0x17ec59d4683806a 0x2b8e0c581ba8f03)))) (q (q (q (w 0x28162168a051005 0x43c0de80c915ad 0x1fc4525880e95af 0x281421b8683007e) (w 0x292e0a787f08d07 0x2ba61e980f707e9 0xc3a51cca3915cd 0x1e7433c8b3384b2)) (q (w 0x10dc525880f101a 0xd4341814d140a 0x28162f984028d07 0xeec066868f0e91) (w 0x2cee02b805d07ce 0x2925a2c35b07c9 0x11bc32b40a58116 0x6dc0ad899a96a3))) (q (q (w 0x82417382051342 0x2c8416d86eb03fa 0x127408283050606 0x1d1c01f87f1035a) (w 0x12ac1c185510776 0x17401a8683095e 0x1bbc35d81028aa3 0x1041818b21040a)) (q (w 0x266e08780bd0376 0x266c3f9860115ad 0xfc2a881bd02be 0xd6c4d145518d06) (w 0x814558499b9656 0x268e15e81b709ca 0x2ce423c82e71499 0x1c2c387875d0e96)))))) (q (q (q (q (q (w 0xe0c4d1815f05c6 0x2b5c02e899b057a 0x2c1c13b83050606 0x1e0425784ab0706) (w 0x1a0c01f80350fe2 0x186432a44798aa2 0x11e654584788aa3 0x29e23aec59111e1)) (q (w 0x12ac5a283831676 0xfc01a8b13095e 0x76a01ac4790d06 0x292c01a403f848a) (w 0x2541e080b4806b 0xd6545803488f3 0x17ec341c66b10d5 0xd601a88089337))) (q (q (w 0x19cc505824f061d 0x1ce43bd85569347 0x2ac63c4858494f3 0x12aa56bc2db11e9) (w 0x1e2c01a4b3b886e 0x2d4e3098636806b 0xc0a01ac0351009 0xb4c5a64b578412)) (q (w 0x87411386f2969b 0x2d6e173830296b3 0x2d762c781a50a29 0x282a5afc4611051) (w 0x19cc3038a71049e 0x2d8624c835694e3 0x198a5b1c0f71601 0x10225b2c61d0cd6)))) (q (q (q (w 0x62c0dc4b6787a6 0x2dae48088a296d3 0x19cc127824313f1 0x2d8e3008b6293f3) (w 0xcba5b6c7870b09 0x2dbe1f883f306e2 0x18ca5b8c6210c7d 0x13925b9c3e509b2)) (q (w 0x17a42894b7582be 0x11a439c4b778cbe 0x11a439e4b7988de 0x12541ab4b7b88de) (w 0x2dfe2a285b296fb 0x76a5c0c3b1095d 0xf925c1c24f0486 0x1c4c52b4b85886e))) (q (q (w 0x2e263098632970f 0xa3a5c5c2db0609 0x118c09f4a35946a 0x2e3e1ed800c971b) (w 0xa3a5c8c081027d 0x2340574b9381ee 0x2e5e15387d2972b 0x76a5cccb110605)) (q (w 0xcba5cdc24b047e 0x2c942564b9d86e6 0x2e7e0228336964b 0x2e86191872b0ef5) (w 0x7ac00d8ba38aae 0xe042814ba587ce 0xc12592cb25070a 0x66414d4ba7845a))))) (q (q (q (q (w 0x2eae0f3816c9753 0xfaa516c5391459 0x14121f5c31d01a6 0x183c2e786690ae6) (w 0xb6431a4bad8c6e 0x1a4c3b98556975f 0x1c35e81009763 0x2ed633d830c9767)) (q (w 0x18f25dbc45307dd 0x4840064bb98aba 0x276e30589da9777 0x27e25dec6750619) (w 0x22124fcc6030b16 0x150c2774885881e 0x273e02389ce977f 0x2f063e9852d0fad))) (q (q (w 0xc325e1c1a30531 0x19bc4ae4bc58cde 0x2f2633c830c978f 0x4fa5e5c0630019) (w 0xed42574bcd81d2 0x100c1cd8346979f 0x2f4e108825c97a3 0x13c25b9c61116e5)) (q (w 0x1c8c19149d593aa 0x13d43344bd58d12 0x2f662b5864497af 0xc225edc52713cd) (w 0x17b45eb424d849a 0x2f76300828e97af 0x13b25efc43710bd 0x1a40894be18992)))) (q (q (q (w 0xf4c2024be381d2 0x2f9e230886697cb 0x2fa62b9821b0b59 0xe425f5c0d507cd) (w 0x278448a4391914a 0xc22452c6650cc6 0x56c51e49e1949e 0x22ae20588aa97db)) (q (w 0x5225f7c4530c85 0x2fce14c8bf18096 0x2fd6262852109c1 0xc1252cc0f314b1) (w 0xf9a5fbc2db0996 0xac44494bf9883a 0x2ff616c8a3297f7 0x2ffe1f6803107e1))) (q (q (w 0x522474c06d11d1 0xf2425e4c01842e 0x301616b83049807 0x197a603c09d0291) (w 0x262a604c6030b16 0x121c332498b8902 0x18242024c0b8b22 0x303e2cb851c981b)) (q (w 0x19bc608c5f70c81 0x5ec158828a9827 0x305e27483f4982b 0x199260cc489180d) (w 0x12643324c1b8916 0x17e45594c1d8b22 0x307e36b816e9567 0x280a610c61d11b9))))))))) (q (q (q (q (q (q (q (q (w 0x15a43224c238bf2 0x4fc0108114984b 0xe6c202402181d2 0x53c25544058806) (w 0x30a60378112984f 0x1002615c2310605 0x3b408a4c2d867a 0x30c60a68918985f)) (q (w 0x129a619c33d0811 0x17dc5dc4c35874e 0x30de2a18ab29773 0x173261cc575110d) (w 0x1740874c3b84aa 0x29ce06f8a72987b 0x2dc261fc3d707e1 0x12046164b718aba))) (q (q (w 0x310626484f0985b 0x272a621c67b0c81 0x17e45f349cb8bee 0x11f4311842a97cf) (w 0xfb42f5863c988b 0x311e2fc836906da 0x100a48bc2db122d 0x8cc2d84c4987b2)) (q (w 0xf1c04080b89897 0x313e30e89ca989b 0x13ba628c3970b89 0x16542e24c5382b6) (w 0x315e0a88a2098ab 0x31661ec848f0805 0x316e32285430b65 0x227a62ec1510609)))) (q (q (q (w 0xab45e44c5f8cee 0x1574335863c98c3 0x19a2631c5f70c3a 0x17e41f64c658c0e) (w 0x67c14f4c6788a6 0x25f6306897c98d3 0xa42635c42d0c89 0x1d72148c26b0bfe)) (q (w 0x1b8c0cb475d890e 0x31be0fa818698db 0xb3a638c6070545 0xa9c147412b8256) (w 0xa9c0bd829098e7 0x9ac064828e98eb 0xb641804c77854a 0x76c48a8a6a98f3))) (q (q (w 0x100c1a08b8e94d7 0x325c7c6090802 0x8442d04c7b81d2 0x224611d88908b43) (w 0x144a63ec60b0535 0x10741a74c7f8c06 0x182c4814c8186ca 0x320e01981869207)) (q (w 0x140c28382070325 0x321e2648792990b 0x190a644c10b0959 0x35c34c4c8b8cf2) (w 0x39c34d4c8d819e 0xab414c4c8f87ae 0xa0a649c09f1923 0xb7431b478d8f1a))))) (q (q (q (q (w 0x325e2098116992b 0xa1c133801d1765 0x71a64cc3e30506 0x5d603581750492) (w 0x13ca64dc40f0801 0x14dc6434c9d8ada 0x176c2f4863e990f 0xc3c4e08890993f)) (q (w 0x18e2650c5f10bd2 0xe942cf4ca383ce 0x328c1404ca5842e 0xab45de4ca385ba) (w 0x32a61c08338994f 0x171a30dc7390c35 0xa9c4634cab86d2 0x26f630589bc995b))) (q (q (w 0xf924d5c1a51355 0x1d343c34c6b98d6 0x194c59a85850776 0x53c25684ab06ba) (w 0x180c4ae4caf88da 0x1a8c02f495d8b16 0xed40a888989963 0xdcc1964cb3846e)) (q (w 0x19a42f58408996b 0x18442368652996f 0x32ee21b83e69973 0xd1265ec5570c69) (w 0x44a65fc515073a 0x32fc3c94cc180ce 0x330e156830c997f 0x33161bd81f90add)))) (q (q (q (w 0xb8419187290e1d 0x1843518a568e1f 0x33262308640998f 0x2622665c5eb07e9) (w 0xadc18649898192 0x333e30e8cc8999b 0x264a664c5f91991 0x13024c9c06f047a)) (q (w 0x185c2ea4cd1872a 0x33561ae844299a7 0x522613c46d184d 0xe0447d4cd7811e) (w 0x26ae30589aa99b3 0xc1266dc2711381 0x10dc5214cdd829e 0x27c629189f099bf))) (q (q (w 0x118c670c0330659 0x33962b2864299c7 0x339e2b183c30b99 0xf4c2fc840b1405) (w 0x33a630786629407 0x4fc1f785fd041d 0x189c2fa420f87e2 0x19ac4ae4ceb824a)) (q (w 0x2ba63008ae892bb 0x2cfa676c5231341 0x9645754cef8a46 0x28b63018a2c99e3) (w 0x311a49bc5ff126d 0x17dc5b84c4786d6 0x33ce3068be496e3 0x313a621c5fb1885)))))) (q (q (q (q (q (w 0xabc6604c4f8cd6 0x1dbe225876e99eb 0x2c621eec52107b9 0x10ec58d4cf78a46) (w 0x2d963038b6499f3 0x29225c9c6011725 0x19cc1864a498bf6 0x2b2e2968aca99f7)) (q (w 0x229247cc1df11f1 0x180c56a48a58c0e 0x1d4004807695ab 0x97c0eb826080eb) (w 0xf441a883ce80ef 0x145c2f1851a84bf 0xf3e1ae8b4484c3 0x20da1e8c43b1689))) (q (q (w 0xd3a28bc52b0a62 0x138a28dc42f086a 0x227a5a2c4c502c6 0x17ac60b4cfd88b6) (w 0x305e32086430dee 0x2e7267fc0f708c2 0x190c2f583f50066 0x118407b88a70dee)) (q (w 0x27243e54d018bf2 0x34164ce87b49a07 0x4fa683c5231689 0x34263218cc5998a) (w 0x6e2685c16b0509 0x23c2686c19100ae 0x19c46014d0f8cda 0x187c22788a69807)))) (q (q (q (w 0x344e1b986429a23 0x12ea670c37119c1 0x181c5234d15882a 0x1a542be86f29a2f) (w 0x174413382650ca6 0x34662a484dd050a 0x115e223845706ad 0x212268dc66f0c85)) (q (w 0x34763f687c31436 0x347e08780bd15fd 0x726033819d0391 0xff407e833311e5) (w 0x1c1c3af847691e7 0x348e2a384de9a43 0xd3c692c43307c9 0x10ec49283e49a4f))) (q (q (w 0x18dc00d8ad6924b 0x36256bc3e707ca 0x325a694c6890d5e 0x77c0b84d2b856a) (w 0x34be512880c9a5b 0xc22698c5990cd1 0x9b40ed82b30476 0xacc1458173051e)) (q (w 0x2032699c60101e2 0x334425d4d35876a 0x34de22d864499a3 0x34e630284830811) (w 0x34ee1e184590979 0x16c269ec2ab0531 0x319a69fc1ff040e 0x67c46c4d418816))))) (q (q (q (q (w 0x3543ba4d438556 0x16c40f18a849a8b 0x9ac6394d478b56 0x35260a58ba698e7) (w 0x228a6a5c0490801 0x138c27083630a92 0x185c23886529a9b 0x354639b83389a9f)) (q (w 0x354e23884731145 0xd5a323c2650c8d 0x355e1e28d55877e 0x12aa6acc66d1a2d) (w 0x20fa6adc4ad06ba 0x1f0a6aec57b0afe 0x1c243ab4d5f855e 0x8b44514cd599aa))) (q (q (w 0x214c14f422d95f6 0x67c29b85149ac3 0xd8c2ac4d638992 0x58c2628b4509c2) (w 0xa7c0cc81da968b 0x35962f085ed0c42 0x1b6a34ec6890d39 0x4626b3c16f0d2a)) (q (w 0x1b8c0c94d6980de 0x11cc32c4d6b8dde 0xf9c20f861a9adb 0x11b432c461b8baa) (w 0x1d0e2ea87431adf 0x35c6231844f06ad 0x100a6b9c5d30a09 0x35de1ed8d758c1a)))) (q (q (q (w 0xa12689c3711a25 0x7e409f4d7982c6 0x35ee15482a083f3 0x17946bec2ad0539) (w 0x1d4421e4d7f8be6 0x646b34d818e0a 0xc3a6b3c2810506 0xe0c2d54d8383e6)) (q (w 0xa026c2c57b0ca6 0xa9c4954d8782d2 0x362e05e8d289b13 0x363623584670e79) (w 0x24326c7c2030b09 0x243614c88790332 0x277e07782a913bd 0x36461bb836d0971))) (q (q (w 0x358a634c60b18d1 0x11b44274d638c16 0x365602483449b27 0x14526cbc0ed022d) (w 0x3c408b4d998a6a 0x1cf439983389b37 0x367e1a084089b3b 0x45a6d0c3450a39)) (q (w 0x5345e74da381ba 0x2b9657283b8979f 0x6ea6d2c54d1145 0x180c3304da780ba) (w 0x354634c8d509b53 0x13aa6d5c60b0545 0x12f2641c4ed1906 0xf4c6a04dad88aa))))))) (q (q (q (q (q (q (w 0x36be46b84029a83 0x361a6d8c0ed1851 0x36ce6b58d8785ae 0x13826dac2af0531) (w 0x1bd26dbc1e503d6 0x29126dcc2d105ae 0x228a6ddc26504ce 0x6f26dec2d305b6)) (q (w 0x1a7402f4dbf82c2 0x37060a783028d3b 0x18ca6e1c6d70ddd 0x2eca6e2c6130866) (w 0x6fc0d54dc7819e 0x13c1a341bf808e 0x372e2bc88a29b93 0x18d249ec4371279))) (q (q (w 0x1a543734dcd8c22 0x374621889a89b9f 0x228a6e9c0d507d1 0xd1a6eac5490a8e) (w 0x9941404dd7809a 0x11bc2bf86529bb3 0xa1406883209bb7 0x14040dc4ddd9292)) (q (w 0x57c11381bc9bbf 0x33bc1fd8c849bc3 0xc742714de3898a 0xcd44f84de582ca) (w 0x15426f4c1911bcf 0xe041fe4deb85ca 0x37be15e88869bdb 0x28326f8c05d0771)))) (q (q (q (w 0x8140dd4df381a6 0x37de1b284ae9beb 0x37e6309841d0c65 0x12ac256843114ad) (w 0x3f407f86989bf7 0x185416a86349bfb 0x380626e82809bff 0xa82701c35f0ab5)) (q (w 0x7844514e05854e 0xb6c11782fe9c0f 0x382e18a83e89c13 0x110263cc14f18f1) (w 0xd84706c7090eae 0x384615583129c1f 0x16ca709c4171165 0xd742d54e1586ba))) (q (q (w 0x16aa1aec54b0c66 0x18344e14e178a8a 0xb9c17286f29c33 0x38762ee88849c37) (w 0xc4a70fc389069d 0x116c3214e21855a 0x62c2844e238cf6 0x389e22a83ee9c4b)) (q (w 0x4fa714c6750621 0x3ac6954e2b805a 0x38be2e785049c5b 0xb82718c575132a) (w 0x228a719c6930e16 0x10e45c04e3588ce 0x81410485049703 0x38e624b8ad49c6f))))) (q (q (q (q (w 0x1022615c1511855 0x35c3474e3b8092 0x38fe1c485b09c7b 0x1a343988ca90672) (w 0x39061fe80fd01fe 0xce401e80450375 0x39166fe834e9c87 0x16c2723c3811c7d)) (q (w 0x3914724c38d0706 0x15f45264e4b97f2 0x1f14480884f0cb2 0x354a726c2ff1c82) (w 0x110444382d30afa 0x1c1472287510f8a 0xd847268bf91c92 0x8cc17f83e707d2))) (q (q (w 0x393e0a58a209c9b 0x362a728c08d0f2d 0x39561fe8e538086 0x16b41e785491aa5) (w 0xb9417386510b62 0x396605e80d89caf 0x6f272dc34f0d6e 0x390272ec01102ca)) (q (w 0xf9c1f483611c96 0x17542be8a9c9c83 0x1ba406186171a9e 0x1cc439b868d0e0e) (w 0x38fa54ec0431c86 0x2a761fe8a9d1bda 0x1f0c71fc48b1ab1 0x390c39887070866)))) (q (q (q (w 0xff454e87c51c8e 0xc7472083e706c2 0x38247264a9d87d2 0xc7472087c51cae) (w 0x392438287510882 0x2fe41f483610466 0x192423b4e0987ce 0x392438487631c12)) (q (w 0x39043dd8a9d17f2 0xc741f383610466 0x740de470987d2 0xaf40f286f28ec7) (w 0x6ec0de8695040a 0x42407f8303060a 0x3340698a9d820e 0x16ca721c2331c13))) (q (q (w 0xf92723c3d10a96 0x1cb41a78323083a 0x393601c81ba9c97 0x52402582130355) (w 0x386c6b64e5798e2 0x397e1918a0d0e56 0x1c0c16182bf05fd 0x398e33b89be9cc3)) (q (w 0x5b42ea862d19ed 0x1b6c3888e6105c6 0xc1434a82bd1b6e 0x13140838cef0606) (w 0xb1e16384229ccb 0x2c5618b8b1507c9 0x399e41a8b651065 0x26844f883890b0d)))))) (q (q (q (q (q (w 0x1e2457e8cf7035e 0x2402734cb110efa 0x15fc379834f08e2 0x2bf467b81af1342) (w 0x37f434a877d1cd2 0x39ae6f4821d044e 0x1bde33b845b0ded 0x175416181070601)) (q (w 0x1a54379861505a6 0x349a736c0cd01a6 0x1752693c72d0646 0x39842208e6f883e) (w 0x39c66fe86950eb6 0xd3c47983331645 0x57c4d44b239bfa 0x2c8a739c9a1036e))) (q (q (w 0x37a42628e758866 0x395e2458e569cef 0xff473cc3891105 0x12241ab4e7b88e6) (w 0x39aa73ecd151176 0xc741f3836101fa 0x13146f48e7507d2 0xfa418e83e706c2)) (q (w 0x39c607e8e709ceb 0x37f45fc875b0881 0xfa41b083fd1cff 0xd342204e8187ce) (w 0x81431782fe9d07 0x1b8473081970baa 0x3fc26b868d0d2a 0xc7407e81bb037a)))) (q (q (q (w 0x11041a683389cc3 0x6e426e86349d0b 0x1b8437981970c2a 0x3fc17d868d0d2a) (w 0x89c18e80fd021e 0xb0c2ea4e87843a 0x1d6c7428e809d13 0xd8407f8dfd0e6e)) (q (w 0x39c2740c3e707d2 0xf9c1f4836104ee 0xd842d18e751cee 0x13141f4831d07ce) (w 0x39dc7384e8b9bd2 0x37a4745880d0466 0xf9c1b08277098a 0x2042738c3e9063a))) (q (q (w 0x119424583fd1cf2 0x39844ce83c90972 0xc741b0842d1c8a 0x2041ab4e618866) (w 0x2e423f84891cef 0x1e7402983c90972 0x398410d82311d0e 0xc741f3842d1d02)) (q (w 0xf8408283f9082a 0x3902730c3e9100e 0x39c4730880d0466 0x39861f4831d04ee) (w 0xbc42e784c5195d 0xaf417181cf1b6e 0x32be0a78dc1060a 0x12b4738cca907f9))))) (q (q (q (q (w 0xd846578e751b1a 0x43c02e83e7086e 0x1c5c6fe87370d1e 0x3f434a87110d1a) (w 0xfa418e814f01fe 0x3904425851a995f 0xf9c6fe8caf0466 0x3984657c3e9063a)) (q (w 0x122c6014e4184ee 0x390672087ca9807 0x89c10e8e6d1cd5 0x37a458a8e090466) (w 0x390406680d3098a 0x81417182fc9cc3 0x37840dd819703a6 0x2102735c1070212))) (q (q (w 0x19c43324e758dee 0x21242c58e798916 0x20ba37bce750dee 0x1bdc419883512ba) (w 0x6e40ad86ef1202 0x154273ac0c90212 0x3a0670d84731b1e 0x1bba37bc6f71ccd)) (q (w 0x56c37b4e679d02 0x399c06481090372 0x1b840cb8e7508ca 0x1a3c34686950f12) (w 0x168c06680d30d32 0x382407f821d044e 0x135416986348def 0x39b437781b90b9e)))) (q (q (q (w 0x1a3c34686e1032e 0x334069810901fe 0x2d4a733c21d044e 0x399c37b4b538866) (w 0x399c42246f79c12 0x20c4423848b1ab2 0x2a745ac82331202 0x33406980ff0d2a)) (q (w 0x21146ac88469c13 0x2d641198e811062 0x1e2438686e11cd6 0x3784347868d0d2a) (w 0x119408480ff1bfa 0x1bdc70480cd01a6 0x1bde13b8e411cc2 0x3340698e671539))) (q (q (w 0x1bde7208e610dee 0x12ac1c0842f0e79 0x356625683fd1ab6 0x363428d83cf095d) (w 0x37f43478d5908d6 0x1bdc1e7c14f01fe 0x1bde72080cd01a6 0x28e62fd845b1471)) (q (w 0x18d237bc6f70f95 0x86c5714e098aa6 0x1ffc1528a7b0532 0xa34152880095c7) (w 0x6f4280815b0cb6 0x39f43fe465b8376 0x8d44aa8e689c83 0x17ec13188710cb6)))))))) (q (q (q (q (q (q (q (w 0x29ec0798aa48cb7 0x196c3fb8b27166e 0x1334087815915c6 0x20044d68e408cb7) (w 0x17ec4388a49054a 0x19ec32b8800935b 0x17ec43889ad1c83 0x293c53d49ad899a)) (q (w 0x203c4d687a30fee 0xb0c15d865b00ba 0x107c21985d50e06 0xf841f3842d085e) (w 0x1bdc13b810507f2 0x131458a83fd01fa 0x2544271465b8836 0x254606483e3083e))) (q (q (w 0xb1e2e882c70e05 0x9ac0ad8b6918e1 0x185c5938ae71002 0x17ec4a882c70baa) (w 0x17524a8c0c904ee 0x2b8c2198613058e 0x1b2c32d810912a2 0x37f434686951646)) (q (w 0x9dc2628de5162a 0xb1e07f80fd0dee 0x266c3228abf0ff9 0x196e2fd88010c3a) (w 0x210c365c60b1511 0x17ec32d886712a3 0x42c5688df48cb7 0x26b6256861905d2)))) (q (q (q (w 0x110432d86530cb2 0x200232dc629085a 0x1c0a55fc7f71c7e 0x1bdc32d4ae38586) (w 0x37f43ad83e706c2 0xe041a6868d0e2e 0xfa418e8d510712 0xff416380fd01fe)) (q (w 0x254650c89508cb7 0x2da642086cb0ffd 0x2da444189510fe1 0xc746a883890cb6) (w 0x3f41fe86f707d2 0x65a32dc2c701fe 0x39860dc81bd03fe 0x39840ad80c90df1))) (q (q (w 0x3f4069868d0dc2 0x3fc163865b0212 0x4fc4a38e769ccf 0x112422c83569cd3) (w 0x10b425487f71cd7 0x200457385dd1cd2 0x29c44189510f36 0xdfc1c083890716)) (q (w 0x2da467c8d5100f6 0x39840ad815f1cce 0x1a3434486e10d4a 0x32406981070212) (w 0x3f407f82c70cb6 0x2c8a163c6f707fa 0x37946f482c717f2 0x2afa1c5c4c5162a))))) (q (q (q (q (w 0x1ffa32dc5fb1602 0x2ef442446a596a6 0x39a615282989ccf 0x18dc733ce671065) (w 0xafc32d86a5054a 0x108423885d50e06 0x2c8c34a8467083a 0x2c541c580c9019a)) (q (w 0x9dc2628de91bca 0x39fa1c5c2c70dee 0x1a961f383e906c2 0x11ac73acdfd0a35) (w 0x11cc55f4e7787ce 0x254623989509cfb 0xd8418e87f11c8a 0x39fe1f383e917f2))) (q (q (w 0x1a3437081091cc1 0x3a0606680d301fe 0x3912743c6f70fe1 0x56c58f4e8b88e6) (w 0x56c58f8e869d1b 0xe2c73f80c91d02 0x1f62163c6f7058e 0x146c21987d11886)) (q (w 0x10b418e8dfd1646 0x178407f83e707d2 0x2a2430587d5098a 0x13141998b1518ee) (w 0x2a242eb860b0faa 0xb1c37b87c907fa 0x28ec5f98a588717 0x1bdc3e482a5099a)))) (q (q (q (w 0xe2c1f3842d08ca 0x19ec5244a89858e 0x19f44978a3c962b 0x56c51d842d061a) (w 0x1f5a497c4cd0516 0x1f444b88ad914e2 0x1f64145815b125e 0x119454480c9164e)) (q (w 0x1f241fc82a50716 0x3452163c2c70dee 0x1bde33d838b88b6 0x2f52497c7510881) (w 0x2c7e07f8a8981fa 0x183c3294b2386c2 0x33f263bc64517e7 0x20d44238cfd8cee))) (q (q (w 0x39fe1358c71107a 0x140411982f90cb2 0x6e40de814f0316 0x2f5400a801d1626) (w 0x1d4c39a8e849d03 0x39840a786e10dce 0x2c8c00a801d1626 0x3f41fe86291d02)) (q (w 0x32f2740c36101fe 0x3a1e3b98e858c2a 0x3a3e21987051146 0x2124748c26b18e1) (w 0xbe432c8e8f1d27 0x63c2808233044e 0x6e40de82fb0316 0x2f5400a801d1626)))))) (q (q (q (q (q (w 0x18d274ac3610666 0xd342208e978c2a 0x1cd42ab83390dd6 0x8cc11387530eda) (w 0xbec0ff86e10dce 0x6e473081bd029e 0x2c8c00a801d1626 0xd843f88e811d2a)) (q (w 0x3f41fe83e707d2 0x73c0cb475381fe 0x398469681710376 0x24045ac8a9c9d03) (w 0x3a5607e80ff0d2a 0x73c0f282f105f9 0xbf6696817103a2 0x89c73f8e6d1d25))) (q (q (w 0x6f40c5818f09fe 0x390c74a82fd0372 0x1b6c74087f11ab2 0x1a5434786e10e2e) (w 0x34c08381090d1a 0x3f416382770ea6 0x6f217ec3fd01fe 0x5400e8753958a)) (q (w 0xd8407f80fd17aa 0x3982562c3e707d2 0x14041c4834f0dd2 0x3a6e74687529d33) (w 0xbf456280c90212 0x39f438242fd858e 0x39fc2398704958b 0x11043a88ac50466)))) (q (q (q (w 0x1752562c4a10c52 0x13f615f855109fa 0x8a47478d53057a 0xd3c3688159046a) (w 0x395c40084730c22 0x12843fb87ff04d6 0x62c56284f703fe 0x1c14747892e9cfb)) (q (w 0x1a4c52d82c8925f 0x18d42ab87730d86 0x140c74985d30b9e 0xbe4497838d08e6) (w 0x39f417d8233044e 0x62c25083fb158a 0x740de81b903fe 0xd845448b13002a))) (q (q (w 0xb1c1f48bf901fe 0x2002164c2fd07ce 0x39fc74946c39d22 0x89c2ab86eb1d2e) (w 0x11cc36182fb0466 0x3984370876d0e0e 0x62c58984a10592 0x740de81b903fe)) (q (w 0xf9c1b08a89002a 0xb1c17e8bf901fe 0x5400e875307d2 0xd8407f82c71512) (w 0x3a12164c3e707d2 0x2d64113875385a6 0x62c3618e43153a 0x11041c684730a12))))) (q (q (q (q (w 0x1a3c34c8d8d1c96 0x3a0434487510ef6 0x1a3437086950db6 0x9dc07f80d3019a) (w 0x296e1fd8109083a 0x340ed8cd70111 0xac0fa81210246 0x1ffc09f86f90276)) (q (w 0x186427e83008df3 0x34b45ac81b905ca 0x11dc37c84fd953a 0xd241ac843b086a) (w 0x1194216841d14b6 0x1d7c08380c905fa 0x1b8434a86db1d02 0x34c08480cd0d1a))) (q (q (w 0x9dc16380ff0592 0x1be422d87fe94b7 0x11dc48884fd0fee 0x1d7c08380c908ca) (w 0x1b8434a86db1d02 0x9dc07f81090d1a 0x1be668b880089fb 0xd6c1b184af09f9)) (q (w 0x2c7c1a4834b06b2 0xbf41638a5b07ca 0xb2408380cd01a6 0xb2408480c91d36) (w 0x20f41528bbc858f 0x34b40dd42c9905a 0x132c56942fd8372 0x2f5227ec5b30442)))) (q (q (q (w 0xb1c3e54a5b86c2 0x2a2600a8bd4858f 0x1284562c015021d 0x335e1f483e71cee) (w 0xb82696c1230285 0x58c14382651b6e 0x14044844e438fba 0x2d643818d4f1c97)) (q (w 0xb5c5a24e779202 0x1fba73ec163050e 0x29144854e7f90f2 0xa1c1328e7d05ae) (w 0x390c73b8e7f02c6 0x354426285d504c6 0x1c44220834d083e 0x18c41434e438d2a))) (q (q (w 0x345273bcd4502c6 0x1fac3f786710916 0x23cc1c487091106 0x39dc3ee87e5069e) (w 0xfe41f08e430866 0xd8421680ff020a 0x1df43ad83e707d2 0x1c2607e83fd1bfa)) (q (w 0xa7c30586071085 0xfa43848b229c87 0x38fc3f7470987ce 0x38ca73ec7ed0fca) (w 0x2524143826503c2 0x3a4e4f281b89d0b 0xfa43848015003a 0x19c411987ea8e13))))))) (q (q (q (q (q (q (w 0x179c2f6899f153a 0x1f9474a8e7f0fde 0x1c2406a80d30fba 0x41416380fd0572) (w 0x1fac15d8b828e13 0x86c2ea89e70e06 0x35441878543098a 0x11041a6841f1c46)) (q (w 0x1f943f6867b0d2a 0x3fc6fe875b1cfa 0xf9c1b083fd01fa 0x9941704a9d87d2) (w 0x58c4a4828703d6 0x1c441798a9d1a8a 0x2c8c07f80fd0d2a 0x1f7a54ec3e707d2))) (q (q (w 0x2a745ea8d459cee 0x3f41f383e906c2 0x8241744a9d81fe 0x39fe06a87de9cef) (w 0x19ec1874a9d953a 0xbcc74287e50fda 0x14047304e858436 0x220c1c488a29d2b)) (q (w 0x3a7619988a29d37 0xa8c30586071086 0x98c13282dd1d36 0x10cc3ef8949050e) (w 0x6f40c581ff1d0a 0xfa41b0801d0372 0x2a74069805b07ce 0x1c2616383fd0e12)))) (q (q (q (w 0x1c243528d4507cd 0x2c8c1f44a9d858e 0x1c0a54eca9d07ce 0x24941a74d458d2a) (w 0x3a1623884730c22 0x2a7654e82c71cfd 0x398274fc2c70fbd 0x1bac1c686e10a06)) (q (w 0x6e40de81ff1146 0x174c13281e11d43 0x6f474f8949050e 0x2fe41b0801d07f6) (w 0x34c02d83e707d2 0x1c263848a9d0002 0x26b632989ad1ad9 0x150c3f5821b0b5d))) (q (q (w 0x19bc68d895d061e 0xe243ee89ad0fde 0x1c5c65787e91952 0x2c8c47987370a36) (w 0x3fc07e8dfd0d1a 0x10bc21683e907fa 0xf9c21b87ed086a 0x351c3748e94935b)) (q (w 0x2aea54ec1b9069e 0x19e43f58a9d0712 0x86c433830f0fde 0x1f9c0de87dd0bee) (w 0xc7400e814f094a 0x1fb44d6805b1626 0x10b42178435086e 0x3fc1fe83e707d2))))) (q (q (q (q (w 0x2c8e1c084ac935b 0x34c0838dfd069e 0x255a657c3fd135a 0x41c5568caf062e) (w 0xd6c5ea4957935a 0xccc28d83e50952 0x1b8436d89571d02 0x4246fe868d0d2a)) (q (w 0x3f44d680d3020e 0x3982084c3fd01fe 0x1b8447983811912 0x58c6fe868d0a36) (w 0xff407f80fd063a 0xf9c21a842f07d2 0x7fc71944a981aa 0x6e40de826503c2))) (q (q (w 0x2c7c00e8949050e 0x12a4544810f029e 0xf9c1f48435086e 0x3f407f810901aa) (w 0x12a60a784ae8213 0x1e624abc66f1a2d 0x12bc3f5814d19e2 0x1f744ab87ed09fa)) (q (w 0xf941ad83630952 0x34c6fe834f0a36 0x11ac23287ef19ae 0xb1c084846708da) (w 0x35466b49ad8e12 0x1c2408489ad155b 0x5a41434109858e 0x107c70f42c785ae)))) (q (q (q (w 0x1c2670d86570cb2 0xb1c6fe89ad8d2a 0x3f41b080d5063a 0x4243e54b1f81fe) (w 0x22c434882a29913 0x19ec320830f0bc2 0x82474d46918bee 0x3a2a657c883109e)) (q (w 0xc745fc83e706c2 0xba2678c0d507d2 0xb6c7044e1f8e3e 0xa74305880a9c13) (w 0x6da745c2a904d6 0x1c245ac819702be 0xce2384c9010dce 0x1a6439980c31612))) (q (q (w 0x18441c4834f0e7a 0x308274ac0431106 0x1eec3e287c30cda 0x19c468a4c218f62) (w 0x3a7e64487b49d37 0x20d2751ce3f1021 0x383c1f34ea59436 0x122c4784ea787d2)) (q (w 0x32754c6030b16 0x1faa755c1a901be 0x3ac51d4ead9896 0x133421682a91d5f) (w 0x3ac61f38e9f0fbe 0x182c14f8a351d55 0x3aae159826b1602 0x1f7c757c2b31d5d)))))) (q (q (q (q (q (w 0xce427d85d49d67 0x3ad61a6841f1a9e 0x1cbc3aa8eb78882 0xc8c06187230e4e) (w 0xff4021836117aa 0x746ef8d9c8e5f 0x220c1c48a0d002a 0xaa447147558866)) (q (w 0x3a7275dc0eb1d73 0x1bbc37681971d6a 0x2d6439a86eb0dc2 0x7fc3f88901044e) (w 0x5400e81bd0372 0x10c1b0872f0006 0x10c1b0875507fa 0x3a8c68e472f87fa))) (q (q (w 0x23623aace7d1d4a 0x18745dc48d98552 0x3a9634b81009d3b 0x1d0275ece610dce) (w 0x107c19c85d50e6a 0x1cbc3aa4ebf869a 0x3b0615488c28eab 0x1f743fc85ff01d6)) (q (w 0x3b160b881b69d87 0xbfc17881cf040a 0x175430a862f16b2 0x1cac38a84c70dba) (w 0xccc06187230e5a 0xd845068bd50646 0xb4c4974ec78086 0x3a5a497c4331146)))) (q (q (q (w 0x1d4c3754ec985a6 0x398437087538eda 0x89c119892f0666 0x740de81b903fe) (w 0x3b0c7638361002a 0x1cbc3aa84330086 0x1ed41fe83e707d2 0xbf2397cc891d62)) (q (w 0x1cb42ea86dd09fe 0x283419180c3083e 0x1d56021836117aa 0xc4c33d867d1089) (w 0x19e444f43138566 0x20b441988311d8f 0x8d41dc43138626 0x1f7a54ec1bd153a))) (q (q (w 0x1d1454e83138626 0x86c2808d4f0e0a 0x1d5400e81bd0372 0xccc0218361085a) (w 0x13ec6a7474587fa 0x2834061841f0baa 0xccc3a280151512 0x1d161fe804306c2)) (q (w 0x1cb436f86dd1d01 0x16aa3aac3230e46 0xe24189822b0ab6 0x1db439a83391952) (w 0x398410d86e10dce 0x10b43aa801d037a 0x20ba189c04306c2 0x2da462185fb1d56))))) (q (q (q (q (w 0x175430787df05e6 0xc8c0618723098e 0x1d1418980151512 0xff40218361085a) (w 0x1d1639583228627 0x3a8c41a476d8db6 0x10b468e8e7d10da 0x377c19c43138626)) (q (w 0x1cf45068733003a 0xff402188830712 0x2c062ff8b00953b 0xb261648ddf81d6) (w 0xb243f28ca70fdd 0x10cc1b08a9d0593 0xb2254ecc890626 0x5450683891106))) (q (q (w 0x1cbc1898433153a 0xfa41b08c890f6a 0xc4e75883fd07ce 0x1ffa397c6991359) (w 0xbe46b649ad9d76 0x228c1c08389095a 0x228a54ec901043a 0x1bba740c333031e)) (q (w 0x35b41738c6d98da 0x6ec7408d9d0712 0x26b44808de1153a 0x10dc21783fd0086) (w 0x2a761138a9c9d57 0x1a8c6db8c5d00bd 0xccc739851b1d02 0x1c2262ec42f098a)))) (q (q (q (w 0xb9c02f86a30d42 0xe242568d6d02a2 0x2a7462e8d9d0702 0xff402189ad1202) (w 0x1f7c7558437085e 0x3472384c31d06c2 0x1c2462ec4371d76 0x1c266448e9f0fbe)) (q (w 0x283436080030201 0x3aae21783610a36 0xc8c3aa8cb10e59 0x1d8e00a87628eab) (w 0xe0425681510eaa 0x10c54e8eab1096 0x2a761fe8361085e 0x10dc54e89ad0fb9))) (q (q (w 0x266c4074a9d8f6a 0x1f7a658c811101a 0x1c243da8a9d18ba 0xe246ce47099912) (w 0x1f0463b8859153b 0x29240c4867903ee 0x13341528b37121e 0x10b43d887c30bf6)) (q (w 0x317621b842f0086 0x26a4739815f1321 0x264626285010b02 0x268432c818f05d1) (w 0x30c2ea86191322 0x367438f8699098a 0x264621780430a36 0x39ce266842d1d5d)))))))))) (q (q (w 0x1d9c2ef81f318ed 0x1fa4305829d0612 0x2644156884b0712 0x1fb4179842d07fa) (w 0x322462e8e73086e 0x177c6be499187fa 0x187433786410bae 0x1ed475787ed0fde)) (w 0x3224266831d1322 0x1c2421b8361085a 0x1323 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,120960775823493),(26,8412530502476195242009),(31,1085469776657350801),(58,92369178460297),(59,1080969475564830864),(79,113260906021007),(82,5476443726140886613743508215889926),(109,3837107435808439205893),(132,6198574430962116272153),(143,698235057715145910666859528210),(148,1126021967399051411),(149,137451504287891),(154,4169432591651031081001),(186,8560068465856640852101),(216,9445872513900345000045),(223,1035925232752582793),(228,8560118005452407775367),(234,220455974060076),(236,9003038031501988372648),(252,130306893258900),(263,990910679573217428),(278,2271852729299684337512623165022254),(294,106115221528721),(303,131956429430928),(304,1071984270166769830),(308,1842004136921817106),(325,101167217803412),(328,1031425481885646996),(330,101167217877125),(332,1507494),(336,16510288053),(355,454899300049461268),(356,7121132332470818832436),(357,9076897086833086128283),(358,563017031214342189),(373,174830805057599),(374,4648867771589467684908),(375,549494684507324453),(382,722988418703555085364703068164),(393,3407702333959340040817175137951764),(423,224306412503116),(430,4612235519711716900941),(435,1153060609204125875),(453,77380587521269540526391448),(456,38387453479846891496267846),(487,29319661241965287080869892),(488,68725181653069),(494,572019281996062790),(501,454914145603756037),(503,990910679573102740),(507,9261364524272049627284),(511,9408812373322977894598),(512,122060287959238),(514,1108004270019068111),(515,3285287),(555,139103322218702),(572,1085481321462112396),(589,9371954918370892693659),(596,436899746759057433),(611,213861857525859),(613,68725651152941),(631,1062977070777794724),(634,131401304367238),(638,2535581007550171765673003395219497),(651,126459138875433),(653,1837521980522930254),(680,69826370846779),(691,633898146676441616215547707565),(696,623995533130310267332200071364),(720,1144046262788145329),(737,9445818464106941382829),(781,2555890648811672126099030318399508),(801,140754468831452),(803,382838957635182617),(813,9334867734201904136256),(818,140754603065566),(819,125355601207437),(833,1148557009576927452),(836,213856219611140),(837,1148555360443678939),(838,216055242866692),(839,218254266122244),(840,9335083949321524617394),(841,213858904293420),(842,222652312633348),(843,3318039),(844,224851335888900),(845,945855437886095507),(846,885524789128048197636),(848,3318025),(849,3350793),(850,307038147467718293178493861892),(851,3285261),(852,3350797),(853,3186959),(854,3318031),(856,3252501),(858,3318037),(859,3350805),(861,3252503),(863,140754468831411),(864,3350807),(865,864790645398552640),(866,3219739),(869,15503728821),(871,3318049),(872,3350817),(874,3219749),(875,3252517),(876,3285285),(878,3350821),(879,3186983),(881,3252519),(882,8744711522236567945300),(884,3350823),(885,216057927548972),(886,1787960941393371154),(887,217707194990636),(888,1769946542883889170),(889,222105241501740),(890,224854020571180),(891,76472860125375243847475352),(892,9445872498503691780160),(893,3285297),(894,1004420927289540672),(895,14429864102),(896,1751932144374407186),(897,1819486138784964626),(898,213861052039244),(899,216060075294796),(900,261364773692803010733786013521105476026409),(903,2515266401832800720248480370884612),(905,3350845),(906,3187007),(911,3350847),(912,12953395335),(914,3219781),(915,3252549),(916,3285317),(917,3318085),(919,21103401209868102256751613842127110148),(921,3252551),(922,3318087),(924,222657145061452),(925,218259904036963),(926,217709342736460),(927,224307217989731),(928,222108194734179),(929,66463915080413077356760863464797716530),(930,1824012829767278596),(933,3285329),(934,3318097),(937,973058653942692927491902128172),(938,141574414324485806585170814824942938406916),(940,3318109),(942,77380661434359820882550991),(945,468412297619251205),(946,3318111),(947,15503655084),(949,37480832969669508069965873),(950,1319609671501783044),(951,9445872508950864920789),(952,54429382639636),(954,3984965149811403989012),(956,3285357),(959,3984965149812410720297),(960,134702322122836),(962,3837377668281373466665),(965,15301681193),(966,18135842856281024290144260),(967,18135842856281025699545094),(968,1044962122311188646),(969,1044962122311188649),(978,73752887702699021316554893),(1061,56631359103055),(1062,101167217844357),(1063,69827377741886),(1064,108313439240333),(1065,1071984270166614182),(1066,572024230469492798),(1067,1153061708313116883),(1068,6788973838407178182757),(1069,15101321420),(1070,1148539965267435730),(1071,69827377725500),(1072,12147908748),(1073,833250047998459944),(1074,495453140528439366),(1075,1148557009576755393),(1076,192970331111500),(1077,1153061709319930076),(1078,1148557007965921461),(1079,9408852909568586088641),(1080,1148557009576796380),(1081,119307280056404),(1082,508967237945262128),(1083,119307280056406),(1084,17114267826),(1085,101715093749800),(1086,101709120864280),(1087,14429913266),(1088,864792295471300672),(1089,69827377872990),(1090,1108009217821393049),(1091,69827377872958),(1092,1153061709319930092),(1093,837769048171552933),(1094,1026943867390058592),(1095,1112523260728615060),(1096,106115355779241),(1097,1153054008711512233),(1098,9335178535359059959949),(1099,1139548161054572653),(1100,5132068673492159736476835082797088),(1101,117108257234996),(1102,84122639433780),(1103,1153060609002873052),(1104,139104663273524),(1105,3320765255823988736044),(1106,9445881505702410076332),(1107,1153060609606779061),(1108,1153060609606975581),(1109,9003024538847128756372),(1110,12349415559),(1111,9445872497405791477908),(1112,9445872510600199151790),(1113,1139529467276443796),(1114,101715093651496),(1115,224851738640390),(1116,1153060609606779091),(1117,140754468872397),(1118,14094074003),(1119,1745043),(1120,12349464745),(1121,134152768102548),(1122,134154714284213),(1123,139102516609205),(1124,73752592523259296777273492),(1125,1108004270018969779),(1126,468430992873914404),(1127,140754468700269),(1128,1139543209829400745),(1129,123709555400902),(1130,69825498669118),(1131,14161477798),(1132,1148517422728528025),(1133,572019281996005438),(1134,1153060609606820021),(1135,17114603662),(1136,118209849475238),(1137,139100570427540),(1138,10268876934),(1139,508942496047562769),(1140,972878685924434053),(1141,1144037465017344142),(1142,201766424133708),(1143,33854018585810625662386222),(1144,9445881522749001547998),(1145,255044061170355068633245335556),(1146,2140029502323630850052),(1147,69827176046639),(1148,563007134804353069),(1149,69825498636358),(1150,16980336855),(1151,936861432166858888),(1152,69825297129531),(1153,9224471042172615540923),(1154,73753182904656193364131925),(1155,139100570427539),(1156,3837377660034230853670),(1157,4169419059958408093734),(1158,140200081981609),(1159,139100570427525),(1160,69827377856604),(1161,76473634987712128990462130),(1162,140204578291884),(1163,563017031214440493),(1164,508960090515308561),(1165,130300517498972),(1166,1818811),(1167,131956697178221),(1168,563017029805154357),(1169,201764276387884),(1170,68727664713805),(1171,135252279673004),(1172,32946549349750620708782124),(1173,134152768102564),(1174,1040433780048076967),(1175,170159794680888893517279396277449465905196),(1176,14765482124),(1177,125350030385157),(1178,106115221495953),(1179,125906430894253),(1180,67623992074260),(1181,563000535318700052),(1182,4612122914324849532953),(1183,15503515688),(1184,554002134774620228),(1185,1130537659036631188),(1186,1126021967399051474),(1187,140202498285778),(1188,382835108740366361),(1189,1062946280693858449),(1190,79172421296209),(1191,120956212355205),(1192,7121258420065910054991),(1193,9335097462319832473764),(1194,69825297104947),(1195,140204712902849),(1196,13826097307),(1197,16778748058),(1198,140204713058535),(1199,314473646348514927369418973228),(1200,8560320698775009263749),(1201,563017031214735452),(1202,238708374114467845),(1203,14765162643),(1204,936845491127328910),(1205,68725651243059),(1206,16510287923),(1207,8892267487367984693388),(1208,9371909852130196578344),(1209,1040437078246555688),(1210,72543814246061062355009672),(1211,936832844864536709),(1212,14765744276),(1213,1153060609204125883),(1214,122060287959253),(1215,4649007398023202455628),(1216,1148553160883421371),(1217,292766963879641105),(1218,14899355783),(1219,15101165767),(1220,990910679572062229),(1221,8302025743849005637831),(1222,1067415241476603952),(1223,486445941139071012),(1224,228687032583579410103363809479331731111977),(1225,936844941103145105),(1226,572024230469492830),(1227,120957890101393),(1228,118761685827731),(1229,1148557009375428789),(1230,79167588868105),(1231,1153061709118619873),(1232,495453140528439334),(1233,1148553161084747969),(1234,101167217672229),(1235,1144046262788087982),(1236,38387490413869084560539692),(1237,1071984270167023791),(1238,864790644526121024),(1239,563017031214735420),(1240,4612194982366663966756),(1241,118759605084293),(1242,101167217803417),(1243,1071953480082833553),(1244,1130537659238097044),(1245,9445872477612232319044),(1246,127005942497455),(1247,1153060609606975713),(1248,16778748082),(1249,1108009218291196117),(1250,101167217582213),(1251,14765482132),(1252,15435898921),(1253,1153060609606951141),(1254,8855473099851636269140),(1255,9076843046387410083975),(1256,1163359),(1257,572025879736934494),(1258,604184865318294815096062640276),(1259,73752924623199418436657316),(1260,131956697014313),(1261,127005942497415),(1262,14899601553),(1263,1031423832416788613),(1264,106115355836561),(1265,15503655093),(1266,1507367),(1267,4685981960860727042096),(1268,1148555360443547759),(1269,1080943079768596521),(1270,14899675311),(1271,120957353230469),(1272,56631627399206),(1273,76473561092595009954095198),(1274,1026941675615436981),(1275,17114267829),(1276,1148550411634352305),(1277,9298239956233342033961),(1278,1157494381789184064),(1279,131951059410985),(1280,4685981958661636407334),(1281,1139534415213011092),(1282,1108007568621101235),(1283,9076870068535266418886),(1284,8855301925678172479529),(1285,9445881518900375175340),(1286,3689754181594427990020),(1287,37783101318059662709923844),(1288,16106987561),(1289,9445881516150925017260),(1290,9261364533069014925476),(1291,9445881518899099713708),(1292,17114341557),(1293,17114243225),(1294,1148557008301686965),(1295,8855473082259450224692),(1296,508942496181780497),(1297,1080989266974941236),(1298,15301746793),(1299,1080989269122424916),(1300,131956831232101),(1301,9408924972107674493094),(1302,1148550411634622633),(1303,454896551270432809),(1304,9003002017000365129797),(1305,4612194980714644938793),(1306,1098979476296319109),(1307,1747442840008957956),(1308,9335079445719279796372),(1309,8412706190696794882196),(1310,4612172464368527310884),(1311,508960089911697440),(1312,1108003719927611487),(1313,563000534983155732),(1314,31131979875570177766735876),(1315,1153061709319946462),(1316,77380587534779237883355304),(1317,105559626096665),(1318,4575067281746565644332),(1319,106115355779217),(1320,50583239401497),(1321,102266259513485),(1322,5152341178370925285344435263357094),(1323,1837530776884428881),(1324,12147925126),(1325,3689767687441614946308),(1326,123315119582654135588864081),(1327,76473413554718501061853329),(1328,4169459613798752714829),(1329,1130538760897487046),(1330,119860458823823),(1331,47280208003076),(1332,567488191557648428),(1333,140199880671404),(1334,200664764760108),(1335,508942496047636512),(1336,1148550411030372533),(1337,968373436022988947),(1338,14429888659),(1339,73752887702699019370561684),(1340,33853944789827131569438764),(1341,12953493680),(1342,14905536726140107472942),(1343,141304224292990),(1344,4575211414528975290444),(1345,981896878684758151),(1346,37480722248671019093557292),(1347,123315119582646988293447712),(1348,3689691126247949672454),(1349,14429986997),(1350,549499084701474866),(1351,9999917124),(1352,16510238759),(1353,8412584593505983438980),(1354,140204712845505),(1355,53332421550148),(1356,572010485097603104),(1357,727940178934465571109608914950),(1358,4095636601008636354566),(1359,17181450421),(1360,140754603188439),(1361,1148557009375445207),(1362,1026918033095172228),(1363,134153372082340),(1364,14831755284),(1365,68725651243067),(1366,3579096240098713706521),(1367,122604070322238),(1368,15053047628335000698926),(1369,139105000063189),(1370,1139529467276443829),(1371,9445872513900345139405),(1372,34155991781788153232621605),(1373,5132053810958649943599370195419216),(1374,307042983687456031321362907180),(1375,1139516267297505344),(1376,15090008677071349866542),(1377,792728651904909447),(1378,310765968152494085),(1379,8265141262350884061336),(1380,4169450606599095320655),(1381,563012082607079492),(1382,563003285440167968),(1383,572025879736918076),(1384,69825296998447),(1385,37782916774043436552929324),(1386,77078319285472674971369664),(1387,2535603285634474526175348142522374),(1388,37783101295547713162223652),(1389,175375997321260),(1390,4648867771589669011500),(1391,9003038049645876388008),(1392,8188084243),(1393,1819488887564034066),(1394,3542180230654153293840),(1395,134152566636692),(1396,990910129817288885),(1397,140203907358896),(1398,138003609223383),(1399,1643869942170574854),(1400,37480832969667857997201452),(1401,378330957410779140),(1402,37480832969667857997201457),(1403,33852284393686771224117264),(1404,3984965149810598518789),(1405,4132476041012858945552),(1406,13429788193594314162225),(1407,3099395315889445421062),(1408,125907034874004),(1409,3099287203109908037636),(1410,9408979023553701462238),(1411,3837377657284981891077),(1412,67077122334770),(1413,549499084701319205),(1414,57181517660167),(1415,2324523968508660645906),(1416,468430992873758767),(1417,382828510462550021),(1418,626466576952146184164456439976),(1419,134154714259620),(1420,486445941273698340),(1421,55531511914573),(1422,14942367147398458343440),(1423,172880225806060309890126654625873379368985),(1424,68725651284027),(1425,436900846203625504),(1426,3837386691975785865248),(1427,139101174407316),(1428,1153061708514517214),(1429,1459212464192790532),(1430,1135029716073300092),(1431,77380661380308928101482672),(1432,486445941273698372),(1433,140753663172753),(1434,572024229395554336),(1435,139101174407332),(1436,1513271053555212304),(1437,563003286044188704),(1438,468429892825489444),(1439,57181517684743),(1440,9003002018100078477460),(1441,141304359002224),(1442,7383104138712711144528213442920489),(1443,4612176966318350024741),(1444,1153060609204125822),(1445,14967038078),(1446,572025876515348512),(1447,4612172464368527114300),(1448,572024229395554366),(1449,68725584339004),(1450,108312969494662),(1451,499935295987638304),(1452,1819489987478298665),(1453,571992890025566240),(1454,9076883579334148505775),(1455,995413179688255574),(1456,140202699604172),(1457,14295769269),(1458,140204713058526),(1459,1108007568553976006),(1460,1135006620222013504),(1461,314465183056012789434441646124),(1462,14905473675745324285998),(1463,73752887684684622807072900),(1464,1153060609002873019),(1465,4686036002406786629717),(1466,3984965149812410654761),(1467,633902378211985201893505482950),(1468,1824027674583752780),(1469,1783495277937418316),(1470,122610177990860),(1471,4612194982366664065072),(1472,563003284902903825),(1473,132504104681649),(1474,68725986992196),(1475,1427703210793713745),(1476,68726725247067),(1477,562985690770808864),(1478,139101979443340),(1479,1040453574210543748),(1480,120960037585041),(1481,117110337872050),(1482,792713258406576263),(1483,1026922432013565992),(1484,31435871794158843363450912),(1485,132503634845865),(1486,130307430326404),(1487,1468220762757849127),(1488,1643868844672458756),(1489,33853944789819434383802372),(1490,277331515718272872864387997757),(1491,292766964148076561),(1492,1107986675349708969),(1493,10773389459995748507652),(1494,5172623582530499508263138301018150),(1495,563017030878896181),(1496,33853944789819433645621292),(1497,13195347542020),(1498,139103321989304),(1499,9335065929974743072916),(1500,9445872513900143747292),(1501,10402971780),(1502,140202833617080),(1503,1044961020786016365),(1504,1080989266169634856),(1505,12349464711),(1506,140204712665272),(1507,1148557009711120577),(1508,139104395731128),(1509,689131017068421252),(1510,120956547858565),(1511,508960090381033489),(1512,74357424381469331744678022),(1513,8855513613009849483408),(1514,3689691126247949647876),(1515,77078097798414408218697862),(1516,9335178535359664062637),(1517,572019282331623472),(1518,959367887847833748),(1519,572025878663045180),(1520,9003074085041173471396),(1521,101165338599557),(1522,1108004270019092678),(1523,140204712829121),(1524,1076457625304793192),(1525,50583239565337),(1526,6087988553658181394524),(1527,1153060608667295957),(1528,14899536007),(1529,137997233012830),(1530,508966138433806372),(1531,563000535318634528),(1532,52232909922324),(1533,1153054008711487657),(1534,4612194980714980483113),(1535,9003002018649834406021),(1536,16040837295),(1537,1148550411231920273),(1538,292763116058812448),(1539,14899863727),(1540,9445881521099398504670),(1541,1153061708514468047),(1542,1040450275608510662),(1543,77078097838972647616594086),(1544,1153060609606852828),(1545,9408979025751919263937),(1546,1031430429688012948),(1547,633901773675247879289155526804),(1548,15101190319),(1549,140754603065569),(1550,140754603090127),(1551,14647165178680061501444),(1552,5608377720136916172824),(1553,9335065929974743187604),(1554,9335178535359664062669),(1555,4685909894469454929945),(1556,828755250437587089),(1557,436884902143926289),(1558,1013428677844263047),(1559,118761551241352),(1560,508960090515251217),(1561,9076798001593970188423),(1562,114905475432540),(1563,139104999874669),(1564,572025879736934462),(1565,77380144848956864553558185),(1566,184665178586120209),(1567,9003002018649833898131),(1568,9003056070092773687460),(1569,9335178524913699397813),(1570,9408852908469007302810),(1571,9445872495206566863053),(1572,1108007568822436055),(1573,4169459613797343305769),(1574,1085480221950484616),(1575,140204713058533),(1576,77380144848956864620781744),(1577,1062977070777794597),(1578,77380144848956864486310063),(1579,508960088569397265),(1580,135254628827351),(1581,626473226745130295440045637680),(1583,1139543212245655772),(1584,139104395731097),(1585,1148557009375502556),(1586,140204511707358),(1587,9335065929974743187652),(1588,127005942497449),(1589,9335178535360132718660),(1590,3763397025106856566790),(1591,810740302977540228),(1592,17114218662),(1593,134152566677652),(1594,125906229469332),(1595,76473561164703732423573598),(1596,4612122903329531928601),(1597,84122639941766),(1598,127005942497446),(1599,9408911461862038323398),(1600,1837528577726980174),(1601,604186074354943536044875022504),(1602,88859885128367218314510342),(1603,127008962560169),(1604,756661917842055193),(1605,1139543212715376833),(1606,1842018980395655174),(1607,117110136324243),(1608,12953370777),(1609,927847636379238543),(1610,563017029805056045),(1611,8265105231902718238868),(1612,28110661563314022130057222),(1613,1013431976379072665),(1614,73752924623204367514050724),(1615,140754468831459),(1616,140752723648681),(1617,563000534513369133),(1618,131957436235919),(1619,140202833617049),(1620,1468229559052197894),(1621,72846562344937562689806512),(1622,139102516584617),(1623,314474552378742798596153229356),(1624,990891432280555632),(1625,626473226744648405331644784657),(1626,130306356584580),(1627,9408947493956988100806),(1628,572025879535558743),(1629,68725986992148),(1630,901258132033129809412350246956),(1631,609136625549358436971187585158),(1632,828755250437587079),(1633,17181450393),(1634,1080994217999433876),(1635,2292152472784079615701248995540996),(1636,140754468946133),(1637,9261364524271848161428),(1638,140750441750681),(1639,1153061709319930069),(1640,1153045214430691535),(1641,69825565777970),(1642,37480131907821365780660300),(1643,3579096240098713477140),(1644,572010484829134927),(1645,2048187),(1646,436884902009765913),(1647,4612122914324513988628),(1648,121510263562405),(1649,1139532215988297893),(1650,1153060609002799277),(1651,77380587593332632860598448),(1652,1153061708849987707),(1653,5152356035465265054677792481231003),(1654,60480052568102),(1655,6913040391),(1656,38387121442957164687040537),(1657,118761685950662),(1658,92919001415815),(1659,59380540940324),(1660,68726255427661),(1661,140203907358904),(1662,139104396026081),(1663,9445872510600803426485),(1664,1153060608130326709),(1665,15436415081),(1666,83572547723273),(1667,463926291520200745),(1668,9445872508401713119380),(1669,454892702778163205),(1670,3837386660635610390535),(1671,9408979023553500029150),(1672,140754468692149),(1673,140754468577477),(1674,77379554490089514397761688),(1675,140754603188446),(1676,21103786615272209530562675806100832260),(1677,1148557009039884481),(1678,1134976383651840024),(1679,25390246427772384673071110),(1680,4649011904371877331020),(1681,4169432590551519699012),(1682,68725584339012),(1683,123315045737117300424278020),(1684,1918569481602930360324),(1685,67707742059745419619147924),(1686,1532046),(1687,16107995241),(1688,9408965512754148130991),(1689,959372835650085017),(1690,131947905556497),(1691,1139548161054703841),(1692,1148541614467727558),(1693,1153054010859307213),(1694,12953395366),(1695,508963937866604583),(1696,1139534415213011140),(1697,1148544911525953705),(1698,2140056527769685770244),(1699,2515298598550983041090666382344268),(1700,292766964148019217),(1701,999917878961578119),(1702,2292169807269803029477903456124964),(1703,69826371084375),(1704,3763487110841554223108),(1705,38386900045993434027507756),(1706,1013429776953213073),(1707,123709689569425),(1708,14610258207224705490976),(1709,53332622811168),(1710,1080990362929848399),(1711,1135008822265348120),(1712,9076870068535266050214),(1713,130857387729065),(1714,1139548706783461545),(1715,247606143699950350403966746630),(1716,972878685924434065),(1717,2140029502325107515398),(1718,572017631654699070),(1719,572017632325853246),(1720,16980353230),(1721,495453140528029734),(1722,122060287959250),(1723,122060287959187),(1724,454892702778335252),(1725,16510263449),(1726,135252883685529),(1727,14161551513),(1728,3542193746401240399948),(1729,140753394737325),(1730,4686022496006420889679),(1731,454899300049502253),(1732,134152566677668),(1733,234200376172134404),(1734,1783478785128718412),(1735,13503521126143398363185),(1736,1067476821644869837),(1737,572025878663061566),(1738,117661570228361),(1739,118761551495321),(1740,74357830308926942525276326),(1741,972894629849899161),(1742,3763541157889266212870),(1743,9076838537839242788999),(1744,609138438938087858917432672390),(1745,118759605084307),(1746,309519165997544756920166334510),(1747,3837138962656239230993),(1748,1153061709118554343),(1749,15503605926),(1750,1153045214564884688),(1751,9076798002144061358246),(1752,959367887042322577),(1753,2048684319705305776743618332385286),(1754,11342758041),(1755,468429893160902701),(1756,1842007985816510510),(1757,31131795439656287464644612),(1758,37782252628212986168188974),(1759,3837161484502867968005),(1760,436884902143983641),(1761,161082346160172),(1762,68726725238869),(1763,3136185196506423279620),(1764,126457663250599),(1765,279808000370424894123485380652),(1766,69827377856572),(1767,162179173105668),(1768,2576175538225075449395465706487852),(1769,46733808017433),(1770,34156176249234388490338350),(1771,126457663250575),(1772,32989308690468),(1773,572024229798355023),(1774,97925795604661681705484313),(1775,125907034874009),(1776,3837377666631099293704),(1777,88859885128368869260058664),(1778,3837377684775725506565),(1779,463926292795146247),(1780,463926292795170823),(1781,69826370871355),(1782,51682885640271),(1783,572025879535263803),(1784,831924723608170158328480210953),(1785,247615211824315199223886979093),(1786,3837206520499544596488),(1787,490945691066671136),(1788,68726725271643),(1789,15053106176229332729888),(1790,224855966556164),(1791,68726724976693),(1792,4021845109568224796722),(1793,13429788191944442781740),(1794,16510263465),(1795,27203708975711765798461486),(1796,563017030409134125),(1797,13221142548),(1798,4575224926977527496780),(1799,4575224926977527496773),(1800,140750441808041),(1801,76472823195857749519040660),(1802,4169450606598961078320),(1803,4612194985665400447056),(1804,123709958054101),(1805,1819524072808636460),(1806,1108020213608800409),(1807,1842007436194955310),(1808,140750441808025),(1809,139104060448961),(1810,752161617890566214),(1811,1013428677709955220),(1812,1148541612991119536),(1813,120959500714117),(1814,8265105231902517043353),(1815,554003234286264358),(1816,4685981958661636603942),(1817,4575080794195117850668),(1818,240189082819664412155060797484),(1819,468430992672546863),(1820,77078319285472674971312320),(1821,9076798001593969614983),(1822,14647097629632178044934),(1823,17114833121),(1824,636377956317296868540453224510),(1825,828760199112147046),(1826,3320805789321354485764),(1827,4612194982365590298672),(1828,508963938873499696),(1829,274854124593148583168899940393),(1830,468400752277372935),(1831,508942496181723153),(1832,756683361539653648),(1833,319784162456412164),(1834,3468379727613890043908),(1835,1148544363917623464),(1836,1243022086067363844),(1837,27203708975706815714205700),(1838,3837377657284981858309),(1839,21103725745757153064187735750503399428),(1840,88859885123832280323784710),(1841,1139548161054744801),(1842,141574580498240449484360008040911739174916),(1843,9298028309041223008352),(1844,12953493670),(1845,15101305038),(1846,2535543862396230688257512636063750),(1847,53882311630898),(1848,12027736554903505084422),(1850,29319882611912369523335172),(1851,1432205708694642746),(1852,140203907727585),(1853,69827377684559),(1854,810717210481524788),(1855,98961750958101),(1856,2089311044680134223620899460161575),(1857,12839492374438441771084),(1858,15053115190025522962517),(1859,960679253549839124742575448108),(1860,67076786479163),(1861,12147957862),(1862,106115019997221),(1863,20771459311631038019889377604188618796),(1864,17114243238),(1865,828719508792573960),(1866,314474552637015237723513479172),(1867,68726724984891),(1868,18445148034966666791827868406056550406),(1869,631422266118210474853545967768),(1870,9445881522748665929948),(1871,756688307261988949),(1872,1159772156797833466235783947336243416435589126),(1873,16980385918),(1874,222652715384838),(1875,4575224925327924510740),(1876,9445881522748665946337),(1877,247617327739678956301198753798),(1878,594265624577617304826616905769),(1879,8412706195644597207193),(1881,8412706195643724668980),(1882,807175292440344976820114178054),(1883,473727223370947634273994358835967628296198),(1884,139100368871572),(1885,16980025497),(1886,257522357292554427049088974854),(1887,30831298167872583754989574),(1888,134152566546580),(1889,864775247806070836),(1890,5922721126019523290836145675747332),(1891,1139543212245614785),(1892,68726725025851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283442587670f7d 0x317400a8e9298bb 0xa9459b893702b6 0x24de3d887bd0f86) (w 0x19e40f981fd04b9 0x31dc186830905d2 0x194c05085fb058a 0x1c543aa8b691ada)) (q (w 0x2834391884b0712 0xff417980430646 0x1c5610d830884bb 0x1d5600a801d037a) (w 0x97649b82b304ba 0x1fa463b856b0ecd 0xff4506884b0712 0xab43aa87e70bee))) (q (q (w 0x97649b825d0fda 0x1d562168ddf1d5d 0x1fbc3f3861d1825 0x9743da87550fda) (w 0x10b464487091322 0xc4c21b842f06c2 0x38c212ec3e707d2 0x26b43d9431393ca)) (q (w 0x24de1c48c768e13 0x1c244c8ceaf0f69 0x2cde0d48518935b 0x36a609c5e10539) (w 0x640de40db8022 0x3a945ac4c5d8022 0x10c05e8c5d1adb 0x1fc44808ddf9766)))) (q (q (q (w 0x10c12e80bd1912 0x18c0284e7387fa 0x19b446e4ea5811a 0x3b2e13588d89d63) (w 0x30863148ebb1841 0x2122748ce910f89 0x37944974ecd9d96 0x9ac721833309fe)) (q (w 0x3b3421d818b0552 0x89c0c58c211d22 0x31740dc821d0466 0xff472a80110032) (w 0x2034601879c925f 0x8c41198811100e 0x1fc42168e5518ba 0x300e12e8c891ce6))) (q (q (w 0x220a610cebb0f89 0x1f0c21d84331d32 0x3aba721c1b90086 0xacc1844e739602) (w 0x86c5938e431d23 0x3954008801918ba 0x300c12e80c91912 0x16aa601c3fd04ee)) (q (w 0x2eca721c3810712 0x3b361fe8e998086 0x394a10fc21f0ddd 0x394e1f283fd0036) (w 0x9dc767c25d1912 0xb5c1434c039806 0xbd44aa4ed182ba 0x741428287037a))))) (q (q (q (q (w 0x35c6e34ed3802a 0xd84769872e9dab 0x377a397c3e91da2 0x1f7448080bd0086) (w 0xff46018c8904ba 0x5740f082869bbf 0x3b5e30b834e9da7 0x283276cc1e30379)) (q (w 0x3b6e19985751a9e 0x196430b83891c19 0x1d1470d4edd8cae 0x5743f887459dba) (w 0x3b34133828502c6 0xfa41b0862907fa 0x58c5ea4edf87ce 0x1b8c4ca8e609dc3))) (q (q (w 0x7fc62f86ef0ffa 0x1fe42e8826503c2 0xa1c0de81b90fee 0xc7400a872f050a) (w 0x10b476f800302c2 0xff402183e707d2 0xff40218dc69dbf 0x3b5476f4dc781ae)) (q (w 0xff40218c891bbe 0x300e60187de9bbf 0x1dd414381eb0ab1 0x17dc1b34edf82c6) (w 0x17b46be46918d22 0x3b9633d8cc29dc7 0x1962630cc611071 0x35c5d94ee78afa)))) (q (q (q (w 0x377c7728e9e9dd3 0xa141338ecc9dd7 0x3bb61f48163063a 0x13243b3856b09e5) (w 0x2f244188edb105e 0xc541fe815b02c2 0xab41f383e906c2 0x3bb441685f70f76)) (q (w 0x99c5448e929db7 0xab47768edb050a 0xd843dd83fd0086 0x3bac6e383e707d2) (w 0x377e6448ddf1806 0xd841fe87450ffd 0x32ba3a2c3e707d2 0x1d14749c43305aa))) (q (q (w 0x57476682670506 0xd841fe816102c6 0x32ba3a2c3e707d2 0x1cbc3ff843305ba) (w 0xa14143826704ca 0xd841fe80430e8a 0x203a3a2c3e707d2 0xff413382831d26)) (q (w 0x32be1f383e906c2 0x3984280888305c1 0x1bbc34986e30e16 0x6f413281ff1da6) (w 0x5414282870372 0xfa41fe804302c2 0xa140ae8cae9d27 0xbcc7498ecd04ce)))))) (q (q (q (q (q (w 0xff40218ed50e8a 0x32be04680508e8b 0x32246ef87451805 0x1c2638487dc8e8b) (w 0x194c57183890e71 0x3982571c5d112aa 0x1af438384071096 0x1b8c7304c038d72)) (q (w 0x377e0dc86ef1d02 0x2a5c21a8c030201 0x4400d801907ca 0x2f41fe80431caa) (w 0x300e3a28c8904ba 0x195a76dc84b1419 0x3672775c619057a 0x1c3a777c435085e))) (q (q (w 0x3bac77783891cbe 0x3b3413382831db6 0xff4021816102ba 0x3bb421a842f07d2) (w 0x3b3272fc3e7086e 0xa14133872f1d26 0xff402183e71cbe 0x1cbe1fe80431daa)) (q (w 0x300a72fc3891aa1 0x1cbe3a28c890e5e 0x1d163f68e730f85 0x16ba601c8711061) (w 0x16be11081bb040e 0x14d42c584c918fd 0x20b471f883c9d27 0x3bb61e183569d9b)))) (q (q (q (w 0x5845d94ef1877a 0x35b40de4ef38086 0xa141328e99002a 0x35f26b6c0431de6) (w 0x5847704d7d8c0e 0x18c41704e9986c2 0x1c345ea87751b6e 0xf9c1f483610d1e)) (q (w 0x174c14383fd0086 0xb82386c28504ca 0x1a4c6ef870b0866 0x6e40de8ed303fe) (w 0xa1c132870d002a 0xd846b68e99050a 0xff402183e707d2 0x16b460188468e1b))) (q (q (w 0x150c2ae8ebf09f6 0x10b476685f709e6 0x107c2ea84c3062a 0xb640b1815b101e) (w 0x1ca41914c03843a 0x3a661b084410eae 0x3b8637787270645 0xb4416c8e991806)) (q (w 0x300e0ae816306c2 0x1c3e1b084330e1d 0x131a779c7390e81 0xc8c50687230666) (w 0xd8474c862f0baa 0x17c1db80aa9d33 0x3882055c1bb0b5a 0x219c3e288351c82))))) (q (q (q (q (w 0x203c55f8ecd0bee 0x55c2ad80ab0436 0x1dec3a4808b00f6 0x1aac35186a90da2) (w 0x1c8c396872b0e4e 0x3afc19184fb09fe 0x1c3c2ea81d3057a 0x3a641a6841f0866)) (q (w 0x5746018361085a 0x99c142828302c6 0xf9c1f4870d0006 0x322412e83fd0086) (w 0x884377408b8e5e 0xd942ad40ab8456 0x10ec219873c876f 0x87e114821e89ff))) (q (q (w 0x201a114c45b1059 0x329c3fc46a988b6 0x6e2355c82d0f7a 0x1bbc10f81ff0d3a) (w 0xb546ec421f8d1e 0xa6415687b08e1b 0xd24741470f9432 0x300e05382388e93)) (q (w 0x3766522821f036d 0x3ba20f6c55503d9 0x10c04580bd1912 0x2f45d9455587fa) (w 0x3a0e1fe80431c83 0x6c1f2892f0fbd 0x22c3978c891d06 0x16ac11c492f8aaa)))) (q (q (q (w 0x29e0d984d5014e 0x1ed416484cd1d65 0x6c1f2842d0fe2 0x22c3978c891d06) (w 0xfa2045c92f0aaa 0x18e211cc3e714b6 0x131c3a142c986c6 0x1c8c39482d105ee)) (q (w 0xe241918283095a 0xc133884b0702 0xff40218d6d1d56 0x13561f18435085e) (w 0x15565ea8a891b7d 0xb042ea8edb0e81 0x1cac0ae871305c2 0xc8c14182850e5a))) (q (q (w 0x377a160c00304ce 0xa140dc826503fe 0x2a242aa81611da6 0xf8c26a82c117aa) (w 0x10d421783fd0086 0xb046e383e88583 0x1fe463087bc8583 0x2f541ad84a689ab)) (q (w 0xf9c1f280bd01ae 0x22c1fe80430582 0xd6c69342c19912 0x129c06b8c8d0702) (w 0xb0421b83e707ca 0xb0604583fd0086 0x1f9c3f68c630fd5 0x6f41198cb10fde))))))) (q (q (q (q (q (q (w 0x322472a80110032 0x22c21b842d0e5e 0x30822aac2c104ba 0x1c3c3f7472990da) (w 0x62c38487450e52 0x395400880190372 0xb0412e80c91912 0x22c21b842d0aaa)) (q (w 0xb0476745558e5e 0x272c3f542c18aaa 0x32a469f8ede8aab 0x87c39b877d1212) (w 0x1a6434a8dd90de6 0xc740f5826704ca 0xa141438435086e 0x58c1f383e90eea))) (q (q (w 0x87e1fe80431b8e 0xd5a387ccc30f89 0x87c045472988c6 0x2bf210fc2c11912) (w 0x1d0e0ff804315de 0x26b43a28d1b0fdd 0x150c3a182330e12 0x379457c81b9098a)) (q (w 0x395400880191cba 0x1cbc644842d086a 0x32416084cd0116 0x1c261fe821f04ba) (w 0x3952397c2b30515 0x322438483e5063a 0xb0610f825d0582 0x322416084371ca5)))) (q (q (q (w 0x22e10f825d0116 0x345c336866b1061 0x9765b28838843f 0x4941d28c2506ad) (w 0x181c0a381490cd2 0x97630e825d0bee 0x162c638804b0355 0x198c33285ed0b26)) (q (w 0x11945b242c18c0e 0x5241d286688e13 0x1d1623183570e87 0x187412e8607089e) (w 0xb040a4425d88ca 0x22c12e880e8583 0x21b630f835684bb 0x974408492f877a))) (q (q (w 0x11ac3ac874884bb 0x2cf42ac8af10ef6 0xf9c3ba8bf91da2 0x119468b455982c6) (w 0x296e043813e935b 0xe940ed835708c6 0x4940918ca50b32 0x181c0a381490cd2)) (q (w 0x324232861d0e12 0x2bbe01c81b88e13 0x22c2ac8709101d 0x2bbe0208aee95e3) (w 0x97612e8af11021 0x552578c0d71419 0x386c17f83010462 0x12f257ec15d04fe))))) (q (q (q (q (w 0x20243548bb9125e 0xd64610c8070cee 0x3082578caf1184b 0x38341ac808b08ca) (w 0x3a9c2328af107ca 0x22c236847108e6 0x2bc6407880d04ba 0x2c6e1a78b3d1635)) (q (w 0x2bbc06b80cf0d32 0x11cc57881630ab2 0x976045825d08e2 0x1ff22acc89f09a9) (w 0x1f044238831194e 0x3086387880095e3 0x26b4630c2c11089 0x32c623289fd1842))) (q (q (w 0x346e33b86790fed 0x3b943fe45598ab2 0x1564693c7c11062 0xef464981488ab3) (w 0x20cc33e84bd0792 0x15643ff87c3108a 0x24ba2acc3e7085a 0x135425e8bb90786)) (q (w 0x20b476387f689ab 0x327c27944d589aa 0xd3c6468aef02b6 0x135411485f70aba) (w 0x10b41f28c25062a 0x8a66938d1b09aa 0x20cc26ac67d1985 0x8a43ff87c3108a)))) (q (q (q (w 0x11b423884730ab2 0x1dda114c4651962 0x99c76f85598d1e 0xfa41428b3d063a) (w 0x3182497c16307ce 0x11944fe8c210e12 0x8a40b18aef125e 0x1c26644808b04ba)) (q (w 0x1c2423884731635 0x58c577892f191a 0x22c644825d0452 0x16cc24f8e0c8453) (w 0x2fe47688361150a 0x8cc72483e707d2 0x1c261b185b284bb 0xd9470a492f86b6))) (q (q (w 0x38fc3e24b1b9c1a 0x309668b88349843 0xac6374c619d46 0x17a4649c4f318df) (w 0x327e2fb8645027e 0x225e2b988970b59 0x20d430e86070cd2 0x32c676685f71d46)) (q (w 0x116c41a86070e89 0x106c6308cb10c76 0x1c1a31dc23308ca 0x18ec23b875f125e) (w 0x2c6a31dc2331c92 0x203a3a2ce49083a 0x8cc3a283e50c76 0x295c384834e8c77)))))) (q (q (q (q (q (w 0x16cc1b18a848e13 0x57413f83050946 0x39243848c8d15de 0x1c26233825d0466) (w 0x3234182827f15dd 0x1c241f2851b0942 0x1c2612e82331c92 0xd8c54282d705fd)) (q (w 0x392462585b30ca2 0x2bf4577492f8466 0xd3c39c86d1191a 0xf94238892f06b6) (w 0x97438487450c76 0x22c64482331c92 0x255c3fc425d8452 0x1c2630e8c110c77))) (q (q (w 0x24be0db82790ba9 0x1c2257ec67b1069 0x2afc612870f08b6 0x1f0c65388328e13) (w 0x20f2387c8490ffe 0x19b43fb46ab8d56 0x2bf44004b1b8cde 0x1c3c3848afd9636)) (q (w 0x1874632470988ca 0x16cc0ae8a848e1f 0xc240c5821b036e 0x1f1440082ad0532) (w 0x351c2b984650e1e 0x181c77186689637 0x2c6c42487ff0f86 0x10d424f8d470ae6)))) (q (q (q (w 0x118c64f4b1b88ca 0xe940ed83570ad6 0x5240928123042e 0x304631d870f028e) (w 0x31860c580530375 0xc2414c81130436 0x30443e28801055a 0xab464b4c1188ca)) (q (w 0xc5460887ff0f86 0x2c6c1f383e50192 0x1c2424e846b08ce 0x22c64483f907c2) (w 0x1c2612e822904ee 0x11b423884731d4d 0x283258dc7090116 0x304606b847308e2))) (q (q (w 0xab4710867b192d 0x32c637b87ba993f 0x16cc64fc21b193d 0xf84608835b06c6) (w 0x1d12608c0c907f2 0x32c460883e5193e 0xf8458d80c90fe2 0x9742328c8907f2)) (q (w 0x8a4384808b08da 0x13cc0f983088e13 0x6ea58dc3e9062a 0x44c029806913f6) (w 0x340c18b1b0192 0x1d9c14e85df04e6 0x84c0d584c90c16 0xa640a4818b0096))))) (q (q (q (q (w 0x1ffc3e1883b055a 0x1194644825d0e12 0x8a611485a30116 0xa1418e82671765) (w 0x2bbc76a816307d2 0x3224114825d82c6 0x1c261338bd48453 0x63c23b89a90a11)) (q (w 0x1c1c451873b0ebe 0x1cb419149fb8e7a 0x131c0c785089637 0x2c6c37a83230e46) (w 0x3a642ea89fb071a 0xa0c0ae82d50c5e 0x10ec21b8709050a 0x1c261f48bf907ce))) (q (q (w 0x1c9c3bd80ab1979 0x1040dd83230e56 0x174413282790072 0x1d0213ccaef02ba) (w 0x14244fdc3230e56 0x28342ea838d0082 0x9e4141862f1d32 0xf9c21d84370e12)) (q (w 0x3a8213cc3e917f2 0x99416e81ff1bbe 0xa1c0dc81bd0ba6 0x40b08015050a) (w 0xfa45fc843b04f2 0x2bbc5d9427987ce 0x2c6e06780d70e13 0x3662608c27904fa)))) (q (q (q (w 0x327e30184c90b16 0x18e265ec6070cc5 0x3b5413c4d2784fe 0x2ac2ab86389adb) (w 0x131c3bd85d50c2a 0xc8c391872b0e4e 0xe402081bb0a12 0x35c6908387071a)) (q (w 0x2bbc13f815d07c6 0x9fc42f8b530592 0x30441f18d6d15de 0x3224045822904f2) (w 0x18e41b18a0c8593 0x9fc164846b08ce 0x35c1f18d6d15de 0x3224045822904f2))) (q (q (w 0x8741198e8e8593 0x386c23b44c78876 0x1c1c3af84c705fe 0x10ec20e84370e72) (w 0x5541788300898f 0x1bcc0ea86cf0e36 0x155c39d877682ab 0x185474b85d51adb)) (q (w 0x1424118821d02aa 0x312c01c80410376 0xe1c1c1838d08e6 0x131e21d8437098e) (w 0x155c0c883351401 0x18442ea86350e76 0x1c1c3bd875f08ee 0x107421b84ff0e72)))))))) (q (q (q (q (q (q (q (w 0x35b431a41918876 0x19cc65e477b8baa 0x19c465e4a018fee 0x2bc43bd860f1402) (w 0x47e175811e9403 0x1cec38c86c70dde 0x16ac110862b0baa 0x20440dd85091402)) (q (w 0xe3423980390082 0x131c0c883870706 0x2c6c0ae827f1daa 0xf9421b841d0876) (w 0x9e40678c110592 0x8a404584651912 0x1eea0c8cc8904ba 0x2bf461242299a2a))) (q (q (w 0x119423584731066 0x1043b682fc84bb 0x1eea13cc0010072 0x345c3f742c99436) (w 0x1cee00d8a0c898f 0x1ed2500c5e909d5 0x322440787df1d76 0x286c4004afd8322)) (q (w 0x19bc2634b1b8f66 0x13aa263c7ef0fba 0xacc1864c118a6a 0x35b62b581869913) (w 0x30426ccc2330b65 0x18a457e4c118992 0x79454d4dbf835a 0x6b40c882789537)))) (q (q (q (w 0x6b4084801b1c82 0x10401c82fc9bb3 0x1d7c36a8e411bbf 0xd2c1b1891108ee) (w 0x22c0848dd90692 0xf8c0d68afd0322 0x1b646ef475f8036 0x1400080d90d66)) (q (w 0x4400c8ebc8db3 0x376636c8e410006 0x37626efcec30f65 0x37660d681090322) (w 0xb02644c6751911 0x1f743f787eb0ce6 0x56c10d81b69c2b 0x39a2710c28b0612))) (q (q (w 0x377c1528e210316 0xd8c27e81ad1c2a 0x10dc5c2873b06b6 0x32423281910212) (w 0x22c233846d08d6 0x13f60d68afd035a 0x19940a482c11949 0x1f943ee87ef0cea)) (q (w 0x3856538883095fb 0x2bf43558b011bbd 0x2bf633e8a9e8d57 0xa3a580c67d0619) (w 0x39cc3de826b0bfe 0x10b43ef87f1054a 0x1844492873b07ca 0x424355847108e6))))) (q (q (q (q (w 0x6b404584650322 0x13f46ec84f70192 0x20d227ecdbf101e 0x6da164c7e50592) (w 0x2a9c10d815b13ca 0x1d543de85ff14f6 0x2f32355c1ad054a 0x76c006830903e2)) (q (w 0x84c09181210096 0xab414c81470292 0xf9c21686ab0f62 0x13f423281910212) (w 0x7c60d6808b0fe2 0x396227ecaef1c81 0x13f40b886db0d6a 0x1cec1b1863905b6))) (q (q (w 0x119c23581910212 0x7c40d684370116 0xf943af8b850036 0x4240c88d8a89fb) (w 0x1d4c35c46ab835a 0x87411382330202 0x1aac0018c5d0db7 0x64427e843b0db2)) (q (w 0x13f60f881ad0212 0x1aae31789fb0ba9 0x1aac284818f1dc1 0xe1c1c68bb30186) (w 0xb6c16982791a42 0x87411881548d57 0x6dc3b6817082ab 0x1b641028c6c8db3)))) (q (q (q (w 0x1dec30a815505fe 0x173c5d1863482ab 0xc8a0aac1550a06 0xbfc17887170e4a) (w 0x5540e881cf044e 0xe346258bb30186 0x9e469083870706 0xfa408481910d56)) (q (w 0x10ec65d808b17f2 0x6b40f884fd07ce 0x5436d81bc82ab 0xfa413c8003003a) (w 0x7c427e83e70876 0x7c60d681090322 0x7c40aa84731419 0x10ec0458bf907d2))) (q (q (w 0x5560d684fd07ce 0x7c61f3873b07c9 0x5560aa8dbf101d 0x151413cc9a51479) (w 0x1fdc70a883489fb 0x36dc16f46ab8fca 0x13745778d8a8db3 0x6b408481910c72)) (q (w 0x1b6e0aa83e5063a 0x1c4431986150db1 0x2bbc35a84d709ba 0x1b6c05e8e4101b2) (w 0xc740d681910212 0x1b661f3815507ca 0x1eec3f28eaf0fed 0x1d4e20e8d208e77)))))) (q (q (q (q (q (w 0x1ec0ab81d31805 0x1a9c37d86cd0e02 0x1abc35986b1168e 0xe406c8aef0376) (w 0xe3c05e8e410082 0x15142a987530706 0x1bac38c811e8eab 0x398437086e30d8a)) (q (w 0x36c2e984c503fe 0x4400c8e5d1bca 0x154c3aa80030002 0x22c20e8b4f0c56) (w 0x6440aa84370876 0x1b641f181ad0212 0x29c0208e4c823f 0x1ec16f815703a6))) (q (q (w 0x1b341c1838f071a 0x1c1435386fb0e22 0x1abc35986b50d62 0x57c05e80d91a52) (w 0x18c457c84df09ca 0x10ec045841d023e 0x4240c88155086e 0x1ee36c83e3035a)) (q (w 0x29e1038205110d 0x47e30888f7036e 0x646f284c51cc1 0x4606c80010022) (w 0x3a1437486b7017a 0x6440aa808b00f6 0x2a3203dc1ad0212 0x254458d41578c56)))) (q (q (q (w 0x1f7c57e8b1a85bf 0x30c0ab85ab15e2 0x22c3a98383071a 0x1cec03d83e90876) (w 0x133436c842d086e 0x5540d681090322 0x6b4690808a8c57 0x1fbc1568e288d4f)) (q (w 0xb7c10d87b10fba 0x10401c8de90376 0x107431586a71766 0xfa418e843b0116) (w 0x10b421b873b00f6 0x4240c884cd0db2 0x2b8216fc155035a 0x37bc379462b898a))) (q (q (w 0x6dc11a88f91b1e 0x47c730819700be 0x55c2ea863509ae 0x1844002862b0186) (w 0x9a2315c7390f0e 0x13742ea8635057e 0x18ac34c8aef09ae 0x184474286e90d46)) (q (w 0xfa418e82df08e6 0x1b6420e843b00f6 0x6b408481910116 0xc7472d407b82aa) (w 0x11ac2338b851976 0x33e408481910116 0x3932134c1ad02aa 0x1ad43498b59031a))))) (q (q (q (q (w 0x2f406c8d290d5e 0x2c8436d831d05b6 0x64408483e707ca 0x8a20c6c1ad02aa) (w 0xb7e3e287c10ce2 0x1fbc3f586710581 0xb2443282df1d16 0xe1c1c1838d1c2e)) (q (w 0x4241fc83e10ea6 0x33e404584650322 0x6342168269035a 0x42134c15500f6) (w 0x18d2008c6b10dc6 0x47c06181571b7a 0x135c570411f8c22 0x33e42398611023e))) (q (q (w 0x6b4045841d02aa 0x47c05e83e8823f 0x47e03d8269031a 0x175431a82d30dd9) (w 0x1a3c57784d709ba 0x47c00883e9063a 0x9a423986110e7a 0x644045818d083a)) (q (w 0x1ec0aa8cf90212 0x174431a4011835a 0x47e05e83e680f7 0x131c5778e8d1635) (w 0x11b46c68d1d0d1e 0x196c73e418d88ca 0x2da20c6c18d1a3a 0x1ffa134c7df164e)))) (q (q (q (w 0x9a43ee87b31d72 0x11cc39e868f1bd2 0xc5c08f818d08e2 0x4240c8808b063a) (w 0x3240088155035a 0x1fb208fc3e507ce 0x13344c8418d898e 0x47c216810902aa)) (q (w 0x6b40c887df035a 0x8cc44b411f8fe2 0x187430387c10cd2 0x17ec23287c516ca) (w 0xdec0fc856e84d3 0xb0609f899b0c8a 0xc5c6c686b11cb1 0x6441f383e5063a))) (q (q (w 0x6b404581550212 0x9a675d8268898f 0x19a433585731d59 0x1fbc303861d1a2e) (w 0x131c216849f04d2 0x11940c881091a3a 0x22c236811f0022 0x64468e411f835a)) (q (w 0x9a60d680110212 0x694122858f136d 0x1ec451c87ba898f 0xf9c064880f099a) (w 0x644008811f02aa 0x203a315c1ad0212 0x18ac008865b9d76 0x18ae0d681910fbe))))))) (q (q (q (q (q (q (w 0x1eec3e28a1d0f85 0x3aec13446a78f62 0x47c315842d0d4e 0x6b408481910022) (w 0x47c00881911cfa 0x444074269835a 0xc5c5478a388d4f 0x4243dd84cd1c1a)) (q (w 0x107408f801102aa 0x6b404584730c56 0x1a9c75d86a704d2 0x460d681910fbe) (w 0x22e30e85fb0581 0x28643d9410981d6 0xf9418b8e44823f 0x29c441f415587d6))) (q (q (w 0x7940b641918ff6 0x9a62a28ad90c72 0x47c233846b02a9 0x47c0aa87c4823f) (w 0xb2208fc46708d6 0x21f43d987c5177a 0xe3443242c184ee 0xf9418b8d21070e)) (q (w 0x18ae4b986c28593 0x64431582b11779 0x385c0c8c2770d56 0xe0c1c6801116d2) (w 0xb241f283171a42 0x74c0c9462b88ca 0xcd434a8d450dce 0x1a9e26288650a0a)))) (q (q (q (w 0x74c1038de71a89 0x37f43c486a70b0e 0x17541f583e7017e 0x17520e9c4c50022) (w 0x38422c3c4c50d4e 0x9dc0e946a784aa 0x19d44b1883283a7 0x258c3ff46ab8cca)) (q (w 0x2fc2c385730d56 0x442ea83eb07ce 0x74e13b81d3098a 0x258c3ff82b11ccd) (w 0xd3421081d30322 0x64623280110c56 0x15141f380c904f1 0x20041558afd108e))) (q (q (w 0xb040c88849106a 0x47e08f8e9f0022 0x64633a86731061 0x1f0456c85451a4d) (w 0x21f465d830d0ce6 0x74e00887c30f62 0x9e615586731125 0x9a2160c0d50fd6)) (q (w 0x2e1418b8d8d0dae 0x35406982c10fda 0x3a7c00881d319ae 0x2ab43d941d3823e) (w 0x74e08f81d30fba 0x32f418886251121 0xb063dd887d0cea 0x1f941f5c2ab1779))))) (q (q (q (q (w 0x4416083e701aa 0x74c08f84651d3e 0x1f745f587b283a7 0x1fbc5f587c48583) (w 0x47c16081d30b0f 0xc34339880c823f 0x2b64693826883a7 0x363436b880f0a8a)) (q (w 0x74c1f2831d062e 0x414008887d0022 0xc320e9c3e7023e 0xe0c56441918322) (w 0x9a62a28df91a42 0x6441f28317101e 0xadc3e5419183a6 0x47c0c8801103a7))) (q (q (w 0x20e208fc8110fe2 0x28320c8c0c9182a 0x80c569462b947e 0x283c72385ab0996) (w 0x18ac251801b141a 0x119c23582770c57 0x2752355cb850036 0x1abe0bd853b0bfe)) (q (w 0xac43558cfb0321 0x305441d41919d3e 0xf9c74f80c90322 0x32435788468323) (w 0x2e1465d86ab062a 0x47c0c88849107a 0x20b20c8ce9f0562 0x3241588bbd182a)))) (q (q (q (w 0x305441e46ab9d3e 0x47c35586af8192 0x6461f381911d3e 0x91c448891519b5) (w 0x3a7c355c3090476 0x1faa358c01110fa 0x1fb45c282790c56 0x119c35880d301aa)) (q (w 0x285a315ce9f08d6 0x70c12384f10bae 0xc3c650823b038a 0xc543dd8675061a) (w 0x3a7c2c387bd07ca 0x6442c3862b08ca 0x2efc2d646b1823e 0x15cc10d81c50386))) (q (q (w 0x1fac1868665061e 0x19d41f2831504f2 0x1ac406a87e50fce 0x3a7c08f84650c56) (w 0x13b20c8c1910b0e 0x70e29d81770ac2 0x325a0c8c19107cd 0x16ec27541c5893a)) (q (w 0x175c2f18aeb0b6e 0x119433989a30cca 0x391c5064279862a 0x21f418445b78036) (w 0x11ac23385b70436 0x16de00883e707ca 0x1f5c2db8ca70fa1 0x1f643e983e504f2)))))) (q (q (q (q (q (w 0x41408f80110fb6 0x2474448411f8322 0x119415b82798612 0x13ba08fc191023e) (w 0x64629d81770ac2 0x198a08fc11f0fe1 0x16de30388790bda 0x21e46148bd70291)) (q (w 0x11da2ddc60719ea 0x1ed2315c3490696 0x1ac6235846702aa 0x1ace1f086f70fc9) (w 0x1acc35ac2b11789 0x1ace74f846507f2 0xf8435980d51961 0x1ac41f3846507f2))) (q (q (w 0x224418446b1823e 0x324147826d0d67 0x161c2fd83e70562 0x1ac674f811f0d62) (w 0x1994187854317d1 0x1f9c2fb85550c7e 0x11943da80d50d6a 0xf9c337861d1d3e)) (q (w 0xf9a2aac11f0d62 0x1ac42aa85870d5e 0xadc5e245559d3e 0x1ac600887ca8d5f) (w 0x204408f85550d5e 0x16d4684411f8fe2 0x190c2eb85f71a1e 0x155625e861d0c82)))) (q (q (q (w 0x1efa2dac5d7111d 0x32343de86b599de 0x2b543ef86c581aa 0x37f43d846cd85e6) (w 0x1b6e5fb86f28db3 0x283237dc4a90f69 0x19a42b9880b1342 0xa6c2ec818b033e)) (q (w 0x1bec1ad826b18e6 0x119c23584650b6a 0xf9c1f2801b0192 0x2ea448a47119d3e) (w 0x283426686cd0bda 0xd6c1a786070036 0x28b436286d88e77 0x644362c6cd0bd2))) (q (q (w 0xc541ad834f0e76 0x1bec17986870036 0xf94233846b08ca 0x1c4424e8e9f07ce) (w 0x1b6e59086da8d9b 0x1b12388c2a71d3d 0xbcc343801b08ca 0x1b142668a0c8d8b)) (q (w 0x119c235835b069e 0xf9c74f83e50036 0x1bec366849d0e22 0x1b365868c848d8b) (w 0x3241fc83e1192d 0x1b1437dc49d07ce 0x13740b7473b823e 0xa0465186d70ea7))))) (q (q (q (q (w 0x18dc1b185d11b1a 0x1f643e382d90c72 0xc1410083008eab 0x18e236dc2d90db6) (w 0x9dc45a475f85b2 0x1dec15787548ef7 0x6c00886c50e76 0x1b1608f83e707ca)) (q (w 0x1cee1fc83e11a55 0x16da3c3c5d10501 0x1c422dbc6c508ca 0x24843d847118552) (w 0xd6c1a7488f8f86 0xf9400d84a91bfa 0x34ac3e244a987ce 0xf8438885b70fb6))) (q (q (w 0x32424e801107f2 0x11ac23384a907ce 0x5443d64893823e 0x21243f786db1852) (w 0x12a406485b70f8a 0x224c3aa846b08ce 0x47c1f283e70036 0x181c67446db8022)) (q (w 0x11943e2888f0d8a 0x47c23584670952 0xd8c3af46c59126 0x1b6c42487ef0e72) (w 0x1d5436282af0b6e 0xf9c1f2801b1126 0x47c008846b08ce 0x1b1629b8c408b6f)))) (q (q (q (w 0x1b6e16882d70de5 0xc8c16488791085 0x16dc6fe8c690e5a 0x9ac1f383e50036) (w 0x16ac41c42c98e22 0x229433486710ae6 0x183c303828b02e6 0xd8c492883d105a)) (q (w 0x1ed4164831706b6 0x16dc2328e9f18ea 0x9ac1f283e70192 0x286c3ed42c98e22) (w 0xa5445247558022 0x36405d8cf5001a 0x41413582770192 0x1adc403880d0ce2))) (q (q (w 0x16dc2328387069e 0xb243aa83e50036 0xf9c064871109fa 0x62c4f8880a8177) (w 0x9ac05d8c6911b2 0x204438882c90eaa 0x2ec50d883c8177 0xf9c064875518ea)) (q (w 0x17fc40440bb8592 0x32405d8317051e 0x1c4413583e507ce 0x175407f8d448177) (w 0xf9400d8b2109a6 0xa561f380cd04ee 0x1ed414a88791079 0x324388828f0bfe))))))))) (q (q (q (q (q (q (q (q (w 0x204214ac26b07ce 0x10846fc82951436 0x1f9205dc11f0176 0x380214ac7bb01aa) (w 0x1ec42e8875f05b2 0x28ac15142c9911e 0x21943f587e9033e 0xe1c1c1838d1c2e)) (q (w 0xc5c16480d51a42 0x47c1f383e50b6e 0x2ec2c386071d3e 0x13bc29b87be8593) (w 0xe1c1c6815b0a06 0xb6469085430502 0x1ef42e885cf0ebe 0xc542db888f0f62))) (q (q (w 0x3a7c05d811f07ca 0x3fc5ea44fd8592 0xf9400d84fd019a 0x18aa164c2c907ce) (w 0xd8c3af86d90ed2 0xf9400d85b70592 0xb2605d811f07ce 0xb242108e7f111d)) (q (w 0xb2605d811f07ce 0x1374210c7870c6d 0x1f7c3af82d909fb 0x11942dd87ee8b6f) (w 0xabc1f380c90176 0x5ba164c2c90d62 0x174465182810eda 0x1d7c16c83630c6e)))) (q (q (q (w 0x6c05d85b70592 0x47c00883e707ca 0x2ec4fb88488177 0x357c2dd42c98e22) (w 0xf9c06480d50f86 0x1f6442482c90fda 0x2ee23280110176 0xb2623584670951)) (q (w 0x2ec30e8eb1100d 0x204408f87b50592 0x14ec2ae84ee8953 0x18ae06488e28b6f) (w 0x187475880c90e75 0x12a435880bb1022 0x32940a444a987ce 0x1f0406a87ea8db3))) (q (q (w 0x1fc040856e8e77 0x34c23aac13f0c8a 0x21c1ab48938c06 0x4ec091812503b6) (w 0x224c2cb8d71027e 0xabc2dd48938c3a 0x345c33587d7112f 0x1f1c45a85ba914b)) (q (w 0xd5c03e8b8c91b3 0x13d61d284f5001a 0x49427a80371da9 0x52433480c90242) (w 0x181c30e8465028e 0xf9c06487b511b2 0xb2623280110592 0xa54336845b0aa9))))) (q (q (q (q (w 0x1f422aac3e70192 0x3242328011112e 0xb242aa83e71c7e 0x12a405d811f08ca) (w 0x71615781c4823f 0x44c09d806d1775 0x116c2aaccf50593 0xf9c06481c5106a)) (q (w 0x47c3ed8587055e 0xfe41f080bb0952 0x34c6fe40bb8022 0x340ce829a823f) (w 0x181c1358907121e 0x12a638889f6838b 0x161e2ff817b0d89 0x3292254c4a90fbd))) (q (q (w 0x10dc40348d9833e 0x243e45688e491f3 0x23e405d4921912e 0x224c35a8d4691f3) (w 0x19ac33487c10ae6 0x32343e18d170c3a 0x127c23280c901aa 0x10d4235851b0c0e)) (q (w 0x1ad625480bb083a 0x89414282651a99 0x16ac2d884dd09a6 0x15cc3d987c11a8e) (w 0x345c334866f0cd6 0xfa466b87c30c3a 0x1ad4303846b08ca 0x2ec20e849f086a)))) (q (q (q (w 0xbec3a246b58952 0x9740878287043e 0x1a947068015003a 0xd84419841d08ca) (w 0x1ad43dd829507d2 0x23e425482770176 0x9762dd87d8843f 0x9745e285bb0f91)) (q (w 0x824178429590f6 0x288418285b1057a 0x357c12e45bb846e 0x186a12ec1050fb2) (w 0x1a3c133828305a2 0x186e1f4831d098a 0x4ec03f812303b5 0x1c8400646b5827e))) (q (q (w 0x323a2c7d90ffe 0x2f143e48893915a 0xa5406e80e90e8a 0x9cc63d429590f6) (w 0x357c43c825d115a 0x13d212ec1050fb2 0x16ec09081251ca2 0x229409d81490cd2)) (q (w 0x10b444b861d0c0e 0xa5438f84a1093e 0x2ec235851b04ba 0x4423288f9043e) (w 0x2342dd879689eb 0x345c33581490fae 0x236433445bb801a 0x1d1633582990292)))))) (q (q (q (q (q (w 0xabc30e86071a2e 0x37407485bb114b 0x128424f825d09ea 0x146c00882950e3e) (w 0x23e410f80bb08d6 0x1d14612429588ca 0x119415786070c3a 0x20cc00887d1043e)) (q (w 0xfa210fc8f9052a 0x11dc1b08769191a 0x2ef214ac41d1a42 0x13ba23bc7b310fa) (w 0x56c43c8c710382 0x18c4141828704c6 0x9a42d587f90a86 0xe341c183eb0ffa))) (q (q (w 0x3a6c24e841d1a42 0x11dc06a83e9062a 0x119400883f907c2 0x3a7c10f84a9085a) (w 0x2e20e0c0bb0876 0xd5c043806b1aae 0x23404981db001a 0x1e540918121024a)) (q (w 0x8dc0a481470436 0x127423282df1c92 0x1b4c0b7408786fe 0x18d434484dd03ce) (w 0xa0c14385d1003a 0x35407f80fd1ba6 0xb6404382698022 0xfe41f08d210382)))) (q (q (q (w 0x1274254841d085a 0x2ec21d8e9f043e 0x2a40f082e0810f 0x1c4c368815904ca) (w 0x1d6c0878285050e 0x1d2400a801d002e 0xa541f48383071e 0x2ec06a86a50002)) (q (w 0x2a610f849d0952 0x82a0accc210f85 0xb5c36f8693032a 0x99428182fb05ee) (w 0xe1c1c7838d0ea2 0x43c1428771050e 0x740008e0d0882 0x2a43528361002a))) (q (q (w 0x21c0ac80d507d2 0x12a405d841d0022 0x1eca043c21f093a 0x236433240a987d6) (w 0x1ffc33a8d3d11be 0x2ec4ab8abe8177 0x1f2205dc49d1d36 0x21ec4908159994e)) (q (w 0x87c043801108ca 0x11940648896832b 0xa0c13188788383 0x443e582af0382) (w 0x65425482d9010e 0x65471f825c832b 0x87c04384650022 0x17fc0bd8d88810f))))) (q (q (q (q (w 0x21e0438810832b 0x1aca0e0c2ab0619 0x5ec3aa420b8246 0x17ec147828b0bda) (w 0xa5650c8880843f 0x6c0218a511765 0x2f41f283fd0956 0x350c2cf42df87ce)) (q (w 0xe842ef823b04aa 0x19bc5e388670616 0x6343ee87ed0c0e 0x10dc2168e9f13ee) (w 0xaac3ee418d85be 0x3a7c0c6838f8e22 0x37f456283e8831b 0x1c440e24477823e))) (q (q (w 0x71674f87b10f86 0x11dc25683810a35 0xff40e2814f0953 0x21c16f8437031a) (w 0x35443e86aa831b 0x71674f80111976 0x21f416fcbc50f85 0x4416081c517d6)) (q (w 0xb7c3d941c584ee 0x1fec00e88f28583 0xa64131819f1292 0x3fc1f486ab1102) (w 0x10bc74f82c101aa 0x6340e28435086e 0xaac3f841c5810e 0x71674f81c50583)))) (q (q (q (w 0xff40218ed507cd 0x53c2548bea85bf 0x6340e283fd0f6a 0x177c4e0418d810e) (w 0x12a672983e6838b 0xed43cd44f5820a 0x342098da28b77 0x1aae15b86fa8d4b)) (q (w 0x1aac21b86af101d 0x2d82355c18d0d62 0x1aac3f846af8922 0xb7e16f84a88d57) (w 0xfe43ec8e2d0fd9 0x24c5b081488953 0x4940ed8cb30f2e 0x15a40fc87d70246))) (q (q (w 0x424322866b0276 0x1f1c2fd88a701d6 0x127471641098c3a 0x127425481090fbe) (w 0xb7c2168011086e 0x6343558087020a 0x1e62084c3e107f2 0x10dc40744a9811a)) (q (w 0x634082808705be 0x1b460a889188d67 0x35641c0861b1b39 0x1e744048151095a) (w 0x20346b4866b1d3a 0xf846e382af0826 0x10c082849d07f2 0x10dc217842d07fa))))))) (q (q (q (q (q (q (w 0x1aac16f8109086a 0x1acc0c68105010e 0xabc6b441098d62 0xfe41f084130f3a) (w 0x1b44358818d093a 0x42604386ab0212 0xa520c6c3eb0fb9 0x6343f2429584d6)) (q (w 0x17b44cf418d852a 0xe3c084818c852b 0x2ef43e4418d9d3e 0xb7e00888630fa2) (w 0xfe41f08bbd1c59 0xb7c00888630fe2 0x1f9216fc109031a 0x218c16f87dd177a))) (q (q (w 0x6360848011031a 0x1d042a682251cd9 0xe2470b85ab0b62 0x1a54479834f0702) (w 0xff402180d31bfa 0xe2470b42df81fa 0x23cc39b834f1952 0xff4021831d1bfa)) (q (w 0x15364fb87de871f 0xb7a30dc6130845 0x2fdc37782251c8e 0x1b1c08e861b14a2) (w 0xff402180d30d1e 0x186e07e83e71642 0x1f9c2ea84c50fd1 0x19940c8860f0b16)))) (q (q (q (w 0x1fac3388a0b133e 0x186c06983151a8a 0x10c1f383e51642 0x186e24580fd07fa) (w 0x43c006814b0951 0xe3c11c8a89001e 0x4843f582df07d2 0x10cc0a481471d36)) (q (w 0x122c30d842d0876 0x1f9407e86071cfa 0xff402187110f62 0x21c1fc83e10a9a) (w 0x63674f818d0212 0x1ac4075842d0aa9 0xb7e27a80110ef6 0x1f7a1c7c2730019))) (q (q (w 0x636043818d05be 0x20b216fc2d904d1 0x201a254c82f190e 0x239464b44f58212) (w 0x186e0828ed48aab 0x7431a84dd0471 0xa1c1f485d104ce 0xb6430d86ab8506)) (q (w 0x354054461b8086 0xa1431782ee8153 0x7474c462f8506 0x18be14182850c5e) (w 0x18bc13182c110f1 0xfa41f381090866 0x63427a8e9f0152 0xfe424580ba8213))))) (q (q (q (q (w 0xf841f3842d0212 0x63427a8e9f0152 0x1aaa054c08707fa 0x10c16c82df1daa) (w 0x42606a8ed48177 0x38fc40742c18086 0x13d405483fd0176 0x1fc2054c087031a)) (q (w 0x2a4008815907d6 0x122c12e40bb89ea 0xff430d80111d46 0x2ec27a80a9010e) (w 0x146a043c811031a 0x2a60a784ab08ee 0x76a05dc26b18d1 0x17c43c94159938e))) (q (q (w 0xe041a7418d98d2 0x12b454c8d5b1bfa 0x976236810701a6 0x5cc04485ed1129) (w 0xa2c09f828f043e 0x3a1210fc84d0bf6 0x47c74242df9bfa 0x11de105813a87d7)) (q (w 0x224a27ac5b50541 0x1ac427a80e301e6 0xac43f844f58fbe 0x13d635884f50fbe) (w 0xc241bc82530111 0x5e41058477026e 0x31ca09bc28b02e6 0xac409b41738bf6)))) (q (q (q (w 0x175427d8740826f 0x3bac74b82c302ae 0x7020abc6110ca6 0x67c0df420b8cf6) (w 0x36d418481130332 0x3340698698837f 0x175405f87028587 0x2834590891109a6)) (q (w 0x1ce4308801b07c6 0x137c00c8baa817f 0x1ef43df84c509c6 0x87c33b89ba8033) (w 0x5cc3e1421f88b6 0x186e471884089a7 0x238c41d462f8176 0x1ace0ef83048d57))) (q (q (w 0x3a1405f86dd0031 0x249423984710022 0xfac043861109ea 0x1c4405d8c75010e) (w 0x48c44540198d62 0x2fe4f6813b0516 0x119400c83e7085a 0x1bc200cc6b10e22)) (q (w 0x192c2ea8301057e 0x219426286e10ca2 0x41c355861b1bc6 0x3f438883fb0022) (w 0x2ec00c84d31d4e 0x1ac427a871118ea 0x21c239847108da 0x296438888ac8033)))))) (q (q (q (q (q (w 0x195200cc6b10032 0x406c42bf8afa 0x1b0435b80bd0202 0x21c00c81051d0a) (w 0x2fe15a80be87d7 0x192e15a80bb1015 0xfac1f3842d017d 0x2fe00c86b108ca)) (q (w 0x2fe05f865b0031 0x203a1f5c1991b69 0x65441b417382e6 0x6407580be8cb7) (w 0x1aec27f8ad68033 0x1844427810105ce 0x21c1fe80431202 0x192c4078333017f))) (q (q (w 0x2ecc00d8d2b043e 0xff402183f907c2 0x87e05e82b5020a 0x1ac2325cc751011) (w 0x87e27a8019043e 0xc740b984331d29 0xfa41b083fd0c96 0x21c00c821f07ce)) (q (w 0xd3a0b9c0eb0d62 0x249405f8433023e 0xfa405e83e50c22 0xff44418389010e) (w 0x1dac26f40bf810e 0x399442c84c51d6a 0x351435587370666 0x2ec06982c30c36)))) (q (q (q (w 0x24040088c7509a6 0x3241f283fd0086 0x1ac438883e9017a 0x6405f808702e6) (w 0xf8c56b40bf89ea 0x30c571411f817a 0x10cc6ce84fb0baa 0xb9c1c4811f07ce)) (q (w 0x18444278883124a 0x13d41fe80431202 0x334c0aa411f810e 0x18bc3558333098a) (w 0x3240218e4118ea 0xff400d83e30e22 0x2f400d8d45010e 0xff402189010d62))) (q (q (w 0x2fc08f808709ea 0x2ec32d41558032 0xc740ca87bc843f 0x2c3c3b981ec89a7) (w 0x265427d85d50e02 0xbdc17c86171a9e 0x43c76e8e0d05ce 0x5c10f833309a6)) (q (w 0x240400a831d003a 0x1d6c75b41ed86c2 0x240434c8d450e6e 0x1ac210fc3fd0086) (w 0x87c0b983fd03da 0x47c0aa83e706c2 0x2fc04384f50032 0x265430b8e0c823f))))) (q (q (q (q (w 0x1c4408f41ed8666 0x47c07e87b4823f 0xf3c5d9411f82e6 0x1ed40a7810e843f) (w 0x1ed407e821f002a 0x5cc05f8155023e 0x13d400c83fd0086 0x53c59140198fbe)) (q (w 0xb22054c3fd0152 0x32405fccf5055e 0xf9421683e9023f 0x5ce0f3828082ab) (w 0x386c32a85a705fd 0x184416c8635059a 0xb2670d8886843f 0xf3e32a8d8f05fd))) (q (q (w 0xfa4269c0d50f69 0x12f20aac1550032 0x186e33b84f5877a 0x55600881550f95) (w 0x98c6348b010ff5 0x76a317c7410baa 0x19dc3ff464b923a 0x243c05f465b8cfa)) (q (w 0xbfa05fc2af085a 0x6fc3f846ab91ee 0x217c1f382d90192 0x6fe1578019010e) (w 0x203c1f386a9023d 0x2fc043846d037e 0x11cc2388e0e817f 0x3208fc08708da)))) (q (q (q (w 0x743a941bf801e 0xb6431a828703ce 0x1aee13c87b28d63 0x20fc360c57d0b59) (w 0x31a464288f70c5e 0x18c413185d31aa6 0x9a46ee82dd05aa 0xc8c000801d07f6)) (q (w 0x1ce423286bb19e2 0x249438287230dd2 0xf8c358847108e6 0x2fc3088e850dba) (w 0x44043801902aa 0x9a413c87f684d3 0x119400883e30d62 0x1b7400c861108da))) (q (q (w 0x9a60aa80871d0a 0x35c5808a0f0f81 0x244444787bb0f66 0x9dc1348beb07ce) (w 0x554239847108da 0x21c3088629017e 0x67c15142698032 0x32143fd82798c16)) (q (w 0x746ee82630ba6 0x21f41fd82df01fe 0x1b7400c80110d62 0x1c143918e850dd2) (w 0x11c42398611124a 0x9a41558155010e 0xf8c44787b285bf 0x9a415582df01aa)))))))) (q (q (q (q (q (q (w 0x9dc04386290c22 0x9a605f81550032 0x47e134811f02a9 0x47c134cbeb0f69) (w 0xa8a05fc019017e 0x30044d3411f8be2 0x1f2a16fc7930a2a 0x13fa05fc011017e)) (q (w 0xf9406780d70d1e 0x1ac4174462f87d2 0x1ce436b871702ae 0xf8c21984ff0e0e) (w 0x18bc1048611124a 0xff402188830712 0x33c06b88f482af 0x217c1f38c951dd6))) (q (q (w 0x220c021820902ae 0x44308884f07fa 0x55e05f8019010e 0x67c3fd820b1081) (w 0x63629c818c89ff 0x18be157830d0fe1 0x1ce408082671d69 0x386c19986970e6a)) (q (w 0x32640cf82d71016 0x12741b08edd0532 0xff402182af020a 0x1aee33d87f08d63) (w 0x21c358880f0c5e 0x5540ab80bf0032 0x15742fb8a008c5f 0xa1a358cbb90a76)))) (q (q (q (w 0x8e4087801d05ee 0xf8c58f80fd1512 0x216a363c04306c2 0x19dc11486df9176) (w 0x3b7436387c30f82 0xd8421683f907c2 0x1d2419c4229893a 0x35ac39a87591c62)) (q (w 0x1b1c64c82d71c36 0x240476e822905ce 0xd8400c80870022 0x2fc1fe8043093a) (w 0x211432d830c8453 0x196e3f882ab0416 0xc7468c8e431aa1 0x3f43fd8c870ff2))) (q (q (w 0xcc400c80870f66 0x34f4378c3fd0086 0x21c32d81ed09fe 0xff424e836107c6) (w 0x13fe1028ac083db 0xccc7188995069e 0xf8c04386f111b6 0x2fc1fe815506c2)) (q (w 0x1bc638b82e88cb7 0x8a40f646fb8dd6 0x18bc0aa8157017e 0x386c4d4865883db) (w 0x8a416b8c988453 0x1552114c3610e72 0x15561fc83e1115a 0xccc114462f855e))))) (q (q (q (q (w 0x19c00642298086 0x18be0f6862e8e03 0xd843dd86c71db9 0x196417b8c988d8f) (w 0x36741c08389095a 0x1b1c21780a90452 0xff402183611202 0x95433c8e108153)) (q (w 0x2a4407880d0fe2 0x7b4317801902aa 0x8a604380bf02ae 0xe041c487150b61) (w 0x196c15583131b3a 0x2a4403842f0452 0xff4021836102ae 0x5540f6862f0032))) (q (q (w 0x371a043c087017e 0x21c1f38beb017e 0x4600887cb0032 0x325a00cc46d100d) (w 0x2e0c1874087856e 0x2fe4d385148153 0xff20aac0ff0d29 0x11944f4415784ba)) (q (w 0x8a66ca81ca83db 0x145212ec17712a5 0x122430d462f8b1e 0x1b1e0328ac28cb7) (w 0x13b2381c6771771 0x76a388c55d0a76 0x25044b147158ad6 0x1d263478d8c8e8b)))) (q (q (q (w 0x32d23a9c8f70d81 0x1dae27884ed0062 0x3692363c2490d8d 0xe142d6477b8a96) (w 0x167433447d98b66 0xe745cd82288b3b 0x31a40c6827110a6 0xb9c355418d833e)) (q (w 0x1aae11286c08453 0x19a2360c57304c1 0xfa23f3c149194a 0x5441dd47ed803a) (w 0x10ec21988a2908b 0x135e26b83e8909b 0x129a42cc20515b9 0x52c47348639ce2))) (q (q (w 0x21f6092813890f7 0x16c2360c3310d81 0x1fb411c488b876a 0xb5c0b7488f850a) (w 0x5ba449c283050a 0x1a5470d48959b86 0xf9c18e8e74912f 0x116c43848d987d2)) (q (w 0x23ce02c896491cf 0x17c4138862f03b5 0x38ca317c60b0546 0x253a47cc2bd03ca) (w 0x8bc6b5490f81d2 0x24860268344923b 0x187433083a1148d 0x253e0a68c3c9283)))))) (q (q (q (w 0x39840de86e30155 0x25ce10a829892a3 0xcb2467c8cf0ee9 0x13ac27680331a26) (w 0x13242fb855d0a6a 0x13ac6b684f08067 0x323439b49918bee 0x1e2a4cdc3e710c6)) (q (w 0x44019c7cb0066 0x14c4416499f87c2 0x27645e049a58fa2 0x271e50887ca9377) (w 0x1ed46668011133e 0x166428a499f9016 0x27a629887bc93ab 0x27c63f585330f8d))) (q (q (w 0x20fa4fbc679138d 0x424fdc7d50a66 0x1552507c99f13ee 0x267c3da82b70cf6) (w 0x33343e54555941e 0x19e4406499f8f6a 0x14ac293899f141f 0x24122aac5550022)) (q (w 0x227c4e5842d0bd2 0x256a482c5f70aba 0x14624adc1230c42 0xac405d40bf817e) (w 0x285e2e78994933f 0xc642178a9d0ca5 0x8e41f385d111f6 0x11cc3e9111e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(8,6980034645),(12,123153825914967),(16,120960775823493),(25,77380587593332082232066153),(26,8412530502476195242009),(31,1085469776657350801),(58,92369178460297),(59,1080969475564830864),(61,68726724984883),(67,67707742059752016688914580),(69,9408979013656687059092),(79,113260906021007),(82,5476443726140886613743508215889926),(83,69827377356839),(84,140753663172794),(85,1783487578738401321),(93,127005942522025),(95,628947897750361596845895303334),(109,468396903785209861),(132,46732801122310),(143,16510640294),(148,1126021967399051411),(149,137451504287891),(154,4169432591651031081001),(155,106115020169364),(170,1824005679518728196),(171,38386973864500975383027733),(172,120957957406868),(185,490925348289396781),(186,8560068465856640852101),(198,8892375605649509646505),(200,1085493417432424617),(202,15369412777),(216,9445872513900345000045),(223,9798991877),(224,17181450409),(225,9003096601389706879145),(226,16779223227),(228,8560118005452407775367),(233,106115288473640),(234,220455974060076),(236,9003038031501988372648),(246,1148555360442638431),(248,3689763195391356551244),(252,130306893258900),(261,139103321989289),(263,990910679573217428),(271,14905541237437054328885),(276,572024227247915055),(278,2271852729299684337512623165022254),(284,172880392081264146262529107531130179043334),(294,106115221528721),(302,9335097462319832473769),(303,131956429430928),(304,1071984270166769830),(308,83569058422837),(316,15503605929),(325,101167217803412),(328,1031425481885646996),(330,1153061708850012339),(332,1507494),(336,16510288053),(351,572024230469156911),(352,46734009344021),(353,1842018978516606982),(355,454899300049461268),(356,14905541237436853002284),(357,9076897086833086128283),(358,563017031214342189),(367,5152341178370962201361577546162342),(373,174830805057599),(374,4648867771589467684908),(375,549494684507324453),(382,722988418703555085364703068164),(393,6788973838407178182750),(423,224306412503116),(430,4612235519711716900941),(435,1153060609204125875),(453,77380587521269540526391448),(455,12013584516),(456,38387453479846891496267846),(475,13429788191944442880044),(487,7423676388582859890083266424193084),(488,68725181653069),(494,572019281996062790),(501,11745435801),(503,990910679573102740),(507,9261364524272049627284),(511,9408812373322977894598),(512,122060287959238),(514,1108004270019068111),(515,3285287),(528,563000534983155748),(555,139103322218702),(571,990898033243005076),(572,1085481321462112396),(589,9371954918370892693659),(596,8265033150663676952672),(611,132506654728337),(613,68725651152941),(617,83568588398613),(618,132506252222617),(619,454917993894551572),(631,1062977070777794724),(634,9445818456959444811983),(638,37782953708079374922121269),(639,15090008677071349866535),(651,126459138875433),(653,1837521980522930254),(678,17114267700),(680,69826370846779),(682,1139516814435983384),(684,200662080077828),(691,633898146676441616215547707565),(696,623995533130310267332200071364),(707,1040457421158785193),(718,9408965512753544028335),(720,1144046262788145329),(727,34156139369251540314693640),(730,135802035544212),(731,9335137994714465509540),(733,7084198304779726364736),(737,9445818464106941382829),(781,9335137992517187502287),(789,139100570427413),(791,1085495069048668326),(797,9408979013656820613184),(801,140754468831452),(803,382838957635182617),(805,14899593388),(813,1139543211977179343),(818,140754603065566),(819,125355601207437),(833,1148557009576927452),(836,213856219611140),(837,1148555360443678939),(838,216055242866692),(839,218254266122244),(840,9445872502354197840065),(841,213858904293420),(842,222652312633348),(843,3318039),(844,224851335888900),(845,945855437886095507),(846,885524789128048197636),(848,3318025),(849,3350793),(850,67707742059747067812692100),(851,140753663172777),(852,16980353120),(853,4685981960860726730799),(854,3318031),(855,17114587340),(856,77380587593330983257538729),(857,292766964148117536),(858,120957957210257),(859,3350805),(861,141304224555072),(863,140754468831411),(864,1044962118283944007),(865,864790645398552640),(866,9003051565391419875492),(867,95119098388615),(869,15503728821),(870,10847153946333888954408),(871,3318049),(872,508960090515578897),(874,3219749),(875,3252517),(876,131957436235998),(877,1819489987679658030),(878,3350821),(879,1153060609002840287),(881,3252519),(882,8744711522236567945300),(884,3350823),(885,216057927548972),(886,1787960941393371154),(887,217707194990636),(888,1765446242529656878),(889,222105241501740),(890,224854020571180),(891,76472860125375243847475352),(892,9445872498503691780160),(893,288265014660677676),(894,1004420927289540672),(895,14429864102),(896,761192459464155268),(897,9335178533710396661980),(898,213861052039244),(899,216060075294796),(900,3837107434709128986628),(902,68723436593188),(903,140204713033950),(904,76473561187226685007012004),(905,3350845),(906,1139541013222080686),(911,3350847),(912,12953395335),(914,3219781),(915,3252549),(916,139103053758670),(917,3318085),(919,869294244891926676),(921,3252551),(922,3318087),(924,222657145061452),(925,8855247886883912065045),(926,217709342736460),(927,224307217989731),(928,222108194734179),(929,1148555360443547855),(930,37783101313563761207640132),(932,29319956398883712532529156),(933,3285329),(934,3318097),(937,4686022496006420889647),(938,626473226745220430662296830097),(940,3318109),(942,77380661434359820882550991),(943,563009333223759925),(945,468412297619251205),(946,3318111),(947,15503655084),(949,73753035317191154599231637),(950,1319609671501783044),(951,9445872508950864920789),(952,54429382639636),(954,3984965149811403989012),(956,3285357),(957,37783101318059662709833774),(959,3984965149812410720297),(960,134702322122836),(962,3837377668281373466665),(963,67623992074276),(965,15301681193),(966,18135842856281024290144260),(967,18135842856281025699545094),(968,1044962122311188646),(969,1044962122311188649),(978,73752887702699021316554893),(1004,508966138500735024),(1011,9408965512754752176350),(1014,46731727372293),(1058,831929559901757939104627564577),(1061,56631359103055),(1062,37782363340203724858834988),(1063,69827377741886),(1064,108313439240333),(1065,1071984270166614182),(1066,572024230469492798),(1067,1153061708313116883),(1068,4648867771589668995111),(1069,15101321420),(1070,1148539965267435730),(1071,69827377725500),(1072,12147908748),(1073,98531217871284161563254790),(1074,495453140528439366),(1075,1148557009576755393),(1076,192970331111500),(1077,1153061709319930076),(1078,139105066926284),(1079,9408852909568586088641),(1080,1148557009576796380),(1081,119307280056404),(1082,508967237945262128),(1083,119307280056406),(1084,17114267826),(1085,508942496047505425),(1086,120960977109132),(1087,14429913266),(1088,864792295471300672),(1089,69827377872990),(1090,1108009217821393049),(1091,69827377872958),(1092,1153061709319930092),(1093,4169459613798484017169),(1094,1026943867390058592),(1095,30226281675576529375084550),(1096,106115355779241),(1097,722987208486467894123423760388),(1098,30225285519868054475153412),(1099,38385793133245025526792196),(1100,5132068673492159736476835082797088),(1101,117108257234996),(1102,84122639433780),(1103,1153060609002873052),(1104,139104663273524),(1105,3320765255823988736044),(1106,1148557008099942553),(1107,1153060609606779061),(1108,1153060609606975581),(1109,9003024538847128756372),(1110,12349415559),(1111,9445872497405791477908),(1112,9445872510600199151790),(1113,1139529467276443796),(1114,101715093651496),(1115,224851738640390),(1116,1153060609606779091),(1117,140754468872397),(1118,14094074003),(1119,1745043),(1120,12349464745),(1121,134152768102548),(1122,134154714284213),(1123,139102516609205),(1124,73752592523259296777273492),(1125,1108004270018969779),(1126,468430992873914404),(1127,633901772789241148365995319316),(1128,1139543209829400745),(1129,123709555400902),(1130,69825498669118),(1131,14161477798),(1132,30528956005479588374454292),(1133,572019281996005438),(1134,1153060609606820021),(1135,17114603662),(1136,118209849475238),(1137,139100570427540),(1138,10268876934),(1139,140204713083105),(1140,972878685924434053),(1141,1144037465017344142),(1142,201766424133708),(1143,33854018585810625662386222),(1144,9445881522749001547998),(1145,238708374114541573),(1146,2140029502323630850052),(1147,69827176046639),(1148,4575080795294830805029),(1149,69825498636358),(1150,16980336855),(1151,936861432166858888),(1152,69825297129531),(1153,9224471042172615540923),(1154,9445872508951737442389),(1155,139100570427539),(1156,3837377660034230853670),(1157,4169419059958408093734),(1158,140200081981609),(1159,120956547899525),(1160,69827377856604),(1161,76473634987712128990462130),(1162,140204578291884),(1163,563017031214440493),(1164,508960090515308561),(1165,130300517498972),(1166,279794096063107694074792304646),(1167,131956697178221),(1168,117661570228367),(1169,201764276387884),(1170,68727664713805),(1171,135252279673004),(1172,32946549349750620708782124),(1173,134152768102564),(1174,1040433780048076967),(1175,302088805272779354598550085670),(1176,14765482124),(1177,125350030385157),(1178,106115221495953),(1179,626471413061252976012841050183),(1180,67623992074260),(1181,563000535318700052),(1182,4612122914324849532953),(1183,15503515688),(1184,1153061709319946447),(1185,1130537659036631188),(1186,1126021967399051474),(1187,140202498285778),(1188,382835108740366361),(1189,1062946280693858449),(1190,79172421296209),(1191,436871705521192977),(1192,279805884713202944843284807686),(1193,9335097462319832473764),(1194,69825297104947),(1195,140204712902849),(1196,13826097307),(1197,2072763),(1198,140204713058535),(1199,314473646348514927369418973228),(1200,8560320698775009263749),(1201,563017031214735452),(1202,238708374114467845),(1203,14765162643),(1204,936845491127328910),(1205,68725651243059),(1206,16510287923),(1207,8892267487367984693388),(1208,9371909852130196578344),(1209,16040525999),(1210,72543814246061062355009672),(1211,936832844864536709),(1212,14765744276),(1213,1153060609204125883),(1214,122060287959253),(1215,4649007398023202455628),(1216,1148553160883421371),(1217,292766963879641105),(1218,14899355783),(1219,15101165767),(1220,990910679572062229),(1221,8302025743849005637831),(1222,1067415241476603952),(1223,486445941139071012),(1224,626467786025566774630070681732),(1225,936844941103145105),(1226,572024230469492830),(1227,120957890101393),(1228,118761685827731),(1229,252569087933745495694482251782),(1230,79167588868105),(1231,127006546501801),(1232,495453140528439334),(1233,1148553161084747969),(1234,1026943871617933408),(1235,1144046262788087982),(1236,38387490413869084560539692),(1237,1071984270167023791),(1238,140754603188319),(1239,563017031214735420),(1240,4612194982366663966756),(1241,118759605084293),(1242,101167217803417),(1243,1071953480082833553),(1244,1130537659238097044),(1245,131956697530473),(1246,127005942497455),(1247,1153060609606975713),(1248,16778748082),(1249,1108009218291196117),(1250,101167217582213),(1251,16107503721),(1252,15435898921),(1253,1153060609606951141),(1254,8855473099851636269140),(1255,9076843046387410083975),(1256,1163359),(1257,572025879736934494),(1258,77078097843478997297914022),(1259,73752924623199418436657316),(1260,131956697014313),(1261,127005942497415),(1262,14899601553),(1263,1031423832416788613),(1264,106115355836561),(1265,15503655093),(1266,1507367),(1267,4685981960860727042096),(1268,1026904284970950680),(1269,1080943079768596521),(1270,14899675311),(1271,120957353230469),(1272,1080962877890568244),(1273,76473561092595009954095198),(1274,1026941675615436981),(1275,1157564205408518249),(1276,1148550411634352305),(1277,1080990365681262694),(1278,1157494381789184064),(1279,131951059410985),(1280,9261364533069216522436),(1281,1139534415213011092),(1282,1108007568621101235),(1283,9076870068535266418886),(1284,8855301925678172479529),(1285,9445881518900375175340),(1286,3689754181594427990020),(1287,141304224292976),(1288,16106987561),(1289,9445881516150925017260),(1290,9261364533069014925476),(1291,572019281996046430),(1293,17114243225),(1295,8855473082259450224692),(1297,1080989266974941236),(1298,15301746793),(1299,1080989269122424916),(1300,131956831232101),(1303,454896551270432809),(1304,9003002017000365129797),(1305,4612194980714644938793),(1306,1098979476296319109),(1307,1747442840008957956),(1308,9335079445719279796372),(1309,8412706190696794882196),(1310,4612172464368527310884),(1311,508960089911697440),(1312,1108003719927611487),(1313,563000534983155732),(1314,31131979875570177766735876),(1316,77380587534779237883355304),(1317,105559626096665),(1318,4575067281746565644332),(1319,106115355779217),(1321,102266259513485),(1322,5152341178370925285344435263357094),(1323,1837530776884428881),(1324,12147925126),(1325,120960037789844),(1326,123315119582654135588864081),(1327,76473413554718501061853329),(1328,4169459613798752714829),(1329,1130538760897487046),(1330,119860458823823),(1331,47280208003076),(1332,567488191557648428),(1333,140199880671404),(1334,200664764760108),(1335,508942496047636512),(1337,968373436022988947),(1338,14429888659),(1339,73752887702699019370561684),(1340,33853944789827131569438764),(1341,12953493680),(1342,14905536726140107472942),(1343,141304224292990),(1344,4575211414528975290444),(1345,981896878684758151),(1346,37480722248671019093557292),(1347,123315119582646988293447712),(1348,3689691126247949672454),(1349,14429986997),(1351,9999917124),(1352,16510238759),(1353,8412584593505983438980),(1354,140204712845505),(1355,53332421550148),(1356,572010485097603104),(1357,5963285945831621582885781317689350),(1359,17181450421),(1360,140754603188439),(1361,1148557009375445207),(1362,1026918033095172228),(1364,14831755284),(1365,68725651243067),(1367,122604070322238),(1368,15053047628335000698926),(1369,139105000063189),(1370,1139529467276443829),(1371,9445872513900345139405),(1372,34155991781788153232621605),(1373,5132053810958649943599370195419216),(1374,307042983687456031321362907180),(1379,8265141262350884061336),(1381,563012082607079492),(1382,563003285440167968),(1383,572025879736918076),(1384,69825296998447),(1386,77078319285472674971369664),(1388,37783101295547713162223652),(1389,175375997321260),(1391,9003038049645876388008),(1392,8188084243),(1394,3542180230654153293840),(1395,134152566636692),(1396,990910129817288885),(1397,140203907358896),(1398,138003609223383),(1399,57177356402695),(1401,378330957410779140),(1402,37480832969667857997201457),(1403,33852284393686771224117264),(1404,3984965149810598518789),(1405,4132476041012858945552),(1407,3099395315889445421062),(1408,132506252222648),(1409,3099287203109908037636),(1410,9408979023553701462238),(1411,3837377657284981891077),(1412,67077122334770),(1413,549499084701319205),(1414,57181517660167),(1415,2324523968508660645906),(1416,468430992873758767),(1417,382828510462550021),(1418,626466576952146184164456439976),(1419,134154714259620),(1420,486445941273698340),(1421,864790642713690136),(1422,14942367147398458343440),(1424,68725651284027),(1426,3837386691975785865248),(1428,1153061708514517214),(1429,1459212464192790532),(1430,1135029716073300092),(1431,77380661380308928101482672),(1432,486445941273698372),(1433,140753663172753),(1434,572024229395554336),(1435,9076843046387410583687),(1436,1513271053555212304),(1437,563003286044188704),(1438,468429892825489444),(1439,57181517684743),(1440,9003002018100078477460),(1441,141304359002224),(1442,7383104138712711144528213442920489),(1444,1153060609204125822),(1445,14967038078),(1446,572025876515348512),(1447,4612172464368527114300),(1448,572024229395554366),(1449,68725584339004),(1450,108312969494662),(1451,499935295987638304),(1452,1819489987478298665),(1453,571992890025566240),(1454,9076883579334148505775),(1455,995413179688255574),(1457,14295769269),(1459,1108007568553976006),(1461,314465183056012789434441646124),(1462,14905473675745324285998),(1463,73752887684684622807072900),(1464,1153060609002873019),(1465,4686036002406786629717),(1466,3984965149812410654761),(1467,633902378211985201893505482950),(1468,1824027674583752780),(1469,1783495277937418316),(1470,122610177990860),(1471,4612194982366664065072),(1472,563003284902903825),(1473,132504104681649),(1474,68725986992196),(1475,1427703210793713745),(1476,68726725247067),(1477,562985690770808864),(1479,1040453574210543748),(1480,120960037585041),(1481,117110337872050),(1482,792713258406576263),(1483,1026922432013565992),(1484,31435871794158843363450912),(1485,132503634845865),(1486,130307430326404),(1487,1468220762757849127),(1488,1643868844672458756),(1489,33853944789819434383802372),(1490,277331515718272872864387997757),(1491,292766964148076561),(1494,5172623582530499508263138301018150),(1495,563017030878896181),(1496,33853944789819433645621292),(1498,139103321989304),(1499,9335065929974743072916),(1500,9445872513900143747292),(1501,10402971780),(1502,140202833617080),(1505,12349464711),(1508,139104395731128),(1509,689131017068421252),(1511,508960090381033489),(1512,74357424381469331744678022),(1513,8855513613009849483408),(1514,3689691126247949647876),(1516,9335178535359664062637),(1517,572019282331623472),(1518,959367887847833748),(1519,572025878663045180),(1520,9003074085041173471396),(1521,101165338599557),(1522,1108004270019092678),(1523,140204712829121),(1525,50583239565337),(1526,6087988553658181394524),(1527,1153060608667295957),(1528,14899536007),(1529,137997233012830),(1530,508966138433806372),(1531,563000535318634528),(1532,52232909922324),(1533,1153054008711487657),(1534,4612194980714980483113),(1535,9003002018649834406021),(1538,292763116058812448),(1539,14899863727),(1540,9445881521099398504670),(1541,1153061708514468047),(1542,1040450275608510662),(1543,77078097838972647616594086),(1544,9003096605238333579460),(1545,16845832370),(1547,633901773675247879289155526804),(1548,15101190319),(1549,140754603065569),(1550,140754603090127),(1551,14647165178680061501444),(1553,9335065929974743187604),(1555,4685909894469454929945),(1557,436884902143926289),(1558,1013428677844263047),(1559,118761551241352),(1560,508960090515251217),(1561,9076798001593970188423),(1562,114905475432540),(1563,139104999874669),(1564,572025879736934462),(1565,77380144848956864553558185),(1567,9003002018649833898131),(1569,9335178524913699397813),(1570,9408852908469007302810),(1571,9445872495206566863053),(1572,1108007568822436055),(1573,4169459613797343305769),(1574,1085480221950484616),(1575,140204713058533),(1576,77380144848956864620781744),(1577,1062977070777794597),(1578,77380144848956864486310063),(1579,508960088569397265),(1580,135254628827351),(1581,626473226745130295440045637680),(1582,468400752277233669),(1583,1139543212245655772),(1584,752176461297090601),(1585,1148557009375502556),(1586,140204511707358),(1587,9335065929974743187652),(1589,9335178535360132718660),(1590,3763397025106856566790),(1591,98967322140813),(1592,17114218662),(1594,125906229469332),(1595,76473561164703732423573598),(1596,4612122903329531928601),(1598,127005942497446),(1599,9408911461862038323398),(1600,1837528577726980174),(1601,604186074354943536044875022504),(1602,88859885128367218314510342),(1603,127008962560169),(1604,1148541612991094937),(1605,1139543212715376833),(1606,1842018980395655174),(1607,117110136324243),(1608,12953370777),(1609,604186074244249544311061151885),(1611,8265105231902718238868),(1613,1013431976379072665),(1614,73752924623204367514050724),(1615,1148550411634647206),(1617,563000534513369133),(1621,72846562344937562689806512),(1622,139102516584617),(1623,891803995416363143),(1625,626473226744648405331644784657),(1627,9408947493956988100806),(1628,572025879535558743),(1629,68725986992148),(1631,609136625549358436971187585158),(1632,828755250437587079),(1633,17181450393),(1634,1080994217999433876),(1635,2292152472784079615701248995540996),(1636,140754468946133),(1637,9261364524271848161428),(1638,140750441750681),(1639,1153061709319930069),(1640,1153045214430691535),(1642,37480131907821365780660300),(1644,572010484829134927),(1645,2048187),(1646,436884902009765913),(1647,4612122914324513988628),(1648,121510263562405),(1649,1139532215988297893),(1650,1153060609002799277),(1651,77380587593332632860598448),(1653,5152356035465265054677792481231003),(1654,60480052568102),(1655,6913040391),(1657,118761685950662),(1659,59380540940324),(1660,68726255427661),(1661,140203907358904),(1662,139104396026081),(1663,9445872510600803426485),(1664,1153060608130326709),(1665,15436415081),(1666,83572547723273),(1667,463926291520200745),(1668,9445872508401713119380),(1669,454892702778163205),(1670,3837386660635610390535),(1671,9408979023553500029150),(1672,140754468692149),(1673,140754468577477),(1674,77379554490089514397761688),(1675,140754603188446),(1677,1157564208629153856),(1679,25390246427772384673071110),(1681,4169432590551519699012),(1682,68725584339012),(1683,4612172457768235868181),(1686,1532046),(1687,16107995241),(1689,959372835650085017),(1690,131947905556497),(1691,1139548161054703841),(1692,1148541614467727558),(1693,1153054010859307213),(1695,508963937866604583),(1696,1139534415213011140),(1698,2140056527769685770244),(1700,292766964148019217),(1701,999917878961578119),(1702,2292169807269803029477903456124964),(1703,69826371084375),(1704,3763487110841554223108),(1705,38386900045993434027507756),(1706,1013429776953213073),(1707,123709689569425),(1709,53332622811168),(1710,1080990362929848399),(1712,9076870068535266050214),(1713,130857387729065),(1714,1139548706783461545),(1715,247606143699950350403966746630),(1717,2140029502325107515398),(1719,572017632325853246),(1720,16980353230),(1721,495453140528029734),(1722,122060287959250),(1723,122060287959187),(1724,454892702778335252),(1725,16510263449),(1726,140200686010521),(1727,14161551513),(1728,3542193746401240399948),(1729,140753394737325),(1730,4686022496006420889679),(1731,454899300049502253),(1733,234200376172134404),(1734,1783478785128718412),(1736,1067476821644869837),(1737,572025878663061566),(1739,118761551495321),(1740,4169450606598088564777),(1741,972894629849899161),(1742,3763541157889266212870),(1743,9076838537839242788999),(1744,609138438938087858917432672390),(1747,3837138962656239230993),(1748,1153061709118554343),(1749,15503605926),(1750,1153045214564884688),(1751,9076798002144061358246),(1752,959367887042322577),(1753,2048684319705305776743618332385286),(1754,11342758041),(1755,468429893160902701),(1756,1842007985816510510),(1757,31131795439656287464644612),(1760,436884902143983641),(1762,68726725238869),(1764,126457663250599),(1765,279808000370424894123485380652),(1766,69827377856572),(1767,162179173105668),(1768,2576175538225075449395465706487852),(1769,46733808017433),(1770,34156176249234388490338350),(1771,126457663250575),(1773,572024229798355023),(1776,3837377666631099293704),(1778,3837377684775725506565),(1780,463926292795170823),(1781,69826370871355),(1782,51682885640271),(1784,831924723608170158328480210953),(1785,247615211824315199223886979093),(1786,3837206520499544596488),(1787,490945691066671136),(1788,68726725271643),(1789,15053106176229332729888),(1790,224855966556164),(1791,68726724976693),(1793,13429788191944442781740),(1794,16510263465),(1795,27203708975711765798461486),(1796,563017030409134125),(1797,13221142548),(1801,76472823195857749519040660),(1804,123709958054101),(1805,1819524072808636460),(1806,1108020213608800409),(1807,1842007436194955310),(1809,139104060448961),(1810,752161617890566214),(1811,1013428677709955220),(1813,120959500714117),(1815,554003234286264358),(1816,4685981958661636603942),(1817,4575080794195117850668),(1818,240189082819664412155060797484),(1819,468430992672546863),(1820,77078319285472674971312320),(1821,9076798001593969614983),(1822,14647097629632178044934),(1823,17114833121),(1824,13195548868612),(1826,3320805789321354485764),(1828,508963938873499696),(1829,274854124593148583168899940393),(1831,508942496181723153),(1835,1148544363917623464),(1839,4095636590559383044100),(1840,88859885123832280323784710),(1841,1139548161054744801),(1845,15101305038),(1847,53882311630898),(1848,12027736554903505084422),(1851,1432205708694642746),(1852,140203907727585),(1853,69827377684559),(1855,98961750958101),(1856,2089311044680134223620899460161575),(1859,960679253549839124742575448108),(1860,67076786479163),(1864,106115020226713),(1865,1148550411634647238),(1873,16980385918),(1874,891803995953307783),(1876,9445881522748665946337),(1877,247617327739678956301198753798),(1881,8412706195643724668980),(1885,16980025497),(1888,134152566546580),(1890,5922721126019523290836145675747332),(1892,68726725025851),(1893,140199880605849),(1896,292763115857453076),(1899,1837538475210555468),(1900,4021858607171692167176),(1903,7383104138712711135507270292807700),(1906,139103321989273),(1907,572019281391763503),(1909,69825297096763),(1910,1085491219885859022),(1911,30831187487404843432730630),(1912,132506252427473),(1913,3763586205431351590988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b440580331421 0xce00883e10a56 0x2f5218cc56306ad 0xd8407f80fd001e) (w 0xfa418a83e71322 0x1f4c4fd80d50992 0x2646008851f0f8e 0xce01981c10f95)) (q (w 0x11b407f80fd0471 0x14ac4f888310e76 0x4140d685310a66 0x149c4c8473b8022) (w 0x444dd87d7099a 0x67c14c473b8e76 0x4451489918556 0x13e411c84a893e3))) (q (q (w 0xcc444785d10ca6 0x441fe80ff01fa 0x1cec73f87df0032 0x19e42aa873b13e2) (w 0x20fa00cc0330cf6 0x44299852b0d96 0x28a44cf89ba8473 0xcc33c8011099a)) (q (w 0x149c41b44a98032 0x6544cf85559072 0x6411c84a90f96 0x6601986790022) (w 0x6600c8a7f0065 0xd5a019cb711705 0x171430f82398b1a 0x13ac0f78d131396)))) (q (q (q (w 0x157426484ed1906 0x1fe43fe87fb0bee 0x6b429885330a56 0x24b44ea44a98a3e) (w 0x1fc22e2c60303b6 0x166c28a40198032 0x18841ab81db125a 0x76a39dc5e10c3e)) (q (w 0x2d74321888f8aca 0x267e32085e90c42 0x76a4eac60b1ac1 0x149458c49f199b6) (w 0x320c0f784ec93f7 0x187c22786449433 0x287629a8be0889f 0x43a510cbf30c81))) (q (q (w 0x1c52515c05d0296 0x15ac4f847158c42 0x118c31e49f18c8a 0x17a46414a2d8ad2) (w 0xd7c5424a478c7a 0x29c613288a294a3 0x1c5632087150c85 0x190a546c1a50545)) (q (w 0x19442d84a9d8ad6 0x2ab611286da954f 0x26aa55fc45b0e29 0x15dc6e549ab8b32) (w 0x1b6636c8c649583 0x2a32561c15d0501 0x109c1ef4a8d8c16 0x17b454640c5818a))))) (q (q (q (q (w 0x240c06282ce87bf 0x85c6d040c584e2 0x25f204ec09d0132 0x9ac4ef4217881a) (w 0x109e15788ac859f 0x72205dc2a70175 0x19b43ae41c9855e 0x240e2ff8cfe8ebb)) (q (w 0x398a4bec67719cd 0x17dc38849df8bf6 0x2b163058b5c8e23 0x2a8a516c5f71459) (w 0x78c55e4aa3892e 0x2b263068dae957b 0x1c52456c2ad1159 0x17dc55f47158bee))) (q (q (w 0x276109809c957f 0x304a292c5251689 0x14e40c64ad38bda 0x1cee2f4873a831b) (w 0x27c256bc3831bd9 0x178c08f49f18bee 0x240e4818d0095bb 0x259a01ec03d1511)) (q (w 0x3ac2da4a8981ba 0x1a60348bca95c7 0x223a578ca510b61 0x223e32086430c42) (w 0x17a4310825d03b5 0x182c16f4afd93e2 0x17b415142df833e 0x28043224b198bc2)))) (q (q (q (w 0x3542500c42d062a 0x16b258fc57b0aea 0x27743254b2383d6 0x2ade55b8888964f) (w 0x51a2c4c9230b11 0x5841424923824a 0x167624c859c968b 0xd5a5a3c3bf0979)) (q (w 0x1e2c3e5444f889e 0x1f4c29187d496bb 0x28041f347d38a2e 0x2806008851f07d2) (w 0x2d863e8852b105d 0x55a4f4c9e90f5d 0x14cc418415788da 0x2d740084b658fa2))) (q (q (w 0x24e617b893896d3 0x12b432986590212 0x23ec02183810712 0x3bbc4cd438988da) (w 0x11b447d83890086 0x15742fb8c6a9337 0x2e361b4832c96e3 0x24145d4c66b1021)) (q (w 0x2eae5b480110a3e 0x10d402189371b39 0x13dc23688fb152e 0x13ac18a83e5085a) (w 0x2da42ae85f70992 0x2eac40380110a3e 0x178c2f8829c926f 0x4449b8d029757)))))) (q (q (q (q (q (w 0x2dc618a8b70926f 0x2da449b86771209 0x444e380110a3e 0x2da64ae8810926f) (w 0x4428f819f0c5d 0x20f429188429767 0x2f06291880a977f 0x2da44048bc58022)) (q (w 0x2436157890c96d3 0x201a446c88d105d 0x14624cdc4f71336 0x182c47d8331023e) (w 0x4428f87e5023f 0x2da449b899b033e 0x15945d9499b8032 0x24dc1f3842d0c86))) (q (q (w 0x3546da87b49767 0x24dc0cf86771766 0x6324cdc99b0fbe 0x266c5e2418d855e) (w 0xfac57e499b9012 0x3542168c630f8a 0x13ac18a83e907ca 0x15742fb80110a3e)) (q (w 0x35450043eb926e 0xabc5d54a018bee 0x2ecc62787c49767 0x24dc2ae83eb1402) (w 0x2ece335888887d7 0x1fba1f5c3eb1335 0x15742fb83eb1766 0x3aac1f443eb9336)))) (q (q (q (w 0xe24021810907ce 0x642668a0111f6 0xe2627c83fc8213 0x266c2ae8109100d) (w 0x2412084c7df07d6 0x19dc4cd80110a3e 0x148c3df41098212 0x296447143eb8f7a)) (q (w 0x4428f811e89f3 0x2da44038937033e 0xf41c088d891c7 0x10d408788fb095a) (w 0x53c1f484ab01fa 0x3aec1f548d988da 0x44446801911b2 0x42449b82a70c56))) (q (q (w 0x2dc200cc8e316d2 0x5ec38885b70bd2 0x6608489370032 0xfae2fd897b03b5) (w 0x33941538d6511b9 0x18ac1f3842d0cee 0x24dc08482a70032 0x4265e088088033)) (q (w 0x19022aaca290aa9 0x422dbc5e90bb6 0x1c4600c862b9a5e 0x67c46cc2630545) (w 0x26ac57e48dd8c16 0x132412e876691c7 0xabc38880110a3e 0x644064905926e))))) (q (q (q (q (w 0x25ee293880a8033 0xb446b340198032 0x2364142499b83a2 0xfa418a86c502b6) (w 0x24dc0cf860b0bee 0x1f7c48284d30e22 0x2032269c0110032 0x382c2c348d992f6)) (q (w 0x241649b871109a6 0x1c4426980c918e9 0x4400c8905126e 0x1184263888e8033) (w 0x99455e44c78f46 0x1c46133828489a7 0x1e32482ce1b0605 0x24de163828702d6))) (q (q (w 0x3fc4bdc7351ce1 0x65e01d81969403 0xd5a514c3bf0971 0x22ca5b4c44b08ba) (w 0x25c25b8c0e507ae 0x1be25d9c46512ae 0x190a5e2c46508da 0x9044584bc788c2)) (q (w 0x257440f4241861e 0x26b44234bcb9036 0x8e44788810908f 0x2f2c225845d108e) (w 0x10b461384ab08ca 0x241211cc60b0032 0x11b4480844b96b2 0x211e00c8bcb0d2a)))) (q (q (q (w 0x241618281b3050d 0x17e45e6cad30c81 0x3f411c884717af 0x3fc0878ed100b6) (w 0x82471a42398fbe 0x150c21685ad0956 0x18fc32083af0752 0x7742f685df1132)) (q (w 0x370415e8767053a 0x8e42998233060a 0x26b43ed42398c16 0x21aa4d6cc270956) (w 0x10b45e64be18bf2 0x8e43e685f9135a 0x8e600c82f30572 0x20424d6cbc50955))) (q (q (w 0x12ac232846d12ae 0x17e412049ad935a 0x644a788030f3a 0x2f3634c8a56978b) (w 0x12b41d48d5107f9 0xea46a888fa97d3 0x1fc25f9c46d095a 0x8e44d6842d178a)) (q (w 0x69414c42398f96 0x118446787f90e2a 0x1fcc3ee82b90952 0x293a4d6c14f0032) (w 0x2f163cf830f12b6 0xc3a600c01908c2 0x36aa121c88f0486 0xf7c3204c038bda))))))) (q (q (q (q (q (q (w 0xf7e2fc830f1162 0x26b46008019178a 0x118412049ad829a 0x1f343e487970bf2) (w 0x5340a78019135a 0x119c5e642398472 0x12bc02d80fd1796 0x3fc0878c270956)) (q (w 0x11844d6c0190fe6 0x32042d64bcd885a 0xc0c5f4820908d6 0x1b6c42382250a66) (w 0x1a6434a89051da2 0x3fc3f087f3135a 0x13dc07e810f00b6 0x105c5ff49ad8032))) (q (q (w 0x17cc13981a9001a 0xae4305829d0532 0x15943224be98bf2 0xfe45f44c018ece) (w 0x26b65e689ad093a 0x2f363f587751071 0x304e00c84610f99 0x1bcc1128b570b59)) (q (w 0x1f5c4dd85430d2a 0x27c4322801305a2 0x17b414282831802 0x1d9c0ee81d704c6) (w 0x1a145698c0096af 0x17e424e8b5710f2 0x2d5e3e480190f9a 0x2d5a4b6c96d0505)))) (q (q (q (w 0x43c01c80fd1826 0x8e415c89ad0f8e 0x20345f98810935b 0x43c02d80fd09ee) (w 0x2d5e337867901fe 0x17444aa8e770ca5 0x1c7414382851dd6 0xe45f9897b0026)) (q (w 0x1f6c07e810f095a 0x2d5c3e38bb30fae 0x26b417986790cde 0x1f1e11c84f707f2) (w 0x25461438eeb12a1 0x1e3a4d6c0191005 0x16cc2d780ab1dd6 0x1dcc43184a5076e))) (q (q (w 0x1a34344868f0e62 0x5740b0816308da 0x18a4408846d12a2 0x20343ef853309ee) (w 0x19bc33c80fd0216 0x8e43e38a4b01fe 0x169463b42398f96 0x82434943b78a86)) (q (w 0xb844aa8c770e16 0xa142a185491dd6 0x18a40b18775050e 0x8e611c87b48b4b) (w 0x207c2d7c21d16b5 0x1a544828e3f0db6 0xa72344c8150fe6 0x118430586410bda))))) (q (q (q (q (w 0x6402d86890bf2 0x43c07f80fd0572 0x1f1e2298bd68e63 0x6439887cd0fa2) (w 0x19ac41a47318572 0x21c45f448638cee 0x254623085f91022 0x241434a82d10895)) (q (w 0xc0a225cd1b1da2 0x3b444068233112e 0xfe44a8844b0fe2 0x3f402d80190d12) (w 0x112e398810f01fe 0x386c1808aad0605 0x8e422587ca8d13 0x14c43ba444b8fbe))) (q (q (w 0x205c44bc5430e63 0x75c22d87150c86 0x2f82482c8150ece 0x292e41a895188c2) (w 0x114c2fc88711021 0x2d5e0d28714955b 0x75c46787151059 0x131c5b2876708c2)) (q (w 0x131e0a587c70bf2 0x233c3fc856b17dd 0x1fdc25484530ece 0x12a615c8905098e) (w 0x205c14f85ed13e1 0x6f40dd81630316 0x75c299823308b6 0x1fcc33b87671036)))) (q (q (q (w 0x2fa2263c60b102a 0x58c41c490588c2 0x98c2f6828513e2 0x3d400681a9053e) (w 0x75c3d4807f027e 0x2ece45f860b0ece 0x8cc4f2c9e50375 0x114c33b8bb30a66)) (q (w 0x241615c814b120a 0x1fc25d9c1611cc1 0xfe425484c7120a 0x112c08580190472) (w 0x273c05744a98572 0x19144f881f30a82 0x23414f85ed0be2 0x19dc07a800d0352))) (q (q (w 0x22fc03f87c7027e 0x1d9c3cc84c783ae 0x1f743f2814b08a6 0x8e425487e11142) (w 0x182c22582b90032 0x1f407a813e8953 0x1d9a450c00d0f8f 0x114c2fc860b098e)) (q (w 0x1f243e8814b0f2e 0x6411c84a90f9a 0x522225c44b0572 0x131e24484a9812a) (w 0x2da3cbc8bf1141 0xe5604a8149072a 0x17e42b4832509e5 0x8e611c88069143)))))) (q (q (q (q (q (w 0x8e433d845307bd 0x8e63da844b135a 0x269a1efc5a1038d 0x14543c9844b951a) (w 0x182c32085b70bda 0x182c65f45a1833e 0xb46654905833e 0x3d4662813f0c8a)) (q (w 0x22a425549a788a6 0x207c30e8d1708ca 0x20543f9814f023e 0x11844cf48a98032) (w 0x2f5e0cf88a90c16 0x1184320861d0b41 0x386a454c19f1152 0x2f5c4544be9845e))) (q (q (w 0x205408f8bca9153 0x47c4084bd78032 0x2c643224c01833e 0x1184609c62f0aca) (w 0x2f5e0cf85a317ae 0x289c1248cb30f3d 0x17140ad825d038e 0x98c2f88271050a)) (q (w 0x19240cf8bcb18e2 0x7cc5594a278c3a 0xa142e2815b038e 0x67c13185f104e2) (w 0x7ce0cf8c710c3a 0x53c0878053144e 0x43c02981f2944f 0x1e5c2f889ce982b)))) (q (q (q (w 0x67c3058c7103e6 0x52c3d181f388c2 0x645138815182a 0x13240be8960944f) (w 0x5d4363800c82fb 0x9745118cb30f32 0x17c413882730b8a 0x289c3f287eb18e2)) (q (w 0x67c5eb86850c3a 0x22620bac2391152 0x14b410d82490b76 0x56c12e863b038e) (w 0x214c14285c50cba 0x31c413185f104e2 0x18a44fe810f00a6 0x67c08f88010c3a))) (q (q (w 0x5340f9879a8b77 0x200400c87f30b76 0x1f743fb819f023e 0x5d611c88a902ea) (w 0x205408f8c71103d 0x640ba85df0bf2 0x21b20bac239033e 0x19020f9c6410cb6)) (q (w 0x16ee22d819f1632 0x1e4c0ad839d07bd 0x98c2f88853050a 0x11fc68a43df833e) (w 0x273c482463b86ae 0x9e430585f107be 0x38fc2dd867707f2 0x182c33b899e87bf))))) (q (q (q (q (w 0x114c2d045bb88a6 0xdcc63345a19c7e 0x191416f84b110b6 0x9e42f685f10be6) (w 0x16ec2d08e3f08a6 0x8e400c83df0fc2 0x158c31d42df82ea 0x115c33b83df8c86)) (q (w 0xe7471f844b0b43 0x177c2fc85150f26 0xfe40ba82df0bb6 0x5d611c819f0c16) (w 0x1a1416fc3671b55 0x2e74322436788c2 0x17cc23083ed17fe 0x67c1b3861d18e2))) (q (q (w 0xfe420b88030bf2 0x1b6c49b43678032 0x13404e8a548897 0xfe40a4800d0136) (w 0x38fc29c819f0c16 0x319c25882730be2 0x269c2f98537173a 0x9e42f686450c82)) (q (w 0x26e22d85370a72 0xb9c04ec2f7126d 0x8e404d880284f3 0x2fa4182409b8032) (w 0x17e440145bb8602 0x14e400c83670136 0x26440ba82390a6e 0x54271409b8472)))) (q (q (q (w 0x16ec0e786da82eb 0xd9e34a82398d12 0x176e236897b0471 0x1ed231dc2231b81) (w 0x194657409b8136 0x1b1e13882a28d13 0xa0a3c9c2fb18b5 0x394006479984ca)) (q (w 0x21b6072896690b7 0x1ace16b86b3050d 0x25f2454c19b111d 0x14542c683571736) (w 0x17842f486210c3e 0x114c68449678a72 0x259c320497d8192 0x14541ce835692cf))) (q (q (w 0xfd449683250a32 0x17842f586210c3e 0x264629b84c90bf2 0xfe420b8461115d) (w 0x19042298990915f 0x114c4be85f9153a 0x259a4c8c09b0192 0x264445485f908a6)) (q (w 0x32445785f908a6 0x355404448a98136 0x2fbc2b584bd027e 0x26f455f496788a6) (w 0x34ec0f949918bda 0x267e22981f38bf2 0x114c2fc89910c81 0x269e19283569323)))))))) (q (q (q (q (q (q (q (w 0x17ac511ca2d06ad 0x25f64c8897c944f 0x223a36fc6df133d 0x1b7c4be488f834a) (w 0xd9a36fc09b0572 0x32c068810d00ae 0x22a436f880692fb 0xd5c5168d088dbf)) (q (w 0xe2c244847f1806 0x16821c5c19f07f2 0xe2e1fc838b0cb6 0x6f413f81070609) (w 0x1686119853312fa 0x168440d865b07bd 0x1fcc22d838b0f9a 0x641fc86df102a))) (q (q (w 0x8e21c5c09b0192 0x22ba1efc4ad1402 0x67c08f45a1893a 0x26c06485a0823f) (w 0x11b41ef45a18716 0x223c16f43df829e 0x1b7e29c811e85bf 0x190c2b289c103b5)) (q (w 0xb7c2ec85df137a 0x12ac21686df0572 0x1fcc0a783df1036 0x641c5846d0b42) (w 0x41c1b3438b89ee 0xd9e06580d101fe 0x20321efc32f1995 0xd9e04d87f106ce)))) (q (q (q (w 0xe2c1b38677100d 0x127436f868486cf 0x17cc14e45a18c92 0x3241fc84171166) (w 0x211a36fc60b093a 0x53c07f876703ba 0xae436f87f30f9a 0x127434285a30b42)) (q (w 0x192400c838b06ce 0xd9e04d80cb01a2 0x259c1cd83a10a25 0x34244d3832b09ce) (w 0xfd44598d13082e 0x19042db85eb0c3e 0x17e41fc8461178e 0xe2e04d80c90c16))) (q (q (w 0x17e42d0c46105bd 0x41c5f9438b8716 0x16de06580d101fe 0xdec1ab841519a1) (w 0x1bdc09d813f084a 0x397a36fc45b1c46 0x173c32988fb15de 0x1b940b1853109c2)) (q (w 0x11b400c86290a86 0x12ac0a68bc489c3 0x206c2708c8b085a 0x11b40e087cd0b6e) (w 0xfe41c586df102a 0x34406484f70032 0xe2e1b3809b0196 0x4fc0fc824110a1))))) (q (q (q (q (w 0x13860b181b883f3 0xd9c1c5867b100d 0x203427b85b68dbf 0xe2c04d86df0cf2) (w 0x17cc546436786ce 0xd9e1b387de8717 0x388c32081f91995 0x7e606484610cf6)) (q (w 0x118430f83d51289 0xc041728b588dbf 0x2041ef46e5860a 0x17e409f87c70eaa) (w 0x118443843df88c2 0x211e1b388108def 0x214640385f911ce 0x116c43885f71a11))) (q (q (w 0x214440f88150cda 0x26c1b380c90032 0x207c754881490e3 0x64438886310a2) (w 0x8f44db485186ce 0x218e35a85990336 0x32cc28f88e31a5d 0x17e4431861d0f3a)) (q (w 0x3245f387f108c2 0x17cc7094863901a 0xfe443182b910f2 0x21445f3849d0192) (w 0x21464d688470136 0x211c431c66b12a1 0x21442d18bcb10a2 0xd9e3da83670032)))) (q (q (q (w 0x1a72423c5f90ded 0x6dc0de803b017a 0x2146659823318ba 0x13042a183a71b31) (w 0x3b41b3463d8c7a 0x223e157811690e3 0x223a454c0270229 0x34da447c01910e6)) (q (w 0x17e44e7854109ce 0x2edc08a800d0c16 0x308c1eb85ef0bd6 0x21cc4478bb71152) (w 0x201c43883670032 0x21c604680b089cf 0x3bb2447c2b71981 0x114c2608cd10ede))) (q (q (w 0xd9c27386770822 0xfd41c581da8edf 0xfd21c5c02d0106 0xcfc2f5835706ea) (w 0x16f42dc851d1566 0x340d48c1315ba 0x48c09282df0716 0x3b445f813f0276)) (q (w 0x28ba16fc60b0bf2 0x28c21c5c163131e 0x233c3c285b98192 0x262414345bd8bf2) (w 0xb7a457c1630f0a 0x2ac216fc36708c2 0x118412148b38dea 0xb7c27348e38bf2)))))) (q (q (q (q (q (w 0xcbe1978c6685bf 0x2872273c4b10291 0x118468448e78bee 0x2d5c601494581da) (w 0x259e2fc84610c82 0x25f6143826715fd 0x1dfa2cac5950431 0x126c0a445b98b72)) (q (w 0xe5604983950286 0x269a24dc9030fdd 0x1ac65dc86b10c3e 0x150c1fa83150efd) (w 0x3245f786410bd6 0x262622985f9119e 0x1ac24c7c47d1811 0x31540ed499196d2))) (q (q (w 0x17a4310825d1736 0xcba4cfc53b0aba 0xcbe22985f917fe 0x1472358c99f0d61) (w 0x69e2cd81a7067e 0x13022cdc2a51629 0x19042f5832f188e 0x319a197c4530bf2)) (q (w 0x1fc24cfc9a7144e 0x2bbc34a49ad97ce 0x994133801b16b2 0x58c5178785050e) (w 0x32c72049bd8a62 0x11844678aff0036 0x341c6f48cf706c6 0x6429187cb02c6)))) (q (q (q (w 0x289c2d0880a944f 0x1f7a2d0c8090bf2 0x1f722d0c5a11206 0x6bc6764a279206) (w 0x9f467b41af93f6 0x9f61828937157a 0x3782518cc5d1c81 0x29565878d4500b6)) (q (w 0x16862d0855d178d 0x2ac60de8197036d 0x6be5ed8575035d 0x99c083801b0e11) (w 0x1e140b18a2f050e 0xddc6c1856e8e13 0xdde2fc888910ce 0x1f544a2890306cd))) (q (q (w 0x17e4320860f132a 0xddc4b887db0fae 0xdde3e4846107f2 0x16e62fc85b9119d) (w 0x150c2f5849b8936 0x219c3218641107a 0x26ec1bb84610bf2 0x219c667880090cf)) (q (w 0x265441b48678bf2 0x26c50f85b9179a 0xfd41f680c90222 0xc346c1856f1a26) (w 0x150c23689bb0ca6 0x190430785eb0c86 0x219c1bb89030bf2 0x289a04dc4610b42))))) (q (q (q (q (w 0x19042a185eb0b72 0x11843fc85f90c86 0x16844dd83770136 0x20e44de87ea8137) (w 0x353c39c43778466 0x15be18285bb0b52 0x15bc3eb890306ed 0xc142568d5b19b2)) (q (w 0x240c3f5437788da 0x1f7c38488088adf 0x25ec02188fa8b53 0x6940ed81dd1c36) (w 0x195c4ca87d51b56 0x19042f6860f0c42 0x16ee25584ad085a 0x16ec0a789450f5d))) (q (q (w 0x1f5c4a887db12e2 0x20f22ddc5f907f2 0x150c2f5861d0936 0x126e2fc86430c82) (w 0x2a1445182090b59 0x26ec230849a8f5f 0x16e42b7449b8b76 0x2a6a2b7c9bb1072)) (q (w 0x176c4bd8a4d0dce 0x15bc4ca88fb0086 0x17ac307865705ea 0x10b432186410a86) (w 0xddc2d784ab095a 0x24042dd85f90c52 0xdde4dd849b08da 0x195c17b89030b51)))) (q (q (q (w 0x11b42fc86410c1e 0x16ec24d837708c2 0x26e2d089bb0136 0x236c4ca82c505d1) (w 0x38c427f899486ef 0x6c224dc34f11b6 0x34d43d444ff8c1e 0x16a62d0880c8adf)) (q (w 0x16ee52b871f06ed 0x356c70d8cd91639 0x89c1188301095a 0x16c22edc46d060a) (w 0x1b9e2ba8bdb1c06 0x29a23eac5f9182d 0x17e45a447d78412 0x259c40547db88c2))) (q (q (w 0x17e42368a210aea 0x26c2d487db08c2 0x265427f8bda8137 0x150c29f8a4689ff) (w 0x16a62fc84f717b6 0x16f41c585eb0361 0xb7c41741b18bf2 0x16f604d8a4a8717)) (q (w 0x13140c78d4f1a99 0x86c18747db8aea 0x15ac16f882f0b52 0x168404d88310c86) (w 0x17ac2dc882d0b7a 0x240c66485430fca 0x1f443fb8461178e 0xb7e2d0809b16ca))))))) (q (q (q (q (q (q (w 0x16f42a18bdb0715 0x1f4441882df0466 0x1f942d0809b04ee 0x26c23089030c86) (w 0x2acc2f587a48137 0x17e40768cc5027e 0x250c55942df88c2 0x3dc09f8cc50cce)) (q (w 0x1a603483948717 0x1a541cac8f31671 0xb9c0a786db0e9a 0x22a2d0c0fd11aa) (w 0x1fc22dcc46101ee 0x127404d85bd8cf2 0x1e9659e8a808ccf 0x1f723e8cc3719ed))) (q (q (w 0x219e23085f915be 0x366a479cad31565 0x25f43c249438566 0x28ba3c2c163145e) (w 0x19bc41e494584ca 0x331455949518ff2 0x25c633382de92cf 0x37f24b3c46112cd)) (q (w 0x16c4b2497d80b6 0x28861998864937b 0x29fc04d45778aee 0x53457d4a27893a) (w 0x291e54084ab094e 0x2882525ccd90959 0x297c1b3883f1aba 0x26ec525814d0f52)))) (q (q (q (w 0xd8c67b4a7f8f82 0x1fac41f81631a0e 0x5343d48a5f06ce 0x25c43e087cb1ab6) (w 0x134c4844a9b8cce 0x131467b85010baa 0xd9c3f5883f02c6 0x353c47d820916c6)) (q (w 0x2a6c523861711aa 0x6431487c114fe 0x26ec51387cb12e2 0x17e41c544d38cce) (w 0x27cc0d7438b88c2 0xe2c1b387bf0aea 0x2caa4f9c5f908c2 0x1fa42d2877f01a2))) (q (q (w 0xd9c23083b7035e 0x1c8c1c585f90032 0x18a45408705094e 0x289c26989f30032) (w 0x1f2c33389bb12e2 0x18643498750876f 0x194c22182210456 0xea42bd84a70b62)) (q (w 0x1f2c00c8629076e 0x134c33389bb144e 0x11842db85a4876f 0x353c2fc8367143e) (w 0x27cc1c58617132a 0x26ec4b88a2709a6 0x2c7a2d2c7cb0cce 0x59447d804301fa))))) (q (q (q (q (w 0x151c25385ab0f4a 0x16941db8349075e 0x18a451384d313e6 0x26ec3e589710032) (w 0x16e41b343b78cce 0x16962bb87fb09a7 0x341c1318aff1af1 0xd9c15c87fb1102)) (q (w 0x1ecc07e80190fba 0x19241fe80430b72 0x127404d86850f96 0x16de3338971076e) (w 0x129c3d2816310cd 0x16942db834b075e 0x18a41db87fd0d0a 0x26c3e589710032))) (q (q (w 0xede33389bb093a 0x353c55d818f0b75 0xd9c41b85751c62 0x19bc230838b107a) (w 0x26ec1db88390ff2 0x26c3e5866712e2 0x321dbc5f9093a 0x2f3c3d687c7130a)) (q (w 0x21b43f781630f4a 0x19bc3e284610716 0x11b423280190c52 0x2fd21c5c46708d6) (w 0xd9c0b187fb186e 0x2f3c3cd8a5f10ce 0x119c23580191502 0xe2c342861d0f66)))) (q (q (q (w 0xedc314846d13fa 0x199c3e589bb12e2 0x1c3a2d2c49d0136 0xebc2a385ab0ae6) (w 0x26ec1c586850b4a 0x11943e5866712e2 0x18a41db846d13fa 0x11b44a8849d0136)) (q (w 0xe2e24e809b076e 0x24240de803b1461 0x2bea1dbc1631dbe 0x2a0425584a702a2) (w 0x168c1c580190c52 0x6dc37481968b4b 0x16140af8de10f12 0x5946a245b792be))) (q (q (w 0x14042ea81b70186 0xbdc38485b7098a 0xb9c1fe804305f2 0xbd4725897a82cb) (w 0xb9c29885db0db6 0x29dc3ef45b7895a 0x10b42db85bb913a 0x23546a781650956)) (q (w 0x10c5d489010c2e 0x17e400c85a507fa 0x14c41c5849d0136 0x257a333c5a30f96) (w 0x1c260af85cf098a 0xd9459e836109be 0x137c38484e48e1f 0x1c3c253835f06b6)))))) (q (q (q (q (q (w 0x14c41c586671752 0x127404d85a30f96 0x2d641db85ba8ccf 0x110c3ab87590ef2) (w 0x6431484a7085a 0x4143e585310bf2 0x24041a683490b46 0x127404d866b1022)) (q (w 0x204466c838b0cce 0x127404d866b0cce 0x227404587de876f 0x110e2dc87ea8117) (w 0x14c40b188510ee9 0x33dc4bd8a7c8b77 0x8242dd8a4d02be 0x191402185430b5a))) (q (q (w 0x29bc18182bd07fa 0x14c4314842d094a 0x3243ba415f8466 0x19144b385430b77) (w 0x187400c808b0bf2 0xbcc342853108c2 0xe2c1db849d0136 0x11b45d4408b8f96)) (q (w 0x375436d8944876f 0x199e6cc890b1a7e 0x203433385b90fbd 0x1a14233846b0e72) (w 0x14c404583b705e6 0x1f2c1c5849d0136 0x1c8e2a38d988e13 0x22c1db8709101a)))) (q (q (q (w 0x26c1c587cb0a62 0x81436d4709893a 0x22744b347519216 0x8cc53783030ea2) (w 0x11ac00c8739101a 0xedc342861d08ce 0x26c1c582f30f96 0x22c38484a3093a)) (q (w 0x1d5c1d7880c8eaf 0x26c04583b70e12 0x2114253408b893a 0x24040b247098956) (w 0x107c3e286530cae 0x14c425684a7029e 0x1dd604587b48eaf 0x149468f80150ab1))) (q (q (w 0xb5c1b388431a0e 0x6431482770f0a 0x149456f87ee8a4b 0x28045b645258bf2) (w 0x16dc52a85d5098a 0x240446a8d4f0b5e 0x107c3ba80fd0a4a 0x10c29884ab085a)) (q (w 0x19ac2d2875707fa 0x22c2d1849d0136 0x353a2acc7cb0716 0x240430b88d502ca) (w 0x16942ac814f0f8a 0x22c3e585310716 0x127404d866b0b46 0x3fc07e852482cb))))) (q (q (q (q (w 0x12b466c842d0f8a 0x1f2c298838b0956 0x26c33585a30116 0x2b7a292c165093a) (w 0x28822acc4610bf2 0x15641b387bf0afe 0x594292814f0f8a 0x22c3e585310716)) (q (w 0x59624e809b0cd6 0x1ec41af835b0efd 0x1f143878559094e 0x5941a48d5b029e) (w 0x22c3e585310716 0x127404d866b0b46 0x43c57a8af882cb 0x14c4722805b160e))) (q (q (w 0x58c58b87ee8a4b 0x13922acc5f902b6 0x1696257835f06b6 0x53c29285590f4a) (w 0x11b423584670f8a 0x18a42d1866b02ca 0xe2c24e809b0032 0x59604587cb0a62)) (q (w 0x58c1b387d1107d 0x1f2c045844304ee 0xbcc0b286850c3a 0x110e24e809b0716) (w 0x1cb46a88b2b1661 0x37f42a1804301fa 0x57c583864507fa 0x6425584ad085a)))) (q (q (q (w 0xa6a0afc2330a62 0x28c43038d7904c6 0x1efc4858de90316 0x16e41b387b10572) (w 0x110c119815f029e 0x1f2c04585310bf2 0x594342861d0c92 0x127404d838b05e6)) (q (w 0x20fc52f836682bf 0xe141d588650f52 0x1f040a784ad0702 0x53c26987be8537) (w 0xa6c1d48577095a 0x127404d82f30d0a 0xe061d787228537 0x14c41c5829b02bd))) (q (q (w 0x57e0b2808b0f96 0xa6e3e0814f0a49 0x1ce452f87510f61 0x15245ba44438f2a) (w 0x1c2c3a88b2b05c6 0x363438287390e4e 0x2c1c15e846708d6 0x29bc18184af0886)) (q (w 0xa6c6598a810466 0x1a1430e85f90116 0x14c424e809b05e6 0x1f2c1c5816508d6) (w 0x18a400c815f08ce 0x199c2dc87b085c7 0x1ce4171814f0946 0x22c29886290536))))))))) (q (q (q (q (q (q (q (q (w 0xbcc0b286850f96 0x11ac24e809b0716 0x1faa0afc15f08ce 0x17e40ad8163162e) (w 0xa6c59e85a48537 0x57c1c087c1029e 0x1f2c298808b02ca 0x292a045c8090716)) (q (w 0x16842ed415f88da 0xdda0b2c0ff029e 0xa6e71888db040a 0x286463b85730b8d) (w 0xb8e2ae85350992 0xdde32982090b09 0xe061fe80431b39 0xe2e4058b6306cd))) (q (q (w 0xab4126c24d0ecd 0x26c50787f08887 0xab418944a3893a 0x212c6a7849a89a7) (w 0x1fc3b3449b8aea 0x149615680ed027e 0xed42d9854311e5 0xab429289ff0f3a)) (q (w 0x168c26984611016 0x19bc40887cb0946 0x2044236849d0136 0x1fc424e809b0cde) (w 0x126e236849a8947 0x15d424d83af1575 0x2034230838b08da 0x19e433785f91022)))) (q (q (q (w 0x1fc4251849d0136 0x12744fb809a8717 0x14cc2de87fc8937 0x26c1c5849b0f92) (w 0x2d0c04d438b893a 0x13ec497449b893a 0x176c40582f50a02 0x3aec1fe87df05c6)) (q (w 0x335420f88d51a9e 0xe9c3e5881102be 0x12ac2568d5b085a 0x22c2fc80190c52) (w 0xe2c179849b0d0a 0x2042171c49d0136 0x126c17184a388da 0xd5c35784a885c7))) (q (q (w 0x106c55985690937 0x356c1d4879d19aa 0x6431484ab095a 0x1a1430e8cb30116) (w 0x127404d82f30b46 0x106e1c585f905c6 0x118407689dd0d69 0x32cc20d84650f3a)) (q (w 0xb8c2d186850c3a 0xbcc24e809b0bf2 0x292c40842e38716 0x356c00c86291502) (w 0x2ad42f58ab28837 0x20440b287df09a7 0x12741fc84170f6a 0x12ac20d855d095a))))) (q (q (q (q (w 0x26c3e5880d0cd6 0xe2c171808b093a 0x16c62e801e82cb 0x1a3418f81e903ca) (w 0xbc438b87250dd6 0x16b410487b501fa 0x19141fe85430086 0x8cc5378303057a)) (q (w 0x1a14324861d0f96 0x356c21681650b46 0x26c2fc80190956 0xbcc04584cd093a) (w 0x20320b2c2e30716 0x1c7c17841e9876e 0xaf43d78a57039e 0xc0c30e8899075e))) (q (q (w 0x168c1198a6f0d0a 0x11ac23387cb03d2 0x17e4314816508da 0x22c266849d0136) (w 0x1a20b2c38b05e6 0x3b435a8245117e 0x5441fc879d08c2 0x26c335838b02ca)) (q (w 0x522034c80d093a 0x24c32285690d5e 0x18740a8879d0d6a 0x127417985a30d0a) (w 0x127404d80ed0bf2 0x22c1c5816500d2 0x53c3da406988c2 0x53c03487b483d3)))) (q (q (q (w 0x257a034c38b02ca 0x320c55981dd0c1e 0xe2c2fc815f1d76 0x13dc2ae85a30a3e) (w 0x1a44088d030992 0x22c24e809b0cd6 0x171c1e0844e82cb 0x1e7435a82450b1e)) (q (w 0x13ac192816502a2 0x11840768d030992 0xe2c04585f90aba 0x1a44e380690a3e) (w 0x105c269836682cb 0x12742ae83f91a06 0x271c0b280690116 0x2ea44e3408b80d2))) (q (q (w 0x26c034808b08da 0x19e46664069893a 0x26e2ba8d4e8117 0x22e16f808b00d1) (w 0x59607689930d69 0x2042122c66b17c1 0x286c3ef42df90c6 0x1b6c5d38b3885c7)) (q (w 0x1af434b86eb0e96 0x13ec4af431f8d72 0x2f406186b30baa 0xb9c021831f0202) (w 0x185c46a8d4f07fa 0x4143f889011502 0x12ac2568a4b0b46 0x231c3ef41019ab6)))))) (q (q (q (q (q (w 0x643148101116a 0xb7c0458069035a 0xabc6d8879c8203 0x1fc418fc15105bf) (w 0x40604580690202 0x20341da81650f39 0x12b41d3810100d2 0xb7a0b2c4ab085a)) (q (w 0x1e7216fc80d076a 0x1fc40a880ed07be 0x22e0b281010116 0x318a080c6791875) (w 0x3b423b416588c2 0x230457e42b7856e 0xabc16f853b0717 0x1a425684ab085a))) (q (q (w 0x118415b408b8116 0x1a4045831f0fe2 0x22c23288a48117 0x22c236881100d2) (w 0x16ac1b28a808117 0x3440658698856f 0xc7e04587b485bf 0x238a15bc2b7095d)) (q (w 0x27f447143b78cf2 0xe521efc6291002 0x1c5c38d868d0e96 0x3f42ea826505d2) (w 0xff410484fb01fe 0x335420f88d51a9e 0x12ac6ad83df1496 0x26b43148019095a)))) (q (q (q (w 0x3d40064395863e 0xaac390886d08ee 0x10b403483950ffa 0x353c38343958956) (w 0xf7e14d85750e2e 0x1eb420dc2ab1269 0xed41ef844f9002 0x12b46ad83950752)) (q (w 0xe563ef89ad00d2 0xe5404583671015 0x10b4122880c872b 0x67434442458956) (w 0x1e745b887c7001a 0xfe4198849d082e 0x32cc216808b00d2 0x12ac1fe85f90c3a))) (q (q (w 0x171a122c395048a 0x9f4404853b0aba 0x13ec18285d50436 0x353c2d082e70ae6) (w 0xe9c408890111aa 0x356c66a841f01fe 0x18a400c8333095a 0x5ac0ba43df8956)) (q (w 0xf7c034417592ca 0x20421efc80d063e 0xf7c66a841f132a 0x64314884b07fa) (w 0x1f7c25584ad1ab6 0xd9c4058395048a 0x1dc436642458116 0x43c1fd8dfd0026))))) (q (q (q (q (w 0x119c23582b6872b 0xe563748394856f 0xe541efc0d11bf9 0x119c52b82b6872b) (w 0x218c40642b7872a 0xe542518244872b 0x18742328c64872b 0x9141ca82b70ae6)) (q (w 0x6403481ad063e 0x1f7c12284a30c52 0x91604583671016 0x2fea15bc3310a11) (w 0xc5446443958cf2 0x150c67b84df02b6 0x107e26285f90c8a 0x11de009801509c9))) (q (q (w 0x9160348cad0489 0xc7c122814f1359 0xaac49a87a88947 0x1fc4269c2ab11a2) (w 0x9140a6814f00d2 0x24d43d644df863e 0x64a272c2ab0626 0x2b4438d8041080e)) (q (w 0x118427f829b1c62 0x168c27288010d0a 0x12742fc84a309be 0x5340a78069035a) (w 0x1be2251c31f048a 0x134e31484d313fa 0x168c227861d0db1 0x113e232846d09a6)))) (q (q (q (w 0x128c3fd841b0f4d 0x22c0348367089e 0xc7c122814d029e 0x422045c069195a) (w 0x23640454245989e 0x106e697808a863f 0xf2c1b6836909d5 0x128e084808a889f)) (q (w 0x15743f88679178d 0xe246a744d38946 0xe5408f880089bf 0x147c1fc818d06ce) (w 0x1a4269895d0116 0x147c230838a823f 0x22c03484a3055e 0x335426f880a8717))) (q (q (w 0x57c25584ad1ab6 0x59440881e908da 0x22c00c86290716 0x300208fc4a3023e) (w 0x47c4ae808b0a3e 0x47e18f808b80d2 0xd9a045c08b0835 0xe741a280bb084e)) (q (w 0x47c0458d63190e 0x2022034c3f900d2 0x22e33b87cb1312 0x240a08fc069100d) (w 0xc7e08f81658cee 0x47c681808b0fbd 0x240c08f845318be 0x2b6a045c11f0cee))))))) (q (q (q (q (q (q (w 0xa6c0c786190456 0xa6e718899509fe 0xe9c2d5854317dd 0x15d414d8465097a) (w 0x17e45f38811101a 0x202c3f88453138e 0x1aec3e5811f0116 0x1f6c408429b823e)) (q (w 0x6c45f0857705a2 0x1f7c404890b02c6 0x271c3e58453101a 0x240c14d811f0116) (w 0xe2e30e863c8363 0x353c23981dd14a1 0x106e2d48bdb1896 0xe2c408857509fe))) (q (q (w 0x20343da82330822 0x271c2fc86290f96 0xc4a1c5c4cd08a6 0x8cc75185750836) (w 0x41415c87cb101a 0x22c4e386290716 0xa6c179811f08a6 0x6c648181b1099a)) (q (w 0x14146a78deb1d01 0x6bc2a4854707ba 0x202440884c50aea 0x22c4e387cb101a) (w 0x47c0d8866d0536 0xc1405181bc8717 0x1d1c0f581e70772 0xd7c56b8707150a)))) (q (q (q (w 0x8cc6a78bdb1896 0x1f2c40688110aea 0x6c4336838b099a 0x22c4e380690c52) (w 0x2c5a045c29b023e 0x22c40540a38bf2 0x1d1c72783b88117 0x151c39c87071c36)) (q (w 0x6c62d685b10a92 0x79c3a38df10379 0xd7c56b8a850e0e 0x15d46a78bdb0b62) (w 0xe2e1ea89468537 0x1a3220dc20b023d 0x64c2ea86e104ce 0x22a213ce370c9e))) (q (q (w 0x1c0220dc7f10836 0x45c4d9811901c2 0x47c04582af0822 0x8bc5ed40e18f6a) (w 0x353c19a8d6b1baa 0x15d41ee85771342 0xfd2251c2e705ca 0x17446d944d381ea)) (q (w 0x26844328653066a 0xff226fc2e705ca 0x34416344e58a02 0x219419a84271ad6) (w 0xb9426286511342 0x3f447a442785ce 0x25542c08d8719de 0x342a27dc6591202))))) (q (q (q (q (w 0x13ee4aa84fb01a2 0x47a0b2c1650fbd 0xd8c13e44ff955a 0x5a408384e319ee) (w 0x175470d86db0896 0x141c19a80fd0d2a 0x131426f864d09ca 0x9e20b4c2e705ca)) (q (w 0x5a4000817501a2 0x168c0b4c4c5084e 0x13ec23281f284f3 0x18a413c867708a6) (w 0x47c27f81ad02ca 0x202404580e10836 0xb1474441658212 0x3f4003871b05e2))) (q (q (w 0x272003c4c51c6e 0x3fc003817501a2 0x107a003c4c51c6e 0x1c3f2846101ee) (w 0x1e03488350c3a 0x1a5422580c90ea9 0x20c472787a301fa 0x1e4a04ec8350c3a)) (q (w 0x24dc18d874d0772 0x5d406884e30896 0x15dc262809d02d6 0x20c472788350c3a) (w 0x30dc2d6409d81fe 0x118404e82250af2 0x20c441a861d0bf2 0x32b43f2409d80d2)))) (q (q (q (w 0x2ab40348007013a 0x22c20d81650aaa 0x1bdc41e400781c2 0x1a42fc8007105a) (w 0x2762518168800f 0x361c0d88b111ad5 0x26842a883350ba2 0x20342ba83dd10aa)) (q (w 0x27427d847308e2 0x2760d680690c52 0x5a60d684a31019 0x24720baccad0fd5) (w 0x154419a81b11622 0x15dc1ee8d4f1342 0x2740b481750aea 0x1c40481ad00d2))) (q (q (w 0x106c07081650aaa 0x1ac438140078116 0x2f6a04ec67708a6 0x1b8411787070a9e) (w 0x26420b2c1931ad6 0x9944cd416998a2 0x1dcc17a86e682eb 0x64e0ba86931ace)) (q (w 0x8bc16b817317b5 0x174c2e788550326 0x15d40ba81650a0a 0x89457886aa82e7) (w 0x353c1998173039e 0xb9c0b241738aea 0x173c50b885508e6 0x5d40b985090a06)))))) (q (q (q (q (q (w 0x15d407f8d4f01fa 0x6b431484ff101a 0x1c08f809d099a 0x386070841b0116) (w 0x1f7a0b2cc750fbd 0x3840b2817381ee 0x27446c808b000e 0x202c0458007023e)) (q (w 0x259c2f589f4800f 0x2762448dac8117 0x1a600380690edd 0x59618f80e1823e) (w 0x22a0bac1a90545 0x594070811f08a6 0xa4a045c0e101ee 0xfaa0b2c64509d2))) (q (q (w 0x15ac0068357034e 0x187c07380f90ad2 0x310c3ea86430bc2 0x132407087f10cf6) (w 0x47c22980070116 0x56c54881b68327 0x8cc051826b034f 0x182c62f89c7101a)) (q (w 0x1c0c980690f96 0x1a608f84530116 0x273c4298211038d 0x9b4006892d03b6) (w 0x161a051c5e704de 0x1cec05180f702ca 0x2284229825d02fa 0x14dc2fc84c902f6)))) (q (q (q (w 0x22c08f806901c2 0xe742cf4007800e 0x2c6420482150a22 0x181c33186650bd6) (w 0x144c2b381da80d3 0x17a43118625158a 0x19cc2c589f91b52 0x28e21b86368117)) (q (w 0x281a070c1511305 0x150c5d7411f8b1a 0x5f62448a2882cb 0x1a9a0c9c3630aad) (w 0x14bc2d641b18cfa 0x17640e241f38a8a 0x17842f389c0838b 0x111c47e8d148423))) (q (q (w 0xaac46042158dbe 0x187c45c842a845f 0x43a12ec447024a 0x13c15142798072) (w 0x19ec23d825c84fb 0x1f8400c87e284bb 0x35439887ce858b 0x6441187b90382)) (q (w 0x330c45382c50a86 0x332422386410bee 0x19ec12e8e230c3e 0x1f4c2dd87cc85e3) (w 0x10941b381c10276 0xbc410a8813102e 0x150c16285f71986 0x9747118cc90c82))))) (q (q (q (q (w 0x19ec30f8447114e 0x33dc2a18e22842b 0xb1412ec81902c6 0xfe433d88a706ce) (w 0x1c3f042c5800e 0x205c22d82c485e3 0x19ec0e080070f9a 0xb142fb89be858b)) (q (w 0x14ac14d42c58cf6 0xc3c10d80331036 0x7043e684cd0c52 0x1c3db881f1032) (w 0x19ec24e8a9f06ce 0x205a019c2c50c3a 0xd9c0e087cd04ba 0x19ec0198a9f05e2))) (q (q (w 0xa945da4033800e 0x19ec205832e84bb 0x233c2fc81f88537 0x1f8c3e788230a62) (w 0x7e633d84530536 0xdec1ab84810c35 0x388c09f8cc50537 0x14c433d88cf0192)) (q (w 0x1f343f0845b102e 0xcc12e81f91026 0x120420141f9842a 0x18341e9840b133e) (w 0x200c33d8215100a 0xce105803303f2 0x320a0fcce2f0ca9 0x201212ec4ed03ea)))) (q (q (q (w 0xce01982c58032 0x1f7a178c4850979 0x19ec3e58809119e 0x82c22d859b16ba) (w 0x4fc14d8d088417 0x116c711820b0192 0xce01982150cf6 0x116c019867b0d21)) (q (w 0x181468740339dca 0x8562f08a628417 0x31fa14dc44d0715 0xff218dc5970676) (w 0x354a18fc8830d82 0x1bba197c2db05a6 0x1a1219acbf71642 0xe2e32186450c3a))) (q (q (w 0xf76749804f193d 0x100a1f5c2dd1585 0x17842f5860f155e 0x107e218834e8837) (w 0x88e111822515f5 0x109630080f71155 0x109e1ed8273018d 0x156a223c0110fe9)) (q (w 0x2982225c6f50efa 0x22741474453875e 0x9c45c144a384ee 0x138e56085aa89bf) (w 0x56c2e8816509dd 0x59616c82870506 0x139600c80071029 0x239a274c2d905fd)))))))) (q (q (q (q (q (q (w 0x103c25f44fb8aba 0x13fe1b28d80897f 0x82a280c86908e9 0x8cc0f9420b8906) (w 0x14962b484f28a0f 0x228a297c2d917bd 0xe9465b453b870e 0xe960a48605073e)) (q (w 0xb822a7c0cf1c79 0xd1a2aac51b0e26 0x120c25f45598726 0x2e7c28144bf8cea) (w 0x10c45c445858a0a 0x163e34386608b0f 0x10922cdc4831385 0x32c0aa442588aa))) (q (q (w 0x103c469459f81a2 0x169621686368b43 0x16a606680d30d29 0x16122dbc61112c5) (w 0x1cc22dcc73d0e66 0x7bc4eb45bb8a8a 0x176e2088e268b7b 0xb2a30cc18515cd)) (q (w 0x220a31ecc8f07ae 0x2f72320ce490af6 0x38dc5cc40f181e2 0x25ac517464f898a) (w 0x19ee2fd89b88ccf 0x47a344c439095d 0xe64057411f8676 0x8cc27443998172)))) (q (q (q (w 0x1a362e889ae89d3 0x1002348c7270641 0xd5a1d0c39d0742 0xd5a358c45f089a) (w 0x78c18246b988be 0x13243c846bb83d6 0x5560aa86f28d7b 0x12bc25583830775)) (q (w 0x1b065c1867e8777 0x269a366c47b1891 0x11341f846df891e 0x1ba618a8d068dcf) (w 0xa1a2edc0ed0bb5 0x2cba37bc1e103be 0xf4425746f98ce2 0x232c15143d1886e))) (q (q (w 0x1414281818b0662 0x28fc59285b88e03 0x1c0e11881ba8b73 0x2fd2383c39f1bad) (w 0x1c2e2a48bdb03be 0x268a387c34119e5 0x137c1854713892e 0x1c7e11a8da68617)) (q (w 0x1c4a390c2cb19d5 0x9d406347138c0a 0x47e304811e818f 0x269c13ac55f1821) (w 0x1cee22f83ec8e47 0x1f823a3c60d0811 0xd123a5c7e30022 0xffa1a2ce9307ba))))) (q (q (q (q (w 0xe4e1cb839310ae 0x25021cbc4c51595 0x10221ffc66f0c0a 0x2a642dc47518be6) (w 0x124c3028b048b73 0x14d408f47558b22 0xdde1bb8656823f 0x3032031c06310e1)) (q (w 0x3d442d47578682 0x228c16d82e88edf 0x195c44182091dd6 0xba639c871d0c22) (w 0xc0a3b8c44d10f9 0x2d23bace1b15a2 0x24c45274779811a 0x1e1631186628eff))) (q (q (w 0x1e462fe832b1681 0xdf23c9c6731651 0xdd4196479b84be 0x17441f547a5805a) (w 0x34b452747a7922e 0x1ebe04f81428f5b 0x1ec613881230546 0xa8a3e0cc9306f9)) (q (w 0x10042f983311c4a 0x5419047c98806 0x11141a5843e8f9b 0x17fc26480c4887f) (w 0x3161ed83d70bd6 0x39c4f182890ed5 0x182c06282cb0d36 0xa4a062c5ff0992)))) (q (q (q (w 0x6940ed818101c6 0x31606285ff04d6 0x314144c26b0545 0x60414940c58c16) (w 0x76a34dc5ff088b 0x1dac14947d1951a 0x182c0ba476b830a 0x343eac26b0fa7)) (q (w 0x9ac264876b018a 0x2584006476b8bfe 0x13240ba800d030a 0x182c3b580c504d6) (w 0x182c1a08b36818b 0x31429a880c8ed7 0x1f761ec89128fb7 0x6141ab83290a49))) (q (q (w 0x3cc14945258bfe 0x20123f0c00d030a 0x11fc0a247e38022 0x1f8c40147e5824a) (w 0x31428782888fd3 0x9ac3e842898c16 0x9ac31e84450fa3 0x132430585ff01ce)) (q (w 0x111622e864481cf 0x18f62ff81811939 0x18623f5c0071009 0x17fc3ea800d01f2) (w 0x34e431340e781ce 0x17d420c82cb0852 0x3e61ed8999084e 0xb3c15489db0019)))))) (q (q (q (q (q (w 0x182c0d342cb84d6 0xa4c062851f04d6 0x69e11985ff04d6 0x1f6a07ccec101f1) (w 0x182c07c41a7834e 0xa242ff826b0992 0x5d400640f981ce 0x182c149818502eb)) (q (w 0x1f3c07c85ff04d6 0x31428f80110a6e 0x3e60738803034e 0x182c07180f302e9) (w 0x37c16541a784d6 0x3e60d380f88597 0x3e607c86cb0fe1 0x69e15482cb1185))) (q (q (w 0x69a162c2c51005 0x344c31e41a78bfe 0x12c424087d106ae 0x17d420484190c42) (w 0xb143ee83db1332 0x3e414480e7034e 0x182c264826b0bfe 0x1f7429281748597)) (q (w 0x17fc07c80e7058a 0xb2c30584c904d6 0x18fc25a864482eb 0x9ac28682a2859f) (w 0x2822213c0c50c16 0x10a668281bb13d6 0x2ce04a83bf0165 0x8c05984290f95)))) (q (q (q (w 0x15ac149825b0052 0x6a400682cf030a 0x109c28e818b034a 0x120420484010bd6) (w 0x39c36581a7058a 0x147c29a85370512 0x9ac2ff80f9018a 0x5d4165860b0992)) (q (w 0x14740d487e08053 0x5d401484190742 0xa2407381a7058a 0x132413585ff01f2) (w 0x104a014c2cb0c16 0x1874059c2cf088a 0x3162b485f70682 0x18fc059865d0811))) (q (q (w 0x17cc062851d0c3a 0x6a4264860b0fa6 0x2ce1ab85690bee 0xdf425b829518e1) (w 0xc3c15c40c588a2 0xf4c204865d0532 0x182c28e80c5082e 0x13242798c6f0352)) (q (w 0x31664380290bfa 0x97a073c2ad0611 0x104435c837d1d4a 0x31bc0c385bd018a) (w 0xa42fe89a709e6 0x6a42648c8706ae 0x34e420c40c5801a 0xa642f982ad082a))))) (q (q (q (q (w 0x235c69c40f98546 0x5d620a84190572 0xf9c00d80cf17a9 0x4443b8437170a) (w 0x203c3ef8359006e 0x3e40ba851f099a 0x321c264860b0a32 0x200c014800d0352)) (q (w 0x340598357018a 0x76c13887d28037 0x14742cc801b0ada 0xd5c0d484c90c16) (w 0x269c275401b801a 0x76c20a856d018b 0x177c138850b0b32 0x19d458c82a30cc2))) (q (q (w 0x76a07cc4c90c16 0x26ac0bb81758d8e 0x69e30585370d8a 0x269c0d382b90531) (w 0x3e401484150bfa 0x6c0d483570682 0x6c1a08417001a 0x25d43cd40f9801a)) (q (w 0x61c0f7856d08be 0x1241ab802918de 0x269c006801b009a 0x163a12dc0f90822) (w 0x142c3b38b19055a 0x96c27984f10ada 0x182c2fe89a70822 0x2cc1ab81a90992)))) (q (w 0x2ce07c800d0036 0x4fa12dc1a90531 0x15b4275825d06e2 0x13242ef827103b6) (w 0x44401425d8052 0x4bf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,16980287575),(8,6980034645),(12,16979255381),(13,42374010715946587046487032429882261636),(16,120960775823493),(20,15504023733),(25,16980385985),(26,8412530502476195242009),(30,3689691127350883926025),(31,1085469776657350801),(49,936832844864520327),(52,1153061708447334615),(58,92369178460297),(59,1080969475564830864),(61,68726724984883),(67,67707742059752016688914580),(69,9408947495606926762177),(77,572019281995980887),(78,1153045213960863951),(79,113260906021007),(81,563017030140862524),(82,5476443726140886613743508215889926),(83,69827377356839),(84,140753663172794),(85,1783487578738401321),(89,347127895785034441084821801195192401936516),(93,15503630505),(95,628947897750361596845895303334),(98,604186074354943536047425495246),(99,945858736420978835),(109,468396903785209861),(112,436884902009708561),(115,12953452697),(120,959367887847833753),(124,42374010715946587046487032426795253892),(128,76473450484245892672528553),(132,15436906601),(143,1085494519158989007),(148,1126021967399051411),(149,137451504287891),(154,4169432591651031081001),(155,106115020169364),(170,26296276606120508650569732),(171,4685909891720541315093),(172,120957957406868),(175,572010484829118496),(178,70126147029208501911461908),(180,42540427911505465924770331834147274921),(185,14295408692),(186,135251608567974),(190,1013430876934627473),(198,1085494518151979161),(200,1085493417432424617),(201,13429734148748914237484),(202,15369412777),(203,1324114368627269641),(211,77078024051998001307394214),(215,4685981960860659916841),(216,132506252222633),(223,9798991877),(224,17181450409),(225,9003096601389706879145),(226,2007227),(228,1044928033289609351),(233,106115288473640),(234,220455974060076),(236,9003038031501988372648),(244,83569393803297),(246,1148555360442638431),(248,3689763195391356551244),(249,4612194985665198686249),(252,4685968447862754230310),(261,1148557009174143191),(263,990910679573217428),(264,2023611),(266,138003206561990),(267,122060220833945),(271,14905541237437054328885),(273,27203819665191654117482543),(276,572024227247915055),(278,2271852729299684337512623165022254),(279,12953444521),(284,14905541230836763238432),(288,9445872510600199282833),(289,9445872510601608790209),(290,1148557009375510633),(294,127006546526353),(301,15503655047),(302,574474002144031314488587518100),(303,14227931223),(304,1071984270166769830),(308,83569058422837),(314,9003096602489420095684),(316,17593863929863),(318,135253286338695),(325,101167217803412),(328,1031425481885646996),(332,1507494),(333,17114554581),(336,16510288053),(347,896276805966422054),(351,572024230469156911),(352,46734009344021),(353,1842018978516606982),(354,16980295892),(355,454899300049461268),(356,14905541237436853002284),(358,563017031214342189),(367,1842001386330562566),(369,17114013748),(372,38388006882170751916015677),(373,174830805057599),(374,4648867771589467684908),(375,549494684507324453),(376,1153045214430683344),(382,722988418703555085364703068164),(389,1153054008711512243),(393,6788973838407178182750),(396,1139543212782469326),(397,9408884439714182652111),(399,70126220681077911467049047),(407,314474552415622775944287592494),(410,14610384306913283522592),(418,9408924972111030304974),(423,224306412503116),(430,4612235519711716900941),(435,1139537711398584407),(443,110621398517234025747955790),(448,3763559178885583716428),(452,499957289911566423),(453,76473561182726933536538816),(455,12013584516),(456,38387453479846891496267846),(457,77380661294731738014687439),(458,1139543209829376169),(459,563012082741321796),(460,932341889620869256),(464,131406136795343),(466,140202632470735),(475,139104395894977),(477,101553901355201108105232400),(487,7423676388582859890083266424193084),(488,563003285440143392),(494,1148550411634647175),(495,1842020079907315733),(501,562979093835259945),(503,990910679573102740),(507,9261364524272049627284),(511,1148557007630491841),(512,122060287959238),(514,1108004270019068111),(515,3285287),(525,1130522268155240510),(527,15053106167432971141196),(528,563000534983155748),(530,123709488275637),(543,1567320846489067604),(545,127006546272401),(546,9335178535360133767373),(547,963875880353570880),(549,37480722248663321169739820),(551,604187283280763150677002821838),(553,4169459613798752854093),(555,139103322218702),(571,486445941138726917),(572,1085481321462112396),(589,140202363945105),(593,9002839869819446304852),(596,14899863697),(607,9408852905719489896601),(611,15101190289),(613,68725651152941),(617,9003002017000365523077),(618,132506252222617),(619,454917993894551572),(623,132504104624305),(624,3837377660033761067016),(625,2292179711696996144672912345350188),(626,139103254085719),(627,141302345441422),(628,4612194960923569856553),(631,1062977070777794724),(634,9445818456959444811983),(636,139100570427526),(637,1139543212379906212),(638,37782953708079374922121269),(639,4021822604766240997454),(640,3542202753600629358668),(643,4612194985665198825513),(651,126459138875433),(653,1837521980522930254),(663,4686035998007666155573),(669,28715308972093318854197292),(678,17114267700),(679,1787975784867209222),(680,69826370846779),(682,2515258979331090100191407926362156),(684,126457864577158),(691,633898146676441616215547707565),(695,1080943082923106385),(696,623995533130310267332200071364),(699,4169432591651232735311),(706,98531513050719486512644174),(707,68726725288027),(708,38085258954455229361668140),(714,8892262985419638227086),(717,1148553160010948821),(718,1148555360443424943),(719,1824005681397833749),(720,123709488152729),(722,121504424476732),(724,1824004580007124998),(727,571992889958408224),(730,135802035544212),(731,572025879736918108),(732,21103786617748996635670169237431427104),(733,4612194980714175078420),(737,9445818464106941382829),(738,77077581330138582339649705),(749,123709353918617),(781,9335137992517187502287),(789,131956696866901),(791,1085495069048668326),(797,3578961118363446878225),(800,4686036006805034360880),(801,140754468831452),(803,382838957635182617),(805,14899593388),(807,3837386693622905561120),(813,1139543211977179343),(818,140754603065566),(819,4612140932571314167849),(829,1139548706783535252),(833,1148557009576927452),(836,563003285104599072),(837,1148555360443678939),(838,563012082606768179),(839,218254266122244),(840,1787975236655292420),(841,213858904293420),(842,222652312633348),(843,3318039),(844,224851335888900),(845,1031423832416952468),(846,885524789128048197636),(848,3318025),(849,3350793),(850,67707742059747067812692100),(851,140753663172777),(852,16980353120),(853,4685981960860726730799),(854,3318031),(855,17114587340),(856,14832804046),(857,292763115857379348),(858,120957957210257),(859,3350805),(861,59927746158624),(862,1044962122512515238),(863,140754468831411),(864,77682855991259633280303281),(865,864790645398552640),(870,1108009218089877719),(871,3318049),(872,508960090515578897),(874,3219749),(875,3252517),(876,1148555360040960222),(877,1819489987679658030),(878,3350821),(879,8449613206687674122437),(881,3252519),(882,14905541204448148529184),(883,9002997515050207035540),(884,887265758219247657),(885,216057927548972),(886,1787960941393371154),(887,217707194990636),(888,1765446242529656878),(889,222105241501740),(890,224854020571180),(891,29140346839060),(892,77077913376038260135559344),(893,288265014660677676),(894,1004420927289540672),(895,14429864102),(896,74356907868073936775077986),(897,3837215523849904463880),(898,213861052039244),(899,15436669071),(900,831929559901816493596499083329),(901,572019281996062765),(902,68723436593188),(903,1040450275608535175),(904,29139474219027),(905,140203907539137),(906,1153060608197492910),(911,4169432557562143907857),(912,628949711360505988119847649435),(913,604187585475324561788092661965),(914,3219781),(915,3252549),(916,139103053758670),(917,3318085),(919,869294244891926676),(920,486444288650321940),(921,3252551),(922,3318087),(924,222657145061452),(925,9002984002601856114884),(926,217709342736460),(927,224307217989731),(928,222108194734179),(929,1148555360443547855),(930,37783101313563761207640132),(931,122060220809414),(932,29319956398883712532529156),(933,963886880570277940),(934,3318097),(936,1108007568553853107),(937,4686022496006420889647),(938,1148557009375387855),(939,1040450275608510599),(940,3318109),(942,9408979023553701355727),(943,563009333223759925),(945,468412297619251205),(946,3318111),(947,15503655084),(949,1044962122311327879),(950,1319609671501783044),(951,14295408774),(952,120410818642060),(954,122106193677446371126640672),(956,936845489248239751),(957,37783101318059662709833774),(959,990898032773046412),(960,134702322122836),(962,1153061708849987803),(963,67623992074276),(965,15301681193),(966,18135842856281024290144260),(967,18135842856281025699545094),(968,8449599695888791535749),(969,1148550411634589889),(971,120960574431366),(972,32989308690452),(978,14228693133),(979,4612194960922965811241),(982,106114751537294),(983,113260906102928),(984,135253756174480),(992,40546241087151246336802813209816236200),(995,120960574431365),(996,74357129233564145680187495),(998,1459212463857246217),(1001,15503605895),(1003,567514580172357676),(1004,508966138500735024),(1006,76473634987712128990503090),(1009,14362148949),(1010,15101288590),(1011,9408965512754752176350),(1012,14363033704),(1013,16980295893),(1014,46731727372293),(1059,140204712927445),(1061,56631359103055),(1062,37782363340203724858834988),(1063,69827377741886),(1065,1071984270166614182),(1068,4648867771589668995111),(1070,1148539965267435730),(1071,69827377725500),(1072,12147908748),(1074,495453140528439366),(1077,1153061709319930076),(1078,14765695123),(1079,9408852909568586088641),(1080,936828446482432135),(1081,119307280056404),(1082,508967237945262128),(1083,119307280056406),(1084,17114267826),(1085,508942496047505425),(1087,14429913266),(1089,69827377872990),(1090,1108009217821393049),(1091,69827377872958),(1092,1153061709319930092),(1093,4169459613798484017169),(1094,1035953273654026336),(1095,869287647083921543),(1096,106115355779241),(1097,722987208486467894123423760388),(1098,30225285519868054475153412),(1099,1067408640581115924),(1101,117108257234996),(1102,84122639433780),(1103,1153060609002873052),(1104,9335083949870810767524),(1105,3320765255823988736044),(1108,972885831676231813),(1110,106114214731911),(1111,544758907138607916221928480809),(1112,9445872510600199151790),(1113,33854018585804027250196524),(1114,101715093651496),(1115,224851738640390),(1117,140754468872397),(1118,14094074003),(1119,1745043),(1120,12349464745),(1121,134152768102548),(1122,134154714284213),(1126,468430992873914404),(1130,69825498669118),(1131,14161477798),(1132,16108011625),(1134,15503532083),(1135,17114603662),(1136,118209849475238),(1138,10268876934),(1140,972878685924434053),(1141,1144037465017344142),(1142,201766424133708),(1143,33854018585810625662386222),(1144,9445881522749001547998),(1147,69827176046639),(1148,4575080795294830805029),(1149,69825498636358),(1150,16980336855),(1151,936861432166858888),(1152,69825297129531),(1154,8560329705974331154566),(1155,139100570427539),(1156,3837377660034230853670),(1157,4169419059958408093734),(1158,140199276650649),(1159,120956547899525),(1160,69827377856604),(1162,140204578291884),(1163,563017031214440493),(1164,508960090515308561),(1165,130300517498972),(1167,131956697178221),(1168,117661570228367),(1169,1818843),(1170,68727664713805),(1171,135252279673004),(1172,32946549349750620708782124),(1173,134152768102564),(1177,125350030385157),(1180,4538191810746502094868),(1181,563000535318700052),(1182,4612122914324849532953),(1183,15503515688),(1185,972894630453878937),(1188,382835108740366361),(1189,1062946280693858449),(1190,79172421296209),(1191,436871705521192977),(1193,9335097462319832473764),(1195,140204712902849),(1196,13826097307),(1197,2072763),(1198,140204713058535),(1199,314473646348514927369418973228),(1203,9335178533160573640852),(1204,936845491127328910),(1206,1107986667429863444),(1207,8892267487367984693388),(1209,16040525999),(1210,72543814246061062355009672),(1211,936832844864536709),(1212,14765744276),(1214,1842020079102009353),(1215,4649007398023202455628),(1216,1148553160883421371),(1218,14899355783),(1219,15101165767),(1221,8302025743849005637831),(1222,1067415241476603952),(1223,77380661420846272550281435),(1226,572024230469492830),(1227,120957890101393),(1230,79167588868105),(1232,495453140528439334),(1233,1148553161084747969),(1234,1026943871617933408),(1235,1031444175731146949),(1236,38387490413869084560539692),(1237,1148545463832322223),(1240,4612194982366663966756),(1242,101167217803417),(1243,1071953480082833553),(1246,238713322386694149),(1250,101167217582213),(1251,16107503721),(1252,15435898921),(1253,1153060609606951141),(1254,8855473099851636269140),(1255,9076843046387410083975),(1256,1163359),(1257,572025879736934494),(1258,1071984270166655142),(1260,131956697014313),(1263,1139548160853287093),(1264,106115355836561),(1266,828719509262376968),(1267,4685981960860727042096),(1268,1026913084218613784),(1270,14899675311),(1271,120957353230469),(1272,1139548160047939758),(1274,1026941675615436981),(1277,486445391383175204),(1278,1157494381789184064),(1279,131951059410985),(1281,1139534415213011092),(1282,1108007568621101235),(1285,9445881518900375175340),(1286,3689754181594427990020),(1288,16106987561),(1289,9445881516150925017260),(1290,9261364533069014925476),(1294,9003096605238333579428),(1297,9445872513899338350798),(1298,15301746793),(1301,292756517445337105),(1302,1153060609606852813),(1303,454896551270432809),(1305,4612194980714644938793),(1306,1098979476296319109),(1307,1747442840008957956),(1308,9335079445719279796372),(1309,8412706190696794882196),(1310,4612172464368527310884),(1311,508960089911697440),(1312,1108003719927611487),(1313,563000534983155732),(1314,31131979875570177766735876),(1316,77380587534779237883355304),(1318,4575067281746565644332),(1319,106115355779217),(1321,102266259513485),(1323,1837530776884428881),(1324,12147925126),(1325,120960037789844),(1326,123315119582654135588864081),(1330,119860458823823),(1331,47280208003076),(1332,567488191557648428),(1333,140199880671404),(1334,200664764760108),(1335,508942496047636512),(1336,27203708975707367282163756),(1337,968373436022988947),(1338,14429888659),(1340,33853944789827131569438764),(1341,12953493680),(1345,981896878684758151),(1346,37480722248671019093557292),(1347,123315119582646988293447712),(1348,14765203603),(1349,14429986997),(1350,15503605935),(1351,9999917124),(1353,8412584593505983438980),(1354,140204712845505),(1355,53332421550148),(1356,572010485097603104),(1358,1153060608197492909),(1359,17181450421),(1360,140754603188439),(1361,140204713058519),(1362,1026918033095172228),(1363,38387564205351728073662512),(1364,14831755284),(1365,68725651243067),(1368,88859885123836129285840932),(1369,139105000063189),(1371,9445881522749270032589),(1372,34155991781788153232621605),(1378,1085495069049110703),(1379,8265141262350884061336),(1380,999917878961963174),(1382,563003285440167968),(1383,572025879736918076),(1385,2056376),(1386,77078319285472674971369664),(1387,5839134799),(1388,37783101295547713162223652),(1392,8188084243),(1393,135802035544217),(1394,3542180230654153293840),(1395,134152566636692),(1396,990910129817288885),(1397,140203907358896),(1398,138003609223383),(1401,378330957410779140),(1403,33852284393686771224117264),(1405,4132476041012858945552),(1408,132506252222648),(1409,3099287203109908037636),(1412,67077122334770),(1413,549499084701319205),(1414,57181517660167),(1417,382828510462550021),(1420,2056358),(1421,864790642713690136),(1424,68725651284027),(1425,4169459613796068098093),(1426,3837386691975785865248),(1427,14899576977),(1430,1135029716073300092),(1433,140753663172753),(1434,572024229395554336),(1437,563003286044188704),(1438,468429892825489444),(1439,57181517684743),(1440,9003002018100078477460),(1442,238718270792957957),(1443,9445746397716005118097),(1445,14967038078),(1446,572025876515348512),(1447,4612172464368527114300),(1448,572024229395554366),(1449,68725584339004),(1450,108312969494662),(1452,1819489987478298665),(1453,571992890025566240),(1454,15302197353),(1455,995413179688255574),(1456,1035951070872674400),(1457,14295769269),(1459,1108007568553976006),(1460,139103053717710),(1461,314465183056012789434441646124),(1463,73752887684684622807072900),(1465,4686036002406786629717),(1467,633902378211985201893505482950),(1468,1824027674583752780),(1469,1783495277937418316),(1470,122610177990860),(1471,4612194982366664065072),(1472,563003284902903825),(1473,132504104681649),(1474,68725986992196),(1475,1427703210793713745),(1477,562985690770808864),(1478,116562259910788),(1479,1040453574210543748),(1480,120960037585041),(1481,117110337872050),(1482,792713258406576263),(1483,1026922432013565992),(1488,1643868844672458756),(1489,33853944789819434383802372),(1490,277331515718272872864387997757),(1493,1859768),(1494,5172623582530499508263138301018150),(1495,563017030878896181),(1496,33853944789819433645621292),(1497,727940178934488086356751859717),(1498,139103321989304),(1501,10402971780),(1502,140202833617080),(1503,1144040764491153513),(1504,15435898981),(1505,12349464711),(1508,139104395731128),(1512,74357424381469331744678022),(1513,8855513613009849483408),(1514,3689691126247949647876),(1516,9335178535359664062637),(1517,572019282331623472),(1521,101165338599557),(1522,1108004270019092678),(1525,50583239565337),(1526,6087988553658181394524),(1528,14899536007),(1530,508966138433806372),(1531,563000535318634528),(1532,52232909922324),(1534,4612194980714980483113),(1538,292763116058812448),(1539,14899863727),(1540,9445881521099398504670),(1541,1153061708514468047),(1543,77078097838972647616594086),(1544,9003096605238333579460),(1548,15101190319),(1549,140754603065569),(1550,140754603090127),(1551,14647165178680061501444),(1555,4685909894469454929945),(1557,436884902143926289),(1558,1013428677844263047),(1559,118761551241352),(1560,508960090515251217),(1561,9076798001593970188423),(1562,114905475432540),(1564,572025879736934462),(1567,9003002018649833898131),(1570,9408852908469007302810),(1572,1108007568822436055),(1573,4169459613797343305769),(1574,1085480221950484616),(1575,140204713058533),(1577,1062977070777794597),(1579,508960088569397265),(1580,135254628827351),(1582,468400752277233669),(1584,752176461297090601),(1585,1148557009375502556),(1586,140204511707358),(1590,3763397025106856566790),(1592,17114218662),(1595,76473561164703732423573598),(1596,4612122903329531928601),(1598,127005942497446),(1601,604186074354943536044875022504),(1602,88859885128367218314510342),(1603,127008962560169),(1604,1148541612991094937),(1606,1842018980395655174),(1608,12953370777),(1611,8265105231902718238868),(1613,1013431976379072665),(1615,1148550411634647206),(1617,563000534513369133),(1621,72846562344937562689806512),(1623,891803995416363143),(1625,626473226744648405331644784657),(1628,572025879535558743),(1629,68725986992148),(1632,828755250437587079),(1633,17181450393),(1635,2292152472784079615701248995540996),(1645,2048187),(1646,436884902009765913),(1647,4612122914324513988628),(1648,121510263562405),(1649,1139532215988297893),(1655,6913040391),(1659,59380540940324),(1660,68726255427661),(1661,140203907358904),(1662,139104396026081),(1665,15436415081),(1666,83572547723273),(1667,463926291520200745),(1670,3837386660635610390535),(1672,140754468692149),(1674,77379554490089514397761688),(1681,4169432590551519699012),(1682,68725584339012),(1683,4612172457768235868181),(1687,16107995241),(1689,959372835650085017),(1691,1139548161054703841),(1692,1148541614467727558),(1693,1153054010859307213),(1695,508963937866604583),(1696,1139534415213011140),(1700,292766964148019217),(1701,999917878961578119),(1705,38386900045993434027507756),(1707,123709689569425),(1709,53332622811168),(1715,247606143699950350403966746630),(1717,2140029502325107515398),(1719,572017632325853246),(1720,16980353230),(1721,495453140528029734),(1722,122060287959250),(1723,122060287959187),(1724,454892702778335252),(1725,16510263449),(1726,140200686010521),(1727,14161551513),(1728,3542193746401240399948),(1730,4686022496006420889679),(1733,234200376172134404),(1736,1067476821644869837),(1737,572025878663061566),(1739,118761551495321),(1743,9076838537839242788999),(1755,468429893160902701),(1756,1842007985816510510),(1757,31131795439656287464644612),(1760,436884902143983641),(1762,68726725238869),(1764,126457663250599),(1766,69827377856572),(1767,162179173105668),(1768,2576175538225075449395465706487852),(1769,46733808017433),(1773,572024229798355023),(1778,3837377684775725506565),(1781,69826370871355),(1785,247615211824315199223886979093),(1786,3837206520499544596488),(1787,490945691066671136),(1788,68726725271643),(1789,15053106176229332729888),(1790,224855966556164),(1791,68726724976693),(1794,16510263465),(1795,27203708975711765798461486),(1796,563017030409134125),(1797,13221142548),(1804,123709958054101),(1805,1819524072808636460),(1806,1108020213608800409),(1807,1842007436194955310),(1813,120959500714117),(1815,554003234286264358),(1816,4685981958661636603942),(1817,4575080794195117850668),(1819,468430992672546863),(1820,77078319285472674971312320),(1821,9076798001593969614983),(1823,17114833121),(1828,508963938873499696),(1831,508942496181723153),(1835,1148544363917623464),(1845,15101305038),(1847,53882311630898),(1852,140203907727585),(1853,69827377684559),(1859,960679253549839124742575448108),(1864,106115020226713),(1865,1148550411634647238),(1881,8412706195643724668980),(1885,16980025497),(1888,134152566546580),(1890,5922721126019523290836145675747332),(1892,68726725025851),(1893,140199880605849),(1896,292763115857453076),(1899,1837538475210555468),(1900,4021858607171692167176),(1907,572019281391763503),(1910,1085491219885859022),(1912,132506252427473),(1913,3763586205431351590988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96c088825d0545 0xd5c0d4860b1356 0x1982088c00d01f2 0x142c58c86690962) (w 0x182c05984130222 0x3400d83410352 0x24340bb81c88037 0x3e400d80b38a6e)) (q (w 0x17f4062401b801a 0x4540648284818b 0x6a40248c7104c6 0x56c1a089c70e96) (w 0x132406280b30052 0x341ab801b0ada 0x13b42ef82a2818b 0x6a41ab856d018a))) (q (q (w 0x5d430584c9001a 0x340d4860b1356 0x3e625988fe818b 0x13cc3d28b8d0161) (w 0x3e434385691142 0x9c40ed821900ee 0xa8c33486610bbe 0x132430581871632)) (q (w 0x13402483570052 0x340d48c910166 0x191203bc0c50a16 0xd5c03b856d08c6) (w 0x6a458c82a30bbe 0x1a1a03bc60b001a 0x2c64330807711be 0x6a4648804d0c16)))) (q (q (q (w 0x1de00680c50a16 0x6a414c80290571 0x1f02058c077001a 0xde41bd837506de) (w 0x198418382188167 0x3ec09f40c58b32 0x132401485df0166 0x3430581a90546)) (q (w 0x3e606a88028167 0x271c3a582850f6a 0x13241b884f302b6 0x3140ed856d0166) (w 0xa6413185df04e2 0x182c0588b190546 0xd041ab81a90052 0x13603b800d009a))) (q (q (w 0x269c15185f30e75 0x6a4305804d0bfa 0x6e006801b06ae 0x9c427681770b89) (w 0x182c0d382a306e6 0x31c2026c5370992 0x6c02680778bbe 0x6e00683570352)) (q (w 0x6a4305833f181d 0xe3420e88ee809b 0x195c32a82030b4e 0x18445d7836505fe) (w 0x228a058c2d910be 0xc0431c820106be 0x2ce5fb8b21060a 0x15746088ce109f5))))) (q (q (q (q (w 0xf3c1b288ec818b 0x1074308885f0c6a 0x213c1c686110c6e 0x18142cd40fb910e) (w 0x213c10488828223 0x69e3398c1c82eb 0xe4a0e4c4851c31 0x1044617425b8926)) (q (w 0xa262fc844484bb 0x22a14ac66f0d4d 0x12641d2408b8c0e 0xb3e06587108597) (w 0x22a2121c6790485 0x88c11640318062 0x8b630687008447 0x3540b2ce0b02c9))) (q (q (w 0x59219fc0110a3e 0x314a0b2c0110a3e 0xf8c3af84210a86 0x12f21b7c2d9062a) (w 0xf921b8c44908fe 0x10cc5a98dc5174a 0x188c4c7434b8696 0xcbc74343738ce2)) (q (w 0xb242c087051352 0xe2444142c98e72 0xd2c26c83e486eb 0xde600884331b8a) (w 0xfa21bdcb7303e1 0x37f4161831d863a 0x83428a438981fe 0x83630185e9122a)))) (q (q (q (w 0x162c1b98ef10b85 0x198a1c9c6710a3e 0x11f40e381cd052e 0xcb41ab80270c46) (w 0x5dc2e683bd0786 0x42412585610322 0x19c428f83931a06 0x4b42248c4482ef)) (q (w 0x16441ab859303b6 0x5dc50585e51cf2 0x19c4008848b07c2 0x19c41e184bc825b) (w 0x4b422c848b025a 0x2c004801a825b 0xd442648c87120a 0x271c69788d906a6))) (q (q (w 0x4409683f90a3e 0x6e33a84bc8017 0x2419680770ae1 0x2c264819f120a) (w 0x4b44e38d2f11b2 0x147c00c83e107f2 0x3bcc2ea40098022 0x147c1fc89048017)) (q (w 0x236469784c9138e 0x237400540778022 0x1dc0d0831f08e2 0x13dc30889251cf6) (w 0x23644078811099a 0x147c00c89c71a5e 0x6440740778022 0x5de01487de825b)))))) (q (q (q (q (q (w 0x10cc00582630fa5 0x249426684f707ce 0x644078e7b0c22 0xddc238834e8323) (w 0x644646819f8f12 0x18444928e7b02ee 0x13dc00480770b46 0x204400c880f006e)) (q (w 0xad43ef41918012 0xdc0648c8d1982 0x2b8434741c796ba 0x71c1f4893309a2) (w 0x1cf41a783890f6a 0xc7c73d84711012 0x20440d08611124a 0xdc0c88b5d101e))) (q (q (w 0x24008851f0032 0x1cf4061868e8323 0x3fc0c687b4838f 0x71c0c6cb5d07f2) (w 0xfa449984d10baa 0x184449283791012 0x444078e7b0b46 0x63400841cd8032)) (q (w 0x6fa0c6c00900ee 0x1ed46c581bf9512 0x7340c68c8d0586 0xde41bd834f085a) (w 0x24940c880770b46 0x244088e7b0c22 0x63600c8011101e 0x2b140e6c1dd0c95)))) (q (q (q (w 0x36413d8dcd0aae 0x1adc23283e90ee6 0xe04506800b0e0a 0x184473d8925033e) (w 0x4428f88110696 0x13dc00480770b46 0x140c684c9099a 0x12ea002c0ff0002)) (q (w 0x5dc0b287f10cfa 0xe0421682c308ca 0x39ec492837b069e 0x44408834b0c22) (w 0x13dc00480770b46 0x1054002818d099a 0x3661fc83e1020a 0x2c21681bf038d))) (q (q (w 0x184473d892506f6 0x364408834b0f6a 0x1dc2d18011000a 0x13340c884f70012) (w 0x3b5c0cf4005831a 0x64002880e81b3 0x1f7c19f87f0800b 0x41468a867d032a)) (q (w 0x42468183e107f2 0x202c1ba8465085a 0x39ec308892506f6 0x1dc2d18bc10696) (w 0x6440780091022 0xb220b2c011000a 0xabc3f888c1039a 0xdd42328d030362))))) (q (q (q (q (w 0x39ec30889251016 0x1dc2d18bc10696 0x6440780091022 0x5943da8011000a) (w 0x20b4683882e800b 0x184c20e86368013 0x59600c881680ef 0x1fd20c6c45b027d)) (q (w 0x1cba0c8c7f3000a 0x39461f419f81de 0x64003881881cb 0x71e22585aa837f) (w 0x20920e6cbf90a01 0xe0c44141bf837e 0x70c0ed4297870a 0x5a20e1c5f104e2))) (q (q (w 0x147c2ae81010cf2 0x236468182550212 0x81410485088203 0xad6248892282d3) (w 0x10aa161c52913cd 0x198a164c1250892 0x1a6218fc6230922 0x12146a5433f82c2)) (q (w 0x23821a5c40f0232 0x1184574435384d6 0xdee4be810e86eb 0x1a221c2c2271715) (w 0x11ac233834f14ae 0x36dc6e643899bf6 0x11b40ba43938aa6 0x129c0f685b0874b)))) (q (q (q (w 0xf3e3828a3683db 0xfba20ec4970cbd 0x94401f4427864e 0x10a62ee8402807f) (w 0x1df41a785571b89 0x111635d8dcc8857 0x70a248c07f12dd 0x1f4c00641c38bbe)) (q (w 0x12ce2fb8bd88963 0x12de20485110cd1 0x1912268c61d0d0d 0x2cc257450b8bbe) (w 0x7fc10185088167 0x129c1af86328a13 0x19e4054450d8872 0x147648a8c648a33))) (q (q (w 0x70e11781c30539 0x171a0d3c1a70689 0x227c524422f8abe 0x1f7c1598cfa8a4b) (w 0x121e24384f48ae3 0x1e1206dc0db1605 0x177476044f58c06 0x59600381648b1f)) (q (w 0x2d2226c44d12f1 0x158c1be4593986a 0xa43fc437d878e 0x39ec1c040298fbe) (w 0x12343c2438188da 0x166e06a8cde8ac7 0x6d22d3c0d51975 0x11fc16445bd84fe))))))) (q (q (q (q (q (q (w 0x1c00c881a8593 0x173616a8aaa8b8b 0x2e8a2fac42d0ccd 0x188626e861986c6) (w 0x189e302848d1891 0xe8e0a383a30285 0x3fc25580bd0e91 0x2f60a68b81129e)) (q (w 0x175231ec2a50fbd 0x281443f465d84ce 0xc2e185829c8cc3 0x2062344ca9f0fbd) (w 0x1ec235bc825000a 0x1ec405442118422 0x19f459940a98c16 0x17242af853c8d73))) (q (q (w 0x8445c1453d8b96 0x15cc35c80a90a7a 0x119424588111106 0x203c33e81b1097a) (w 0x11441e183510066 0x6c6042813e8153 0x248a054c0a91019 0xef404e421188fe)) (q (w 0x2a433e821106ae 0x2aa425e409d901a 0x1440283bd0902 0x203433e809d1006) (w 0xf644c384088153 0x121433e8d3b06ae 0x2a7c3ef80d50152 0x2014306880d0cfa)))) (q (q (q (w 0x27440187b5000a 0x2a654587de813b 0x27640684d50139 0x340c45688e90d49) (w 0xab440284130022 0x137c184445187c2 0xab4228848190fe 0x1d9c127830888a3)) (q (w 0x27422884bd855a 0x12f44064451901a 0x137e5b187de89ab 0x58c53c453d9006) (w 0x62c0dd81b903be 0x10c4089829900a6 0x37343e5885f0872 0x340c29e86111bb6))) (q (q (w 0x2f2440788111016 0xab4406845109aa 0x29122e5c09d100e 0x341c484865d0ec6) (w 0x178c6418809098a 0xa742e085bf0bae 0xb5416e821b049e 0x1f2c13b85cb0612)) (q (w 0x19cc40880ed0c22 0x202c681853d061a 0x203426a8bc9101e 0x93e2288803055a) (w 0x93c1388b8301cd 0x954184424f901a 0x203412782ad08a3 0x534599879c849f))))) (q (q (q (q (w 0x2fac40144d58cf2 0x2a2c3ef83b70a7b 0x1354255846d100a 0x14f21dbc8070f6a) (w 0x33dc2a188890bf2 0xa9440487df02c6 0x202c18587cb1396 0x181c4ae82950c3a)) (q (w 0x1ed433c83b71022 0x190c44b8808852b 0x70433c87cb113e 0xe5429241c18cf2) (w 0x90a185c679054a 0x70406a88030bf2 0xa54216830b0fbe 0x17f45a041c18f6a))) (q (q (w 0x4ec0918b828487 0x324185c30f052b 0x253c3ce4395885a 0x1a9c3e583951666) (w 0x16521cac8070f6a 0x862048c1a30122 0xe52047c1a3011e 0xe5604e880d049e)) (q (w 0xa0c2ab826514d9 0x1bc45a843b79b9a 0xedc16a88a30dd6 0x160c44143b78c22) (w 0x2344e844d588de 0x70a292c79d05d2 0x14944a787cb0556 0x183426a8a790c6a)))) (q (q (q (w 0xbcc1db83a5100a 0x204430884310872 0x70440783950ce6 0x1ed404e8807101a) (w 0xa1a0e1c4cd049e 0xb746e683b783ce 0x1a3c26a873c8a4b 0xa1c133816b0f1a)) (q (w 0xaac22844d58506 0x1cc429ec7cb08a3 0x70c40484d50c62 0x14942188439006e) (w 0xe543398811100e 0x27412781c1101e 0x253c3e541c3901a 0x135612c82550f3a))) (q (q (w 0x1f2c4a787970f39 0x200c21683090556 0x203c26a81c3086e 0x201c12787b50382) (w 0x20320e1c80d013a 0x2d74270458388a2 0x22fc00687911012 0x15c07f88050082)) (q (w 0x2cd41a78699006e 0x294c09f44e18f96 0x23404781430246 0x9642b987c7001a) (w 0x12843ce8883117e 0x32c2c184e1029a 0x18440e180c901a2 0x200c1ca86731022)))))) (q (q (q (q (q (w 0x10b421c84370862 0x201c40681c1101e 0x23e12787b5013a 0xb7437983a514cd) (w 0x2044308863705aa 0x70e01b869515d6 0xd5c20b8495180d 0x21409181db07de)) (q (w 0x4ec2268083005a 0x70c006802d827e 0x3540658803117e 0x70440788070f6a) (w 0x2441ab4085852a 0x3403f808103b6 0x200c4a7802d0f3a 0x48c09281211976))) (q (q (w 0xa54042813f0276 0x201c40681c1101e 0x23c12787b5013a 0x2df420b402d8f96) (w 0xfbc03f8081164e 0x200c4a783150f3a 0x1e40928cbb003e 0x16c0b0813f0276)) (q (w 0x704407802d01a2 0x1ed404e8807101a 0x164a00fc7cb049e 0x50c0a4812f08ca) (w 0x3d43ce800d011a 0x200c26a894f117e 0x70440780c91976 0x1ed404e8807101a)))) (q (q (q (w 0xb63e5808f049e 0x1e623c81330745 0x1e74226845f06ae 0x32ec26a894f1006) (w 0x2163e587b5101a 0x175453c84cf0371 0x12ac53384690082 0x34140a680bd1702)) (q (w 0x24630887b50f3a 0xdfc048825900f1 0x200c226845f06ae 0x344065827f04f6) (w 0xb74488808501aa 0x70440786110c6e 0x1ed404e8807101a 0x7c3e5808f049e))) (q (q (w 0x169c4014079805a 0x268c357845f010b 0x203c03c88110c0e 0x274403880d0382) (w 0xb400f824f0f6a 0x32ea00fc80d08a2 0xb6545880502ae 0x200c01688791021)) (q (w 0x9ac152880716c6 0x704407801f0fbe 0x274406824f0f6a 0xb62728820803f) (w 0x1e6406895b0a31 0x3742047c1651045 0x3345ea40918872 0x55e1688646817b))))) (q (q (q (q (w 0x5962d786db0dc9 0x70614180cb1acd 0x2eba0e1c32906ad 0x11f427a42598ba2) (w 0xa96436800c852b 0x13021cacb790471 0xb6c37a4451878a 0x96612c828288f3)) (q (w 0xe2223ec5f5115d 0xd43ef44c186f6 0x203c1b38804806b 0x163419d826086cf) (w 0x133e49e803484c3 0x135600c8cbb101d 0x109a270c5450e89 0x296a213c3570d62))) (q (q (w 0xf5437344e588be 0x4e403e83cc87ab 0x185c280413992b2 0x165c24988f0879b) (w 0x13d62bd877a8927 0x2d3c14183e30c71 0x39622a80e48a03 0x14062a2868d0a01)) (q (w 0x197c2e4860f1235 0x18cc26c81f08a33 0x103408b41f1924a 0x160e51a87de89b3) (w 0x2baa2c6c4990e85 0x126425445939706 0x17642f583f28b2b 0x174c26b894887e7)))) (q (q (q (w 0x1242ac44d781aa 0x1c1c03f8969015e 0x11162228e1a815f 0x2d04193877106ad) (w 0x1f7a2acc6b100fa 0x125c5054425884a 0x3ae07587de8b7f 0x1f7a2e0c31f06ad)) (q (w 0x504028426f84de 0x1acc53882828283 0x172618083050402 0x4fa2e5c4310955) (w 0x176450a40f781ee 0x17d62fe87228bc7 0x16c232fc35d069d 0x702346c57d11ee))) (q (q (w 0xb3416a8265159e 0x2a9c18141c18c22 0xace15987de8d33 0x2f6a352c5270625) (w 0x77c3c341e783ce 0xb5c35d8305175e 0x1a9e69d835683bf 0x96a35cc9430fbd)) (q (w 0x1f7a12dc4bf0cea 0xa343ef417f82fe 0xa8615087de851b 0x1f7a147c28f0fbd) (w 0xa2c3ef42938526 0x1aee43087de8517 0x1f7a079c0f30fbd 0x37c3ef40e381c6)))))))) (q (q (q (q (q (q (q (w 0x3be07787de81bf 0x1f7a2fdc5fb0fbd 0x17fc3ef46018c02 0xac615887de8bff) (w 0x1f7a0bcc1790fbd 0xaa43ef42a7854e 0x9ae13587de8553 0x1f7a136c26d0fbd)) (q (w 0x6043ef417b82f6 0x6160c287de8303 0x61a15cc2770571 0x24ac3ef418784ee) (w 0x1b1e46187de8d8b 0x1f7a365c9c50fbd 0x7643ef46db94ea 0x1b963c087de83b3))) (q (q (w 0x1f7a373cae70fbd 0x29ec3ef46f193ea 0x1c165c987de8e03 0x1f7a388ca3b0fbd) (w 0x29cc3ef4723972e 0xa4614887de8e77 0x1f7a3a1cd110fbd 0x35ec3ef47459a66)) (q (w 0x1d2e70287de8e93 0x1f7a3b8cebb0fbd 0x1b0c3ef478193be 0x1e1664487de8d87) (w 0x1f7a3c3cecb0fbd 0x29643ef47899636 0x2ee05d87de8f37 0x1f7a3d2ca6b0fbd)))) (q (q (q (w 0x16d43ef4195832a 0x4de09b87de8b6b 0x1f7a3d8c9b50fbd 0x2b8c3ef47c19472) (w 0x1f4648387de8f9f 0x1f7a27cc4f90fbd 0x1cbc3ef44a38946 0x3c607887de8e5f)) (q (w 0x1f7a33dc67b0fbd 0x1a6c3ef47d59d22 0xd4e1a987de8d37 0x1f7a1bac3750fbd) (w 0x23143ef419f833e 0x163e2c787de8fb7 0x1f7a13bc27706cd 0x541f440f781ee))) (q (q (w 0x35c3f68286802b 0x1f7e0688b4486cf 0x37e415e88f71c0d 0x221c6e68d850b5a) (w 0x1f86308835d1106 0x180c33484d10cc9 0xa2c2168bec89a3 0x13823f6c5450e22)) (q (w 0x371442688a3062e 0x265c3d244e18a8a 0x1ff620881168fdf 0x38c2400c60516cd) (w 0xb4c23c483788da 0x1a3c6ad873c88f3 0x20a241cc0d1020e 0x207640e88330392))))) (q (q (q (q (w 0x203c41ec033100d 0x269a422c2e70fe2 0x102c6a084050d9a 0x5dc01a485187a6) (w 0x215e1ec82c890ab 0x21ba42dc15d1db1 0xdae24184bf06d6 0x11844b385eb0de1)) (q (w 0xb645af44bf82e6 0x155e1b285568de3 0x6f2430cb351145 0xf5c5b7486380ae) (w 0x24ec1b78b8487af 0x3ac147436f886e 0x37fc0b1855690cf 0x13ba0e8c1d10e1a))) (q (q (w 0xba2277c5610302 0xf7c1bd45578a1a 0xf7e0488c2686f7 0x10a2222c4450601) (w 0x19c460544298bae 0x36670f80d890d3 0x10c40f18b4d10c1 0x53c11483050872)) (q (w 0x184416c885f175e 0x172e23485ca83c7 0x18043edc2a90fb5 0x21b6159811690c3) (w 0x35aa437c45f1721 0x188c42b4045808a 0x21f61738ee690af 0x1f603e80f3027d)))) (q (q (q (w 0x13aa440c40f1ae9 0x38ba444c0d51c16 0x225e2ba868d1a7e 0x38ba3e4c60d0f91) (w 0x221a44cc8f703fe 0xd6c6f9489f8b02 0x2e12450c3e507ce 0x10dc16c875f09fa)) (q (w 0x386c31d8db889fb 0xc742e4803900c2 0x2a6406a810f058e 0x15d42dc45c9829e) (w 0xc7606b831c8b73 0x2d1a31dc6770c85 0x5e414548a58912 0x15a41ab41798562))) (q (q (w 0x26f434a8164914f 0x156607a85589153 0xd746f582e71aa5 0x245c2ba8c3913a6) (w 0x11cc1c848ab8c22 0x1bfa14bc2970afe 0x6543e543918346 0x14662168518915b)) (q (w 0x22be40f80191055 0x22a21d1c3a30f5d 0xc03047af9a1a 0x196c1ab40618206) (w 0x11e447b8b5a9173 0x172c39c834f088a 0x111630881511702 0x136644d82b309b1)))))) (q (q (q (q (q (w 0x21b643b80ef10d9 0x3244dc5fb051d 0x201443688c18db6 0x5ee0bd87ca90db) (w 0xacc436834b100d 0x86c3ea434b900a 0x56c075872e90db 0x1f2c029886d037a)) (q (w 0x9c26c832c90db 0x132450e84f10abe 0x147c3c589c90bfe 0x9e3e58533101a) (w 0x9bc1ed87210e75 0x18244e7800d0ae2 0x1e2c4e485ff0992 0x14cc4068027004a))) (q (q (w 0x1f2c402886d0a3e 0x25342b740258c52 0x940758112804f 0x38ec03840258566) (w 0x35c408984950d96 0x219c3e78eb30be6 0x17ec40282b301d6 0x22226cc025101e)) (q (w 0x10b4322813f0ad2 0x1242048465094e 0x604013800d0226 0x2f2433d85f3030a) (w 0x1f4443387b10f9e 0x13642fd82b301d6 0xd2c4028025101e 0x6160c2819e8113)))) (q (q (q (w 0x224433826d13c1 0x9440785fb0566 0x940758136804b 0x2265c2812c804b) (w 0x67e3978aa50fa9 0x941fc8745010d 0x19fc0038c96810f 0xc24186826d1706)) (q (w 0xacc0cf85ff051e 0x67e043802507f2 0x180400381d90d81 0xc2408d830d0826) (w 0xfe40cf81850d96 0x67e04382b3004a 0x7662ec85ed051d 0xacc29681370fd9))) (q (q (w 0xd2e3158816826f 0x15c41a581371019 0x17fc44d880f01e2 0x3c601282b3051e) (w 0x62409bc6cb0225 0x1ac44d383f489b3 0x7bc26c81170826 0x21c3ea868b0932)) (q (w 0x16d401283f90cd2 0x1cbc3c282b303b2 0xfd607885f30bbe 0x1f544f081ef17a5) (w 0x1cbc3c282b3010e 0xfd42b880f104da 0x2244137812a810f 0x5e44478309001a))))) (q (q (q (q (w 0x2a4a078c2b303b2 0x1cbc159828f0bfe 0x12d4388412b81e2 0x4ac365830d0236) (w 0xacc147819f0bfe 0x205a08dc0f1010e 0x203c002881b0fda 0x3c44e38025176a)) (q (w 0x104435c40258566 0x264273811681e3 0x6140c0800d03b6 0x46c136830d04de) (w 0x3c401282b30e5e 0x67a012c087033e 0xacc0128b01010e 0x21e2998010804b))) (q (q (w 0x42078c52b0021 0x3ac012411b8a4e 0x19e03387ca804b 0x1542095c0ed0ff9) (w 0x181420e4179857a 0x89c37a41858c3a 0x36e4180830505ca 0x103c12d419f8b5e)) (q (w 0x96e1c688b283b3 0x9b66e0835f0799 0x202a137c35f0895 0x1efa159c8050236) (w 0x2340d5438d85c6 0xf36593814903ae 0x117c07b43f5892e 0x107617187b481ef)))) (q (q (q (w 0x21e225ac26b1cad 0x12d613584b5054e 0x20400880f71029 0xfd41ab882116c2) (w 0x31c415a85950e96 0x181c13584b50f46 0x3de20e814f0296 0x141a1facd3b0b81)) (q (w 0x12d6764841d8fae 0xa4c73585d90b19 0x34041817f027e 0x51c325879b0242) (w 0x9ac3e98a8d0916 0x136607b80838c0e 0xa4c3dc85d91c71 0x343db817f0022))) (q (q (w 0xd5c35d8d7108be 0x1e542ca807f0fde 0x1eec3cd89e902a2 0x139e3d282b505e6) (w 0x4456a84971009 0x118c14988150bb2 0x3cc03e817f10de 0x26941ab86bb001a)) (q (w 0x53c3d1859500fe 0xad43d284e70296 0x9ac26c87d3151a 0x3dc05d817705e6) (w 0x143cf407d85c6 0x175c14740bb8f42 0x3de1358047053e 0x4de15480ef026d))))))) (q (q (q (q (q (q (w 0x163c07b88bd0019 0x4dc15480eb0226 0x4de135870481ef 0xd5c09783c510e1) (w 0xb2402384c70286 0xa6404685e50bc2 0x1e6c3da814b0176 0x3dc30681370b6a)) (q (w 0x3404687e4826f 0x4de09b82a0851f 0x205226cc60d0541 0x208413580110e0a) (w 0x3dc26c87b5029e 0x6545b044d9826e 0xa8430584d9111a 0x3dc09b87b5029e))) (q (q (w 0x6561e686fe826f 0x18ea150c0f70f69 0x12fa1e6c45b0aca 0x201226cc1730d36) (w 0x154640184e7800a 0x209c3d484850329 0x2fc437f41958b8a 0x1f043cd8551090a)) (q (w 0x14fc4a9455f84d6 0x27c40bb81810bd2 0x75c1e684d90abe 0x116c09b82a704d6) (w 0xd5c2b48c768303 0x2c9c2ba846508fe 0x116c05d88af098e 0x2c642b48288879b)))) (q (q (q (w 0x56460c81a306ae 0x17ec1e68173089a 0x9ac3e9880b08b6 0x56425f855082b3) (w 0x56613587d3032a 0x1b9c09d802b1775 0x116c2fd879b031a 0x12141c8864a8057)) (q (w 0xae135802b02b2 0x18ec32d861f0631 0x1f40c0802b0f02 0xa840a58137054e) (w 0x38c09d402b88b6 0x2340a140e38242 0x1de209bc13b0f36 0xd5a097c79b025e))) (q (q (w 0x4fc0408143898e 0x494091803f025e 0x50a01fc3c9026e 0xfe01f844908b2) (w 0xfc150814b0f39 0x4964378356807f 0x1154452817306e2 0xbcc03e802b0d02)) (q (w 0xa3c1ab412f807e 0x229409783c50272 0x1a0422a8173117e 0xbcc03e802b007e) (w 0xf141788414825f 0x39ac108835708a2 0x203c2db880c826f 0x17fc408842d1012))))) (q (q (q (q (w 0x2d459381ef0dce 0xefc0a281330262 0x4dc2448095114a 0xfc03e868101ee) (w 0x1e7409782f30056 0x53c40382a10296 0x187455b402b8542 0x2cd42e58b6a807f)) (q (w 0x2d6303831e80fb 0x1d4207bc5210aed 0x18142b1412f8bce 0x4de33884868267) (w 0x109a09cc5a70259 0xd442fa414381ea 0x5663018492828b 0x4b20c0c40f06d5))) (q (q (w 0x2494096418d9676 0x3162fb80c4832b 0x16fa09ac5290269 0xb6425142118c0a) (w 0xa3e1bc812c8513 0x13d2150c2031131 0xb6412c42f18afa 0xc6630184b684b3)) (q (w 0xa5a114c6110451 0x34c00a42978666 0x91e12387ca802b 0x1f2a124c2490f95) (w 0x8ec3e5424b8496 0x94e12987ca8477 0x1f2a12ac2550f95 0x14e43e5431f8a6e)))) (q (q (q (w 0xaae15587ca8667 0x1f2a158c2b10f95 0x8fc3e5425784ae 0x8f611e87ca847f) (w 0x1f2a037c06f0f95 0x1ac3e5406d80da 0x19603287ca80d7 0x1f2a157c2af0f95)) (q (w 0x6643e542a7854e 0x66e0cd87ca8333 0x1f2a0d0c1a10f95 0x72c3e5419d833a) (w 0x6ae0d681aa8397 0x61a0c4c1ad0311 0x6b403a4187835a 0xd460d6854080eb))) (q (q (w 0x1c21b5c1ad0a7d 0x6b40394071835a 0x6b60d682b880e7 0x37320f8c1f10259) (w 0x61a15cc2dd10b6 0x7de27884eb03ee 0x95612a81d30621 0xaac14c43118ce6)) (q (w 0xaac1844371927e 0xe462fe84f286f3 0x22a21dfc5250df5 0x74419a43c581fe) (w 0x32c34a868f16b2 0x3fc4de877d0f1e 0x2ca0e8c2d906f6 0x1de257838300ee)))))) (q (q (q (q (q (w 0x33bc327868f0669 0x1de03b84aa8167 0xcd630682af053d 0x321e4c6010525) (w 0x17b418c43cd833a 0x10566bf8c911afa 0x2b5433485111935 0x16a41f344278c16)) (q (w 0x12b4237851a8893 0x1a344514451895e 0x184421c846f093e 0x92c11f81da88ff) (w 0x17ac3838408847f 0x181424b87e70292 0x122621b875e890f 0x134a249c66b1175))) (q (q (w 0x2e2251c3d3064e 0x2340d544b784a6 0x131e3bf8778897f 0x200a011c02300e5) (w 0xab46cb4073800a 0x1c3db44d38822 0x24fc14c44d98f86 0x13ce003880289e3)) (q (w 0x11f227ac19d0531 0x31a23ec53105b2 0xc941f740c7824e 0x2f445f2412788be) (w 0x14863838148864b 0x2f92192c3d30649 0x6640ed45378092 0x66643c82710532)))) (q (q (q (w 0x76a0bdc17b0521 0xccc0e542918476 0x14c448441cb927e 0x7cc10389088a73) (w 0xb543cc41f38442 0x1c3419f834e840f 0x1af219fc77b0a96 0x29ba29fc93f063e)) (q (w 0xac154826b0512 0x15060328b948513 0x14ea2afc2e7113d 0x195443288831c6e) (w 0x14ee30884c51352 0x2b1a2b1ca950059 0x90a1a3c3471002 0x34e22b7c9a708be))) (q (q (w 0x202440588650662 0x82e084820b0ae6 0x56422b8e1d10d5 0x170c10641598c0a) (w 0xd5a106c58b0df2 0x6060ec8181052a 0x15b40c183290bc5 0x76604984be8307)) (q (w 0x3214ac4970db1 0xa52033c06700da 0xca6343806d8c3a 0x21e408c827300cd) (w 0xca61948413055e 0xf3206fc0df0d8d 0x37c363878701de 0x9f41a340df916a))))) (q (q (q (q (w 0x319420085f3073a 0x187430384970806 0xb1419486870832 0x23643f440ef8d0e) (w 0xca622387f2858b 0x3bc034c49700d1 0x23643f140ef858a 0x18145768662858b)) (q (w 0x12ac6e48a40873b 0x1afc2ee842d066a 0x6642b2863f0c86 0x1814335861d055e) (w 0xcd600888050eaa 0x1de16c843700ed 0x3bc1718335101e 0xabc0378118866b))) (q (q (w 0x54455184130f42 0x2bc0978878879b 0x92c32487ab165a 0x1dda209c2af0332) (w 0x2e140c9816f0dae 0x13f421b83670842 0x77420982d90912 0x1f8c15785a30332)) (q (w 0xcd40a883cd05c6 0x37a0b7c0ef0022 0xdbc40740df8bfe 0x42406f851f048a) (w 0xd5a06fc0ef02de 0xad41ab416f983a 0x2d40b741998596 0x3bc05ac66b0926)))) (q (q (q (w 0x34c059861882df 0xf9c6928dc5019a 0xe0c40587b512fe 0xf445fb84af0956) (w 0x7a421b80110b46 0x3bc0b78649101e 0x1d5451140b381be 0x189c084861d0cd6)) (q (w 0xdbc407812d100a 0x422066c1090a3e 0x106405980cd115a 0x1fc440180ef01be) (w 0x20454140b3900e 0x34e2066c779016e 0x1f9c0a485eb0e0e 0x1440286050906))) (q (q (w 0x82a069c8030166 0x115c631886b0bba 0x19c4302880f0eba 0x203a06fc0b301a6) (w 0x146409b40ef9546 0x215c1ab83bd0b22 0x181424186711a76 0x34c33882110496)) (q (w 0x1440280df0166 0x1e92059c8030166 0xac418482470476 0x37e2d387b481a7) (w 0x5be0598311090d 0x5bc20c84970739 0x5be05984870ce6 0xa420f4c2ab1779))))))))) (q (q (q (q (q (q (q (q (w 0x198c1878625048e 0x120c05986050cea 0x18c4271416f82de 0x1a2105c4310872) (w 0x5bc16242118cea 0x35426a8806848b 0x91440283110f6a 0x1544401816f0166)) (q (w 0x2ce05980d302de 0x1a2069c2371115 0x1db4449416f8d0e 0xf9c1f48435003a) (w 0x81c5d88258848b 0x203c62788228523 0x126a158c2d9025a 0xcdc64242b5856a))) (q (q (w 0x348a162c4c519de 0xfc1ab4311862e 0x19bc1ff85f70266 0x4ce13f8cba807f) (w 0x46c410431795b2 0xdb41e54335905e 0x1fc05c839903f6 0x18746b889f083f7)) (q (w 0xa621ccc36f0f86 0x24fc3da839d855e 0x17cc42e43bd8166 0x24fc3248b4b0dfe) (w 0xef408284190166 0xa641578398877b 0xc7c4d585150b2e 0xe6649f86030992)))) (q (q (q (w 0x34bc008839d0f71 0xe6649f88070732 0x201c082893d04ed 0x2cc1de87f10732) (w 0x56633681588733 0x1ed420782af1591 0x31c21cec93f0906 0x203c16c828304c6)) (q (w 0x24fc1ce80d51c7e 0x20143f883990166 0x318a1ccc399000a 0x19ac0c240c5818a) (w 0x24fc4298c70830b 0xe641cec3330b16 0xc6c77643998166 0x120c60485e9041a))) (q (q (w 0x2ca106c3730ce2 0x140218dc39906e2 0xc5e4068809062e 0x6021dec5a70f71) (w 0x92405c41818cea 0x180c5bb43cb80fe 0xffe49f8c7c879b 0x2cc18d826b054e)) (q (w 0x6840328cae8167 0x2cc40141a18682 0xf3411f85668167 0x180c24589811426) (w 0x19c41b983330b16 0x24c11e8218847f 0x31920cdc5990336 0xacc413421992e6))))) (q (q (q (q (w 0x5ba159c06d0032 0x38dc534431b85e6 0x14cc04384e9104a 0x20fc078882686e7) (w 0x5742e7861506e6 0x10dc16c84210c6e 0x2cc324831b101e 0x1a419a431b8566)) (q (w 0xacc343831b1062 0x2a543f8406985e6 0xace00c880500d2 0xacc034816f0fe9) (w 0x27a034c0b3010e 0xb2c0a48b1903b2 0x293c073409f852a 0x7b20eccd7d04e2))) (q (q (w 0x17b43d08235076a 0x2cc2998d7d03b2 0x203c21b83bd0c0e 0x2cc04382b3090e) (w 0x33c1f3406980d2 0x1a6034880c83db 0xd1a138c5630fed 0x17cc13e86690742)) (q (w 0x181442e84010bd6 0x20c42438334852b 0x120c04f406980d2 0xc6e03480b30567) (w 0x1a2109c2130355 0x31c2034c31b09ce 0xe2c2ee85df0632 0x13442b985ad0a86)))) (q (q (q (w 0xb2c6b889570c3a 0x2cc29980690466 0x203c24b89570fe2 0x18a420a816e8597) (w 0xb2e03482cb092e 0x28e16a86150145 0xc6614c85f30631 0x17cc33485110dfd)) (q (w 0x106420084030bd6 0xb2c03484970c06 0x109c37f42cb901a 0x120c44085eb0be6) (w 0xb2c03481590302 0x21e42f6831882b3 0x120c17981ad0303 0x8443f843198166))) (q (q (w 0x56416580690632 0x566043880480d3 0x1a640680690166 0x2e8454b421185c6) (w 0xea40f58a850ab6 0x19920f5c8750b5a 0x28fc0f58573165a 0x53c66e8b13099a)) (q (w 0x1f0c4208687006a 0xbcc119806d1066 0x14cc1fc80690c92 0x1fc2036c2110166) (w 0x1ed41fc8035007e 0x1b403480b30422 0xfe407806d04e2 0x16b42a18d710c89)))))) (q (q (q (q (q (w 0x1b626885730b2e 0x1a405988550f69 0x84601f821107f2 0x8cc179861d00d9) (w 0xfc05984970a66 0x84413880690bf6 0x18a40b7403f901e 0x1b431e854c80db)) (q (w 0xa4a01fc069007e 0xfa036c0f313de 0xfc04180b30566 0xac537403f80d2) (w 0xfe01f880c8107 0x20fa079c0b302b2 0x4429589d902ee 0x1a401f80f3104e))) (q (q (w 0x106414a403f8166 0xfe01f880280d3 0x3b12079c37b0711 0x317410482050a0e) (w 0x130416d86dd08f2 0x37040a78cdd0712 0x84a0acc5330466 0xb6c041404b8096)) (q (w 0xac18140838f4e 0x35e421a83228423 0x33c0f6826707d2 0x1d8c1f442138006) (w 0xc8c1f4427181ae 0x27244ae880e8527 0x203a14ac0b3007e 0xace01f80b5816a)))) (q (q (q (w 0x13f4244815d0c31 0x290c06b83e50842 0xfc2d182d9086e 0x32165c2b30166) (w 0x14d44d589150306 0x201a0c1cad507ba 0x1d243df42cb8596 0x5dc3c543198a56)) (q (w 0xc6e05986050632 0x10ac10286dd1d89 0xb6c1e8838314d2 0x2c4c5668b3b099a) (w 0x2c842678cdd029e 0x4c3104335886e 0x6dc0dd8a971b8a 0x29a41c1820512fe))) (q (q (w 0x12bc5fb83d10956 0x168c3248b210056 0xfe421b80b3007e 0x6aa009c2b30596) (w 0x125c63881fd17e2 0x215416d82d314d2 0x9ac015831b060a 0x2cc32483f90026)) (q (w 0x1ee2009c2b30596 0x1924008833505c6 0xcd6059803f0b46 0xe340bb82e30f79) (w 0x22418a84ee868f 0x209453481fd0f4a 0x147c01f86490a2e 0x2f21b9c0b30a56))))) (q (q (q (q (w 0x3fc04484d507a2 0xd1c1b988551626 0xb4c19a852b0a62 0x4c015830505b6) (w 0x4e16580b30566 0x14c441781771059 0x4c40340bd8a56 0x57471b82ec8027)) (q (w 0xb2e31b84210b9e 0xb745228133036d 0x7b413880a30596 0x19cc6614133886e) (w 0x1fc2138c7fb0f7e 0x19cc34442cb8116 0xb2c3fd42ed807e 0xcd628f852b003e))) (q (q (w 0x6640a381210305 0x51e32487f90dfa 0x51e0a384970f25 0x24240de8205032d) (w 0x51c138418382c6 0xfc09981830b4e 0xbac38d84070c52 0xacc05986490026)) (q (w 0xb2c38987fa8267 0x4cc28f852b028f 0x4ce009803f0166 0x2eb40f2805b02e1) (w 0x13340c581b70376 0x215401a86c30ff6 0x192417687890dfa 0xcd430283f90166)))) (q (q (q (w 0xbac38b86d50266 0xfc2d180b30c92 0x4ce15984370026 0xa600f80290ff5) (w 0x15413f88590369 0x17440a9863907d6 0xc8c0ca83d106c6 0x135404480d70a9e)) (q (w 0x4429884370272 0x1c6439286cf0052 0x14c417587170e3a 0x4cc40280110a56) (w 0xfc2d180b30c92 0x4e40380130566 0x18e2014c3631761 0x4ce21b8b850326))) (q (q (w 0x27f43898aa10ffd 0x2ec20a9c5a30c92 0x60e31b86350876 0x19c4302848307e9) (w 0x14402803f10d2 0x2722009c0130327 0x147c01f80b3041a 0xb640154195900a)) (q (w 0x4c18182ff0566 0x54e0a9803e832f 0xfc38981970fe1 0x6d638987f6832f) (w 0x65e00881971009 0x370418c836f0169 0x147c0098517105e 0x2cc0cb852b0c0a))))))) (q (q (q (q (q (q (w 0xdbc3c540b5807e 0x215418d42058a3e 0x2d414a8807040a 0x2d6059819707f2) (w 0xfc3c580c5101d 0xac417f40c58166 0x65c2988013007e 0x4c05a82110166)) (q (w 0x147c0a3803e8027 0x1fea05ac0b30a56 0x168c059852b003e 0x183c0f84147807e) (w 0xff4232846b15aa 0x10dc0448e930662 0x147c04587f70ff2 0x14c41478019025a))) (q (q (w 0x168c05a88050166 0x4c00cc147007e 0x140ca4013832e 0x2e12009c013032e) (w 0xa605184890052 0x201a044c0ef007d 0x87426685a30052 0x4c01f8089044e)) (q (w 0xf441dd40298166 0x1d343b9813305f6 0x10dc59086f30d26 0x1d2424b80688113) (w 0xa601480a38c0a 0x9c452280550371 0x35406b827f0a9e 0x2bdc3b98cbb0266)))) (q (q (q (w 0xfc2d186ef0d26 0x173400984cb03da 0x9c202ac4370166 0x10dc2cd86371c5e) (w 0x9fc01e81b8816b 0x142465d892507ca 0x7fc21b81ed1c5e 0x2bac3fd403d8406)) (q (w 0x7fc10180b5007a 0x4c10d803f00aa 0x1bf4034403d8166 0x1814324874905da) (w 0xa40a984cd007a 0xa601f8029036a 0x2d643a6802b0775 0x22459084fd19f2))) (q (q (w 0x89c10e8231086e 0x199c1f1828680ab 0x20b416c800902c6 0x2cc15980550146) (w 0xa4009803f0b46 0x9ec58482708013 0x10841f38beb0c5a 0x2cc01e8163147a)) (q (w 0x1e2201ec437007e 0x1a601a864905da 0x6d400880b3007a 0xfc014800902a6) (w 0x2cc4e48011100a 0x8c410e80888013 0x612014c4370996 0x24407803f0b16))))) (q (q (q (q (w 0xd5a01ec011100a 0x2262ec862304ea 0x129c1ab83a7045d 0x32aa051c465091a) (w 0x245404483570ac2 0x22c4d58ad50c46 0x14d408f80a30c52 0x86c004858b086e)) (q (w 0xf4402803f0026 0x39c3da40898022 0x10dc10d8beb0fe2 0x2cc009803d00aa) (w 0x224034803f0b46 0xfc2d180b300aa 0x201c01e80110026 0xf40628008807b))) (q (q (w 0xfc2d180288013 0x2cc009803d0a62 0x201c01e80190012 0x742004c8030326) (w 0x53c66e8385043a 0x194035800c8027 0x3404085408033 0x1022014c55906ae)) (q (w 0x241e986050a42 0x360465188a2807b 0x31c41a0838e80ab 0x19649f86050812) (w 0x2d04193829b06ad 0xf4c032406981ea 0xf42fc8b6900d2 0x1d1a032c16f0012)))) (q (q (q (w 0xf41e980650676 0xaac0c040658012 0x240e4803d00ca 0x1a6272835680cb) (w 0x1d1a035c0f50f21 0xe7401e40898a42 0x117c0d8403d80ca 0x22fc0cc876f001a)) (q (w 0xf4c302809f1b3e 0x1d1a032c03d0012 0x6aa045cb27015e 0x17b402782190302) (w 0x6b43a388790532 0xf41e98713042e 0x1e72027c00900ca 0x2c9c0c58d050e06))) (q (q (w 0x9ac0b9869b18e2 0xfe442a89c9006a 0x2410b803d0f6a 0xf405487f0807b) (w 0x240888807009e 0x269c121403d892e 0x27240a2878a809f 0x67446b840880cb)) (q (w 0x36e204fc60d067a 0x386c18083030542 0x37406340a38d66 0x1fc00681db07b6) (w 0x2dc05c890f012e 0x203a04bc253019a 0xc32057c43711fa 0x1fc447e81d30cfe)))))) (q (q (q (q (q (w 0xf4408849d072a 0x2bc25540b3901a 0x203451f83570166 0x3a404f800c815f) (w 0x2a240e980670226 0x10b423283950fe2 0x204451f84af095a 0x1194254409f807a)) (q (w 0x8e404b87f08167 0x1bc05984ab085a 0x1ce404f83a7004e 0x28fc057835506fe) (w 0xf44088a99101a 0x198204bc8030f6a 0xe543f8860d0556 0x1274082841908ca))) (q (q (w 0x27e406803d1022 0x27c48c8cc70959 0x2a6408780150072 0x204440680d5147e) (w 0x25c04fc03d1006 0x44c27a88e4812f 0x12bc2168a8900ce 0xd641ca87f103a6)) (q (w 0x12da057c03d1022 0xe9c013806f0102 0xd641ca87f1015e 0x2be01e8811101a) (w 0x2e412982390fe1 0xea403780810e72 0x2bc25683a7004e 0x203404f87b51532)))) (q (q (q (w 0xd6401e88031022 0x19e412a4097812e 0x2be1578112813f 0x2ce39c877516d5) (w 0x2d66268a65016d 0x28c12581cb1015 0x2bc4f680c90c96 0xf44088465055e)) (q (w 0x19c04f87f10147 0x10d4544880f16f2 0x12bc228842d086e 0x22f205bc03d1022) (w 0x19c062c3db01ba 0x1ed45bc834f0146 0x28e01e881108de 0x1bc05ac2570169))) (q (q (w 0x23f405183b10f3a 0xe9c54c8077101e 0xf440887b5016e 0x1dc29e87f080ef) (w 0x2cc1118c0480ef 0x28e48084ad1ab6 0x1e7403782571899 0x28c1bf83ab06ae)) (q (w 0x203c04f87f111fa 0x1dc25684ab086e 0x204454c85a30f6a 0x17243f8406f807a) (w 0x1c9c1f4832300f2 0x10d43518b7b16f2 0x2b342578451101e 0x1de408846f01aa))))) (q (q (q (q (w 0x35403b849f07cd 0x23f405a879c80ef 0xe9c2d180a30756 0x27e01e8811095a) (w 0x27c059c0790fe1 0x5403b8b3b101e 0x1bc06a810f00a6 0xf440188111532)) (q (w 0x2ba037c0970b46 0x9cc033800d01d2 0xabc30684f5053a 0x91c11d892680ef) (w 0x1de03b87b4812f 0x1fc43ce825306f1 0x1bc03b814f029a 0x194c49c865880df))) (q (q (w 0x2be0298112813f 0x91205ac03d1021 0x30c16783e909b6 0x43c01c801514ce) (w 0x3541fc806f029e 0x13c446c401580ee 0x543f8853d0556 0x2c9a00ac80300de)) (q (w 0x113c4bb4039892a 0x2c9c0c38093092a 0x338c2fb8a9d0e2a 0x150c01384ed09d6) (w 0x8cc2ba82c31896 0xdac3da880d1016 0xbcc34280150bee 0x222037c49d007a)))) (q (q (q (w 0x17bc47e8357092a 0x1a1403785e9145a 0x1be24e803d05e6 0x2a640cf8a871019) (w 0x2d400a806f029e 0x118c5478b9080df 0x17dc0fb8315065a 0x1de1568be31756)) (q (w 0x15ac47e803906ad 0x9c2d840398ad2 0x2222013c80d13fe 0x106411680390986) (w 0x15d401380770f6a 0x1bc3f8880d1016 0x541b5849d0bee 0x1f22037c80f016a))) (q (q (w 0x15d466184650832 0x1fc4406880b13a6 0x1bc314852f0cfe 0x1be01e849d016a) (w 0x291203bc1791c65 0x35e414080cf02f2 0x1c2c18e89a11b76 0x202c404857502c6)) (q (w 0x540378811101a 0x8c05c406f807a 0xd5c22786b50102 0x1d5c2028a8d0a1e) (w 0x17ac2f682151632 0x9341208645060e 0x17dc26486090072 0x17ac31f402391fa)))))))) (q (q (q (q (q (q (q (w 0x8e55480228113 0x1b44615865101a5 0xcec04484088127 0xe41c58d71092a) (w 0x1fc434280930f3a 0x2034304849d007a 0x4c405740898bee 0x62c1d189f10376)) (q (w 0xa644ff81d70bda 0xab4221876710fe 0x8c04440af8112 0x106406a894f0f3a) (w 0x5424e80af0f6a 0x1fc466180de8047 0x8c33f880f0a5e 0x2d4037849d007a))) (q (q (w 0x1a7c39282128047 0x22a202fc05f0d3a 0xec02f82cf029e 0x8cc4858093037a) (w 0x275201dc31d02c6 0x9c48485730316 0x17e40680a1046a 0xab402f84430f39)) (q (w 0xb845c3868c80bf 0x15242e882651c66 0x1cc44a48287085e 0x17c3da80d517d6) (w 0xc5c0b1803b0fe2 0x8c1a8880d1012 0x8e0378015016a 0xee04a84950291)))) (q (q (q (w 0x11bc250819f0a35 0x2e4403188e480bf 0xec1ab8081078e 0xeac051406391fa) (w 0xdf2037c151095a 0x1ed404080d51c16 0x1e7401d806306ae 0x1fc402f88fd00de)) (q (w 0x10dc217880f00f2 0xf440885a3085a 0x12bc1d8834e80bf 0x11a42378151033e) (w 0xec394806280df 0x1bc255406391fa 0x203c031879d02a2 0x17c01e88110a5e))) (q (q (w 0x1fc4156848080c7 0x9a400a802300c6 0x8e011801500be 0x17e1f58a2f1761) (w 0x18e14188f90509 0x200a037c207077d 0x17b428540898046 0x95c01d80288127)) (q (w 0xc7c27640a1917e 0x2be24a86de8147 0x132429a855d1111 0x3401781fa816f) (w 0x4f42a081210032 0x1fc12481d70d6a 0xf64247808a805f 0x34ec30d835680ff))))) (q (q (q (q (w 0x1a9a045c677090a 0xb2205cc1370ce2 0x31e1ec86cd0bc2 0x32038c9cf00e1) (w 0x2d02066c76f0f22 0x33e3b7800d1c56 0xc7c264876b0199 0x35e3048d9e81a7)) (q (w 0xaac306809706f1 0xb5416e86ee812f 0x39e11e88b081bf 0xbc59384950052) (w 0xa623085f911fa 0xbe2fc88fd0141 0x1dfa050c36d0125 0x1eb405680950d62))) (q (q (w 0x2b619d88a6812b 0x1bfa077c56f06ad 0x1c1c3a385f30096 0x4862428b268097) (w 0x19a025c04b0291 0x46608c811701ba 0x2c9a098c40f1859 0x1fe247807f04a2)) (q (w 0x1e3a099c59f0e81 0x5d437d413781fe 0xfda09ec471109e 0x17f405141458bb2) (w 0xc7c28a40a38992 0xfca0a3c4c9127e 0xa6c05c41498656 0x13fc31a40b988aa)))) (q (q (q (w 0x18ba0a6c61110be 0x352470d4151927e 0xe7c49041538602 0x19c089416f91d6) (w 0x5e615784f080cf 0x3b415788bf00cd 0x6060d48cae80cf 0x1ce20c2c4610d69)) (q (w 0x91c49341878c2e 0x320c9c9ed0612 0x17320cac8bf09ea 0x4e441a41978862) (w 0x349c51e4199903e 0x6ae114878e833f 0x1ce20d8c3d70019 0x1bcc21c84311b0a))) (q (q (w 0x184416a85b70a8a 0x6e60f08b22836b 0x72e2bd846f0ca5 0xa20a3c60b028d) (w 0xadc0974029917e 0xc4c14c84650316 0x1f4a097c57510fe 0x28437f41d18be6)) (q (w 0x25d40408047098e 0x33c24a808d06ae 0x11842fc80950096 0x1f4a040c8bf11fa) (w 0x11843cb80390126 0x8846fa82be811b 0x20627b80808143 0x1faa0dfc1bf1081)))))) (q (q (q (q (q (w 0x7443b741d3807a 0x1f4a0e8c3ef07da 0xfbc0e8876f0bbe 0x22220e8c6b1134e) (w 0x132418f853f015a 0x1c3c3b740ad8bee 0x17b425941e19406 0x7b63058767053e)) (q (w 0x79e37b81e7050d 0x7c63238895050d 0x11628180450a09 0x79e2ba81b903cd) (w 0x7ee3718bb30d1d 0x30e429281690df5 0x3fc0e04169840e 0x70630882cd027a))) (q (q (w 0xa0a0ffc6751835 0x26143cb407b80f6 0x782101c4550916 0x96c44341e18816) (w 0x1022102c6fb109e 0x7b444485eb0a1e 0x116c01c85f70966 0x48426484850c12)) (q (w 0xae42cf8e1a83db 0x1834428420d8162 0x22e47e808a8423 0xf4412421388b6) (w 0x23f403442159086 0x2de2fb80b680d3 0x85e424803d1051 0x86616e85531b99)))) (q (q (q (w 0x8763c18b7b06ed 0x88e41280970ff5 0x7dc05780d70549 0x14d42fe86b100d6) (w 0x7de1e9811f0992 0x184447b80a70375 0x37fc27f85cc845b 0x24fc0ee862e845f)) (q (w 0x20bc70d8333046b 0x8ee05881e30b3e 0x8f6410803d1069 0x370205cc48b0171) (w 0x1e62120c2a105ce 0xedc03d424385a2 0x1dac006424585ba 0x1a455980f50bd2))) (q (q (w 0x1a60a88565117e 0x184447b80a70a71 0x27c45e1800c814f 0x3d645f846100d6) (w 0xa120a8c3710445 0x5443f842239616 0x24641da869882a3 0x9e40304247846e)) (q (w 0x51c4044061821e 0x9262b9880b028f 0x203c40180290f39 0x92e30b8a568053) (w 0x112c1ca8a5d0b55 0x16aa126cdeb0dea 0x92412683af1bee 0x61407389b68493))))) (q (q (q (q (w 0x20a43d085f908c2 0x202c49f80291026 0x92c25640e78ae6 0x114c37a83950ca6) (w 0x35412480e71bd6 0x1a5c12380610192 0x53c34282390d42 0x192417985a3093a)) (q (w 0xecc211873881cf 0x88c26b85b3087e 0x304328864d0baa 0x40c11b8e4f04ce) (w 0x15ec34b86a100c2 0x15cc405814704f2 0x7860f088068183 0x207440282399006))) (q (q (w 0xbe455c82868493 0x73430b865705ee 0x135c18887390772 0x52c0a382491ba6) (w 0x202c2b9857b0182 0x88c1d681868183 0x16b42d888930a8e 0x40c11b805904ce)) (q (w 0x43c34b86a100c2 0x71a0a3c6d704f2 0x2fe423a83490706 0x11041f3414b8492) (w 0x92426b831117f2 0x3040a3809f0296 0x1bbc3a7875b0ed2 0x202c12186f50de6)))) (q (q (q (w 0x924405409f81ce 0x27e04f80d501ce 0x196417a898d18ed 0x1e840cd86b48183) (w 0x182073ccb308c2 0x1a5c3508a6918ae 0x51e121814f0de6 0x9241f083991021)) (q (w 0x85417981470297 0x39c4104147813e 0xf430e85f9108e 0x51c0648811007e) (w 0x168c04f8215042e 0x392413682be813f 0x15f443e82e70b62 0x1bc2073c2250d56))) (q (q (w 0x1914342803f007a 0xa8c2a185df0d7e 0x16b449f860b1632 0x12746e08cdd0412) (w 0xfe11282f30b46 0x85c01f82f30295 0x54404f80e7042a 0x27e05a8804807f)) (q (w 0x5449f826100d1 0x2014034c333101e 0x22a0a3c80d1016 0x203440788070d52) (w 0xfe01f8147100a 0x34a031c5d100c5 0x11844068a25117e 0xfc407801500d2))))))) (q (q (q (q (w 0x3c44940699016 0x4a413186d7001a 0x11ec30f87dd0dde 0x3540ab80ad03fa) (w 0x24fc11c876b017e 0x14b451284c90bee 0x182401e851f0b46 0x201c01987f10d52)) (q (w 0x3c045880c801f 0x1a440788070d52 0x3e402803f1016 0xfe401fc277037d) (w 0xdc43f8400f801e 0x1174251800c80d3 0xd5c2ef8273002a 0x23f424a86ff100e))) (q (q (w 0x1e740d08b270242 0x77403482d71a92 0x203c007880b127e 0x17c43b5400f807e) (w 0x1e5c1a881a90dfe 0x23623085a3011a 0x201c03c894f0f3a 0x50406b40ad8066)) (q (w 0x4ec03a83410352 0xf4c45f808d019e 0x2b406484610bf2 0x22403c880b001e) (w 0xcc03c88070a66 0xd040c04033801e 0x14c45f87c7001a 0x1e74230814f021e)))) (q (q (q (w 0x1042de40539456 0x26743ce80e10462 0x32406581851152 0x53c3b381d700a6) (w 0x2dc508404183c2 0x218c63640538f16 0x8cc07381631216 0x22c0f6880d1012)) (q (w 0x28ac3ce815707f2 0x201c354805301aa 0x10440180530046 0x3c01981ad0fe2) (w 0x72c2aa40239016 0xce14385d104ca 0x8e01e80231021 0x2ac4431805b1b9d))) (w 0x73c1158533037a 0x5382ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,15100207189),(3,16980287575),(4,2089172),(5,36876001084446672572481586),(7,5608368700840147746841),(8,6980034645),(9,2535578528344919880065531448205337),(10,968390474627194920),(12,80274080735272),(13,9408852909568586023105),(15,1581168),(16,120960775823493),(17,626462645249575406257245093913),(18,12953264180),(19,8855085734207045771305),(20,633897843928401265615956148240),(21,4362502177),(22,139103255052384),(23,9335137987019024769064),(24,118760477499525),(25,1416266118938000419441426203085356979269697556),(26,8412152194057900466201),(28,1139541013222318225),(29,14430101649),(30,2089175),(31,963853891463331893),(32,42041521135695006998032639322065543193),(34,272378244514564304672924205096),(37,126458737123369),(38,1148544913740783751),(39,69219120722232883017269396),(41,34155917778619832947908626),(42,20771134768315858466097421907279626286),(47,20771459333908819869865572055300554793),(48,688374454119786140626445303824),(49,37481238595360651290722324),(50,8892312545358517182505),(51,14295441448),(52,15502671912),(53,1031445275377049733),(54,1098999267303923764),(55,38388006747047918009958420),(56,609136625549358398486132850729),(57,15101231191),(58,83572548509737),(59,38387970060725903742582828),(60,16980123760),(61,563009331076177940),(62,21104030036372685446239567487525290016),(63,1085493968732086417),(64,5132043908650508557534368279355433),(65,563012080190726185),(66,954831846989275161),(67,62128246136873),(68,968390475097317429),(71,139103523487844),(72,314474553005990655443782287404),(73,139104060407987),(74,117110941819025),(75,14429986856),(77,572019281995980887),(78,15101075568),(79,1032278),(80,38387896287282397079478280),(81,8707903660213207859240),(82,5476443726140886613743508215889926),(83,4686036000204541780009),(84,14429986868),(85,1783487578738401321),(87,1031446924644491461),(88,4686036000755103023157),(89,16979460160),(90,1761406),(92,140203907621077),(93,1013427578130792464),(94,1008864047334326313),(96,42041784819373260337966040640874094653),(98,14429659283),(99,123709756735703),(102,8449599695888791519366),(108,21103766315527213498263997697036337198),(109,257516917532217056534332588038),(111,1783494176009527342),(112,436884902009708561),(113,14765154356),(114,1099002018633785491),(117,10268876852),(119,8449590688689537269908),(120,56630687997993),(121,309519165554809374606010613785),(122,9335178527112387272888),(123,508963389520404559),(124,116551789518869),(125,38388006963242141405921340),(128,1139537163857698921),(132,15436906601),(136,140202833797333),(140,118759605084200),(141,62129319895125),(143,1085494519158989007),(144,123709487939729),(146,981901830580764817),(147,1031443076219510932),(149,123709353820313),(150,8322211925),(151,7932928683853115883623),(152,1013428127551135879),(153,30831298194891981287792661),(154,508963389318750249),(155,215419702678512448858147201044),(156,436896998315434009),(158,38388006868658302826790956),(161,981903480318443653),(162,1130524467246309524),(164,9261296968078413955205),(166,38388006891177951573426236),(169,122106193546839232147038225),(170,26296276606120508650569732),(171,382841706414252057),(172,309519165554809381203818651673),(175,572010484829118496),(178,14905541204447678767136),(180,2576175538829575279699880288100372),(183,139653010866375),(185,14295408692),(186,69827377741871),(187,15504023604),(188,15503401000),(189,1031425479670136872),(190,1013430876934627473),(191,95118829854772),(193,2535603291679657116643798167175212),(196,1026915284114505769),(198,436900846740611104),(200,1013427578131185728),(201,1108007567077343272),(202,117110337470504),(203,563003285842649141),(204,76775054641706370546966553),(206,11208286248),(207,37782916828106975730901013),(211,9408924972111030304961),(213,2576175524320841905651567187623942),(214,864792843481686057),(215,4685981960860659916841),(216,73752887684684618646208644),(218,21104030014091880617636038565951815724),(220,508967238012215341),(223,126458199507046),(224,2576175538829095592293070528643097),(225,1031444175261311109),(226,2007227),(228,15101255893),(229,572024230469443663),(230,29017724939481407440912404),(232,8523427206229745377486),(233,17114833109),(234,220455974060076),(236,140200685805713),(239,562985691106353184),(241,4686035998006323879961),(243,38387564205356124308086804),(244,140202833616936),(245,1382800028217741466647947821708095577693487108),(248,16617074100696583481937785751116873732),(249,37783101295547710209122345),(251,72846304058985988051345449),(252,4685968447862754230310),(253,982955827027276422986642554886),(255,140203706294465),(257,140202833780881),(258,314474553042879621847283253292),(259,68723436593172),(261,20771479603947184743181294286099922988),(262,172884213692894043594231256288337395359752),(263,990910679573217428),(264,1139536614907371733),(265,139104395993303),(268,572025878931218477),(270,980486899010303955421402611788),(271,14905541237437054328885),(276,572025876515356719),(278,4686036001853406519304),(279,37782474043189465130164277),(282,1085495069047627816),(285,328069422671842191927536343476923038638101),(286,123153758814294),(287,1148550411634614312),(288,38387232159455900179226649),(289,35738087759892),(290,68723033874452),(291,38387564205352826578403345),(295,12953264240),(300,563009331411722260),(301,33854018585813373099032620),(302,123709353566344),(303,14227931223),(309,1466420),(311,37480722248666069948809260),(314,9003096602489420095684),(316,17593863929863),(318,135253286338695),(324,604160985196060805085836771369),(325,101166076821556),(326,1098979476094877748),(327,61578758774869),(328,2535578529251208416403032958664724),(329,11953940566460871114756),(331,572025879065714767),(332,1507494),(333,17114554581),(339,12415565864),(340,12416393268),(341,12953526312),(343,12416393256),(346,17114431633),(352,46734009344021),(353,4685981960860659482665),(354,807225765499196308102884999208),(355,454899300049461268),(358,563017031214342189),(359,29139474259987),(367,1842001386330562566),(369,17114013748),(372,38388006882170751916015677),(375,549494684507324453),(376,38388006967750691788636218),(382,722988418703555085364703068164),(389,1153054010523525268),(402,9076834030941080559750),(404,963886881375584320),(407,314474552415622775944287592494),(409,132506789404712),(415,20771479616322655425964912011175411718),(418,9408924972111030304974),(421,1080989269122383959),(423,224306412503116),(425,118209849376820),(430,4612235519711716900941),(435,46733271146501),(439,70126146709437536547643445),(440,15503728680),(442,1139528917520515124),(448,38388006918203398031073356),(450,562985690569449504),(453,76473561182726933536538816),(456,8707894651364685938852),(457,4686036001857030864941),(459,563012082741321796),(466,572025878663061551),(482,314463066513378650913555816466),(484,959364588171853876),(485,936843839980765224),(487,3320792278522472734724),(490,1098998720098902164),(495,21104030009139818081420627422470307865),(501,562979093835259945),(503,990910679573102740),(511,127005942497320),(514,1108004270019068111),(525,1130522268155240510),(526,2555893129225812757670856246001705),(527,15053106167432971141196),(530,123709488275508),(532,134705074340055),(546,4686035998007196393489),(548,1824008432324386822),(550,14698586260),(571,486445941138726917),(572,1842040971433844782),(574,65289853135170858824146985),(575,21104030014091880470053096371689832492),(584,1085481871016599694),(600,127005539582084),(602,2555893129226071174218574612234281),(606,132506654875801),(617,123709353894041),(618,53332153114644),(620,684615318920396824),(623,14295769140),(624,2535581006341135234067634657280044),(627,15101247573),(632,15503654952),(633,16979255380),(634,12349136936),(636,139100570042420),(637,1139543212379906212),(646,563017030140936269),(654,1148548761762775212),(667,9076770979996406718599),(669,2576175536109455283082613892792364),(683,314474553411792001818159595581),(687,572025879065534511),(705,1098979476094623796),(706,98531513050719486512644174),(707,68726725288027),(708,38085258954455229361668140),(713,140203907358906),(714,17114456209),(718,1148555360443424943),(719,1824005681397833749),(720,123709488152729),(722,121504424476732),(724,1824004580007124998),(727,571992889958408224),(731,572025879736918108),(732,2576145825548512420449066393706528),(733,4612194980714175078420),(742,68725651234869),(749,123709353918617),(767,16443547700),(768,16443416628),(798,12953526324),(800,4686036006805034360880),(814,67076786397203),(815,1010196855490247782702537982030),(833,1148557009576927452),(838,4686022496006152257583),(839,218254266122244),(840,1787975236655292420),(841,213858904293420),(842,222652312633348),(843,3318039),(845,1031422182813761588),(848,3318025),(850,828732158008680542),(852,16980353120),(854,3318031),(855,17114587340),(856,14832804046),(857,292763115857379348),(859,1035951623716372582),(866,134152767963188),(870,1108009218089877719),(875,3252517),(877,14429610036),(881,3252519),(882,134698496589876),(884,887265758219247657),(885,216057927548972),(886,1787960941393371154),(887,217707194990636),(889,222105241501740),(890,224854020571180),(893,288265014660677676),(895,14429864102),(896,12953452596),(898,117110337847348),(900,831929559901816493596499083329),(902,68723436593188),(903,1040450275608535175),(911,4169432557562143907857),(913,1026922426577354792),(915,3252549),(917,3318085),(921,3252551),(922,3318087),(926,217709342736460),(927,224307217989731),(929,140754468692020),(931,122060220809414),(932,16510033972),(934,3318097),(937,4686022496006420889647),(940,3318109),(946,3318111),(949,1044962122311327879),(951,14295408774),(952,16979796020),(957,37783101318059662709833774),(965,15301681193),(966,18135842856281024290144260),(968,8449599695888791535749),(978,140199410892852),(983,21103604058719614348968641140684431378),(998,1459212463857246217),(1001,15503605895),(1004,508966138500735024),(1005,134154714030132),(1007,238718270792998917),(1008,4686036006805437251688),(1013,16980295893),(1015,9408830365177337749556),(1051,38387564205356127261220902),(1052,1967626491485306554723745086455814),(1054,16980123744),(1058,572025328839942191),(1061,56631359103055),(1062,37782363340203724858834988),(1063,69827377741886),(1071,69827377725500),(1072,14295441460),(1073,3837138962656105013255),(1079,117111746887825),(1081,119307280056404),(1082,508967237945262128),(1083,119307280056406),(1085,508942496047505425),(1089,69827377872990),(1090,1108009217821393049),(1091,69827377872958),(1097,722987208486467894123423760388),(1099,4685981958661636489263),(1102,84122639433780),(1104,30226540096645993069133849),(1109,38388006967746843095261249),(1110,15368355880),(1111,1144053407936053374),(1114,101715093651496),(1115,224851738640390),(1116,9335137992517053268172),(1117,140754468872397),(1118,14094074003),(1119,1745043),(1120,118206493655092),(1126,468430992873914404),(1130,69825498669118),(1143,33854018585810625662386222),(1149,69825498636358),(1150,16980336855),(1160,69827377856604),(1167,131956697178221),(1170,68727664713805),(1172,32946549349750620708782124),(1181,563000535318700052),(1183,15503515688),(1189,1062946280693858449),(1191,436871705521192977),(1199,314473646348514927369418973228),(1206,1107986667429863444),(1219,15101165767),(1221,8302025743849005637831),(1222,1067415241476603952),(1226,572024230469492830),(1230,79167588868105),(1235,1031444175731146949),(1240,4612194982366663966756),(1252,15435898921),(1254,8855473099851636269140),(1257,572025879736934494),(1266,828719509262376968),(1277,486445391383175204),(1279,131951059410985),(1281,1139534415213011092),(1288,16106987561),(1301,292756517445337105),(1305,4612194980714644938793),(1311,508960089911697440),(1313,563000534983155732),(1314,31131979875570177766735876),(1318,4575067281746565644332),(1319,106115355779217),(1331,47280208003076),(1332,567488191557648428),(1335,508942496047636512),(1340,33853944789827131569438764),(1356,572010485097603104),(1368,88859885123836129285840932),(1383,572025879736918076),(1385,2056376),(1386,77078319285472674971369664),(1387,5839134799),(1394,3542180230654153293840),(1398,138003609223383),(1401,378330957410779140),(1405,4132476041012858945552),(1408,132506252222648),(1414,57181517660167),(1417,382828510462550021),(1424,68725651284027),(1426,3837386691975785865248),(1427,14899576977),(1434,572024229395554336),(1437,563003286044188704),(1438,468429892825489444),(1439,57181517684743),(1440,9003002018100078477460),(1446,572025876515348512),(1450,108312969494662),(1452,1819489987478298665),(1468,1824027674583752780),(1469,1783495277937418316),(1471,4612194982366664065072),(1479,1040453574210543748),(1496,33853944789819433645621292),(1503,1144040764491153513),(1525,50583239565337),(1530,508966138433806372),(1532,52232909922324),(1534,4612194980714980483113),(1548,15101190319),(1551,14647165178680061501444),(1555,4685909894469454929945),(1559,118761551241352),(1560,508960090515251217),(1561,9076798001593970188423),(1564,572025879736934462),(1580,135254628827351),(1582,468400752277233669),(1584,752176461297090601),(1590,3763397025106856566790),(1592,17114218662),(1596,4612122903329531928601),(1598,127005942497446),(1602,88859885128367218314510342),(1615,1148550411634647206),(1628,572025879535558743),(1645,2048187),(1646,436884902009765913),(1655,6913040391),(1660,68726255427661),(1662,139104396026081),(1667,463926291520200745),(1670,3837386660635610390535),(1691,1139548161054703841),(1695,508963937866604583),(1696,1139534415213011140),(1705,38386900045993434027507756),(1707,123709689569425),(1719,572017632325853246),(1721,495453140528029734),(1723,122060287959187),(1727,14161551513),(1730,4686022496006420889679),(1736,1067476821644869837),(1737,572025878663061566),(1766,69827377856572),(1773,572024229798355023),(1778,3837377684775725506565),(1781,69826370871355),(1790,224855966556164),(1791,68726724976693),(1796,563017030409134125),(1805,1819524072808636460),(1815,554003234286264358),(1847,53882311630898),(1853,69827377684559),(1865,1148550411634647238),(1896,292763115857453076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1fc4768804101f1 0xb3c0298079035a 0x8c007880b02ba 0x3e407803d1022) (w 0x354142803317d5 0x53c07e83c48047 0x3e007803e8067 0x204403c82ab025d)) (q (w 0x1fc400a803d0202 0xfe00784f7100a 0xfc020c12d09e5 0x168c24e8080807f) (w 0x15d42d187f1004e 0x2cc007803f0a56 0x1c40281d31022 0x6cc0f58282804f))) (q (q (w 0x16e451f810f0ba6 0x58c06a85750a56 0xebc0f5405382c2 0x14ac03b8221112e) (w 0x12844ca40778aea 0x1dc14183e70ba2 0x8c0b1816100a6 0x14ac40980d503ce)) (q (w 0x26540c780628047 0x26c6b780fd1072 0x11b407f88371096 0x8e2ba852b0046) (w 0xfc013852b0111 0x8c03c4053801e 0x240298329115e 0x3c01f852b004e)))) (q (q (q (w 0x1a1412380288047 0xbcc24e85a30a4e 0x3c011803d029e 0x2c94162402787c2) (w 0x1641338893098a 0x1b5c37180610206 0x1bbc35086970e6a 0x1acc08782790de6)) (q (w 0x32014c14f0486 0x269c3c880af1866 0x9fc0a9403f87a6 0x202467788cd0d2a) (w 0x2d043ce8315007e 0x118445e802f11fa 0xf4c2fc880d0c1a 0xa406580d10192))) (q (q (w 0xa61fc814f0482 0x340ce80930dfd 0x118445f855d00d6 0x13dc014880d0212) (w 0x540078023004e 0x200a013c03d1022 0xbe4028029825a 0x22ba013c0270fd6)) (q (w 0xb3c3d7403f8012 0x2b4c07a40538a56 0x14c0b180891012 0x53c17981ad0a56) (w 0x14e0138023001e 0x8c02980331009 0x26341c54053804e 0xb5c1688a690412))))) (q (q (q (q (w 0x209c1198a6f0606 0x17e4230882b0d06 0x127405a803f000e 0x14c295814f05e6) (w 0x8e0078023004e 0x7e2013c83d0fe1 0x14ac2c0818f108a 0x32142bf8336807f)) (q (w 0x40814045808a 0x90c37986970006 0x99c58686948007 0x1b4c00188930ba6) (w 0xe12186f30d26 0x99c0b38b0d14cd 0xb5c14182870ba6 0x1cd402240038006))) (q (q (w 0x11637586e10de6 0x14e01383f90005 0x3244038a031005 0x112029c05300b3) (w 0x90c030c2c7167e 0x164262802707f2 0x14e007802300a6 0x161423a87330ec1)) (q (w 0x173c30b8503070e 0x160417386550cb2 0x116163804480b3 0x55c00184c500c1) (w 0xfe402c805301aa 0x14e0078023004e 0x11626282430089 0x112030c4f31009)))) (q (q (q (w 0x35402c800319de 0x14c0168061000a 0xe0078023004e 0x201c4048cfd1019) (w 0xc29385230046 0x8444044003801e 0x1ba46a040459006 0x1164038803008a)) (q (w 0x17dc01c8ad30c89 0x28ac354879d1012 0xe6013804501aa 0x379467782cf0d29) (w 0x1bcc01c8163098a 0x11406a81571da2 0xe6013852b007e 0xe401684e700c2))) (q (q (w 0x9c1798003035a 0x182001c00f0046 0x24408400f816a 0xc00783e10047) (w 0x63c71786528007 0xaac0ca400f8b02 0xe001880e804f 0x2354178847f1221)) (q (w 0x1fc2016c887109e 0x1c3201cc805012e 0x1bec39e8acf183e 0xb340e581c105d2) (w 0x1bc06886110a1a 0xfe1d2846d109e 0x362022c10702bd 0xfc02288ef032e)))))) (q (q (q (q (q (w 0x32e4427850d00de 0x184401c846d074a 0xfe00181e30006 0x1a44054053813e) (w 0x18e004881e80b3 0xccc2e383690d5d 0x51448f8ad50b16 0x105c40880a307de)) (q (w 0x56c2a186291016 0x1c346ff80c9085a 0x86c53482070b9a 0x31e466e81df0402) (w 0x16417982d9029e 0x14c1fc813900c6 0xfe001849d007e 0xc01c81e3013d))) (q (q (w 0x37c218885e80a7 0x34416f868f069e 0x3f4427850d00de 0x376c1d2846d03c6) (w 0x64a034c61101fe 0x181c15581430932 0x1fc440880270536 0x18c1fc849d082e)) (q (w 0xfc029813900d2 0x10e420f40278006 0x108c07e811c80d7 0xa0a03bc4670c26) (w 0x12941058d3f1ae6 0x1e62bc82070a4e 0x2062358ad70959 0x2040688dfd00d5)))) (q (q (q (w 0x29a410385cd029e 0x31e466e81df0402 0x1a401382d9029e 0x9e001803f00a6) (w 0xf4c2058455041d 0x14e04e87f0807f 0xfec0b44081900e 0xd7407f834f05be)) (q (w 0x149c04d857513a6 0x22e04082970c22 0x201c3f881e91021 0xc01c80590116) (w 0xb7c32f4039804e 0xff407f833880b3 0x7c2045c34d08e2 0x22c21e80d506ce))) (q (q (w 0xb342a587350eb2 0x217c5678dcd043e 0x23616c86110452 0x21ec40882030f39) (w 0x201c002806305b2 0x149c455408d811a 0x355c1e58b268127 0x122c14d88bf0032)) (q (w 0x18c40388110f3a 0x21ec046811b0126 0x8d470d401985b2 0x203419980b10b3e) (w 0x10f2046c0191016 0x1bd439b875b0116 0x140468243048a 0x217c6e683650452))))) (q (q (q (q (w 0x39ec4af408d85b2 0xb9411d82451aa6 0x8a430888310162 0xb6442f8dcd06ca) (w 0x2032046c019011a 0x201c4058811047e 0x9c01c8019011a 0x77c70d408d8006)) (q (w 0x167c238884f020e 0x1416c8297029a 0x5ac07f878c812f 0x90c12282871762) (w 0x217c6e683650abe 0x25c403409d85b2 0x203204bc019013a 0x18c408809d8172))) (q (q (w 0x25c40380a3800a 0xe40138019011a 0xfc40140198006 0x6406a80c9100a) (w 0x7c201fc027100e 0xfa414384dd0452 0xb641b3824504b2 0x25e0e48802811b)) (q (w 0xfc00c808d100a 0x9c40380030072 0x201200cc019013e 0x8cc32040278392) (w 0x58c148884d0a66 0x91412182870452 0xb6406a893b0876 0x2fe42bd84748073)))) (q (q (q (w 0x1bcc42788870eca 0xd740e6403f8df6 0x8842be86411106 0x18440408533007e) (w 0x35401c8207048a 0x6424e80271006 0x5a400540278006 0x1ccc347833704ce)) (q (w 0x220c1ae846916f6 0x8b42be805b00ae 0x81c122802d0df6 0x18440e585bb0a66) (w 0x28cc0f981b48017 0xe630882cd0a66 0x24a2016c6fb0059 0x376c68389fb11aa))) (q (q (w 0x86438682050df6 0xfe3088163014e 0x1ac402780c900dd 0x1254247884f001e) (w 0x202c4e4804b08ca 0x203401f880903ee 0xcfc01b80cc801f 0x17346ff842d0862)) (q (w 0x72c1668533005a 0x25418740378c22 0x32c01b80a1133a 0xe4005867f1012) (w 0x22fc00785a30a66 0x201430886490c52 0x21440381e30fe2 0x640018027100e))))))) (q (q (q (q (q (q (w 0x3e16c81aa8017 0x197434a805b03f5 0x1bd43778c390e7e 0x81c299806f0de6) (w 0x184416680ff001e 0x1741ae8ae4804f 0x2842be868d08e6 0x3c09e802702ea)) (q (w 0xb3429980ff040e 0x91400740278c22 0x41c0b2400f81fe 0x9e2dd8026806f) (w 0x2cf46c2813d00a9 0x15142db82d504f6 0x2ff4519816303e6 0xb342998005093a))) (q (q (w 0x43410640398c22 0x14cc16c809314de 0x26c0998e6e807f 0x127413285cd045e) (w 0x14a025ce7b000a 0x167c01b400f801e 0x64005800f00a6 0x1274013400f8006)) (q (w 0x18441668154804f 0x16201bc0cb01a2 0xdc050857d00ae 0x14cc01c804b027a) (w 0xfc73d8611059a 0x64005800f004e 0x1ccc045400f8006 0x114286821d11de)))) (q (q (q (w 0xe9465c846d00d2 0x293c18740278c22 0x30c433f82bb0f3a 0x168c29982cd005a) (w 0x213c3f8806f004e 0x201c1d2846d0066 0x1924308800b001e 0x2e00c80030c52)) (q (w 0x67c06883610d21 0x15142dd89b101be 0x14cc519816303e6 0xfac2e882cc801f) (w 0xb6005809e804f 0xe42019c00b0146 0xa1c03d815b0a86 0xe616c896c806f))) (q (q (w 0x181c01c810d13c9 0xb641198a6f035a 0x14cc005881105e6 0xe600180190066) (w 0x355c2b989ff0b61 0x1fc400d81ff074e 0x122c22a829b0072 0x168c016800500c6)) (q (w 0x204400c80330a66 0x189466d401b8016 0x240cc40338b26 0x4e16c80128073) (w 0x203400980330fe1 0x640018811100e 0x4e005802d0036 0x9c5218079026d))))) (q (q (q (q (w 0x1dc3bd403381e6 0x75403586c90c66 0x17442e981350dea 0x6ea01fc84b004e) (w 0x3f43478a450156 0x12c2022c0ff0a66 0xdc131832b117e 0x51201bc4c90506)) (q (w 0x165c334860f0b4a 0x32409386af06ae 0xde14d8603006e 0xdc40581070065) (w 0xf84007880901e6 0x1dbc0a4800c8067 0x165c24c804d0cd2 0x181c14d84c903a2))) (q (q (w 0x42c0224037917e 0xdc405803f0fbe 0x3cc404803305aa 0x20444038417001e) (w 0xe41f08013004e 0x2c01683f90036 0xe3da80030032 0x462005c12d09b1)) (q (w 0xa007c003055e 0x1c407401380ce 0x6e00980228033 0x8e47d82c109a9) (w 0x200a013c073100d 0x9c00d80130046 0x5400dc8050026 0x21dc00740138026)))) (q (q (q (w 0x6c1fc80130006 0xc9429b8c2e801f 0x32009c0030c1a 0x1c3c62c88bf0286) (w 0x18341e984050026 0x222009c8070112 0x21dc0098003081a 0x4e1fc80030026)) (q (w 0x12e41ab83c30d01 0x103c01e898b0976 0x5624280030b42 0x1b3400a8459130d) (w 0xc2d0840f0c1a 0x6c22d80208037 0x12140248d77001a 0x4c20781150b42))) (q (q (w 0x34dc00a401b8006 0x10a41ab84591b22 0x4c424280c715da 0x6c06e80e9001a) (w 0x560018013081e 0x13ec13a80c516a9 0xc1b7880f0bee 0x1e2c264876b1422)) (q (w 0x3c40189c90a3e 0x17740e182748037 0x201c2428885171e 0x31641ab80650036) (w 0x28444e4878b023e 0xc306800f002a 0x203c47e83568043 0x1e2c08f836f0036)))))) (q (q (q (q (q (w 0x21dc4018a111392 0xfe40018021081a 0x1fc400780150a3e 0x35fc4428012802b) (w 0x4e001860d002a 0x4c50884bd1391 0x4e0078003002a 0x561f08061101d)) (q (w 0x22dc035401b8026 0x99c47d8e7b0086 0xb9421882f100be 0x11b442f8dcd0a1a) (w 0xe943088d931972 0xb640078003020a 0x8e00988048043 0x8a013c86f0569))) (q (q (w 0x1134092402d84be 0x17f41ea89a68067 0xb64070879c806f 0xe600788070036) (w 0xe6c1cf84910a39 0x327c74983c1034a 0x204201fc58b068a 0x8400180ed004e)) (q (w 0x6c01188070072 0x97402382a28043 0xfc400685e50be6 0x176c22a80e50656) (w 0xc010841101da 0x104423e88090bfa 0x8400d800f0006 0xc12787f08037)))) (q (q (q (w 0x318408940218036 0x1fc44ff82ad0532 0x168c00180ed001e 0x76433f40278036) (w 0x1c3f882ad061a 0x9c2d180030046 0x1fc2010c01b0042 0x6c010800309a6)) (q (w 0x8600980608037 0x8200dc01b0059 0x5bc289402187c2 0x192465c85730c16) (w 0x8c24e851f0026 0x27242648021101e 0x1e72011c01b001e 0x1fc416c80e1007e))) (q (q (w 0x27240118811034e 0x8440780131422 0x6c3c5800f0036 0x5f40384021801e) (w 0x115412e80370062 0x21cc28f80ed0bb6 0x272430584c907c2 0x84403800f0036)) (q (w 0x3c00d878b0006 0x24941c088068007 0x2044002828f0c22 0x14cc01788051006) (w 0x24007801b0a56 0x3ba001c0130006 0xc0bb803b00fe 0x4e22a830a801f))))) (q (q (q (q (w 0x2bc3a3827d1181 0x9ac30683d30656 0x203c00183750006 0x5cc0094015802a) (w 0x2012009c0030cfa 0x6e0018807084a 0x36a010c35f14f1 0x1f6c3da40238006)) (q (w 0x2182013c0030bfe 0x5cc0bd402d8006 0x1e72017c003054e 0x18440078ddb088a) (w 0x202c04f801b0fe2 0x137c0bb8015100a 0x2de2007c00302e6 0x274c0418e1b06ba))) (q (q (w 0x6c3f88c390aea 0x5dc00a86111016 0x203404f800309be 0xf7a007c02f001e) (w 0x2ec2018ccb9169a 0x2c84257863306be 0x16743078145085a 0x204430387a503fa)) (q (w 0x49c1ea83570062 0x13342d1880b082e 0xfe40bb81050bfe 0xe140b9826b0d36) (w 0xbc00780150056 0xc6001849d004e 0xc13581a318e1 0xc40ac880c806f)))) (q (q (q (w 0x9c017800f002a 0x1d402840158006 0x68c04c83430066 0x4ec09181db1832) (w 0x34001845502e6 0x4142ff88bf00da 0x9ac34d83f902ee 0x201c001845502e6)) (q (w 0x3c013802f002a 0x272400184df0fe2 0x3e0018177005e 0x5600188b50f69) (w 0x82013c00f1005 0x2cd425584af08d2 0xbe02d810e8043 0xa32018c00302fd))) (q (q (w 0xc31e40338006 0xee001828a8073 0x5b201fc00302e5 0xc30040438006) (w 0x11e00185fe808b 0x5c2024c00304d5 0xc44e404b8006 0x13e00186c4809b)) (q (w 0x1b6a028c00305c5 0xc37640558006 0x16e00186e480b3 0x1c0202ec0031499) (w 0xc579405f8006 0xd6001803480cb 0x1c8a034c0030e09 0xc2c1406b8006)))))))) (q (q (q (q (q (q (q (w 0x1c6001874280df 0xbf2039c0030ee1 0xc27c40758006 0x1e6001817680ef) (w 0x137a03dc00306a5 0xc054407f8006 0x21600182a88103 0x1fba044c00301d5)) (q (w 0xc012408b8006 0x23600180e2804b 0xa9a015c0030055 0xc3a440938006) (w 0x26600188ac812b 0xf2204dc0030511 0xc05e40a18006 0x1b6001806c8147))) (q (q (w 0x96a001c00302b1 0x213c44382d305b6 0x33f440740a781f6 0xb0c0dc826e8153) (w 0x29bc2d78deb10ea 0x14a4119802b099a 0x2442055c5750132 0x183404a40218042)) (q (w 0x10d414940958f6a 0x2b639585a90892 0x2b436b805700e9 0x13341138b590dde) (w 0x386a03ac0270132 0x6dc02b81e5015a 0x62c03a83050376 0x12426682e50dfe)))) (q (q (q (w 0xac0138b130b5e 0x228203ac0990a56 0x10b425784ab08de 0x11c266841b0c8a) (w 0x1574013802b1532 0x3c20c880d00ea 0x201c4078095020a 0x176172805c808f)) (q (w 0x27c03c80471015 0x2a4406404787f2 0x79402e4047808e 0xc0c37f818b036e) (w 0x14cc18285af00bb 0x264119802b0092 0x82023c0b5008e 0xa4a010c611086e))) (q (q (w 0x13342d484490876 0x218c17a80a680eb 0x1c9c37980751a1a 0x2c4c37786d70096) (w 0xe1430884cd0306 0x9c04a85af169a 0x1e44e480990056 0x218c03a40a98132)) (q (w 0x12c05482330a66 0x1bbc37986d70e4e 0xe145a685af1626 0x9c01584cd012a) (w 0x11e02380b50132 0x26403c80f11085 0x12e004800f00c6 0x28a023c0471009))))) (q (q (q (q (w 0x133400883850042 0x9c09680990056 0x11c0138005008e 0x86023800f0096) (w 0x8429488ab0155 0x3c40c80630132 0x11c043804700f2 0x1eda007c0210132)) (q (w 0x1fc2010c7f3004a 0x204402400f801e 0x21c00f4025801e 0x3c0128099004e) (w 0xa72012c809001f 0x1ed2013c60d0092 0x24c0134047810a 0x3c04a8035004f))) (q (q (w 0x30c17783e88097 0x6dc02b85a90d1e 0x12c40340578376 0x13d403b404b900a) (w 0x1de0f7818880eb 0x12c40780730015 0x2443a687088017 0x15fc1c9850d1c36)) (q (w 0x1314427888305ca 0x94308846d0a46 0x1a6024806880e7 0x5e4236818d1031) (w 0x1cc3da80670056 0x2e025800b0fe2 0x203a033c09300d1 0x6fa039c09300ea)))) (q (q (q (w 0x10c457d407589e2 0x2cd461384ad088a 0x12c236814f0a1a 0x1cc00587f10c22) (w 0x6600c804a8017 0x1f2039c04b0052 0x184428683a5070a 0x1fc4025802b08da)) (q (w 0x12a005c0730016 0x7c00540298052 0x3c047883a8017 0xfe4352807480e7) (w 0x1b425840758126 0x29bc06089cd011a 0x14b4255842d00ea 0x643f9880f0056))) (q (q (w 0x4b402d804900e6 0x168c025846d07f2 0x161c2ab40198016 0x11b42968d85159e) (w 0x1a202dc5450c22 0x16c035c00f00d6 0x1ce00c800b0096 0x3c3fc809b0f79)) (q (w 0x1141f0805b00eb 0x3c00187f880f3 0x12c039807900b6 0x2cea039c0190016) (w 0x11b43fc88170056 0x64039805b001e 0x6603f800b0096 0x3c1a540298052)))))) (q (q (q (q (q (w 0x6401485a300b6 0x2e403804b0016 0xba00cc0590ba9 0x22408b40238046) (w 0x214005849d10ee 0x84c40740298f6a 0x6c401402f8016 0x14ec21984488037)) (q (w 0x2a025ccf919de 0xc44a54059812e 0x1543e98121001a 0x37342a1880b0f3a) (w 0x15c10d823105ea 0x12c05386ff0316 0x16bc58986f30dde 0x164024802b169a))) (q (q (w 0xa40058e09004e 0x360178611004a 0x424049893f00f5 0x3c012800d0a62) (w 0x34029800a801b 0x116c03888b8801b 0x3440240298cee 0x12404983fe801b)) (q (w 0x36006880c805f 0x2c002812b1005 0x1ed400680150063 0x19dc45d8028802b) (w 0x62014c00b101e 0x157c377801981fa 0xbc5a686b7098a 0x184470480690056)))) (q (q (q (w 0x3400583f90052 0x2c043f84029804a 0x5404980290016 0xa6020880e802b) (w 0x4ac3da402f801a 0x32020c00b008e 0x1043db80850062 0xc6006800b000a)) (q (w 0x184401284c50031 0x1a3a00cc6ef001a 0x1bbc63680fd0046 0x14c4002802381fe) (w 0xac2d78b4d0032 0x943088e090016 0x540178031001a 0x4e00987f0802b))) (q (q (w 0x1b405081f50311 0x4e009800a8033 0xfc0228019027d 0x4c4014019801e) (w 0x340058005002a 0x174537400d901a 0x9c29982330b5e 0x4e0158049001a)) (q (w 0x16bc01284e10035 0x1904182808305a6 0x127401385330466 0x4c015800d0016) (w 0x1b4c0214013900a 0x2043f840158d26 0xa4009c8050026 0x1403588168037))))) (q (q (q (q (w 0x9600780130016 0xec022804d0f6d 0x5c0524029809e 0xee419087cd0002) (w 0x1ab442782f50b66 0x1bcc197872d0e9e 0x12744d88b3d08f2 0xb6c169800b000a)) (q (w 0x6c2a286110ea6 0x6006852d0026 0x32408784770029 0x40ad803b0052) (w 0x361416982db0ea6 0x151429689111b9a 0x140068093004a 0x6c30880130016))) (q (q (w 0xfc05040018056 0x56c01480850f6e 0x1bbc01186e31562 0xc1416985af1156) (w 0x429982330106 0x1400680490056 0x600d80130016 0x19c0c883710d6d)) (q (w 0x151429687e10aea 0x2c1fc800d004a 0x56000801b0026 0x1bc019807700bd) (w 0x5e00780390092 0x143fc807f102d 0x3c00980010016 0xb403f87b28047)))) (q (q (q (w 0x12400c40218042 0x62c38f80ba8033 0x17c63e81c5149e 0x64435b8039002e) (w 0x141fc80210032 0x14cc02480010016 0x16dc2168545035e 0x6c00980150046)) (q (w 0xf43e24001801a 0xf3a002c0010f72 0x9c415400b86b6 0x18c0048bbf0022) (w 0x3c00084f700ce 0x460008810801b 0x442180670011 0x24c024800d07fe))) (q (q (w 0x4e0008062801b 0x563da80510021 0x253c1188c5d00c9 0xdc0d84017801a) (w 0xf5435881430116 0x1654007803f008a 0x1fc407f80170f3a 0x27c3c58417003e)) (q (w 0x4400a8105007a 0x4006800f100e 0x5404e8010802b 0x3200ac00100c6) (w 0x3200bc4550032 0xf403040198a66 0x74005401b8022 0xe5c5fa8b7f0b0e))))))) (q (q (q (w 0x1ef400280f70a8a 0x6400d880f005a 0x3400780150466 0x1c01680048017) (w 0x8242c44005901e 0x151416985ad0fb2 0x1d453783850606 0x64403800b000a)) (q (w 0x11400a823305e6 0x18c00680010056 0x1600980170002 0x3400780350479) (w 0x1074416400b8002 0xc0c15e80030106 0x2c0158a6f0466 0x203c0078001001a))) (q (q (w 0x1400a800b000e 0x203c08880608007 0xe00080031022 0x20c01584b50605) (w 0x168c0018809123e 0x3400080150466 0xe0008063001e 0x18c001807f0fe1)) (w 0x42000c3e10002 0x10012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h14 h15 h28 h33 h36 h41 h44 h58 h59 h60 h64 h78 h79 h80 h91 h94 h95 h100 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4078,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1131 21),(R Z2218 u75 75),(R u121 Z2982 121)⟩,⟨(R u78 Z288 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2413,(R Z3312 u124 124)⟩,⟨(R (R (R u11 Z533 11) u15 15) u27 27),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2613,Z3553⟩,⟨Z927,(R u37 Z1959 37),Z2824,Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4124,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1189,(R u37 Z2290 37),(R u121 Z3138 121)⟩,⟨Z353,(R (R u91 (R Z1392 u75 75) 91) u95 95),Z2439,Z3357⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1734 u33 33) u36 36),Z2648,Z3613⟩,⟨Z972,(R u101 Z1998 101),(R Z2856 u117 117),Z3908⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4152,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1216,(R Z2353 u14 14),(R Z3207 u94 94)⟩,⟨(R u11 (R u1 Z417 1) 11),(R u21 Z1456 21),(R Z2487 u80 80),Z3430⟩,⟨(R u79 Z765 79),Z1811,(R (R Z2699 u100 100) u124 124),Z3668⟩,⟨Z1024,Z2047,Z2903,Z3936⟩⟩,⟨⟨(R Z164 u36 36),Z1234,(R u78 Z2374 78),(R Z3259 u95 95)⟩,⟨Z489,(R Z1524 u14 14),(R (R Z2563 u58 58) u178 178),Z3500⟩,⟨Z897,(R u37 Z1910 37),Z2792,Z3753⟩,⟨(R u21 Z1078 21),Z2117,(R u121 Z2935 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4106 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1144 21),(R Z2222 u75 75),(R u121 Z3039 121)⟩,⟨(R Z296 u69 69),Z1328,(R u79 Z2417 79),Z3317⟩,⟨(R u11 Z567 11),(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R Z2619 u59 59) u179 179),Z3561⟩,⟨(R Z932 u81 81),(R u37 Z1970 37),(R Z2832 u53 53),Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4131,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1194,(R u101 Z2322 101),Z3158⟩,⟨(R Z376 u136 136),(R u91 Z1423 91),(R (R Z2457 u44 44) u176 176),Z3380⟩,⟨(R u78 Z651 78),Z1757,Z2654,Z3637⟩,⟨(R u91 Z982 91),Z2019,Z2869,Z3914⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1220,(R u78 Z2359 78),Z3211⟩,⟨Z459,(R Z1470 u157 157),(R u121 Z2516 121),Z3446⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95),(R u37 Z1873 37),Z2766,Z3691⟩,⟨Z1039,Z2057,Z2909,Z4019⟩⟩,⟨⟨Z178,(R (R Z1256 u17 17) u27 27),Z2385,(R Z3263 u95 95)⟩,⟨(R u78 Z496 78),(R (R Z1574 u15 15) u27 27),Z2586,Z3506⟩,⟨Z901,(R u101 Z1932 101),Z2796,Z3757⟩,⟨(R u21 Z1084 21),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u121 Z2939 121),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4113 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),Z2262,(R u57 Z3106 57)⟩,⟨Z333,Z1338,(R u79 Z2424 79),Z3322⟩,⟨Z607,(R (R Z1657 u80 80) u95 95),Z2639,Z3603⟩,⟨Z946,(R Z1983 u167 167),Z2840,Z3870⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4137,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1199,Z2332,Z3178⟩,⟨(R Z401 u80 80),Z1431,Z2467,Z3415⟩,⟨(R u78 Z704 78),Z1765,(R u60 Z2662 60),Z3644⟩,⟨Z995,Z2026,(R (R Z2884 u64 64) u184 184),Z3923⟩⟩,⟨⟨(R Z139 u75 75),Z1224,Z2366,Z3231⟩,⟨Z473,Z1501,Z2544,Z3475⟩,⟨Z797,(R u101 Z1889 101),Z2770,Z3742⟩,⟨(R u21 Z1046 21),(R Z2063 u100 100),(R u57 Z2925 57),Z4025⟩⟩,⟨⟨(R Z190 u100 100),(R u121 (R u91 Z1274 91) 121),Z2394,Z3298⟩,⟨Z501,(R (R Z1579 u15 15) u27 27),Z2591,Z3522⟩,⟨(R Z908 u17 17),(R u101 Z1936 101),(R Z2803 u117 117),Z3774⟩,⟨(R u85 Z1105 85),Z2166,(R u121 Z2943 121),(R (R Z4067 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4117,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1180 u95 95),(R (R Z2275 u100 100) u124 124),(R u57 Z3118 57)⟩,⟨(R u79 Z343 79),(R (R u91 (R Z1388 u75 75) 91) u95 95),(R u79 Z2428 79),Z3327⟩,⟨(R (R Z616 u75 75) u80 80),Z1730,Z2644,Z3609⟩,⟨(R u91 Z967 91),(R u101 Z1988 101),Z2850,Z3901⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4144,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z1206,Z2343,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z405 u80 80),(R Z1446 u124 124),(R Z2483 u80 80),Z3424⟩,⟨(R (R u78 Z719 78) u80 80),(R (R Z1788 u33 33) u36 36),Z2680,Z3661⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2033 u36 36),Z2890,Z3930⟩⟩,⟨⟨Z152,Z1228,(R u78 Z2370 78),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z480 u14 14),Z1513,Z2553,Z3493⟩,⟨(R (R Z801 u14 14) u15 15),Z1905,(R Z2777 u53 53),Z3747⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),(R u121 Z2931 121),Z4032⟩⟩,⟨⟨Z247,Z1293,(R Z2408 u15 15),Z3305⟩,⟨Z505,Z1614,Z2600,Z3546⟩,⟨Z923,(R u101 Z1940 101),Z2813,Z3814⟩,⟨(R u85 Z1112 85),Z2170,(R u121 Z2978 121),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4103 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1133 21),(R Z2219 u75 75),(R u121 Z3036 121)⟩,⟨(R u78 Z290 78),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2414,(R Z3313 u124 124)⟩,⟨(R (R (R u11 Z538 11) u15 15) u27 27),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3555⟩,⟨Z928,(R u37 Z1960 37),Z2826,Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1190,(R (R Z2299 u41 41) u173 173),(R u121 Z3143 121)⟩,⟨Z371,(R (R u91 (R Z1393 u75 75) 91) u95 95),Z2444,Z3359⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1735 u33 33) u36 36),(R u60 Z2649 60),Z3632⟩,⟨(R u91 Z979 91),(R u101 Z1999 101),Z2859,Z3909⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4153,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z1217,(R Z2354 u14 14),(R Z3208 u94 94)⟩,⟨(R u11 (R u1 Z420 1) 11),(R u21 Z1458 21),Z2488,Z3441⟩,⟨(R (R (R u79 (R Z771 u75 75) 79) u80 80) u95 95),(R (R Z1812 u97 97) u100 100),Z2753,Z3670⟩,⟨Z1026,Z2051,Z2906,Z3938⟩⟩,⟨⟨Z172,Z1235,(R u78 Z2375 78),(R Z3260 u95 95)⟩,⟨(R u78 Z491 78),(R Z1525 u14 14),(R (R Z2565 u58 58) u178 178),Z3501⟩,⟨Z898,(R u37 Z1911 37),Z2793,Z3754⟩,⟨(R u21 Z1080 21),Z2135,(R u121 Z2936 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4107 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1154 u151 151),Z2250,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1335 u94 94),(R u79 Z2418 79),Z3318⟩,⟨(R u11 Z570 11),(R (R Z1654 u94 94) u95 95),Z2626,Z3598⟩,⟨Z936,(R u37 Z1971 37),Z2837,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4132,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1195,Z2325,Z3166⟩,⟨(R Z377 u136 136),(R u91 Z1425 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3382⟩,⟨(R u79 Z656 79),Z1758,(R u60 Z2656 60),Z3639⟩,⟨(R Z985 u81 81),Z2020,(R (R Z2880 u64 64) u184 184),Z3916⟩⟩,⟨⟨(R u65 Z126 65),Z1221,Z2361,Z3225⟩,⟨Z462,(R u85 Z1490 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3470⟩,⟨Z794,(R u37 Z1875 37),Z2767,Z3692⟩,⟨Z1040,(R Z2058 u100 100),Z2910,(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨Z179,(R u121 (R u91 Z1265 91) 121),Z2387,Z3292⟩,⟨(R u78 Z497 78),(R (R Z1576 u15 15) u27 27),Z2588,Z3517⟩,⟨Z903,(R u101 Z1933 101),Z2797,Z3765⟩,⟨(R u21 Z1085 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2940 121),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1167 85),(R (R Z2270 u100 100) u124 124),(R u57 Z3111 57)⟩,⟨(R u79 Z334 79),(R Z1339 u94 94),Z2425,Z3323⟩,⟨(R (R Z612 u75 75) u80 80),(R (R Z1658 u80 80) u94 94),Z2641,Z3604⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1985 101),Z2841,Z3871⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4139,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1200,Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z402,Z1432,Z2469,Z3417⟩,⟨(R u78 Z706 78),Z1782,(R u60 Z2665 60),Z3645⟩,⟨Z1001,Z2027,(R (R Z2885 u64 64) u184 184),Z3925⟩⟩,⟨⟨Z141,Z1225,Z2367,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z474,Z1504,Z2547,Z3488⟩,⟨(R (R Z798 u14 14) u15 15),(R u101 Z1891 101),Z2771,Z3743⟩,⟨(R u21 Z1050 21),(R u121 Z2093 121),(R u57 Z2927 57),Z4026⟩⟩,⟨⟨(R Z191 u100 100),(R u121 (R u91 Z1277 91) 121),Z2399,Z3299⟩,⟨(R u78 Z502 78),Z1606,Z2592,Z3524⟩,⟨Z920,(R u101 Z1937 101),Z2806,Z3810⟩,⟨(R u85 Z1106 85),Z2167,(R u121 Z2944 121),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4120,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,Z2276,(R Z3129 u53 53)⟩,⟨(R u79 Z344 79),(R (R u91 Z1389 91) u95 95),Z2429,Z3328⟩,⟨(R Z617 u80 80),Z1731,Z2645,Z3610⟩,⟨Z969,(R u101 Z1995 101),Z2851,Z3903⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4146,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1213,Z2346,Z3187⟩,⟨Z406,Z1447,(R Z2484 u80 80),Z3425⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z1808,Z2686,Z3663⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2034 u36 36),Z2892,Z3931⟩⟩,⟨⟨Z155,Z1230,(R u78 Z2371 78),(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z484 u14 14),Z1515,Z2557,Z3495⟩,⟨Z883,(R u37 Z1906 37),(R Z2778 u53 53),Z3749⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2106 121),(R u121 Z2932 121),Z4033⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1294,Z2409,Z3306⟩,⟨Z509,Z1620,Z2606,Z3548⟩,⟨Z924,(R u101 Z1941 101),Z2814,Z3816⟩,⟨(R Z1128 u94 94),(R u11 Z2188 11),(R u121 Z2979 121),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4104 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1140 21),(R Z2220 u75 75),(R u121 Z3037 121)⟩,⟨(R u78 Z291 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2415 79),(R Z3315 u124 124)⟩,⟨Z565,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3557⟩,⟨Z929,(R u37 Z1961 37),(R Z2829 u53 53),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1191,(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨(R Z374 u136 136),(R u91 Z1421 91),Z2450,Z3372⟩,⟨(R u79 (R u78 Z648 78) 79),Z1755,Z2651,Z3633⟩,⟨(R u91 Z980 91),(R u101 Z2000 101),Z2862,Z3910⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1218,(R Z2355 u14 14),(R Z3209 u94 94)⟩,⟨(R u65 Z450 65),(R u21 Z1462 21),(R u57 Z2490 57),Z3443⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R (R Z1813 u97 97) u100 100),Z2764,Z3689⟩,⟨Z1033,Z2052,Z2907,Z3939⟩⟩,⟨⟨Z173,(R u57 Z1242 57),Z2382,(R Z3261 u95 95)⟩,⟨(R u78 Z492 78),Z1557,(R (R Z2567 u58 58) u178 178),Z3503⟩,⟨Z899,(R u37 Z1913 37),Z2794,Z3755⟩,⟨(R u21 Z1081 21),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u121 Z2937 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z4110 u36 36) u100 100),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1156 85),Z2253,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u79 Z331 79),(R Z1336 u94 94),Z2420,Z3319⟩,⟨Z576,(R (R (R Z1655 u80 80) u94 94) u95 95),Z2627,Z3601⟩,⟨Z942,(R u37 Z1972 37),Z2838,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4133,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1196,Z2329,Z3167⟩,⟨Z382,(R u91 Z1426 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3388⟩,⟨(R u79 Z660 79),(R (R Z1760 u97 97) u100 100),(R u60 Z2658 60),Z3641⟩,⟨Z989,Z2021,(R (R Z2881 u64 64) u184 184),Z3917⟩⟩,⟨⟨(R u65 Z127 65),Z1222,(R u78 Z2362 78),Z3226⟩,⟨Z463,(R u85 Z1493 85),Z2541,Z3471⟩,⟨Z795,(R u37 Z1879 37),Z2768,Z3694⟩,⟨Z1041,(R Z2060 u100 100),Z2911,Z4023⟩⟩,⟨⟨Z181,(R u121 Z1268 121),Z2388,Z3293⟩,⟨(R u78 Z498 78),(R Z1577 u15 15),Z2589,Z3519⟩,⟨(R Z904 u17 17),(R u101 Z1934 101),Z2798,Z3769⟩,⟨(R Z1102 u150 150),Z2164,(R u121 Z2941 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1168 85),(R (R Z2273 u100 100) u124 124),(R u57 Z3112 57)⟩,⟨(R u79 Z335 79),(R Z1340 u94 94),(R u79 Z2426 79),Z3325⟩,⟨(R (R Z613 u75 75) u80 80),Z1712,Z2642,Z3606⟩,⟨(R (R Z960 u17 17) u27 27),(R u101 Z1986 101),Z2842,Z3895⟩⟩,⟨⟨⟨Z87,Z4140,Z87,Z87⟩,Z1201,Z2340,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z403 u80 80),Z1434,Z2473,Z3418⟩,⟨(R u78 Z715 78),Z1785,Z2674,Z3649⟩,⟨(R (R Z1010 u28 28) u148 148),Z2031,Z2888,(R (R Z3928 u36 36) u100 100)⟩⟩,⟨⟨Z147,Z1226,(R u78 Z2368 78),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z475,Z1507,Z2548,Z3489⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1895 101),(R Z2774 u53 53),Z3745⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2096 121),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4027⟩⟩,⟨⟨(R Z192 u100 100),(R u121 Z1280 121),(R Z2404 u15 15),Z3300⟩,⟨(R u78 Z503 78),Z1608,Z2593,Z3525⟩,⟨Z921,(R u101 Z1938 101),Z2811,Z3811⟩,⟨(R u85 Z1108 85),Z2168,(R u121 Z2945 121),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1187,(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨(R u79 Z346 79),(R (R u91 (R Z1390 u75 75) 91) u95 95),Z2435,Z3351⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1732,Z2646,Z3611⟩,⟨(R u91 Z970 91),(R u101 Z1996 101),Z2852,(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4147,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1214,(R Z2351 u14 14),Z3205⟩,⟨(R u11 (R u1 Z408 1) 11),(R u21 Z1449 21),(R Z2485 u80 80),Z3427⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z1809,(R (R Z2697 u100 100) u124 124),Z3665⟩,⟨(R (R Z1015 u28 28) u148 148),Z2045,Z2896,Z3932⟩⟩,⟨⟨Z158,Z1231,Z2372,Z3245⟩,⟨(R u78 Z486 78),Z1518,Z2560,Z3496⟩,⟨Z894,(R u37 Z1907 37),Z2790,Z3750⟩,⟨Z1076,(R u121 Z2109 121),(R u121 Z2933 121),Z4035⟩⟩,⟨⟨(R u78 Z284 78),Z1296,Z2411,Z3310⟩,⟨(R u11 Z516 11),(R (R Z1627 u28 28) u160 160),Z2607,Z3550⟩,⟨Z925,Z1957,Z2815,Z3817⟩,⟨Z1129,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z2980 121),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z4105 u36 36) u100 100),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1142 21),(R Z2221 u75 75),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u78 Z293 78),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2416,(R Z3316 u124 124)⟩,⟨(R u11 Z566 11),Z1650,(R (R Z2618 u59 59) u179 179),Z3560⟩,⟨(R Z930 u81 81),(R u37 Z1969 37),(R Z2830 u53 53),Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4129,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1193,(R u101 Z2320 101),(R Z3155 u117 117)⟩,⟨(R Z375 u136 136),(R u91 Z1422 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3376⟩,⟨(R u78 Z650 78),Z1756,(R u60 Z2652 60),Z3635⟩,⟨Z981,Z2011,Z2863,Z3911⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4164,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1219,Z2358,(R Z3210 u94 94)⟩,⟨(R Z455 u75 75),(R u21 Z1464 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3445⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95),(R (R Z1814 u97 97) u100 100),Z2765,Z3690⟩,⟨Z1038,Z2053,Z2908,Z4017⟩⟩,⟨⟨Z175,(R u57 Z1245 57),Z2383,(R Z3262 u95 95)⟩,⟨Z495,Z1562,Z2579,Z3505⟩,⟨Z900,(R u37 Z1914 37),Z2795,Z3756⟩,⟨(R u21 Z1083 21),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u121 Z2938 121),Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4112 u36 36) u100 100),Z35,Z35⟩,(R u85 Z1158 85),Z2256,Z3105⟩,⟨Z332,(R Z1337 u94 94),(R u79 Z2421 79),Z3321⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1656 u80 80) u94 94) u95 95),Z2630,Z3602⟩,⟨Z943,(R u37 Z1973 37),Z2839,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1197,Z2330,Z3168⟩,⟨(R Z400 u80 80),(R u91 Z1428 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3412⟩,⟨(R u78 Z702 78),(R (R Z1761 u97 97) u100 100),Z2660,Z3642⟩,⟨Z990,Z2025,(R Z2882 u184 184),Z3922⟩⟩,⟨⟨(R u65 Z130 65),Z1223,(R u78 Z2365 78),Z3227⟩,⟨Z469,(R (R Z1496 u94 94) u95 95),Z2542,Z3473⟩,⟨Z796,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2769,Z3696⟩,⟨(R u21 Z1044 21),(R Z2062 u100 100),(R u57 Z2923 57),Z4024⟩⟩,⟨⟨Z184,(R u121 Z1271 121),Z2390,Z3294⟩,⟨Z499,(R (R Z1578 u15 15) u27 27),Z2590,Z3521⟩,⟨(R Z906 u17 17),(R u101 Z1935 101),(R Z2802 u117 117),Z3773⟩,⟨(R u85 Z1103 85),Z2165,(R u121 Z2942 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4116,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1171 85),(R (R Z2274 u100 100) u124 124),(R u57 Z3117 57)⟩,⟨Z336,(R u91 Z1376 91),(R u79 Z2427 79),Z3326⟩,⟨(R (R Z614 u75 75) u80 80),Z1729,Z2643,Z3608⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1987 101),Z2849,Z3900⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,Z1202,Z2341,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z404 u80 80),Z1437,Z2478,Z3420⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R (R Z1787 u33 33) u36 36),Z2677,Z3651⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2032 u36 36),Z2889,Z3929⟩⟩,⟨⟨Z149,Z1227,Z2369,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z479,Z1511,Z2551,Z3491⟩,⟨(R (R Z800 u14 14) u15 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2776 u53 53),Z3746⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),(R u121 Z2930 121),Z4030⟩⟩,⟨⟨(R Z193 u100 100),Z1288,(R Z2406 u15 15),Z3304⟩,⟨(R u78 Z504 78),Z1609,Z2594,Z3545⟩,⟨Z922,(R u101 Z1939 101),Z2812,Z3813⟩,⟨(R u85 Z1109 85),Z2169,(R u121 Z2977 121),Z4070⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4123,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1188,(R u37 Z2284 37),(R u121 Z3137 121)⟩,⟨(R Z349 u69 69),(R u91 (R Z1391 u75 75) 91),Z2437,Z3352⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1733 u33 33) u36 36),Z2647,Z3612⟩,⟨(R u91 Z971 91),(R u101 Z1997 101),(R Z2855 u117 117),Z3907⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4150,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,Z1215,(R Z2352 u14 14),(R Z3206 u94 94)⟩,⟨(R u1 Z414 1),(R u21 Z1452 21),(R Z2486 u80 80),Z3428⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z1810,(R (R Z2698 u100 100) u124 124),Z3666⟩,⟨Z1021,Z2046,Z2900,Z3933⟩⟩,⟨⟨(R Z163 u36 36),Z1233,(R u78 Z2373 78),Z3258⟩,⟨Z488,(R Z1521 u14 14),(R (R Z2562 u58 58) u178 178),Z3498⟩,⟨Z896,(R u37 Z1908 37),Z2791,Z3752⟩,⟨(R u21 Z1077 21),(R Z2112 u97 97),(R u121 Z2934 121),(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R u78 Z287 78),Z1305,(R u79 Z2412 79),(R Z3311 u124 124)⟩,⟨(R u11 Z521 11),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2610,Z3551⟩,⟨Z926,Z1958,Z2823,Z3818⟩,⟨(R u21 Z1130 21),Z2217,(R u121 Z2981 121),Z4077⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
