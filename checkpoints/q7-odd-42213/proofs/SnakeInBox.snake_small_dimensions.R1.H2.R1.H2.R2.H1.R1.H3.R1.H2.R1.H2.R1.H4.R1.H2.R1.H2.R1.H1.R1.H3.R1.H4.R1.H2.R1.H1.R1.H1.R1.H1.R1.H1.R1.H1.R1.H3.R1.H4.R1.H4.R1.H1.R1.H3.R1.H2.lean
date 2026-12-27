import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s2690512 : Store4 := (node (node (node (node (node (lf 57349) (lf 26941055115281) (lf 1876069) (lf 12080021539)) (node (lf 11745222791) (lf 4094124083) (lf 7449927759) (lf 15301697636)) (node (lf 120958896783500) (lf 1153027620096901296) (lf 3252619) (lf 120958896783500)) (node (lf 26391030824968) (lf 1712209) (lf 3293509) (lf 26391030824968))) (node (node (lf 4630618117) (lf 864788446912544936) (lf 61029808365607) (lf 16912449571)) (node (lf 3422740499) (lf 68723570810925) (lf 679987) (lf 3422740499)) (node (lf 811043) (lf 15503777927) (lf 3326229) (lf 811043)) (node (lf 876603) (lf 5839151123) (lf 3293521) (lf 876603))) (node (node (lf 4764917767) (lf 29140480991253) (lf 128108608659625) (lf 125356405981236)) (node (lf 46732801122309) (lf 12685058221) (lf 1007675) (lf 46732801122309)) (node (lf 88255274414894044026257412) (lf 1925327) (lf 3227941) (lf 88255274414894044026257412)) (node (lf 7315234853) (lf 8255152219) (lf 3309933) (lf 7315234853))) (node (node (lf 9731907719) (lf 12416508055) (lf 7315693613) (lf 15436636262)) (node (lf 18143619751945) (lf 35738356260913) (lf 1139548160517701820) (lf 18143619751945)) (node (lf 10846892702916925472774) (lf 1695823) (lf 3195187) (lf 10846892702916925472774)) (node (lf 7449600047) (lf 16980353229) (lf 15771762704) (lf 7449600047)))) (node (node (node (lf 1335429) (lf 35737416572945) (lf 59930162274341) (lf 1597475)) (node (lf 1771031555610981269512) (lf 16845873339) (lf 7449976913) (lf 15772467302)) (node (lf 104463940632718) (lf 1613893) (lf 3326211) (lf 104463940632718)) (node (lf 101716705222793) (lf 1712335) (lf 3227975) (lf 101716705222793))) (node (node (lf 10000343173) (lf 3959857203) (lf 60480052543526) (lf 13087604776)) (node (lf 10403094675) (lf 106115557187765) (lf 2023603) (lf 10403094675)) (node (lf 1859747) (lf 1908933) (lf 3293463) (lf 1859747)) (node (lf 1925293) (lf 50583239802948) (lf 3277149) (lf 1925293))) (node (node (lf 11208351879) (lf 29140413874196) (lf 1925227) (lf 138550545711156)) (node (lf 12147925125) (lf 1564735) (lf 2072701) (lf 12147925125)) (node (lf 125906229469349) (lf 1679437) (lf 3211559) (lf 125906229469349)) (node (lf 12684992677) (lf 14967070875) (lf 3187075) (lf 12684992677))) (node (node (lf 11342520453) (lf 855785096216887446) (lf 68726792429645) (lf 704596)) (node (lf 17593863946248) (lf 35738289143856) (lf 8255168575) (lf 17593863946248)) (node (lf 15503532199) (lf 6375989319) (lf 3326259) (lf 15503532199)) (node (lf 16040468655) (lf 6376087639) (lf 12080021528) (lf 16040468655)))) (node (node (node (lf 1335443) (lf 91880723694654925561987088) (lf 59380406452260) (lf 1335382)) (node (lf 936828446616682632) (lf 9224227824150620029082) (lf 60480387940400) (lf 936828446616682632)) (node (lf 122058542596238) (lf 1459221259950268420) (lf 3293449) (lf 122058542596238)) (node (lf 8560081976655523119240) (lf 14027432081) (lf 3195211) (lf 8560081976655523119240))) (node (node (lf 11074183301) (lf 1482931) (lf 131407277777095) (lf 126455112319016)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 1859763) (lf 7748434236364146507923)) (node (lf 29139809902597) (lf 745549) (lf 3293467) (lf 29139809902597)) (node (lf 1532067) (lf 52232641470535) (lf 3244383) (lf 1532067))) (node (node (lf 13745036271623) (lf 103915996881045) (lf 1007723) (lf 125357211287616)) (node (lf 47830433718279) (lf 12953575611) (lf 68727664902236) (lf 47830433718279)) (node (lf 125906229436549) (lf 6241755205) (lf 3326247) (lf 125906229436549)) (node (lf 15906218125) (lf 68725718605909) (lf 10939924496) (lf 15906218125))) (node (node (lf 13758505101) (lf 1107989974287171734) (lf 139104127590573) (lf 1925204)) (node (lf 1269907) (lf 106115557171377) (lf 8188051518) (lf 1269907)) (node (lf 15503515783) (lf 7449731087) (lf 3162431) (lf 15503515783)) (node (lf 16040583343) (lf 1827023) (lf 704536) (lf 16040583343)))) (node (node (node (lf 1409359877) (lf 106114751766697) (lf 1062975421309026468) (lf 15436374118)) (node (lf 1543675923) (lf 68723570860085) (lf 1007699) (lf 1543675923)) (node (lf 1335331) (lf 56630687948871) (lf 3178773) (lf 1335331)) (node (lf 385069) (lf 5839167571) (lf 3342667) (lf 385069))) (node (node (lf 1543577607) (lf 1466515) (lf 9076843046387410583718) (lf 105565196386356)) (node (lf 46732801122323) (lf 139101174472885) (lf 1024123) (lf 46732801122323)) (node (lf 55528894341157) (lf 1486246157188972620) (lf 3293473) (lf 55528894341157)) (node (lf 3288703013) (lf 47834259308566) (lf 3162467) (lf 3288703013))) (node (node (lf 22541666230281) (lf 846776247694688404) (lf 2056427) (lf 138551351017536)) (node (lf 1237127) (lf 12953575599) (lf 68726725247036) (lf 1237127)) (node (lf 1368103) (lf 15906480325) (lf 3309867) (lf 1368103)) (node (lf 7449485359) (lf 1567320846287716428) (lf 13087408144) (lf 7449485359))) (node (node (lf 9731956871) (lf 12953526441) (lf 1957999) (lf 876630)) (node (lf 14832328845) (lf 9445602264933595545776) (lf 3162371) (lf 14832328845)) (node (lf 26940786647049) (lf 16040714439) (lf 3350935) (lf 26940786647049)) (node (lf 26941189333009) (lf 1859683) (lf 1925144) (lf 26941189333009))))) (node (node (node (node (lf 155653) (lf 3288703017) (lf 59930162520133) (lf 12080930868)) (node (lf 927837190414786694) (lf 4228341811) (lf 7449927727) (lf 15772450916)) (node (lf 120958896734348) (lf 1630403) (lf 3260675) (lf 120958896734348)) (node (lf 97318121824421) (lf 5436465169) (lf 3342661) (lf 97318121824421))) (node (node (lf 2483200005) (lf 797232803100295312) (lf 56631493189671) (lf 16912769148)) (node (lf 5570224147) (lf 11658630518499585720364) (lf 67076786634802) (lf 5570224147)) (node (lf 1351843) (lf 1035941177349128326) (lf 3211543) (lf 1351843)) (node (lf 10994736881380318609442) (lf 14698569875) (lf 3342673) (lf 10994736881380318609442))) (node (node (lf 4765048839) (lf 33538661720085) (lf 15638257833) (lf 126455917625396)) (node (lf 10182836929063844724740) (lf 139100905971885) (lf 16980599003) (lf 10182836929063844724740)) (node (lf 99517413531813) (lf 1794243) (lf 3260709) (lf 99517413531813)) (node (lf 7315365933) (lf 6376087635) (lf 3342701) (lf 7315365933))) (node (node (lf 11342520455) (lf 12819161239) (lf 8389501005) (lf 1597547)) (node (lf 144128933447761928) (lf 35738356260897) (lf 1153060608667254972) (lf 144128933447761928)) (node (lf 10847144907794593103878) (lf 5436465223) (lf 3227955) (lf 10847144907794593103878)) (node (lf 11879702695) (lf 1810637) (lf 286744) (lf 11879702695)))) (node (node (node (lf 1597573) (lf 4362477609) (lf 59380406698052) (lf 688163)) (node (lf 2951623176328392572936) (lf 16845889723) (lf 7449976881) (lf 138553901154406)) (node (lf 122056126677134) (lf 55531042086981) (lf 3350935) (lf 122056126677134)) (node (lf 128105521225897) (lf 14027448465) (lf 3293511) (lf 128105521225897))) (node (node (lf 11074084997) (lf 3557187603) (lf 56631426072614) (lf 11274977320)) (node (lf 14161191059) (lf 12953559227) (lf 2056419) (lf 14161191059)) (node (lf 1351717) (lf 1908873) (lf 3326231) (lf 1351717)) (node (lf 1433763) (lf 50583239802900) (lf 3293533) (lf 1433763))) (node (node (lf 11208417415) (lf 32988905898004) (lf 893035) (lf 13087801408)) (node (lf 98966046916740) (lf 4362592315) (lf 68727732019293) (lf 98966046916740)) (node (lf 125905424130181) (lf 5436448837) (lf 3227943) (lf 125905424130181)) (node (lf 11611185293) (lf 14698569883) (lf 3219847) (lf 11611185293))) (node (node (lf 11342585993) (lf 1107989974287270054) (lf 68726792429613) (lf 15301640276)) (node (lf 17593863929864) (lf 35738289143840) (lf 7449862207) (lf 17593863929864)) (node (lf 127004935774343) (lf 7449731143) (lf 3178813) (lf 127004935774343)) (node (lf 12819226791) (lf 6376054863) (lf 12885426200) (lf 12819226791)))) (node (node (node (lf 1597587) (lf 106114751783081) (lf 1062977070778040516) (lf 15301640227)) (node (lf 936845489248256136) (lf 1548349) (lf 7382630448) (lf 936845489248256136)) (node (lf 35736342700049) (lf 15369609413) (lf 3326217) (lf 35736342700049)) (node (lf 8560118005452542083208) (lf 14027432081) (lf 3244363) (lf 8560118005452542083208))) (node (node (lf 13221666949) (lf 12550840499) (lf 131407277777063) (lf 11275165736)) (node (lf 1220629) (lf 16980091067) (lf 1126035161941164210) (lf 1220629)) (node (lf 55528894308389) (lf 876621) (lf 3178785) (lf 55528894308389)) (node (lf 1925307) (lf 52232641372183) (lf 3293535) (lf 1925307))) (node (node (lf 22541666164743) (lf 846777897163571364) (lf 1941739) (lf 126456722931776)) (node (lf 1252013892092182534) (lf 12953575611) (lf 68727664902204) (lf 1252013892092182534)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 3162411) (lf 6641602578041397330052)) (node (lf 1433647) (lf 68725718556749) (lf 92368640737296) (lf 1433647))) (node (node (lf 13758734477) (lf 1107989973884518550) (lf 139104127393965) (lf 16912449620)) (node (lf 1532059) (lf 141300197728433) (lf 7382745150) (lf 1532059)) (node (lf 8486285992611741450374) (lf 4058707078566841466894) (lf 3211583) (lf 8486285992611741450374)) (node (lf 16040452239) (lf 17248805085) (lf 15301640216) (lf 16040452239)))) (node (node (node (lf 2483101701) (lf 97318390276241) (lf 1062977070777794724) (lf 1925155)) (node (lf 1812111379) (lf 35738221977645) (lf 1007667) (lf 1812111379)) (node (lf 303139) (lf 56630687883271) (lf 3227925) (lf 303139)) (node (lf 483373) (lf 6107603027) (lf 3178833) (lf 483373))) (node (node (lf 2617319431) (lf 1482805) (lf 9076870068535266164902) (lf 13087703092)) (node (lf 29138736029701) (lf 12953559213) (lf 8389615707) (lf 29138736029701)) (node (lf 55528894275589) (lf 1679555) (lf 3326241) (lf 55528894275589)) (node (lf 4094042157) (lf 51682885550102) (lf 3228003) (lf 4094042157))) (node (node (lf 9739988966106397196292) (lf 846777897163456660) (lf 1941613) (lf 1597524)) (node (lf 18143619768341) (lf 1564859) (lf 1153060609606910172) (lf 18143619768341)) (node (lf 25841275035655) (lf 14832738445) (lf 3326251) (lf 25841275035655)) (node (lf 4228243495) (lf 1567320846287667276) (lf 9664364560) (lf 4228243495))) (node (node (lf 96216999387271) (lf 106115288703145) (lf 909415) (lf 1925206)) (node (lf 103364428988556) (lf 1153027620231151800) (lf 3187075) (lf 103364428988556)) (node (lf 26391030841380) (lf 13893165199) (lf 3178821) (lf 26391030841380)) (node (lf 3288719401) (lf 6913040483) (lf 16912449560) (lf 3288719401))))) (node (node (node (node (lf 155655) (lf 35737416605713) (lf 59930162520101) (lf 12885426211)) (node (lf 1187857) (lf 3959840795) (lf 131407344877742) (lf 138553766936676)) (node (lf 10403111055) (lf 1728707) (lf 3293443) (lf 10403111055)) (node (lf 128104984289447) (lf 5436448785) (lf 3162439) (lf 128104984289447))) (node (node (lf 4630683653) (lf 864788446912544912) (lf 61029808136231) (lf 98967321215016)) (node (lf 3025491222364862709779) (lf 11658900736126696767532) (lf 2056439) (lf 3025491222364862709779)) (node (lf 1368227) (lf 1630405) (lf 3227927) (lf 1368227)) (node (lf 1433773) (lf 119860928987282) (lf 3178845) (lf 1433773))) (node (node (lf 11208302727) (lf 32988906012708) (lf 15638241449) (lf 12080472116)) (node (lf 10182981059645083369476) (lf 16980091061) (lf 16980598971) (lf 10182981059645083369476)) (node (lf 95119098552453) (lf 1925339) (lf 3309861) (lf 95119098552453)) (node (lf 11879686309) (lf 8255168603) (lf 3285391) (lf 11879686309))) (node (node (lf 92918464454789) (lf 16577454247) (lf 8389500973) (lf 1925315)) (node (lf 17593863946260) (lf 35738356162593) (lf 8255299679) (lf 17593863946260)) (node (lf 11745435815) (lf 6376005711) (lf 3277107) (lf 11745435815)) (node (lf 12819243183) (lf 2072797) (lf 1335320) (lf 12819243183)))) (node (node (node (lf 1335431) (lf 3288670225) (lf 59380406698020) (lf 1335380)) (node (lf 2951695233922430500872) (lf 12550824091) (lf 7382859856) (lf 16912449643)) (node (lf 122058542629014) (lf 55531042021381) (lf 3178761) (lf 122058542629014)) (node (lf 6789194545579406164104) (lf 14027448465) (lf 3342663) (lf 6789194545579406164104))) (node (node (lf 10000375941) (lf 3959840787) (lf 60480052314150) (lf 11274993704)) (node (lf 14161207443) (lf 139101174472891) (lf 2056403) (lf 14161207443)) (node (lf 29140078370853) (lf 1044949476048404616) (lf 3195163) (lf 29140078370853)) (node (lf 1532079) (lf 46734747664404) (lf 3342685) (lf 1532079))) (node (node (lf 7305658333200028598407) (lf 103916265447589) (lf 909419) (lf 12885590080)) (node (lf 1237015) (lf 4362592303) (lf 68727731888189) (lf 1237015)) (node (lf 99517413499013) (lf 6241787981) (lf 3260711) (lf 99517413499013)) (node (lf 15906218149) (lf 9224371956933029675162) (lf 9663873040) (lf 15906218149))) (node (node (lf 9731940485) (lf 1107989974287270038) (lf 110016824868412175078228012) (lf 15435874388)) (node (lf 155035032051730) (lf 35738289045536) (lf 8188182622) (lf 155035032051730)) (node (lf 11745419399) (lf 5302181903) (lf 3309885) (lf 11745419399)) (node (lf 11745419407) (lf 1576312102422495310) (lf 1597464) (lf 11745419407)))) (node (node (node (lf 873787397950718084) (lf 97318524493969) (lf 1062977070778040484) (lf 15302156388)) (node (lf 936845489248239752) (lf 35738222026805) (lf 7248412720) (lf 936845489248239752)) (node (lf 158331889188880) (lf 15369543813) (lf 3211535) (lf 158331889188880)) (node (lf 8560118009301034123400) (lf 1712273) (lf 3260747) (lf 8560118009301034123400))) (node (node (lf 13221798021) (lf 12148170899) (lf 9076870068535266394310) (lf 15771959336)) (node (lf 29138736029715) (lf 106115557138605) (lf 2023655) (lf 29138736029715)) (node (lf 55528088969221) (lf 745551) (lf 3244321) (lf 55528088969221)) (node (lf 1053944579064430754) (lf 51682885648454) (lf 3318163) (lf 1053944579064430754))) (node (node (lf 13745036271621) (lf 846777897163571348) (lf 1958123) (lf 12885778496)) (node (lf 1252047976952643590) (lf 12953575599) (lf 68727664771132) (lf 1252047976952643590)) (node (lf 8412490009117514285188) (lf 5167947789) (lf 3195179) (lf 8412490009117514285188)) (node (lf 3288719399) (lf 1567303803656110156) (lf 98965710602256) (lf 3288719399))) (node (node (lf 918828891648401540) (lf 12953526453) (lf 1067481769849749676) (lf 15301640278)) (node (lf 1794203) (lf 141300197695665) (lf 17249050817) (lf 1794203)) (node (lf 1384489) (lf 16040730831) (lf 3244351) (lf 1384489)) (node (lf 1450033) (lf 1827025) (lf 15435874328) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 106114751766673) (lf 1892455) (lf 1335403)) (node (lf 3422724115) (lf 68723839311925) (lf 811091) (lf 3422724115)) (node (lf 319523) (lf 1468220762757849094) (lf 3277077) (lf 319523)) (node (lf 876589) (lf 5704933395) (lf 3211601) (lf 876589))) (node (node (lf 4764803079) (lf 33538661834789) (lf 9076870067985174806694) (lf 12080283700)) (node (lf 46730922074117) (lf 139101174472877) (lf 8389615675) (lf 46730922074117)) (node (lf 88253503491431971867082756) (lf 1925325) (lf 3178789) (lf 88253503491431971867082756)) (node (lf 7315267629) (lf 6376104027) (lf 3309923) (lf 7315267629))) (node (node (lf 9740061023700435124228) (lf 12819308711) (lf 8389501029) (lf 1597526)) (node (lf 13745439023113) (lf 1564847) (lf 1153060609606910140) (lf 13745439023113)) (node (lf 56628003282983) (lf 15906480269) (lf 3178801) (lf 56628003282983)) (node (lf 7449468967) (lf 16980353243) (lf 9664380944) (lf 7449468967))) (node (node (lf 11745239183) (lf 105565532881064) (lf 909391) (lf 16912449622)) (node (lf 120956615032972) (lf 1153027620231151792) (lf 3195139) (lf 120956615032972)) (node (lf 22542538801160) (lf 16040845519) (lf 3227973) (lf 22542538801160)) (node (lf 4362477615) (lf 13060772241828668530722) (lf 11274616867) (lf 4362477615))))) (node (node (node (node (lf 1161947396767268868) (lf 4362477613) (lf 55531981545509) (lf 12886237248)) (node (lf 26940249612297) (lf 12819341499) (lf 131407344681134) (lf 15435915366)) (node (lf 14966546575) (lf 1859779) (lf 3318163) (lf 14966546575)) (node (lf 101716705222821) (lf 1513254010252525584) (lf 3211591) (lf 101716705222821))) (node (node (lf 4630814725) (lf 1466419) (lf 60480052543558) (lf 105564391079976)) (node (lf 10134659219) (lf 11658900734477227950124) (lf 2023635) (lf 10134659219)) (node (lf 1466531) (lf 1908935) (lf 3277079) (lf 1466531)) (node (lf 1532077) (lf 51132995510293) (lf 3244381) (lf 1532077))) (node (node (lf 13355786375) (lf 32988906012692) (lf 128108541542568) (lf 15772057652)) (node (lf 12147925139) (lf 16980091053) (lf 16846119099) (lf 12147925139)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 3326245) (lf 99517145063557)) (node (lf 15906250925) (lf 4501428942933745877018) (lf 3252619) (lf 15906250925))) (node (node (lf 9731907717) (lf 16577257623) (lf 7315497005) (lf 16913031292)) (node (lf 13745371906056) (lf 35738221944865) (lf 8255299647) (lf 13745371906056)) (node (lf 11342766215) (lf 7449747535) (lf 3309875) (lf 11342766215)) (node (lf 11879702671) (lf 1826911) (lf 11274616856) (lf 11879702671)))) (node (node (node (lf 1597575) (lf 4362477585) (lf 55531914428452) (lf 704547)) (node (lf 792713258540826760) (lf 16845856923) (lf 7382859824) (lf 16913358972)) (node (lf 122058542629006) (lf 1459212463857246212) (lf 3211529) (lf 122058542629006)) (node (lf 8560118009301034123428) (lf 1712333) (lf 3162443) (lf 8560118009301034123428))) (node (node (lf 11074117765) (lf 11289668610479358230546) (lf 135805726957799) (lf 125355600674856)) (node (lf 14161240211) (lf 12685107381) (lf 2056371) (lf 14161240211)) (node (lf 55528357437477) (lf 647245) (lf 3244315) (lf 55528357437477)) (node (lf 1925295) (lf 50583239688212) (lf 3211615) (lf 1925295))) (node (node (lf 1122313) (lf 101716973625493) (lf 876643) (lf 12885606464)) (node (lf 47830433718291) (lf 1432179870104240174) (lf 68726792364093) (lf 47830433718291)) (node (lf 125906229502117) (lf 7315529805) (lf 3309863) (lf 125906229502117)) (node (lf 15906349229) (lf 1810525) (lf 9663963152) (lf 15906349229))) (node (node (lf 11611021453) (lf 1107986675349635222) (lf 139104127590605) (lf 876628)) (node (lf 155037179789339) (lf 35738154827808) (lf 8188182590) (lf 155037179789339)) (node (lf 15503581351) (lf 7449862223) (lf 3326269) (lf 15503581351)) (node (lf 16040452263) (lf 1827035) (lf 688152) (lf 16040452263)))) (node (node (node (lf 1089541) (lf 106114751783057) (lf 1044961022799544484) (lf 15435874339)) (node (lf 1204243) (lf 68723839311931) (lf 1007715) (lf 1204243)) (node (lf 158333969637392) (lf 1630279) (lf 3293455) (lf 158333969637392)) (node (lf 8560118009301034107016) (lf 1728595) (lf 3293515) (lf 8560118009301034107016))) (node (node (lf 1105927) (lf 1532083) (lf 9076870068535266394278) (lf 138549740404776)) (node (lf 46730922074131) (lf 12953559221) (lf 2056315) (lf 46730922074131)) (node (lf 29140078338053) (lf 876635) (lf 3277089) (lf 29140078338053)) (node (lf 1417261) (lf 51682885648406) (lf 3342687) (lf 1417261))) (node (node (lf 22541666164741) (lf 828761849185206420) (lf 1925347) (lf 15772155968)) (node (lf 1237139) (lf 1581247) (lf 563017030879117372) (lf 1237139)) (node (lf 8412526040113556504708) (lf 7315628109) (lf 3244331) (lf 8412526040113556504708)) (node (lf 4228259887) (lf 1567320846287716436) (lf 105562780467216) (lf 4228259887))) (node (node (lf 1216014783430647814) (lf 12416622761) (lf 1135037413930401964) (lf 15435874390)) (node (lf 10403094669) (lf 869299194305118384) (lf 17249042624) (lf 10403094669)) (node (lf 22542605918217) (lf 14966972615) (lf 3309887) (lf 22542605918217)) (node (lf 35737416622121) (lf 140752388325584) (lf 876568) (lf 35737416622121)))) (node (node (node (lf 2483134469) (lf 106114751733905) (lf 61029808365639) (lf 1925283)) (node (lf 1812127763) (lf 68723839311917) (lf 811059) (lf 1812127763)) (node (lf 417827) (lf 1468229558850871302) (lf 3293461) (lf 417827)) (node (lf 876591) (lf 6107619411) (lf 3244369) (lf 876591))) (node (node (lf 2617434119) (lf 33538661834773) (lf 15638257893) (lf 12080300084)) (node (lf 46732801155093) (lf 16980123837) (lf 1007707) (lf 46732801155093)) (node (lf 88255274378863047984037892) (lf 1695939) (lf 3195173) (lf 88255274378863047984037892)) (node (lf 4094009381) (lf 6241869907) (lf 3342691) (lf 4094009381))) (node (node (lf 92918464454791) (lf 12819308695) (lf 7315693645) (lf 15302418532)) (node (lf 18143619768329) (lf 1581121) (lf 1153060609606779068) (lf 18143619768329)) (node (lf 56627600613383) (lf 8707854109071898083468) (lf 3162419) (lf 56627600613383)) (node (lf 4228243471) (lf 1810651) (lf 125353990062096) (lf 4228243471))) (node (node (lf 13892722831) (lf 4228358203) (lf 909359) (lf 126459138850916)) (node (lf 120958896783508) (lf 1153027620231119024) (lf 3227907) (lf 120958896783508)) (node (lf 26391030841352) (lf 8781650092566125265038) (lf 3260741) (lf 26391030841352)) (node (lf 35737416605737) (lf 15504023779) (lf 11275624488) (lf 35737416605737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a613484a904e1 0x3240a682c104b5 0x9c6118826c829b 0x1a46064814704b5) (w 0xeda349c4b909e1 0x12641d446958732 0x1264278469789a2 0x1a6e221832c8d33)) (q (w 0x10da34ec0bf048d 0x13ba34fc4a90962 0x12841db46a188f6 0x1a961cc83aa8d47) (w 0x1a9e07880c701f5 0x6d22a6c5c50a99 0x109a16cc2d305b2 0x172c2c846a987f6))) (q (q (w 0x179c13c85ea8d57 0x1abe25c84ec8d5b 0xed4358c49909d9 0x1ad61cc83ac8d67) (w 0x6d235bc4b909dd 0x48c0a181490d06 0x14b62e5852c8d73 0x95235dc52301a5)) (q (w 0x8640da46bd8952 0x1b061ae84e08d7f 0x165a283c5070a51 0x68c19c85590b6a) (w 0x1b0e0b3826e8a53 0x1aca362c23504a9 0x137a1b6c36d06e2 0x142c2ad43718572)))) (q (q (q (w 0x59c134455b8346 0x13140da46b385ae 0x1b262e385248d8f 0x16c2365c47b09e5) (w 0x14aa292c5250b8e 0x7140da452b8a16 0x10ee25a843a8d9b 0x9a2367c2c504a9)) (q (w 0x8c436746d182ca 0x48c09281928d9f 0x1b5622d84e28da7 0xeb236bc49b09e1) (w 0x15640d146d98942 0x110c0b581948ab3 0x1b6e25c84d482d7 0x91236ec4b909a5))) (q (q (w 0x128412346df8266 0x1b8e2e384fe8dc3 0x5ea372c0070aae 0x1b8c2c946e78266) (w 0x164a371c339000e 0x8c412b46e98b8e 0x1bb603880908dd7 0xace15982c70369)) (q (w 0x103a019c03306bd 0x142c28446ef8266 0x142e11a80b08a13 0x1bc61d4849d0815) (w 0x1b12379c2370965 0x31c36746c5818e 0x1bde11b81b48deb 0x3b237cc0c90d9d))))) (q (q (q (q (w 0x134204dc3ab0136 0x4cc20846fb8972 0x1bfe23284d28dfb 0x13fe28084ff000d) (w 0xbe2280c4a10755 0x922380c1eb03c6 0x78c17e45018a02 0x3cc086470383d6)) (q (w 0x1c1e14e84d48e0b 0x1342384c0cd01c9 0x1bdc136470b86a6 0x94a37bc12502de) (w 0x1b940d1470d8462 0x1c3e0a7870c8dcb 0x91a280c0bf0a01 0x155c0d147118936))) (q (q (w 0x164e2c983388aaf 0x6d2389c2a90369 0x195c157c2c1055e 0x7260e482548e2b) (w 0x96238bc0bf0491 0x11c420a4719844e 0x13ec27c80068e37 0x13ee06683ba89f3)) (q (w 0x12e438ec45d09a1 0x46c08f87168e3f 0x1c8e18483a88e43 0x172c392c573059d) (w 0x952393c3390b22 0x3aa394c0b3056e 0x126c26a472b8176 0xa34259472d848e)))) (q (q (q (w 0xa84269428d851e 0x1aac2d7428f88ca 0xad438946ab8672 0x1cbe05683a48e27) (w 0xaae15582bb0369 0x92415dc49f0819 0x199439784b28e63 0x1cbe22c834508ae)) (q (w 0x1cce1dc849d084d 0x137425781c504a5 0x1f40494735838e 0x1ce623d84ec8e6f) (w 0x102c39dc49709a1 0xae434787128e7b 0x1d0623d842c8e7f 0x94a3a1c3fb0851))) (q (q (w 0x1d160d3823302aa 0x121a3a3c12b04b5 0x120c294474986f2 0xffc21b474b8902) (w 0x1d3e23d87428e9b 0x109a3a8c47b0851 0x11ec247475388f6 0x1d5e24b84268eab)) (q (w 0xb623acc45d09a5 0x1d6e17d8301043a 0x137a3aec16f04d5 0x1d8627a875f87ca) (w 0x96a3b1c0f30521 0x3fa3b2c0290056 0x11ec336476781e6 0x1b360f286cc8ed3)))))) (q (q (q (q (q (w 0x1b32023c0470871 0xc0412a825b0466 0x1d1e3a384108d9b 0x10543b5c4b104a5) (w 0x142628480068edb 0x4423b7c04504dd 0x54412b477180fa 0x9c40f5826e8ee7)) (q (w 0x12d43ae41eb8462 0x1dde25a82708eeb 0x9a20e4c1c904ad 0x13cc3bcc1590592) (w 0x9a40f681108ef7 0xfec21541ed85ba 0x1dfe03f837e8efb 0x1e0615e82ad0369))) (q (q (w 0x15f23c1c2d704d1 0x1ba618883390dd2 0x13723c2c45d08c6 0x95436684af08a6) (w 0x552366c2b905f6 0x1e1e091802f0396 0x1212191c3030645 0xc141d2448588aa)) (q (w 0x5ce0928172860b 0x11d21d2c455090d 0x114c23b447588a6 0x556091815488ef) (w 0x55a0a9c12302a5 0x11543a441578246 0x11b6225846c890f 0x58a0b0c11d02c1)))) (q (q (q (w 0x47c1174163823a 0x4f608d813c845f 0x4fa1fec44f07f9 0x46c0a0413f8236) (w 0x1ace06c86b28283 0x1c520b5c06302d5 0xb0c39a47158c0e 0x1bde25a86f68e6b)) (q (w 0xdb20d8c1b10e89 0x112c3c2436d87d6 0x1d26226874a8e8b 0x1a282c505000d) (w 0x140c00344fd89fa 0x140e2a981a2800f 0x8ba0d1c5550345 0x159411745538ac6))) (q (q (w 0x15862b0822e8aab 0x8ba2b1c567045d 0x15a4117455f8abe 0x15962c78338845f) (w 0xce22b3c5910671 0x165c19c45698b2a 0xce62cc83388b1f 0xff22c8c5bb07f9)) (q (w 0x16f41fe45958b7e 0xff62dc83fc8b2f 0x16122b8c5c90ae1 0x172428145858b92) (w 0x157e2e4855e8a07 0xff22b2c5c90ac9 0x172c29f43fd8b92 0x13f62e584fc8a7f))))) (q (q (q (q (w 0x15820d1c5cb0345 0x172c2b345618b96 0x146e2e3851a8acf 0x152a2a0c5c70a81) (w 0x171c2be454b8b8e 0x16262e385888afb 0x16422a9c5c70aa5 0x17142a145918b8e)) (q (w 0x15fe2e2857e8a87 0x15a2003c5c5000d 0x16d428845698b8a 0x145e2da85168a23) (w 0x14c228fc5b50a3d 0x16d429c45318b6a 0x16062da85808a73 0x16822c5c5b50b15))) (q (q (w 0x16d42d545998b6a 0x16ae2da85b28b43 0x163a282c5b50a09 0x15e42a3458f8b6a) (w 0x15462bc85508a8f 0x1482289c5790a25 0x15e42b745218af2 0x14ee2bc853a8adf)) (q (w 0x52117c579045d 0xcfc00a45798cca 0x16ce3048014867f 0x522dac6630029) (w 0xc1c00a43038606 0xcee19d8014860f 0x521a1c3430029 0x197c00a45b98c52)))) (q (q (q (w 0x16f632d80148b77 0x522dfc64b0029 0x197400a45c58cce 0x172633080148b8f) (w 0x522e5c5ed0029 0x176400a45ed8c76 0x4e0098346802b 0xd1a005c00b068d)) (q (w 0x187c2bc400f801e 0x15e608c85b2868f 0xc1a2d9c61d0b69 0x9e435943078252) (w 0x165609085948b6b 0xff22cbc1210b2d 0x4842c843fd8242 0x16e62ff85b88b23))) (q (q (w 0x16f22ddc6150b75 0x181c2df45bd8c1a 0x171631185c48b7f 0x17222e3c6110b8d) (w 0x17942e545c98c32 0x176630185ec8b97 0x9a200ac5d10029 0x4cc39845d18dee)) (q (w 0x8ac11486e48bdb 0x92c12381310c13 0x18a625a84388c3f 0x1dec3a1463b82d2) (w 0x11ec321464b88f6 0x197610782ec8cb7 0x10da32fc14704ad 0x1640c0466182d2))))))) (q (q (q (q (q (q (w 0xb5417f4663841a 0x1d6c3c0821705ff 0x1d6424d86de8ccb 0x10f423c84ee8ccf) (w 0x94a359c4ab096e 0x6c411986df8062 0xbec39a81e5036a 0xbba0d8c6cd0602)) (q (w 0x1e1c08146f78416 0x10323a5c25b0e63 0xe6c371473b8e76 0x1b64123475b873a) (w 0x137c0e386c68ef7 0x57c37246c789c6 0xae40d8478582ba 0xc40e681548363))) (q (q (w 0x137c257825304aa 0x5640bd41cd89c6 0x85c0da47878256 0x117c19c421d843a) (w 0x1e2e06385bc8f13 0xa9e281856b054d 0x123a04dc09b078d 0x5ea3c6c44b089a)) (q (w 0x149a3c7c11d0236 0xbda3c8c0d5000e 0x1704236479384ea 0x100c25145c18b1e) (w 0x101c0b1817a8f2b 0x1e6613a870c8f2f 0x14723cdc4790925 0xfec3a9479d800e)))) (q (q (q (w 0x1e7e20484948ea7 0x1e8603680670129 0x19c005838b0129 0x1bc04747a380da) (w 0x9d413647a580f2 0x1e4e16b87928f4f 0x46c090840d0c25 0x1ea623d848c8237)) (q (w 0x112c22884d30d19 0x1eb625c87588f57 0xa8a3d7c6730cd6 0x12f426a47b18ad6) (w 0x75c0ec84ee8f67 0x1ed613a86ce83af 0x166a3dbc23104b1 0x9d412a459b8aca))) (q (q (w 0x4ac38c47b98462 0x1eee227840c8e33 0x1ef614185530aad 0x128a3dfc2810945) (w 0xc2c37847c18aa6 0xa5c3d947c388d2 0x11a41a5873c8f8b 0x3163ce80c488d3)) (q (w 0x1d0a39ec0410855 0x3aa3cec1d903aa 0x10323e3c057017a 0xdbc21347c987f6) (w 0x1cf601f873c8f97 0x1c323e6c34b061d 0x10423e7c2750572 0x13ba3e8c35106ae))))) (q (q (q (q (w 0xb143db47d3859e 0x1f5e25784de8fab 0x1f66228844d09d9 0x1f6e16584c109e1) (w 0x1f7613a82b704b5 0x1cf23efc3570815 0x112c3dd47e187f6 0x1f8e16582ea8f77)) (q (w 0x132c3f2c4050945 0x1e9e11887a68fcf 0x5f23f4c3fb0945 0x3c2dd47eb8046) (w 0x6023f6c00b0026 0x3923f7c13500ae 0x188c39f47f18166 0x1cc43db473f8572))) (q (q (w 0x1fce16484f08e63 0x1bc61a5834f0de1 0x1f72044c0770111 0x1ee23eec12b0166) (w 0x113c20547f5856e 0x130427747f78896 0xd2c1a786968ff3 0x1b9614f86e48d2f)) (q (w 0x15623f1c2970fc5 0x171a3fdc1f703fe 0x19ec009800b001e 0x1ffe1cd83a88ffb) (w 0x5fa400c4c509c1 0x1b7c12a480382b2 0x201625c86a08dbf 0xe923aec2dd0eb9)))) (q (q (q (w 0x1e74176437586ea 0x2026021831c900f 0x16fa405c04f0321 0x24c04a807900da) (w 0x81610282ee901b 0xeba407c1c10279 0x134a408c30d017a 0x149c0694813853a)) (q (w 0x3341344815800e 0x206623d86ae902f 0x1b3240dc45d091d 0x11402346cd89ea) (w 0x13e42bd8310808f 0x35c06c85b8903b 0x208606385b8903f 0xeaa0b9c04b02e5))) (q (q (w 0x11f42764823817e 0xdb61b68372904b 0xdce13480490221 0x1dca387c2c10e1d) (w 0x83c24948278192 0x208606488209053 0xf0e1de83c30755 0x199a415c0bf0759)) (q (w 0x12e4251482d853a 0x20c60f98110905f 0x105a419c2bf09c5 0x13d41b8483587fe) (w 0x1bfe14f86fe86e3 0xf3241bc1410301 0x82c24943cd87be 0x20ee1c083f69073)))))) (q (q (q (q (q (w 0x5a4137483d87ce 0x21062a58162907f 0x1baa421c27704a9 0x1ca2375c2770292) (w 0x16f2394c2750462 0x19c4007800b0026 0xf8c03880fc908b 0x21260f483a4908f)) (q (w 0x8ce0a4823304a5 0x9aa35fc2130d7d 0xe641dc484b896a 0xd5c1de8338909b) (w 0x1bce25a86f2909f 0x58201ac03502a5 0x2146213842b03ba 0x1dfa429c3ff0c75))) (q (q (w 0xacc400438b8716 0x304284477f836a 0x4c2e548018172 0x21562fc800b001e) (w 0x63601880290319 0x1352304c609048d 0x9c40a48578542 0xe9c123824b0456)) (q (w 0x51410d8190902b 0x1104429485980ca 0x9140e084d890a7 0xd8c18f485b8542) (w 0x217e10582ec90bb 0x15e2430c0d90af1 0x46415748638192 0x82c3c748658c36)))) (q (q (q (w 0x184c22e811a90cf 0x184e3a886168237 0x46c090811d087e 0x185e1e786da8237) (w 0x48408e84430c25 0x184e43385fc823b 0x19942e7820d0f1d 0x173e30d811909ea)) (q (w 0x188413a811d0bfa 0x219c302411b8236 0x4742fe411b8236 0x31c431411b8236) (w 0x9dc118826f02ce 0x51c0148192823b 0x46c131802990c2 0x218a131c0a704ee))) (q (q (w 0x29c131826b0096 0x12e13b8231023a 0x46c05382670051 0x94a014c04b04ee) (w 0x47613b823110ca 0x59413481e5031d 0xa413b811b023a 0x59416e82688237)) (q (w 0x59c0548578823b 0x6d416d82690522 0xc41288143023a 0x12c25280290236) (w 0x9dc118861b0232 0x9a406b88608053 0x51c432816505ba 0x9dc118825504ae))))) (q (q (q (q (w 0x5bc3a640298052 0x46625a875c8097 0x46e30280290c25 0x182a08ec6b1076d) (w 0x20bc31041e58732 0x48408f81e50b9e 0xa42fe811b04ea 0x11d426e40298c1e)) (q (w 0x11143b6411b87c2 0xaa4119411f8292 0x1c84300412184f6 0xf3c39140298052) (w 0x94614986d483cb 0x98e1ae81d108e9 0x1cda014c0290bc5 0x12fc2514267842a))) (q (q (w 0x173e16e81108af3 0xa4305407b80f6 0x12e25a804a8053 0x178e1ab834d0929) (w 0x213a2fec2370ec5 0xf4c3e146018896 0x170622585c08c0b 0x1aca305c4f50cc9)) (q (w 0xd34378460f894a 0x11a61a684688c27 0x174a30dc3d30d2d 0x1bba310c82100c2) (w 0x98c081466587f6 0x4ec124426389c6 0x57c029817c8d2f 0x1ace014881c8d63)))) (q (q (q (w 0x1b561d080cf0771 0x13b4282847f0ab1 0x92424d822b0452 0x1bbe01484610812) (w 0x582378c6830fd9 0x33c1db47218076 0x33c18c86e28e47 0x1b8e0148695076a)) (q (w 0xea239bc45f0815 0x1424359833907a2 0x1c2c1d4474d8052 0x94372475187a6) (w 0xa41d583a909aa 0x13e428c80c28dcb 0x6e40a0475d8052 0x2c00980148ec7))) (q (q (w 0x138200ac5e1001e 0x9e4134476d87ca 0x1264412478f85ae 0x1fb605f85ec8f87) (w 0x1cec2f683a70df9 0x210a37ec13308ba 0x44c102481d8462 0x12fc1f484ec840b)) (q (w 0x210e2c6831e904b 0xa41f483eb0a51 0x1a76114869c909f 0x21861c9838d0015) (w 0x187a3a4c0290e91 0xa43c2461f8052 0x13e601484f88f0b 0x13f2003c029000d)))))))) (q (q (q (q (q (q (q (w 0xa43ad44fd8052 0x142601485088eb7 0x141227fc02909fd 0xa42ac45058052) (w 0x156e014855a8ab3 0x140a2abc0290aad 0xa40d145038052 0x1e4601487908347)) (q (w 0x1ef2294c0290a51 0xa43fd47bd8052 0xa9e01482a68ff7 0x2052062c0290189) (w 0xa430448158052 0xa601488008c13 0x1562400c00f0b71 0x110421b48638a0a))) (q (q (w 0x6d2432c3ff02d2 0x12bc262826f02ca 0x13e42864867894a 0x1512434c05d0a1b) (w 0x582435c13f0a0a 0x13ca436c5570a96 0x142419c486f87d6 0x21ce24f842890e3)) (q (w 0x5ac0ca80690b95 0xac0c7416b8886 0x110c21b418f832a 0x40a43ac4b10952) (w 0xf5243bc1d1039e 0x21aa43cc5650b4a 0x21ae12282470046 0x21ee0e781c705f9)))) (q (q (q (w 0x11f427683650919 0x1aee27e86ba90fb 0x34400d81b90c11 0x21fe07280eb0496) (w 0x1d72440c2770e19 0x12d441f48838132 0x22160b4843c907f 0x221e229845909b9)) (q (w 0x1a0a444c4b510c9 0x5ec09581330836 0x10dc21a8159064a 0x222e22b845308aa) (w 0xc7a446c1330301 0x1b7a447c5930b12 0x2fc07348918952 0x105419484189127))) (q (q (w 0x115c229817b0256 0x166c1c343298c6a 0x20941f5834f0b37 0x11ec3aa811d0926) (w 0x9a406688958892 0xca40ac80850cf6 0x6a411182d703ea 0xca617a8683035e)) (q (w 0x1a3c44bc2bf110d 0xbec14986169133 0x20f4276489b8d1e 0x226c23d84b90926) (w 0x20f617d82bf0d1e 0x20941d480250dd1 0x11ec22483990d4a 0xd941fb83cf0ffa))))) (q (q (q (q (w 0x13b4231838107ce 0x11ec25c87550926 0x19c41a28341067a 0xbc4443868f113b) (w 0xca416b81f5107a 0x20f623285288653 0xcf41a083450ff9 0x228613a8646913f)) (q (w 0x228e194845d0f91 0x9aa452c2b704a5 0x5ce11887a702e6 0x2292448c2b71121) (w 0x8c40b9889102aa 0x107416b81af0352 0x22520b9c3290802 0x227c31a81f500b2))) (q (q (w 0x56413480cd0bf2 0xb5c0fa817b0302 0x191c31a83290266 0x221c347417382e6) (w 0xbd431a81331146 0x2284194817305e2 0xbc613c817382e6 0xbd634784f51131)) (q (w 0xf9c1c0889b07ed 0x132423d87390926 0x7d416b82f10972 0x9c125432985ea) (w 0x1a9435a84cf0dd2 0xf0c2b385af07da 0x47c3388647017e 0x117423183830d06)))) (q (q (q (w 0x112439c87550926 0x215425c847b08a6 0xbc417a832905e6 0x7d40b9821f002a) (w 0x561a28341067a 0x213432380cd0f4d 0x5a431a86711116 0xc5c33d84b5086e)) (q (w 0x115416b845703ea 0x10d208fc0150d12 0x1a2422b811f096a 0x5fa08fc455002a) (w 0x1424421417380b2 0x1a3c14987ac85e3 0x191c3e782750e1a 0xbce0bd86e70256))) (q (q (w 0x10f4139831709f5 0xbcc37842f5896a 0x5640c28635087e 0xd141a0833d03ea) (w 0x10f2179c0150d12 0x12d422b82f3064e 0x47c22a80150d12 0x11241e8859a802b)) (q (w 0x115422b8660823f 0x1cfc44342f3896a 0x104a193c68f035e 0x114c0d48415006a) (w 0xe84251403588ae 0x6a422182208653 0x12ca19ec015035e 0x6a41104341872e)))))) (q (q (q (q (q (w 0xc0a1a2c1af002a 0x1aec1dc43978152 0xa743b6868e89f7 0xd1419e82f28b5f) (w 0x115425a8884867b 0x126439c466188ae 0x19ec19e8689076a 0x1372378c3e7062e)) (q (w 0xa4c34784e107e6 0x114c22c82e90d26 0xf9c00a865703ea 0x33434a867087e7) (w 0xe6441544dd84d2 0xfd419686710612 0x137413b86470bf2 0x35c13443f587ce))) (q (q (w 0x18c0348189068e 0x19ec1f982c907ea 0x44c2fc41898de2 0x109c1d9889487e7) (w 0x11ec35084f3092e 0xfd619e868903ea 0x195c0fa83f305d9 0xfce33d83f5002a)) (q (w 0xcf434481f51129 0x5c0e0860889bb 0x3c432383470496 0x444086827700f2) (w 0x33406880db04d2 0x44c2f0875509ba 0xcf434481f50892 0x5432b85f9059a)))) (q (q (q (w 0x195c0fa82ef0592 0x11642d746f1802a 0x1c222d7c29308a6 0x9dc12a82690166) (w 0xa4c17185af0c8e 0xfcc16485f90de2 0x12a400a86570cf6 0x79427041898312)) (q (w 0x1a3c33883990826 0x114c22c8293053a 0x89c13541e588ae 0x10540958187048a) (w 0x114c0f282e90592 0x195c0c481f508ae 0x21b20c3c67b002a 0x1d54068874308c2))) (q (q (w 0xbbc08984dd08f6 0xb2c16685f90b5e 0x195c0ba81f50892 0x79619e8689002a) (w 0x794112808507e9 0x19ec00a81af0352 0x9aa0c3c1870d06 0x1cbc13741e58462)) (q (w 0x191c0c482770462 0x70c2064187830e 0x61c1104189837e 0x61e0d780150352) (w 0x14a21f9c5090b19 0x16a2d7c297053e 0x15042ab450d8a1a 0x12ec1e884d08de3))))) (q (q (q (q (w 0x1cbe25482528e13 0x205a415c0b90d75 0x62c1fa84dd0592 0x6a41128221010a) (w 0x19ec00a8187035e 0x6140c18414802b 0x60e00a845708a6 0xd140c1874f0d05)) (q (w 0xcf4344801502b2 0x60e282854e802b 0x14a20c2c12b0495 0x117c294418784fe) (w 0x1e41a3418b88c2 0x1d6c1d54225812e 0x92405d830e867b 0xf443ff43458e2e))) (q (q (w 0x1376212817c87eb 0x1d3e09781ff0301 0xfec3f083b310a1 0x24c1128508902f) (w 0x54027805700a6 0x33c05b80e6844b 0x4d4186840e90ab 0x57c18d877c910b)) (q (w 0x222e1f58592910f 0x1dea448c3eb0671 0xc243388895817e 0xb1432381530832) (w 0x11640d4876d0526 0x6a62fc845708a6 0x68c44cc2cb0ff1 0xd8c0ae83870b3a)))) (q (q (q (w 0x1a0c3a9874308c2 0x1d54249834f0352 0x18d4105844908f6 0x17841ca80150f42) (w 0x21320d4c5f90226 0x894068817f0086 0x11242c9833909fe 0x117c30984949137)) (q (w 0xd1c04b889b113f 0x24c1f583e900f2 0x54195867b0ce2 0xcae2fc87ef072a) (w 0x4cc20280050f81 0x152c0bf818102c6 0xeb4204817a868f 0xd1c02980e102c6))) (q (q (w 0x12fc338854b0736 0x11fc23e85570a52 0x1254249846108be 0x17e43ed820b0892) (w 0x13b40ee855a868f 0x89425f874f02fe 0xe1c2ce85a30ace 0xe5400a87a10892)) (q (w 0x10163ed81130bc2 0x1d3e1b187c30769 0x1d3c20286130ce1 0x1a0c1958347868e) (w 0x543d0820b087e 0x17841ca867b0d12 0xd1a195c5f90226 0xd1e2fc867b0416))))))) (q (q (q (q (q (q (w 0xd4202c2c50ed9 0x215201ac45308b2 0x112419c889b044a 0xfac1f48671113e) (w 0xd434187ef068e 0x1e840d4867b0656 0x18d41058015072a 0xd62fc81130bc2)) (q (w 0x6a622984590809 0xa4c22984590ed9 0x18d4105803505de 0x8961e88670806b) (w 0x135426983570672 0xb34171847d0ab6 0x11243ed869309da 0x19ea195c4b90dfe))) (q (q (w 0x13ac1748297109e 0x1254249846308fe 0x12e437f820b0892 0xb8c24486b6868f) (w 0xfdc1e786db09a2 0xcac1f383470702 0x14a2195c6350972 0x21f42688469044a)) (q (w 0x12e4224845d092a 0x28404e80e4844b 0x128a1a3c4490f7a 0x1a242ca84b50682) (w 0xd1c44e845708b2 0x191c2ad8231044a 0xbb43f1829d059a 0x12e437f832b05de)))) (q (q (q (w 0x82c01a868f09ee 0x18d42fc844905be 0x89627a8896806b 0x4bc0c08059022d) (w 0xf4419c85290a76 0x9fc33885f90892 0x13443ac887d0d26 0x11a4247847f0972)) (q (w 0x894347845d092a 0xcae31a80350cae 0xd0632380150f25 0xcac1de88790dfa) (w 0x21f4224849508d2 0x117426887590526 0x195c112868f0972 0x45a195c635006a))) (q (q (w 0xd1e13f85590a72 0x12e43ac84490d26 0xd432b82250d1e 0xcac10181fb041a) (w 0x14ec08b44058c6a 0x112437ec3390a73 0x1db41e986708edb 0x13441de820d10fa)) (q (w 0x89434784b908ba 0xd419584050cae 0xadc3c9432b8c6a 0x14a434e8647080b) (w 0x5422483d10edb 0x12e42fc84d50f7b 0x47a3e0c47d08fe 0x14a40df818100b2))))) (q (q (q (q (w 0x47e1a6844907a2 0x4ac35a80e10301 0x104c20a867b0612 0x19c422b8453087e) (w 0x76c0b947c38bf2 0x14ec35b87bd022e 0x134c30084650912 0x186c1b284b90db6)) (q (w 0x17e432b82250d1e 0x38405f883682e7 0x1ffc1e1853d004a 0x186e22485290a06) (w 0x15c02980e10679 0x133c30d81db02fe 0x13ac13f848f08ca 0x1a2219ec5f90892))) (q (q (w 0xcac31a86830f86 0x1a3c19e81728c37 0x19c41b28657044a 0x1ce4249880508c6) (w 0x12e430d847b0eaa 0xd432b82250d1e 0x61a0b9c32b0c6a 0x134426983d107a6)) (q (w 0x1a4c276847d0916 0x18020c3c4b90892 0x12e436d84d30a72 0x11241a3432b830e) (w 0x13441de86fc867b 0xcac19e86b70916 0x61c10684b90892 0x89434781fb0406)))) (q (q (q (w 0xfac33d432b8cae 0x118c1e984d0867b 0x61c19e832b068f 0x195c112868f0972) (w 0xcae338820303f6 0xcaa29cc1a30e49 0x5ce31a8173006a 0x1a3c25c87c109d9)) (q (w 0x14c404d432b844a 0x9fc29485590736 0x1124232832b099e 0x13b423e847f0d26) (w 0x26e112868f0972 0x134c24a827f023d 0x26a195c5f909a2 0x11fc23e832b08c6))) (q (q (w 0x1a3c25c869309da 0xef43b6409b844a 0x1a3c00a84490db6 0x2fc151432b844a) (w 0x14a428183c30ad6 0xa641a045318892 0xcac14986570a62 0x1254249846508fe)) (q (w 0x26c2fc82250d1e 0x1641c3432b8cae 0x1ef40ed817f0683 0x1b6c1de85670b3a) (w 0x122435b84650892 0x186e2fc82250d1e 0x1d3432380b50755 0x5fc02987930eb6)))))) (q (q (q (q (q (w 0x133c13f853103b6 0x122435b861b0526 0x54224845d08ca 0x17e432b82250d1e) (w 0xa643c986468913 0xa4c23f811f0c37 0x122426884d3091e 0x1a3c25c80150656)) (q (w 0x26c2fc87c7044a 0x11f4249411f8cae 0xd1c08f432b86ca 0x1a3c25c809b0656) (w 0x5cc3388657044a 0x1b6a04dc635006a 0x9fc298411f8f7a 0x1adc19e8657023e))) (q (q (w 0x7ec0c3848b08c6 0x195c112868f0406 0x186c298411f8bf2 0x134426983d30526) (w 0x540c3811f10fa 0x17e4112868f0972 0x19c432b820303f6 0xd631a80350136)) (q (w 0x5fa04dc1a90c8d 0xef4268411f83b6 0x34428441738976 0xa642694187819e) (w 0x89629481a9897a 0x1a24179c44305e5 0xd4249847b067b 0x1a2418b8660868f)))) (q (q (q (w 0xe7c39c8489876a 0x166a298c035097e 0x1d5419e461b8892 0x1d3c30d8635869e) (w 0x14c401a8113068e 0x219434143478bf2 0x14a4344845f096a 0x124c0e1847b08fa)) (q (w 0xd42248455092a 0x186e14d809a88ab 0x1d3c30d86350a51 0x14c41a382ef08aa) (w 0xb2c16680350892 0x1a6423d8488868f 0xd1e1a3803509e6 0x2fc1d583cf09b5))) (q (q (w 0xc9c32386710732 0xd1c193c65709ea 0x1a3c2fc845308b2 0x21b421443478cf6) (w 0x1ce408e849701a2 0xb2c19e845588f6 0x17e401a81750892 0x1a6422a8488867b)) (q (w 0xd40ba84490fb6 0x81c0fe833d0bf2 0x17e42298459064e 0x9dc13843278d1e) (w 0x11560dd8528867b 0xc9e1a383270cf5 0xd417988190d11 0x1ae420c42f3864e))))) (q (q (q (q (w 0x81c17443278d06 0x2fc04d4347853e 0x15a42d483d88137 0x11241f583e90833) (w 0x106222cc35105e6 0x1164352448987d6 0x1a3c2fc809b0d6a 0x21e41a684928137)) (q (w 0x123222cc44905ca 0x81c427834d06ae 0xb34165845905de 0xfa41f5844909d6) (w 0x26c338445985e6 0x14c61a884188137 0x1a2204dc09b0cf5 0x142418b831b0cc2))) (q (q (w 0x36c05b80bd109a 0xfda30dc0350bf2 0x1a941e78635872a 0xfa43a883390c36) (w 0x178427b84b907d6 0xf9c22482df0226 0x26c2fc84c905e6 0x195a2f0c67b0732)) (q (w 0x542f08405880a 0x117418483268c37 0x6bc1de81730ffe 0xd422b84530366) (w 0x10420d7c09b05e6 0xce41d38547027a 0x12e41f586ff09a2 0xbcc01a81750892)))) (q (q (q (w 0x26c22e85f9017a 0x1bac3418605035e 0x26c32380350166 0x6ce3238015080a) (w 0x34400e84ff1115 0x39407583d3019e 0x186c0d986b50d4a 0x19ec1798449035e)) (q (w 0x6be323809b0bf2 0x19c20d9c3e905e5 0x118c43c41af835e 0xfac1f486db09a6) (w 0xbcc22485e10972 0x6bc04d829d0cf6 0x9c232813e864f 0x1016125875909a6))) (q (q (w 0x151c16b82f70526 0x112425c83eb0672 0x26c1798175002a 0x2fc44a803504f2) (w 0x134c36d846310f2 0xfac16b82f70526 0x6ce13c81b30972 0xbcc01a80150892)) (q (w 0x6bc04d85f90cf6 0x1232193c3270cae 0x118c2688453869a 0x26c22c86da88af) (w 0xbac0fe887f017e 0x19ec224829d05de 0xc9c0d7809b0bf2 0xc9c0d98656864f))))))))) (q (q (q (q (q (q (q (q (w 0xbcc01a80150892 0x6bc04d85f90cf6 0xb341658558802b 0x26e3ab86a0806b) (w 0x1d420d7c7e11099 0x12d413941b38732 0xc9e1b5833885e7 0x112627a83e51065)) (q (w 0x11662ab84bd0eb1 0x1ce4232c4970851 0x15ac15244d188f6 0x78421445e18a06) (w 0x70c24a45f983b6 0x191e1b5874c8c37 0xc7c32bc36b0925 0x34427e858710ba))) (q (q (w 0xe6434a83b5019e 0x13dc41d84948cc3 0x16941ec84c908ba 0xf9c1e183eb0aca) (w 0x16cc2e5820b0cc2 0xf3c06480c71042 0xeb418683ab06a2 0x39a338c3990166)) (q (w 0x5fa33dc05301a2 0xc7c01e86838086 0x19c620e86708d13 0x161c0c386890771) (w 0xf0c19585670672 0x32406385ba8d1f 0x11fc15346718ce2 0x1e343ed869309e6)))) (q (q (q (w 0x11fc42746b585d2 0x16941ec86b7052e 0x1ad41e1832b0aca 0xe641d583ad06a2) (w 0x1ad610582e90f1a 0xb2410582e90312 0x1976089865c8e4b 0x179c32e80790ba5)) (q (w 0x1e42ef47518592 0x1c9417685f30226 0xb241fc87510416 0x5c4139804d087a) (w 0x12d411d86710642 0x1a22338c0b30462 0x37428483b90b1a 0xa4c12c472580a6))) (q (q (w 0x4ac13982c905d2 0x12d40bf818102b2 0x198419587250462 0xe643f78725816e) (w 0x220a3a8c20b083a 0xe6434a83b50082 0x184c230884e8eaf 0xb342758493091e)) (q (w 0x21323adc78d0596 0x162406186890132 0xfa419c85930a42 0x1d5e3c687570656) (w 0x1d5c00c81350301 0x82c3a8889f026b 0x142a3a8c41d0476 0x1c400980f10746))))) (q (q (q (q (w 0x24c04a807f0b72 0x174c01b83950f42 0x1d6c19c865d0a12 0xcac44f863307d2) (w 0xa423abc0150cc2 0x4c07884c705b6 0x1fc2dc82af036a 0x17fc118807900fa)) (q (w 0x1bc03884c7802a 0xe5404a87a10126 0x1ef6107876d8ba6 0x179c05e80b70eae) (w 0x1c923a8c41d0ea2 0x18bc2f9820b017a 0x1c9620e83990ea2 0xeb41a8868f0cc1))) (q (q (w 0x1a3e3c683990756 0x2094251847f0f2d 0x159c2a880a1097e 0x1a242c3858d09fa) (w 0x1d3c32b47518082 0x195e1da878d0ea2 0xc341d583510d2a 0x1ad23a8c399075a)) (q (w 0x16941ec875b068e 0x82c3c6832b0aca 0xeac1e183ad06a2 0xd1e10587510732) (w 0xcac35ac88f0771 0x198400280cf0786 0xc341d583510eae 0x1ef43198399075a)))) (q (q (q (w 0x1d4611d83470bce 0x1a3c02b80270301 0x1d4431785f30416 0x10741cc8725075a) (w 0xdac35783d88e4b 0x19c633887248ea3 0xd1c342860f09c1 0xba4247845b099e)) (q (w 0xeac1e7841d0416 0xfcc42e43478732 0x36c0bf83b90086 0xe6407080bd016e) (w 0xfcc09a85f287e7 0xd3c10582ed0476 0x124c2478293068e 0x107411d820b05d2))) (q (q (w 0x179c32e876c826b 0x8c413982c9026a 0x10cc217843108f2 0x156209ac43f0ce2) (w 0x14140ed827f037e 0xbb4177817f0302 0xd1e06d80dd01a2 0x3840a081bf05dd)) (q (w 0xea21f9c17f02f6 0xd3c300842f8d66 0xfcc2128493091e 0xc6c28285090a8a) (w 0xd1c34a83b90656 0x1e3405b80bd0732 0xc6c1dc44318416 0x1ffa219c1870a12)))))) (q (q (q (q (q (w 0x160c19c8311077a 0x5fc01c884c8c1f 0xba2392c15f0636 0x1d5e2b182830502) (w 0xc2c1d486010815 0xee41b483c50b26 0x2f41cc83470d2a 0x1d5c2518451016e)) (q (w 0xe64219850509fe 0xfec39280b7017a 0xa1614283c68eb7 0x1db618587df0751) (w 0x11440d085550945 0x1e5e1e084a28aab 0x14142d6875707b2 0x5dc3a147bd8866))) (q (q (w 0x15943e0c44d0f76 0xf0c1b483d90b4a 0x33c42a86950772 0xeac1a8823b0f7a) (w 0xfec1cc83ad061a 0xc643e547bd910e 0x114419c87c38dc6 0x10cc28287570946)) (q (w 0x11ac3e447cb8732 0x1f7e0ae81770a52 0x1d0c0bd812f0e91 0x5dc3dd87de8fc7) (w 0x12e4251822d0fc6 0x1a541dc836907f6 0xf443e580cf10aa 0x1f2e44383fb0732)))) (q (q (q (w 0xeac1a8823b0f7a 0x1ef61cc83ad061a 0xed43efc36b0d5d 0xc6c0d747ff87d6) (w 0x20ce089805c835f 0x13fc2aa87c30b25 0x1a3a3e1c399000e 0xe641d6830d0f7a)) (q (w 0xdec03c83228f7b 0x1ef2191c32d0126 0x16b41ec437b8416 0xee41da81870786) (w 0xe641d583ad06a2 0x20de19a83d88f7b 0xc7a41dc3690fbd 0x16b43de83d9066a))) (q (q (w 0x39c06881870b1a 0xe641d583ad06a2 0x24c0f98486909b 0xb7c09a8671065a) (w 0x1eec0bb87e28127 0x16142b2831f0342 0x1f2c347413586d2 0xd4409a85a507b2)) (q (w 0xe641d6830d0756 0x39c10580530786 0x117420c41358772 0x11ec3aa8319104a) (w 0xeac1a881778ea6 0xdec1cc83ad0c66 0x19c60c3889083e7 0xee4073803d063d))))) (q (q (q (q (w 0xce42c981870b12 0x7cc33083c30656 0xeb418683ab06a2 0x7ce1bd86330732) (w 0x1f0c17283bd0d95 0xc8c027885501d6 0x10741fd81af088e 0xeac1a883090802)) (q (w 0xeb41ca81f5061a 0xc8e10785d30732 0x34417384ff08b1 0x215407380eb109a) (w 0x1e8440f8093009e 0x174c1ca83230c62 0x7d4107820703fa 0xc24200823b03e6))) (q (q (w 0xe641d68633061a 0x82c3ad409386f6 0x1a0a0f9c0930476 0x61c28483b900a6) (w 0xee41b486888647 0xd1a1bdc3990d2a 0x13f42a48163033e 0xdec06e80d102fe)) (q (w 0x2f41cc83230b1a 0x113c2aa437b816e 0xf4425d84d488b3 0xd1c3ed87fa8cc3) (w 0xdee105837a8d07 0x128a0f9c09303e6 0x205c3ed84bf0ac6 0x13f428287c30a92)))) (q (q (q (w 0xe641fd876d01a2 0x1d4e1f483388d1f 0x1a3c34a83b90632 0xe641fd84330eda) (w 0xf94398468f8c66 0x1f7c4214731858a 0x1d4a3adc399076a 0x18143ad83eb0c66)) (q (w 0x3440c387310c6e 0x2dc34780b30802 0x7cc11d8093017a 0x12540b9859a8ea7) (w 0x11ac269475b88ba 0x1d6e319875a8f97 0x2c403f83a30025 0x16e407888470216))) (q (q (w 0x1d6c0fa87a1103e 0x3a408985d3072a 0x18141788037007a 0xf9c1b487310c6e) (w 0x1a3c3a986950772 0x2cc200823b0732 0x8c404980b7017a 0xbc2049c01503e6)) (q (w 0x2c605b80bd06d2 0xb5c13481f51005 0x196413a82b70f26 0xe8e223832c83e7) (w 0x128c2b182830dad 0x33c11d83ab0782 0x111e1cc83fb0d2a 0xf0420787190945))))))) (q (q (q (q (q (q (w 0x158a347c0b3074e 0x15e4142c49b050a 0xe6411d82c50d1e 0x12ec14284a28d1f) (w 0x37434781f307a2 0x1db428287c3088e 0x8ec1cc83fb110a 0x34406780cd0126)) (q (w 0x13241ec42858d2a 0x12ee1418562888f 0x1a3e25a82d70f4d 0x16b41d58351088d) (w 0xc341788335030e 0x1a5406780d1075a 0x111e1cc83b5050a 0x1a3e345868f0cb1))) (q (q (w 0xbc41b584470d5e 0xed404983ad061a 0x34406780cd0732 0x58a223c2850d2a) (w 0x1c660be818103aa 0x1c6409580b30fa9 0x33c05e84fd0a92 0x344142844701ba)) (q (w 0x1f7c17847538d2a 0x111c05e87530d1e 0x33406780d1050a 0x24c1cc8695076a) (w 0xe8e1ca83a2850b 0x1641b487c10df9 0x33c42a83b901ca 0x24c11d83c30f86)))) (q (q (q (w 0x1db44428887050a 0x1f0a223c39907f6 0x1db422380b707d2 0xe641fd8887110a) (w 0x1592223c2850476 0xf643de85a506d2 0xeac1d683510786 0x14c07346fd8732)) (q (w 0xc7a3a9c1870a12 0x1d4c2c383b9000a 0x1d6e19c8567030e 0xf0c32a87c187d6) (w 0xe641d583ad06a2 0x1eec09587ce8fc7 0xd441e187e30f82 0xe641d6830d0756))) (q (q (w 0x212c16486b69007 0x32406385b302e2 0x8c413a82b704b6 0x1eec34686870256) (w 0x200c3f187c1089a 0xeb41e18351061a 0x5f23e0c3990756 0x14c1dc87e38086)) (q (w 0x37438c480381a2 0x2c427e83b90a92 0x2dc05e83991006 0xa042af87b08163) (w 0x102420384d70946 0x157e1de83c50752 0x45a3d8c4090df5 0x5e40748843841a))))) (q (q (q (q (w 0xce429d81870646 0x181432a80bd108f 0x2dc058812f0abe 0xfac1cc823b0f82) (w 0x4ac05987d50cb2 0x111c04987c10162 0xfac423455f850a 0xe641d387f707d2)) (q (w 0x1fde05880b7017a 0xe643fb87b10751 0x2c23d8c6050162 0x111c2af87c10fba) (w 0x18da058c093050a 0xc343e183d106e2 0xe641d583ad079e 0x129406880cf0476))) (q (q (w 0x1e9c25a863107f6 0x1db439480cd05ae 0x1e9c25a863107f6 0xe6434a80cd05ae) (w 0xa1605880930c4e 0x208416b881f06e5 0x100415b874b0192 0xf9c049862704ea)) (q (w 0xa141cc83ab079e 0x13d40e642858162 0x117439d43738572 0x96c095874b079e) (w 0x1ed431b8401056e 0x189c13a82850166 0x98a049c0b10126 0x1062058c4f507ca)))) (q (q (q (w 0xa162648655104a 0x111e2df80611019 0x9c0be84250509 0x33c18c86b3003a) (w 0xeb41a883b501a2 0x157e34a83990756 0x66e0a0819b0ac5 0x34439dc0cf0d65)) (q (w 0x10e23d3c3510e97 0x9c0be843f02b2 0x12d41ff87a7003a 0xe641da83170ca6) (w 0xeb42af87c18ca2 0x157e34a83990756 0x1f0e27084b709d9 0x10942af86af0cb1))) (q (q (w 0x1acc00e802702fa 0x1a5406880cf0f82 0xeac1d68351076a 0x7fc2ab455f8732) (w 0x1c640c081d50a96 0x1e9c00e802702fa 0x1f0606887d90fb6 0x6023eec4bd09a5)) (q (w 0x1fde00e80270416 0xeac1d6855f0f4e 0xa122afc6950732 0xf3c3e1845b08a6) (w 0x3fc0788446850b 0x22c2eb83e5072a 0xea4359834b06aa 0xc640fa8077050a)))))) (q (q (q (q (q (w 0x1c640c0815d084a 0xb14095815102fa 0x13f42a485150faa 0x1de3288399076a) (w 0xf4c1d483530df5 0xc64142c74d0117 0x58a1aac399076a 0x1d8c0a0817f0332)) (q (w 0xd5432c44478e32 0x111c003845900ee 0x13f42a485050a8a 0x1a0a03bc23b0732) (w 0xd5606780d10a0a 0x374003845900ee 0x157c05980bd01b6 0x34406780930476))) (q (q (w 0x1e0a03bc3990d2a 0x5f40ac845384ea 0x1e9c00e80270a2b 0x1a5406683ab075a) (w 0xa140f9455f8732 0x116422383190f6a 0x141400385490a8a 0x2cc05e80dd09fa)) (q (w 0x34403b82df0abe 0x1a541da80cd019e 0x1de049823b0732 0xa043fc84210945) (w 0xce429d8842850b 0x82c32a83eb0843 0x1f1c00e80270302 0xf0c33d83510e76)))) (q (q (q (w 0xe641d58093075a 0x10840c0455f80ee 0x9c28a855e8843 0x24c066873b003a) (w 0xeac1d683510cf6 0xe1c24645158732 0x112c226857d0b3e 0x15c02c86e90622)) (q (w 0x14541dc80e706d2 0xeac1d683c306a2 0x145603b80930732 0x14242afc3eb0c1d) (w 0x2dc1cc800708b2 0x167e11d80d1017a 0x16fc0da807b00e9 0xbc0e580f101e6))) (q (q (w 0xb1408187d501fe 0x1ee00a86070cb2 0xb2c260828505d5 0xd1c3b187fb02fa) (w 0xd241e9807b050b 0x1dc1f383cf0b3e 0x116406d80cd0166 0x15142238399000e)) (q (w 0x2dc27e85490a0a 0x34428a80bd01ba 0x19622cfc23b0126 0xa1403dc07b07ca) (w 0x33405983e70df6 0x111c003845901b6 0x13f42a485050a8a 0xd4c11d80d101ba))))) (q (q (q (q (w 0x167c1d4874b0692 0x2f403b80930732 0x2242142c515016e 0x1cec1d4459f877a) (w 0x167e06883990b3e 0x22c16f87b503e5 0x1164142859f0732 0x8ec1cc80070a12)) (q (w 0x2f405980770126 0x37406880cd016e 0x1d8c401408b8a2a 0x7ce2a383230a12) (w 0x3643ea81510b7d 0x1ee03d865901ae 0x195419c834907a6 0x50440142858ca2))) (q (q (w 0x67422c8543000e 0x130421284ee8b3f 0x1fec17285d782fa 0xba2307c5450ec6) (w 0x50425181bf09d2 0x5fc0c087570846 0x141417885450c1e 0x82c344414186d2)) (q (w 0xda407481410636 0x167c0f9858d0772 0xbac20f87be8283 0x1fec01a84c10ff2) (w 0x108c251460f83fe 0xbb41f9875709d2 0x141417885450c1e 0xfce0a0805301c2)))) (q (q (q (w 0x167c05983e7050a 0x24c05e80b703e6 0x22c1dc83690476 0x145403b83bd0732) (w 0xd4c37d807a850b 0xf9c1f483390692 0xee41b480b30caa 0x2dc04581f300ee)) (q (w 0xea411d8515017a 0x24c3288399050a 0xee41b483f280f7 0xe6405e80b70b3e) (w 0x1454045807700f6 0x5fa03bc23b0126 0x1da03dc17d0ec6 0x1aca03bc5150e52))) (q (q (w 0x1bb4007408b86a2 0x174c410862100f2 0x1c44004285802a 0xa1407f810301e2) (w 0x174c1ca83ef07e2 0x3dc0484285802a 0x208431080790216 0x131c2e743f38ba6)) (q (w 0x53c0798071036a 0x108e12c80ff0206 0x174c1ca828507e6 0x5c00e80eb0226) (w 0x17fc31b82c50f4e 0x8c406683cf0c5e 0x1bfc2944285802a 0x1abc349836b03c2)))))))) (q (q (q (q (q (q (q (w 0x1f6c14284b907a2 0xeb41a886330126 0x1a541cc83b50756 0x74359428580ee) (w 0xd443198670898f 0xf0c1cc83ab075a 0x108a274c077050a 0x108e00a82310bfe)) (q (w 0x108c15782dd0ee1 0x44c2e9839507e6 0x13a400b801d01d6 0x24c31785ff019a) (w 0xe641d583cf075a 0x5403b828507ce 0xda400e86e887e7 0xfcc274c3b901ce))) (q (q (w 0x18cc04982850786 0xe641d583ad06a2 0x3cc084428580ee 0x78c02481b507e7) (w 0x1e4c134870f1042 0x33413a87b905ae 0x145600a82b70bfe 0xd4434a83c309d1)) (q (w 0x167e1cc83ab075a 0x18cc14286270a2a 0xa1603b80930c5e 0xd4c28ac7a905e1) (w 0xc4419785cf8696 0x183e1cc83b50b06 0xcd41e0873905e1 0x191c357462187b2)))) (q (q (q (w 0xed431983990c42 0xd5c28a46218732 0xed4310832f069a 0xe6430783a90732) (w 0x108c03a45158b5a 0x9640818151029e 0x18dc1f28423858a 0x8c41a483530df6)) (q (w 0xe9c359860f87ce 0x157a310c0b30c5e 0x108c31b455f8c66 0xf3c2af834907a6) (w 0x14541f386210752 0x334059862f0732 0x24c06881870462 0x1dc14280b7017a))) (q (q (w 0x18cc1f486e88847 0x1f5431b451586d2 0x183c40f86fb02a2 0x1a54317851506a6) (w 0x24c1d383990772 0x108c14280bd0166 0x13dc1fb451580ee 0x44c2e9855f872a)) (q (w 0xf6401e84c901d2 0x159419c85a50a12 0xee41b483e70c66 0x174e1de83cf0c4e) (w 0x204007838d06fd 0x12342dc81b508f2 0x3d407880f300ea 0x5440a780ff0206))))) (q (q (q (q (w 0xd5c31b82c50f6e 0x174c1a483d3069a 0x17fc28a83a9079e 0x2f405980930c5e) (w 0x1a541f38285016e 0xe6421183b9062e 0xa1203bc01500ee 0xa9203bc0770e52)) (q (w 0x4cc12582290312 0x109437340818c72 0x1f6c3fd8563104a 0xfec2518081066e) (w 0xf6419a83c105e2 0x92a040c5050ada 0x1fb40998093899e 0xd263ef8338850b))) (q (q (w 0xf441bfc2850c8a 0xeb41a880d10102 0xed43a985ad0756 0x20634a80cf0732) (w 0x112c22888130ca9 0x1a5404087a68847 0x2061cc83ab075a 0x92c11481bb0bc1)) (q (w 0x145632a86390e2e 0xb943e0842509e5 0xeac34a8515076a 0x14560ea8399075a) (w 0x1c5c134849b0fe5 0xb9434945d38c72 0x6040ac85150ba6 0x7401387c702fa)))) (q (q (q (w 0xe641d68081061a 0x18e2040c695019a 0x2fc05e864506aa 0x1dc34a827d0102) (w 0x116c0fa87548103 0x1124178835585fa 0xb5c1ec8335057e 0x61c2d6864909ea)) (q (w 0xed434a80cf01a2 0xe641d683ab06a2 0x70c11482a48a2b 0x1fb409987170496) (w 0x14142b682df0a2a 0x1e9c34a80d1019e 0xe641d583ad0d2a 0xf441a8837e8a2b))) (q (q (w 0xeb41a885150d66 0x61c06880cf0756 0xdfe1cc83b50d2a 0x145622d8755088d) (w 0x7d428a840104c5 0xf9422482bf05fa 0x145616b864909ea 0xd2632283d10691)) (q (w 0x1a4c13f81e1059d 0xd242e9c6db0d5e 0x183e16f86050bc3 0x1ec22384250d5d) (w 0x2fc06e85150c1e 0x15cc2a2837f0166 0x61c27e85050a92 0xed434a80d1019e)))))) (q (q (q (q (q (w 0xafc17e40dd8732 0xdfe32482d709ea 0x168419bc33707b1 0xa942b5856d0a06) (w 0x1c5c12582290376 0xdfe0fa82df06fe 0x154435784250e31 0x5f41cc83b50692)) (q (w 0x1f641b585288693 0x8a415084478d5e 0xf441a487170496 0x5f40c081d506fe) (w 0xeac1d68351004e 0x20406e80bd00ae 0xe6434a83b501a2 0x191437e408180ee))) (q (q (w 0x8ac3a9889081bb 0x1fb409987170896 0xeb41a883c30693 0x37606e83990756) (w 0x19ec322873b09d1 0x14561d987bc86ff 0x1144227822b0945 0x15b6073859f098e)) (q (w 0x19ec06e837f0a2a 0xeac1d683510786 0x191433840dd8732 0xa1431c81350a2b) (w 0xeac1d683510786 0x1dc04080dd0732 0x15b433d873a81bb 0xd441e1867b06fe)))) (q (q (q (w 0x4d61cc83ab075a 0x39c02c86350ba9 0xf9c32484f50a2a 0xeb41a883cf0786) (w 0xf0c1a483990756 0xe641d583ad06a2 0x10741d14349826a 0x13c02c875b0baa)) (q (w 0xee4073831706d2 0xd2414286450a2a 0xd4409a840101ba 0xeac1d683c30612) (w 0x37604080770732 0x2dc09ac20b068d 0xc8a142c0bf0c8a 0xfa432283390416))) (q (q (w 0x1db41fd837a8647 0xa141dc83690646 0xa1605f80b70732 0x2c2191c5050ac5) (w 0xfa444840b1857e 0x1ec21a3c645030e 0xda41f483390866 0x192430283470772)) (q (w 0x100414286390162 0x191405b80b30732 0x191409a4285817e 0x14c218831e826b) (w 0xa140f9858d0282 0x2dc09a83b906d2 0xce209ac399017e 0xfa41f584b90366))))) (q (q (q (q (w 0x20409a86388283 0x4d606e8077017e 0xe241ca800b00e9 0x40c0e8846f0986) (w 0x112415f84df07ee 0xd1e00a84f507ca 0x4d41a381410c91 0x1914142864103e6)) (q (w 0x37405980bf016e 0x2041f380770732 0x4d6105863881bb 0x4d416f83eb0841) (w 0x2043e383c30c8a 0x9c0c083ab06a2 0x1dc1cc80bd075a 0x213a09ac0dd00ae))) (q (q (w 0x109c38c41f38caa 0x14a40d1836f0a92 0xa160be818103aa 0x109c16b82f30d0d) (w 0x6ec0f98285089a 0x89c24f822905ce 0x75409a87170496 0xecc0be818102b2)) (q (w 0x39c1a88027019a 0x1f1c1d583ad0786 0x37400080bd00ae 0x92a040c3990102) (w 0xc9a06ec29b0272 0xd427884f30782 0x3740c381358a0a 0x33c1a880bf061a)))) (q (q (q (w 0xb8c36b413981a2 0x1e9c01387170496 0x189c09c84c701d6 0xeac1d683510c66) (w 0xe641da8625017e 0x1dc34a80d1019e 0xafc1aa41f38102 0xbc431b84f50892)) (q (w 0xed41d5833507a2 0x7cc16b80d1019e 0x2fc1d6830d0d2a 0x1dc1cc80810c4a) (w 0xbcc3a8833885e7 0xed41d583510c66 0xeb418681870b5a 0x1a541cc8625017e))) (q (q (w 0x9ca179c08100ee 0xbf425286c70e06 0xc9e00a84f509be 0x1abc34981e1088d) (w 0xd561e882a10693 0x8a414983270c6e 0x9c38b824b044e 0x7cc16b82f30f4e)) (q (w 0x17fc34a83b5019a 0xeac1d68351079e 0x1dc1cc8625017e 0xf441941f38102) (w 0x61c1dc80e701ca 0xc3444882f38a26 0xeac1d683510c66 0x189c0f983c30732))))))) (q (q (q (q (w 0x20403b8625017e 0x92c14e83d886f7 0x15940c385a5004e 0xdec2cf83eb0672) (w 0xeb41a886330c4e 0x7cc1e183990756 0x1dc0408625017e 0xfec41786fc86f7)) (q (w 0xf4284831f0456 0x61c2c483b901ce 0xd441f583390b26 0xeb418683c30756) (w 0x18cc1bfc399017e 0x7cc04080770c4a 0x16e402482728713 0x214431880f1096a))) (q (q (w 0x9c38b8227093e 0x3342a88187002e 0x434088889101a2 0x167c06683b305ae) (w 0xf9c1e1837b0712 0xeb41a8863303e6 0x20431280bf0756 0x1c9a03bc0770732)) (q (w 0x5c417a41f383c2 0xfe41fd85cb0bea 0x28439884a30192 0x11e435d8231012e) (w 0x17ec27888250592 0x10041da80410bd2 0x1dc1cc83c107a2 0x195a17ac30d0d2a)))) (q (q (q (w 0x16842b287fb0632 0xed41a883d90b4a 0xeb418686950756 0x1f2a1bdc7db0732) (w 0x12e41a48389853e 0xed42f587db06f6 0xe641d583ad06a2 0x2843f4831e86f7)) (q (w 0xce42c985090b12 0x10435784b906d6 0x1dc17a837a8747 0xbd61cc83ad0756) (w 0x17a42fd827506e5 0xdee03b840106e7 0xbd41bd83d10745 0xd441e783b50d2a))) (q (w 0xe641d6830d0756 0x284003855485eb 0xbd4228844f0946 0xed402083ad061a) (w 0x17ac6950732 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,235),(20,1842018980395655174),(25,71334740861516985945653381),(26,1819512527936544812),(35,9076843046387410083975),(37,1071984270167023791),(59,92364815900697),(61,88255274414892394825711620),(64,756652571858640921),(68,5476443726140886613743508215889926),(69,3689767687441614946308),(73,4612176961917619044372),(77,60480052314174),(88,139103523315860),(98,3099287203109908037636),(110,454899300049461268),(140,127005942497455),(141,77380587633862830215102636),(142,60479448473622),(143,283753167957860360),(144,1031430430090764457),(154,555358436992692505070317738448954612301828),(156,1182076985218674515633792512832346927977930775),(158,10773132750418941878276),(159,10773348923201055662084),(160,15053106172380907757653),(166,101167217877125),(169,810742502202318980),(170,1026915284316102788),(171,1026919682631049348),(176,1324083581899038726),(177,1324114368627269638),(181,69822255277290414245298200),(185,68726725271643),(187,32040334703981552791552048),(193,162179173105668),(194,90713736257556),(195,1842020078028251140),(196,55531914371117),(197,32947139749155317058322478),(198,6789194545579406041221),(199,8560118009301034123397),(205,1000343807017002160010809196548),(209,1769972931565568044),(212,68726724976693),(215,463926292795531271),(216,5192923326925279062998908862267554),(217,563017029469773901),(228,828761849185280148),(230,633901773084911518939671339176),(235,8187682863),(242,1107989974287294630),(245,1107986675551035542),(246,122058140147862),(249,274854728576339464525126819898),(258,292766964148019217),(270,8633945523490613641361),(274,2535568627544799430176281404489772),(279,1842004136921817106),(281,8449455565305607004329),(296,1153060607592603709),(305,9445872501804106219668),(307,936844941103079560),(308,104465954029718),(312,1107989974287294614),(322,1182072901996364089377319665608891777941569542),(326,1108009767241474203),(327,68727664451629),(339,37480611392548597437677612),(341,1053948428361777314),(343,1053946228801650850),(345,1139539361270186146),(349,59380406312996),(364,1053948428495978658),(376,3763487110841554223108),(377,1012661249297576467108089462788),(378,415978382045212787510478184468),(383,1153027619828400303),(385,896305396087570564),(386,14631461010),(387,124804368744580),(401,2140056527769685770244),(403,626464157919780223450692731030),(404,549493036447842323),(405,6375989296),(411,1567320847227265100),(412,1837526928123871308),(413,923326993851793540),(414,1107989974085869718),(415,932334193106534532),(416,101552757571491346751102985),(417,986377388634980484),(418,97925795604661681705484313),(419,1139536614705864852),(420,37782400256208771775676460),(426,2535533961294506049330354818859061),(438,4058707082415199346758),(440,1139548159443738805),(441,68916889154713390542127128),(442,16040730798),(447,32040260889980361519833113),(452,563017030409134125),(453,1071978770998018193),(459,7342533809698187034756),(466,16040706222),(481,52232909922324),(486,1126021967331868826),(505,104466155225230),(506,68725584339012),(510,213861857525859),(514,722994766375841373051123204116),(524,4575269962973801201740),(529,105561505751093),(535,247615816287243020933561106436),(537,123616465476733266517180420),(541,1071984270166769830),(548,16980476097),(553,106115020144790),(554,262470492037476330044412796974),(555,68727664918605),(556,1801498680323637266),(562,67627347927078),(564,68726255394893),(566,13429788191944442740780),(570,130307430383788),(571,138554371571884),(578,16040902830),(579,16040648878),(580,37480611545690228772233292),(605,1819488887564034066),(611,3689691126247949672454),(616,6912983078),(622,4095641094160554164232),(628,144296340851476987808024374821573366038548),(636,213856219611140),(637,26297162157911442179801092),(638,216055242866692),(639,218254266122244),(640,414377898519330841),(641,1751958533056086060),(642,222652312633348),(643,3318039),(644,224851335888900),(645,7748447747163028619411),(646,885524789128048197636),(648,3318025),(649,3350793),(650,3651068964468805915662878618345476),(651,3318031),(653,3252501),(655,3318037),(656,3350805),(658,2875671),(660,32039854985043497118449708),(661,3350807),(662,3219739),(664,4575269962973801201733),(668,3910998008641085620268),(669,3350817),(671,3219749),(672,3252517),(673,3285285),(675,3350821),(677,3252519),(678,3285287),(680,3350823),(681,1787960941393371154),(683,1783483730447679532),(684,1819512527466643500),(685,1842030525603495980),(687,1135029166653571217),(688,1769946542883889170),(689,1819486138784964626),(690,1751958535203831884),(691,1769972933713313868),(692,1806001730732277836),(695,3350845),(696,3187007),(700,53882177339442),(702,3252549),(703,3285317),(704,3318085),(706,3187015),(708,3252551),(709,3318087),(711,1824016129241759820),(712,218259904036963),(713,1783483732595425356),(714,224307217989731),(715,222108194734179),(716,3318097),(717,3911115112128344326160),(719,32040223960462313543352340),(720,3318109),(725,3318111),(727,309517049676330112222369390638),(729,80273342496875),(730,12953395335),(733,1026900988382969956),(734,80273342496852),(735,864771401797632064),(736,37480722248671019093557292),(738,1134987379439861884),(739,80273342496854),(740,1035908187637710950),(741,80273342496792),(743,23576894600866128080191492),(744,8634116662475946819734),(745,1432213407289540672),(747,31132459571990783246761992),(748,810728206269186100),(752,67797078036980867292259565037530120244),(753,6241755184),(758,486444288650321940),(764,56631426015279),(766,137451705696443),(768,1837528577726980174),(770,68726255427661),(772,262461424171356899302904479748),(773,9335106449725059252369),(777,55531042119757),(779,14832083004),(781,43984559145005),(783,262461424171356899304313880582),(788,1044962122311188646),(794,140752388325521),(797,1044962122311188649),(805,828744801721294942),(813,126455917699124),(814,35738288857105),(815,6789217068525546537093),(816,68725584339004),(817,22542404493329),(818,463926291520200745),(819,563005482785480745),(829,391835709247488007),(839,9297974247153862492224),(840,846777897163497605),(841,8389378110),(842,51682885672982),(843,454892702778163205),(844,6308913214),(845,8523332619641111781512),(846,382838957635182617),(847,1071984270166614182),(848,8188125246),(849,51682885394454),(850,50583374045204),(851,103366240919692),(852,60480052568134),(853,1580821749363753036),(854,101709120864280),(855,8389509214),(856,463893304023654407),(857,3689691126247949647876),(858,2150187984959132326650525448847366),(859,8389509182),(860,6863004042621361627236),(861,108099036648620036),(862,1112492474403037332),(863,8633945523490613698722),(864,9335178522163913654413),(865,9076626844464413065351),(866,103366442524819),(867,633901773306272447823716139170),(868,3252503),(869,6912983102),(870,9334921797192333410452),(871,139100570427540),(872,855785096015585430),(873,1044936279962443912),(874,47833453633555),(875,6308741171),(876,46733808001044),(877,8389361724),(878,8389492796),(879,846777897163571333),(880,45633759518740),(881,144296839291692997547935750815162031980548),(882,170161456337568176345753887287366488571910),(883,454892702644117542),(884,32040223973969267557703684),(885,125906229469332),(887,2211045120615205820761285750472708),(888,1319612968828518444),(889,1126026915603955899),(890,139100570427539),(891,35738154770464),(892,139100570427525),(893,8389492828),(895,68727664549933),(896,9445602263833815408807),(897,1153027620096827559),(898,122058542899350),(899,563017029805154357),(900,68726725238869),(901,563017029805252677),(902,103366442524836),(904,67623992074260),(905,8633945525140149616802),(906,864795044452089920),(907,382835108740366361),(908,10847144905045612494854),(909,9335097462319832473764),(910,68727664844892),(911,8389435484),(912,1324083581899038729),(913,423386199231766547),(914,3800421139084214607879),(916,12953493525),(917,238708374114467845),(918,563000534983155732),(919,1112492474403037348),(920,1139536062198382740),(921,495452589698629654),(922,9445872477612233072813),(923,55531914502212),(924,8188125278),(926,56631425687559),(927,869298644079460476),(928,6912786470),(929,60480052568102),(930,4612176960270029594628),(931,56826302738939599989284932),(932,4095641104608263618604),(935,51682885640271),(938,7248601136),(940,68727664844860),(942,1918569481602930360324),(943,140754468946108),(944,139104999710908),(945,10773348927599706152964),(946,846777897163235461),(947,120958897053844),(948,15435948116),(949,1022420481855627428),(950,454917444139106381),(951,9076626844463137890439),(952,999903582626168977),(953,8449437547608159715461),(954,1040435979876712623),(955,1040435979876737174),(956,101165136601127),(957,382843355748802580),(958,56631627399206),(959,76473266007791356970631330),(960,9335106449725394895010),(962,262474420308376188456381071364),(963,91820294275113),(964,15053034114787272507470),(965,815233455163998292),(966,876592),(967,106114214838422),(968,387322213545590788),(969,106115490029744),(970,4501496501875354673202),(971,441403896880578610),(972,106115490029732),(973,16039673904),(974,56631627227183),(975,454907547460436005),(976,114361021636741),(977,8634058123376835305605),(978,792728651904909447),(980,7248601168),(981,16912310332),(982,8389435452),(983,138553766608956),(985,68725651243067),(986,139101174407316),(987,103366241058964),(988,106115490029716),(989,7181475876),(993,9335115471767988977758),(994,68725651284027),(995,382828510462550021),(996,59380540940324),(998,1459212464192790532),(999,139101174407332),(1000,55531578957860),(1001,11732678730511248998446),(1003,1153060607593250995),(1004,876638),(1005,6308765755),(1006,68726724984891),(1008,56631627014151),(1009,319778115947659271),(1010,4501496501875354517541),(1011,37782953708079925550268453),(1013,184668476852469765),(1015,454889953395154949),(1016,81915763957782),(1017,12818792542),(1018,12953493652),(1019,37937513570309),(1021,14905446628855839596585),(1022,119860593524822),(1023,68725315878991),(1026,8389451838),(1027,3800484178484821090336),(1028,1468220762757849127),(1029,8560081976655523119113),(1031,10773389459995748507652),(1032,454914145603756037),(1033,563017030878896181),(1034,230282539526668469289428901894),(1035,88859848225870223514075159),(1036,8389451870),(1037,68726859538480),(1038,103366241099924),(1041,414377900465627161),(1042,7382720599),(1043,1031425481885761669),(1044,60478508769297),(1045,25691629129781720024924164),(1046,563005483121025065),(1048,1076482369484349590),(1050,1044962122512498852),(1051,1567320846287626316),(1052,60478508769321),(1053,8389255239),(1054,309517956961044677848734318638),(1055,1040432680939102358),(1056,1787985130246430726),(1058,119860593524820),(1060,16040706225),(1061,1040435979876712614),(1063,32040039493016630860300332),(1064,10847149439983603220486),(1065,127008962560169),(1067,563017029805056045),(1068,8560068465856640852101),(1069,563000534513369133),(1071,35738288988192),(1072,1053962173599064197),(1073,32038674249289996760563716),(1074,1108016365720871081),(1075,626473528607488220476518711446),(1076,1475820599486753849348),(1077,247606143699950350403966746630),(1078,32038674249289998237229062),(1079,60478978646078),(1080,32039854985043494433767428),(1081,60480052158502),(1082,1071983716921057446),(1083,130306893258900),(1084,3911128627875431432268),(1085,1153051809688305837),(1086,8188166223),(1088,103366241099940),(1089,1918569482702643314692),(1090,454917444138770437),(1092,130857387729065),(1094,454892702644117512),(1095,32040297760945562395926534),(1097,382835107062530056),(1098,382843355748802585),(1100,7382507579)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690512,get4 s2690512 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690512 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209418f841f0945 0xf641bdc3350782 0x15f42c285a70747 0x1acc18880a10af6) (w 0xe641da804106a2 0x58a1e0c7f70d2a 0x7042a8817b084a 0xa7c1b584d30672)) (q (w 0x1abc25c819903fe 0x1f6c1e083d10692 0xe641da804106a2 0xe641d583ad0d2a) (w 0x11e4381843c83ff 0x6d439c84ed0bea 0x12dc26284e308e2 0xdc427a84a50956))) (q (q (w 0xe641da83170572 0x223a1b8c0150bca 0x1ba400e802709ba 0x17ec1e886af06d6) (w 0x1041a883cf06e2 0x17a434a8399076a 0xeb40ff85eb0be6 0x1f720ffc3990756)) (q (w 0x13d41804371852e 0x1dc0ff43c18572 0x82c3c641ff85ea 0x7fe3ec81fe85eb) (w 0x14a209ac5090269 0x155a210c31902ba 0x1de436544319082 0x5c421c444789a2)))) (q (q (q (w 0xb5409281b48987 0x54136826f05a2 0x137603b85ea84db 0x6022aac0190fd5) (w 0x34a2b6c0190046 0x2642b687fb0a0e 0x1f643ed88830082 0x1040ff807709ba)) (q (w 0x137634a8399076a 0x15f6228844f0945 0x137411d872903fd 0xdac24641ff8476) (w 0x7e42ab436386c6 0x4b414d824a83f3 0x60417086d68b0b 0x7401382490496))) (q (q (w 0x16e6060882a8b4f 0x16141a885a70269 0x6ec1254135875a 0x12fc19c45a7825a) (w 0x17fe27984f106d6 0x1aea307c1bd0301 0x1a541cc83b50082 0xffc21f84168c43)) (q (w 0x209437446278612 0x194a317c31908f6 0x189e328862f0c4e 0x13cc25f836b0831) (w 0x1604188463189e2 0x195e31880350c8f 0x4ac099812d0c4e 0xed4310822b0492))))) (q (q (q (q (w 0xeb41a887d90992 0x1c62313c3990756 0x7542ab854b0e72 0x5f424d82290376) (w 0x74124824b0302 0x1041d686270262 0x1f6434a8399076a 0x10403b84dd0b72)) (q (w 0x137634a8399076a 0x7fe03b81ff0bd1 0xc9a313c7d7064d 0x137c25784b70fe6) (w 0xf9415f85e509ea 0xc9e34a80cd00ee 0x1372338c47f09e5 0x195c32c4327864e))) (q (q (w 0xeac1d68351076a 0xd2226ec7d90732 0x13741a4c3d10532 0x4b4310822b048e) (w 0xd441da81310266 0x13761cc83ab075a 0x8a409a83550cb1 0x1374124824b0456)) (q (w 0x1a541da80410fb2 0xe641d583ad06a2 0x91c1a485fa826b 0xeb41a883b50456) (w 0x1a321a4c3990756 0xa921aac44d0d5e 0x15ac38c84250d5e 0x169c2ab85030a96)))) (q (q (q (w 0x5f40c0822903aa 0x4c400e82490496 0xeb434a83b50082 0x4b41a442a58732) (w 0xa94310822b0492 0x16e41aa813505be 0x1a541cc83b50082 0x13603c804c826b)) (q (w 0x1dc193813503fd 0x12ec1b5858e826b 0x1f6424d86d709da 0x10842a5871883ff) (w 0x13c2152c17d0aae 0xc42193c4c104fe 0xd441ec85a90afe 0x15ec18c83fc8693))) (q (q (w 0x133425183110dd2 0xcda1a4c3510692 0x7ec2ab43338666 0xf442c942038406) (w 0x8040fc433787a6 0x754286817c83f3 0x7e627f855703f2 0x5ea100c32f106d)) (q (w 0xeb20fcc78503f2 0x10ba045c3ab0116 0x14242d6832f0402 0xff601e87e286ab) (w 0x5f2039c0730205 0xff41dc803f0072 0xbac104811487fb 0x4b4121803505d2)))))) (q (q (q (q (q (w 0x10be1a385f2884b 0xeac1d683c30a61 0x1376105832b05ea 0x1ba41a583530929) (w 0xef42f184188a1b 0xa6c174456b8656 0x125427583530b82 0x15fe105832b1072)) (q (w 0x14ec014842507f9 0x15fc1a583390b1e 0x13742b583a907d2 0xe6410582f50656) (w 0x9aa212c13500ee 0x1f4a26ec127024a 0x6840cf844d0ae2 0xf6420c85a508a2))) (q (q (w 0xe641d583ad06a2 0x4d421283e907d6 0x2cc21785ea8a77 0x10941f380770a76) (w 0x109603b85fb026a 0xc34300822b0a11 0xeac1d685ed0492 0xda427d442f8266)) (q (w 0x10bc186822b09f7 0x4cc1cc83ad0492 0x7e611481f8885f 0x1f241e284a308c2) (w 0xda4178833907f6 0x1eec18586bb0772 0x10bc01480b90182 0x14ee1cc813307fa)))) (q (q (q (w 0xea43e883bd07b1 0x10bc01485ad0a76 0xe64212813307fa 0x1aca212c13500ee) (w 0x1d24216453b8456 0x164c294859102ba 0x13341a484a307d6 0x924123812d0532)) (q (w 0xeac1e9853b0afa 0x14ee1cc83ad0786 0x1ba22b8c4c90f55 0x8f42b8857f87d6) (w 0x16042cb457187fa 0xdbc01f842d0622 0xd2437484a30772 0x15c42be8247099a))) (q (q (w 0xf0c1d583d30a76 0xa121a4c399075a 0xa840ea85f7054a 0x5f40c0849f0452) (w 0x4c400e82490496 0xf0c1e983490002 0x5f61cc83ab075a 0xe9c26b83530d65)) (q (w 0x9041fe823f0936 0xa1605c80c10732 0xff427f84fb066d 0x1eac05c80c10732) (w 0x90411f82850752 0x9060be83990992 0x9042be80290281 0x1b6a142c17d0732))))) (q (q (q (q (w 0xe9c14283fd0486 0x4d4212817d0732 0x34c1dc428580ee 0x149c1a4c369054b) (w 0xe6401480070672 0x1d02003c0b90182 0x128c2c8815f0636 0xe642be83370972)) (q (w 0xef41e9800707d6 0x9042be82850752 0x109409a807702fa 0x11ac0fc40298732) (w 0xbc41fd87c90946 0x1aec19a83c50772 0x10bc06080b9000e 0x4cc30287bb07fa))) (q (q (w 0x4d403b83990052 0x175c38c4029884a 0x148c152858f0a9e 0x742b184bb0ace) (w 0x15ec1888003004e 0xd441e1858f0aca 0x57e1cc83ab075a 0x9c00e854d0e31)) (q (w 0x28406986bb0a4e 0xda41b783b9084e 0xe641d6849f02be 0x191c2a2819a82bf) (w 0x57c002800107fa 0xe641d583ad06a2 0x57e014813500ee 0x57e0af80770bed)))) (q (q (q (w 0xf0c0af857d0911 0xeac1d68351026a 0x16042a2415f8732 0x66e2b6850c82fb) (w 0x82c0cd856b0751 0x7e625584128337 0xfa41cc82f50335 0x1ed42f5419b87d6)) (q (w 0x17ec0cd80b30bd2 0x57c014813500ee 0x54e238815282bf 0xb620cdc0150369) (w 0x542e841b5802a 0xa1600a82b28483 0x1c4a152c015055d 0x5415542af802a))) (q (q (w 0xace00a87808557 0x6c2005c0150015 0x5436341b1802a 0x87600a821c85b3) (w 0x4a007c015001d 0x543d14013802a 0x10be00a860a884b 0x1dfa244c0150d7d)) (q (w 0x5443044d7802a 0x5600a886689f7 0x1ea286c0990d75 0xda41dc803f0072) (w 0x146428e85650a86 0x1400080c30bee 0xee41b4888e807f 0x141c1a4407b8a1a))))))) (q (q (q (q (q (q (w 0x1c642a4854f0ace 0x1ec00180190046 0x150c3b1407b807e 0x1d7428e83fd0e4a) (w 0x20401483990186 0x1fd42f5434982ea 0x5d401480810bd2 0x2042f5451d8166)) (q (w 0x7d417b452782ea 0x15c606c82688a77 0x4ac0bd85cb02b2 0x1ee43cc81f5018e) (w 0xadc16b8793104e 0x17a413a85f30462 0x5d429380290102 0x15f610584948a4f))) (q (q (w 0x107c35b86ff0069 0x220c04e83b90946 0xfac2c7803f0692 0xfa425c81b300f6) (w 0x4d404083990052 0x15b201fc1750a4e 0x17dc293803f0416 0xeb201fc1750102)) (q (w 0xe64293803f0fee 0x4d41e183ad0afe 0xe6401f83ab07a6 0x5d404085f702ea) (w 0xee201fc17502be 0x1e5203dc17f0072 0xa8a0afc6fb045e 0x1e740bd41898312)))) (q (q (q (w 0x223c29482a38842 0xff444183b906d2 0x136425e840908d6 0xa409a866109aa) (w 0xc3430281750102 0xd2601f83990752 0xff4251809d0eb9 0xf140b984090806)) (q (w 0x30c04e84a2878b 0x50437d85210806 0xe641d4830d0972 0x5d40408029026a) (w 0x1ada25ec6a5007e 0x75c0bd81dd03b6 0xfec44744d58972 0x26404e83b90946))) (q (q (w 0x1c6226cc4b9000a 0x64011888507f6 0x136400cc0c30002 0xfac0a085510a42) (w 0xf4c09a83bd0732 0x5d40408029007e 0xa8c2ac44d9897a 0x132c23584a3045a)) (q (w 0x1e52151c3fb081a 0x102415144cb8996 0x2840c483b909a6 0x6261fd84a3045a) (w 0x58c02d820d02f5 0x128c20384d50e32 0x62444783b90142 0x16e2c784b9000a))))) (q (q (q (q (w 0x128c2698281045d 0x14241fe84070812 0x1544289856f00b6 0xc341f584b90282) (w 0xef41e984d9075a 0xa409a8399097a 0x17dc01f81750102 0x1ea02dc1750102)) (q (w 0x140c3fd836902b6 0x1d7428c851f0aca 0x1e5437d407b8186 0xf1403d809d0972) (w 0x1f141a4830d053e 0x2041cc86a50752 0xfc3028029026a 0x1f9c205407b82ea))) (q (q (w 0x62061c3fb0546 0x223a00cc51b0a96 0x56e002858f0546 0x28426585af09a5) (w 0x12e426a815b0772 0x2843a486b482b7 0xd425184ef045a 0xe640ad812f080e)) (q (w 0x18141f5858f0972 0x5d409a83bd007e 0x30c447415b800a 0xeb404c809d0772) (w 0x163c1cc800502b6 0xef401f860507d6 0x5d402d813500f6 0x134c14b8552800b)))) (q (q (q (w 0xff420384090946 0x641d6830d09fe 0xfac25c8593000a 0x4d41cc807b077a) (w 0xfc30280810052 0x2042fb817500b6 0x14741d5400582ea 0xdcc2f540198732)) (q (w 0x5d401480810802 0x641e78005007e 0x100439885e88033 0xe641d580b30bf6) (w 0x2040148005007e 0xd5c2be402982ea 0xef41f584190c26 0x1401f81350052))) (q (q (w 0x2042fb81750032 0x1dc2f3400582ea 0x10cc19c4019800a 0xeac1d480b70616) (w 0x95a014c3991022 0xbda01fc1270246 0x1de0da805b8912 0xb6409084c50235)) (q (w 0xf0410987350912 0xb44244407b8572 0xbfa040c30105f6 0x20415682b30912) (w 0x17a401486428103 0x190c05b84328187 0x6208dc3990bd2 0x1c1c2f4412184ee)))))) (q (q (q (q (q (w 0x1ac19641358bf6 0x626220883482b7 0x8be14a829b0ab1 0xa8e32080bf0be5) (w 0x1384037807108e9 0x7d43cd42ad8206 0x1a6c0c7843b0702 0x104217fc1690886)) (q (w 0x854047430188ba 0x3f40818105050a 0x144074408f80da 0xdce23c88288693) (w 0x3fc03780f30335 0x17121dec2850206 0xf0631b86590b6a 0x10240e0853d027d))) (q (q (w 0x126c01384d309f2 0x33c44a82470496 0xf1600280bf01a2 0x66a1fec1491101) (w 0x214223ac2dd05b6 0x9e404044bd87f6 0x16e079805a89ab 0x96c25781490559)) (q (w 0x18e2156c2c504aa 0x138226cc12104f2 0x1042dc451390ee 0x172a28dc3b50a33) (w 0x56a28ec0c70192 0x9c045415b872a 0x1f603e80908a3f 0x66a290c231107d)))) (q (q (q (w 0x18ea293c2850ece 0x110c41f85538962 0x15be36786588adb 0x50c03a84af0d81) (w 0x96c0818255055a 0xe9c3a342ad8d22 0x11743ac871d0526 0x15fe05986eb0be6)) (q (w 0x16462e484430c75 0x5022d2c1691095 0x1a442df45a7830e 0x148408c80d70e2a) (w 0x10cc2848653006e 0x50405b80bd0462 0x641cc87290bd6 0x15fe25c857e8b53))) (q (q (w 0xadc07984890f25 0xadc12d80ff0246 0xe641d583cf0032 0x5dc2d285c88b5f) (w 0xb5c3c985bb03ea 0x3241fe82310b6a 0x6cc00c82b7018e 0x7d40bb45a58972)) (q (w 0xeac2d285ae82ef 0x1da2d2c5a90732 0x3640f5407781e6 0x3cc078819b0b7e) (w 0x1af434880ff0286 0x10ca2d7c60704b6 0x11ac4278653045a 0x134c0e981190996))))) (q (q (q (q (w 0xc342d782930e2a 0x12e41cc86eb0ca2 0x1cba08cc231079e 0x1c540cd822d8286) (w 0x9bc13482dd05b6 0x3242df816701b2 0x17ac1188119018e 0xeac0a085a50c0e)) (q (w 0x641cc85a9075a 0x9aa08cc4b90366 0x12d40b4863b0962 0x1dc07f446b85ae) (w 0xc5c221846a8b4b 0x2f408d85a70772 0x18e40a080190732 0x1692235c1190bd2))) (q (q (w 0x190a2d4c2f70432 0x63c320862f0882 0xee42ec845d002e 0x5943c780cd01ae) (w 0xa4c15584d30426 0x63e2da86030972 0x43401680a70bb1 0x16a410c80770202)) (q (w 0x16d416b818f05ee 0x11ac1d683ab079e 0xe6408c86030c72 0x12e40d983e70032) (w 0x1d2016c01909b2 0x3ec17b835b043e 0x51c03b81b50b4a 0xadc12d81230286)))) (q (q (q (w 0xf9415640758166 0x2cc03a8659058a 0x1de27a807a80eb 0x8c413680d70781) (w 0x48c0a181470d9a 0xf0203dc25b0d7a 0x8c422980d70cbe 0x1ec15c873f02ca)) (q (w 0x15aa08cc00500f7 0x51e3c986a503ea 0x48e09187cf0c45 0x114c0c680a70781) (w 0xaa439f848902ca 0x140918077028e 0x6401680750232 0x466162881c80eb))) (q (q (w 0x4320a3c1670ae1 0x51c2df80a70152 0x220436f814308ea 0x46416282310c0e) (w 0xf9c00c80750cb2 0x13d40404075805a 0x180c31c80818c92 0x1364016801900ea)) (q (w 0xcdc2e9402d8032 0x15fc05e84ff0aea 0x1a54020809904f6 0xed425c84ed06d6) (w 0x9ec03d40758732 0xb403a80b3000a 0x107c2cb40758032 0x1f7414184cb0946)))))))) (q (q (q (q (q (q (q (w 0x1ee25c84ed064e 0xed4276836b03e5 0xdac2c7807b0732 0xf441d683b509da) (w 0x12e434986a507a6 0x564268418d8732 0x1a54066868f0f1e 0x6413d812300ee)) (q (w 0x1d60168075031a 0x1af203bc4f509a9 0x9a419e81650e2a 0x1a4c34a82c9019a) (w 0x66a0c7c0b30ade 0x16fc0b280a90522 0x11d400a814704d2 0x181c44086df0286))) (q (q (w 0x33416281190462 0x63c0c686590d2a 0xb400c807509b2 0xed42ba85e0802b) (w 0x3440c381b309fe 0x1d61cc84b90d2a 0x2f403a80770c91 0x17a431c8603016e)) (q (w 0x1d40c6808080eb 0x54301863909b2 0x135a00ac019005a 0x8c432f402d88b6) (w 0xe9c18682f280eb 0x1422040c0050732 0x13a20c6c0b7017a 0xfa435280818102)))) (q (q (q (w 0x12e40d983990282 0x1ba43e2815e831f 0x63c05b80bd074e 0xe640a083eb07d2) (w 0x57e25c80150366 0x100c251809d0ac5 0xe9c37487c50df6 0x2762c784b9004a)) (q (w 0x16420f9c0750b95 0x10cc03a821f860e 0xe640f980b7017a 0x57c0f9426d862e) (w 0x50400c826d075a 0x36406b83990772 0x8c407427b8242 0x17d41fd840f0816))) (q (q (w 0x7b415240238be6 0x9b430c80f101fe 0x8c0c680370636 0xe6404e83a9079e) (w 0xfac1f483e7000a 0x5042a384b90366 0x48429086eb002a 0x1af4361426d8032)) (q (w 0x7b404b82a503e6 0x17d4186831b0a12 0x1bac11885e50be6 0x9b41d6815f0a42) (w 0xee40a083e70032 0x57e090827b0732 0x1a2a08cc1190bf5 0x9b629081f38d9e))))) (q (q (q (q (w 0x87e01b821f01ae 0x2dc1cc818d0866 0x1b3c342427b80ea 0xfec10f831e8507) (w 0x9ec2c683390eda 0x46403a8283017a 0xc5c1f583e90732 0xce210fc6eb0242)) (q (w 0xeb435283510102 0x2061cc83eb07d2 0x464040821f0031 0x541cc83b902be) (w 0x151c01140818032 0x141cc8141013a 0x540d983eb07d2 0x2f42d340238972))) (q (q (w 0x33429086eb0046 0x8e00c81210102 0x17cc2fa87e10979 0x96c07986b882bf) (w 0xfc0f682a501fe 0x15440af85a7061a 0x1a941d683cf0282 0xf9c00283990046)) (q (w 0x33429086eb0766 0x8e00c81210102 0x128c17582810ac1 0xfec2a484eb09ca) (w 0xa0c0f988170d52 0xecc002839901b6 0xeb20afc0cf0242 0x4640af86a50a62)))) (q (q (q (w 0x48437585210046 0x541cc8081019a 0x8e1f583e90032 0x11d413782a50459) (w 0x51c0b380d903da 0x179428e82310242 0xe640c783ac8103 0xc342af85de8233)) (q (w 0x116c222841a82bf 0x5241fe829309a6 0x74075811302be 0x12e40408119030e) (w 0xf3c1f382df0992 0x1a941a883390612 0x2cc1d683eb07d2 0xc6c2fa40818732))) (q (q (w 0xd4404084188233 0xeb41f583e90d4a 0x5401183990166 0x11fc27740238032) (w 0x6cc1cc809c8103 0xb141fe409d8972 0x11d20afc67f0d16 0x63e16288810286)) (q (w 0xb3436483370dc9 0x1f6c25c869301a6 0x1a541cc83b50082 0x139c0b0874281a7) (w 0x2f40c3421f859a 0x6cc06983d10672 0xeb404c83a90972 0x1482069c6950732)))))) (q (q (q (q (q (w 0x34a116c5f50242 0xe641da86af06d6 0x7cc325828281a7 0x2cc06686eb0a42) (w 0x48434a8399075a 0x5401180d30032 0x2641d386e483e7 0x128c05081fe84f7)) (q (w 0x1a941e8888f083e 0x6cc166836b04f6 0x1f6c25c86930d5e 0x1a541cc83b50082) (w 0x15e401440a1802a 0x9b4141831907f6 0x33428683990dd6 0xf1a0ffc0b30082))) (q (q (w 0x4840ff421f843e 0xe641da8025074e 0x26401283230d2a 0xed402087db0032) (w 0x28400a86950732 0x57a0ffc02303e6 0x12fc39c415f8a42 0x57c136c3190832)) (q (w 0xe8a0afc351061a 0x1424191858d0b5a 0xe641da80410fb6 0xed40af801884f7) (w 0xd4413d80cd0732 0x1a5405081ff0d4a 0x4840f980150046 0x484325862e82bf)))) (q (q (q (w 0x57c00180cf045a 0xe641da80cd0032 0x1a941a880230d2a 0x1ada011c1f303fe) (w 0xfe423c84a30976 0x110c18b863b0876 0x163c08d83b902d2 0x12e40d981410b4e)) (q (w 0x2dc1f583e90732 0x55a08dc5e9017a 0x6443d080950396 0x110c035839510ca) (w 0x196c2ea84b502d2 0x12340fa820f08f2 0x10641ab834d0ad6 0xe641d683a90236))) (q (q (w 0xfa40028625002a 0x219204ac02307d6 0x46e25a8853090e 0x3ac089855f0ba9) (w 0x1a9417983cf003a 0xe642648141013a 0x2542f483e705be 0x5400283e907d6)) (q (w 0x56c2ea409d8046 0xf4074811302b7 0xa4061888f0886 0xc5c2f483090616) (w 0xd4c32d848c8053 0x190437488530696 0xfac18b83b30052 0x8c002862507d2))))) (q (q (q (q (w 0x222432d4029802a 0xd4c320848d08f2 0xee428a830b0696 0xe6401283a70052) (w 0x2541f480050c4a 0x1a92014c0230bd2 0x25404e80290a62 0x1ea2014c3e907d6)) (q (w 0xdec3718357069a 0x16342d6820105e2 0x17a405e818d0646 0xeb41d480d30132) (w 0xed402087db0046 0x5401486950732 0x44c222815a812b 0x7418680eb0c82))) (q (q (w 0xed4184831704f6 0xe9c06786250732 0x87c19c409986a2 0x27627e854905e2) (w 0x5a4221855304e5 0x27418c8643096a 0x33418585ff0592 0x14bc076818d062e)) (q (w 0xeac020802509fe 0x18941da80a10132 0x33c1cc8005012a 0x1f6c34a80230bd2) (w 0xc4204ec0150052 0x160c04e83550b9e 0x2641d58025031a 0x25405085e9019e)))) (q (q (q (w 0xa434a83b50082 0x1401180150732 0x8e0e08244802b 0x96277848b05d1) (w 0xa74269828f006a 0xfac2c780298972 0x46204ac01507d2 0x33406b83b902d6)) (q (w 0xaac10981650da2 0x1ab42f582d70b52 0x2fc00385e5012a 0xe641e983ad0166) (w 0xf3c1f48015000a 0xa8c1fc876c812b 0x5a42218889086e 0x11e423d85f5096a))) (q (q (w 0x10641ab834d091a 0x8ec1cc83ad017e 0x2541f583e9002a 0x25600c83990752) (w 0x26623a87050335 0xb5c155805b0219 0x16e155805a813b 0x14c2050c1d705d1)) (q (w 0x52061c3eb07d2 0x12e40d9858f0052 0x52069c3e907d6 0x5dc17b40ed86fe) (w 0x1d6417f82930bea 0x17ac2e582d700d2 0x3b625c81b301da 0xc4400b84e90b95))))))) (q (q (q (q (q (q (w 0xee418b80d301da 0xe6406680d901ae 0x6cc2b2857b0612 0xe9c1f483eb0972) (w 0x3b614e840481a7 0x7b42f2809d0bd5 0x46623f848e813b 0x133c427815b83ae)) (q (w 0x167c1e282a10532 0xf9c069809d06fe 0x151c1d380ed0366 0x5404a84b90282) (w 0x3043a2409d800a 0xfa404e86a50df6 0x27600a809507d6 0x74c428811b0ca5))) (q (q (w 0xa641a2884f093e 0xf1406880270542 0x167c32883b30b4e 0x1407686ad06fe) (w 0x5042a88547002a 0x12e40d985650af6 0x9e404a83e907d6 0x4d42f540d3813a)) (q (w 0x9e406980bf074e 0x8ec26484b9013a 0x25204ec095002a 0xbfa061c09d0186) (w 0xee42e5831700d2 0x21d2069c0cd01ae 0x7b441f856d090e 0x6bc2fa816901a6)))) (q (q (q (w 0xfa400380370dd2 0x30404a830907d6 0x30c1cc88230d4a 0x17d2069c01507ce) (w 0x123423c847b1112 0xc2c1a583530546 0x8ec35280d3026b 0x540618823012a)) (q (w 0xe041b940d38732 0x23c196843b0b9a 0xee42e5831700d2 0x5a42f280cd01ae) (w 0xa1428941418886 0x12c413982dd08ea 0xb74418415f8956 0x57c31d8437090e))) (q (q (w 0x12d40b484430282 0xdc37481af0bea 0xc241f583e9000e 0x30405985e5012a) (w 0x1a9404e85fb07ca 0x208c00280d30d5a 0x541f380c30732 0x30c41186a5026a)) (q (w 0x25400a823b0732 0x13fc19b40078032 0xeb41d480b90182 0x1ec07682ce806f) (w 0x159c2c785410ae6 0x6cc1d383d1066e 0xdac01b81e10972 0xe641da80410d5e))))) (q (q (q (q (w 0x2e40608862806f 0x1b6c1d58857064e 0x1abc02081e1006e 0x12e43498695076a) (w 0x1c00a80050732 0x194c03b868a806f 0x186203dc169024a 0x146204ac127107e)) (q (w 0x1a541d683b5017e 0x27600380150732 0x3ac01382e30495 0x4e406784c70116) (w 0x1041a883a70732 0x1344100831e8173 0xd4436858b0b42 0xb3405c88150536))) (q (q (w 0x5400287db0c62 0xe641da804106a2 0xbc205cc0070d2a 0x194418686ef06c6) (w 0x17ac067865310a6 0xed40208317002a 0x156a061c6950732 0x66c23f84c1036e)) (q (w 0xb5427984f10bfe 0x9a404a82c905a2 0x9b403d80c304f2 0x1a540668351074e) (w 0x1c05c8399076a 0x92201bc09d006e 0x146c34a407b827e 0xe641d58823000e)))) (q (q (q (w 0x1e00c8015006e 0x5612381bf027d 0x2c200cc2c90a75 0x14843434037868e) (w 0x5842d9842901ae 0x1164191854d002e 0x113c226819f0342 0x1d204ac6450c66)) (q (w 0x1d604b85b30192 0xc6c34088530d0d 0x4f41dc87bb062e 0x2542a1800101a2) (w 0x1d4319819d08b2 0x13bc16481470bee 0x113422883990946 0x4840028633089e))) (q (q (w 0x1a1a03ac0070c8a 0x11340ac81690852 0x2fc2fb4095889e 0x60a04bc00700ea) (w 0xc6c0738721003a 0x1a1c06684270852 0x13bc164884b04d2 0x11340cf84510bee)) (q (w 0xeb43198095089e 0x89c002822b012e 0x1d422784510946 0xcca04bc0070732) (w 0x39c00e82f30b5a 0x109c25a8686813b 0x27406683b304e6 0x89c22684ef0592)))))) (q (q (q (q (q (w 0x2fc1d68823012a 0x9e432a88130bee 0x113c1cc84a3012e 0x114403a80050c66) (w 0x114427680070896 0x10da002c007089a 0x17c3d24007890e 0x1dac38d819a80bf)) (q (w 0x65c0f182c50466 0x118420840758326 0x25e23c8436812b 0x1d60a486d300e9) (w 0x17a04ec0ef0149 0x118c41e405f8436 0xf7c1f18012814b 0x123c1b3859a8027))) (q (q (w 0xd9c24740b1892a 0xb3405040b9892a 0x30e0fe81188143 0x14a2013c0270ef5) (w 0xeb2069c3d307a2 0x83c17740ed880e 0x46616e827281df 0x18ea090c1690236)) (q (w 0xa6c09f4135890e 0x66a09cc2470492 0x1bc409f413d842a 0x14b404e84fc8283) (w 0xeaa04ec05d0a1e 0x4820a4c3ad0a62 0xb842494121896a 0x1dec28f824a82bf)))) (q (q (q (w 0xc4c0fc84da82d7 0xc6c399417788de 0x6d417d418381a2 0xedc0668446831b) (w 0x67e02c80e6833b 0x68612582510bd9 0x1d7a0d7c22b0e2d 0x54c20b41b3857e)) (q (w 0x54420b41538826 0x1c21c41bf862a 0x72e03f8090800f 0x22a0c6c14f0319) (w 0xb5c26e408b8456 0x7ce2fe819a83c7 0xe1a0fcc22b0491 0x8820ffc54f0b32))) (q (q (w 0x72a0f3c09103ce 0xdd40cd83a500de 0x80623a82408397 0x2a407a84250195) (w 0x11cc0e381d10202 0x16408980ea8153 0x11c423a81f2838f 0x14c07441d189c2)) (q (w 0x8560e1848e83e7 0x124a08cc16f0231 0x7f4117421b89d6 0x8860968244843f) (w 0xc1208cc4b50231 0x1bcc14880af0796 0x112c05240af846e 0x62e225818a814b))))) (q (q (q (q (w 0x15aa116c3650e9d 0x2404742338f1a 0x74614281d0811f 0x73616283e50399) (w 0x90623a87710131 0x1c42128c38d07ed 0x12ac26f426d85c6 0xa061f582f084f7)) (q (w 0x18220d0c1330341 0xa0e06e824b0276 0xbb2148c0d1076d 0xec0b142a3806a) (w 0x132154c18102c7 0x85c16c404d80c2 0x5e4125421785fa 0x49413742ad85de))) (q (q (w 0x7dc1514125824e 0x161428282ad045e 0x5c4190804c8547 0x5bc1138272809b) (w 0xaf41598247036a 0x1932156c4b50526 0x15c002866f0546 0xa8e07580d1019e)) (q (w 0xd4175821f05d9 0x14151862a843f 0x141401a885e8547 0x8040db80eb00ae) (w 0xa8c31286450c72 0x33406780d1024a 0xa8e07284b504fa 0x19ac13784af03a1)))) (q (q (q (w 0x6040bf813302b2 0x8040d2820b07ca 0xace25a81250c9a 0xaca15ec1310e31) (w 0x33415180df000a 0xa8e002863d04fa 0x8ac35182810771 0xcc42242818942)) (q (w 0x3c4054807f0196 0x404081809101ea 0x802019c2c700de 0x1e82054c4b5024a) (w 0x35c2de806d03ce 0xf9401980a901b2 0x9f400285db072a 0xa8c0738059009e))) (q (q (w 0x41427d80908153 0x49607e810581ea 0x2a600280a90c55 0x79e1f8807f0221) (w 0x8061ee83e11089 0x684335843f02ed 0x80431a83ef108a 0x3342ed82d703ce)) (q (w 0x18ac07580e500b2 0x19aa0bbc4f5000a 0xbf423781f5111a 0x16f20d0c62b09c6) (w 0x68415680110012 0x18d41f78845009a 0xb5c27a81e70402 0x189c0d582228343))))))))) (q (q (q (q (q (q (q (q (w 0xafc22482fd10f6 0x37c16b81a107ca 0x13d4002863d019a 0x11e4192843481bf) (w 0x105420b845b091e 0x5e433583ff087e 0xa04124812b0266 0x5dc06f80e700ae)) (q (w 0x107431e862b0cf6 0x2a605484b5000a 0x2a406fc0050bdd 0x5de42481908153) (w 0x202a0d0c1fd0505 0xa0617780eb03ea 0xa02141c2070069 0x4423a4185830a))) (q (q (w 0x89c01985bd04e6 0x9242ed8395009a 0x141400b801b00aa 0xf9425a866f043e) (w 0xde40bb404d809e 0x1a7c124863b0256 0x5de0b482270962 0x61414d81690099)) (q (w 0x3ac06680cf01a2 0x1360b4800501ca 0x103c2068353109d 0x127c11e86d70102) (w 0x20943c441858936 0x155c23f80c310de 0x61434b818709fe 0x34406780dd052a)))) (q (q (q (w 0x6140d082e8830b 0xe5c080418581a2 0x216402f843b0206 0x13c23a81cb00de) (w 0xb6c335818501ce 0x9cc08c81210592 0x183425a81690cde 0x11c032830280bf)) (q (w 0x12c411c81770c76 0x12d42ed860d00be 0x18740c2861480bf 0x4d609a843680cb) (w 0x17e00283e500bd 0x18ec02380690605 0x49c258823902ee 0x1941424047896a))) (q (q (w 0x7d40c8804f01ce 0xa4c12582e90256 0x464090805f0592 0x11c25a816904e6) (w 0x644079813c808f 0x23c03680310202 0x176c30685bd10b2 0x4a40d581348063)) (q (w 0xc202fc169096a 0x35c06c83e502d2 0x10ec0f482848063 0x4ac1dc8191062e) (w 0xa4c123824b0942 0x334073804f0062 0x17c0b48005008e 0x1431e804d0226))))) (q (q (q (q (w 0xc4002864c8063 0x1b408240318152 0xbac14182ee808f 0x2a42218030809b) (w 0x9e40f180768063 0xc605484b50062 0x87c0268199045d 0x45202fc505009b)) (q (w 0x37a032c5690a6e 0x8a412340318062 0x10f4258884a811f 0x1a6418b84790592) (w 0x12d41db83bb023a 0x3ce1c688448153 0xa6c12581b905dd 0x384029805e8203))) (q (q (w 0x18d2082c0b50176 0x36c02f411587ce 0x17e05a80bb01a2 0xe5401982670a4d) (w 0x141402885db0067 0x2cc02780e1009a 0x19bc1f280b50176 0x1ac019404d8c1a)) (q (w 0x13407481130bb6 0x17c30683e50166 0xce01880050cde 0x213c41c834f091d) (w 0x2a416682cb09d6 0x90c096815905d2 0x82c082818102fe 0x17c019827d0c56)))) (q (q (q (w 0xc4002866f0c9a 0x10d421f82628067 0xd74422837706fa 0x9ec07f81030792) (w 0xafc1f28449006e 0xc40598005096a 0xc601984f50066 0x40c03680f10b79)) (q (w 0x3343bc403381fe 0x13606881f2806f 0xc601880050c79 0xbbc17582cb0ff5) (w 0xfa41cf83b680a3 0x1401885ee80bf 0x2a603c80908063 0xbb200fc01f027d))) (q (q (w 0x5ea074c2cd03ee 0x672082c18102c6 0x1caa08cc7390932 0x11ec412411d80ae) (w 0x2ec05a85088243 0x1d62228074824f 0x4a624e83b1084d 0x7042ce83410301)) (q (w 0xd3c11685c10ace 0x11ec41287550926 0x4f606c8272826b 0x14120b1c2070ea9) (w 0xeea0bbc0b50176 0x1c8a0c0c0d10636 0x119c3aa41858742 0x21b42a482070ace)))))) (q (q (q (q (q (w 0x8c3aa418782c2 0x4f2011c2070536 0x12d40f2413d82e2 0xeaa0b8c16904ee) (w 0x9e436841918dc2 0x1284115816a8333 0x18f4002863e82d7 0x68600285bc833b)) (q (w 0x4cc3e4845b0891 0x9d40d841ab8cda 0x13d40d941b189aa 0x9d415c818c8367) (w 0x7d409a418d8f9e 0x19bc20084c905fa 0xb2415f84d50c56 0x17bc336876909de))) (q (q (w 0x12dc27a818d0062 0x6ac33541358366 0x18f401884d50c56 0x183427a81350362) (w 0x9ac2528760826b 0x6d417c82230e02 0x8c415c84f5029e 0x48c13a842f0f9e)) (q (w 0x13d413a81cd0992 0x4d609a86688247 0x4d4002861100ed 0x2fc3da863e80ef) (w 0x48a0c6c0050166 0x3340cf412380ee 0xafc10b86270bba 0x19d423881b507ca)))) (q (q (q (w 0x18fc31686110bda 0x634091844908b6 0x4d403b80050be2 0x14422407789ea) (w 0xa5c42741238ffa 0xa841104135853e 0x67e002864e831b 0x11b20b8c18f02e1)) (q (w 0x21e20c7c55b0b86 0x1aac1f641ab86ae 0x6ce1ce83aa8363 0x72e2148809084d) (w 0x91a0e6c583061d 0x1a5a0f1c49b099a 0x184209dc13b0576 0x3400880090342))) (q (q (w 0xe7c1f482908013 0x2fc05a83d50a0a 0x39a0f2c5a10176 0x2f428241e98076) (w 0x7bc1d240b7816e 0x1ff20f7c439086a 0xd0c19d833f0342 0x11742f641a18012)) (q (w 0xd0c00287fc83e7 0x7de004833b067e 0x85e195847d0d5d 0x201a10fc0b509f9) (w 0x2a2110c3fb0bf2 0x6f4177406180c2 0x11f406941bd8386 0x1d540dc87c88387))))) (q (q (q (q (w 0x11ec04d41b988c2 0x14a414f82ce8137 0x13c435781e1064e 0x89e2c785770972) (w 0x87a11ec1f10749 0x126c0c6421f8176 0xe44030418d8dfe 0x87416983f28487)) (q (w 0x123c0ac8096843b 0x74187409782fe 0xf6c19883d684c7 0x12d419084c284f7) (w 0x97411e84368503 0x8c425a80af04aa 0x954130850a8507 0x7c413942618462))) (q (q (w 0x12e25a816f0096 0x9cc1bc82870505 0x8c41ff84b50c52 0x7c605680ab095a) (w 0x8c4143825d04a9 0x10541ac847684bb 0xac41268283882e 0x69c1ff80af0eee)) (q (w 0x10da056c0ad095a 0x2ac056825d03e2 0x1a055c3ff096a 0x2b60d684b507fe) (w 0x29c3bb824f0505 0xa2414580ad04c2 0x2ac259828d098a 0x8c41ff84b5034e)))) (q (q (q (w 0x73c06382588157 0x5bc0cd814f082a 0x2ac008823107fe 0x29c11e8272815b) (w 0x10dc31483790462 0x29e25a83ff015a 0x53c20a81cf04b1 0x66c06b804a815b)) (q (w 0x4405580a7015a 0xa02008c23107fe 0xcfc0f7404b87fe 0xffc25a804b0606) (w 0x241ff81bf0022 0xfbc0854011887e 0x12d409e404b81ea 0xabc0a78798814f))) (q (q (w 0x3240d040ab836a 0x142f840ad818e 0x9440940af8bde 0x682012c29d0972) (w 0x96c0a88255046a 0x1a4c0f086ae827b 0x5be16a819882a3 0x63a055c2d50155)) (q (w 0x2d40fc418f8896 0x69e3ec82268333 0x6b61ef83ef07ed 0x40a005c00b0341) (w 0x1932081c3e5058a 0xc5420b419f833e 0x1c412141bf887e 0x15c05e80e6839f))))))) (q (q (q (q (q (q (w 0x7c6002866c83df 0x6c20fcc18f0919 0x7c433b42278786 0xd9c1b286ae83e3) (w 0x76c0f0842c846b 0x8f607a83cc83b7 0x672121c86d0e85 0xd44385424d855e)) (q (w 0x3162aa80c4849f 0x14a212cc0050cd5 0x1a4c277836f0102 0x97615b819c84b7) (w 0x98633e80050ce5 0x68211ec3ef0479 0x9d40ce42738472 0xa0e115832884eb))) (q (q (w 0xa8436e81c10495 0x96612c8674850b 0x142143c2950d39 0x21aa028c0e9045e) (w 0x204a144c247016a 0xa7c2ad428b8936 0xa2e1458246851b 0x1e2a148c2d70ae1)) (q (w 0xa3c11242a38192 0xf7c007800a844b 0x6c2005c3e30026 0xa940ce4013897e) (w 0xab623e80a4854b 0x53e0a782b504a5 0x18b2157c6df0339 0x3b438b42b1800a)))) (q (q (q (w 0x3b605f849f093a 0x124a159c29d0e59 0xa2215ac47f03ae 0xa3c14c82290f5a) (w 0x86c17642b78972 0x152410f82468437 0x21b40b0819d0536 0x46424d82cd04ee)) (q (w 0x60439c84d10d96 0xc20b0c7db02ea 0x5840f8817182e2 0x18343378077033e) (w 0x1baa0c0c0af000a 0x6e4121421f8546 0x51c10f866b0487 0x9dc0ba82c9059a))) (q (q (w 0x80401687c8828f 0x22041c5812b0286 0x1d416284850cd6 0x176c1ca806b04ce) (w 0x67c336860d0cba 0xc5c13b800500ee 0xf9c33781470136 0x19b43b481831132)) (q (w 0xb603b819f000a 0x19ac34b809d01cd 0x99c1de81d10166 0x176c1f2839500d6) (w 0x19741d9849b096e 0x14306809b0d42 0x60c44c83e902ea 0x90a03ac47b0252))))) (q (q (q (q (w 0xd3c3aa409d88f6 0xb84171821b0167 0x127c0118289109e 0xb3404e81870852) (w 0xb444c819d00ea 0x6040c183eb07d2 0x19b40ba866f08f6 0x8e002860d02e2)) (q (w 0x1f240c1813310d9 0x21cc144402d8e86 0x5dc30f407590da 0x1d5203ac18300ea) (w 0xb401a807505c2 0xb633782cd0596 0x62c1a7815f00e9 0xd441283eb109e))) (q (q (w 0x9f203ac2cd0596 0xb403a811902c2 0xb6337823b05be 0x13fc41284670b25) (w 0xedc1dc83690636 0x128411580bb01b6 0x6f40e082450496 0x1d60b1829b0cde)) (q (w 0x1d4233822d00c9 0x1da40b18493104a 0x19bc01882ef0cda 0x19a4103829b0476) (w 0x2cc2104065810a 0x8c315820b1072 0x226424b80af0852 0x19b43b4809b0d42)))) (q (q (q (w 0x19bc11d80650062 0x18405640238cd2 0xb7423a83bd00de 0x3ca03ac3e50c1a) (w 0x2b401940858726 0x79c02581228067 0xe540e7807501b2 0x674162803300f2)) (q (w 0xb4011403387ca 0xc43368769104a 0x193403280af0cd2 0x8ec1f283f709ea) (w 0x462011c3950066 0x19b40c0807704fa 0x8c1f386690062 0x672011c0330476))) (q (q (w 0x50c0ce402d8582 0x12e129819c8067 0x672032c2570339 0x9c40ce4075829a) (w 0x27612a819c8137 0x32a059c6a70339 0x3240ce40cb8476 0x31e063819c8193)) (q (w 0x67206dc2770339 0x8ec13e40f38462 0x4a611d81568233 0x6720a1c2c50339) (w 0x1b3c0ce41478586 0x55e386819c829b 0x6720afc6f90339 0x7240ce41618eca)))))) (q (q (q (q (q (w 0x5c60f5819c82c7 0x6720bbc7730339 0x1e4c0ce41818f6e 0x62e413819c830f) (w 0x6720dec7770339 0xff40ce41c18d8a 0x74635e819c8393 0x67201fc03f0339)) (q (w 0x8ec0a941eb8e62 0x80637a819c82a7 0x672018c23b0061 0x2b40ce40ab8156) (w 0x4f609e819c815b 0x672008c0110339 0xa8c0ce41038206 0x53e0a7819c840f))) (q (q (w 0x67618686d90d2d 0x6c1d684a10e2d 0xffc0df401d803a 0x6241ff843f02a6) (w 0x1c240ad822482a7 0x181425c845d10fa 0x98433486790313 0x9c12541bf80ee)) (q (w 0x149406a40278182 0x1adc1b783c307da 0xf8c039421b8d26 0x3c407a87fd0196) (w 0xfb4086809906c2 0x78435783e70786 0x14ac0d185b703a6 0x86c16480d50a46)))) (q (q (q (w 0x19e401382930532 0x1dc13080cd0c22 0x3040008003002e 0x6c40d340178cd2) (w 0xf4c374889500e7 0xe6c3a2409987a2 0x26437d83af0756 0x1c42ee4099817e)) (q (w 0xc4c106845b06be 0x7cc33a821710fa 0x5bc02d40cb8972 0xe3c065862d04f2) (w 0xb2408680f50ffa 0x2c35786b707ce 0x334308836108fa 0x19a405f807704c2))) (q (q (w 0x19e40df809880b7 0x5c03b82610cd2 0x224c2f8401780b6 0x19d42228195009e) (w 0x5bc0b281bf019a 0x187a02dc6690426 0x2fc00b889300a6 0xaac0e982930cf2)) (q (w 0x92a04cc6110cd2 0x17c405f8099025a 0xaac149805b0c5a 0x262065c6110cd2) (w 0x2fc39681e3051e 0x32c13c85f10c5a 0x1dc13086690526 0x14c00b88928133))))) (q (q (q (q (w 0x91c125816b025a 0x2c2065c669017e 0x2c61e883d3099e 0xe743598499049d) (w 0x13fa07ac3ab075e 0x2c41018179035e 0x7bc029805901ea 0xa6415080171126)) (q (w 0x98433c81f30196 0x5e33480bf00ee 0x6c417b81f5042d 0x201422b83c30592) (w 0x46c33b847b1032 0x16c0df84b90cea 0x2fc00b862d04f2 0x1dc13086690cf2))) (q (q (w 0x171a00bc5f10132 0x1e1a02dc0d901ae 0x9a4025862d03ea 0x184405581c905ee) (w 0x7b4126827501e6 0x20643a183e70cea 0x6f40ac867708f6 0x98430882d704d2)) (q (w 0x26600b827500ee 0x7d4247847d00e5 0x1c243028679030e 0x98400b845d04ba) (w 0x117436e866900ee 0x16a039c07704c2 0x26403986750316 0x5e00b80f304ea)))) (q (q (q (w 0x5cc13f81d708a9 0x1adc36e887d091e 0x1ce25c84570d5e 0xa3204cc0670121) (w 0x3c40d040b1852e 0x67c03b82608197 0x192086c2cd01eb 0x4b430740658952)) (q (w 0x4b614e828a8237 0x18aa0b2c05701d5 0x10c436416b8562 0x5be14a808e8087) (w 0x14020b9c2cd0ce1 0x1192049c0bf0126 0x6720bcc1d703aa 0xfc412840c18182))) (q (q (w 0x67601185da8317 0x1420d3c5090399 0x213a028c11d0a0a 0x206422b8899059a) (w 0x12e437f847b100a 0x12041f5836c823b 0x7240b541af846a 0x354001805c837b)) (q (w 0x65e0cb816a80bb 0x2020c9c19302d5 0xd3c009410d821a 0x6fe1a7818e8027) (w 0x72609982a90dcd 0x7362ee80050bb5 0x214036802b00f9 0x1408985bd0bb6)))))))) (q (q (q (q (q (q (w 0x1f606b80d901be 0xac01781250399 0x1f42f885c70226 0x5ea015c0d901ae) (w 0xf9c0ac869305ca 0x1b440f6826902d6 0x1f430b802a80fb 0xa4c152812b08ea)) (q (w 0x1940b1803f04c2 0x8f4079814d03a2 0x81a015c4a7094a 0xfe06c805b000a) (w 0x2a2032c1f7040d 0x42400780f70726 0x8f4132804503ce 0x3e03c84a7094a))) (q (q (w 0x1bc03ec39500c1 0x734007826908ea 0x194057800d0226 0xac06480c7007e) (w 0x3643b780a8801b 0xb403780b30b7a 0x3ea007c0f300ea 0xae0368161008e)) (q (w 0xae01582930eb1 0x81c2de81770cd6 0x11d404d80d901ae 0x8c13084b9001e) (w 0x26a007c0f30c1a 0x98423a84b90056 0x5dc0af80750cea 0xae30880f30192)))) (q (q (q (w 0x7042e380450151 0x5c423a82a500de 0xac02d809b04de 0x3cc00780050c22) (w 0x44c00681cd072a 0x1f4056400d815e 0x44c0e683bd00de 0x3e0d283e5015e)) (q (w 0x143fe846f0f85 0x8c23d83e707de 0xf940e681e70482 0x7c406c814308ea) (w 0x8e0798475014e 0x1e408480f700f9 0x36401181eb039a 0xbc065402388ea))) (q (q (w 0x2b4081818101fe 0x3c01183e50286 0x2bc089800d01b6 0x97c085400f8012) (w 0x19c19f4023821e 0x3c407c809100c2 0xfc403f818b0046 0x26419d4023872a)) (q (w 0x2b407e80f1020e 0x48c1fb8071039e 0xe540d680230016 0x3c00684f70012) (w 0x2bc08981cd05be 0x36002866e8017 0xab2007c1d902f1 0x12e4050402388fe))))) (q (q (q (q (w 0xb618c81ae8057 0x5aa00ec0bd0039 0x5140b5402f8432 0xce019816a807f) (w 0x5aa022c21302d5 0x11140b540478882 0x186221816a80b7 0x5aa032c27902d5)) (q (w 0x18c0b5406780d6 0x1ae06d816a80c7 0x5aa036c16902d5 0x1a40b5406f8296) (w 0x1c60b3816a80d3 0x55203ac19502d5 0x5d4111407982ea 0x1fe0ba811880fb))) (q (q (w 0x1b72042c44b04b5 0x9a2048c2a10236 0x14e204cc06d00ca 0x134028409b850a) (w 0x39c00d824880a3 0x128404540a18176 0xeb41a883108117 0x212c01f81b4814f)) (q (w 0x224a01fc0650326 0x141201dc7e10076 0x1e42054c0b70366 0x19413540b38036) (w 0x2f601881f0816f 0x39a063c7ef034d 0xfa01ec03d0082 0x114094819b046e)))) (q (q (q (w 0x1b403a8193005e 0x774373403f80c2 0x23a020c1fb1036 0xda41db40758532) (w 0xcc0ab408f8772 0x186a019c06b028e 0xc441fa40c98376 0x35e1df87968197)) (q (w 0x36e188817d027d 0xe1a078c30b0e6d 0x2b409e40f78172 0x2c37b40ad84ba) (w 0x1eca07cc18d053e 0x1bc0cb40fb8532 0x14a202dc06900b6 0x13ca037c87910b6))) (q (q (w 0x70a07ec4ed04da 0x240cd40ff88fe 0x41e00481b48207 0x2aa084c00908e9) (w 0x2410e40ab8012 0x26004803e8217 0x1aba01fc1e50b2d 0x9ca087c47d07d6)) (q (w 0xb54022877500b6 0x1841ff8281000e 0x14e2003c4b500da 0x16e1f4869302a2) (w 0xffc0368047086d 0x46602a8504808f 0x46e17582050069 0x163a017c02f0205)))))) (q (q (q (q (q (w 0x18c0d04103897e 0xac30f406980d2 0x4960dd82148247 0x202023c4b5008d) (w 0x1a6208fc1fb023e 0xebc17182e70466 0x4a605f8895075a 0x92a03bc0770c9d)) (q (w 0x10a209ec69d0282 0x19f2021c4270086 0xaf427f407780ee 0x11401741418a96) (w 0xb5c13582f7046e 0xa4c3d7402f80ca 0xa140ed8538808b 0x7920a2c075100a))) (q (q (w 0x24436e803506ae 0x9614e80250db6 0x2460d481ab01f5 0x12520a3c19d0ce5) (w 0x2ca07bc18f01ee 0xe4123824b0456 0x52e06a80a08167 0x9220a6c03901d5)) (q (w 0x53407241558fca 0x394075805d029b 0x11e023867480bb 0x9ec1c283c70b1d) (w 0x128c0aa80ed092a 0x28c04f84eb09ce 0x354107865d0456 0x11f4283851100ba)))) (q (q (q (w 0x7c4023814d01ca 0x1e7c125409f88f2 0x12fc27882e305ca 0x3c42c78387044e) (w 0x11c334812901da 0x11e423e809f0226 0xe0c081409f83e2 0x124c09c845f02aa)) (q (w 0x15411580a3091e 0x144402e80d5041e 0x53407580e50a0e 0xd940fc40558a82) (w 0x51c1e183ed065e 0xcac173819080bb 0x3c41e1858f07b2 0x3f402e814701da))) (q (q (w 0x16dc04f80550226 0x15642ab85a30b5a 0x19a202ac16f0ab6 0x15602a805d817e) (w 0x20204fc0030295 0xb34249832b0026 0x7f4061847f02e6 0x19e403b80550027)) (q (w 0x15405e826080ab 0x2f6089819c80ab 0x2205bc107016d 0x2dc003823900d2) (w 0x12d4036864f00ca 0x19d409581528013 0x1dec06e824b0612 0x2414d8669017e))))) (q (q (q (w 0x7c402a8031036e 0xb8c0a6400984c2 0xe7434c824709fe 0xcc41f681490942) (w 0x41407b8131065e 0x16642d5854b0392 0x82c00985590aae 0x16140b781c70cf2)) (q (w 0x7c401880768027 0x19a405f801280ab 0x7c4018800900aa 0x3433c400984c2) (w 0xc6117811a8027 0x2fc04580150e2d 0x2a405180a6802b 0x14f42a284f90b02))) (q (q (w 0x1df200ac0bf002a 0xee05f803d0076 0x11ec0ae84650219 0x2144240831c80ab) (w 0x28424f80698086 0x141c001800101aa 0x68c2a485590b16 0x10aa03bc67902de)) (w 0x22e01e873d03d2 0x4e424f822b0a0a 0x1564281853d00ee 0x3bc16f0cf2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,712789),(3,1040457420957483048),(4,68176566460441),(5,4362502177),(6,876631),(7,6912614447),(8,15504023604),(9,107),(10,247613699486277895393533542404),(11,1581142),(12,869298094524063793),(14,382835107062423557),(15,10773348923201055662093),(17,563010983632257082),(18,2535563670041322195672773733556232),(19,46733271146501),(20,1819522976048488501),(21,68723839303727),(22,68726389661775),(23,1107991623823048744),(24,1000287590675122495445029560337),(25,139099831173160),(26,1819512527936544812),(27,101159297933335),(29,3800484189479333208071),(30,39034340671495),(31,2069053397504672981012334086660117),(32,563005482315669545),(33,272378848977474111987511558184),(34,138553767469140),(35,1071983711618777128),(37,846777896962129972),(38,391835709717291015),(40,262469584863392679367792599058),(42,68176633520169),(45,37782842982576187276476460),(46,47282556968981),(47,6107619350),(48,15638257704),(49,9195020328),(50,12953526312),(51,9731907624),(52,443777057743939315271595238048691837534214),(53,12415565864),(54,15503515688),(55,20771337592411894982801661379792486446),(56,11208286248),(57,68726859595882),(58,68723436593172),(59,17115838899636490787895117220988264468),(60,1026915284114505769),(61,722987208043732522256977526788),(62,797232803100098601),(63,105565531840553),(64,8187789359),(66,309521886080638888735358271532),(68,5476443726140886613743508215889926),(69,463924639366807559),(71,47834259382294),(72,37782842978070939321196597),(73,4612176957519572533273),(74,55529900974116),(75,609136625549358378688950116360),(76,1040437629546577960),(77,309517048717031856498652069908),(78,846777896961998900),(79,84023517541915675404058629),(80,238718269719232517),(82,4612176960270029504558),(85,125907034955828),(86,1031430429889052724),(87,24),(88,15089999660526313381934),(89,3173110225794286911497),(92,7248404528),(94,1139456889575448601),(96,55531041890309),(98,25389360857959355314749446),(99,2048731366867555096260305450319878),(100,5369208877),(101,97927603525213386760093700),(105,309517049787042102961060036652),(107,53882311630898),(109,30225949706237499448532996),(110,454899300049461268),(111,712728),(116,35737282355232),(119,35738154696721),(121,1466420),(122,1015872),(123,6815196666182653693454554388332560),(124,68723839180841),(125,68725651234869),(127,37783027517574218726719532),(128,292763115857379348),(130,10847144908894574551076),(132,1564844),(133,869292044929081486),(135,8389320783),(138,140752253493343),(140,14941975299592166645766),(142,563008234450509889),(143,67073363746824),(144,6912958551),(145,2535563663392045720353226518331398),(146,7382474797),(147,1842001386330562566),(150,563009331411722260),(154,309517049860838085356111241262),(157,486444288650149893),(158,144296340648578605091952771336820838531076),(159,10773348923201055662084),(160,119989650971256303785148422),(161,16980090932),(162,37782843036610036956045332),(166,17593863929863),(167,8449478081654073696308),(168,8389378095),(171,103366442385460),(173,8188166191),(175,139100570034228),(178,184665178586120197),(183,35738087759892),(193,495452589698260999),(194,51682885181459),(195,106115489988660),(196,563008234316275765),(204,29139474259987),(206,16979230736),(207,1572928),(208,9798992004),(209,1769972931565568044),(212,68726724976693),(216,3911137635074820390988),(220,6913040429),(222,125906698272808),(223,37480722248666069948809260),(227,292756517445337105),(229,12027772588649064611918),(235,8187682863),(248,1884262),(249,563005482315620372),(255,1328606425530335248),(256,139100570148916),(267,8389255216),(272,463926291318824992),(275,32040039488517980377677844),(282,8389271631),(300,1867876),(302,12953559092),(304,2064508),(305,1459212463857246217),(314,12953526324),(321,549493036447866899),(322,68723033874452),(323,382841706414252057),(327,68727664451629),(328,106115221471367),(339,37480611392548597437677612),(343,846777896961876020),(345,563000535318700052),(346,8187936815),(347,4611951759945145458694),(378,7181180969),(384,68726255288356),(412,1837526928123871308),(420,144128933447737351),(440,68726725025851),(442,16040730798),(452,563017030409134125),(466,16040706222),(481,52232909922324),(529,105561505751093),(536,32040297616812779986280454),(555,68727664918605),(564,68726255394893),(579,16040648878),(639,218254266122244),(640,414377898519330841),(641,1751958533056086060),(642,222652312633348),(644,224851335888900),(651,3318031),(661,3350807),(668,3910998008641085620268),(671,3219749),(672,3252517),(683,1783483730447679532),(684,1819512527466643500),(685,1842030525603495980),(696,104465954029703),(702,59378997141545),(704,3318085),(706,292763115857453076),(708,3252551),(709,3318087),(713,1783483732595425356),(714,224307217989731),(716,3318097),(717,3911115112128344326160),(720,3318109),(764,56631426015279),(817,22542404493329),(818,463926291520200745),(819,563005482785480745),(829,391835709247488007),(841,8389378110),(855,8389509214),(856,463893304023654407),(859,8389509182),(868,3252503),(874,47833453633555),(877,8389361724),(878,8389492796),(891,35738154770464),(893,8389492828),(911,8389435484),(938,7248601136),(948,15435948116),(957,382843355748802580),(966,876592),(968,387322213545590788),(982,8389435452),(989,7181475876),(995,382828510462550021),(996,59380540940324),(998,1459212464192790532),(1000,55531578957860),(1015,454889953395154949),(1016,81915763957782),(1023,68725315878991),(1026,8389451838),(1036,8389451870),(1046,563005483121025065),(1053,8389255239),(1061,1040435979876712614),(1063,32040039493016630860300332),(1076,1475820599486753849348),(1080,32039854985043494433767428),(1084,3911128627875431432268),(1086,8188166223),(1090,454917444138770437),(1100,7382507579)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690512 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x22c3c8886901cd 0x92c24f822b026e 0x40414d8113048e 0x162c034407780ee) (w 0x1a60d185490ab2 0x72c1f685890b61 0x125c25f842706d2 0x120c16684ef09e6)) (q (w 0xec06e80688117 0x1a6143807707f6 0x3ac0a680cf0231 0x3441a4407781ca) (w 0x1dc05d80b50a0a 0x19a40ce80bd0062 0xbb2018c01301ea 0xc400782cd017a))) (q (q (w 0x22c034400f81ea 0x4c0078005017e 0x52007c00901ea 0x394075801d0072) (w 0xd3c07b4015817e 0x82c23d87550926 0xec0cc85048063 0xee09983fb110a)) (q (w 0x38c0bf803705d9 0xc402c81130412 0x16140b785590b32 0xde07a80550026) (w 0x2d433480bd00a1 0xde07a8013006e 0x1f241a9820b018d 0x4cc33286b10332)))) (q (q (q (w 0xc201bc0f5006e 0x71c2ac85990076 0xdc05f82870b0a 0x3c03f80550026) (w 0x98400480f505be 0x3e03a809a8013 0x21f40ad80d30cd1 0xa1425c80b3099e)) (q (w 0x3940048039056e 0x54334403181d6 0x5600480310e3e 0x1244046801f0125) (w 0x77c1e183ed046a 0x11fc04081170d5e 0x68c2db853503ae 0x148c29586c90a7e))) (q (q (w 0x30400e80e701aa 0xa1425c80030002 0xf4c1d7400380ea 0xd8419682270612) (w 0x74c24383a506ea 0x11e435b86af001e 0x44200ec061008e 0xf9c1b081d30106)) (q (w 0x1abc0d882c9001e 0xf4407f83d30d6e 0x18c0338075050a 0x7e33b8189003a) (w 0x14041d7846301b5 0x39c066801f0df6 0xc0c4801d009e 0x2414286770cd2))))) (q (q (q (q (w 0x4fa001c05d002a 0x92429f852b013e 0xc7424f85870b1a 0x3c41d803d0bf2) (w 0x11744028285028a 0x2402e847b00e6 0x26433640038006 0x4fc00d80e7019a)) (q (w 0x2142c982c90a82 0x128423187ff0972 0xa14123824b0dba 0x12d4017401580ea) (w 0x33c27f401b80da 0x1dc04380e701a2 0x11a42ae84950422 0x21e42ac85570a06))) (q (q (w 0x1c7c09d887d02b6 0x12e403a828508ba 0xa4c00d866c803b 0x1d402d801d002a) (w 0x560cf8005050a 0x19400d80070089 0x2fc264866d0c9a 0x1e0048003002a)) (q (w 0xecc24f80a100f5 0x49c2ad81450bf2 0x164c19c82b70a82 0x1cc22b818308ba) (w 0x48423d8819051e 0x1c01684b9100a 0xe00980090006 0x17c1da80d1063d)))) (q (q (q (w 0x1e19a83e9073e 0xf5405f80270279 0x118c2c585a1000e 0x1eb436e8029051e) (w 0xa7425c802b0db6 0x472003c2df0846 0xc00382df0846 0x4e02e80078012)) (q (w 0x92c204802b0279 0xa1433c812d0ef6 0x1c334829d004e 0xe00480030026) (w 0xac069820b042d 0xacc142867902de 0x1e334829d017e 0x1c009c0170c9d))) (q (q (w 0x48a003c0090006 0x15c0a04015853a 0x20142ca82830a0a 0x3c2ac855b0aae) (w 0xa3c33d801500ea 0x115c2cd400f8972 0x11fc15a83eb00b2 0x16c0078151023e)) (q (w 0xa3c33d8075002a 0x1ba007c1f30972 0x8fc3e8887d00b6 0x10422e871f0532) (w 0x1441686670266 0x9200ac4b9051e 0x5e14e86f701c2 0x10fc08b820d012d)))))) (q (q (q (q (q (w 0x14c02684b507fe 0x14cc27f87690046 0x14e428185570d6e 0x76002866f00b6) (w 0x118c090803f01ad 0x8a407d81a90122 0x21c200fc10f000a 0x47c23f805308ae)) (q (w 0x5c00f805b003a 0x2ec05a80150cd6 0xa3c002866f001e 0xc003810f0972) (w 0x314001c0af0012 0x26001825c800f 0x272007c0030095 0xc13a40158006))) (q (q (w 0x7600180f2802f 0x55a00fc0030285 0xc0af40238006 0x9e00182a6804b) (w 0xaba014c003030d 0xc100402b8006 0xbe00180aa805b 0x53a008c0030021)) (q (w 0xc00540318006 0xde001806a8017 0xca01cc0030379 0xc05640338006) (w 0xee00f80388007 0x19b4334866f0239 0xee01d86730022 0x7e01c801f04c1)))) (q (q (q (w 0x177435783cf0229 0x13dc077847b0db6 0xa4c008800503e2 0xec00582df0072) (w 0x67a00fc01f0992 0x7e00f80390012 0x124c3aa8125037d 0x100437b80e91132)) (q (w 0x11ec00f820b0016 0x2943e380ca8073 0x1cc10b858108c6 0x3e414b82cd006a) (w 0xbbc176847b0072 0x17c433486790cee 0x82c00580110802 0x47401c403b803e))) (q (q (w 0xec008866f0cda 0x460cf803b000a 0x5b4024810b00f9 0xc17b829101b2) (w 0xc4017801f0012 0xe0088017003a 0x2601680250341 0x15c2008c1c500f1)) (q (w 0x424004803700e2 0x2601b82610066 0xc7a00fc00304b1 0x33c1d086d5011e) (w 0x1c0b24025809a 0x10c42c6802509fe 0x1e026855b0aae 0x10a012c12f0129))))) (q (q (q (q (w 0xfec11081b91132 0x1fc400a402d88f6 0xb2406682eb0526 0x12d4036884b04de) (w 0x19d42f8802d0cee 0xdc005801d0cf2 0x6e401340158006 0xb2c07482ef0cf2)) (q (w 0x54105867505da 0x9a016c0030016 0xbb416580e90cf2 0x54105800b05de) (w 0x2e41a581fe804f 0x940648663020a 0xb4013812f08c2 0x2c2f882ef01d2))) (q (q (w 0xc33a80150416 0x1bec07f8668802b 0x12e41c4867900e6 0x5433a845d06e2) (w 0x92009c0130006 0x14242ab85830f9a 0x123c275818509fe 0x3a400680050afa)) (q (w 0x1343f786f704fe 0x2c10582ed01be 0x560048013003e 0xd442781850a09) (w 0x13400a846108be 0xbb413f80df0fde 0x2c074820b0dee 0x24009801f001a)))) (q (q (q (w 0x84044400981ea 0xe1c18782630002 0x145c34982e1092a 0x156409a85830b46) (w 0xc043dd87d10162 0x56c14f8297000a 0x4c004845d0972 0x409580228003)) (q (w 0x1bec36e887d0526 0x12e401b801f08ba 0x17ba000c00b0012 0x3a417a811d000e) (w 0x82c07c82ef052e 0x4c002800b0002 0x19400c40018012 0x113432a878d09de))) (q (w 0x7c2002c0090972 0x1cc23d819f0036 0x117436e8293000a 0x160008009003e) (w 0xac00780110051 0x67c0018017003a 0x7c3d682930002 0x9000a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h14 h15 h28 h33 h44 h52 h56 h58 h59 h63 h64 h78 h79 h91 h100 h108 h112 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u112 (R u108 (R u100 Z2254 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2260 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2266 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2267 100) 108) 112)
  have u48 := (R u112 Z2435 112)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690512 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1194,Z2541,Z3983⟩,⟨(R u79 Z343 79),(R u21 Z1452 21),(R u63 Z2823 63),Z4142⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1658 u80 80),Z3322,(R (R u78 Z721 78) u80 80)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2011,Z3639,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z42 1),(R Z1230 u120 120),Z2607,Z4013⟩,⟨(R u1 Z420 1),Z1518,(R u57 Z2928 57),(R u1 Z420 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1801 100),Z3420,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1057 21),(R u57 Z2080 57),Z3694,(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1296,Z2677,Z4042⟩,⟨Z479,(R u78 Z1543 78),(R u63 (R u57 Z3118 57) 63),Z479⟩,⟨Z908,(R u101 Z1896 101),Z3491,Z908⟩,⟨(R u21 Z1083 21),(R u37 Z2284 37),Z3816,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z174 100),(R u91 Z1375 91),(R u56 Z2766 56),Z4090⟩,⟨Z576,Z1608,(R Z3209 u122 122),Z576⟩,⟨(R Z957 u27 27),Z1958,Z3555,(R Z957 u27 27)⟩,⟨(R u21 Z1144 21),(R u112 Z2369 112),Z3913,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1199,Z2560,Z3990⟩,⟨(R Z374 u136 136),(R u85 Z1482 85),(R u56 Z2862 56),Z4149⟩,⟨(R (R u79 Z771 79) u80 80),Z1712,Z3327,(R (R u79 Z771 79) u80 80)⟩,⟨Z1032,(R u112 (R u100 Z2042 100) 112),Z3645,Z1032⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1242 57),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4021⟩,⟨(R u65 Z437 65),Z1527,(R u121 Z2938 121),(R u65 Z437 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 (R u100 Z1858 100) 108),Z3428,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1064 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3746,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2700,Z4048⟩,⟨(R u78 Z502 78),Z1553,Z3158,(R u78 Z502 78)⟩,⟨Z924,Z1905,Z3500,Z924⟩,⟨(R u85 Z1107 85),(R u101 Z2317 101),Z3866,(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u91 Z1388 91),Z2770,(R (R Z4114 u106 106) u107 107)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u63 Z3227 63),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z971 91),(R u37 Z1969 37),Z3561,(R u91 Z971 91)⟩,⟨(R u85 Z1159 85),(R u63 Z2394 63),(R Z3923 u76 76),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1203,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3998 u107 107)⟩,⟨(R Z401 u80 80),Z1496,(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z401 u80 80)⟩,⟨(R (R u79 Z775 79) u80 80),(R (R Z1735 u33 33) u36 36),Z3357,(R (R u79 Z775 79) u80 80)⟩,⟨Z1038,(R u100 Z2050 100),Z3663,Z1038⟩⟩,⟨⟨(R u65 Z69 65),(R u121 (R u91 Z1265 91) 121),Z2626,Z4027⟩,⟨Z455,Z1533,(R u121 Z2943 121),Z455⟩,⟨Z897,(R u37 Z1875 37),Z3447,Z897⟩,⟨(R u85 Z1069 85),Z2181,Z3753,(R u85 Z1069 85)⟩⟩,⟨⟨Z146,Z1331,(R u37 (R u21 Z2720 21) 37),Z4071⟩,⟨Z521,(R u91 Z1580 91),(R (R (R Z3179 u58 58) u64 64) u190 190),Z521⟩,⟨Z929,(R u37 Z1910 37),Z3506,Z929⟩,⟨(R u85 Z1112 85),Z2335,Z3899,(R u85 Z1112 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u91 Z1392 91),Z2797,(R Z4119 u106 106)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1643,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u91 Z982 91),(R u37 Z1974 37),Z3606,(R u91 Z982 91)⟩,⟨(R u85 Z1170 85),(R u112 (R u79 Z2417 79) 112),(R (R Z3930 u76 76) u107 107),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1219,(R Z2592 u122 122),Z4004⟩,⟨(R u1 Z408 1),Z1507,(R u57 Z2924 57),(R u1 Z408 1)⟩,⟨Z830,Z1782,Z3412,Z830⟩,⟨(R u21 Z1044 21),(R u57 Z2067 57),Z3670,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 (R u91 Z1277 91) 121),Z2644,Z4035⟩,⟨Z469,Z1539,(R u63 (R u57 Z3106 57) 63),Z469⟩,⟨Z901,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3473,Z901⟩,⟨(R u21 Z1077 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3765,(R u21 Z1077 21)⟩⟩,⟨⟨Z158,(R Z1339 u122 122),(R u101 (R u85 Z2746 85) 101),Z4077⟩,⟨(R u91 (R u79 Z555 79) 91),(R u79 Z1587 79),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u91 (R u79 Z555 79) 91)⟩,⟨Z936,(R u101 Z1937 101),Z3524,Z936⟩,⟨(R u21 Z1133 21),(R (R Z2353 u14 14) u48 48),Z3905,(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u91 Z1425 91),Z2806,(R Z4127 u107 107)⟩,⟨(R u78 Z706 78),Z1654,Z3317,(R u78 Z706 78)⟩,⟨Z1001,(R u101 Z1996 101),Z3613,Z1001⟩,⟨Z1188,Z2488,(R Z3935 u76 76),Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z1195 56),Z2547,Z3984⟩,⟨(R Z349 u69 69),(R u21 Z1458 21),(R u63 Z2824 63),Z4143⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 (R u65 Z1698 65) 101),Z3323,(R (R u78 Z723 78) u80 80)⟩,⟨Z1016,(R u56 Z2021 56),Z3641,Z1016⟩⟩,⟨⟨(R u1 Z43 1),(R Z1231 u120 120),Z2610,Z4014⟩,⟨(R u1 Z421 1),(R Z1521 u14 14),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z421 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1817 u107 107),Z3424,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2109 121),Z3696,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1305,(R u100 Z2683 100),Z4043⟩,⟨(R Z480 u14 14),Z1544,(R u121 Z3137 121),(R Z480 u14 14)⟩,⟨Z920,(R u101 Z1898 101),Z3493,Z920⟩,⟨(R u21 Z1085 21),(R u37 Z2287 37),Z3817,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z177 100),(R u91 Z1384 91),(R u56 Z2767 56),Z4093⟩,⟨(R (R Z586 u28 28) u140 140),Z1609,(R Z3210 u122 122),(R (R Z586 u28 28) u140 140)⟩,⟨(R Z962 u27 27),(R u37 Z1959 37),Z3557,(R Z962 u27 27)⟩,⟨(R u85 Z1156 85),(R u112 (R u78 Z2370 78) 112),(R Z3920 u76 76),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z1200 56),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3995 u106 106)⟩,⟨(R Z375 u136 136),(R u85 Z1488 85),(R u56 Z2863 56),Z4152⟩,⟨(R (R u79 Z772 79) u80 80),Z1729,Z3328,(R (R u79 Z772 79) u80 80)⟩,⟨Z1033,(R u100 Z2044 100),Z3649,Z1033⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1245 57),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4023 u106 106)⟩,⟨(R u65 Z441 65),(R u78 Z1529 78),(R u121 Z2939 121),(R u65 Z441 65)⟩,⟨Z883,(R u108 (R u100 Z1864 100) 108),Z3430,Z883⟩,⟨(R u85 Z1065 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3747,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 (R u21 Z2710 21) 37),Z4066⟩,⟨(R (R Z509 u76 76) u106 106),(R u63 Z1557 63),Z3166,(R (R Z509 u76 76) u106 106)⟩,⟨Z925,(R u37 Z1906 37),Z3501,Z925⟩,⟨(R u85 Z1108 85),(R u101 Z2320 101),Z3868,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u91 Z1389 91),Z2771,(R Z4116 u106 106)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u63 Z3231 63),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z972,(R u37 Z1970 37),Z3598,Z972⟩,⟨(R u85 Z1166 85),(R u63 Z2399 63),(R Z3925 u76 76),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1213,(R Z2588 u122 122),Z4001⟩,⟨(R Z404 u80 80),Z1500,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z404 u80 80)⟩,⟨Z794,(R u100 Z1750 100),Z3359,Z794⟩,⟨Z1039,(R u112 Z2052 112),Z3665,Z1039⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1268 121),Z2627,Z4028⟩,⟨Z459,(R u78 Z1536 78),(R (R u121 Z2945 121) u122 122),Z459⟩,⟨Z898,(R u37 Z1876 37),Z3469,Z898⟩,⟨(R u85 Z1073 85),Z2188,Z3755,(R u85 Z1073 85)⟩⟩,⟨⟨Z149,(R Z1336 u122 122),(R u101 (R u85 Z2736 85) 101),Z4072⟩,⟨(R (R Z533 u15 15) u27 27),(R u79 Z1582 79),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z533 u15 15) u27 27)⟩,⟨Z930,(R u37 Z1911 37),Z3517,Z930⟩,⟨Z1129,Z2346,Z3900,Z1129⟩⟩,⟨⟨(R u78 Z293 78),(R u91 Z1393 91),Z2799,(R Z4122 u106 106)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1647,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u79 (R u78 Z647 78) 79)⟩,⟨Z985,(R Z1983 u167 167),Z3608,Z985⟩,⟨(R u85 Z1171 85),(R u112 Z2464 112),(R Z3932 u76 76),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1220,(R Z2593 u122 122),Z4006⟩,⟨(R u1 Z411 1),Z1511,(R u57 Z2925 57),(R u1 Z411 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,Z3415,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1046 21),(R u57 Z2070 57),Z3689,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1288,Z2645,Z4037⟩,⟨Z473,(R u78 Z1540 78),(R u57 Z3111 57),Z473⟩,⟨Z903,(R u101 Z1890 101),Z3475,Z903⟩,⟨(R u21 Z1078 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3769,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z163 u36 36),(R Z1340 u122 122),Z2753,(R Z4082 u106 106)⟩,⟨Z566,(R u91 (R u79 Z1591 79) 91),(R Z3205 u122 122),Z566⟩,⟨Z942,(R u101 Z1940 101),Z3525,Z942⟩,⟨(R u21 Z1140 21),(R (R Z2355 u14 14) u48 48),(R Z3907 u106 106),(R u21 Z1140 21)⟩⟩,⟨⟨Z332,Z1431,(R u63 (R u56 Z2811 56) 63),(R Z4128 u107 107)⟩,⟨(R (R u78 Z718 78) u80 80),(R Z1655 u80 80),Z3318,(R (R u78 Z718 78) u80 80)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1997 101),Z3632,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u56 Z1189 56),(R u57 Z2490 57),(R Z3938 u76 76),(R u56 Z1189 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1196,Z2548,Z3987⟩,⟨Z353,(R u21 Z1464 21),(R (R Z2854 u120 120) u127 127),Z4146⟩,⟨(R u79 Z761 79),(R u101 (R u65 Z1703 65) 101),Z3325,(R u79 Z761 79)⟩,⟨Z1022,(R u56 Z2027 56),Z3642,Z1022⟩⟩,⟨⟨(R u1 Z44 1),(R Z1232 u120 120),Z2613,Z4017⟩,⟨(R Z429 u137 137),(R Z1524 u14 14),(R u121 Z2935 121),(R Z429 u137 137)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 (R u100 Z1846 100) 108),Z3425,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1060 85),(R (R Z2112 u106 106) u107 107),Z3742,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2689 100),Z4044⟩,⟨(R Z484 u14 14),(R u78 Z1545 78),(R u121 Z3138 121),(R Z484 u14 14)⟩,⟨Z921,(R u101 Z1901 101),Z3495,Z921⟩,⟨(R u85 Z1103 85),(R u37 Z2290 37),Z3823,(R u85 Z1103 85)⟩⟩,⟨⟨Z179,(R u91 Z1385 91),(R u56 Z2768 56),Z4094⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1614,(R u63 Z3225 63),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z967 91),(R u37 Z1960 37),Z3559,(R u91 Z967 91)⟩,⟨(R u85 Z1157 85),(R u112 (R u78 Z2371 78) 112),(R Z3921 u76 76),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1201 56),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3996 u106 106)⟩,⟨(R Z376 u136 136),(R u85 Z1490 85),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4158⟩,⟨(R (R u79 Z773 79) u80 80),Z1732,Z3351,(R (R u79 Z773 79) u80 80)⟩,⟨Z1036,(R u112 Z2046 112),Z3651,Z1036⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1254 57),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4024 u107 107)⟩,⟨(R u65 Z447 65),Z1530,(R u121 Z2940 121),(R u65 Z447 65)⟩,⟨Z894,(R u100 Z1867 100),Z3443,Z894⟩,⟨(R u85 Z1066 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3749,(R u85 Z1066 85)⟩⟩,⟨⟨Z139,Z1325,(R u37 (R u21 Z2716 21) 37),(R Z4068 u106 106)⟩,⟨Z512,(R u63 Z1562 63),Z3168,Z512⟩,⟨Z926,(R u37 Z1907 37),Z3503,Z926⟩,⟨(R u85 Z1109 85),Z2325,(R Z3895 u76 76),(R u85 Z1109 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u91 Z1390 91),Z2778,(R Z4117 u106 106)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u91 Z979 91),(R u37 Z1971 37),Z3603,(R u91 Z979 91)⟩,⟨(R u85 Z1167 85),(R (R Z2404 u15 15) u48 48),(R Z3927 u76 76),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1214,(R Z2589 u122 122),Z4002⟩,⟨(R Z405 u80 80),Z1501,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z405 u80 80)⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),(R u100 Z1754 100),Z3384,(R (R (R Z799 u14 14) u15 15) u48 48)⟩,⟨Z1040,(R u112 (R u100 Z2055 100) 112),Z3666,Z1040⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),Z2641,Z4029⟩,⟨Z462,Z1537,(R u121 (R u91 Z3040 91) 121),Z462⟩,⟨Z899,(R u37 Z1879 37),Z3471,Z899⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3756,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z152,(R Z1337 u122 122),(R u101 (R u85 Z2742 85) 101),Z4073⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 Z1584 91),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z538 u15 15) u27 27)⟩,⟨Z932,(R u37 Z1912 37),Z3519,Z932⟩,⟨(R u21 Z1130 21),(R (R Z2351 u14 14) u48 48),Z3901,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u91 Z1421 91),(R Z2802 u120 120),(R Z4125 u107 107)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1650,(R u112 Z3306 112),(R u79 (R u78 Z648 78) 79)⟩,⟨Z989,(R u101 Z1987 101),Z3609,Z989⟩,⟨Z1182,(R u112 (R u108 Z2466 108) 112),(R Z3933 u76 76),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1222,Z2594,Z4007⟩,⟨(R u1 Z414 1),Z1513,(R u57 Z2926 57),(R u1 Z414 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1787 u33 33) u36 36),Z3417,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1048 21),(R u57 Z2074 57),Z3690,(R u21 Z1048 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1293,Z2646,(R Z4039 u106 106)⟩,⟨Z474,Z1541,(R u57 Z3112 57),Z474⟩,⟨Z904,(R u101 Z1892 101),Z3488,Z904⟩,⟨(R u21 Z1080 21),(R u37 Z2278 37),Z3773,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z164 u36 36),(R u91 Z1372 91),(R u56 Z2764 56),(R Z4084 u107 107)⟩,⟨Z567,(R u91 (R u79 Z1596 79) 91),(R Z3206 u122 122),Z567⟩,⟨Z943,(R u101 Z1941 101),Z3545,Z943⟩,⟨(R u21 Z1142 21),(R u112 Z2358 112),(R Z3908 u107 107),(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1446 u76 76) u124 124),(R u63 (R u56 Z2814 56) 63),(R Z4131 u107 107)⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1656 u80 80),Z3319,(R (R u78 Z719 78) u80 80)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1998 101),Z3635,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u56 Z1191 56),(R Z2511 u33 33),Z3981,(R u56 Z1191 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u56 Z1197 56),Z2551,Z3988⟩,⟨Z370,(R u85 Z1475 85),(R (R Z2856 u120 120) u127 127),Z4148⟩,⟨(R u79 Z765 79),(R u101 (R u65 Z1704 65) 101),Z3326,(R u79 Z765 79)⟩,⟨Z1026,(R (R Z2033 u36 36) u48 48),Z3644,Z1026⟩⟩,⟨⟨(R u1 Z45 1),Z1235,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4019⟩,⟨(R u65 Z434 65),(R Z1525 u14 14),(R u121 Z2937 121),(R u65 Z434 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u108 (R u100 Z1852 100) 108),Z3427,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1062 85),Z2135,Z3745,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2695 u120 120) u124 124),Z4045⟩,⟨(R u78 Z491 78),(R u78 Z1546 78),(R u121 Z3150 121),(R u78 Z491 78)⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),Z3496,Z923⟩,⟨(R u85 Z1106 85),(R Z2299 u173 173),Z3854,(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u91 Z1387 91),(R u56 Z2769 56),Z4100⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1620,(R u63 Z3226 63),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z970 91),(R u37 Z1961 37),Z3560,(R u91 Z970 91)⟩,⟨(R u85 Z1158 85),Z2382,(R Z3922 u76 76),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 Z1202 56),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3997 u107 107)⟩,⟨(R Z400 u80 80),(R u85 Z1493 85),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4159⟩,⟨(R (R u79 Z774 79) u80 80),(R (R Z1734 u33 33) u36 36),Z3352,(R (R u79 Z774 79) u80 80)⟩,⟨Z1037,(R u112 (R u100 Z2048 100) 112),Z3661,Z1037⟩⟩,⟨⟨(R u65 Z67 65),(R Z1256 u27 27),Z2625,Z4026⟩,⟨(R u65 Z450 65),(R u78 Z1532 78),(R u121 Z2941 121),(R u65 Z450 65)⟩,⟨Z896,(R u37 Z1873 37),Z3445,Z896⟩,⟨(R u85 Z1068 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3752,(R u85 Z1068 85)⟩⟩,⟨⟨Z141,Z1328,(R u37 (R u21 Z2719 21) 37),(R Z4069 u107 107)⟩,⟨Z516,(R (R Z1574 u15 15) u27 27),Z3178,Z516⟩,⟨Z927,(R u37 Z1908 37),Z3505,Z927⟩,⟨(R u85 Z1111 85),Z2329,Z3898,(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u91 Z1391 91),Z2796,(R Z4118 u106 106)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u91 Z980 91),(R u37 Z1972 37),Z3604,(R u91 Z980 91)⟩,⟨(R u85 Z1168 85),(R u112 (R u79 Z2412 79) 112),(R (R Z3929 u76 76) u106 106),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨Z35,Z1216,(R Z2591 u122 122),Z4003⟩,⟨Z406,Z1504,(R u57 Z2923 57),Z406⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),Z1765,Z3388,(R (R (R Z801 u14 14) u15 15) u48 48)⟩,⟨Z1041,Z2064,Z3668,Z1041⟩⟩,⟨⟨Z88,(R u121 (R u91 Z1274 91) 121),Z2642,Z4032⟩,⟨Z463,(R u78 Z1538 78),Z3105,Z463⟩,⟨Z900,(R u37 Z1885 37),Z3472,Z900⟩,⟨Z1076,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3757,Z1076⟩⟩,⟨⟨Z155,(R Z1338 u122 122),(R u101 (R u85 Z2745 85) 101),Z4074⟩,⟨(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z1585 79) 91),(R (R Z3183 u58 58) u190 190),(R u91 (R u79 Z550 79) 91)⟩,⟨Z934,(R u37 Z1913 37),Z3521,Z934⟩,⟨(R u21 Z1131 21),(R (R Z2352 u14 14) u48 48),Z3903,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u91 Z1422 91),(R Z2803 u120 120),(R Z4126 u107 107)⟩,⟨(R u78 Z702 78),(R Z1653 u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R u78 Z702 78)⟩,⟨Z992,(R u101 Z1995 101),Z3611,Z992⟩,⟨Z1187,(R u112 (R Z2485 u80 80) 112),(R Z3934 u76 76),Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1225,Z2606,Z4008⟩,⟨(R u1 Z417 1),Z1515,(R u57 Z2927 57),(R u1 Z417 1)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1788 u33 33) u36 36),Z3418,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1052 21),(R u57 Z2076 57),Z3691,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1294,(R u100 Z2676 100),(R Z4040 u107 107)⟩,⟨Z475,(R u78 Z1542 78),(R u63 (R u57 Z3117 57) 63),Z475⟩,⟨Z906,(R u101 Z1894 101),Z3489,Z906⟩,⟨(R u21 Z1081 21),(R u37 Z2281 37),Z3774,(R u21 Z1081 21)⟩⟩,⟨⟨Z173,(R u91 Z1373 91),(R u56 Z2765 56),Z4088⟩,⟨Z570,Z1606,(R Z3207 u122 122),Z570⟩,⟨Z946,Z1957,Z3553,Z946⟩,⟨(R u21 Z1143 21),(R u112 (R u78 Z2359 78) 112),Z3910,(R u21 Z1143 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u21 Z1449 21),(R u63 (R u56 Z2815 56) 63),Z4141⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1657 u80 80),Z3321,(R (R u78 Z720 78) u80 80)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2009,Z3637,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1193,(R u121 Z2516 121),Z3982,Z1193⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
