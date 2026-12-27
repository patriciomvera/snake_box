import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2692196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767326) (lf 57349) (lf 57349)) (lf 29139809902597) (lf 1794255) (lf 2040055)) (node (node (lf 79791760533807327459983364) (lf 15302418532) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267629) (lf 14430150867) (lf 3178773)) (node (lf 46732801155093) (lf 103915996881045) (lf 139103053766813) (lf 3408201)) (node (lf 101715094446217) (lf 46734143692805) (lf 1108016365787955366) (lf 3359103))) (node (node (node (lf 1409359877) (lf 13422362659) (lf 1409359877) (lf 1409359877)) (lf 8412526040113757855906) (lf 14832738445) (lf 2056315)) (node (node (lf 6198790635083801870468) (lf 16913072200) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719375) (lf 121510330671253) (lf 3195173)) (node (lf 117108525703317) (lf 101716906541208) (lf 123160269373646) (lf 3539285)) (node (lf 102265051635858) (lf 7822338331541218279556) (lf 893035) (lf 109960827043856))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 16040714439) (lf 1153060609606779068)) (node (node (lf 44533509398543) (lf 15772418144) (lf 44533509398543) (lf 44533509398543)) (lf 3288703017) (lf 1108007568553951382) (lf 3260715)) (node (lf 47830836387863) (lf 4094074909) (lf 141302345474257) (lf 3490145)) (node (lf 103914654638229) (lf 118211393151111) (lf 1135037413930401964) (lf 109961363914776))) (node (node (node (lf 11208417415) (lf 117659824472116) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 123709085573321) (lf 3260675)) (node (lf 14161207443) (lf 12550840499) (lf 53332555817045) (lf 3277117)) (node (lf 963853893275631750) (lf 21475328048) (lf 1603336999258325028) (lf 3506545)) (node (lf 123705863905425) (lf 128107132035209) (lf 1007667) (lf 109961632350236)))) (node (node (node (node (lf 9518817198302440767492) (lf 876574) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357404677) (lf 6241787981) (lf 3080313)) (node (node (lf 92919001325703) (lf 1925315) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 14430134419) (lf 3408153)) (node (lf 46732801122309) (lf 846776247694688404) (lf 139103322218701) (lf 3539273)) (node (lf 828750302635278484) (lf 55531042021381) (lf 1108016365385072806) (lf 3473791))) (node (node (node (lf 4630683653) (lf 14362001443) (lf 4630683653) (lf 4630683653)) (lf 3154452519) (lf 5436465223) (lf 16980598971)) (node (node (lf 86321394720901) (lf 14227955796) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 990909030104334484) (lf 3211559)) (node (lf 99516339626117) (lf 1531963) (lf 193520556802128) (lf 3473751)) (node (lf 119859250946194) (lf 1630279) (lf 1941739) (lf 125353990062096))) (node (node (node (lf 1543577607) (lf 116559507521576) (lf 1543577607) (lf 1543577607)) (lf 1333091880732491784) (lf 16040714383) (lf 25636585582)) (node (node (lf 7674638247921714299016) (lf 15772450916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 401449) (lf 8255152219) (lf 3391797)) (node (lf 2080563219) (lf 103916399665309) (lf 1153045214564942032) (lf 3375461)) (node (lf 8117288054694580748428) (lf 1646665) (lf 7449731119) (lf 125354526933016))) (node (node (node (lf 1122313) (lf 15772057652) (lf 1122313) (lf 1122313)) (lf 1433773) (lf 114912724066449) (lf 3391749)) (node (lf 1220629) (lf 1482805) (lf 53332555767837) (lf 3408193)) (node (lf 1261021641035644936) (lf 565315) (lf 128108474179749) (lf 3539315)) (node (lf 303139) (lf 1044945627757707400) (lf 1666398938913718322) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 11274616867) (lf 1597573) (lf 1597573)) (lf 99517413531813) (lf 7315628109) (lf 3080313)) (node (node (lf 110510650499205) (lf 2064579) (lf 110510650499205) (lf 110510650499205)) (lf 12684992677) (lf 51132995624981) (lf 3522841)) (node (lf 86321931657363) (lf 20804157462) (lf 121510330736797) (lf 3260747)) (node (lf 1269787) (lf 125908377215173) (lf 16712016073) (lf 85771570872336))) (node (node (node (lf 10000343173) (lf 15301640227) (lf 10000343173) (lf 10000343173)) (lf 11745435815) (lf 5302181903) (lf 141304224768221)) (node (node (lf 918828891648401540) (lf 123159664394326) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 188022327492630) (lf 3375401)) (node (lf 6641530511650192507012) (lf 11585104750433446281242) (lf 23623114832) (lf 3178845)) (node (lf 33537050976269) (lf 12027664488512300269574) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 101716168319113) (lf 6510223439) (lf 17249042680)) (node (node (lf 1204243) (lf 16644923512) (lf 1204243) (lf 1204243)) (lf 97318390276241) (lf 14832853147) (lf 3522869)) (node (lf 47830836371463) (lf 139100905971869) (lf 1153045214430625952) (lf 3539301)) (node (lf 8117414157133615890572) (lf 12101424440460528091144) (lf 7449976881) (lf 16912678936))) (node (node (node (lf 22541666164741) (lf 13423370312) (lf 22541666164741) (lf 22541666164741)) (lf 1433763) (lf 941365585509941392) (lf 3547567)) (node (lf 29139004465171) (lf 1387141674136125460) (lf 12839366271999406604316) (lf 3522881)) (node (lf 153933305790472) (lf 1614019) (lf 1044961022799544484) (lf 3424633)) (node (lf 1351843) (lf 647235) (lf 2023603) (lf 16912711708)))) (node (node (node (node (lf 1335443) (lf 548899) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 14832738501) (lf 1153058410315186360)) (node (node (lf 92919001391241) (lf 125357748158536) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 1531270608053633044) (lf 3440927)) (node (lf 117108525670547) (lf 101716973658265) (lf 9298167940976811278492) (lf 3375445)) (node (lf 10404369013426366930962) (lf 117111747289221) (lf 136904835899561) (lf 92368640737296))) (node (node (node (lf 11074117765) (lf 16643981347) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 14966989007) (lf 141304224522429)) (node (node (lf 25840603766799) (lf 136353804124246) (lf 25840603766799) (lf 25840603766799)) (lf 3288719401) (lf 122609976631495) (lf 3506473)) (node (lf 17044108140563) (lf 1548349) (lf 123710025212065) (lf 3375457)) (node (lf 88521223397525) (lf 14430052551) (lf 13429720636300764741676) (lf 92369177608216))) (node (node (node (lf 10134560903) (lf 12080144436) (lf 10134560903) (lf 10134560903)) (lf 6789194545579406164104) (lf 6510223433) (lf 3187075)) (node (lf 10403094675) (lf 434227) (lf 14698569883) (lf 3473719)) (node (lf 118207768879251) (lf 1135011022429847708) (lf 1876069) (lf 3408241)) (node (lf 157232243326990) (lf 114912455614661) (lf 202317522141232) (lf 92369446043676))) (node (node (node (lf 40133852274697) (lf 14362894422) (lf 40133852274697) (lf 40133852274697)) (lf 1925307) (lf 6107603027) (lf 3326217)) (node (lf 29139004497941) (lf 101716973740181) (lf 139103322218715) (lf 3227975)) (node (lf 88520954929289) (lf 1613893) (lf 15637995687) (lf 3539321)) (node (lf 1351717) (lf 1679555) (lf 1859795) (lf 12080021534))))) (node (node (node (node (node (lf 548869) (lf 14362001438) (lf 548869) (lf 548869)) (lf 55528894308389) (lf 1794243) (lf 16712130775)) (node (node (lf 79791760605864921497911300) (lf 876611) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 14698586323) (lf 3277077)) (node (lf 29139004465157) (lf 846777897163571364) (lf 123709890928845) (lf 3424585)) (node (lf 101715631349897) (lf 55530236715013) (lf 1071984269831225510) (lf 3383707))) (node (node (node (lf 2483101701) (lf 13423108168) (lf 2483101701) (lf 2483101701)) (lf 8412490009117514285188) (lf 15906480269) (lf 1007707)) (node (node (lf 7379454313395251101828) (lf 117661971955796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 120960574963908) (lf 3227941)) (node (lf 99516071190661) (lf 136351858458792) (lf 123160269340878) (lf 3359063)) (node (lf 119857237680274) (lf 8412634141899923931268) (lf 909419) (lf 116557896908816))) (node (node (node (lf 7231862348606289805445) (lf 11274838056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1333091880732508196) (lf 13893165199) (lf 1139548160517701820)) (node (node (lf 10035389090457605734408) (lf 136354475212896) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3288702993) (lf 1108003719927611542) (lf 3309867)) (node (lf 1677910023) (lf 4094009373) (lf 123709890896033) (lf 3514795)) (node (lf 121508719763613) (lf 13893165191) (lf 1957999) (lf 116558433779736))) (node (node (node (lf 13355901063) (lf 123157382692916) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034107016) (lf 114912858284177) (lf 3293443)) (node (lf 12013756563) (lf 12148170899) (lf 53332555816989) (lf 3326269)) (node (lf 117657945956486) (lf 2621488) (lf 1603340847750348836) (lf 3539313)) (node (lf 123156108116120) (lf 1044949476249747652) (lf 811091) (lf 116558702215196)))) (node (node (node (node (lf 1106053) (lf 1925150) (lf 1106053) (lf 1106053)) (lf 55528894275589) (lf 7315529805) (lf 3080313)) (node (node (lf 110511187370119) (lf 16643981379) (lf 110511187370119) (lf 110511187370119)) (lf 12685025453) (lf 14698569875) (lf 3424537)) (node (lf 83417800140907063963435012) (lf 846777897163456660) (lf 123709890863261) (lf 3162443)) (node (lf 828746454143238280) (lf 97926681079912863791333380) (lf 16712016101) (lf 3506559))) (node (node (node (lf 4630814725) (lf 14362632278) (lf 4630814725) (lf 4630814725)) (lf 2751782919) (lf 7449747535) (lf 16846119099)) (node (node (lf 95118293082253) (lf 15772319828) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 120960574849172) (lf 3227943)) (node (lf 117108525670533) (lf 4094124083) (lf 193520556802128) (lf 3490135)) (node (lf 1286173) (lf 47834058006599) (lf 1958123) (lf 15771762704))) (node (node (node (lf 2617319431) (lf 117659019165736) (lf 2617319431) (lf 2617319431)) (lf 101716168335525) (lf 1712209) (lf 3129466)) (node (node (lf 7674638256168252850316) (lf 136354743648356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288670225) (lf 12765696388745191374874) (lf 3424565)) (node (lf 47830836371475) (lf 139100906021045) (lf 1013431976714698912) (lf 3391845)) (node (lf 8117414157133615939732) (lf 44535120453641) (lf 16040714415) (lf 10201423896))) (node (node (node (lf 22541666164743) (lf 136351522422836) (lf 22541666164743) (lf 22541666164743)) (lf 1417379) (lf 123709085556881) (lf 3416479)) (node (lf 15944596496403) (lf 33538661834773) (lf 53332555702301) (lf 3440961)) (node (lf 1261021641035644936) (lf 581699) (lf 130307497435301) (lf 3252619)) (node (lf 319523) (lf 1044949476249747592) (lf 2056439) (lf 10469859356)))) (node (node (node (node (lf 1204359) (lf 11275624488) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 14027432133) (lf 141303956299961)) (node (node (lf 92919001325701) (lf 116561655005256) (lf 92919001325701) (lf 92919001325701)) (lf 11611185293) (lf 51132995510293) (lf 3293467)) (node (lf 99516071190675) (lf 170427658059798) (lf 139103053717661) (lf 3293515)) (node (lf 17044376608787) (lf 117111478853765) (lf 16712016041) (lf 9663922192))) (node (node (node (lf 11074084997) (lf 15302156388) (lf 11074084997) (lf 11074084997)) (lf 11342766215) (lf 7449731087) (lf 141304224768189)) (node (node (lf 918828892453707908) (lf 125358687682646) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452239) (lf 1540278906820018198) (lf 3408169)) (node (lf 7822122132367603810436) (lf 12685107355) (lf 193520556802128) (lf 3277149)) (node (lf 51129237020685) (lf 118211393167559) (lf 7315693645) (lf 10200793112))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 128105521160357) (lf 53331750395977) (lf 17249042656)) (node (node (lf 1543675923) (lf 2064491) (lf 1543675923) (lf 1543675923)) (lf 97318457409704) (lf 14967070931) (lf 3359031)) (node (lf 5838725143) (lf 139100905906333) (lf 1859683) (lf 3309933)) (node (lf 1288046537603203086) (lf 1477220814650114056) (lf 7449747505) (lf 10469228572))) (node (node (node (lf 40133852209157) (lf 14227767363) (lf 40133852209157) (lf 40133852209157)) (lf 1532079) (lf 1008921229322190992) (lf 3383707)) (node (lf 46731190509587) (lf 1387137825643986964) (lf 12839352759550854397980) (lf 3547567)) (node (lf 153933305774088) (lf 1630403) (lf 1062975421309026468) (lf 3449251)) (node (lf 1368227) (lf 745539) (lf 2056419) (lf 286750)))) (node (node (node (node (lf 1597587) (lf 1597475) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 15906480325) (lf 140754200477880)) (node (node (lf 110511187435657) (lf 13422649416) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488437388) (lf 1531274456545656852) (lf 3490079)) (node (lf 117110136283283) (lf 136901614280873) (lf 123710025195735) (lf 3391829)) (node (lf 120407060603027) (lf 125907840311429) (lf 128108474212521) (lf 98965710602256))) (node (node (node (lf 13221601413) (lf 16644333688) (lf 13221601413) (lf 13221601413)) (lf 26940786663461) (lf 16040730831) (lf 139104127525053)) (node (node (lf 9961593105863934074886) (lf 16913186902) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288719377) (lf 118211661586583) (lf 3522857)) (node (lf 1677910035) (lf 4094124085) (lf 141302345490641) (lf 3408225)) (node (lf 88521223397517) (lf 118210990497927) (lf 139104127590605) (lf 98966247473176))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123428) (lf 53331750363153) (lf 3195139)) (node (lf 12013707411) (lf 3959857203) (lf 16846119067) (lf 3506487)) (node (lf 118207768879239) (lf 21475328048) (lf 59930162274341) (lf 3441009)) (node (lf 88521223381137) (lf 110514274869385) (lf 202317387923504) (lf 98966515908636))) (node (node (node (lf 40134926016521) (lf 15033172035) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064430754) (lf 5704933395) (lf 3211535)) (node (lf 46731190542357) (lf 103916265447589) (lf 123709890977949) (lf 3293511)) (node (lf 101715631349911) (lf 46734412161093) (lf 16040878279) (lf 3187075)) (node (lf 29140078370853) (lf 1794253) (lf 1859763) (lf 548894))))) (node (node (node (node (node (lf 548871) (lf 15033171998) (lf 548871) (lf 548871)) (lf 55528088969221) (lf 1053962173398220994) (lf 2023639)) (node (node (lf 84122371432583) (lf 1925187) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 14295916691) (lf 3277079)) (node (lf 46731190509573) (lf 846777897163571348) (lf 139103322218709) (lf 3457353)) (node (lf 6789122479188201341064) (lf 55531042086981) (lf 1108013066850189478) (lf 3408255))) (node (node (node (lf 4630585349) (lf 14227767331) (lf 4630585349) (lf 4630585349)) (lf 8412526040113556504708) (lf 8707854109071898083468) (lf 1007675)) (node (node (lf 1155085) (lf 123159530176596) (lf 1155085) (lf 1155085)) (lf 3154436111) (lf 120960574963860) (lf 3309861)) (node (lf 117108257235077) (lf 136351858458776) (lf 122610177982670) (lf 3408215)) (node (lf 119859250954395) (lf 8412670170696942895236) (lf 876643) (lf 117657408552976))) (node (node (node (lf 1105927) (lf 13087604776) (lf 1105927) (lf 1105927)) (lf 1333088032240467976) (lf 16040845519) (lf 1153060608667254972)) (node (node (lf 6493974569610265067656) (lf 16913268832) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 401453) (lf 1108007568553853078) (lf 3326251)) (node (lf 47830433718279) (lf 33538661785629) (lf 141302345474209) (lf 3539297)) (node (lf 121506572181645) (lf 14430036103) (lf 909391) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 125356405981236) (lf 13356032135) (lf 13356032135)) (lf 483375) (lf 123709085573265) (lf 3326211)) (node (lf 14161240211) (lf 12550824083) (lf 51133398294557) (lf 3350935)) (node (lf 117657878806662) (lf 21475328048) (lf 130307766132933) (lf 3359091)) (node (lf 123156108116112) (lf 936859236700815496) (lf 811059) (lf 117658213859356)))) (node (node (node (node (lf 1204357) (lf 16643981342) (lf 1204357) (lf 1204357)) (lf 88253503491431971867082756) (lf 6241755205) (lf 3080313)) (node (node (lf 110512261111943) (lf 16644595832) (lf 110512261111943) (lf 110512261111943)) (lf 11879686285) (lf 8043744303020015894674) (lf 3473689)) (node (lf 83418980732527781374738436) (lf 3422871575) (lf 139103322218653) (lf 3195211)) (node (lf 828750302635278472) (lf 117111747322053) (lf 15638241481) (lf 3539327))) (node (node (node (lf 78582687194285503361908741) (lf 15033172003) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10846892702916925472774) (lf 5436465167) (lf 1135045110511911098)) (node (node (lf 112710479126669) (lf 136353669906516) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 1761367) (lf 3309863)) (node (lf 117110136348821) (lf 4094124059) (lf 23623114844) (lf 3539287)) (node (lf 51129237069845) (lf 47833655336967) (lf 1925347) (lf 136349106503696))) (node (node (node (lf 4764803079) (lf 123156577386536) (lf 4764803079) (lf 4764803079)) (lf 101716705222823) (lf 53331750412361) (lf 3129454)) (node (node (lf 7674638256168252850312) (lf 16913301604) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 401425) (lf 14967087323) (lf 3473717)) (node (lf 5838659603) (lf 139100906021021) (lf 1153045214564941984) (lf 3457381)) (node (lf 8117414157133615939724) (lf 44535120437257) (lf 131407344681134) (lf 15771828248))) (node (node (node (lf 40133852209159) (lf 16912908340) (lf 40133852209159) (lf 40133852209159)) (lf 1532077) (lf 123709085524113) (lf 3449251)) (node (lf 29138736029715) (lf 33538661720085) (lf 51132995575837) (lf 3473729)) (node (lf 153933305790484) (lf 680003) (lf 1062977070778040516) (lf 3375481)) (node (lf 417827) (lf 1044949476249731208) (lf 2023651) (lf 15771861020)))) (node (node (node (node (lf 1335431) (lf 12080021539) (lf 1335431) (lf 1335431)) (lf 99517145063557) (lf 14832771277) (lf 141303956185273)) (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 15906218149) (lf 1531274456545771588) (lf 3326235)) (node (lf 117108257235091) (lf 20804059158) (lf 139103053652125) (lf 3342667)) (node (lf 32437673631771) (lf 125907571875973) (lf 15638012073) (lf 9663963152))) (node (node (node (lf 13221568645) (lf 1335403) (lf 13221568645) (lf 13221568645)) (lf 11745419399) (lf 12322920481182758518798) (lf 141304224653533)) (node (node (lf 1171471) (lf 14362173526) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 188022327394326) (lf 3424553)) (node (lf 7822230218758660702340) (lf 12550824091) (lf 123710025212113) (lf 3293533)) (node (lf 51131384569877) (lf 13893181639) (lf 7315693613) (lf 10200834072))) (node (node (node (lf 4765048839) (lf 136350717116456) (lf 4765048839) (lf 4765048839)) (lf 128105521225897) (lf 5436448841) (lf 17249009888)) (node (node (lf 1812111379) (lf 2064619) (lf 1812111379) (lf 1812111379)) (lf 97318457409680) (lf 16846151899) (lf 3408183)) (node (lf 5838659591) (lf 851282596235411612) (lf 13060772240729089523746) (lf 3285391)) (node (lf 157232243359766) (lf 1477224663142154248) (lf 202317522370640) (lf 10469269532))) (node (node (node (lf 40134925950981) (lf 14228676692) (lf 40134925950981) (lf 40134925950981)) (lf 1925295) (lf 1728595) (lf 3178761)) (node (lf 46732801122323) (lf 1387141674136010772) (lf 12839366271999003951132) (lf 3178821)) (node (lf 88520954929301) (lf 1728707) (lf 1062977070777794724) (lf 3473785)) (node (lf 1466531) (lf 12175328519692063703106) (lf 2056403) (lf 1335326)))) (node (node (node (node (lf 873787397950718084) (lf 1335363) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436549) (lf 13758931085) (lf 136905708339384)) (node (node (lf 110512261177481) (lf 15772221512) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 121510330785989) (lf 3522847)) (node (lf 86321931657349) (lf 136901614280857) (lf 123710025162959) (lf 3473749)) (node (lf 120409073885339) (lf 125908377182341) (lf 136904835670185) (lf 9664225296))) (node (node (node (lf 11074183301) (lf 2064419) (lf 11074183301) (lf 11074183301)) (lf 22542605918217) (lf 14027448463) (lf 1153060609606910172)) (node (node (lf 113261375774854) (lf 125359358771296) (lf 113261375774854) (lf 113261375774854)) (lf 401455) (lf 1108007568553951430) (lf 3195179)) (node (lf 17044108140551) (lf 4094124061) (lf 123710025113761) (lf 3440993)) (node (lf 103914654638235) (lf 13490512007) (lf 139104127590573) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 109963242962996) (lf 13355786375) (lf 13355786375)) (lf 8560081976655523119240) (lf 5436416017) (lf 3227907)) (node (lf 10403111059) (lf 483379) (lf 9224371956933029675162) (lf 3522871)) (node (lf 83573018345606) (lf 21475328048) (lf 1603340847750594628) (lf 3457393)) (node (lf 123705863938201) (lf 128106595147913) (lf 1007715) (lf 10469531676))) (node (node (node (lf 40134926082057) (lf 15033983072) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 6107619411) (lf 3457297)) (node (lf 29138736029701) (lf 103916265447573) (lf 139103053766869) (lf 3342663)) (node (lf 101715094462601) (lf 55530505183301) (lf 15235342503) (lf 3219847)) (node (lf 24741763391493) (lf 1925325) (lf 1728691) (lf 1597470))))) (node (node (node (node (node (lf 548883) (lf 15301640222) (lf 548883) (lf 548883)) (lf 55528894341157) (lf 1679437) (lf 2039929)) (node (node (lf 110510650499207) (lf 1597547) (lf 110510650499207) (lf 110510650499207)) (lf 7315365933) (lf 14698602707) (lf 3375385)) (node (lf 46732801187861) (lf 828761849185206420) (lf 123709890928797) (lf 3490121)) (node (lf 720660063086346376) (lf 46734412128261) (lf 1108016365787725990) (lf 3441023))) (node (node (node (lf 2483200005) (lf 14228414548) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 1695823) (lf 16980599003)) (node (node (lf 24740957888517) (lf 125358553464916) (lf 24740957888517) (lf 24740957888517)) (lf 7449468967) (lf 117112082825364) (lf 3326245)) (node (lf 117110136316053) (lf 136351858360472) (lf 1843297) (lf 3424599)) (node (lf 981886983818403986) (lf 8412670172895966150788) (lf 1007723) (lf 123154966773776))) (node (node (node (lf 1006706695) (lf 109962437656616) (lf 1006706695) (lf 1006706695)) (lf 1333091880732508168) (lf 14966972559) (lf 25636585582)) (node (node (lf 7674566190327676371080) (lf 15301697636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288670225) (lf 9076798001593970114710) (lf 3375413)) (node (lf 5838675991) (lf 11658617006051033448476) (lf 141302345375905) (lf 3342691)) (node (lf 6936696433977169445004) (lf 7896134315035445444742) (lf 909359) (lf 123155503644696))) (node (node (node (lf 7305658333200028598407) (lf 12080472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10994736881380318609442) (lf 123709085556937) (lf 3350935)) (node (lf 7748434236364146507923) (lf 837768498751226002) (lf 53332555767885) (lf 3375425)) (node (lf 1253401) (lf 1597507) (lf 130307766132901) (lf 3391859)) (node (lf 1335331) (lf 8560226109437932765320) (lf 679987) (lf 123155772080156)))) (node (node (node (node (lf 1335429) (lf 2064414) (lf 1335429) (lf 1335429)) (lf 88255274378863047984037892) (lf 7315497029) (lf 3080313)) (node (node (lf 84122371432581) (lf 2064451) (lf 84122371432581) (lf 84122371432581)) (lf 15906250925) (lf 1744981) (lf 3490073)) (node (lf 83418980840616371454885892) (lf 20804157478) (lf 139103053717709) (lf 3244363)) (node (lf 828750302635262088) (lf 125907840344261) (lf 15638241449) (lf 83572547584016))) (node (node (node (lf 9463472261) (lf 15033720928) (lf 9463472261) (lf 9463472261)) (lf 96218610196615) (lf 7449731143) (lf 141304224768237)) (node (node (lf 112710479093893) (lf 16913170516) (lf 112710479093893) (lf 112710479093893)) (lf 11745419407) (lf 188022327492678) (lf 3326247)) (node (lf 117110136283269) (lf 8254890043) (lf 193520556802128) (lf 3391835)) (node (lf 51131384569883) (lf 12027628456416746422278) (lf 2056427) (lf 16912613392))) (node (node (node (lf 1543626759) (lf 125355600674856) (lf 1543626759) (lf 1543626759)) (lf 101716168335497) (lf 5436465225) (lf 141304224751841)) (node (node (lf 7674638256168252833928) (lf 16643981419) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 16846135515) (lf 3506485)) (node (lf 2080563207) (lf 139100905971885) (lf 1153045214564843680) (lf 3506533)) (node (lf 8117414155484147122316) (lf 1477224663142154308) (lf 7449976913) (lf 136349643374616))) (node (node (node (lf 40134925950983) (lf 13422362691) (lf 40134925950983) (lf 40134925950983)) (lf 1925293) (lf 1008921229322191048) (lf 3514795)) (node (lf 46730922074131) (lf 1387141674136125476) (lf 12839366271999406669852) (lf 3506497)) (node (lf 1261021641035644936) (lf 811075) (lf 1062977070778040484) (lf 3408249)) (node (lf 811043) (lf 745549) (lf 2023635) (lf 136349911810076)))) (node (node (node (node (lf 1597575) (lf 12080930868) (lf 1597575) (lf 1597575)) (lf 125906229469349) (lf 15906513101) (lf 140754200477928)) (node (node (lf 110512261111941) (lf 123158724870216) (lf 110512261111941) (lf 110512261111941)) (lf 15906349229) (lf 1531274456545771540) (lf 3359007)) (node (lf 99516339626131) (lf 170427658059798) (lf 8265136760400524181660) (lf 3359055)) (node (lf 50029859676187) (lf 125908377247941) (lf 136904835899593) (lf 10939924496))) (node (node (node (lf 10000375941) (lf 1925283) (lf 10000375941) (lf 10000375941)) (lf 783718705347707014) (lf 14027448519) (lf 141304224653501)) (node (node (lf 17043571204103) (lf 15772336214) (lf 17043571204103) (lf 17043571204103)) (lf 3288719401) (lf 1540278906820018198) (lf 3457321)) (node (lf 1237015) (lf 16845856923) (lf 141302345490653) (lf 3318163)) (node (lf 51131384569869) (lf 113812943986823) (lf 7315497005) (lf 10939990040))) (node (node (node (lf 9597689991) (lf 16912810024) (lf 9597689991) (lf 9597689991)) (lf 128105521160329) (lf 6510223437) (lf 3162371)) (node (node (lf 10134659219) (lf 16913465464) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 14967070875) (lf 3424567)) (node (lf 84023517438318590189256710) (lf 1135011022429913260) (lf 1876195) (lf 3375473)) (node (lf 157232243359758) (lf 1477224663142137864) (lf 202317522370608) (lf 10940022812))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 1532067) (lf 5839167571) (lf 3293449)) (node (lf 15944596496389) (lf 101716973740197) (lf 123709890978005) (lf 3211591)) (node (lf 101715094462613) (lf 1859779) (lf 16040927431) (lf 3506553)) (node (lf 1859747) (lf 1695949) (lf 2056371) (lf 11274616862)))) (node (node (node (node (lf 1089541) (lf 1597603) (lf 1089541) (lf 1089541)) (lf 6641602578041397330052) (lf 15906611405) (lf 140754200363192)) (node (node (lf 110512261243017) (lf 136352864600136) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 117112149942421) (lf 3178789)) (node (lf 99516339658901) (lf 136901614182553) (lf 123160269373654) (lf 3490133)) (node (lf 120409073868947) (lf 8412670172896167502018) (lf 1117020815994978472) (lf 13087408144))) (node (node (node (lf 13221666949) (lf 2064547) (lf 13221666949) (lf 13221666949)) (lf 26940786663433) (lf 14966972615) (lf 1153060609606910140)) (node (node (lf 26939175854089) (lf 15033262176) (lf 26939175854089) (lf 26939175854089)) (lf 3288703017) (lf 999917328870719638) (lf 3244331)) (node (lf 2080579607) (lf 4094074925) (lf 141302345490593) (lf 3473761)) (node (lf 121508719730843) (lf 14430101703) (lf 1067481769849749676) (lf 13087473688))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (lf 8560118005452542083208) (lf 6510223377) (lf 3252619)) (node (lf 12013723795) (lf 417811) (lf 1810525) (lf 3391803)) (node (lf 117657945956498) (lf 2621500) (lf 1603340847750594596) (lf 3482023)) (node (lf 123705863938193) (lf 128106595131529) (lf 1007699) (lf 13087506460))) (node (node (node (lf 79790579942186610048679940) (lf 15301640259) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 5839151123) (lf 3522833)) (node (lf 46730922074117) (lf 101716973625493) (lf 121510733455517) (lf 3375433)) (node (lf 101715631349909) (lf 55531042054213) (lf 1108016365787955398) (lf 3416479)) (node (lf 55528357437477) (lf 1695939) (lf 1126035161941164210) (lf 13422362654))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd0432185130fdd 0x1dcc39e48d98672 0x85418548db8d16 0x11dc25848dd8252) (w 0x23862ef864a91bf 0x1d64471c77f0e95 0x19cc39184b491cb 0xbc2473c1710d0e)) (q (w 0x1c8a474c2d90202 0x23b637f88eb8f06 0x1a1c477c7830da5 0xb640b6831111e3) (w 0xc3a47ac10111e7 0x1afc10782670452 0x197432c865f0d3e 0x160247bc0090cae))) (q (q (w 0x5b247cc5f10bf6 0x3640d048fb828e 0xccc0d441b98372 0x23fe0e481d111fb) (w 0xc42480c8eb0d0d 0x1b6c481c64b0bc2 0x1cac336866f0f0e 0xb1c42a49058e4e)) (q (w 0x241e04280890f5a 0x72484c5e70961 0x128c252803f0232 0x18f42fa84a49217) (w 0x243e16c8310921b 0x1814260491182a6 0x24563c187809227 0x12c248bc1530965)))) (q (q (q (w 0x11dc0a98919920a 0x12fc2f784c49237 0x131628e83b3097f 0x24760978393094d) (w 0x1db248fc31b0c39 0x248630687810f06 0x187a491c1270949 0x1e0c38c49258b3a)) (q (w 0x1dfc37449278e46 0x24ae3c187389253 0x24be298892d8f02 0x1d9633987650bd1) (w 0x24c618c831d10a9 0x1b1a365c7730d95 0x178c2b0493391de 0x24de3bf871a926b))) (q (q (w 0x166c2b649398e76 0x19b43b8860c9277 0x24fe4958722927b 0x16124a0c6730d8d) (w 0x1d0c3a049438772 0x14c44a3c6ef128b 0x24a4364494986c2 0x14ba4a6c35b1297)) (q (w 0x1b24179494f8e76 0xee426149518cd6 0x25562ef864692a7 0x24e42954957895e) (w 0xe34251452b8936 0x210418f886a92b3 0xeec25f49319262 0x249618d892492b7))))) (q (q (q (q (w 0x1b9a4aec7830dcd 0xd8c187895f91de 0x1bac36582f492c3 0xc7c3ec46cb86b6) (w 0x17c418249638fde 0x259e1c684aa92cb 0xc3a4b4c4230c85 0xb64179496b8da6)) (q (w 0x25be3c1875692db 0x21b24b8c95f06c5 0x1dda4b9c8af024e 0x1d063a0860d0cde) (w 0xfd436187370e25 0x180c30d497584ce 0x25e644f889512ef 0x46c4bdc2e30609))) (q (q (w 0x25fe08d801c92fb 0x10c6218843312ad 0x724abc59d0c39 0xce432049818776) (w 0x99c33386c49307 0x2616301861c8d8b 0x261e364877f0edd 0x12924c4c96d0c1a)) (q (w 0x2384257498b8902 0x263e2f28560931b 0x12924c8c3510c81 0x144420249938a26) (w 0x251c1b1499589fe 0xfaa4ccc531132f 0x1b224cdc3e90826 0x223400e499d8efe)))) (q (q (q (w 0xc7c44f488d9076 0x1d0c367499f908e 0x126417989a18e3e 0x1c724d2c2d91347) (w 0x12644d3c74d0ebe 0x25743c049a98ac2 0x1c7a4d5c36312bb 0xdcc4c0471f8e86)) (q (w 0x26b629f86409303 0x97a4d7c1dd1009 0x19124d8c1f103e6 0x1dcc3b849b38b62) (w 0x182c4dbc6eb136b 0x1dba4ddc3631373 0x183424c89bd926e 0x256e28d895a937f))) (q (q (w 0x13724e0c6230c95 0x140420249c38c4e 0x271e2f38498938b 0x1e02361c6c304cd) (w 0x2726324896f92de 0x10124e5c50d1321 0x18224e6c4cd0832 0x238425849bd937a)) (q (w 0x274633586d4939f 0x1ff63fa87fd0039 0x1b1c33986d30629 0x257c1af49d385e2) (w 0x101427e88a093ab 0x227425284a70832 0x19cc369831293af 0xb641a089d293b3)))))) (q (q (q (q (q (w 0x4ac09787e110ba 0x275c07480d7003a 0x89c0f98913026e 0x265448549d38902) (w 0x25ae339896a932b 0x4bc4bf49d78d8e 0x101428788a092ff 0x1b2a4edc89d099a)) (q (w 0x9ea365c2030592 0x8c4126824b0536 0x18cc1a086cb108e 0x107444c88a10c52) (w 0x135420283970836 0x46c06d885d0bfe 0x128c074803f003a 0x26543f089db094a))) (q (q (w 0x120430e861713a6 0xdcc44e83c71126 0x15e403281f30c02 0x1ba41af429b8afa) (w 0xbc44e9c6c90cd6 0xd044eec2d913b7 0x21844f0c0f913bf 0xfb4019830893c7)) (q (w 0x12ac287841506b2 0x1214202801d071a 0x17fa4f2c5fd0906 0x7420282e3099e) (w 0x129c2528393071a 0x9cc4f2c97f13ca 0x278c18d823704d2 0x187445b81f30356)))) (q (q (q (w 0x4ac25549e38c02 0x101400e8511071a 0x279e4ca8483090a 0x10144b3c51112cd) (w 0x45400e49e98906 0x252c17849eb824a 0x27b616483649297 0xb644f7c2c912c1)) (q (w 0x112c03483ec93e3 0x129c4e684a493e7 0x135431649cd93d6 0x13024f5c27504e6) (w 0x217a4e6c481139a 0x17fa4fac7c3063a 0x56425282e70c62 0x273624089cd02ee))) (q (q (w 0xc3c4fbc5e10c95 0x27ee369878113f3 0xd8c37389fd8ce6 0x2806373835e93ff) (w 0xd924eac9d5061d 0x1dcc3754a03859a 0xe442b84a058d6a 0x18ae31585fe940f)) (q (w 0x27944ca812d13d1 0xc6c11b826904e6 0x26324cac61d03e6 0x19b433787870e56) (w 0x263618786d70db6 0x1e1c4f2c7730e4d 0x179c4f4c64b095e 0x1c0a4c6c98d0bc2))))) (q (q (q (q (w 0x282e39e8a098ee6 0x1b5a506c53107aa 0x283e3c386d78ee6 0x1eca508c64b061e) (w 0x1dac32e4a1382a6 0x285e00486bf142b 0x15b42b882950b81 0xa3c14a82629433)) (q (w 0xd3c13d4a1b8b82 0x287e1d4898c943b 0x1dcc35a4a21844e 0x28761a58a1c9447) (w 0xfd40048a150e1d 0x14c449586d2942b 0x289616c82ee9257 0x289e38d877f0e01))) (q (q (w 0x15b2514c96b0dfd 0xce41b04a2b8b76 0x1bac1b14a2d8c86 0x1c0c336c66d145f) (w 0x28c62dd856e8e07 0xc3a519c3390609 0xb641874a358bca 0xd341a9827a946f)) (q (w 0x271628a89c49473 0x192a51dc2030ac1 0x28fe2988a3d925a 0x199c3324a4188b2) (w 0x199e17180e68ccb 0x1d2c24a85e30ab9 0x1caa521c66b0e36 0x291e36d8a458e86)))) (q (q (q (w 0xc82524c7390a59 0x45c4bd4a4b85ee 0x293646e801d12f7 0x2922527c2030485) (w 0x12bc3918a518ce6 0x27fe16489fe94a7 0x89c3dd831b0f72 0x24ae4958a3694ab)) (q (w 0xee43e08459044e 0x29662f1849894af 0x15e430e8a5714a9 0x287c3e24a558c02) (w 0x17fa52ac22714aa 0x180430b4a578c4e 0x14c252ec57914b7 0x251c1af4a5f88b2))) (q (q (w 0xc52531c52d14c3 0x11dc2574a658db6 0x29a622c853294cf 0xd8a535ca470969) (w 0x93411b4a6d8592 0xb241234a6f8552 0xf54383866f0d72 0x29ce03e8a7188b2)) (q (w 0xc4a53ac1470969 0x5044734a77948e 0x1c1e3a1870694f3 0x19c43484a7b8d72) (w 0x29f622f85308d23 0x125253fc6e906c5 0x19740044a8186fe 0x213a541c65f0cbb))))))) (q (q (q (q (q (q (w 0x29b44234a8594e6 0x2634536884a950f 0x18ae243862a9513 0xf4a545c041043d) (w 0xdfc4324a8d80fa 0xad41b14a8f90ba 0x1aee33886ba9523 0x9ea36ec6710db9)) (q (w 0x149c3294a938462 0x2a5e22c83d4952b 0x4044b64a9980fa 0x1b4633886d09537) (w 0x2a761c483811131 0x14ca50bca1704cd 0xde42b84a9f9416 0x11641e74aa183f2))) (q (q (w 0x2a9622c852a9547 0xc3a553c6bf04cd 0x17742ae4aa98bc2 0x1c3e38783f49557) (w 0x1cfc3aec75f0eb9 0x2abe29985db155b 0x19b6123866d0d69 0xf3a35aca9f152d)) (q (w 0x11641bf85331416 0xf3a558c84f152f 0x17dc1844ab386fe 0x2ade22c8ab2956b) (w 0x203a514c2d91451 0x194c30b4ab9827e 0x13a42954abb8c02 0x1b243bf8688957b)))) (q (q (q (w 0x292e1258a4a957f 0x158c560c8e30e01 0xbec14882209587 0xbee1648a4e8443) (w 0x1b2438d89c705e5 0x29044ff8846958b 0x15f430085ff0c42 0x89c1dc824b1496)) (q (w 0x2906558884693ff 0x125c558c0fb0fc1 0x1dfc44e871b138a 0x29cc16482430d66) (w 0x137c1d483731482 0x1042b682210c86 0x11d42fa8489003a 0x1940f9837313fe))) (q (q (w 0x92c1df857d0af2 0x89c52a83b903f2 0xdfc5618ab2938b 0x1d8a4ffca8508b2) (w 0x19c637885db0ce2 0x1e8454382c908be 0xaa406489ff108e 0x16ec20b8237055e)) (q (w 0x7420280330072 0x18bc2ff8489090e 0x292c4e285a90b62 0x18041d483730496) (w 0x15f4032822703e6 0x7e452a83bf0772 0xa44182476394ba 0x28dc4e88ac4938b))))) (q (q (q (q (w 0x28d42b049d18202 0x19cc33586d30e96 0x1d2e55986ff0e02 0x1d2e3a589d110c9) (w 0x274616c89d71535 0x1164113874b151e 0x1d2c4e8885c8e97 0x1d8c30e474b844e)) (q (w 0xbca3b1c5790c02 0x4fc47a49d18202 0x27fe19c89d493af 0xb9a382c75f0e09) (w 0x28a45594a3581c6 0x15e430e4a2988b2 0x2adc1074a418c02 0x196433a869f0106))) (q (q (w 0x7a41b480090cae 0x1c640b989d10932 0x19cc34386c70dfe 0x50c36982c5059a) (w 0x23d451b89610276 0x1262525c10105b2 0x177c5254a5d944e 0x226416c820b1422)) (q (w 0x27f439c4a4b90ba 0x2b0e22c8a858a62 0x89c1d4874b1496 0x117c3d0474b8772) (w 0x3245428a4b88b2 0xe8401d846f017a 0xc6c3a585711462 0xdcc520824d049e)))) (q (q (q (w 0x15f403282270a4e 0x1d8c1df83b9091e 0x29542bc82310472 0x1d8e05481d08e97) (w 0xde4335871b0935 0x2b161138ac29483 0x2b1e03e80790f31 0x1262564c5bd0add)) (q (w 0xc52565c57106f2 0x19cc3698acd827e 0xb243ff83630dce 0xee41138ac5108e) (w 0x5ca3a5c74b14aa 0x2b160808a3711e2 0x22567c9370d11 0x293232bc6590cae))) (q (q (w 0xaf450b46598636 0x1cc09d833f0676 0x23d44ea896100da 0xc6c43682d9158a) (w 0x194c539861910ae 0x89c29386010752 0x234c1dc88a10af2 0x29543a5888f107a)) (q (w 0x19ac38d84968e97 0x2b463748364949b 0x12cc395866f14c9 0x11dc11383a9028e) (w 0x19be3a588bb14aa 0x1ada395c8eb0d8d 0x2b4e3468a658ebe 0x51c47d89010965)))))) (q (q (q (q (q (w 0xea456bc47715ab 0x13a42964ad98202 0x125c567816c95b7 0x7a40f689d095bb) (w 0x2b860a1817095bf 0x2a6c32f80230cb9 0x19cc13386c70d7e 0x50c19d833f057a)) (q (w 0x27544b086d30276 0xb641878ac511ea 0x197e3b9868a8cbb 0xd8c0b6868b8dd6) (w 0x20a445a865c8d7f 0x19761138ad910ee 0x89c1d4898d10c1 0xd8c2e98532958b))) (q (q (w 0x1c6c33586e90e76 0xc3c2f084970c92 0x295407d84e9044e 0xc3a335c7810da6) (w 0x1b4c113866b0bce 0x200a335c4e914a2 0x1b9c33986d3159a 0x1f941a886591512)) (q (w 0x19745628a210cd6 0x89c0f983a906e6 0x29543a5866f00ca 0x19760f98a6e8cb3) (w 0xbca335c9290e35 0x5ca337c173157e 0x2b0c14d471b80e6 0x263445183b9077e)))) (q (q (q (w 0xa6e32c82270752 0x225232cc9e30fc9 0x22da3a5c84b14e6 0x174c2984929931a) (w 0x279c50f865893c7 0xdcc1dc83b51252 0x19411381f30752 0x1f8232cc57d0af2)) (q (w 0x116442e49299586 0x19cc373835f0682 0x89c49489fb150a 0x120456188948ce7) (w 0xdcc33985131216 0x1964032822703e6 0xa6c11383a9131a 0xed44ca465994aa))) (q (q (w 0x15e4032860106e6 0x13f420246738afa 0x120425384a50832 0x8da485c373078e) (w 0x26343a5492983e6 0xea4339890b077e 0x7cc032897f044e 0x295414d865906e6)) (q (w 0x9d411b474b8472 0x1940f982390e96 0x19cc56188468e97 0x1d2c48f822710a6) (w 0x15e4300829b0cb2 0x196603289288537 0x2aea339c39d0ae1 0xa6e293829b0af2))))) (q (q (q (q (w 0xd943a5c68b02e1 0x25fe09f88009217 0x9124cac0fd02e5 0x24fc29849e78406) (w 0x29e440749fb896a 0x1ffc03e87f6943f 0x21841df89cc94a3 0x21a411b8273131a)) (q (w 0x185c18e831f10da 0x18040f982270c3a 0x15e403283730752 0x11ba52ac29b0afa) (w 0x76c06280cd015a 0x251e4a3853294df 0x1f6c2748a7386c6 0x1a403d879b14de))) (q (q (w 0xefc42e845914e2 0xb244c688610772 0x27d432e8237055e 0x89c18e831f1262) (w 0x1941d4860703e6 0x295414d81670a4e 0x27d62bc86010c3a 0x15b252ac08f018d)) (q (w 0x29be2dd8a311516 0x3410f83a10ae1 0x101431385ff05ce 0x121c2024a7194de) (w 0x28da537ca6f14e2 0x1b6635b875f0db2 0xb244b84a7185f6 0x2a1611389f094f3)))) (q (q (q (w 0x213a544c7830d61 0x2a14424899f1452 0x9cc13a89cd14de 0x185c18f823704d2) (w 0x7cc11383bf0c3a 0xdcc1d486010c0e 0xa6c2be857900ca 0x212a11bc9f505d2)) (q (w 0x2640664275931a 0xd8c15a82cd0f4a 0x1f940ed87a48afb 0x27541b18341059a) (w 0x1b4c3c186e70afa 0x10dc51082d9146e 0x1941b983c70886 0x8dc4fa829b044e))) (q (q (w 0x15f44f882748afb 0x8dc4fa83a9044e 0x9d454289f4846f 0x180430e831f0752) (w 0xa6c11b83b90af2 0xb1c3d74237844e 0xa6e0a9880e84eb 0x252a11bc2371529)) (q (w 0x18722bec365020e 0x8dc30b46d3863e 0x187a11bc5790c02 0x274c1774579863e) (w 0x4dc03481849297 0x1dfc36a8a36931b 0xd5e1998356933f 0x273618f809f031d)))))))) (q (q (q (q (q (q (q (w 0x175a4e9c31d0c39 0xd8a4f8c64712de 0x257c18a466b8cd6 0x23c40b649f586c6) (w 0x1b22510c31511e3 0x106c2b746c9933e 0x28a621b854a933f 0x5c2537c0fb15ad)) (q (w 0x1ade35b875f0d1a 0x1d22542c481094d 0x17942af4a8b8f06 0x91a55dc2f3152b) (w 0xa241814ac380fa 0x2b16147863f0bee 0x2b5e0ca819712e9 0x1762545ca8b0f01))) (q (q (w 0x155c2c24ad992de 0xf5a571c6010b16 0x147425e4a27944e 0x121c28d84bc95cb) (w 0x2ba624484c295cf 0x125a544ca890e45 0x5aa493c8df124e 0xde42b9416b8d22)) (q (w 0x2bb62cb861c95d7 0x9b417082230605 0x2bc60fc830a95df 0x1872579c4410b99) (w 0x1dcc3ad4af58b22 0x2be63ab85d895ef 0x48c0c78033060d 0x269e4d3855c95f7)))) (q (q (q (w 0x12ba3c0c9410f01 0xc042b949418e52 0x146c27d854c8603 0x2dc05c8a1695fb) (w 0x7540ec81950326 0x2e61d48588816f 0x158a50bc2270b86 0x1d7c3a64aff879a)) (q (w 0x63401881888e9b 0x18042c5861c9603 0x2c1608f830a9607 0x3a432085f70609) (w 0x2c1e24a849909be 0x12c4584c8eb0ed9 0x2c3623b8b0b8c12 0xc2a587c37907c9))) (q (q (w 0x2bc2588c0310066 0x1742c24af181d2 0x2c5609384a69627 0xf5a58bc5fb0605) (w 0x17ec1834b1988ba 0x2c7630285889637 0x154258fc4811629 0x19940044b21882e)) (q (w 0x2c8e03d83d68ccb 0x752592c27306b1 0x1a6424c8495035a 0x1c9c3c187730e32) (w 0x11dc1bf84b10e46 0x1c9e4ae864c8e47 0xc1a3b9c3bd07d5 0x2bdc3b849c5938a))))) (q (q (q (q (w 0x3400581648ee3 0x2c9e52e83d295ef 0x1bc2594c545031d 0x2cae1b086f18de6) (w 0xe40e84b2d8f1a 0x129c1c88222965f 0x4c0af4b31860e 0x1c8c3e4415f82c6)) (q (w 0x141425241638f62 0x249e23b89268e47 0x1a72599c035094d 0x1bc41b1469d8de6) (w 0x22841bf88cc966b 0xe41498222966f 0x7d41734b3983e2 0x18b62d7862c85cf))) (q (q (w 0xe7a1e3c373078d 0xdd4246439f86e2 0xe9e1b883a6891b 0xe8a1d0c3710741) (w 0xdc41d243a386e2 0x17362d585cc874b 0x17022dfc5a90b7d 0x7c411145c18b52)) (q (w 0x87e0f8821e8447 0x882112c1f10449 0x180c30b422183e2 0x28d619a8a349677) (w 0x16e2579c5ab15e5 0x7ac11645b98b42 0xe2e1b4838a845b 0xeba1d8c36b0761)))) (q (q (q (w 0x7a410643af86d6 0x15562d28554841b 0x2bd2107c1e9041d 0x54c18a4b3d8c02) (w 0x2b161a78ac4967f 0x2bba50dc5a91435 0x7a447b427784ee 0x198e331800891ef)) (q (w 0x2232dc65b0011 0x19a401640098cc2 0x198635e8266805b 0xcc2133c6c104cd) (w 0x1c2c1fa43318dbe 0x1af638683f48cd3 0xfd2360c71107e9 0x1c541fa46df8e26))) (q (q (w 0x10d638b843487eb 0x1552265c72f0995 0x1d9c2f445558e8e 0x17a63b485e88e17) (w 0x10d234bc7830d2d 0x1dfc01644358f06 0xcc63bf8330805b 0x1c2a265c77f0995)) (q (w 0x1d7c33e470b8efe 0x1a3e3a1868e8cfb 0x19fa34dc7430d35 0x1dec334467f8de6) (w 0x1a863be86a08cd3 0x198232dc77d0cb5 0x1df435e46618efa 0x1a8e3b586a28d7b)))))) (q (q (q (q (q (w 0x1be2355c76b0d55 0x1d5400446f38ed6 0x99e3aa82668013 0x19da360c7550d81) (w 0x1cdc34946778e6e 0x1be639b86fa8d27 0x198a37dc7370e69 0x1cdc36f46638e6e)) (q (w 0x1a9e37286a68dbf 0x1aba34ac6e50d29 0x1b9433c46af8dca 0x1b8e37286e28cf3) (w 0x72372c8890039 0xdd400e43ff87fe 0xdc61b8801c86eb 0x72386c81b0039))) (q (q (w 0xd9c00e4711910e 0xdce1b9801c86cf 0x721bbc3770039 0x100c00e43f987f2) (w 0x1c4e422801c8807 0x7238ac8810039 0x21d400e471790e2 0x1cd6448801c8e5f)) (q (w 0x7239bc8790039 0x21f400e47438f7e 0x1d5642d801c8e8f 0x723afc79f0039) (w 0x6c202401d8fbe 0x1d9e40f84048037 0x1012008c0110809 0x20dc3b34017802e)))) (q (q (q (w 0x1b9641b86e4880b 0x1c323b3c1f51469 0x20d438841e783ce 0xd9e40e83668e1b) (w 0x15521bbc1f706ed 0x204c389455583de 0x1c4e41987148e23 0x1cba38ac8230e2d)) (q (w 0x20fc39a4717904e 0x1cd641587368e5f 0x1d1a39bc7b70e85 0x205c3aa4743905e) (w 0x1d563cb875e8e8f 0x2aea00ec7d70039 0x26e41b2475f8406 0x24444af835a8ed3))) (q (q (w 0x1dae101856286b7 0x1dee101898f05dd 0x12ac242839306e9 0x1fc23bec505094a) (w 0xcc111477f8682 0x1dea3c1c307138a 0x22323bdc99d11c6 0x234400880170036)) (q (w 0x1e7e0a983108f2f 0x1e343dfc6dd0621 0x16fc14b86408fbf 0x207e20d85f51037) (w 0x141448684a50956 0x21164c382f0906f 0xc1a42dc2d90c16 0xd7a438c21705c6))))) (q (q (q (q (w 0x21e63068875936e 0x21f608a81250e21 0x12d423f83ad1505 0xb344dd48818962) (w 0x222610a8306910f 0xdc240dc81b0c79 0x12ac4918891890a 0x128c20d881a930f)) (q (w 0x26de1bc855c931f 0x237a1adc34106b5 0xd041af4a35920a 0xbba577c7911577) (w 0x137c2964b41929a 0x16242e186489687 0x192a5a2c5f30c42 0x4dc2614b478c4a))) (q (q (w 0x2d2e01e83029693 0x285623d84791429 0xf5a5a6c0fb0935 0x2b3c24d4b4f88b2) (w 0xf5a5a8c173159f 0x1aec1244a9f953e 0x16cc22b8aae96a7 0x2d5e32f8a2e96ab)) (q (w 0x178c18581f90ac1 0x2d6624d849501d2 0x2d625adc2950b7d 0x28525acc93711c6) (w 0x107c5ad4b5d80d6 0x17c431f86410606 0x271c1784b5f8bd6 0x2a0a5b0c99d126e)))) (q (q (q (w 0x1bc45364b638276 0x2d9e308877916cb 0x115c1fa4b69915a 0x2db62988b6b88a2) (w 0x1ac09d86651382 0x2dbe0b9816d00e2 0x130a5b8c5f70c85 0x3dc0b94b738bea)) (q (w 0x2dde09f890296eb 0x175a5bcc33913d9 0x90a5bdc5a10b46 0x2d725bec1eb03d2) (w 0x3ec0b9849700e2 0x1d4c2dc4b5d89d2 0x50c33245b98dbe 0x5cc0b880ff01de))) (q (q (w 0x4ec077816c8ea7 0x1c4035866496ff 0x1d4e5bf87531703 0x2ad43214b6d96da) (w 0x2704496852c96ff 0x17141fa4b8389c2 0x2e162ed85d90b66 0x2db45b5873f0eba)) (q (w 0x4ec1884b878ea6 0x8a4362866505ba 0x91c10281ff0456 0xb7c1884b898492) (w 0x2e225c6c13b1717 0x1dd25c0cb8d1702 0x20e45be861114ca 0x2dec3b886109713))))))) (q (q (q (q (q (q (w 0x13842964771919e 0x2e4626f89b2971f 0x5b25c9c5330bb6 0x16fa5cac0ef0272) (w 0x238424b4b97883e 0x1cec39c8937122a 0x179c1884b998a5a 0x24dc47784971737)) (q (w 0x4fc0b686890d0e 0x12645788560973b 0xdb41b4836f10fe 0x1d4c5c78b6a95e3) (w 0x8e40b3832715e2 0x25143ae86551726 0x1dd4348893711c6 0x1dc43bc876f0eee))) (q (q (w 0x2da429386111712 0x1bac32f8b868ea7 0x20e41b187719706 0x2bc6465888b119e) (w 0x99e1a382670dc1 0x2bc2370c4e716a9 0x2e123a9cb690ea6 0x2bc65c089c116d6)) (q (w 0x14b2341c0090d05 0x2d565b584e389c6 0x1c45b780eb0cca 0x1041d14b6980d6) (w 0x2e1e09684a4970b 0x5b25c4c4810a26 0xd9a5c7c13b01d6 0x2e025c9c11b025e)))) (q (q (q (w 0x2a0a5cfc6dd0d76 0x2da407b81710286 0x1b6c3478b8f16de 0x115c228870f1702) (w 0x138c5b58b9f0f1a 0x130c09b890296d3 0x2e0630283b916df 0x1e345b486b111de)) (q (w 0x116444f8839173e 0x222c46784e316d6 0x24545c04b698902 0x12043a287390dba) (w 0x2da622c889f16d2 0x24544e08b9f07e9 0x171429887450e72 0x20e42ed85d90b66))) (q (q (w 0x2e06465888b119e 0x2e043b089450a61 0x1fba5c0c8cb16d2 0x25625c0cb811712) (w 0x4bc2524b898a1e 0x26ec5c088b8971f 0x3ac33147538ea6 0x2d7422885329703)) (q (w 0x176a370c6e109d2 0xf5c2adc2490ab6 0x1de25aec07d08b2 0xce43b44b9f9656) (w 0x14c25d1c7531743 0x20e437088ad16d2 0x2514465888b119e 0x1bac37789370cbe))))) (q (q (q (q (w 0x22e43f783650dd2 0x1d4c19c83511746 0x189427389748dc3 0x193432585290b8a) (w 0xdfc1eb47539382 0x16c42ea4b6980fa 0x16842d185d49747 0x7bc2af8830974b)) (q (w 0x50c5b141ef83d2 0x2d8e1dc87e09063 0x7525d3c13f0621 0x24544814ba98d3a) (w 0x1d1439c86dd1757 0x1b8616486e0975b 0xc2a5d7c2dd0e15 0x12045c34bb1864e))) (q (q (w 0x1b845b388d6970f 0x2ece15186488dc3 0x2ed61b683690929 0x1922151c2a30c99) (w 0x2eca5dbc5a70b46 0x12f25dcc29f1552 0x2ef63028bbb8772 0x2efe1b583691519)) (q (w 0x28725e0c5a50abd 0x2f0e0f985ab0562 0x43a5e2c29f0629 0x1d343ba410f8d06) (w 0x2f1e34887788d07 0x13ca5e4c60f02e2 0x2a0c39980ef01d6 0x1902075c70f0d82)))) (q (q (q (w 0x15725e5c3090bee 0x2f1c3084bcd8822 0x2f3e1dc857e978f 0x2f025e8c33906bd) (w 0x1041b84bc18b42 0x2b860358ae097a7 0x4400d80170e25 0x814038824897ab)) (q (w 0x2f66240895297af 0x2b4e0b98ad30491 0x2f4a5edc7070eed 0x8a43304bd383e2) (w 0x16842d2855c97bb 0x2f86312864897bf 0x2f8e25384190a31 0x5c25f2c01b06e5))) (q (q (w 0x5c39a4be791b6 0x2fa645b801b0022 0x282e2988a0b07ad 0x2fae37389150c95) (w 0xb8c08d89c51661 0x1bc41af4b31923a 0x2fae5f5835e97db 0xd7a5f7c78d0c95)) (q (w 0x19325f8c65f0dd6 0x1c9c1b14bf3922a 0x2eae4778baa8e4f 0x2fde1b18bf58dce) (w 0x2fe6346870507ad 0x2ef25fdc3bf0b11 0xee41f54bbd8902 0x129c20c83a297fb)))))) (q (q (q (q (q (w 0x3408d8bff894a 0x300e1bc83d29803 0xe8a602c1ff0ac5 0x3ec5cc4c078022) (w 0x25ac3584b9989d2 0x30263828a8c92d7 0x2d224fcc91513f1 0x1e343264b498752)) (q (w 0x30362e1864c9817 0x303e36d868f02d1 0x2662608c2270cd9 0x30561648c1388b2) (w 0x43a528c23914a1 0x5b429681ad01aa 0x1a5c32f894503aa 0xd8c37386eb0dde))) (q (q (w 0x1c41748a51027e 0xb24437882100d6 0x1dc454340d580fa 0x21bc44d88210472) (w 0x1f444c80d50592 0xd8c09f874a81ab 0x35416487ff0e97 0x28243ae8b5c81ab)) (q (w 0xd8c37586ed1446 0x305406a47718592 0x294621b846e81ab 0x2a1e0fa81f10605) (w 0x2d760b988db0a61 0x131e26385f90b09 0x2f961d983bb17c9 0xee4400848116dd)))) (q (q (q (w 0x197c4a289c116da 0x1bac37788ef122a 0x180c16483630dce 0x2db63f988090ff6) (w 0x4fc60bc2c917ed 0x35637080d516da 0x1b8637388ef0621 0x14ba5b6c11b06e5)) (q (w 0x120448e4aad955a 0x306e1dc84be9833 0xfa260ec08707d5 0x101260fc99b074e) (w 0xddc1b981f514ae 0x308e5d586869843 0x16142bf82b11251 0x309e5d68530984b))) (q (q (w 0x11ca614c4c3026e 0xfaa615c3eb1336 0xf8a615cc2b0872 0xf8a616c3eb006a) (w 0x4dc60b4c2f874e 0x30ce08d84a69863 0x14b449cc939092d 0x2d2e5a58304986b)) (q (w 0xdd261bc05907c9 0x2b40e84c398912 0x288c3ae8af09877 0x1bac37688ef122a) (w 0x20a416483630dce 0x35445988b510ee 0x30f621d85cc95e3 0x14c261fc6fd0761))))) (q (q (q (q (w 0xaec1b14c41889a 0x31165da88729887 0x1aae55386ab0459 0x762623c41b0745) (w 0xf3c4374c49827e 0x832625c36b06d2 0x26f45da4285850a 0x31364a28776976b)) (q (w 0x8b2627c3910445 0x47c1824c5182aa 0x3156230854e98a7 0x186a62bc70b0f09) (w 0x7140594c598c9e 0x33414680370842 0x48c0c74037818e 0x14e44d640b3812a))) (q (q (w 0xa3628284aa838b 0xf4a210c5651035 0x16c589453986fe 0x14b449f84b0935b) (w 0x294652880c89627 0x14c262dc5b10ab9 0x1164626c609189a 0x317e047818e98bb)) (q (w 0x22c1ba4c61823a 0x2ab655685d898c7 0x237a632c74115b5 0x15a41114c6782a6) (w 0x1640c74c698082 0xe4c6274c6b8312 0x195c37a838a989f 0x1bd64e282228717)))) (q (q (q (w 0x18944ba4c6d860e 0x1934325842f0b8e 0x31be4758915095e 0x160230cc6010c31) (w 0x1822638c57f046e 0x23ac2584c738eda 0x162c2ab856c98eb 0x31e624084c298ef)) (q (w 0x31d2627cc4f0955 0x14c451f87390bbe 0x2d361bf8b4c98eb 0x31c251eca3d0a59) (w 0x31ee300858b0aae 0x17141d584310869 0xf8a218c91511d6 0x120425144358772))) (q (q (w 0x31fe4e28c6898fb 0x2c62640c3910945 0x1bfc1ea4b1980f2 0x321628286449907) (w 0x12620d7c1af03a9 0xdfc24d49a7934e 0x118461b84c4990f 0x13dc2508503002e)) (q (w 0x51c2594c378776 0x5c403c879c9913 0x1a4c0cc4c8b83be 0x2fc16181d30d86) (w 0x77c0b8879d06c6 0x183205fc7dd1032 0x1a4e64482c39612 0x26fa584c36d06d6))))))))) (q (q (q (q (q (q (q (q (w 0x32361b4836d0202 0x1834647c8ef0ed9 0xb64649c3111923 0x325e2ab85fe992b) (w 0xc541e9823f06c5 0x1d3c37886dd0e0e 0x325c43f8a3b0ea2 0x222c301831f1086)) (q (w 0xdbc1b4836b192a 0xb641784c9590de 0x13643018bba9933 0x5742604bbb89ae) (w 0x326e30184d909ae 0x180c26081371929 0x136426d8c9b1776 0x374174876709ae))) (q (q (w 0x180c26b84d90982 0x136406e84c09777 0x129264ac60309ae 0x326a64ec4a3007e) (w 0x2eec42c831d192a 0x3026604868c9777 0x13a4567cacf02d9 0x24dc24a4c9581f6)) (q (w 0x136461884c09937 0x187264fc60309ae 0x2eec3018ca18b26 0x5b25ddcc9f1086) (w 0xb8c5e94c9f8d22 0x210a651c30b060a 0x329618d817100fa 0x12da653cb350e59)))) (q (q (q (w 0x13a424d4ca9920a 0x3641b34cab81f6 0x32240a38904995b 0x2a8a657c36b06da) (w 0x1c14551c36906d6 0x12cc0a987fa9963 0x223a659c36d06d6 0x5fc2a64cb58c9e)) (q (w 0x32e6163835a996f 0x322265dc5c318f5 0x1cb265ec36d06d6 0x1fec0a984b71752) (w 0x6445d4c36d06d6 0x2eec660c877197f 0x26864d082f09777 0x31ca656c1251959))) (q (q (w 0xfc0984cc38eca 0x136425284a301b2 0x2c2443b4cc589a2 0x4ac1c984aa998f) (w 0x332e09f87fa9993 0x32345d382dd04cd 0x2a40e881db0f7a 0xaf416683390f3a)) (q (w 0xd9c1b1835f04fe 0x3a43ee819b0ff6 0x24dc622849909d2 0x1de43b786f10dba) (w 0x20641b688730c1a 0x66e26883691106 0x32b41b3812b1989 0x66c25280d91726))))) (q (q (q (q (w 0x1f720cdc4d109b2 0x1bc455d4cc58682 0x182c341855c999b 0x1ef2667c36f06d2) (w 0x74c184813f0246 0xd0410c80bb10b2 0x1f743fd83670cf6 0xcd40ce819f0cc2)) (q (w 0x220c40c83f10652 0xc220cec191000a 0x216406c80e3042e 0x67e0d583410342) (w 0x312a668cbd10c85 0x1f72669c44b08da 0x334c2a581df033e 0xb34421819d0f3a))) (q (q (w 0xd7c13f82c9057a 0x333c43f8bd11376 0x1a743838cd10b62 0x18343bc87770de2) (w 0x21ec26884d709b6 0x12920cdc88f0336 0x66c445419d995a 0xdac48b419b9776)) (q (w 0x23ac659419f86da 0x21dc26dc60d0eda 0xc6410b830a922f 0x6ec19e87dc9777) (w 0x19ec06480cd0cc2 0x3043ce80bb0132 0x1ddc4a285310896 0x220c40c83f10c1a)))) (q (q (q (w 0xd7c13f82b5000a 0x1a740eb82a1016a 0x30637883630322 0x198419782dd1985) (w 0x210c16380bb0cf6 0x75c13f82a10182 0x1bc434e835f06c6 0x220c40c836d07e2)) (q (w 0x3060c8836f000a 0x304066c7790c19 0x6ee43d80c18ff6 0xdbc1b6832f175d) (w 0x676240819c8543 0x23fa514c51d1451 0x68c00880af815e 0xf4a5d7c88506ce))) (q (q (w 0x2ebc06e818700d2 0xda41b58b6f1452 0x1b7448a870710de 0x18343bc876d0eee) (w 0x7142604cad8c0a 0xccc19b80dd111e 0x32b40ee81a50346 0x7740d14cad8c0a)) (q (w 0x3356443879c99a3 0x335e0d188ff0152 0x335a5edcbdb0c19 0x32b4244837519a2) (w 0x3a44df4cad903a 0xda41b68cad19a3 0x152a0cec19d10e6 0x2eba656c51d08c2)))))) (q (q (q (q (q (w 0x32b41b381a3023a 0x335e3028bce975f 0x1e7466cc2c71375 0x61c04f809b1086) (w 0x6745d780d901ba 0x2ebe667887e833b 0x67466dc1e119a9 0xdb41b58ca8833b)) (q (w 0x6d41af4ca982a6 0x674659887699bb 0x676161819b0376 0xd9a659cbb510e5) (w 0x1dba66fc01b0022 0x2ed264dc60d1936 0x33864398bb589be 0x2ed44398505111d))) (q (q (w 0xbc20cec1bb033a 0x1a0c2b041bb820e 0x181426146838c1e 0xdbc1b48a3a976b) (w 0x339614a821e99c7 0x254a673c09f0315 0x15ac25449538c0a 0x33ae1c884a699d3)) (q (w 0x190a676c3b907d1 0x1a4c43b4cef8a26 0x30be6168c2e8d27 0x33c606c812b06cd) (w 0x1b74679cba70ff5 0x238c2b04cf58ef2 0xdbc1b4868299ef 0xc9c0fc821710fe)))) (q (q (q (w 0xd44341c3050612 0x33e607180d90c0e 0x1a0a67dc7bf0e59 0x36430381a50666) (w 0x6740cd8cf901c6 0x33d430640e3911e 0x1ef4071885905b2 0x120466340e3833a)) (q (w 0xd9c2828c9d0d07 0xc2410a8326998f 0xb840d44cf5860a 0x3ec3ee835119ea) (w 0x1dbc49b849901d2 0xdb4646860d10b2 0x1ef4439860706d2 0x6743de819b198e))) (q (q (w 0x331e0718367111e 0xa8467cc27f04cd 0x33fe1af8bb919fb 0x24dc48a8cab1376) (w 0x1dbc3b686f10dba 0x2064646860d0ef2 0x34063de83691106 0xbc267acb9319e9)) (q (w 0x3e44224d038da2 0x216416c860d0682 0x69c19a833319ea 0x1ef4303819b0356) (w 0x331c43d8d0110e6 0x38e0ce80e306ce 0x144c0d3c6830949 0x21cc07187dd19e2))))) (q (q (q (q (w 0x223c663887b1a02 0x68a071c19d0f7a 0x21dc2408c9d0a26 0x21da0cec367195e) (w 0x494289898b1752 0x6440ce87bd0346 0x874578419d86ce 0x1ef41848843195e)) (q (w 0x2d2c18e81290636 0x1cec296468386a2 0xdb424a8845926e 0xc7c4ab4b4b86d2) (w 0xdb4310876492af 0x185412c4ba986de 0x8f415a884304ba 0x190451b8363044e))) (q (q (w 0x23a403483391752 0x1b7434886d102e6 0x1c8438c81f90de2 0xdb40808499134a) (w 0x61a657c2d906d2 0x331e08e81d1005e 0x266622f82cd1331 0xd9c66381db0f3a)) (q (w 0x38c4458caf0f7a 0x33c62e9864c998f 0x33d636d869b03a9 0x331c09b83110ff6) (w 0x6a2663c2d90322 0x331a680c6410c52 0x137c341885911fa 0x21cc1b381a31696)))) (q (q (q (w 0x66c071888b033a 0x193c2868d00833b 0x67443d81a311fa 0x676071888b0336) (w 0x6a2341c64f1395 0x6760cd819d066a 0x130a47ec4650a9d 0x13024e5c4c1087e)) (q (w 0x2eb42964cc78c06 0x272c00d4d01827e 0x180c06e80e5110a 0x341e32785209a0b) (w 0x180c26083f70c82 0x1482684c0dd01ca 0x3942608d090a12 0x34141fb860301ba))) (q (q (w 0x342618e83049a0b 0x21dc685cca90ff5 0xbc2682cd051a1b 0x1572687c7650d8e) (w 0x16ec43f864b1516 0x6c28486450b62 0x342c43b84c10a3a 0xdbc1b488850c9e)) (q (w 0x1482688c0dd01ca 0x21dc26084c3087e 0x39468887fb1952 0x143c4c54ca981ba) (w 0x344e16c8ba69a23 0x34142f586211951 0x3416540887e9953 0x67a68ac59114b5))))))) (q (q (q (q (q (q (w 0xb643cf86db148a 0x1fec0d2835110b2 0x1acc124419f8666 0x21fc3bd82030592) (w 0x345e03483690b16 0x210c68b8d070c2d 0x21640c48187063e 0x36419c8351037a)) (q (w 0x180c26084c3087e 0x21dc0d280dd01ca 0x67e6548333033e 0x23a40ea869b0d9d) (w 0xd443fd8859027e 0x6c6888873034a 0x221426084c3087e 0x37407280d90322))) (q (q (w 0x341e30183330672 0x21641a88a6f0fb9 0x32f439686d111d2 0x69268bc33906d6) (w 0x6fc25241a58666 0x21dc68b8873034a 0x1ef407280d91a0e 0x66c0ce8ca9033e)) (q (w 0x129a071c0e31116 0x12920cdc4a50832 0x1d342b0419d97c6 0x1cec534419f8d9a) (w 0x1b841af41a5926e 0x2f8e1638362837f 0x32a61dc85911335 0x296a071c0e3111d)))) (q (q (q (w 0x29b44214d078b16 0x346e28184aa9a33 0x347625e80630981 0x16fa68fc4d70351) (w 0xc2442c4d218836 0x238c0b78ce301d2 0xf4c38487010d22 0xda41b5807d027e)) (q (w 0x9de18e82769a47 0x19ec03d80bb03ad 0x28dc5ee82490452 0x20641f8833f0592) (w 0x1b4417780051106 0x1d4436e86bb0d3a 0x216416c8a3b0406 0x88c69187bd04ee))) (q (q (w 0x9b419483350666 0xdbc1b487fb0352 0x38c00580130322 0x164443785931086) (w 0x347205dc58b10fe 0x38c05d84d909ae 0xf0425f40bb8c06 0x32bc26f8b4a84ef)) (q (w 0x180c30e831f0f7a 0xca659d864f10f6 0xcd630184811a39 0x2e9a1e0c69b0db5) (w 0x17321f8c13f19ea 0x16142bf8235088a 0x10e424380168cf7 0xfac4cd84c3097e))))) (q (q (q (q (w 0x2d2e02d80610c06 0x135c2c384450a41 0x180c2618d1d00c2 0x185a5eec5f9078a) (w 0x2f763018bdd196a 0x1614030867b097d 0x32be30183c50cf7 0x2ec1e28bdd0cf5)) (q (w 0x130a05dc60301c6 0x23942ea467b80c2 0x32c44a04bdd8aba 0xdb41b5859110de) (w 0x216467188429283 0x31ec4e9831f10fe 0x19340a385c30f7a 0x2914471878b120a))) (q (q (w 0x2504300861d0e4a 0x30f41f54941895e 0xf4c4768c889963 0x210c3de8cf580fa) (w 0xdb41b5831b063a 0x164430b4d2386d2 0xdb408084989a4b 0xbf43914d2786d2)) (q (w 0x187c2f585ef0c82 0x185a694c5050c2e 0x243414685ef0aca 0x34b6286888e9a57) (w 0x3302697c6dd061d 0x2f6c55140bb8176 0x2f6e1a082f09547 0x2d0c2524cc185b2)))) (q (q (q (w 0xa9467c4d318902 0x74c16e836306be 0x220c40c8acd174e 0x74e34e86dd0de2) (w 0xd8c1af8bc519f9 0x1b7437888831032 0x349c0e987fa854b 0x25146988873192a)) (q (w 0x18343b78777126e 0x32fc43b819106d2 0x222c348816d01d2 0x222c06687bd0176) (w 0x12045c440cd8176 0x324e2f08c9283a7 0x3363de8ccb0199 0x120464ac1211325))) (q (q (w 0xdb416c8cc2997f 0x3040664cc386de 0x1292060c0bb1116 0xc22066c4d909a2) (w 0xfa2129c30504a6 0x135c0d14cf9877a 0x2ebe2dd8bae8347 0x220c40c8cff06c5)) (q (w 0x1db437886dd122a 0x33f630687790ede 0x33fe2f585f51a39 0x1a6c2f0878b0c95) (w 0x1fec09f81d507e2 0xc421f8c1910f7a 0x19121e0c1d50782 0x16c45d74b219642)))))) (q (q (q (q (q (w 0x143419983370c86 0x14740d181a9002e 0x68e009888509ae 0xcde0ad83c5097d) (w 0x34725d7c34110b5 0x68c19b4d278c0a 0x38c685887707e2 0x30443d80bb1116)) (q (w 0x30616c870a8177 0x223a071c5070949 0xe3c1f240bb8176 0x141c62241a388ce) (w 0x332c645433789be 0x49c1c884aa87e3 0x310c15080be9917 0x1fec3ce813f06be))) (q (q (w 0x126407d87dd03be 0x1bc4348869d126e 0x220c1b687790ede 0x1e1f98369000e) (w 0x1fec3bc813f193d 0x122407340bf8c1e 0xa860ac811305c6 0xfce262895b002d)) (q (w 0x337a4adc4850949 0x9da621c885002e 0x68c1f9427782b6 0x68e045815b0776) (w 0x17021f9c885122e 0x10c2b98c9f8532 0x17e42428375043a 0xe440938505162a)))) (q (q (q (w 0x15d2665cc8b0a06 0xfb266fcc9f0b1a 0x34ce2308d318b1a 0x337c2f984f909b9) (w 0x48c10e80430ae2 0xa84243851b06ce 0xfcc6998c430176 0x4dc5864cdf8b1a)) (q (w 0x44c171848b01ce 0x155c2b8821d06ce 0x310c2c68cdf10ee 0x332c4398d330176) (w 0x34c2073c81d07e6 0x1da2073c0e708ce 0xa8448b47698592 0x39c1ca82a186ce))) (q (q (w 0x33aa073c3f30176 0x2541504ccb890a 0x39e05d83f301ce 0x1f741af83390395) (w 0x1bc449b849901f6 0x18343bc876f000e 0x338405d836906da 0x155c2b842a1891e)) (q (w 0x39c15087bc87e7 0xa861b4836d19a2 0x30de2408c370945 0x2e4c61b8ad510ed) (w 0xdb4442836b01d2 0x17e42c68a18986f 0x12ac675828d0a06 0xa844398391186e))))) (q (q (q (q (w 0x39e44280e70f7a 0x223a150c4811a19 0x270a150c2a10e46 0x14745de4cdf8a36) (w 0x21dc4478cdf002e 0xe34250849f1612 0x49c5c987bd186e 0xa8605d88850542)) (q (w 0x2e4e1b4836d137d 0x30de07482a110e6 0x33860c783191a31 0xb2c1718ba10611) (w 0x254421879d06ce 0x338404f809b0116 0x1bc4471856103f2 0xda430587790ede))) (q (q (w 0x39c43f8cdb06de 0xd440e540e7986e 0x1e00387dd0a1a 0x2e4c30780fb111e) (w 0x21cc61b80e70f7a 0x1a073c0bb0542 0x2ec5c9860f01f6 0x1c8c2408692800f)) (q (w 0xdb41b5800710e6 0x4dc5d54007911e 0x1e740f081870543 0x312c1e9845d00d2) (w 0x18243b687770e0e 0x39c437836906d6 0x1ef2003c0070f7a 0x2fe0748127017e)))) (q (q (q (w 0x3a405f89bf10e5 0x1e1b4836d000e 0x21cc1b4836d19a1 0x39e4d08498817f) (w 0x310a349ca030f39 0x21dc4d0c51b0a3a 0x1a4c669854b095e 0x1a4a4dfc36d06d6)) (q (w 0x72c19c89bf015a 0x41c3ee81dd0392 0x1c1c622849909be 0x1ef4378893711d6) (w 0x1de43b7876d0eee 0xda41b6860d191a 0x2fc43988590176 0x10744df40bf800e))) (q (q (w 0x12ac0e581c90672 0x1bc428380bb0242 0x1c1c3b688eb0ef2 0x2fe05f860d0eee) (w 0xb6405f8cf30f79 0x216430687790dba 0x77c66a40bf800e 0x2aec3ee40bf817e)) (q (w 0x18343bc86f1017e 0x190a003c00710b2 0x216c3b683391752 0x18f205fc2d90c16) (w 0x104c20b84a30bea 0x310c24189c28d27 0x2541f249bf8d26 0x2e4e65a85489577)))))))) (q (q (q (q (q (q (q (w 0x2e4c5d0c509111d 0xfdc4bb85249727 0x2e4c65a831d07f6 0xb1c2be88729753) (w 0xc7c0bf88431a22 0xd04447852512ee 0x7840ee879d0fba 0x216416c8cb50aa2)) (q (w 0xfdc5c98ba11752 0x164c30b4b9387f6 0x32d45d4c6031743 0x32f40a38cfa986f) (w 0x30dc1904cd185b2 0xba4668887712ee 0x1c4458cb50f7a 0x30de003888b1726))) (q (q (w 0xc6c09f8c171085 0x334643b89770ff6 0x334e26f85031889 0x1e7449280771085) (w 0x1f741f881df10de 0x51c1b58a6f11ce 0x21bc652861a87e3 0x12ac0cd838d0bde)) (q (w 0xfc4439816d01d2 0x1a4449b8cd30aa2 0x32f40a3872d0e4a 0x1ef46688b930f7a) (w 0x1aaa1f8ccb51726 0x220c40c82c50592 0xfc442c46ab800a 0xfc6003888b186e)))) (q (q (q (w 0x329240cc3690935 0x1a441df84bf026e 0x32f443b88190e42 0x1414621887301f6) (w 0x152426f888f09f2 0x1ef42c8886f11d6 0x34b43ee4819863a 0x21dc4d085491032)) (q (w 0x20662c8886f1a46 0x1542441c1dd0641 0xbbc6628883066e 0x1d443a786d10e3e) (w 0x216416c8a3b0406 0x8e42c5887f1032 0x1c445836f06d2 0x164c421433787e2))) (q (q (w 0x1c445861b066e 0xcde003888b0c02 0x296a1f8c147121d 0xcde003888b066e) (w 0x1c7e0038a5b1115 0x1d3e166845d0bb1 0x186c18e8bbf0f79 0x21fc4218a3b10b2)) (q (w 0x16442c5859310de 0x1bfc3a4871f0c02 0x222c1b78369066e 0xa5c2e04337800e) (w 0x222c65a83368e3f 0x2b8c6824337800e 0x1aec49b8247044e 0x1ec1e887090e02))))) (q (q (q (q (w 0x10dc437879d0596 0x21cc621846108ca 0xdac26f850509f2 0x2066225836906da) (w 0x2b8c2c485f31035 0x1c2435d8247044e 0x1e74165807b07a2 0x119421d843710de)) (q (w 0xda41b58c4308c2 0x11c2441c64f0896 0x165c3de88e783c2 0xa5c43b85bf1a2e) (w 0x190431e848710e6 0x100431384dd137e 0x185c40c854d1106 0x223c32783370176))) (q (q (w 0x222c30080071116 0x26846864819800e 0x32d45d048199032 0x206442180071116) (w 0x2066003888b0c02 0xd941e88a090dd5 0x164c42182c900f6 0x19142f583390c2e)) (q (w 0x223c1b4836b0c7a 0x105422580071116 0x1e74233886f082e 0x32d419b881908d6) (w 0x25da003c0071116 0xb242ec4337863e 0xdb41b589408f3b 0x309240cc00710f6)))) (q (q (q (w 0x3542ab8ae31696 0x21ec442831b1086 0x21dc1dc8603000e 0x1b7460540d58b22) (w 0xc4429885d31107 0x254c09b8bad17ee 0xb6419488730902 0x59c06a88590642)) (q (w 0x2bd42c8800710f6 0x223c40c88770c06 0xca6244895281ab 0x180c6128b4b0b09) (w 0x338a4a0c5910772 0x21fc09b8bab0e92 0x25042fc855712a6 0x255c4e9884310b2))) (q (q (w 0x22142c880d50f7a 0x35640c88770c06 0x178415e86ab061d 0x1aae3248be10bb2) (w 0x157240cc31b1309 0x2cd41b783690ba2 0x1aac2e18c7b10fe 0x1bfc48a87070ec2)) (q (w 0x1c0447187090dba 0x21ec43784591896 0x193206ac0d5000e 0x155c4a046ab925e) (w 0x20662ce8818910b 0x21d6306833910e9 0x137c0b989f30a65 0xa92497c4a301d2)))))) (q (q (q (q (q (w 0x323465587fb027e 0x24dc3bc836910e6 0x1c43d860d0ede 0x129a152c0d51116) (w 0xa941c88481125e 0x1de43bb8691128a 0x2c24306858d10ee 0x1c43d8aa310de)) (q (w 0x20a152c0d51116 0x1a940b9867714fa 0x2fc42c8af1041a 0x2a8c002800301d2) (w 0x2c2466785b50b62 0x25143bc8691111e 0x1dbc47185610eee 0xdbc003887b0c1a))) (q (q (w 0x222c152887f06d2 0x69c445400381aa 0x2dfa002c00301aa 0x32ac42c87dd06a2) (w 0xc0028873191a 0x24dc4478ccf0b62 0x1dbc471856103f2 0xdbc003887b0c1a)) (q (w 0x222c152887f06d2 0x1ddc4a28b4301aa 0x222c003887b0c1a 0x18145b7400381aa) (w 0x1de43b686dd122a 0x2a8c43783b30c1a 0x354445800710f6 0x2fe2c683e8800b)))) (q (q (q (w 0xf8a002c4810009 0x1462141a78722 0xfaa002c50f09fa 0x1448b42a5876a) (w 0xf92002c0d51116 0x56c25f808b0872 0x16002888e8ff7 0x137c0028c9b10e5)) (q (w 0x354445836906da 0x1264176835e800b 0x33343ee8cbf10e6 0x1bc449b88e30ac2) (w 0xdb430587790ede 0xc3de836f06d2 0x222c6858877111e 0x6ac67e491781aa))) (q (q (w 0x24be06a888b122e 0x21ec24784e91965 0x268606a888b000e 0x222a4dfc1271315) (w 0x13a462280d5137a 0x26fc439892f0fba 0x21ec43f891710b2 0x1400187bd000e)) (q (w 0x31f243fcd0b10ee 0x21d444549178722 0x1954320492f81aa 0x1c6618621125e) (w 0x1444780d51116 0x72c0ed8cd4925f 0x26843ee8351023e 0x21cc05d892f10b2))))) (q (q (q (q (w 0x21bc00187bd122e 0x222c003887b1546 0x21dc43f888f01aa 0x91a001c0051a16) (w 0x121c2604005844e 0x15c4672856c800f 0x45466540bb8bf2 0x1ef6045818c81ab)) (q (w 0x128a3eec2c91655 0x49c183486f8a0a 0xd401f818a90e7 0x24be1fd852090ff) (w 0x268630882cd173d 0x26f610b8113060d 0x87a4f9c09f0319 0xd441844aa38526))) (q (q (w 0x2c2604883e495eb 0xf8c616841b074d 0x2cd648483129657 0x5c008801b0e2d) (w 0x48c38b4b4b9156 0xf1461c4b6f8226 0x2dfe30284bf0982 0x2e4e28580ad0391)) (q (w 0xc0a5cfc2ad0b99 0x2f625d0c21705c2 0x10410f4bbf8c0a 0x15bc2b6829117b3) (w 0x3d40848664986f 0x5c00d87369873 0x199a621c7cd0022 0x337a622c4850236)))) (q (q (q (w 0x5a625c4f9090e 0x190a646c46108ce 0xc062fc85f50602 0x23bc0a389090621) (w 0x1b743904c9b91d6 0x25662818958994b 0x1ac44778acd0fe5 0x1ed40f582c916fa)) (q (w 0x1b6c52288de959b 0x32d648881531967 0x7ac18f89ef1021 0x7ac69749ef83da) (w 0x26c4104cbd83da 0x29f4298879508b2 0x27bc0c58cbd0e8a 0x1e5404c881093df))) (q (q (w 0x27ba53ec2cd0592 0x19b440849ef81d2 0x20b4327883c9987 0x25c459f49ef93de) (w 0x33363f981eb198b 0x5640f380931985 0x1a40f58ccd1052 0x20420f3ca7d00b2)) (q (w 0x1e5253ec31f182e 0xd043ea81db059a 0x23bc373836306be 0x2df2661c1eb062a) (w 0x33361648363140a 0x18742c98ccf9022 0x79c661818e99a3 0x34220f3c13714fa))))))) (q (q (q (q (q (q (w 0x7b40f585f113fe 0x79c40a831d19a2 0x23820f3c0e913de 0xb0e16184b11242) (w 0x2df24f7cbc702d9 0x2fc40b649ff8592 0x2226097888894fb 0xb0a5bec37f0ac1)) (q (w 0x255425842c38282 0x2fc603b8172978f 0x7ac648cc91061d 0x193c4bb4cc383da) (w 0x334e661883919a3 0xc7466accc31071 0x20e2669ccd319b7 0x14144df4c919922))) (q (q (w 0x33863008c5899bf 0x1fca671c5fd060d 0x323c18947f382a6 0x7b40f587f30c1e) (w 0x20e466988290fe7 0x20e2669ccdb19c2 0x193c64847f38fe6 0x912648c1ed03d6)) (q (w 0x7a40f681eb12d6 0x324430f831b1022 0x1f524b5ccc31072 0xea4341882914de) (w 0xfac41285eb0c06 0x1e542368d290c2e 0x1a403e80771042 0x187c18d881112d6)))) (q (q (q (w 0x20e46488cd30f6a 0x334c56640779986 0x20860a383128f2b 0x1dc3ca85931021) (w 0xc9a03bccc31072 0x120467547958472 0x25ae22585309073 0xc3a537c557179d)) (q (w 0x2b360f681eb1106 0x17440f681eb12c1 0x2b342e18c7b03de 0x1d4203bc077105a) (w 0x1de66a8077197a 0xe820f7c31d12ed 0xc7430d482d8836 0x7b40f58820959b))) (q (q (w 0x18742f888729043 0x1de03b883c979f 0xf1a598c4851661 0x2082648c5810882) (w 0x20540f48a9b1266 0x1b441774cbd80ee 0x334e19c89b29987 0x336e21182990b7d)) (q (w 0x205447781eb146d 0x1b644ff4ce580ee 0x7ac18f86d99022 0x205465e87b519aa) (w 0x164c30f49ff80ee 0x27fc6668811197b 0x79c3da481199aa 0x7a40f68adf05e6))))) (q (q (q (q (w 0x1b244ffc077102a 0x204403b881503d6 0x143432046c999aa 0x190428987d49023) (w 0x267417783390682 0x7ac2f5830f0daa 0x1dc40a81e903da 0x185c41e86c9104a)) (q (w 0x24143c689ce8d93 0x33ce0a38ccd8dba 0x254436a48219042 0x7a40f681eb061e) (w 0x79c0f4c077102a 0x164c36488210f6a 0x15420f3c7f3199e 0x188c38546c98872))) (q (q (w 0x1fce20484f28e17 0x144c4c580e903d1 0x20f44ea83410faa 0x1dc40a81ed03d6) (w 0xbba0f4c1e71052 0x1b1a0f6ca650d9a 0x27fc41247d599ca 0x1b62410c7d503d2)) (q (w 0x7ac56f87b5066e 0x79c4148077102a 0x20843ea81e9104a 0x79e0ac832880ef) (w 0x1c8a0f4c5091641 0x1dc66a41eb8902 0xca61b7855480ef 0x331a19bc423193d)))) (q (q (q (w 0x49c5b7436f8902 0x1b663008c708aab 0x325a349c4150d25 0x77c5c947b58c02) (w 0x205618c89bc8fab 0x2cc2410c31d179d 0x49c4c348258032 0x16e62d085b89053)) (q (w 0x148a41ec5eb1689 0x161a28fc51f0802 0x2052291c5830bda 0x1214600458385c6) (w 0x10c622784308b0f 0x20561f4803f183d 0x254642a809d0f59 0x261e42a808d1119))) (q (q (w 0x26224dec0d715d1 0x139c1fa49ff8406 0x3dc5c04adf89c2 0x17d46744ae980ee) (w 0x144c32086451796 0x12a2590c12d06a2 0x19142fa82951a42 0x4b41a889911796)) (q (w 0x336c0e84b318a26 0xbca5b7c645168b 0x289c24a4b818416 0xe2a513c47706fe) (w 0x340d4438b80ee 0x2e4e59c8223039e 0x2f3e31385011321 0x21ca600c41b0c89)))))) (q (q (q (q (q (w 0x17bc2f88b1518fe 0x31c618e81270c36 0x2cd647788eb1669 0xbca63fc9011911) (w 0x240446f419f833e 0xcac187490182da 0x1042b483a2993f 0x5be0a3816e8ad3)) (q (w 0x2f52663c2ad1879 0xc646294bd59192 0xdf42d9855c98a7 0x4bc5b64ccf8bc6) (w 0x195c340810a96db 0x48c62f410b80ee 0x564089818898bf 0x49c37a887299ab))) (q (q (w 0x33960a989ce8deb 0x190a364c6c90a99 0xa9c2ec4cfb8a1a 0x238c3af4cfd853e) (w 0x176414085b89a0b 0x1b841ae42818baa 0x1440ab46e185b2 0x161a0abc311061e)) (q (w 0x12fa438c11b10e2 0x1932685c05900ba 0x16d44ba4ad995b2 0x1dc2b0855f081e) (w 0x18141dc8ae6881f 0x2c261c98b0895cf 0x12c2323c6230c8d 0x324c3244d0d8282)))) (q (q (q (w 0x345e37e83ae9927 0x346623584650021 0x5c2691c5f90951 0x10242964d298282) (w 0x1dc05b4d2d8a62 0x2b5e03b8ad6816f 0x195a3a9c0770ea5 0x1dc004465780ee)) (q (w 0x196e03b865a8013 0x199250ac0771429 0x1dc541466580ee 0x198e03b86629507) (w 0x1b12361c0770d85 0x1dc55346c580ee 0x198603b8660954f 0x25d2440c0771101))) (q (q (w 0x1dc133497580ee 0x3ae03b80ea84cf 0x20c2087c077021d 0x1dc637483180ee) (w 0x1de03b8c3898df 0x30e64ba837d0ab9 0x34be088811d1119 0x276a699c1370961)) (q (w 0x1ab41164d3593ee 0x1b043994d378cc6 0x199269dc7f31a73 0x3c40ea81d7009e) (w 0x75a0d6c103035a 0x1dc0cc81d5009e 0x1cc40d687f301ea 0x10ac1fa86690d2a))))) (q (q (q (q (w 0x168c29685311a5a 0x1bbc4a286e70d2e 0x6b62668520809f 0x29ba0ebc4c3087e) (w 0x198c36146698b1a 0xd7c001804e8d2f 0x270432586251a6a 0x4044ed404f8c9a)) (q (w 0x1fce11382588e63 0x29be450845b0f5d 0x1e3269ac07707e9 0x19d2027c04f17da) (w 0x80c041c0830cae 0x1a9269ec2f31702 0x904011820f0cc6 0x90608089d11a7a))) (q (q (w 0x176269ec45915b1 0x138461a4d3f88b2 0x350e0a389009a83 0x6c00880170e85) (w 0x19941fa4d459182 0x11341d583ce9a8f 0x300620c8c009a93 0x7426a5c20305e5)) (q (w 0x2a4a14cc299052e 0x35362918a9383e6 0x353e1d680770651 0x16120a0c1411201) (w 0x24063028233078a 0x152a085c0d30215 0x6ea6a8c41f082e 0xdec6a341bb8682)))) (q (q (q (w 0xe4c09284aa9aa7 0x355e09784a89aab 0x18fa05cc2270171 0x16226acc5a90b5e) (w 0x3a44b64d5b844e 0x28dc09b823d030a 0x8f603482d90622 0xc424b6c2030491)) (q (w 0x2c524c6c249131a 0x31ac1828ca30bfa 0x1bcc1d74d5d824e 0x356446a46f38e1e) (w 0x63406b818e9abf 0x358e2cb856e9ac3 0x35840c6815b0dc9 0xb640f682488dcb))) (q (q (w 0xea429141ed8406 0x345e3328d169ac3 0x359646a8cef0fd9 0x359e18985e71911) (w 0x7e4101856f1191 0x35a62d685a90492 0x2f662b78bd90ad9 0x24a23dfc1370f7d)) (q (w 0x54c5fb4d6b80c2 0x35be0a38bf69adb 0xdca25ac9050969 0x76c0c3811d0222) (w 0x357e19c8d5e9ae3 0x1de43b686dd13f1 0x32226b9c60d13f3 0x1de436e81471736)))))))))) (q (q (q (q (w 0x1fb25cdc76d11d6 0x12044374c8999f6 0x14142408c9c9aeb 0xce41a08d649aef) (w 0x157a6b2c5a90b5e 0x1b126bcc283050e 0x202a6bdc33b067e 0x26c1f54d7d827e)) (q (w 0xbbc10188c89aff 0x360e11c82d29b03 0x1e326c2c5050aa1 0x1f41244cc39986) (w 0x19ee032867a9b0f 0x23026c4c2ed06c9 0xd542868d8b8db2 0x9e42d5826f063a))) (q (q (w 0x2cec45b4d8d8b5a 0x16ac2d686d89677 0x3ec47d8b3a9b1f 0x141428688ab0fda) (w 0x36343e68d8f1182 0xce41af86eb0cbe 0x16bc2d4863d1ab2 0xc1259dc61f11aa)) (q (w 0x193c6c54d8d824e 0x2cee2d685ab1676 0x241448487df0c99 0x2cec46a4d8b828e) (w 0x363e04c87aa9677 0x2b062ae8ac1079d 0x364659d859310a5 0x35ba6c9c5911675)))) (q (q (w 0x304c44e4d958592 0x304e6c882c91b26 0x36462da85b312e9 0x1a2e1b1868b1a51) (w 0x1f7a4d5c9ab0c95 0x143431e47df9212 0x176a6c9c5a90b5e 0x316446a4d9788aa)) (w 0x304e3008c131182 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,1333157302144147464),(3,1108007568822427798),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(22,126033025614159698469126149),(27,66800826099900788803485832),(39,53330340913183),(59,15089819494550180372486),(65,178283314408939000453610389508),(87,544759511306622050728527675525),(89,7416419879479216906373),(91,5801031609881605718614593148952580),(92,1108016365384032295),(93,70126147096801536703266948),(95,1031434828875595912),(96,1878068121400131637),(102,120410818699412),(106,1031441426146336915),(113,1013427028240867476),(115,25692699239116721896177684),(117,17614157431096058850378155918396276740),(133,163423802254450953630540414980),(135,207993875794555023565875363844),(160,391859898905993236),(171,93702007797175801308446738),(175,14362542231),(177,4624775672867229156976578502262806),(181,1950072384023330824),(183,1261055726097432584),(205,117112082899092),(206,76170591758968490734878868),(207,30528992813381748808515604),(209,70730610069669692843434119),(210,187473242849353),(211,8560320691627848442054),(214,123160269398222),(215,10551956478464394240022),(220,102265387180181),(221,1387155418031472669),(223,4026941462),(226,9335178524913900683425),(233,1139528917520589001),(235,74357203052068943492169878),(243,118210990121107),(244,9445872500153832145056),(245,1139534415213011092),(246,3726512548007251353608),(247,1153058408234393753),(262,10773132750418941878276),(263,10773348923201055662084),(271,810742502202318980),(272,1026924631305814181),(273,1026915284316102788),(274,1026919682631049348),(278,1324083581899038726),(283,136902553690209),(286,767615918434168576065600299017),(288,28134854398303107606191469139650165886612687364102),(297,8597029514596345782420),(307,32038784983802034472189980),(314,138548129177641),(315,999917328669024391),(320,911157118063833467322133741634),(322,10773389459995748507652),(326,1139534415078654100),(332,8744747577974843482260),(333,16912146455),(336,3383447),(337,25635987503),(338,1044949476652425352),(353,66526292205593),(371,102266662445202),(381,1333121018595975206),(384,626468994951359375908892221589),(404,27381235811),(408,15385134029617613914138),(410,1121518367436087431),(411,16913375373),(427,1135011022027194523),(429,391842307860848669),(435,80273342496835),(439,1121518367436087446),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(453,247610980104290664207699984388),(463,1026937276964864197),(464,954875284611965060),(465,1026932878649892996),(466,1026937276696404100),(467,1026937276964839556),(471,1468216364308684806),(472,1468220762757849094),(480,27489871282198),(483,963883583378350214),(504,170430141210649),(505,127558718357668),(506,15053020595190753755202),(508,923326993851793540),(511,932334193106534532),(513,986377388634980484),(514,119860593524899),(519,59152795997940253360276976861945643044),(528,633901773896644844117984641221),(536,227054990254153),(538,1044953325010231492),(582,981902380739747986),(602,5839044630),(607,122060220711062),(610,1013428127551529110),(611,74357498195467223541530774),(613,15385134047211947704346),(621,8120885315),(625,193520556793885),(655,15034212566),(657,130857454583974),(661,3579082728199984545812),(668,12101519022649973981192),(682,815235655193903188),(685,911213333151293993680575471624),(692,1049450876786745509),(700,1153058409375146137),(702,3136216737648679976989),(705,1031423831812808851),(707,1026937826452086931),(732,32946918338680239438708780),(735,130307430383788),(736,138554371571884),(742,16040706222),(756,1945622115810689074),(780,140754200363192),(789,9076816018191838306482),(790,138555311210682),(803,25636487259),(811,1751936540138848260),(812,109413085282471),(813,1769950938648330244),(814,101716705206406),(815,3449113),(816,1769972931565568044),(817,1823994134176776196),(818,1842008532686258180),(819,7748447747163028619411),(820,1108016365586538697),(821,2793520),(822,26391030841352),(823,1955580071587468181512),(824,176478864670768),(825,8560320698775009263749),(827,3318025),(828,3350793),(829,1108003719927357575),(830,3481873),(831,3547409),(833,9335178538108174377117),(837,391839557940879368),(839,3514649),(840,3547417),(841,1153060607123661005),(842,3350811),(843,262463237744553761983627837444),(845,3514655),(846,3547423),(848,3219749),(849,3252517),(851,3350821),(853,7382769744),(855,3350823),(858,3579082725450735730696),(859,163279154626568),(861,3547433),(862,14499618272979467206722),(863,26389956968468),(864,14794766178158820032578),(865,1819512527466643500),(866,1842030525603495980),(868,1153045214430617760),(869,454896551270359060),(872,3547445),(873,1121531562716111001),(875,3449143),(876,1121527164670066785),(878,3547447),(879,14942340130748496445506),(880,32988905996310),(881,3350845),(882,71032324831061461756346500),(888,3547457),(889,262470492037476336092599304198),(890,564565040003244952883033219204),(892,3318087),(893,3318109),(897,2695216),(898,3481929),(899,3514697),(901,1878054926790836274),(902,80273342496875),(903,14610298737421724516418),(904,756685010740740136),(905,1026900988382969956),(906,900800198816596040),(907,954843394345042004),(909,1261048029516038149),(911,138554371571901),(913,1139534415078768788),(915,901168),(917,2810165),(919,138548264091780),(920,382838957232504857),(922,963850593599782998),(923,684627416702812184),(928,2891897),(929,1008886589873487968),(931,810728206269186100),(933,26390359646216),(934,3481957),(935,202317522083857),(937,7748752010422708280649304978604076),(938,657604719426961424),(942,3481969),(943,107605761626495690282967060),(945,66497856775238581375606917),(946,1860053722890649650),(947,12081062043),(948,8120664105),(949,13134568224770857803817),(952,454916893577650201),(953,1044949476249239687),(957,15385039458423552778281),(958,76472860084835697019748486),(959,138548934582325),(960,3137845),(961,68915560935102388437680265),(970,136351858229289),(971,1117012568181407864),(974,202317522141225),(975,170430141186079),(986,1126036811409932466),(990,7416419867933875028103),(991,29059375154),(1002,8301958157414907936913),(1006,29058629673),(1007,210579428663318),(1017,6789194545579271716903),(1021,64987400661665223802036359),(1022,80273342496798),(1032,9445872513899069669533),(1034,70126110207819738898407560),(1036,1121514518205604009),(1037,9445872513899271258316),(1039,77380587575316034992365765),(1040,9187523500931043066009),(1042,7859218300092588294291),(1044,66498779207020608142491780),(1046,1067469673342738564),(1048,1787965337627713540),(1051,9445872501804441968788),(1052,1031442526463664276),(1054,210023566852262),(1058,22884917340),(1069,66524480446484),(1079,1139534415078768836),(1080,7859213796492960931987),(1081,7859141737249454194841),(1082,1548409),(1084,991292),(1086,7859069664260307075112),(1087,887310291930628229),(1088,119998505561551667107905540),(1089,2547822),(1090,9187532516928672833704),(1091,991249),(1092,7859141737249454235781),(1094,1116972980930379896),(1096,7859263343234412232836),(1132,626473226892776360600414953525),(1133,2892057),(1134,6936804533563372576901),(1135,188022327517206),(1136,3129427),(1137,3416421),(1138,3023205),(1139,68009789020199388517245081),(1140,1387155418501259289),(1141,3383639),(1142,2810185),(1143,3383607),(1144,170975736021012),(1145,29138736037908),(1146,46732801155094),(1147,421967749281312230811522458248172875595780),(1148,130857454428326),(1149,153937466564628),(1150,9445746397715132317841),(1151,66498963579883003948712076),(1152,1044959372793684103),(1153,25638125590),(1154,2809878),(1155,9150274186628532469809),(1156,188022327238678),(1157,270242367599198216),(1158,9445872506202152935572),(1159,20804182038),(1160,170430141210655),(1161,122060220809366),(1162,3383679),(1163,1031445275377049801),(1164,5839142934),(1165,5839167519),(1166,959382182841196677),(1167,1121531562716209321),(1168,3137657),(1169,990909030104211609),(1170,1153058407294869673),(1171,414379000178327572),(1172,95668787273862),(1173,53331683090470),(1174,3137889),(1175,123160269275341),(1176,833250051756556328),(1177,2548021),(1178,1603336998251692068),(1179,3416405),(1180,1589821251701587988),(1181,8707894651363880632489),(1182,3448953),(1183,2892119),(1184,9187532515279405392040),(1185,9076843043637893341350),(1186,3514721),(1187,176478126571600),(1188,53331683147824),(1189,32988906012708),(1190,20737130544),(1191,228704928890960),(1192,9150490359409638965264),(1193,118211594494102),(1194,25636487251),(1195,1121531560635736217),(1196,1013427028241260745),(1197,120960574455955),(1198,3137857),(1199,2629943),(1200,3355836454),(1201,6825997952935096811548),(1202,1112492474403037332),(1203,959379434061930644),(1204,9335178522163913654413),(1205,23624032353),(1206,10920927384338698674184),(1207,3137905),(1208,2547760),(1209,1134991228736798772),(1210,262470492037476332793191841836),(1211,140754200223928),(1212,9445633786827888050248),(1213,846777897163399315),(1214,959370087072440467),(1215,116553869893655),(1216,7933005284632488460420),(1217,1153060609606778941),(1218,136904768676024),(1219,74960817064825511073480744),(1220,66524010545172),(1221,120960709206164),(1222,51513588885518468104642785093095858212),(1223,633901773896644841369205645522),(1224,9445872513898734067869),(1225,1139527817807241364),(1226,1261037034399662085),(1227,2891824),(1228,794641),(1229,1044947826982305928),(1230,3416373),(1231,8560320698774472663204),(1232,8120664081),(1233,25692699239112873404039188),(1234,3136315825087020564500),(1235,32644723813297375276466196),(1236,30528992889958886600376340),(1237,999472),(1238,1108013066849689735),(1239,725165861937872926),(1240,1044936279962443912),(1241,1153060607593250925),(1242,3449209),(1243,1603389776487817314),(1244,2629753),(1245,991280),(1246,1108003719121903763),(1247,990910129817165977),(1248,3129435),(1249,9335052421375286984858),(1250,828761849185280148),(1251,1531270607113969684),(1252,24764170350),(1253,1108003719927685270),(1254,9187383865151929393300),(1255,210029672849430),(1256,11363577184513824161817),(1257,1121531562716209305),(1258,4026941478),(1259,46732801204249),(1260,227052506890262),(1261,32988906012692),(1262,4026966036),(1263,3557007380),(1264,3557007385),(1265,193521496367153),(1266,3449175),(1267,10920927384338228887560),(1268,67076048437318),(1269,138555311251631),(1270,21475328041),(1271,66522131382292),(1272,67077592154160),(1273,7416419872882147139734),(1274,3221536790),(1275,3129395),(1276,3088422),(1277,436896997980028950),(1278,3383334),(1279,544991083806138388),(1280,3375164),(1281,21475328017),(1282,2629929),(1283,8560320698775009566884),(1284,3449161),(1285,436893149219553288),(1286,436893149219569672),(1287,3137847),(1288,8187691046),(1289,83568722378775),(1290,262468981064678267941168398340),(1291,1108009760596746279),(1292,76170960756909156876255428),(1293,76171071437359852419358856),(1294,9335106447525834768546),(1295,1134954939550998536),(1296,20892398829588),(1297,3449129),(1298,169328817643556),(1299,30528771538038851413549064),(1300,8302025743298712887456),(1301,9335097462319832735940),(1302,11807055755334630735920),(1303,3440688),(1304,9335097462319832735908),(1305,828761849185075261),(1306,5839167510),(1307,20804182054),(1308,9335106447525364908189),(1309,13134536697924198768681),(1310,8188076124),(1311,8188076112),(1312,1878109352683544596),(1313,15385071001765033975876),(1314,3514711),(1315,2810167),(1316,27649646684),(1317,109960827248721),(1318,1878051627853299732),(1319,10920927384338698674214),(1320,4543764891207636187702396808429704),(1321,436899747228958790),(1322,62870046267194771252543621),(1323,9335160511064878760114),(1324,1531278304836354068),(1325,17181909224),(1326,1481731012152557588),(1327,23623114825),(1328,2891836),(1329,6510313532),(1330,3481897),(1331,188022327517254),(1332,193520556802121),(1333,170979897163798),(1334,2621481),(1335,1135017066924613713),(1336,55528894308390),(1337,53332488618032),(1338,188022327394329),(1339,188569599918102),(1340,2547753),(1341,2695465),(1342,32987026735124),(1343,3407920),(1344,12544240884268099321929),(1345,1787965337157812228),(1346,118211795779732),(1347,103366442524835),(1348,2810153),(1349,3137893),(1350,12101392913613734617113),(1351,8412616116498780954676),(1352,2621617),(1353,1053944578930188455),(1354,1603340847750209572),(1355,3726679202636424093766),(1356,12101501001654193168409),(1357,1387155418031357977),(1358,1026930671908069381),(1359,3579082725450735714312),(1360,1044961022798503973),(1361,810740302977540228),(1362,3579082728199514783764),(1363,1783483730447679532),(1364,20804755494),(1365,1603349094557589572),(1366,495449291499372592),(1367,486442092244631600),(1368,7379400237759766667285),(1369,12101519022650443767878),(1370,1130506872711053460),(1371,12101519029247849078854),(1372,16911638551),(1373,7674750867053080682629),(1374,3579051200253008257044),(1375,2531609),(1376,32644723813294625893433412),(1377,10920801280799883444249),(1378,9445872477612233072813),(1379,756683907134595081),(1380,9335097462319832473764),(1381,841869352861222924863956205588),(1382,1153058410314768537),(1383,3394583752915957235732),(1384,27917778992),(1385,1771072098453726330888),(1386,391858252255797268),(1387,2150128559605231334346751075393563),(1388,7382630448),(1389,193520556744733),(1390,3394583760612538630164),(1391,123314344747336099095494722),(1392,153934379556871),(1393,136904567210150),(1394,9076811512392852299974),(1395,123709756727497),(1396,14942159953224739758086),(1397,1062975421308764229),(1398,1121531562515046584),(1399,1441237652329635856),(1400,8412530502476195242009),(1401,16040648878),(1402,9334867750697129189524),(1403,14362534021),(1404,226506777952304),(1405,6789217068524942598277),(1406,9445746396066401747101),(1407,107598382897330015296585737),(1408,828750302635278469),(1409,16711983288),(1410,6936804533563037032601),(1411,6896653167013176954001666823831620),(1412,7859249834636969386117),(1413,66526292623382),(1414,66526292647958),(1415,936859236700323909),(1416,846777897163235461),(1417,436899747228958742),(1418,959382182505652377),(1419,1022420481855627428),(1420,1477220814515544081),(1421,1022418282630906004),(1422,1071980970558144678),(1423,968391031027835033),(1424,9445872502353392214173),(1425,12101424440460393652241),(1426,1135011021691650204),(1427,25692699261640218597556232),(1428,77681785940469776760602760),(1429,71637415128354257066598598),(1430,25703186480),(1431,66497856797758229383905413),(1432,9445872501803636400285),(1433,959382179284066437),(1434,227054989918230),(1435,1135032463845400645),(1436,125355601207437),(1437,16712032488),(1438,16711753912),(1439,170430141087775),(1440,270245118056202276),(1441,23624130657),(1442,71637267518359673010102420),(1443,3129403),(1444,1108003719926571031),(1445,981901280825409620),(1446,102762421323924269040902169),(1447,1477234008990973960),(1448,3394583752915957219336),(1449,1950085029682249736),(1450,123323420585954959595946013),(1451,2302000),(1452,1032498819066746063026261762116),(1453,130307430383781),(1454,436893145997934600),(1455,77380587620352029118365877),(1456,15384967400829514850324),(1457,968383331761192988),(1458,3547177),(1459,991273),(1460,99135643833552435346219033),(1461,15053020599039849799746),(1462,7859209291242790887558),(1463,633901773084911518938060529812),(1464,1139540462862303411),(1465,1130538760830238870),(1466,1261023840260128773),(1467,210027524907033),(1468,21476384809),(1469,24696938544),(1470,13134536697925339783204),(1471,999917325649100932),(1472,11363649242107861958661),(1473,6510305365),(1474,1026932878649893029),(1475,990910129817165981),(1476,1139527817807634633),(1477,20803928083),(1478,20803952659),(1479,990909030104211589),(1480,1153060605445120093),(1481,37887460549781589250162963966414004372),(1482,1261054626988498963),(1483,130307430523052),(1484,53332018438169),(1485,207263780880409),(1486,414377897042845716),(1487,16040706225),(1488,8449455565305607004329),(1489,202326045212752),(1490,24696938576),(1491,170427658002457),(1492,140754200223913),(1493,3383318),(1494,2891798),(1495,66524010487828),(1496,74960337607122626161082516),(1497,210014908588079),(1498,118211594469526),(1499,3129451),(1500,210027525054511),(1501,8449455562006065258644),(1502,122060220833993),(1503,118211795820694),(1504,195720251220004),(1505,1139542110049312935),(1506,170427591024662),(1507,1720563081526566934),(1508,66522131382280),(1509,77380587498732848476881044),(1510,13134536697925876686916),(1511,1153060607526084765),(1512,2621629),(1513,108312969494662),(1514,1026940575633997924),(1515,10920927381589449711621),(1516,71335183677961894102401192),(1517,1387137825643929620),(1518,4058770140507771895876),(1519,195720251220036),(1520,25636487227),(1521,21475172369),(1522,579421832775745762476176982148),(1523,194065480204296),(1524,981902380337037398),(1525,999484),(1526,3547196),(1527,3539066),(1528,1261030437329993745),(1529,3383406),(1530,2629654),(1531,393238),(1532,1265555480655724552),(1533,9076870065235657613478),(1534,1044953325010231432),(1535,8412674679794329354372),(1536,1153060606586691772),(1537,1477288984572379144),(1538,13134568224770857738281),(1539,70730573144651400432124101),(1540,10367398970685036765209),(1541,3539054),(1542,3129583),(1543,1400633229484130312),(1544,91812442480648),(1545,16712032440),(1546,6510157865),(1547,335894),(1548,968391031363379333),(1549,122060220735638),(1550,8560226109437932347527),(1551,70126110207819738898301060),(1552,5132058759699407531524040141357188),(1553,2301974),(1554,9076843043636752220294),(1555,6510215190),(1556,9076766473646993317968),(1557,70125962683406745123029128),(1558,1044949476249747589),(1559,70126110207823587592184006),(1560,1237033),(1561,959382182505652371),(1562,436899747094741012),(1563,71335183677961894706446504),(1564,3969679664935280474793129573946818688950059052),(1565,66498484090639526938181777),(1566,16040730798),(1567,1837515932202229766),(1568,193520556695625),(1569,981897982155882520),(1570,959366236768223379),(1571,1067478469435760772),(1572,157232243351566),(1573,1139534415481462938),(1574,8120967248),(1575,66498779297098099254927508),(1576,10847077353800249696279),(1577,6936791021115223023769),(1578,9445746397715132653728),(1579,1724945734069534770),(1580,1139547611433017528),(1581,1603411766250586180),(1582,8120967241),(1583,6789217058628868120709),(1584,6789122481387425898629),(1585,63778253305456582278062212),(1586,66526963736605),(1587,188022327517215),(1588,1049447026616762533),(1589,828750302635262087),(1590,68915560935102388437680260),(1591,1022570512304749686260184399916),(1592,77380439983340797851664537),(1593,3375225),(1594,53332153073686),(1595,136905037226180),(1596,1108003720128938134),(1597,136905171443809),(1598,120960709206212),(1599,1265559329550417945),(1600,1031445275242807497),(1601,1855527031841275912),(1602,9445872506202488479932),(1603,12544240884268099248148),(1604,76473782525640869852708892),(1605,8449599694788474871961),(1606,8634089656273023344775),(1607,3088695),(1608,609136625364836945343995494534),(1609,210014841978902),(1610,1139527817807241369),(1611,1126035162142490802),(1612,169328817643540),(1613,27716673561),(1614,120960574963845),(1615,170428396429350),(1616,136905707946153),(1617,7268863942938726662278),(1618,2793783),(1619,2809904),(1620,1121514518474203272),(1621,12544222866020157857817),(1622,8302025743298712903840),(1623,1121523865732440199),(1624,8818588612860923199624),(1625,170979897286678),(1626,47834460495903),(1627,77379554490089512451121301),(1628,3209972182147781599249),(1629,136904566497377),(1630,140754199969961),(1631,1139528917520195737),(1632,169328347684884),(1633,1724911646188912676),(1634,47831977345055),(1635,16040730801),(1636,990909029500035205),(1637,1031441426146295955),(1638,20871569430),(1639,1603336998251765833),(1640,1139547610023649464),(1641,1153060607592603709),(1642,7932928713543084351635),(1643,1071984269831364809),(1644,8120508433),(1645,15906668685),(1646,175928101806101),(1647,9335065929424987136153),(1648,139104932864184),(1649,950360688592978068),(1650,210029672849439),(1651,7416419872881677353108),(1652,71637304411861567680061588),(1653,1031441426750709908),(1654,1044953324540428424),(1655,9335178530960543547549),(1656,25636249649),(1657,20871569433),(1658,26297162171447533185081369),(1659,1878056576527925284),(1660,1044945627622998151),(1661,9335178530961348853917),(1662,202315508604967),(1663,138003609215111),(1664,53332488216601),(1665,1950091627557437460),(1666,126041880375618785197236244),(1667,17181909221),(1668,9187325324955051303060),(1669,122060220211335),(1670,1540278906819698713),(1671,36875853429412795251048468),(1672,1139528917520588948),(1673,170427859329049),(1674,17181909193),(1675,23576710133423741717233668),(1676,8634089656273022886021),(1677,1013427027905642644),(1678,1108007568553951367),(1679,122608030015634),(1680,130307430326444),(1681,1022438075987951764),(1682,140754200477897),(1683,122060220809351),(1684,1261055726500126728),(1685,5192923331458787924176897119510676),(1686,23623114829),(1687,9150292209824074612856),(1688,1031438677367619720),(1689,188026622500946),(1690,2150158272886700134584118252052486),(1691,19948973304261589440970756),(1692,12876304794493026664514),(1693,2150165702038314504837535380291612),(1694,60479649685552),(1695,1657385142522028080),(1696,436899197338927124),(1697,47834460266516),(1698,1008926177124515936),(1699,262470492037476332790507159556),(1700,12101501009351378804804),(1701,11363649242107862130708),(1702,71939720388240909649936553),(1703,2028486098790218399601680219283477),(1704,1067476821644779680),(1705,17614096571487847391846150224063021060),(1706,990909029500002437),(1707,8117526774614708363397),(1708,140754468823228),(1709,1108016365385072679),(1710,7859159753297432412313),(1711,17181794365),(1712,130857454321735),(1713,9187541524128665772196),(1714,129206910951477),(1715,103374594950228147397926934),(1716,89469181666061456247169032),(1717,95668787273879),(1718,5838864415),(1719,5838864409),(1720,492749102924242514252317917318),(1721,991270),(1722,1139534415213011140),(1723,1139534415213011077),(1724,1603336999258267693),(1725,1842030525804879918),(1726,15770787863),(1727,8560226109437932413073),(1728,93095959106894793888120873),(1729,97318457409577),(1730,9445872500154369179808),(1731,10920801280799883427865),(1732,1441181021038223381),(1733,7382687769),(1734,7859159753297432559769),(1735,1058438831433392144),(1736,269902968825080357342314709038),(1737,1153060608600187037),(1738,5838807065),(1739,1657384041668223024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692196,get4 s2692196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36026ccc20305dd 0xd74374899d0b16 0x357e1648d5f05b2 0x22ac37489371699) (w 0x137c28287ed06ca 0x356431e8d930672 0x304c30a85a90b5e 0x28141244b4d9676)) (q (w 0x1cc44554a0586ca 0x21a41aa82d90a26 0x1f3413c826f0636 0xce42d785a90c7a) (w 0x2cec60986151ab2 0xd562c8889c84f3 0xd94377894514d2 0x18f426f8d590672))) (q (q (w 0x304c30a85af0b52 0x9e442982c91676 0x23045a68354913b 0xb2459d87cd113a) (w 0x232213cc27910a6 0x235459d82790b16 0x214c6af886884f3 0x185413c831f063a)) (q (w 0x126213ccb3b1826 0x20c4553435586fe 0x232609d816c913b 0xa162b082850ab9) (w 0x2cee0ff82bf0491 0x81610283890ac1 0x16a42d7835119f5 0x2d36236854a8ac3)))) (q (q (q (w 0x15863f6856110d1 0x1fb6553822b1505 0x2a9a609c2c90bb5 0x18c1e34d598b8e) (w 0x3606162835c9abf 0x158608080fb0ac1 0x32226c9c2bd0d85 0x35f40b64c898682)) (q (w 0x18243bc86910ac2 0x23543e6827911a2 0x21d432145619182 0x158445585050f9b) (w 0x9e446885a90b5e 0x18fa2b0c8c111aa 0x149c2d485af0caa 0x1de4378835f0672))) (q (q (w 0x22ae13c88d10c22 0x35f62d685a90ae5 0x1584455c8ab11a9 0x1340258d668ac3) (w 0x19843544d67828e 0x2eac6394d9b845a 0x202c6cec15318e7 0x1b926cfc27911a2)) (q (w 0x78404c831918be 0x221c16487ab10a6 0xd8c2b0827911a2 0x22dc30587790de2) (w 0x1b9613c88d11b3e 0x63a644c3391911 0x221c3d54d9f806a 0x9e4468856103c2))))) (q (q (q (q (w 0xb346c781868f57 0x158442d835d01d2 0x1b7418881370de2 0x9e4468860b0ef2) (w 0x2444405485b85b2 0x234430587790dba 0x2304372886904f2 0x16bc644885a9017)) (q (w 0x1eac37288690b52 0xe846be859e8b53 0x18142c483b91aca 0x8f41ae821f1ad2) (w 0x214c19182c91602 0x16ac13787ab0b52 0x1aec37885ad07fa 0x28dc11385610da2))) (q (q (w 0x1de436e8311026e 0xb6413c88d10c16 0x202c45b86e510d2 0xc5211ec8c111aa) (w 0x10ac4ba426f844e 0x54c484879e84f3 0xd7411d8a3687fb 0x55c00486848ac3)) (q (w 0x55e11586628013 0x24d22d4c37f16b1 0x22ac11e45ab86fe 0x16b61668362847b) (w 0x2a0a2d7c22504b9 0x7fc36146858212 0x12523d5c6df0dcb 0x13c2405c385179a)))) (q (q (q (w 0x5c2360c6c10e66 0x912035c14500d6 0x89c2c2473380aa 0x216e0a389ee90a7) (w 0xbd2434c2cd0bb5 0x22c39748ab8682 0xe041d58d46916f 0x234619787649183)) (q (w 0x41427284ed1a8d 0x84013824891ab 0x10a421785d4926b 0x7ec19f82f4979b) (w 0x351e4fb82f29913 0xfd2633cc670ff1 0x1934325842f0c46 0x353c31187649acb))) (q (q (w 0x11dc1bf837b1182 0x171c326476581ea 0xb640fd88f69183 0xae45534d4f8406) (w 0x10341c542b98582 0x1f4a160c4970932 0x1cca1c5c80f0a1a 0x1241224733809a)) (q (w 0x1cce39984b300a2 0xf4a01cc0391545 0x28da551c3ad00de 0x3cc46a4d698452) (w 0x23560a68b8a81e7 0x87a5c5c02107ad 0x8f413d4d7d8b7a 0x28e611e8a3884f7)))))) (q (q (q (q (q (w 0x287250cc23d1431 0x8f40084a1d847a 0x5e11e80168023 0x301a00dc23d0035) (w 0x8f45f24c07847a 0x68e11e81a297cb 0x22124a0c23d1281 0x8f46464885847a)) (q (w 0x346611e8d18991b 0x2a4a6a6c23d1a99 0xb74468423d847a 0x2a4e008874691a3) (w 0x446c7c01b0e5d 0x36862338461191a 0x2a02372c6630dc9 0x5c5494da3926e))) (q (q (w 0x7c41834a938036 0x6c3884da583ea 0x2a40214da78022 0x1e8604c87a09b53) (w 0x363a1f9c58f07e5 0x1b0a6c7c011002e 0x12ca6d5c33b067e 0x4043e444b3875a)) (q (w 0x2b42df4dad90ca 0x36be0e886430156 0x36c60f088870f35 0x1f4a259c1550965) (w 0x76c3c949af935e 0x36d622f8db38fa6 0xfca6dbc099031d 0x54c3fc43f3842e)))) (q (q (q (w 0x36ee1c084989b73 0xc2c2fb82171b5d 0x2c26dec351060a 0x8446d786430846) (w 0x2eec0e8830b0bee 0xd4408f88dd18a6 0x5c00e4c538632 0x1d526dfc0110036)) (q (w 0x26404987a90b06 0x81c1774dc18112 0x7843c84dc3867e 0x5c6d34dc583ba) (w 0x371e15e89ba9b4f 0x84405885f712d1 0xc2c0e883051b7a 0x16c42b1496991ba))) (q (q (w 0x3726153822c9b7b 0x8b26a9c3811aa5 0x11545c54dcb8d5e 0x1be41c383af0932) (w 0x1aa435686bd0cb6 0x188c21782a7045a 0x192c0a6864d13f2 0x24543b7893716ce)) (q (w 0x12bc02987770e0e 0x18243b688eb08ee 0x3fc3324387961a 0x171c32443af81de) (w 0x8cc2c7825e8d5b 0x1c2e194870a961b 0x1a5a5c5c5c70bad 0x19326e6c0f50212))))) (q (q (q (q (w 0x1c2a6e4ca371b92 0xe041bf8d530cca 0xe1e00183868e17 0x1db46e7c9150c91) (w 0x37462d185a70c12 0x32442c24387870e 0x2bcc2c04c918b26 0x1f3a6eac5851ba7)) (q (w 0x1f4a6ebc7ef01f6 0x2d3a6ecc7b301f6 0x1b026edc0210052 0x13a449c4ddd881a) (w 0x103a49cc47715b6 0x177431185c70b8a 0x37866a984989bbf 0x198a408c64f1021))) (q (q (w 0x84c5644de3803e 0x379e27d87969bcb 0x37a6232846b0f2d 0x22326f5c1a51501) (w 0x375c53e4ded8112 0x37be3e7833906a2 0x1934162843315ad 0x1e2c1b081d903aa)) (q (w 0x1cb452286f10d3a 0xc276836191be 0x287414e833902a6 0x20341a887ef1076) (w 0x16cc52187248867 0x10cc1b088df070a 0x28741a8829d0fde 0x54c41d80030672)))) (q (q (q (w 0xd82219c387101a 0x202c4ba86c10686 0x177426485c50b8e 0x1e2c3258b470c9a) (w 0x1c94522893711c6 0x377a264c47711be 0x192c5a3864d03f2 0x3a4471878b0616)) (q (w 0x237c4938725148a 0x20340a980030992 0xe1c46b8433070e 0x47c0ed89688867) (w 0xcb40cc44c986a2 0x13243e7835f171a 0x2b7c34a845f0f5a 0x7640ea8531085a))) (q (q (w 0x1b7434e87390fde 0x137c27484e10de2 0x237c589872d11d6 0x11dc40681530866) (w 0x6661c388d70006 0x171c18b8dcb15bd 0x75632689f70b8a 0x1eb46e082cf04b1)) (q (w 0x89c50188cb042e 0x1cb437886dd062e 0xc5e0a9880c84b3 0xcb621883ab1905) (w 0xb5c1d5ccb30621 0x2032216c3510606 0xce450e829d06c2 0x1fbc276883b0616))))))) (q (q (q (q (q (q (w 0xe1c4658217085a 0x22340448b0c86c3 0x235c10b83610246 0xd861c388cb0b06) (w 0x287416b825911bd 0x20ec18583070672 0x249a12cc8cb042e 0x235c1b0825901d2)) (q (w 0xc0a12cc003070e 0x32cc6f7831105ae 0x235c465821704b2 0xd445824259870e) (w 0x10b62de827a86c3 0x962219cac904f5 0x6661c38199062e 0x9662ca83bd1029))) (q (q (w 0x28745d08b170865 0xaa612f82630552 0x23ac48a8ce5101d 0x10ce2c989d2862f) (w 0x132604980890e5d 0x17022c1c4e91bd5 0x18044ab46958836 0x105c29285489017)) (q (w 0x206c31e83f707f6 0x10ce30084328a4b 0x1602493c8eb14cd 0x12ba4b4c6490b86) (w 0xaa249fca69127e 0x1cb2154c2171362 0x193c65e416b82d6 0x2b263008ca09487)))) (q (q (q (w 0xa5c34a41998332 0x2c6c18585710ade 0x20b234ac2170b32 0x20b62b8856f007e) (w 0x17b62f685f1060e 0x192256bc2170c3a 0x1b7448a83110bc2 0x2c3648d880e960b)) (q (w 0xc2c170821104f5 0x246c4024ba1860a 0x32860a38a349907 0x6a65ec1e10f35) (w 0x21b26e0c4fb0a16 0x246c3fc4dcb8332 0x21ac5218dca9bbf 0x7526e5c3870332))) (q (q (w 0x2a0422c8ab3075a 0x1b7449b87050f16 0x1cb43928729148a 0xc11c847711be) (w 0x372c431885d10ca 0x177420741d58332 0x6646dc81d48f17 0x10c437f8d4883ab)) (q (w 0x21ac59e81d49b73 0xa020eac199070e 0x139c2708c7b0b86 0x23ac3ae873914d2) (w 0x15641c3886b0e52 0xa0642e8db908b2 0x31ec63b85c31745 0xa043ae83791747))))) (q (q (q (q (w 0x11640018c670e52 0x2cf442e838710d6 0x218c1c3886b03aa 0x20320ccc1991b96) (w 0x66418d81d59236 0x2d5c0b84199870e 0x1ca61c381d48503 0x377a5abcbf902e1)) (q (w 0xe8450c41998332 0x319e2858de697f3 0x372e27c85091525 0x2e2a6f3c20b1349) (w 0x170c2914b8b857a 0x37c623387969bdf 0x25d249cc1071271 0x166430e4df38b8a))) (q (q (w 0x6144e687a09beb 0x37de2e28d168f43 0x6ea6fcc45f0a65 0x7cc12d4dfb933a) (w 0x1804648425b83e2 0x37be1d48dee9923 0x372252eca5d169d 0x23bc6fec9150d52)) (q (w 0xbcc1c086c70cb6 0x1b526ffc2d9134a 0xac24c4dfb9bf6 0x267449b82f30582) (w 0x32ce659879e9c03 0x2032701c9710621 0x54c6594e058f3e 0x19c6338835c9967)))) (q (q (q (w 0x34dc3c4875d19f9 0x196c3548a371b92 0x379e1c48de69b93 0x125453384e71ac9) (w 0x1b7449b8a450f1a 0x299e23b86d50db6 0x82c36e865b1bf9 0x12644d287210e32)) (q (w 0x28d40a6815508ee 0x12646ee8496934b 0x37f62e387269bbb 0x6fa703c2cd0dc1) (w 0xb641d54e098682 0x19345078dc88757 0x138456f8b6b0b8a 0x382e33281990472))) (q (q (w 0x350a706c33903a1 0x193c6414d438202 0x1c9a707cb0d0e52 0x198c36185c7057a) (w 0x13c0a8833f0676 0xeae1d581989c23 0x372436a870b14cd 0xb6423b8459065a)) (q (w 0x195c33a807f00ee 0xeac0aa8003029a 0x42411c8e0f1332 0x4dc07487a10332) (w 0x26646d98729063e 0x54c0cc8e0f1272 0x1b7447b432d8756 0x1c8419f833b0046)))))) (q (q (q (q (q (w 0x12644d280e714ba 0x5347078dff05b2 0xc1d58155065a 0x19d623b82390332) (w 0x37247058a4d0da9 0x11dc22c86750702 0x5540018e0f0472 0xcb40cc83ab029a)) (q (w 0x19d65798c7a865b 0x36cc4f9832d0ffd 0x4dc394831f1332 0x383c49c83ab02a6) (w 0x284c1d5432d8332 0xc6f0432d865a 0x1cec39c89370862 0x11dc6a084590a62))) (q (q (w 0x6646a1832c8757 0x1c2e22a86c0865b 0x1c6437f83cf092a 0x23de33283288f43) (w 0x39c687838106fe 0x164c2bc87b281cf 0x350c48d832d0e52 0xc7c3d9432d8332)) (q (w 0x29360fc8aca934b 0x12c2533c2011a9d 0xdfc4d14a7794ee 0x23445334acb8406) (w 0x23dc39087190dba 0x1b4417882f30402 0x1daa100c2d90e42 0x137c24986450b62)))) (q (q (q (w 0x23460298df68ed7 0x125a47bc45b1645 0x37aa0d2c477034a 0x17944d44a6788ee) (w 0x237a565cacb1a1f 0x89c571416b82d6 0x299425782450752 0x91636386cd11d6)) (q (w 0x2b2e101837f1595 0x1d7a1b4c3691aa5 0x1c8438e86d10e9a 0x2ad659c8ab49a83) (w 0x269e463837f134d 0x29de0aa822b14ed 0x1e2a379cbcd0de5 0x193432585c70b8a))) (q (q (w 0x35f42b8478b968e 0x22c4464b398ada 0xe5410e8570979b 0x35f603085849a9f) (w 0x1d7a4d8c09f1361 0x24dc47184971722 0x5c38a475f933a 0x28aa5c8c01b0022)) (q (w 0x23412c438f871e 0x1866190861884b3 0x2032515cd65095d 0x5044034d65809e) (w 0x23ac48a8a2a9b93 0x379c17986650d8e 0x28d40a682d908ee 0x2f3604a8bcc9457))))) (q (q (q (q (w 0x125a6e4cdc90f91 0x25744fb4d419a82 0x37864ea835f12bb 0x15ba6f5c00b043d) (w 0x190a144cbd90512 0x37ba6fbc6270a02 0x32cc3fb4def844e 0x32d44034dff85b2)) (q (w 0x383e65a88049c17 0x1c62709cd15112d 0x345444c4927924e 0x350623b8d409c2b) (w 0x214a61ac4771869 0x30d444b82fb0b22 0x35042d8863f0be6 0x125c39086bb0c02))) (q (q (w 0x249c70a83a908ee 0x1c52429c477092e 0x4400d80171a2a 0x293c54484b0924f) (w 0x294c68b805500a6 0x384c529c0030592 0x3d449384271c2a 0x1f72493c4770212)) (q (w 0x125c42987210672 0x140428a8477124e 0x334c17a47dd89be 0x1b4470a82031a82) (w 0x214e23b84970e42 0x1bca493c3390d95 0x1d6439984af16f6 0xb243af86b30e4a)))) (q (q (q (w 0x11dc27384e10006 0x225a379c5b10406 0x180432286f31a4a 0x214c70a86f3924e) (w 0x18844f8475f8fba 0x214e32286410b62 0x1dc35d88eb0e65 0x2b7c3a88749124f)) (q (w 0x168c2e28a530ed6 0x3d4084847710a6 0x1dae16482030006 0x294c22885c51559) (w 0x1dec56848538592 0xce442984930ef7 0x38541648e130ed6 0x1d7c07a810908ee))) (q (q (w 0x1b44455475f8fba 0x125c61a87210fce 0xd04365476b88ee 0x1dac26f86f28d97) (w 0x1bce3af8e150406 0x41c3b5cd150fc1 0xbca379c75f0de6 0x188416c864b0f02)) (q (w 0x349444c82030a4a 0x1bcc28684ad0c02 0x226436587e08ebf 0x1b2e3af86011a4a) (w 0xce416c8cc30c95 0x7742928b6f0c42 0x349470a87c10406 0x143408080e90c02)))))))) (q (q (q (q (q (q (q (w 0x1dac37986cb095a 0x1b2e6ff86cb020e 0x33c06382ab05a5 0x2edc5458bc085a7) (w 0xb6453b8a2a8de7 0x80c61a84e708ee 0xcfc63786e68ebf 0x1d7a3b5c04f06c6)) (q (w 0x382c00182030de6 0x1e063318daa8ebf 0x2354399835d0452 0x23ac53286e9146e) (w 0x1b1c366899d11de 0x11dc16c8de705e6 0x21ec45f82c90406 0x1b2c327875f117a))) (q (q (w 0x1b361148a708d97 0x29dc3318dab1681 0xb6410182c908ee 0x171c6f947338d9a) (w 0x80c37987328ebf 0x1f7608480f50006 0x1b2e6ff86cb1c16 0x1eca216c6290859)) (q (w 0x165c52d4853809e 0x22ac65a87fe9157 0x283c51b48ab8d96 0x36ac2e382290c9a) (w 0x2b7c24b49f18cc6 0x8a410085c50d8a 0x2edc326833f0676 0x1b543c2835d146e)))) (q (q (q (w 0x29dc0a68e010dd2 0x11dc16482d9146a 0x28ae6ff80030ab2 0xb041bc801f1671) (w 0x53410085570932 0x11dc16c8a3514ee 0x22fc43d884d0ab2 0x16e2100c8970b2e)) (q (w 0xb063ce85d70816 0x8063278a2b0401 0xc07a810913e1 0x169462b8bb68817) (w 0xbac53b840b0b4e 0x234432642eb88ee 0x23ac48a84af11be 0x11dc175835d0dce))) (q (q (w 0xb2400180f50212 0x1b2c45582011bfe 0xbae52384b08403 0x102e2e18c7b10c9) (w 0x206a100c2011bbd 0x2a8456946cb882e 0x234648888049157 0x191246fc1dd0aa1)) (q (w 0x10b651c8641085a 0x304a365c6cb0c79 0x1dac4034a2b8b62 0x69416484e709c2) (w 0xc23b8acb118e 0x1dae1648ad8834b 0x31ec2e18a4788b2 0x260a0d2c1a514a7))))) (q (q (q (q (w 0xe0433149838c42 0x1d7464482c094e3 0xb24390871d0da2 0x2a260d28e0e8583) (w 0x2a2e23b8acb1b91 0x1862550c3a11671 0x2a2e54586198b16 0x5340f4833901cd)) (q (w 0x189c51a8a7717aa 0x1b2429282d90c42 0x2a2c0ee80031a0e 0x11dc56584ad0a1a) (w 0xb642be40e79512 0x1fa41a082c90afb 0x2b8c1138ac294ef 0x2c9c39083a90d76))) (q (q (w 0x2a82544c07d0932 0x341c53b4a8b801a 0x39e23b8acb01ce 0x24dc24a82d90ec9) (w 0x24fc39d8739075a 0x1d96001847714d2 0xeb455188ed095d 0x13846dc83f500ee)) (q (w 0x231c3b2849309ce 0x1de00184770fba 0xc07a81090e65 0x22f4476c8bf0e67) (w 0x294c707407780ee 0x36b203bc0e700ee 0x186408087cb0e66 0x2cb4325461981ce)))) (q (q (q (w 0x14945b786210672 0x3a4256850d03ba 0x1ccc3f4493f8592 0x1864683893f0fd6) (w 0x37fc03b80e7020e 0x2a8c6a48d3480ef 0x39e24984e709c2 0x1d8450489450a52)) (q (w 0x2a22249c4590eb6 0x162c164807d1156 0x2b2c32788bd0aae 0x10c43238ddc8c33) (w 0x1d643ab8937122a 0x2d4c390473388ee 0x7e4067849900d2 0xa240ed80ab06f2))) (q (q (w 0x1e9c63b856f17b2 0x175c3a7844b0b62 0x11dc0d587330f3a 0x162c45f887b0592) (w 0x91417a40ab8aae 0xde41e6857103f2 0x191a122c5570b16 0x12645b082c10f0a)) (q (w 0x2b2c3b5844f048a 0x2ac3f3834108ee 0x2b2c0d288bd10f6 0x293412140ab88ee) (w 0x1cb439286bb126e 0x16041d48227095e 0x1f1c05585c30afe 0x18042c585570c32)))))) (q (q (q (q (q (w 0x193c0d288bd0592 0x249a055c4771596 0xfd438486ff03f6 0x138407385c50b72) (w 0x1d943ce85db09ce 0xc16484770926 0x2dea073c7dd08b2 0xb240738bb712de)) (q (w 0x69632788ed01cf 0x113c21885c515f1 0x16e413e8bd883f7 0x1e742eb84550b62) (w 0x2fcc3ab42438592 0xb240fd80030486 0x91c0378d528487 0x1cb447586bb0f42))) (q (q (w 0x16041d48227095e 0x11dc12185c30afe 0x39c00180f5020e 0x90e2ab82c903f6) (w 0xea41e5800515c5 0x27943ae84af0f3a 0x1e343c387890d76 0x27a2002c2c90c8e)) (q (w 0x142e1857f0752 0x162c2ab82430c46 0x22f445f84770c02 0x193c05581a501ce) (w 0xaf46d5400580ee 0x52c0a883aa8157 0x116442887f718ea 0x1403b864f109a)))) (q (q (q (w 0x1fdc7088c7481cf 0x1164073810901ea 0x144288843109a 0x2d3a002c0770c9e) (w 0x8449a807794f6 0x42c35d893481cf 0x289c1eb80f30e12 0x146ef40f386fe)) (q (w 0x4743b140058402 0x54669781868297 0xe540c3803d0ae1 0x25744ed41a5812a) (w 0xd6c406420186ba 0x39426c848c8487 0x9161e1858481cb 0x27ca13ec6050cd1))) (q (q (w 0xdb450a4289863e 0xbd623e8d0c8583 0x42a1b6c605098d 0xdac68b410b8006) (w 0xeae0ee8c5286d7 0x2e821e5c31b0d29 0x16846c843cd950e 0x103e5e0840e891b)) (q (w 0x3482249c35112f5 0x17f4254856b052a 0x144c18285f70c86 0x131e1a8812d0616) (w 0x128c20d84210c3d 0x17ac282863d0bde 0x2cc226cc64f0c36 0x14341d545b99642))))) (q (q (q (q (w 0x18663278d148757 0x5ba334c31d1679 0x193c402469580fa 0x1cce5098a348e4b) (w 0x1d5e0028ca10cd2 0x1d5c3b1c91b0ffd 0x1dae48d87f68ecb 0x5ae03e814702d5)) (q (w 0x297456f80750cc9 0x1f243c4c37f14ce 0x5540a68ad91976 0x28d422c82c903f6) (w 0xc23b87cb0f8e 0x4dc6d981888f43 0x26323eeca351332 0xd5439086dd0d76))) (q (q (w 0xb243ee88bd135e 0xd8468481f905ae 0x11dc0d58351023e 0x5ac3d0831d1236) (w 0x1e2623b87888f43 0x1f763f4899715b5 0x5540a685a30f12 0xb240fd8a351a7a)) (q (w 0x22f433583548f13 0x11dc3d082c90f12 0x32ec69e466b8006 0x19ac3c4c2c9100a) (w 0x8a4372466b9236 0x189418782051352 0x12cc32585e10bba 0x23ac48a874d11aa)))) (q (q (q (w 0x1c8438c871d0dba 0x1f2c3e4837f06aa 0x3382259c00308ee 0x5ac25986e5863a) (w 0x274c39944b38cd6 0x12cc0b586010b16 0x5ae00287650ed6 0x2012259c89b0659)) (q (w 0x219c0cc466b93ae 0x12ce2ce84b28ecb 0xcb23d0c9d70ffd 0x350c3fc48ab8f96) (w 0x26646d941418282 0x4dc45587ff0512 0xb646598a351272 0xb6465989a48513))) (q (q (w 0x23b4392861e91db 0x12cc16c8cb30512 0x2172144c16b0282 0x50414487bb1016) (w 0xc6c59e414182d6 0xba444d81988513 0x5060b581410512 0xcb42d085a5134d)) (q (w 0x1d345ef832c8513 0x11dc1bf83550e3a 0x1686463832c8967 0xa2623b85990511) (w 0x219c0608785176d 0x11dc19685a70b4a 0xc6c56b432d82d6 0x169e18d8ac88b4b))))))) (q (q (q (q (q (q (w 0xf242d284b30b41 0x5041968289091e 0x13e4292414182d6 0xd04100416b8c4e) (w 0x5060a087288513 0xdaa196c4411abd 0x1184008436b8b8a 0x19f437644b388ce)) (q (w 0x276434345a18186 0x24544ce8d468b4b 0x202e31a856e8e4b 0x80c35987250d61) (w 0x1fce15a87f28e4b 0x2b8a140c1470501 0x1cca476c3bd046a 0x55c6d547339942))) (q (q (w 0x2a7a0abc6cd05f6 0xa5432184df08b2 0xe0403a85f70446 0xd840858d09003e) (w 0x59c07481ab06a2 0xbee0aa831d05d2 0x160c07980750215 0xb2422c800308ee)) (q (w 0x2b640fd85a30fba 0x59c17d84590592 0x1d8c51a815505d2 0x1e243ff40f38ed6) (w 0x320c079876b1236 0x5043998757000a 0x3ec3eb40f383aa 0x1dc12441fb8f6e)))) (q (q (q (w 0x117c4a385ac80ef 0x54c653890885f7 0x23c0c347339966 0x18a414a8b928eaf) (w 0xd445e786451796 0x1dae327850d0d06 0x27140c58af70445 0x31642f88783060e)) (q (w 0x2ac43e04789863a 0x1ee407d87d88fbb 0x54c65081629213 0x193c68a87dd1bb2) (w 0x3a43b584ad0f12 0x58e00280f30282 0x193c34185eb0c2d 0xd445e586450ace))) (q (q (w 0x37622b3c64f0a1a 0x50407485671236 0x3ce0b1800501e6 0x58c079831d1605) (w 0x41c3f44005800a 0x135c0e440f390ca 0x74455a8cfa82c7 0x159e1a8850d168a)) (q (w 0x752341c48d0ab9 0x1dae4558005800a 0x5043b581010ec9 0x2643c9476b800a) (w 0x266409b8db3030a 0x41c402831f146a 0x5040748005196a 0x290c00287650ed6))))) (q (q (q (q (w 0x169c002876b063e 0xaf43624005800a 0x28741e64141858a 0x160028728830b) (w 0xf361ec84130741 0xdca002c3870009 0x4243c043d9877a 0x1d963cf88048e53)) (q (w 0x35923b5c137121d 0x80c33747898682 0x37f4361466f80fa 0x1f76055833b067e) (w 0x185a455c99d1a09 0x7a45ea49278c9e 0x24fe313881a9273 0xa5431a803d189d))) (q (q (w 0x281c30b856d1672 0xea460149478722 0x464242899292bb 0x25ee01e84aa92df) (w 0xd8a4c6c0051001 0x281a055c35f0156 0x8924cbc5570b1a 0x143c3cb4225852a)) (q (w 0x2e243cb49a589fa 0x16ba4d3c5f50c4e 0x86433945af84d2 0x14343f149d98aae) (w 0x374c41e49e58a0a 0x364c1b149e98be6 0x1b0a50ac33d0686 0x1c3a513c33d0686)))) (q (q (q (w 0x12c4440847d199e 0xe8a218c8eb0862 0x35845cd48818826 0x2454649860d0b86) (w 0x51c477826f028e 0x2cd46f78bc6946b 0x18044934a4394ea 0x1a1c477890e949b)) (q (w 0x381252ec14711f6 0x24545214a6785b2 0x2fba521c14711d6 0x290c3434a758dba) (w 0x164c53dc16d14ef 0x216c0a38a5d10d6 0x180469288469513 0x51c16486be9547))) (q (q (w 0x2a265448a5d1082 0x2ac636e879f0f65 0x1f3c30682d90ef2 0xcfc1628200956b) (w 0x2a2455a87ba9587 0x2b2e2c98320956b 0x143e184d9124e 0x1cac2574ad78c02)) (q (w 0x148c69b83a91702 0x23540aa8227054e 0xb64001890f146e 0x53433144af8b86) (w 0x29145c089cf02aa 0x12bc36a86db133a 0x32ec56186c30f92 0x238432686250b8e)))))) (q (q (q (q (q (w 0xb643e580030c96 0x1e32257c5930472 0x1f1c16c84af1562 0xb246b687b2895f) (w 0x2b5c3dd84af0f72 0x25a2257ca89156a 0x1cae2f585f30c42 0x16042208017078d)) (q (w 0x12a411e83970b0a 0x17ac2fa86290c4e 0x24324b4c58f0aae 0x144c4c984ab103e) (w 0x2a266c48248903f 0x101400b801b06e1 0x2002558c39d072e 0x19fc3a242c38586))) (q (q (w 0x3334487467f8186 0x273a56bc147156b 0x51c6394af9828e 0x20da590cad710d6) (w 0x2cb63278b279a0e 0x1214241840506e5 0xed41de8393071a 0x16441f583ed094a)) (q (w 0x26b40f983749663 0xf6c2fc84850b0a 0x2cc425284ab006a 0x35ba598c6010b22) (w 0x43a59acd8b13c6 0x12c41d6847f1bb6 0x1ce4475885913f6 0x1164298873d1412)))) (q (q (q (w 0x1b6421d8a92875b 0x2cc42fc8483071a 0x21744c984ab0b22 0x217c2898b2d10c6) (w 0x10c42058bc688ff 0x2454475885910ce 0x1f6c1d6847e8817 0x1442f8b2d10c6)) (q (w 0x102a1d6c14701d2 0x14c439d873911c6 0x1ce459a440b88b2 0x102c42e85911486) (w 0x218c0a383ad01ee 0x3a4002885f165a 0xeb656b84af1642 0x102e37886bb1511))) (q (q (w 0x10c627e850f1525 0x55416482bd1a6d 0x1bc4487835d146e 0xea441e447f8dba) (w 0x11f623e84b0895f 0xbbc5dc823b0459 0x1aa408683411376 0xc32b865b0d02)) (q (w 0xb643b689150da2 0x18343bc86dd146e 0x17642db8d58821b 0x1c3c15c84550bb6) (w 0xa601480e68477 0x2522073ca131569 0xa40aa80d313e2 0x116400182c9156a))))) (q (q (q (q (w 0xeb407387ba8573 0x1164164894881cf 0xb2416687988963 0x162422480668b6f) (w 0x33043e940678786 0x1db4475891519ca 0x1a0630687790da2 0x203241ec2d91a05)) (q (w 0x20f4396878d19ca 0x1a044b1872d8682 0x8e407380e90242 0x24443fe483d8646) (w 0x7744438aee93f7 0x284e049818703c2 0x19c00b841b0f99 0x284c4fd82330112))) (q (q (w 0x18343bc86f10dba 0x17d42f7828d0a0a 0x1c8c24184850bf2 0xb341ad49fb81ce) (w 0x7743d6880d12c6 0x24c6f64a1383c2 0x12144fd8a13030e 0xc8c11c883d0e46)) (q (w 0x1cb43f7483d81ce 0x1cb607481210d02 0x11408180f10219 0x1b7448887fd0fa6) (w 0x1430686810ef2 0x241c121410d82ce 0x774086888d0fde 0x6240c5848510fe)))) (q (q (q (w 0x20f43968723051a 0x36743fc410d81ce 0x436086824390d6 0x1a043f782d91c11) (w 0x1a0609b80e90242 0x1cb6209843b002d 0x11d458582eb14cd 0x4dc07386810e46)) (q (w 0x1f9a086c243021a 0x3a40908c990682 0x3264081847e8487 0x243c0a686d10682) (w 0x9c23f42eb8dba 0x1b4416c8c9905de 0x9e36e890f029a 0x17d439585650951))) (q (q (w 0xce4320864516de 0x1f9c4d78513004e 0x1954113824305d6 0x24443688003146e) (w 0x1de43b689150dba 0x43443188c30c1a 0xe8c437402781ce 0x149434985f5021b)) (q (w 0x4940bf858b0aa2 0x249c282864f0c32 0x90e3008b2d09b2 0x2b8c0428061030d) (w 0xa645a283c30162 0x107467787431a8a 0x12ac06685f50076 0x72c0e88c9512de))))))))) (q (q (q (q (q (q (q (q (w 0xd043f381210a26 0xc7c56440b18672 0x1b9c47788d0819b 0x33442682c906c6) (w 0x12b4013824310c6 0x3674400402781ce 0x72e0028027115a 0x2d2a175c5b115d5)) (q (w 0xd040f489e50d92 0x25346cc447f8672 0x11fc0ee87e28953 0x5ac16484a90682) (w 0x341c42482d9114e 0x22940e5864f019a 0x14256802710be 0xb646cc416b81ce))) (q (q (w 0x1496638861e8397 0x128a081c1031701 0x1e7a2b2c4fd0906 0x187e16c815314d6) (w 0xff647788eb07f9 0x128a292c31d0a49 0x1b743b246818bea 0x1cae16c860f0ef2)) (q (w 0x1d9627e850f1a89 0x4362828c9d0219 0x162241ec2dd0d2d 0x21fe2e582350786) (w 0x15fa483c0d70261 0x1a1c694494d8876 0x17d408649fb9936 0x311c2fa886e821b)))) (q (q (q (w 0xbf40978c850c82 0x284e1638ad085fb 0x432533c50505f9 0x29ae28286cb0d26) (w 0x2a262828d2b0e45 0x289a568c40506e9 0x289c1af4ad7853a 0x13ae275853295d7)) (q (w 0xadc1b1445388a6 0x121463142b795d6 0x2bbe6aa84a5030e 0x54c48287df139d) (w 0x273e1fe8a488fbf 0x1ce235ac07b0d69 0x1a043204b0b87fa 0x2c8604d83ec8d03))) (q (q (w 0x5a59ac4751a65 0x2a1c40b4b4190fe 0x2d4e5b3884c950f 0x1fda1dbc3b707d1) (w 0x31744234b6187fa 0x18345b0876c9713 0x13ae22b84ea96c3 0x2bba279cd3909e5)) (q (w 0x2d3a577c4a5166a 0x33ba1c1c0750706 0x2dd259ac513168a 0x2d9c5b04b7580e2) (w 0x2e862da8c049727 0xafe1a182bf06c9 0x15ca5e3c1210955 0xde42d881f90aae))))) (q (q (q (q (w 0x1ec59185db0492 0x48457742cb8596 0x2c8e5aa853095df 0xd7c4dd82a3144d) (w 0x2bbc3e94b55976e 0x2bbe6da87ff0fea 0x137c29888790682 0x23ac3bb89450a5a)) (q (w 0x18443b683fd18ba 0x61456b835e97df 0x114409383190dbe 0xc40487f50ff2) (w 0x202650a835e830b 0x138c0c24a158dbe 0x2bbc69685311726 0x1bc462e83fd17de))) (q (q (w 0x14c43b688eb0ef2 0x1ddc4a2852d09be 0x118c15241858c22 0x2b5e2758a14854b) (w 0x18443b683fd0f65 0x2e920c2c18515df 0x2be40c24b9388b2 0x18443b688eb122a)) (q (w 0xaa62cd82a8830b 0x158a57cc59b140d 0xfa25d2c023004a 0x27c06a839107b2) (w 0xf664cb81f113b2 0x265c1ec821701cd 0x2fbe3318a2687b3 0x2ea143c28706c9)))) (q (q (q (w 0x2ba45134c03824a 0x30160978736944f 0x5b4609cae915d5 0x2d360ef8b4c986b) (w 0x23ea629cb9b0c21 0x21d41824c5781d2 0x31be49183190bfa 0x218a5a9c18516a5)) (q (w 0x28ca395c1850e56 0x1b743cf887905ae 0xc64402860b0ef2 0x30d2519c185024e) (w 0x51c0b88dc71ace 0x22fc43d8a330f8e 0x1a4436e86f116a6 0x182c3b688eb0ef2))) (q (q (w 0xc4243dc1850e56 0x16e2519c30f18a2 0x1cac43d87e70caa 0x9a395c1850c0e) (w 0x21d41844185830a 0x17f4093804110f7 0x311c3e64b539246 0x17d4093828d16a6)) (q (w 0x1cac0c285051246 0x190c5ad83088f9b 0x1df45a08a1c96a7 0x2d043b488129683) (w 0x1f341c68b530672 0x17d42fe85f90906 0x49c491828d0bde 0x1da639581850a0a)))))) (q (q (q (q (q (w 0x1de43788a6d0f71 0x28d43b487cd8c22 0x181c2cf86110eda 0x2ba438d866296b7) (w 0xe345a08b528e37 0x17d42fe85f90906 0x1414391828d0bde 0x204c5bc8b5295d3)) (q (w 0x2ba42fa85fd071a 0x315c2828723051a 0x18443bc86f10d22 0x2d6c3b481850f9a) (w 0x17d459a47698e56 0x1ecc2828c6e95d3 0x36743b481850e56 0x2d0409387b29683))) (q (q (w 0x19825a0c1851b3a 0xce4354835d058a 0x168c1538253045a 0x324c02a82d705ba) (w 0x28d462983150622 0x1da411c8185028e 0x24543bc86dd0de2 0x94e5a086110eda)) (q (w 0x94c3b4c0e910b5 0x18dc61b42539682 0x17f467486429683 0x15ac1844b538bee) (w 0xc125adc6430ad7 0x28725a9cbb116a6 0x204a43fc37110fe 0x2d6c19c887f13da)))) (q (q (q (w 0x2ac430887790de2 0x17f42428483073a 0x248c14685ef0bea 0x21fe2828557024e) (w 0x181c193887516a5 0x1cac0c2887f0a0a 0x21fc3e64b5384a6 0x1da43958253030a)) (q (w 0x8cc122476996a6 0x121424183751562 0x155c391828d0bde 0x49c6d2858f13b2) (w 0xab412e42458632 0x9ec4d688f90f9b 0x28d4500487f847a 0x28062c7833915de))) (q (q (w 0xb8c170887f06e1 0x28045ad487f8be2 0x91428284ad12d2 0x85c1f9887f0e56) (w 0x163c4ec8de5030a 0xfce12985570ed2 0x198435489f71465 0x2e2c43c8343067a)) (q (w 0x1dd436e89150eba 0x1ec430887790eda 0x3a442d82390f96 0x15bc2d883f3025a) (w 0x9142c78557042e 0x94c3958769030a 0x184451a876c87e7 0x9142c783f30f6e))))) (q (q (q (q (w 0x94c3958769030a 0x32341de83e2848b 0x32042b2811b06ea 0x8743958505189e) (w 0x15b41ec85bd030a 0x265c1c8858d03e2 0x6161298557048a 0x21343ec834114c5)) (q (w 0x94e1a0894a848b 0x1d44f843d98406 0x144c12243f38492 0x14943dc424589be) (w 0x51c25a466190aa 0x259431c84a4896b 0x49c18e89d30bde 0x1da653388368e57))) (q (q (w 0x24541af89830c95 0x14c43a287390de2 0x216e5858530906f 0x230c22c8185101a) (w 0x2d0a43fc185113e 0x156c5a74969975a 0x1c1453284590592 0xd04254455b8eba)) (q (w 0x39c090881e9307 0x5341f9481f8b72 0xae4254872502aa 0xc3f08ab505b2) (w 0x53610186f30592 0x5340aac2d91305 0x305442e414d8592 0xd04258414d829a)))) (q (q (q (w 0x53444c88650fd2 0x11641228836829b 0x207c0a68aa31082 0x326c39c414d90fe) (w 0x1984122c4590a62 0x30543e042b99546 0xae4258cd9507e7 0x21fc0c2814d0a4a)) (q (w 0x1f1c03e8280829b 0xae642682c91c26 0xae4292815510c5 0xb2445e881f0fce) (w 0x53643f814d109a 0x2e120aac9c10f15 0x34242fe8b150336 0x21ca15cc1270616))) (q (q (w 0x248c25585fd18d2 0x49c15c834f0c72 0x180430e80270573 0x26ba013c87f029a) (w 0x12a41a080b11ada 0x9c18e886305b2 0x21fc42682c9117a 0x2c61648280804f)) (q (w 0x9c3e3884d00fa 0xfcc3dc4027912e 0x12c44234245848a 0x285c69f4245848a) (w 0x1c043ac8a4f079e 0x1caa140c4590d66 0x1fda15cc31d0572 0xfce1a0834f809e))))))) (q (q (q (q (q (q (w 0x1f640ed89990f31 0x2cd419c834e8963 0x48464a85f50962 0x305442083f30fb2) (w 0x53401382450572 0x170c393402790fe 0xb246b687fe829b 0x39a013c027108e)) (q (w 0x13645968a670486 0x9e01384ad0c9e 0xd8c37383fd1019 0x9c42a82c90487) (w 0x16542c24245830a 0x179c4d442b98772 0x67e101837f033e 0x2f7a1a7c4810979))) (q (q (w 0xb2439344b186fe 0x1bce2c8857e8cc3 0x1fb2392c31d10d9 0x5342c0472b8452) (w 0x23342ab8a37044e 0x1b9c47786150c26 0xb24254877f06ba 0x215c39282d90efe)) (q (w 0x300c2514613863e 0x41c4ed47598956 0x160432c857e8f17 0xccc0de81a08cb3) (w 0x206a06ec64101ba 0x26820d0c62707f6 0x13e431386410672 0x1fb609f89ee837b)))) (q (q (q (w 0x11b40de8ae70f49 0x6f600284f90a92 0x15241fd840111cd 0x207e0de84f90a9a) (w 0x1f143f280fb0fd9 0x1a41bc0051006 0x312c06ec60501ba 0x207c23881df106e)) (q (w 0x189c1fd8401037a 0x6f627c854d0a92 0x13e42a6862701b9 0x341c2df40dd9896) (w 0x22e4320863d052e 0x13e431383fb01ba 0x190206ec1bd000a 0x6f627c862710ea))) (q (q (w 0x1c8c26e83330371 0x6e627c86270906 0x22b42a48d070d95 0x189c0de86410372) (w 0x37606e84f90a9a 0x6e60fa81f70bfd 0x6f642f800510c1 0x13763d180791125)) (q (w 0x1e8e0c280050e2d 0x207e28e83b30979 0x315241bcc2d06e9 0x14413487f8a3a) (w 0x2d2a4d0c82b11cf 0x16224d4cbe9000a 0x181425e89f18bf2 0x10141b88d749403))))) (q (q (q (q (w 0x34645a580170036 0x147447e4a1788d6 0x37628d80dc91fb 0x5722f5c5eb16e5) (w 0x1f45f34a338016 0x130c2698520946b 0x171432644d3897e 0x5cc012849a94c7)) (q (w 0x24dc3a2869101fe 0x840b640258e76 0x8242af402182e2 0x2e3401086648413) (w 0x1b9c37588ef0cbe 0x15c401a825c94cf 0x162c2bf4aa38432 0x192a55ac6010aae))) (q (q (w 0x17f40cd4b0b8c42 0x18346478bc4966b 0x12c34b4b4b9376 0xc54010817105ba) (w 0x2e343488b4b0622 0x1a5e30687790dba 0x12f2490c9211771 0x12f25a9c5f10bfa)) (q (w 0x130a5adc37306ea 0x7a42fa81771842 0x77440886c916de 0xce41a0801d0a1a) (w 0x2dbe397864f0c06 0x1dee164837f0ef5 0x1dec38b8a171b09 0x1ec3aa81e111fa)))) (q (q (q (w 0x193c06e8b6f03da 0xc7c38882c90e5e 0x117416541ed8e26 0x1dee2c585708597) (w 0x2816163807b1409 0x212a26ec4dd02e1 0x7dc2c24a1795e2 0x20ac30283b903e6)) (q (w 0x21840c281bc96df 0x136466889a096e7 0x7dc0f98b1c9343 0x7dc18f8940963b) (w 0x29041804b79967a 0x160c29988330e76 0x6e4274845908ea 0x3a42aa801d105e))) (q (q (w 0x334431986370c72 0x7bc181830706c2 0x3c0fa8019063a 0xc0630181f1002a) (w 0x3d42ee872b1421 0x238c6a58a3b0052 0x209c1bf8281133a 0xcec014c7d7197e)) (q (w 0xb242548983067e 0x2c0c38985930e22 0x7dc668861d105e 0xb643018835103a) (w 0x5438a83010e8e 0x20ba140c019001e 0xcfc1a0833b0052 0x7dc2ac84a903da)))))) (q (q (q (q (q (w 0xb643018835103a 0x1c4416483010e8e 0x6400a800f063e 0x7cc33a8ae28053) (w 0x193c68341ed84e2 0xa441981ed105e 0x2de438a883f0502 0xa600a800f0032)) (q (w 0x324418f85931361 0xa060fb81f3002a 0x7dc0f985911ba9 0x2b8a180c60104e2) (w 0x9c319c58b1ba6 0x20fc00287170602 0xa441586010502 0x9c40fb81f31076))) (q (q (w 0x5400780190f6e 0x264548825c8053 0x1de437881f303e2 0x1dd43ae874f0eaa) (w 0xa0600a800f0032 0x1bc41408a6d0e21 0x5400c800f0ef2 0x18142c085c30c12)) (q (w 0x7cc41f87a30e6a 0x54007871503ee 0x1e8c41f42818032 0x6400a800f1056) (w 0x3a45d787468603 0x74287819b137e 0x120441f8cbf1842 0x5400c800f0e2e)))) (q (q (q (w 0x15cc51587108ceb 0xf3a2b9c8330b1e 0xb2422c85db05d6 0x3c00c858f0e22) (w 0xbae0fb81f1002a 0x641758ab70e25 0x1ddc3838015001e 0xbae30687750eba)) (q (w 0x15ca3a7c06f0581 0x152c22583cd1566 0x3c00c81dd0a1a 0xea40fb81f1002a) (w 0x4146dd43cd891e 0x1de43788b550cc6 0x1db448a876f126e 0x12e40dc45738c1a))) (q (q (w 0x5242b987d7079a 0x27e45d5862100a2 0xbac417864b11c2 0x2454383875d107e) (w 0x18343b687770eea 0xefc33a83a9103a 0xa041808605163a 0x6400a800f0e2a)) (q (w 0x2fcc3b642818fea 0xa042e182eb8c22 0xae45b387108503 0x20fc3d187350c0a) (w 0x3c00c81f703e6 0x2c72140c281002a 0x66c1d143018772 0x15ce2438404879b))))) (q (q (q (q (w 0xb6407a81090011 0x19d607a86848013 0xa601482810f6d 0xa0616487031531) (w 0x16241df85731841 0x7cc00a800f0032 0xa04388457383ee 0x16042c485930752)) (q (w 0x7cc00a800f0032 0x1804606802903ee 0x11642988739122a 0x239a140cc5d1076) (w 0x11145de4685804e 0x1cd414088230602 0x5400c800f0f46 0x245c32a881a8603))) (q (q (w 0xc0420284fd0c4e 0xa04411852703a6 0x3c44687a30e6a 0x205a180c0150032) (w 0x3a408081fb15ea 0x7ee0b381f103ea 0x7ec57889ff0e8d 0x163438985950e22)) (q (w 0xa0441187a316de 0xa400a800f0032 0x3c4468301104e 0xc0641f80150032) (w 0x97c12d809d05a9 0x96e409859d0636 0x281c413800516dd 0x7dc0f888330b2e)))) (q (q (q (w 0xc0441f82811046 0x1b4416c8b8085ab 0x101607e8ba50ea2 0x26744718a951701) (w 0x10140b947b78416 0x3f416a87b70d12 0x7b60f6830085ab 0x180c409859d123d)) (q (w 0x3c00c873515e2 0x36543884405802a 0x64007861d0636 0x208a3dbc301002a) (w 0x1f5e18082810b22 0x10143eb86010f6d 0x208c16a881703da 0x358a0f6c3010502))) (q (q (w 0x2c216ac1f703e2 0x16c416a840500e2 0xc04140882303da 0x7cc0f8826b04b6) (w 0xc04140882304e2 0x5b40a38b6e8163 0xb645c086cf0d1e 0x2b4a12dc59d01fa)) (q (w 0x1c4403884058592 0xb54389820b04b6 0x16c4058874701fa 0x54007801903da) (w 0x2c618082811046 0xb3412e809d0ea9 0x540078019056a 0x204c2ce81f303e2)))))))) (q (q (q (q (q (q (q (w 0xc0414088230592 0xb64591810e83db 0x7ec7018a67171a 0xc540b681710096) (w 0x1bbc477865f128a 0x20741b186e70dd6 0x1fd20f6c1ed106a 0x20fc05881ed027e)) (q (w 0x141c25540b18052 0x96e300863283db 0x9c40fb81f31ba9 0x1c0c54642818c02) (w 0xb56164802906fe 0x4c460081c10aa1 0x34446ba876914d6 0x15cc28482d50e2e))) (q (q (w 0x15dc41f89a10c9e 0x180401481670752 0x164c38885910e2a 0x20bc12d87130502) (w 0x7cc0fb82710162 0x70600a800f0032 0x11d426f81fb15b9 0x12f42a48827026e)) (q (w 0x30f428e834f097e 0xa432782710b9a 0x7cc0fb86010b12 0x2c441781c1107e) (w 0x186464886848383 0x7cc00a825b107e 0x2c4417827103ee 0x20220e0c1c11056)))) (q (q (q (w 0x124039813b0cc6 0x1de4378869102e6 0x245c38a860d13de 0x1e8c39a8835103a) (w 0x6400781c1111a 0x2c44178505002a 0x348458586428093 0x124305876d122a)) (q (w 0x3a409985051aea 0x7c40fa826b0612 0x22340b387a30e6a 0x2c441780290382) (w 0x3c00c8015003a 0x540e0888d10ea 0x12641f800f0032 0xd54419858f1059))) (q (q (w 0x7dc0f881b908ea 0x540078715104e 0x11ac06741338032 0x15cc12b8255015a) (w 0x188432485c313d2 0x20bc0ef827103e6 0x12e458741f38162 0x11b404e84990a96)) (q (w 0x7cc0dc813308ea 0x77c41f850d104e 0x1d5430280b1105e 0x7ec0b38327110e) (w 0x1db448a876f126e 0x2234413883f0c1a 0x5400780190382 0x20fc1a88a870612))))) (q (q (q (q (w 0x12417481f103ea 0x6e630282b88267 0x4cc0f9c507170d 0x12401480b1105e) (w 0x1c5c096887a8163 0x20ac0f881f5070e 0x640e0888d0162 0x1260248015001e)) (q (w 0x178c26f89b30ab9 0x1b7468987fc8163 0x1243a3860b0ef2 0x3c0e0888d0052) (w 0x1ff2007c0150032 0x2741f44019827e 0x4ce306888c8093 0x27f40e0c5c31ab5))) (q (q (w 0x3c1b983770e4e 0xb240f8c3630dce 0x1b441e41f58c06 0x5c40108b8d0622) (w 0x15fa010c65f0dae 0xddc32685c30b26 0x820fbc00f06e6 0x7ee30184c3026e)) (q (w 0x7ec5c8859d0091 0xaf43aa81f70f0e 0x1c440f882cd058a 0xd9c386860303ea) (w 0xffc1b983710806 0x126007837507f2 0x6434b41338266 0x1de43788363058a)))) (q (q (q (w 0x22341b3870d0266 0x316439740198092 0xd8c1648711063e 0x31cc3cb8bab0dce) (w 0xdcc26181370a42 0xfe400c8c4306ea 0x1814007840307fe 0x643028b5a8033)) (q (w 0x3fc3314019801e 0xac42e6404981de 0x3092099c5850afe 0x26a439741f18b22) (w 0xfe41ff801903eb 0x2ce20fbc00f0806 0xb641ec8bd50b2e 0x128c3978513003a))) (q (q (w 0xdd41b8837703ee 0xfe41ff823905d2 0x1cba00ec00f0806 0x645f481fb8f46) (w 0x3c20183f907fe 0x2e4400e8257911a 0x3c1fc83ff0806 0xfa404e8472803b)) (q (w 0x167412b425b87c6 0x2e441b9837104b6 0x3c1fc83ff0806 0x1cba00ec01d0e22) (w 0xdc400e825790de 0x640fa800f06ea 0x3c1fc83ff0806 0x7c630081f0803b)))))) (q (q (q (q (q (w 0x23ec34887450a59 0x3a426f87371a8a 0x129c2518b1510de 0xdd41b8872f1352) (w 0xffc201801917d2 0x743a3800f07f2 0xdc41ba8256803b 0x156c34641f5801e)) (q (w 0x162c389825782e2 0xdcc1bb8c25028e 0x1cdc2d3871100fa 0x741b88375162a) (w 0x7d46a2801917d2 0x3c20183f907fe 0x1cba0fac1f70c02 0xffc00c8be9000a))) (q (q (w 0x7de007840307f2 0x180407385930da5 0x2fa40fa872f04b7 0x100c1fc83ff0032) (w 0x914397426b801e 0xddc30081330b16 0x7dc38b83c906e6 0xffc00c8be904d6)) (q (w 0x74007840307f2 0x740fd888c803b 0xffc1fc801917d2 0x347200ec00f0806) (w 0x146c68e41f78a3a 0x87c01983e683f7 0x28642b68295082e 0x9ae46086c2843f)))) (q (q (q (w 0x1cd2138c125094d 0x271a140c1130246 0x24dc4ce81bb020e 0x16441da8c2e8573) (w 0x66c2b484a685ab 0x185a1b3c30b0603 0x17bc2fa841b0842 0xf9e25284ab121a)) (q (w 0x24dc47185ab0929 0xf361e68b1487f3 0x25ea210c6b70491 0x10f406244738082) (w 0x2ca423940c5819e 0x2ac221ec1250066 0x2dfc26184cd087e 0x12f221fc6050902))) (q (q (w 0x12e6302857f088a 0x15a62208445097d 0x15ce036805102e1 0x279a2bbcd7d1849) (w 0x422d5c07d0d6e 0x2b92319c51109fe 0x339a342c605077e 0x50c5e446b78632)) (q (w 0x121461946d380da 0x7241ab81d08daf 0xc843278ba88393 0x113c3854357864a) (w 0x1c3628d80068e17 0x9c2389c5570ef5 0x13fc25242718726 0x7b609081ec8e2b))))) (q (q (q (q (w 0x1c5e242811b0949 0x54c0668c1710ad 0x15146cf475589b2 0x23323b4cc9d094e) (w 0x3a44ee477b9606 0x48424789730efe 0x12a43bd47b789b2 0x22423bdc2d90592)) (q (w 0x31ac0c784a5006a 0x1f5e0ee850703da 0x1f5c42b877f0ef5 0x136441f87b71592) (w 0x262c3aa88ba8ef7 0x13240c78545101e 0x21b430d895710e2 0x123c26c877b12e6))) (q (q (w 0x27342a289248eab 0x129458a88890746 0x1d542f785f10336 0x1dec4b9886d0796) (w 0x21ca1e5c48f09b2 0xdc41ef80df0602 0x15140c48c6b031e 0x12aa180c4a5162a)) (q (w 0x21cc6358c690a8a 0x17f42428375138a 0x338c3b443018602 0x180430e8301087a) (w 0x21b44b983cb0a4a 0x136441f848f0ef6 0x1fc43bf857c8603 0xf7e1768ddc8797)))) (q (q (q (w 0x130a21ec45914e5 0x100428c454582b2 0x165c0d3451987ee 0xee40738860834f) (w 0x2f941d980108afb 0x18407088368eab 0x4cc2b484b90876 0x180c63d855715c6)) (q (w 0x10ec16a40e18772 0xb56379813307ee 0x133421c84151525 0x148c166814c8de7) (w 0x261404e824f0f36 0x28d429847698772 0x1ede1cb8d1a8ef7 0x1f5e23584651525))) (q (q (w 0x6f22bcc5990af1 0x1fd643689770602 0x15240bd8437097d 0x21b23fec51d0d92) (w 0x206e68388098c9e 0x2be1fd850b015d 0x10a40ec11d030d 0x3554122404382fe)) (q (w 0x10a411c861037a 0x108c20b85510306 0x190431e82210836 0x1e6c16389aa8087) (w 0x181c498855103c2 0x37454980430c42 0x1fd418f88230ffa 0x60e436864f1036))))))) (q (q (q (q (w 0x282411384af07a1 0x1b9c375866d122a 0xb243cd8be300f6 0x2a3c0c1844b0fae) (w 0x217c303893110ba 0x37454980431aee 0x1fd418f88230ffa 0x2504436881b0c9e)) (q (w 0x1ff454980430be6 0xc7c40d882301ba 0x10e436864f0fea 0x60e43f817b0989) (w 0x5ec110c3bf097d 0x1ec60844238a3a 0x10ec164879b1402 0x108c2a788fd086e))) (q (q (w 0x6f428e818310ba 0x24c402185051b96 0x181c436864f0fea 0x7843eb85508087) (w 0x108e6e5886c8307 0x12b443685050379 0x218428e8422895f 0x189c5494423895e)) (q (w 0x154436486cb0d26 0x108c40d8b2702fe 0x12be436864f0fea 0x2d1c0aa86230f55) (w 0x171448a88e30c96 0x1c9c37386e90b8e 0x60c203879b17c6 0x6f406e851d1526)))) (w 0x1fd449882c9095e 0x2164211886d0c9e 0x206c432860710ce 0x307)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,16979255381),(3,1108007568822427798),(4,6287759928510883792566804707188742),(7,163),(8,119860593524869),(11,119860593524871),(12,118207298977924),(13,119860593524883),(14,9798992004),(16,1042377552306031876766913732630),(18,1589821251701121029),(19,76473745596111829108850775),(20,1335320),(22,126033025614159698469126149),(27,66800826099900788803485832),(28,98967322140813),(33,9187491957589830311988),(36,14942245541958624911366),(39,53330340913183),(51,74357276766957403360002183),(53,1261055727171215367),(59,29319144656560684773179400),(65,178283314408939000453610389508),(85,222122824515637),(87,68009641239055373968752773),(88,881490688558545325553915420740),(89,7416419879479216906373),(91,5801031609881605718614593148952580),(92,1108016365384032295),(93,70126147096801536703266948),(95,1031434828875595912),(96,1878068121400131637),(98,7637744768020833730696),(102,16711491737),(106,1031441426146336915),(110,1153060607929049303),(112,75264192591703393015447649),(113,1013427028240867476),(114,117661972979867),(115,139100301754455),(117,17614157431096058850378155918396276740),(121,8412526031313100775445),(129,11363649242107862032389),(133,15717068780757343856017412),(134,76473819383094721889534152),(135,207993875794555023565875363844),(153,1108013066850255046),(160,224857241894961),(165,66497856775238581711151237),(166,1957936),(168,614066622311299973877240742008),(170,14094915812062336139300),(171,6003855716497035136342498396487684),(175,14362542231),(177,67405731997284298554245260),(181,139100301295703),(183,1261055726097432584),(193,9187491981231142412340),(194,139102516093015),(204,761166616981053492),(205,117112082899092),(206,76170591758968490734878868),(207,30528992889953937791459348),(208,1153060608130384091),(209,8449622213886123122823),(210,574473397570423017886463475845),(211,9187509990133973196998),(214,123160269398222),(215,10551956478464394240022),(220,1017931726775984294),(221,1387155418031472669),(222,1139528367697461300),(223,4026941462),(224,1108009766435545127),(226,9335178524913900683425),(228,623988277361513036796581281932),(229,1387164214594281513),(233,1139528917520589001),(234,136347495620693),(235,74357203052068943492169878),(243,118210990121107),(244,9445872500153832145056),(245,1139534415213011092),(246,1013427027301343385),(247,1153058408234393753),(248,9187496472737349959814),(249,1013428127954018461),(250,1121495822816559236),(251,9076811512392852299911),(253,9076811514592211124359),(256,32988905996308),(258,13134536697925339521029),(260,13134568224772871004165),(262,10773132750418941878276),(263,10773348923201055662084),(271,41875387953297746902003608734978605221),(272,122060220784790),(273,1026915284316102788),(274,1067478468093321348),(278,1324083581899038726),(283,136902553690209),(285,8032745358954830512807285652668457),(286,102266125492391),(288,28134854398303107606191469139650165886612687364102),(289,136347495620656),(290,9335079439123485098071),(297,29140413874205),(299,30528955942405000778661896),(300,8412670171244819292295),(301,1139547607003373655),(307,32038784983802034472189980),(309,1819664263292600364),(311,20805115926),(312,959382182840967301),(314,138548129177641),(315,999917328669024391),(316,2251609936497483573855380341899308),(317,102266259734690),(318,130857253396681),(320,7896021699202881994838),(322,881501563282706316697627066372),(323,175929175703597),(324,29140279599124),(326,1139534415078654100),(332,8744747577974843482260),(333,16912146455),(336,3383447),(337,25635987503),(338,1044948926493499528),(340,76473007604735746594119816),(347,1819630178432000029),(348,1878047778421514269),(351,175924880678941),(352,32039670540121858879045636),(353,954829647295184921),(357,111233277801849626221158417),(361,62870489056614781230874760),(362,616568497062341871769323380934),(371,102266662445202),(373,991342),(378,1540281106178498585),(381,6510313489),(382,42540427879315699914552581945036284053),(384,1121520016569073817),(395,27718025303),(404,27381235811),(406,1076477972109123735),(408,15385134029617613914138),(410,1121518367436087431),(411,16913375373),(423,1108007568553976006),(426,12544240880419607224340),(427,9335065929423108079768),(429,391842307860848669),(432,9334881263145278742681),(435,576944441355415021356473294996),(436,262470492295739760873408970758),(437,4095501482570561929220),(438,8560289167529297100950),(439,1121518367436087446),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(449,12101519029247043510277),(451,8120885333),(453,123709889429532),(455,9335097462319832735945),(463,1026937276964864197),(464,954875284611965060),(465,1026932878649892996),(466,1026937276696404100),(467,1026937276964839556),(469,9335065910730336477337),(470,1139509671972495385),(471,15089819494548301324294),(472,1468220762757849094),(475,8560221605838170685575),(480,27489871282198),(483,963883583378350214),(485,1134992873709019184),(486,564565040962561214757110710404),(492,454892702778335261),(495,3791270979426341988727492238173705745409024028),(499,9445872513348978516116),(504,170430141210649),(505,756658067269287965),(506,15053020595190753755202),(508,126034243351505880654315556),(510,27716673567),(511,932334193106534532),(513,986377388634980484),(514,184667377609375752),(517,15975119085003753037832),(519,7220787912409933663549492291813412),(528,1771072098453726347272),(534,77380587539282836839481501),(536,9335047913926496256052),(537,136901345747097),(538,1044953325010231492),(542,53332488560688),(543,567043339077297200894206722180),(553,1585320400316342301),(569,120960574595205),(574,188022595969046),(575,5192923324204827119539711298215989),(582,32946955232168386186657838),(585,1139511872942481555),(596,3726512548007385628713),(600,1603340297994674249),(601,1013429776953188485),(602,5839044633),(604,8560307181928612225222),(607,122060220711062),(610,1013428127551529110),(611,1139527816062607517),(612,1135000025098764425),(613,15385134047211947704346),(617,9076807008792956420246),(620,1139547610023633080),(621,8120885315),(622,84632629693310391027965974),(625,193520556793885),(629,193520556679197),(633,262471399174598936929398964252),(652,1135030266232430748),(655,15034212566),(657,130857454583974),(658,9445854479156642119833),(661,3579082728199984545812),(668,12101519022649973981192),(674,9076766473646993776787),(682,815235655193903188),(685,15680187379546696523784),(688,11807312356047503826981),(690,139102919499972),(691,626466576951970530033482834068),(692,131406069620886),(693,71637304308265030409142420),(697,1261048030455603207),(699,9076843043636752220311),(700,1153058409173819545),(702,9334957834235622391860),(705,3726679198787932069917),(707,1026937826452086931),(720,11843170009681141792776),(722,154484739457046),(723,16711590057),(724,1032498819066746063026261762121),(725,30528070408617471045214230),(726,2621457),(727,4706083583113257596556229586518148),(731,11275468849),(732,1153060607123431581),(735,130307430383788),(736,138554371571884),(742,16040706222),(756,1945622115810689074),(757,138003139313814),(758,611612505554079163135789801636),(777,9482761497894420971673),(780,139104932864201),(783,47833453862943),(789,9076816018191838306482),(790,138555311210682),(793,995412629462950021),(803,25636487259),(811,1751936540138848260),(812,9076870068534930423976),(813,1769950938648330244),(814,101716705206406),(815,3449113),(816,901161),(817,1823994134176776196),(818,1842008532686258180),(819,7748447747163028619411),(820,136902688022681),(821,1008859098793811993),(822,26391030841352),(823,30528070408622419048865812),(824,59378997100592),(825,8560320698775009263749),(826,14647097636781151133702),(827,3318025),(828,3350793),(829,1108003719927357575),(830,3481873),(831,13023761630398553096200),(832,9445872497405590012092),(833,7220787912409933663550592340410414),(834,123709488251087),(837,391839557940879368),(839,3514649),(840,3547417),(842,10330568534579856220180),(843,4464589483685049475094),(845,3514655),(846,3547423),(848,3219749),(849,3252517),(851,3350821),(853,7382769744),(854,25636585519),(855,3350823),(858,29319845686892427106131985),(859,7416406362082795241620),(861,3547433),(862,14499618272979467206722),(863,26389956968468),(864,262472305979671133941301526556),(865,1819512527466643500),(866,1842030525603495980),(868,1153045214430617760),(869,9445872513899271258321),(870,55528894357545),(872,3547445),(873,66525352632327),(875,117111143178387),(876,1121527164670066785),(878,3547447),(879,14942340130748496445506),(880,32988905996310),(881,3350845),(882,1139547610023370905),(888,3547457),(889,1004424226965717044),(890,564565040003244952883033219204),(892,3318087),(893,3318109),(897,2695216),(898,3481929),(899,3514697),(901,262472305979671135590367641628),(902,1108009218089869462),(903,14610298737421724516418),(904,756685010740740136),(905,136904567193764),(906,986405430476644500),(907,120960574726291),(909,1002816059322052934992117514246),(911,138554371571901),(913,1139534415078768788),(914,1135044007711416372),(915,901168),(916,2150145887743282344719585862893574),(917,262463237744544753136515039236),(918,1076480171736342663),(919,138548264091780),(920,382838957232504857),(921,47834460454943),(922,963850593599782998),(923,684627416702812184),(928,2891897),(929,1008886589873487968),(931,810728206269186100),(933,26390359646216),(934,3481957),(935,2150145892881844370977902158749700),(937,7748752010422708280649304978604076),(938,8043748802220925706402),(939,5903647236803349586053),(940,574473397349116151990498689177),(942,3481969),(943,33551602609415338357899308),(945,109957001945160),(946,9335061429123894853728),(947,12081062043),(948,616564265194662299579494506548),(949,20804984885),(952,454916893577650201),(953,1044949476249239687),(957,3579028678404768735254),(958,76472860084835697019748486),(959,138548934582325),(960,262463237855265752722788368388),(961,68915560935102388437680265),(964,1116958684795543581),(965,382838957232504861),(970,136351858229289),(971,1117012568181407864),(974,202317522141225),(975,170430141186079),(976,900766659550552089),(977,9334710100518767632471),(981,17614319690372888063741565640026431525),(986,1126036811409932466),(987,1031448024021835924),(990,7416419867933875028103),(991,29059375154),(998,72241877799447149084442760),(1002,8301958157414907936913),(1003,8302016732799110881332),(1006,222108462850101),(1007,712735),(1014,66522534060052),(1017,6789163017631221293095),(1018,77380439947296057846865972),(1021,64987400661665223802036359),(1022,77379554481079565893968025),(1028,1157562008532844596),(1029,77682819007702244307738788),(1032,9335178538108174434461),(1034,70126110207819738898407560),(1036,1121514518205604009),(1037,1121522216397602868),(1038,5903665252851260653701),(1039,9076811512392852299977),(1040,9187523500931043066009),(1041,5132014196880602846672463045107764),(1042,7859218300092588294291),(1044,66498779207020608142491780),(1046,70126147164364328548991125),(1048,1787965337627713540),(1052,1031442526463664276),(1058,22884917340),(1065,684600473701228568),(1069,53332153073695),(1076,202317387923473),(1079,1139534415078768836),(1080,7859213796492960931987),(1081,7859141737249454194841),(1082,1548409),(1084,991292),(1086,7859069664260307075112),(1087,9445746393866841956512),(1088,1026935627428962436),(1089,2547822),(1090,1121522215726686376),(1091,991249),(1092,7859141737249454235781),(1094,1116972980930379896),(1102,262463237744553761984097738756),(1109,15385071001762416369684),(1115,9298064320797154025604),(1120,3129391),(1124,153933305774099),(1128,1396239036230328373),(1130,20804460563),(1132,626473226892776360600414953525),(1133,2892057),(1134,6936804533563372576901),(1135,9445746396615687774361),(1136,3129427),(1137,3416421),(1138,3023205),(1140,1387155418501259289),(1141,3383639),(1142,1121522214786949255),(1143,3383607),(1144,170975736021012),(1145,29138736037908),(1146,46732801155094),(1147,12101501001654058950673),(1148,130857454428326),(1149,153937466564628),(1150,9445746393866841620625),(1151,66498963579883003948712076),(1152,1044959372793684103),(1153,25638125590),(1154,2809878),(1155,6641530511650326749316),(1156,6198808653876867432469),(1157,270242367599198216),(1159,20804182038),(1160,170430141210655),(1161,122060220809366),(1162,3383679),(1163,1031445275377049801),(1164,5839142934),(1165,5839167519),(1166,959382182841196677),(1168,170432422879279),(1169,990909030104211609),(1171,1139547611433074913),(1172,95668787273862),(1173,53331683090470),(1174,3137889),(1175,123160269275341),(1177,2548021),(1178,1333091880732368901),(1179,3416405),(1180,5192923325111779765714608624762980),(1181,8707894651363880632489),(1182,3448953),(1183,9445872501804106473676),(1184,1121520566459244712),(1185,9076843043637893341350),(1186,3514721),(1187,42041886295825899222089921275677278376),(1188,53331683147824),(1189,32988906012708),(1190,9076843043637490737350),(1191,228704928890960),(1192,9150490359409638965264),(1193,118211594494102),(1194,25636487251),(1195,1121531560635736217),(1196,1013427028241260745),(1197,120960574455955),(1198,1477290092405530632),(1199,2629943),(1200,3355836454),(1201,6825997952935096811548),(1202,1112492474403037332),(1203,959379434061930644),(1204,14831853590),(1205,23624032353),(1206,10920927384338698674184),(1207,139102516387987),(1208,2547760),(1210,262470492037476332793191841836),(1211,140754200223928),(1212,9445633786827888050248),(1214,959370087072440467),(1215,116553869893655),(1216,7933005284632488460420),(1217,3726481021160592318493),(1218,136904768676024),(1219,74960817064825511073480744),(1220,66524010545172),(1221,120960709206164),(1222,139102448705566),(1223,633901773896644841369205645522),(1224,9445872513898734067869),(1225,1139527817807241364),(1226,1261037034399662085),(1227,125908377215140),(1228,794641),(1229,1044947826982305928),(1230,3416373),(1231,8560320698774472663204),(1233,25692699239112873404039188),(1234,9335169515514951745656),(1235,76473819473160116897390712),(1236,9335034403677772824780),(1238,1108013066849689735),(1239,725163659088871452),(1242,3449209),(1243,1603389776487817314),(1244,2629753),(1245,991280),(1246,1108003719121903763),(1247,990910129817165977),(1248,3129435),(1249,9335052421375286984858),(1250,828761849185280148),(1251,1531270607113969684),(1252,24764170350),(1253,1108003719927685270),(1255,53332488675359),(1256,11363577184513824161817),(1257,1121531562716209305),(1258,4026941478),(1259,46732801204249),(1260,1044961021926908037),(1261,32988906012692),(1262,4026966036),(1263,3557007380),(1264,3557007385),(1265,193521496367153),(1266,1139534415614607388),(1269,138555311251631),(1270,21475328041),(1271,66522131382292),(1272,1108016364378439846),(1273,7416419872882147139734),(1274,3221536790),(1275,3129395),(1276,3088422),(1277,47830836387848),(1278,3383334),(1280,1071978771534889126),(1281,21475328017),(1282,328795760898637841),(1283,8560320698775009566884),(1284,3449161),(1285,436893149219553288),(1286,436893149219569672),(1287,3137847),(1288,8187691046),(1289,228702445445137),(1290,96717976684280812919078941),(1291,68916667739741308687400985),(1292,9298203974172413624516),(1293,76171071437359852419358856),(1294,1139514621721690274),(1295,1134954939550998536),(1296,20892398829588),(1297,3449129),(1298,169328817643556),(1299,262463237855234218180017823750),(1300,8302025743298712887456),(1302,11807055755334630735920),(1303,3440688),(1304,9335097462319832735908),(1305,83573018345605),(1306,1589810803387867158),(1307,20804182054),(1308,1139514621251829917),(1310,8188076124),(1311,8188076112),(1313,227064721104921),(1314,3514711),(1315,60479649685545),(1316,27649646684),(1317,109960827248721),(1318,139104932921569),(1319,10920927384338698674214),(1320,4543764891207636187702396808429704),(1321,1121522207806791721),(1322,62870046267194771252543621),(1323,9335160511064878760114),(1324,1531278304836354068),(1325,17181909224),(1326,47832312782868),(1327,23623114825),(1328,2891836),(1329,3129423),(1330,3481897),(1332,193520556802121),(1333,77380587534781988608811208),(1334,2621481),(1335,1135017066924613713),(1336,122406875511274444941312006),(1338,2547834),(1339,154496953671705),(1340,2547753),(1341,1044882943983665172),(1342,32987026735124),(1343,3407920),(1344,12544240884268099321929),(1345,1787965337157812228),(1346,118211795779732),(1348,77380587629359780612186260),(1349,42041541452770861791971978035911262355),(1350,12101392913613734617113),(1351,8412616116498780954676),(1353,981897982156111924),(1355,3726679202636424093766),(1357,1387155418031357977),(1358,1026930671908069381),(1359,3579082725450735714312),(1360,42041541452770861791971978035911262340),(1361,70126147164344535259332741),(1362,3579082728199514783764),(1363,1783483730447679532),(1364,20804755494),(1365,1603349094557589572),(1366,495449291499372592),(1367,486442092244631600),(1368,1031444175731146949),(1369,12101519022650443767878),(1370,136905171443910),(1372,16911638551),(1373,7674750867053080682629),(1374,3579051200253008257044),(1375,2531609),(1376,32644723813294625893433412),(1377,3557138452),(1378,9445872477612233072813),(1379,756683907134595081),(1380,16711614633),(1381,1121524412736503960),(1382,1153058410314768537),(1383,3394583752915957235732),(1384,65894242622850078675615876),(1386,391858252255797268),(1387,871606505633623526136498110493),(1388,7382630448),(1389,193520556744733),(1391,123314344747336099095494722),(1392,153934379556871),(1393,136904567210150),(1395,123709756727497),(1396,626466576509383791248390987924),(1397,1819630178432040989),(1398,1121531562515046584),(1399,83571004596248),(1400,8412530502476195242009),(1401,16040648878),(1403,14362534021),(1404,8449626716386238996644),(1405,6789217068524942598277),(1406,9445746396066401747101),(1407,107598382897330015296585737),(1408,828750302635278469),(1409,16711983288),(1410,238071984275478),(1411,6896653167013176954001666823831620),(1412,7859249834636969386117),(1413,3129595),(1414,16912146517),(1416,846777897163235461),(1417,436899747228958742),(1419,1022420481855627428),(1420,1477220814515544081),(1421,1022418282630906004),(1423,968391031027835033),(1424,8560226109437798195345),(1425,15054128489496454905885),(1426,1135011021691650204),(1427,9445872513349314060436),(1429,71637415128354257066598598),(1430,1139547610023633044),(1431,66497856797758229383905413),(1432,9187469457737326862484),(1433,959382179284066437),(1434,117111747141780),(1435,1135032463845400645),(1437,1333121018059104264),(1438,16711753912),(1439,170430141087775),(1440,636377653311096785366848798888),(1441,23624130657),(1442,71637267518359673010102420),(1443,3129403),(1444,1108003719926571031),(1445,8120557590),(1446,8302034753246343700625),(1447,1477234008990973960),(1448,3394583752915957219336),(1449,122060220711091),(1451,2951807851951399550984),(1452,1032498819066746063026261762116),(1454,436893145997934600),(1455,77380587620352029118365877),(1456,92367097618472),(1457,968383331761192988),(1458,3547177),(1459,991273),(1460,99135643833552435346219033),(1461,15053020599039849799746),(1462,7859209291242790887558),(1464,1139540462862303411),(1465,1139528365549494324),(1466,1261030437598470149),(1467,210027524907033),(1469,24696938544),(1470,13134536697925339783204),(1471,999917325649100932),(1472,11363649242107861958661),(1473,6510305365),(1476,900812292571799592),(1477,24696946735),(1478,20803952659),(1479,990909030104211589),(1481,202317320953929),(1482,1261054626988498963),(1483,130307430523052),(1484,53332018438169),(1485,207263780880409),(1486,414377897042845716),(1487,16040706225),(1488,1603336997244870697),(1489,13577925160464680755280),(1491,170427658002457),(1493,3383318),(1494,2891798),(1497,210014908588079),(1498,118211594469526),(1499,3129451),(1500,210027525054511),(1501,8449455562006065258644),(1502,122060220833993),(1503,118211795820694),(1504,195720251220004),(1505,1139542110049312935),(1506,170427591024662),(1507,990909029164490905),(1509,77380587498732848476881044),(1510,9150490368207477612664),(1511,1153060607526084765),(1512,2621629),(1513,108312969494662),(1514,1026940575633997924),(1515,10920927381589449711621),(1516,71335183677961894102401192),(1517,1387137825643929620),(1518,4058770140507771895876),(1520,25636487227),(1521,21475172369),(1524,981902380337037398),(1525,999484),(1526,3547196),(1527,262463237855234218179547938820),(1528,1261030437329993745),(1529,3383406),(1530,2629654),(1531,393238),(1532,623991905946996022877976330372),(1533,9076870065235657613478),(1534,1044953325010231432),(1535,8412674679794329354372),(1536,1153060606586691772),(1538,64381978300462753186365464),(1539,8412697195593711812805),(1540,10367398970685036765209),(1541,3539054),(1542,3129583),(1543,1400633229484130312),(1545,792313664112040562865685569542),(1546,6510157865),(1547,335894),(1548,968391031363379333),(1549,122060220735638),(1550,8560226109437932347527),(1551,70126110207819738898301060),(1553,2301974),(1554,9076843043636752220294),(1555,6510215190),(1556,9076766473646993317968),(1557,70125962683406745123029128),(1558,1044949476249747589),(1559,70126110207823587592184006),(1560,1237033),(1564,3969679664935280474793129573946818688950059052),(1565,66498484090639526938181777),(1566,16040730798),(1567,1837515932202229766),(1568,193520556695625),(1569,981897982155882520),(1570,959366236768223379),(1571,1067478469435760772),(1572,157232243351566),(1573,1139534415481462938),(1574,8120967248),(1580,1139547611433017528),(1581,1603411766250586180),(1582,8120967241),(1583,6789217058628868120709),(1584,6789122481387425898629),(1585,63778253305456582278062212),(1586,66526963736605),(1587,9150598491985956544632),(1589,828750302635262087),(1590,68915560935102388437680260),(1593,991254),(1595,136905037226180),(1596,1108003720128938134),(1597,136905171443809),(1598,120960709206212),(1599,1265559329550417945),(1600,1031445275242807497),(1602,9445872506202488479932),(1603,12544240884268099248148),(1605,8449599694788474871961),(1608,75263971163212265605611654),(1609,210014841978902),(1610,1139527817807241369),(1611,1126035162142490802),(1614,120960574963845),(1615,170428396429350),(1616,5839167513),(1617,7268863942938726662278),(1618,2793783),(1620,1121514518474203272),(1621,12544222866020157857817),(1622,8302025743298712903840),(1623,1121523865732440199),(1624,8818588612860923199624),(1627,77379554490089512451121301),(1628,3209972182147781599249),(1630,8301845569623179034640),(1631,1139528917520195737),(1634,47831977345055),(1635,16040730801),(1636,990909029500035205),(1637,1031441426146295955),(1639,1603336998251765833),(1640,1139547610023649464),(1642,7932928713543084351635),(1643,1071984269831364809),(1644,8120508433),(1645,15906668685),(1646,175928101806101),(1647,9335065929424987136153),(1649,950360688592978068),(1651,7416419872881677353108),(1653,1031441426750709908),(1654,1044953324540428424),(1655,9335178530960543547549),(1656,25636249649),(1657,20871569433),(1658,26297162171447533185081369),(1659,1878056576527925284),(1660,1044945627622998151),(1661,9335178530961348853917),(1662,202315508604967),(1663,138003609215111),(1664,53332488216601),(1667,17181909221),(1668,9187325324955051303060),(1669,122060220211335),(1671,30528513261094473547677716),(1672,1139528917520588948),(1673,170427859329049),(1674,17181909193),(1679,122608030015634),(1681,1022438075987951764),(1683,122060220809351),(1686,23623114829),(1687,9150292209824074612856),(1688,1031438677367619720),(1691,19948973304261589440970756),(1693,2150165702038314504837535380291612),(1694,60479649685552),(1701,11363649242107862130708),(1702,8781695123063431332009),(1703,8560320698774204096645),(1704,1067476821644779680),(1706,990909029500002437),(1707,8117526774614708363397),(1710,7859159753297432412313),(1716,170427859460137),(1717,95668787273879),(1718,5838864415),(1719,5838864409),(1720,492749102924242514252317917318),(1721,991270),(1722,1139534415213011140),(1723,1139534415213011077),(1724,1603336999258267693),(1725,1842030525804879918),(1727,8560226109437932413073),(1728,21475328045),(1729,97318457409577),(1731,10920801280799883427865),(1733,7382687769),(1734,7859159753297432559769),(1735,138553096519884),(1738,5838807065),(1739,1657384041668223024),(1741,32038674249289998237229062),(1742,8120885279),(1744,1135030815786934473),(1745,15385039471619370270793),(1747,981897982156013608),(1748,59243416400319521383055493),(1749,1819512527668027438),(1751,5132068668660404439587100711616657),(1752,8301845569623179599924),(1755,6789163015433339699345),(1758,1603411766250340388),(1759,981897982155915292),(1760,1013431426018943123),(1761,1387164214124494893),(1762,1013398437112283152),(1765,9335065932723052249140),(1766,2150145887743171664255145149112326),(1767,27716960366),(1768,991339),(1770,1108013066849992870),(1771,9150287705672744869909),(1776,491558),(1777,1824030971037630470),(1778,9335097462319832473769),(1780,9150598490336890331256),(1781,810742502202318983),(1784,74961702832839809687953528),(1785,274854728576330451827911147564),(1786,1121531562514907305),(1787,1139540462795194525),(1788,193520556802065),(1789,1400666216913584157),(1793,3355836438),(1795,32988905783313),(1798,8117288054694178029629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180c2fa817b0981 0x206c0de86cb0fea 0x21b40c185490a9a 0x1d1c24486848847) (w 0x21b46e581bd04ee 0x10e0c180430846 0x21b42828cb7164d 0x10c18080430306)) (q (w 0x56c0ac87468087 0x10e40480428307 0x12142bb80630e8d 0x13f439240638bf2) (w 0x1d1437885ac8847 0x112c231852f0f36 0x108c54983b507d6 0x66c5ff84a509be))) (q (q (w 0x180430e817d00c6 0x12be0218863019a 0x12bc2c8802710d9 0x9e0c18861019a) (w 0x18c2bb8ceb0659 0x9c63d858b0aae 0x180402188630306 0x116c35a4027819a)) (q (w 0x110c21b8a550f36 0x2f8c3cd40638752 0x111c5d58a550dce 0x18c0b284bd0de6) (w 0xec1c98a9310ba 0x129c0cd84df0846 0x4dc0218863193a 0x2c00680cd1082)))) (q (q (q (w 0x180430e817b004e 0x355420a83ec80c7 0x110454983c70732 0x120424185770db2) (w 0x18740be80630bf2 0x334300804310c6 0x14ba031c0270016 0x4dc26f8165975a)) (q (w 0x18c2c8885d08b2 0x21b20cdc04310c6 0x162c0cd898b1046 0x9e066802700c6) (w 0x2fda031cd6d0ff1 0x2eb44b5419b826e 0x21043cd809d07d6 0x4dc0cd82c9059a))) (q (q (w 0xee416a85f90986 0x6f430185590b22 0xcb6436885d091e 0xcb4432859701c1) (w 0x217424781bd102e 0x186443140e190da 0x38642e886d01c2 0x39c430819b177d)) (q (w 0x38442f885d10da 0x18e16480628337 0x21845df8177004d 0x217c42e832100c6) (w 0x217459e884101c2 0x16fc14a825c804f 0x241c2018df70466 0xe4c4c5852101ae))))) (q (q (q (q (w 0xad41f486f30872 0x2efc0cd876907d6 0x205c2ac857d177a 0x1b9c1af833903a6) (w 0x1eec3fc813f1756 0x21b4301892712ae 0x217c42e80270b3a 0x1d541f4406381c2)) (q (w 0x27443283910aca 0x1b9c2d6879b00c6 0x1eec3fc813f1756 0x205c30181d312ae) (w 0x9c2ce885f10da 0x2182013c85d01c2 0x9e3fc80270fbe 0xf244208a530489))) (q (q (w 0x21b425681bd004e 0x1aaa031c86d04b6 0x66e01380e188b2 0x32ac1bc8ba3151d) (w 0x1cec39f89370eba 0x11641e484e914d2 0x5720dec7db004e 0x272c29189bd00c2)) (q (w 0x2a142518431077e 0x186240860310da 0x245439f89c115ad 0x1c2437f87050de2) (w 0xde461483a9079e 0x66c2e185c500c2 0x59c0de885f0902 0x164c301886710b2)))) (q (q (q (w 0x9c22c806310c2 0x18606687bb0fb6 0x99c16e8ba70ff1 0xd8c1af82c5057a) (w 0x1eec43386f10dba 0x18603081ab019a 0x116403087450a61 0x2d245064061804e)) (q (w 0x1f422c825b8ef6 0x21042408027052b 0x18c430860300c2 0x6f60de885f065b) (w 0x4dc0c189691939 0x21840de87bb0902 0xf143a3440380c6 0x10c44c58c9d022a))) (q (q (w 0x120420184c31396 0x180c43681bd0f76 0x2d3a0dec06310c2 0xe0c2d984038e9e) (w 0x31ec4328a8f0b06 0x1cf42e185c51412 0xb242998aad155e 0x6f442f84e908b2)) (q (w 0x9c1e488670fb6 0x2a020dec0611082 0xf244338a8f0806 0x1eea1c1c8650706) (w 0xcb642f832d197e 0x31ec43285b30706 0x170c2e289371412 0x2ab4557873b0e7a)))))) (q (q (q (q (q (w 0x18c430886d0a66 0x11640308841037a 0x18442082c9004e 0x2d3c03783b08707) (w 0x1af437b84591566 0x216427084e7151e 0xcb443283c910ce 0x170c2e28c7b0e06)) (q (w 0x218443683830336 0xb2401381bd00c6 0x3342013c0611082 0x10c073886106ae) (w 0x9e436802710c6 0xf5a021c45d16ad 0xb74395406180e6 0x50c11585a480c7))) (q (q (w 0x17fa0cdc5e715c2 0x35c06d84c109aa 0x10fc06f85fe81b7 0x36c25284a7099e) (w 0x36e2ab86050902 0x4c41e281830985 0x2a0a06fc6050e8e 0xd3a0c1c07300da)) (q (w 0x9c43541bd8c06 0xd3e09f8c72865b 0x17fa1abc5c304f9 0xd5c5b943838ece) (w 0x16121abc02710d6 0xee42ab858d0562 0xf92201c5cd0c0a 0xd5c17544238116)))) (q (q (q (w 0x21aa1abc02710d6 0x1eaa175c02705d6 0x217c2ae8841070a 0x2efc207848d0b2a) (w 0x4dc2ee86230a46 0x2eac5a3864b044e 0x2194433885913f2 0xee42e285c70b86)) (q (w 0x1dbc4718b7305d6 0xd5c305876d122a 0xfa2175c02710d6 0x254631435797a6) (w 0x10c61fb892e870b 0x1e1c4718aab0c95 0x10fe304893d0ede 0xf3c1eb804d0761))) (q (q (w 0x155c2c789008887 0x3fc160849488b7 0x133e1e28bb4895f 0x21b226ac2eb10d9) (w 0x49459945218e46 0xbac62e885c8a93 0x45406f457d90da 0x15f44318d770e46)) (q (w 0xcb4240886d197e 0xcb621883a281bf 0xcd41b780d706e5 0x25145a14335837a) (w 0x21ac431860b0eee 0x14822bec98b004e 0x2a4a290c57d0902 0x1eea2bec51b0a3a))))) (q (q (q (q (w 0x1eec4f780df027e 0x1fe406f80e910d6 0xd8a06fc521004e 0x1a5c290c87904fe) (w 0x18443bc86f10b3b 0x327419a898a8b4b 0x47405745bf8902 0x37922ffc1dd001a)) (q (w 0x1f42349c5570b1e 0x1c4a34bc857063e 0x93c128858507b6 0x1ad630085570b2e) (w 0xd5a379cdcf0d8d 0x26221abc1e70772 0x1c964ca80fd0046 0xb243ce81c1048d))) (q (q (w 0x1d1e5b388568383 0xd6c45d474f830a 0x13d41f784ee86b7 0x15bc14b830887df) (w 0x19cc1b8421b8436 0x87400e42978ae2 0x121c52b4297852e 0x13d603e8b5689df)) (q (w 0x45e08b81290039 0x19ce3e180050f89 0x1da642480051095 0x22e23bdcab10ad9) (w 0x18b23edc8ad000a 0x369a3facaf304e6 0x3012404c4f70a06 0x11ec1aa48178236)))) (q (q (q (w 0x1a7c35286570092 0x126a024c06d00e6 0x16ec516447b895e 0x2194246843e895f) (w 0x25d416284af151e 0x171c2e286210c46 0x372c203864d0c96 0x219c28e857d168e)) (q (w 0x10fe06f885f10b2 0x1d92257c51b0a9d 0x163c4ec457d8a0a 0x1a7e30189d28caf) (w 0x52a352c127102d 0x193c544414b83b6 0x7ee24381fa8ecb 0x2ba243c4890a89))) (q (q (w 0xefc25c40af801a 0xf3609383cc8973 0x34ea1fcc37f07f1 0x1e402144098812) (w 0xb5630082d48087 0x552004c0030011 0xaac05e41559782 0x1b0a155c0cf018e)) (q (w 0xa440e845458d5a 0x722148c0390392 0x203a0e4c3370532 0x4400e42998fbe) (w 0x205e1348b24866f 0x22cc40dc005114d 0x5c40a183ae9047 0xebc464482782e6))))))) (q (q (q (q (q (q (w 0x209c039806d0cca 0x14341a881d0904f 0x16341ca85709057 0xcae1958310905f) (w 0x18142ab858d1285 0x224c44483cc9067 0x25e444d81990af2 0x186c2f885ef0c0e)) (q (w 0x22820ccc85d063a 0x1d8c44945798c9e 0x15e44bc81990a4a 0x66642e8607063a) (w 0x152a292c11912b5 0x29a22bcc4650a3a 0xd047034763946a 0x20de5668026906b))) (q (q (w 0x10dc13a81bd06b5 0x141c6c787f108ca 0x20f629a841509ee 0x128c3f8848106b5) (w 0x11ac209827503da 0x21863bf81be86b7 0x129445d81210536 0x1b246c784830a36)) (q (w 0xc7443682d90a9a 0x32e445d48658602 0x14f43f8836f0f5e 0x21940ee817b03c2) (w 0x1a5c407883d06b6 0xc0418e886d02ce 0x14f6689880e86b7 0x20f63e8886d19e6)))) (q (q (q (w 0x1ebc3bf81df018d 0x5a4034807905e2 0x107420980e91142 0x140c25184a512b2) (w 0x275c45740798902 0x1a6c62480b500f2 0x1b6c09f899d0d1e 0x14f44078d8f0daa)) (q (w 0x1e616c851b0a3a 0x6ec4ce86e91405 0x7843f887af0efe 0x2e74407453d83ba) (w 0x275c407486581f6 0x41c3bf89da90f7 0x1f4441b888985b2 0x21963f8860310ca))) (q (q (w 0x58229ec2d90a79 0xfc01883e90772 0xfe06b8259026a 0x215a09ac87b115d) (w 0x7846db41619592 0x4dc283886084b3 0xb6441f836f0b7e 0x1a5c18d886d00f2)) (q (w 0x21b409a885702c2 0x215c0b086970636 0xc7c18d883c80f3 0x215c0b080791176) (w 0x4d603e89fa80f3 0x10741d48ab50745 0x1ebc2e184b70152 0x2f8c32688e103a2))))) (q (q (q (q (w 0x4840f681dd0a0e 0xce43bf86e70f1a 0x1b8448283fd0dba 0xc7443682c91222) (w 0x22ba0b0c0790602 0x203c14d81611236 0x4d440741618792 0x4d603c81610fa2)) (q (w 0xc040b0cb0d115d 0xdbe58688ba8537 0x20f618088af12ee 0x22ec09a8d151141) (w 0x262c0bf855090c3 0x140c3428d8e9123 0x12041ad889109ee 0x21921adc861107a))) (q (q (w 0xd6c457886103ba 0x22243f8486589be 0x12bc28e8d8f0a16 0x22bc43088650a9e) (w 0x20f418e886d06b6 0x1ebc4ce8a12895f 0x1fc43bf81e10376 0x1e425788df0aa2)) (q (w 0x20f418e886d05b2 0x2332257c35b115e 0x341c511850b92da 0x1ebc03d83630dd6) (w 0x363c450846b04ea 0x14f42a6851b1b42 0xc7443680790ffa 0xd6c4578861107a)))) (q (q (q (w 0x37ec188454f895e 0x1c57e81370fe2 0x4dc701400785b2 0x119421b8275097e) (w 0x10542a180071b1e 0x22bc257854f0a6a 0xb64430860306b6 0x1e441e831d10da)) (q (w 0x2f8c4af890e800f 0x10dc3d784bf026e 0x2f8c3d7427588ca 0x1dfc0a586e706b7) (w 0x1b8439788ef0672 0x4dc0ad8159121e 0x288c63b850a88cb 0x1ebc03d8be30dd6))) (q (q (w 0x22846a8846b0826 0x11943868da11b1e 0x180c2a385410592 0x1e4003853b04ea) (w 0xa6c45d427586de 0x2c04089872f1a16 0x9c18e818d0312 0x4d459e88a08537)) (q (w 0x6fa1b7c15b1176 0x63c16b8b110672 0x3354397812315f6 0x19a445081351176) (w 0xdbe18e836f026e 0x151c13a80270536 0x9a13ac0070a76 0x2814450429b86de)))))) (q (q (q (q (q (w 0xc1c59e833903f2 0xc7418882d7060a 0x1e45f186e711de 0xa6c0f081750f5e) (w 0x1eba0bac137004e 0x7740f087f1106a 0x35fa14dc175026e 0x2f8c25b87af0752)) (q (w 0x4d445085911176 0x1e413a88bb08ee 0x23bc37386db148a 0xdbe09b8175121e) (w 0xb4c0e3826d0351 0x1ebc27d808f0152 0x1cbc5f18465023a 0x1b9c1b7815b02b2))) (q (q (w 0x1b8447783390efe 0x4dc0ba829b121e 0x9d403c82c90472 0xe9431687b482eb) (w 0x74421283330ece 0x72405180ad0faa 0x14dc1e5811112a6 0x12244e584c11b1e)) (q (w 0x1e416482390e5e 0x14f41748275091e 0x180c0ba870d000e 0x288c3ae81c08147) (w 0x11742fc86eb0dda 0x1ebc26188a117c6 0x1a4042805d0116 0x363c29b822080bb)))) (q (q (q (w 0xbc30980af11fe 0x28c0068b010062 0x1c29e807900ba 0x28e30181750e1a) (w 0x1cbc65785f9099d 0x184c30a8111023a 0x14f40ba818d030e 0x2072051c0a3000e)) (q (w 0xef439740af812a 0x2bc0c383eb0222 0x92418b86b0815f 0x12a43bf80af00d2) (w 0x1e416488cd0406 0x14f416c817504ea 0x22ec09a88a10b22 0x370414841a98146))) (q (q (w 0x7c41ed83b50e26 0x2bc04581810e5e 0x2bb42ab8613034a 0x1e411c86010352) (w 0x14f4174817504ea 0x22ec09a88a10b22 0xf42051c0070146 0x228459b807b08ba)) (q (w 0x12fc2c88b030752 0xff450488bb0d3e 0x203c3d786e70dd6 0xb2429f81e106c6) (w 0x9c18e817500f2 0x22ea057c0070146 0x2284300813500ba 0x2c04089872f0116))))) (q (q (q (q (w 0xc74057818d0312 0x1e40ba80a3004e 0x22846d08b3080bb 0x262c24188bb026a) (w 0x184c0908507094a 0x1c02e88af0602 0x2f5c59d872a800f 0x2ae43e8405d8592)) (q (w 0xd8c3738bab000e 0x172003c0790592 0x1765c6831105ba 0x320203ccd0f1345) (w 0x1eba051c48309ee 0x4d60f080af910e 0x15820bac123031e 0x30920c0c6dd0de2))) (q (q (w 0x6962fc85ef0b16 0x6a609181130e5d 0x30941fb800b17f1 0x36aa0e0c5570266) (w 0xf1c61241c78d9a 0xb24399880e8393 0x25445b422190ae 0xce416b8d8c84eb)) (q (w 0x1de436e88790f3e 0x2c3445782918c16 0x203c21988d70632 0xccc40b827a8537) (w 0xb8c333897d138a 0x17f457d42d3890a 0x137c4e743018a92 0x31ac1808829101e)))) (q (q (q (w 0x20fc00388c5031e 0x357218bcb0d115e 0x235c58688af10ea 0x2143974317862e) (w 0xe4410f4333811e 0x2c8a10fc557132e 0x1cba087c10f0cca 0x1bd21b7c15b02b2)) (q (w 0x2cf458183cd0bfa 0xe9414888d6874b 0xa6c58688af101e 0x235a148c36f1176) (w 0x22bc148831d0e9e 0xdbc45d8b0d0536 0xc744dd88d68523 0xe9618c88570592))) (q (q (w 0xf2e24184f71245 0x26fc45d83190e9d 0xf3600388d70a06 0xe641e6829b18d9) (w 0x1edc4df84ab1176 0xe660938503166a 0x2314003874711ad 0xdbc18b88ba879b)) (q (w 0x49c0c4818f0602 0x1c43c88d68603 0x147413b8ca30672 0xf3414d88bb163e) (w 0xf2c1cc8d8f074a 0x26fa14dc127118a 0x25146ce88bb1686 0x235c14d860f0eee)))))))) (q (q (q (q (q (q (q (w 0x203c1808317863a 0x339c41282748603 0x22ea1ccc1270316 0xc7446b8d9d177e) (w 0xc5c40743998732 0x1bc4199835a862f 0x184419c877912fa 0xcca1adc85710f2)) (q (w 0xd7c3d7833912fa 0x70c16943a597c6 0xd9a169c71712fa 0x26fc4c284810386) (w 0xccc0f283fd1176 0x235c1d286e705a6 0xa6c293883f06b6 0x215c40783990602))) (q (q (w 0xb4e09383170316 0xc6443884c90315 0x203c1cc82d3024e 0xa2c5288b5285a7) (w 0x6741ac80bd099a 0xb840f288170a32 0xec65183070386 0xdbc1c984190082)) (q (w 0x26fc58f848102b6 0x5ec14d8527024e 0x10618082d302f2 0xb4c0208af70521) (w 0x23741b786b68083 0x22bc58688bb023e 0x2b6c3f840bd8082 0x21e419c80bd02f3)))) (q (q (q (w 0x22bc3068777128a 0x6763a388a10082 0xcac64f814f0459 0x1abc371834704ca) (w 0x2d6462084e915be 0x223c46988cd166e 0x1dbc3bc86dd05d2 0x22bc3068777128a)) (q (w 0xce41e482390082 0x2eec08f817884cb 0xd7c13f833904ca 0x25143bc86f11376) (w 0x104457860d0eee 0x5e60ce8747101e 0xd7c195827f04cd 0x2d2c3bc86f10dba))) (q (q (w 0x234c0d5860d1376 0x1caa0cec13705d2 0x1b7418a831105be 0x21e43bc82bf067a) (w 0x234c42b860b1372 0x5e44624265911e 0x1fc4132831902ea 0xdbc00f8095033a)) (q (w 0x22bc58688bb026e 0x4d446240958082 0xc644f98c65026b 0x22bc58688bb06de) (w 0x2f43f881230082 0x8541b740bd8632 0x22ec05e86b70616 0xc6402088af161a))))) (q (q (q (q (w 0x22ec40c88d710ea 0x2f602088af161a 0x2ba0bac31902f1 0xc640ba88c504b2) (w 0x1c32981ee815f 0x2c3445d80af11ae 0x2a92057c041115e 0x23142cc84e9166e)) (q (w 0x2c3445d80070d3e 0x2f44508041115e 0x2bc08f87f101d2 0x2f40ba88d6817b) (w 0x63405e88d7026a 0x132418c812306de 0x2c3445d80af0226 0x1ef2057c041115e))) (q (q (w 0x52453840bd82b6 0x23845d58499056e 0x3a408f87f1101e 0x11444788d3030e) (w 0x24dc3bc86f102b6 0x182c3b689150ede 0x215c66c87af0666 0x22bc58688bb015e)) (q (w 0x4d645080130082 0x170c4a9860513e1 0xeec4fc864d044e 0x182c3b68915026a) (w 0x22bc58688bb02b6 0xee44f841358082 0x89c2e189530c0a 0x1db448a89f90c9a)))) (q (q (q (w 0x182c58688bb012a 0x1eba04ac041115e 0xda4068833308ba 0x1a41ea83d30856) (w 0x17e4261417591a6 0x61c0ba83a90b12 0x14411385c30c0a 0x2eac4fc864d0c46)) (q (w 0x6a458688bb0c96 0x1c1c3b68915026a 0x104457860b0eee 0x1db415080951142) (w 0x2c0c59b40958c16 0x1fc453784e90a56 0x47c0d4808504ea 0x23140c4818d01d2))) (q (q (w 0x235c18e8cd5000e 0x22bc58688bb012a 0xb1c4a441358082 0x1ebc5378b110672) (w 0x6a40598c5f031e 0x231409a815b06de 0x25446b8007063a 0x1044578b0d1176)) (q (w 0x23da04ac0af10ae 0x1bac5048b03166e 0x23143d782c706c6 0x4d645088d7000e) (w 0x13a40bac2c90879 0x228409a81db0fe2 0xc7404a80af10ae 0x22bc46b8007118a)))))) (q (q (q (q (q (w 0x235c18e8b3d0082 0x10405787468083 0x27045318ad6812b 0x1ddc3788915128a) (w 0x2be30887790eda 0x4d600187250f01 0x1f8a057c003015d 0x192a0bcc7e1177e)) (q (w 0x24540cec267065e 0x50c09a827f0eda 0xd8c49080030b4a 0x1a4436e8b8d0de2) (w 0x2bc43c86110ef2 0xd5420882c0815f 0xb0209ac37f0936 0x178c0cd8429040a))) (q (q (w 0x1c141aa8b69151a 0x1a34276893711c6 0xdfc0b98b510d12 0x2e9c40141a980fa) (w 0x9961d78c3e84b3 0x10d213ac3bd1839 0x2574389428b8b22 0x361c11381f915c6)) (q (w 0x1f45048a23048e 0x281a14dca2f0523 0xade2fc80bb0066 0x1d6a072c0e50705) (w 0x31ec2e1879d0522 0x2bfa148c2c908b2 0x16d41b285db0506 0x178c14242bf858a)))) (q (q (q (w 0x5cc1aa80730092 0xc0608e875685a7 0x21aa10fc58d043d 0x218c22c8027189a) (w 0x20ca18bc4d510ba 0x124106432f844e 0x4dc21f84be8667 0x24543bc86f1062e)) (q (w 0xbac5b9860f0eda 0xd1e013886b10da 0x170c18a82271401 0x1bc418b8c93087e) (w 0x1db448a87790dba 0x21ac1758b730c1e 0xd1e1a3886d004e 0x1fe41acc13f0b39))) (q (q (w 0x21ac30787790de2 0xd6e4338859004e 0x112c22e8cbd0a95 0x10fc1a383bf1b96) (w 0x1de4378835b0f76 0x2174307876d122a 0x9c4358b7305d6 0x1eea1b2c31710da)) (q (w 0x9c435835b1b62 0x163c2b6435b862e 0x11c416584171082 0x1dd43ae86bb0f36) (w 0xf3c547855706f2 0x1ddc38383a906ca 0x1bc421f835b0a96 0x183c3b689150ef2))))) (q (q (q (q (w 0xbac42e80df10be 0x21ac5b983bf1b96 0xc5c4368347004e 0x312c3b384ee8597) (w 0xd6c2a582cb0fae 0xd941e78a8f0aae 0x1bc448a8707087e 0x183c3bc876d0eee)) (q (w 0x18141df885f1b96 0xbac5b9885d01be 0x9c435831710da 0x9e2013c3470752) (w 0x2d1c696853104fe 0xd7c32682a31382 0x1ddc3788915128a 0x37e4dd87790eda))) (q (q (w 0x55a032c06507d1 0x288c188893501a6 0x1ba437588ef1156 0x55e16c82c90dce) (w 0xb64254887706c6 0x123213cc8b50592 0x1b9c2e289151382 0xcec13c83630e4e)) (q (w 0x21dc16c86cd0952 0x2d1c24642798592 0x2704477830f0452 0x1b9c48a8a6310ee) (w 0x1512151c2c906c6 0x1b7c15185e105ba 0x21dc45a89c114c6 0x1b9c48a85b50b66)))) (q (q (q (w 0x5a151c2c906c6 0x8ea0fbc1fb03ee 0xb7419841fb9506 0x26419142cb8c4a) (w 0x206a175c1870312 0x6045124317830a 0x10e45ea41818da2 0x35dc08a801c8663)) (q (w 0x133a1a3c4810e46 0xb7c031435b82b6 0x5860b088ba80c7 0xb7e09581190039) (w 0xd9658985df1479 0x79c1dc84230039 0x335405e801c8707 0xe1c3e240b38166))) (q (q (w 0xe1c3f143998f86 0x2543e843a58fca 0xf2e18b88b2875f 0xf362e6826917b1) (w 0x22821edc48b0f69 0x372209c8570522 0xe6c00840dd8c9e 0x39c32788b08737)) (q (w 0x108e00388c48833 0x72212c0051161 0x552215ccc90a4a 0x238c37389150006) (w 0x11ac2a844338dd2 0x23dc2058708886b 0x5f4615440b80f6 0xee42fc84bd0986))))))) (q (q (q (q (q (q (w 0x15da21ec6011282 0x147434284bf0bf2 0x143f2443f877e 0x144c4c544658fc6) (w 0x16441dc82d488ef 0x96e03e825a895f 0x196c37b8a630761 0x24545048b951566)) (q (w 0x1cf4039806d0d22 0x14c450587450e72 0x9a25bc37f08b2 0x120414a44c195e2) (w 0x67c2f18078852b 0x67e1fc894e80f3 0x1e2264c5f912a5 0x327203cc37f0406))) (q (q (w 0x1458644d58c66 0xac402d8cb089ef 0x13ee2ab8ae303e2 0x190a021c13f0085) (w 0x140e26f844b1656 0x142e171811b0611 0x3554255812f0641 0x9c16c83d88a6b)) (q (w 0x14f633180aa8a6f 0x15060a383391215 0x14c417a84290811 0x251440789cf0c3e) (w 0xc1f886db148a 0xeb407c88d30202 0xbd652e816705d2 0x148c1f8c72d07d5)))) (q (q (q (w 0xef4046823307d2 0x4ac00e44098856 0x220a095c47712de 0x4dc29183110b86) (w 0x4ac267867b078a 0x120442983410f62 0x1f0c30080e70f8a 0x164c34b802705b2)) (q (w 0x39e18f831b0472 0x1f1c30b864f0845 0x164c300831f01ce 0x14400440e79592) (w 0x1b444878a3705e6 0x200a004c2d90dba 0xcfc3af431f800a 0x123c33987d08853))) (q (q (w 0x243a2a1c0cd01ce 0x130c09b864d141e 0x9c300857b0a8b 0x2fb438445478bf2) (w 0x148c2a4c3a9079e 0x151e11885930a8e 0x189424880c10dd1 0x17444ba820106ba)) (q (w 0x28e414e85470b8a 0xc2f986430672 0x138427384df004e 0x1612060c5b108b2) (w 0xce451c82310a92 0x190c3108a3e8923 0xdfc26f80290922 0x154c060449188b2))))) (q (q (q (q (w 0x18042d885b50922 0x1ec41bf87cb0b26 0x169c07387d109d2 0x2722060c5430052) (w 0x12465ee85d50bba 0xec436e8053121d 0x1bdc2ae8ac10ea2 0x171436c86bd0aa6)) (q (w 0x116400184910b86 0x12b42c9837f0182 0x139c3e585a7004e 0x14e2a180e709c2) (w 0x17e4060c5c30a89 0xd4c11881b91a9a 0x6e61dc8a39069a 0x105c0e784d71885))) (q (q (w 0x2cac66d803f0872 0x17e43218953097a 0xee40dc84af0be6 0x164c30080530f82) (w 0x1ec42d38027091e 0x137c07387d109d2 0xfe2ac85430052 0x170c20180e10f81)) (q (w 0x23bc37380aa80a7 0x1b7c5718227146e 0x31ec0298427077e 0x139c270803f0f92) (w 0x9c2a180e70006 0x108a01fc7cb0b4e 0xfc3e38593149a 0x18a417287b4807f)))) (q (q (q (w 0xbcc0a7872880a7 0x1b44004890f05de 0x2616c80030dba 0x2ae3c689550929) (w 0xa742e180090e42 0x14c11e827b0b02 0xde45e980d10912 0x16ec5188c7703f2)) (q (w 0x9c25685930c02 0xfc3e580e70b4e 0x1a4c2a1845b0aae 0x302a0dcc0290fa2) (w 0x160414e85c30012 0x1224029823d04f6 0x7e410c873701a2 0x12b407385930c02))) (q (q (w 0x116c2ab87cb004e 0x2601486930a86 0xe84029823d1065 0x866349800d0912) (w 0x8f413d87cd0b01 0x170c63d87c6847b 0x177c51c86491022 0xae43c684950f62)) (q (w 0x28dc36a86dd126e 0x9cc3148dd5044e 0x86439b8035047a 0x6e4004871306f2) (w 0x18042ab845b0d26 0xa42a1848f0b26 0xfc2d3802701ce 0x24dc05540098fa2)))))) (q (q (q (q (q (w 0x2ae51b86d50dba 0x18041dc80c10a45 0x14ac1768a608183 0x67e1bf819f0a52) (w 0x28dc09b822706d9 0x11640cf41b9921e 0x130c0068a32833f 0x12bc04e85f9183e)) (q (w 0x1e3c0cf87c10772 0x180400487c905f6 0x169c01380e7091e 0x1f4452687c7007e) (w 0x2606685930a86 0x229201fc15b0039 0xbf419040cd884a 0x141459684d91a0e))) (q (q (w 0x1f44073c64f0c32 0x2bcc27d419f8012 0x162c2ab86010cb2 0xae61648a7e847b) (w 0xc18880630629 0x171c2e2868280c7 0x19345a385dd0c46 0x1b9c48a80030c96)) (q (w 0xd8c172c6e911c6 0x243dc82c905e7 0x193c68387c906fe 0x67c3e186190f82) (w 0x19620cfc7c70fa2 0x2292134c2690b9a 0x9a17ec245000a 0xd3630089d311a2)))) (q (q (q (w 0xd4e4268b650f19 0xdb62c8858b0489 0x22941b689710699 0x12346cb434d800a) (w 0x171c2e28d7912ea 0x192c32685dd0c46 0x21321b6c003168e 0x8ac6e6442594f2)) (q (w 0xcfc52786cd1a96 0xb2400182d90676 0x12466bc8c38884f 0x12342488b650ea1) (w 0x177431185c70b8a 0x22f45a3864b0c9a 0xc2c8858b112e 0x267453f4491917e))) (q (q (w 0x9c16c82c91a96 0x160226bc60113a6 0x22f42ab8529981a 0x32fc452867509ae) (w 0x1f9c55382270456 0xcec19f8a371ad2 0x12444e980270682 0xd4c1a688b1084a)) (q (w 0xb2445f80030c02 0x89c294434d909a 0x18044e9816a86a7 0xd4c51b44258b16) (w 0x1094458869f004e 0x23bc30085570b16 0xb241ae86e7122a 0xd9a1a9c84d069a))))) (q (q (q (q (w 0x26fc24081270c72 0xb920f7c1ef063a 0x22c40f788a506fe 0x19a444b89d305fa) (w 0xd4c45e81cb004e 0xd341ae86e9133a 0x108c42682c90c02 0x1f8a0e5c19f0012)) (q (w 0xb642548341084e 0x229c0dd87e883df 0x21240dd87d8869b 0x1d745bd834d03de) (w 0x1bac376899d1446 0x16dc59683630dd2 0xb640f081dd02fe 0x6ee16c878a82ff))) (q (q (w 0x29ac2a841ef8682 0x16dc1ae434d8a0a 0x7a423582e50672 0x143446f86c91b4e) (w 0xdfc0f780dd12c6 0x211c42788490ed2 0x24e206ec64f0c0e 0x1b440c08339084e)) (q (w 0x168c325878d0d76 0x1b2c56c86210c4e 0xb2436485510896 0x1fa407982888303) (w 0x2f8c2d8815681e7 0x23f42fa87910c7e 0x1fac6df84650d0a 0x3cc25483390682)))) (q (q (q (w 0x60427c85090a1a 0x3ce16482d90006 0x11fc0f489e5127d 0x229c25483390682) (w 0xd3406e82c901e6 0x3164372861902fe 0x193c41b82d91a0e 0xfc5bf40dd8c02)) (q (w 0x2406e842281e7 0xdc206ec19f0396 0x31f464e811506b6 0x33b20abc4811316) (w 0x164459e843d0136 0x5fe06e85270012 0x3ce079815916fd 0x32a42fc817d0985))) (q (q (w 0x60630089410772 0x1c4a0cfc4830e29 0x26b43b941cb933e 0x7be22c885a83d3) (w 0x47c62f8c6b0031 0x9ba00cc31d19aa 0x9be2618523026e 0x1ee2144c4c91281)) (q (w 0x31ec2e180090cc2 0x19821a6c7c901ba 0x38442343538b86 0x170c06e800906a6) (w 0x213c60a8898884b 0x374004842518f6 0x18044e983cc884b 0x26a21e6c58b0aae))))))))) (q (q (q (q (q (q (q (q (w 0x194a213cd8f128e 0x13ec2208427071e 0x155c63d88851a0e 0x37429380090c02) (w 0x35b440344278b22 0x109c42782c908d7 0xd34300859113a6 0x12f223fc009084a)) (q (w 0x10f42fc8d7f0662 0x22cc4a083b90302 0x274c2138b3d08fe 0x2430084250b22) (w 0xcc61a680dd0a4e 0x4dc1448a5f1131 0x1b9c3778bab128a 0x213c16480dd06c6))) (q (q (w 0x11ac45944258012 0x2442782c9084a 0xe444a38a18884b 0x147c4e1442787f6) (w 0x18d431380e50a4e 0x58468a8401079a 0x155c2c589d3084e 0x241a686010662)) (q (w 0x11ae06e842518f6 0xe40e7825308c9 0xdd4417803d03f2 0x39431a846b0916) (w 0x58431383cd1682 0xef401382d9084e 0x180468a84fb13a6 0x10041a680090052)))) (q (q (q (w 0x31ec2c585570662 0x1ed201cc0dd084a 0x1734241827305ce 0xfec20086271542) (w 0x22ea01ec58b0aae 0xd344e9803d0532 0x2c00980dd18f6 0x155c2c580390392)) (q (w 0x241988401084a 0x2a2c17340398c02 0x173431a827302ae 0xa430083cd09de) (w 0x155c19883fb0802 0x2444280dd18f6 0xe4683858b0d3e 0x341c3298425069a))) (q (q (w 0xe606e8527084a 0x3a40908079115d 0x7bc407403d9142 0x39606e88a11176) (w 0xb24542837905e5 0xb641ec87f1007a 0x215c3038041004e 0x39607280090072)) (q (w 0x12a44fa82291b55 0x1ebc0ed8187026e 0x102c034806f0cc6 0x1e403b80f50212) (w 0xf407288af06fe 0x80c16483d90fe2 0x234c450802705b2 0xc30388570082))))) (q (q (q (q (w 0xf601c800901ba 0xe2037c2e50071 0x145447f407785e6 0x137c0268a9681cb) (w 0x1c4400f814b00fe 0x1a40c3815b02b2 0x36ac33b8a0b03b6 0x1fe22c88510672)) (q (w 0x9c03f806f06bd 0x76c42388490032 0x16dc15e82cd0592 0xe400480dd00ee) (w 0x211c1bf884880df 0x9c1158a4e80ef 0x76c33c80190102 0x14c44cc8a4b16d6))) (q (q (w 0x25143758a230006 0x1fe16483630dde 0x80c0ed8019004d 0x1fc29882491496) (w 0x224c1c4852d09c2 0x1d744a28b7b14be 0x1bac37686ef1446 0x1dc16480dd06c6)) (q (w 0x6603780090072 0x130a037cc1501b9 0x11d41d487450f7e 0x160c54b85330bce) (w 0x1bc42487d909d2 0xe4004860108b2 0x292a03fc0dd0032 0x133c0fa852f011e)))) (q (q (q (w 0x62c3c185fd05c6 0x23bc4a28311026e 0xc741b186e70dde 0xe42ac8983004e) (w 0x13a400488470592 0x224c06e80190fc2 0x4dc5fa401980fe 0x1e0c19c818b13da)) (q (w 0xb64013831d1a12 0x1fc423801905ae 0x6601c85590012 0xd8c15a80c90b6d) (w 0x10e42238bab0dce 0xefc4e581bd026e 0xec27e8c07006a 0x2a140ab8d1117fe))) (q (q (w 0xa430080190902 0xf401c85590012 0x157c22b87aa8033 0x2d1c24685dd0bb6) (w 0x238c3ae89c10c96 0x168c2e385c5122a 0x1c9c37386e90dda 0x1fe164800306c6)) (q (w 0x1d4a040c03901ba 0x1d7439d8a3719fa 0x1c7449b86dd122a 0x11d424c87210e32) (w 0x1c44561815b099e 0x47c088811d004e 0x1dc22c8abd0fb2 0x20442888471092)))))) (q (q (q (q (q (w 0x3a401c80090006 0x720abc0dd0032 0x49408ac11506b6 0x6600c81570902) (w 0x49c42585370fc9 0x4962ac82450242 0x640abc07f0ed1 0x37401e80390012)) (q (w 0x2400c81250393 0x3632092c03d0072 0x274c18e83670bfa 0xa8c33880270672) (w 0x225422c82c904f2 0x4940e482451096 0x374300803d0032 0x6601c85590012))) (q (q (w 0x243dc806f0f81 0x5744e540198032 0x1be03f87b8807b 0x49601c800901ba) (w 0x1b620e4c2791095 0xe3459880170876 0x4840cf842b0bf2 0x3742898c95178e)) (q (w 0x67e09280190b22 0x24543318b4704d5 0x81c07886e700a2 0xd7c4ea81bf0416) (w 0x1f641a0825313ba 0xc0408851033e 0x274c01382d90012 0x180400c8591024a)))) (q (q (q (w 0x149c68a86530072 0x3832040c01901ba 0xec6c7894b099a 0x30b43098ced0872) (w 0x5dc0be8181097a 0x80c2fc836f02f6 0xee41448b3d05b2 0x58401389411a2a)) (q (w 0x181c3e888570082 0x164401c80090c02 0x243a020c0810032 0xce409b82ef1266) (w 0x76c04d8daf030e 0x3c6280862705b2 0x374293843d02ad 0x187419080810072))) (q (q (w 0x164417480090c02 0x1d7a092c0410032 0x1432684071152 0x270400181c91352) (w 0x6040088c1e82af 0x289419d81570772 0x1b744ce878d1b86 0x61c09b890f0daa)) (q (w 0xb64040855901e2 0x76c04d82a50072 0x10430e8321024a 0x2400c85910c02) (w 0xef46b840f185d2 0x55e04d8177102a 0xec25e850102c5 0x5fc2fc8c1f1b4e))))) (q (q (q (q (w 0x1da44a083b90302 0x76c0ab80f10406 0x20401c85590052 0xc84092809b054a) (w 0x2430080410c3a 0xa600c859105d2 0x2406e83f30fb1 0x10cc1b140298052)) (q (w 0xe401482030592 0x9c334806e8053 0x37401c80190052 0x30c414440098012) (w 0x140c29840198b4e 0x644268bad0a5a 0x164468a864f06a2 0xa2409b85f3110a))) (q (q (w 0x661dc85a71282 0x21344248b990fb1 0xa2409b8019182e 0x345432785a70012) (w 0xa65d689e28033 0xe60a38d8b1ade 0xb8c1ed40418012 0x172c4d4801d0c4e)) (q (w 0x353c11e838f11da 0x16442d3855718f6 0x34543278019019a 0x1bc0208af080df) (w 0x193c00c8769019a 0x6668a85a70012 0x1062c884fb1569 0x30ba037c4b31859)))) (q (q (q (w 0x582040c5910082 0x27d204dc0270032 0x215a06ec2c9044e 0xacc06540f195e2) (w 0x32a092cb9f0b9a 0x148c6b5865d055e 0x107402c80a1024a 0x1bc14583eb0102)) (q (w 0x2b9c21f853b0a7e 0xa242fc84bd0ca6 0x6404d89410772 0x34542d3800902ce) (w 0x9c30085910c3a 0x20630c80068033 0xfb40348a1f1175 0xed4008850f082a))) (q (q (w 0x241ba81f10752 0x120c2fc85910b4e 0x3c24e84850902 0xef44d683e88137) (w 0x55e0088ad08143 0x17e424e80a10135 0x2db204dc6010b22 0xdca050c4a7001e)) (q (w 0x59c0af4163801e 0x6c2688c450012 0xef4050838d02c6 0x26c48e83b50772) (w 0x57e27e84228143 0x7e41b18cf70dd1 0x146431c850b0592 0x7c42a983791a2a))))))) (q (q (q (q (q (q (w 0x57c00d80a10026 0x169c4268391117a 0x108a0bbc6d7071a 0x22c20bbc1770a26) (w 0x5ee09b81470512 0x1e342978cf113e9 0x148c36e8bad044e 0x133400d844504de)) (q (w 0x212c1448bbd026e 0x16442d3800915e2 0xe441c684df0c02 0x290c524417d8dae) (w 0x240bb817d02ff 0x28404d84df0b22 0x137c0bf800882ef 0xfc4676417d8b22))) (q (q (w 0x19ec02c84cd0a46 0x212c3888289177a 0x169c004804115e2 0x5f42c88601123a) (w 0x2040bb80a10136 0x27d2020c0270032 0x148c4588227028e 0x10e421d8bbd0592)) (q (w 0x16440048415002e 0x534291417d909a 0xfac3d3805b058e 0x21342c8817d04ea) (w 0x5dc020874302be 0x169c04d891d0142 0x1060408019004e 0x148a04dc17b0011)))) (q (q (q (w 0x16442d3884d06a6 0x169c04d884d01ba 0x2861c985348137 0x1c5c3a183bd0135) (w 0x18042c8861d0142 0x3a453d409b8b4e 0x15fa06ec009028e 0x12ac2fc84830e5a)) (q (w 0x374578415f894a 0x29dc47d40dd8012 0x1a740d741778012 0x1934297835f0f1a) (w 0x2eac2e18bad0dce 0x19ec09b87f70a46 0x5dc42584810512 0x4b44cb80dd0fb2))) (q (q (w 0x112c0af80e905fe 0x1644300861d0b4e 0x57e0bb884a81bb 0x240af8d8b15e1) (w 0xa2429185c30b4e 0x2cc402c805b01d2 0x169c06e81a707d6 0x7c202dc09b0b22)) (q (w 0x28438b805b06ee 0x169c30085910c3a 0x16c1de816280b7 0x20402087170142) (w 0x18042c8861d0032 0x22c200cc0270b4e 0x106426889719ea 0xe7402084b5142d))))) (q (q (q (q (w 0x11d424084ab06f2 0xea400e8b8f025e 0x16e38b85a70012 0x211c42581ef0fed) (w 0x2bc40a389188103 0x18541f384230102 0x12040d28ce3184a 0x4bc23984750bf2)) (q (w 0x169c0048601171e 0x16e38b801d00b6 0x20645882fd0845 0x26e450845909e9) (w 0x2284346807d0ab5 0x2bc40a3816d119a 0x12ac1bc809a8143 0x2bc4050814701d2))) (q (q (w 0x91450b409b90ae 0xcb463e409b8136 0x37600580a1837a 0x26e2d3809b0011) (w 0x169c2c580810b16 0x57e2c5805b01ba 0x3c625680f10845 0x2020b1c7df1009)) (q (w 0x2c050809b0b4e 0x18bc329408180b6 0xbe417f87b50ade 0x180430e8a5b094a) (w 0x127c2b540a18aae 0xbfc38941778bfa 0x5dc321417b8956 0x86c13d86530696)))) (q (q (q (w 0x17d42fe817b093e 0x155c57182350142 0x57c30e8a5b0102 0x5602d80150c02) (w 0x2065818ab102f5 0x2041bc809b0081 0x16c1e283c30906 0x169c23a80150752)) (q (w 0x31fc34a40418012 0x26c42688971162 0x20402084ab01d2 0x169c00484750906) (w 0x541e283c30752 0x302434a404180b6 0x26c42688971162 0xf141d485a70012))) (q (q (w 0x128c1bc805b002a 0x5602084a501d2 0x10400a858b0141 0x59c0738422802b) (w 0x5429385a70012 0x5a200ac0270032 0x141421140419846 0x5c19b405b8a4e)) (q (w 0x26e50b88b08103 0x78c01b8ac70081 0x7421c844700b2 0x3a40978335026e) (w 0x26c04083671396 0x91427e850f0c72 0x2402d81670ca6 0x186c58185870b4e)))))) (q (q (q (q (q (w 0x106300861d001e 0x28657881470ec5 0x10412284810135 0x16c2d380090ca6) (w 0x186c5818019002a 0x2282020c601004e 0x225c4238af1048a 0x169c0048b030082)) (q (w 0x9c00c801500b6 0x228405084228083 0x1afa050c8570012 0x2ffc01b80e90b6e) (w 0x78c0ae800b00b2 0x6f409b8439088e 0x20424083bf1396 0x91427e850f0136))) (q (q (w 0x59c30085870142 0x169c004805b09be 0x12e42be8652806f 0x7e440540a18902) (w 0x22c40a384210846 0x225c03e82c90142 0x162c2ab800900b6 0x325a050c0371a0e)) (q (w 0x31dc2b7849d05ee 0x155c30086310c6a 0x104c00440e78b16 0x341c2d380a101ce) (w 0x341c0738857006e 0x5402085a7006e 0x341a01bc0270032 0x51c1b240418ca6)))) (q (q (q (w 0x286004809b0846 0x12044e58a3317fd 0x1042c380810142 0x144c09684ff0a22) (w 0x5426f805b006e 0x169c00481670c02 0x27b200ac019004e 0x24543b0803786da)) (q (w 0x1c2437f87070de2 0x1794508405b8592 0x9942ae86230456 0x2da454685cf0e16) (w 0xdfc00180fb00b6 0x16e2e282b911c6 0x6a423c8ccf0d81 0xc2e2805b0932))) (q (q (w 0xae4471893706fe 0x225c45e82c90e4e 0x16e45288bf109a 0x212442784b70fed) (w 0xc02d8af1108e 0x12b42c585a70012 0x1d7415f83328143 0x1bc449b88e307f2)) (q (w 0x1cec39f8025153e 0x1dc53484590e8a 0x9642688471092 0xda073c70316d1) (w 0x1bc448a874d0eba 0xb2439087190e3a 0x2a040cd847a806f 0x39c22a844f006e))))) (q (q (q (q (w 0x22fc44b837f0592 0xc0128af1114a 0x213a012c4ad004e 0x9201bc8bd15e2) (w 0xdc00a80190142 0x9c2d3858b095a 0x1da411040a18012 0x8820aec84901cf)) (q (w 0x95c453415f800a 0x5de0a3807d02be 0x5dc0afc15f1125 0x5dc27b88a482ef) (w 0x24050809b02ba 0x5400c80270b4e 0x1a2c40040a18b16 0x13dc164800900fa))) (q (q (w 0x5400c815f002a 0x2eaa0aec0270b4e 0xd8c3ff86e7027e 0x2e9c3ff415f8012) (w 0xb240af417b93ee 0x1e74217826482bf 0x197c3ae83d502e6 0x1bac376822b1412)) (q (w 0x1f400183630cda 0x6c040417d8592 0xb241bf82f28037 0x5fe0ef84348103) (w 0x5fc57e88fd0035 0x9940b9417f83be 0x8ac504865f07a6 0xd8c336844f0dd6)))) (q (q (q (w 0xb2403e800302fa 0xca431185e88303 0x5c44138369061a 0x23bc32f82c1171a) (w 0x1bac378822b153a 0x60422a844f0dce 0xb240be83630cda 0x1f40018081118e)) (q (w 0x172040c00902be 0x1bac4778a2312fe 0xc1b1866d0dce 0x229c454800900fa) (w 0x162c0af80810592 0x17600a801902ba 0x1bbc2d88bd10c89 0x178c347864f0aba))) (q (q (w 0x1264169842309be 0xc49b88e30936 0x2442380a10a4e 0x162c427801900ee) (w 0x9c2d3805d1092 0x4fc3fb4081802a 0x2424040868902da 0x174424816702bb)) (q (w 0x9c2d380150012 0x1e6402187f682fb 0x211c050817d03be 0x6400a80770012) (w 0x169c2c5805d109e 0x3a40404043804e 0x2c6421187010ace 0x2442380a10a4e)))))))) (q (q (q (q (q (w 0x213c00c801500ee 0x9c2d3858b00ba 0x14340bf40438086 0x10c3cc84230c9e) (w 0x169c02e80a10a4e 0x21240b3815d004e 0x169c02e80150012 0x39c4254043804e)) (q (w 0x17442480430103 0x10e01385a7002a 0x58202ec0811091 0x32844494081802a) (w 0xa4404d40a1912a 0xa440bb409b8012 0x20406680a10136 0x6400a805d0012))) (q (q (w 0x582040c0270b4e 0x10c00a8081149a 0x169c0af88468103 0x8741cd87128137) (w 0x27ac3fa86588143 0x2dfc17184890f6a 0x3c38680a1003a 0x32bc30085a7087e)) (q (w 0x9cc32c40cd8aae 0xfec3da87f50c5a 0x155c00e8bf905c6 0x1702073c6010382) (w 0x2842b783fb04d2 0x33425d80e7043a 0x194c0e0843f195e 0x296c2d386010aae)))) (q (q (q (w 0x2400a801901e2 0x20401380430b4e 0x3362e286aa8143 0x60c50540e78e1e) (w 0x2e32078c0030276 0x2d5c0c180ef11e2 0x116407380f10006 0x212403b84e709c2)) (q (w 0x9402d8af110a2 0x9c25680370006 0x2400a80190136 0x296c32780810b4e) (w 0x5602180a1004e 0x225c164814d18f5 0xb2414d4025908e 0x193c00a80250012))) (q (q (w 0x9c2d3801914b6 0x1aaa01bc0430142 0x213422c8c7b0b86 0x193c00a8025006e) (w 0x640218a5b0142 0x72a00ac0270b4e 0x55a00cc58b0aae 0x21146434017802e)) (q (w 0xde1208172804b 0x20c404182bb154d 0xcec0b9813b0286 0x2e04141816d06c6) (w 0x1b9c47489d11a96 0x1b6c477899d0d1e 0x40416c80030daa 0x5417483ad1166))))) (q (q (w 0x1c9a021c00902ce 0x50c69b829f054e 0x2e04487830f171a 0x40416c80031a96) (w 0x5417483ad1166 0x366a02dc00902ce 0x5cc19f8bb9047e 0xc3c1af833b06c6)) (q (w 0xa9c69e408185b2 0x37ac494409b853e 0x11042e58ae30496 0x325a050c01505d2) (w 0x73c4830c4e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,16979255381),(3,16913473761),(4,2039832),(7,163),(8,119860593524869),(10,2039860),(11,981900731069595794),(12,136904567267492),(13,14631420108),(14,9798992004),(16,1042377552306031876766913732630),(18,3726679202636424093716),(19,1474612),(20,61029405302806),(22,126033025614159698469126149),(27,230498539427067040616547618400709363738265252748460038),(28,6510272537),(30,74356870952121120754647174),(31,968358042658816132),(32,138555177083104),(33,770075178181102643359811018824),(36,841887784256970507512711421961),(39,53330340913183),(41,9335174023512424145043),(45,93703115354030776348491861),(46,117661972627496),(48,12101424440460393521157),(49,11437458731452430729220),(50,8560194581489681236103),(51,74357276766957403360002183),(53,1261055727171215367),(55,8560302679977648242821),(59,7822320299544079278120),(60,3726625148993387438100),(63,6778789929),(64,7748672843922162419549523056689158),(65,178283314408939000453610389508),(74,16912916633),(77,53331213279271),(80,75264450846116025828999333),(81,1031448024424554697),(85,4058698074115627458598),(87,66527567814681),(88,881490688558545325553915420740),(89,7933005276387426435225),(91,5801031609881605718614593148952580),(92,1108016365384032295),(93,70126147096801536703266948),(94,7933005276386017091719),(95,1031434828875595912),(96,75264192528650249453223989),(98,7637744768020833730696),(102,6510215247),(106,1031441426146336915),(109,69219083815232833781391492),(110,5050884559675143503170916853530759),(111,1697923587086491714),(112,7382769737),(113,1013427028240867476),(114,626463553899457148871869874316),(115,9335160512714146226354),(117,17614157431096058850378155918396276740),(121,999917325649125508),(129,11363649242107862032389),(133,15717068780757343856017412),(134,76473819383094721889534152),(135,58488181990140042983612546060434587652),(138,7933059333874726903940),(139,99516339626118),(146,8818480529216095002764),(149,1139528917520195718),(153,1108013066850255046),(154,56494400865979539472231711412655800324),(160,224857241894961),(165,8117414155484079988869),(168,614066622311299973877240742008),(170,1720570777503809572),(176,16913187028),(177,15033172055),(178,53332488618006),(181,139100301295703),(183,1261055726097432584),(186,53332488560681),(188,7932802595705986809884),(189,1720545495380197401),(193,14647043593583743614985),(194,139102516093015),(204,9187491968584946090036),(206,115456326757688880268673052),(208,1153060608130384091),(209,8449622213886123122823),(214,123160269398222),(215,10551956478464394240022),(220,11438026282873692667957),(221,46733271146525),(223,4026941462),(226,9335178524913900683425),(227,14905446648647250255913),(233,1139528917520589001),(234,136347495620693),(235,74357203052068943492169878),(243,118210990121107),(244,9076843043637423579271),(245,1139534415213011092),(246,1013427027301343385),(249,1013428127954018461),(251,9076811512392852275335),(253,500913258204175573393513694477280084017156),(256,32988905996308),(258,13134536697925339521029),(260,13134568224772871004165),(262,10773132750418941878276),(263,10773348923201055662084),(268,5132066193082372964400054108758163),(271,76170776203884631818666152),(273,1026915284316102788),(274,1067478468093321348),(278,1324083581899038726),(283,136902553690209),(285,8032745358954830512807285652668457),(289,136347495620656),(290,9335079439123485098071),(300,1396233538000797721),(301,609131486839280785675740586009),(307,32038784983802034472189980),(309,1819664263292600364),(312,959382182840967301),(314,1044949476249313415),(315,999917328669024391),(317,102266259734690),(318,130857253396681),(320,7896021699202881994838),(322,881501563282706316697627066372),(323,175929175703597),(326,1139534415078654100),(330,74356870965571441194770457),(331,574473397570477072627467960454),(336,3383447),(338,1044948926493499528),(340,76473007604735746594119816),(341,62871743399174749788635270),(347,4706086068968265568331064403099785),(353,954829647295184921),(357,229252201406490),(361,3969995475882491981817564496120655240205901844),(362,75264192587205841440547014),(367,117108525670534),(371,102266662445202),(373,74960042364633607356711057),(378,53332152852505),(381,6510313489),(384,5903665252851260727429),(395,1139536058171293783),(399,139102582906910),(405,170428396429334),(407,125908511432743),(419,9335065929424986906758),(423,8120426521),(426,12544240880419607224340),(427,70125630542914432319684742),(428,11806461201007570575385),(429,118211594100871),(432,9334881263145278742681),(436,262470492295739760873408970758),(437,4095501482570561929220),(440,887298196832829572),(449,7933036810931673440388),(450,7785431311701242953865),(451,8120885333),(453,123709889429532),(455,9335097462319832735945),(460,963886878691368984),(463,1026937276964864197),(464,954875284611965060),(465,1026932878649892996),(466,963886878959804444),(467,1026937276964839556),(469,9335065910730336477337),(470,1139509671972495385),(471,16912916504),(472,1468220762757849094),(475,8560221605838170685575),(480,27489871282198),(483,963883583378350214),(485,1139536064412590180),(495,3791270979426341988727492238173705745409024028),(503,1567305453124878364),(506,15053020595190753755202),(508,15385039471619370197028),(510,27716673567),(511,932334193106534532),(513,1076486219453022409),(514,184667377609375752),(516,70125815086942754581061789),(519,7220787912409933663549492291813412),(524,77682819084255188548255840),(528,1771072098453726347272),(529,16913473632),(532,274854728576330451828112572469),(533,990909029500035206),(534,77380587539282836839481501),(536,15034212557),(545,99143944872889204607623236),(553,1585320400316342301),(557,125908511170695),(562,1139528367697264668),(571,1139528917520195732),(574,188022595969046),(579,1108003719121936531),(582,32946955232168386186657838),(585,1139511872942481555),(599,9187505493681641259209),(600,1603340297994674249),(604,1044959372794020047),(607,122060220711062),(608,8412152194057900466201),(610,1013428127551529110),(611,1139527816062607517),(612,124808999805078),(613,15385134047211947704346),(615,118211594076295),(617,9076807008792956420246),(618,959382183176544389),(620,1139547610023633080),(621,8120885315),(622,84632629693310391027965974),(625,193520556793885),(629,193520556679197),(631,9335160511064878801074),(633,262471399174598936929398964252),(635,712789),(645,959370086870974611),(656,21475827757),(657,130857454583974),(658,120960574529683),(661,3579082728199984545812),(668,12101519022649973981192),(670,96717976576180674074034180),(672,851228161550262280),(674,9076766473646993424437),(682,815235655193903188),(690,139102919499972),(692,131406069620886),(697,1261048030455603207),(700,8302025743298712567953),(720,11843170009681141792776),(724,1032498819066746063026261762121),(725,30528070408617471045214230),(726,2621457),(727,4706083583113257596556229586518148),(732,1153060607123431581),(735,9187478468785342161058),(736,138554371571884),(742,16040706222),(757,138003139313814),(758,611612505554079163135789801636),(767,1013422626637553797),(789,9076816018191838306482),(803,25636487259),(811,125908376952965),(815,3449113),(817,1823994134176776196),(818,1842008532686258180),(821,1008859098793811993),(823,30528070408622419048865812),(825,1139528367697231896),(829,1108003719927357575),(830,3481873),(831,13023761630398553096200),(832,9445872497405590012092),(834,123709488251087),(839,3514649),(840,3547417),(841,139103590260905),(845,3514655),(846,3547423),(848,3219749),(849,3252517),(850,959366236432547864),(851,3350821),(853,7382769744),(854,25636585519),(858,9187509983535359664265),(861,3547433),(862,14499618272979467206722),(863,26389956968468),(864,262472305979671133941301526556),(865,1819512527466643500),(866,1842030525603495980),(872,3547445),(873,66525352632327),(875,117111143178387),(878,3547447),(880,32988905996310),(888,3547457),(889,20737638510),(892,3318087),(893,3318109),(898,3481929),(899,3514697),(902,1108009218089869462),(903,14610298737421724516418),(904,756685010740740136),(905,136904567193764),(907,120960574726291),(909,1002816059322052934992117514246),(911,138554371571901),(913,1139534415078768788),(915,901168),(919,138548264091780),(920,382838957232504857),(922,963850593599782998),(928,2891897),(929,1008886589873487968),(933,26390359646216),(938,8043748802220925706402),(940,574473397349116151990498689177),(942,3481969),(946,9335174023513430990996),(947,12081062043),(949,20804984885),(952,454916893577650201),(957,71335183677961896652873934),(958,76472860084835697019748486),(964,1116958684795543581),(970,136351858229289),(971,1117012568181407864),(974,202317522141225),(975,170430141186079),(976,900766659550552089),(977,9334710100518767632471),(1005,1139547059529613432),(1006,222108462850101),(1007,712735),(1014,66522534060052),(1017,6789163017631221293095),(1021,64987400661665223802036359),(1028,8302030245798761267240),(1039,9076811512392852299977),(1040,9187523500931043066009),(1041,1139536064413335652),(1045,76472859940697968619978892),(1046,70126147164364328548991125),(1048,1787965337627713540),(1049,125908511432870),(1052,1031442526463664276),(1076,202317387923473),(1079,1139534415078768836),(1081,7859141737249454194841),(1082,1548409),(1084,991292),(1085,138544169787417),(1086,7859069664260307075112),(1087,9445746393866841956512),(1088,1026935627428962436),(1091,991249),(1094,1116972980930379896),(1102,262463237744553761984097738756),(1120,3129391),(1130,20804460563),(1132,626473226892776360600414953525),(1133,2892057),(1136,3129427),(1137,3416421),(1138,3023205),(1141,3383639),(1143,3383607),(1145,29138736037908),(1146,46732801155094),(1148,130857454428326),(1149,153937466564628),(1151,66498963579883003948712076),(1153,25638125590),(1156,6198808653876867432469),(1159,20804182038),(1161,122060220809366),(1162,3383679),(1163,1031445275377049801),(1168,170432422879279),(1169,990909030104211609),(1171,1139547611433074913),(1173,53331683090470),(1174,3137889),(1178,1333091880732368901),(1179,3416405),(1181,8707894651363880632489),(1186,3514721),(1189,32988906012708),(1190,9076843043637490737350),(1192,9150490359409638965264),(1193,118211594494102),(1196,1013427028241260745),(1200,3355836454),(1202,1112492474403037332),(1203,959379434061930644),(1207,139102516387987),(1216,7933005284632488460420),(1219,74960817064825511073480744),(1222,139102448705566),(1223,633901773896644841369205645522),(1224,9445872513898734067869),(1225,1139527817807241364),(1226,1261037034399662085),(1227,125908377215140),(1228,794641),(1229,1044947826982305928),(1230,3416373),(1233,25692699239112873404039188),(1234,9335169515514951745656),(1235,76473819473160116897390712),(1239,725163659088871452),(1242,3449209),(1243,1603389776487817314),(1245,991280),(1247,990910129817165977),(1248,3129435),(1251,1531270607113969684),(1253,1108003719927685270),(1256,11363577184513824161817),(1258,4026941478),(1259,46732801204249),(1261,32988906012692),(1262,4026966036),(1263,3557007380),(1264,3557007385),(1266,1139534415614607388),(1270,21475328041),(1271,66522131382292),(1274,3221536790),(1276,3088422),(1278,3383334),(1281,21475328017),(1284,3449161),(1290,96717976684280812919078941),(1292,9298203974172413624516),(1293,76171071437359852419358856),(1294,1139514621721690274),(1296,20892398829588),(1298,169328817643556),(1299,262463237855234218180017823750),(1300,8302025743298712887456),(1304,9335097462319832735908),(1307,20804182054),(1308,1139514621251829917),(1310,8188076124),(1311,8188076112),(1315,60479649685545),(1318,139104932921569),(1324,1531278304836354068),(1325,17181909224),(1329,3129423),(1330,3481897),(1332,193520556802121),(1334,2621481),(1338,2547834),(1342,32987026735124),(1344,12544240884268099321929),(1345,1787965337157812228),(1357,1387155418031357977),(1361,70126147164344535259332741),(1363,1783483730447679532),(1364,20804755494),(1368,1031444175731146949),(1373,7674750867053080682629),(1375,2531609),(1377,3557138452),(1378,9445872477612233072813),(1381,1121524412736503960),(1383,3394583752915957235732),(1386,391858252255797268),(1388,7382630448),(1389,193520556744733),(1391,123314344747336099095494722),(1393,136904567210150),(1395,123709756727497),(1396,626466576509383791248390987924),(1397,1819630178432040989),(1399,83571004596248),(1404,8449626716386238996644),(1406,9445746396066401747101),(1408,828750302635278469),(1409,16711983288),(1410,238071984275478),(1411,6896653167013176954001666823831620),(1412,7859249834636969386117),(1413,3129595),(1419,1022420481855627428),(1421,1022418282630906004),(1423,968391031027835033),(1424,8560226109437798195345),(1431,66497856797758229383905413),(1438,16711753912),(1439,170430141087775),(1442,71637267518359673010102420),(1443,3129403),(1445,8120557590),(1446,8302034753246343700625),(1448,3394583752915957219336),(1452,1032498819066746063026261762116),(1454,436893145997934600),(1455,77380587620352029118365877),(1456,92367097618472),(1457,968383331761192988),(1459,991273),(1464,1139540462862303411),(1466,1261030437598470149),(1467,210027524907033),(1470,13134536697925339783204),(1471,999917325649100932),(1472,11363649242107861958661),(1473,6510305365),(1476,900812292571799592),(1477,24696946735),(1478,20803952659),(1481,202317320953929),(1483,130307430523052),(1484,53332018438169),(1485,207263780880409),(1486,414377897042845716),(1487,16040706225),(1488,1603336997244870697),(1491,170427658002457),(1493,3383318),(1494,2891798),(1497,210014908588079),(1499,3129451),(1500,210027525054511),(1501,8449455562006065258644),(1503,118211795820694),(1505,1139542110049312935),(1506,170427591024662),(1509,77380587498732848476881044),(1510,9150490368207477612664),(1511,1153060607526084765),(1513,108312969494662),(1517,1387137825643929620),(1520,25636487227),(1521,21475172369),(1524,981902380337037398),(1525,999484),(1527,262463237855234218179547938820),(1528,1261030437329993745),(1529,3383406),(1530,2629654),(1533,9076870065235657613478),(1534,1044953325010231432),(1535,8412674679794329354372),(1536,1153060606586691772),(1543,1400633229484130312),(1545,792313664112040562865685569542),(1546,6510157865),(1548,968391031363379333),(1549,122060220735638),(1551,70126110207819738898301060),(1554,9076843043636752220294),(1555,6510215190),(1558,1044949476249747589),(1565,66498484090639526938181777),(1566,16040730798),(1571,1067478469435760772),(1572,157232243351566),(1573,1139534415481462938),(1580,1139547611433017528),(1581,1603411766250586180),(1583,6789217058628868120709),(1584,6789122481387425898629),(1586,66526963736605),(1587,9150598491985956544632),(1589,828750302635262087),(1596,1108003720128938134),(1597,136905171443809),(1598,120960709206212),(1602,9445872506202488479932),(1605,8449599694788474871961),(1608,75263971163212265605611654),(1614,120960574963845),(1617,7268863942938726662278),(1618,2793783),(1622,8302025743298712903840),(1631,1139528917520195737),(1634,47831977345055),(1635,16040730801),(1636,990909029500035205),(1637,1031441426146295955),(1640,1139547610023649464),(1642,7932928713543084351635),(1643,1071984269831364809),(1644,8120508433),(1645,15906668685),(1646,175928101806101),(1647,9335065929424987136153),(1649,950360688592978068),(1653,1031441426750709908),(1654,1044953324540428424),(1655,9335178530960543547549),(1656,25636249649),(1660,1044945627622998151),(1661,9335178530961348853917),(1663,138003609215111),(1664,53332488216601),(1669,122060220211335),(1673,170427859329049),(1674,17181909193),(1679,122608030015634),(1681,1022438075987951764),(1683,122060220809351),(1687,9150292209824074612856),(1688,1031438677367619720),(1691,19948973304261589440970756),(1701,11363649242107862130708),(1703,8560320698774204096645),(1707,8117526774614708363397),(1721,991270),(1722,1139534415213011140),(1723,1139534415213011077),(1725,1842030525804879918),(1728,21475328045),(1729,97318457409577),(1734,7859159753297432559769),(1738,5838807065),(1741,32038674249289998237229062),(1745,15385039471619370270793),(1747,981897982156013608),(1748,59243416400319521383055493),(1758,1603411766250340388),(1761,1387164214124494893),(1762,1013398437112283152),(1768,991339),(1770,1108013066849992870),(1771,9150287705672744869909),(1776,491558),(1777,1824030971037630470),(1780,9150598490336890331256),(1784,74961702832839809687953528),(1785,274854728576330451827911147564),(1786,1121531562514907305),(1787,1139540462795194525),(1788,193520556802065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692196 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c3bd85bb17d1 0x121402940e785ce 0x3be652849880a7 0x366a078c4591255) (w 0x15cc1af814d8676 0x267434786e71b86 0x55e36a86db11de 0x1cc4ca8abf1701)) (q (w 0x11342e486aa82bb 0x12c20afc70f154e 0x20c40af8b9311ca 0xc012815d09ce) (w 0xcfc19d8b8311ea 0x9616c810113b6 0xc0af818316b9 0x14aa0afc4590276))) (q (q (w 0x11640af84e706f6 0xcec19f8025118e 0xb644ed88f51706 0x50c69b41778202) (w 0x5720bec90f171a 0x55c0be415d81fa 0xc07881578136 0x5416c815d1152)) (q (w 0x8ac2d5417d8012 0x71c4a5417f8286 0x5fc33182031152 0x19bc076815d0006) (w 0x2400a82d902fa 0x4dc014896081db 0x3042a284c3044e 0x16441dc82d50bf2)))) (q (q (q (w 0xb6430080ed1126 0xba41d688a30ab2 0xa60048167002a 0x10c429185910745) (w 0x193433d83c50b86 0x16fc63e8c9d06e2 0x3b600786010902 0x8cc12e82251bed)) (q (w 0x3324215809d0812 0x3c444a417d8a26 0x212c3d2859302fa 0x1e3407682c9059a) (w 0x258419c86dd056a 0xeb416c89d5061e 0x240b3801505d2 0x144c4b785270ab2))) (q (q (w 0x296c565861a82fb 0xba400481670c02 0x26c0a6417f802a 0x2254561866f13b6) (w 0x31f4074809b916a 0xba41d682d90956 0x60600a800902ce 0x276a06ec3c501b9)) (q (w 0x37404d41838676 0x33bc2fa899301d2 0x740228181188e 0x59c17483ad05b2) (w 0x25bc29380150012 0x26e2ac817d0a26 0x324444a87711095 0x2c64e85f90902))))) (q (q (q (q (w 0x59c00a82e9075a 0x80c69b40dd8012 0x276c4a5813b01fa 0xa7416c8003037e) (w 0x26c02283391472 0x2400a80dd003a 0x89c289896f001e 0xab42d7409b82fa)) (q (w 0xef41f58523187a 0x3324190801d011a 0x89c04d8591167a 0xba4004816702fa) (w 0x1564289896f002a 0x143c00d40298052 0x4fc613409b89fa 0x3f64f087e481bb))) (q (q (w 0x574078825b02ad 0x3c616c800308b2 0xfa42a985d1136d 0x93c66b874912c2) (w 0xc842e18bab044e 0x2cf42a281370182 0x1f845b181790b22 0x18044f087eb01e2)) (q (w 0xa407e848105b2 0x540b382e9075a 0x27843f140c18012 0x5400480290182) (w 0x2294327817e8053 0x1b7468940c18052 0x144c07688050f1a 0x10644f087e712de)))) (q (q (q (w 0xa4060817f0c9e 0xba400481670ab2 0x36c5584029802a 0x195c63e87430183) (w 0x12e4190809b08b6 0x12042ab858b1606 0x5fc3278419117a 0x54174800902ce)) (q (w 0x278400a40db801e 0x4dc47940ed8012 0x11dc09580e9099e 0x22cc24080ed0fd2) (w 0x59c00a82e9075a 0x33b45f440f18012 0xe3c35a80a10aca 0xba41d689970722))) (q (q (w 0x155c0048167002a 0x3f63498b030b16 0xf1c139801301cd 0x4e2ab81330b9a) (w 0x9ec11980530e69 0x180400985cb1baa 0x59c00a82e9075a 0x162c2ab800f0012)) (q (w 0x4e07e86570d26 0x26c00e80c118f9 0x4c24084b908b6 0x2c0c63d83210cae) (w 0x36c07885570b16 0x54174800902ce 0x3844494013801e 0xba41d688a30806)))))) (q (q (q (q (q (w 0x170c0048167002a 0x162c52688a518f6 0x14e0148013114e 0xfac34780c909b9) (w 0x93436d801d0076 0x122409b8713049e 0x11240508ae30372 0x12e42b484450876)) (q (w 0x1a4c22d8053077e 0x2934452832118f6 0x229c2ab858b1606 0xeb401480131146) (w 0x240b3801505d2 0xc4c1bc80ee8027 0x11d409b8713044e 0x12e42b480a115c6))) (q (q (w 0x4c08082d9077e 0xc84349858b0aae 0x59c581801505d2 0x177c37940298012) (w 0x640fc89a31536 0x123c16c83790432 0x2a8c00e85c30202 0xa40998237173e)) (q (w 0x162c300801318f6 0xba4190845b0aae 0x240b38b03002a 0x2a6c5f986c68033) (w 0x4c00c871303f2 0x2400a8c7b0b86 0x23bc6cd8a368033 0x2a6c2e686c7053a)))) (q (q (q (w 0x8e400981f90142 0x5417483210d26 0xa600481671606 0x89c6cd829d1ba9) (w 0x1a3c0af80368077 0x1b6c16684e7133a 0x28dc4b080ab0daa 0xa438983790076)) (q (w 0x23d419d813b0286 0x22d45618b830e62 0x170c19082390032 0x155c2c58b0318f6) (w 0xeb416c80030c02 0x54080816705d2 0x20200cc0090026 0x267448a868f0dd2))) (q (q (w 0x50c02d86c70d9e 0x40401288f50086 0x6445988b50026 0x59c00a82e9075a) (w 0x132425740258012 0x4dc0128019091e 0x4c00a800911ea 0x4c00a81770f42)) (q (w 0x19aa00cc0190012 0x4c004817f0c9e 0x194c009c019002a 0x229427b88b08033) (w 0x6600c8d14804b 0x5443d8013115d 0x62014c0130012 0x6a003c013000e))))) (q (q (q (q (w 0xf426a401988ce 0x59c300800d0016 0x344a006c4810012 0x5b4343803791de) (w 0x1cbc267880f026e 0x545ff80e90232 0x12040048013000e 0x149c0098041001a)) (q (w 0x3b400987f10052 0x2fc446d8df8800f 0x4c0038422801b 0x1c00988ba800f) (w 0x1c17a8014800f 0x1e00984230012 0x3322004c31b004d 0x13f40d040138a26))) (q (q (w 0xa65588c7c802b 0x1fea01dc4071b4d 0xe1c425403d8766 0xe443ac40419092) (w 0x1de4582876c8087 0x16e391885680a7 0xc4409b84cf10fa 0x9c3bc82d90dba)) (q (w 0x1a1440489230c16 0x120402d40818902 0x2860f9802680b7 0x9a055c12d004d) (w 0xb8c01340c1823e 0x234c0c288a881b7 0x3b60ad8bbe81cf 0x3be12e82ff04c1)))) (q (q (q (w 0x9a078c211004d 0xc1c01340fd8606 0x4ae1828026823f 0x9a093c127004d) (w 0xc2c013412d8612 0x4c617481308277 0x9a094c129004d 0x46c01341138226)) (q (w 0x48e09180268237 0x9a097c12f004d 0xc64013414385fe 0x57610a802682af) (w 0x9a0afc2e1004d 0x85c01341778692 0x5f610e802682f3 0xc8a0bfc2e90649))) (q (q (w 0xd44013418185d2 0x67e49180268337 0x1d9a0d0c991004d 0x2c7c01341a585d2) (w 0x6a65838026834f 0x9a0dccac5004d 0x2c5c01341bd943a 0x71e58d80268383)) (q (w 0x9a0e4cb5f004d 0x2f2c01341cb96b2 0x77e5e18026839f 0x9a0f1cc8b004d) (w 0x328c01341ef9776 0x7ce66f802683e3 0x9a0fac555004d 0xba405d420790e6))))))) (q (q (q (q (q (q (w 0x84660c80268177 0x9a10ac9bf004d 0x20840134217979e 0x86e66a80268433) (w 0x9a10ecc5f004d 0x355c01342218b72 0x8d61d58026844b 0x9a11bc965004d)) (q (w 0xd84013423d8bda 0x9062638026847f 0x9a125c493004d 0xba41d6424f9a9e) (w 0x5ae174816a84a7 0x9a12bc2a9004d 0x1c5c013425b9b1a 0x9a636b802684cb))) (q (q (w 0x9a137c297004d 0x45c01342798d4a 0xa0e4158026822f 0x87a04ac095004d) (w 0xba415b421f85d2 0xa2e67180268513 0x9a148c3af004d 0xa0401340b38166)) (q (w 0xa5e17482ea8503 0x9a14cc50b004d 0xba4021429b8b52 0x9e07780268087) (w 0x3be1b1892115d5 0xa8e1c489c71701 0xf52153c0071159 0x36a205cc2470172)))) (q (q (q (w 0x144400d4247823a 0x117456c42a989fe 0x6144c642af859a 0xade18f88008567) (w 0xae60438b091119 0x4b200cc4610031 0x15420bbc15f02ee 0x21fc6338afd1be2)) (q (w 0xf8c1de826e8577 0x9a613485570b1a 0x9be1dc8abb0705 0xafe4a88bad1bf1) (w 0x215415f859507d5 0x4fc26f889f0982 0x11c05b8082857f 0xbc40b481d9068a))) (q (q (w 0x1a3c34d8d4b0206 0x1b5436d8193133a 0xb6407c8d130782 0x4fc3aa8439057e) (w 0x233c4068431035a 0x149c266883b1116 0x227c41c88cb0fde 0x74c46b40479172)) (q (w 0x2efa041c8b9113e 0x2de41d83ff00b2 0x2dc08d8c0f1a25 0xf9409f80690062) (w 0x1e5c3aa880d0872 0x20ec07484a10106 0x20e26688b9113e 0x12043424047808e))))) (q (q (q (q (w 0x2dc573801a816f 0x1d5205bc48112b2 0x228a081c4f90a12 0x100c13e41938586) (w 0x74e0f0821c835b 0xc4a0ecc5f1023d 0x99a10ec22b029e 0x1b741af890f0656)) (q (w 0x5e42ba422b8de2 0x1c45c42bf8b36 0xb0e0e48c588583 0x62a163c8790581) (w 0xc443d28137010a 0xb5c06d873519b2 0x4ec095884b02fa 0x18343bc86dd03de))) (q (q (w 0x1fcc4dd40858582 0x22407e82d7061e 0x18343bc86dd02f2 0x21604282810582) (w 0x2144258b670581 0x37c30640858672 0x5f606d812a81bf 0xb1a0f7c0c1031d)) (q (w 0xe446984085810a 0xa0606a800f070a 0x87a008c4370021 0xa0420a8017086e) (w 0x10a10fc0d50906 0x5a021c21f0b1a 0x24ec1f48417086e 0x120c2fc83910b36)))) (q (q (q (w 0xa0406a800f070a 0x2ec1c78010843f 0x10c2c685f907d2 0x3c14083850722) (w 0x4610f80d50906 0x105400b8437017d 0xe14140801103c6 0x3541c8800f0906)) (q (w 0x10e2c68cf88023 0x9c406a801d0116 0x235a008c3910022 0x120c00b408b8136) (w 0x4646654017890a 0x35628988d68177 0x10ac046858d0511 0x3561c880d50946))) (q (q (w 0xae408cc2fb0f59 0x230c50c83e107ba 0x137c28385130bf2 0x2ec2558ceb12ce) (w 0x2ae1c880d50156 0xd044f68a0312a1 0x3e40b9868f0dde 0x1f3c05587ef00d2)) (q (w 0x150414c40bb8022 0x25c0bc82cd130e 0x443e7885512a2 0x6cc6fc40d580d2) (w 0x19f44a28bf10186 0x1bac37686ef0cbe 0x37e207cc45f0592 0x117c0da81b10cfe)))))) (q (q (q (q (q (w 0x6dc33e80c28363 0x6c40b9800d0d1a 0xb2422f80f91406 0x5144a2810e801b) (w 0x92421080f70d72 0x123c14c81f9080a 0xb243e788cf1116 0x1ac08740c381a2)) (q (w 0x197c4a28b7502e6 0xce44f686eb0dde 0x21c44680d10186 0x35400687ad0122) (w 0x1a4467888b091e 0x443e780ab0fde 0xecc045400d8176 0x22e41e48083097e))) (q (q (w 0x245c00887cf01ae 0x1ae00688b91072 0x1ac00e80471a15 0x22e441c89170062) (w 0x443e783c9001a 0x4c4134400d8156 0x441c8800f0062 0x230c05180190156)) (q (w 0xa3446b4031801a 0x3446183910062 0x121443788d68063 0x3446183910062) (w 0x84408d801c801b 0x11d456a40319072 0xe4425584a301d2 0x443e789171172)))) (q (q (q (w 0x341c880bf0752 0x446ca87ce808f 0x22e4021803080d7 0x10e006839100d6) (w 0xafc12b841f1435 0x11c02188550b36 0x2232021c00d0722 0xa64013812f00ca)) (q (w 0x170438f828f025a 0xedc4464027883e 0x26940968299025e 0x2be42fd80270c76) (w 0xe442cd8179057e 0x441934027801a 0x9e01380478086 0x10e0218143132d))) (q (q (w 0x348c023817915f1 0x9e01383910086 0x245c4d283b3017d 0x3646b800d0722) (w 0x3445c825311ad 0x3600887cf004e 0x10e240812101c5 0x3a404087ed0f71)) (q (w 0x212a023c05b0fee 0x37a023c04716c2 0x213402dc84310a2 0x1c42a4047808e) (w 0x175a023c04700cb 0x2152035c2c5050e 0x1af2040c0071712 0x162435483bf0076))))) (q (q (q (q (w 0x1714113822d0e1a 0x4dc02886230b86 0x2304325864d13f2 0x2144040884d1756) (w 0x10430285571086 0x11c304876d122a 0x17201dc00710aa 0x1c32a4041808e)) (q (w 0x9f41588813085a 0x1f6401d80411066 0x11c424884d15b6 0x640f48c2480bb) (w 0x18142c6855715ce 0x1d0402e40818772 0x204003885510ae 0x3ba020c03b0082))) (q (q (w 0x144487405d8e36 0x16c0324081946e 0x11c27b884880b7 0x165c301892680cb) (w 0x20c4f788548107 0x24246d384c5026e 0x215c286850909f2 0x212c02080471092)) (q (w 0xec02d884d00ca 0xe5455d40838f72 0x118426281590e22 0x142427c81031b4e) (w 0x20c0d180411026 0x194425805b109a 0xf7a01dc8570076 0x238413385c50c46)))) (q (q (q (w 0x1484326864b02aa 0x24545a388c106be 0x1db4378893711c6 0x215430687790ede) (w 0x210c428805b000e 0x11c424803b109e 0x191c24640418356 0x2f842ea85d9057a)) (q (w 0xa1407a86648107 0x2df42ae8023026a 0x1bf42bf86a10aa6 0x170c22186050dee) (w 0xf3c02683a90106 0x2124421885107ae 0xec42784ad008e 0x20e08482a2809b))) (q (q (w 0x18842ee8c5b0c85 0x8c1d88538810f 0x1a9c37b82850002 0x2df423c83f50d7a) (w 0x3ec16940018bc6 0x22e47084948047 0x2b9c00c826f06f2 0x16c42680471092)) (q (w 0x1dbc49b80651096 0x2154308876d122a 0x11d44a9405b800e 0x24240b68497026e) (w 0x11c424805b0f72 0x1a44032884b0082 0x18443b789370ef2 0x193202dc00710aa)))))))) (q (q (q (q (q (q (q (w 0x2d1c46085211be6 0x245402d84e509da 0x18443bc876d0de2 0x11c424884310a2) (w 0x1c42a80410fb2 0x134217864c8083 0x167c032884b079e 0x1ddc383876d122a)) (q (w 0x24dc03b87750eba 0x211c308876f11c6 0x11c01d884f0082 0x26ea01dc00710aa) (w 0x1db448a803b19e2 0xee00388550c22 0x10662581a509dd 0x1e5a023c0070f2d))) (q (q (w 0x24161404d8a36 0x36c0ae87a280b7 0x55c0fa812b0276 0xcf46cd4065800a) (w 0x21e459f8b4b0686 0x194022880102a6 0x72c05881a880cb 0x1de471893706fe)) (q (w 0x192048c3fd056d 0x1b7403b88a31152 0x183c23287790ede 0x1f6c3398157046a) (w 0x19602d82391046 0x67c3e281850f9d 0x19428286410bea 0x2f145f7406580b6)))) (q (q (q (w 0x223435f8a7d008a 0x73c14c822501d2 0x15740fc802b06f2 0x2e3418885e50abe) (w 0x233c32085f50006 0x289a015c2210fde 0xd7c1b18bb300da 0x1b9c3c688fb02e2)) (q (w 0x1b6c47786dd0d1e 0x289a036c1470006 0xd8c47d85731772 0x1bc4348891506be) (w 0xc5400187510e92 0x1fbc036802b028e 0x6140a388cf1196 0xae32086210442))) (q (q (w 0x1b743488b8d00b9 0x18243bc86d30de2 0x22d445c87e500bb 0x321411085b10056) (w 0x19402d80030a0a 0x17945d382b68057 0x143432285b10aba 0x228c1bf8023074a)) (q (w 0x1de434886dd0006 0x183c3b788e3126e 0x1b658586408047 0x23ec3698b4b1825) (w 0x39c0a3806d13ca 0x1a4448a8023000a 0x183c3bc876d0de2 0x19401588230fb6))))) (q (q (q (q (w 0x1611c800300b6 0xada011c7df056d 0x1bc4001867306b2 0x22d43ed86090ef2) (w 0x19242e280008057 0x13b466e808706aa 0x8d414d846509be 0x22d41bf802b02ae)) (q (w 0x245438380231146 0x1ddc378893711c6 0x18243bc876f0eda 0x8e400188230fb6) (w 0x67a000c0050c9e 0xae0ab825b0bfa 0x1f1402dc3591005 0x22e430487790de2))) (q (q (w 0x2032032c003116a 0x1940c2806d8fbe 0x193c00085050056 0x2426c4001800a) (w 0xce41634005901a 0x1415b402b8002 0x443a802b0fbe 0xb04293816a8003)) (q (w 0x8c16040058002 0x3a45ed87e48047 0xdfc451828d03da 0x15429c402b86f2) (w 0xa7c4dd404b8096 0x3d451b804b1a6e 0x24dc36e80030106 0x1b443bb87070ede)))) (q (q (q (w 0x190a025c60f0ef2 0x19619c82ed1b7a 0xd7414f80811a6d 0x34c18840778006) (w 0x82c03b408385b2 0x28dc0328a250106 0x228c28287230bea 0x1bc411c80e90096)) (q (w 0xac3b788e30dba 0x183c3bc86d10f8a 0x2ba4252404b85b2 0x1960ee850d0242) (w 0x104427886fb04d5 0x126c2f184790aba 0xcec03288a306aa 0x2f6c17887e50672))) (q (q (w 0x149c3e2802b0096 0x24543b788e3126e 0x1de43688dc30eda 0xf2c00082d90c1e) (w 0xb6412c88b5000a 0x1430787790dba 0x1e7c15b402b8002 0x1de436e802b030a)) (q (w 0x416c80050c1e 0x1904600810c8003 0xb02002c5050d02 0x41e48023048a) (w 0x45b3803a8057 0x61404840018056 0x1902015c6110eda 0x42a025c63f172e)))))) (q (q (q (q (q (w 0x126424a805119ba 0x19242f085df061e 0x1de436e86f100a6 0x1db448a876f126e) (w 0xfdc200851680cb 0x20e22e886880ef 0x19a048c2630075 0x5e401d40678bf2)) (q (w 0x44c06d811e8147 0x2c6089817c8157 0x2ee0ac815b1119 0xea05fc5f70255) (w 0xcc00e40c39bea 0xea019cc6b031e 0x263c31e40898112 0x34e12f803a81a3))) (q (q (w 0x190206ac1e70039 0x243a06bc9a5134e 0xfec07240e394ea 0x39e0ed830081cb) (w 0x3ca047c08f048d 0xb4401d40ef801e 0x3c6078803a81e7 0xea07bc5990075)) (q (w 0x166c01d40f98b1e 0x42e2ca803a8207 0xea086c2cf0075 0x93401d410f84aa) (w 0x26604c803a8227 0xea04ec09d0075 0x24c01d409f813e 0x236046803a8127)))) (q (q (q (w 0xea090c15d0075 0x8c401d412b845e 0x4d6119803a8263 0xea0a2c2130075) (w 0x94401d4097812e 0x5560ab803a82a7 0xea004c0090075 0x97401d415784c2)) (q (w 0x57611c82228077 0x15c20b5c2390301 0x27c1f4416d8146 0xae256802a82e3) (w 0x2a404780e5073d 0x23e0ed80bb02b2 0x32a026c51d0099 0x22b202bc0cf00ae))) (q (q (w 0x5ce45c80cb83aa 0x36020bcc3870325 0x2640c6417d867e 0x68e4a6854a8303) (w 0x10ec0f48c2d0039 0x9f42c685570806 0x720d2c3b90c0a 0x148a04bc097011a)) (q (w 0x7920d4c3bd026a 0x6c60c581890132 0x1661dd805918f1 0x69a0d9c1e70349) (w 0x19c26941b7873a 0x19e302835b078a 0x4ea0e5c0a30431 0x72a091c1230242))))) (q (q (q (q (w 0x24c0c741cb81ee 0x16f40a2856e839f 0x224049801c828b 0x78e0b188b083ab) (w 0xd620a0c14107e9 0x7b63ff81e98006 0x7d645f81e91009 0x203a105c1e91001)) (q (w 0x554042421183d2 0x84e0f48792810b 0x14c210cc1e91005 0x1bc410c421f88a2) (w 0x88e45a86090ef2 0x2420f7c1dd03dd 0x7ba112c2b500d2 0x5320f7c09f02aa))) (q (q (w 0x21e414f80810a42 0x1b743788a3706c6 0x352040c60d0ef2 0xee40858171072a) (w 0x3f206ac833026a 0x7a440340fd82be 0x5c609a803a829b 0x5363bc86f10299)) (q (w 0x138c275821f1429 0x8be10887d0845b 0x7a2118c1db1875 0x22fc30887790de2) (w 0x234c1174233900a 0x8be30887790de2 0x4a60948b2f0259 0x18aa0e0c1c11059)))) (q (q (q (w 0x24d40b7423582be 0x1bc40fa407180e2 0x7d610183f882df 0x3820c1c2db0305) (w 0x11440a042398b8a 0x10a4122c6ab0e4e 0x139c270818313ba 0x13c19d82448307)) (q (w 0x2752122c8cf101a 0x35ec33281bf00a2 0x9142e385c515be 0x13840c180f50212) (w 0x1c16c88cf09ce 0x37440640518006 0x426689880c81eb 0x1cf437c8a090885))) (q (q (w 0x116402785310fba 0x8e4279840d101a 0x222c46781ab095a 0x28fa0c1c051113e) (w 0x227c22c81830c46 0x17ac09b80e28307 0x149406889810c42 0x3c240800d0026)) (q (w 0x22b432a8183001b 0x1c028852709be 0x1463c487ee8027 0x142068c4810229) (w 0x15ba009c0070026 0x4c46b405181f2 0x305444f4013800e 0x129464e80d0822b))))))) (q (q (q (q (q (q (w 0x1f740df40d18902 0x1bec267813705b2 0x35dc4b783ef003a 0x22b424081ab119e) (w 0x235c00980071186 0xdc3734183800e 0x203201bc80d06c6 0x1f3c0c1823993ae)) (q (w 0x3a414b4183800e 0x17fc05d81dd0402 0x60c00988c3009a 0x15a122c0070592) (w 0x34bc13682731b06 0x7340e880d91a3e 0x60c0ee82450672 0x2b428d8de909be))) (q (q (w 0x1c00988c3009a 0x44c02f852281b3 0x33c06382ab021e 0x49406c8099031a) (w 0x14740ee8de9015a 0x1342ff80bb0a36 0x1c0c180131186 0x2b62fa8cfa80bf)) (q (w 0x245432586230d81 0xd8c39386e70b8a 0x101c02f87ad059a 0x6ac44588cf009a) (w 0x13600380131186 0x7740b58c6101dd 0x5ac3b58b0080bf 0x2f8c37388ef01de)))) (q (q (q (w 0x774026805f0f5a 0x4c00388c30306 0x23c2ac820e80bf 0x289455381f90d46) (w 0x1b54162899d0596 0x28e448786e1053a 0x39c0a581370672 0x644077801f023a)) (q (w 0x233c5a68de91896 0x15343288cbf0a96 0x11c2047c00f03ba 0x28a40778c1b0bfe) (w 0x23bc4878137097e 0x1eb416683630dce 0x137c026854b011e 0x4c46181dd00be))) (q (q (w 0x1f3a026c0070306 0x23e3f7805f93c2 0x22b2063c1e10301 0x277c074810703d6) (w 0x1c461804d0fde 0x4e00388d70026 0xa628d851d0051 0x2e2026c38100c1)) (q (w 0x19a030ca650e0a 0x34bc05d8089026a 0x1cc29e4067823a 0x1d1436e810880e7) (w 0x4c461889f14d2 0x144c32a800c8173 0x2e74406400d91ae 0x2e400688ad0202))))) (q (q (q (q (w 0x1f3c009805f0fde 0x17e680880c801b 0x6f205cc00f04f5 0x3c3be40d9801e) (w 0x41e0078b7e81cf 0xb7a007c00f1301 0x12040f580291a4e 0x426006850d115a)) (q (w 0x23c08482390f9d 0x236431080e2811f 0x3a43e789dd027e 0x311c406800d03d6) (w 0x38e0068d771aea 0x1bc409e813900e5 0x20343908acf16a2 0x22b4080837f0936))) (q (q (w 0x222c467801301c6 0x23c465889f0f9e 0x7e4112407391ae 0x1b9c4e8816906c6) (w 0x1b6c477899d0d1e 0xb64689813f0daa 0x42c3e7810102fe 0x3403980b7115a)) (q (w 0xb2401b400d901a 0x230a006c00d0f9e 0x22b201bc7ef0f12 0xd1c46b40738376) (w 0x1cc006848106b6 0xde3f780370682 0x6340c4811103a9 0x53c0a48a8280e7)))) (q (q (q (w 0x76c4cc87ac811f 0x4c04c811881c7 0x19c0c34101801a 0xdc00680e30202) (w 0x39423740679186 0xad446b80cf018a 0x1bc40ed80a906c6 0x14cc17d87450f5a)) (q (w 0x56c05d81d51a5e 0x4c22c806702b2 0x230c44f8037001a 0x1862e1806080cf) (w 0x230c44f801302e9 0x2ec0c3406780ce 0xdc02188ac8153 0x68a021c00d00ce))) (q (q (w 0x31630283bf0a3a 0x2ec039815302a1 0x1e5c1e285ff1462 0x3e402080c50266) (w 0x77430288cb0aae 0x1ce00680370a1a 0x126c2ef82ed17d5 0x4c49b83f91502)) (q (w 0x366a062c89f06fe 0xc440a788c1168e 0x1b543c2817d146e 0x233c03980c50dd2) (w 0x19c40682d90086 0xbc0c7407391ae 0x12240778d2f11fe 0x774342851d04ee)))))) (q (q (q (q (q (w 0x133c19c80ac805f 0x6240748d2f0402 0x1e5c2ff85bb0176 0x18140b58041005e) (w 0xdc28682c903ba 0x1cc4658557001a 0x52c054402f80ce 0x92419c87ad00d2)) (q (w 0x1ba435989ed17c6 0x80c03c81f501d2 0x774009850d005e 0x19c021800d006e) (w 0x235c03982c9113e 0x5246f18c1e805f 0x5943ee8cbf029e 0x222c009804f11ae))) (q (q (w 0xfac2258037119e 0x4e01783b9001a 0x4c4618ae70031 0x27c06a83eb101a) (w 0xbc1dc800d0216 0x6cc03f88ca8027 0x230c009802f001a 0x22340b580bc8083)) (q (w 0x143465687970bfe 0xaec00981e70ca2 0x104573803703ba 0x185a006c02f001a) (w 0x1c006401381ee 0xbe2ab8050801b 0x3401bc06d1171 0xfac6638156801b)))) (q (q (q (w 0x36003800c8083 0x37a021c4630035 0x1463e5804f8006 0x6a033c0810019) (w 0x645fe40698a36 0x2742368bfc80e7 0x11a402140798216 0x2065b3800c8087)) (q (w 0x6b40d28489103d 0x42c039409d8c0a 0x19a039cae7013e 0x182c3b68915176e) (w 0x1204489400d801a 0x13e45a804e80cf 0xe9a006c0810019 0x10c4222803d04fa))) (q (q (w 0x56c076810709a6 0xf61dc86050016 0xd6c1df84870039 0x25410a809b0c0a) (w 0x2060068481036e 0x2540c28b670109 0x227a054c00d0102 0x2b600681550186)) (q (w 0x23e205ec00d0395 0x1aac2e180f90262 0x31600680d908b2 0x3144618505033d) (w 0x4ec0ec80ad017a 0x28c0aa828b023e 0x2b60068011024e 0x1c05680110229))))) (q (q (q (q (w 0x78c3b2806c8023 0x3416081270022 0x3404a80810152 0x2e400682348023) (w 0x206008822e80db 0xcac02a81fb06d5 0x2e6c5c683150b8a 0x51c029835d08fa)) (q (w 0x1db447586dd0de2 0x1aec03887750eba 0x18443bc86910592 0xeec04683e880e3) (w 0x341c880310206 0x1ec42298a14812b 0x195453189c10442 0x1f2c00186070f8e))) (q (q (w 0xa469340a9801a 0x2a40f5850504f2 0x1bc40c287c50902 0x25143b689150ef2) (w 0x1f0400686090eee 0x2040c287c5012a 0xd3c3ff40298022 0x2ba054c029012a)) (q (w 0x18443b68915176e 0x195411087e6815b 0x2843e940af801a 0x1740f480ad015e) (w 0x1db43788915176e 0xc30386110ef2 0x2a4040805d801a 0x374410c40a98052)))) (q (q (q (w 0xa40c28222815f 0xa65b380810152 0x20600680090185 0xeec2cb805907d1) (w 0x3430183910062 0x4414a87d08063 0x20401888a10846 0xc601488d70c06)) (q (w 0x1f3c02cc6030101 0x3d2040c0290022 0x227c04080a988b2 0x206014809500b2) (w 0x22341cb860503ed 0x7ac6bb8d750236 0x16404080959186 0x3401884810052))) (q (q (w 0x4400387ce8103 0x18437640118052 0x18142ab8363148e 0x227c22c82c900fa) (w 0x204014800d004e 0x120401480950022 0xdc003800d0062 0x1f12008c0070052)) (q (w 0x37a013c00d010a 0x554014c7cf0f96 0x2e2018c00d0006 0x6e409580d901fa) (w 0x34044809101a6 0x34c09880d8806f 0xdc00e80930246 0x3e401bc00d0156))))))))) (q (q (q (q (q (q (q (w 0x195401880a30522 0xa42018c00d0a4e 0xc40144061801a 0xc65b380298006) (w 0xc445c81b30f9d 0xa60148031022a 0xa400880310195 0x441a788008053)) (q (w 0x3413f819c8063 0xd8c1af8c651242 0x1de436e86f1176e 0x206306876d122a) (w 0xea018c0290062 0xad4166822712a2 0x21609f86bf1442 0x2514022821f01d5))) (q (q (w 0x2e9c12786db003a 0x4b416b85fb01b6 0x203404280e901fe 0x138427388d70336) (w 0x28c4678011115a 0x2032022c00d0206 0x40c0518085810a 0x4ac01d4093801a)) (q (w 0x1eb400e80b9021a 0xbec1278145012e 0x66c09685fb01b6 0x28c0bb810311ae) (w 0x11404980e9001a 0x11601880030052 0x40c0228dd70109 0x22b401481670146)))) (q (q (q (w 0x11600680310022 0x22e409f832f13e9 0x22b427b880d0592 0xc401480450022) (w 0x114054889e808b 0x4ea014c0310052 0xc600680110382 0xca014c0070051)) (q (w 0xce006823f0182 0x4ea022c00d0259 0x3408d4085801a 0x256006812e8127) (w 0x832055c00d0285 0x340af40bd801a 0x316006819a8187 0x682065c00d033d))) (q (q (w 0x340d340cf801a 0x36600680d881b7 0x722071c00d038d 0x3413340e5801a) (w 0x3ae00681de81d3 0x7c2076c00d0981 0x3410340f5801a 0x3fe006821681fb)) (q (w 0x8da080c00d0435 0x3411e4107801a 0x43e006823e8213 0x282088c00d0495) (w 0x3412d40a1801a 0x45600682648227 0xa0a08cc00d0331 0x34059411b801a))))) (q (q (q (q (w 0x47600682408167 0xa6a08fc00d03e5 0x340604125801a 0x49e00681268183) (w 0x74a08bc00d022d 0x340ec412b801a 0x4be006816c825b 0x28a004c00d0011)) (q (w 0x340aa40a3801a 0x2c600680b08267 0x2fa032c00d00c9 0x3409040bf801a) (w 0x3c600680f08243 0x7ba091c00d0245 0x340944139801a 0xdc31b8030801b))) (q (q (w 0x28c099802f01f2 0x8c403480ee805f 0xc62bc80c10296 0xba01bc08f00c5) (w 0x2d9c461406381aa 0x1f1c0308063000e 0x18e01482330052 0xa403180071185)) (q (w 0x960148011004a 0x1f0c014c09d005d 0xbe03080250022 0xc3c06c82d70089) (w 0x170c2c082270262 0x182c3bc80650dba 0x28c41bc83a1003e 0x27407c812f105a)))) (q (q (q (w 0x28c00885570c0a 0xbe017802500c2 0x1eb409580bb018d 0x1960048cd080c7) (w 0xbc03280290f9d 0x112014c02500c2 0x27f2017c0b90186 0x18142e18581044e)) (q (w 0x14c5f0889c80cb 0x1bc45c5806500d6 0x1d743b689150ef2 0x1db448a8bb70eea) (w 0x16c401480030c12 0x15bc20d83a1003e 0x9404e80110146 0x7e2ab80f9025e))) (q (q (w 0xefc098806d008d 0xa6302857f0b02 0xbe0758131005d 0xbc6ea82ad0075) (w 0x7c46b81450052 0xd4416860500b2 0x28c2b7841b0742 0x4bc012809d0022)) (q (w 0x2d9c00fc55701f2 0x1f0408c889e8053 0xd621188d6805f 0x1ec22e85a117c5) (w 0xc43d640478592 0x31408d80a5008e 0x1c0ee80c10a1a 0x11e0ca82ca8063)))))) (q (q (q (q (q (w 0x11541bd807507a1 0x8741fa808f0762 0x192c2f086230622 0x1b0c3628aa70df2) (w 0x29c0164059895a 0xda408281fd00ea 0x87411d8149011e 0x1ba42f086230622)) (q (w 0x1bb43ae86e711de 0x16432582c906c6 0x2824373891511de 0xb616483630dd6) (w 0x16622785c50f39 0x23bc1148aa90d59 0xcf40234065922a 0x164032802d00d3))) (q (q (w 0x1b9c37486ed0eba 0x203401887ef06c6 0x22b4467889f0f9e 0xc00880610052) (w 0xb24012809d000e 0x1d2c406406b803e 0xb2404e889f00fa 0xa40128007003e)) (q (w 0x65c265401f80d6 0xa631184e508f2 0x200415a82271989 0x4cc04f809101a6) (w 0x40c45180a30732 0x440c980111126 0x1de4378805a80d7 0xe1c45a80270c1a)))) (q (q (q (w 0x16e00f800300d6 0x16c011c02302c1 0x200202dc01f0022 0x2d9c02d406b87fa) (w 0x8e008801f0046 0xae008802b02c1 0x440b9801f004e 0x7c0574027803e)) (q (w 0x9c30487790de2 0x9c00f801102f2 0x9e00f801102e6 0x424009864f02c1) (w 0x28c01380f70012 0xf2400f80250022 0x2d9c45c40138046 0xaa009c013003e))) (q (q (w 0x440098173003e 0x5c2008c007003e 0x129400e80970156 0x4cc0894013822a) (w 0x203c1a788d6803f 0x24c04a801c8047 0x9e09981b0804b 0xce407e82d7037d)) (q (w 0x56c0ac80f517a6 0x36c0938027026e 0x70c083402b8266 0x73a02dc1891396) (w 0x56407a801d0386 0x1204154805b02b6 0x4cc06d80d1024e 0x19a015c02b00b7))))) (q (q (q (q (w 0x344240860503ae 0x1445b3802a80cf 0x172c5fd402b815a 0x38c06c809b0262) (w 0x2f4c07a8061025a 0x16c013815b02b2 0x34406d81270266 0x44465807f0f9e)) (q (w 0xa9406b8022804f 0x3b444f89510216 0xd7c19c85ad0f5a 0x203409f8bab0dce) (w 0x116406e40238022 0xac013880d0046 0x53c6cd40238caa 0x2d1c6b988c1058a))) (q (q (w 0x1bc403f83631206 0x1db448a87790dba 0x229c45488010c16 0x8e01188ad0022) (w 0x8e011804f1171 0x1db43e382a100cd 0x22c4306877902de 0x8e01188a51186)) (q (w 0xd52013c0df1161 0x192a015ccdd11c2 0x14626f804f810e 0x37a02dc37f11c6) (w 0x18343b68915176e 0x18a405c40678006 0x44079810d0096 0xad41ab809080db)))) (q (q (q (w 0x4cc4dd803d0216 0x1d644387a70132 0x21e419c80510249 0x1d444b837f00c2) (w 0x1db448a876f11c6 0x443e38133117a 0x8c0338b670c1a 0x1de4040816e80a3)) (q (w 0x14601180510c1a 0x4dc033cbf50b59 0x3040ed818b0f5a 0x134c03b864080eb) (w 0x39405d800f0bd6 0x4409981230162 0xf41ab803a801f 0x378408682270216))) (q (q (w 0x184007833901b2 0x27c059807503ca 0x232c247807f0266 0x4432a88c30f9e) (w 0x1cec2ef8da2801f 0x12a01dca3d0a5a 0x4cc08780bf01e2 0xf600880c50182)) (q (w 0x12e00888cb00fe 0x12c3f784e90075 0x3c44f865500c2 0x1f3c46188cb0046) (w 0x3122007c01100a2 0x1a74064880d016a 0x25443c6806d0086 0x3144cc864b0f5a))))))) (q (q (q (q (q (q (w 0x33c66d862101fe 0x137c46b80c50c8a 0x227c32a805f0022 0x24b45a3403b9186) (w 0x2a401d404b8a62 0x2e643f7403b9186 0x230c00780ed0076 0x3e008802300a2)) (q (w 0x21dc45c88b5004d 0x484042400f801e 0x15a011c117003a 0x2c1d18881083a) (w 0x296410240278022 0x1c007403b8712 0x232c18b8060801f 0x2bbc3e740518022))) (q (q (w 0x6a02fc13300af 0x10c1528b21071a 0x27c0c7810b03ca 0x5402b8127113e) (w 0x61402f811d0caa 0x56008800f00c2 0x176c2ae837d0281 0x192c4e085dd091a)) (q (w 0x1cfc47189150eba 0x12c2e3873b0e72 0x116407080cd0a62 0x1440c288cf002a) (w 0x56007800300c2 0x5200dc039001d 0x3c00d805100fe 0x7fc07489ec802b)))) (q (q (q (w 0x1774232840f007a 0x2d1c32589c1045a 0x24544a288c114c6 0x1db43bb86f111c6) (w 0x2bbc30687790ede 0x58445388a90036 0x12b40018015115a 0x4400784f70caa)) (q (w 0x232c1e588cc802b 0x1c00a401b8022 0x540b1800e802b 0x560a6860c801f) (w 0x444019c1dd0065 0x9407340398266 0x6141c3806a807b 0xa4c0ae404380c2))) (q (q (w 0x2006c00d008a 0xce400f40458022 0x17f44dd88790592 0x141416087c50196) (w 0x1e3a00fc00f016e 0x1f143e7888700f2 0x14600781330097 0x46c5a28b710019)) (q (w 0x1443ca80c103ba 0x184007850d018a 0x42c60f400d8022 0x25c3e2800b0776) (w 0x31400781390046 0x8e00880610222 0xce0888033001d 0xb2401989bb0f9d))))) (q (q (q (q (w 0x18400f800d0046 0x1fbc5b38072801b 0x3c00687e50f62 0xdc082803a801b) (w 0xc19e8023954e 0xcc02380228067 0xf94011c3791742 0x79c5738bcd0032)) (q (w 0x232c16082a70772 0x238c4da8bb70c16 0x23bc48a8065126e 0xd8c37386e90dd6) (w 0x3c02882c90f2a 0x34030801f0006 0x1cc00740338022 0x2c413a801c806f))) (q (q (w 0x1e9419c812b08da 0xb0444388790216 0x3c025800f006e 0x64011826e806f) (w 0xb043e782a715ce 0x26d45db860b1196 0x2454032893711c6 0x1b9c37486eb11de)) (q (w 0xcc01b82c906c6 0xc007801f001a 0x13a006c01100c2 0x1f0c471891506fe) (w 0x314286876f0eda 0x1ec43e0860b0142 0x3c3e287c90f9e 0x66008800d00c2)))) (q (q (q (w 0x1fbc01780310581 0x34030800f16ce 0x11444a401f8032 0x4ac01f80c68047) (w 0x221c6e287910202 0x4cc01180390fde 0x18400c801f001e 0x2c401f4019801a)) (q (w 0x1ea419c812b018e 0x4cc465888710f2 0x3ba00fc011001e 0x224585818d038a) (w 0x2c4091801d02b6 0x21e43b68339122a 0x7600781330c16 0x1d7404180690919))) (q (q (w 0x171437486ed0052 0xb3415783630b8e 0x74153802f00c6 0x47c00f81330006) (w 0x13a00ec00f0046 0x3c2828d7506f2 0x12540da8498803f 0x7c3e1837f11c2)) (q (w 0xce449b88e3122a 0x182c43c876f0eda 0x743e487cf0f82 0x76008800f0046) (w 0xa9c01780590059 0xc007811f0c16 0x1bb43ae86eb136a 0x1ba403486e700ca)))))) (q (q (q (q (q (w 0x1f3a00fc2c906c6 0x7c01140298c16 0x1bac4da8029001e 0x24545db82c906c6) (w 0x7416483630dce 0x36030800d0032 0x3045a28b0b19f5 0xe2c3e989af018a)) (q (w 0x66008800f0a4e 0x1bc40078a6d00e5 0x22a00ec60b0ef2 0x743ff837f0056) (w 0x1bc449b89150032 0x20043bc876f0eda 0x20343d9811f0c16 0x18400788071006))) (q (q (w 0x360038011001a 0x5600888c70029 0x3200cc079001d 0x64109401d8422) (w 0x1740bd40198b5a 0xce402d808a803f 0x1db448a876f126e 0x82c0f6887906fe)) (q (w 0x1bc400e8019003e 0x24545db87790dba 0x3400a860b0eda 0x19c4a8401596ce) (w 0x1bc4068c1f027e 0x2dc1dc8ae70216 0x4400a800d001e 0x190c29f8cfe8033)))) (q (q (q (w 0x946238005004e 0x7ac2828d771aea 0x12405e40058022 0x17441eb804d0ac6) (w 0x1c2439087510ba6 0xdfc074822b17c2 0xaf409f80210f0e 0x6bc5ce401d858a)) (q (w 0x8434c801d01f6 0xb1419c8005115a 0xd8c1af82b5057a 0x233c4658003027e) (w 0x227c0078527006a 0x203400885ad0f5a 0xe00a800d0032 0x23bc48a8b771019))) (q (q (w 0x3400180058dce 0x145364003802a 0x1c00680150006 0x22d40f4800c8007) (w 0x22e430587790de2 0xc4018003000e 0x1615980608007 0xc30580430ed9)) (q (w 0x160028002801b 0x366c69b848d0411 0x1542e385e505ba 0x11f40298311062a) (w 0x136c00281471736 0x23ac3b788e31ba2 0x1de436e88d507fa 0x182c3b6891514c6))))) (q (q (q (w 0x181c00184ad0036 0x14038800c800b 0x160018dd109b6 0x10ec00b8b9f0025) (w 0xef40d483eb1336 0xf4046800b0216 0x12b40048001113e 0x3c28280050006)) (q (w 0x1040d440098022 0x2340858135077a 0x1364000889f007a 0xc256800f0012) (w 0x149c01a8011000a 0xa000c005001e 0x416480050486 0x13dc1534001800e))) (w 0x280030002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h27 h28 h31 h32 h44 h47 h52 h56 h58 h59 h62 h63 h64 h79 h108 h115 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3970 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,Z897,(R u101 Z1895 101),(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨Z163,Z4088,Z163,Z163⟩,(R u21 Z1080 21),(R u121 Z2093 121),Z3412⟩,⟨Z475,Z1331,Z2365,Z3653⟩,⟨Z605,Z1727,(R u115 Z2642 115),Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3993,(R u1 Z37 1),(R u1 Z37 1)⟩,Z931,(R u101 Z1940 101),Z3105⟩,⟨⟨Z188,(R Z4112 u62 62),Z188,Z188⟩,(R u21 Z1132 21),Z2161,Z3489⟩,⟨Z498,(R (R Z1441 u91 91) u96 96),(R (R Z2432 u79 79) u127 127),Z3715⟩,⟨(R (R Z665 u69 69) u79 79),Z1760,(R u37 (R u21 Z2710 21) 37),Z3906⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1001,(R u101 Z1996 101),(R Z3207 u122 122)⟩,⟨⟨Z363,Z4136,Z363,Z363⟩,(R u56 Z1195 56),(R Z2219 u108 108),Z3522⟩,⟨Z519,(R u32 Z1512 32),Z2475,Z3762⟩,⟨Z709,Z1809,(R Z2803 u120 120),Z3928⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1040,Z2042,Z3323⟩,⟨(R u65 Z447 65),(R u121 Z1268 121),Z2330,Z3602⟩,⟨(R Z562 u91 91),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3831⟩,⟨Z821,Z1863,(R u57 Z2925 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3975 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z902,(R u37 Z1907 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z175,Z4094,Z175,Z175⟩,(R u85 Z1103 85),(R u121 Z2106 121),Z3433⟩,⟨Z479,(R Z1339 u122 122),Z2369,Z3660⟩,⟨(R Z614 u108 108),Z1732,(R u115 Z2646 115),Z3884⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3997,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z941 27),(R u37 Z1959 37),(R u121 Z3138 121)⟩,⟨⟨Z284,Z4118,Z284,Z284⟩,(R u85 Z1156 85),(R Z2168 u122 122),Z3500⟩,⟨Z502,Z1447,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3721⟩,⟨(R (R Z670 u69 69) u79 79),Z1765,(R u101 (R u85 Z2736 85) 101),Z3910⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4023,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z2000 101),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z402,Z4143,Z402,Z402⟩,(R u56 (R u32 Z1200 32) 56),(R u37 Z2284 37),Z3564⟩,⟨(R u27 Z524 27),Z1532,(R Z2482 u108 108),Z3775⟩,⟨Z719,Z1818,(R u63 Z2826 63),Z3932⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,(R u85 Z1060 85),Z2050,Z3330⟩,⟨Z459,Z1288,Z2342,Z3615⟩,⟨(R (R Z586 u16 16) u28 28),(R u37 (R u1 Z1666 1) 37),Z2583,Z3841⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1868 u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,Z920,(R u37 Z1913 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z180,(R Z4100 u62 62),Z180,Z180⟩,(R u85 Z1107 85),Z2124,Z3439⟩,⟨Z486,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2373,Z3666⟩,⟨Z618,Z1752,(R u115 Z2681 115),Z3896⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4001,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u115 Z969 115),(R u37 Z1971 37),Z3187⟩,⟨⟨(R Z296 u69 69),Z4124,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3508⟩,⟨Z506,(R Z1470 u31 31),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3742⟩,⟨Z688,(R Z1791 u51 51),Z2753,Z3918⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1029,(R u56 Z2019 56),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z406,Z4157,Z406,Z406⟩,Z1220,(R u101 Z2311 101),Z3570⟩,⟨Z530,Z1545,(R Z2487 u108 108),Z3783⟩,⟨Z723,(R Z1841 u52 52),(R u56 Z2863 56),(R Z3938 u62 62)⟩⟩,⟨⟨⟨Z155,Z4080,Z155,Z155⟩,(R u85 Z1065 85),(R Z2060 u120 120),Z3339⟩,⟨Z465,(R (R Z1311 u28 28) u58 58),(R Z2353 u62 62),Z3619⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122),Z3860⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1878 37),(R u121 Z2938 121),(R Z3959 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3989,(R u65 Z31 65),(R u65 Z31 65)⟩,Z925,(R u101 Z1936 101),(R Z3100 u122 122)⟩,⟨⟨Z184,Z4106,Z184,Z184⟩,(R u85 Z1112 85),(R (R Z2141 u44 44) u58 58),Z3463⟩,⟨Z492,Z1434,Z2379,Z3707⟩,⟨(R Z643 u5 5),Z1756,Z2688,Z3900⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4011,(R u65 Z67 65),(R u65 Z67 65)⟩,Z989,(R u101 Z1986 101),Z3200⟩,⟨⟨Z308,Z4130,Z308,Z308⟩,(R u56 Z1189 56),Z2207,Z3514⟩,⟨Z513,Z1500,Z2465,Z3758⟩,⟨Z698,(R u115 Z1799 115),(R Z2778 u62 62),Z3922⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4036,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1036,(R u56 Z2028 56),Z3318⟩,⟨(R u65 Z437 65),(R u57 (R u27 Z1239 27) 57),(R u101 Z2320 101),Z3577⟩,⟨Z542,(R Z1550 u96 96),Z2541,Z3827⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1845,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3943⟩⟩,⟨⟨⟨Z159,Z4084,Z159,Z159⟩,(R u85 Z1073 85),(R u57 Z2070 57),Z3359⟩,⟨Z471,Z1317,Z2358,Z3645⟩,⟨Z596,Z1712,(R u115 Z2630 115),Z3864⟩,⟨Z883,(R u101 Z1890 101),(R u121 Z2942 121),(R Z3964 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3971 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,Z898,(R u101 Z1898 101),(R u121 Z3028 121)⟩,⟨⟨Z164,Z4091,Z164,Z164⟩,(R u21 Z1081 21),(R u121 Z2096 121),Z3417⟩,⟨Z476,(R Z1336 u122 122),Z2366,Z3654⟩,⟨Z608,Z1728,(R u115 Z2643 115),Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3994,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,(R u101 Z1941 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z190,Z4114,Z190,Z190⟩,(R u21 Z1133 21),(R (R Z2164 u108 108) u122 122),Z3491⟩,⟨Z499,(R (R Z1442 u91 91) u96 96),(R (R Z2433 u79 79) u127 127),Z3716⟩,⟨(R (R Z666 u69 69) u79 79),Z1761,(R u37 (R u21 Z2716 21) 37),Z3907⟩⟩,⟨⟨⟨Z87,Z4020,Z87,Z87⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1997 101),(R Z3209 u122 122)⟩,⟨⟨(R Z379 u16 16),Z4138,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u32 Z1196 32),(R Z2220 u108 108),Z3524⟩,⟨(R u27 Z520 27),(R u32 Z1514 32),Z2476,Z3763⟩,⟨Z713,(R u115 Z1810 115),Z2806,Z3929⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1041,Z2044,Z3325⟩,⟨(R u65 Z449 65),(R u121 Z1271 121),Z2333,Z3604⟩,⟨(R (R Z563 u79 79) u91 91),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3832⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1865 u108 108),(R u57 Z2926 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3976 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z903,(R u37 Z1908 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z176,Z4097,Z176,Z176⟩,(R u85 Z1104 85),(R u121 Z2109 121),Z3434⟩,⟨Z480,(R Z1340 u122 122),Z2370,Z3661⟩,⟨(R Z615 u108 108),Z1735,(R u115 Z2675 115),Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z944 27),(R u37 Z1961 37),(R u121 Z3150 121)⟩,⟨⟨Z287,Z4119,Z287,Z287⟩,(R u85 Z1158 85),(R (R Z2169 u108 108) u122 122),Z3501⟩,⟨Z503,(R u21 Z1452 21),(R (R (R Z2457 u16 16) u44 44) u47 47),Z3722⟩,⟨Z671,Z1770,(R u101 (R u85 Z2742 85) 101),Z3913⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4024,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1017,Z2011,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z403,Z4145,Z403,Z403⟩,(R u56 Z1201 56),(R Z2299 u47 47),Z3566⟩,⟨Z525,Z1533,(R Z2483 u108 108),Z3776⟩,⟨Z720,Z1825,(R u115 Z2851 115),Z3934⟩⟩,⟨⟨⟨Z149,Z4047,Z149,Z149⟩,(R u85 Z1061 85),Z2052,Z3331⟩,⟨Z460,Z1294,Z2344,Z3616⟩,⟨(R (R Z587 u16 16) u44 44),(R u37 (R u1 Z1672 1) 37),Z2586,Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1869 u108 108),(R u121 Z2935 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R u101 Z1932 101),Z3085⟩,⟨⟨Z181,Z4103,Z181,Z181⟩,(R u85 Z1108 85),Z2135,Z3447⟩,⟨Z488,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2374,Z3668⟩,⟨Z619,Z1753,(R u115 Z2682 115),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u115 Z972 115),(R u37 Z1974 37),Z3188⟩,⟨⟨(R Z298 u69 69),Z4125,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1171 85),(R (R Z2194 u44 44) u59 59),Z3509⟩,⟨Z507,(R u85 Z1481 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3746⟩,⟨Z689,Z1796,(R u56 Z2765 56),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1030,Z2022,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R u1 Z408 1),(R Z4158 u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1230 u96 96) u120 120),(R u101 Z2313 101),Z3572⟩,⟨(R u27 Z531 27),Z1546,Z2488,Z3816⟩,⟨(R (R Z745 u16 16) u31 31),(R (R Z1842 u44 44) u52 52),(R u56 Z2869 56),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z156,Z4081,Z156,Z156⟩,(R u85 Z1066 85),(R Z2061 u120 120),Z3341⟩,⟨Z466,(R (R Z1312 u28 28) u58 58),(R Z2354 u62 62),Z3620⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122),Z3861⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1882 37),(R u121 Z2939 121),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,(R u101 Z1937 101),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z185,Z4108,Z185,Z185⟩,Z1128,(R (R Z2143 u44 44) u58 58),Z3465⟩,⟨Z495,Z1435,Z2409,Z3708⟩,⟨Z651,Z1757,Z2689,Z3901⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,Z990,(R u101 Z1987 101),Z3204⟩,⟨⟨(R Z323 u5 5),(R Z4131 u62 62),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1190 32),Z2211,Z3515⟩,⟨(R u27 Z515 27),(R u32 Z1501 32),Z2469,Z3759⟩,⟨Z699,Z1800,Z2796,Z3923⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,Z2029,Z3319⟩,⟨(R u65 Z440 65),(R u57 Z1242 57),(R u101 Z2322 101),Z3578⟩,⟨Z547,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2560,Z3828⟩,⟨Z814,Z1848,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3944⟩⟩,⟨⟨⟨Z160,Z4085,Z160,Z160⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2074 57),Z3384⟩,⟨Z472,Z1325,Z2359,Z3649⟩,⟨Z597,Z1723,(R u115 Z2632 115),Z3866⟩,⟨Z894,(R u101 Z1891 101),(R u121 Z2943 121),(R Z3967 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3972 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,Z899,(R u101 (R Z1904 u69 69) 101),(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨Z172,Z4092,Z172,Z172⟩,(R u21 Z1083 21),(R u121 Z2100 121),Z3427⟩,⟨Z477,(R Z1337 u122 122),Z2367,Z3656⟩,⟨Z612,Z1729,(R u115 Z2644 115),Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3995,(R u1 Z39 1),(R u1 Z39 1)⟩,Z934,Z1957,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z247,Z4115,Z247,Z247⟩,(R u21 Z1141 21),(R (R Z2166 u108 108) u122 122),Z3495⟩,⟨Z500,(R (R Z1443 u91 91) u96 96),(R (R Z2434 u79 79) u127 127),Z3718⟩,⟨(R (R Z668 u69 69) u79 79),Z1762,(R u37 (R u21 Z2719 21) 37),Z3908⟩⟩,⟨⟨⟨Z88,Z4021,Z88,Z88⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1998 101),(R Z3210 u122 122)⟩,⟨⟨Z400,(R Z4139 u62 62),Z400,Z400⟩,(R u56 (R u32 Z1197 32) 56),(R Z2221 u108 108),Z3525⟩,⟨Z521,Z1517,Z2477,Z3764⟩,⟨Z715,(R u115 Z1811 115),(R u63 (R u56 Z2814 56) 63),Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1050 21),Z2046,Z3327⟩,⟨(R u65 Z450 65),(R u121 Z1280 121),Z2336,Z3613⟩,⟨(R (R Z564 u79 79) u91 91),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2579,Z3833⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1866 u108 108),(R u57 Z2927 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3978 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,(R u37 Z1910 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z177,Z4098,Z177,Z177⟩,(R u85 Z1105 85),Z2112,Z3436⟩,⟨Z481,(R u27 Z1355 27),Z2371,Z3663⟩,⟨(R Z616 u108 108),Z1749,(R u115 Z2676 115),Z3886⟩⟩,⟨⟨⟨Z61,Z3999,Z61,Z61⟩,(R Z959 u51 51),(R u37 Z1962 37),(R Z3155 u127 127)⟩,⟨⟨Z288,Z4121,Z288,Z288⟩,(R u85 Z1159 85),Z2170,Z3505⟩,⟨Z504,(R u21 Z1455 21),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3724⟩,⟨Z678,Z1774,(R u101 (R u85 Z2745 85) 101),Z3915⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4025,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1020,Z2016,(R (R u63 (R (R (R Z3236 u31 31) u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z404,(R Z4146 u62 62),Z404,Z404⟩,(R u56 (R u32 Z1202 32) 56),(R u101 Z2304 101),Z3568⟩,⟨(R u27 Z528 27),Z1536,(R Z2484 u108 108),Z3780⟩,⟨Z721,Z1831,(R (R Z2856 u120 120) u127 127),Z3935⟩⟩,⟨⟨⟨Z150,(R Z4048 u62 62),Z150,Z150⟩,(R u85 Z1062 85),Z2055,Z3333⟩,⟨Z462,Z1305,Z2347,Z3617⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R Z2588 u122 122),Z3858⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1870 u108 108),(R u121 Z2936 121),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,Z923,(R u101 Z1933 101),Z3096⟩,⟨⟨Z182,Z4104,Z182,Z182⟩,(R u85 Z1109 85),(R (R Z2138 u44 44) u58 58),Z3449⟩,⟨Z489,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2375,Z3670⟩,⟨Z621,Z1754,(R u115 Z2683 115),Z3898⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4007,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u115 Z981 115),(R Z1983 u47 47),Z3198⟩,⟨⟨Z300,Z4127,Z300,Z300⟩,Z1182,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3510⟩,⟨Z509,(R u85 Z1490 85),Z2463,Z3747⟩,⟨Z690,(R u115 Z1797 115),(R u56 Z2766 56),Z3920⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1033,(R u56 Z2023 56),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R u1 Z411 1),(R Z4159 u62 62),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1232 u96 96) u120 120),(R u101 Z2316 101),Z3574⟩,⟨(R u27 Z532 27),(R Z1547 u96 96),(R Z2511 u51 51),Z3823⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z1843 u44 44) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3941⟩⟩,⟨⟨⟨Z157,Z4082,Z157,Z157⟩,(R u85 Z1068 85),Z2064,Z3351⟩,⟨Z469,(R (R Z1314 u28 28) u58 58),(R Z2355 u62 62),Z3632⟩,⟨Z592,(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122),Z3862⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3991,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z929,(R u101 Z1938 101),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z186,Z4109,Z186,Z186⟩,Z1129,Z2148,Z3467⟩,⟨Z496,Z1436,Z2413,Z3712⟩,⟨Z654,Z1758,Z2693,Z3904⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4013 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,Z992,(R u101 Z1988 101),(R Z3205 u122 122)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4133,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2217 u108 108),Z3519⟩,⟨Z517,(R u32 Z1503 32),Z2470,Z3760⟩,⟨Z700,(R u115 Z1801 115),Z2797,Z3926⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4038,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,(R u56 Z2030 56),Z3321⟩,⟨(R u65 Z443 65),(R u57 (R u27 Z1248 27) 57),Z2325,Z3579⟩,⟨(R (R Z559 u79 79) u91 91),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3829⟩,⟨Z816,Z1854,(R u57 Z2923 57),Z3947⟩⟩,⟨⟨⟨Z161,Z4086,Z161,Z161⟩,Z1076,(R u57 Z2076 57),Z3395⟩,⟨Z473,Z1326,Z2361,Z3651⟩,⟨Z599,Z1724,(R u115 Z2636 115),Z3868⟩,⟨Z895,(R u101 Z1892 101),(R u121 Z2944 121),(R Z3968 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3973 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,Z901,Z1905,Z3052⟩,⟨⟨Z174,Z4093,Z174,Z174⟩,(R u21 Z1085 21),(R u121 Z2102 121),Z3432⟩,⟨Z478,(R Z1338 u122 122),Z2368,Z3658⟩,⟨(R Z613 u108 108),Z1730,(R u115 Z2645 115),Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3996,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,Z1958,(R u121 Z3137 121)⟩,⟨⟨Z264,Z4116,Z264,Z264⟩,(R u21 Z1142 21),(R (R Z2167 u108 108) u122 122),Z3496⟩,⟨Z501,(R (R Z1445 u91 91) u96 96),Z2435,Z3719⟩,⟨(R Z669 u69 69),Z1763,(R u37 (R u21 Z2720 21) 37),Z3909⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4022,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1999 101),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z401,Z4142,Z401,Z401⟩,(R u32 Z1199 32),Z2222,Z3563⟩,⟨(R u27 Z522 27),(R Z1525 u62 62),Z2481,Z3774⟩,⟨Z718,Z1813,(R u63 (R u56 Z2815 56) 63),Z3931⟩⟩,⟨⟨⟨Z139,Z4044,Z139,Z139⟩,(R u21 (R Z1059 u5 5) 21),Z2048,Z3328⟩,⟨Z455,(R Z1282 u91 91),Z2340,Z3614⟩,⟨Z565,Z1659,Z2580,Z3835⟩,⟨Z830,Z1867,(R u57 Z2928 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3979 u62 62) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,(R u37 Z1911 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z178,(R Z4099 u62 62),Z178,Z178⟩,(R u85 Z1106 85),Z2117,Z3437⟩,⟨Z484,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2372,Z3665⟩,⟨(R Z617 u108 108),Z1750,(R u115 Z2677 115),Z3895⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4000,(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,(R u37 Z1970 37),Z3186⟩,⟨⟨Z291,(R Z4122 u62 62),Z291,Z291⟩,(R u85 Z1167 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3506⟩,⟨Z505,(R u21 Z1456 21),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3735⟩,⟨Z681,(R Z1788 u51 51),(R u101 (R u85 Z2746 85) 101),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4026,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,(R u56 Z2017 56),Z3302⟩,⟨⟨Z405,Z4156,Z405,Z405⟩,Z1214,(R u101 Z2310 101),Z3569⟩,⟨(R u27 Z529 27),Z1544,(R Z2486 u108 108),Z3782⟩,⟨Z722,(R (R Z1839 u44 44) u52 52),(R u56 Z2862 56),Z3937⟩⟩,⟨⟨⟨Z151,Z4079,Z151,Z151⟩,(R u85 Z1064 85),(R Z2058 u120 120),Z3337⟩,⟨Z463,(R (R Z1310 u28 28) u58 58),(R Z2352 u62 62),Z3618⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),(R Z2589 u122 122),Z3859⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1875 37),(R u121 Z2937 121),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,(R u101 Z1934 101),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z183,Z4105,Z183,Z183⟩,(R u85 Z1111 85),(R (R Z2140 u44 44) u58 58),Z3460⟩,⟨Z491,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2377,Z3680⟩,⟨Z622,Z1755,Z2687,Z3899⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z983 u91 91),(R u101 Z1985 101),Z3199⟩,⟨⟨Z305,Z4128,Z305,Z305⟩,(R u32 Z1187 32),(R (R Z2196 u47 47) u59 59),Z3512⟩,⟨Z512,(R u85 Z1493 85),Z2464,Z3756⟩,⟨Z691,Z1798,(R u56 Z2769 56),Z3921⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4032 u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1035,(R u56 Z2025 56),Z3317⟩,⟨⟨(R u65 Z434 65),(R Z4165 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R u101 Z2317 101),Z3575⟩,⟨Z534,(R Z1548 u96 96),(R u121 (R u115 Z2516 115) 121),Z3826⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z1844 u44 44) u52 52),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3942⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,(R u85 Z1069 85),(R u57 Z2067 57),Z3357⟩,⟨Z470,Z1316,Z2356,Z3644⟩,⟨Z594,(R u101 (R u65 Z1704 65) 101),(R u115 Z2626 115),Z3863⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),(R u121 Z2941 121),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3992,Z35,Z35⟩,Z930,(R u101 Z1939 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z187,Z4111,Z187,Z187⟩,(R u21 Z1130 21),Z2152,Z3488⟩,⟨Z497,Z1440,(R (R Z2431 u79 79) u127 127),Z3713⟩,⟨Z663,Z1759,(R Z2699 u120 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4014 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,Z995,(R u101 Z1995 101),(R Z3206 u122 122)⟩,⟨⟨Z359,Z4135,Z359,Z359⟩,(R u32 Z1193 32),(R Z2218 u108 108),Z3521⟩,⟨(R u27 Z518 27),(R u32 Z1511 32),Z2471,Z3761⟩,⟨Z707,(R u115 Z1808 115),(R Z2802 u120 120),Z3927⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,(R u56 Z2031 56),Z3322⟩,⟨(R u65 Z446 65),(R u57 (R u27 Z1251 27) 57),Z2329,Z3591⟩,⟨(R (R Z561 u79 79) u91 91),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3830⟩,⟨Z818,Z1860,(R u57 Z2924 57),Z3948⟩⟩,⟨⟨⟨Z162,Z4087,Z162,Z162⟩,(R u21 Z1078 21),(R u57 Z2080 57),Z3399⟩,⟨Z474,Z1328,Z2362,Z3652⟩,⟨Z603,Z1726,(R u115 Z2641 115),Z3875⟩,⟨Z896,(R u101 Z1894 101),(R (R u121 Z2945 121) u122 122),(R Z3969 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
