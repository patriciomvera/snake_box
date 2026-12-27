import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2079850 : Store4 := (node (node (node (node (node (lf 548871) (lf 3959857203) (lf 123709890961617) (lf 15772221512)) (node (lf 6493974569610265067656) (lf 106115557187765) (lf 132507057660081) (lf 6493974569610265067656)) (node (lf 14698373275) (lf 118211393167559) (lf 3244331) (lf 14698373275)) (node (lf 1035923583082487942) (lf 123709085573321) (lf 117659019165736) (lf 1035923583082487942))) (node (node (lf 9463472261) (lf 103915996881045) (lf 1099004218327990436) (lf 126458870415456)) (node (lf 46730922074131) (lf 12953575607) (lf 2023603) (lf 46730922074131)) (node (lf 4362346513) (lf 114912455614661) (lf 3252619) (lf 4362346513)) (node (lf 1532079) (lf 5704933395) (lf 12080472116) (lf 1532079))) (node (node (lf 11208302727) (lf 135802102669479) (lf 925797) (lf 11208302727)) (node (lf 10256777027746147745798) (lf 869299194305118384) (lf 2023607) (lf 10256777027746147745798)) (node (lf 319523) (lf 1925325) (lf 98966247473176) (lf 319523)) (node (lf 3288719399) (lf 1108004270019068054) (lf 13087801408) (lf 3288719399))) (node (node (lf 110511187370119) (lf 101716973658265) (lf 16175177901) (lf 110511187370119)) (node (lf 118209782145159) (lf 55531042054213) (lf 3162371) (lf 118209782145159)) (node (lf 1026919682631049348) (lf 15906480269) (lf 548899) (lf 1026919682631049348)) (node (lf 62126769446929) (lf 120960977617050) (lf 15033172035) (lf 62126769446929)))) (node (node (node (lf 1597573) (lf 12282405043) (lf 123709823778976) (lf 15301640276)) (node (lf 7674638256168252833928) (lf 12953559221) (lf 1085498367919390896) (lf 7674638256168252833928)) (node (lf 6241624085) (lf 127007083520135) (lf 3277119) (lf 6241624085)) (node (lf 2751782949) (lf 123709085573265) (lf 11275165736) (lf 2751782949))) (node (node (lf 10000375941) (lf 9002857885867424759956) (lf 1108016365720846534) (lf 126459138850916)) (node (lf 46732801155093) (lf 1564859) (lf 1108019663920054450) (lf 46732801155093)) (node (lf 53330676293657) (lf 119310502109321) (lf 83572547584016) (lf 53330676293657)) (node (lf 1417261) (lf 14698569875) (lf 12214362166) (lf 1417261))) (node (node (lf 13355901063) (lf 9076653869361651925142) (lf 925769) (lf 13355901063)) (node (lf 10268893319) (lf 869298094524989600) (lf 1702428286225432634) (lf 10268893319)) (node (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 13087473688) (lf 88255274378863047984037892)) (node (lf 12819243183) (lf 123709622509769) (lf 123158187999296) (lf 12819243183))) (node (node (lf 92919001391241) (lf 4228358203) (lf 8855504637150434525356) (lf 92919001391241)) (node (lf 13745371906056) (lf 97926681079912863791333380) (lf 3293443) (lf 13745371906056)) (node (lf 56628540137479) (lf 14027448519) (lf 14362001443) (lf 56628540137479)) (node (lf 106114751783057) (lf 6510321749) (lf 15435874371) (lf 106114751783057)))) (node (node (node (lf 106662426886276) (lf 12282388627) (lf 1053968771944571074) (lf 16107044948)) (node (lf 14161191059) (lf 1564735) (lf 679987) (lf 14161191059)) (node (lf 12819112087) (lf 8486466157489772093634) (lf 3244363) (lf 12819112087)) (node (lf 828759099802173604) (lf 132506252353741) (lf 12080144436) (lf 828759099802173604))) (node (node (lf 13221798021) (lf 1499191) (lf 9076870067985174806694) (lf 15435915366)) (node (lf 98966046916740) (lf 1581121) (lf 2023543) (lf 98966046916740)) (node (lf 15100813465) (lf 972891882211819656) (lf 9664364560) (lf 15100813465)) (node (lf 12685025453) (lf 46734747664404) (lf 117659958689846) (lf 12685025453))) (node (node (lf 22541666164743) (lf 106115288719541) (lf 1007723) (lf 22541666164743)) (node (lf 118207768879239) (lf 680003) (lf 16376365244) (lf 118207768879239)) (node (lf 99517145063557) (lf 14832771277) (lf 125354526933016) (lf 99517145063557)) (node (lf 12819226767) (lf 123159866687688) (lf 15772155968) (lf 12819226767))) (node (node (lf 7379454313395251101828) (lf 12550824091) (lf 16175194287) (lf 7379454313395251101828)) (node (lf 119307817394325) (lf 125907840311429) (lf 3227927) (lf 119307817394325)) (node (lf 100616656707719) (lf 13893165199) (lf 16107044899) (lf 100616656707719)) (node (lf 132503030833321) (lf 123160135155916) (lf 1597547) (lf 132503030833321)))) (node (node (node (lf 4630585349) (lf 32988906012708) (lf 134705543946405) (lf 14362173526)) (node (lf 14161240211) (lf 106115691405495) (lf 2007251) (lf 14161240211)) (node (lf 1318945) (lf 1646665) (lf 3293535) (lf 1318945)) (node (lf 828759099802157192) (lf 8855378520966094717072) (lf 117659824472116) (lf 828759099802157192))) (node (node (lf 4764803079) (lf 531458844581576726) (lf 925799) (lf 16108052592)) (node (lf 47832447000599) (lf 35738154827808) (lf 7986798647) (lf 47832447000599)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 126453501706256) (lf 106113677861009)) (node (lf 11611185293) (lf 531476438915366934) (lf 12214689846) (lf 11611185293))) (node (node (lf 40133852274697) (lf 106115288719513) (lf 16175177957) (lf 40133852274697)) (node (lf 118209782145171) (lf 1728707) (lf 16510730430) (lf 118209782145171)) (node (lf 125906229502117) (lf 15906480325) (lf 11274616867) (lf 125906229502117)) (node (lf 62126769446959) (lf 6376104027) (lf 688195) (lf 62126769446959))) (node (node (lf 13892722831) (lf 35738221977645) (lf 8855513644349823500462) (lf 13892722831)) (node (lf 7969822186296669536392) (lf 1630279) (lf 3211559) (lf 7969822186296669536392)) (node (lf 127005338427527) (lf 62128917192781) (lf 11274838056) (lf 127005338427527)) (node (lf 132504104607913) (lf 1843297) (lf 117661166649416) (lf 132504104607913))))) (node (node (node (node (lf 548883) (lf 3557187603) (lf 123709823844560) (lf 131954818023496)) (node (lf 7674566190327676371080) (lf 12953559227) (lf 132507124990160) (lf 7674566190327676371080)) (node (lf 119859250946194) (lf 127007486189767) (lf 3260715) (lf 119859250946194)) (node (lf 1035927981531652230) (lf 132505178595529) (lf 123156577386536) (lf 1035927981531652230))) (node (node (lf 10000343173) (lf 134702322458773) (lf 9003074083391570215076) (lf 15033262176)) (node (lf 3556974613) (lf 12953575599) (lf 1859795) (lf 3556974613)) (node (lf 6509830161) (lf 110514274869385) (lf 3187075) (lf 6509830161)) (node (lf 1925295) (lf 5839151123) (lf 15772057652) (lf 1925295))) (node (node (lf 13355786375) (lf 105015642742935) (lf 7584129097) (lf 13355786375)) (node (lf 10268893331) (lf 869299194305118368) (lf 16577781975) (lf 10268893331)) (node (lf 417827) (lf 1695939) (lf 100065759117336) (lf 417827)) (node (lf 4228259887) (lf 9076770979996205891734) (lf 109964048269376) (lf 4228259887))) (node (node (lf 110512261111943) (lf 106115288604825) (lf 132507057627309) (lf 110512261111943)) (node (lf 1253401) (lf 46734143692805) (lf 3187075) (lf 1253401)) (node (lf 1368103) (lf 1695823) (lf 1597475) (lf 1368103)) (node (lf 106114751783081) (lf 1810525) (lf 15033983072) (lf 106114751783081)))) (node (node (node (lf 1204359) (lf 12550840499) (lf 123709555343520) (lf 15435874388)) (node (lf 3025491222364862709779) (lf 12953559213) (lf 132507124760752) (lf 3025491222364862709779)) (node (lf 10805797015) (lf 127008023109831) (lf 3178821) (lf 10805797015)) (node (lf 3288670245) (lf 123709085556937) (lf 15771959336) (lf 3288670245))) (node (node (lf 13221601413) (lf 9002839869819446395028) (lf 1108016365720846502) (lf 15301697636)) (node (lf 5704687637) (lf 12819292335) (lf 2007269) (lf 5704687637)) (node (lf 53330676293649) (lf 972891882211819716) (lf 92368640737296) (lf 53330676293649)) (node (lf 3288703013) (lf 981902380672499858) (lf 13087719478) (lf 3288703013))) (node (node (lf 13356032135) (lf 9076626847213796245654) (lf 925737) (lf 13356032135)) (node (lf 12282175639) (lf 1597507) (lf 15906611389) (lf 12282175639)) (node (lf 99517413531813) (lf 5436448837) (lf 10201235480) (lf 99517413531813)) (node (lf 16040468655) (lf 123709622509721) (lf 125357211287616) (lf 16040468655))) (node (node (lf 110511187435657) (lf 12819341499) (lf 16175194343) (lf 110511187435657)) (node (lf 17593863946248) (lf 125907840344261) (lf 3326211) (lf 17593863946248)) (node (lf 88859811084653856798556166) (lf 16040730831) (lf 15301640227) (lf 88859811084653856798556166)) (node (lf 132504104607919) (lf 6510321741) (lf 15436636262) (lf 132504104607919)))) (node (node (node (lf 1089541) (lf 12550824083) (lf 1876069) (lf 123159664394326)) (node (lf 10403111059) (lf 35738356244535) (lf 549504032302579762) (lf 10403111059)) (node (lf 87971266216078) (lf 7896134315035445444742) (lf 3293515) (lf 87971266216078)) (node (lf 792726454291169416) (lf 123709085556881) (lf 13087703092) (lf 792726454291169416))) (node (node (lf 1105927) (lf 34638307680279) (lf 7584145509) (lf 15772467302)) (node (lf 1237015) (lf 35738289143856) (lf 974951) (lf 1237015)) (node (lf 12953329809) (lf 972891882211803272) (lf 117657408552976) (lf 12953329809)) (node (lf 11879686285) (lf 50583239688212) (lf 123157516910646) (lf 11879686285))) (node (node (lf 40133852209159) (lf 101717107974313) (lf 1941739) (lf 40133852209159)) (node (lf 118209782161559) (lf 811075) (lf 15839494332) (lf 118209782161559)) (node (lf 125906229469349) (lf 15906513101) (lf 126454038577176) (lf 125906229469349)) (node (lf 16040583343) (lf 119311374549144) (lf 131954281152576) (lf 16040583343))) (node (node (lf 112161729912964) (lf 855787295844221082) (lf 132507191861423) (lf 112161729912964)) (node (lf 6789122479188201341064) (lf 918844288368394372) (lf 3326231) (lf 6789122479188201341064)) (node (lf 127005875314855) (lf 1071971074416623758) (lf 98967321215016) (lf 127005875314855)) (node (lf 106114751766673) (lf 53332690034775) (lf 16107044931) (lf 106114751766673)))) (node (node (node (lf 2483200005) (lf 32988906012692) (lf 1099008066820260036) (lf 15772336214)) (node (lf 7748434236364146507923) (lf 12953575611) (lf 2007219) (lf 7748434236364146507923)) (node (lf 2214797329) (lf 40136939708425) (lf 3318163) (lf 2214797329)) (node (lf 10994736881380318609442) (lf 1728595) (lf 123157382692916) (lf 10994736881380318609442))) (node (node (lf 2617434119) (lf 531454995955236886) (lf 7584145481) (lf 2617434119)) (node (lf 47832446984211) (lf 106115691421881) (lf 7986667575) (lf 47832446984211)) (node (lf 123708011454617) (lf 1695949) (lf 15771762704) (lf 123708011454617)) (node (lf 15906218149) (lf 531472590289027094) (lf 15772074038) (lf 15906218149))) (node (node (lf 79791760605864921497911300) (lf 101717107875993) (lf 132507057823949) (lf 79791760605864921497911300)) (node (lf 12282159239) (lf 1859779) (lf 2015422) (lf 12282159239)) (node (lf 125906229436549) (lf 13758931085) (lf 12080021539) (lf 125906229436549)) (node (lf 62126769446957) (lf 6376087635) (lf 1597524) (lf 62126769446957))) (node (node (lf 11745222791) (lf 4362575925) (lf 1974385) (lf 11745222791)) (node (lf 7969822190145161576584) (lf 56630687899719) (lf 3309863) (lf 7969822190145161576584)) (node (lf 127005875298439) (lf 62128917192777) (lf 13087604776) (lf 127005875298439)) (node (lf 132503030800529) (lf 53332622934048) (lf 123158724870216) (lf 132503030800529))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959873587) (lf 1013430876934635680) (lf 14362001492)) (node (lf 7674638256168252850316) (lf 12685107381) (lf 132507124990128) (lf 7674638256168252850316)) (node (lf 6241624091) (lf 127008023060679) (lf 3309867) (lf 6241624091)) (node (lf 1384489) (lf 114912858284177) (lf 125355600674856) (lf 1384489))) (node (node (lf 11074084997) (lf 6936804533563976614036) (lf 1099008066820014244) (lf 15772418144)) (node (lf 5704458261) (lf 1581247) (lf 1859763) (lf 5704458261)) (node (lf 6510092321) (lf 119311039013063) (lf 3219847) (lf 6510092321)) (node (lf 1925307) (lf 14698602707) (lf 131953475846196) (lf 1925307))) (node (node (lf 13355835527) (lf 7010591510958326464662) (lf 827465) (lf 13355835527)) (node (lf 100615582834835) (lf 869299194305052832) (lf 16577781943) (lf 100615582834835)) (node (lf 1351717) (lf 1794255) (lf 105563317338136) (lf 1351717)) (node (lf 4228243495) (lf 1108004270018969750) (lf 12885590080) (lf 4228243495))) (node (node (lf 92919001325701) (lf 864792845495992472) (lf 15906676941) (lf 92919001325701)) (node (lf 18143619768329) (lf 55531042086981) (lf 3227907) (lf 18143619768329)) (node (lf 30239321546759) (lf 6376005711) (lf 13422362659) (lf 30239321546759)) (node (lf 97318524493969) (lf 6510321755) (lf 15301640259) (lf 97318524493969)))) (node (node (node (lf 1597575) (lf 12148170899) (lf 1013430876934635680) (lf 876628)) (node (lf 10134659219) (lf 12685058221) (lf 132506990543024) (lf 10134659219)) (node (lf 10805797007) (lf 118211393151111) (lf 3227973) (lf 10805797007)) (node (lf 101716168319113) (lf 132505178579145) (lf 131952670539816) (lf 101716168319113))) (node (node (lf 11074183301) (lf 9002857884217955877012) (lf 1108012517094375590) (lf 15772450916)) (node (lf 99516071190675) (lf 1564855) (lf 2007221) (lf 99516071190675)) (node (lf 10805780625) (lf 7969930299079227113608) (lf 98965710602256) (lf 10805780625)) (node (lf 4094009381) (lf 50583239802948) (lf 109963377180726) (lf 4094009381))) (node (node (lf 7305658333200028598407) (lf 9076653869361651826838) (lf 598057) (lf 7305658333200028598407)) (node (lf 14429659287) (lf 565315) (lf 16376496348) (lf 14429659287)) (node (lf 95119098552453) (lf 6241755205) (lf 117657945423896) (lf 95119098552453)) (node (lf 12819226791) (lf 119311441666201) (lf 126456722931776) (lf 12819226791))) (node (node (lf 110512261177481) (lf 12685107355) (lf 132507192058031) (lf 110512261177481)) (node (lf 17593863929864) (lf 112713432342661) (lf 3350935) (lf 17593863929864)) (node (lf 100617059377319) (lf 14027448463) (lf 15435874339) (lf 100617059377319)) (node (lf 106114751766697) (lf 15101305051) (lf 876611) (lf 106114751766697)))) (node (node (node (lf 1409359877) (lf 837769598330101906) (lf 6778560549) (lf 125358687682646)) (node (lf 14161207443) (lf 35738356211759) (lf 2023669) (lf 14161207443)) (node (lf 104464343318678) (lf 8486430125394151096454) (lf 3342667) (lf 104464343318678)) (node (lf 828755251310133384) (lf 132506252353737) (lf 109963242962996) (lf 828755251310133384))) (node (node (lf 1543577607) (lf 279253416822489110) (lf 843877) (lf 131956831289446)) (node (lf 30238247673875) (lf 35738289143840) (lf 974935) (lf 30238247673875)) (node (lf 15100813457) (lf 647235) (lf 123154966773776) (lf 15100813457)) (node (lf 15906250925) (lf 1761367) (lf 125356540198966) (lf 15906250925))) (node (node (lf 22541666164741) (lf 101717107974297) (lf 1958123) (lf 22541666164741)) (node (lf 12282159251) (lf 1614019) (lf 134156258083004) (lf 12282159251)) (node (lf 125905424130181) (lf 14027432077) (lf 15771828248) (lf 125905424130181)) (node (lf 8781505959783715618958) (lf 123159866572952) (lf 13422362691) (lf 8781505959783715618958))) (node (node (lf 9731956871) (lf 1548349) (lf 16040911055) (lf 9731956871)) (node (lf 7969714099905612644488) (lf 1026930679425286276) (lf 3178789) (lf 7969714099905612644488)) (node (lf 127004935774343) (lf 1712209) (lf 100066832859176) (lf 127004935774343)) (node (lf 132504104607917) (lf 53332690001999) (lf 16107724912) (lf 132504104607917)))) (node (node (node (lf 4630683653) (lf 29140413874196) (lf 1099008066820260004) (lf 131955757547606)) (node (lf 1220629) (lf 106115691372719) (lf 2023651) (lf 1220629)) (node (lf 4362346521) (lf 44535120453641) (lf 3342687) (lf 4362346521)) (node (lf 1433773) (lf 5839167571) (lf 125356405981236) (lf 1433773))) (node (node (lf 4765048839) (lf 531458844581478422) (lf 843849) (lf 4765048839)) (node (lf 47832446984199) (lf 106115691421873) (lf 2023655) (lf 47832446984199)) (node (lf 123708011454609) (lf 1679555) (lf 10200834072) (lf 123708011454609)) (node (lf 15906349229) (lf 1108004270019068102) (lf 131953610063926) (lf 15906349229))) (node (node (lf 84122371432583) (lf 106115288703145) (lf 132507057823917) (lf 84122371432583)) (node (lf 14429642887) (lf 1613893) (lf 1949886) (lf 14429642887)) (node (lf 810742502202318980) (lf 15906611405) (lf 12214255651) (lf 810742502202318980)) (node (lf 35737416572945) (lf 14832853147) (lf 14362001475) (lf 35737416572945))) (node (node (lf 13892706439) (lf 4362575917) (lf 132507192107217) (lf 13892706439)) (node (lf 7969822190145161560200) (lf 56630687883271) (lf 3162411) (lf 7969822190145161560200)) (node (lf 819750800968704134) (lf 53331750363153) (lf 109962437656616) (lf 819750800968704134)) (node (lf 1466419) (lf 53332622835744) (lf 125357748158536) (lf 1466419))))) (node (node (node (node (lf 1106053) (lf 3691405331) (lf 123709823844512) (lf 15033172052)) (node (lf 7674638256168252850312) (lf 106115557138605) (lf 1085498367919390896) (lf 7674638256168252850312)) (node (lf 6241394709) (lf 118210990497927) (lf 3326251) (lf 6241394709)) (node (lf 22542605918217) (lf 132506252353743) (lf 126455112319016) (lf 22542605918217))) (node (node (lf 13221568645) (lf 9002857885867424759972) (lf 1892455) (lf 131956428636256)) (node (lf 46730922074117) (lf 12819325111) (lf 1728691) (lf 46730922074117)) (node (lf 35736342700049) (lf 114912455598217) (lf 3309947) (lf 35736342700049)) (node (lf 128655344124076) (lf 14430134419) (lf 105565330604086) (lf 128655344124076))) (node (node (lf 11208417415) (lf 9076653869361651925158) (lf 827433) (lf 11208417415)) (node (lf 118207768879251) (lf 869299194036617376) (lf 16577650871) (lf 118207768879251)) (node (lf 55528894308389) (lf 1794243) (lf 10201096216) (lf 55528894308389)) (node (lf 11879702695) (lf 1108003719927611542) (lf 117660629778496) (lf 11879702695))) (node (node (lf 110511187370117) (lf 833265998702641304) (lf 15906676909) (lf 110511187370117)) (node (lf 17593863946260) (lf 55531042021381) (lf 3252619) (lf 17593863946260)) (node (lf 56628540153895) (lf 6375989319) (lf 688163) (lf 56628540153895)) (node (lf 132503030849705) (lf 53332555767885) (lf 15302418532) (lf 132503030849705)))) (node (node (node (lf 1597587) (lf 12550856883) (lf 15504023779) (lf 1925204)) (node (lf 10403094675) (lf 864795044787683500) (lf 974899) (lf 10403094675)) (node (lf 12819112091) (lf 127008023044231) (lf 3342663) (lf 12819112091)) (node (lf 6789194545579406164104) (lf 114912724066449) (lf 105565196386356) (lf 6789194545579406164104))) (node (node (lf 13221666949) (lf 9002857885867424645268) (lf 1108016365720617126) (lf 131956697071716)) (node (lf 99516071190661) (lf 1564847) (lf 16443547829) (lf 99516071190661)) (node (lf 12953329817) (lf 972888033719779464) (lf 9664225296) (lf 12953329817)) (node (lf 11879686309) (lf 50583239802900) (lf 12214501430) (lf 11879686309))) (node (node (lf 1122313) (lf 9076653868811560468630) (lf 876643) (lf 1122313)) (node (lf 100615582834823) (lf 581699) (lf 16376496316) (lf 100615582834823)) (node (lf 125905692598437) (lf 14027432133) (lf 123155503644696) (lf 125905692598437)) (node (lf 16040452263) (lf 123709622395033) (lf 12885778496) (lf 16040452263))) (node (node (lf 110512261243017) (lf 12819325083) (lf 16175194319) (lf 110512261243017)) (node (lf 88520954929301) (lf 125907571875973) (lf 3227913) (lf 88520954929301)) (node (lf 127005338443943) (lf 16040714439) (lf 1925155) (lf 127005338443943)) (node (lf 97318390276241) (lf 15101305037) (lf 1925187) (lf 97318390276241)))) (node (node (node (lf 2483101701) (lf 1482805) (lf 130307497435301) (lf 126458199326806)) (node (lf 12013756563) (lf 1432179870104240174) (lf 2007267) (lf 12013756563)) (node (lf 104464343285902) (lf 8486466157489704943750) (lf 3244383) (lf 104464343285902)) (node (lf 828759099802173576) (lf 132505178546321) (lf 12080283700) (lf 828759099802173576))) (node (node (lf 2617319431) (lf 531458844581576742) (lf 6913040425) (lf 16107044971)) (node (lf 30238247673863) (lf 35738289045536) (lf 974903) (lf 30238247673863)) (node (lf 15101075617) (lf 745539) (lf 125353990062096) (lf 15101075617)) (node (lf 12684992677) (lf 531476438915366982) (lf 126456051843126) (lf 12684992677))) (node (node (lf 22541666230281) (lf 106115288719529) (lf 1925347) (lf 22541666230281)) (node (lf 14429642899) (lf 1630403) (lf 2015470) (lf 14429642899)) (node (lf 99517413499013) (lf 14832738501) (lf 131951596797976) (lf 99517413499013)) (node (lf 1450033) (lf 1794139) (lf 13423370312) (lf 1450033))) (node (node (lf 113809185431687) (lf 4362575931) (lf 16040911023) (lf 113809185431687)) (node (lf 7969822190145161576596) (lf 1026932878448541828) (lf 3162407) (lf 7969822190145161576596)) (node (lf 127005875364007) (lf 62128917192783) (lf 105564391079976) (lf 127005875364007)) (node (lf 106114751733905) (lf 1576312652513886286) (lf 13422461000) (lf 106114751733905)))) (node (node (node (lf 4630814725) (lf 32988905898004) (lf 1062975421309026468) (lf 125359358771296)) (node (lf 1677893651) (lf 12953575607) (lf 2023635) (lf 1677893651)) (node (lf 6509830169) (lf 360328107062231048) (lf 3285391) (lf 6509830169)) (node (lf 1532077) (lf 6107603027) (lf 126455917625396) (lf 1532077))) (node (node (lf 10134560903) (lf 105015777091751) (lf 843817) (lf 10134560903)) (node (lf 10256632912558071889926) (lf 106115691389105) (lf 2023639) (lf 10256632912558071889926)) (node (lf 303139) (lf 1794253) (lf 92369177608216) (lf 303139)) (node (lf 15906218125) (lf 972895731106496662) (lf 12885450816) (lf 15906218125))) (node (node (lf 92919001325703) (lf 106115288703129) (lf 16175177933) (lf 92919001325703)) (node (lf 14429905047) (lf 46734412161093) (lf 16510730430) (lf 14429905047)) (node (lf 1026915284316102788) (lf 14832738445) (lf 12885426211) (lf 1026915284316102788)) (node (lf 62126769446953) (lf 14698569883) (lf 14362894422) (lf 62126769446953))) (node (node (lf 927837190414786694) (lf 4094074925) (lf 132507192107185) (lf 927837190414786694)) (node (lf 14698111123) (lf 98531217785703672605851654) (lf 3195179) (lf 14698111123)) (node (lf 1035927981531660455) (lf 62128917192721) (lf 11274977320) (lf 1035927981531660455)) (node (lf 3691421747) (lf 53332488618016) (lf 126457259802696) (lf 3691421747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16f2264c4510991 0x93231dc5b70872 0x8ba122c2450942 0x922112c2250936) (w 0xe741dc424d8412 0xa6c15181a68773 0x7fc054821a8537 0x18fe25f83bc8c7b)) (q (w 0x1092320c0a901cd 0x39a20fc41f092e 0x127c26b44258172 0x19160ff82388c87) (w 0x42323c4bf0781 0xf12061c0c30192 0xc041dfc3bf093e 0x1926051821a878b))) (q (q (w 0x192e0e6823f0305 0x19362d284590b39 0x15da327c13101f5 0x1342328c26104be) (w 0x12b426846538512 0x69a32bc2890cab 0xf3c2fb4659855e 0xf34309465b8c0e)) (q (w 0xf3c2fc465d8bf6 0x136a32ec65d0796 0xab4122465f854a 0x130415682488cc3) (w 0x199622c841a8cc7 0x199e2bb825b0b4d 0x199c12c82630ae9 0x14fc12b85448ccf)))) (q (q (q (w 0x10b2333c6670a86 0xc141e14669860a 0x14fc12e85448cd7 0x18b40d3466d8ca2) (w 0xefa337c14b02a6 0x10d430f4671860e 0x19d60f681a68ce7 0x134a33bc1ff0439)) (q (w 0x98c2b9467988b2 0x165a328c6510b1e 0x11c40d3467b895a 0x19fe0fc82c08cfb) (w 0x1212340c3070021 0x1a1622c868388e2 0x1a1e09782a5058d 0x141a344c27509a1))) (q (q (w 0x922283c19b09da 0x5c4122468b8982 0xa6c160468d853e 0xcc2347c2890296) (w 0x145a348c32f069e 0x13ca278c4f10a42 0x6bc0d344f389da 0x1a4e22f84d28a2f)) (q (w 0x154234ac39d0761 0x91234bc5570882 0xa9c0d3469982da 0x1a0616b86808d37) (w 0x1a76309813b0b8d 0x1a7e0a981f90331 0x100a350c4590905 0x12441d846a387de))))) (q (q (q (q (w 0x1416282819a8d4b 0x30a353c1310815 0x3d2061c0cd0bbe 0x78415c46a980d6) (w 0x2cc04e80f88d57 0x1abe248821a8d5b 0x1404358c52109c9 0xa340d34501800a)) (q (w 0x1ac428846b3850a 0x862358c339000a 0x1484288421983fe 0x1ade232841a8d6b) (w 0x12a2232c4650839 0x7fc11b46b98426 0x13ae27684ea8d77 0x69a276c20f0951))) (q (q (w 0x2ac1d746bd841e 0x872360c3e90d7f 0x12ec1db46c3828a 0xdd41ff46c5873a) (w 0x139c27280048d8f 0x139e1d284a889cb 0x922364c0b301cd 0x89a365c1770d7a)) (q (w 0xdf429646cd8412 0x1b3e0b781a686fb 0x66a368c0a90ced 0xb7421045018a02) (w 0x144419c46d3828a 0x1b5614081a68a23 0x87236bc3a70d71 0x25c10a46d98152)))) (q (q (q (w 0x856233841c812f 0x1236dc2dd0761 0xeba270c4e309c2 0xfa41fd44e387d2) (w 0x1b7e05c83ba8dbb 0xea425446e18976 0x8f424782348dc7 0x8f60ff823a846b)) (q (w 0x137a247c2ad09bd 0x5cc2bb46e58552 0x1a404346e78b4e 0x1bae25d83ba8dd3) (w 0x86a376c39d0d81 0x23c08946ef8156 0x1bce04e83ae8de3 0x1ba236ac2870da9))) (q (q (w 0x7a436a46e983f6 0xa6a0f4c2c70586 0xa2426782c308ce 0xb240f9829a8deb) (w 0x6d426746f78586 0x1bee23b81a68df3 0xf0a37ec3a50779 0x1bfe26380d9074e)) (q (w 0x89a380c2a109b5 0x57e0cf820b02be 0x1c0e024804b0495 0x602382c40f0855) (w 0x92c1248703039a 0x1032381c0d30786 0x3da383c3ef0716 0xb22384c0fb0046)))))) (q (q (q (q (q (w 0xa8c14d86d503e6 0xf8c26841e983d2 0xa8412341f3875a 0x10fc2ff470b8982) (w 0x1164267470d889a 0x145e0e485168e1f 0xb24114822f0416 0x1c4625a83b8845f)) (q (w 0x89a389c0270841 0x10b238ac497094a 0x12941154717897a 0xe542454497892e) (w 0xd861b080728e33 0x18ba275c4eb0009 0x1a6a38dc44b088e 0x56c115469b8556))) (q (q (w 0x734125471d895e 0x93238fc209049a 0xdca390c4c10d36 0x130426c437380f2) (w 0xa2c14181a68e47 0x1c940e584d88e4b 0x1ca60da841c8e4f 0xba419c86b50a19)) (q (w 0x113422586028a1b 0x82406586628d6b 0x1b9432c84da8e57 0x136a32cc4bd08d6) (w 0x133a154c1a70552 0xa24161822f08a6 0xc5e16b8316845f 0xc4223cc45508f1)))) (q (q (q (w 0xb5c18a431185ae 0x104616d8410862b 0xeaa189c2d70625 0xb5417b43ab85b2) (w 0xbce16a82f285ef 0xf1217ac2d505e9 0x114c23443c58792 0x25e138809688d3)) (q (w 0x5aa138c2550e55 0xb34174416b8282 0xbfe16782fe85d3 0x1a320a4c13f0291) (w 0x12ac232468d81b6 0x856255821488cb 0x1b2a372c28d0df1 0x4cc37b46cb898a))) (q (q (w 0x1bd625586f48def 0x66a002c4e90009 0x13fc0cd44e989fa 0x66e281819a89fb) (w 0xce227fc5130671 0x149c26443398a2a 0x13de29184f68993 0x13f2274c52309d1)) (q (w 0x148427744fd8a4a 0x66e28f819a89df 0x12281c51b0a31 0x146c27f40058a36) (w 0xd0e1a1801089ff 0x4216cc2d90021 0x158c00842d585aa 0x14562f880108a27))))) (q (q (q (q (w 0x42165c2cb0021 0xb6c00842d785ae 0xcf619e801085b7 0x421a3c3470021) (w 0x179c00845198af6 0x147e2eb80108a37 0x42290c5db0021 0x17d400845238b82)) (q (w 0x149e2ef80108a4b 0x422b1c5ab0021 0x1524008457b8bd6 0x16ae2f180108a93) (w 0xd22008c5930021 0x241a4400f801e 0x3600683488013 0x1b921a4c2570d19))) (q (q (w 0x1b2c1224593895a 0xaf615e87268b83 0x1c0a2ebc25d0d1d 0x111c2fe45db898e) (w 0x80428045df889a 0x31416a42018406 0x13142164203819e 0x1164266450182e6)) (q (w 0x6f426845e38956 0x7fc10d45e788d2 0x17c634d868a8bd7 0xec22fac27b0571) (w 0x78415b468d8156 0x8240a8822a8d1f 0x11042ce46cb895a 0x11042de46e58b4a)))) (q (q (q (w 0x11242fe46f98b6a 0x11142fb47038882 0x110430847278c12 0x110431a472b8c12) (w 0x179c266472d886a 0x1654222859c8bcf 0x12f423584d88e5f 0x1cce0b9842a8e63)) (q (w 0xb1a39ac4bf0cbd 0xaf639282bd0546 0xb0a39bc29d058d 0xb411342bd857a) (w 0x57e0af820b005b 0xb0c2c981c9034e 0x1ac239cc22f0592 0x3b2358c3a1073e))) (q (q (w 0xde41ff473b814a 0xd740dd84688e7b 0x1a96352821a8e7f 0x1ce614484ad0e71) (w 0x57e105815f0451 0x1d061bb83790671 0xec23a1c1df0571 0x1d1616882cd014a)) (q (w 0x81e05a82070471 0x94406f829f0491 0xec23a3c4c70412 0x4643644749813a) (w 0x1d3625f84da8e97 0x944366474f8522 0xf9e1f3873c8ea3 0x24006800f0a45))))))) (q (q (q (q (q (q (w 0x1d4e1f183ae8e7b 0x19c23aac3e907fd 0x294073475781ba 0xa5c0cd85088eb3) (w 0xb341d6419b84d2 0x15c39d429785a2 0x1426156874c80af 0x130c39dc46b09ad)) (q (w 0x1d7615684da8eb7 0x1d7e22a81cf0d65 0x7060e181c10469 0xebc1d982e50d61) (w 0x14242d342e5852e 0x12b414486cc8ec3 0xe5c243476384a2 0x1d9e18284288ecb))) (q (q (w 0xc416a476988d6 0x61e0c3823a8ed7 0x135a39ec5d10e79 0x1184267476d88de) (w 0x1dc6256828d0edf 0x18523b9c00f05ad 0x13043804775888e 0x2400685268e03)) (q (w 0x136a3bbc61b001e 0x136a3bcc7710d36 0xc14198477b8536 0x135c0e982a88efb) (w 0x136a3bfc7710e9a 0xdbc26f4781855e 0x4ce09981e88f07 0x7a60fa81eb034d)))) (q (q (q (w 0x10b23c2c7710535 0x1dca3c3c3c70946 0xcca3b9c301060e 0xc141df478985da) (w 0x1a4417b832e8f17 0x104622b84108f1b 0xcae19880270655 0x11e2016c02d0451)) (q (w 0x1d3426b878f83a6 0xc1c07083be8f23 0x1e561d382d88f27 0x11c43cbc2af09b1) (w 0x7060e082b68f33 0x176218ec31d01d5 0x84042479b852e 0x11ac2434021810e))) (q (q (w 0x1e7e0b682468f3b 0x1b723b4c4bf0ed1 0xe0420547a1824a 0x44c0e8807e8f47) (w 0x1ca03fc381022a 0x21c0d9802906be 0x18428c41158106 0x19c05780fc83a3)) (q (w 0x8be256822e8f4b 0x3ec058800b00e1 0xaf2384c70901ee 0xf0215ec2a10982) (w 0x12323d3c3cb019a 0x34c1e0445b88b6 0x1614220858c8f53 0xb0423f84ce8f57))))) (q (q (q (q (w 0x11fe26c84710e4a 0x3ea3d6c06105b1 0x1ebe02e812d0192 0x1ec62be843d0b0d) (w 0xba6270850b05d1 0x11fa285c40f0839 0xe54205447f8f0a 0xeba3dac3c90f67)) (q (w 0x8da1ecc3d907b6 0x1b7a1edc1410286 0x1ede25a82d1059e 0x1ee60ff84b70471) (w 0x894114820d0ed5 0x1ef605180e68f77 0xeca3dfc12901cd 0x1f0e05287c187d2))) (q (q (w 0xb443e2c6c10bb1 0x1f1c32985908f8f 0xb441d8465387ba 0x16443e3c0ab059a) (w 0x12b43e5c5d90f93 0x1a52329c6530f9b 0x17742ec82cd0156 0x178409d84070796)) (q (w 0x17ca3e7c3dd0ca6 0x13c2bc85e50d3e 0xc7c22684450892 0xf3c2ea82cd059e) (w 0xf74204840706ea 0x1f3c2c8825f0276 0x1762329c6530bc2 0x1f3e2a3869f8e8a)))) (q (q (q (w 0xf2420146538ca6 0xfa43cd47d1872a 0x17a23eac5d90fa7 0x135c25e87d7886a) (w 0x11640d385e508e2 0x1344266826d037a 0xeda136c3dd0bde 0x1d3428e85dd07ee)) (q (w 0xa5414981db0a0e 0x9d415a82b90522 0x15841688335059e 0xf7426883370bda) (w 0x1f5413685f3096e 0xa5c08383b084db 0x9b416682d10bb2 0x194c2df85a90f9a))) (q (q (w 0x11d4181842884db 0x54c11243dd897a 0x12f439d450784c2 0x15863ea85e08a3b) (w 0xc7a2f6c0930c8d 0x3d4202804f06ea 0xb341678131019a 0xb443a485d50796)) (q (w 0x22329c5d9059a 0x3341e284050716 0x1cee2f782cb0796 0x17b23b3c4c30ecd) (w 0x194c1e5873b0132 0xb3c1dd45ed8262 0x11342bc465385a2 0x13223e6c0650e77)))))) (q (q (q (q (q (w 0x8cc1fb84930a06 0x42408382b50526 0xb4419a86950f36 0x12dc19b82d3059a) (w 0xb3c1db81078bb2 0x194c1fc84b705a2 0x15842f685dd096e 0x4262d4826d0b7e)) (q (w 0x1372119c3e30f35 0x24165426d88de 0x9ec10d42d3801e 0x7fc281c0ab0993) (w 0x42611981088bdb 0x45a14bc3e3052d 0x17521b6c40b06da 0xfa42f046538f9a))) (q (q (w 0x1f323ecc3cb0f9b 0x11342ea87cd879e 0x10223edc5d90f36 0x3cc027831f06ea) (w 0xf441dd813b0166 0xb3416882cf0bba 0x2743e687d90baa 0xb442ec879b0762)) (q (w 0x15e413184b7059a 0x19c07e431f8fb6 0x17823e6c2cb025e 0x1f4e2ec813b0fa6) (w 0x24c16587cd0ca5 0x1772049c0f701fa 0xb3c05980cd0776 0x130c335465385a2)))) (q (q (q (w 0x24c12f87c88cd7 0x8cc3e985d9063e 0x17643a481090b52 0x892049c2cd05a2) (w 0x133a084c15304ba 0x1d2623384ab0516 0x19260ff827b0c91 0x1baa049c0930f9d)) (q (w 0x1aa2375c2d1059e 0xabc08b46a9825a 0xef402483c08f93 0x37418683be8093) (w 0x107206ec3ef001a 0x1e3c26d430d88b2 0x7fc249478f89ae 0x4c406487c88f9b))) (q (q (w 0x16442f786b300f6 0x12b426885d90156 0x151c14b80ab0b22 0xec42f085d90f6e) (w 0x24c16682d10bb2 0x1c5a03dc7d50b52 0xa5e184840f02ea 0x101a38bc3df0c8d)) (q (w 0xf2c2f7813101ba 0x1f2609d840681bb 0xf2c068871701b9 0x24c03d85dd0f9e) (w 0x177203dc7d50bc2 0x24e05980d10dd6 0x1baa06ec233063d 0xfe416786c5020e))))) (q (q (q (q (w 0x16fc2ec83cb0bba 0x16a434f854701ba 0x4d402b852e81bb 0xc32083c5d90232) (w 0x151c083857902a6 0x37420384af0262 0xe54098840c820f 0x10f42ea431f81ba)) (q (w 0x103c2f4831f0d3f 0x1d142a34107820e 0x41e2ec8107063f 0x2b410683a70135) (w 0x4c42a3409b818e 0x1b1616882cf0dbe 0x10361ca840d096e 0x10342ee877d0fad))) (q (q (w 0x1bc3e7440d872a 0x37408385e5081a 0x111c2bc440d8b52 0x103608385e5081a) (w 0x103436fc4450ba9 0x41e11981070bca 0x8ce2f7800d05a5 0x19c2169c1c90911)) (q (w 0x27407a440d81a2 0xb441d886c50126 0x177403084b7059a 0xcca049c5d9081a) (w 0xfb41f046718702 0x8cc03d8717874a 0x12a23a2c0dd0ce2 0xb2c10683a9097a)))) (q (q (q (w 0xc5c207842102b6 0x12bc119832f0e8a 0x16a406e80930ce2 0xc5c1c58332862f) (w 0x2cc375431781ba 0x26c2ee86c501ea 0xc5c17782cb015a 0x37404984b700f6)) (q (w 0x1fc20240f58b52 0x1b1437583e30166 0xb2c04d85dd0f36 0x24c07a806b00ce) (w 0x3742d484b700f6 0x1fe207842080f7 0x1ee2ec807b063d 0x179408384410be5))) (q (q (w 0x11242ea407b80f6 0x1ee03d81070be6 0x1f2a049c4ab0e1d 0x19c196407b80f6) (w 0x3761d280488137 0x122a07ac3a70cd5 0x49415a41078706 0xc7e0308342862f)) (q (w 0xe0e02f80650595 0x8ea03dc07b0ac1 0xc7c19744058166 0x17bc3b982330dfe) (w 0xe941e0431f80f6 0x34c263831f0b53 0x53c2f8431f80f6 0x1ec06985ef0bb6)))))))) (q (q (q (q (q (q (q (w 0x604148824e8bb7 0x574095819d0d1e 0x96412a825b0b7e 0xb2c10883a70bb6) (w 0x17cc29785e1083e 0xe2c1a98307060a 0xccc197838d071e 0xc7c03d84c701a6)) (q (w 0xb2c1d38646863f 0x1ec069831f00c2 0xe2c2d48232863f 0x15e2119c07b098e) (w 0xc142f4825b087e 0xe3e03d8067065e 0x3e404e87c10bb1 0xda411985e1071e))) (q (q (w 0xc7c0338333065e 0x8ce03d80d3059a 0x145a18fc68d0b21 0x65c1258245041e) (w 0x15e40b9825b032a 0x17bc21e844d0bd2 0x1ec26380d300f6 0x106a1c7c2330baa)) (q (w 0x94165452f8956 0x129410880410842 0x1ec12482450936 0x1ec12d873a8083) (w 0xe0c108824a8bb7 0x11342f4857902e6 0x34c26385db087a 0x8cc2ea838f00f6)))) (q (q (q (w 0x1ec12a87ca8467 0x108404e86c28707 0x7f424d84a501f2 0x130415686630082) (w 0xb4416783bb0166 0x177425a838300f6 0x9c403d40418466 0x10602085910467)) (q (w 0x3ea138c1730329 0x12d41dd438f80c2 0x176e05980d30bba 0x191e03d82d1059e) (w 0x1702335c3cf0ba9 0x170603d85ef0d36 0x17ca0ddc1bb0a5d 0x6ec20f845d0892))) (q (q (w 0x1d320ddc40f0b82 0x17cc235842b047e 0x191c03d81bb0892 0x12cc2f4840f0962) (w 0x12d42ee83cd0baa 0x13c405f41bb8082 0xc000833507ee 0xedc03d8231066e)) (q (w 0x38c16882cf0776 0x17841e585dd0376 0x1f142c840018082 0x600082d10466) (w 0x15e41ca806f0665 0x111422385f30baa 0x178400085e50882 0x5cc12540038faa))))) (q (q (q (q (w 0x111433580028083 0x1f542f080010bca 0xe256822a8003 0x2fe013802f01f1) (w 0x13520ddc1fd0435 0x17040db83ad07c6 0x10642ec82cd05a2 0x1ec1018001082e)) (q (w 0x8542e042338002 0x41018333881e 0xcca119c07b0466 0x176c00082330062) (w 0x8ce03d82d1059e 0xcce10484af0455 0x12bc0a980ad0455 0xb2c108831f066b))) (q (q (w 0x176403d82cd05a2 0x8cc2f4843f0af2 0x4177869e863f 0x1a6a19bc2330bd2) (w 0x17c1228195029e 0xcdc101831f02e2 0x8cc2f4843f0af2 0x80e000807b0bde)) (q (w 0xbd405f83cb0ac1 0x34c10180010632 0x8ce03d84b50bba 0x8cc2ea83cd0f15) (w 0x12cc2ee85e901a6 0x8ce329807b096a 0xbdc1a783570805 0x17841e78233017e)))) (q (q (q (w 0x600082030faa 0x80c00086df0bc9 0xe10480028003 0x93a000c3830001) (w 0x8a205fc4c1055a 0x129c05f420384a6 0x2400785208467 0x1e5217ac60f001a)) (q (w 0x130c1df83c1061e 0x54c105822685ef 0xcde0f18674863f 0xeea1c1c4c5048d) (w 0x12f421443b7873a 0x105e26284ec87ef 0x57220cc4bd085d 0x71c0ca415d8062))) (q (q (w 0x88635982210332 0x15221b9c38506e5 0x1554004800d001e 0x10be04686f0870b) (w 0x136a081c26f0205 0x112431a449f893e 0x1a6c39144b1887a 0x6f413581a689ab)) (q (w 0x86a276c4d1099a 0x12fc37e42018402 0x14be081811289e3 0x2f411d803d0775) (w 0x94c05786ca807b 0x33c0628512817b 0x94c0014561817a 0xc0a587208007)))))) (q (q (q (q (q (w 0xe12985610ade 0x164605680af0a25 0x158412581710006 0xe12982090982) (w 0x88c0a984110951 0x47402780ec8447 0x1b540d8855f0332 0xa9c0d384ad044e)) (q (w 0x14f42b780910446 0x93438f809d0006 0x94c104824b02e6 0x6c4256802c8447) (w 0x8c0cc82a7034e 0x5c4111851302a2 0x15bc125871f049a 0x6520b8c2530412))) (q (q (w 0x1a6a011c1510046 0x144c01f81950296 0x94c2b782430046 0x4740734023811a) (w 0x88c3b1855e8447 0x91c023851302a2 0x5c4059808d0046 0xc29e82530412)) (q (w 0x7240c84003813a 0xe26080028047 0x35406d86cb0a25 0xc12982090cc6) (w 0x3561ca84868007 0x1da206dc1770e09 0x11ac2474171881e 0x15c421f856d098a)))) (q (q (q (w 0xe00185590896 0x15b40a984590a15 0x12b4222843d0ad6 0x9363a783da8487) (w 0x16443dd42a7896e 0x1bc11044118d66 0x10742b284970e2a 0x12b42b784590486)) (q (w 0x5d4208422182a6 0x103c0ca842102de 0x123e25e84da8823 0x156422482430ae1) (w 0x2e42b44243889a 0x50c0a082a70476 0x144e0ac8214854f 0x157425b824d0ad1))) (q (q (w 0x2e411d424d8006 0x157425b853d049a 0x9360a181410006 0x15b22afc4bd09b1) (w 0x112c2b88731087e 0x9842ac83db0522 0xc2ae84b7049a 0x10d4110856a849b)) (q (w 0x2e429e843f0ab2 0xa44126874d0ad2 0xc2ae84b70476 0x12dc1ed81430282) (w 0xf6a0a0c0030aba 0x5042b687310522 0x506001855d096e 0x15ac03781530821))))) (q (q (q (q (w 0x11042b285590ada 0x15bc121844b0872 0x5042b8824d095a 0x504153853c8283) (w 0xe001855d096e 0x3b20a0c35905e5 0x11bc08342218236 0x90e1078246820f)) (q (w 0x4fc0a180ab0439 0xe2b380030ab6 0xf4209fc3e30d7d 0x50e07b80f300de) (w 0x36a126c4710e49 0x6d423440db898a 0xa9e17c832e836b 0xbca07ac0c701e9))) (q (q (w 0xe4424643d18062 0x42a343db88be 0x1d5a208c7b70003 0xf3407a445f8792) (w 0xc7e257831e81eb 0x103219ac2610669 0x13043bc440d879a 0x151e25f87908a7b)) (q (w 0xf21dbc4b5076d 0x83419a403d8976 0x156625f877e866b 0x18a223fc4ad08fd) (w 0x14e22adc43f088e 0x1d8a29bc537086a 0x1c343d8455d8296 0x159606f85a68ac3)))) (q (q (q (w 0x1332174c00305d1 0xd6426945678ea6 0x15a61ab83d086b3 0x3a22b5c4c10eb9) (w 0x1304254456d8172 0x12fc1d283c68adf 0x50e13081428ae3 0x3de06380ad01ed)) (q (w 0x1c0c31784450c05 0x170623b84188b23 0x175625a84b70b61 0x12f421884550df5) (w 0x176e25f83c68863 0xa7e14f82570489 0x302101c2090405 0xee11c82370076))) (q (q (w 0x10e01f8043077d 0x30626183050df9 0xbfa089c1350225 0xe2400442ff8a1e) (w 0xc27043938726 0x143e00186b089c3 0x1392275c00309d5 0xc00244e58006)) (q (w 0x14160018504800b 0x13f2274c00309d1 0xc17244fd8006 0x66e001819a85cb) (w 0x5aa001c0030401 0x16da100c00509f6 0x141227dc5b5086a 0x342d545e1800a))))))) (q (q (q (q (q (q (w 0x1796312800f0012 0x19fa2f7c4eb0671 0x191e158853f0cda 0x1cc432384370aa5) (w 0x154414485550f0a 0x155a2aac2890126 0x154c2aa86478872 0xf022aac2a5091e)) (q (w 0x194e1d384c701b2 0xd62331c4590919 0x51c10e435986ae 0x93612684d88cd7) (w 0x960cb80250321 0x19b625284a10855 0x1b32338c6cf0831 0xc3c216467584a6))) (q (q (w 0x1442346c4c302ea 0x1af2347c3f507e6 0x1a7e12285f102da 0x95605782550e39) (w 0x102358c2df0bdd 0x2e411c4041898a 0x120a35ec1ff0976 0x1afe2298455072a)) (q (w 0xd0420d83d10839 0x1cca1a0c45708a6 0x12b426743d1898a 0x59c11b46c388a6) (w 0x2a4074423783fe 0x1b2e22a84dc8d8b 0x9d42f580ab0c1d 0x125426084cf0b76)))) (q (q (q (w 0x1154152845309b2 0x1bae14486c28dbf 0x1b7e37586df0b45 0x1b8217fc4eb05fd) (w 0x106a378c23b0922 0x3ea37dc41d02ba 0x49415b46fd81a6 0x17be1b285ee8dff)) (q (w 0x68c316866f0839 0x68e22b8453034a 0x69622b845507a1 0x157a1e8c4bd09ad) (w 0x1a92337c4550522 0xa44365470384f6 0x1b7c13d85d08d97 0xa4422a84de8e0b))) (q (q (w 0x17440eb87050566 0x12bc0d147058dbe 0x12fc26b41a38c5a 0xa44059824e8e1f) (w 0x125438285a28e3b 0xacc13a84cf0d86 0x174436581d708a6 0x3341df46c38dbe)) (q (w 0x1b7e02583148d97 0xd0631684ab0681 0x1372022c0450629 0x68c2c5462d854a) (w 0x2a417086a48e0b 0x1c7e15282c08d4b 0x18ca388c0b90e21 0x115c22a84390ece))))) (q (q (q (q (w 0x13bc08d805a8e43 0xdc378405b8a22 0xffa277c0b90072 0xad21bcc37907d6) (w 0xc8c20f43eb8522 0x144612f86868647 0x1c8e22684450e09 0x1c1235fc6bf0c49)) (q (w 0x1afc31c84410896 0x180235fc7230c02 0x113406ac63901aa 0x1b0c22984550896) (w 0x10f406a47058c4a 0x1b0c22984550872 0x19bc35d40d58c4a 0x16ec25b86bf0b46))) (q (q (w 0x58c382858b034a 0x18cc22b84bd0856 0xffa06ac45501aa 0x11543b241a5824a) (w 0x1b0222bc6c308a6 0xada2ddc5030922 0x14ec09581dd0cde 0x18e4319860108ae)) (q (w 0x162c225843f089a 0x110431c445781aa 0x168c1ba81a3090e 0x4941f485bb07fe) (w 0x354361845308aa 0x121431c41a388ae 0x68c37585d088af 0xe7436085a28347)))) (q (q (q (w 0x35630d81a301aa 0x114c22a872108ad 0x11141a041a38d86 0x183c06a81a30c02) (w 0x68e34482b881ab 0x138a1a0c29109b5 0x35429e4453873a 0x14602880e888ab)) (q (w 0xb8417384ef00b5 0x10942b683d9069a 0x1b841b383af0762 0x12d405c83b9073a) (w 0xb9e152848e80b7 0x143222bc34b07fd 0x3a41b380190636 0xd341dc83d90776))) (q (q (w 0xc6e1ce83af0762 0x421b3c27b043d 0x15ac2dc43b9801e 0x1436260824e890f) (w 0xee6004800d0771 0x1e5a29dc12907fd 0x150229ec4bd08ee 0x178c2d245558aaa)) (q (w 0xa24164458b8b3a 0x5ee0bd842c8b47 0x92414c829d034d 0x113c24945d181aa) (w 0x103c1fb449388a2 0x15ac2da460188d6 0x186e25584d08c1f 0x1a6a26ac0d509a9)))))) (q (q (q (q (q (w 0x1436286862581aa 0xba2319c459083d 0xd361d783b1069a 0x174a31cc2e70b3d) (w 0x1cc2337c5cb0bc6 0x97c112469b854a 0x135c135867c8d7f 0x106c0db849d09b6)) (q (w 0x24c22c84ab0c66 0xf3c3d9467d81aa 0x1bae2b585b28d87 0x10aa045c0bb0115) (w 0x1c1625e840f08d6 0xfb41f7876d0771 0x3542cd858b0b4a 0x167c38285a48773))) (q (q (w 0x103c20d47218b3a 0x167c32684ab0e47 0x35414d47338b3a 0x69e06a81a68537) (w 0x1b522ebc0d50bad 0x35437a46d581aa 0x196606a86588deb 0x1bda28bc0d50a2d)) (q (w 0x35439246f781aa 0x1ace06a86b28e4b 0x17c2154c0d50551 0x35400445f181aa) (w 0x1ce606a87388013 0x3a006c0d50019 0x3542ac400f81aa 0x1cee06a877a8ab3)))) (q (q (q (w 0x4ca23fc0d508fd 0x3540f4413381aa 0x1d1606a878483d3 0x1dca15ec0d50579) (w 0x354276475381aa 0xcde06a833689db 0x19c21c9c0d50725 0x354367467181aa)) (q (w 0x93606a824c8d9f 0x163a06ac0d50d3d 0x48c1ff46398c72 0x1d5e00480108d3f) (w 0x1ce23aec2950a09 0x1dc432c473984be 0x3c006857a8cb3 0xab41c147638012))) (q (q (w 0xb0c1408336855b 0xeea140c2a5058e 0x7fc01e43bb85f2 0x1d960528556807b) (w 0x1d9e05280ab0a81 0x1d5e007800d0ead 0xb0c16481ed0535 0x53c22e841e8ee3)) (q (w 0x175c10583368ee7 0x12b414482250452 0x1dc414183368baf 0x98c3bcc12f0d0e) (w 0x19fe3a2867e8ef7 0x1df6004800f0a31 0xa0c14d8337058d 0x19fa3b8c7710516))))) (q (q (q (q (w 0x4ec3b8467f8512 0xb0c14c83368eff 0xcdc39b47858592 0x1cde3c282830e4a) (w 0xd7423487990551 0x133c26884a10296 0x12b42838229044a 0x1f4297811688d3)) (q (w 0x42c139407d8192 0x35606a81a7041e 0x1e02283c0a50a85 0x14be11586b30942) (w 0x1e7a3c2c467099d 0x7c40d3478b8c4a 0x1e560c9879183ce 0x12d402d80b90635))) (q (q (w 0xc6e131877080b7 0x15da3cbc4f50291 0x19d23ccc5750e02 0x151233ac4af02a6) (w 0x7b406a479b8aaa 0x35615082c103c6 0x193a0f6c36f09ad 0x1acc32a464f879e)) (q (w 0x1df6006877c8cab 0x10214cc299034d 0x76415b40418412 0x7140b541d9852a) (w 0x1406280857a8f3f 0xa7c139816d034d 0xa4408b429f8536 0xa6614e82988f63)))) (q (q (q (w 0x1402171c2e30d61 0x1bc327450185b6 0x1ac60a9807e8c9f 0x9601281610321) (w 0x175a0a4c1ad0291 0x153a0b0c3e30de6 0x53c10a46f3814a 0x1b8418e83fe8f67)) (q (w 0x122218ec0b90252 0x1acc26581e708e6 0x1c5410a81a688e7 0x6640e386b3063e) (w 0x54c037831f832a 0x14be29782248f6f 0x50218fc153063d 0x506210841d005e))) (q (q (w 0x894105814b034d 0x1e0415447bb8452 0x11ce1c384728f03 0x1c621e8c47507a1) (w 0x13723e0c47103ce 0x1e442388197039a 0x98423482850d66 0x42438a814088d3)) (q (w 0xfb41f787568213 0x14e02980e88e2b 0x1e460aa82ef083d 0x1ca60a787290325) (w 0x1f1624a849d0841 0x12323e5c1630475 0x7c1d847cf871a 0x69a00fc21d069a))))))))) (q (q (q (q (q (q (q (q (w 0x1d720f2c1ef03ca 0x5c10f41ef8526 0x95c06a8736869b 0x1d263a4829a81ab) (w 0x164c14d475d89b6 0xb8a2c9c5a30586 0x1e1415442e3859a 0xaa626d82af0d66)) (q (w 0xb0c2d1c1190849 0x86c35e82750522 0xd623c2c0a903fe 0xc40ae82f30516) (w 0x12ac22c841b083a 0x71c20c4031881e 0xbbc0ad842082bb 0xd661ac82f2838f))) (q (q (w 0x1d742a847d382b6 0x12f434d85570882 0x12ac18647d58aa6 0x1c6e38d87aa8faf) (w 0x1d723d5c337032d 0x1a6c38d87d9897a 0x157e23b855e8fb7 0x1f7631384410c3d)) (q (w 0x1f6a3efc4770855 0x7a434147e18ef6 0x116404982830e4a 0x1a0e2ad844b0c6a) (w 0x1dc409d86c10c41 0x1f84341858704c6 0x15ca3eac39d0faa 0x15ca3f0c59d088e)))) (q (q (q (w 0x161a3f1c5a50896 0x1f6e3ed86838d06 0x1e6e3ea879b0ef6 0x107420d82890fa5) (w 0x12ac20784590062 0xc62b0858d0b0a 0x11640aa83590835 0xd66255840f061a)) (q (w 0x1f4e2c3844b0c69 0x1fe177815500fd 0x7c10d81050115 0x7fc1ce80ab075e) (w 0x155c04985508117 0x16340498584820b 0x10d4082877b0fab 0x4163cd843f0872))) (q (q (w 0x1f963d581cf0909 0x1c6424284590c3d 0x73e03787ab039e 0x199c377c1ff0ddd) (w 0x1e6c21f810504ea 0x1c9419b86848e33 0xa0c29f85570aa2 0x1f9e34285848f57)) (q (w 0x1bb40e7877f0bf5 0x10d421f81e90fce 0x73c3bc858c839f 0x10e421f82830e4a) (w 0x10fc08287190f56 0x73e3cd84350872 0x1bc39283370fc9 0x15cc32885a50c9a))))) (q (q (q (q (w 0xa0c0e785950a82 0x10e421f81050512 0x1e6c21e879b086a 0xa2c14d855e820b) (w 0xe5433141cf8e4a 0x1cdc3a586988abf 0x16f404985b48d33 0x61421f87da8e33)) (q (w 0x24006851e8e6f 0x10d4341451f801e 0x167a341c7d50d36 0x1a6c2db474b8d36) (w 0x1c7e12b871e8ef3 0x18f23cdc25d0cfd 0x1be20a4c6d10292 0x1b4606a863b0fb2))) (q (q (w 0x1a523b3c0e30ecd 0x168220ac677082a 0x114422785a18f9a 0x12d41ce841100b6) (w 0x1c0413387848823 0x1cdc07185730f32 0x2a42084785820a 0x10d408287370c72)) (q (w 0x1e6606a86f88c73 0x18e43cc80d50ef1 0x18e63c28413086a 0x41439b87670821) (w 0x35606a87188823 0x104406a847b0da1 0x1c6a06ac7850c72 0x104622084130d06)))) (q (q (q (w 0xe740b0c1610cad 0x1f4a208c41104ba 0x11ec21c8749091e 0x582247c7d50b0a) (w 0xe74208848f04ba 0x920b0c73701aa 0x16d4012c25702da 0x95c14c86988823)) (q (w 0x104c3a586e4891f 0x1de437c4639886a 0xcdc01286390c7a 0x9620984350fb6) (w 0x166c21c87c10b49 0x16540e784e30b3e 0x1c941ce863d0ae6 0x18e613a8289014a))) (q (q (w 0x10e426a84710b19 0x18ea341c7db0aea 0x1044342848f039e 0x9431c8683066e) (w 0xa2c13a87370e4a 0x58414480a50506 0x10e43144025820a 0x11b439241618c5e)) (q (w 0x7e4141c359090a 0x1cbc2d2859f0c9a 0x16dc22c8282866f 0x422141c1f90b6a) (w 0x16f2084c25d02a6 0x1c9431e848f0506 0x2a406a82750516 0xc421e8105066e)))))) (q (q (q (q (q (w 0xc64224844d088a 0x19fc31740d5804a 0x12b4144825d0212 0x1124222803101aa) (w 0x960128319089a 0x107437d81b70125 0x17342558459081e 0x112c21f85cb0ba6)) (q (w 0x1cf2018c185088e 0x178a06ac3ed07de 0x106c0aa82f306ae 0x1164255840f061a) (w 0x10f42e985cb0b9a 0x15dc18c8449088a 0x4fc33741058062 0xe7428e85cd086a))) (q (q (w 0x4fe23d80250b1e 0x12f40d386cf0fbd 0xa0e17586b6836f 0x84c25483a90e7a) (w 0x148c3d983dd036e 0xa5c25e840f00fe 0x10e42e585cd0956 0x170c09f85d30882)) (q (w 0x940188577020a 0x10d428e85cc8063 0xc840ae4105804a 0x1acc2368483090a) (w 0x1734207841b0126 0x12b4226843f0b86 0xc9c3ca413f88b2 0x170c242848d0ebe)))) (q (q (q (w 0x1acc142843d03ce 0x107420780930b9a 0x4fc2bb81530c66 0x9408285cb08b2) (w 0x7ca082c031095a 0x4fe25686b105ba 0x85409f8285036d 0x172c2e68153081e)) (q (w 0x112c22084390aee 0xe7401881050ba6 0x6bc20e4025804a 0x4641f540318df6) (w 0x13341a985e6820b 0x36e23b80da827f 0x9cc04c83df0755 0x30204cc20f082e))) (q (q (w 0x82412a40c18792 0x106129804082bb 0x71a0f9c25d0bad 0xb4428741c7895e) (w 0x95616682e8842b 0xbfa139c4c30f0d 0x97414042cd859e 0xb3e13087b68503)) (q (w 0x422005c00b00f9 0x12ec277407d895e 0x96612c82bc8213 0x1dfa005c3450015) (w 0x14f427642bd84c6 0x16407642d189b6 0x133c0da82c885d3 0xe2c1c08008836b))))) (q (q (q (q (w 0xbae23a83728593 0x2640d3847709a9 0x137217fc625081e 0x11c422c84850392) (w 0x14fa186c0930d66 0x2ac2cf4327814a 0xd4e09d8738866f 0x1eea1acc0a50aa5)) (q (w 0x177c2be43738d66 0x161421a85868753 0x10fc2c643ab8ab6 0x1acc17f43df8872) (w 0x103c28984ad01b6 0xea4222858485ff 0x1b4c10f43a98bbe 0xfae055827b0d2a))) (q (q (w 0x178a208c51d0755 0x19f220bc3ad07c6 0x178c1f183ad05ba 0x92208c411073a) (w 0x1c6c20784ab07d6 0x1f8c20883df0fa6 0x12f4154441b8822 0x12ac1ef87d308db)) (q (w 0x104620d84110e36 0x106e2ce84350b3d 0x10d42db83370829 0x11de3398620866f) (w 0x183c21e803d0115 0xe742b583370c52 0x22e28e841b0f8e 0x105a19bc1310d85)))) (q (q (q (w 0x17b42d94417873a 0x1216012856b0dda 0xae40eb86c70919 0xf8c13a8125091f) (w 0x12142c5859b099e 0x11642558413004a 0x159a242c47b0116 0x22c22c84ab073a)) (q (w 0x12ac2b344d58156 0x11bc38a44ef88b2 0x16541ca84830bc6 0x121426a859f087a) (w 0x22e04584590a3a 0x3ac1fa81090599 0x4a438880b90dc2 0xb361ce80a1014e))) (q (q (w 0x9521b9c4ad06e5 0xe4166834b086a 0x1b8418e80eb07fe 0x7405081290172) (w 0x761ce83af075a 0xe62a884350aa5 0x4ac29b806908d1 0x11c4245837507fe)) (q (w 0xe4130837303ce 0xfa41d7809d003a 0x115428e847709f6 0x22c2088025073a) (w 0x18cc16e8416803b 0x104400e808b02a6 0x79e22a808a803b 0x95622284350bfd))))))) (q (q (q (q (q (q (w 0x9542fe843d0c51 0x9408e842484ab 0xe40f384fb059b 0x147401c80a50a3a) (w 0xcdc28e825483cf 0xb6a0f3c01d03ce 0x11cc006800f0012 0x1f5c1f683ef0126)) (q (w 0x740f381530bc6 0x58200ec4110116 0xb3437c408b8e5a 0x58600e86970ad6) (w 0x740b080a50d2d 0x8740fe838282c3 0x6bc0a286e50c4a 0x16440378271032e))) (q (q (w 0x96c00e808b02e6 0x14020d7c41102c2 0x2f406280cf05ae 0x109c20881af0082) (w 0x1060b0801d0116 0x7c19780bb0775 0x1a5420a803d05ba 0x7fc18c84b5073a)) (q (w 0x1b9437687dd079e 0x4208859100de 0x10437c816101c6 0x2cc3274001803a) (w 0xb74153401f8b22 0xf3c00f8695076e 0x413084530fba 0x742c8816100de)))) (q (q (q (w 0x83c0db40018822 0x2ac372403d894a 0x50a020c001003a 0xedc15c80b30232) (w 0x7c1db40bb876a 0xbe411482750176 0x75c0e586710cda 0x6740d0816f032e)) (q (w 0x104256826106e6 0x5840378001013a 0x104401285910116 0x10e42cf4001803a) (w 0x1b8c007401f8b4a 0xf7414b80110426 0x12f40db807f0506 0x12ac2d284490b2a))) (q (q (w 0x104420787b3003a 0x12ac20783eb0002 0x18ea020c0250002 0x74020801f0bda) (w 0x91a012c0250ad6 0x132c32a816d0046 0x8240a9841f0f8a 0xe7436d867504a6)) (q (w 0x8e01280010822 0x180c02d82cf0aad 0x7420881850c6e 0x11b2020c0250002) (w 0x2ee00080250956 0x17fc02d82cf0aa5 0x18ec02084390c62 0x940c2802300f6))))) (q (q (q (q (w 0x2ec25884110002 0x743b28023803a 0x10421c83588083 0x17fa011c0bb0046) (w 0xb3c020c6030872 0x104405d84b10046 0x60128001003a 0x15fa00ec1cf09a1)) (q (w 0x15ac2d740238002 0x45a05dc001004b 0xfbc17a40bd80f2 0x7240d3414387da) (w 0x88c38e82b482c3 0x68613d81bb023a 0x6be13b827d0a09 0x13f20dbc4bd05a1))) (q (q (w 0x80427c83a30926 0x4240d6826902d6 0x15b42f581c5002e 0x7fc33b86bd0476) (w 0x2e4118807b0976 0x12ec0ff8677030e 0x42cb41098172 0x109c2b6810902d7)) (q (w 0x6ac15c40bb8176 0x152a084c279043e 0x165c05180010176 0x4c16c40bb8002) (w 0x405d854a8027 0xd3c1b5800c8177 0x6ee255850a830f 0x66a065c0cb0cc1)))) (q (q (q (w 0x59c11d419b84fe 0xa2c14d824c8393 0x73e15784ec8397 0x17aa0f3c2a504d9) (w 0x2e437842018146 0x8760b382fb0427 0x872020c4b10081 0x11bc0a1421d8976)) (q (w 0x45603c8114843f 0x7ba134c11f0849 0x9b615c82b503b6 0xfea138c05d01e5) (w 0x1d0213bc3f307ca 0x9e61fe83fb07ca 0x13fc13681d9035d 0x9fe0eb82b884fb))) (q (q (w 0x9f20d7c1af04d9 0x9ec15a426d86f2 0xa343c586b2852f 0xa9e260820904a6) (w 0x2740a586c90be1 0x82415382030d9a 0x9d424742a784a6 0x11642f1809307c6)) (q (w 0x16f422485ac855f 0xb3e3238552859b 0x17320d0c0a30341 0x3b2168c5d30872) (w 0x73c24f42dd869a 0xa5e08e8296839f 0x1cc217cc3c90779 0x12641de42fb8542)))))) (q (q (q (q (q (w 0xd3635783ae863b 0x10ac214804b02f9 0x68c2fa867a86b3 0x68e1ca861103c2) (w 0xdce1cc85e30e4d 0x42e285310346 0x68e1f6833f068a 0x4d419f834506e5)) (q (w 0xdce1f68403080e 0x17d409f81c70b2d 0xd1c2d48495093a 0x117c0f080ff0216) (w 0x14c430286110e2e 0x4dc09a81a30b8a 0xdcc1ca84070232 0x18720e3c3ed0806))) (q (q (w 0x56c1a341e18d56 0xefc19085a90f8a 0x784299432188be 0xe5409f83210b8e) (w 0x100c09a81190346 0xa3c08580ff04ea 0x6f420381370202 0x3fe1f684d1099a)) (q (w 0x15342fc80a505d1 0x1b7c0ea81a6827f 0xd142d483bf0986 0x75409f853283ab) (w 0x3fc1cc848108fa 0x404085810f021a 0x4c40d1833f068a 0x4d40e38119026e)))) (q (q (q (w 0x13440de8403080e 0xf8207fc3ed099a 0x3fe1f680ff039e 0x4fc13d839503c1) (w 0xf042e385330b32 0x126425683e10216 0x68c0e380ff092a 0x100c09b8131026a)) (q (w 0x3fe1f684070232 0x1c0a024c0490629 0xa2c26941018156 0x42cc410b88c2) (w 0x1642fb410d8b2e 0xf243d140598a62 0x4fe3ba8580821f 0x68e3bb800105e9))) (q (q (w 0x1c6058807101f9 0x102c058c36b0e1d 0x31c038800901fb 0xf2c09d870901a2) (w 0xc52038c3ed07de 0x11e20e3c369001a 0xaec1b584990ede 0x1c3c1de829b0546)) (q (w 0x102c0e384bf0e9a 0xfb41f783cb0276 0xb641de407180e2 0x3c00481c785ae) (w 0xfb41f783cb001a 0x1c41e880710986 0x1c61e5813b080e 0x18fa0e7c3cb0f91))))) (q (q (q (q (w 0x3c0eac2d705b2 0xf2c1c48393001a 0x102a0f0c3ed07de 0x1c2145c3cb0276) (w 0x1c614581cf03c2 0x1c41a9825f0de9 0xc72038c2bd0276 0x12fc17c41cf892a)) (q (w 0x3c00682d90ea6 0x1c4383810f0012 0x1c609d83cb01fe 0x43e1e484c30779) (w 0x78623a830b07ed 0x56075801501cd 0x12ec0b482fd0425 0x4f609e808682d3))) (q (q (w 0x12e300804b0e09 0xebc01a80190429 0x84e07380ed0766 0x3ac10280370bc1) (w 0x70411c8235002a 0x16ba0e0c4b7040e 0x181a102c5b10002 0x11640dd42078002)) (q (w 0x8561b282128377 0x22211ac1370815 0xa2e179835b069e 0x2fa087c305021d) (w 0x4742a440bf81be 0xa3e25f81c70796 0x12fc16c82d7078d 0x179409483850186)))) (q (q (q (w 0xcf41a18347051e 0x30c1e3428f876a 0xf2c3ac85488577 0x176c0e380b30a42) (w 0x12fc14782d905ae 0xc641ea83bc85d3 0xb6416b82ba85eb 0xbd415dc4bf076a)) (q (w 0xba425f82d905ae 0x158c25682a685eb 0x145432081c10022 0x2cc1e341c18596) (w 0xef41e685490382 0xb6416b82f50a3e 0x77c28c81db097e 0xcf41a1828f056e))) (q (q (w 0x15ea0e0c521068e 0x14140d484310872 0x58c01b80a1000a 0x8ec00a87bf01d6) (w 0xb5c165851505b6 0x7f41058521096e 0x3342a484ad0952 0xa5414983c70166)) (q (w 0xa3c16c82d705b6 0xd0c17485e5097e 0x2860e08347067a 0x158c10484ad0add) (w 0x28616d82d90142 0x4414786410a41 0xb5c1e380b30142 0xaec2a484bf05b2)))))))) (q (q (q (q (q (q (q (w 0x28432f873c8143 0x12fc19e83470686 0xcf41a381a301d7 0x4c400541a98686) (w 0x2b405785268017 0x31406785268263 0x17c0328526818b 0x174410781a680bf)) (q (w 0x7061b783be819f 0x1f3a0edc1210571 0x31c1e141df88c6 0x1d4c1808008851f) (w 0x4436b86ce854f 0x1a3426187b30cd2 0x7c255840f00fe 0x43400fc6e50fc6))) (q (q (w 0x31c008407f88f6 0x74c0d342cb81a2 0xbd6088840a85d3 0x123424581bd05d1) (w 0xbec2cf42e984d6 0xa8c26c42f9887e 0x12f4025846b02fa 0x10fc2cf82f90e42)) (q (w 0x61423d84470fc2 0xbee1c6845a85f3 0xbf60f587250125 0x37627880dd0629) (w 0xc062ca84490b49 0x43218ac1250b1d 0x1cd42c740b18162 0xf8c1ba83ff024a)))) (q (q (q (w 0x2c438a859b021a 0xc7626387a88163 0x190c31f4321879a 0x69219fc36b06d2) (w 0x147400f41a586f6 0x178a1a7c41b021a 0xbf4058c48d0162 0x43400f834f08b2)) (q (w 0xd3c22c80b086a7 0x1cca058c10d003e 0x1e441778573087e 0xd3c22c841300fe) (w 0x167a03fc10d003e 0x15cc018843f081e 0x166c1e480fe8063 0x4ac1574369821a))) (q (q (w 0x10c06b801086d7 0xa9c3ab8331078a 0x178c1f783c9072a 0xd3c03f859b06d2) (w 0x14b41b5810d003e 0x163c058803103f6 0xd3c255845906a6 0x43200fc10d003e)) (q (w 0x12fc3ae40318e6a 0x2c606686a880ff 0x1eb206bc0610659 0x11bc387432d80ce) (w 0x7c2228594869f 0x12fc39d43538b3a 0x84406c824a86d3 0x74c26b436b898e))))) (q (q (q (q (w 0x1eca0e9c4db09da 0xd6c179436f881e 0x6c40b0402b8056 0x28c2a6416184d6) (w 0x1e0c18941b18b32 0x1314184817a8627 0x9ac31280988613 0x82420784c5049e)) (q (w 0x2541d3819f095e 0x9ac11f8228812b 0xa1404c419f8412 0x2661d384af081e) (w 0x24404c819f0129 0x103c10484a9095e 0x12a204ac4af098a 0x103c25782090122))) (q (q (w 0x6f41164091898a 0x2662578159083a 0x24404c80db034d 0x246104840f012a) (w 0xbc0a0830905a9 0x103c0ac80990842 0x25604884af0412 0x5ea04cc1a90a49)) (q (w 0x8b206dc4c5061e 0xb54017876b050a 0x11ac292402f895e 0xbc210815b01d6) (w 0x10a40bb8095034e 0x12bc10484c5085a 0x103c17f80db0122 0xbc42738008805f)))) (q (q (q (w 0x131416b815b0842 0x36c04884af0412 0xbfc017830b081e 0x56c1788422805f) (w 0x5643a84091895e 0x25625782990daa 0x3ae2a580010a99 0x5de2bf80010b01)) (q (w 0x164a0bdc20f0a2d 0x8820cfc1370512 0x15a40dd41a98146 0x9c20ddc4590e46) (w 0x1e7c11d40c98192 0xe9c00841bd8472 0x8861ef87d2841f 0xa0a062c0d30189))) (q (q (w 0x4d405e423f8956 0x4d61d3828e817b 0xba204ac29d0129 0x9ec0cd424f82c2) (w 0x9ae256852e8337 0x9b2138c4ad0551 0x16842dc426d824a 0x90a141c451089e)) (q (w 0x90426d42438c4a 0x64c0cc81830c96 0xe441798007004e 0x11743b9814f091a) (w 0x14742b0825503e2 0x2404c4027833a 0x185400086088327 0x94414c8246833b)))))) (q (q (q (q (q (w 0x171400085c68483 0xa16177842084a3 0xa3e261840f0cd1 0x3a214cc0af0d7d) (w 0x182a02ac055014e 0x73a14ec6170002 0x47c3de40498092 0xba618984308553)) (q (w 0xb1a058c3cd0161 0x9e2178c1f904c6 0x9e627284eb0d1e 0x322179c1190571) (w 0xe8417140c9825a 0xb8e1d983af073e 0xbfe06883cd071d 0x122184c02f0c2d))) (q (q (w 0xe343c440498932 0xcb418382a70022 0xf041df85a9074e 0xc1e00f85948023) (w 0xffa185c5e306a5 0xbe42b9431386fa 0xa5614a84e885f3 0xcb63a68291062d)) (q (w 0xcb413a809306a5 0x166c17c858f021a 0x12441d0803a85f3 0xbe617c87e28077) (w 0xabe2cd82af06a5 0x163c094801f0602 0xc601885410b36 0x16a41df83710ead)))) (q (q (q (w 0xcb60b58599097e 0xdc403b820f078d 0x5ac2cc82cb097e 0x6fc1b040778062) (w 0xf340228570837f 0x5ac2cc832d0eae 0xd7c18540458062 0x1dc0df879d008a)) (q (w 0x1a40fd80890dd2 0x1942022c03105f2 0xc417c8185055e 0x11401480f280ef) (w 0xc403480770112 0xc409682f903f6 0x12fc1e680108053 0x46018816b0b32))) (q (q (w 0x165c1f480290625 0x1b1c00885950b36 0x462cd859707d2 0xb2c032814d0331) (w 0x163c0fc83690022 0x166417c8077055e 0xc1a008c03102d6 0x442d283ff06f6)) (q (w 0x462cb859b07d2 0xc6c00883150b35 0xbe401880110232 0xfe421a83b88023) (w 0x167c25f801108f6 0x14a008c51d021a 0x1e3a014c2e3016e 0x441804031868a))))) (q (q (q (q (w 0x4cc2e34011803e 0xfec09185330f42 0x153412f861307d2 0x1e841fd85c7023e) (w 0x7a200fc61307d2 0x144414082fd02be 0x11612f84ad0512 0x14e2ea84b30611)) (q (w 0x68a034c2fd0abd 0x1c1c03bc0ff0f46 0xf4421c86168113 0x86c24a8688821b) (w 0x48e1f684270062 0x2a409182e70c2d 0xfb432b801103fe 0xf3c2a6810d0eee))) (q (q (w 0x15ac2d8861d00ee 0xe2c204410d8c0a 0x436309810d07de 0xe1c26e81610911) (w 0xfb41f7877708de 0x48e2f184590126 0xd62022c0450021 0x4ce25e846b081e)) (q (w 0x18120a6c6d50021 0x9d42f5815f8156 0x5ae1f685e282c3 0x5862b581610b61) (w 0x6ec14882370c2d 0xbf40348679058a 0x5842b585b10956 0x18540af866a80d3)))) (q (q (q (w 0x16c40ff858100d2 0x1cc430b40698ad6 0xfb41f7877682bf 0x83e144801083f7) (w 0x6c42f5416182c2 0x9d407186d50022 0x8de00086108363 0xabe11b87350c39)) (q (w 0x3d418280d70131 0x12fc2d440d7879a 0x3dc17f80988597 0x2dc2f742f98f4a) (w 0xe841cf80190696 0x1b7407383ff01da 0xfa405284e30f86 0xd941ff42fd823e))) (q (q (w 0x195c39f82248603 0x262144c289099e 0xcaa06cc0e101b2 0x15c29940e1860a) (w 0xa6202bc6050b02 0x81c309415782ae 0x6ee0dd85e2840f 0xcbc20c81870661)) (q (w 0xa660688098830f 0x3400780a10345 0xbda050c3ef0012 0x31c17b42998532) (w 0xc0c17542998532 0x15f4170857e85d7 0xb26164832a85ef 0xfe01f8047030d))))))) (q (q (q (q (q (q (w 0x21c04181b300e5 0x3c00681928107 0x64e23a84d6830f 0x7020d9c38b030d) (w 0x151c387833f05ea 0x73c0f680488383 0x73e14982948093 0x16020f6c4bf0061)) (q (w 0xa4e2bf80010e6a 0x84a016c02d0021 0xc9c3e183e908ae 0x1a8a14ac53f0b12) (w 0xd3c3be82f58722 0xc1e14985768607 0xb4e23882d309b1 0x4206ec34501b9))) (q (q (w 0x50c32b420d841a 0x420a1c3d10176 0x28c084425f84be 0x52c0084109823a) (w 0x89e11380108297 0x42115c22b0021 0xa1c00842298452 0x8b61168010850f)) (q (w 0x42112c2250021 0x2bc00840ad815a 0xc262568010815f 0x42185c4af0021) (w 0x984008425d84ba 0x5460a8801084c3 0x42129c2530021 0x82c00842098412)))) (q (q (q (w 0x54e0a980108417 0x420acc1590021 0x85c133415b82b6 0x99610b826484cf) (w 0x42146c28d0021 0x85c04b43138d9a 0xc5637a8010812f 0x4218dc6b30021)) (q (w 0x8bc008432b892e 0xcb622a8010845f 0x42197c5590021 0x195c00843318e8e) (w 0xd4e23f8010867f 0x421acc7450021 0xcd400843338666 0xd6e2ae8010866b))) (q (q (w 0x42101c2030021 0x57400840f781ee 0xd7e33a801082bb 0x42140c2810021) (w 0x1e6c00841f383e6 0x9ae135801086c3 0x42138c2710021 0xc3400843718cb2)) (q (w 0xc7e18f8010861b 0x4205dc2170175 0x67c0084095812a 0x2460488010833f) (w 0x4210bc2170505 0x904008402f805e 0x7e00f80108483 0x42029c0530021))))) (q (q (q (q (w 0x4c4008428385f2 0x55e0ab80108263 0x42144c2890021 0x124436c401180fa) (w 0x5e00c80170762 0x185a00cc3cb01b9 0x97c117407d8266 0x1da099c09d0156)) (q (w 0x294014407787de 0x594202836c8053 0xaf401d85810522 0xce427984910a9a) (w 0xecc1d782df073e 0x17e401485dd05c6 0xf8c0fd836300ee 0x17543028619040a))) (q (q (w 0xa42a681330ad6 0x181430c80770bf2 0xd8c1f1856b040a 0xcc098402983f6) (w 0x197412f82e3045e 0x142019c6190266 0x454299403b816e 0x39c074811b009e)) (q (w 0x39408a805680a3 0x10bc0814077809e 0x14cc05e80790226 0x2cc03b80ed0236) (w 0x14630280a500a2 0x2140dc820d0459 0x44c15f829b0206 0x15a03bc0bd00f2)))) (q (q (q (w 0xa1202bc5330236 0x18540ad80bd881e 0x59c17280830c2e 0x3a411d8055009e) (w 0x15c03c80770166 0x67c248803b00a2 0x3ac1e980a5075e 0xc2410785810066)) (q (w 0x81430c83f90502 0xf8c2b585d50c0a 0x7ec1b183ef07da 0x432014c0290802) (w 0xce0fd83f903ce 0x185404984490c39 0x17e201dc3b305c2 0x1bbc13a803b0066))) (q (q (w 0x8141f180290156 0xb12014c56b0c0a 0x1a408581f90536 0x17541fc810d02c2) (w 0xa419f80290ad6 0xee222819c8067 0x186c01980518bf2 0x9d437740338052)) (q (w 0x1814014833f0066 0xa609b856b040a 0xce3a683c90381 0x6ca02ac20b0951) (w 0x3040f640578702 0x1a620587b500ae 0x1de182809b01ad 0x130c1de84a307b9)))))) (q (q (q (q (q (w 0xabc2e94083860a 0xfb41f782a6814b 0xf241ca823481af 0x3a60a1860a81cb) (w 0x168a081c2e70c15 0x9740f98771013a 0x234047829e8217 0xd6c1a4802d0132)) (q (w 0xc2412e82090406 0x1dec2a5408d841e 0x181404685af0216 0x10dc305408d86c2) (w 0x24c30483590e62 0x23e1b0857f041e 0x42e19183290779 0xc141e480df077d))) (q (q (w 0x44e226810d8b86 0xb5c0a787130e51 0x103c24d8211007a 0xf41b7850c807b) (w 0x45622185ca807b 0x1b9c139830f007a 0x43406f81130aee 0x170a01ec5d30462)) (q (w 0xc1406fc5d30892 0x1254250822a821b 0x46e0fc871e8227 0x1e5a099c1eb0581) (w 0x5740624143839e 0x16c425c81c8818b 0x5762c081fd0412 0x10fc09f807d0c39)))) (q (q (q (w 0xb1c0f585810896 0x187203ec2a50462 0x160403e813f8896 0x834114407d8ee2) (w 0xcd402f831e82c3 0x59e03a811682cb 0x4fe13a8093027d 0x17e20cfc15b0185)) (q (w 0x5942c041b3889a 0x75c0cc413f827e 0xa440b3853282cb 0xae415981190242) (w 0x2bc09880c302ca 0xcd402f8153027e 0xcd402f816482cf 0x1f2c0c7416582a6))) (q (q (w 0x76c299418f83ca 0x4fc02980b3031e 0xccc2d8833500be 0x59c115820b03fa) (w 0x63e0b281530616 0x5940c782f301e5 0xcd402f813f02ce 0x30e00380c280bf)) (q (w 0x82c148828d05d1 0x8ec0b1815d0c2e 0x2f411c805303fa 0x2cc293815d0c2e) (w 0x7f41958113044a 0x16c406181310456 0x834185805300be 0xc2c06181310456))))) (q (q (q (q (w 0x4c2029c0c5033e 0x1ac04380f300ea 0x14cc0d9812d072e 0x1d0c0eb81dd0c3a) (w 0x17c2c0813f0572 0x73408b40c380a6 0x1d4188804d02fe 0x1cc0ac8422809b)) (q (w 0x21c1458355037e 0xaca039c30b0102 0x103c03981d70f62 0x184c1e7800b009a) (w 0x1d43d7805d024a 0x14c02f813f000e 0x1ac0d940078232 0x46402f858101e6))) (q (q (w 0x1c098400b80a6 0x1e06182310016 0x30c00381210a65 0x2e21f8616800f) (w 0x160400385b1005e 0x1f42e3400780be 0x314345402f800e 0x1c2e38209012a)) (q (w 0x16c4097802e809b 0x1e00385c7009a 0xbc42c0869b0015 0xbe2e3812f054a) (w 0x1872026c2750431 0x10d430b402f805e 0x1532029c61d08d6 0x16c430e80930362)))) (q (q (q (w 0xbc23880530c2a 0x171c316861d0b8e 0x1604235800a805f 0x187426082a109b2) (w 0x46a005c02f0b8e 0xa84260800b049a 0x2e30e85c7005e 0x1a2a017c09f04f1)) (q (w 0x15c201405383fa 0x12ac25f81d280bb 0x1244277405f82ee 0xc02035c0ab0a06) (w 0x1ce2bf829507d2 0x47407e83cb0a7d 0x1d3414882b50232 0x1df42bf80010b02))) (q (q (w 0x1d602f83ef07da 0x42c084bf04e1 0x15dc03a827b0afe 0xb4c18d40758526) (w 0xdec2c6809308b2 0xf8c09283ff06ea 0x15f403a858300be 0x15fc0008581097e)) (q (w 0xd3203ac2930aee 0x15fc055808184f6 0xf8c03a82930aee 0xd2c109407580be) (w 0x5141b340878766 0xd5c04884230156 0x128c1f8851906ba 0xc7416587930ca6)))))))))) (q (q (q (w 0x1d42bf83cd01a6 0x24602f84ab02ee 0x2062bf83270101 0xc342c683e70425) (w 0x24429f83270102 0xf8c2c486dd06ca 0x4941fc805f0afe 0x14ac04e80b08103)) (q (w 0x1634136837f07b2 0xbf429f85ed061a 0xffc04083650aea 0x162409281770dba) (w 0x1d402f83e30af2 0x1df2040c3070afe 0x2cc1f783ed078a 0xc9c14985770446))) (q (w 0x16042bf853f00be 0x1d404085830046 0x1464177809a8123 0x1df41c083c5018e) (w 0x17c1f783ed01ae 0x160c048840d0792 0x1d401185810102 0xbf))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(1,2150098844208105591415719610859524),(2,1823994134176776196),(3,8449572657244570042420),(4,119860593524869),(5,117655261069376),(6,119860593524871),(7,119860593524883),(8,8449509611799938670644),(9,116008275722245),(10,17593863946245),(11,3136185197056112009221),(12,74357424422003927749820569),(14,134155922538689),(15,8265105167024954974260),(16,7674638256168252850309),(17,11275001896),(18,688182),(19,132506252279981),(20,123709421002838),(21,13423386765),(22,9002857885867223064628),(23,153825244086817491713834672318041129271300),(24,135256038228187),(25,1080990369507369161),(28,126459139260440),(29,15302574153),(30,72544072586067930839965760),(31,69823509836049005923197063),(32,16108011720),(33,118761685328007),(34,1085473623807041588),(36,9076901592632139636936),(37,132506655170695),(38,103907540246564),(40,125358688501846),(41,855785096552300595),(42,9076897086833086128180),(43,1080987620258488521),(44,900799095948648457),(45,262469585601320996808448745492),(46,8855450586257653694665),(47,15369306152),(52,1013428677844213920),(53,1085493409982455861),(56,123709488111769),(57,6198790609242459275296),(59,594281042293027104911529640089),(61,1491011),(62,7896075759441578475575),(63,15369691329),(65,1040450275608486089),(67,262471096758663081733174534164),(68,1013428677777105056),(69,16108011748),(70,963876434471452724),(71,132504103845940),(73,16175112380),(75,100067571884085),(76,131951194325124),(80,8302030248547539886145),(82,16107044928),(86,84122639949876),(87,84122639835188),(93,127003794268213),(94,9003051565391755378821),(95,118209782366374),(96,1040455223679312073),(100,828746454008995975),(101,101167352037529),(103,74356059178275094559817878),(106,1013431426019229760),(107,1013431426623283399),(108,1080982120351064196),(109,1040455773166428295),(110,9076834032590415126728),(111,131954818678848),(112,8523368657784785150085),(114,1085491219684466881),(116,8301904111467110260820),(117,14362542104),(122,1040449724912705683),(123,65289927187891973176582196),(126,1013428677844263072),(127,15101288664),(128,46733808115765),(129,12952846420),(130,105014165512252),(131,132505044328624),(132,35737685041177),(133,4990057139415789842536427450302601),(134,8855477605105363583040),(135,1040455223410835657),(138,1026926275740639296),(145,1085493419378917462),(153,8892199942722308997295),(154,9076770979995400216723),(158,68009752068149049088393352),(160,9003042556543166087317),(161,2150183025642303247206571399487492),(164,722987209224346665920328048644),(165,95119098552372),(166,106115557081140),(168,92919806599220),(169,125905424130100),(171,7121289984299857125428),(173,125905155432500),(175,1085485170691981398),(176,9002857885865209913396),(180,463918594066161671),(181,132506520920283),(184,1085494519158989001),(189,860288146155643045),(195,131956026753228),(201,16510673103),(205,477416199211622446),(206,15302574180),(208,9076622334260735811609),(209,119861130412236),(210,508960090381426753),(211,12483674284),(212,29138735996936),(215,122105677222655503324528672),(218,604187283133076589952284164256),(219,16376455388),(221,1099010815733571784),(222,727944410174865749708068012038),(223,15905955972),(227,9076770979991910400132),(229,135256105033917),(232,60754721230774898969837608),(233,16510779612),(234,972895726811005060),(236,508942495712141344),(239,1085480223628460205),(240,127008761372879),(244,132504104681649),(246,131956832166103),(247,14905446628856175190060),(256,32989040255001),(258,14362787894),(259,15034138720),(260,12282388532),(262,12013690932),(263,12953559092),(266,2150170654402971449652994518491156),(267,819720010548789301),(268,32989040255012),(270,3800421132487614603289),(271,1085498916937113684),(272,16108011688),(273,35735805804564),(274,846777896022474804),(275,9002857885867223318580),(276,9002857885867223187508),(281,116010759012502),(283,16107044951),(286,531454996156563478),(287,125909249663177),(288,74356059173768746019110964),(289,9076640358562769764518),(290,855785096552431766),(295,132505111355581),(296,14362869824),(297,101717107875892),(298,15436906696),(300,106115154313369),(302,106115288604724),(303,106115288473652),(304,101716168220724),(306,864792845495762997),(307,833265997897203765),(308,436896996301938708),(309,101166076821556),(313,1040449724711485590),(315,53332421566496),(318,2292174755704676234238833056997408),(319,97311141625888),(321,594276508784246998313030852660),(323,106115557072948),(324,73753330460574590503649332),(326,12684992564),(327,1040457422434017446),(329,12953387048),(331,35738289086489),(332,8855477605656192819332),(333,12953575596),(334,15436791910),(339,981902929958609095),(340,53329870921750),(342,1040432681274720422),(343,16107708528),(349,968358042323173508),(356,8302016736648811298949),(357,120411020517526),(358,131954818596918),(359,131956831617048),(360,131956831944768),(362,108311694327940),(363,109411205955716),(364,116008275722372),(365,124804368744580),(366,2213847997219260760069),(371,1892545),(373,127007486189713),(378,132506252411085),(379,900812291229392936),(381,1085493418036633776),(382,3911146639523953696793),(383,7933005276386017091719),(384,436901396831920160),(385,72846082648518057526624296),(387,11274813480),(388,2007092),(389,16443547700),(390,16175112244),(393,9002857885867558862900),(394,1031430429889265716),(395,53330676531260),(397,12685000756),(400,968389382095954073),(406,16174735412),(407,16174997556),(408,118210453495860),(411,132506252288153),(414,112709740839044),(415,14765531188),(416,2015295),(417,113809252466820),(419,120406322233476),(423,16174997711),(425,1108018012437807156),(431,1031427681043161140),(432,132504104542260),(435,35737684967444),(436,14429986988),(437,968375087236694163),(440,16175128628),(444,62128917159968),(450,981897982155882520),(468,15302459560),(469,15436906664),(479,118761685827734),(488,1892559),(492,52232909922324),(493,132506252320944),(494,127008761307337),(499,508960089911697440),(527,129757741613220),(562,125909249663140),(579,876598),(612,35737685082132),(624,1751936540138848260),(627,9076897086833690337458),(632,120411020517574),(635,3186983),(641,46733606690866),(643,819738700769837077),(644,1761463),(653,1026900988382969956),(654,1974503),(655,981897982156275784),(656,80273342496852),(657,864771401797632064),(669,436899746759057433),(670,1892527),(675,131956832133326),(676,684627416702812184),(682,106113073053720),(685,15436906537),(689,819735405523927094),(690,968379483134885942),(693,183),(696,120410953269398),(701,1035908187637710950),(712,16107995336),(725,1008886589873487968),(733,53332018733109),(736,127006881996966),(749,118211594469526),(753,16175112412),(757,32989040254996),(758,46733606707253),(760,828762948696899734),(762,35737685065760),(786,12819292332),(797,131956831862838),(798,382838957366747161),(802,531458844581601302),(804,35737819324441),(813,977365238222061640),(815,2015425),(816,101167352037526),(817,132506520780976),(818,1099010815599329476),(819,833201119059836952),(827,30240126828564),(832,968384434159108228),(835,106115221553305),(837,855785096552530070),(840,972890232944377992),(841,132505916776636),(845,16175128769),(846,7895931627206777421888),(847,53332488618001),(848,132507124932816),(849,123709555343565),(850,3726625148993857298457),(851,123709555343513),(854,7969822186295728988181),(858,16107765801),(860,9076897086833086128275),(861,531458844581601318),(864,53332018872373),(866,382835107062530056),(868,83015275585556),(869,118761685827737),(885,15033172022),(889,1008889885857849365),(891,106115490054289),(892,131956697645110),(894,65289927187904618030112904),(895,53330676531248),(896,1581239),(898,132506655170726),(901,869295895434641574),(902,15436677161),(903,1949911),(907,123709756727450),(909,16107995304),(914,12953559214),(917,16107995220),(920,16175128766),(922,1761473),(934,1761470),(935,1761343),(938,53332018855968),(941,16175128791),(944,118210385412150),(945,1035947774888738918),(946,1080947480969519125),(948,1085494518957662409),(950,16510755023),(960,2015404),(966,8412688185645274824836),(976,53332622876737),(979,1108009217821393049),(988,34088551882774),(1000,1085491220020125897),(1003,132506520928420),(1006,131956697989216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2079850,get4 s2079850 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2079850 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x17c09a81d10f19 0x17c38d4075879a 0x24602f83a88103 0x130c18280e100e9) (w 0x8c2c0805f0756 0xf2407f830280eb 0xcba04ac0230b02 0x160414985770202)) (q (w 0x17c2c282f70046 0x1d202fc0950afe 0xffc0398375079a 0xfa401185810f42) (w 0x160c04881250afe 0x8e040830700be 0x1761e480ff00b9 0x1a4a02fc3ed0141))) (q (q (w 0x11d40c3407387de 0x174387803307de 0xf2407f80e500eb 0x24600080288103) (w 0x66a04ac2750401 0x191411e85eb038a 0x88204dc4b70146 0x183404d808f011a)) (q (w 0x24407484270172 0xa607180810052 0x152c1e7813b0111 0x1a8c1c240818122) (w 0x3fc03a8395069e 0xa404080710792 0x1d613180228053 0x2442fb843d0205)))) (q (q (q (w 0x1542038c02900e2 0x1fc2a985570866 0x1c407583d1069e 0x6340df841e8103) (w 0x21409e80210056 0x861c4807903ee 0x99a015c4c30325 0x8609b86f70042)) (q (w 0x8402c81a90a61 0x28c071821b04ea 0xa411884450c12 0x242010c08103fe) (w 0x8601080598e6a 0xa401080590bed 0xa6c01385908043 0x42fc874d00fe))) (q (q (w 0x9e01485f70052 0x7625583ef0039 0x1e638b809709cd 0x130c03c801d030d) (w 0x164402084ab081e 0x7601080290462 0x5ac3b140798d36 0x7e41ed807904aa)) (q (w 0x10f40108029003a 0x76013844d0046 0x10f400e80910205 0xd84308401d804e) (w 0x40c10e80230876 0x1c42a5801d0c0a 0x16439a80290bee 0xa740dd8236803b))))) (q (q (q (q (w 0x12ac18c843d0892 0xd7c01140218076 0x2d405b84e0804f 0x1b1401b81bc8053) (w 0x13d427b8029047a 0x16ba014c4b70292 0xdfc34f403787d2 0xa60ff80288077)) (q (w 0x16619d834507e1 0xcdc028c12300a1 0xdfc3aa860480e3 0x46434e81390a66) (w 0x16c203cc5c70016 0x171c12f807d04b2 0x89203cc2b100f2 0xd4c144407d841e))) (q (q (w 0x97c25f80818612 0x6640114085815e 0x2140ad807c8113 0x1f603c80af04be) (w 0x4ec07b80450131 0x8a2042c3cb04be 0x2b41068309041e 0x1f4042825f0b56)) (q (w 0xd74267407d80f2 0x216184820f067e 0x111401180110c3d 0x17040a64011889a) (w 0x23e12f82c2811b 0x23c0a681790119 0x10f4310408d861e 0xbfc2fd808d011f)))) (q (q (q (w 0x442fd408d84be 0x8a008c25f05fe 0x4bc008409182a6 0xa6a008c07900fa) (w 0x4bc0468011050e 0x3ea008c07d00f2 0x4409d83cb0086 0x1e412f807d01a2)) (q (w 0x10e14381568023 0x6d402180f10531 0x1d3403f829b0102 0x21402c81870062) (w 0x83c25f8353067e 0xfe403c825f0612 0x2b40b040118022 0x10e34083c28063))) (q (q (w 0x116308812f0089 0x6d2008c0010021 0xc241078085062a 0x114097847b04be) (w 0x65401140118022 0x4240e18002808b 0x39c15c8035056a 0xe051827b01da)) (q (w 0xd6092811d0a9d 0x16629481290a69 0x1e6093812b0a9d 0x199203ec53b0a85) (w 0x742b1408d8956 0x10d42bd40978ad6 0x147c046851b0ed2 0x68c16a82db0132)))))) (q (q (q (q (q (w 0x2361a1833d068e 0xcf41a381d50345 0xc6407183d50686 0x68a046c3f9011a) (w 0xd1c04683850576 0x88a046c343067a 0x2cc1e585490152 0xb5c25f85db038e)) (q (w 0xcf41a381a305b2 0x25c29185210686 0x15a046c08d0b56 0x442aa4057872a) (w 0x16603c8058812f 0x1a203cc4bf01b9 0xa8c09940698792 0x27e10482408137))) (q (q (w 0x62050c3cd0505 0x12fc3c04019897e 0x1de1e68076815b 0x5a024c4950091) (w 0x7c40114017814e 0x2c60a58022814f 0x8a061c1e30045 0x95c01140c583f2)) (q (w 0x34612e8022818f 0x8a036c06d0045 0x194011406f80de 0x18e031802280cb) (w 0x8a06ec1510045 0x94c01140e184b6 0x3a60b6802281cb 0x8a078c16f0045)))) (q (q (q (w 0x5cc01140f382ea 0x3ee0a7802281ef 0x8a080c1550045 0x644011410384c2) (w 0x8e0cb80228213 0x602089c18502f9 0xcbc04c4117830a 0xd0c1a381a3011a)) (q (w 0x3dc216408d867a 0x44e0e681128237 0x10a208dc4c50235 0xb6c04c846b05ae) (w 0xdac0464099897a 0x3b2032c0e100ca 0xb74001405980b2 0xb02001c0a304f6))) (q (q (w 0x31c38540a381a2 0x2ec14e411d81ee 0x2cc3dc4121876a 0x1a2c1558116824f) (w 0x23407a821106d6 0x3e4033806f00c2 0x7f4281406181a6 0x12fc15a82910492)) (q (w 0x3bc253804280cf 0xc41128227015e 0x2bc06e82248087 0x19607b8064815f) (w 0x914125817b0045 0x3be260824281bb 0x45a06ec0dd0089 0x7d407780cf008e))))) (q (q (q (q (w 0xb0404d80c503d2 0x3a404f40478542 0x81a04fc287029a 0x1ac30f40cf865e) (w 0x181c0558367028e 0x17b4303406b819e 0x1c3a055c5c90dd6 0x11a067c31b08e2)) (q (w 0xc942b84047818e 0x2c414d40c78596 0x34007808c81df 0xfbc1f680098012) (w 0x171400e8024801b 0x74c24c87a6801f 0x7625f802b001a 0x4342d38127078d))) (q (q (w 0x4441df403d807a 0x1d3402e80d70792 0x29c246405d80d2 0xdc0d2408d88ba) (w 0x16cc2d385ad0b7a 0x119c07d841c81af 0xa4402940f58956 0xa34058831280a7)) (q (w 0x1722058c30901ca 0x19242a540f98bda 0x44617e8544821b 0x81208bc2fd0aad) (w 0x1042dd832f065a 0x40c19780068257 0x4ac12a80010bda 0x93c26d40078082)))) (q (q (q (w 0x24c1a7800906a2 0x1e425f82550bc6 0x185c21e85f880f3 0x1c1ea800100f2) (w 0x10f42fb40078082 0x1e00380798c16 0x4ae2e1843d0b99 0xbf42d34007800e)) (q (w 0x4c621a8142825b 0x1e003808f0bf5 0xa5a047c0e10df9 0x4ce2a1874d0522) (w 0x3f209ac49903a5 0x3f62a3874d020a 0x22082c0210c09 0x1db41e5801905ea))) (q (q (w 0x3200cc4bf0266 0x6209bc1d30eda 0x1c020856b0bda 0x3ac352819c8033) (w 0x642fc812300e2 0x6600380010082 0xd3c230800d09a5 0x69c137871680e3)) (q (w 0x1cc03884710012 0x1c63a6870f069e 0x10200cc27b0031 0x40288019065e) (w 0x9400cc041000e 0x14600681d2804b 0xf2c02484bf026d 0x1c404a832e8093))))))) (q (q (q (q (q (q (w 0x10401280490a96 0x17dc0828019000e 0x1cd4003c12b0032 0x96000800a8033) (w 0x1c158804108f6 0x16ca003c0790032 0xc8200cc5a70b76 0x1062e486c10736)) (q (w 0x34c020827b00cd 0x1bc047811901c2 0x6600c8007079a 0xb2c15380a703bd) (w 0xf3406686cb015a 0x1042f682d08083 0x1d8200cc0070032 0x442020c0ab0b76))) (q (q (w 0x8c403d85ed0b9e 0x6600c804101f2 0x1f44006c34f0019 0xce01980068083) (w 0x1c00c804100b9 0x132402983168033 0x34c030809d04f6 0x1712020c3cd01c2)) (q (w 0x6ac098404984f6 0x6c09285f5062e 0x16bc02485eb0432 0x6e2e2860d0082) (w 0x6c2a581290005 0x181c2e285d90c1a 0xe00c860b000e 0x171400183c901f9)))) (q (q (q (w 0x171413d8019000e 0x3420140198032 0xc1e48019072a 0x16ec1034003800e) (w 0x1a9a00cc003001b 0x185200dc0ff00ae 0x10e421a861d0246 0xc00c829d0002)) (q (w 0xc5a001c00304a2 0x5143eb849d0682 0x9d42b585af0432 0x18442e286070126) (w 0x87c35040198c12 0x182400c83950bc6 0x182c21c84350c22 0xc6a001c0070006))) (q (q (w 0x364123802d01d2 0x39405885f10c4a 0x6618484bf0412 0x141c3d0821500f9) (w 0x150c0948487006e 0x150c2d9812907ce 0xde00c85bc805b 0x9fa020c2fd0aa5)) (q (w 0x10c044811904ea 0x1bc1e681030142 0x12630c82fc8087 0xce001832f0065) (w 0xb4425f8043000d 0xc045830b0122 0xbf400c863a8087 0x18c42f48043059e))))) (q (q (q (q (w 0xc23d84390c42 0xcbc02182ce80a7 0xd9404340438006 0x1d941f487a107fe) (w 0xb4431386370252 0x14c021832f01c6 0x1872019c0330006 0x10e000829d0872)) (q (w 0x10d430a40538066 0x14c000829d061a 0x1842019c0330006 0x14e019860b0872) (w 0x182202bc12504ed 0x182c0018435061a 0x1822001c03300a6 0x1cd40014033886a))) (q (q (w 0x16da021c04300a7 0xfc202ec4b3096e 0x186042833f03da 0x9a033c2fd0a99) (w 0xaa2013c4c1013e 0x30c39240718172 0xa9409786870586 0x1e6001807380ea)) (q (w 0x152c39a80710c09 0x1c6001860700f2 0x1c042d740798086 0x3c021800300f2) (w 0x1e600180430562 0xba030c00300c2 0x47c1348379002a 0x18430280b902d2)))) (q (q (q (w 0x182c2ec860d0c0e 0x1e4008854b055e 0x16bc00780430006 0x5602180030562) (w 0x1e400a80270065 0x5600180430c16 0xac42a186670d0d 0x9e0018015018a)) (q (w 0x1174044810b083d 0x241d2836901f6 0x12fc062810705f6 0x19dc356823a805f) (w 0x224011814502c6 0xe40ff806f079a 0x8e02e80c5005e 0x2341488127018d))) (q (q (w 0xbec004836909b6 0xe425f80c5020e 0x1c013802300ea 0xac40128003002a) (w 0x8e001801508f6 0x22408480630305 0x812013c0c50136 0x2c1ce821700b6)) (q (w 0x17401180a900a6 0x11ec00182b100f6 0x72c023400b802a 0x2c00a80238982) (w 0x1c42d7400b8006 0xc158800f0016 0xc00a80230016 0x28c07780268017)))))) (q (q (q (q (q (w 0x83c38080d1018a 0x1c00180150016 0x37c2f682cc8007 0x38403280dc800f) (w 0x103c06d80f701a6 0x34c07086608017 0xc07b85bb0a9e 0x15140058114802b)) (q (w 0x12f400a85c30ba6 0x682005c003000e 0x5600184bd01ee 0x542b282330781) (w 0x12f400580e307aa 0xc00380f70462 0x2e07080ca800f 0x1e003800d01bd))) (q (q (w 0x7400ac5ed0a85 0x4ca011c0070006 0x8e01185ed01c6 0xa4406a81350079) (w 0x12f4011874d07a2 0x942003c0070006 0x15ac00382cd0bda 0x26408080bc800f)) (q (w 0x240d383a50d72 0x103c11f84ab01ea 0xf7414780f101e6 0x61a011c4bd081e) (w 0xf3427880830d22 0x54013c30500de 0x13c0368058802b 0x110431b81ee805f)))) (q (q (q (w 0x58c00280290d76 0x11405a80b7002e 0x6b40a280e701da 0x18f433b8129005e) (w 0x2a437c87dd096e 0x1ec0118265002a 0x2fa00ac027084e 0x5e07b811b094a)) (q (w 0x4b200ac305002a 0x9c2a285cf0b7e 0xc1400a85c9002e 0x3400ac003000e) (w 0xb62006c01504a2 0xefc16483a7007e 0xf240608305021e 0x15ac2f68204802b))) (q (q (w 0x340018007002a 0x1c006801504a2 0x147400140078006 0x1e00182e7000e) (w 0x36003801901ad 0xdc00c802d0b4d 0xc0068027000e 0x39407b82ac801b)) (q (w 0x1d6c00640158412 0x504135400d8006 0x1644184840f0122 0x1c0018103004e) (w 0x15429e81a6802f 0x7842328187074a 0x12f4207809101ea 0xc00385910612))))) (q (q (q (q (w 0x18ac17e85508033 0x9f2013c23100f6 0x1ec1f487a10602 0x9a014c3e70462) (w 0xc00c80230882 0x45a013c00d002e 0x8c403d80270c6e 0x4a013c017001a)) (q (w 0xf1c00280f3074e 0x2cc05b80b504e6 0x1bcc0ec81af01ce 0x1724313854f006a) (w 0x1ec25e80270c46 0xc1400b800d0462 0xc3ad80030032 0x187422485f8800b))) (q (q (w 0xc419e400d8002 0x32418d8187015e 0xf6404e853d05d6 0xec014853307ae) (w 0x40c00f83e9024a 0x81418486190c3a 0x3403385c7002a 0x177430c8015040a)) (q (w 0x1400380030002 0xdc2002c005040e 0x160018005000e 0x12006c2090239) (w 0x5e2c8801380fe 0x27408c86c90ae1 0x2040da802b0012 0x4c042820f0612)))) (q (q (q (w 0x1c06884bd012e 0x1400b8003060a 0x812004c0030a3a 0x1ec00080970092) (w 0xc0038005001a 0x1600482070012 0x12f418483d100a1 0x1400380030013)) (q (w 0x8c22485f6800b 0x1cac00286110006 0x3dc0054007800a 0xfd41fe400b8006) (w 0x15c1bc827d06ee 0x2c2d7800d824a 0x183400184270242 0x1c30286110bb2))) (q (q (w 0x2e00285c50c0e 0x1cc00540138e6a 0x4c05d86048017 0x147400280030016) (w 0x196c00d400b8006 0x7430280210bee 0x1400583f90006 0x16bc005800f021a)) (q (w 0x32005c0050ad6 0x181c30885d90c1a 0x2c00a85af0c0a 0x1e00280070006) (w 0x12f4003865f0b89 0x6da003c0050006 0xc18483d100be 0x1400386110016)))))))) (q (q (q (q (w 0xdc40028007001e 0x112c001c0030016 0x16f42f680a4800b 0x16f2003c0050a12) (w 0x430e400b85fa 0x1e003800d800a 0x3e002856b0b79 0x61a009c43f0c69)) (q (w 0x1dc14c84f105da 0x1ad41e683050106 0xfa409283ff06ea 0x142e986270026) (w 0x17cc00781170006 0x3e00286270c6e 0x442ab83310015 0x17cc0038627001e))) (q (q (w 0x4a005c0050c6e 0x2c00180070012 0x1842002c00d000a 0x1600180050896) (w 0x1d82003c2750125 0x10fc0af40098e6a 0xc14880050002 0x5c4103400b8e9e)) (q (w 0x111c31085fb0c3e 0x14001843f089a 0x1d34398829c801b 0x3e0028003087e) (w 0x4e00586ff0dd5 0x44a00ac00b0dfd 0x1200bc7050096 0x5600a800300d6)))) (q (q (q (w 0x9200cc2a50b99 0x26002847b0012 0x1c10c40138026 0x156c25b86bb0312) (w 0x1c0088040800f 0x2c00286310b9a 0x8c403d800d087e 0x1e00a80130006)) (q (w 0x1c006c51d0009 0x46415b8018800f 0x2c14e870d00d2 0x1c0078003087e) (w 0x198a003c0050a3a 0x240ee8539072e 0xc21f855b0e1a 0x2600381d7000a))) (q (q (w 0x24c02680cf0125 0x62c2ad80010c2e 0x140018009087e 0x137a000c00d000e) (w 0x11ac25e856b002e 0x182c00284470c12 0x8003087e 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h60 h64 h79 h81 h106 h111 h126 h127 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2079850 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z1242 57),Z2472,Z4109⟩,⟨Z400,Z1527,Z2901,Z400⟩,⟨(R u79 Z660 79),Z1796,Z3521,(R u79 Z660 79)⟩,⟨(R Z985 u81 81),Z2042,Z4024,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z62 65),Z1331,(R Z2591 u116 116),Z4134⟩,⟨Z463,(R u127 Z1586 127),(R u121 Z2938 121),Z463⟩,⟨(R u14 Z791 14),Z1845,Z3854,(R u14 Z791 14)⟩,⟨(R u85 Z1066 85),(R u57 Z2074 57),Z4044,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1376,(R u60 (R u52 Z2658 52) 60),(R u65 Z117 65)⟩,⟨(R Z534 u15 15),(R Z1654 u128 128),(R u127 (R u121 Z3038 121) 127),(R Z534 u15 15)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1892 101),Z3923,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1130 21),(R Z2219 u111 111),Z4066,(R u21 Z1130 21)⟩⟩,⟨⟨Z176,Z1434,(R u126 Z2794 126),Z176⟩,⟨Z558,Z1726,Z3317,Z558⟩,⟨(R Z934 u81 81),(R u101 Z1941 101),Z3989,(R Z934 u81 81)⟩,⟨Z1202,(R (R Z2325 u111 111) u125 125),Z4085,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1265 121),(R (R Z2485 u111 111) u128 128),(R Z4116 u106 106)⟩,⟨Z405,(R u126 Z1539 126),(R Z2909 u128 128),Z405⟩,⟨(R u14 Z690 14),Z1801,Z3610,(R u14 Z690 14)⟩,⟨(R u52 Z993 52),Z2046,Z4028,(R u52 Z993 52)⟩⟩,⟨⟨(R u65 Z66 65),Z1337,(R Z2641 u116 116),Z4141⟩,⟨Z475,(R u127 (R u79 Z1595 79) 127),(R (R u121 Z2945 121) u125 125),Z475⟩,⟨Z796,Z1859,Z3895,Z796⟩,⟨Z1076,(R u121 Z2109 121),Z4051,Z1076⟩⟩,⟨⟨(R u65 Z129 65),Z1390,(R u60 (R u52 Z2664 52) 60),(R u65 Z129 65)⟩,⟨(R u79 Z543 79),(R Z1658 u128 128),(R (R Z3129 u62 62) u63 63),(R u79 Z543 79)⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),Z3927,Z906⟩,⟨(R u85 Z1157 85),Z2254,Z4070,(R u85 Z1157 85)⟩⟩,⟨⟨Z184,(R u21 Z1449 21),Z2802,Z184⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1735,Z3325,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z956,(R u101 Z1985 101),Z3997,Z956⟩,⟨Z1216,(R u14 Z2342 14),Z4089,Z1216⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u121 Z1277 121),(R Z2537 u81 81),(R Z4120 u106 106)⟩,⟨(R u65 Z441 65),Z1553,(R u57 Z2928 57),(R u65 Z441 65)⟩,⟨(R u79 Z756 79),Z1812,Z3665,(R u79 Z756 79)⟩,⟨(R Z1037 u116 116),Z2051,Z4036,(R Z1037 u116 116)⟩⟩,⟨⟨(R u65 Z71 65),Z1341,Z2646,Z4148⟩,⟨(R (R Z510 u78 78) u106 106),Z1606,Z2999,(R (R Z510 u78 78) u106 106)⟩,⟨(R u79 Z810 79),(R Z1869 u116 116),(R Z3907 u106 106),(R u79 Z810 79)⟩,⟨(R u85 Z1104 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z4055,(R u85 Z1104 85)⟩⟩,⟨⟨Z149,Z1421,(R u37 (R u21 Z2720 21) 37),Z149⟩,⟨Z547,(R u37 (R u1 Z1677 1) 37),(R (R u126 (R Z3207 u125 125) 126) u128 128),Z547⟩,⟨Z923,(R u101 Z1933 101),Z3932,Z923⟩,⟨(R u85 Z1169 85),(R (R Z2270 u106 106) u124 124),Z4074,(R u85 Z1169 85)⟩⟩,⟨⟨Z190,(R u85 Z1490 85),(R u127 Z2841 127),Z190⟩,⟨Z604,Z1757,Z3425,Z604⟩,⟨Z970,(R u101 Z1997 101),Z4009,Z970⟩,⟨Z1221,(R (R Z2377 u78 78) u106 106),Z4093,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2587,Z4127⟩,⟨(R u65 Z450 65),Z1580,(R u121 Z2933 121),(R u65 Z450 65)⟩,⟨Z777,Z1818,Z3755,Z777⟩,⟨(R Z1041 u116 116),Z2060,Z4040,(R Z1041 u116 116)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1364 u28 28) u155 155),(R u60 (R u52 Z2652 52) 60),Z4155⟩,⟨Z522,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z3014 57),Z522⟩,⟨Z820,(R u37 (R Z1888 u5 5) 37),Z3911,Z820⟩,⟨(R u85 Z1108 85),(R (R Z2193 u44 44) u171 171),Z4059,(R u85 Z1108 85)⟩⟩,⟨⟨Z159,Z1426,(R u126 Z2790 126),Z159⟩,⟨Z554,(R u101 (R u65 Z1703 65) 101),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z554⟩,⟨Z927,(R u101 Z1937 101),Z3981,Z927⟩,⟨Z1191,(R u37 Z2278 37),(R Z4081 u106 106),Z1191⟩⟩,⟨⟨(R u79 Z335 79),Z1511,Z2855,(R u79 Z335 79)⟩,⟨Z615,Z1765,Z3500,Z615⟩,⟨Z981,Z2025,Z4020,Z981⟩,⟨Z1226,Z2435,Z4104,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z1245 57),(R (R Z2482 u111 111) u128 128),Z4110⟩,⟨Z401,(R u126 Z1530 126),(R (R Z2906 u116 116) u128 128),Z401⟩,⟨(R (R Z669 u69 69) u78 78),Z1797,Z3522,(R (R Z669 u69 69) u78 78)⟩,⟨(R Z988 u81 81),Z2043,Z4025,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z63 65),Z1334,Z2592,Z4135⟩,⟨(R u14 Z471 14),(R u127 Z1588 127),(R u121 Z2942 121),(R u14 Z471 14)⟩,⟨(R u14 Z792 14),Z1848,Z3866,(R u14 Z792 14)⟩,⟨(R u85 Z1068 85),(R u57 Z2080 57),Z4045,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1384,(R u52 Z2659 52),(R u65 Z118 65)⟩,⟨(R u79 Z539 79),(R Z1655 u128 128),(R u121 Z3039 121),(R u79 Z539 79)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),Z3924,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1131 21),Z2220,Z4067,(R u21 Z1131 21)⟩⟩,⟨⟨Z177,Z1437,Z2795,Z177⟩,⟨Z565,Z1727,Z3318,Z565⟩,⟨Z936,Z1958,Z3990,Z936⟩,⟨Z1213,Z2329,Z4086,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1268 121),(R (R Z2486 u111 111) u128 128),(R Z4117 u106 106)⟩,⟨(R Z429 u137 137),(R u126 Z1541 126),(R (R Z2910 u116 116) u128 128),(R Z429 u137 137)⟩,⟨(R u79 Z751 79),Z1808,Z3632,(R u79 Z751 79)⟩,⟨(R u52 Z1002 52),Z2048,Z4029,(R u52 Z1002 52)⟩⟩,⟨⟨(R u65 Z68 65),Z1338,(R Z2642 u116 116),Z4142⟩,⟨(R u14 Z478 14),(R u127 Z1597 127),(R u126 (R u121 Z2977 121) 126),(R u14 Z478 14)⟩,⟨Z797,(R Z1865 u116 116),Z3900,Z797⟩,⟨(R u21 Z1077 21),(R Z2112 u106 106),Z4052,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1391,(R u60 (R u52 Z2665 52) 60),(R u65 Z130 65)⟩,⟨(R u79 Z544 79),Z1659,(R u126 Z3204 126),(R u79 Z544 79)⟩,⟨Z920,(R u37 Z1906 37),(R Z3929 u106 106),Z920⟩,⟨(R u85 Z1159 85),Z2256,Z4071,(R u85 Z1159 85)⟩⟩,⟨⟨Z185,(R u85 Z1475 85),(R u127 Z2837 127),Z185⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1750,Z3327,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z959,(R u101 Z1987 101),Z4001,Z959⟩,⟨Z1217,(R u14 Z2344 14),Z4090,Z1217⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1280 121),Z2541,Z4124⟩,⟨(R u65 Z443 65),Z1554,(R (R (R u57 Z2929 57) u58 58) u185 185),(R u65 Z443 65)⟩,⟨(R (R u79 Z772 79) u111 111),Z1813,Z3668,(R (R u79 Z772 79) u111 111)⟩,⟨(R Z1038 u116 116),Z2052,Z4037,(R Z1038 u116 116)⟩⟩,⟨⟨Z88,Z1353,(R u52 Z2648 52),Z4149⟩,⟨Z512,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 (R u57 Z3001 57) 60),Z512⟩,⟨(R u79 Z811 79),(R Z1870 u116 116),Z3908,(R u79 Z811 79)⟩,⟨(R u85 Z1105 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z4056,(R u85 Z1105 85)⟩⟩,⟨⟨Z150,Z1422,(R u101 (R u85 Z2736 85) 101),Z150⟩,⟨Z548,(R u37 (R u1 Z1678 1) 37),(R (R u126 (R Z3208 u125 125) 126) u128 128),Z548⟩,⟨Z924,(R u101 Z1934 101),Z3933,Z924⟩,⟨(R u85 Z1170 85),(R (R Z2273 u106 106) u124 124),Z4075,(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1496 u125 125),Z2842,(R (R Z298 u69 69) u78 78)⟩,⟨Z612,(R Z1760 u106 106),Z3430,Z612⟩,⟨Z971,(R Z2009 u111 111),Z4017,Z971⟩,⟨Z1222,Z2383,Z4095,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2588 u116 116),Z4128⟩,⟨Z455,(R u127 Z1583 127),(R u121 Z2934 121),Z455⟩,⟨(R u14 Z788 14),Z1822,Z3756,(R u14 Z788 14)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2064,Z4041,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1365 u28 28) u155 155),(R u52 Z2653 52),(R u1 Z102 1)⟩,⟨Z528,Z1633,(R u57 Z3015 57),Z528⟩,⟨Z822,(R u101 Z1889 101),Z3913,Z822⟩,⟨(R u85 Z1109 85),(R (R Z2194 u44 44) u171 171),Z4060,(R u85 Z1109 85)⟩⟩,⟨⟨Z164,Z1428,Z2791,Z164⟩,⟨(R u79 Z555 79),(R u101 (R u65 Z1704 65) 101),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R u79 Z555 79)⟩,⟨Z929,(R u101 Z1938 101),Z3983,Z929⟩,⟨Z1197,(R u37 Z2287 37),(R Z4082 u106 106),Z1197⟩⟩,⟨⟨(R u79 Z343 79),(R u14 Z1512 14),Z2859,(R u79 Z343 79)⟩,⟨Z616,Z1773,Z3505,Z616⟩,⟨Z982,Z2028,Z4021,Z982⟩,⟨Z1227,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4105,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1248 57),(R Z2483 u111 111),(R Z4114 u106 106)⟩,⟨Z403,(R u126 Z1533 126),(R (R Z2907 u116 116) u128 128),Z403⟩,⟨(R u14 Z681 14),Z1799,Z3524,(R u14 Z681 14)⟩,⟨Z989,Z2044,Z4026,Z989⟩⟩,⟨⟨(R u65 Z64 65),Z1335,(R Z2593 u116 116),Z4136⟩,⟨(R u14 Z472 14),(R u127 (R u79 Z1589 79) 127),(R u121 Z2943 121),(R u14 Z472 14)⟩,⟨(R u14 Z793 14),Z1849,Z3868,(R u14 Z793 14)⟩,⟨(R u85 Z1073 85),(R u121 Z2102 121),Z4046,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1388,(R u60 (R u52 Z2661 52) 60),(R u65 Z127 65)⟩,⟨Z541,(R Z1656 u128 128),(R u121 Z3040 121),Z541⟩,⟨Z883,(R u101 Z1895 101),Z3925,Z883⟩,⟨(R u21 Z1140 21),(R Z2221 u111 111),(R Z4068 u106 106),(R u21 Z1140 21)⟩⟩,⟨⟨Z181,(R Z1443 u124 124),(R u126 Z2796 126),Z181⟩,⟨Z570,Z1729,Z3321,Z570⟩,⟨Z944,(R u37 Z1960 37),Z3993,Z944⟩,⟨Z1214,(R u14 Z2333 14),Z4087,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1271 121),(R Z2487 u128 128),(R Z4118 u106 106)⟩,⟨(R u65 Z434 65),(R u126 Z1544 126),(R (R Z2911 u116 116) u128 128),(R u65 Z434 65)⟩,⟨(R u79 Z752 79),Z1809,Z3635,(R u79 Z752 79)⟩,⟨Z1029,Z2049,Z4030,Z1029⟩⟩,⟨⟨(R u65 Z69 65),Z1339,(R Z2644 u116 116),Z4143⟩,⟨Z488,(R u127 (R u79 Z1598 79) 127),(R u126 (R u121 Z2979 121) 126),Z488⟩,⟨(R u79 Z808 79),Z1866,Z3901,(R u79 Z808 79)⟩,⟨(R u21 Z1081 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z4053,(R u21 Z1081 21)⟩⟩,⟨⟨Z139,Z1392,(R u60 (R u52 Z2667 52) 60),Z139⟩,⟨(R u79 Z545 79),(R u37 (R u1 Z1666 1) 37),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R u79 Z545 79)⟩,⟨Z921,(R u37 Z1910 37),Z3930,Z921⟩,⟨(R u85 Z1166 85),Z2258,Z4072,(R u85 Z1166 85)⟩⟩,⟨⟨Z186,(R u85 Z1481 85),Z2839,Z186⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1751,Z3328,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z967,(R u101 Z1988 101),Z4003,Z967⟩,⟨Z1219,(R u126 Z2358 126),Z4091,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1282 u81 81),(R u52 Z2557 52),Z4125⟩,⟨(R u65 Z447 65),Z1558,(R u121 Z2930 121),(R u65 Z447 65)⟩,⟨(R (R u79 Z773 79) u111 111),Z1814,Z3670,(R (R u79 Z773 79) u111 111)⟩,⟨(R Z1039 u116 116),Z2054,Z4038,(R Z1039 u116 116)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1362 u28 28) u155 155),(R u60 (R u52 Z2649 52) 60),Z4150⟩,⟨Z515,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 (R u57 Z3002 57) 60),Z515⟩,⟨(R u79 Z812 79),(R u37 Z1878 37),Z3909,(R u79 Z812 79)⟩,⟨(R u85 Z1106 85),Z2170,Z4057,(R u85 Z1106 85)⟩⟩,⟨⟨Z155,Z1423,(R u101 (R u85 Z2742 85) 101),Z155⟩,⟨(R u79 Z550 79),(R u101 (R u65 Z1692 65) 101),(R u126 (R Z3209 u125 125) 126),(R u79 Z550 79)⟩,⟨Z925,(R u101 Z1935 101),Z3935,Z925⟩,⟨Z1180,(R (R Z2275 u106 106) u124 124),Z4079,Z1180⟩⟩,⟨⟨(R u79 Z331 79),Z1500,(R u127 Z2849 127),(R u79 Z331 79)⟩,⟨Z613,(R Z1762 u106 106),Z3488,Z613⟩,⟨Z972,Z2011,Z4018,Z972⟩,⟨Z1223,Z2387,Z4096,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2589 u116 116),Z4129⟩,⟨Z459,Z1584,(R u121 Z2936 121),Z459⟩,⟨(R u14 Z789 14),Z1825,Z3757,(R u14 Z789 14)⟩,⟨(R u85 Z1060 85),(R u57 Z2067 57),Z4042,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1366 u28 28) u155 155),(R u60 (R u52 Z2655 52) 60),(R u1 Z104 1)⟩,⟨Z532,Z1634,(R u127 (R u121 Z3036 121) 127),Z532⟩,⟨Z823,(R u101 Z1890 101),Z3920,Z823⟩,⟨(R u85 Z1111 85),(R Z2217 u111 111),Z4061,(R u85 Z1111 85)⟩⟩,⟨⟨Z172,Z1431,Z2792,Z172⟩,⟨(R u79 Z556 79),Z1712,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R u79 Z556 79)⟩,⟨(R Z930 u81 81),(R u101 Z1939 101),Z3985,(R Z930 u81 81)⟩,⟨Z1199,(R u101 Z2311 101),Z4083,Z1199⟩⟩,⟨⟨(R u79 Z344 79),(R u14 Z1514 14),Z2888,(R u79 Z344 79)⟩,⟨Z617,Z1785,Z3517,Z617⟩,⟨(R Z983 u81 81),Z2029,Z4022,(R Z983 u81 81)⟩,⟨Z1235,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4106,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1251 57),(R (R Z2484 u111 111) u128 128),(R Z4115 u106 106)⟩,⟨Z404,Z1537,(R Z2908 u116 116),Z404⟩,⟨(R u14 Z684 14),Z1800,Z3525,(R u14 Z684 14)⟩,⟨Z992,Z2045,Z4027,Z992⟩⟩,⟨⟨(R u65 Z65 65),Z1336,Z2594,Z4137⟩,⟨Z474,(R u127 Z1592 127),(R u121 Z2944 121),Z474⟩,⟨Z794,Z1857,Z3871,Z794⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u121 Z2106 121),Z4050,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1389,(R u60 (R u52 Z2662 52) 60),(R u65 Z128 65)⟩,⟨Z542,(R Z1657 u128 128),(R u121 Z3041 121),Z542⟩,⟨Z898,(R u101 Z1898 101),Z3926,Z898⟩,⟨(R u85 Z1156 85),(R Z2222 u111 111),Z4069,(R u85 Z1156 85)⟩⟩,⟨⟨Z182,(R Z1444 u124 124),(R u126 Z2797 126),Z182⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1732,Z3322,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z945,(R u37 Z1969 37),(R Z3995 u106 106),Z945⟩,⟨Z1215,Z2340,Z4088,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1274 121),(R u121 Z2516 121),(R Z4119 u106 106)⟩,⟨(R u65 Z437 65),(R Z1547 u78 78),(R u57 Z2922 57),(R u65 Z437 65)⟩,⟨(R u79 Z753 79),Z1811,Z3651,(R u79 Z753 79)⟩,⟨Z1036,Z2050,Z4035,Z1036⟩⟩,⟨⟨(R u65 Z70 65),Z1340,(R Z2645 u116 116),Z4144⟩,⟨Z499,(R u127 (R u79 Z1599 79) 127),(R u121 Z2981 121),Z499⟩,⟨(R u79 Z809 79),(R Z1868 u116 116),Z3904,(R u79 Z809 79)⟩,⟨(R u85 Z1103 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z4054 u106 106),(R u85 Z1103 85)⟩⟩,⟨⟨Z141,Z1393,(R u37 (R u21 Z2719 21) 37),Z141⟩,⟨Z546,(R u37 (R u1 Z1672 1) 37),(R (R u126 (R Z3206 u125 125) 126) u128 128),Z546⟩,⟨Z922,(R u101 Z1932 101),Z3931,Z922⟩,⟨(R u85 Z1168 85),Z2267,Z4073,(R u85 Z1168 85)⟩⟩,⟨⟨Z187,(R u85 Z1487 85),(R u127 Z2840 127),Z187⟩,⟨Z592,Z1754,Z3353,Z592⟩,⟨Z969,(R u101 Z1996 101),Z4006,Z969⟩,⟨Z1220,(R u126 Z2369 126),Z4092,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1288,Z2586,Z4126⟩,⟨(R u65 Z449 65),(R (R Z1577 u15 15) u63 63),(R u121 Z2932 121),(R u65 Z449 65)⟩,⟨(R (R u79 Z775 79) u111 111),Z1817,Z3753,(R (R u79 Z775 79) u111 111)⟩,⟨(R Z1040 u116 116),Z2056,(R Z4039 u106 106),(R Z1040 u116 116)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1363 u28 28) u155 155),(R u52 Z2651 52),Z4154⟩,⟨Z520,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 (R u57 Z3003 57) 60),Z520⟩,⟨(R u79 Z813 79),(R u37 Z1882 37),Z3910,(R u79 Z813 79)⟩,⟨(R u85 Z1107 85),(R (R Z2191 u44 44) u171 171),Z4058,(R u85 Z1107 85)⟩⟩,⟨⟨Z158,Z1425,(R u101 (R u85 Z2745 85) 101),Z158⟩,⟨(R u79 Z551 79),(R u101 (R u65 Z1698 65) 101),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R u79 Z551 79)⟩,⟨Z926,(R u101 Z1936 101),Z3936,Z926⟩,⟨Z1182,Z2276,Z4080,Z1182⟩⟩,⟨⟨Z333,(R u14 Z1503 14),(R u127 Z2850 127),Z333⟩,⟨Z614,(R Z1763 u106 106),Z3498,Z614⟩,⟨Z980,Z2019,Z4019,Z980⟩,⟨Z1225,(R (R Z2406 u15 15) u63 63),(R Z4103 u106 106),Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2590 u116 116),Z4133⟩,⟨(R u14 Z460 14),(R u79 Z1585 79),(R u121 Z2937 121),(R u14 Z460 14)⟩,⟨(R u14 Z790 14),(R (R Z1840 u44 44) u164 164),Z3823,(R u14 Z790 14)⟩,⟨(R u85 Z1062 85),(R u57 Z2070 57),Z4043,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1372,(R u60 (R u52 Z2656 52) 60),(R u65 Z116 65)⟩,⟨(R Z533 u15 15),Z1637,(R u127 (R u121 Z3037 121) 127),(R Z533 u15 15)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),Z3922,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1112 85),(R Z2218 u111 111),Z4065,(R u85 Z1112 85)⟩⟩,⟨⟨Z175,Z1432,(R u126 Z2793 126),Z175⟩,⟨(R u79 Z557 79),Z1723,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u79 Z557 79)⟩,⟨(R Z932 u81 81),(R u101 Z1940 101),Z3987,(R Z932 u81 81)⟩,⟨Z1200,(R u101 Z2320 101),Z4084,Z1200⟩⟩,⟨⟨(R Z349 u69 69),(R u14 Z1517 14),Z2889,(R Z349 u69 69)⟩,⟨(R u79 Z657 79),Z1788,Z3519,(R u79 Z657 79)⟩,⟨(R Z984 u81 81),Z2031,(R Z4023 u106 106),(R Z984 u81 81)⟩,⟨(R u57 Z1239 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4107,(R u57 Z1239 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
