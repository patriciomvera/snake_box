import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (lf 548869) (lf 3557187603) (lf 123710025097375) (lf 85771570872336)) (node (lf 918828892453707908) (lf 103915996946589) (lf 7449927727) (lf 15033172003)) (node (lf 1261021641035644936) (lf 40136939708425) (lf 3416479) (lf 136354475212896)) (node (lf 811043) (lf 14698586323) (lf 3293511) (lf 811043))) (node (node (lf 2483101701) (lf 103916265447603) (lf 193520556802128) (lf 13087473688)) (node (lf 945853788618670227) (lf 12819292335) (lf 811059) (lf 126455917625396)) (node (lf 981871590655615122) (lf 1794253) (lf 3490073) (lf 981871590655615122)) (node (lf 3691372583) (lf 122609976631447) (lf 3277149) (lf 3691372583))) (node (node (lf 11208302727) (lf 105015777091735) (lf 1612349146651181126) (lf 14228357148)) (node (lf 30238247673863) (lf 1859779) (lf 25233924212) (lf 14362001475)) (node (lf 1302559) (lf 1695823) (lf 3195179) (lf 1302559)) (node (lf 10994736881380318609442) (lf 53332555816989) (lf 3408231) (lf 10994736881380318609442))) (node (node (lf 4899151881) (lf 8254906427) (lf 15638249672) (lf 123155906297886)) (node (lf 118208171548823) (lf 56630687948871) (lf 17181819070) (lf 15772221512)) (node (lf 88521357631633) (lf 53331750412361) (lf 3277117) (lf 88521357631633)) (node (lf 15906218149) (lf 14832738461) (lf 3391859) (lf 15906218149)))) (node (node (node (lf 1106053) (lf 12550840499) (lf 14967070879) (lf 9664225296)) (node (lf 113810124955783) (lf 851282596235411612) (lf 16040714415) (lf 1925155)) (node (lf 828750302635278472) (lf 1477224663142154248) (lf 3383707) (lf 16644923512)) (node (lf 1859747) (lf 120960574963908) (lf 3490121) (lf 1859747))) (node (node (lf 11074084997) (lf 103366241173668) (lf 1153045214430625952) (lf 123155503644696)) (node (lf 29139004497941) (lf 21475344444) (lf 1859763) (lf 13087719478)) (node (lf 1286173) (lf 5436448837) (lf 3359007) (lf 1286173)) (node (lf 6912532487) (lf 122060220711062) (lf 3408225) (lf 6912532487))) (node (node (lf 1122313) (lf 828762948696850582) (lf 128108608643271) (lf 10469859356)) (node (lf 47830836371475) (lf 11953832472922519257092) (lf 17181909176) (lf 15435874371)) (node (lf 105014166282391) (lf 7449731143) (lf 3326251) (lf 105014166282391)) (node (lf 1433763) (lf 123709890977949) (lf 3539303) (lf 1433763))) (node (node (lf 110511187370119) (lf 12550824091) (lf 876643) (lf 12080930868)) (node (lf 100615985488019) (lf 118211393167559) (lf 2105593) (lf 15436775526)) (node (lf 123705863954577) (lf 5436416017) (lf 3375425) (lf 123705863954577)) (node (lf 8707709976289488437388) (lf 53332690034719) (lf 3424633) (lf 8707709976289488437388)))) (node (node (node (lf 1204359) (lf 1482805) (lf 14966972575) (lf 136349106503696)) (node (lf 7674566190327676371080) (lf 4228309039) (lf 24696963180) (lf 16644333688)) (node (lf 828750302635278472) (lf 936859236700815496) (lf 3178773) (lf 828750302635278472)) (node (lf 3557072901) (lf 14765695172) (lf 3260747) (lf 3557072901))) (node (node (lf 13221798021) (lf 34638307581975) (lf 7315431461) (lf 136349643374616)) (node (lf 10182836931262867980292) (lf 1597507) (lf 8121131061) (lf 123157516910646)) (node (lf 10478164980977407000588) (lf 7315628109) (lf 3227943) (lf 10478164980977407000588)) (node (lf 127005875364007) (lf 6241869907) (lf 3514795) (lf 127005875364007))) (node (node (lf 40133852209159) (lf 136901614297269) (lf 131407143526599) (lf 10940039198)) (node (lf 47832447049751) (lf 117111747289221) (lf 17248788669) (lf 1597547)) (node (lf 105014032031887) (lf 16040730831) (lf 3506485) (lf 105014032031887)) (node (lf 1053944579064430754) (lf 123709890928845) (lf 3375473) (lf 1053944579064430754))) (node (node (lf 110511187435657) (lf 4094124061) (lf 1925347) (lf 1335363)) (node (lf 118208171532423) (lf 118210990497927) (lf 3162371) (lf 123159664394326)) (node (lf 123705863905425) (lf 123709085556937) (lf 3506497) (lf 123705863905425)) (node (lf 12819226791) (lf 52232909938719) (lf 3539321) (lf 12819226791)))) (node (node (node (lf 1597587) (lf 11363716799950764785700) (lf 1585320401457348688) (lf 10939990040)) (node (lf 1812111379) (lf 105015911309471) (lf 958563) (lf 109963242962996)) (node (lf 10404369013426501148690) (lf 876621) (lf 3375385) (lf 10404369013426501148690)) (node (lf 3557072901) (lf 1540282755446358038) (lf 3408215) (lf 3557072901))) (node (node (lf 4764803079) (lf 1396149973036613654) (lf 1603345245595533348) (lf 100066027552796)) (node (lf 47830433718291) (lf 811075) (lf 25233924212) (lf 13422362691)) (node (lf 846764701413228684) (lf 15906480325) (lf 3457321) (lf 846764701413228684)) (node (lf 19864535076) (lf 14967070875) (lf 3457381) (lf 19864535076))) (node (node (lf 4899020805) (lf 136351858475188) (lf 1071984270166769830) (lf 13087522846)) (node (lf 100615582834835) (lf 47834058006599) (lf 15839494332) (lf 117661166649416)) (node (lf 8191210140627843104910) (lf 14966972559) (lf 3473719) (lf 8191210140627843104910)) (node (lf 11879686309) (lf 123709890863261) (lf 3482023) (lf 11879686309))) (node (node (lf 86321394720901) (lf 11658617006051033448476) (lf 15906480301) (lf 1736739)) (node (lf 7895918115861830975622) (lf 7896134315035445444742) (lf 3260675) (lf 136353804124246)) (node (lf 1335331) (lf 1728595) (lf 3227973) (lf 1335331)) (node (lf 16040452239) (lf 15101321435) (lf 3277179) (lf 16040452239))))) (node (node (node (node (lf 155655) (lf 3959873587) (lf 15101321375) (lf 86871082516496)) (node (lf 87420906365063) (lf 12685058221) (lf 13503516619794991923246) (lf 15033720928)) (node (lf 153933305790472) (lf 44535120453641) (lf 3482023) (lf 15435915366)) (node (lf 1351843) (lf 14295916691) (lf 3342663) (lf 1351843))) (node (node (lf 4630585349) (lf 846777897163571364) (lf 1153045214564942032) (lf 109961363914776)) (node (lf 15944596496403) (lf 12819292319) (lf 679987) (lf 12080472116)) (node (lf 981886983952629915) (lf 1794255) (lf 3522841) (lf 981886983952629915)) (node (lf 6912598055) (lf 122060220809414) (lf 3293535) (lf 6912598055))) (node (node (lf 13355786375) (lf 100617327796375) (lf 1612349146651181094) (lf 117658213859356)) (node (lf 47830433718279) (lf 1613893) (lf 141303956185273) (lf 14362894422)) (node (lf 10551960982613777399830) (lf 5436465223) (lf 3244331) (lf 10551960982613777399830)) (node (lf 1433773) (lf 53332555702301) (lf 3424615) (lf 1433773))) (node (node (lf 79791760533807327459983364) (lf 12819341499) (lf 16644907208) (lf 10604077086)) (node (lf 100615582834823) (lf 56630687883271) (lf 17181687998) (lf 136352864600136)) (node (lf 123705863954589) (lf 6510223439) (lf 3211583) (lf 123705863954589)) (node (lf 12684992653) (lf 8265136760400524181660) (lf 3252619) (lf 12684992653)))) (node (node (node (lf 1204357) (lf 12148170899) (lf 14967038159) (lf 14228258832)) (node (lf 927837190414786694) (lf 1564735) (lf 1076488969238724782) (lf 1335403)) (node (lf 87971199107208) (lf 1477224663142137864) (lf 3178761) (lf 87971199107208)) (node (lf 1351717) (lf 14765695186) (lf 3539273) (lf 1351717))) (node (node (lf 13221568645) (lf 103366442524836) (lf 1859683) (lf 126454038577176)) (node (lf 29138736029701) (lf 21475344444) (lf 1728691) (lf 109963377180726)) (node (lf 51129237069845) (lf 6241787981) (lf 3490079) (lf 51129237069845)) (node (lf 56628540203047) (lf 999917328870719638) (lf 3440993) (lf 56628540203047))) (node (node (lf 13745036271623) (lf 855785096552431766) (lf 131407277777095) (lf 15771861020)) (node (lf 47832446984211) (lf 117111747322053) (lf 16712007864) (lf 15436636262)) (node (lf 122606352326807) (lf 7449862223) (lf 3375413) (lf 122606352326807)) (node (lf 1532079) (lf 14832853205) (lf 3285391) (lf 1532079))) (node (node (lf 84122371432581) (lf 855787295844221082) (lf 1007723) (lf 12214255651)) (node (lf 118208171532435) (lf 127007486189767) (lf 2105569) (lf 1736811)) (node (lf 88521223381137) (lf 6510223377) (lf 3408193) (lf 88521223381137)) (node (lf 4228243495) (lf 53332690001999) (lf 3449251) (lf 4228243495)))) (node (node (node (lf 1335431) (lf 33538661834773) (lf 8265145767599913156766) (lf 85772107743256)) (node (lf 7674638256168252850312) (lf 4228309023) (lf 202317522370640) (lf 100067638165556)) (node (lf 101165808427144) (lf 1044945627757707400) (lf 3277077) (lf 101165808427144)) (node (lf 434213) (lf 1761367) (lf 3293515) (lf 434213))) (node (node (lf 1105927) (lf 1396149973036711974) (lf 1603345246266867780) (lf 86871887822876)) (node (lf 1237015) (lf 565315) (lf 958517) (lf 126456051843126)) (node (lf 103914654638235) (lf 14832771277) (lf 3375401) (lf 103914654638235)) (node (lf 127005338427527) (lf 8255152219) (lf 3539297) (lf 127005338427527))) (node (node (lf 4899020807) (lf 136901614297241) (lf 1071984270166999238) (lf 98966650126366)) (node (lf 47832446984199) (lf 918844288368394372) (lf 17181802716) (lf 16643981379)) (node (lf 122606218076303) (lf 14966972615) (lf 3522869) (lf 122606218076303)) (node (lf 1417261) (lf 15101305045) (lf 3408241) (lf 1417261))) (node (node (lf 900799099506311300) (lf 4094074925) (lf 1941613) (lf 1597603)) (node (lf 118209782210711) (lf 127007083520135) (lf 3187075) (lf 126458199326806)) (node (lf 725166411895472272) (lf 114912724066449) (lf 3522881) (lf 725166411895472272)) (node (lf 16040452263) (lf 52232641437727) (lf 3162491) (lf 16040452263)))) (node (node (node (lf 873787397950718084) (lf 11363716799950764785684) (lf 193520556818524) (lf 98966247473176)) (node (lf 10403111059) (lf 12819325111) (lf 958547) (lf 14228553780)) (node (lf 87421711769747) (lf 745539) (lf 3408153) (lf 87421711769747)) (node (lf 94569074278532) (lf 1540278906820018198) (lf 3473751) (lf 94569074278532))) (node (node (lf 2617434119) (lf 105015777091763) (lf 1603345246266621988) (lf 10469531676)) (node (lf 17044108140551) (lf 1614019) (lf 25233924212) (lf 13423370312)) (node (lf 990879889489084556) (lf 13758931085) (lf 3506473) (lf 990879889489084556)) (node (lf 162730271342600) (lf 14698569883) (lf 3506533) (lf 162730271342600))) (node (node (lf 1677860873) (lf 136351858475160) (lf 1071983720075411622) (lf 109961766567966)) (node (lf 118207768879251) (lf 56630151028807) (lf 140753327849660) (lf 123158724870216)) (node (lf 8191210140627843072142) (lf 16040714383) (lf 3506487) (lf 8191210140627843072142)) (node (lf 11879686285) (lf 15101304989) (lf 3506545) (lf 11879686285))) (node (node (lf 95118293082253) (lf 103916399665309) (lf 130307833036972) (lf 1736867)) (node (lf 1253401) (lf 8486430125394151096454) (lf 3293443) (lf 126458870415456)) (node (lf 303139) (lf 6107619411) (lf 3342661) (lf 303139)) (node (lf 1466419) (lf 123710025162959) (lf 3416479) (lf 1466419))))) (node (node (node (node (lf 548883) (lf 3691405331) (lf 14967070935) (lf 98965710602256)) (node (lf 96217938927759) (lf 12685058205) (lf 16040911055) (lf 15435874339)) (node (lf 153933305774088) (lf 1477224663142154308) (lf 3514795) (lf 136354877866086)) (node (lf 1368227) (lf 14698602707) (lf 3424585) (lf 1368227))) (node (node (lf 2483200005) (lf 103366442524850) (lf 1153045214564941984) (lf 14228324376)) (node (lf 29138736029715) (lf 12819226783) (lf 13651140117477859147826) (lf 136351522422836)) (node (lf 981886983818403986) (lf 1053962173398220994) (lf 3326235) (lf 981886983818403986)) (node (lf 3691307015) (lf 122060220809366) (lf 3318163) (lf 3691307015))) (node (node (lf 13355901063) (lf 855785096552530086) (lf 1612345298024710182) (lf 123155772080156)) (node (lf 47832447000599) (lf 5167980613) (lf 17181909224) (lf 15033172035)) (node (lf 105014166282395) (lf 6376005711) (lf 3260715) (lf 105014166282395)) (node (lf 1532077) (lf 1567303803656044572) (lf 3457383) (lf 1532077))) (node (node (lf 84122371432583) (lf 12685107355) (lf 893035) (lf 136350046027806)) (node (lf 118207768879239) (lf 98530627489893313900199942) (lf 140753462083774) (lf 14363033686)) (node (lf 88521357598865) (lf 6510223437) (lf 3277119) (lf 88521357598865)) (node (lf 15906349229) (lf 1826911) (lf 3375481) (lf 15906349229)))) (node (node (node (lf 1335429) (lf 12550856883) (lf 122609976598687) (lf 117657408552976)) (node (lf 88520417992845) (lf 4228341815) (lf 7449976913) (lf 1925283)) (node (lf 101165808427158) (lf 110514274869385) (lf 3326217) (lf 101165808427158)) (node (lf 3557138469) (lf 14295908548) (lf 3162443) (lf 3557138469))) (node (node (lf 11074117765) (lf 1499191) (lf 843875) (lf 10201423896)) (node (lf 10182728842672787832836) (lf 2621502) (lf 15168323762) (lf 14228570166)) (node (lf 51131384569877) (lf 6241755205) (lf 3522847) (lf 51131384569877)) (node (lf 56628540137479) (lf 1794139) (lf 3473761) (lf 56628540137479))) (node (node (lf 1140924423) (lf 855784546461073558) (lf 131407277777063) (lf 136349911810076)) (node (lf 30238650327047) (lf 112713432342661) (lf 1702428286225432634) (lf 876611)) (node (lf 105014032031895) (lf 14027448519) (lf 3391797) (lf 105014032031895)) (node (lf 1925295) (lf 121510733455517) (lf 3309935) (lf 1925295))) (node (node (lf 110510650499205) (lf 1548349) (lf 1941739) (lf 12215148598)) (node (lf 118209782145171) (lf 113812943986823) (lf 17249018081) (lf 1925332)) (node (lf 123705863938201) (lf 123709085573321) (lf 3440961) (lf 123705863938201)) (node (lf 7449468967) (lf 53332690001951) (lf 3473785) (lf 7449468967)))) (node (node (node (lf 1597575) (lf 33538661720085) (lf 1843297) (lf 86871619387416)) (node (lf 7674638256168252833928) (lf 4228243487) (lf 24696963152) (lf 12080144436)) (node (lf 1269787) (lf 1044949476249747592) (lf 3326229) (lf 1269787)) (node (lf 303109) (lf 52232641372183) (lf 3342667) (lf 303109))) (node (node (lf 1543577607) (lf 1396149973036711958) (lf 1603345246266867748) (lf 10940022812)) (node (lf 17044108140563) (lf 581699) (lf 2039929) (lf 12214689846)) (node (lf 121506840682651) (lf 15906513101) (lf 3408169) (lf 121506840682651)) (node (lf 127005875298439) (lf 14967087323) (lf 3375461) (lf 127005875298439))) (node (node (lf 1677795333) (lf 136901614280857) (lf 1071984270166999206) (lf 100066161770526)) (node (lf 84023517546408279781031942) (lf 954875284410613892) (lf 17181802684) (lf 16644595832)) (node (lf 8191075032088930599054) (lf 16040714439) (lf 3359031) (lf 8191075032088930599054)) (node (lf 4094009381) (lf 123709890928797) (lf 3441009) (lf 4094009381))) (node (node (lf 24740957921293) (lf 4094074909) (lf 893005) (lf 13422362659)) (node (lf 118209782145159) (lf 127008023109831) (lf 3227907) (lf 14362173526)) (node (lf 1008894837821505688) (lf 123709085556881) (lf 3547567) (lf 1008894837821505688)) (node (lf 12819226767) (lf 12913148743045081579550) (lf 3187075) (lf 12819226767)))) (node (node (node (lf 1089541) (lf 11363716796102272647188) (lf 1585320401457348688) (lf 100065759117336)) (node (lf 12013756563) (lf 12819325087) (lf 958515) (lf 117659824472116)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 3424537) (lf 102815008792731)) (node (lf 98967120789636) (lf 1540282755446259734) (lf 3490135) (lf 98967120789636))) (node (node (lf 4764917767) (lf 101717107957911) (lf 1892455) (lf 13087506460)) (node (lf 30238650343447) (lf 1630403) (lf 25233924212) (lf 1736771)) (node (lf 990895282853224602) (lf 15906611405) (lf 3522857) (lf 990895282853224602)) (node (lf 19864535048) (lf 999920078253867162) (lf 3539301) (lf 19864535048))) (node (node (lf 40133852274697) (lf 136351858458776) (lf 136904835915977) (lf 14228373534)) (node (lf 87421443301511) (lf 56630687899719) (lf 16040845503) (lf 126457259802696)) (node (lf 8191210140077751713934) (lf 8781650092566125265038) (lf 3522871) (lf 8191210140077751713934)) (node (lf 12684992677) (lf 14832804045) (lf 3539313) (lf 12684992677))) (node (node (lf 112710479126669) (lf 12685107381) (lf 1957999) (lf 14362001443)) (node (lf 13745439023113) (lf 8486466157489704943750) (lf 3326211) (lf 15033262176)) (node (lf 319523) (lf 5839151123) (lf 3162439) (lf 319523)) (node (lf 3691421747) (lf 15101321431) (lf 3383707) (lf 3691421747))))) (node (node (node (node (lf 9518817198302440767492) (lf 12282405043) (lf 122610245099679) (lf 100065222246416)) (node (lf 113810124972175) (lf 12684992669) (lf 16040911023) (lf 15436374118)) (node (lf 101715094462601) (lf 1477220814650114056) (lf 3547567) (lf 16643981419)) (node (lf 1466531) (lf 14430134419) (lf 3457353) (lf 1466531))) (node (node (lf 4630683653) (lf 101167217918116) (lf 1153045214564843680) (lf 117657945423896)) (node (lf 15944596496389) (lf 860289795624386718) (lf 1859795) (lf 12214362166)) (node (lf 981886983952621714) (lf 1679437) (lf 3522845) (lf 981886983952621714)) (node (lf 6912663591) (lf 118211594469526) (lf 3375457) (lf 6912663591))) (node (node (lf 7305658333200028598407) (lf 855785096552530070) (lf 1612349146650951718) (lf 126454307012636)) (node (lf 30238650327059) (lf 4899512325) (lf 140754200363192) (lf 15033983072)) (node (lf 122606352326811) (lf 6375989319) (lf 3309867) (lf 122606352326811)) (node (lf 1925293) (lf 15101305051) (lf 3506535) (lf 1925293))) (node (node (lf 110510650499207) (lf 12819325083) (lf 909419) (lf 12080021539)) (node (lf 118209782161559) (lf 98531217785703672605851654) (lf 15973728446) (lf 15034122336)) (node (lf 123705863954585) (lf 6510223433) (lf 3350935) (lf 123705863954585)) (node (lf 15906218125) (lf 53332690034775) (lf 3408249) (lf 15906218125)))) (node (node (node (lf 1597573) (lf 12282388627) (lf 14967038111) (lf 123154966773776)) (node (lf 97317584773263) (lf 4228341791) (lf 202317522370640) (lf 16643981347)) (node (lf 101165338640520) (lf 1044949476249747652) (lf 3326221) (lf 101165338640520)) (node (lf 368677) (lf 120960574963908) (lf 3244363) (lf 368677))) (node (node (lf 13221601413) (lf 34638307680279) (lf 1053968771877191842) (lf 15771828248)) (node (lf 10182836929063844724740) (lf 2621500) (lf 991349) (lf 117659958689846)) (node (lf 10478020865789331144716) (lf 7315497029) (lf 3211559) (lf 10478020865789331144716)) (node (lf 88859811120685952352403462) (lf 6376104027) (lf 3490145) (lf 88859811120685952352403462))) (node (node (lf 1677795335) (lf 101717107974297) (lf 128108608413863) (lf 10603487262)) (node (lf 47830836371463) (lf 117111478853765) (lf 17248919773) (lf 1925187)) (node (lf 122606218076311) (lf 14966989007) (lf 3473717) (lf 122606218076311)) (node (lf 1925307) (lf 14832853149) (lf 3342703) (lf 1925307))) (node (node (lf 110511187370117) (lf 4094124085) (lf 1958123) (lf 548899)) (node (lf 100615985488007) (lf 127008023060679) (lf 17249018081) (lf 16644735096)) (node (lf 123705863938193) (lf 114912858284177) (lf 3473729) (lf 123705863938193)) (node (lf 7449600047) (lf 53332689936415) (lf 3506553) (lf 7449600047)))) (node (node (node (lf 1335443) (lf 11363464594523139899412) (lf 53332690051153) (lf 10200834072)) (node (lf 1543675923) (lf 11732412989545260630046) (lf 24696946768) (lf 13087703092)) (node (lf 50029859676187) (lf 1044949476249731208) (lf 3277079) (lf 50029859676187)) (node (lf 3557138469) (lf 1540282755446358086) (lf 3359063) (lf 3557138469))) (node (node (lf 2617319431) (lf 1396146124410372118) (lf 1603340847549022244) (lf 98966515908636)) (node (lf 30238247673875) (lf 680003) (lf 25233924212) (lf 136351656640566)) (node (lf 121508719730843) (lf 14832738501) (lf 3424553) (lf 121508719730843)) (node (lf 819750800901554310) (lf 14832853147) (lf 3391845) (lf 819750800901554310))) (node (node (lf 40133852209157) (lf 101717040857240) (lf 1044962122311188646) (lf 10603749406)) (node (lf 87421443301523) (lf 1630279) (lf 17181671612) (lf 14228717640)) (node (lf 8191210140627843104918) (lf 16040845519) (lf 3408183) (lf 8191210140627843104918)) (node (lf 7315365933) (lf 15101305037) (lf 3457393) (lf 7315365933))) (node (node (lf 9887797121270329483268) (lf 4094009373) (lf 892973) (lf 13423108168)) (node (lf 6715326495144419672198) (lf 127008023044231) (lf 3252619) (lf 15772336214)) (node (lf 1008894837687255184) (lf 941365585509941392) (lf 3178821) (lf 1008894837687255184)) (node (lf 16040583343) (lf 123710025195735) (lf 3219847) (lf 16040583343)))) (node (node (node (lf 1409359877) (lf 11363716799950764670996) (lf 193520556818512) (lf 10201096216)) (node (lf 14161240211) (lf 105015642808479) (lf 811091) (lf 123157382692916)) (node (lf 120407194837147) (lf 1695949) (lf 3473689) (lf 120407194837147)) (node (lf 1368103) (lf 12617996332616565440534) (lf 3539287) (lf 1368103))) (node (node (lf 4765048839) (lf 105015777091751) (lf 61029808136231) (lf 109961632350236)) (node (lf 47830836387863) (lf 1728707) (lf 3080313) (lf 1736899)) (node (lf 990895282853224588) (lf 15906480269) (lf 3162411) (lf 990895282853224588)) (node (lf 19864518664) (lf 1810525) (lf 3359079) (lf 19864518664))) (node (node (lf 4899086345) (lf 4228358203) (lf 16644907238) (lf 117658348077086)) (node (lf 100615985504407) (lf 47833655336967) (lf 17181819102) (lf 13422649416)) (node (lf 88521357631641) (lf 1712209) (lf 3178813) (lf 88521357631641)) (node (lf 11611185293) (lf 14832803997) (lf 3359091) (lf 11611185293))) (node (node (lf 918828891648401540) (lf 12685107357) (lf 7449927759) (lf 14362632278)) (node (lf 153933305790484) (lf 1646665) (lf 3350935) (lf 15772418144)) (node (lf 417827) (lf 14430150867) (lf 3227975) (lf 417827)) (node (lf 3959857203) (lf 15101321423) (lf 83572547584016) (lf 3959857203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaaa235c46b0999 0xb741cb44cd8526 0x13641ef864c8e17 0x16aa386c26d04ea) (w 0x91a387c51d0bd6 0x17ec2db4711840e 0xe72389c5d30b6f 0x40c28c85090b2e)) (q (w 0xcec03f471587da 0xcee1f6839c80ff 0x165a38bc40b0745 0x128411b47198bfa) (w 0x14142e2855b088a 0xe742cd859d0a06 0x1552281c2dd034e 0x15400345058bfa))) (q (q (w 0x7e40454555809e 0x12a625484548117 0x4ec09f8265024d 0x1c7638c85188e37) (w 0x128c1cc471f8732 0x1c8e0fe82348e43 0x6a392c0e10749 0xe6a393c0d701ba)) (q (w 0xb3c1c6472981a2 0x9d4054821a8e57 0x492396c4a30936 0xcea397c20f041a) (w 0x13a4269433b817e 0x1102399c6a50e63 0x17ec2b54735885a 0x1ce62fe85a68e6f)))) (q (q (q (w 0x142628485df0949 0x135a2efc45d0995 0x131239dc4eb0506 0x1cfe22e873d89d2) (w 0x1d062e285d90b35 0x91a3a1c5050a95 0x1ce42cb47458546 0x16ba39cc3970b2f)) (q (w 0x1d1e2b885af8b62 0x1cdc2a64749883e 0x1d2e17783a68e6f 0xea23a6c2cb0711) (w 0x135a3a7c40f05e2 0x14142b4475189d6 0x5560af81548ea7 0x13623aac1fd0439))) (q (q (w 0x85a3abc3bf08e6 0x125a10bc21f093a 0x169c20f421f8e26 0x151c2d285928eb3) (w 0x12ea3adc1c1063a 0x13fc2a4475d895e 0x17ec2f345498382 0x1d5425d875f8a9a)) (q (w 0x1d861bf838a8eab 0x135a3b1c4a10871 0xa2c1564765850a 0x1c9620787248ecf) (w 0x1d523b4c15f0215 0xf7c1c547558962 0x107c3a382ac8ed7 0x1dbe2fd854c8edb))))) (q (q (q (q (w 0x1b5634886d50035 0x12ea3b2c3df0ec9 0xa1411247718962 0xa6e14d81d08ee7) (w 0xe3a39bc737055d 0x131a3bac2290956 0x57c330477789d2 0x11cc26d477982da)) (q (w 0x17a62f585e88ef7 0x1dfe25c877d8ada 0xf4c2124781855a 0x5b4085478382ce) (w 0x1e1e2fe85be8f0b 0x1d422a3c5470381 0x196400d478987a6 0x39406d86598ca2))) (q (q (w 0x1c9c32f478b81c2 0x1e2e3c5867f0d86 0x1afc33d87270cb9 0x1dce10387728e4f) (w 0x85a3c6c7530555 0x9d439bc1930e6e 0x42a3c8c0a90f1f 0x15ac157479380e2)) (q (w 0x189412a869a8f2b 0x186c128861c8f2f 0x94c12a86928f33 0x14d40dc47998f32) (w 0x140610c854d0a02 0x14d23cdc5690555 0x14023cec54d0bf6 0x17ac2b645018326)))) (q (q (q (w 0xa2c273479f8a6e 0x16123d1c2330f43 0x1e9e2d587a58bd6 0x1eae20f87a98612) (w 0x1c2a185e309e9 0x1ebe14181d08f5b 0x175429bc5eb0a6d 0x1ebe13e87ae8f63)) (q (w 0x56c0ae81610e5d 0x81c11347b3848e 0x47c1e783bc8f6b 0x1ede0fe8232877b) (w 0x1ee613f828703a1 0x64c21c47bb827e 0x13f627f84fc8f7b 0x156c27fc5b10b39))) (q (q (w 0x1efe0c981b88b3b 0x107a106c20d03a1 0x1d1c15547c186ce 0x1ce420d47c38836) (w 0x1f161b384208e73 0x13123e3c5970835 0x167411b47c9889e 0x1c5605f87148f97)) (q (w 0x1f3630481610c75 0x14ec2c4c5b10b11 0xd9c0de83090a77 0x148e28385228f9f) (w 0x2cc08147d1820a 0x1f561b5841e8fa7 0x1f5e27b84f5000d 0x40a3ecc11d02ad)))))) (q (q (q (q (q (w 0x18431f47db80b6 0x6c410682468fbb 0x81c111420d830a 0x14f6283853c8fbf) (w 0xc222aec5070ab9 0x1f8e03087e186ce 0x7022a9c5070aa5 0x9443da47ad8f5a)) (q (w 0x1f963d384208f6b 0x7023f3c3670609 0x128411945438a86 0x163e2c7831c8fd3) (w 0x9ee140827b03a1 0x16b4140c5d90bad 0x1fae21084970baf 0x15362a685fb0a35))) (q (q (w 0x15cc24b85070bb9 0x7760ee82248a0f 0x147c2c3c5d90b0d 0x1843f081050fdb) (w 0x13dc27a85548fc3 0x13cc278800689eb 0x13ce2ec853889e3 0x1f2c1cd44f78a3e)) (q (w 0x81c12882248a73 0x1f2e20484e68aab 0x14723f7c0c10205 0x1fc62b6851d8bd6) (w 0x1fd615687f381fe 0x19523fbc2930471 0x15c08247f9817e 0x1fee0fe823680af)))) (q (q (q (w 0x40a3e4c4e90f91 0xf2c192471d8e3a 0xdfc1c6838b066e 0xe6a3fec2bd05f2) (w 0x15a415747ff8946 0x200e3f881029003 0xa8c2734805855e 0x20260558104900f)) (q (w 0x4f2405c1930375 0x165c20f480d8236 0x1fb4081480f873a 0x12b2408c7e30fdb) (w 0x20561c18813841e 0xe0c107811b0141 0x1f463e885b28143 0x1d1e15687470841))) (q (q (w 0x4f240bc5fd0a65 0xa4c3db4819823e 0x20761bf83a49037 0x132a40fc2690959) (w 0x6140db482184aa 0xab43a98238836f 0x209612884c69047 0x1242413c2c30721)) (q (w 0x1ec40de482988e6 0x20b629e81b89057 0xe323f9c7f3055d 0x128421a482f86fe) (w 0x412419c21d1063 0x20d603081bd09ee 0x110241bc0610379 0x20ee1cd8839893e))))) (q (q (q (q (w 0x20f6005800901f1 0x138a41fc48703a1 0x127c22248418806 0x17ae2f585d49087) (w 0x170e22185c30922 0xe5a422c47309a9 0x17642e248478b36 0x16fe40b85be8b8b)) (q (w 0x92240bc06f0225 0x922227c3a7089e 0x16e2424c19f0166 0x17ac2c245b98bb2) (w 0x176618584970b0b 0x9121b4c05f06d2 0xde41cd45eb8362 0x2136421839a9097))) (q (q (w 0xe64427c7190bc9 0x4741354851896e 0x214e161843884d7 0xea227ec4fd000d) (w 0xa8414d485587fa 0x13840f982448537 0x10b422148578542 0x7760ee822690b3)) (q (w 0x125242dc3fd0749 0x11f427345858b0a 0x15ce2ba857290bb 0x111242fc29b0e21) (w 0x218e16e8861885a 0x1eba1aec08706b9 0xe32432c20710ae 0x15d429648678056)))) (q (q (q (w 0x21a63be82ac8a5b 0x21ae10380df0e89 0x21b60e8829d09c5 0xb601681df0335) (w 0x1fa045c35b0115 0x60c016407f805e 0x77e15e82fc805b 0xbea17ec46f0915)) (q (w 0xb0421742fb857a 0xbe615e82f8885f 0xb4a16ac2bb05a9 0x11b423d42d38576) (w 0x66e0c1819a88f7 0x21aa0cec1830339 0x5f40d7448b849e 0xb9615a82e4835f))) (q (q (w 0xb22173c2b505cd 0x119c24142c98566 0x1d3e078874e8907 0x1fda435c4b30f79) (w 0x13ec003486f81a2 0x1e27c800689f7 0x70227cc53f0381 0x15140e0453f8a82)) (q (w 0x15062c6831c8383 0xc722a2c5910639 0x165418e458d8b26 0x12962f084a4863b) (w 0x11aa2c8c5f908d5 0x17f4294446b8be6 0x12962fd84a48a53 0x14aa290c5b10a41))))))) (q (q (q (q (q (q (w 0x15d4293452b8b62 0x15d62fa857c8a4f 0x150227cc5f509f1 0x17d423545418bea) (w 0x14fe2fb853e88d7 0x15e2298c5e30a61 0x178c2bf45798bc6 0x1e2e580068afb)) (q (w 0x15120e0c5cb0381 0x16942c045458b96 0x16062d285a28aff 0x163227dc5a509f5) (w 0x159c292458d8b4a 0x14362b3850c8a4b 0x143a28ac5670a29 0xafc00d450f8ace))) (q (q (w 0xaee15d801a857f 0x6a2b3c6d10035 0xaf400d42b18562 0xb06160801a857b) (w 0x6a2c9c6bb0035 0x1b0c00d45958d7e 0x1696354801a8b47 0x6a2d8c6cb0035)) (q (w 0x1b1c00d45cb8c42 0x178e34b801a8bc3 0xc9200dc63d0035 0x19cc19240198032) (w 0x3e00783248be7 0x17ca00ac0150649 0x62421743258d1a 0x159e3458566885f)))) (q (q (q (w 0xb02158c6710561 0x19dc2c942c18312 0x165633d85948b27 0x16922d1c67f0b45) (w 0x1a1c2d845a58cda 0x172e30c85ca8b63 0x178a2f0c6830bc1 0x18d400d45e38cd2)) (q (w 0x836106824a8037 0x20ca280c4b30a01 0x1dfc15745f38326 0x17de0c9843a8beb) (w 0x17e60c987630431 0xe441c182cf057d 0x1eb22fdc3d30716 0x66a2fec20103fe))) (q (q (w 0x188611381dd0052 0x12cc3b785b70bf1 0x5400c86d48bf3 0xaea31ec709001e) (w 0x862339c0e301b2 0x34411a468d9062 0xffc00a46978526 0x79426b46a987f2)) (q (w 0xce435fc47b0d77 0xf4c361c4d30722 0x1b2e3af821a8d8f 0xaaa368c29b048d) (w 0x9d42fa475f8efa 0x1a6416e86a08ec7 0x138c0fb82a68efb 0xb7c3eb477f89be))))) (q (q (q (q (w 0x20c61cc839d06fa 0xfce1f983f10b19 0x38c33982bd0625 0x1afc269483381b2) (w 0xe2c1c182ba8d7f 0xa4c35548718722 0x1ec424b48738cb6 0x1ec602d836b037e)) (q (w 0xc2a43ac26d055d 0x1f94185487786ce 0x10c429e81be8fcb 0x1f143f287eb0b66) (w 0x1eb243cc36700c2 0x11ea43dc291016e 0x6a43d6487d83c2 0x11f424847ad8346))) (q (q (w 0x7840cd487f88e6 0x1c4443d86ac9103 0x3fc02a804f0166 0x1bac35e8679020a) (w 0x67c0dc487b8516 0x81c3ef82450316 0x6fc02787d68fbf 0x9e40c580a3014e)) (q (w 0x13e42a1855f0456 0x11f4248847710f6 0xa4432e840f09ce 0x9b43ef86ad0526) (w 0xab4157828b04be 0x1bac35e86790422 0x21ee10482248fbf 0xb40df80490129)))) (q (q (q (w 0x2dc3eb402d8316 0x148c2b987de812b 0x17b414085f10a7a 0x1f7e37784af0982) (w 0x220e1b183650639 0x1ec03e847b09b1 0x11d42474885827e 0x22260538104910f)) (q (w 0x125a445c1a710b1 0x106a3abc4210eae 0x9e414b83c107d2 0x14fc441855f0ac6) (w 0xfa612f854909f2 0x139c12683a10959 0x62c11445638856 0x223e0f581b9111b))) (q (q (w 0x67c2b14891840e 0x12440dc843508fa 0xfa22b1c477031e 0xabc14585631122) (w 0x8b410382ad0eae 0x19e410880fb04b6 0x14f42b986eb0d7a 0x16bc2f385b70be2)) (q (w 0x13042f682810bde 0x1b943ef86ef095e 0x826104826a8fbf 0x9ae08182310379) (w 0x17c42b988750fbd 0x130637784af0982 0x1f7e23284670921 0x22460be817b0371)))))) (q (q (q (q (q (w 0xef620383850779 0x9ae29e852304d5 0x35606a80070a2d 0x173424144078076) (w 0x15402784fc8a2f 0x80c05b82348b9b 0x6940d0854909fa 0x6fc0de8195031e)) (q (w 0x225610282349127 0x17344494897816e 0x13cc2f645cd912e 0x226620784e29127) (w 0xacc15c88450865 0x9e40e085609137 0x14dc44681be8ac3 0x22140f3807e911b))) (q (q (w 0xf7c26c813f071e 0x3c407582c080ff 0xbbc18883a7059e 0x3ae1bf84ad085e) (w 0x18e4160c3df1109 0xb04321489d8c0e 0x1c28942c18c1a 0x144e1bf876a800f)) (q (w 0x82c1d280f10575 0xb40ec819a81e3 0x106c1f280f10452 0xe2c1c683bf059e) (w 0x16bc2f8853d06fe 0x29c203402d8bde 0x41408181bd0146 0xb2078c53d0a46)))) (q (q (q (w 0x18ca0ecc6070cda 0xab431a8293005a 0xe8a016c5f10ae6 0xa541778633081e) (w 0x158c25683e9085e 0xa2c016889d040e 0x192c25782ad055e 0x15cc10886010c7e)) (q (w 0x14f444885e70b6e 0xd9c1af87df0be2 0x17bc2d7875706d6 0x1fc25f85ed0502) (w 0x28c07f402d86fe 0x13d42a1407f816e 0xab4146829104d6 0x22442b982af04ee))) (q (q (w 0x1fe291807f0a7a 0x81c0ec44078be2 0x504078804901d6 0x7662f8853d1122) (w 0x12b41d58451085d 0x1146355820701e6 0xa2c273846f03b2 0x17c42b9840f055a)) (q (w 0xa043ef840706fe 0x81c11441d98bda 0x6e432a818b09eb 0x8441f481eb052a) (w 0x158e3ab87df1122 0x7641578277055a 0x14f42b9802d080e 0xd9c1af87df0be2))))) (q (q (q (q (w 0x17bc2d7875706d6 0x130425f85ed0502 0x12440eb8560805b 0xa4414584e708fa) (w 0x103c15682af051a 0x1dac0ba41d98fbe 0x7661bf821103b2 0xf7c31c80f30749)) (q (w 0x11f4248847309b2 0x103c156828b09ce 0x74c23d464b86fe 0x13641c785630672) (w 0x5d41ef82ad055e 0x105407d81d90c96 0x11120ecc37f1122 0x192e2168563834e))) (q (q (w 0x3a203c407097d 0x81c10585a505d2 0xdfc075874f0746 0xf741e58451081e) (w 0x11f4248847309b2 0xab414584e708de 0x103c20380f10092 0x76409481750282)) (q (w 0x1d5c1af8367005a 0x16bc2b9841501f6 0x17c429e88910bde 0x12fc2f682810fbe) (w 0x8aa016c4c106fe 0x1a9a075c22d04b6 0x10e40c580eb09ea 0xb415982b9095e)))) (q (q (q (w 0x12fc2f385b701f6 0xb040b0860c805b 0x9ac321865f00b6 0x15cc156807f0526) (w 0x17b414087df0be2 0x116a075c6c1097e 0x1bcc12680f905e6 0x10b40b0819f102a)) (q (w 0xb040dc847d0856 0x75424884350c86 0x223c1f481d704ee 0xd9c1b586d90c1a) (w 0xab4157828b0eae 0x12bc07586af040e 0x22443ef802d0d82 0x14f42db85af0502))) (q (q (w 0x179c2f785ed0ae6 0x84407d84bf0be2 0xcf426b402d8982 0x3c6174871681d7) (w 0xe2a07cc3dd0e99 0x3e431e81d98796 0x1762160c37f01e2 0x13641c784730586)) (q (w 0x1c1c03f43e987be 0x17743ab44078da6 0xfa432684070b66 0xb04371806106ce) (w 0x17543ab43e986fe 0x1841b3888d0b56 0x1adc10382c10dc6 0x130401686f907d2)))))))) (q (q (q (q (q (q (q (w 0xfa605184fa805b 0x6fc203c431092d 0x184215c3670616 0x17c42b982ae8863) (w 0x13061368451897e 0xb0437744f5805a 0xa0421886e30583 0x15b42b785370f4a)) (q (w 0x9b427a86f9055e 0x69411b402d805a 0x256060809489eb 0x50a060c0610205) (w 0x12ac1c545d98a5a 0xefc3b086ee8e9b 0x8a4103825a8e9f 0xbbc1d1488d8456))) (q (q (w 0xb2427e857a911f 0x138a44ec2b3004e 0x11a421a489f8546 0x1e00380b09143) (w 0x17b2058c03d0889 0x12f421a88a38b72 0x2c2452c4af085a 0x148c2f840b18076)) (q (w 0x22a625e8103114f 0x10ca455c3290591 0x28c1e248ad885a 0x163c2a287d70b42) (w 0x22c645384be915f 0xaaa058c42d0161 0x11cc26948b384da 0x228623288a0916b)))) (q (q (q (w 0x1fba45bc0310575 0x1540df47ef809e 0x224c0df48b9832a 0x41427b81be9127) (w 0x22f62c485ee9177 0x10ea45bc183116d 0x11a421948bf8316 0x17142f648c188ca)) (q (w 0x23161ef86009187 0x2cc463c19f0499 0x232e00c82bc9193 0x168a466c1950871) (w 0x1bdc00c800f002a 0x107c3d3830a919f 0xa5e2b282968f4f 0x1596156879f0379))) (q (q (w 0x234617880f5074d 0x10823d4c7a90841 0x16fc0de48d38b5e 0x147c2c3830a91ab) (w 0x222c1a4844491af 0x223a1a4c1a7085a 0x160c172488f86fe 0xe3419b82d291b3)) (q (w 0x236e00583378716 0x14742aa856d1165 0x10ea459c0b30206 0x3c169443b831e) (w 0x237e07b83a691bb 0x8cc470c55d0b91 0x2396207865c91c7 0x196a473c40f10e5))))) (q (q (q (q (w 0x103c32b48e9881e 0x69c46a844491d7 0x112425648d5885a 0xdfc26583a308c2) (w 0x1352476c251040e 0x23b436b48ef89d2 0x23c603088ed8d56 0xe9416b80b31021)) (q (w 0x40a408c37f0746 0x23ce0de84f789ee 0x914388819f0166 0x67c1244711840e) (w 0x1c4414588b30aca 0x1ab4388c20704a2 0x204647688111167 0x67c28e87d30491))) (q (q (w 0xa2c15685650ada 0x1c4638886aa8fa7 0x204601688f11021 0x3d43da88b70719) (w 0x132c46d8461089e 0x1b5c128820706fe 0x1e9a476c0610d56 0x22cc1b3882f0586)) (q (w 0x20441f288ed0e22 0x13a42714711805a 0x69c2e484448f4f 0x1f7436e807f085a) (w 0x1143fe851305ea 0x1b7c1d183a505ae 0xdfc03086b90dc2 0x1f7603088e880ff)))) (q (q (q (w 0x106c0958099000d 0x14742d7814301fe 0x15a42b685710a52 0x1f7414980bd055a) (w 0x84436b807f07ca 0x1ae433a804f00aa 0xbd43fe407f80c2 0xb5c02288d50dba)) (q (w 0x1b841bf83a3074a 0x200a095c07f0dae 0x239c47482ad017a 0x4ae03f812b045a) (w 0x10c2370c28b0f4d 0x15bc29b87a50502 0x1b8415644318ada 0x9ac15647dd8862))) (q (q (w 0x4ac3ee802c8ffb 0x15cc3fe47dd8e22 0xd9c3fec41f0b66 0x1fc09587dd07ca) (w 0x11bc26f407f8e22 0x2cc16b83aa8257 0x1f76387841e8e23 0x1f740814803820a)) (q (w 0xba417888ca9023 0x22ce00a82ba85e3 0xea2465c37f0e55 0xf3419248e785de) (w 0x6da15ec01b057a 0x23a622b845303e6 0x208a238c471085d 0x23c614988ed834e)))))) (q (q (q (q (q (w 0xb247ac1a70371 0x11b445948f789d2 0x82c11088ef071a 0x1afc25683cb030e) (w 0x117423884c901f2 0x2f447848b3898a 0x232c07888b291f3 0x7dc17e48b386fe)) (q (w 0x23ba47dc4e309be 0x94435640eb81d6 0x1fc47b88b30992 0x5446f48fd805a) (w 0x3ac236800f05e2 0x884207840511de 0x12b447d81870416 0x1174264825101e2))) (q (q (w 0x23e432e48df898a 0x23f4262845d0dd2 0x23dc016807f1166 0xa0441488ee91f3) (w 0x1afc1f1856f050a 0xa2c23e831f055a 0x103c27184df11f6 0xe14459841511f2)) (q (w 0x131422e847111be 0x3ec016807f11ee 0xf8e136884480ff 0xafa422c2810921) (w 0xb5418848b3870e 0x237e39e802c85ab 0x155612888650aa9 0xefc157826d09ad)))) (q (q (q (w 0x13a4218c8790862 0x21e603f86d9005a 0x155247bc29f0bd5 0x19fc37b855589d2) (w 0x1bde016807f0d5e 0x11cc2b9887511dd 0x23e644585c30b92 0x236247ec1a7085a)) (q (w 0x1e1c29b84450b9a 0x15a42b6804f0a0a 0x138414582ad0aca 0x13a447e847d08fe) (w 0x117437981a7085a 0x21e417f86f711be 0x1bd4360867d005a 0x2f432f402d80fe))) (q (q (w 0x2f4149823480ff 0xa440d582328acb 0x2540d682368b9b 0x1bde2a3854309f6) (w 0xad415983050d71 0xfbe1f7841e90f3 0x1fda46cc4050745 0xd5417d47f7817a)) (q (w 0x16bc2f742fb8896 0x23f61b6842691bf 0xbf427048ff8802 0x240e27784c89203) (w 0x1252482c3d30721 0xbec26f49078502 0x106c2cb839885f7 0x242646f841e8b2f))))) (q (q (q (q (w 0x125a485c367096e 0x1a415f490d86d6 0x59406e8110921f 0xb6c220411180ca) (w 0x175c21042db88fe 0x66a489c4951223 0x210c3854915859e 0x114c3e484549087)) (q (w 0x11561f6841e88a7 0x1102084c06b0211 0x11123e4c39d0e82 0x1e1c41d49178e82) (w 0x10b421a483b8e32 0x52c0a7813a9233 0x246e1bd85968297 0x24760be817f0465))) (q (q (w 0x12ea48fc0c50735 0xadc15a891f109e 0x248645184b6909f 0x1092491c5050bc9) (w 0x82c45b492589de 0x3fa105c22b044a 0x82c1c749278152 0x24a629180c08417)) (q (w 0xedc1ddc3bb0715 0x1f9a496c6bd1257 0x161c497c2b3056a 0x24ce16783909263) (w 0x24d62b98275055d 0x12bc25c88a30865 0x11cc451c2b90566 0xadc15a8728926f)))) (q (q (q (w 0x1e404287ba8e53 0x22e04586cf0ce2 0x1c643ddc5e50eb9 0x24ee059839b1273) (w 0xac4273808b02b6 0xad40af811b07be 0x24ea045c28b056e 0x4ba49dc2b7056a)) (q (w 0x704057807504ee 0x24d423585910a22 0x8bc2578075894a 0x179429387190736) (w 0xad43ae85f10bce 0x4366866f056e 0x45418d82b9000a 0x1d2097c28d0522))) (q (q (w 0x149c38c839b045e 0x12ec2f885e70bca 0x1b3433782b7056a 0xc6c15c80050002) (w 0x4ba000c28d0522 0x1af4045863b01f6 0x1d61ee838a800b 0x22e367809f0032)) (q (w 0xac4035c06b0215 0x5940ad80870116 0x24ec14580050c12 0x24e41cb40058d7a) (w 0xadc15a800507ca 0x22e49b84d8800b 0xab2057c0af0261 0x21a43ae412f8ae6))))))) (q (q (q (q (q (q (w 0x1a9c49680050263 0x8be2ec859e800b 0xc6e39483ed01a2 0x14235c6570526) (w 0x4ba002c6a7022a 0x1d8435e412f8526 0x176614988688b23 0x195c337c2930261)) (q (w 0x1c961bf87248d9b 0x1436686c10d7a 0x482002c6a70d8a 0xe7a366c16d02ce) (w 0x8be15b82b5045e 0x344097859f0735 0xadc15a81670cae 0xe6a097c5910d82))) (q (q (w 0x42a434c2b7056a 0x2cc35e83910056 0x1644360812f10d2 0x1af2097c6a7000a) (w 0x24e4338812f10e2 0x6400782b0825f 0x24de1e986bc90e3 0xc1a002c005025e)) (q (w 0x1ef2097c2b3056a 0x12c43dec2b90566 0x1b2249fc921127b 0x46c31d49418882) (w 0xae415a85629287 0x22f645e84be928b 0x10e2097c061025e 0xf7c26c49219242)))) (q (q (q (w 0x252612d8224928f 0x252e04e84b5050a 0xadc15a8939123d 0x48c1328948929b) (w 0xe924a7c09d096a 0x1a9c42786c111d6 0x253c0a084af0c3e 0x27c002892d1296)) (q (w 0x250c32b48eb8136 0x17c42ae8565126a 0x1af24a1c1fd0ee2 0x250c34a494b8716) (w 0x1a9c002861f11d6 0xdfc4a686c091d7 0x9d405486ca9287 0x1a540fe84b10ee2))) (q (q (w 0x49413482651292 0x187c25a892d0252 0x4a6353800511d6 0xf7c134c9430715) (w 0x187c35e81290c76 0x2502002c6a7000a 0x1714094c47d090e 0x49c152859b09c2)) (q (w 0x1b0413287b9123e 0xad41ef876109ae 0xae415b86cf0ce2 0x104400746cb89d2) (w 0x72c132886d01d6 0x19c40928121038a 0x1b2c075c4e90d9e 0xcd446e46cb8562))))) (q (q (q (q (w 0x10a42fd89050802 0x49c0928163084a 0xf4c26b84d304ca 0x23ae367867109de) (w 0x1a541cd85f90b31 0x42c12a826d0166 0xadc15a8113027e 0x57c23549418566)) (q (w 0x1b04015802f1282 0x3ac1ef87610722 0x23ac36286cb0c3e 0x16f2075c2b1022a) (w 0xa9442042b1905a 0x3ac35e446b89de 0x14369892d0d4e 0x1b2e2a985bc81d7))) (q (q (w 0x23ae1d28353074d 0x23aa49bc9370d89 0x1b3c00c809b013e 0x16441ee86bc9283) (w 0x23ba4a0c9411287 0x13a426b433d867a 0x1e4a19ec33d1293 0x1214238479382ca)) (q (w 0xf9427484ad09be 0x27c15b82b50e72 0x252c49b83bf013a 0x1b0419e8019013e) (w 0x1d8239cc6cf1282 0x5143d3493787ba 0x51e04d810d028e 0x11c24a5c45d0989)))) (q (q (q (w 0xf741c682d308ba 0x12b426986bd098a 0x95414481e509d2 0x27c005811b028e) (w 0x1b1204ec265013a 0xe7c1f283ed124a 0x7f434b855b09fe 0xa1409981370d2a)) (q (w 0x27432b812301a2 0x27613282b7056a 0xe9c1a989430031 0x1b3c04e86c1074a) (w 0x26e39c809b013e 0xaac145812909c1 0x171415c82b509d2 0x1ebc34a409d8b36))) (q (q (w 0x148c07f80a9013a 0x9b436786710ae6 0xad415b891f018a 0xad431d891f0b3e) (w 0x4dc1c5409d856e 0x250436086bd013a 0x1ce404d861f013e 0x1b4c49686a701d6)) (q (w 0x84412b4005800a 0x2764a286c88137 0x138a04fc2f50e2d 0x15cc2de40eb84ce) (w 0x4a627684c48247 0x1161d180450749 0x10bc40f876b0249 0xdfc02283b90022)))))) (q (q (q (q (q (w 0x11ea099c6cf000a 0x251c1c481378672 0x4840e2826507be 0xbdc1d3814f024e) (w 0xdfc02283b90266 0xab2099c0050022 0x4cc35e41478526 0x50c295855a8267)) (q (w 0x53e05e85650526 0x109217ac34f0029 0x44092816307b6 0x10921c4c4ed01d6) (w 0xe241db84e3028a 0x121c153438989da 0x3ac1c484df09c6 0x8ba075c4ed000a))) (q (q (w 0x50a117c0d10526 0xe7c2cf852d0526 0xf94201865701a2 0xe2608a82b7056a) (w 0x3aa217c14d0f4d 0x4cc36086a70712 0x10cc389848e81d7 0xd9c2c283068713)) (q (w 0x117402386b90092 0x131423e844d0896 0x54415982b509be 0x195a0a8c42f0f4e) (w 0x1e9c0a8828b0636 0x1408a86a709d2 0x3ac36281330d82 0x1ae4498884682a3)))) (q (q (q (w 0x1cf415b82b508ba 0x3ac362815107ca 0x1092075c1330d82 0x3740ad415182c6) (w 0x40a18dc0110d9a 0x5a60b4860900ba 0x109c217c35f0609 0x166c291858702d2)) (q (w 0xadc15a891f0b3e 0x187c06284010566 0x100404482670636 0xf5400a8121024a) (w 0x1b3c1db86bd07a2 0x22636284ed0022 0x161c0b4842f0851 0x247c2cf859b0a46))) (q (q (w 0xacc15b82b5018a 0x59c201842482d3 0x24020b4c1690c3e 0xd3c09381cb04ce) (w 0x4421284290772 0xee41bb8422824f 0x1b340b883230642 0x4541f2822e84cf)) (q (w 0x10bc211422f8cae 0x247c2cd8587045e 0x5a409382670c3e 0xad417f84ed0112) (w 0x1b1400882b3056e 0xdb447d40898d82 0x1ae4362822f0846 0x109a093c6c10112))))) (q (q (q (q (w 0x4d400a836d0d52 0x49c1db812107b2 0x1ae436280110d9e 0x49e36284ed0112) (w 0x1e9c0a288ff11f5 0x1ae409384ed0806 0x4cc00286c50112 0x247a044c0eb0d4e)) (q (w 0x1a52093c2b7056a 0x43c0d382550f7e 0x49c30f806901ba 0x17242e3853d09fe) (w 0x4cc3608005128a 0x4d607586c90d4e 0xe7c2cd85c51289 0x34415a82b707da))) (q (q (w 0x4cc36081350cae 0x22407586c90d4e 0x171c2c487e6826b 0x1ae415982b5128a) (w 0x3ac36486a7026a 0x22f449740898112 0x89209ac6b901d7 0xe341c884ab09a2)) (q (w 0x22425786d2828b 0x213c000878082d3 0x1e4c0af86090c76 0x2cc39486570216) (w 0x12ec2f2871910d2 0x86a000c84f0c3e 0x5a4000422f84ea 0x2243698135022a)))) (q (q (q (w 0x1c7448f40018d4e 0x124034861f018a 0xadc15a81350002 0x1a9c04486d3000a) (w 0xedc07880148003 0xdfc36780750716 0x436080050d7a 0x1a409786b880d3)) (q (w 0x1a630f80890da6 0x12f207cc37f01f1 0x144c09041158bb2 0xdfc39283a50772) (w 0x1a435e80e50022 0x600280010d82 0x135c13283bb0249 0x1400884eb07a6))) (q (q (w 0x4635e80010d8a 0x10a4212833905e9 0x11cc4a3406989a6 0x241427580688243) (w 0x1b3c0b686bd1256 0x1b1400883db000a 0x1d9435e40058002 0x1c642f287710d2a)) (q (w 0x13ac15a82b7123e 0x1b4c00880050c3e 0x436286a70112 0x1646184408003) (w 0x600081330d81 0x86a008c21104b1 0xdfc42d406983fa 0x14842f784ba8113))))))))) (q (q (q (q (q (q (q (q (w 0x4ce1c1838a824b 0x21c209ac37f0e95 0x12e20b4c6cf002a 0x13ac36342599186) (w 0x187a133c6bd04cb 0xcd4269412f825e 0xc6e12a890285eb 0xbd2022c3850089)) (q (w 0x24bc36242f58666 0x2721bbc58704ce 0x17141bb86b908ba 0x12cc3de409d8d4e) (w 0x187c093802c86ef 0x99c36286a704aa 0xddc34a81278992 0x1b244a285c10b6e))) (q (q (w 0x2742cd86a708ba 0x2742cd8126876f 0x16ec2c48878813b 0xacc04e869510d6) (w 0xedc35c83670572 0x27626282670d8a 0x272093c3870e95 0x9a4353409d89d2)) (q (w 0x9a635e809d0da6 0xdfc1e580f102d1 0x1b0413486bd01f2 0x3ac35c84af109e) (w 0x27436982670d8a 0x3c435c42698d4e 0x1b4c13386c501d6 0xf2c0b4837f013a)))) (q (q (q (w 0x1e4c30440f187ba 0x195c059842106d6 0x1c642d7872910d2 0x1ae425f85e50bde) (w 0x1b1407886c101d6 0x1a9c04e86d304ce 0x3c61df82690c3e 0x1af21dbc3ed0835)) (q (w 0x1ee409e40f181e2 0x19c40af8157054a 0x9a430f80010d9e 0x2cc394865701e2) (w 0x1a9c1cb83e510d2 0x18ea1dcc2b7056a 0x179438c83b9126a 0x1b4c25884bb0be2))) (q (q (w 0xdac24943b9813a 0x7e43d784d908e6 0x1b3c33884e708fa 0xa0407882670d8a) (w 0x27436984bb0bda 0x55c0b28609095e 0x274369800102ba 0x22a000c2690c3e)) (q (w 0xf9400082a50f5e 0xad439483970cae 0x1a9c15b86cf0ce2 0x1a5404e86d301e2) (w 0x27436989390772 0x604e86d31276 0x436080f10b21 0x22e0cf81bc8003))))) (q (q (q (q (w 0x195a04ec3850749 0x195a078c6c507da 0x57600083ed0916 0x3c60b8816501e1) (w 0x1a520b8c4e90991 0x1c641cb815d127a 0x12dc2f385e50b6e 0xad40b886d3095e)) (q (w 0x12c449f415d856e 0x1a54134c6d304cf 0x5741dcc24f04a6 0x20bc360415d8002) (w 0x1b120aec6bd02ba 0x4129815d1206 0xf4c27584d282bb 0x9a60ae82688777))) (q (q (w 0x93c113818b1241 0x12bc1348695040e 0xae4159815d0da6 0xac087415d8002) (w 0x93c0ee885e84d3 0x19c41338695040e 0x5c2133c0010d9e 0x99c36982b984a6)) (q (w 0xee400042678002 0x39c49d86c08773 0x18221e8c00104ce 0xe7418380f100be) (w 0x16d42dd87190b12 0x44c34a84b30f7a 0xee41e886d30f6a 0x22dc01582cf0d72)))) (q (q (q (w 0x38c06c86730d82 0xad413380b301ce 0x57400082b30ce2 0x576310810e81e3) (w 0x6ba078c0f10d79 0x3c409742678a62 0xee60368310825f 0x16521e8c721046d)) (q (w 0x1bb400a800f0032 0x82614e82088803 0xea41d282f71165 0xcc41d7831c885f) (w 0xd761b7835c8a57 0x172a24ec49d0469 0x18bc00780150032 0x159627588408a5b))) (q (q (w 0x16161b683710029 0x8d22c8c29b09c1 0x1c6428280c50e42 0x16ee13181d08b6b) (w 0x172e26b84d303ca 0x23622ecc5fd0435 0x3743b44385870a 0x13ec06984f48bfb)) (q (w 0xd6c17e44f58a8e 0xd0c17341f983f2 0x1826276894a86b7 0x11f433e840f09c9) (w 0x2164327828b018a 0x1e1c3fb891d046e 0x1a1444885330a0a 0x18860bf817d08ba)))))) (q (q (q (q (q (w 0xe72092c12501fd 0x18be16e88630e82 0x5e60bc86890aa9 0x19ce03082dd0e29) (w 0x2242342c2510991 0x1a9e2f886898a7a 0x1a9c25f46a98972 0x5e60bc86a78d1e)) (q (w 0x138a366c3d30ec1 0x1b3e48e828b07fa 0x89a389c6cd0cf1 0x248c11b47178956) (w 0x19e420187828e3b 0x14cc282886f0c9e 0x19f4275889102fa 0x19e60bc866b0e26))) (q (q (w 0x1b3c11b80c50cf9 0x1eea33ec17f02fa 0x185c275867d0a0a 0x19f60bc866b0cf2) (w 0x1b3e33e81290d1d 0x19f434784eb0c41 0x19ac33c86170d9e 0xa2c48e46cf82f2)) (q (w 0x1fdc32784030f4e 0x14cc282867d0d1e 0x1b3c33a80610376 0x19e430b817b02fa) (w 0x185a299c1790cd6 0x19d2327c255005a 0x13cc0dd80610c42 0x5f406282370ab2)))) (q (q (q (w 0x19ac262817b02fe 0x954264417982f2 0x5e60bc86170c43 0x1a040bc864f0991) (w 0x126c1cc41798a66 0x5e435345338976 0x185e13684d882f3 0x11441df864f88e6)) (q (w 0xdac335c421092e 0x13a4354868e8ceb 0x1a3a33cc4af02f2 0x5e60bc867909d2) (w 0x11ea33cc26d0ef5 0x240a33ec33f03ce 0x13bc363468184a6 0x135413685008d4f))) (q (q (w 0x11cc274817f02fa 0x60434485bd086a 0x5e433384b302f6 0x5f61ef84d682f7) (w 0x5ec34784b10d51 0x10a20bcc1790cce 0xcac1e2417b869e 0x49e06d812682ff)) (q (w 0x23aa078c0f10c3d 0x1194295418186fe 0x17de25985f68a57 0x17ca30fc4b10ec5) (w 0xe0c46d45f38966 0x1a260c987548ccf 0xfa2347c42d10d5 0x4fa1f4c179014e))))) (q (q (q (q (w 0x1aa626d867d8cfa 0x150a367c1a71059 0x1c4e0bc846708ee 0x6ee0d4804f0375) (w 0xf42394c4eb09bd 0xe6a1e8c5050e32 0x110a39cc37d0172 0xb7422047638fd2)) (q (w 0x1ac444586fa8ed3 0x1e0e21687688ef7 0xe623ddc0c50201 0x237c21047bd8172) (w 0xe6a25bc4b70fcf 0x11d421947e985ba 0x1fde24f849b058a 0x207e43188e1046d))) (q (q (w 0x20b60658205046d 0x139a423c1ed0905 0x11bc41f484f890e 0x5ec212483f88b6) (w 0x216e27484de82f7 0x17ca0f6c1ed0929 0x78c2dd48698b6e 0x55409d813d03ea)) (q (w 0xb3c1dc415582ae 0x2403382d483c7 0x2fc1f8839883eb 0xee62c182e685ab) (w 0x40a1f8c4eb113d 0xcac20d4583817e 0x5e43d645bb883e 0x13c60bc84f08f5b)))) (q (q (q (w 0x1f5a27ec17909f9 0x5e427d47d782f2 0x151e0bc854689f7 0x150a2a4c1790a91) (w 0x5e427c454382f2 0x14fe0bc853e89f3 0x20c20e0c1790381 0x5e406a483182f2)) (q (w 0x1d6e0bc875a81ab 0x22722b0c1790ac1 0x5e4457486b82f2 0x1e0bc800690e3) (w 0x1bda04ac1790129 0x5e42ec46f782f2 0x5e60bc84f48bb3 0x5fc27ac5450b41))) (q (q (w 0x151627d854682ff 0x142a067c0cf0731 0xd9c24a45a189e2 0x3c00a85e090f3) (w 0xc72448c6ff0032 0xb64182489d89fa 0x64c10e48af86c2 0x22de05486409167)) (q (w 0x7960f381e5027d 0xa220f3c0e71039 0x163a0e5c1c30396 0x139a45ec3eb07ce) (w 0x31411a48d98536 0x64c0df48db83fa 0x163c2be82e691ff 0x24760d387b6920b))))))) (q (q (q (q (q (q (w 0x8e225bc36b096d 0x134a490c1a7017a 0x12843b4492387a6 0x24960d381bc8ed3) (w 0xc12158c2b10869 0x1e7410c492b85ba 0x12cc0c981fd037e 0x24be06283d0925b)) (q (w 0x247a1dcc4fd0771 0x42a498c2370946 0x11bc3d0493582d6 0x214e429838e8f43) (w 0x24e60ea81d70869 0x24ee0ff82010f59 0x18a421c2dd1085 0x34c42645a18b42))) (q (q (w 0x1840df484d85c6 0x24fe13684d4927b 0x210e38c87871085 0xaba4a0c5490b9d) (w 0x16fc42c4943842a 0x1e3446d49458f7e 0x11bc20184de8f1b 0x253e23a87ea929b)) (q (w 0x254623b84750eb5 0x134a4a6c4ed1299 0x4324a9c46d07b6 0x1f0a4aac16701c2) (w 0x1384145812b07ca 0xefc26a826d08de 0x5c4261846d09a6 0x944144412b8e7a)))) (q (q (q (w 0x1bfc4a68953054e 0x7340e384d50256 0x130c270846d039e 0x4ae237873d02e2) (w 0x71e0c984b30431 0xaa40e6c56b0ede 0x1f12237c1fd039f 0x29437b47c38fa2)) (q (w 0x9b410d47d18156 0x254e0c781be929b 0x21860d482e310c1 0x255e2a181a50fad) (w 0x11b427589230dd9 0xf943d046ed8dfe 0xabc1df86168dff 0x17c42b9846d0836))) (q (q (w 0x1bb425f85ef0b5e 0x13f2236c12b0e12 0x11b230bc0b90186 0x17c42b982ad0dfe) (w 0x4ae0958709097e 0x31401c80371261 0x19603285fc88db 0x1a5a2fec1a710c5)) (q (w 0x1bb61f680d10e42 0x213237fc3e70eb5 0x7bc2214709835a 0x15cc15447a183d6) (w 0x1d7e3af84be909b 0x402463c1fb118d 0x6f2491c04f0186 0x24c61738039007e))))) (q (q (q (q (w 0xd161a583450929 0x138a1a5c40307e1 0x7ac0dc43f189d6 0x256e02d81be92b3) (w 0x1a7a4aec7ad0f7d 0x257e34986530696 0x65e1398197042d 0x115a3b9c24f0ee5)) (q (w 0x940df4457836a 0x20c0234025803e 0xa3c14a8542808f 0x8cc130850892c3) (w 0x14260b3863284c3 0x220c18e832f092d 0x111e0d3844692c7 0x1ca24b2c26d0ead))) (q (q (w 0x32c44a4967890e 0x25a60d382e6912b 0x742155c12d0555 0x4ac10641d18256) (w 0x1ee609587b8841b 0xa6a13dc12b04f5 0x4ac3d7429b8256 0x21b6095886c8f5f)) (q (w 0x217a432c12b10c9 0x4ac368485f8256 0x3e095800e8da3 0x6200ac12b0029) (w 0x4ac46e40198256 0x1556095855491bb 0x172a178c12b05e1 0x4ac2c845cb8256)))) (q (q (q (w 0x161609585848b23 0x23620aac12b02a9 0x80c130412b8256 0x236600785e284c3) (w 0x11ea4b5c2910a8d 0x4fc26c833f03ca 0x16c219fc28503cb 0x25b60078019002a)) (q (w 0x23624b7c15f067d 0x74246cc019002a 0x9cc2a34971854a 0x60c113497384de) (w 0x10b421c4975830e 0x25e60fc815a92ef 0x1912427c2a5109d 0x1802284c7790a12))) (q (q (w 0x180a300c15f02ca 0x1806300863302d6 0x180e27587b90d51 0x7423bcc0bf124d) (w 0x4fc09e807b023a 0xa640e8411d8f72 0x5400d4299853e 0x55200dc00f0032)) (q (w 0x104444841558236 0x259c30149278812 0x211c14887b68c07 0xf6c30147b78906) (w 0x211e04280908c07 0x1e024bdc4810929 0x35c0aa497d8522 0x3a407785e082ab)))))) (q (q (q (q (q (w 0x55600b815492ff 0xb7c1cd8035060d 0x17bc2c485e50e32 0xc1e0f081d085bf) (w 0x1a424c0c35f083d 0x260e0c186690f6a 0x261607780e90da9 0x12523a0c7410fd1)) (q (w 0xfb433249878bae 0xf9442e49898916 0x82610481d09317 0x3fa48bc917123d) (w 0x102431e491f818a 0x263e142822a931b 0x17724c8c7d71179 0x11ec47749938ae6))) (q (q (w 0xb84407447b867a 0x110a4cac3eb06c6 0x620d5c4810356 0xab2221c3c907b2) (w 0xfb42cb44819326 0x122624484e6932f 0x1ca246bc8d70205 0x10444c64999890a)) (q (w 0x17143b48234931b 0x1fa42cf859b0aba 0xbb617680148b37 0x216c145847d0b35) (w 0xd340ef459b8f4e 0x139a0efc313062e 0x3fa0fcc15b03f2 0xa743ec434d8a9a)))) (q (q (q (w 0xa7e14f824c8b8b 0x22720a8c40302a1 0x12523b4c2e305c2 0xdac3b647d986d6) (w 0x1fa6146896a8edb 0x227624382a509c1 0x25ae1ed87b90ea1 0xfb433283e5113d)) (q (w 0x267605f80fe9337 0x107a4cfc7b909ad 0x16f22ebc48f0bae 0x10b40c984350d9e) (w 0x98628282608d9f 0x2686270835709c5 0x23620f9c1f30495 0x19e42f949a3876a))) (q (q (w 0xd8c43849a5842e 0x26a60598398934f 0x6400780150b25 0x15362a682168b27) (w 0x15124d5c3cf09ad 0xa744b8454583fe 0x25c61ed8750853b 0x13224d6c0df0215)) (q (w 0x121c3dc49af84a6 0x174c24849b18b22 0x8fe11f84589367 0x26c24dac4870b21) (w 0xa6410649b1850e 0x26de27d89728533 0x164a4dcc927113d 0x135a4ddc4090822))))) (q (q (q (q (w 0x1e9c4d0833d1346 0xab4157828b04da 0x26f602781029347 0x1ee24dfc0611005) (w 0x1afa354c6a9113a 0x5b42144335866a 0x270e06589b69383 0xa22480c9a11201)) (q (w 0xcd4269426384c6 0xa7e0d8829e8513 0x21da19ac5b50a31 0x14ee00f80250a76) (w 0x25824e2c485100d 0xa4c133c29504ce 0x37c4bc8806938f 0xdc13349798546))) (q (q (w 0xab43df81bf04e6 0x64c2b9853d055e 0x1d263a482ae84cf 0x1fca4e4c98d109d) (w 0xd9c3f089bf072a 0x1a62588068937f 0x168216ac37b05a9 0xad41dc45a181e2)) (q (w 0x82613d82088773 0x24124dcc34b1371 0x11944a84905856a 0x1da615a876892a3) (w 0x258a4e5c19311e9 0x2444042b38566 0x89426c84ab0416 0x82e142822b07be)))) (q (q (q (w 0x265a115c4b30d9d 0x1f7c15946cf817e 0x258e03088ba8567 0x172a4cbc5730ecd) (w 0x1eea4b3c4e312ce 0xd0c1dc47bb80c2 0x15bc23988448687 0x11cc24c85c2939b)) (q (w 0x170e4cb85b28933 0x272a3a1c7431239 0x2384222499789e6 0x1044242835c9397) (w 0x135443d830686bb 0x93c42b88650446 0xc1e4a084828447 0x23f208fc11f02ad))) (q (q (w 0x81c111485787fe 0x245c25085388447 0xa14442487b818a 0x250623e888a922f) (w 0x12224ddc33d1375 0xac2244c411054a 0xf9442d42b188e6 0xab42da8568939f)) (q (w 0x274e236810293a3 0x15b428287190a3a 0x229c07f49d58ad2 0x275e3d784d6914f) (w 0x1c7e4ce80bf0e3d 0x26924ecc4c50ddd 0x26960c9876f0b6e 0x1214175823f1341)))))))) (q (q (q (q (q (q (q (w 0xcf426b83cf0802 0x9b413a8641098e 0x8fe377869b0e6e 0x9b413a817d0c99) (w 0x8fc26286a50e6e 0x8fc27486ee847f 0x2e41a6821c898f 0x6642ec434d8402)) (q (w 0x17662598197042e 0x16341ad83b1072d 0x1dbc43449db8afe 0x27760f587be90d3) (w 0x21a42b58535055a 0x15423984fb12e6 0xd3445d870d009e 0x277e25981930e6e))) (q (q (w 0x278627487070da6 0x131c4f084e90d49 0x64c45d423f847e 0xf7c31f44c780c2) (w 0x9d403089e189ae 0x64c39b88bb04da 0x1b8a4ecc9d913c7 0x131e4ec84e9098e)) (q (w 0x116428f847d120d 0x20d416b8105033e 0x1a643f0806106ce 0x26ca11fc23f098e) (w 0x1824373483590d2 0x25c432649078dde 0x26724d9c26d04ea 0xf4c4d286650a36)))) (q (q (q (w 0x1cf438084eb0696 0x258c36b49a5920e 0x131e4d284c692c7 0x131c35281290d3d) (w 0x278c4b1423f847e 0x131e22e84e90326 0x1c1c36989df0ddd 0x16cc3ab4963898e)) (q (w 0x9b428f85230502 0x1841b389bf020a 0x258c352845d0d32 0x26e43dc833c92c7) (w 0x1a0c3308645113a 0x21d43a849a589d2 0x18408285210ae2 0x1c044d987369373))) (q (q (w 0x1a62263c963098e 0x1a7c22e83d31372 0x258c26386a50d36 0xdc0d7423f847e) (w 0x131e29f852f035f 0x9d430983df1291 0x14be312873704da 0x9bc13981eb098d)) (q (w 0x18c4297861a898f 0x1174355423f847e 0x64c45d80610eee 0x1adc349861d04ae) (w 0x9d44f0423f847e 0xf943d3452f84da 0xab420f853f8516 0x261e4c3841e92c7))))) (q (q (q (q (w 0x3bc023c067008d 0x3fa4d9c1b505e6 0xd9c401470f8e1e 0x12c42fa480380c2) (w 0x22c645881049373 0x226c37f49df80c2 0x1244257841b03de 0xd941b18473077e)) (q (w 0x74c3ab84d509ae 0xa2c12f80b3041a 0xa0415680ff0fbe 0x15cc29185b70b5e) (w 0x179c2f785ed04da 0x1bfe25f84510be2 0x9b413a817d0c71 0x1bfc34986ad1372))) (q (q (w 0x134e35d84d28dff 0x8fc25a825d0dfd 0x13f43ef88828d77 0xee41cb82b706f6) (w 0x220a37fc41f06c6 0x17bc299489b89fa 0x3fc28c85210e32 0x226a299c3ed017e)) (q (w 0x108402a80b907ce 0x248c08280ff0836 0x17c42f785230b5e 0x1af4375869b0ee2) (w 0x91c39781569137 0x3fc20d80b307ca 0x17c42f785230b5e 0x7a4007819c82af)))) (q (q (q (w 0x1ecc046808f010e 0x2cc20a815702ee 0xf942f8852301fe 0x8342f785af0836) (w 0xf741ef83cb0546 0xefc26884cf1136 0x148c07f80b304ba 0x23625a84bf0be2)) (q (w 0x7bc1f5852b0921 0x26e44b987810dfe 0x226c27e84fb0962 0x1c6435e86eb0d36) (w 0xa042f785af0bca 0x41402a89230bda 0x17c429180ff0172 0x23e21e89df097e))) (q (q (w 0x9740abc74d048d 0x614124419d896a 0xa8c0ce4185830e 0x2341518156833b) (w 0x3fc059808f0d76 0x97425f85f10a46 0x1362046c23f096a 0x7a60f781579052)) (q (w 0x25cc31983df0f02 0x12c44dc826d04ea 0x195c329866309f6 0x15405c808f011a) (w 0xa04491810501fe 0x12fc2f885ed0a46 0x1e02046c23f0a66 0x1ad44dc897313ba)))))) (q (q (q (q (q (w 0x23e27d86930962 0x41407f80550172 0x17c4291853d1246 0x8fc0468001097e) (w 0x6d41798046811b 0x5f60be8612808f 0x184c4a384730be5 0x1894228861f04da)) (q (w 0x16dc2f885530c36 0x14b2106c4bf0bce 0x832267c3cb07ba 0x1972046c23f011a) (w 0x1346373820d8696 0xf4c1ef861f0c89 0x1d440ce86608a67 0x26e20cec4d10a66))) (q (q (w 0x2fc059819d04da 0x2fc4af823f011a 0x154047419d811a 0xd405c819d0002) (w 0x14f4291810501fe 0x23e11f84bf0be2 0x6762f8853d11fd 0x4fc25588f70f71)) (q (w 0xf7c1678079071e 0x183c32286db12fe 0xa62268c6830cc2 0x1e409f4185830a) (w 0x56e043815a8533 0x14ce1e383d70801 0x28605082990bc1 0x1e241368193042d)))) (q (q (q (w 0x189404686290c36 0x1dc430d408d811e 0x17c42a9808c8d77 0x23611f808f0d76) (w 0x18f2047c1c1052d 0x6a0e0c3cb07ba 0x190200dc3cb07ba 0x26d211fc3d307b6)) (q (w 0xf4c275896b09a6 0x54e0a98090852f 0x151a2ecc9730bb1 0x163a37fc27104ee) (w 0xe64418837b0fee 0x1d3601184388e5f 0x1ece275840312cd 0x12fc2f88523123d))) (q (q (w 0x1ecc33247f7811a 0x253419e48318d22 0x10241cc88910936 0x13a43d389a107ca) (w 0x248e13982ae9137 0x1e3244dc89b0cc1 0x12cc459494d8526 0x7f42ab876f1167)) (q (w 0x7f434b88308aaf 0x155e2ab86ef07a6 0xd1c1f382b30615 0x1843f0880306ce) (w 0x1edc44184928567 0x8b400083eb07ce 0xd6c1ce430b8b9e 0x11cc159830b083e))))) (q (q (q (q (w 0x15242bf82af0e1a 0xa3414887e9034a 0x16cc0cb88db046e 0x1c642c382810ae2) (w 0x1484291876f0a0a 0x3fc28d85190a3e 0x1c1c37785570e02 0x65e0fe80c5087a)) (q (w 0x236c34b828b1135 0x14643b785050e32 0xace0fe80c50a36 0xacc3dd85df0db5) (w 0x26fc1b389648567 0x148c2d9851f0502 0x1e9a185c0c501fe 0x132c22e865b1376))) (q (q (w 0xa2c18582af04da 0x14142b888db0d2e 0xacc07f85190a42 0x65c48181fd018a) (w 0x1fdc046822d04ae 0xace4a586da832f 0x148427485711345 0x1fdc35280c501fe)) (q (w 0x125a0cbc08d032e 0xc2e26c847306ce 0x154c459435b84da 0x7f435d85f10927) (w 0x65c30d808d0c62 0x8b412b89028aaf 0x9b413a817c8d77 0x121426785ca82fb)))) (q (q (q (w 0x1e9c42d8615054a 0x189430c83e507da 0xf7c4cf44cf89d2 0x15442d787c08f6f) (w 0x1544259821a8aa3 0x188c30d81fd02fa 0x133c31284e91296 0x155c04686bb0c52)) (q (w 0xf7c361408d832e 0x6415f838e832f 0xc9400a800f11ba 0x155e425838e8aa3) (w 0x61402382870141 0xf7c307816109a2 0x11e17f86610c8a 0x1652050c0390771))) (q (q (w 0x4f409f80790236 0x1844138876827b 0x12fc1b38908827f 0x134606189bc830b) (w 0x6fa0bcc18d02f1 0x13cc2b8818d9286 0x1aee081851f0a42 0x18ca3e0c9ab0801)) (q (w 0x21d23fbc6450696 0x13ac2f884d70ae6 0x1934322877107a6 0xa5e34882969007) (w 0x20c625f89290be1 0x20c4380484b852e 0x2a4401884b1063 0xa2c3af484b811a))))))) (q (q (q (q (q (q (w 0x13ac136848709c2 0x18e4358897112d6 0x2a4425866d0d6e 0x1fdc31c475f811a) (w 0xa5c0ce84be8fef 0x974123419d8fee 0x1dac15184ab052f 0x6763fb819d0cc2)) (q (w 0x19b435887b30ca9 0x3f43fb83df033a 0x2a43af80b3017e 0x7f40bc419d811a) (w 0x25aa0bcc22d0002 0x21042708651090e 0x9b43c6828b0526 0x200c418897109d6))) (q (q (w 0x674062808d0152 0xfe41ba8400833b 0x5bc301817b0852 0x148c2c1805d0c16) (w 0x8fc0a885f10cba 0x190437384bf09d6 0x2a40ce86ef0cf6 0x994322405d811a)) (q (w 0x676275819682a3 0x20a2301c89d0f6d 0x16c023466d83de 0x1b6c08186b104ba) (w 0x1c043b885f10a46 0x2340548151033a 0x26d43db404780ba 0x258202ec3df09a6)))) (q (q (q (w 0x17d43c087d704e6 0x40c023804f0ebf 0x1bf436280a50156 0x1dc42f885230962) (w 0x2a40a8819d0e02 0x22c1254047811a 0x3f433082a304ba 0x14f402380b3017e)) (q (w 0x1c0435887710be2 0x2340548151033a 0x22e4b982ae808f 0xa44081846d09f6) (w 0x1574291871911b6 0x1dc42f885e50ae6 0x40ce87010dfa 0x2ac023822d018a))) (q (q (w 0x2340548151014a 0xf940b78424808f 0xe4025839d0c16 0x1af405f85830ebe) (w 0x17c429184b10dd6 0x1bbc3b885e50e32 0x19740b186a88097 0x1b9c275823f0096)) (q (w 0x2a4023867b0c82 0x11e04680a50156 0xe643e2852b092d 0x22bc16f80fd09fa) (w 0xe441bc82c310ee 0x29405583670ed6 0x16242f2871907be 0x17b414085ef0b5e))))) (q (q (q (q (w 0xd8c1dc404b8ee2 0x13c0f589b682a3 0x17d410a81bf0372 0x58e05280ab055a) (w 0x15cc258863b0c92 0x2a43b885f10a7a 0x12a0b7c0a90c9a 0x11c0b7804b81d6)) (q (w 0x27142a840eb811a 0x261401782d10296 0x52e15182970722 0x11542d587a5027d) (w 0x3ac1b3814b0cca 0xbfc3b583810956 0x234023816f07be 0x52e03086ba81d7))) (q (q (w 0x3ac02586b7018a 0x12e046804702de 0x3ae0b088f70239 0x13ec10a895912e5) (w 0x67602782ad0bea 0xe641cd83eb0141 0x40c3b583790143 0x179438c80a5087a)) (q (w 0x2ac3b885f10a46 0x91c255876a852f 0x2cc14b42df8546 0x5bc025825d05be) (w 0x54214bc08d008e 0x1c6422a833b0072 0x5462f785af0bca 0x54432b86630339)))) (q (q (q (w 0x12c405280ab0206 0x17c429e85230ae6 0x8540df41518ee2 0x54407ec0fd0bea) (w 0x1dc42f8853d0962 0x11c025843d052e 0x220c3ab4151811a 0x13c2fa84fd04da)) (q (w 0x2841bd80010fbe 0x17c429184b10206 0x17bc2d785e50e32 0x3f43b885ed0502) (w 0x14f425880a50156 0x12c21e87710be2 0x3f60a8808d008e 0x18420a8c0c50ff1))) (q (q (w 0x19f40c981610f62 0x23dc3dc894708e6 0x2614167838f0956 0x67634883df05be) (w 0xa544b9804f09f5 0x148c15682af0206 0x13c35d42978ae6 0xcec22a83630772)) (q (w 0x2fc14b859f0b66 0x10f412e819d0cca 0x1b4c38380a50156 0x5bc07e804b0dc6) (w 0x7420cec047011a 0xa444db41d188f2 0x148c15682af0fde 0xb2c4e442978ae6)))))) (q (q (q (q (q (w 0xde40b0838f023a 0x10f402d80a10c22 0x1aec371869107be 0x29405582970b3e) (w 0x28606286d30e0e 0x19941f6829313a1 0x3f40ce86b70142 0x11c046816f0096)) (q (w 0x15cc2588162808f 0x12e3b885f10a7a 0x107c2dd8039134d 0xcec16a83b70206) (w 0x1bba050c0bf07da 0x11c35e86eb0096 0x14f40c64047811a 0xe5420f404b8ae6))) (q (q (w 0x12c2c585b30fc6 0x3f603083670296 0x19da0b1c0a90c7e 0x63602e816f81fa) (w 0x2a40a089a502c6 0x676274894b0d4e 0x176322868300b9 0xa5e03083671021)) (q (w 0x18cc31f80bf07da 0x174054818d071f 0x252c35380a9033a 0x1a0c301405d89d2) (w 0x104442d418d8c8a 0x5bc301419d890a 0x13a40c6894b02c6 0x19120b1c0a90d4e)))) (q (q (q (w 0xc84209416f871e 0x1dfc35f818d863e 0xf7c26b827f0643 0x252c02e816302de) (w 0x2a41c986a709d2 0x1f0202ec047011a 0x22740ce87b9067a 0x1b5a0b1c4e90cf6)) (q (w 0x52e25a89070296 0xedc0b7c2670b65 0x52c4d884d7077e 0x19ec375843d045a) (w 0x58c32e80bf09d2 0x11c04680a90c82 0x9b44a6414b80ba 0x16bc050438f92e2))) (q (q (w 0x1972209c52109fe 0xd0a236c1fd0d2e 0xcec20f80390606 0x148427f85af0206) (w 0x1b9c1f6846d0ab6 0x2fc0a586ad071e 0x17432081630cba 0x29405580a9087a)) (q (w 0x1eca023c047011a 0x11f4403405d87a6 0x11cc1f284910297 0x9b409684d90836) (w 0x17b422885af0502 0x1a7c04684bf0bde 0x1a9434d866900ba 0x10444034163808e))))) (q (q (q (q (w 0xf2c1ee88d9090a 0x58e023869b02c6 0xab43f783e90fd1 0x11442b9852304ee) (w 0x1a5435184bf0be2 0x1a940b18693011a 0x237c3e24163808e 0xf7446c4303897e)) (q (w 0x18140b082988687 0x3bc13687db0bc6 0x114429180b301d2 0x12fc12e85f105be) (w 0x58c31b86a507be 0x2212074c0470d36 0x9b43ed860502c2 0x12fc2f884510a46))) (q (q (w 0xf7c0748693018a 0x1a9434d81630c6e 0x13043a840e9808e 0x1a9434d80ef87a6) (w 0x942094163808e 0x12fc2f885ef0a7a 0x1a9404686950d46 0x3a432981630d3e)) (q (w 0x11f42eb40e9808e 0x11cc43684e107ca 0x19a439984d30b96 0xf2c1a1416386ce) (w 0x67444e816305bf 0x13a44a58699096a 0x252c14b869882c7 0x194c1f680bf09d2)))) (q (q (w 0x3a4353869f02c6 0xe62023c0470d36 0x144405640e986f6 0x472056c0f109e2) (w 0x9c29d411d82c2 0x15cc266826682c7 0x185413687710be2 0x10f41e9805d0ea2)) (q (w 0x189431686190c36 0x3ac30a405d808e 0x12ac33a84550bfe 0x18641ef876b04ba) (w 0xa042f785af0c4a 0xd9c25884bb0bda 0x186c318805d0c52 0xeb808e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(2,1697917539571220550),(3,19949194611137382822494212),(7,119860593524869),(8,136351858475061),(10,119860593524871),(12,119860593524883),(13,995412629462941724),(18,19864395781),(22,99512312578073),(34,122060489285767),(35,1040430480170344473),(37,238047824355336),(43,1261048029516038149),(46,8523409170936219246679),(50,716158662683533447),(52,11363739317949035880468),(53,720660063086321797),(58,14295908557),(63,7895918079571503816727),(68,123709488275606),(69,1819630178432098350),(70,1040430480170344468),(71,32038858770779428822024222),(74,14647012062339038109700),(77,101717040627765),(78,122060489285782),(79,127008023134415),(80,479174402800838323340455460717468064063492),(86,1033125766064871882756),(87,47193192023211805683315383902830428164),(88,196819493773319),(96,153936527040534),(103,12617996332616565121031),(106,212945636025492529259076435972),(116,1540282755714834454),(117,614088081703950426417291518025),(119,15101239417),(120,548888),(124,118211795853513),(126,3579060203602965635093),(132,6789122479188201316485),(136,828749752879423623),(138,66528238559263),(142,8117351107838478622865),(143,67103463518288104782012566),(144,117110606110829),(145,2924865),(146,544999328264142868),(147,1040449724912705683),(148,16712007905),(149,1071978769387192482),(151,8120770627),(152,991294),(153,14765695123),(154,1040449725718405270),(155,15906414764),(158,544757697290703331378756460678),(159,12102055021375985885209),(162,1157542215377420469),(163,21475287071),(165,122058072907887),(167,3468235611326772363289),(168,819741999438700567),(169,552184127567573824471785635976),(170,67103500276667713489936531),(171,202324905001070),(173,67103020796430335752716433),(174,828761849185116310),(177,53331213066245),(180,119860593524803),(183,13023878753678162042911),(184,2039992),(188,51509734987502575441508606129532452868),(189,1153045214430617760),(190,9445692316026898128920),(191,262471399174585426130516852764),(192,118211795869846),(194,66526963810377),(198,1008928926440464542),(203,17181614237),(205,11544076420),(206,136904701501599),(213,1612345298024587311),(215,10847144912193109417993),(219,100067236438150),(221,1333122116966621191),(224,1117014217918627960),(227,169328817643570),(229,103915929854108),(230,176475643224114),(231,34088887427122),(232,1067465824112328866),(236,14698586322),(238,101167217918125),(239,70126184003803232857030790),(241,7859249834636969386117),(242,120958896832669),(243,999917329071923353),(244,1657445621768380463),(246,202315508604967),(249,8818399452329718177942),(250,64080743203954847623815303),(252,8486502177488013353110),(260,6678505075586893078685),(261,117110337872029),(262,123709286703134),(267,1387141674136010772),(271,23958749264),(273,1153022122068820121),(277,59380540563509),(279,11363716796102272589844),(287,15101304860),(300,24093073524),(304,124825870961233410323308582),(305,860291444757594268),(306,1843413),(307,15975357805471690301471),(308,887310291930628229),(309,1950093276958892040),(317,851279847053607069),(320,3481969),(324,17181671633),(332,8117414157133615865989),(333,105015642783906),(334,105014904504479),(335,8523220018653901873302),(341,1441203012210237461),(344,1067416889938198564),(345,9445854489055131861064),(348,16711606425),(349,887298196832829572),(350,4482939947130961613721524744781852),(351,950348591616016516),(352,136353871896696),(356,1459208065542299652),(361,112163609419908),(362,1540281106178498585),(365,1612345298024783945),(367,995412629463138356),(370,12027664488512367419398),(371,12027736546106405347334),(374,981896882443313287),(376,65894390187793823386845316),(378,17181581517),(380,963883583378350214),(381,9445782426511681839238),(382,131407076245678),(385,66526963793993),(387,33551602663459632861003820),(389,1657445621768659017),(397,136904298635417),(398,15053020595190753755202),(400,77379517587590867309740190),(402,119860593524899),(410,10367493555622657843225),(411,117112082858116),(413,12618009843414641926169),(414,16711786684),(415,120958427070621),(418,24696840271),(420,196819494232119),(421,15100993695),(422,35062058741003644666282003),(429,1657445615661555773),(430,8523328117690885988497),(436,59378527404049),(443,23891304501),(450,14698602694),(452,4280140080439831953476),(475,1585320401323089951),(476,30830486416546749686530052),(477,15839535317),(478,120410952949917),(488,15237433991081509568534),(497,17180762173),(500,14942159953224739758086),(503,1585320400517718047),(504,15101313214),(505,122407650373614628820762655),(512,119860996194508),(515,202315508785189),(533,13578280981662238580744),(535,8523395679379461947524),(536,140743998513177),(541,1603345246266621997),(545,1013431426018943123),(547,1612349146650951735),(551,576949881706115761722038304918),(552,991292),(553,1121527164670107874),(554,1585320400987488287),(555,8560329705973257527431),(565,136904298586271),(567,34088887443509),(568,1884387),(573,16711647404),(576,3022910),(577,1648378493358686254),(580,13892968607),(581,100617461948569),(585,238047824592916),(588,1067417440499851302),(590,1396180210076278806),(594,15385134060406556999730),(596,1071984270166614182),(603,544999333096554513),(608,1548409),(611,262474118261465293877613486089),(615,75264155351373195988623384),(616,153937466564615),(617,17181671597),(633,3481897),(634,12876304794493026664514),(635,163279154626568),(636,1751958533056086060),(637,1823994134176776196),(638,1842008532686258180),(639,3514711),(640,32988906012710),(641,3800452665382795665430),(642,3383607),(643,21542830160),(644,725163659088871452),(646,3350793),(647,3350797),(649,14430150813),(650,3350805),(651,1819515279198765102),(654,3449113),(656,3514649),(657,3547417),(658,3350811),(659,3547421),(660,3383583),(662,981897982155882520),(663,9445692342415915458613),(664,3252519),(665,123709890920654),(667,3449129),(668,26297162157928486757777430),(670,3547433),(671,16710885439),(672,14352044320389790793794),(673,1783483730447679532),(674,2150098842092411620113823582699524),(675,1819512527466643500),(676,1842030525603495980),(678,1265544484197007380),(681,3547445),(682,136901480063138),(683,103371275103817705248571414),(686,3547447),(688,32038784983802034472189980),(689,1612345298024710199),(690,15101051039),(691,80273342496875),(697,3547457),(698,3187015),(700,3252549),(702,3252551),(703,3318087),(704,3318111),(705,1261055726500126728),(706,1013429776953188487),(707,3481929),(708,3514697),(710,14942340130748496445506),(711,14610298737421724516418),(712,1153052358772883618),(713,981897982156275784),(714,116558031536260),(715,3579091739247999860758),(717,616561238747529126255585058838),(718,2810167),(720,21761550277852453192908804),(721,963850593599782998),(722,819735405523927094),(727,3514721),(728,1035908187637710950),(730,15237433991081979469849),(731,3416421),(732,3481957),(733,193520556818509),(735,2941225),(737,2891967),(738,8191196629828961018006),(741,1153042463705120930),(742,1396172513025081391),(747,495455339148984400),(748,1000348642941704598906921451526),(751,136904701452472),(752,1008886589873487968),(753,810728206269186100),(756,3449209),(757,8523251547150365376687),(761,1603450799382765588),(762,8121122876),(763,195720318058549),(764,229252738285621),(765,1013427027636928646),(766,1612345297286537271),(768,725163654659670032),(772,136904701649097),(779,15089828501747556081668),(783,8120606749),(784,140754199945369),(791,3800452665382795526166),(798,1117012568181407864),(805,196819494158391),(807,14764843069),(812,711649014467035166),(819,14295826579),(821,1657518185039798352),(822,202326044827695),(823,8120623135),(825,3800466176181677580313),(826,1657518185039798289),(828,140752253198397),(830,1067474070583640221),(832,136904298651801),(834,140754199961781),(836,66524144902164),(838,107605761662528336062488612),(839,195719982514229),(843,1396163716932059167),(851,16711950549),(863,17181671628),(865,17181671637),(867,17181712597),(869,2924853),(870,15101255893),(871,3579082729299630088217),(872,6789226075725002719382),(874,1116972980930379896),(880,16711925823),(886,12618969115633971027999),(891,3456759802610970293228846808983953707041439748),(895,1819512527667970077),(900,13209409044479287418887),(901,12618036868861838114889),(902,9150648027178038960181),(903,194065480204308),(904,999917328869679127),(905,1783486482649399342),(906,3579060201952221798408),(907,116010826244260),(908,3383639),(909,66498963579883554308505740),(910,1697887299444195350),(911,3468379744107034255380),(912,1540282755446104086),(913,1396149973036736534),(914,118211795476633),(915,954847243776589854),(916,15973753054),(917,117112082866309),(918,1387154318519672857),(919,59157582658984906510850755939635740676),(920,16712040668),(922,196819964190790),(923,4026966036),(924,1540278906014343187),(925,123709823557805),(926,2040040),(927,16711999689),(928,13245226163519336554518),(929,1391668913867513909),(930,828762948696793238),(931,53332488618046),(932,53332622835772),(933,1040449725517078678),(934,13134604251916461481989),(935,136353871233117),(936,15101296828),(937,2629943),(938,544965795038658580),(939,1657518189536092240),(940,226505905651792),(941,262470492037476332793191841836),(942,3080313),(944,14765711573),(945,108210298332287599078989862),(946,140751784026269),(947,2621631),(948,262474421489161483201370275844),(949,14295908509),(950,53332622688273),(951,3416373),(952,25233924149),(953,100617461932185),(954,8117526766917590098084),(955,16712007864),(956,10330568523584068886553),(957,13208904707847851196512),(958,8486403092793753395252),(960,8121122878),(961,1612349146651091017),(962,1013396238090027144),(963,3383655),(964,15101239484),(965,689133764974657566),(967,3557007380),(968,3557007385),(969,905310946544763025),(970,3407932),(971,1121512867863363608),(972,1121498015665127448),(973,27649359932),(974,2531625),(975,2629929),(976,1612345298024652847),(977,11438053304460718260262),(978,3449161),(979,16711925950),(980,3579082725450735730696),(981,3579091732649990471688),(982,262474420603587145679784525828),(983,103915996954786),(986,136901480063140),(988,103915527094429),(989,10330568534580795744276),(990,12617996332616565071891),(991,19864657958),(993,3579082721599223398408),(994,193520556802121),(995,188572754493532),(996,33249260510085932839911446),(997,130856582103199),(998,725166955677581328),(999,436889300727283720),(1000,3456759802610970293228846919682433648594984981),(1001,7047484999105744412680),(1002,193520556818449),(1003,1787965337157812228),(1004,202317522280465),(1005,153933305790481),(1006,154487894032464),(1007,3014763),(1008,436889300727177236),(1010,3579082725450735714312),(1011,207264452149328),(1012,1819512527802261548),(1013,59380138213456),(1014,180871340670984),(1015,153935319080967),(1016,2629913),(1017,32987026735124),(1018,34086538362900),(1021,1396146124611698710),(1022,3579091732648782143496),(1023,1540278906014556182),(1024,3375164),(1026,32987026735112),(1027,130856783372447),(1028,1261037034399662085),(1029,162731277991944),(1030,8117414157133750182035),(1031,3579091736498750930966),(1033,124258908299411),(1034,124259109626003),(1035,905324690909896837),(1036,8117553784115428581533),(1037,1396146124611698719),(1038,122060220833942),(1039,31133049917338539434229782),(1040,136904768397465),(1041,34088551759894),(1042,1153058409375260853),(1043,14765695045),(1045,24763482120),(1046,1396163716931960851),(1047,14430150852),(1049,574464933503090080909326614660),(1050,60480387719188),(1051,162732620169241),(1052,1612349146651058246),(1053,15237506057473788264470),(1054,963857191877664901),(1055,69823804902881143901438114),(1056,140752589406367),(1057,15237474527328594370598),(1058,28522168428),(1059,62870599701049876713406600),(1060,828762948695810071),(1062,29058646076),(1063,127008492609695),(1064,4464634535077372117014),(1065,107602515472476605887823908),(1066,123709488152726),(1067,1153045213558153376),(1068,196819964190758),(1069,16712057054),(1070,14899724399),(1071,6789226077374270161046),(1072,196819494297607),(1073,1612345297286537254),(1074,9445584247236215611554),(1075,117112082342021),(1076,229255422582804),(1077,2804229396311583113222),(1078,9445732860525622345887),(1079,1396163716931960863),(1080,17614157431096058850378155918396276740),(1081,900819991636017215),(1082,2621629),(1083,1477234008990973960),(1084,202317522280521),(1085,31133049957879182753316889),(1086,15906472101),(1087,24698020077),(1088,15906152580),(1089,15053020599039849799746),(1090,990895282853224593),(1091,202317522141261),(1092,1261023840260128773),(1093,196819964190775),(1094,1116996073828941976),(1095,1040453574143418569),(1096,1008926177124515936),(1097,25300336648),(1098,1396163717401862163),(1099,1396149973036507155),(1100,140751918317727),(1102,140752991936671),(1103,140752388022431),(1104,195720855248932),(1105,8121057347),(1106,66527702081572),(1107,207259619737620),(1108,544999328264142856),(1109,1459210814321369092),(1110,1603345246266908740),(1111,12101501009351378804804),(1112,66522131365896),(1114,17181671533),(1115,954848886466486293),(1116,19864428549),(1117,19792887185416),(1118,119687567288493311217205314),(1119,1603372184838701124),(1120,195720855248964),(1121,3088743),(1122,995412625301143568),(1123,855784544581083175),(1124,855784546460033047),(1125,118211795820677),(1126,1603345245595533317),(1127,981902380337037398),(1128,968389382095954055),(1129,235851754471504),(1130,56629546901512),(1131,2951807851951399550984),(1132,981897982156111924),(1134,981897982156275909),(1135,3088737),(1136,2941239),(1137,1616826354777866278),(1138,122609976639518),(1139,1040453574143320214),(1140,8560329705973257519238),(1141,118211594543254),(1142,56629010030614),(1143,16712040636),(1144,56628540071958),(1145,20892398829576),(1146,162734633574436),(1148,9186974001297793409062),(1149,140752925212878),(1150,9445746397715132653728),(1151,19864657928),(1152,140752924950702),(1153,16711950520),(1154,262474119257666047147497807878),(1156,207264452165712),(1157,544999333096570953),(1158,202317388062737),(1159,63778253305456582278062212),(1160,202866405638224),(1161,60479649841232),(1162,959377234770362533),(1163,990891434562527377),(1164,1603345246266908708),(1165,3579091739248268337174),(1166,1396172513494884405),(1167,1261055728110739476),(1168,11437445230550092865561),(1169,21475270701),(1170,162734633574408),(1171,1008928925768999008),(1173,12101528030949210136644),(1174,32989040254984),(1175,15237433991081509568537),(1176,12028610257628657418311),(1177,120960574890117),(1178,707149264204210312),(1179,14430150861),(1180,1603345245595476013),(1181,262474420603564631530274086916),(1182,162732620152857),(1183,17181802557),(1184,196828621234231),(1186,60480052174886),(1187,129756667805853),(1188,16711909564),(1189,140754200355017),(1191,53332488618061),(1192,4021795574920528740398),(1193,19864592392),(1194,1013428126007681177),(1195,2150098843603716468584701136879620),(1197,162730137034769),(1198,6003855717101498032639014303055876),(1200,1783483730783207455),(1201,1585443007405760592),(1204,98530332314965985953374214),(1205,123706736394397),(1206,1035947774888738918),(1207,990891434495418521),(1209,1819512527668027438),(1210,12349513891),(1211,1603345245931077668),(1212,8486502173639722655897),(1213,202317052379183),(1214,66528238559279),(1216,193528073035870),(1217,100616253669428),(1219,60479649857616),(1220,614073574520206457037761798231),(1221,12751593567),(1222,1117015316825890936),(1223,101167217803421),(1224,2150175607069896720337864199553028),(1225,3023169),(1226,463924093772226582),(1227,233653133566005),(1228,127008694321359),(1229,77380402864621536135602263),(1230,1261055726500126740),(1232,17181565118),(1236,1540314091997552722),(1238,824246703410585736),(1239,140754199961753),(1240,9445773401169344086173),(1241,8523301086194899755143),(1243,262463237855265752722788368388),(1248,9445746396615687774361),(1249,17614035677212176345102210519787421700),(1250,1040453573606301855),(1251,32040297639329678275895302),(1253,1400676115538296870),(1254,21543886958),(1255,16712056927),(1256,423386197889835033),(1257,846844688952788766475218501639),(1258,11843201538727361036295),(1259,1153042463034032290),(1260,77379812645372368141885460),(1261,36998073766664101991788927009495294958802175541254),(1263,66525352632340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c4075861f0c25 0xb9a075c0470c36 0x15d4428839b07d6 0x1684285837d012e) (w 0x6e40df803700c6 0x17c429e8675004a 0x17bc2d785e50e32 0xa5e25d85ed0502)) (q (w 0x10f407582e78326 0x18a430d84b1011a 0x3ae023863100ba 0x71a1a1c3c30eb5) (w 0x187c30983df06b6 0xa042a986290c4a 0x12ec2f881fd0bda 0x10f417386310962))) (q (q (w 0x187402e8629011a 0x186c31884b101d6 0xd9c3a4405d808e 0x133c0be8748811b) (w 0x1a9c31483670c36 0x174274894b0c46 0x1c6a02ec0470c4a 0xbe017802b135a)) (q (w 0x1a32041c0830121 0x209c2fc40eb8326 0x71c46387be85cf 0xe3e0fe81c686b7) (w 0x104e10b820110d5 0x1cb2236c9970ab1 0x1de438f851b0ede 0x1c743b844798152)))) (q (q (q (w 0x2292266c1fd034e 0x126c10d44f18326 0x1dbc38c83990e42 0x86e07f851b0a32) (w 0x133224dc1a71085 0x127c42944cd818a 0x1c64376450b86f2 0x2640a745118a0a)) (q (w 0x118439e4099840a 0x70c0e282a6829f 0x98e131847a838b 0x2a410d42a7838a) (w 0x67c059862e8437 0x71a295c245048e 0xf8e0fe822b07c6 0x14ee43185bf1015))) (q (q (w 0x9d4054854d0209 0x15463f683088a9b 0x14e411b849f1395 0xf94251859a893f) (w 0xb740d38503093e 0x21ec251849e8a07 0x8e4470888a893f 0x1e9c42d828b08fa)) (q (w 0x22741904539834e 0x9f626b89d704fa 0x1a7c38084f10df5 0x65416384388643) (w 0xe7442488628ab7 0x15d616e87190f0e 0x162e1e583dd1121 0x69c24fc0c5093d))))) (q (q (q (q (w 0x69c16e849e8b37 0x180e23e883a8b7f 0x712302c1930a99 0x13141318461033a) (w 0x6764d08621135e 0x146424289cf0b69 0x31428181030df6 0x181434f85550d62)) (q (w 0x2684145868300c2 0x140e2c583df0c8a 0x8da317c9a11121 0x1e6a236c1a708da) (w 0xa22331c50504da 0xc9415f468d87a6 0xa4c19a899c864b 0x1aa61ff8998866b))) (q (q (w 0xf9428c860310b5 0x11e605f84790ef2 0x180e23e83e50f91 0xaba35dc74307c5) (w 0xf0c21046ed8dfe 0x1bb414882ac8e37 0x42c1c1890e8e3b 0xaea38fc9330716)) (q (w 0x1c7c1c880dd01ae 0x1cb60af87219266 0xeda399c3df0e41 0x14442d347438b4e) (w 0x29e05388708ebf 0x16bc20d83bf09ad 0x13923bcc4bf0bde 0x1de41f284d510fe)))) (q (q (q (w 0x17c42b982ad0516 0x130425f85ed0502 0xad415b839689cb 0x1de61bc89a8856f) (w 0x3ae2db88b501d5 0x15cc156828b1341 0x162c25784b90be2 0x130627284c109ae)) (q (w 0xcfa272c3650e35 0xde4395471b87be 0xf1627a83c48e57 0x13d61c587790e3d) (w 0x64c0e384130bf1 0x7fe0ff81c68827 0x1c7e02c82c710ed 0x1de61ef867d128d))) (q (q (w 0x2222056c2010159 0x154404420180aa 0x1e361ef89168eff 0x1e0426c866d0eb5) (w 0x19b6136827704e2 0xf0422887df06c6 0x16ec20d841f077e 0xa042f785af095e)) (q (w 0x3ec078875d0bda 0x19a439686988f63 0x18fa31bc6530c6e 0xcfc27ac63509ea) (w 0x24243ae433f8c6e 0x17cc21f82968c6b 0x14f425787bf0326 0x179c2db85f10aa6)))))) (q (q (q (q (q (w 0x1d742f682810922 0x13d63bc84f4852f 0x63c45289db0a2d 0x12440f782970ac2) (w 0xe6426c803d08e6 0xdec136825f072e 0xefc0bf84510f02 0xa042f28719095e)) (q (w 0xd9c078875d0bda 0x104c13684f4852f 0x1efc0c981bf006e 0x1cac428433f867e) (w 0x1e4c0ed80b30102 0x1c404380930122 0x231431f801b0c66 0x180419f83df07ba))) (q (q (w 0xd9c1b58297076e 0x154c29e85e7095e 0x16bc2f287190be2 0xa043ef80fb0bde) (w 0x18d41af875d0bda 0x21e31a83650f62 0x21e04383630c69 0x15cc257897d0dd9)) (q (w 0x19aa19fc75d0be2 0x17b414085ef0b5e 0x46405744f58eba 0x65403180770006) (w 0x1bfc0f581b9037a 0x1454287827704e2 0x1e042c685250a1a 0xdac1b2888308a2)))) (q (q (q (w 0x1f7c27a841706ce 0x149c29e84af0c3e 0x1d742f682810be2 0xf9c1f580fb01e2) (w 0x7fa001c08707da 0x1efc0f6895112e6 0xf142104063892e 0xf9c1f580fb01e2)) (q (w 0x16bc04380030fbe 0x1d742f682810bde 0x2be23a849680ef 0x1d742f6828100ee) (w 0x1efc0f5897280ef 0x11dc42e84908233 0x97c145811904f2 0x16342af84510f02))) (q (q (w 0x17c429e84af0a82 0xfac1f280fb01e2 0x17b414087df07ce 0xd94043875d0006) (w 0x19b4228400380ee 0x107c1df83c106c6 0x12bc15b85bb0836 0x17bc2d785e50e32)) (q (w 0x1d742f682810fbe 0x18ac4e2852c80ef 0xe6a043c6150c3a 0x13c30b84fd06fa) (w 0x13641e583dd010e 0x12440ca893108e6 0x7bc0dc81bd10b2 0x1d6c2be833f03d6))))) (q (q (q (q (w 0x14f445e858d063a 0x17943c387190be2 0xfb41f383eb07ca 0x9c413b84af0f02) (w 0x1144136875706ce 0x17bc2d785ed0502 0x12140b440878eba 0x1cd41e583dd0d92)) (q (w 0x201c239848d09b2 0xad400086571146 0x11441368757010e 0x17bc2d785e50f0e) (w 0x1d742f682810fbe 0x139403b83ed07ca 0xc3ae85ef0b5e 0xee445588ac80ef))) (q (q (w 0x11cc01e80b90af6 0x13641cb83990c2e 0xa5c136837b1172 0x61422883bf078a) (w 0x14f4257841b083e 0x16bc2f385b70be2 0x179438c82b70bde 0xa043ef80770eba)) (q (w 0x107a01ec75d0bda 0xd94057408786c6 0x16bc043803d015f 0x1d742f682810bde) (w 0x1e3408c861a807b 0x17fc30a858d02c2 0x10ea043c0f10c26 0x464455827908ee)))) (q (q (q (w 0x15042c685790abe 0x97c1f383eb117a 0x1f3438d411986ce 0xddc31d86950cae) (w 0x21c45c811882d3 0x12bc22887810842 0x5a41e285f10a7a 0x17bc2d780030cea)) (q (w 0xfac2f385b707da 0x1d742f682810fbe 0x2bc01e83e700ee 0xe3ae85ed0502) (w 0x106a01ec277055d 0x6e203bc3e70782 0x21c2043c43f0322 0xf0444140af8786))) (q (q (w 0x1c7208cc41f0836 0xb6439741698b1a 0x7fe46f84be83db 0x5a2045c58d0115) (w 0x57c399427989ca 0xad619883c4852f 0xdde05580a509f9 0x10ee40481990e99)) (q (w 0x10cc0c582c30ee9 0x12bc26c8473114a 0x17f43154433885a 0x2452246c6230c3a) (w 0x93c113814503ba 0x251c3224145840e 0x24ec0e3826d04ea 0x10b423984770ab6))))))) (q (q (q (q (q (q (w 0x1bf436283210f7e 0x1a7c258869f0df6 0x17c42a9853d0db6 0xc25f85e70b6e) (w 0x1d9c2734477896a 0xde438583e509eb 0x1ac423e8207095a 0x1bec23885fd0f06)) (q (w 0x15cc38c878708ee 0x1b6c25f85f10bca 0x1bfa23bc0ef0006 0x193c48c450d87d2) (w 0x16dc257819305ce 0x843eb871285cf 0xb0c41681b9115a 0x69c49281ab04c2))) (q (q (w 0x1ac43bd839106f2 0xb9c34f81450716 0x14f42ae842d0d8a 0x21842f385b70be2) (w 0x11dc25c85e50f0e 0x9862608003095e 0x9d448c832f0825 0xb9e2db81930d1e)) (q (w 0x6e401084fb0dd9 0x69c49281ab105a 0xb9c34f81450d62 0x218413083df0c8a) (w 0x157429e85530f0e 0x17c42f385e50ae6 0xbfc257842d0972 0x130431486fd0d8a)))) (q (q (q (w 0x104a0a2c00308ee 0x11cc23a84d904da 0x17d20d5c69f0642 0x6ac219826184da) (w 0x16dc2a9847705fe 0x1e1c43084af0bce 0xc25f85f10bca 0x2e407f41ab896a)) (q (w 0x1e842a383e909f6 0xabc156827104ee 0x22e40d583df0c8a 0x1bf4362842d10c2) (w 0x14f429185730006 0x12fc2f287870be2 0x10c1874145828a 0x3bc0a24043862e))) (q (q (w 0x51407786fa828b 0x1de432241458006 0xb9e1be87bc8357 0xc3e07f83e90dd9) (w 0xc8606182e31075 0xc3a219c7410889 0x14240d5447793a6 0x1a5c0d5c26d04ea)) (q (w 0x12bc0c981fd0432 0xa2c3c044c18006 0x162c242841109ce 0xb0c45f82288a13) (w 0xe2c1c884730956 0x198443a850909b2 0x179c2db85730cde 0x154c260869f028a))))) (q (q (q (q (w 0x12bc25c85f10aba 0x1bf413344c18006 0x37c0d5835a84cf 0x14f413386610546) (w 0x8920d5c6b10aa6 0x1a7c103824f04c2 0x18a426086b10356 0x12bc25c85f1087a)) (q (w 0xfa20d5c003028a 0x191407f833f0fde 0x8b4062825b0416 0xc37e86c5096a) (w 0x99e0a280fb008e 0x9340e9883d0335 0x62c0dc819f138e 0xab4027828b111a))) (q (q (w 0x3ec1c981410b06 0x7ac37f419b840e 0x3fc1f485f5055a 0x12e42f885230ae6) (w 0x19140b0871a83a7 0x67c12680b303a6 0x6fc0dc860f009e 0x14f437e86c512b6)) (q (w 0x81c25784b90be2 0x62c44641d38546 0x1ac40cd866103a6 0x3ec023826104ce) (w 0x51421e84b50356 0x14f429185730dfa 0xc25784b90be2 0x5160f6839c8007)))) (q (q (q (w 0x66e26c887d0451 0x13ea001c0ef0005 0xf8a02bc3e900ae 0x1a942fe85c90aa6) (w 0x6ae00186e30e0a 0x17240e9c53d0f7d 0x1c1435285fd034e 0x24620f6c4e90dc6)) (q (w 0xa04031421f843e 0x15bc2c6876f0a6e 0xfac1f3856b0ada 0x18e1b3808d055e) (w 0x87c23984750e1a 0x1c1c07d80f106ce 0x12cc38281930dc6 0xc38080030d4a))) (q (q (w 0x1dda130c4610e7a 0x8b412b826788c2 0xc0f682610356 0x87c23a80628357) (w 0x5f40c984b306ce 0x1f820bec0f10c5a 0xb740be81ed81fa 0x18ac07e89d882fb)) (q (w 0x984001846102fa 0x18140cb864482fb 0x9840be862900c2 0x3ae3b780ea82fb) (w 0xb740f684e90c61 0x87e0be82610006 0xc10f84e90e09 0x13a4380421f82fa)))))) (q (q (q (q (q (w 0x5f6001817d043e 0x18fc2b583df01d5 0x276429780a9055e 0x188c23084b30006) (w 0x1b8c274817d04c2 0x227a075c00302fa 0xd9c3d583e509d2 0x1a4c03086730ca6)) (q (w 0x186c34f86990efa 0x6ac07586a50d42 0x3ae132800304c2 0x1e6a0bec4610251) (w 0x6ae29585750516 0x157438e882d09f5 0x172402c80530ae6 0x1adc0d385fd11aa))) (q (q (w 0x1c1c36982dd0446 0x1d94001864d0d22 0x1eac4cd86b680a7 0x14c31880610b36) (w 0xb74001870106ce 0x15cc2d7896280a7 0x12341b385c90b8e 0x3ac41286210c52)) (q (w 0xf9c057421f88c2 0x1eac3d4816307d6 0x1f3c1b387e10352 0x166c35886b50c72) (w 0x2094000821f00c2 0x3ac3b2846100a6 0x9b40d5405385ba 0x2be103824f044a)))) (q (q (q (w 0x17440dc84070609 0x171c3c3853d0b12 0xb740d385fd0b92 0xc4c480ae8353) (w 0x6a60d486b6815f 0x1f3c2a882a31191 0x18c433980610cca 0xd9c0d48207015e)) (q (w 0xc16e80eb0e02 0x5a2029c05309d2 0x148416280af8ae2 0x40c46b83eb07ce) (w 0xd9c35980c50ffa 0x18ac0308461104a 0x3ac3b286210c8e 0x1c0c36480030e0a))) (q (q (w 0x1c1427480530df6 0xc3a029c00300a6 0xf4414885690a32 0xb8c29c83e513a2) (w 0x1aac0d380c50b36 0x18fc3118461104a 0x1b8c07587650c42 0x1b7435c86df0006)) (q (w 0x14c37184e900a6 0x13ac36380538006 0xf944c3405380a6 0x3ae27084e308fa) (w 0x173c0e083410905 0x11cc0f7854909b2 0x1254136827704e2 0xa0415682af092e))))) (q (q (q (q (w 0x1c1c2d985ad0ae6 0x122c41b86308353 0x9e437f86b703d6 0x15cc29e82ad055e) (w 0x213c3d787570bba 0xfac1f386650b1a 0x107c272845507ca 0x1c1c369843d0352)) (q (w 0x6ae00183670d22 0x19940af813f0c61 0x176c3d285af08aa 0x251c23984970baa) (w 0xd9c1ef871b050a 0x193209fc0030e02 0xc380813f0356 0x6a42728062827f))) (q (q (w 0xc38386d304ea 0x142c1cc41a986ce 0x8c41f287190b72 0x1404427854b0a9e) (w 0x9b43dc81cf0432 0x12cc0c9815f0ef2 0x11520d5c1fd07be 0x6ac33281eb8ebe)) (q (w 0x6ae00186910d6e 0x121c0d884a9053d 0x57c06f87790f72 0x19940b784548363) (w 0x19340d5822d0362 0x4fc02e86a50352 0x14c21e846306ce 0x1b8c34887070e02)))) (q (q (q (w 0x13cc215413f8006 0x147c0b7c2810b0e 0x6a603080c50206 0x133c20f85c301d5) (w 0x2742075c43106ce 0x268426f828b07ca 0xf2c1ee8593090a 0x188c2aa86ab04fa)) (q (w 0x4fc1c980eb0cee 0x9f2075c05300ba 0x1a0c31485550a06 0xe4c02e80eb0566) (w 0x162a029c053027e 0x4fc36183df033a 0xd9c4a7806281d7 0x6c2c9856704ea))) (q (q (w 0x64007801511b2 0xf7c1e583dd033a 0x3ec0788621077e 0x6e09f80eb0d86) (w 0x18e13a81cd055d 0x66a00dc01b00a5 0xe4425589470672 0x14e1ef82850ed6)) (q (w 0x6a075c5f90f29 0x1a9c00dc13f09d2 0x13ac363801a81e3 0xd5417e413f8036) (w 0x676073874a8337 0x6ae2f682810fbd 0xb431641b1897e 0x1a2c0ee885f01ce)))))))) (q (q (q (q (q (q (q (w 0x94448186fd040e 0x6415e41cd8dea 0x10141d3800f002a 0x6041bf838b00ea) (w 0x60605486eb103a 0xf3410fc09f11b9 0xe341c58075059e 0x2a4375864906fe)) (q (w 0x3b407a862d0ace 0xae4316422381ce 0x73435182230302 0x20d2111c6b50dea) (w 0x1a8a118c46708ca 0x1ad41118231039a 0x6c60d88706839b 0x1baa0e6c703039a))) (q (q (w 0x1425f422386fe 0xe8c16b846908ce 0x1d72002c22307fa 0x9240cf88591186) (w 0x1a8a111c467040e 0x88e232822309e2 0x1cd401c830110d5 0x16dc3c381031182)) (q (w 0x179c2f280a50a46 0x1a8c3b881250be2 0x88c05984af005a 0x119c18c80050dfa) (w 0x160e686f50d6a 0x1600281710e0d 0x8f42de81810925 0x64c25688a103f6)))) (q (q (q (w 0x94435184710966 0x12ea092c6eb06fe 0x49438381818356 0x73435a86f5087a) (w 0x1c1c257862d000a 0x73421e8005024a 0x1637a862d0d6a 0x602092c37f0745)) (q (w 0x93c38386a30962 0x6c20c0c6b504a6 0x16002818102e2 0x8da0c0c1a112ad) (w 0x2940558181012a 0x13ac47d41ab83fa 0x108c1e382888363 0x1c4418441cd878e))) (q (q (w 0x17bc29185890206 0x62425642238be2 0xfdc0e64189830e 0x8f600185948463) (w 0x12b4124c44908e1 0xfec47e42618746 0x3d407682ba84f3 0x40c00f80fe84fb)) (q (w 0x6b4171849e853f 0x225c14f84fc835b 0x15a42b685050a3a 0xaf61fe83f08567) (w 0x40c01b80390889 0x127425c40b18162 0x15a42b685050bd2 0xb8e1b28886858b))))) (q (q (q (q (w 0xa842c886030f4d 0x11e4320896b0386 0xb7421684ed0cf6 0x83610682b90c4a) (w 0x83434d84611049 0x83621e84ed05fe 0x2fc32e82a31081 0x13b415c8625041a)) (q (w 0xbf6108805c841b 0x113427043018572 0x20941288207048a 0x81c12887d309da) (w 0xae431283010d36 0x189410686e900c2 0x1a1402e420d8572 0x91637484e90572))) (q (q (w 0x18940f6c2dd03d9 0x91427486850d36 0x83615c820d0dce 0x2362122c0030dcd) (w 0x1a6a180c40b080a 0x6e2184c69d0006 0x63e2f8853d031e 0x6e60c4837f0cf5)) (q (w 0xc6648e88e10bf9 0x60c0c38255044d 0x156427987be8307 0x1a440c185e3123a) (w 0x4c0068017034e 0x61e27489008307 0x7240c182278516 0x60e30c8691087a)))) (q (q (q (w 0xce616e8367101d 0x1a440c182b90b49 0x186400b800d0026 0x3c639f80f08307) (w 0x19fc0c186870b2a 0x3400b86910372 0xdfc0c441838026 0x5c009823c8313)) (q (w 0x165219fc67f001a 0xff4394435b8312 0xcfe0dc833e878f 0xf46174840b0751) (w 0x60a0f2c3e103c9 0xd6c2d14183867e 0x21e21adc23d067f 0x30c00343f18902))) (q (q (w 0x4b407e8163012e 0xabc08281030f8a 0x5bc2b7851f0b5a 0x19c40dc867f00c2) (w 0x18411140fd8306 0x6260c485a28373 0x4c00b800d047a 0x4c00b800d0daa)) (q (w 0x15ec16442238cf6 0xfde45384be847b 0x10da203c73d0445 0x22ec29a80270b6e) (w 0x10b402a81951172 0x3f433b845d0b62 0x4c00680170446 0x15c443a4027880e)))))) (q (q (q (q (q (w 0x31414f852111de 0x6544c185a4832b 0x11cc0168211096a 0x3400b8223004e) (w 0x15445d40278026 0x9c2f180ab0332 0x9e009800d002e 0xab20cac9970a9d)) (q (w 0x89a215c2350ea6 0x22f40c444318392 0x1f5c00384e50232 0x10ac159889703fa) (w 0x3fc08180370b2a 0x141428e85af0472 0xab42b4856d0ae2 0x19c4009800d002e))) (q (q (w 0x117420341898d16 0xace11180fd0cee 0x13a420783d111f5 0x2f406286510b46) (w 0x19dc21881890166 0xacc013822301fa 0x3f6009800d002e 0x1a2c33880a11339)) (q (w 0x15b428e85690e32 0x196419f85710b5e 0x3400b81870546 0xacc11181c90026) (w 0xab407e85a5004e 0x89c009800d002e 0x60c11181c90566 0x2861ea8390804f)))) (q (q (q (w 0x19ec01386a70d05 0x9c1ad86d4804f 0x360098017001a 0xe8c18883e51301) (w 0xaec1c685948027 0x12b2013c00d057e 0x12400940fd840e 0x2cc29185af0206)) (q (w 0x4e1d385f10bde 0x125a0c3c07b0271 0x13ac0e641898652 0x7363f482ac8393) (w 0x36606c80e30b45 0x38e21687a10559 0x64111c00f004d 0x10a41fc83710b0a))) (q (q (w 0x5ee276842502f6 0x6fa041c0670105 0x69c3fd422789ee 0xaee01883908567) (w 0xce215fc1a7103d 0xd84407432987da 0xc41c6433987d6 0xd5c1d4403186fe)) (q (w 0xec081433f86aa 0x75c2fa403b80a2 0xd6e1c1838c80a3 0x5521b8c8930971) (w 0xf341c5415582be 0x7f40ca81c6879b 0x9042258854838f 0x13b41fe84e309be))))) (q (q (q (q (w 0xba400743d19206 0xccc46c42f185e2 0x1a6a199c3b5069e 0x36c2f1434f8d8e) (w 0x13b41a7440781ca 0x1e1c4a084de869f 0xab40e285690822 0x23644d0828b04c6)) (q (w 0x1b0c0cb83dd0796 0x5c4129879909d2 0x1cfc00d426381f6 0x1a6c1a782630d42) (w 0x5c411682570037 0x1c9428982a684c7 0xa9e27484c904a6 0x13a41a7c2570991))) (q (q (w 0x9241d342a7854e 0xa9c11d8241095a 0xdfc27484c9098a 0x101403a88d88493) (w 0xdfc12487a71342 0xb7c361424989d2 0x186a153c4e91342 0x109600d8539018a)) (q (w 0x194c215c3790d9d 0x1e6411d82a3095a 0x1a8423884250d26 0x92434e8357090a) (w 0xb7c1df8171054e 0x12b21abc3d30d3e 0x8ec02384710856 0x8ee349879904a6)))) (q (q (q (w 0x186a212c5b50e85 0x194c11d84250036 0xd5c42d83e50822 0xefc1e982df0d3e) (w 0xa9c14582490d3a 0x98c349401b82e2 0xa9c00d84d30536 0x92434e84e90cd2)) (q (w 0x5260a484268037 0x3da00dc01b0d35 0xdac3ee423b881a 0x80c0c042498fb6) (w 0x80e49984068303 0x1082131c3010749 0xefc1af81ff83fe 0xccc39442a78d3e))) (q (q (w 0x1a6a153c2a706a2 0x1a6a153c2a705be 0x6c35242df911e 0x137a153c2a70667) (w 0x90c1d5435186a2 0x103c16f42438956 0xd5e00d86a50612 0x6c35282df0611)) (q (w 0xab4149869285bf 0x17c4166857304fa 0xe8434f84bf0026 0x194c16f83fd0602) (w 0xbbc334861b06ae 0x4e00d86a50612 0x194c14982c50559 0xb1607380e10d26))))))) (q (q (q (q (q (q (w 0x6c35283090026 0xb1418440138166 0xb1600d86a50166 0xb3634d86cd0d3d) (w 0x24e42a383e90ac1 0x38c1fb80b104be 0x16dc3c382ad055e 0x179c2f285730a46)) (q (w 0xb1430d84b90be2 0x2cc00986a1085a 0x1a9425786a30d2a 0x3e413140138036) (w 0x6c352830906fe 0x6c61fe81b0858b 0x4e00982c50d35 0xe9a037c06f121d))) (q (q (w 0xac41742c585ee 0xc34169402b880e 0x219c1d3882f00ea 0xc0a015c02b06fe) (w 0x1b341c5869f077e 0x1112169c33306fe 0x1a8421681a704b2 0x12bc18882d705de)) (q (w 0x1a6410182cf054e 0x39c349833305a6 0x98a015c02b080e 0xae015837f00ea) (w 0x138c2e581f709bd 0x6e61b381b880eb 0x80e167827d0269 0xe8c42a838701ed)))) (q (q (q (w 0x843aa40f787fa 0x20a12cc8090156 0x2a4321408386e6 0x9f634e82638c4e) (w 0x13e2153c0230591 0x1af2169c295051e 0xbcc22b42df8006 0xc361ee84d88603)) (q (w 0xcce10381dd0da1 0xd5e22d84dd0499 0xe1e10084d10fad 0x83437283d10251) (w 0xc1616383048253 0x162a1d0c3d30a65 0x100c49343a787a6 0x36607380d887a3))) (q (q (w 0xd420e4c3f90391 0x102c26f43518816 0xb6616c8338880f 0xd32199c9750665) (w 0x58409e4339814a 0x5fe195817e827b 0x10ea195c3ed0849 0x1dbc209434d8966)) (q (w 0x51615b8144881b 0x20a14dc00d0535 0xc374408380fa 0x1ba43538704856f) (w 0x6c2207c6f3056e 0x108a209c40f063e 0x104c4b683fb06a2 0x13ac20783db0462))))) (q (q (q (q (w 0x10240af811e87f7 0x103e310801a823f 0x138a209c1a71289 0x22f408c44098812) (w 0x1c3eb84fd0847 0xfa405b83f6884b 0x15cc38e84fb084f 0x12fc2f885230402)) (q (w 0x10644c584948857 0x17b414085ef0b5e 0x186c015869a8833 0x12fc2f6816f00c2) (w 0x1a9418480130d32 0x1a9418482cd0036 0x48c15740138036 0xae06289d48037))) (q (q (w 0x141438c87ff0469 0xdd427684288247 0xbee26182fa859b 0x24d2184c37f066d) (w 0xd8420f437580e2 0x10c642e844086c3 0x2fc173829f0ed1 0xe72173c3ed0676)) (q (w 0xc8c47d433b817e 0x2de05b86f68647 0x60221bc2c5004d 0x35c0134181840a) (w 0x816202832281af 0x27221dc1fd08d9 0x3b4013409d880a 0x22dc00940ed81ea)))) (q (q (q (w 0xade15b86f281eb 0xa9a220c2450de1 0xa9e4528977065e 0x8c2222c2b90c49) (w 0x83436b423189de 0xe763e3839c841b 0xa6614c880d004d 0x11264998133004d)) (q (w 0x95c01686a70d61 0x112e07d873f027e 0x41c18982cf004d 0x4d4177812701ca) (w 0x1214203410788ba 0x20bc1e588dd026b 0x1cf42618761126e 0x187407886af020e))) (q (q (w 0xf6c26d40f18896 0x5c407886ac820f 0xc24134882e81e3 0x4a436b42698bbe) (w 0x4a635380f10c12 0x4fa184c2a10bd5 0x3b421b43138bbe 0x3c40738268880f)) (q (w 0x101c107844e84d3 0x129c18040ed81da 0x125c1368120841f 0x9f42b785dd055e) (w 0x18445d816f0096 0x1b640c986e506ce 0x944129801300ba 0x174313412181e2)))))) (q (q (q (q (q (w 0x94412981210603 0x83c1c5412181e2 0x9f437283df0892 0x94422e8253008e) (w 0x9441298046841f 0x13642398834808f 0x6d4179845908fa 0x190c37283df0892)) (q (w 0x11c39b826d04ea 0x3c41288013041e 0x94c180812108ba 0x6fa023c0f104a2) (w 0xabc15687bf098e 0x4860c9856b0a6a 0x83e161882f0889 0x9d430985130c49))) (q (q (w 0x10f4090820f0bf2 0x4c0238393000a 0x83e078825304a2 0x135c1e781350801) (w 0x3427489b1067a 0x23ba13ec04701e2 0xc0613682f388e6 0x486090873710d2)) (q (w 0x9f407a878f0c81 0x83c07882510026 0xd9c03087e481eb 0x20bc31f83bf0586) (w 0x1409080a90ec2 0x144c274894b0726 0x944009843d01ea 0x5c4107804701e2)))) (q (q (q (w 0x3d60168012808f 0x271a018c0310f69 0xfb4046403f807e 0x6d60da80268243) (w 0x1b9a107c5550025 0x3b213ec6f10626 0x1b9c1bf84cb0062 0x4fc378403184fa)) (q (w 0x4a437385df04d2 0x1e4432240ed808e 0x18a402e86f10a26 0xc400986e701da) (w 0xc6094804701e2 0x3ac161882f0dcd 0x144c37340ed8026 0x3b437842698c8a))) (q (q (w 0x9d413440ed80ba 0x4c02e86f101da 0x11c018825304a2 0x1b92018c0f10252) (w 0xf842004047841a 0x17436c40ed879e 0x3c60fe806280bb 0x9a074c3e701d1)) (q (w 0x1a9c31240e581ca 0x8e2106c6290253 0x8b400082350302 0x8d609f865c8303) (w 0xff4201865f0c12 0xa2c01882930f4e 0x1bc409f86e68473 0x9f644c894b04d3))))) (q (q (q (q (w 0xc414986610516 0x73a11cc4e90472 0x714317431384ea 0x135c19e847b079e) (w 0xc4c322846f04da 0xc40fe822d0282 0x121444841c589d2 0x19141e883cf10b6)) (q (w 0x73c1368275067a 0x198413e889d0b96 0x4c0fe84e9038a 0x60c018817104aa) (w 0x10a20e2c239041a 0x100213ec3d30d1a 0x19021e8c3d707a6 0xa244e086a70626))) (q (q (w 0x13bc20781fd07a2 0x7260e486a90062 0x722072c0e5085d 0x71610681c50472) (w 0x36e07280db085d 0xd72072c3810799 0xd9c0f541c985d6 0x101402282fa83d7)) (q (w 0x1c8c0184045870a 0x8e6274840e841b 0xc414980b3041a 0x1ca106c5690a0a) (w 0x5ac01484ab058a 0x263c086810f044a 0x20fa039c255050a 0x1ee4143827f0366)))) (q (q (q (w 0xb1400a84a7067a 0xe3a087c09d05ee 0x6419e81b384da 0x274205810f004e) (w 0x1dbc018818301b6 0x1dbc0d9410f8ad6 0x9fe14982ad0ad6 0x27419e8135001d)) (q (w 0x4c087827f09d2 0xa4c156820d00e6 0x1d204ec65d0062 0xbcc24b410f89d2) (w 0x24b429e826d0bba 0x7141b3803111fe 0x4c02486d7041b 0x3840af80730216))) (q (q (w 0x18c3204073813a 0x1cc018823903fa 0x24dc1e5821e80c7 0x18c1bf882f0ec2) (w 0xc4078823880c7 0x3b40a689a080e7 0x22743dc811d0272 0x182c393807909d2)) (q (w 0x834024805f0216 0xc40e281eb0306 0xa4393407982be 0x1e5c4c7810d0226) (w 0x19040af80790026 0x1b5c0f58073046a 0x18c3728031038a 0x1ce1ef86428053))))))))) (q (q (q (q (q (q (q (q (w 0xc420786c301e2 0x18c014813f09d2 0x23aa031c6250053 0x2400782610476) (w 0x24dc3b083370796 0x132412b86670442 0xdfc018822d098a 0x18c014813f0c4e)) (q (w 0x114296407989d2 0x1cf4274833d026a 0x4fc313807902e2 0xa639f802900c6) (w 0x11604282a502b1 0x114104827b030d 0x1ec10440638236 0x1fa03cc0450272))) (q (q (w 0x3c192407b818a 0xd5417d845280ff 0xdfc38b82f906a6 0x9c1c582bb094e) (w 0x7c40db40858266 0x3c24284e108b6 0x1c5c47482d10986 0xaec25383810722)) (q (w 0x214018822d0716 0xcda007c133004e 0x9a2007c00f0012 0xb2007c00f06fe) (w 0x1a9c014800f027e 0x202007c0130e7e 0x206049809103b6 0x1bc2042c0150445)))) (q (q (q (w 0xdfc04f4091805a 0xf2c1ee8091010a 0xa41e98667027e 0x3e009873f001e) (w 0xa41c9802d0dcd 0x1b5a016c013001e 0xb404886e70352 0x1cfc00980290062)) (q (w 0x8fc26b402d801e 0x6940d0826d0a1a 0x8b400088f3100a 0x602048c6eb018a) (w 0x3140a283e50dc2 0x254c45c80290062 0x16dc282871909e6 0x1eec28d85190a3e))) (q (q (w 0x18437584ef0122 0xb40188029001e 0x246007873f0dae 0x13b411883d100e9) (w 0x24e276813507fa 0xf6422183c90109 0x24e0068092813b 0x1b9200cc0190109)) (q (w 0xb400780910126 0xb605e8102801f 0x246a00ac01500fd 0x3fa03fc3e70782) (w 0x2162b485190556 0xcf426b83b50031 0xf8400c409189d2 0x8b41a74093879e))))) (q (q (q (q (w 0x84401480fb0062 0x62007c4e9001e 0x17da014c3cb07ba 0x215c04e40318312) (w 0xcfa04ec4ed02f6 0x6c41e383510292 0xf5409940bd87fa 0x42e00786e881db)) (q (w 0x24ca08dc2cf03bd 0xfe4191413387be 0x1c3c2104135801e 0x51611280128273) (w 0x3da0a4c41102b5 0xd8207bc17303ea 0xc375415987d6 0x5ce12a801282b7))) (q (q (w 0x4a0bdc2510025 0x93c00941818452 0x61e10380128307 0x4a0c4c21104b9) (w 0xa0c00941a9850a 0x71639d8012836f 0x4a0edc27b0025 0x122c00941df9042)) (q (w 0x7760ee801283e3 0x4a0fac7af0025 0x217c009420790ca 0x5760ae80128413) (w 0x4a0e5c2110395 0x25bc009420d8ee6 0x82e1058012843f 0x4a110c6850025)))) (q (q (q (w 0x3f4009405380a6 0x88e199801281fb 0x4a02ec21100b9 0x1e4009406380c6) (w 0x4e18d801280f3 0x1972085c10b0ddd 0x4a431842118006 0x11cc49f840c8253)) (q (w 0x1a3c48c81bb065e 0x15ac2b685b70a6e 0x12cc276810b055a 0x6c48c42258326) (w 0xfec39884730037 0x6413681cb07ae 0x138c48089a10122 0x12cc0c982250516))) (q (q (w 0x13b409a800f0442 0x198c048413585fe 0x1bcc29c892107fe 0x42a0e5c293001e) (w 0x197403d829311da 0x238c44542218d4e 0x6040fd810b034e 0xa2c477847d03c2)) (q (w 0x210443681f510b6 0x26c110846b0806 0x1a9c48184ed001a 0xd541ed80f683c3) (w 0x1d418f836d04f2 0xff40d880bd078e 0x4d435681e1057a 0x3400784ed0d4e)))))) (q (q (q (q (q (w 0x1b1c37740bd8252 0x2f605e80f789d6 0x11603c804503b5 0xd402c82911385) (w 0x14ec18c881f038e 0x197201ac1fd034e 0x16614582930aca 0x1e635483a10ea1)) (q (w 0x3360d280cd046d 0x1cda039c27500e5 0x4a603983df04c6 0x9b413a81070c85) (w 0x8ac0ca8473071e 0x4d613a8642820f 0x13bc08386810d5d 0x4c37c800f0de6))) (q (q (w 0xa4c32f41078df2 0x1abc14986ba832b 0x3c379840f135e 0x1aba0d8c6f909d2) (w 0x1be4129817301e2 0x6c432f815f0c86 0x1be20d8c6f902e2 0x104c37941db8572)) (q (w 0x1be40ed86af001e 0x138414586ba83c3 0x3c37981e108fa 0x1be427481db0d5e) (w 0x1e2c47886ae83b7 0x43440b80b301b2 0x6c400786f30db2 0x43637c81db02e6)))) (q (q (q (w 0x76c0d8c17304cd 0x1be4007810d05fe 0x76e1e08342821b 0x1aba0f0c7e70ee1) (w 0x5203dc15100f6 0x109200ac3830702 0xe1c21141518146 0x139410080b90c2e)) (q (w 0x7ec0a880fe83f7 0x54610084d109ca 0xe5a0fdc2d505cd 0xb8438c87871072) (w 0x462110c3eb08fe 0x12c411742258a92 0x8be23084c48453 0x1be40bec00f02f9))) (q (q (w 0x16fc0854231827e 0xbfc11886250dca 0x10f401a81b08463 0x4fc375810b0dde) (w 0x8b40008231020e 0x9b403c403585fe 0x17c402c85730552 0x17f415b84af097a)) (q (w 0x12bc25e85e50f0e 0xab202cc6e5006a 0x9f203cc167032a 0x17c42b9807909d6) (w 0xd402c80030eba 0x82c215864280b3 0x441b88ff034a 0x14f403086f5045a))))) (q (q (q (q (w 0x189c3ae86e50be2 0xd425a805904b6 0x1844544079845a 0x1e409f8625018a) (w 0xbfc01a84af00b2 0xbfc09f86ee806b 0x11d427e823c80b3 0x8e21c84350046)) (q (w 0x16607080590df1 0x16437782970dc5 0xc31240598d22 0x7f4054822880f3) (w 0x43409486c2820f 0x5ec37284e9096a 0x1ec0e5412982e2 0x19fc08784030cbe))) (q (q (w 0x1abc25a810d0c4e 0xf4c372407b8252 0x1e743df407b80f6 0x43431380f507c6) (w 0x1bcc0d384e9096a 0x1bc409486af001e 0x1044467407b80f6 0x1972087c7cb09ce)) (q (w 0x163a094c6e707da 0x60c1044117822e 0x764178413f81ce 0xdc20b3c37f01f2) (w 0x14c40c987bf035e 0x13520cac4b10a86 0xa2c0db82ad139a 0x13ac15e829b08fa)))) (q (q (q (w 0xe4c07a41af878e 0x6bc07a86608363 0x83c33241af8726 0x19440d7865f0422) (w 0x4be09786b8835f 0x72e35780030d59 0x766202840b0031 0x1aa104c2b70215)) (q (w 0x5ac084406b82d6 0x20e0b080828213 0xc1a06dc00d01b5 0x58414c421188ce) (w 0x5e00b80628453 0x632005c00b005d 0xdac3a4402f859a 0x1160b0804480c7))) (q (q (w 0x5e20c6c4b50179 0x11d401841798322 0x2c621680b08063 0x5160c381830289) (w 0x2ac08080210439 0x1c1c00787028203 0x87618587008323 0x151a004c0090235)) (q (w 0x82208dc08f07e6 0x8c61c982fd0006 0x178211ac0030dad 0x204a11bc8cb06b6) (w 0xb3c10185e108e2 0x80e1bf88d10d06 0xea206bc0dd01ad 0xbbc25584a706ae))))))) (q (q (q (q (q (q (w 0x8ba06ec0e7033a 0x13a40cb419d801e 0x8be0078460832f 0xe2a0bcc28d02f1) (w 0x8e61bf809f074e 0x20b42e6817911e9 0x153c28284f30466 0x5e60d381fd0a96)) (q (w 0x79c05988f10d61 0x1bec1d3840b11d6 0x1c943b086610472 0x12843d1423386fe) (w 0x1e1c223856308fa 0x8da11cc1a70a0a 0x31c4db42038406 0xdfc4688202818f))) (q (q (w 0x13a40bc83e28407 0x94c0b986b102f3 0x3c37d86fd02e2 0xe6c1a38398846f) (w 0x8dc12287008477 0x15740d38762846f 0x8f62f287870be2 0x1252122c2370de1)) (q (w 0xf9414584e708fa 0x2de49180b6849f 0xfba128c3a100e9 0x3cc0fc425386c6) (w 0x182c23e87d884ab 0x19744728161100e 0x258405887d684af 0x17943c385f10a46)))) (q (q (q (w 0x52400c40b18972 0x89208fc165023e 0x1bac32e8129051e 0x18a2112c6e70d7a) (w 0x1aa4128425d848a 0x107a128c3fd09d6 0x13940b4836307d6 0x254187407780ee)) (q (w 0x7cc09542618a86 0x90a095c1c30542 0x92c12384e70336 0xf940fc412b8256) (w 0xea416b82388337 0x55a0e1c2b30166 0x4720abc4e708fa 0x1214049411d8126))) (q (q (w 0xa8c0abc4e702ae 0x6520f9c63f0cb6 0x6120cac26f04e6 0x11f427a824387ca) (w 0x7cc355424b90f2 0x17140e884d883e7 0x7240b080930032 0x12ac33a87450c0e)) (q (w 0x1ee40f982ef0756 0xa042f785af077a 0x74642784bf0bda 0x68439180c71099) (w 0x1574066881b0526 0x258409840c783fa 0x1542b987d71246 0x22c42f880b50176))))) (q (q (q (q (w 0x124205ac4bf07ee 0x91a05dc2a90cf2 0x61c0c180e70ece 0x91e40c8018819b) (w 0x182c1b383750dad 0xad2134c90d092e 0x6140f08345075e 0x12fc2f6828106ce)) (q (w 0x64c15381be83c3 0x17c429e82d30aee 0x12c425f85e70b6e 0x9e613a81e104e6) (w 0x1974472825703f1 0x1bac145826904f2 0x12fc2f682810d7a 0x1ba413a864101ce))) (q (q (w 0x1ac0da42698262 0x1b5c305812701ba 0x55c1f281850faa 0x17bc2d786e70516) (w 0x9b425f85ed0502 0x9a409880e708a2 0x1b9c22882750c82 0x2d405280b081bb)) (q (w 0xab4291877f0962 0x9cc25f85f10ae6 0x95c12a40b188a2 0x1ba4058865d11ca) (w 0x17b414086bd0dd6 0x17c42b982ad0516 0x114413a8641097e 0x12c02787d6824f)))) (q (q (q (w 0xab405a8961014a 0x17c4291877f0ae6 0x13e2288273097e 0x239412580f303a1) (w 0x1904093804f0cba 0x18940c4845104ea 0x1bac33d84b501ba 0x15cc37386ad0d7a)) (q (w 0x12fc2f682810be2 0x33407a862481bb 0x12fc2f8857301ba 0x33637386ad0726) (w 0x17c42b987670579 0x1b5a066c0cd097e 0x1d5c0fc836711ce 0x1144156826d0516))) (q (q (w 0x182c0b280e111ca 0xa042f785af0cea 0x15cc0a3865d0bda 0x1b9c06684bf0be2) (w 0x3d40d583f681bb 0x12440eb8543012a 0x9ac273805508fa 0x2394145828d0522)) (q (w 0x15741408147055a 0x12fc2f885ed0ae6 0x1bac06e862508a2 0x1b9c06683930d7a) (w 0x2554063865c812b 0x1ba406d8011003a 0x1af437584b50386 0x179404a83fd045a)))))) (q (q (q (q (q (w 0x12c425c85f10aba 0x8fc05d401d819a 0xaf4083847d0516 0x15cc04a84eb078e) (w 0x17b414085f10aa6 0x189406684b10972 0x126426a401d803a 0x8f40fa81a70972)) (q (w 0x11f414581f70dd2 0x13ac1e382bd04a2 0x7404a80cd0cf6 0x13ec0438490803b) (w 0x33c1cb80c904f2 0xdec0748547032a 0xf14139826f052a 0xd9422887810c3e))) (q (q (w 0x1bac1db845506c6 0x17c429e84b10d7a 0x17b414085e50e32 0x1dc42f785af07da) (w 0x21e373801d0dca 0x21e423e8243100d 0x17b414086e70dae 0x7bc08d40958ee2)) (q (w 0x107c028833104de 0x1f6415782ad096e 0x15cc258836b121a 0xa042f785af0be2) (w 0x472028c7710bda 0x47c03e8373108e 0x2ee0b2814900e2 0x182c05d861f0c81)))) (q (q (q (w 0x1bac33d809500a2 0x7437386e50d7a 0x21c32e80df0546 0x38c11840518d5a) (w 0x13c139826f011e 0x1af437582ad08a2 0x17943c385f10ae6 0x1b9402886250ee2)) (q (w 0x78424b4051803a 0x1af437586d706ce 0x1dc42f682810dce 0x182c0388112810f) (w 0x19040af80870cea 0x51c03b80110cba 0x1b9c35e86eb096a 0x17bc2d785f10ae6))) (q (q (w 0x1b943b885ed0502 0x21e028822d003a 0x21c31284cd0461 0x14600e86e500a2) (w 0x190413b82950449 0x83422882ad0cba 0x17c42b986e503e2 0x14425f85ef0b5e)) (q (w 0xcbc45e4087803a 0xd9c24d892b092e 0x20b401085a10fae 0x69c38488f5124a) (w 0x1c642f8853d0aba 0x17bc2c485e50f0e 0x25625f85ed0502 0x114013814d00d5))))) (q (q (q (q (w 0x24c20c8411002e 0xd9c032813d077e 0x180432e860b0cf6 0x1dc32081a9028e) (w 0x21c35685f10ae6 0x16bc2f682810cea 0x1b9c02884bf0bde 0x1bac35e801d0dca)) (q (w 0x7240498246802f 0x25437480170dae 0x180432081a903ca 0x1ab40a380770cba) (w 0x1bac33a860b010e 0x3ec37386e50d7a 0x17bc2d785f10ae6 0x14425f85ed0502))) (q (q (w 0x38c2b04017803a 0x754452404584be 0x17943c3804503ae 0x1af40a88573055a) (w 0x17c429186e50dd6 0x17bc2d7805108a2 0x5c312801d097e 0xb5443840458dce)) (q (w 0x4f2032c99d076e 0x19744d981c90126 0x11437488b900ca 0xd9c1b183650dae) (w 0x9b430586410eae 0x114433a815109a2 0x1b9c37286bd0dd6 0x1c642f8853d0a46)))) (q (q (q (w 0xa042f785af0bca 0x5c31284bf0bda 0x2412032c051003a 0x1ce4022836306ca) (w 0xa7c13680070eae 0x1dc07f87ef0182 0x15cc35e86eb08a2 0x17bc2d785f10a46)) (q (w 0x3a402885ed0502 0x1c6403286ad018a 0x5c31284bf0bca 0x5e00e86e50dce) (w 0xa2c3a889a10741 0x15cc15782ad04da 0x5c27584bf0be2 0x7640b38124802f))) (q (q (w 0x13d200ec00d01f2 0x15cc198848f08fa 0x1dc42f682810be2 0xf1421682da808b) (w 0x242c1f283af008a 0x1aac1b383030c3e 0xe4c35880050d66 0x17943c384b10002)) (q (w 0x2dc07f40458ee2 0xab2028c1fd0b9a 0x17c42b98185049e 0xd9c25f85ed0502) (w 0x1a4137805080cb 0x34095405184b2 0x27c014838a80d3 0x109c02b406b86fe)))))))) (q (q (q (q (q (q (w 0xacc388823880af 0x1dc43c86dc80ef 0xdfc02284e708fa 0x17c42ae85e5002e) (w 0x12c425c85ed0502 0x12e42f885730ece 0x1dc37d40458962 0x5c1bf80450d62)) (q (w 0x12e42f8855d0bca 0x11600b801d0962 0x116022806b002d 0x11f4273828b0261) (w 0xa043118367092a 0x5c0f384bf0bda 0xa2c079806880ef 0x1b7405882ad0cb6))) (q (q (w 0x12d40c480770372 0xe4c116800506fe 0x12fc2f88573025e 0x1a600b804503ce) (w 0x13c136827503e5 0xdfc03b81b908a2 0x4bc1c9822d000a 0x5c25f85ed0502)) (q (w 0x5a002c04500d2 0x12c4ef4069803a 0x1de25f85f100c2 0x1a400286db0c52) (w 0x1600b804503ce 0x1b74022c0b311d9 0x1c940358873074a 0x188a034c6ab06fe)))) (q (q (q (w 0xe4c032806901ea 0x188a034c005002e 0x1a40f380650362 0xe8a032c005002e) (w 0x5c1bf806502ce 0x15c38e4065801a 0x20dc10581a50c8a 0x1b1437e84b504b6)) (q (w 0x17c429e85230ae6 0x8cc31486b1097e 0x1400b801d0db6 0x271c06a400580ca) (w 0x97c0ea87ad0076 0x24f41568025012e 0x277c1578103106e 0x15cc11686c50dfa))) (q (q (w 0x12fc2f8853d0a46 0x5c0f3862900c2 0x960328393000a 0x1401282030db5) (w 0x5c366801700ca 0x101449b8018800b 0x1600280170816 0x9615689930fb1)) (q (w 0x139a01dc5731245 0x12c2d94057890a 0x16b4140821c8097 0x1054046841f04da) (w 0x174c486406586ce 0x17dc0b585b70c22 0x2572034c4730cfa 0x16f4139826f0a7a))))) (q (q (q (q (w 0x42a035c68f01d6 0x6a043c3bf0ec2 0x11cc13681930966 0x1d3c1df87311292) (w 0x1843e1401b810e 0x12c3e240878dc6 0x74371808700c2 0x1bbc00d86310e02)) (q (w 0x21e00687b88097 0x81a04ac00d03e9 0x344194097801a 0x2de00685fa8163) (w 0x25aa05dc00d0b21 0x3414b40c1801a 0x3260068720818f 0xa72066c00d041d))) (q (q (w 0x3403740cf801a 0x1d6006807480df 0x1bba006c00d027d 0x1ada025c04b0d9a) (w 0xf940f380d581e2 0x15c437785af083a 0x6c3718367055e 0x1c0432682750096)) (q (w 0xa4c0e7401b8582 0x440fe89550cca 0x6c13a804b0d6e 0x22437740db8c9a) (w 0x12c06d80e70036 0x6c28986ee8037 0x44408486d48037 0x25ec0d1882a8097)))) (q (q (q (w 0x15cc3b384e08113 0x108448985b308fa 0x376007814e81b7 0xae435640df8036) (w 0x39e00e862481c3 0xea204dc09b02e1 0xba420589a10482 0x14dc0dd86e881e3)) (q (w 0x15ac2b68193081a 0xc9c136800f055e 0x3c447d80190122 0x3c2748171040a) (w 0x39c04d801d05fe 0x1ba2073c01b01be 0x1402078c00f003a 0x3ce0d3822b0602))) (q (q (w 0x382078c0f103fa 0x37c07380f1003a 0xcb41c4401b8036 0x37e1e2817f0662) (w 0x1be2073c9b30451 0x1c12078c01b05fa 0x1adc06280f10876 0x3c600d86f90c62)) (q (w 0x6c37c82fd0e09 0x1be40f686e281f3 0x2a43f941078036 0x37e25980df04ea) (w 0xc842b880e30bb1 0x1464290876f0f0e 0x155a084c0ff0a36 0x9c2e382cf09fe)))))) (q (q (q (q (q (w 0x1da401983df0e6a 0x2a405283770c9a 0xc742c681090156 0x6c37c87070da6) (w 0xd9448882e28067 0x201c23e80df0066 0xf941f383ed0cca 0x205421687070da6)) (q (w 0x265421e810708e2 0x86a019c01b0df2 0x84c15740df84ea 0x15cc29184a501fe) (w 0xec4074859f0b32 0x10b425983c50766 0x40206fc0df132a 0x16cc3b485230aa6))) (q (q (w 0x106c251837b06fa 0x12cc06f839d0b2e 0x16cc21f81d281bf 0xd942dd85d7101e) (w 0x1b4c01980df08ea 0xce00d86f90e0e 0x17441a682e31321 0x17043c385230b6e)) (q (w 0x201c218847d0b92 0x30c21683e5072a 0x8a074c2a30172 0x6642a682170d96) (w 0xf1418e82750c2e 0x8e05c80c30966 0x3fe11083630eb1 0x8e1e280a90045)))) (q (q (q (w 0x1e1c071834d0a89 0x148c01d85b7094a 0x16cc2d485a70ae6 0x54a01dc42d0966) (w 0x1f4013813b00da 0x5240fc863d0106 0x1f541af861102c2 0xf04326803b083e)) (q (w 0x8c1d683b30762 0xbfc38386d3077e 0x2e406180b3085a 0x10f407f80bf0cca) (w 0x17e2011c01b0df2 0x13ec2bd89730592 0x1e1c071834d0c2e 0x169c2b985230b6e))) (q (q (w 0x8c20d85b30b52 0x10b417f87070da6 0x6c37c80b90186 0x26340a585d68047) (w 0x8c193847506ca 0x2fc33282a301d2 0x1c1c36988150066 0x41c238801b0df2)) (q (w 0x3c407c86ef087a 0x99438040238c62 0x141c15740238046 0x8e01186ee8067) (w 0xee15787f10fb5 0x15bc140814b10f1 0x1b8c13a80d5055e 0x1f41f2808c80fb))))) (q (q (w 0x199203ec2750dc6 0x1b8c13a807d0242 0xda203ec01b0df2 0x11cc04587eb065a) (w 0xabc156870d0522 0xf9c1b387070da6 0x1bbc1ef806507d6 0x1be4371807d0c9a)) (w 0x838036 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,14295179351),(2,1761401),(3,19949194611137382822494212),(4,70126184003809830262341765),(5,544759511011577729990475849861),(6,968374536742576180),(7,2040039),(8,136351858475061),(9,136904298405940),(10,117112150016204),(11,1736825),(12,14631420108),(13,14429388853),(14,14430150857),(17,136349643374645),(18,60479649595409),(19,9798992004),(20,14832804046),(21,1445703312832929799),(22,1261038134314082312),(23,616561545296094167939394289809),(24,202334030897205),(25,7248412732),(26,123709420019767),(29,32987026735121),(30,21475205149),(31,32040297675368920990933023),(33,1044949476249731207),(34,83020040618039),(35,1121513969188143287),(37,5030493191700665581533951849275512),(39,4464589483685653504025),(40,3568541233080838878362222924260591483111022612),(41,14295474228),(43,127008492871870),(44,9150301219222621184120),(46,8523359642335434047541),(49,53332622671889),(50,9150575918455167107145),(52,41210875345158900097964458759065993269),(53,32040334555347919399174148),(55,950370032562618505),(57,8154424768003639320629),(58,17181688028),(59,66525352861721),(60,83571004596248),(61,16711860310),(62,9150485846462619361309),(63,436899197472710678),(64,515044717463179285298995593348),(65,792356585922697597713381761041),(66,15200535985588822810646),(67,12685000861),(68,56630217924616),(70,53332622778428),(71,32038858770779428822024222),(72,136904164622524),(73,14832746653),(74,12685000756),(75,1153025420805201972),(76,3468235600881009205267),(77,136901412716597),(78,1121520015763570845),(79,127008023134415),(80,123709353918621),(83,17614157431096058850378158117688090630),(86,16020148803903340054364164),(87,1059708713483270558811305730077),(88,70125113953008977955586180),(90,36573917050352873504972820),(91,123709353959558),(93,140753461764268),(94,123708548251768),(96,15100919965),(99,959377232220102809),(100,8117526769664489939097),(102,16711606324),(103,12819202207),(107,87421443301508),(108,824242854582845526),(109,140743998668880),(110,2040008),(111,17614360272528092026229605916215549974),(112,136903425990710),(114,14698586269),(115,571994796486362386585175171217),(117,4563894325),(118,123709353599123),(119,15101239417),(121,1121452935755505714),(122,53332085735449),(123,16644841592),(126,124258908299316),(133,14228062310),(134,117658012811350),(135,8781614061568941875286),(138,66528238559263),(139,980480550526275350749570637851),(140,123323420585954960468361245),(145,15237402456538739040278),(148,1008922875367514199),(152,991294),(153,117111478526085),(154,963856087936114741),(155,15906414764),(156,3579082725447514112020),(162,103366375186484),(163,21475287071),(170,8191345248066774179987),(172,1585320400987480137),(173,8121049175),(174,828760198239928372),(177,53331213066245),(180,792313664997628419433094897693),(183,233652731060232),(184,2039992),(185,136901614051380),(188,9186955986898545729589),(189,136901614297140),(190,16711950536),(192,103366039732276),(193,101717107744820),(194,66526963810377),(195,12282388532),(198,136904298799256),(199,25300410406),(200,8053940326),(203,16711852189),(205,8486358045807195897951),(206,17181909192),(212,12684861492),(214,463918594066161671),(215,824245596717301785),(217,169337474703413),(219,12684992564),(224,1117014217918627960),(226,123709823492148),(227,56628875812917),(228,1040445326866243729),(229,117659958976566),(230,1819630178432114732),(237,2150175606465101724096830399414301),(238,101167016550452),(239,136904768167988),(241,7859249834636969386117),(244,1657445621768380463),(245,436896997510144031),(248,100615985504308),(253,6937277362911205783907758458003481),(255,66526963794000),(256,153933574250501),(260,126458200227942),(261,117110337675316),(264,4095636594410358423596),(267,1387141674136010772),(271,990879339733262388),(273,101167351906356),(275,19792887201800),(279,16712016072),(282,109959283662920),(283,123155570753623),(285,1540278906820091926),(290,123159664861280),(292,436900842579345425),(297,193520556695583),(302,123159664394264),(304,3568500365629460880526439213829927637583183876),(305,7895909108658213396501),(306,1843413),(307,136904634335416),(320,3481969),(324,17181671633),(335,153933305790469),(341,1441203012210237461),(344,1067416889938198564),(347,126458199482470),(348,16711606425),(351,3800421132487614677014),(364,436896997912944662),(367,8120885315),(370,12027664488512367419398),(374,981896882443313287),(378,17181581517),(382,127003794268213),(386,1477224663142154245),(388,1040432681274720431),(390,129756667945148),(398,15053020595190753755202),(404,3800466176181677580310),(405,29319845718411576177057817),(410,3468379729263627280404),(412,4280036467407671468051),(413,12617996332615759814681),(418,24696840271),(420,196819494232119),(421,15100993695),(451,119996218165282676349804562),(455,169328817659957),(475,1585320401323089951),(476,30830486416546749686530052),(477,15839535317),(500,14942159953224739758086),(504,60479649685566),(516,140752186753183),(518,15384926870631891771398),(519,140754199715892),(537,255045269985471699175778598934),(541,56628540252182),(544,123159664599136),(546,136903426236440),(552,991292),(568,1884387),(571,3813863041891659532259938387156788760100937750),(580,13892968607),(590,1396180210076278806),(616,153937466564615),(626,193520556679197),(637,1823994134176776196),(638,1842008532686258180),(642,3383607),(648,1860039978256883743),(654,3449113),(656,3514649),(657,3547417),(660,3383583),(667,3449129),(668,1121518359918600214),(670,3547433),(671,16710885439),(676,1842030525603495980),(681,3547445),(686,3547447),(697,3547457),(702,3252551),(703,3318087),(704,3318111),(711,14610298737421724516418),(717,463918595073040409),(718,2810167),(727,3514721),(730,15237433991081979469849),(731,3416421),(733,193520556818509),(735,463918595274367001),(742,1396172513025081391),(762,8121122876),(766,1612345297286537271),(783,8120606749),(805,196819494158391),(826,1657518185039798289),(836,66524144902164),(843,1396163716932059167),(851,16711950549),(863,17181671628),(865,17181671637),(870,15101255893),(871,3579082729299630088217),(902,9150648027178038960181),(906,3579060201952221798408),(908,3383639),(910,1819630178432114717),(911,180326417113093),(914,118211795476633),(920,16712040668),(923,4026966036),(924,1540278906014343187),(931,53332488618046),(939,1657518189536092240),(942,3080313),(944,14765711573),(949,14295908509),(950,53332622688273),(952,25233924149),(956,117110606135453),(962,1013396238090027144),(963,3383655),(964,15101239484),(968,3557007385),(969,905310946544763025),(971,1121512867863363608),(972,1121498015665127448),(975,2629929),(978,3449161),(982,262474420603587145679784525828),(991,19864657958),(994,193520556802121),(1000,3456759802610970293228846919682433648594984981),(1003,1787965337157812228),(1004,202317522280465),(1007,3014763),(1012,1819512527802261548),(1013,59380138213456),(1015,153935319080967),(1017,32987026735124),(1018,34086538362900),(1024,3375164),(1034,124259109626003),(1041,34088551759894),(1046,1396163716931960851),(1058,28522168428),(1063,127008492609695),(1069,16712057054),(1079,1396163716931960863),(1082,2621629),(1088,15906152580),(1090,990895282853224593),(1098,1396163717401862163),(1111,12101501009351378804804),(1112,66522131365896),(1117,19792887185416),(1126,1603345245595533317),(1129,235851754471504),(1141,118211594543254),(1142,56629010030614),(1143,16712040636),(1145,20892398829576),(1146,162734633574436),(1148,9186974001297793409062),(1153,16711950520),(1154,262474119257666047147497807878),(1158,202317388062737),(1167,1261055728110739476),(1170,162734633574408),(1175,15237433991081509568537),(1187,129756667805853),(1188,16711909564),(1192,4021795574920528740398),(1193,19864592392),(1197,162730137034769),(1204,98530332314965985953374214),(1212,8486502173639722655897),(1214,66528238559279),(1221,12751593567),(1225,3023169),(1232,17181565118),(1243,262463237855265752722788368388),(1254,21543886958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x17c041816f0add 0x164025405f8dc6 0xf940aa805f0c22 0x193437783df00ca) (w 0x1994008802300fa 0x1be437186b703d6 0x21c3bc40118036 0x19940af8979109e)) (q (w 0x4403283e507da 0x1b8c01186ef07be 0x1f4326801b0df2 0x6fc01b840c8023) (w 0x14dc14080310f7e 0x15ac2b6856f0b6e 0xc60c98275055e 0x3ac13680690e19))) (q (q (w 0x19341ef83910586 0x4417f80230062 0x3dc38040118dde 0x8e06e80118022) (w 0x8e01182ff0061 0xac2018c0fb0135 0x9bc02a88ef0f5a 0x1cdc45d826d04e6)) (q (w 0x12e0c9842d0966 0xa8c1bc86cf0c65 0xa416189a1071a 0x2ac361806b077e) (w 0x12cc0c983390096 0x192431d864109d2 0xc6018800f0c8e 0x4400780f30c8d)))) (q (q (q (w 0xae431c404b83fa 0x4401886130096 0x8e011801b0c86 0x191400d879104b9) (w 0x43431340238046 0x1ab40e382088063 0x8c007801b0d4e 0x42025c2750022)) (q (w 0x1112011c0230d4e 0x4402580230f22 0x12c01186408097 0x12e1b780188047) (w 0x16600881970045 0x44007843b0411 0x11f4422405f8036 0x11cc15780bb0ade))) (q (q (w 0x2524398826d050e 0x4a406f406589d2 0x36c4d083650546 0x1ab403283bf0126) (w 0x1bac01184e900be 0x3c10486e70d7a 0x6c008807b00b2 0x13a44d0809280d3)) (q (w 0x1ab432e80650546 0x8c03480c5017e 0x6c008807b00b2 0x18940bc80e080d3) (w 0x16410486eb00d2 0x6c008807b001e 0x17e062805e80d3 0x16402f80650d59))))) (q (q (q (q (w 0x8c1ed801b00f6 0x67200dc0690022 0x1a9c312816d013a 0x4403484ef0036) (w 0x38431240118046 0x8e00186428037 0x4202cc0770021 0x14313405f8c3e)) (q (w 0x1e402c801100cb 0x1aba02cc0590022 0x143794069800a 0x1de002865e80d7) (w 0x1f4203dc0050de1 0x1437a407d83fa 0x21e00286c08107 0x12a045c0050021))) (q (q (w 0x1a24008404b86e6 0x25f44db84508127 0x2ac05285230fde 0x12c43b880930be2) (w 0x4417e86f50d82 0x190c073860c8127 0x9d4039807700b6 0x114405a88b104da)) (q (w 0x4400b86f50d82 0x39c4ad860c8137 0x1cc10a826300ee 0x114404d804f04da) (w 0x14f400b86f50d82 0x1abc00884bf0be2 0xadc02e82fd0126 0x16602c80110116)))) (q (q (q (w 0x4139826f00f9 0x17d40fe85cd045a 0x148c2b984b100a2 0x157411680010aa6) (w 0x14600887710be2 0x23a02ec15b0de9 0x9b4139826f03d2 0xf7c228804f0262)) (q (w 0x5c028805f0046 0x17b4140808b00ba 0x21a027c0110ee2 0x164008804f05be) (w 0x14611a86d8809f 0x19202cc0050db1 0x1e202fc011009e 0x13e008805f009e))) (q (q (w 0x197a02fc0350de1 0x1ce04580110006 0x1f600884b10229 0x22c0638135071d) (w 0x154c0088003009e 0x6cc26c40878be2 0xf7c1b3849708e6 0x154c30f802300a2)) (q (w 0x21c2f682810be2 0x12e40e5807d00e6 0x24e00884b10116 0x24c001805f00a1) (w 0x12e403e8073010e 0x4404581cb0962 0x2b202fc011002e 0x86410b801f006e)))))) (q (q (q (q (q (w 0x64c3df826d037e 0x19d4306816b110a 0x14f42a985af0502 0x12fc2f885ef0bda) (w 0x3ec258802307be 0x22c372804f048a 0x7e008861f0022 0x10412682a10181)) (q (w 0x12ac06c80270f0a 0x3b43b580e50016 0x13c02f816d0142 0x7c04586e507a6) (w 0x2c30f86428017 0x44001808b0022 0x251a005c011002e 0xfd2008c00b0352))) (q (q (w 0x7fc2c083af068a 0x44321871d030a 0xa040a3849708e6 0x12fc2f885ed0ae6) (w 0x7e001805106ce 0x1fac13b827103b5 0x12ac0c040238066 0xce00581a90ed6)) (q (w 0x9dc148820104c1 0x1fbc156864304be 0x12d412d820b08a2 0x17c429185730d82) (w 0x8b40018627097e 0xf0c05740418016 0x31448f81390a42 0x1ce411d8968809f)))) (q (q (q (w 0x15f43eb837d105a 0x17e062822d0002 0xafc25084a30865 0x62039c2dd034e) (w 0x6627484091342 0x19e033806d004d 0x61a036c00b0301 0x2c0db407d8016)) (q (w 0x22e00581c4810f 0x1e62049c00b0f2d 0x2c0ef409b8016 0x28600581f0813b) (w 0x252052c00b03b9 0x2c04b40958016 0x1e0058006812f 0x572054c00b01e9))) (q (q (w 0x2c10f40ab8016 0x2be00580cc815b 0x3f2029c00b00a5 0x2c11140b58016) (w 0x30e005820a8183 0x60a066c00b081d 0x2c0bd40d58016 0x4e005801281b3)) (q (w 0x6ba06fc00b02e5 0x2c00640e18016 0x2e0058144801b 0x1c02071c0170ddd) (w 0x18a411b80e580f6 0x1e603c863081cf 0xf2074c1cb0d6d 0x1b6201ec9530f3e))))) (q (q (q (q (w 0x241409140eb806a 0xe44165801481db 0x3c60e080158716 0x144419a85690555) (w 0x3ce14983ed0656 0x146404c829f000d 0xfb40798511066a 0xd940274099818a)) (q (w 0x3ce38e816907d2 0x22ba07ac59d10dd 0x56416385ab0f4a 0x34c38e816909f6) (w 0x3de1e083c30196 0xc741ca830509f9 0x1e942d78159083e 0xf0407b856d0ae2))) (q (q (w 0x32c06983670786 0xdc07a833a81ef 0x144428c802d0072 0x212016c3ed0132) (w 0x11da01bc0c50b6a 0x15cc2ae85230e32 0x21606285b30b4e 0x1fcc04cc02b014d)) (q (w 0xd8c2a4816904ee 0xa34042841f0232 0x31403f80370522 0x26402740378786) (w 0xdc20b83eb02d2 0xde062807f0786 0x169c04282910b69 0xac076404f8836)))) (q (q (q (w 0x1d1c1b281690ad2 0x13c1f580c500fe 0x13602684fa8057 0x26614980d111d9) (w 0x1892053c5bf0151 0x732009c0e30026 0xd2401c82e50afe 0x69c0c789250c96)) (q (w 0x17c429e85730106 0xe63ae85e50f0e 0x11cc23e830d021d 0x322041c90d0fb2) (w 0x18340e481650052 0xab4136828b0106 0x12bc00286270bea 0x51c03b803900d6))) (q (q (w 0x17c42f685730502 0xe602c80690eba 0xe202cc00901ad 0xe625a80e70006) (w 0x1b8c06f822f0995 0x1de00e806b8c46 0x23d40de80210099 0x157429e871d105a)) (q (w 0x1e4a010c1a70ae6 0x252026c07100b2 0x16cc2ee87570912 0x134308836b0042) (w 0x26433280c70c9a 0x3c4383870508be 0xee416188cc8043 0x128c253839f071a))))))) (q (q (q (q (q (q (w 0x1a5c44a845b0942 0x16dc0cf81a5093a 0x15ac41185050e32 0xfb40a382930ad2) (w 0x1d5a026c43d01a2 0x15bc2b882810b5e 0x2541b5828b055a 0x1044244861109ce)) (q (w 0x121402686650392 0x3c41a0802105d6 0x332010c03104ba 0x242010c02109d2) (w 0x138420880cf010e 0x23e2026c4e910b6 0x10b430a804d08fa 0x3c31581a70132))) (q (q (w 0x8601880210c62 0x8435b809b02e1 0xe403580770002 0x3ec00280408043) (w 0x12fc2f682810fbe 0x5a2018c0050396 0x11f427284911326 0xa34273808512a2)) (q (w 0x1fc015828b0522 0x13c1f583e5018a 0x163a01cc0a90e0e 0x141438c84e500be) (w 0xa4402a8569010a 0x6b447688f301e6 0x13c1f58039034e 0x30c326803700fe)))) (q (q (q (w 0x3ec000870704b6 0x1b0a01cc0a9018a 0x13a44d080418052 0x2a406288ed0516) (w 0x13c29f802a80ab 0x6440298647006e 0x401c800f00aa 0xae01080310152)) (q (w 0x18fc1f28037009d 0x2a406280530a72 0xde00786dd0dbe 0x35405580090161) (w 0x2054032800980de 0x1f40018051016a 0x12d422f8471000a 0xc2404a4039887a))) (q (q (w 0x194027c0d50016 0x1403e82b70006 0x2201cc0210072 0x2d4318845f102a) (w 0x11c403e80af003a 0x3c02786308013 0x1f401c806b0012 0x24c0b840098042)) (q (w 0x10a004c00901c6 0x2dc0458289026e 0x8627583d30776 0x2400982650011) (w 0xc054807a8013 0x7437840138012 0x7ea00ec0a90db6 0x169c1b285230e32))))) (q (q (q (q (w 0xe61db80db0b66 0xefc35f802f00e9 0x5d412486070072 0x3ec0a083ed017e) (w 0x1acc27486b50726 0x2734477402f801e 0x12241458095055a 0x13423e84e91342)) (q (w 0xbc32a80410073 0xac07484e900a6 0xae004801d0726 0x12416582f50621) (w 0x23cc16b86610032 0x69c2cd80990516 0x13a406286fb11da 0xac38086b1001e))) (q (q (w 0x66004801d0026 0xb3c16582ed004d 0x19c0258315062e 0x117c05a88150702) (w 0x42013c0af08e2 0x4601981331102 0x50c12985bb022d 0x14a428e85af070e)) (q (w 0x15a42b685710146 0x2fc1f682ad0fea 0x5601480148057 0xf4479803f0e29) (w 0xd64040402f817e 0x12141b781e309ce 0x12400a831f05d6 0x5d4015828b005e)))) (q (q (q (w 0x9243088027087a 0x3ec0a083ed017e 0x193436987070e02 0x1db2015c0af0022) (w 0x66a012c0251316 0x97c01d80630166 0xf40448025011e 0x18440bb805b06d6)) (q (w 0x8b407d843d004e 0x4432687070e02 0x4605786650546 0x1c1400a841100ad) (w 0xac33282a30022 0x25440114011815e 0x15c443a806c802b 0x40c11385210316))) (q (q (w 0x4c00880188047 0x1aaa008c009003a 0x1b6c3718037015e 0x4c00480110d72) (w 0x3ec07780bc8023 0x1b3400180ea8027 0x4c0be86ab0dc6 0x117c24380ba8027)) (q (w 0x13ac0108087012a 0x4400480130f12 0x7606c89028033 0x6437186cd00a1) (w 0x440048013003a 0x24bc13688008023 0x14e401c83e50122 0xb406281a70cba)))))) (q (q (q (q (q (w 0x42c07180af0d5a 0x1b9c05486bd002e 0x1b5c0c680090022 0x2407d801101c6) (w 0x1402e801e8013 0xa4c0228704800b 0xa4332809f11d6 0x1be41bf87610e4a)) (q (w 0x1ada002c0050c62 0x2b2002c00500d2 0x3dc469401187be 0xd9c2fe80730b8e) (w 0x1e9438f84fa8027 0x10843a385ab0fd2 0xd9c07b80cb01a6 0x208c0d082108033))) (q (q (w 0xa4400a401d87e2 0x6416c807f003a 0x4c1b3827104ee 0x16bc04a8756802b) (w 0x15bc2b8884f0502 0x5404682af07ca 0x1c1c1b380130e0a 0x4e32681eb0cca)) (q (w 0x3a40f586650022 0x141c9800300f2 0x400482ff01ce 0x1600482ff01ba) (w 0x1adc05480c30025 0x412d80310e02 0xbfc00280dd01f6 0x9b400540018012)))) (q (q (q (w 0x32002c06508a2 0x18c437c80d5014a 0x1c12002c07d000a 0x25405983090652) (w 0x28400580c10cca 0x14001807901aa 0x1f400480af01ce 0x2a407240038002)) (q (w 0x4b43698006800b 0x1f143ae80b902c6 0xabc2688103020a 0x15bc28f85ad0bda) (w 0x1e004806102de 0xe4c00384410e01 0x3641334005800a 0x40018005001e))) (q (q (w 0x1892000c00905fe 0x5c08580a7013a 0x38c00784610dce 0xe00482ff0002) (w 0x6c02383930151 0x38c37380030d5a 0x600482ff0002 0x24366803501d1)) (q (w 0x1be2001c0e30002 0x1e431340058d9a 0x1b343c4809701aa 0xc071800109d6) (w 0x40778004800f 0x2fc011400581c6 0x18403e834b01c2 0x240018007000a))))) (w 0xbfc0be40038002 0x180010012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h16 h20 h28 h32 h42 h44 h50 h52 h56 h59 h63 h64 h74 h96 h108 h114 h122 h123 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z1245 57),Z2417,Z3896⟩,⟨(R Z298 u69 69),Z1543,(R u56 Z2813 56),Z3999⟩,⟨(R (R Z589 u28 28) u44 44),Z1822,Z3331,Z4138⟩,⟨(R u21 (R u1 Z849 1) 21),(R u121 Z2096 121),Z3649,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u1 Z38 1),Z1315,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3927⟩,⟨(R Z455 u74 74),(R u127 Z1597 127),(R u57 Z2927 57),Z4043⟩,⟨(R Z666 u69 69),(R u101 Z1891 101),Z3437,(R Z666 u69 69)⟩,⟨(R u20 Z941 20),Z2209,Z3746,(R u20 Z941 20)⟩⟩,⟨⟨(R u65 Z117 65),Z1373,(R (R Z2615 u52 52) u59 59),(R Z3950 u42 42)⟩,⟨Z520,(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64),Z4083⟩,⟨Z724,Z1958,Z3519,Z724⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2333,Z3786,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u20 Z161 20),(R u21 Z1462 21),(R (R (R Z2696 u84 84) u114 114) u120 120),Z3972⟩,⟨Z545,Z1782,(R u127 (R (R Z3259 u123 123) u125 125) 127),Z4109⟩,⟨Z805,Z2016,Z3602,Z805⟩,⟨(R u85 Z1109 85),(R u126 Z2375 126),Z3835,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u121 Z1268 121),(R u127 Z2424 127),Z3904⟩,⟨Z344,(R Z1547 u96 96),(R u127 Z2852 127),Z4006⟩,⟨(R Z612 u74 74),(R (R Z1843 u44 44) u52 52),Z3341,Z4157⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2164 u108 108) u122 122),Z3658,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1339 u74 74) u122 122),(R Z2487 u108 108),Z3931⟩,⟨Z471,(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R u121 Z2943 121),Z4052⟩,⟨Z671,(R u37 Z1906 37),Z3460,Z671⟩,⟨(R u20 Z946 20),(R (R Z2221 u108 108) u123 123),Z3759,(R u20 Z946 20)⟩⟩,⟨⟨Z141,(R Z1391 u123 123),Z2623,Z3955⟩,⟨Z525,(R Z1734 u42 42),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4089⟩,⟨Z756,(R u37 Z1970 37),Z3525,Z756⟩,⟨(R u85 Z1065 85),Z2359,Z3792,(R u85 Z1065 85)⟩⟩,⟨⟨Z176,(R u85 Z1490 85),(R u37 (R u21 Z2719 21) 37),Z3984⟩,⟨Z550,Z1796,(R u127 (R u126 Z3291 126) 127),(R Z4117 u42 42)⟩,⟨Z812,(R u56 Z2030 56),Z3614,Z812⟩,⟨Z1128,Z2386,Z3860,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1288,(R u127 Z2428 127),Z3915⟩,⟨Z401,(R u32 Z1558 32),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z4012⟩,⟨(R Z616 u108 108),(R Z1866 u108 108),Z3412,(R Z616 u108 108)⟩,⟨(R u20 Z897 20),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3666,(R u20 Z897 20)⟩⟩,⟨⟨(R u65 Z71 65),Z1358,(R u50 Z2560 50),Z3937⟩,⟨(R Z484 u42 42),Z1659,(R u57 Z2950 57),Z4056⟩,⟨(R Z693 u16 16),(R u37 Z1913 37),Z3501,(R Z693 u16 16)⟩,⟨Z980,(R u37 Z2281 37),Z3763,Z980⟩⟩,⟨⟨Z150,Z1424,Z2632,Z3962⟩,⟨Z531,Z1756,(R u126 Z3200 126),Z4093⟩,⟨Z764,(R u101 Z1987 101),Z3569,Z764⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2366,Z3826,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z185,(R u32 Z1503 32),(R u101 (R u85 Z2745 85) 101),Z3991⟩,⟨Z556,Z1800,Z3317,Z4124⟩,⟨Z821,Z2048,Z3618,Z821⟩,⟨(R u85 Z1166 85),Z2395,Z3864,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1310 u28 28),(R (R Z2456 u44 44) u64 64),Z3921⟩,⟨(R u1 Z411 1),Z1591,(R u57 Z2916 57),Z4038⟩,⟨(R Z644 u5 5),(R u37 Z1876 37),Z3432,(R Z644 u5 5)⟩,⟨(R u50 Z903 50),(R (R Z2193 u44 44) u59 59),Z3718,(R u50 Z903 50)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1366 u28 28) u59 59),(R (R u50 Z2565 50) u52 52),Z3945⟩,⟨Z516,(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64),Z4079⟩,⟨(R Z718 u74 74),(R u101 Z1937 101),Z3512,(R Z718 u74 74)⟩,⟨(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52),(R u101 Z2317 101),Z3780,(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨(R u20 Z157 20),(R (R Z1442 u84 84) u96 96),(R Z2645 u123 123),Z3968⟩,⟨Z541,Z1770,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4104⟩,⟨Z774,(R u101 Z1999 101),Z3577,Z774⟩,⟨(R u85 Z1103 85),Z2370,Z3830,(R u85 Z1103 85)⟩⟩,⟨⟨Z284,(R Z1525 u62 62),(R u126 Z2799 126),(R Z3995 u42 42)⟩,⟨Z560,Z1813,Z3323,Z4130⟩,⟨Z830,Z2064,Z3635,Z830⟩,⟨(R u85 Z1171 85),(R u127 Z2411 127),Z3870,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1248 57),(R u127 Z2418 127),Z3897⟩,⟨Z331,(R u126 Z1544 126),(R Z2832 u63 63),Z4000⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1825,Z3335,Z4148⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2100 121),Z3651,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u1 Z39 1),(R Z1336 u122 122),(R Z2482 u108 108),Z3928⟩,⟨Z460,(R u127 Z1598 127),(R u57 Z2928 57),Z4044⟩,⟨(R Z668 u69 69),(R u101 Z1895 101),Z3439,(R Z668 u69 69)⟩,⟨(R u20 Z943 20),(R (R Z2217 u108 108) u123 123),Z3755,(R u20 Z943 20)⟩⟩,⟨⟨(R u65 Z118 65),Z1381,(R (R Z2616 u52 52) u59 59),Z3951⟩,⟨Z521,Z1712,Z3096,Z4084⟩,⟨(R Z747 u16 16),(R u37 Z1959 37),Z3521,(R Z747 u16 16)⟩,⟨(R u85 Z1060 85),Z2344,Z3787,(R u85 Z1060 85)⟩⟩,⟨⟨Z163,(R u85 Z1475 85),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3975⟩,⟨Z546,Z1785,(R u127 (R (R Z3260 u123 123) u125 125) 127),Z4111⟩,⟨Z807,(R u56 Z2019 56),Z3608,Z807⟩,⟨(R u85 Z1110 85),Z2377,Z3854,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1271 121),(R u127 Z2425 127),(R Z3907 u42 42)⟩,⟨(R Z349 u69 69),Z1553,(R Z2855 u120 120),Z4007⟩,⟨(R (R Z613 u74 74) u108 108),(R (R Z1844 u44 44) u52 52),Z3351,(R (R Z613 u74 74) u108 108)⟩,⟨Z883,(R (R (R Z2166 u74 74) u108 108) u122 122),Z3660,Z883⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1340 u74 74) u122 122),Z2488,Z3933⟩,⟨Z473,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u121 Z2944 121),Z4053⟩,⟨Z678,(R u37 Z1907 37),Z3465,Z678⟩,⟨Z954,(R Z2222 u123 123),Z3760,Z954⟩⟩,⟨⟨Z146,(R Z1392 u123 123),Z2626,Z3956⟩,⟨Z528,Z1749,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4090⟩,⟨Z757,(R u37 Z1972 37),Z3563,Z757⟩,⟨(R u85 Z1066 85),(R u126 Z2361 126),Z3823,(R u85 Z1066 85)⟩⟩,⟨⟨Z178,(R Z1496 u125 125),(R u37 (R u21 Z2720 21) 37),Z3985⟩,⟨Z551,Z1797,(R u127 (R u126 Z3293 126) 127),(R Z4118 u42 42)⟩,⟨Z814,(R u56 Z2031 56),Z3615,Z814⟩,⟨(R u21 Z1140 21),Z2387,Z3861,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1294,Z2430,Z3918⟩,⟨Z404,(R u32 Z1559 32),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z4034⟩,⟨(R (R Z617 u74 74) u108 108),(R Z1868 u108 108),Z3417,(R (R Z617 u74 74) u108 108)⟩,⟨(R u50 (R u20 Z898 20) 50),Z2170,Z3668,(R u50 (R u20 Z898 20) 50)⟩⟩,⟨⟨Z88,(R (R Z1363 u28 28) u59 59),(R (R u50 Z2562 50) u52 52),Z3940⟩,⟨Z512,(R u37 (R u1 Z1666 1) 37),(R u57 (R u50 Z2955 50) 57),Z4058⟩,⟨Z700,(R u101 Z1933 101),Z3508,Z700⟩,⟨Z981,(R u37 Z2284 37),Z3764,Z981⟩⟩,⟨⟨(R u20 Z151 20),Z1430,(R Z2641 u123 123),Z3964⟩,⟨Z532,(R Z1761 u114 114),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4097⟩,⟨Z765,(R u101 Z1995 101),Z3570,Z765⟩,⟨Z1076,(R u126 Z2367 126),Z3827,Z1076⟩⟩,⟨⟨(R Z190 u84 84),(R u32 Z1511 32),Z2753,Z3992⟩,⟨Z557,Z1801,Z3318,Z4126⟩,⟨(R Z824 u96 96),Z2050,Z3619,(R Z824 u96 96)⟩,⟨(R u85 Z1168 85),Z2400,Z3865,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1311 u28 28),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3923⟩,⟨(R u65 Z443 65),(R u127 Z1592 127),(R u57 Z2917 57),(R Z4039 u42 42)⟩,⟨Z645,(R u37 Z1882 37),Z3433,Z645⟩,⟨(R (R Z932 u84 84) u114 114),(R (R Z2194 u44 44) u59 59),Z3721,(R (R Z932 u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z102 1),Z1368,(R (R u50 Z2567 50) u52 52),Z3947⟩,⟨Z517,(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64),Z4080⟩,⟨(R Z719 u74 74),(R u101 Z1938 101),Z3514,(R Z719 u74 74)⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z2320 101),Z3782,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨(R u20 Z158 20),(R (R Z1445 u84 84) u96 96),(R Z2646 u123 123),Z3969⟩,⟨Z542,Z1771,(R u126 (R Z3210 u122 122) 126),Z4105⟩,⟨Z775,(R u101 Z2000 101),Z3578,Z775⟩,⟨(R u85 Z1105 85),(R u126 Z2371 126),Z3831,(R u85 Z1105 85)⟩⟩,⟨⟨Z287,Z1532,(R (R Z2802 u114 114) u120 120),(R Z3996 u42 42)⟩,⟨Z565,Z1814,Z3325,Z4134⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2076 57),Z3641,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1235,Z2413,Z3875,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z1251 57),(R u127 Z2420 127),Z3901⟩,⟨Z334,(R u126 Z1545 126),(R u127 Z2849 127),Z4003⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z1839 u44 44) u52 52),Z3337,Z4151⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2102 121),Z3654,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1337 u74 74) u122 122),(R Z2484 u108 108),(R Z3929 u42 42)⟩,⟨Z462,(R u127 Z1599 127),(R (R u57 Z2929 57) u59 59),Z4047⟩,⟨(R Z669 u69 69),(R u101 (R Z1904 u69 69) 101),Z3449,(R Z669 u69 69)⟩,⟨(R u20 Z944 20),(R (R Z2219 u108 108) u123 123),Z3756,(R u20 Z944 20)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1389 u123 123),(R (R Z2618 u52 52) u59 59),Z3952⟩,⟨Z522,(R u50 Z1724 50),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4085⟩,⟨Z753,(R u37 Z1960 37),Z3522,Z753⟩,⟨(R u85 Z1062 85),(R (R Z2354 u42 42) u62 62),Z3789,(R u85 Z1062 85)⟩⟩,⟨⟨Z172,(R u85 Z1481 85),(R u37 (R u21 Z2710 21) 37),Z3978⟩,⟨Z547,Z1787,(R u127 (R Z3262 u123 123) 127),(R Z4114 u42 42)⟩,⟨Z808,(R u56 Z2025 56),Z3610,Z808⟩,⟨(R u85 Z1111 85),Z2382,Z3858,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1274 121),Z2426,Z3908⟩,⟨Z381,(R u32 Z1554 32),(R u56 Z2862 56),Z4008⟩,⟨(R (R Z614 u74 74) u108 108),Z1848,Z3359,(R (R Z614 u74 74) u108 108)⟩,⟨(R u20 Z894 20),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3661,(R u20 Z894 20)⟩⟩,⟨⟨(R u65 Z67 65),Z1341,(R u57 (R u50 Z2490 50) 57),Z3934⟩,⟨(R Z481 u42 42),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4054 u42 42)⟩,⟨Z690,(R u37 Z1910 37),Z3467,Z690⟩,⟨Z956,Z2276,Z3761,Z956⟩⟩,⟨⟨(R u20 Z147 20),(R Z1393 u123 123),Z2627,Z3958⟩,⟨Z529,Z1751,(R (R Z3129 u62 62) u63 63),Z4091⟩,⟨Z762,(R u101 Z1985 101),Z3564,Z762⟩,⟨(R u85 Z1068 85),Z2362,Z3824,(R u85 Z1068 85)⟩⟩,⟨⟨Z180,Z1500,(R u101 (R u85 Z2736 85) 101),Z3986⟩,⟨Z554,Z1798,(R u127 Z3296 127),(R Z4119 u42 42)⟩,⟨Z816,Z2042,Z3616,Z816⟩,⟨(R u21 Z1142 21),Z2389,Z3862,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1305,Z2435,Z3919⟩,⟨Z405,(R u32 Z1561 32),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z4036⟩,⟨Z618,(R Z1869 u108 108),Z3420,Z618⟩,⟨(R u50 (R u20 Z899 20) 50),Z2188,Z3670,(R u50 (R u20 Z899 20) 50)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1364 u28 28) u59 59),(R (R u50 Z2563 50) u52 52),Z3942⟩,⟨Z513,(R u37 (R u1 Z1672 1) 37),Z3052,Z4059⟩,⟨Z701,(R u101 Z1934 101),Z3509,Z701⟩,⟨Z982,(R u101 Z2304 101),Z3775,Z982⟩⟩,⟨⟨(R u20 Z155 20),Z1436,(R Z2642 u123 123),Z3965⟩,⟨Z538,(R Z1763 u114 114),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4098⟩,⟨Z772,(R u101 Z1996 101),Z3572,Z772⟩,⟨(R u21 Z1081 21),Z2368,Z3828,(R u21 Z1081 21)⟩⟩,⟨⟨Z261,(R u32 Z1512 32),(R u56 (R u50 Z2765 50) 56),Z3993⟩,⟨Z558,Z1808,Z3321,Z4127⟩,⟨(R Z826 u96 96),Z2052,Z3620,(R Z826 u96 96)⟩,⟨(R u85 Z1169 85),(R Z2408 u63 63),Z3866,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨Z35,(R Z1312 u28 28),(R (R Z2459 u16 16) u64 64),Z3924⟩,⟨(R u65 Z449 65),(R u127 Z1595 127),(R u57 Z2918 57),Z4040⟩,⟨Z647,(R u37 (R Z1888 u5 5) 37),Z3434,Z647⟩,⟨(R (R Z933 u84 84) u114 114),(R (R Z2195 u44 44) u59 59),Z3722,(R (R Z933 u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z103 1),Z1370,Z2594,Z3948⟩,⟨Z518,(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u59 59),(R Z4081 u42 42)⟩,⟨(R Z720 u74 74),(R u101 Z1939 101),Z3515,(R Z720 u74 74)⟩,⟨(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52),(R Z2325 u125 125),Z3783,(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨Z159,(R (R Z1446 u84 84) u96 96),Z2681,(R Z3970 u42 42)⟩,⟨Z543,Z1773,(R u127 Z3257 127),Z4107⟩,⟨Z776,Z2009,Z3579,Z776⟩,⟨(R u85 Z1107 85),(R u126 Z2372 126),Z3832,(R u85 Z1107 85)⟩⟩,⟨⟨Z288,(R u126 Z1533 126),Z2806,Z3997⟩,⟨Z567,Z1817,Z3327,Z4135⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2080 57),Z3642,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u57 Z1239 57),(R u127 Z2414 127),Z3881,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1265 121),Z2421,Z3902⟩,⟨Z335,(R u126 Z1546 126),(R u127 Z2850 127),Z4004⟩,⟨Z599,(R (R Z1842 u44 44) u52 52),Z3339,Z4156⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z2106 121),Z3656,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1338 u74 74) u122 122),(R Z2486 u108 108),Z3930⟩,⟨Z470,(R Z1600 u96 96),(R u121 Z2942 121),Z4051⟩,⟨(R Z670 u69 69),Z1905,Z3458,(R Z670 u69 69)⟩,⟨(R u20 Z945 20),(R (R Z2220 u108 108) u123 123),Z3758,(R u20 Z945 20)⟩⟩,⟨⟨Z139,(R Z1390 u123 123),(R (R Z2619 u52 52) u59 59),Z3954⟩,⟨Z524,(R u50 Z1728 50),(R (R Z3100 u122 122) u123 123),Z4086⟩,⟨Z754,(R u37 Z1969 37),Z3524,Z754⟩,⟨(R u85 Z1064 85),(R u126 Z2358 126),Z3791,(R u85 Z1064 85)⟩⟩,⟨⟨Z174,(R u85 Z1487 85),(R u37 (R u21 Z2716 21) 37),Z3983⟩,⟨Z548,Z1788,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z4115 u42 42)⟩,⟨Z810,(R u56 Z2028 56),Z3613,Z810⟩,⟨(R u85 Z1112 85),Z2383,Z3859,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1277 121),(R u127 Z2427 127),Z3909⟩,⟨Z387,(R u32 Z1556 32),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4011⟩,⟨(R (R Z615 u74 74) u108 108),(R Z1865 u108 108),Z3380,(R (R Z615 u74 74) u108 108)⟩,⟨(R u50 (R u20 Z896 20) 50),(R (R Z2168 u74 74) u122 122),Z3665,(R u50 (R u20 Z896 20) 50)⟩⟩,⟨⟨(R u65 Z68 65),Z1353,(R Z2537 u114 114),Z3935⟩,⟨(R Z483 u42 42),(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),(R u57 (R u50 Z2948 50) 57),Z4055⟩,⟨(R Z692 u16 16),(R u37 Z1911 37),Z3500,(R Z692 u16 16)⟩,⟨Z962,(R u37 Z2278 37),Z3762,Z962⟩⟩,⟨⟨(R u20 Z149 20),Z1423,Z2630,Z3961⟩,⟨Z530,Z1753,(R u126 Z3198 126),Z4092⟩,⟨Z763,(R u101 Z1986 101),Z3568,Z763⟩,⟨(R u85 Z1073 85),(R u126 Z2365 126),Z3825,(R u85 Z1073 85)⟩⟩,⟨⟨Z182,(R u32 Z1501 32),(R u101 (R u85 Z2742 85) 101),Z3989⟩,⟨Z555,Z1799,(R u126 Z3302 126),(R Z4121 u42 42)⟩,⟨Z818,Z2044,Z3617,Z818⟩,⟨(R u21 Z1144 21),Z2391,Z3863,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1309 u28 28),Z2437,Z3920⟩,⟨(R u1 Z408 1),(R Z1579 u63 63),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z4037⟩,⟨Z622,(R Z1870 u108 108),Z3427,Z622⟩,⟨(R u50 Z901 50),(R (R Z2191 u44 44) u59 59),Z3716,(R u50 Z901 50)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1365 u28 28) u59 59),(R (R u50 Z2564 50) u52 52),Z3944⟩,⟨Z515,(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),Z4062⟩,⟨Z707,(R u101 Z1936 101),Z3510,Z707⟩,⟨(R Z983 u84 84),(R u101 Z2311 101),Z3776,(R Z983 u84 84)⟩⟩,⟨⟨Z156,(R (R Z1441 u84 84) u96 96),(R Z2644 u123 123),Z3967⟩,⟨Z539,Z1765,(R u126 (R (R Z3207 u122 122) u125 125) 126),(R Z4103 u42 42)⟩,⟨Z773,(R u101 Z1998 101),Z3574,Z773⟩,⟨(R u21 Z1085 21),(R u126 Z2369 126),Z3829,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u32 Z1514 32),(R u56 (R u50 Z2766 50) 56),Z3994⟩,⟨Z559,Z1811,Z3322,Z4128⟩,⟨(R Z829 u96 96),(R Z2060 u120 120),Z3632,(R Z829 u96 96)⟩,⟨(R u85 Z1170 85),Z2409,Z3868,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1314 u28 28),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3926⟩,⟨(R u65 Z450 65),Z1596,(R u57 Z2926 57),Z4041⟩,⟨Z648,(R u101 Z1889 101),Z3436,Z648⟩,⟨Z936,(R Z2196 u59 59),Z3724,Z936⟩⟩,⟨⟨(R u1 Z104 1),Z1372,Z2613,Z3949⟩,⟨Z519,(R u101 (R u65 Z1703 65) 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z4082 u42 42)⟩,⟨(R Z723 u74 74),(R u101 Z1941 101),Z3517,(R Z723 u74 74)⟩,⟨(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52),Z2329,Z3784,(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨(R u20 Z160 20),(R u21 Z1449 21),(R (R (R Z2695 u84 84) u114 114) u120 120),Z3971⟩,⟨Z544,Z1774,(R u127 (R (R Z3258 u123 123) u125 125) 127),Z4108⟩,⟨Z804,Z2011,Z3598,Z804⟩,⟨(R u85 Z1108 85),(R u126 Z2374 126),Z3833,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u126 Z1536 126),(R u56 Z2812 56),Z3998⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1818,Z3328,Z4136⟩,⟨(R u21 (R u1 Z847 1) 21),(R u121 Z2093 121),Z3645,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u57 Z1242 57),(R u127 Z2416 127),Z3895,(R u57 Z1242 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
