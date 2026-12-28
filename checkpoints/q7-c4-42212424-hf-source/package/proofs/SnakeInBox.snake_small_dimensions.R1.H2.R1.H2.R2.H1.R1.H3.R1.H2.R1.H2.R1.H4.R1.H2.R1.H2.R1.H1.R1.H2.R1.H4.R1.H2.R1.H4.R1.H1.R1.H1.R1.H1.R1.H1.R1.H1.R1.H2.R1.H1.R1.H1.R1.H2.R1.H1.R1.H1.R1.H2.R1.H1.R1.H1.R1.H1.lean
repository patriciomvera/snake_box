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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123158724870216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427527) (lf 6510223377) (lf 3383707)) (node (lf 1155085) (lf 103366241173668) (lf 12839492372788972978204) (lf 3375433)) (node (lf 118207768879251) (lf 4228243487) (lf 61029808136231) (lf 3219847)) (node (lf 990895282853224588) (lf 1477224663142137864) (lf 2056371) (lf 10604077086))) (node (node (node (lf 4630618117) (lf 15772336214) (lf 4630618117) (lf 4630618117)) (lf 1433763) (lf 14430150867) (lf 3490077)) (node (lf 113811198828687) (lf 828762948696850582) (lf 52232909938719) (lf 3490135)) (node (lf 7896026205551489900690) (lf 565315) (lf 1071984270166769830) (lf 117657408552976)) (node (lf 7010483411371519295630) (lf 1794255) (lf 3080313) (lf 1335403))) (node (node (node (lf 4764917767) (lf 16644014200) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 1540282755446358038) (lf 3309867)) (node (lf 3422740499) (lf 12685107355) (lf 14967038111) (lf 3391845)) (node (lf 101165338640520) (lf 918844288368394372) (lf 892973) (lf 117657945423896)) (node (lf 725166411895472272) (lf 14832738445) (lf 14020088513050675347516) (lf 136351522422836))) (node (node (lf 1140924421) (lf 3691405331) (lf 16846135515) (lf 3350935)) (node (lf 30238247673875) (lf 4094009373) (lf 1153045214564942032) (lf 3441009)) (node (lf 981886983952621714) (lf 127008023109831) (lf 202317522370640) (lf 123155772080156)) (node (lf 3557138469) (lf 16040845519) (lf 17249018081) (lf 1736899)))) (node (node (node (node (lf 1597573) (lf 136352864600136) (lf 1597573) (lf 1597573)) (lf 1035923583015338118) (lf 123709085573265) (lf 3440913)) (node (lf 95118293082253) (lf 34638307581975) (lf 123709890928845) (lf 3490121)) (node (lf 100615582834823) (lf 12819325087) (lf 1612349146650951718) (lf 3441021)) (node (lf 10551960982613777367054) (lf 128106595147913) (lf 137454121795762) (lf 12080930868))) (node (node (node (lf 9463472261) (lf 15033262176) (lf 9463472261) (lf 9463472261)) (lf 1925307) (lf 14430134419) (lf 3522847)) (node (lf 1225023080250834952) (lf 136901614297269) (lf 15101321435) (lf 3277149)) (node (lf 1253401) (lf 1614019) (lf 15638249672) (lf 15771762704)) (node (lf 8191210140627843072142) (lf 1679437) (lf 17181909176) (lf 1015843))) (node (node (lf 11208302727) (lf 16040468655) (lf 122609976533143) (lf 3391797)) (node (lf 945853788618670227) (lf 12550824091) (lf 53332690051153) (lf 3539301)) (node (lf 17044376608787) (lf 56630687899719) (lf 8389500973) (lf 15771828248)) (node (lf 319523) (lf 7449747535) (lf 14020088509751603462204) (lf 109963377180726))) (node (node (lf 40133852274697) (lf 12550856883) (lf 14698569883) (lf 3473729)) (node (lf 47830836387863) (lf 68723570810909) (lf 1153045214430625952) (lf 3539313)) (node (lf 51131384569869) (lf 7896134315035445444742) (lf 958563) (lf 136349911810076)) (node (lf 94569074278532) (lf 1712209) (lf 3227907) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 15436775526) (lf 1335443) (lf 1335443)) (lf 162730271342600) (lf 123709085524113) (lf 3277079)) (node (lf 918828892453707908) (lf 1396149973036613654) (lf 1008927827197329612) (lf 3244363)) (node (lf 118208171532435) (lf 860289795624386718) (lf 128108608413863) (lf 83572547584016)) (node (lf 105014166282391) (lf 1044945627757707400) (lf 1024117) (lf 13422362659))) (node (node (node (lf 13221601413) (lf 15435915366) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 14765695186) (lf 3424553)) (node (lf 7674638256168252850316) (lf 136351858475188) (lf 123710025162911) (lf 3375457)) (node (lf 153933305790472) (lf 1613893) (lf 909419) (lf 86871619387416)) (node (lf 123705863954589) (lf 7315497029) (lf 8389615707) (lf 13087703092))) (node (node (lf 11208417415) (lf 16040583343) (lf 122060220711062) (lf 3522869)) (node (lf 15944596496389) (lf 4094124085) (lf 193520556818512) (lf 3457383)) (node (lf 87421711769747) (lf 98530627489893313900199942) (lf 13503516619794991923246) (lf 10940022812)) (node (lf 1466531) (lf 7449731087) (lf 17248936127) (lf 126456051843126))) (node (node (lf 84122371432583) (lf 33538661720085) (lf 68725987057755) (lf 3178821)) (node (lf 30238650327059) (lf 103915996946589) (lf 6644342821) (lf 3375481)) (node (lf 121506840682651) (lf 40136939708425) (lf 1007699) (lf 100066161770526)) (node (lf 3691307015) (lf 53331750412305) (lf 3318163) (lf 1597547)))) (node (node (node (node (lf 872488965) (lf 1736828) (lf 872488965) (lf 872488965)) (lf 10994736881380318609442) (lf 1728595) (lf 3473689)) (node (lf 113809185431687) (lf 101717107859607) (lf 53332690034775) (lf 3244369)) (node (lf 118209782210711) (lf 21475344444) (lf 131407143297191) (lf 100065222246416)) (node (lf 105014032031895) (lf 12175328519692063703106) (lf 25233924212) (lf 14362001443))) (node (node (node (lf 1543577607) (lf 16643981419) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 1761367) (lf 3162411)) (node (lf 1543675923) (lf 4094124083) (lf 14967070935) (lf 3490145)) (node (lf 101715094462601) (lf 117111747322053) (lf 1925347) (lf 10201096216)) (node (lf 88521223381137) (lf 14832771277) (lf 68727732019261) (lf 123157382692916))) (node (node (lf 1122313) (lf 3691421747) (lf 8255135771) (lf 3506487)) (node (lf 10182728842672787832836) (lf 68723570860061) (lf 123710025113761) (lf 3309935)) (node (lf 120407194820755) (lf 113812943986823) (lf 1076488969238724782) (lf 13087506460)) (node (lf 368677) (lf 14027448463) (lf 140754267521214) (lf 12214829110))) (node (node (lf 110510650499205) (lf 11363716796102272647188) (lf 53332555702301) (lf 3211591)) (node (lf 47832446984199) (lf 4228341815) (lf 1603345246266867748) (lf 3473785)) (node (lf 846764701413228684) (lf 12101424440460528091144) (lf 679987) (lf 14228373534)) (node (lf 56628540203047) (lf 53331750395921) (lf 3449251) (lf 1015875))))) (node (node (node (node (node (lf 1106053) (lf 126457259802696) (lf 1106053) (lf 1106053)) (lf 127005875298439) (lf 101553310987325458780586000) (lf 3326217)) (node (lf 9887797112474236461060) (lf 103366442524836) (lf 123709890978005) (lf 3408201)) (node (lf 87421443301511) (lf 11732412989545260630046) (lf 1612349146651181126) (lf 3375485)) (node (lf 1302559) (lf 128106595147973) (lf 1859795) (lf 15771877406))) (node (node (node (lf 2483200005) (lf 136353804124246) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 14698586323) (lf 3522845)) (node (lf 927837190414786694) (lf 855785096552431766) (lf 52232641437727) (lf 3539287)) (node (lf 7896026202252887867526) (lf 581699) (lf 1071983720075411622) (lf 123154966773776)) (node (lf 8191075032088930599054) (lf 1925327) (lf 141303956185273) (lf 1925283))) (node (node (lf 4765048839) (lf 4228243471) (lf 1540278906820018198) (lf 3326251)) (node (lf 10403111059) (lf 16845873339) (lf 14966972575) (lf 3424613)) (node (lf 828750302635278472) (lf 1630279) (lf 8389501005) (lf 123155503644696)) (node (lf 1008894837821505680) (lf 1695823) (lf 14020088513050675216444) (lf 12080611380))) (node (node (lf 1677795333) (lf 12282405043) (lf 14832853147) (lf 3375425)) (node (lf 47830433718291) (lf 8389107757) (lf 1013431976714698912) (lf 3457393)) (node (lf 1286173) (lf 118211393151111) (lf 24696963152) (lf 126454307012636)) (node (lf 3557072901) (lf 14966972559) (lf 17249009888) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 13422788680) (lf 1204359) (lf 1204359)) (lf 2617548809) (lf 123709085556937) (lf 3522833)) (node (lf 112710479126669) (lf 1396149973036711974) (lf 123709890928797) (lf 3539273)) (node (lf 118207768879239) (lf 12819292335) (lf 128108608643271) (lf 3473789)) (node (lf 88521357615255) (lf 128106595131529) (lf 8389599349) (lf 12215148598))) (node (node (node (lf 11074084997) (lf 15772418144) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 14698569875) (lf 3227943)) (node (lf 6493974569610265067656) (lf 136901614297241) (lf 123710025195679) (lf 3211615)) (node (lf 1261021641035644936) (lf 1630403) (lf 16644907208) (lf 136349106503696)) (node (lf 8191210140077751713934) (lf 5436448837) (lf 16712007864) (lf 1335420))) (node (node (lf 13355786375) (lf 12819226791) (lf 122060220809414) (lf 3424565)) (node (lf 15944596496403) (lf 16845856923) (lf 1585320401457348688) (lf 3359079)) (node (lf 32437673631771) (lf 47833655336967) (lf 1957999) (lf 136349643374616)) (node (lf 811043) (lf 6375989319) (lf 17249034479) (lf 14228570166))) (node (node (lf 4899086345) (lf 12282388627) (lf 16846119067) (lf 3506497)) (node (lf 30238247673863) (lf 68723570745373) (lf 1859683) (lf 3359091)) (node (lf 10478164998020038606868) (lf 8486430125394151096454) (lf 958547) (lf 10469998620)) (node (lf 1368103) (lf 53331750412361) (lf 3252619) (lf 15435874371)))) (node (node (node (node (lf 1597587) (lf 1736811) (lf 1597587) (lf 1597587)) (lf 162730271342600) (lf 1008921229322191048) (lf 3375385)) (node (lf 1171471) (lf 101717107957927) (lf 1008927827197264028) (lf 3260747)) (node (lf 118209782145171) (lf 21475344444) (lf 131407143526599) (lf 85771570872336)) (node (lf 122606352326807) (lf 1044949476249747592) (lf 8389566517) (lf 13423108168))) (node (node (node (lf 13221798021) (lf 15772467302) (lf 13221798021) (lf 13221798021)) (lf 11068532865973856010252) (lf 14295908548) (lf 3457321)) (node (lf 7674638256168252850312) (lf 136351858475160) (lf 15101321423) (lf 3408225)) (node (lf 153933305774088) (lf 5167980613) (lf 876643) (lf 10939990040)) (node (lf 88521357598865) (lf 5167947789) (lf 8389615675) (lf 109963242962996))) (node (node (lf 13355901063) (lf 16040452239) (lf 999917328870719638) (lf 3359031)) (node (lf 29139004497941) (lf 4094124061) (lf 193520556802128) (lf 3539303)) (node (lf 102815008792731) (lf 98531217785703672605851654) (lf 16040911055) (lf 98966515908636)) (node (lf 1859747) (lf 14027448519) (lf 17248805055) (lf 12214689846))) (node (node (lf 110510650499207) (lf 11363464594523139899412) (lf 53332555816989) (lf 3227973)) (node (lf 47832446984211) (lf 103916332548268) (lf 7315431461) (lf 3408249)) (node (lf 121506572230797) (lf 44535120453641) (lf 1007667) (lf 10603749406)) (node (lf 6912663591) (lf 53331750395977) (lf 3326211) (lf 1925315)))) (node (node (node (node (lf 1409359877) (lf 123159664394326) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 6107619411) (lf 3490073)) (node (lf 96217938927759) (lf 105015642742935) (lf 53332690001999) (lf 3359063)) (node (lf 118209782145159) (lf 2621502) (lf 1071984270166999238) (lf 9664225296)) (node (lf 122606218076311) (lf 1695949) (lf 25233924212) (lf 14362632278))) (node (node (node (lf 2617319431) (lf 16644923512) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 52232641470535) (lf 3195179)) (node (lf 1812111379) (lf 8254890043) (lf 14967070879) (lf 3514795)) (node (lf 828750302635278472) (lf 112713432342661) (lf 2056427) (lf 13087473688)) (node (lf 123705863938201) (lf 14027432077) (lf 68727731888189) (lf 126455917625396))) (node (node (lf 1677795335) (lf 3959857203) (lf 104576584825608357357961242) (lf 3522871)) (node (lf 10182836931262867980292) (lf 4094074925) (lf 141302345474257) (lf 3342703)) (node (lf 837756402579759250) (lf 127008023060679) (lf 7449976913) (lf 109961632350236)) (node (lf 3557072901) (lf 14966972615) (lf 140754267390142) (lf 13422362691))) (node (node (lf 110511187370117) (lf 11363716799950764670996) (lf 68725987057693) (lf 3227975)) (node (lf 84023517546408279781031942) (lf 4228341791) (lf 1603345245595533348) (lf 3506553)) (node (lf 990879889489084556) (lf 12101424440460528091144) (lf 13651140117477859147826) (lf 117658348077086)) (node (lf 56628540137479) (lf 6510223433) (lf 3482023) (lf 1597564))))) (node (node (node (node (node (lf 1204357) (lf 13422649416) (lf 1204357) (lf 1204357)) (lf 819750800901554310) (lf 123709085573321) (lf 3326221)) (node (lf 86321394720901) (lf 1499191) (lf 123709890977949) (lf 3424585)) (node (lf 100615985504407) (lf 105015911309471) (lf 1612349146651181094) (lf 3391869)) (node (lf 10551816850382935736334) (lf 110514274869385) (lf 1859763) (lf 136350046027806))) (node (node (node (lf 4630683653) (lf 14362312790) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 14295916691) (lf 3359007)) (node (lf 927837191354310790) (lf 855784546461073558) (lf 12913153249393756454942) (lf 3391835)) (node (lf 7896026205551489900678) (lf 680003) (lf 136904835915977) (lf 126453501706256)) (node (lf 8191210140627843104918) (lf 1925339) (lf 17181909224) (lf 16643981347))) (node (node (lf 9597689991) (lf 7449600047) (lf 1540282755446259734) (lf 3391789)) (node (lf 12013756563) (lf 12819325107) (lf 8265145767599913156766) (lf 3457381)) (node (lf 101165808427144) (lf 47834058006599) (lf 8389500973) (lf 126454038577176)) (node (lf 1008894837687255184) (lf 5436465223) (lf 14020088513050138345532) (lf 12214362166))) (node (node (lf 4899020805) (lf 12550840499) (lf 16846151899) (lf 3408193)) (node (lf 17044108140551) (lf 8389107741) (lf 1153045214564941984) (lf 3482023)) (node (lf 51129237069845) (lf 127007486173319) (lf 24696946768) (lf 10469859356)) (node (lf 99517413499013) (lf 16040714383) (lf 3162371) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 14363033686) (lf 1335431) (lf 1335431)) (lf 162730271342600) (lf 114912724066449) (lf 3178773)) (node (lf 95118293049477) (lf 1396149973036711958) (lf 123709890863261) (lf 3162443)) (node (lf 118209782161559) (lf 12819292319) (lf 131407277777095) (lf 3539325)) (node (lf 105014166282395) (lf 1044949476249747652) (lf 991349) (lf 1335363))) (node (node (node (lf 13221568645) (lf 136354475212896) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 121510330785989) (lf 3375401)) (node (lf 7674566190327676371080) (lf 136901614280857) (lf 123710025162959) (lf 3293535)) (node (lf 153933305790484) (lf 1728707) (lf 1925227) (lf 9664692240)) (node (lf 88521357631641) (lf 6241787981) (lf 140754200363192) (lf 100067638165556))) (node (node (lf 11208351879) (lf 11745419407) (lf 122060220809366) (lf 3473717)) (node (lf 29138736029715) (lf 9224227824150620029082) (lf 193520556818524) (lf 3408231)) (node (lf 50029859676187) (lf 56630687948871) (lf 7449927759) (lf 10201563160)) (node (lf 1351843) (lf 7449731143) (lf 17249034463) (lf 117659958689846))) (node (node (lf 4899151881) (lf 6863008549520194945170) (lf 9224371956933029675162) (lf 3522881)) (node (lf 47830433718279) (lf 95509714816837451367415836) (lf 843875) (lf 3424627)) (node (lf 10478164998020038606860) (lf 8486466157489704943750) (lf 958515) (lf 10940039198)) (node (lf 3691372583) (lf 5436465225) (lf 3260675) (lf 15436636262)))) (node (node (node (node (lf 873787397950718084) (lf 1925332) (lf 873787397950718084) (lf 873787397950718084)) (lf 19864535048) (lf 941365585509941392) (lf 3408153)) (node (lf 9961593105864873598982) (lf 105015777091751) (lf 995415378645057692) (lf 3293515)) (node (lf 100615985488007) (lf 21475344444) (lf 131407143526567) (lf 86871082516496)) (node (lf 105014166282383) (lf 1044949476249731208) (lf 958517) (lf 1736739))) (node (node (node (lf 882795696314450053) (lf 136354877866086) (lf 882795696314450053) (lf 882795696314450053)) (lf 11879686309) (lf 120960574963908) (lf 3506473)) (node (lf 7674638256168252833928) (lf 136351858458776) (lf 123710025097375) (lf 3440993)) (node (lf 88520954929289) (lf 4899512325) (lf 1007723) (lf 98966247473176)) (node (lf 123705863954585) (lf 7315628109) (lf 2056411) (lf 14228553780))) (node (node (lf 13356032135) (lf 11879694508) (lf 1794139) (lf 3408183)) (node (lf 29138736029701) (lf 8389107771) (lf 123710025212113) (lf 3211631)) (node (lf 120407194837147) (lf 118211393167559) (lf 16040911023) (lf 100066027552796)) (node (lf 1351717) (lf 14966989007) (lf 16040845503) (lf 15772074038))) (node (node (lf 110511187370119) (lf 11363716799950764785700) (lf 68725718605853) (lf 3293509)) (node (lf 30238650327047) (lf 103916332482716) (lf 7852302373) (lf 3424633)) (node (lf 121508719730843) (lf 44535120437257) (lf 811091) (lf 13087522846)) (node (lf 6912532487) (lf 5436448841) (lf 3350935) (lf 16643981379)))) (node (node (node (node (lf 2483101701) (lf 126458199326806) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 5839151123) (lf 3522841)) (node (lf 113810124972175) (lf 855785096552530086) (lf 53332690001951) (lf 3408215)) (node (lf 6715326495144419672198) (lf 2621500) (lf 1071984270166999206) (lf 109960827043856)) (node (lf 122606218076303) (lf 1794253) (lf 25233924212) (lf 15033720928))) (node (node (node (lf 4764803079) (lf 1015915) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 52232641372183) (lf 3244331)) (node (lf 3422724115) (lf 8254873627) (lf 14967038159) (lf 3539297)) (node (lf 87971199107208) (lf 117111478853765) (lf 1024109) (lf 109961363914776)) (node (lf 123705863938193) (lf 14832738501) (lf 68726792364093) (lf 12080472116))) (node (node (lf 40133852209159) (lf 3557187603) (lf 14967087323) (lf 3277117)) (node (lf 1237015) (lf 4094074909) (lf 123709890896033) (lf 3375473)) (node (lf 981886983952629915) (lf 118210990497927) (lf 202317522370640) (lf 14228357148)) (node (lf 434213) (lf 16040714439) (lf 140753462083774) (lf 13423370312))) (node (node (lf 110511187435657) (lf 103366442524850) (lf 68725718491165) (lf 3293511)) (node (lf 87421443301523) (lf 4228309039) (lf 1603345246266621988) (lf 3539321)) (node (lf 990895282853224602) (lf 1477220814650114056) (lf 2056419) (lf 123155906297886)) (node (lf 88859811120685952352403462) (lf 53331750363153) (lf 3514795) (lf 14228717640))))) (node (node (node (node (node (lf 1335429) (lf 15772221512) (lf 1335429) (lf 1335429)) (lf 1035927981531652258) (lf 114912858284177) (lf 3293455)) (node (lf 95117487743109) (lf 34638307680279) (lf 121510733455517) (lf 3457353)) (node (lf 118208171548823) (lf 12819325111) (lf 1612345298024710182) (lf 3416479)) (node (lf 10551960982613777399830) (lf 128107132035271) (lf 1728691) (lf 10604216350))) (node (node (node (lf 4630814725) (lf 126458870415456) (lf 4630814725) (lf 4630814725)) (lf 1532067) (lf 14698602707) (lf 3490079)) (node (lf 1225023080250851336) (lf 101717107974297) (lf 123710025195735) (lf 3178845)) (node (lf 7896026205551422750854) (lf 811075) (lf 16644907238) (lf 9664552976)) (node (lf 8191210140627843104910) (lf 1053962173398220994) (lf 140754200363192) (lf 16644333688))) (node (node (lf 10134560903) (lf 11879702695) (lf 12617996332616565440534) (lf 3375413)) (node (lf 14161240211) (lf 12819325083) (lf 1843297) (lf 3506533)) (node (lf 1269787) (lf 56630151028807) (lf 8389501005) (lf 10201423896)) (node (lf 303139) (lf 6376005711) (lf 114852565098911132447113276) (lf 13087719478))) (node (node (lf 1677860873) (lf 12148170899) (lf 14967070875) (lf 3440961)) (node (lf 30238650343447) (lf 68723570810925) (lf 1153045214564843680) (lf 3506545)) (node (lf 51131384569877) (lf 127008023044231) (lf 1007733) (lf 15771861020)) (node (lf 98967590576290) (lf 8781650092566125265038) (lf 3187075) (lf 15033172035)))) (node (node (node (node (lf 1597575) (lf 15034122336) (lf 1597575) (lf 1597575)) (lf 19864535076) (lf 123709085556881) (lf 3277077)) (node (lf 112711552966797) (lf 1396146124410372118) (lf 121510330736797) (lf 3195211)) (node (lf 100615985488019) (lf 12819226783) (lf 131407277777063) (lf 3383707)) (node (lf 122606352326811) (lf 936859236700815496) (lf 8121131061) (lf 1597603))) (node (node (node (lf 11074117765) (lf 15033401440) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 120960574963908) (lf 3408169)) (node (lf 7674638247921714299016) (lf 101717040857240) (lf 15101321431) (lf 3318163)) (node (lf 1261021641035644936) (lf 1859779) (lf 893035) (lf 85772107743256)) (node (lf 88521357631633) (lf 6241755205) (lf 2056315) (lf 12080144436))) (node (node (lf 13355835527) (lf 16040452263) (lf 118211594469526) (lf 3506485)) (node (lf 29139004465171) (lf 1548349) (lf 1585320401457348688) (lf 3424615)) (node (lf 10404369013426501148690) (lf 56630687883271) (lf 7449927727) (lf 86871887822876)) (node (lf 1368227) (lf 7449862223) (lf 17248936159) (lf 123157516910646))) (node (node (lf 79791760533807327459983364) (lf 1482805) (lf 1810525) (lf 3547567)) (node (lf 47832447000599) (lf 103916399665309) (lf 1053968771877191842) (lf 3252619)) (node (lf 10478164998020038557708) (lf 1646665) (lf 1007715) (lf 98966650126366)) (node (lf 6912598055) (lf 6510223439) (lf 3293443) (lf 1925187)))) (node (node (node (node (lf 1089541) (lf 16644735096) (lf 1089541) (lf 1089541)) (lf 19864518664) (lf 1008921229322190992) (lf 3424537)) (node (lf 87420906365063) (lf 105015777091735) (lf 1826911) (lf 3342667)) (node (lf 118208171532423) (lf 21475344444) (lf 127008828350631) (lf 98965710602256)) (node (lf 87421577519247) (lf 745549) (lf 2039929) (lf 1736867))) (node (node (node (lf 1105927) (lf 15436054630) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 14765695172) (lf 3522857)) (node (lf 1204243) (lf 4228358203) (lf 15101321375) (lf 3473761)) (node (lf 101715631349911) (lf 11953832472922519257092) (lf 1958123) (lf 100065759117336)) (node (lf 123705863954577) (lf 14027432133) (lf 2056379) (lf 117659824472116))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 6376104027) (lf 3473719)) (node (lf 29139004465157) (lf 68723570860085) (lf 123710025212065) (lf 3285391)) (node (lf 120407060603027) (lf 127007486189767) (lf 16040714415) (lf 10469531676)) (node (lf 3557138469) (lf 16040730831) (lf 140754267521246) (lf 136351656640566))) (node (node (lf 84122371432581) (lf 11363716799950764785684) (lf 68725987057741) (lf 3342661)) (node (lf 47832447049751) (lf 1564735) (lf 1603345246266867780) (lf 3449251)) (node (lf 121508719763613) (lf 1477224663142154308) (lf 811059) (lf 109961766567966)) (node (lf 30239724199943) (lf 6510223437) (lf 3416479) (lf 16644595832)))) (node (node (node (node (lf 4630585349) (lf 14362173526) (lf 4630585349) (lf 4630585349)) (lf 1925293) (lf 6107586579) (lf 3277083)) (node (lf 113810124955783) (lf 855785096552530070) (lf 53332689936415) (lf 3473751)) (node (lf 7895918115861830975622) (lf 1597507) (lf 1044962122311188646) (lf 14228258832)) (node (lf 122606218043535) (lf 1925325) (lf 25233924212) (lf 15436374118))) (node (node (node (lf 2617434119) (lf 1925244) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 1540282755446358086) (lf 3260715)) (node (lf 5570207763) (lf 12819341499) (lf 122609976598687) (lf 3375461)) (node (lf 101165808427158) (lf 117111747289221) (lf 893005) (lf 14228324376)) (node (lf 123705863905425) (lf 13758931085) (lf 14020088513050675347548) (lf 15772057652))) (node (node (lf 4899020807) (lf 3959873587) (lf 14832853203) (lf 3277119)) (node (lf 17044108140563) (lf 8389107765) (lf 141302345474209) (lf 3408241)) (node (lf 981886983818403986) (lf 127007083520135) (lf 24696963180) (lf 117658213859356)) (node (lf 303109) (lf 13893165199) (lf 137454927200446) (lf 1736771))) (node (node (lf 900799099506311300) (lf 101167217918116) (lf 12839366271999406604316) (lf 3342663)) (node (lf 100615582834835) (lf 4228309023) (lf 1892455) (lf 3187075)) (node (lf 990895282651873420) (lf 1477224663142154248) (lf 2056403) (lf 126454441230366)) (node (lf 127005875364007) (lf 5436416017) (lf 3547567) (lf 117661166649416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10fa421c2ff062d 0x12641cc48458692 0x211e26984cd07ee 0x185c424c6f70d69) (w 0x79417882829097 0x213e131829e909b 0x214603a807b0029 0x1b7c360c7070d81)) (q (w 0x180434d844490a7 0x127442ac1310c26 0x216624e844490af 0x1a6a42dc4bd0895) (w 0x217e340885d8e1e 0x21861a4837d088a 0x218e2838577051d 0x184c432c70f0ca5))) (q (q (w 0x21a6383870490cf 0x21b62df886b8d66 0x7b4145486f899a 0x28e12980a290e3) (w 0x582439c57f0bad 0x21d60bd81810582 0xa3243bc5790881 0x21ee07b887984b2)) (q (w 0x5243ec1070899 0x110a43fc0fd0206 0xd54228488181ee 0xcf42194883895a) (w 0x1b7a443c57f110b 0x15742df888990d2 0x223606982769117 0x140a42cc0e910b1)))) (q (q (q (w 0x1c1c332488f89da 0x224e38786b09123 0x1bae30086eb0af5 0x192a44ac5250b55) (w 0x1b9434f464b8dee 0xc3414f48978da2 0x226e449869a9133 0x1aec35c489d887e)) (q (w 0x1344450c66b113f 0x229644886489147 0x22a613988a78626 0x53e22c82bd029d) (w 0x113215ec35b089d 0xd7422844598962 0x22aa456c4c11157 0x1c3c33148ab895e))) (q (q (w 0x22c64328662915f 0x15b4333864b04f5 0x10da189c8a90626 0x194c14548a98672) (w 0x22d612c82789167 0x9ce13d856d04e5 0x9ee365870f0db9 0x1592310c5fd0c41)) (q (w 0x1ac426848b790a6 0x190435786949173 0x9f245dc2190732 0xd7400a48bd84ce) (w 0x23062c6859c917f 0x190e10c85f50c85 0x230e32487070de5 0x108421848c58b3a))))) (q (q (q (q (w 0x23262bb84fa918f 0x21f2465c2f70635 0x6b409e487d8982 0x121c24783a6919b) (w 0x2346450831a919f 0x234e1c883b70725 0x5246ac7070c91 0x113a3fbc7a70fee)) (q (w 0x123c21b48d786ba 0x163c2ce48d98672 0x2376183822a91b7 0x22fa452c8a50639) (w 0x6b43be48bf8656 0x1bdc37a48df8376 0x166c471c66711c3 0x4f2473c31b11cb))) (q (q (w 0x1c3c36548e98376 0xa82476c6bf11d7 0x190410c48ef8b0e 0x6d425b84e691e3) (w 0x23d623184e491e7 0x23de22e83bd074d 0x55e215815708d9 0x23e608581010029)) (q (w 0x1dd63b687750029 0x23ee083810b0202 0x1e6c3f2887f0ef5 0x11ec0b748fb91f6) (w 0x1e5c43f877891fb 0xd5c3ff487f8fc2 0x22c418b48ff86c2 0x9dc32587089203)))) (q (q (q (w 0x34c23d82e90b86 0x233c218464b8b26 0x240e37b8708919f 0x9ca482c3bd0865) (w 0xb74452c1dd114a 0x24263db890781a6 0xbd41ca802b0501 0x5419c84370772)) (q (w 0x161c2118425074e 0x243623085889217 0xce400a83a704ce 0x242c2198431067a) (w 0x81410d82231217 0x73c0b189090552 0xe9a484c5ab1042 0x243e467842311b2))) (q (q (w 0x10da484c9090ebe 0x214419c83950772 0x21462118425074e 0xe9c22e84610bbd) (w 0x214421984310672 0x1f409e48518656 0x244e36f85649223 0x17dc48ac6650639)) (q (w 0xcfc2308492922f 0x24662198431119e 0x10c248dc57f0bbd 0x9d247bc43311ee) (w 0x19942fb864903ba 0x5448c85de923b 0x108419584490222 0x108447b844c923f)))))) (q (q (q (q (q (w 0x1cfc15687b49243 0x108448c88f89247 0x245e48b870491f3 0x246639a82a90e6d) (w 0x246415582ad0f59 0x24962e685889233 0x249e39f82ab0f95 0x19242fb862f041d)) (q (w 0x2244382492984ea 0x1924383862e9123 0x24a60ee89289257 0x199a496c53d0b81) (w 0x1a8a497c6310dee 0x24c632d84470bfe 0x14440e7835710a1 0xabc2d548518a32))) (q (q (w 0x16d42c449338a22 0x243c48549358846 0x242e102821b0446 0x24a249bc285055d) (w 0x24e616e874d0b26 0x10fc49dc4970bbd 0x170c38186010d36 0x164c23d89390ae6)) (q (w 0x1cdc14a82dd0e9a 0x16ac0f58735126e 0x73c154890a927b 0x15fc49e490b8b56) (w 0x7ac49c85790866 0x24e61a187350672 0xa4c39b89370b55 0xe9c21185b50b12)))) (q (q (q (w 0x243c397890b1272 0xd6c1ab87410b56 0x146428880550656 0x177a49cc7490a2e) (w 0x24fe145893d85ee 0x10c24a0c4930861 0x15924a1c42108c2 0x251e1fd89458a7a)) (q (w 0x170c38285f70dbe 0x11bc3a6859305be 0x1cf42bf85af0862 0x177a4a4c7351272) (w 0x1624210836907b6 0xcac15782950526 0x1084467494b80aa 0x253602a832b06d2))) (q (q (w 0x16ac28b85191295 0x252649c89490a22 0x19a42fd86e3128d 0x16fc237842e8bf7) (w 0x1a141bb85910662 0x17dc2fc853d0e0a 0xfec4a386df0dc2 0xf6c2ef857f0b5e)) (q (w 0xc724a5c74d0686 0x2546397894f85ca 0x1d342fd894b129a 0x814125873d0e92) (w 0x1540e785ab0552 0x24e428c85111292 0x24e637b86848bf7 0x252e1bf89498d6a))))) (q (q (q (q (w 0x1ac388495389a2 0x18f437785e892ab 0x1bdc31849578002 0x83c4adc6e112b3) (w 0x21b643684ca92bb 0x170a4afc5810bbd 0x170a4b0c5f70e0a 0x194a4b1c4d310d6)) (q (w 0x96413a48939126 0x259e38285c092cb 0x13e24b4c6ef0d21 0x98c13f496b8ade) (w 0x25be12c828a92db 0x17ca4b8c1dd09f5 0x99c06445f38bea 0xc1411c822a8beb))) (q (q (w 0x98c427827f04fa 0x196435d86a0860b 0x25ce0ee820e8d43 0xc5a4bac86b09a5) (w 0x1cfa4bbc4cd1142 0x227426645fb8bf6 0x25e64538276913b 0x13324bdc3fb09a5)) (q (w 0x16924bec8591136 0x91c102497f8a22 0x260e2db822a9303 0xc744c2c8910b81) (w 0xa3a4c3c2df0b26 0x15142e049898d42 0x215e07488569317 0x1a224b3c5f712cd)))) (q (q (q (w 0x263631a86898d76 0xfec4c7c21506fe 0xc724c9c06d1323 0xb7c48ec593123a) (w 0x18762ff861c932b 0x4c24cbc53d130d 0x1004268499981ba 0x17ac2f480009337)) (q (w 0x17ae30088b28bd3 0xdf2459c0670261 0x190c36d499d80da 0x18c24cfc2e305aa) (w 0x17fc31b48499092 0x196e2ff865a8c6f 0xde6269894906f1 0x1b44d0c3fb06fd))) (q (q (w 0x19462ff86509347 0x25b24abc9570431 0x2524269496d8552 0xde61fe8378934b) (w 0x8624d3c3fb06ed 0x15c42df463d8c7a 0x26ae2b784f69353 0x8aa348c6910731)) (q (w 0x17224d6c2f105de 0x1b9437149af9122 0x15944d8c6b70dc7 0x11b24dac4d31367) (w 0x26de2da84bb02aa 0x26e632487070c29 0x25cc3d949bb8266 0x26fe360862e937b))))))) (q (q (q (q (q (q (w 0x19b42b285ff0dd1 0x270611c827c8bff 0x1864343c6e50d0d 0x316062826c9387) (w 0x2aa4e2c9c30265 0x100438e419d833a 0x199c18d49c787f6 0x1b44e289a09393)) (q (w 0x272e154884e938b 0x17962f385e50001 0xaa42f3c9ad04f9 0x1b9431949cd84c6) (w 0x8344e8c619139f 0x26264c48442841b 0x9f24e9c0ef04b2 0x25f24eac2630552))) (q (q (w 0x14ec4c1497d893a 0x275e2d7893a9307 0x1c1435c85c3099a 0x199433585f70bfa) (w 0x12ec2ef45fd863a 0x7fc4e646b98b6a 0x3ac09849cd839e 0x276e0aa83a693b3)) (q (w 0x199c30bc6f70c2d 0x277e18d812d13bb 0x26024f0c2ff0521 0xbdc1484981839e) (w 0x22be457869a93c7 0xa3a4f2c9930ff9 0x11bc21849e784b2 0x23fc48487fe93d3)))) (q (q (q (w 0xd0c19588211326 0x145c288805503d6 0xcac1ab890a9213 0x242e28b851100aa) (w 0x27ae2218579051d 0x25f40d389930eed 0x10c4237817702ea 0x7ac1a1857f1212)) (q (w 0xcac1b483db0bf6 0x146417a85df00aa 0x92c12682230436 0x242c195836907b6) (w 0x110a484c055044a 0x1a6c4f549ed8af2 0x198c18e49ef8ca6 0x108446782f493e3))) (q (q (w 0x86c195890906c2 0x472467c2250446 0x11842c48267123e 0x10cc22683bd074e) (w 0xd8421088f70862 0x15428b8519098e 0x7fc125832b039e 0x246c2194909844a)) (q (w 0x257c14081e90066 0x92c10d81cf0a32 0x24241b483db119e 0x154112890b0656) (w 0x24264ee8130919f 0xaa42d5491f863a 0x73c467820512bf 0x110a467c51100aa))))) (q (q (q (q (w 0x22642fe80dd0ad6 0x11ec1548263061a 0xc7433186010d36 0x3bc4f749f385ca) (w 0x18044f987cb13eb 0x1de4172831d0cc6 0x27924bec47b12fa 0xd0c4be880d06b6)) (q (w 0x20642fd851903d6 0xf1c423497d919e 0x180435884d3099a 0x862423c0ef13de) (w 0x190418e82e305aa 0x1a5430085f10cc6 0x2034077884713de 0xd0c4c987fd06b6))) (q (q (w 0x7ac40987df0f2a 0x276a2f8c5fb1032 0x6bc0c0817d0116 0xbfc16787790e3e) (w 0x4c418d831d00ce 0x27bc30086130cc6 0xd6c1ab880d01de 0x17c423789930ffa)) (q (w 0x27343e58205047a 0xd0c195897d0eba 0x17ec02a81eb039e 0x24b211ec8cf102a) (w 0x27bc30082df0e06 0x164c4e980ef0ae2 0x190629e88188be3 0x8f43da89871031)))) (q (q (q (w 0xc342ef46418c82 0x10fc3bc84970e07 0x198c300869b10b2 0x15c42d782df063a) (w 0x17c43e585190c82 0x1ed41a181eb1032 0x4ca2f8c5fb047a 0xd0c4c9460181aa)) (q (w 0xd6c2fd81eb0ffa 0x25ba2f8c5f1101a 0x5440be46419202 0xcac48783688d37) (w 0x15cc2e1484780aa 0x19243828277119f 0xd6c4a645f78bee 0x8f44994649908e))) (q (q (w 0xd5c4c9880a8e0b 0x111444d84d0908f 0x25f64e181309267 0xd0c42349879346) (w 0x1daa423c5fb03d6 0x17c44238649120e 0x23da423c83f0bf6 0xa4c22685890a76)) (q (w 0xd8421085ab0532 0x17c428b85110656 0xce421942938e0a 0x11bc48b85c29387) (w 0x15fc21882df0b26 0x274e2f888470b5e 0x17e431889931379 0x177c17b83170cce)))))) (q (q (q (q (q (w 0x9ac2c445f983d6 0x274c2fc49bd884a 0x14641a1884705be 0x17ec1ab83db047a) (w 0x276e0a880c88bf3 0x7ac2fc89930f65 0xd5c11e85fb0686 0xcac14983688bf3)) (q (w 0x17f2149c0550bf2 0x1d4c23d82e50b22 0x8f428c87bf0c92 0x16ac38282950bf2) (w 0x10da2fcc5f10a22 0xcf42fe85fb88de 0x73c4e989bd002a 0xa5428c85170656))) (q (q (w 0x15416f85930e0a 0x17c428882930b56 0x211c3e142938bf2 0x1f0a11ec23d0526) (w 0x8f428885ab055a 0x2cc04584128527 0x134a14ac1b90156 0x2b22f8c31b1142)) (q (w 0x1ac4c845f980ee 0x192615585aa8bfb 0x104a382c23d0a22 0xeee05980ab0776) (w 0x5f2423c70f0c59 0x194c4b7417d82aa 0x194e18d86630e1e 0x264e0d6878705fe)))) (q (q (q (w 0x16403582950e59 0x2604102824d1322 0x7ac1ad83611016 0x131c02a8343039e) (w 0x206214ac705047a 0xcac41f8357121e 0x164059872c921f 0xda44c885fd07a6)) (q (w 0x814126890f1016 0xd0c0e781eb1302 0xa5438280550656 0x1c143ec81eb1326) (w 0x246a14ac23d0526 0x206410284310496 0xe6c1d083db0926 0x15419581cf06d2))) (q (q (w 0x214440c490f898e 0x73c48782050496 0xa5441f851900aa 0x2062487c23d0e0a) (w 0xd842d581371242 0x8f441f832b121e 0xeec396490f8a22 0x9344c885fd00b2)) (q (w 0xd844058981040a 0xd0c0e781eb06b6 0x243c38284c700aa 0x57c06385888777) (w 0x6842e684bb018a 0x37407b87870352 0xc74331870f13de 0x814111824d0496))))) (q (q (q (q (w 0x1541a181cf03d6 0x243c1dd88250fb2 0x145c14a876b05ba 0x1694382829304de) (w 0xbfc4b740c58a22 0xa5645382748527 0x11321ddc53d0b7d 0xd8449045178842)) (q (w 0xb242c445cd8656 0x226c26542c98596 0x229e04285f88e0b 0x177a179c2c105e5) (w 0x88c2db8205060e 0x7ac4944307839e 0x96406282df0b26 0x246e28885aa921f))) (q (q (w 0x16405981b91281 0xf4c2fe89910e32 0x16d41b487c90736 0x92c2ef88510afe) (w 0x249c3ea8205049a 0x243c48d82ab1302 0xcac1a181cf03d6 0x4a4263851900aa)) (q (w 0x964494490f847a 0x81411288510f96 0x164c0e781eb0556 0xda42e980c505be) (w 0x154195890f07b6 0x1b94385490f847a 0x25cc2b986330b82 0x14f416f85931252)))) (q (q (q (w 0x144448785aa8c67 0x246e49385aa921f 0x4a448d82591329 0x23dc47c85de9237) (w 0x814112824b0b9a 0x73c2d584210556 0x146428880550656 0x17361b0823d098e)) (q (w 0x8f4288890f1236 0xab42d540c5818a 0x23dc2e687b491ef 0x1736062823d0a22) (w 0x6e404880310865 0x1642bf80b3015e 0x17f44c885df0e2e 0x1ecc1cd83db07a6))) (q (q (w 0xd0c0f5885106d2 0x1efc28c80550656 0x86c126824b0f6a 0xaac1568981040a) (w 0x31411e8055039e 0x24628885ab0b9a 0xc1c062c23905e9 0x1544e6896d13aa)) (q (w 0x73c102423d8a32 0x144404885a4860f 0xc6c45882908123 0x17f615485a68b9b) (w 0x1ee2428c331086d 0x20bc0f588f98c66 0x246e31b820e921f 0x24428888f7121d)))))))) (q (q (q (q (q (q (q (w 0x23e2487c97f0bc2 0xf6c417882b047a 0x18b438789f50f9e 0xd5c400806d042a) (w 0x243c3a183611036 0x178404881eb0686 0xb7c18e423d92fe 0x20bc0f5863291f3)) (q (w 0x18ce048897f0bc2 0x10ca485c90b101d 0x199c4a749218842 0x18c44a686f70ec2) (w 0x20040368215101e 0x1ee4485882b03d6 0x243c3a1823d0c66 0x1784048882f1056))) (q (q (w 0x41414f423d92fe 0x15dc27c46318556 0x2744099463384f2 0x852485c06d042a) (w 0x15d4281490f80da 0x28605081a6924f 0x52e0a5814d1175 0x47e0028003023d)) (q (w 0x8aa494c0890301 0x240c36149418aaa 0x25fe256844a929b 0x112a4c0c26304f9) (w 0x113a4c9c427094e 0x1c724cac1130852 0x176a38ec06d00ce 0x15415049bd896e)))) (q (q (q (w 0x75414149cd80a6 0x279637b86e093a7 0x1b3e28286cf0abe 0x27be0a2802b04fd) (w 0x140a4f9c8530abd 0x1bdc36149f58ade 0x1b4637286d08d87 0x9fc13e823903d1)) (q (w 0x27de25884e68473 0x822365c8470d95 0xa7c0e782470212 0x1ec0a24847853a) (w 0x27ee1a1852293f3 0xa824fec1eb0a96 0x1b12288c44f0a22 0xafc06246c58dca))) (q (q (w 0x1a12062c27f04fa 0xe042b2868593ca 0xa72372c06b07fe 0x240c37a49ff83fe) (w 0x1bc2481c5990b86 0x16642228a0190ba 0xd0c2834a038692 0x16645008440940b)) (q (w 0xb360a982cc9403 0x2062503c02b0505 0x1441024a098b16 0x147a102c24b0536) (w 0x22242b2429b8096 0xffc1c048898b7e 0x17ce2f980009417 0xa82506c4af08a1))))) (q (q (q (q (w 0xc2c46e4a0f8406 0x284611182f491bb 0x284e17b854b0bb1 0x98c427824b0541) (w 0x285e2768504942b 0x9fa50cc35f0725 0x279437a49c19382 0x2796257844c8deb)) (q (w 0x286e0028003024d 0x177a4e9c2cf13a5 0x19bc3364a1d8a96 0x287e1ff85648cdb) (w 0x602510c8dd109d 0x13b42834a23805e 0xf9a513c349144b 0x2c0904a29813a))) (q (q (w 0x14414e4121824a 0x28ae1ff8710824b 0xc62516c02d0865 0x18a218cc53d135e) (w 0x41409f46298cde 0x28c6471831a945f 0x28ce3ec82e50ea9 0x28d640582e50eb5)) (q (w 0x16bc14682f70bb5 0x25a43394a378ae6 0x41444c49698732 0xc242ed489984c6) (w 0x7a251cc9830456 0x28a51dc02f0476 0x73c10240a387ca 0x28ee0e68a3a840b)))) (q (q (q (w 0x9b2103c1cf040d 0xcac1b6426d83a2 0x156629b855886db 0x13ba1b5c32b06d5) (w 0xcac1b444ef865e 0xd06194834086d3 0x7a2104c1cf0411 0x7340f341e9839a)) (q (w 0x2266153889883cf 0xd420fec1c903f9 0xc8c1a943518646 0xcde190833686a7) (w 0x22d22a8c5310aa1 0x45c45648b58b1e 0x229e0dc88a6915b 0x278251ec59512e1))) (q (q (w 0x164418c4a3f81ee 0xc1650a83048633 0x22f7c5ef0001 0x18e410c40018bda) (w 0x18e631d82188bdb 0x8ca10cc63f0431 0x1a341cc42338c8a 0x18fe34783988c77)) (q (w 0xe62322c6930731 0x1a5c1cc468d8d2a 0x116e352845a8733 0x18922bdc6ed0af5) (w 0x1c1c11946258e1e 0x116e383845a8467 0x186a2bdc6f70af5 0x1aec313461b8d76)))))) (q (q (q (q (q (w 0x188e33786228c4f 0x17b2305c66f0c15 0x1bfc31d45ed8dfe 0x18e638086388c77) (w 0x18aa31fc7010c7d 0x1bbc339462b8dde 0x19ce377867a8cdf 0x862000c6d70001)) (q (w 0x1b5c32242198dae 0x181e35786068c8b 0x19f233ac6af0ce9 0x1abc356467b8d5e) (w 0x17be35785ee8cfb 0x180a346c6af0d19 0x198430246038cc2 0x19863f980148c0b))) (q (q (w 0x52196c32d0029 0x1fc400a43298652 0xc7e18f80148d1f 0x52195c32b0029) (w 0x1f7400a432f865e 0x1a563f080148d27 0x5234bc7fb0029 0x1f1c00a46a58fca)) (q (w 0x1abe3f680148d5b 0x5235dc73b0029 0x1ec400a46d78fd2 0x563ac80148ddb) (w 0xe9a009c013074d 0x241d346ef8f1e 0x3e00783a68013 0x19821d3c7a30ddd)))) (q (q (q (w 0x74c27746618f46 0x1a3e3d0868e89df 0xcba18fc78d063d 0x1e4c349432f83a6) (w 0x1a563cb86948d27 0x1a9234bc7ab0d2d 0x1e2c35646a58f36 0x1abe3cf86ae8d5b)) (q (w 0x1b5a35dc7330d75 0x1e2437646d78f3a 0x563a880148ddb 0xc72319c1dd0c65) (w 0x240443d46ef91ca 0x77427e46f785fe 0x77446482748dff 0xb7416f876a8e03))) (q (q (w 0x97412d89568e0f 0x270401581e88e1f 0x1b04380473b84fe 0x1fda380c59511aa) (w 0x20ec004800f0026 0x1e3e36084f88eb3 0x265c18e856f0cca 0x1e4e2ca81dd0a7a)) (q (w 0x1e7e08480ff0651 0x1ec617f80f70519 0xa323e3c5911259 0x12cc00747dd8cb6) (w 0xbd413e47e18952 0x1f962c085b71382 0x10ca3f4c8dd053d 0x238c18b47ed8662))))) (q (q (q (q (w 0x1fce16e86ee8fe3 0x17a23fdc53d143d 0x1104222841d0696 0x128c250868c9193) (w 0x2396472884291c7 0x24b616f82e50ea5 0x1f224cbc4250651 0x1bda50ac77705fe)) (q (w 0x3fc37646f785ba 0x1bd42b24a1f8212 0x159237ac3ff0b32 0x19c200821712b6) (w 0x290616f879292b7 0xc72521c0dd089d 0x19c419b4a45859e 0x13dc31d81df148f))) (q (q (w 0x11dc1fd83ef09f2 0x17242b2856f0b62 0x1b0443486e30f8e 0x164418e86650cd2) (w 0x28ec0c04a498a7a 0x15bc2df4a4b8506 0x1644360886909f2 0x293e1fd8380949b)) (q (w 0x85a4d2c9a50701 0x26d435e84f30c6e 0xfec036897b134a 0x14fc1fb89b494a3) (w 0x7bc0fa895694a7 0x29562a5855e92af 0x295e1f783f70731 0x285a52cc0d10265)))) (q (q (q (w 0x9941664a1783e6 0x4c41448214859b 0x14bc298855e94b7 0x7240e3820e94bb) (w 0x297e30e86e88393 0x99c21481110191 0x187452d4a6182a2 0x43084a5b8c6e)) (q (w 0x98414640fb81f6 0x1be2531c0e10c23 0x86432e4a65939e 0x25c0d442ed85da) (w 0x183e000860e8cbb 0x298c01180db01d6 0x296c0998131042e 0x299e31b861d0cb6))) (q (q (w 0x13dc27c81df066d 0xcc1a04a698b1a 0x29b6260844a94d7 0x216a537c1f30a0d) (w 0x1a141c04a7186aa 0x29ce06585ee8d0b 0x85c53ac4f30ac9 0x1b453bc3fb0702)) (q (w 0x1bf4336831c94f3 0xa3a53ec5a114f7 0x1e405a4a7f83e2 0xfdc2694a81810a) (w 0x71c0e584f89507 0x72e0368130838f 0x2a1621089e909a5 0x13da543c629030d))))))) (q (q (q (q (q (q (w 0xc9c3fc8a898a7a 0x170441e4a8b8642 0x295a546c52f0a6a 0x134c2d882bb0c86) (w 0x1342547c5c90b7e 0x295c1cc8563079e 0x25a45344a9194ba 0x2a42549c56f0b62)) (q (w 0x9143218a8f08e2 0x157c16a82e307ee 0x14f418e831b0aca 0x19b40e48a5d1032) (w 0x227c43486fd0c6e 0x2a2c37c86e30df6 0x16342d086f30d82 0xd6c4478836951f))) (q (q (w 0xc41a04a918686 0x2a560c08435077e 0x13e246bc11711ad 0x4c427685070416) (w 0x2a4406e88370ab6 0x112c226834306b6 0x125c4f484cc9523 0x29e44058a851522)) (q (w 0x1bf431b861d0b1a 0x1bc447586f30d82 0x1b8c37d889f0d12 0x2a1621085a10df2) (w 0x85c27e8063066d 0x1544122831a9523 0x19c436a8a6909da 0x16fc238863b0c7e)))) (q (q (q (w 0x157c1f783f71526 0x19b429e8a790aca 0x1a2437988690d82 0x297437e86370df6) (w 0x29a62d086f90dc6 0xb64549c5b30b85 0x2a3c5348a8485b3 0x168437986c11516)) (q (w 0x161c2184a858b1a 0x2a3e0c08a3b0502 0x2a2c5428a691049 0x16342d086f30d82) (w 0x123c538875894d3 0x1fb427b4a85890e 0xd6c41a84ed152f 0x125c2254a998842))) (q (q (w 0x2a6e41188170842 0x112c25c89c30eb1 0x10c254eca711387 0x26d2542c421150a) (w 0x7bc3674a9f87f6 0x133a550c56f0a9e 0x1b0444f8a991536 0x208c2b286df0dce)) (q (w 0xd6c4e14a9b902e 0x295c3218aa1106a 0x29c43fa88390f4a 0x1da41758a9b0842) (w 0x16fc2d882bb150a 0x164429e88230b92 0x2a6454e42bb902e 0x202415d87090d86))))) (q (q (q (q (w 0x208c40b8421153e 0x29a442085910a7a 0x11bc46388168577 0xaee53488230576) (w 0x112a175c02509f9 0x17cc33b47a586b6 0x270e1908025066e 0x16fa534c2d51525)) (q (w 0x151c1d58a859356 0x183e30780da9527 0x1be2020c0410a0d 0xfc0204a998d8a) (w 0x2a6e30e86fc8083 0x1e1a54ec59f0262 0xeac19b4a9f8982 0x2a9627684f69547))) (q (q (w 0x13f2175c1df05d5 0x1682553c3af076a 0xc343c34aa99536 0x2ab621084349557) (w 0xc5a557c4eb09f1 0x1b41bf4ab1859e 0x26ae4d585c09567 0xca255ac0b90c1d)) (q (w 0x231c3bc4ab78066 0x2aee46387ca9573 0x2af616a82fb062d 0x176a4ecc05b13b1) (w 0x18c10b4abf8bc6 0x82c1474ac183be 0x17bc548826101c2 0x7242f688f10ce2)))) (q (q (q (w 0x2ad2338c06d1582 0x8540988133007e 0x299410b4a918392 0x4cc4e882169587) (w 0x2b1e34486fa958b 0x2a4255bc1cd156d 0x2a4630e86371582 0xbb208cc1190ef1)) (q (w 0x39c14742ed83b2 0x10cc1de84929593 0x3c00987749597 0x2b3e0f582a4959b) (w 0xe4a568c0130655 0xbdc2ec4ad387d2 0x2400786a495ab 0xe0256bc8210026))) (q (q (w 0xc0a4a4c4d11292 0x24bc10a43038cbe 0x7b417e865f8636 0x2b662be85de925f) (w 0x8e644282670471 0x2b6e1ae811b089d 0x4ca4a5c94b09a5 0x1b2c10a4add93ba)) (q (w 0x186434383808d97 0x13e42b785c695bf 0x2b864a684f68b8f 0xd023d2c4210f49) (w 0x2b8e2188433077a 0x199c5584ae5800a 0x374098861713aa 0x112c029811c9563)))))) (q (q (q (q (q (w 0x2b9e2108ae5089a 0xef4574c0090681 0x1b4a575c4310866 0x261418b4aed8cb6) (w 0x4c4433829095df 0x17ae2f5862c90cf 0x1de2578c9bf09f5 0x130450a4af38982)) (q (w 0x290e1a18a42942b 0x1dca57ac4c10eed 0x1b2c2834af78982 0x2baa365c4ed03e6) (w 0x142c1b085891286 0x10842d5844b0a52 0x1ff41548263100e 0x2be603689438f92))) (q (q (w 0x11341a180dd130d 0x4c24c3c4210896 0x2bee10a89d193a2 0xa7442781eb01ba) (w 0x7ac150484f84c6 0x213c17b8ab10cbe 0x1f2c427c2630552 0x250e4a189871563)) (q (w 0x7ac30b89990541 0xbdc18d865f0cce 0x213e42787c89333 0x250e15d8af91285) (w 0x46c4b68ab70865 0x16ac57285290a22 0x1ff415482630842 0x252257cc06d0f92)))) (q (q (q (w 0x2ac41fd89210662 0x250c24b8af9109e 0x65c056484f8576 0x28d41f481af02f2) (w 0x14f452489b5059e 0x11bc3ed88051016 0x1a4c21988c70062 0x2b9c225844d00a6)) (q (w 0x1c7402c82850252 0x65e2108ae500da 0x183a4a1c06d15e9 0x4b426681650176) (w 0x189430b889f030e 0xc6c33186670cd6 0x125c4a182ff01ce 0x18c13787fd032e))) (q (q (w 0x1b43ed879100b6 0xc742438a3482cb 0xd84463866715d6 0x1b2c09888030c2e) (w 0x112c226834301ba 0x5943fe88070842 0x1e460738908832f 0xa1450a8af50636)) (q (w 0x20620cbc165032e 0x242652d86e9128a 0x256449c86e314f1 0xc6a4a1c6670cd2) (w 0x24261fd89431212 0x24224a1ca5b0635 0x213c0cb8165130e 0x1af433689429213))))) (q (q (q (q (w 0x242424b83fb09a2 0x5964278165032e 0x104a0cbc3dd0bbd 0xfe4269484f87a6) (w 0x14dc29d85d69213 0x261e2c0827e9293 0x114e06e834308a5 0x13da50ac84b09a1)) (q (w 0xd745684a798d82 0x121c566435d86aa 0x2ae45388433077a 0x1d3c3c18421110a) (w 0x292255cc7791563 0x2ae43c38acd85ca 0xca255cc7730f02 0x10cc568c013001e))) (q (q (w 0x2aec3c58487091e 0x1e2e21087550faa 0x2a1636088691509 0x11bc29e831b0cca) (w 0x108421988c70662 0x2b4255dc2ff0b22 0x10cc4638339090e 0x22143d5876b107e)) (q (w 0x29c43c58abb0842 0x1542568c421110a 0x7b452483ef133e 0x29742b2855f03e6) (w 0x1b8c1488a8b038e 0x199433488650d82 0x164429e831b0cc6 0x2b9e07382ff133f)))) (q (q (q (w 0x2b4457ac7cb1032 0xaec0b28ab90552 0x198c432828c95f3 0x1f143e98acc95fb) (w 0x173c2904aff8fb2 0x2c0e1ad87a51603 0x20dc3f588311599 0xa440f581f31606)) (q (w 0xbfc18d866310ca 0x26c42674b0381ce 0x2c0c57f4b058aca 0x2bd455c82a90b46) (w 0xaa40b28ab915f2 0x10844424ab98576 0x103419d839495f3 0x55457c84911607))) (q (q (w 0x1e404281790302 0xb3c0d78a610d5a 0x1c6457f8a490eaa 0x131c3ec87c50fa6) (w 0x7341678280960f 0xcac5248b0983a2 0x44418f868f0d2e 0x108428b8af90896)) (q (w 0x7cc2a686ce8d1f 0x11c4408839909da 0x16fa585c53d08ee 0x152c43485df0b5e) (w 0x7cc28386cf0d9a 0x2c3629e859109da 0x1e543214b0f9022 0x29241718b0f1616))))))))) (q (q (q (q (q (q (q (q (w 0x20c40f986ce8f2b 0x1f7c3ca85310a66 0x267c17b82f905fa 0xbb23cac0dd0a7a) (w 0xc7410782f905fa 0x1b4c33686370636 0x20dc27681f30a0e 0xd6c3ca883d0f52)) (q (w 0x9bc226844b0686 0x155418342ed8982 0x20423cac35b0a3e 0x1b744758795142e) (w 0xbdc2ef854b0abe 0x16c42df47958a7a 0x17cc52b8b0b161f 0x2a2c0e38ac10aca))) (q (q (w 0x21a44ac86e306b6 0x199c33484510d82 0x37407080eb0cca 0x16443ca899f0636) (w 0x160c40c88130a7a 0x130417687958afe 0x26bc18e4b0b915a 0x2c4e17185451623)) (q (w 0x2c1c2d182a91615 0x22b434782a90b46 0xaec0b28ab90982 0x2c2e1728b10960f) (w 0x2c462c8853d08f6 0x1a3c5838b159032 0x2ae40b284c1115a 0x2c5e0398392960f)))) (q (q (q (w 0x147c28d824f060d 0x272630b89c89633 0x1f2a581c0791605 0x1dc40b28aff15a2) (w 0x2b465688ab09637 0x2c761c988d3082d 0x1de258fc53909dd 0x13043474af595ea)) (q (w 0x1f2c347c42111ae 0xaec0b282a91572 0x1e563ca844a9643 0xd6c03386cb1021) (w 0x130445687950686 0x2c1c55c868f1642 0xaec0b282a90b46 0x112c19789248f2b))) (q (q (w 0xe0c21948ad932a 0x98c56d88ad124b 0x16ac58d8af90842 0x1a3c0b282bb0f2a) (w 0x7cc2e648ad82ca 0x20dc55cc2ff132b 0x3745888b078f0e 0x10842d58525089e)) (q (w 0x10842d58ad1124a 0x197a568c2850d1e 0x2b444564b1b83e6 0x22b60b282bb0f2a) (w 0x2924568c2cf13a9 0x2c8640987df1032 0xaea591c2cf1491 0x2bd2590c8ad1642))))) (q (q (q (q (w 0x206257acb21115a 0x83a592c7df1492 0x29745924b2783e6 0xb3c18e86690dc6) (w 0xbb2592c58704fa 0x2bd43e582ed962a 0x2c940b288ad1642 0x1e2a3cac8ad0f2a)) (q (w 0x10845388af915fe 0x2c4455d8ab08f17 0x1e1c0738b06915b 0x22b629288ad1563) (w 0x22b2492c4211249 0x16a4154878b0d1e 0x9442ac468f8b4a 0x16a415487ca8f17))) (q (q (w 0xaec0b287950d1e 0x2ac45738778915b 0x169429282ed1563 0xaec0b287950d1e) (w 0x267c41b42ed915a 0x219406e829103e6 0xc6c1aa866308a2 0x176c12882f70ab2)) (q (w 0x15fc55884c110e6 0x1a3c2d2852505da 0x22b415d81650f2a 0xcec206838e82cb) (w 0x10a419642ed80f2 0x1a3e04581808677 0x2b342b28a910dd1 0x20941fd806d0a7a)))) (q (q (q (w 0x1ffc40f87e304de 0xb3c13e48ad82ca 0x1f8c548ca49133f 0x20941548263103e) (w 0x2ac615d81650f9a 0x2aee51d85870501 0x23fe47f855307cd 0x224586830f04a9)) (q (w 0x2cc056881d0686 0x130c04e88ff0726 0x121c4da8ad707d2 0x6bc547846f091e) (w 0xdbc02c80670e42 0xf0c56b48ff8a7a 0x10dc1cc84230672 0x11bc23b84710862))) (q (q (w 0x250a547c81f0fc6 0x16fc434870d0cca 0x2a3c4da8a570b62 0x1e6447f892f0c86) (w 0x14f42c88ab1115a 0xb541678acd0ebe 0x1f8c40f8a4905c6 0x2b9c3bd880d02ca)) (q (w 0x23fe0b288251562 0x299c36189d90ce1 0x1c2432d861d0c6e 0xe642d885bf0e1a) (w 0x9bc4068a8f14a6 0x190c29e85910fc6 0x15342a7881f0f32 0x7cc16a82e30d9e)))))) (q (q (q (q (q (w 0x14f45668a4909da 0xaec47f8525103a 0x2ac4456881f0fc6 0x1dea15dc165104a) (w 0x2494225467181ce 0x151c27b47998842 0xa32456c5910666 0x112a47fc0e705fe)) (q (w 0x10c1a849258686 0x39c17f8188925f 0xbf40fc828a8313 0x250e0fd828e83f3) (w 0xc8c19083770fb5 0x299e25c844a94a7 0x240a4f0c0e713c1 0x8f428e4a8f8ae2))) (q (q (w 0xb7c2e0423d8a36 0x2b5e1ee836a9563 0x11241b44ae78a1a 0x1bea224c05307b6) (w 0x10142734af5913e 0x16a2583c4b515ff 0xcc0f44b0d8bc2 0xffc34287fa962b)) (q (w 0x2c8647085988d0b 0xa6a592cae70bad 0x1240a0429b8092 0x2b842e44b298542) (w 0x2b862ca82df0a7a 0x226e266889b0881 0xa8a595c84f015d 0x4342264b2d8ba6)))) (q (q (q (w 0x2cc657a84d0965f 0x1dc0a24b338b32 0xf742868558966b 0x2ce62008564966f) (w 0x26d259dc0750659 0x40c0a14b3d8802 0x140a59fc0710366 0x134a1a3c54d068e)) (q (w 0x1ad25a0c5631362 0x25342e446b59642 0x4fc0238144929b 0x2d1619e81e89687) (w 0x7a24bac9750b91 0x14225a3c27f1382 0x24428e4b4984f6 0x12742684b4b8a36))) (q (q (w 0x2d3e42e8440969b 0xc1c04d82470155 0x91e210844e8157 0x49613181251395) (w 0x2a2627685911511 0x110a44bc8970a0d 0x46c1234b5190ba 0x2d5627684f896a7)) (q (w 0x66e0c9819b02f5 0x12645abc41b1135 0x21ac2e44b5988e2 0x2d6e23b854312f6) (w 0x16625aec0ef0885 0x2d865458b5f9532 0x2ada5b1c8650de1 0x2d96141827d04ce))))) (q (q (q (q (w 0x1a8c5b3c61d0395 0x2da6191832516ba 0x10c25b5c5e109c1 0x1f7c5b6c46308d2) (w 0xc8419189a696df 0x2dce2c58b6096e3 0x10da5bac58b0b31 0x2dcc3fc4b77867a)) (q (w 0x166c54c84f696f3 0x2dce5b987f49533 0x220619283231101 0x110c42e86f11181) (w 0x2dee192832301ba 0x2df62a983570a35 0xc6a5bfc0770279 0x28c44604b818cda))) (q (q (w 0x2e162c588e69707 0x127407b8a870d45 0x1dcc17f88819102 0x2e1e17f8b80950f) (w 0x2e0a518c2ff1461 0x108443e4b8985fe 0x2dce5b987f89717 0xc7a5c6c4b30bb9)) (q (w 0x6a25c7c0130012 0x10ca5c8c4e707b2 0x2e4e13e8b650b0e 0x2e56190832306f9) (w 0x25c6193832112e1 0x2e665af8b978b1e 0x29ba5cdc5530a45 0x16825cec3270646)))) (q (q (q (w 0x2e565ca8ac7958e 0x2a2a5afcb5f09f5 0x1f743514b9f8d82 0x110c380869c8fbb) (w 0xab416780dd0f5e 0xc8c0a28181027a 0x2a1a5d0c321064a 0x14943f54a87835a)) (q (w 0x246e48d86c89747 0x113a5d2c6510d91 0x1f8c5d3c44d07b6 0x24460d989109753) (w 0x176a5d5c2ad04f9 0x14942d24bad8986 0x108456588c6975f 0x241648284309763))) (q (q (w 0x13ea565cacb0861 0xcf401a81d50b22 0x1f6c56580c7065a 0xc9c190878d0396) (w 0x4c402c869d0d82 0x5b404080ef0c3a 0xc945ae86a30c46 0x51c5d887e30646)) (q (w 0x1d5c3f387f908f6 0x2063ab87f905ca 0x1dc3ed83790e35 0xc84191805900f6) (w 0xde648e87f882db 0x2eac3d7825905d2 0x161c063815f0582 0x1d5c04087391596))))))) (q (q (q (q (q (q (w 0xb7c1bc40818ff2 0x51415687af04b2 0x1fe40a3816d150e 0x1f8c5bc87f5063e) (w 0x2e820b6c7c50842 0x11bc21b802d0062 0x10843f18a8702da 0x1fd418f81470f8a)) (q (w 0x2e9413a416d96f2 0x96416f81dd147a 0x5142c882ad0f5e 0x10c42198171005a) (w 0x1f14193832102da 0xc7c5bc87f50ff2 0x5c613782ae82db 0x1ce4218846f14a1))) (q (q (w 0x10cc19e87db02da 0x1fd43e28b6f0102 0xde63f3831f16f2 0x1faa311c0ef16d1) (w 0xe3c1ab891d973a 0x123c269800907d2 0x1f6c19e843708de 0x1ac409880590c46)) (q (w 0x1a7c42e861d0da2 0x1f8c0778b5d0d46 0x1fbc19183790842 0x5b439c831f064a) (w 0x2dbc5bc87f50102 0x216a0b6c7e70f8a 0x22045d4437986c2 0x31c061814705fe)))) (q (q (q (w 0x5443b989050026 0x1fbc040816d018e 0x2de43fa8b6f0f8a 0x2bf418b40818fce) (w 0x20604087de82db 0xb2e16582c70bb5 0x21ea311c48b0fbd 0x1f8c17f80f71262)) (q (w 0xc8c25b84af0ee6 0x1eba43dc497064a 0x2c3415688819482 0x2de43fa80810ff2) (w 0x29462c88a8a9263 0x16445458b810d91 0x3bc2234a878ff2 0x169257ec3250646))) (q (q (w 0x2e7c34e4b698bc2 0x2a2c4768b9c9703 0x2e065c08b5c9517 0x57c5cfc48b0861) (w 0x1f7c21089e50186 0x2e862f084af0596 0x164419283231701 0x1ce45d087e30ff2)) (q (w 0x2de43fa80811262 0x139a040c7c516de 0x14c2264931836e 0xb240b04b6f8896) (w 0x2c29288d709de 0x2942164cb6f08ce 0x235e34184ef8d82 0xb243ed806d06fa))))) (q (q (q (q (w 0x1fbc19187df0842 0xb263fc80810642 0x2e861b18905001d 0x10845b7844f08ce) (w 0xb2439c810b0fbe 0xc6a164c0810fde 0x10845b74ba985fe 0x19625d8c7df1757)) (q (w 0x2ece17f81870c4e 0x113a5dac0e713c2 0x10843f7810b1742 0x1ce45da8af69743) (w 0x125c0f987df1742 0x39c5d988fe95ef 0x119c0a38af69743 0x16e427b4af79762))) (q (q (w 0x20457b87c48b73 0xf54213800e95ef 0xe4c469844f08a2 0x2c02469c04900a2) (w 0x16942278b6f00a2 0x16925d8c58306ce 0x146c02884510b9e 0x1fac1b38bb10a3e)) (q (w 0xb2604082c915ee 0x2a1a57bc051089d 0x3c2a985dd05ee 0x57c0d884e5091a) (w 0x1784165800b0fde 0x176c0c684e4950f 0x1784543846b08c6 0x176c2aa8310950f)))) (q (q (q (w 0x2a1c0b0846b0bae 0x1784040800b0596 0x18a417f81868103 0x1dcc07b84470d46) (w 0xc941918497096e 0x1f8c3e28081028e 0xfec48940818592 0x149427b87db0d82)) (q (w 0x164429e83270642 0x18a647b888088d7 0x16443148b810e71 0x244e3fc83250646) (w 0x11ac16487e30f8a 0x20604087e70ff2 0xb261be885f16b9 0xab439c885f80da))) (q (q (w 0x2a1e19083250646 0x4c25c0c1b109c9 0x12dc2724bb180d2 0x175c3c585da9767) (w 0x1fe42c88a8a8f17 0x2043f587c51517 0xc941918b5c8103 0x9642c98276976b)) (q (w 0x81e1038056976f 0x162c518ca310b3d 0x2eee2bf8b6e9773 0x2dca158c26f0561) (w 0x96413b40818102 0x2efe21089e4977b 0x1672233c46711e9 0x32247ac61b0df6)))))) (q (q (q (q (q (w 0x32608082670852 0xaf25e0c4250861 0x3c5c74bc38842 0x12d42714b8f8fde) (w 0x2f1e02c813c978b 0x2f2625384ad171d 0x11b25e5c4af0fc5 0x17725e6c4a90b6a)) (q (w 0x29c25e7c3d507ae 0x12243ef4a718842 0x2c325b5cb6b17a3 0x21ec3d74bd3855a) (w 0x1f6a43dcb6b17a6 0x1f7c21b83390396 0x3bc351861d17a2 0x2f2c43d873915fa))) (q (q (w 0xb8c4c5487b892e 0x2de42f087f49317 0x2bf45e884e095fb 0x2de43fa87c510f6) (w 0xc74277866490f7 0x1d5a277c7f905ca 0x2f2427084ef0c46 0x14943ed8a870fc6)) (q (w 0x13be4758b9d0fd6 0x13a257ec1bb055d 0x1d5a311cafd0c46 0x194413a862305ba) (w 0x28f42ca81dd0d92 0xc8427787af04b2 0x2de43fa87c5064e 0x2de43fa85a910f6)))) (q (q (q (w 0x13be5bc87f50b4a 0x188e5bc85a50fe9 0x1dcc498c4b71261 0x196c03389e10e36) (w 0x7cc5ce86d3042a 0x1dca57ec2ad0e72 0x1f14157829311e6 0x2e74369865b0f5e)) (q (w 0x18b45868afd03e6 0x1f145bc87f509de 0x6dc08e844c95fb 0x1c6c5d5842115ca) (w 0x139c1bd83ff0fbe 0x1f8c39c8bc900da 0x1ebc2d48a87055a 0x1fac29287db147a))) (q (q (w 0x1a0435f862315fa 0xc9c190832309de 0x21ec5bc87f50f8a 0x13be5bc87f50bc2) (w 0x2f32311c4830fbd 0x188c04087df0846 0x2a1e2138b6e90f7 0x1faa545ca8b1745)) (q (w 0x8545ce81eb0a46 0x1a2c340863711d6 0x1f6c38d806b06f6 0x101420483d707a6) (w 0xc84191887b171e 0x21ee27783e90f8a 0x1c6c03588d706f5 0x2e3c20284090fb6))))) (q (q (q (q (w 0x235e1f483210646 0x15f42c1862308d9 0x13bc46b808110f6 0x12a45c740818ff2) (w 0x206277808107aa 0x1b04236ca510ff1 0x1ac1bd86238d06 0x1f6c1f483210646)) (q (w 0x204207871b0816 0x2dc43f3408189de 0x24721bdc6870102 0x1b441bd87db0a4a) (w 0x16544b8437b8f8a 0x1ce45da82ba89df 0x2043f387c5055a 0x13bc3d786838b52))) (q (q (w 0x1fac5ce86cd0d82 0xdec34f87c50a4a 0xdec34f868289df 0x1b1c3448a5286f7) (w 0xc841bd87af147a 0x13bc3ed83fb064e 0xdee2d280810fce 0x13be3e28a8b1225)) (q (w 0xfec311c62314a5 0x13bc04087e70fb6 0x1a0e16f89f089df 0x25d443dc46f118d) (w 0x164429e82df0fbe 0x13bc3f180810fce 0x235c3ca87ae91af 0x2043f386290e72)))) (q (q (q (w 0x2a2c27787e306f6 0x1ce21bdc7c50c46 0x1f8c54588f702ca 0xdec1fd87db09de) (w 0x188e3e280810fce 0x141a314c129055d 0x1ebc0f9868311d6 0xc9c19187eb0c46)) (q (w 0x59415746238f8a 0xd6c1c9807d0e72 0x1f6c54585ab0c46 0xfa420083fb0e36) (w 0x2043f387c506f6 0xaf2040c4ef0fc6 0x234c28f41658852 0xdee292835b1632))) (q (q (w 0xe4a040c0810ff1 0x2045b944ef86ae 0x188e03a813c8103 0xa3a341c49d0999) (w 0x7ac10a479581ba 0x234e213844c8f8b 0x1dca46bcac706f9 0x1dca489c7e7093a)) (q (w 0x2476040849d1132 0x2ca24f8c0750285 0x6cc4894a518212 0xbdc18a4913837e) (w 0x1dcc24e844694a7 0xa74150830d01ba 0x2a2e04083250646 0x10bc3d7846f15c1)))))))) (q (q (q (q (q (q (q (w 0x7ac545858704c6 0x1fac42e88eb0a0e 0x1fe4236846b0d7e 0x20419383210646) (w 0x1eba235c7df0b56 0x217421f891d172e 0x166437986f10d82 0xc8c23587f50b1a)) (q (w 0x163c5cc446b864a 0xaac3d7891d8fea 0x2042358a8b854e 0x11ac49087e288d7) (w 0x2c343f3446b8fbe 0x11ae04082ab08d6 0x7545af491d923a 0x1ebc13182a704fe))) (q (q (w 0x11ac3fa858d123a 0x11ae04083270642 0x279248ec02d0281 0x10944824ac78852) (w 0x14941018341063e 0xc8c0f585070fd6 0xc7e2358081064e 0xc94191849d087d)) (q (w 0x174c22687e2864f 0xc343f38773064e 0xc7c47782a3161a 0x11b435f885d11d6) (w 0x2d843fa85ab0b52 0x16442358081123a 0xc7c1538880863f 0x20218fc7f90102)))) (q (q (q (w 0x2dec3f143279516 0x1dce040831f021a 0xdf4489806b0e35 0x1b1c42e8689088a) (w 0x1ebc2ca89710d7e 0x1dcc3fa896d028a 0xb419e87db064e 0x3fc3cf87e3156e)) (q (w 0xc7c06e810d0212 0x204190878d0646 0x1cec0a0431f88d6 0xc7e18f87de864f) (w 0xa920fec62b03f9 0xb7c18b446b861a 0x1c6e03c838e8c57 0x1a523b9c877051d))) (q (q (w 0x205400780090026 0xb3618482cc8fd7 0x114422683670675 0xed422b83988677) (w 0x23be2038a289103 0x1aea489c56d0519 0x1d24004800f0026 0x25c621285f48d77)) (q (w 0x3a163c2c702bd 0xa32514c4050816 0x21940778a8b90ee 0x1c3c13b4afd90ba) (w 0x299e2138a668e1f 0x1142594c2c70345 0x3e453f4b5f821a 0x156253fc8f10bde))))) (q (q (q (q (w 0xd4a129c25307ca 0x17845d743e5878a 0x2dae17f865e96c3 0x4b25b8c6630635) (w 0xaa458648f591ea 0x2dee1fd894a96e7 0x71a5c7c2a90b51 0x164429e81c9137e)) (q (w 0x72652686f2838f 0x28025cbc4970881 0x4ca500c5df092e 0x1b442824b9980ce) (w 0x161c13f4b9d8cae 0x2d8e5b1828e9747 0x1ea25dac2ad0b51 0x17842d341c7838e))) (q (q (w 0x1e3e3c7862e8b4f 0x157211cc4250471 0x231413a47a98a96 0x2f261ea84e8918b) (w 0x112a0b2c10102c9 0xc7c39c4bcb895e 0x4961548124863f 0x220239cc421174d)) (q (w 0x165437f48818a5e 0x8e600882388dff 0x2a3a35ac58b0d69 0x16345904a8f8ad6) (w 0x1fce2c787f29643 0x26aa319c5950c65 0x164454949ab8b22 0x2b962128ae49527)))) (q (q (q (w 0x28f2549c3ad1525 0x3445394a3d89da 0x255439e4a73838e 0x17ac10749558e3a) (w 0x17ae50b81f3048a 0x9402080b90bdd 0x219413c84fb051e 0x18bc31688d50d82)) (q (w 0xa1404082590b2a 0x71c0f981dd09da 0x17ac0f988f1041e 0x285c29881dd04b2) (w 0x78c13c4041838e 0x7d402d821283c7 0x219442e87728bd7 0x2f4620884e88ee7))) (q (q (w 0x2f5620e80e30885 0x14f44ba4bd78692 0xd242814bd987f6 0x2f76077812e97b7) (w 0x4cc09880b91385 0x38c2204bdf838e 0x2f8e57a84d297c3 0x1aae31f86ab0949)) (q (w 0x13da5f2c3490885 0x15d42b583330a7e 0x289c576828e8ad7 0x6ac0d6815e97cf) (w 0x98414741ab8352 0x9042a84be981e6 0x2fb6080813e97d7 0x177a2e5c5cb0b11)))))) (q (q (q (q (q (w 0x25ac3e34bef8aaa 0x40c07e86d697e3 0x25364a68b5497e7 0x25025fac4010e29) (w 0x13924a0c5230a6e 0x9042b14bc99792 0x18ce360863297ef 0x1142050c30f0141)) (q (w 0x1c6a5fcc0470096 0x1284220471b867a 0x19fc1a94bfb81d2 0x103c204800897fb) (w 0x3006074813097ff 0x300e26883ad0999 0x255a0a5c1c70295 0x71c2f24957838e))) (q (q (w 0x60e380008bcb 0x17a22f9c1c70be5 0x71c2f745e9838e 0x23c60e388f08bdf) (w 0x18f2321c1c70c85 0x71c2f6463d838e 0x18e60e386388bdb 0x232210cc1c70431)) (q (w 0x71c07d48c9838e 0x22ee0e388ba81f7 0x183a4e1c1c71385 0x71c55a460f838e) (w 0x1c3e0e3870e956b 0x13120e3c1c714fd 0x19143544a7f88ba 0x2e405d81868c8b)))) (q (q (q (w 0x30161fd87fe8d53 0x2f0c1ad82990a41 0x1cb214cc525112a 0x5fa603c80b07fa) (w 0x3026002802f02c2 0x1b5a605c3fb0ac5 0x20ac0098009001e 0x303e2f98398981b)) (q (w 0x23ac14785770a09 0x304637e86f10cb6 0x304e21481130899 0x63e0bf818f0301) (w 0xe3a60ac1dd04f1 0x28ac39e4c178772 0x31c234815e9457 0x42c5fc813c818f))) (q (q (w 0x2fe6086851688d3 0x11fe31d86a708fd 0x1a4220ac3d30829 0x177a353c49b0932) (w 0x7ac4fd4c1991ba 0x964077828c93f7 0x30760f585229837 0x14dc55989fb121d)) (q (w 0x12c1b449fb8a72 0x307e0ee82169567 0xd4a5c9cb431725 0x852610c6910ce6) (w 0x1982532c59f14ca 0x25ba330c0ff0212 0x151445d4c2383e6 0x309e104829c984b))))) (q (q (q (q (w 0x13e2614c1f30429 0x24ac10b491b9236 0x18dc49c89fa9857 0x27ee2b286e90dc2) (w 0x96410b892b04e9 0x1dca495c59503ba 0xaec3df477381de 0x2ff62f98bfc985b)) (q (w 0x30be147857916b9 0x110249dc93b0889 0x1441834c3181e6 0x177c18687829867) (w 0x14dc29d8497093a 0x98c1538b46986b 0x14ec25785de986f 0x8c427c4c398a6e))) (q (q (w 0x9744ab4c3b845e 0x17cc33f4c3d84b6 0x22ea61fc3cd06a2 0xb943b34c4185c6) (w 0x1e0c25b85de9887 0xc344de4c4585ee 0x31260368216988f 0x83a625c2df107d)) (q (w 0x2fe41884c4d92ae 0x8a411284af1872 0x15457b4c4f9716 0x313e627881495ef) (w 0xdaa36dc6430db5 0x153c45d4c5180aa 0x3156138831c98a7 0x7745aa88ed0081)))) (q (q (q (w 0x14f43c982e705ae 0x315e3df88ed8b26 0x219414880ef0575 0x175a62cc31b0cc6) (w 0x316e29b853b096e 0xaac1568c570fa9 0x14dc5a588330b56 0x20aa62bc83f0a72)) (q (w 0x315e2d28c570bc2 0x125c52b84771609 0x15342ef86431176 0x1b3c5ac82f705fa) (w 0xb8c16a8c5998b2 0xaec52481f301de 0x14b429d82a90faa 0x178441585ab0fde))) (q (q (w 0x20cc2768c570e92 0x14f429c8537047a 0x1efa62bc83f0b4a 0x20fc62b8c5d9482) (w 0x11bc463881498af 0x9ee13d8bda98bf 0x2c125edc5b11175 0x3bc62c4c61892e)) (q (w 0xb544ea87d503e6 0x29243df82cf05c6 0x14b429b853b1482 0x20cc41084ed0fde) (w 0x315c41f853d0a4a 0x22ec0ec8a4c98b3 0x16cc2d88aa10d66 0x21bc26683f707de))))))) (q (q (q (q (q (q (w 0x16443f7852d160a 0x3745a74aa18a7a 0x106427b81410d7e 0x10dc21883310716) (w 0x2a842c8846f102a 0xa2a5a7c53d09da 0x75413f886504ae 0xc6c48d87bf0cc6)) (q (w 0x1f5417b81f311da 0x2d3c24b8c350bbe 0x164429e8c590e92 0x13b429b853b107e) (w 0x315c29288331042 0x2d3e5208c2c91db 0x1e640dc84911495 0xb7c17287bf0ece))) (q (q (w 0x1ca417b8319059e 0x26d424b84010bbe 0x2d3c3a48c5f1542 0x14dc29d883f0a7a) (w 0x20cc26383a5073e 0x23b421c8c570a4a 0x14a429e89fa873f 0xfec62b883f100e)) (q (w 0x7a2248c39f100e 0x292c14181ad1812 0xb3c172846f0ece 0x290452489b50f7e) (w 0x8a410f883f0a7a 0xfec3f7852d074a 0x12443a4839f100e 0x150429f88ba873f)))) (q (q (q (w 0xc6c4ee8c00874b 0x1ca656e831c8923 0x20aa476c5e118b5 0x4fa1cfc39f161a) (w 0x17ea4eec1b5020e 0xaa43ea45fb8662 0x2d3c52087bf15fa 0x198c41f8949092e)) (q (w 0x168c2ec82f70636 0xe7c29b853b18ae 0xc441548c5c9293 0x20fc4a4882b11da) (w 0x168c2ec8229044a 0x14dc29d8c57073e 0x7742ca827491db 0x27ee33288d51293))) (q (q (w 0x1efc6258259062a 0x1d2415582ad0faa 0x14ec2ec82f711da 0x315c1cf85a30a6e) (w 0x96e12d8274873f 0x85a476c0251569 0x43c4ed4a4b83b2 0x134a550c42504d6)) (q (w 0x2b761f98381075e 0xe02375c2610dd5 0x1044271438180da 0x18f40f885e8969f) (w 0x30b620e85e89813 0x18c02d863d1402 0xc046008abd01d2 0x14ec2ef84b70f06))))) (q (q (q (q (w 0x162c3f7852d0a6e 0x1874336839f1076 0x2082296c6fd05ee 0x14b617b852d1872) (w 0x14b43f7c2e30ddd 0x20fc3a485a10b16 0xc6c415839f1076 0x20ec2d086fd0cda)) (q (w 0x115c2df452d873e 0x178c2ec47498b62 0x14b426385370a76 0x295a296c2f7073e) (w 0x280626684d108e2 0x30d607180ed0be5 0x1bf4336852d0635 0x14b61cf883b0b42))) (q (q (w 0x30ba61cc2e30629 0x30be077803d0076 0x150c2df83ad0ab9 0x1be437186f310d2) (w 0x315e01684369897 0x31660f580590429 0x316e29681410542 0x9f44f781bb05e9)) (q (w 0x8a410f8c5b0cc2 0x162c2cd86fd0c6e 0xa9c1cf883b107e 0x1472330c2630a5a) (w 0x30a441989410712 0x8a43d18537043e 0x289a10fc0590a72 0x148c419822983e6)))) (q (q (q (w 0x14dc10f88071566 0x316421c85390746 0x1bc447586fd0c6e 0x20ec41f858b0b36) (w 0x87e33087d5073e 0x1e0c3b382e51085 0x1d9e29681b50376 0x1d9c296821f0279)) (q (w 0x1bf433686610faa 0xe7c41d858b0b36 0x310c2e4421f907e 0x10dc29e846f0916) (w 0x147402983690706 0x14e41d185370a46 0xe8e1cf883b0b16 0x7cc51f8c450521))) (q (q (w 0x14dc29d83a31066 0x205461980dd0872 0x1bf432d8225043e 0x162c2cd86f310d2) (w 0x1f541cf883b107e 0x20fa10fc82b0cc2 0x87e10f87bf1482 0x87c4108c4f0a59)) (q (w 0x15bc282421f9056 0x14dc29d85d8844b 0x19b426385e31196 0xe7c41d85a10dfa) (w 0x21dc3d8421f843e 0x24221cfc49d01ee 0x9142b143a388ee 0x14de07c85e88a5b)))))) (q (q (q (q (q (w 0x14e611f82450a09 0x168229dc66d0629 0x95c56746618fe2 0x1a340ec88f08ecf) (w 0xf402182148f07 0xf1c2b147a386a6 0x3a447a43c7879e 0x13412682088f7f)) (q (w 0x1fc603382168fab 0x1702021c0430425 0x255c4b948078b66 0x77416e8272902b) (w 0xb6c0f082729043 0xa840e78a209057 0x270410f82a704c6 0x20ee153883384c6))) (q (q (w 0x201a41fc0750d2d 0x8c10b484385aa 0xa9c3ec49098036 0xf342ae4a278e9a) (w 0x25c02b43c5878a 0xb6c1688c4c80af 0x96e16b825a9567 0x2b3e17d83010c79)) (q (w 0x16fa04ac2430129 0x6d43a742438ae6 0x10e01e80428b7f 0x110c01f80390425) (w 0x12743c340438086 0xe641d885648427 0x17c1be43b194ae 0x7cc2844c438696)))) (q (q (q (w 0x311608486968a13 0xd4a308c0f30c21 0x59c18b4c4d83e6 0x8ae10f822a989f) (w 0x26b2182c21f0609 0x87c46e49ad843e 0x28e610f8a3891bb 0x1fa2510c21f1441)) (q (w 0x87c00447e9843e 0x3e10f800e8013 0x1f82009c21f0025 0x87c57547e1843e) (w 0x2ba610f8ae895d7 0xd722f3c21f0bcd 0x87c1bd435d843e 0x28a610f8a2886f7))) (q (q (w 0x30625ffc21f17fd 0x3f434b421f843e 0x31665a1813f1833 0x23c262dc0090dd9) (w 0x274c2e44c5d85fa 0x4c35649d3949a 0x4c34b4c5f8012 0x1014514800918c7)) (q (w 0x3c3574c658816 0x175a633c0090026 0x21a44e94c698afa 0x274e29e85990de6) (w 0x316e009800f18b5 0x6a2635c30f0455 0x2ca6081809f1652 0x318e004800f18c5))))) (q (q (q (q (w 0x31b616882db11e1 0x31be0e881cd04fd 0xe9a638c2530351 0x2fba639c4050816) (w 0x152c2ee4bef861e 0x237c2df876098eb 0x6b40d987128b7f 0x1d3c0dc871491bf)) (q (w 0x14f427e4c7791be 0x15641d081aa98f3 0xc3c4d641ab84a6 0x311662287d898f7) (w 0xb6c0f0c1e104e9 0x317e0078c5e98fb 0x69a63fc9b10ac5 0x2340bc425384a6))) (q (q (w 0x10242078758811b 0x8ac4c182cc9903 0x225e44b8b5c859b 0x1d62641c0ef0259) (w 0xf440a54c858976 0xf461a184468297 0x1ba2643c30f0bbd 0xd344994c898cda)) (q (w 0x3092645c49b07de 0x3f43764c258a86 0x12142468012991b 0x3246644831a991f) (w 0x157a649c49d1135 0x4c264ac5650792 0x177a034c0691392 0x2b7c09849c98aae)))) (q (q (q (w 0x325e343837e95bf 0x1d6248eca1b1239 0x32123acc4a90966 0x40c60c4c858986) (w 0xe541e9836c9833 0x228418e4c998722 0x26e409648a189a6 0x27364e6832a9373)) (q (w 0x211264dc3df071d 0x134a382c3fb0e0a 0x16456948458802 0x2e0625b8b8095a7) (w 0x303a318c30d0c61 0x158a64ec34f069a 0x17fc18a4c9f8802 0x328e04e80b29943))) (q (q (w 0x4b262ec2f918b9 0x212410b4ca581d2 0x329e0358a0a9093 0x302a4d0c06b1341) (w 0x93c1514ca98dc6 0x32b632d89e29957 0x147a657c0750fed 0x2e741474cb180a2)) (q (w 0x1a4a5cec56d0ad2 0x32ce0098009001e 0x32ba5c8c4b51721 0xc246354caf80f6) (w 0x31ae15585a88613 0x2d5265ac4070159 0x12d427049f393e6 0xfc42684cb7880a)))))))))) (q (q (q (q (w 0x32ee0338ac49973 0x194a65ec5ef18d9 0x28ba329c2fd03da 0x16c0984a2f8556) (w 0x27e450f8142997f 0x12ec6334cc18372 0x330e0dd84e898cf 0x20c2394c06d0e51)) (q (w 0x14c42998a5d04f6 0x14ce57e861284f7 0x24244c6c98d149d 0x7f45674cc58036) (w 0x314a0fec2ff0602 0x31c43814c538a9a 0xc72638c30d020a 0x9c455948a39146))) (q (q (w 0x331e2a988729567 0x852664c637121d 0x130c050405f80be 0x332e0df8b4e8143) (w 0x2fea5dec58f1779 0xc8c5fe4bfb8836 0x33362c683ba97fb 0x31e263ec59518f9)) (q (w 0x26b41664c798b22 0x2ac62c98ab0859b 0xc121ddc5910775 0xc8c610430598de) (w 0x2ca60058b289843 0xe92612c52f1849 0xc8c64e43a58a5e 0x314e2988c52993b)))) (q (q (w 0x2c9a481c58b1205 0xc841d84ccf83ba 0x274e2c689d28763 0x2ca2559c9091565) (w 0x3a46494b298742 0x2f662c88bd89927 0x2f721d8ca5d0761 0x6d45834cd180da)) (w 0x160f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(32,13208332659427186745388),(33,12618906059741294002183),(43,59847953106111429574983815),(47,162732620169223),(52,328796859336409105),(64,1491011),(70,6936754982421794078853),(72,1121523314164293729),(74,9961593115210722435078),(80,932341340871843994),(81,131401304367238),(85,450660652856521586483122995334),(98,860288696045682844),(99,116010960257179),(100,968373436022988947),(125,212945636025492529259076435972),(140,968390480399360030),(143,963857191877664901),(144,963870386419859607),(146,1121500773102297223),(165,18445188565120529758305334745335291919),(167,1270082716897075218),(171,9224371956933029240979),(178,1040449724912705683),(182,279256165937201174),(184,101717040627765),(190,8117553784115428581533),(196,10551960978765486694414),(199,8228238752157246136460),(203,1126021966526472382),(205,8228238736214193266828),(206,552174456161016907438387986568),(213,39715351877986009869311789911239737490),(227,421967749017640905964235237204143015870468),(228,1697925786243924004),(229,153936527040534),(240,11363716799950764785709),(241,11363716796102272516101),(243,12081004709),(244,11544076420),(252,1396172513025081391),(254,32040297639329678275895302),(258,12819161239),(259,569512266614744402236087009415),(260,126455515504774),(262,154483934134280),(265,711636917355798615),(268,1806001728584532012),(271,9224444015624163000482),(274,1612356293946564646),(276,1612345297286537271),(277,102266259734690),(281,15385070979221891088396),(284,959377233898021011),(286,1121527164670107874),(289,14020088509751603462195),(291,118211795796118),(297,72241804224151581202047130),(301,11363757363134139375652),(310,837769598330101906),(313,1387141674136010772),(317,126451018555465),(329,1396146124611698719),(330,4279923881266418958372),(332,75264413961639477590433975),(333,1044962122310688903),(344,136351858475061),(349,99512312578073),(350,1040449725517078678),(355,981889732597473426),(356,215426352508498191853126098952),(357,140752388055195),(358,6678505075586893078685),(364,14020088509750529450013),(373,1603345246266236933),(374,923348437818286213),(377,103915929829531),(385,14757679017633627095070),(386,828762948898119830),(387,100067236438150),(388,105014904504479),(393,279256165802868756),(396,68725651259452),(399,548888),(403,828761849185116310),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(411,1459208065542299652),(413,8523395679379461947524),(416,112163609419908),(419,1612345298024783945),(424,12027664488512367419398),(425,12027736546106405347334),(430,65894390187793823386845316),(436,963883583378350214),(437,1035941177416278150),(438,1035945575865442438),(444,127008023134415),(445,9187519004480523280566),(448,1477224663142137881),(460,15053020595190753755202),(463,12618969115633971027999),(465,1585335794821341201),(466,4021795574920528740398),(467,119860593524899),(472,15054200542142220845125),(477,208915598884956),(482,202317387915335),(483,24696840271),(488,12618469214426065682454),(498,12027736547755672788998),(522,941364485729869968),(548,122608969900183),(553,999917328869679127),(556,1013428127752511638),(557,126035018123768025208995866),(563,1153045214363123867),(564,999917325514907783),(565,824256599485046934),(566,2916419),(575,262472305979671133941301526556),(584,391847254522273800),(631,8560329696078257004680),(644,1612349146650951735),(648,576949881706115761722038304918),(651,122060220833942),(662,202315508736047),(665,10367493555622657843225),(667,119989097627488584571437060),(668,1612345298024652847),(669,29058646076),(680,1648378493358686254),(684,131407076245678),(693,195718640410697),(701,15532708012996233412658),(723,136904768757944),(732,107599010185726956354961469),(735,725163659088871452),(739,940942028867043206283848548388),(741,1157556511042060466),(742,34088551759894),(754,1751936540138848260),(755,6789217068525882196125),(756,1787965337157812228),(757,1333122116966621191),(758,1751958533056086060),(759,1823994134176776196),(760,53332488618046),(761,1842008532686258180),(762,945855437886111891),(763,126035128903311657187844116),(764,62870046267194771252543621),(765,14294949957),(766,1153058409375260853),(767,21542830160),(768,1261037034399662085),(769,3350793),(770,3350797),(771,3318031),(773,3547409),(775,19949194611137382822494212),(776,1396163717401862163),(779,3449113),(781,3514649),(782,3547417),(784,3514653),(785,905311496300576903),(786,3383583),(787,3514655),(788,101717040857113),(789,175930249560117),(792,1121496924475875481),(793,1878170376652365844),(795,3547433),(796,1769972931565568044),(797,14352044320389790793794),(798,1783483730447679532),(799,14499618272979467206722),(800,279256165937225766),(801,1842030525603495980),(802,12876304794493026664514),(804,136904768413849),(805,37783433305389451108917273),(808,3547445),(809,3691421743),(813,3547447),(814,67102393472023290447011975),(815,4161060872),(816,8120680508),(822,3547457),(823,3252549),(824,7895918079571503816727),(825,3252551),(826,3318085),(829,3318087),(830,3318111),(833,1585320401323089951),(834,562990090159267848),(835,3481929),(836,3514697),(838,14942340130748496445506),(839,8117490733720645378193),(840,14610298737421724516418),(841,900800198816596040),(842,116558031536260),(843,80273342496892),(845,8117414157133750182035),(848,2810167),(850,963850593599782998),(851,119687567288493311217205314),(852,10551960982613777358867),(853,262472306053458110236139733022),(854,819735405523927094),(855,1035908187637710950),(858,23690453113),(860,130856582103199),(861,981897982155882520),(864,3416421),(865,3449189),(866,3481957),(869,56629546901512),(871,495455339551670310),(872,3481959),(875,1008886589873487968),(877,1652879341253935148),(881,3481969),(882,59378527404049),(885,124826092403235885767122963),(886,810728206269186100),(887,8121122876),(890,544999333834596369),(891,391843407708020765),(895,195720318058549),(896,229252738285621),(897,1126030763625996447),(898,31133418946815949248544841),(899,10469482549),(903,419247152002633912475140212974032112369668),(909,7859249834636969386117),(910,109960826658825),(916,40136201150484),(924,118211795869846),(925,101167217918089),(932,14020088509751603486811),(940,1117016417612955768),(947,855784544581083175),(953,15237433991081509568537),(954,711649014467035166),(961,262470492037476332793191841829),(965,1153058958997176526),(967,1337632868252008484),(968,1445685719036272648),(969,8389099573),(970,1396198901304148006),(972,1049460773398159561),(975,7268841412844082880644),(977,12028610257628657418311),(978,1040453574143418569),(980,202326179414096),(984,1396163716932059167),(991,4464634531225322856468),(994,19865591816),(995,208915598884924),(1002,15436406927),(1006,1544768760739938326),(1008,123710025072775),(1010,138001058799772),(1012,6789226075725002719382),(1013,119860996194508),(1014,14295908421),(1015,68727597858861),(1016,162730137034769),(1017,8120606749),(1019,1116972980930379896),(1021,202318528716817),(1027,14020088509751603200059),(1034,6003855717101498032639014303055876),(1040,169328347684884),(1045,169328347815956),(1049,828762948898070678),(1053,100617461899414),(1055,7416280248647771259004),(1057,1711436585663037499),(1058,193520556802065),(1059,69520245219352135872159897),(1060,23689723912),(1061,2892057),(1062,828761848849604741),(1063,1008921229187940551),(1064,14765695045),(1065,3023205),(1066,3468379737509561810952),(1067,3579060201952221798408),(1068,12618009843414641926169),(1069,118211594543302),(1070,3383639),(1071,26297162171447533185196057),(1072,31133308234815862963617800),(1073,108210298300744259275636758),(1074,3383607),(1075,2287643984011888607240),(1076,3416445),(1077,3121505),(1078,309521886338974382107604516944),(1079,37783433390988083753369692),(1080,1396149973036711983),(1081,140753462083795),(1082,66498963579883554308505740),(1083,1540282755446104086),(1084,1396149973036736534),(1085,14430150749),(1086,118211594150041),(1087,954847243776589854),(1088,15053034108739421585474),(1089,1013428127551529110),(1090,117112082866309),(1091,138003005120645),(1092,4612235521360850026576),(1093,37783433390989184003178576),(1094,93091568025196665124397081),(1095,196819964190790),(1096,3121473),(1097,2892087),(1098,136904701452472),(1099,255045269985471697525504524313),(1100,100617461948569),(1101,3579091739247999860758),(1102,3579091739247999860806),(1103,3514721),(1104,53332488618044),(1105,53332622835772),(1106,4026966036),(1107,7674552683927042113669),(1108,120960574922953),(1109,1013428127148458119),(1110,1603350193397932105),(1111,2810177),(1112,2629943),(1113,153933305790481),(1114,11363739315200122454036),(1115,23958749264),(1116,226505905651792),(1117,262470492037476332793191841836),(1118,103366442524819),(1119,7933005284632488460420),(1120,3080313),(1121,3088693),(1122,4464634516383392481316),(1123,14765711573),(1124,983027757818548728225922727940),(1125,2621631),(1126,716158662683574408),(1127,14020088509750529458227),(1128,2891838),(1129,122060489285782),(1130,3416373),(1131,544975691784421384),(1132,117111747322013),(1133,25233924149),(1134,105015642783906),(1135,725166961448943632),(1136,3449209),(1137,122407650373614628820762655),(1138,544999330613223455),(1139,8121122878),(1140,1013396238090027144),(1141,3383655),(1142,20856405592772658254225414),(1143,71939277553794800009076881),(1144,1819512527466643500),(1145,1153045213624918169),(1146,544999328264142868),(1147,136904768397465),(1148,21475860533),(1149,689133764974657566),(1150,85838345315539249942134796),(1151,1396146124410314777),(1152,20871364668),(1153,563017031751532604),(1154,14295908557),(1155,3557007385),(1156,19864395781),(1157,40134724755476),(1158,1017935026519163058),(1159,162732620169241),(1160,905310946544763025),(1161,1396180210076278806),(1162,3407932),(1163,3121212),(1164,1121498015665127448),(1165,522476936979857444),(1166,64684800195310100008870021),(1167,32987026735112),(1168,14430150852),(1169,1121512867863363608),(1170,122060220809287),(1171,1612349146651058246),(1172,8117414164280642871441),(1173,32989040254984),(1174,98966516506685),(1175,12027664488512367419431),(1176,1153045213624918161),(1177,3579091736498750930966),(1178,124259512524978),(1179,101716906410039),(1180,3449161),(1181,103372382021048819971047446),(1182,137454927200319),(1183,93700975464149376611794982),(1184,69823804902881143901438114),(1185,11437445226701466550279),(1186,24697086032),(1187,202318528913481),(1188,169328817643570),(1189,3579082725450735730696),(1190,37783211994027653104893988),(1191,21475860509),(1192,1441237652867096600),(1193,3579091732649990471688),(1194,109961364504585),(1195,262474420603587145679784525828),(1196,3449129),(1197,486442088486084625),(1198,24763482148),(1199,136904768413877),(1200,15385147574505182036028),(1201,37783433390982036103757884),(1202,11363716799950899028004),(1203,15385147574505182167100),(1204,11990861078954968186946),(1205,1603349095094517796),(1206,136901480063140),(1207,1396149973036736550),(1208,959366236768223379),(1209,19864657958),(1210,37783211994024354570174524),(1211,436900847075967036),(1212,4279923881266418958356),(1213,193520556802121),(1214,180871340670984),(1215,1013428127752904902),(1216,103366442541237),(1217,138000387637410),(1218,11843372712352948256828),(1219,138001058799780),(1220,26297162157928486757777430),(1221,1711436586065756205),(1222,1337622420542488584),(1223,360328107061985288),(1224,436889300727283720),(1225,123709756727494),(1226,56629010030614),(1227,7859263343234412232836),(1228,7047484999105744412680),(1229,193520556818449),(1230,1477220814650114073),(1231,101167217918013),(1232,1477234008990990353),(1233,1477234008990990361),(1234,3579082725450735714312),(1235,1477234008990990404),(1236,14020088509751603462227),(1237,14021128846213328175164),(1238,851279847053607069),(1239,11843372709053876371516),(1240,3023201),(1241,23690313808),(1242,59380138213456),(1243,990912328638914717),(1244,169876224393236),(1245,169876224376840),(1246,1153058958661370015),(1247,2924841),(1248,101167217918125),(1249,2804229396311583113222),(1250,436889300727177236),(1251,109960827248721),(1252,1126021966526398639),(1253,1121500773102297238),(1254,60150848751903525773131908),(1255,3481897),(1256,163279154626568),(1257,828761845628084316),(1258,136901815623861),(1259,130854635397215),(1260,153935319080967),(1261,7748434239113395355795),(1262,1013428126007681177),(1263,34086538362900),(1264,1396146123605008409),(1265,1396220891536605206),(1266,123709488251030),(1267,1396146124611698710),(1268,14295908445),(1269,103374594950228148538884118),(1270,1540278906014556182),(1271,6789217068524942598277),(1272,7416419867933875028103),(1273,522478037163106340),(1274,1612356293946564678),(1275,9445746393866908729503),(1276,905324690909896837),(1277,176475643224114),(1278,1040455766186188839),(1279,8523251547150365376687),(1280,123323420671528301392281666),(1281,36574286151890077655572502),(1282,1612398074918617126),(1283,846777897163235461),(1284,14228070517),(1285,1477220814515478536),(1286,123709488152726),(1287,8523224525002509566087),(1288,103915594285212),(1289,140754266480703),(1290,154487894032464),(1291,196819964190775),(1292,8560329696077853819015),(1293,963870386419851397),(1294,137453853196399),(1295,6752319063033396625460),(1296,6789226077374270161046),(1297,8117414159882596360325),(1298,196819494158374),(1299,833265445187797016),(1300,1013429776953188487),(1301,900803498022150168),(1302,117112082342021),(1303,1121496923267915929),(1304,66528238559263),(1305,100066027610166),(1306,109961632350269),(1307,11438134369258574372886),(1308,9445732860525622345887),(1309,1351821),(1310,195719982514229),(1311,1396163716931960863),(1312,1024053),(1313,118211593429015),(1314,2621629),(1315,1747438441694011396),(1316,563008234047684668),(1317,19864592392),(1318,1878069771338743844),(1319,1477234008990973960),(1320,828762948696744071),(1321,21476401212),(1322,24698019948),(1323,15053020599039849799746),(1324,1261023840260128773),(1325,1950093276958892040),(1326,3014763),(1327,3023129),(1328,968373436358566035),(1329,1396149973036507155),(1330,66528238419976),(1331,14698602694),(1332,1711436585662906427),(1333,112163609419941),(1334,118211594469535),(1335,1612345298024710199),(1336,118211795869897),(1337,14942159953224739758086),(1338,202315508785189),(1339,13578280981662238580744),(1340,1878064823536468036),(1341,3088444),(1342,991292),(1343,8265145769249180598430),(1344,62871559003799854209179781),(1345,193520556802125),(1346,15385147571206110281796),(1347,122060489285767),(1348,195721459195972),(1349,103374594981762692249214998),(1350,208914994782268),(1351,563016480049487932),(1352,55617266225337085157187650),(1353,1711563579859804237),(1354,66498779337645890406187165),(1355,13135041162658337095778),(1356,544999333834801220),(1357,3088665),(1358,544999328264142856),(1359,122609975918622),(1360,959367336615452819),(1361,1459210814321369092),(1362,1603345246266908740),(1363,1603345245260062756),(1364,2302073),(1365,105015642390558),(1366,120960709206212),(1367,1603406269699162148),(1368,1711436586065690677),(1369,732892543591491460711646928914),(1370,19949194611138482535448580),(1371,108312969494662),(1372,56628540071958),(1373,116011094679693),(1374,175930249535519),(1375,1126036261318672574),(1376,19864428549),(1377,25300336648),(1378,19792887185416),(1379,123709487759507),(1380,11437229051169768464409),(1381,1008926177594327196),(1382,563008234047684637),(1383,1783483730783207455),(1384,136901480063037),(1385,1044945627756765193),(1386,140754267521087),(1387,1076486768202145926),(1388,130857119236286),(1389,968389382095954055),(1390,12987985061900783788040),(1391,2951807851951399550984),(1392,563003835665645621),(1393,117112082858116),(1394,14295826579),(1395,1076488417469587590),(1396,981897982156275909),(1397,981901830849675464),(1398,2941239),(1399,4612235521360849780796),(1400,1337632867580674084),(1401,122609976639518),(1402,3088737),(1403,118211594215559),(1404,118211795820677),(1405,20892398829576),(1406,15237433991081979469849),(1407,9445746397715132653728),(1408,9482671416008819392678),(1409,1044947826981871749),(1410,486442092378947664),(1411,9445746389468392448153),(1412,12148039741),(1413,563013732344234013),(1414,16711950520),(1415,14020088509751603462235),(1416,8389402653),(1417,68727262117933),(1418,13221855397),(1419,8560226109437932347527),(1420,8560329705973257519238),(1421,56629010030600),(1422,70125962606845551457730696),(1423,1884387),(1424,3448953),(1425,851249056164094018),(1426,77380476876833894348415110),(1427,162734633574436),(1428,67103020661321796974485639),(1429,4543764891207636187702396808429704),(1430,9482630857770965188758),(1431,999917328870596761),(1432,207264452165712),(1433,544999333096570960),(1434,828750302635237509),(1435,131407277514926),(1436,202317388062737),(1437,63778253305456582278062212),(1438,59380138213393),(1439,828749752879423623),(1440,60479649841232),(1441,101165808427143),(1442,959377234770362533),(1443,101167217918084),(1444,1661888742552027174),(1445,9187550532977523703905),(1446,1585320400987488287),(1447,8302034753246343725201),(1448,1860034480363323414),(1449,968391031162069127),(1450,1603345246266908708),(1451,3579091739248268337174),(1452,563003285842878486),(1453,4612208489315644809276),(1454,12617964804669589348377),(1455,999917328065290393),(1456,136904701649097),(1457,1697887299444195350),(1458,887312493034512518),(1459,238049166565398),(1460,16712007905),(1461,30239120154632),(1462,14698586267),(1463,122060220809351),(1464,3375166),(1465,136904298651829),(1466,25233956985),(1467,120960574890117),(1468,991299),(1469,436899746289336328),(1470,1044962122311262409),(1471,720660063086321797),(1472,1153045214430224541),(1473,991294),(1474,8389599294),(1475,29058588703),(1476,8120623135),(1477,118211795476633),(1478,1153052361591742654),(1479,140754199961781),(1480,77379554422519023688474774),(1481,7859159753297432412313),(1482,66525352976392),(1483,1540353673946349590),(1484,153933305774097),(1485,1040455772629680294),(1486,4317033565835585962006),(1487,123709354033309),(1488,3468235611326772363289),(1489,116010826244260),(1490,2924853),(1491,118211594543254),(1492,21475287071),(1493,122060220833927),(1494,1153058957453410463),(1495,140754200355017),(1496,1261048029516054545),(1497,1153045214430232735),(1498,140754199945369),(1499,11363757332347545362452),(1500,68727597359135),(1501,138003609215111),(1502,11363739317949035880468),(1503,123709488275606),(1504,14765695123),(1505,1040449725718405270),(1506,8302025739450421870751),(1507,87971199107081),(1508,1153045214430617760),(1509,123709488251078),(1510,1013430877135978650),(1511,140751515803838),(1512,9445746396615218036881),(1513,136904298635417),(1514,1540278906014343187),(1515,12618036865012607426579),(1516,563003285909872700),(1517,2535605765745535260714062871642156),(1518,10330568524683177787400),(1519,84627611602420354080899078),(1520,12617996332616565071891),(1521,207264452149328),(1522,12618036865013211799574),(1523,31133049917338539434229782),(1524,1396163716931960851),(1525,1648378493358686247),(1526,968375085693083795),(1527,1126026915335233695),(1528,114861087508183985141809188),(1529,8264857501485405077600),(1530,711647912471961630),(1531,202315508604967),(1532,999917329071923353),(1533,1540281106178498585),(1534,30830486416546749686530052),(1535,1013429776952729733),(1536,1261055726500126728),(1537,193520556818509),(1538,963880277930328145),(1539,900799098633592913),(1540,2150098843603716468584701136879620),(1541,202317522280521),(1542,1008926177124515936),(1543,262470492037476332790507159556),(1544,13909340484164552802326),(1545,122060220588179),(1546,1387172460461703188),(1547,8154384229017440518280),(1548,716156463525953660),(1549,11437373172956055117849),(1550,1071983720075411495),(1551,19864657928),(1552,262474119257666047147497807878),(1553,1396172513494884405),(1554,37782953658532082238308398),(1555,69520245219352135872135302),(1556,162734633574408),(1557,20736933896),(1558,14647106653327127003140),(1559,103374594950219900188172295),(1560,12617996332616565317651),(1561,100067236438167),(1562,15089828501747556081668),(1563,100617461899396),(1564,175930249560109),(1565,1603345245595476013),(1566,262474420603564631530274086916),(1567,274848683283127074027672223748),(1568,2535563670948496279326199804018734),(1569,1477228511432835079),(1570,5645383810372063952950),(1571,1153058958661312671),(1572,162732620152857),(1573,13909408048608418054221),(1574,98530332314965985953374214),(1575,1441203012210237461),(1576,1035941177416278183),(1577,33551491928950896100589612),(1578,175925417517077),(1579,120960574365829),(1580,6789122482486937419900),(1581,981897982156111924),(1582,1819512527802261548),(1583,981897982156128310),(1584,1004362097041834064),(1585,119860593524860),(1586,1013429776953188476),(1587,8486506689886686535782),(1588,140753462124766),(1589,140754199961753),(1590,1819512527668027438),(1591,12349513891),(1592,75566350228087963141791897),(1593,1013429776953188515),(1594,140752388079727),(1595,725163654659670032),(1596,195721458909220),(1597,7047507516003296993437),(1598,169328347856941),(1599,23690330192),(1600,9150598490336890331256),(1601,1261055728110739476),(1602,1117015316825890936),(1603,1126030763625930911),(1604,3023169),(1605,463924093772226582),(1606,54407528636407517608443956),(1607,1013431426018943123),(1608,3022910),(1609,3579082729299630088217),(1610,24696946767),(1611,1914073826997092360),(1612,70126184003803232857030790),(1613,7674777890300112265352),(1614,262474421489161483201370275844),(1615,202317522280465),(1616,59378997116988),(1617,62871780364728738858016904),(1618,1261055726500126740),(1619,180324806459409),(1620,233653603672137),(1621,8818399452329718177942),(1622,1950163645703176214),(1623,9150490368207477612664),(1624,8560329705973257265287),(1625,981897982156275784),(1626,62569327476830355533693064),(1627,9445746396615621025951),(1628,1585320401457242129),(1629,19792887185425),(1630,262463237855265752722788368388),(1631,153933305790471),(1632,4077219947583440557539644436185140),(1633,9445746396615687774361),(1634,436889300592926725),(1635,1153048513099751631),(1636,238049166671897),(1637,8302034753246343667857),(1638,1711436586065797212),(1639,162734633574453),(1640,10330568534580795744276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa92667c9cf199d 0x2bb42834cd38b02 0x130c2a988ee99ab 0x1b6e36d855099af) (w 0x69266cc2fd0c85 0x12cc57f4cdb82aa 0x225c2bb898899bb 0x263410b489781de)) (q (w 0x17c620085f0931b 0x2726261830f1391 0x32d2457c8af0635 0x30bc0984cb5813a) (w 0x219442e8617185f 0x134a66fc6630cce 0x10145e248939126 0x2a6e54d812c978b))) (q (q (w 0x9e2646c1031919 0x26e612e80e31372 0x18ca4edc42513b5 0x774562463391aa) (w 0x338e03687fc99c3 0x15a63fcc7f09a1 0x80c1af811500e6 0x212e425812c99cb)) (q (w 0x339e24e80e909a2 0x1b4554caa90265 0x33ae44f868299d3 0x2ff2676c0850301) (w 0x6a2677c4430796 0x8641814cf1813a 0xc0e64b86188433 0x325e16982e111e1)))) (q (q (q (w 0x232420d856b0d21 0xedc1a0456b8882 0x33ce20487ea9193 0x305267ac2db0639) (w 0x22544004c158b2a 0x4c196843499ef 0xe9c007800915d2 0x16841fd8b3099f3)) (q (w 0x32fe0768cbe9663 0x85a0e3c1d7038d 0x273c33581d798aa 0x315609886190c36) (w 0x109421183a70655 0xd5c1af833d0672 0x14941c983950862 0xa6c0e7832c99f7))) (q (q (w 0xe142c184250a3e 0x33ec2188437005a 0x2d9c37e43858a4a 0x9640e34cfb8b42) (w 0xc720e3c2850102 0x8fc65e4cfd98da 0x31560368c5499ff 0x75e336863703ad)) (q (w 0x1af44d1843d09a1 0xfec62a81d70d16 0x2d9c35e49a380da 0x131262ac4d116cf) (w 0x25ea680c39b073a 0x2b2681c5a115ea 0x1102682c031005a 0x183406c4d078836))))) (q (q (q (q (w 0x30c206cc31f0bca 0x9466245e5883a 0x228e1fd88a2804b 0x138a618c3e90ac9) (w 0x2ffc67c85f907c6 0x108c21b833f0062 0x25c0564cc58862 0xedc1eb800e815b)) (q (w 0x3426428870099f3 0x1d9e4a4876712e5 0x102685c2591291 0x7a4140404191d6) (w 0x9cc12e89c29a1b 0x333e66786569387 0x9640f98b6311b5 0x21745454b6381de))) (q (q (w 0x167c37e86f10cb6 0x2e74608859e9517 0x304607788b2973b 0xe7e432885d073d) (w 0x74c1d384230b11 0x2ec5d04d0f83a2 0x8741884ba184c2 0xc0c0994d118436)) (q (w 0x25f64be837e8607 0x2624147857519a9 0x225e44b85790aeb 0x30024c4c3310dfd) (w 0x34c5de4cd580da 0x5340a48c0e977b 0x53607788968293 0x138244bc1f30692)))) (q (q (q (w 0x225c4044c0f880a 0x345620584e09a27 0x345e57e86131801 0x34660f98ccf051d) (w 0x329268dc955042d 0x139a299c2ff0a66 0x130c6334d1d8966 0x325e64b831c98cf)) (q (w 0xc6a68fc47909a5 0x348e64b8d2185fa 0x10c409e84251675 0x3f41944b3b96ee) (w 0x2ddc59d84370206 0x349635886829677 0x1ac4a54d27873e 0x34ae1cf86b09a53))) (q (q (w 0xc8e1918325087d 0x862192c23704a9 0x37414f4d2d848a 0xfdc68f4d2f84ae) (w 0x2a5455d81809a3f 0x120632284809577 0x7744a489c30e01 0xe541ab85268c8b)) (q (w 0x18c61a49c3871e 0x29660318a589a63 0x223a300c0630c01 0x110a699c54d069a) (w 0x34d661a85f3083a 0x133269bc2e10639 0x278a69cc49908e6 0x1a3469149e383d6)))))) (q (q (q (q (q (w 0x34f61a2856a9a77 0x168229bc0f30a6d 0x101c2774af595ea 0x34fe3468cfc89df) (w 0x350606a80cd0be5 0x1bc2651c4071945 0x241964d43873e 0x26de21189b69a8b)) (q (w 0x250a6a3c0d311e9 0x317431e85ef0a6e 0x7ac502494385f2 0x10745f04a05871e) (w 0x4b45398c9697c3 0x2d3e0de8b4e992f 0x1112617cc2f192d 0x18dc4b94d3d9a7a))) (q (q (w 0x1b4e11481f30da6 0x27126a4c8b716a9 0xd3c42a49a39346 0x34ea6a5c0ed00b6) (w 0x21242684d4d8cd6 0x34ac5a6484980d6 0x21261fe88489a57 0x1b8c34389cf14ed)) (q (w 0x3bc098861914ef 0x27ec18e4d4f80da 0x1c0448a49fb85ba 0x16b414b85da9aa3) (w 0x173c5d745ad895e 0x112a14cc7a50532 0x2ac43de4d538842 0x355e00e820e9aab)))) (q (q (q (w 0x309452b83c7099d 0x1ef4094831f0c86 0x356417e88709ab3 0x172453485730b62) (w 0x21a4371889f0b86 0x1994334866b10ca 0x1644589831d0cc6 0x4a448c82e508f6)) (q (w 0x17843dc4871855a 0xab43a987c310e2 0x30260f68c0890e3 0x2f626acc10d0549) (w 0xf142b54bd988f6 0x24cc360885d0dc6 0x5c35986b10d6e 0x1de434a8b4d093a))) (q (q (w 0x374082810901fe 0xfec29e87df1026 0x124617f8490878b 0x15822b5c53d0abd) (w 0x114c1bf45619912 0x1bec30e86890262 0x15415244538dfa 0x35761aa844a9ab7)) (q (w 0x2a926afc4ad181d 0x12b46ae4d618d82 0x358e0b480a89abb 0x47257fc4ad15fd) (w 0x15b41214d658006 0x17142b385c88487 0x177c1eb84128b8b 0x26de24389b69acf))))) (q (q (q (q (w 0x35a608d81130651 0x4b25dec2e91779 0x5326b5c1310036 0x17ca0fdc1fb069e) (w 0x219430b8a631ad6 0x124a1a7c6630cce 0x117e21b843308be 0x35b638b807d0f65)) (q (w 0xb1a0f0c2e703c1 0xb1e27284670916 0xbd2233c5871209 0xe626b7c1750582) (w 0x161c2254d7188e2 0xcac196844a9ae7 0x35de59086669aeb 0x166a6bcc2ff0cc1))) (q (q (w 0x199c43288e11226 0xaac5864d7b8cc6 0x272c4e088dc9afb 0xaac3cb880d021a) (w 0x2bc38f49cb84c6 0x352412683e90802 0x149440888470412 0x164429e83c50ffa)) (q (w 0xa7434a802f0056 0x288446e881901fe 0x272c6be880f0f2e 0x75452889c111ee) (w 0xf1613182ab04fe 0x1ed4423ca411031 0x302a1e2c3c51397 0x14a42fe4a219692)))) (q (q (q (w 0x17841b788470f6a 0x27044c14b4989fe 0xa740ff850f0bb2 0x17842fe82a904c6) (w 0x1ed413182a91332 0xf1439f8797108e 0x1cfc5a4881100da 0x2b443da41ff878a)) (q (w 0x204c3ef8a411492 0x268a2fec80f1032 0x7fc2fe49998692 0x4c406e830483ff) (w 0x162c16f88c4860b 0x12f425c8c5a8bfb 0x2b4624283a6918b 0x1bb25a4ca410f55))) (q (q (w 0x2d243764d7d9482 0x340038c6f1693 0xab45a44d7f8022 0x4439987a71afe) (w 0x24ca399c00d000e 0x2b423d3c34907f6 0xa043c44ad1891a 0x7445a4c2cf05be)) (q (w 0x162c3774d7f839a 0xe9a6bfc7ab1afe 0x343a1d3c4e50772 0x11bc2e24d0f8b6a) (w 0x13ce19884f3086e 0x2492399cd7f0e65 0x2b442724925892e 0x360e6488c0a9b03))))))) (q (q (q (q (q (q (w 0x114a3d4c7a90a45 0xe74687445380da 0x24bc2814d0f8742 0x17ec52645038a0a) (w 0x19de33b8336925f 0x1682587c471161d 0x1e345244a9b9536 0x1eac5a487ab0f42)) (q (w 0x10da0e6c1cd03a2 0x2da43ce41d18916 0xe9c4fb4b49839a 0x113418885b50322) (w 0x17745c788730bae 0x89c11085e1095e 0x7343ce8a410f12 0x149457383610f56))) (q (q (w 0x1392110c00d1692 0x6c43a84227895e 0xc7417f82e50eda 0x2c242e443a78636) (w 0x1ab41d3822708de 0x14f40e6879d171e 0x19b452087890b22 0x15ac37486df10d2)) (q (w 0x3400380110a96 0x88429187ab0bc2 0x7343ce81d3039e 0x7342f0879c8443) (w 0x125c6c08750844f 0xe9c69e8c970aa6 0x2b0407781ed03e2 0x1b0442e86ad121e)))) (q (q (q (w 0xaa4336861d0c6e 0x1ba436f86dd0d26 0x15ac5d785a90f12 0x1ccc3d0878d1482) (w 0x89c2a582210f36 0x1c00881cd0f3a 0x1e22113c7ab001a 0x26bc1d345c998de)) (q (w 0x138427386ad08de 0x2c242e485a30552 0x14f42c88a410f12 0xda41e983db0f56) (w 0x89c28e85230a4a 0x1e740e981cf0442 0x340038011039a 0x122c5858014839f))) (q (q (w 0x21944f041d388de 0xe9c25b86630eea 0x1c00884e909c2 0x74c6398733001a) (w 0x17845b48d0f0a52 0x172415486ad03e6 0x73c35781cd0f3a 0x14f400680070022)) (q (w 0x1e5c13787ab0b22 0x1c00887ab1afa 0x120c27241cd801a 0x74e24588c6839f) (w 0x88637e866d11f1 0x1fda113c58f0b3a 0x4400381cd1afe 0xb8c62e4007801a))))) (q (q (q (q (w 0x10cc34a41cd863a 0xca6003832d0652 0xe9e12c82df02d9 0x5e22e4c5251631) (w 0xeac2b246938112 0x1abe0ea896c8d5b 0x21a429e82e50b89 0x1db62b989028ea3)) (q (w 0x1dd620d8749087d 0x1e3625a81b51651 0x1e6e09888ed0265 0x1a9607f81090d49) (w 0x2043088c1b0c1d 0x14e418d47a1850a 0x17845c0453989da 0x23b600483288fef))) (q (q (w 0x240e2058a290026 0x13945e484e90952 0x1cc05649af8bc2 0x2c2643485c493ef) (w 0xb9448bc9170b89 0x241453584329617 0x2522594c28314d7 0x233e46a8869119e)) (q (w 0x85a5a4c49b0d19 0xd1442a49d193a2 0x11dc26948558936 0x246a1f9c3f31703) (w 0x279a639c1f309da 0xcc21b4c9783e6 0x164c16f82949a1f 0x35f61fe88a0852b)))) (q (q (q (w 0x1e9a5f3c1f317cd 0xfac49947a7893a 0x19bc19b4d7f8936 0x108401984329b03) (w 0xf741f084509b0b 0x17401f813087c3 0x32c66588b1880bb 0x361e24784870011)) (q (w 0x224bfc36112fd 0x362668784890906 0x10ca118c2310ddd 0xb5c6044d8b884a) (w 0x25940f080cd01aa 0x196c328828f116a 0x308245ac2590b16 0x1a9c20149658796))) (q (q (w 0x15442af85630a86 0x19ec33986d90d32 0x110c0f983cb0f46 0x2f8420e8be9047e) (w 0x16c077860f0f42 0x9642fe440380c6 0x1a6617286ee8bfb 0x602353cac30b35)) (q (w 0x4f2179c17b05e6 0x82e02c820b0f2a 0x10c2253c4a711a5 0x15bc2dc4795890e) (w 0x1e86155813e8b73 0x20ba561c48b09c5 0xb44cb4d8d961a 0x7445a181450862)))))) (q (q (q (q (q (w 0x36324cbc1bb0916 0x14345064d8f898e 0x12bc2ed85d7052e 0x2b9c14b85dc9b23) (w 0x15fc5dd89e51796 0x12bc2f08baf1b22 0x24b448b4d91961a 0x14f4237848d1b27)) (q (w 0xf741c38c5b09c2 0x1f0c14b85dd15ce 0x2eec2da89e51796 0x2c3425785e10afe) (w 0xa5c1f085589b2b 0x176c2eb83e18616 0x17845868d911b2a 0x124a2accb69095e))) (q (q (w 0x22249c39b0742 0x1eca1aec35d06aa 0xee462d4d958f4a 0x2a5a6cbc45d07aa) (w 0x16442b286df0d82 0xfec27585830a7a 0x24b458486de952f 0x103c2048c5a9613)) (q (w 0x2bfc09b88829b33 0x324664887fa95ff 0x1f0a663c5e1198d 0x366e20587b31922) (w 0x24b4577857302d9 0x330c3e185910a7a 0x246417f80f71b36 0x16a43db85e10252)))) (q (q (q (w 0x36642744aef8bc2 0x2bbc38b4d9b837e 0x1ed2577c5e11b36 0x1dbc62d8aef0912) (w 0x12dc25484af0966 0x24b417f8ca095df 0x6d40dd83e90ede 0x364a650c4e509c2)) (q (w 0x14f4650846f0916 0x31ac3d68aef0f86 0x4043764aef8f6a 0x17845774ca18216) (w 0x32c402986ec95df 0x21c26cdc583084a 0x23442674871890e 0x316c1ab839307d2))) (q (q (w 0x2b8c218846f10e2 0x4e417f8d9b120a 0x287c3d685a50b56 0x1dbc65087b7093a) (w 0x234657787b9191a 0x14c02886e30f51 0x110429e86ed0d3e 0x1f0c20c8583084a)) (q (w 0x14943d98ae307f6 0x1edc24e80dd11a2 0x1ee4646876f1942 0xff4694405195de) (w 0xf7c1e985f90e2e 0x1ac4d2469f8686 0x23462a985208f53 0xff43d449a58156))))) (q (q (q (q (w 0x1ee409389a50e2e 0x1a7c42d87b308de 0xc419e8c5b0f66 0x241423788710662) (w 0x2bbc3dc84310866 0x19240288003000a 0x16ac09b81390b4a 0x2ddc1dc83948d3f)) (q (w 0xf7462d8369067e 0x10842118cb11696 0x192409c869f0b06 0xc57787b90b56) (w 0x2cf438b469f80a2 0x124c438c8a70f53 0xc1b483df07a6 0x2bbc3dc852508de))) (q (q (w 0x21c24d2c7c30a7a 0x148c10285df07c6 0x359a1f1caef0f72 0x148c1f182051b2e) (w 0x2bbc1cd84930aa6 0x17e43d443e388de 0x177c680819f0326 0x2bbc3dc8523040a)) (q (w 0x152c584855c833f 0x123c1e083b9033e 0x14f44d283e318b6 0x15fc2c184230f86) (w 0xfec02889210866 0x1ee434f85250f66 0x29e20cfc46f15de 0x157444586df0ade)))) (q (q (q (w 0x148a1f1c53d0b22 0x11742ef8205152e 0x152c2168aeb08c2 0x67c19887c307c6) (w 0x14943d983fb08de 0x157634f8aef0f72 0x130c3d4cc690a45 0xaac2d181270156)) (q (w 0x157424981b9028a 0xc40168003000a 0x14f4372871700a2 0xcc43e183e30a96) (w 0x1ecc1fd846f033e 0x1a7c57787b90a4a 0xf7c4538492805b 0x1c5c0168369109e))) (q (q (w 0x2bbc3e1853d0dca 0x1a7c29287b30006 0x1440cf833f0662 0x9b416285de805b) (w 0x112457584610b12 0x9b628583610a1a 0x112c22e885b15d5 0x10b4016810d04da)) (q (w 0x14940288005033e 0x26cc5a6402d8d3e 0x67e2ef84c30ede 0xd0c1bb8b510d01) (w 0x154c0cf82050a46 0xcfc3e18c5b0a7a 0x160c21187b70662 0x231c21b857f0832)))))))) (q (q (q (q (q (q (q (w 0x1ecc1fd802d0862 0x1ee4028869f0a4a 0x229a016c0dd15de 0x14603d84071936) (w 0x15920cfc36d182d 0x2bf469242059546 0x45c0888d7484db 0x1743cd41118676)) (q (w 0x1cd40368381121e 0x18dc30e83fb0f5e 0x45e37089390dd2 0xb1627b89bf0429) (w 0x1d4c4968985129d 0x112624187b487c7 0x15fc5dd8ae71795 0x100450a450b895e))) (q (q (w 0x97c604455d9166 0x77c3c78ac08d03 0x169459b844a8d3f 0x2fa23c7c5db0afe) (w 0x1a9a427cc9d10ca 0x11942c4487183aa 0x222e462844c88cb 0x26165338a8706d5)) (q (w 0x1adc4d2c6e31289 0x285657a84d29367 0x1b8c10b8a751415 0x1bec37c86370d12) (w 0x2512505c5a10dfa 0x166437c86e307d2 0x177a50fc7c30b16 0x21cc42d425384a6)))) (q (q (q (w 0x24b4237831894eb 0x11842ed82f70f86 0x29e624284db1b2e 0x1eb2224c4490f71) (w 0x3a4077876f061a 0x1c5c3d982f700d2 0x316c6cc8405179e 0x1cd426d83b90892)) (q (w 0x287c3e087b915de 0xf5c1e98a7480d3 0x112453c8c5a8893 0x1ee426d80690f6e) (w 0xe02034c3b91b2e 0x136e0368cbf0f36 0x33023cdc9b309a5 0xc240d34a1f80fa))) (q (q (w 0xfa43cd87c294f3 0x24c2034c06908de 0x35ec18d479b8822 0xd9c2274a9785fe) (w 0x9ac08982a095eb 0x2cde61686909613 0x11345a8c4970999 0xd0c24b8952982f)) (q (w 0x1b7a616c44f089a 0x1fec29e8c699ac2 0x229c38b8c8d8b22 0x42c1b5849307be) (w 0x1a401687bb0662 0x2bbc3e184210862 0x1f04490833d0f66 0x231422540699942))))) (q (q (q (q (w 0x1a6210890500d2 0x1dbc0348bb90f59 0x1a63e1810d020e 0x1a421089051115) (w 0x222e466875280d3 0x3102462c5b50f15 0x2af418d831d0602 0x114e1fd8452919b)) (q (w 0x105255ec1bd09c5 0x174427084e5037a 0x21a44d544158baa 0x31a42af45d58d82) (w 0xcf46b48bc29357 0x42407f86949787 0x27de20689f68d2b 0x31063a080d30ebd))) (q (q (w 0xcda587c591161d 0x12ac6314c69803e 0x30dc3ec4bc5978a 0x289c4c04c9b85fe) (w 0xc6c16782ff0fb2 0x26060948d77063a 0x65e1b483db032d 0xa1458c8229106d)) (q (w 0x23ac0cb852b0006 0x221440585a10de2 0x165c2c085850b0e 0x14aa650c0030872) (w 0xbec2f64cc18b2e 0x122c5e845ed8602 0x51c4b84bd1837a 0x24c04c81850d2e)))) (q (q (q (w 0x1c6c6a983e70242 0x285c283854b0686 0x195c32c86d10c4e 0x1e1c17f89e101ce) (w 0x318c26e84d7036e 0x7cc27684890906 0x2ebc41b8b8f0fb2 0x51e26f8bb50e9a)) (q (w 0x152c1f381950bb9 0x18b41a188eb142e 0x7cc0e082150d96 0x51c3a6872d00ce) (w 0x122c5c787d9176a 0x120c63184dd09ae 0x137c5d788370912 0x19c6158820828f))) (q (q (w 0x20920c2c1dd01a6 0x1e1c57f81958dee 0x31ac5838d8f0fb2 0x5220c2c1850e9a) (w 0x5bc0b580210766 0x1b1431085eb147a 0x2084326864f139e 0x6dc3a6878701a6)) (q (w 0x7740c2872d037e 0x51c41b87c305ba 0x11bc3fc883d175e 0xf0c245876b09be) (w 0x86244848318c6 0x1d720a3c42b1219 0x1b446b414985ca 0x154c49a800e82df)))))) (q (q (q (q (q (w 0xece0848a0e830b 0x10ae13189c10fd1 0x70a26bc9550429 0xd945cd44dd815e) (w 0xec4f542038406 0x217437e865b007a 0x32fc2f445eb8de2 0x10e415d462794b2)) (q (w 0x1a9608686a48d97 0x331a3f4c4891a29 0x12f422448d78966 0x7862c981e08893) (w 0x29d22b3c5670b71 0xd146bf45b9897a 0x10ae637842a921b 0x331249ac0cd1371))) (q (q (w 0x163c6a3495596ee 0x9b624e826c9373 0x1912467c591119d 0xc8c69e464591aa) (w 0x27ae2978d548647 0xc72271cbc509c5 0x1c46e4a0f85c6 0x284610d8a1094b3)) (q (w 0x29d62d884570b85 0x22362c982e91119 0xae615c82b70519 0x1fda4fbc08b13ed) (w 0x2f4c3d94aff8916 0x2dbe2578b6e960f 0x2f1624184891965 0x3bc5ae89650881)))) (q (q (q (w 0x100424e8b3292cb 0x2d9e5b3897a9667 0x95610e822304a9 0x30ae25d81ad19b5) (w 0x31be24c849b0901 0x1f0a659c4831031 0x12ac0e74cc5976a 0xb1c002807e839f)) (q (w 0x2e443c681a3027a 0xee463183d90812 0x73c6328bb309aa 0x354c0ca407f836a) (w 0x122c631876b07a6 0xb1e26a83b90906 0x10bc3b584210329 0x318a1ecc3b703a2))) (q (q (w 0x10262728bc90952 0x13643b585170329 0xf6420481bb026e 0x31ac3ec8787058e) (w 0x6566c782ad0f86 0x4a414282af1619 0x65427342c784de 0x145c5c585a9026e)) (q (w 0x1d3440c84af0bc2 0x64468882f487b3 0x16042db84e70502 0x175c2ee8a6b0892) (w 0x12242418ae718c6 0x145c5d5879903a6 0x178421088c71aa6 0x10265b487c3095e))))) (q (q (q (q (w 0x16b2217c2851032 0x8ac20a8d11070e 0xb2c061825102b6 0x2f342eb85db0316) (w 0x234c4c984270b6a 0x138422487ab18c6 0x1f0a061c5e1095e 0xb1c00182bf1a1a)) (q (w 0x1f6408e8d110622 0x1d341288191052e 0x10a443981370bb6 0x2f2c6b98b0d0afe) (w 0x56e25785e108a2 0xe6c5b4850d0f15 0x56c2f084af0bae 0x946163842e8317))) (q (q (w 0x86c0f342bf87b2 0x1a5c2ee878f006a 0xd65c78c13052e 0xf0401a82510fb1) (w 0x31941c1838909c2 0x2c341ce83d90bc2 0x2eec5b4857f13ca 0xd60ad84af0316)) (q (w 0xdac6c882bf0fb1 0x62c5dd8b69006a 0xd6257839b02b6 0x12520adc48b1031) (w 0x112a0c5c517094e 0x15fc2da850b06ba 0x2c3414b85db0bba 0x79e25785e116d2)))) (q (q (q (w 0xf6424a82c70811 0x56c0c581e70fb2 0x56e65987ab095e 0x17840ad80c309c9) (w 0xee427340c3895e 0x12bc061803509ca 0x1b468b40358bc2 0x1bdc3b540c385fe)) (q (w 0x6542448cc302b7 0x30c3a68cc51032 0x12cc254878718c6 0x62e24b85e1096e) (w 0x247a0f3c4891031 0x9463a6806d01de 0x10ec27a84f10dd5 0x346c26b8c090646))) (q (q (w 0x292c560897d15be 0x28dc27083e9081e 0x219442e89cf0572 0x185430986190d82) (w 0x79c12885e10262 0x20f43a680ef00da 0x2f4c0c5836f0ff2 0x23cc57f807e83cf)) (q (w 0x12a42448c6280ff 0x94627384e90966 0xae62d48195026e 0x202c396806b1255) (w 0x1a5c632870717fe 0x40c07e81cf15fe 0xae43ec813711e6 0x331440c8c6b0b52))))))) (q (q (q (q (q (q (w 0x1fc0ca8250839f 0x6ec0ad4195839e 0x1fc3ec8787032a 0xd44128cc518d6) (w 0x4f203fc819039e 0x178403f415b80f6 0x10c42118c6480ff 0x292c6044195870a)) (q (w 0x15f460e41cf9582 0xf5c17b85d710ce 0x120c6318bcf07a6 0x79c27384e5106e) (w 0xabc0c5806d112e 0x209407785e1050a 0x94603f874d006a 0x12246328d1d18c5))) (q (q (w 0x94440589af0906 0x73a128cb0d0bc2 0x73e531828d04be 0x17742da855318c5) (w 0x243c0e782f70bb6 0x184c30c8865139e 0x225c0f38131106e 0x209415780ef0316)) (q (w 0x1b42f080351b1a 0x1d3426387f9107a 0x318a0c5c28500fe 0x32dc4de87e90b6a) (w 0xbdc17f8787096e 0x12a419c8c62839f 0x1044270838f0966 0x16403383430e5a)))) (q (q (q (w 0x273c36882150a0e 0x7cc0e782910cae 0x2ebc41b84ed0042 0x62c40582510bc2) (w 0x8603f874d01de 0x8601080351049 0x20620c5c06715f5 0x2dcc3ec40218042)) (q (w 0x2bfc3c341cf8042 0x186c46388251802 0x307c3b586350916 0x1b40e787c301a6) (w 0x2064405807f0e9a 0x2e3c67087c2839f 0x202c03f874d00da 0x17840e780210fb2))) (q (q (w 0x79e2f08c46839f 0x1a5a128c5e10f35 0x1d3215cc4e313ee 0x33ba15fc07f025a) (w 0x97443b8c3d00b6 0x25cc56082170af2 0x21744e78c151056 0x1854309861911aa)) (q (w 0xdbc3fc883d057e 0x73c0ee807f0e9a 0x2a8467682b8857f 0x9cc3b582cf0916) (w 0x843ec81dd1042 0xae60db81cf0822 0x273c4b981eb08d5 0x3a43c382b90c9a))))) (q (q (q (q (w 0x32ec39682bf01ba 0x1f640ee807f0e9a 0x17b452342b98042 0x28f45aa85410a7e) (w 0x209215fc59503ba 0xc4a15cc8190572 0x1e1c41b8707057e 0x17840f38baf17a2)) (q (w 0x1b143f88ac10e5a 0x160413c864d139e 0x165440c82b904ae 0x1fc3a6883d03ba) (w 0x73c1b780210fb2 0x79c5b987c283cf 0xd601a80210fb2 0x25b439d8033071d))) (q (q (w 0x2dda0f3c2a904c6 0x20643b582798916 0x1fc3a687c301a6 0x79c15cc035039e) (w 0x79e0e780210fb2 0xae44b68d891031 0x843ec81e7080a 0x98c5a341e7839e)) (q (w 0x2acc18e42bf8552 0x28f4364866d0c6e 0x1dac24584370662 0x1f0c06680d31032) (w 0x1fe441e81e7057e 0x843ec807f0e9a 0x294c3b341e7806a 0x19b431b86511566)))) (q (q (q (w 0x10dc1988a3d0d92 0x34c40c876b0916 0x1fe441e87c3019a 0x843ec807f0e9a) (w 0xaa444a42bf806a 0x1dac24581948597 0xb2c3e180d31032 0x843ec807f0e9a)) (q (w 0x1a5a0cac035039e 0x14c3b5848b1782 0xae415f80d31032 0xd403f874d0f86) (w 0x2dcc0ca883703ce 0x218a010c0210fb2 0x1bf4378865b11d6 0x1fe0f9859f006b))) (q (q (w 0x60c09389211031 0x49e1428003000a 0x5120cac1971281 0x161c44241978366) (w 0x1ac405881904fa 0x73e37786a7059e 0x1cb20f3c1b50289 0x16340ea8197039e)) (q (w 0x1e1c0938140832f 0x49e3e18033032e 0x19b40938a450505 0x281a093c26f0dfa) (w 0x1bf43368127148a 0x65e0fc8942824f 0x73e2da815504a5 0x50a129c07b107d)))))) (q (q (q (q (q (w 0x1cb40d98b351832 0xab44c8805900d6 0xae60ed85f28287 0x34ea15fc0ff1889) (w 0x8aa165c4790cda 0x22f44e082c11422 0xc4621282670bea 0xc4e516858713dd)) (q (w 0xafc3ec436b9832 0x27e45a18696857f 0x358c50a43878472 0x301c336860b063a) (w 0x168403886fd0e5a 0x1eac3b583110d2e 0x2b74637439d80b2 0x20f460384d1142a))) (q (q (w 0x227c344880b0ff2 0x19821e0c5a10df6 0xb3c0a887871936 0x1a5c21288bd0bea) (w 0x58c02c83c100e2 0xe42f5439d873a 0x1dc03886968073 0x42c08086968783)) (q (w 0x10266a185a087b3 0x10465718587168d 0x16344384415912a 0x202c12982670502) (w 0x6a404980a707fe 0xc6c16782f7096e 0x2c843048667063a 0x21040da813d00b2)))) (q (q (q (w 0x2b941e04093855a 0x4f4049872d1222 0xffc5054093836a 0x270a1ffc84100d6) (w 0x12242418c6318ca 0xab43d58b3b067a 0x24c09c8c19036a 0x10cc0638a78884f)) (q (w 0x17e46828255010e 0x2ffc25a809d0166 0x1224245848318c6 0x202c1ff872d12aa) (w 0x24c60c8139084e 0x21e15687ab036a 0x1e1c049c9811081 0x10c2043c2ad010e))) (q (q (w 0x20ba063c4230906 0x840494087810e 0xdac09f4093905e 0x21c41781b503ce) (w 0x21c0498786810f 0x10546bc8840810f 0x12741988861106e 0x30644128d8b0f0e)) (q (w 0xb3c1ec8697057e 0x37402c83131016 0x2d0c0a283871726 0x289a049c087027e) (w 0x1bf433681291752 0x24c15688410b42 0xa3417b8ca083cf 0x196c019828104ae))))) (q (q (q (q (w 0x41c4128c190dfa 0x168406e8129144e 0x32c2189c2ad1082 0x2f941a188371982) (w 0x10cc20c85830886 0x41c41282a70626 0x217406e81e70f0e 0x210440585a10de2)) (q (w 0x2e6a189c093055a 0x108c2218c630686 0xc4a1b5c4190b06 0x168437e866d148a) (w 0xc4e04982ad1082 0x17d40ac81511595 0x5a42404159884a 0x2a456e83cb08ae))) (q (q (w 0xc74268837f09a6 0x5641e0872d180e 0x1e1c189813d00b2 0x182c344889f03ce) (w 0x168437e86fb0cda 0x131c3fc883d1016 0x24c1568841010e 0x4f40ac82528153)) (q (w 0x5660548087098e 0x178c63183d710e5 0xd0c24b838f0772 0x1bc442e84430882) (w 0x20942d084190846 0x3064083833d110a 0x2cec0ac80dd0272 0x210404384c70f56)))) (q (q (q (w 0x2a60548093055a 0x21040548b890f0d 0x4a40498a27055a 0x163464d88e68127) (w 0x50411c82528153 0x209457c80a88273 0xab442080870812 0x2a60948139144e)) (q (w 0x108444f846f182d 0x168441286fb118e 0x21c15688410812 0x5dc18841598f0e) (w 0x2ca20b4cbc1117a 0x2094463842102ee 0x5a41e081c3073e 0x1eac17f831b0cc6))) (q (q (w 0x2a40498087098e 0x2a60ac81410f0e 0x2a43ec8a271065 0x95405740a98252) (w 0xbd422f80a50772 0x5dc24981c31422 0x270455b8a3b1a1e 0x3fc084827d04fe)) (q (w 0x131c3ec82bf04c6 0x2a409a8137010e 0xb3c5b241598126 0x209418b89210216) (w 0x37404384091af6 0x2cac6b9416985fe 0xbd4052845d046e 0x70c50884931596))))))))) (q (q (q (q (q (q (q (q (w 0x2d9413f817704ca 0xcf41de80330062 0x2484210810b07b2 0x4dc04384c7118e) (w 0x70e04980a9026a 0x286c20a8995106d 0xbfc0b488410386 0x2a409b80dd0f0e)) (q (w 0x2a60ac82850126 0x348c05386070129 0x1af4336860b0636 0x243449984d10696) (w 0xb2c374409580d6 0x177c2a585631682 0x243404a84990fca 0x1fe441e880b180e))) (q (q (w 0x117a04ac72d0ed6 0xcf444a8493033e 0x21c263809516ee 0x40c06e81b30306) (w 0x306409a8193026e 0x209408287d90322 0x24c05481ad020e 0x210409385a0812b)) (q (w 0x306408287d9012a 0x25604980a9026e 0x5042d081270739 0x29e04380950272) (w 0x49e516802b1745 0x20dc0f983490285 0x29c4208127082a 0x21c0a081391016)))) (q (q (q (w 0x2d2204ac0a9012a 0x2854268845708f2 0x29e2d086fb113e 0xfe41f88d391175) (w 0xc6c69182fd014e 0x1bf437d866d113e 0x29f42d082e105a6 0x20f404a82ad1082)) (q (w 0x6b43b580870ff2 0x24c05481b30e5a 0x21c44c87d8810f 0x2e2c41240878152) (w 0x27c2043c0a9010e 0x40456340938216 0x21e0438818812b 0x2a62053c3590725))) (q (q (w 0x2532054c58d09da 0x9f413f82cf03aa 0x34c409941358a7a 0x152448b4139825a) (w 0x295c5c0414385c6 0x280424d84990732 0x1154482835c82b3 0x134c24b8a571aa6)) (q (w 0x1084335889f099a 0x1edc3d9887b0f12 0x1ebc335889f02b2 0x21ec4bd87b50f7a) (w 0x227c0ac87b70f6a 0x5a63de87af0cd6 0x1f020cfcd6d0289 0xcc40b741c396d2))))) (q (q (q (q (w 0x354c3d98343086e 0x1cd4257848b0f4a 0x2d446ca406980d2 0x1a43dc86b51a06) (w 0x1a643d8b0b0ea6 0x15440f3c24511cd 0x1ef4587868d0db2 0xf2429e85910f5e)) (q (w 0x291a11cc7c31526 0x16c42b382538c76 0x293466685c503be 0x95643486c10a7a) (w 0x16c4122878309f1 0x201c3e383150ade 0xf2437e866d0b22 0x1b8c2b28a930ad6))) (q (q (w 0x1b04434853d0df2 0x79c31c42bf8de6 0x21743ba87a30cf2 0x11fc17182d50de2) (w 0x8e412a82bf05ca 0x15ac1e486fd0c6e 0x1be437185651526 0x166c37986c110d2)) (q (w 0x1eec3da80690f6e 0x1ef43e185910a7a 0x1f1429042558f5e 0x852165c34306e6) (w 0x3334120856706ea 0xb2c3ba847f1176 0xb8c12a836f0a56 0x8e415f82e505aa)))) (q (q (q (w 0x15942a583c91526 0x21a442e86e30ad6 0x1bc437c86370d82 0x1edc2cd86fd0de6) (w 0x1ebc3de87b500d2 0x1f0c3dd853d0b22 0x6145a540698b2e 0x27a446c85870b06)) (q (w 0x2ddc5e086ed0a4a 0x11ec3a9846f0f6a 0x16452741858f86 0x10dc3b783311116) (w 0x24e444f802d169a 0x159437086e7022e 0x11ec0c287b307f6 0x1edc23787c30a7a))) (q (q (w 0x1dba016c7b510f6 0x253c600875315fe 0x2bbc39a866d0c3a 0x24b4074891e830b) (w 0x13a449881bd0ede 0x15943fd83e90e2e 0x1ecc03681850dd2 0x2bbc2f08735175e)) (q (w 0x21ec3db802d0f72 0x1f0c3dd853d08de 0xb63da80690f82 0x9041e483f517b5) (w 0x1c342b585650776 0xb540c28afb0dd2 0x1edc48b8b1301d2 0x1dbc3d98d9100da)))))) (q (q (q (q (q (w 0x2c3457f8baf055e 0x1ebc3de85e116d2 0x1cd458587530b22 0x1f0c29e87c115de) (w 0xd7c58b42398f6a 0x16419882c484ab 0xe4c1c684eb03d6 0x154c1ab8b7d0a42)) (q (w 0x23641c2848718b6 0xfa41fd87b30a4a 0x1f043e1853d0b22 0x1ee46c989b50f6a) (w 0x1f0c29e802d0472 0x190a016c7bb00d2 0x16c41d8856b0a9e 0x7443dc40698b66))) (q (q (w 0x314c58782398f6a 0xb8c2b2856b1526 0x21a4371892d05aa 0x1be415f83310d82) (w 0x1ef45ba80a90de6 0x1f0c016853d0f5e 0x11bc21b87b4858b 0x1eb448c8a1e8597)) (q (w 0x1a41f18a6f05eb 0x1b143688b5503b2 0xb427685910f7a 0xd0c38b83ef0252) (w 0x2ce46b68331071e 0x15941fd87b307d2 0x2bbc3dc87c30a7a 0x364a188c2c50f82)))) (q (q (q (w 0x1a2189c75308f6 0xb2c1dd85c505c6 0x1ef419883110e16 0x14f42b283ef005a) (w 0x1f0457787b90f86 0xf40374069858a 0x31cc537821503be 0x180c17a84ed03e6)) (q (w 0x23ac3858b0f0732 0x1b2435f86c50c6e 0x1c5c3d98069154a 0x2ce41f783f707f6) (w 0x16443d787bd0aca 0x1ee41898129005a 0x14f416287c115de 0x6e40cf40698f86))) (q (q (w 0x1ee429e83130e2e 0x1f0c16287c115de 0x2bbc3dc82cb167a 0x2a9419882c50f82) (w 0xb403486df0d82 0x1be3e1853d0b22 0xdbc0cfc5290b55 0xb143e084ff00de)) (q (w 0x2b54145406f805a 0xeec12185a30b5e 0xdc43d982cb0722 0x8542a5834300b2) (w 0x24640f98a1714de 0x23ac552833100de 0x196c31b86c110d2 0x1a437486df0dba))))) (q (q (q (q (w 0x164409482c50f82 0xb427687c30a7a 0x175c1d58c6080d3 0x2c12037c54b18a6) (w 0x295c10c8351093e 0x190c18d81590cf6 0x7bc336889f11e2 0x141437486e703ea)) (q (w 0xeec2d7806f0ad6 0x292417182d509da 0x223a0fac53d161e 0xeec0fa85af00de) (w 0xb429e8b0f0596 0x1ebc52482e305aa 0x2a8a037c7c30f7a 0x9140fac8f10cea))) (q (q (w 0xc6c56085650ad6 0x1c2c33686370dc6 0xb54171806f0e1a 0x14f43d787bd1492) (w 0x1be3e180690e6a 0x1412162c84303e9 0x8e217ac54f03de 0x25a2188c28500de)) (q (w 0x11f43db83371a66 0x1d4c2ac8b0b08ea 0x1ef403783110f72 0x1cd434f82850f5e) (w 0x14f401684ed00d2 0xb12037c7c30b22 0x15942b581d90a9e 0x1b0443486dd16aa)))) (q (q (q (w 0x14f42c886cd11d6 0xb1403782ae858b 0x13b403487350d3e 0x1f0c01685910a7a) (w 0x1b8c102406f8f7a 0x275c58243118e16 0xc4416581f50776 0x19d40b4831b05ee)) (q (w 0x152c2a788f10c86 0x164429e84ed0d3e 0x292417182d5005a 0x1ef43d780690e6a) (w 0xf2c26743118f86 0x19ec0ac8a570a06 0xbd444788f10c86 0x227c165c2cb161e))) (q (q (w 0x15ac36f86e710d2 0x292416a82e30622 0xb1403785e10f72 0x1cd434f87af0f7a) (w 0x14f401684ed00d2 0x295a037c7c30b22 0x8e4188c53d161e 0x1d4c3d787bd0c86)) (q (w 0x210c50787c3129e 0x19b436f870b0aca 0x1b2436086c50a9e 0x16440378aa51356) (w 0x1be3e1802d0a7a 0xfdc52482e318a5 0x164429e8843161e 0x316c19c87b48473))))))) (q (q (q (q (q (q (w 0x17642ee85b50966 0x1ee42f0831b05ee 0x1b7c38585650472 0x1b04362854b0cda) (w 0xcc455289ab0d92 0x16443d787bd00de 0x1ecc01687c30a7a 0x45a037c069056a)) (q (w 0xfec189856502c6 0x1bc3e1853d022f 0x2da415a431380d2 0x1bc1b7852900d2) (w 0xc4c3dc802d09fe 0xb8c0fa856480df 0x1be415f86e305aa 0x153c29e8b750152))) (q (q (w 0x7d458687c083eb 0x1a7c03787af0f7a 0xb427680690e6a 0x7d63e185910a7a) (w 0x1f02189c06f1619 0x1b84470831316ea 0x7d63e181f50ad6 0x292417182d50595)) (q (w 0x227c36f88690662 0x1a7c4d582c50dce 0x1ebc2c8853d09da 0x1cd42b5802d0f7a) (w 0x7d43dc87c300d2 0xeec23b8c52858b 0x2a92165c53d161e 0x1c2c36186e3040a)))) (q (q (q (w 0x19d429e85910e12 0x31842ef420591e2 0x8e416585af0b76 0x5a418d82f7040a) (w 0xb142a5854f0c86 0x1ee452482d505c6 0x1a7c3d787bd03ea 0xb427680690e6a)) (q (w 0x5a63e185910a7a 0x14f41fa88b71159 0x30405e812e83eb 0x1f0205ec4ed0af6) (w 0x1edc0c280e31406 0x1d241dd87b510f6 0x255c20f80bd0e12 0x1ef430e8637121e))) (q (q (w 0x16c408b87b900da 0x5a40fa87af18a6 0x1a439a84ed0d3e 0x1f0c2c8853d005a) (w 0x1bf42d081c2817b 0x16842d387c08183 0x1bc3d787bd057e 0xdbc29481170f72)) (q (w 0x1a43e1853d09fe 0x1f02037c02d02d2 0x2f5c2d087b70ab2 0x1b74370885d11c2) (w 0xb5405e89570ad6 0x292c0f987ad00de 0x1ee40608637121e 0xdbc03681170a52))))) (q (q (q (q (w 0x1a439a869f02d2 0x14f401684ff09da 0x1ebc3de87c30b22 0xb5412f816c805b) (w 0x227c1a7815880d3 0x173433581f700df 0x19aa05ec0ef0636 0x337a037c0ef00de)) (q (w 0x27b414640c181de 0x10da08bc86510ba 0x17842744169867e 0x168c5924185881e) (w 0x7de2108ae28387 0x2282102c2e517b1 0x258211cc2e508f6 0xd144a942bf8ae2))) (q (q (w 0x106c44e42c587d6 0x11ec26942cb8932 0x2f846b58c9c8627 0xcde24e885901d2) (w 0x11121a5c7d519a5 0x9c353434f81d2 0x122c55e4351803e 0x12dc0d88ac286e3)) (q (w 0xe1e1d088c486eb 0x31521cec8b30e59 0xb0c11543d9893a 0x5f6243817c8457) (w 0x5a2161caf50651 0x98434043e38912 0x98c153827e84c3 0xfd607e832887d7)))) (q (q (q (w 0x34621fcc3311479 0x55c45f43ff84b2 0x22d20abc5b50972 0x262421b440983ba) (w 0xca220fc46f0b7a 0x109e0ad813d00ea 0x22a2214c4b911a5 0x24c194442f8912)) (q (w 0x1db2049c9f917da 0x230c44682e908f6 0x44c194443b91b6 0x354c24a411b8236) (w 0xe841aa84ad1abe 0x21c3a643558736 0x115e23d875c8893 0x1cfa23ec5610639))) (q (q (w 0x84417447f878a 0x7fe0ff87fc8903 0x127e676869b0651 0x30043aa87f70ee1) (w 0x1b4336861d129e 0x1b2442884f6894f 0x129e2c8853d094e 0x129e25388c70f99)) (q (w 0x122c255cb0b0ea9 0x129e29e84a708de 0x1864370893909b5 0xfec1028a770aca) (w 0x9bc036853d0576 0x12b425387ce895b 0x157a253c0810c52 0x1b8c487899d13fa)))))) (q (q (q (q (q (w 0x1c2438586371272 0x2aec16787c70e1a 0xcc43728719037a 0xdbc29e848b086e) (w 0x1f1c448894e896b 0x1f3c25a8a330eaa 0x293225ac081095a 0x107e0ee86c1083e)) (q (w 0x15bc27584b5055d 0xca2253c129094e 0x172225acb771782 0x1c241ab86c3155e) (w 0x123c24383bb18be 0x164429e84b508de 0xeec61882548777 0x107c38c87550dbe))) (q (q (w 0x7743c9895b05d2 0x13f226ac5250a7a 0xfa4198856510a6 0x1c6403982550722) (w 0x317a26cc35f12b6 0x161c5be8431090e 0xeea26dc8d90b0a 0x136c14081d509b2)) (q (w 0xb452482cf1466 0x14f43e9808109aa 0x129c3e485250b22 0x2fac36f856a8777) (w 0x75436a891b149a 0xfdc1f782810c7e 0x28cc2dd89b509b6 0x16c41578a49059e)))) (q (q (q (w 0x20427f83bb0ade 0x164429e81290fa6 0xabe25387c90a4a 0x14941578b690f9d) (w 0xabe3ec84a70f92 0xeee2a983610b71 0x2464253ca410fb1 0x126443742af855e)) (q (w 0xabc3e544d58b62 0x10841bc8d86855f 0x136e4a287d889b3 0x1f643aa87510dbd) (w 0x10c423784d909b6 0x1f3c1fd842103ee 0xabc3e588950f92 0x5140d9871883ef))) (q (q (w 0xcc4516891d0dca 0x13663e4843315c6 0x9f44f781771a1d 0xb43aa841504fe) (w 0x13642c38a41040a 0x1f3c0fb87d90a7a 0xabc3e588950f92 0x2904256802c83ef)) (q (w 0x7dc39b87c90102 0x1f6415788950f9e 0x2dcc0fbc2af161a 0x1366520802c855f) (w 0xb8c32142af855e 0x138e5b9802c89b7 0x139617480d30e51 0x233a157c2af0041))))) (q (q (q (q (w 0x27fa278cd0908de 0x46c16144f58616 0xb0c13585108587 0x1adc26842c38236) (w 0x268c53b89d1087a 0x202c0ee83fb00da 0xb421eca41104a 0x13f60fb82a909ef)) (q (w 0x13f4281ca410e99 0x7dc154802d0556 0x17cc02d89d089fb 0xfa41c2450b986a) (w 0x144626684d108de 0x134c29f88b7154d 0x126424d8a570732 0x33fc4b945118a22))) (q (q (w 0x18dc18e831b197e 0x144435e866d0c3a 0x35441e88190a16 0x29040ee8595019a) (w 0xb45208825005a 0x29043fc450b8552 0x339c3c34511805a 0x14ae12a8ce507d2)) (q (w 0x121c24784ef18c5 0x1cb402c852b096a 0x229465d8ac50e0e 0xb4292881903ba) (w 0xaa40168a410552 0x14ae520882489df 0xb4288850b09de 0x140c27e81f70552)))) (q (q (q (w 0x7dc154802d0556 0xaa4281802c89df 0x202a27ec1f70556 0x290c5bd450b9482) (w 0x21ec285806d16ce 0x13bc27e84210532 0xa660fb82a9005a 0x37462a892512f9)) (q (w 0x211a277c06d185a 0x7dc154802d0532 0x113c0488b2c8533 0x24621085a90a2e) (w 0x13f614c81f708fe 0x11fc6c2896d09b1 0x13f4086811b0e9a 0x26ec60a411b83ee))) (q (q (w 0x24415d89ca89fb 0xaec01640918872 0x46c04881f68a23 0x1b44e840918532) (w 0x13be21084ee8aa3 0x154606e81dd0aa1 0x142a2accd8512d9 0x46c365802d0aa2)) (q (w 0x24614c88950122 0x13da08dc0e907b1 0x1d7a1ecc26f0122 0x6e439644f7835a) (w 0x154602c806b028a 0x10cc3c385870c61 0x263435b8331169a 0x15461fd855114ee)))))))) (q (q (q (q (q (q (w 0x95c45186310425 0x1544383876b13f6 0x14ac0ee8a410e9a 0x11fc14c80910a16) (w 0xca21ecc1f707b2 0x5145a180ff00ee 0xf6203bc1b90f42 0x2a421ecc299112a)) (q (w 0x11fe13188130fbe 0x12b22a8c47b1615 0x14f42a8875b0eae 0x1cf4102872e8ac3) (w 0x143c2ef42058ac2 0x343c14e849314fe 0x226432480c50fca 0x179c10283eb186e))) (q (q (w 0x98c27a847f112a 0x1864182447f800e 0x1b408d8a770f0e 0x112444a880b07f6) (w 0x293436f411b88fe 0xfec3af856508f6 0x9f43ff81d5135a 0x209429e889512da)) (q (w 0xb413184f50236 0x1c14c809107b2 0x2fc2048c2af03ee 0x14f42c886c110d2) (w 0x152c1b9893a8237 0x1b7c108856b0aca 0x7ac08d862f0d3a 0x260c4b6829d03aa)))) (q (q (q (w 0x27544e082cf11ba 0x14f4003883b01ba 0x1d82108c26309ea 0x18bc08d82e50bce) (w 0x1d0c35782631892 0x98c27a80070422 0x846417881b19ee 0x10842d585590585)) (q (w 0x1202108c211101e 0xb0e01682999482 0x24415781f70422 0xaf62c182bc8423) (w 0xb4182ca41105d 0xabc04882110552 0x1214004409183ee 0x215c3c341f7891a))) (q (q (w 0xabe6c384308423 0x27ea1b9c2670501 0x1c419643d984b2 0x341a23fc13d16fe) (w 0x2e9463c44938932 0x2baa27ac1dd182a 0x2a12287c48312fe 0x171a2acc53d0b22)) (q (w 0x159e2ca853d05d2 0x15ee172806d123d 0x5a22cfc2af15c5 0x5fa0b4c0091b0e) (w 0x123c0478181031a 0x190c17e80bc811f 0x2f6142808102b2 0x304037889f05f2))))) (q (q (q (q (w 0x1be14280810cd6 0x4fa034c2f900d1 0x1304088418d87ea 0x16b608583288b4f) (w 0x28ac3d881b70e61 0x1b8c2e085650ae6 0x1994334886510d2 0x14f42c8831d0cc6)) (q (w 0x13a41db86ba8b6b 0x26fc63c44e99792 0x1cbc0ea81bd1a36 0x16d416782e50502) (w 0x161c211833109d2 0x231c21884370e82 0x13a6520802d0122 0x11bc2458b0b0e5d))) (q (q (w 0x178429e84e90b6b 0x1b6a274c74d16c2 0x13a439f45b985fa 0x98414844e98e86) (w 0x9861428081051a 0x1fea2ddc5531719 0xb0a2dec94f1912 0x2d1a2e3c5e1176a)) (q (w 0x1c8a2f5c6d704ce 0x1df42df81b30b7a 0x161413281948b7f 0x1cec0f5884d0b02) (w 0x51410a85eb020e 0x1ba431b8b43027e 0x1ac2de87fb0ec2 0x2cfc2f541959002)))) (q (q (q (w 0x16fc0ca8723166a 0xb415688951002 0xbfc3be84810532 0x1ccc04882f70b8e) (w 0x1054407419589d2 0x20046488723166a 0x1204520802d112a 0x46c279880e8533)) (q (w 0x6e43b082e50baa 0x3244332872310d2 0x225440082990636 0xb0a14cc4810a7a) (w 0x6542748299055a 0xa662c38326832b 0xb0e2a983d30f51 0x3022193c5ad0675))) (q (q (w 0x16cc4b7828d0172 0xa3612c82850102 0x65627485c70329 0x29420984dd0289) (w 0x284419280030062 0xef41bc859f145a 0x108459484151716 0x2960ca84c7118e)) (q (w 0x40619381010675 0x354a192c87b0e81 0x246a193c361097e 0x13ac0f5828103aa) (w 0x2df42a985210b0a 0x108c3ca433b86ae 0x1aec591833a877b 0x1d1c39f88d9077a)))))) (q (q (q (q (q (w 0x2904016853d0b22 0x12fe1ab8cd68827 0xa140ca80810825 0x1cba209c5250122) (w 0x6542098747159a 0x104e04882850102 0x14f42ea84f30235 0x154c2cf44dd90d2)) (q (w 0x13a62c28587047a 0xc6c0ac82e319b1 0x210c14280811492 0x1b9c3368869113e) (w 0xfec2b286e90dbe 0x164429e84130e7a 0x1d040488747032a 0x13ce14d8a188827))) (q (q (w 0x126c336868d0399 0x31fc374847108ee 0x2046058d831682 0xd142dc41cd850a) (w 0x2c4c5bd85f105aa 0xff40e6806b1afa 0x16162d78888839b 0x15922d6c3fb1a55)) (q (w 0xab43718895180a 0x14f418d802d0cd2 0x24417f84131482 0xb9427b45bf832a) (w 0x1b7c09384dd028a 0xfec4068565082a 0xb415688950ffe 0x16fc3bd8a410a7a)))) (q (q (q (w 0x27a2093c413032a 0x7344cf84158b0e 0x237c3ae87651492 0x164414280810eb6) (w 0x73658881ad005a 0x28b450388131645 0x1cec07e85870652 0x7340a2813f1686)) (q (w 0x29041428081005a 0x49c0ca809109fe 0x63207ec413112a 0x6360d98b3f166a) (w 0x104c07e82ad09b1 0x16444b58ab081fb 0xa0c2c38a6a839b 0x292416787fd133e))) (q (q (w 0xa1404085ad100a 0x104c09382ad112a 0x26d2093c091032a 0xfec3bc899f082a) (w 0x49c3c087771492 0xab444a82850102 0x65407e8a41005a 0x3f629e84130122)) (q (w 0x49e07e87330b4d 0xdec1ad858314d9 0x104e07e8091050a 0x10cc36f83310ab1) (w 0x1cfc2b283250842 0xab414c887c882b 0xc6214cc0fd020e 0x6b42ef845705ee))))) (q (q (w 0x6542d5813f0a1a 0x15fc5c5802d05be 0x41c260845110fa 0x14f423e44d981fa) (w 0x11f616f81b3138e 0x11f40d48b7f0145 0x168c11e854b0ba2 0x13040018107032a)) (q (w 0x11f607e887d0b06 0x136423e81c30b49 0x21f42bf8003005a 0x3f408384c108a2) (w 0x49e2098299024e 0x1de4052c0a51241 0x290401682ad112a 0x93c0fd024e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(3,163),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(16,16711950460),(18,53331213066245),(22,1474612),(26,13909308940825219350550),(28,1697904891965546503),(32,15237474507535237423148),(33,12618906059741294002183),(40,62569327638966539927036037),(43,59847953106111429574983815),(46,1261048030455603207),(47,162732620169223),(52,68723436609558),(55,794795288064223734269674356761),(59,9187307311654644162705),(63,4464634540024033370134),(64,1491011),(67,12147957884),(70,6936754982421794078853),(71,64382863919840119001178269),(72,16711999542),(73,968384433152589977),(74,123709487784083),(80,932341340871843994),(81,131401304367238),(82,5050891984595037799332680066867224),(83,8560226112736668483719),(84,66527702081604),(85,450660652856521586483122995334),(86,62870046294216368882516103),(94,7139717697535322614281187126247449),(96,1445703312832929799),(97,3468379739160842592281),(98,860288696045682844),(99,15101288661),(100,968373436022988947),(108,1033125766064871882756),(125,212945636025492529259076435972),(126,1121523315170582552),(128,8523395679379461972100),(136,8523395679379462021252),(139,15237402456538739040278),(140,968390480399360030),(141,229256563490852),(143,963857191877664901),(144,963870386419859607),(146,1121500773102297223),(147,9187518964342307667992),(154,55617266225337085828325468),(156,15090697708023262158868),(161,8389361709),(163,1017935026518900883),(164,116558702551101),(165,18445188565120529758305334745335291919),(166,3800421130838347137049),(167,1270082716897075218),(171,544759813907196506535418372228),(172,123323420671528301392224322),(173,905311496300576901),(178,1040449724912705683),(180,981901830580838533),(182,279256165937201174),(183,544975691784421401),(184,101717040627765),(190,8080633274370245255325),(194,9187491979583552749713),(196,10551960978765486694414),(197,20892398829585),(198,101165741318289),(199,8228238752157246136460),(202,136904700592152),(203,421967749342211455522458759613479662010372),(205,8228238736214193266828),(206,552174456161016907438387986568),(207,136904634335416),(213,39715351877986009869311789911239737490),(225,619045283872143795546133831814),(227,51509734987502575441508606129532452868),(228,1697925786243924004),(229,153936527040534),(230,14021128846213328052260),(231,69521425968602687324020893),(232,123709353918621),(233,123709488275613),(235,238047824355336),(240,1387177408264028205),(241,11363716796102272516101),(243,66528239018031),(244,11544076420),(250,68726054035529),(251,1013431426018943109),(252,1396172513025081391),(253,463918594066161671),(254,32040297639329678275895302),(255,136903426375863),(257,1040455772629557383),(258,7379512866788483244129),(259,569512266614744402236087009415),(260,126455515504774),(261,93697654667318331009441801),(262,154483934134280),(264,47757145104205129678266376),(265,711636917355798615),(268,32038858770779428822024222),(271,9224444015624163000482),(272,25301065781),(274,1612356293946564646),(275,8389599285),(276,1612345297286537271),(277,1130507421997170850),(280,66528239001645),(281,15385070979221891088396),(284,68725986951197),(286,1121527164670107874),(289,1711436585126035507),(291,118211795796118),(296,1121520015763562641),(297,262470492037476336092465086468),(298,8560329696077853892743),(301,11363757363134139375652),(304,93695662009130803884376068),(310,29319845718411576177057817),(313,1387141674136010772),(316,1013427027636887685),(317,126451018555465),(326,51510120442431235019892844550089252868),(329,1396146124611698719),(330,562984041838952484),(333,1044962122310688903),(343,959382183176544389),(344,136351858475061),(348,15089733919009360986118),(349,99512312578073),(350,1040456322922389654),(351,15385147571205036466236),(353,9445773419313031143590),(354,3579091736498683846664),(355,1121520005964800025),(356,215426352508498191853126098952),(357,436899747497435206),(358,6678505075586893078685),(364,14020088509750529450013),(373,1603345246266236933),(374,923348437818286213),(377,8117378134933868093580),(378,196819494387759),(385,2951807853050911162376),(386,15033172021),(387,100067236438150),(388,105014904504479),(392,123324453689196429127065666),(393,1585335794821365789),(396,68725651259452),(399,548888),(401,881516675039900936347666530308),(402,959350289755455512),(403,1040449725718454431),(404,9798992004),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(411,56830176156968597781785874137180528665),(413,574474001332356565795129426028),(416,112163609419908),(419,1612345298024783945),(421,9261301457382376915087),(423,12617996332615759814681),(424,66528238673925),(425,12027736546106405347334),(426,9445746393866841956508),(430,8043748802220925706402),(436,963883583378350214),(437,6937156077130106469980664089993238),(438,1035945575865442438),(440,8302034749398522765457),(441,103366241058963),(442,1013427028106666141),(444,127008023134415),(445,9187519004480523280566),(448,1477224663142137881),(450,9187519001181854236873),(451,140752925212891),(460,15053020595190753755202),(462,1261087068822642710),(463,1860039978256883743),(465,1585335794821341201),(466,4021795574920528740398),(467,562984041973194774),(472,15054200542142220845125),(473,8523224525002509590663),(477,140752992264399),(478,14698586269),(480,689131017068421244),(482,136903426236569),(483,24696840271),(488,12618469214426065682454),(492,3691421725),(496,8818579613357780181175),(497,123709353992325),(498,12027736547755672788998),(501,100617461989529),(505,1585335794821341257),(506,716156463525970052),(508,195726291034165),(511,56628540252182),(513,18481884194874871756083200250485511701725952230169797734825993),(516,8782592879964911688991859080896534),(520,959376684142207108),(521,9187518990732869214232),(522,64985371177494058665377816),(527,15385543892921120956469),(531,905311496300576914),(532,14698602646),(533,101167352160406),(535,123709353992393),(541,4612231007312170688537),(542,963880277930057753),(548,12147720216),(553,113949449821436901872705561),(555,954848891298914397),(556,1013428127752511638),(557,126035018123768025208995866),(559,1008923428211163292),(562,1017936126030790834),(563,14295867571),(564,999917325514907783),(565,824256599485046934),(566,2916419),(575,63776814450411633946804369),(576,16711123040),(584,391843406231576584),(585,1540284404982276118),(591,66497856775239681491214470),(595,12214255669),(597,6715317473098871832630),(598,6678284357967492431897),(602,120960574890118),(607,1040445326866243729),(618,37783211994024354570264663),(619,1333175451066171430),(621,15089999660526044921902),(622,229262469603388),(625,136904298651700),(626,562990089152733209),(628,75264192600709492691591325),(631,7933059271747420364825),(632,1878118150990954549),(633,8560329705973928763527),(634,562987340373835796),(638,238718269719216136),(641,10200981528),(644,1612349146650951735),(645,13422362677),(647,69823768112991733582282952),(648,53332085735449),(651,122060220833942),(661,14362001461),(662,202315508736047),(665,3468379729263627280404),(667,14647106643980540108804),(668,196834057052207),(669,29058646076),(680,68726725287965),(684,229256563753028),(686,436900842579345425),(688,7379512866786671075353),(691,114861087508170787311091741),(693,24697086062),(698,31133049903827740552118294),(701,562990087542087702),(706,9260828538734539145296),(719,959382183176896669),(726,436896997510144031),(730,68010231773553762602156056),(732,274854729019061315146927759404),(733,1153048513301045438),(734,68724375920657),(738,1711436585126035516),(740,75264155684696749931675782),(741,1157556511042060466),(742,34088551759894),(746,1878069771338547260),(754,1540282755446136851),(755,6789217068525882196125),(756,1787965337157812228),(758,1751958533391613983),(759,1823994134176776196),(761,1842008532686258180),(762,945855437886111891),(763,126035128903311657187844116),(765,14294949957),(766,563016477566214180),(767,21542830160),(768,153935184863237),(770,3350797),(775,19949194611137382822494212),(776,1396163717401862163),(779,3449113),(781,3514649),(782,3547417),(784,3514653),(785,905311496300576903),(786,3383583),(787,119996218165282676349804562),(789,175930249560117),(792,1121496924475875481),(793,229255422582804),(795,3547433),(798,1783483730447679532),(800,279256165937225766),(801,1842030525603495980),(802,15384926870631891771398),(804,136904768413849),(805,37783433305389451108917273),(808,3547445),(809,3691421743),(813,3547447),(814,67102393472023290447011975),(815,4161060872),(822,3547457),(823,3252549),(824,7895918079571503816727),(825,3252551),(827,1837510434241421316),(829,3318087),(830,3318111),(833,1585320401323089951),(834,562990090159267848),(835,3481929),(836,3514697),(839,8117490733720645378193),(840,14610298737421724516418),(841,6936754982421794078865),(842,954863736585379972),(844,68727597858845),(847,522476936979750917),(848,2810167),(850,824242854582845526),(851,66528238403592),(852,10551960982613777358867),(853,262472306053458110236139733022),(854,202317387898949),(860,130856582103199),(861,981897982155882520),(864,3416421),(866,3481957),(869,118209647484953),(871,495455339551670310),(873,463918595274367029),(875,1008886589873487968),(877,33551602663459632861003820),(881,3481969),(882,59378527404049),(887,8121122876),(890,544999333834596369),(895,195720318058549),(896,229252738285621),(897,1126030763625996447),(898,31133418946815949248544841),(899,10469482549),(903,419247152002633912475140212974032112369668),(909,7859249834636969386117),(910,109960826658825),(916,40136201150484),(921,1335320),(924,118211795869846),(932,14020088509751603486811),(940,1117016417612955768),(953,15237433991081509568537),(967,77380440010367345700094126),(968,1445685719036272648),(969,8389099573),(975,7268841412844082880644),(976,1121496923267866774),(978,1040453574143418569),(979,3800466176181677580310),(984,1396163716932059167),(991,4464634531225322856468),(995,208915598884924),(1006,1544768760739938326),(1008,123710025072775),(1013,119860996194508),(1014,14295908421),(1015,68727597858861),(1017,8120606749),(1021,202318528716817),(1027,14020088509751603200059),(1034,6003855717101498032639014303055876),(1045,169328347815956),(1053,100617461899414),(1057,1711436585663037499),(1058,193520556802065),(1059,1736757),(1060,436900845800685585),(1061,194065480204308),(1063,68623545472857121149529425114755809284),(1066,29319661214948087363190792),(1069,118211594543302),(1070,3383639),(1071,26297162171447533185196057),(1074,3383607),(1076,3416445),(1077,3121505),(1078,309521886338974382107604516944),(1081,140753462083795),(1082,66498963579883554308505740),(1084,1396149973036736534),(1087,954847243776589854),(1088,15053034108739421585474),(1089,1013428127551529110),(1090,117112082866309),(1091,138003005120645),(1094,11363757328498918924313),(1097,170980568432720),(1098,136904701452472),(1099,463918595274367001),(1100,100617461948569),(1101,3579091739247999860758),(1103,3514721),(1105,53332622778428),(1107,7674552683927042113669),(1109,1013428127148458119),(1111,2809918),(1112,2629943),(1113,153933305790481),(1116,226505905651792),(1117,262470492037476332793191841836),(1119,7933005284632488460420),(1120,3080313),(1123,14765711573),(1124,114912388489348),(1125,2621631),(1126,792319407985621443576091656223),(1127,1878069770264739893),(1128,1044962121036120230),(1131,1121523315909484751),(1132,117111747322013),(1133,25233924149),(1134,105015642783906),(1136,3449209),(1137,122407650373614628820762655),(1138,544999330613223455),(1139,8121122878),(1140,1013396238090027144),(1141,3383655),(1142,981897982155833478),(1143,71939277553794800009076881),(1144,1819512527466643500),(1146,544999328264142868),(1147,136904768397465),(1148,21475860533),(1149,689133764974657566),(1150,85838345315539249942134796),(1151,1396146124410314777),(1152,20871364668),(1153,1013429776953229513),(1154,14295908557),(1155,3557007385),(1156,19864395781),(1157,40134724755476),(1159,162732620169241),(1160,905310946544763025),(1161,1396180210076278806),(1162,3407932),(1163,68726725247036),(1164,1121498015665127448),(1167,32987026735112),(1168,14430150852),(1169,1121512867863363608),(1171,1612349146651058246),(1172,8117414164280642871441),(1175,15385543892921121021988),(1178,4280036467407671468051),(1179,101716906410039),(1180,3449161),(1182,137454927200319),(1183,93700975464149376611794982),(1184,69823804902881143901438114),(1186,24697086032),(1187,202318528913481),(1188,169328817643570),(1189,3579082725450735730696),(1191,21475860509),(1192,1441237652867096600),(1193,3579091732649990471688),(1195,262474420603587145679784525828),(1196,3449129),(1198,24763482148),(1199,136904768413877),(1201,37783433390982036103757884),(1202,465523892287816603229916375061739807645702),(1203,15385147574505182167100),(1206,136901480063140),(1208,959366236768223379),(1209,19864657958),(1210,37783211994024354570174524),(1211,436900847075967036),(1212,4279923881266418958356),(1213,193520556802121),(1214,2951807853050911178760),(1215,1040455223410835663),(1217,138000387637410),(1218,8486502193434623328456),(1219,138001058799780),(1221,1711436586065756205),(1222,436889300593049608),(1223,360328107061985288),(1226,56629010030614),(1227,8301994201055870820505),(1228,3800466176181677760537),(1229,193520556818449),(1231,101167217918013),(1232,1477234008990990353),(1234,28522291280),(1235,1477234008990990404),(1236,14020088509751603462227),(1238,851279847053607069),(1239,1121520017038975136),(1240,3023201),(1241,23690453072),(1242,59380138213456),(1243,120410818732189),(1244,544964693916327958),(1247,2924841),(1248,101167217918125),(1250,436889300727177236),(1252,137452846440607),(1254,60150848751903525773131908),(1255,3481897),(1256,19792887201800),(1257,828761845628084316),(1258,136901815623861),(1260,153935319080967),(1261,7859114703555652665491),(1262,1013428126007681177),(1263,34086538362900),(1264,1396146123605008409),(1265,1396220899052937238),(1266,123709488251030),(1267,1396146124611698710),(1268,14295908445),(1269,1711466822836895851),(1273,522478037163106340),(1274,1612356293946564678),(1275,61964864567030738534408327),(1276,905324690909896837),(1277,3557179421),(1282,886427939687426152521410601058),(1284,14228070517),(1286,123709488152726),(1287,21475860525),(1288,12685009052),(1289,140754266480703),(1294,137453853196399),(1296,4058747620308933984294),(1297,8117414159882596360325),(1298,196819494158374),(1300,1013429776953188487),(1302,117112082342021),(1303,1121496923267915929),(1304,66528238559263),(1305,100066027610166),(1306,109961632350269),(1307,11438134369258574372886),(1308,9445732860525622345887),(1310,195719982514229),(1311,1396163716931960863),(1312,1024053),(1314,2621629),(1316,563008234047684668),(1317,19864592392),(1320,828762948696744071),(1322,24698019948),(1323,15053020599039849799746),(1324,12819292332),(1325,1950093276958892040),(1326,3014763),(1327,3023129),(1328,968373436358566035),(1329,1396149973036507155),(1330,66528238419976),(1331,14698602694),(1332,1711436585662906427),(1333,117112082858149),(1335,1612345298024710199),(1336,118211795869897),(1337,14942159953224739758086),(1338,14020088509750731038780),(1339,233652731060232),(1341,3088444),(1342,991292),(1344,62871559003799854209179781),(1345,193520556802125),(1347,122060489285767),(1348,195721459195972),(1349,36574286111353831040671766),(1350,208914994782268),(1351,563016480049487932),(1353,1711563579859804237),(1354,66498779337645890406187165),(1355,66524144721942),(1357,66522131382292),(1358,544999328264142856),(1359,122609975918622),(1360,959367336615452819),(1364,66522131365896),(1365,105015642390558),(1366,120960709206212),(1370,19949194611138482535448580),(1371,108312969494662),(1372,56628540071958),(1373,66498779292603296592953501),(1375,1126036261318672574),(1376,19864428549),(1377,8302034749398522790045),(1378,19792887185416),(1380,11437229051169768464409),(1381,1008926177594327196),(1382,563008234047684637),(1383,1783483730783207455),(1384,1013431426018992285),(1385,1044945627756765193),(1387,1076486768202145926),(1388,130857119236286),(1389,968389382095954055),(1390,12987985061900783788040),(1391,2951807851951399550984),(1392,563003835665645621),(1393,117112082858116),(1394,14295826579),(1396,981897982156275909),(1398,2941239),(1400,1337632867580674084),(1401,122609976639518),(1403,118211594215559),(1404,118211795820677),(1405,20892398829576),(1406,15237433991081979469849),(1408,9482671416008819392678),(1409,1044947826981871749),(1410,486442092378947664),(1411,9187491968584946090036),(1412,968375087236694163),(1413,68726725247005),(1414,16711950520),(1415,1711436585126076507),(1417,68727262117933),(1418,13221855397),(1420,8560329705973257519238),(1421,56629010030600),(1422,70125962606845551457730696),(1423,1884387),(1427,162734633574436),(1428,7859258841285797544117),(1431,999917328870596761),(1432,66526963810377),(1433,4464634536726639140881),(1434,828750302635237509),(1435,2150158273491347520844867620093956),(1436,202317388062737),(1437,66498779297092601159868569),(1440,60479649841232),(1441,101165808427143),(1442,959377234770362533),(1443,101167217918084),(1445,9187550532977523703905),(1446,1585320400987488287),(1447,8302034753246343700625),(1449,968391031162069127),(1450,1603345246266908708),(1451,3579091739248268337174),(1452,563003285842878486),(1453,4612208489315644809276),(1454,12617964804669589348377),(1455,999917328065290393),(1456,136904701649097),(1457,4464575984431777882137),(1459,436899746288967702),(1460,16712007905),(1461,30239120154632),(1462,14698586267),(1463,123709488251015),(1464,3375166),(1466,25233956985),(1467,120960574890117),(1468,991299),(1470,1044962122311262409),(1471,720660063086321797),(1473,991294),(1474,8389599294),(1475,29058588703),(1477,118211795476633),(1479,140754199961781),(1482,66525352976392),(1483,1540353673946349590),(1484,153933305774097),(1486,4464607518425262374934),(1487,123709354033309),(1488,3468235600881009205267),(1489,116010826244260),(1491,118211594543254),(1492,21475287071),(1494,1153058957453410463),(1495,140754200355017),(1496,1261048029516054545),(1499,11363757332347545362452),(1500,68727597359135),(1501,138003609215111),(1502,93091900341310668878880793),(1503,123709488275606),(1504,14765695123),(1505,69823399142073764716929186),(1506,8302030245798761529416),(1507,87971199107081),(1509,123709488251078),(1513,136904298635417),(1514,1540278906014343187),(1516,563003284634697757),(1518,10330568524683177787400),(1519,84627611602420354080899078),(1520,1540282755445891091),(1521,207264452149328),(1523,3800421132487614677014),(1524,1396163716931960851),(1527,1126026915335233695),(1529,8264857501485405077600),(1530,711647912471961630),(1531,202315508604967),(1532,999917329071923353),(1533,1540281106178498585),(1534,30830486416546749686530052),(1537,193520556818509),(1540,262463237744594294381683556356),(1541,202317522280521),(1542,1008926177124515936),(1543,9445746397716005118153),(1544,1261055728110739473),(1548,716156463525953660),(1549,11437373172956055117849),(1551,19864657928),(1552,262474119257666047147497807878),(1553,1396172513494884405),(1554,37782953658532082238308398),(1555,69520245219352135872135302),(1556,162734633574408),(1557,8080529675635695755414),(1559,3813863041891659532259938387156788760100937750),(1561,100067236438167),(1562,15089828501747556081668),(1564,175930249560109),(1565,1603345245595476013),(1567,274848683283127074027672223748),(1568,7895909108658213396501),(1569,1477228511432835079),(1570,5645383810372063952950),(1572,162732620152857),(1573,13909408048608418054221),(1574,98530332314965985953374214),(1575,1441203012210237461),(1576,1035941177416278183),(1577,33551491928950896100589612),(1579,120960574365829),(1580,6789122482486937419900),(1582,1819512527802261548),(1585,119860593524860),(1587,1035950523533221990),(1588,1459208065542299657),(1590,1819512527668027438),(1592,75566350228087963141791897),(1593,522476937315541028),(1594,140752388079727),(1595,725163654659670032),(1596,195721458909220),(1597,7047507516003296993437),(1598,169328347856941),(1600,9150598490336890331256),(1601,1261055728110739476),(1602,1117015316825890936),(1603,1126030763625930911),(1605,463924093772226582),(1606,563006583169646609),(1607,1013431426018943123),(1608,68724376190993),(1609,3579082729299630088217),(1610,24696946767),(1611,1396172513025105942),(1612,70126184003803232857030790),(1614,262474421489161483201370275844),(1615,202317522280465),(1617,62569327548896197049720968),(1618,1261055726500126740),(1619,180324806459409),(1620,233653603672137),(1621,8818399452329718177942),(1622,1950163645703176214),(1623,9150490368207477612664),(1626,62569327476838052316414088),(1628,1585320401457242129),(1630,262463237855265752722788368388),(1631,153937466564615),(1636,238049166671897),(1637,8302034753246343667857),(1639,170980970782773),(1640,10330568534580795744276),(1642,1261055729318748185),(1646,1153045213558153376),(1649,116561654521865),(1650,8523301086194899755143),(1652,66525352632340),(1653,1932097572630618143),(1654,8117414157133615865989),(1656,67103020796430335752716433),(1657,8302016734450324963473),(1658,21475270701),(1660,1076480171736342663),(1661,66525352632342),(1662,1819630178432098350),(1664,1008928926440464542),(1666,7674732831760427630725),(1668,1878122005187231797),(1669,169328817659957),(1671,120960574595205),(1673,74960780054225078624641049),(1679,193520556679197),(1680,21475287087),(1681,1819630178432114717),(1683,436899747228737567),(1686,33551602487808252008824862),(1687,855785096551489559),(1689,196819494297679),(1690,1012738318503066872746860396548),(1691,21475205149),(1692,1585320401255981085),(1693,792313664997628419433094897693),(1695,792313664997628419433094881326),(1696,15089733919008555704326),(1698,65894242622850079749456006),(1700,522476937315745828),(1701,463922444504342535),(1702,1059708713483270558811305730077),(1703,436896997510144025),(1704,4563894325),(1705,122060220833990),(1707,162730271121413),(1708,7932955736241568268441),(1709,7342659925882862485639),(1710,1013428127752904905),(1714,6715326495144419672197),(1716,7932987261437885997188),(1717,153933305790469),(1719,121508719853723),(1720,1010196854899879905402200621122),(1721,122060220711091),(1728,1787970838340345860),(1729,60479649685566),(1730,118211795525765),(1731,995412629462950021),(1732,1013427027972497541),(1733,14295793811),(1734,136901546704992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec21c853d0829 0x1cf40ca80fd0533 0x49e09387310826 0x8c589828d0b85) (w 0x219412c8979052a 0x19944348a8d0cc6 0xa362c982df062e 0x3d4146847b01b1)) (q (w 0x25e414a80230172 0x164c12c82df05fe 0xbfc0168023874e 0xa360ca81270122) (w 0xc6a14ac3250e7d 0xc963fe83fb0bfe 0xab446388950a7a 0x3f421c846f052a))) (q (q (w 0xa560ca809105fe 0x90436d83cf1609 0x360c1fd85cd05aa 0x20440987fd1492) (w 0x2c4c29e82ff050a 0x225405243a78b22 0xe9c052c0fd055a 0x24427f82ad112a)) (q (w 0x49c1468295032a 0x14f41888564874f 0x244c5348b130c86 0x7b443288690dc6) (w 0x173433186650cd2 0x2041d387470636 0x65404882ff050a 0xa56093828d052a)))) (q (q (q (w 0x24414282bd06f5 0xa6614c873c857b 0x14f414c80a50649 0x654093809105fe) (w 0xa5406e82bd051a 0x2a1c0e140a581fa 0x34fa07eca670972 0x19a4199849b0932)) (q (w 0x1cb453b898d1092 0x20409e847f00b2 0x194c0ee883d050a 0x1dac2d68787035a) (w 0xdaa093c25913f6 0x177c61982f70fba 0xe6c2a984c31392 0x49c06e8c1902d2))) (q (q (w 0x1dac142857f084a 0x16b43c3825913f6 0xb0c2d18520824f 0x27468280ab07a6) (w 0x5144c6806b0e5a 0xc51683310062 0x2b8c21985530986 0x1e1c0d681270b3e)) (q (w 0x206441283bd0b5a 0x7744058733050a 0xb412c89fb0ed6 0x65404880a5010e) (w 0x10841bc859e8063 0xb412c89fb0ed6 0xc404880a5010e 0x2502018c0a51032))))) (q (q (q (q (w 0xc43a640ab8402 0x2bc44b94031814a 0x148421981eb0662 0xd5c2a9858309d6) (w 0xef446c8c6316fa 0x16540ee83d90ed6 0x2443a68087005a 0xc60188525014a)) (q (w 0xc601880a51031 0x21e04d830f034d 0x21c16689ad0d25 0x22416640a582a2) (w 0x2592093c08702f2 0x1074331847710ba 0x15142f9831d122e 0x20405e815905c6))) (q (q (w 0x3bc5ac8069050a 0x4b20bcc05b00c6 0x2174371894f0806 0x19b432d861d0c6e) (w 0x5e435e86b10d6e 0x3bc142808100ce 0xb8c35e80bc82f3 0x5e4098891f0c3a)) (q (w 0x13fc077881300d2 0x20341b780310122 0x323c19540bd9032 0x1784407417983ee) (w 0x173205ecbaf017a 0xbfc2e7852103d6 0x37429284c10efa 0xdec2c1844b057a)))) (q (q (q (w 0x6561ad8091050a 0x10e40d3c2bb0061 0x7dc5b4819483ef 0xb42928baf017a) (w 0x6560778670817b 0x102c2028a291a89 0x1204108882483ef 0x19a4371856a8423)) (q (w 0x6a41678211063a 0x17442e780a30502 0x8f402c802b0a96 0x2c0c1dc81c5072a) (w 0xd0c1ab81690012 0xa1419685c90246 0x2ebc01881290122 0x108c2c185870a4a))) (q (q (w 0x1c21684250842 0xd7c14d83908147 0x14942c1842d0146 0x5a6003832a8147) (w 0x177c17b811716e1 0xc415d80dd0122 0xa3629e8b0a8423 0x84414ac4810ec2)) (q (w 0x1184231851312e2 0x4c0a3848708ba 0x10cc19c816904ce 0x11bc1a1835706be) (w 0xa52108c0a3110a 0x245a14cc46f090e 0x149429e833b059e 0x4c23784810b22)))))) (q (q (q (q (q (w 0xaf66c583390532 0x130c5f78c330a41 0x1bc18d42c38aa6 0x3022037c2e50eca) (w 0x17344ef89d10036 0x1bc41e876b05a6 0xdcc0ea8b45045a 0x2dc1428081059e)) (q (w 0x35ac5fe401b81de 0x30424d81170c2e 0xc5c4bb86630cce 0x3bc05b836f0036) (w 0x4c456984d28037 0x199c3358617113e 0x20f42a8876480df 0x83465f40c18a5e))) (q (q (w 0x20460485ef00b6 0x295c269420d850a 0x8346b5861d0d7a 0x8b40608c5d0c86) (w 0xb3c1b981d5168a 0xbf417c806f063a 0x4c22a84870036 0x149404084ff0586)) (q (w 0x362c19c80b708de 0x3bc00585c90afa 0xa1401881290242 0x2d1200dc4390122) (w 0x5d418383730436 0x4c2a98acb0a42 0x69c00d85f516da 0x2c6c58339057a)))) (q (q (q (w 0x28c2928091050a 0x32b435e401b8422 0xfa41ea84d30bbe 0x14840f580490726) (w 0x1be5be85530afa 0xe4c14883e91125 0x177c0f5804905ee 0x224c14740b78a42)) (q (w 0x172c279825707d2 0x1e1a106c1eb0a2a 0x16458e80570ad6 0x1adc30e86e30262) (w 0x68c5fa40578d7a 0x9541c981c5008a 0x349c02b84d307d2 0x118c05b854b041a))) (q (q (w 0x3c243845d08c2 0x3bc0378129120a 0x14945d7846f0062 0x1cc20b40578122) (w 0x68e1c683910772 0x2d020e2ca731a45 0x2dc1c9854b07d2 0x15c22e8461008e)) (q (w 0x1bc0d18339001e 0xc404880ef0652 0x844051888508de 0x2f45b0801b0a4a) (w 0x11e01681a7005a 0x7ac077893d0b99 0x146c290881b0afa 0x3c1ea83d70f4a))))) (q (q (q (q (w 0x149401880910772 0x124468800e80af 0x15c1c683930672 0x11c36b82990a4a) (w 0x28c44282110036 0x6e5b080bd005a 0x160c2118cf90a35 0x1494023c431086e)) (q (w 0xcbc2e44057870a 0xa145bb8bc100ae 0xd7c0b440578122 0x6c5e08b7700ae) (w 0x217c40d401b817a 0x70c5a540579002 0xcc41ed83dd00ae 0x108421b8ba306d2))) (q (q (w 0x343c2bf84190b06 0x2441a183290862 0xc1a037cbc10062 0x154c2ec85230496) (w 0x2c6419f85a30012 0x160c21184371746 0xa142188d0f0afe 0x2f04194806f0122)) (q (w 0xfec0368ade8013 0xc571406f9016 0x8dc4a040a38012 0x2c455d804902a6) (w 0x25c0d780ad02f6 0xedc1df86850e46 0x1df421b83310682 0x12042bd84910ec2)))) (q (q (q (w 0x200440d806d01de 0xc00680310122 0x12605184210012 0x26b417882ef0155) (w 0x63c2ed4097801a 0x2c5410e8161011e 0xefc04b817f0502 0xc5e084370682)) (q (w 0xcc4102806e811f 0x4a415d80ef086e 0x108c024808f0157 0x244051857f0b0e) (w 0x242024c0090062 0x1042051c0310156 0x2400180490b46 0x1242c18ae28093))) (q (q (w 0x2bea024c0090006 0x2b8c2c1851f03d6 0x3bc400806d0006 0x2401880911036) (w 0x273c26b40b78092 0x2bc38e81310c32 0x26b414081e9046a 0xa6c0f58201009a)) (q (w 0x160c1a083bf0a3e 0x2b8c21b80470b0e 0x2dc15d80ef0146 0x3401881290122) (w 0x11e02480090006 0x10846a98af71601 0x1242d28009008e 0x2bc38e8130808f))))))) (q (q (q (q (q (q (w 0x3bc14081e9046a 0x1242aa89ac8093 0x13c006851d0146 0xedc2c180550096) (w 0xc2c3800f077e 0xaec5ae86a30c3a 0xd94211833100ae 0x11c1a1800906ce)) (q (w 0x15601880910832 0x21cc17883090989 0x168c05580490bb2 0x1a8c30e80550a1a) (w 0x15c5a382bb16ba 0x24419883b7077e 0xd0c001800d0062 0x15fc1b3804b009e))) (q (q (w 0x108c00784190b0e 0x10dc004804706ca 0x235c21840098862 0x52c3af400d8012) (w 0x6240c38a4b0ad6 0x18944ac86e3037a 0x198c3338669030a 0x197c18d872103da)) (q (w 0x1dec03682ff1922 0xea43ff881f032a 0x125c3f084af096e 0xc404882850102) (w 0x13844648436808f 0xca42f080470093 0x1d3a023c0091782 0x23a025c75b0186)))) (q (q (q (w 0x15fc20c858307a2 0x253c0258ae308ce 0x1ba436e866d10ba 0x22bc223404f81de) (w 0x23c2ec834305ee 0x119c2bf84190b06 0x1374332405595c6 0x23e172894f00af)) (q (w 0x15ac2a580550096 0x1f8425b804f01de 0x122025c4970952 0x12a024c0090bc2) (w 0x131c24080470bc2 0x2f0419480910062 0x2ba2023c0490012 0x10c4211843707c6))) (q (q (w 0x6c004800d008e 0x343c5d14009805a 0xb943af400d8862 0x1262168b28808f) (w 0xf9c04c809f0381 0x16442e1404b89ce 0xb3c18b866510d2 0xbdc2c085af0502)) (q (w 0x235c2dd85d714d6 0x12cc2a984c70902 0x23b2027c5e108de 0x2b940278055801e) (w 0x206a027c4890906 0x3bc5b3409f8576 0x158440540a38576 0x28c14a40ab9002))))) (q (q (q (q (w 0x11bc01880ab0122 0xb400d8009009e 0x2ae25687768147 0x20469380af8f0e) (w 0x1b424840b7850a 0x2dc05ec8010efa 0xa044d680b79392 0x10cc1bc8033013e)) (q (w 0x8f42be858315c6 0xc404884e90aa6 0x2dc04f40c3800e 0x1241bc8987135a) (w 0xc4048842d0066 0x30c2d18411000e 0x123c2378ae500aa 0x2ba024c04f090e))) (q (q (w 0x179c4e480bd1926 0x27c2bf85870832 0x168c02489210866 0x24414280310102) (w 0x2b9402a80c3000e 0x11bc0278487091e 0x1ac44bd87768093 0x125c17b8afd04da)) (q (w 0x154c2eb85d91392 0x349c055806e816f 0x28407782850102 0xcc4140817502ee) (w 0x15fc2c0843314d6 0xeec04f846f016e 0x123c57280550092 0xc4048804f090e)))) (q (q (q (w 0x1604535828080df 0x2ae2eb88730143 0x2ba050c57f0141 0x2842ec82f704da) (w 0x1bc4d680ab0986 0x11bc00382850102 0x1241dd809f0aa6 0x121c2478ae500aa)) (q (w 0x1be0488031009e 0x130c2ee8c7b0155 0x154c04f806f017a 0x1c01880910776) (w 0x121c2478ae500aa 0x240518049009e 0x203a004c01b005a 0x2401884390576))) (q (q (w 0x353c3fe4049805a 0x244024809f101e 0x2400d802d0062 0x12dc51b898a8093) (w 0x18d44878c090bc2 0x3bc14280810cb2 0x1a2a027c0910062 0x1be62181f11992)) (q (w 0xc4077861d0261 0x1d2435540a18122 0x1c341c085e51526 0x28434586a30d92) (w 0x183c20e82c9068a 0x15ec26382850102 0x1b4248853d01de 0x1be048803100de)))))) (q (q (q (q (q (w 0x1bc17589bf1581 0x16e2037c53d0062 0xe042b5826107da 0x1b8c42182e31582) (w 0x175443289cf0d0e 0x1854309861910d2 0x3bc27f806f19a2 0x1be29e80310122)) (q (w 0x15ac53183c70b71 0x210c02783231496 0x219442e89cf0dc6 0x186430d86c110d2) (w 0x3bc27f86150c26 0x14f4018806d0122 0x1de403783350262 0x24407785910922))) (q (q (w 0x1204409803100da 0x1ff402484c70012 0x1e3a027c0090036 0x19a2037c5dd0aaa) (w 0x13841f4831b134a 0x1234585875c8143 0x28e23787eb0a7a 0x284051846101f9)) (q (w 0x17841dd8b0d0042 0x121402a40a1895e 0x282055c48d191e 0x1784257806f05ee) (w 0x4e009805480df 0x6c027806f1019 0x203a024c0490012 0x2404880311a9e)))) (q (q (q (w 0x1ff40168031013e 0x1245b4801b0012 0x1b2c5b4880e8037 0x24024801b0062) (w 0x39c0984009805a 0x11c42d8886c8037 0x11cc5ab40498932 0x1b427e404f8932)) (q (w 0x9bc094893680ab 0x16ac01880910012 0x1ab437f406f8a4a 0x187c0a7864a813f) (w 0x38407580190002 0x4b447e816b01ce 0x193c30d86210266 0x20444682e908f6))) (q (q (w 0x34c0488259050a 0x2064000c0310012 0xc40378ce28033 0x2da40e18b0c8143) (w 0x1144001857f00de 0x1de4258811108b2 0x24401880dd01ce 0x203c406812b0f2e)) (q (w 0x2234327861b0142 0x24412c80190902 0x66004803101a6 0xc404882c70011) (w 0xcc42378aac8143 0x34c0ee84f50ace 0x1944386864d0d8a 0x2440048259111a))))) (q (q (q (q (w 0x28440d84810062 0x2a7c28b40198032 0x24412c80548143 0x4405800901a6) (w 0x600c803100de 0xabc5d383270239 0x24414280050006 0x6621080310252)) (q (w 0x64210806f15c5 0x2200cc76b1032 0x400c80559482 0x429580088003) (w 0x6625480128003 0x2402a843d0901 0xc4000843900de 0x26bc66e80aa8003))) (q (q (w 0xeb462940098bc2 0x29a018c55f0aca 0x204202ac0131452 0xcf464c406f8002) (w 0x29e2108d5c8123 0x2be00084a9070d 0xb205bc84b09a5 0x130c67840bd84fa)) (q (w 0x3862bf84328187 0xb2073ca750949 0x164c2fb40eb826a 0x44623882ca81fb) (w 0x4761d084b91309 0x2d1a095c2670059 0x4d62188587001a 0xb20a5c2ab14a1)))) (q (q (q (w 0x103c679414f93aa 0x586178802c82a7 0xb20b4c1e50059 0x9fc016416b855a) (w 0x5fe154802c82eb 0xb20c2c2810059 0xa9c01641878506 0x63e131802c8313)) (q (w 0xad20cac2650059 0x26b401641a384de 0x70e4b6802c834f 0xb20f2c8f70059) (w 0x270401642019132 0x316062802c840b 0xb2106ca610059 0x49401642118bce))) (q (q (w 0x326064802c824b 0xb211ac9710059 0xb34016423d93a6 0x9564cf802c8497) (w 0xbca131cb8f0059 0x9bc4f5426584de 0x9be215802c84cf 0xb213ec9870059)) (q (w 0xfac016427f9746 0xa0e4af802c8503 0xb214ac4490059 0xdcc01642999076) (w 0x296052802c8537 0xb2093c1270059 0x340164097812e 0xa9e5e9802c801b)))))))) (q (q (q (q (q (q (q (w 0x205a016c1350059 0x123c009406f80de 0x3540f14135890e 0xaa62f185dc83c7) (w 0x12cc607853d0b69 0x2bc21786bb0e9a 0xab63a5873f0bc2 0x2452157c0211081)) (q (w 0x23c3b442b589ba 0x20d215ec2af0577 0xb0e2a5855313e6 0x13402a85230a4d) (w 0x75416183e7008a 0x7dc007818506b2 0x12d41de85870b06 0xb3c16f8bc10862))) (q (q (w 0x1c15e848b056a 0x14f42c8842f0eb2 0x6542c4400f855e 0x155c103404d8b6e) (w 0x8d4194804b0132 0xe0c1c5804d02ba 0x122c0e0833d085a 0x12cc20284e7181e)) (q (w 0xe3c03983288097 0x362c43983dd0e36 0x5c40e0804b0866 0x16942d480010242) (w 0x122c20284e7014e 0x2bc00984b3181e 0x1d8a025c5e1085e 0x16414687551636)))) (q (q (q (w 0x176c1ee82f7071e 0x421980e110e6 0x303c245846f080a 0x10bc05780130966) (w 0x1b04544404d8bc2 0x1560f982150c5e 0x1c4a053c28d0ec5 0xa343aa4121851a)) (q (w 0x484053806700aa 0x12c128804d0662 0x122c2378001163e 0x2bc00984b3181e) (w 0x1992025c42f0bc2 0x34c026c31d01fa 0x486520826280ab 0xab400785e10096))) (q (q (w 0x1014481400f855e 0x4862f081208097 0x20343e580e91571 0x28a0cac06f0ef2) (w 0x12dc27084950736 0x1784057804b032a 0xab4157800f0242 0xd5405184e08243)) (q (w 0x2bc0258121095e 0x28e157800f0bc2 0x1de40f9806716d5 0x138c03787cb0e3e) (w 0x240de81b11482 0xabc00782ad0146 0xf2454988ba8013 0x14f42b58565048a))))) (q (q (q (q (w 0x69c494824a8147 0x48645889e0815f 0x136a0aec46302b9 0x21c0d3419585aa) (w 0x17c2f74127824e 0x29c4009405f9812 0x70646384890906 0x35cc228813702e9)) (q (w 0x7de0868298826f 0x81e0f880f5051d 0x8d6411852b054d 0xa2a128c2ff0ef5) (w 0x7cc17f85590caa 0x10cc12b87cd0662 0x16440758587031e 0x440e802d08de))) (q (q (w 0x2094295880d1046 0x1f3417f8022805b 0x4a401682ab02d6 0x8d440d88251046) (w 0xb616f86408047 0x1d7c3f1881f1599 0x206c011877b035a 0x1f32011c825046a)) (q (w 0x37435288fb1572 0x20743ff813f13f2 0x14ac0b580230002 0x5ac0cf40239046) (w 0x8c1b7852b046b 0x276a011c8230002 0x122c41742638256 0x1f62156c2df0e0e)))) (q (q (q (w 0x1e1a157c75505d2 0x2094396882f1666 0xba423d80fc856b 0xaf65f188da81fb) (w 0x27d2161c0531ab5 0xb1e2e285c30ab6 0x4e609c8cbf1a81 0x10fa164cbfb066d)) (q (w 0xd3442e88eb124e 0x324a165c49b0a9a 0x21ac23b85431352 0x612166c49d1806) (w 0x1a3a0b4c16102d2 0x2fdc11242d3891e 0x160028d64844b 0x23c2177c5290b49))) (q (q (w 0xbe4142808100be 0x94418d405f85fa 0x1e7c14c4251836a 0xa661408d0f086e) (w 0x7c29f85f30ced 0x2e1200fc4fb09f2 0x21cc22642f185ee 0x178458684af052e)) (q (w 0xa5e0008b0d07c2 0x302a179c4571031 0xd6c5e543078a96 0x140465486188647) (w 0x1b44e2890b0266 0x14f40e48b74864b 0xc9e09581748393 0x259a195caed14dd)))))) (q (q (q (q (q (w 0x5b4332856d0ae6 0x160405e416d862e 0x5140158328862f 0x7cc5ce432d9686) (w 0xcce0c783b2865f 0x1aca19bc1f3131d 0x7740e6433b81fa 0x130c6c3819a839b)) (q (w 0x1e7c0e886948337 0x5607f8109002a 0x210c19fcd2d0ad5 0xd5621c8510869b) (w 0x99a199c1890665 0x6e45bf42678a6a 0xd7e0d789f686af 0x5e212dc59304b5))) (q (q (w 0x122c5a7417995a2 0x1de155807686cb 0x1b6a080c0070201 0x455f43678a62) (w 0x95616f825486d3 0x127a129c32104a5 0x126c1624321835e 0xdae29885b8858b)) (q (w 0xaa2008c0110149 0x12ec0e740a58002 0xaa623884d4839f 0x22093c1af024d) (w 0x6bc05740098b2e 0x71e0ed81c6815f 0x27a0edc1c10a1d 0x1644075409f8a7e)))) (q (q (q (w 0xdce20f84f081d7 0x1604102822b062d 0x63c0c480bc8457 0x19142bc804286f7) (w 0x14645af427584ea 0x16040b443818bbe 0xc3c2aa80a482d3 0x6640b0808c8707)) (q (w 0x20c2046c1910612 0x2ea20b0c8390002 0x66617f8c231162 0x242184c2df176d) (w 0x11405840038006 0x9fc21a4045816a 0x2c602c88e88123 0xdca05ac4830025))) (q (q (w 0x362c36b43738a7a 0x11941ae438595f2 0x1b5c1238b1f04d6 0xce46b48bc3089a) (w 0x108456d879d067a 0xe1e6c38b76848f 0xe1c533848702ad 0xdcc379415794e2)) (q (w 0xfd21c5c58d0b36 0xc2c10441038206 0xe3e584838d853e 0x1d4194816504d6) (w 0x596086814100f6 0x1f3a1c8c2ff10f1 0x374086882700fe 0x299c214834306b6))))) (q (q (q (q (w 0xd60f98034872b 0x314415185d30b51 0x43459782ab089e 0x241460642a38002) (w 0x1084000811d0e72 0x209c2768ae08737 0xcc4463846f0002 0x5dc04343a19242)) (q (w 0x6141258d6f0e46 0x177c2c08169191a 0x2b8c002808d1b0a 0xe6c40088270f3a) (w 0xf7425e89210662 0x10c42478c0d10b6 0x408e84210742 0x70a002c82d050a))) (q (q (w 0x1f3a0b4c113156e 0x216c1b18169000a 0x10c42478921181a 0x1084000811d0742) (w 0x2812002c82d0736 0x14a20b4c6cd07d2 0xbe40e343638002 0xbfc4808a3e838f)) (q (w 0x52c194439b83e6 0x2c9a0a5c587084a 0xa2c5f481f9038e 0x191c3268865139e) (w 0x309a0e3c1f304b2 0x36320fcc0c51422 0x23e3b0816b011e 0x63c1bd8a5103f1)))) (q (q (q (w 0x23943e741f98312 0x10a42c582e5021a 0x10841bc8c0d105e 0x4721d0cb8b0efa) (w 0x20bc565858b072a 0x108448283a10842 0x23e047882d0ec2 0x29bc2a58577127d)) (q (w 0x7cc43288eb0a12 0x16c40ec8030823b 0x1f1c08d8b0b100e 0x199443485910a7a) (w 0xb9418e86690dc6 0x91e1238384872b 0x32f2195c32b1845 0x2d4c194438581e2))) (q (q (w 0x36140e143a1939a 0x108456d8246874f 0x9ac089838e848f 0x9ac1c682a08227) (w 0x1d403d86d701fe 0x1aaa150c2ab0002 0x9f42ef438d875a 0x2fcc4fc81930322)) (q (w 0xe6c16781868323 0x7542a581910efa 0x290429e8c730d9e 0x13b40f9882f0b22) (w 0x35220c8c001104e 0xcc08d829d02d2 0x5d416788dd03aa 0x14f40c7814f040a))))))) (q (q (q (q (q (q (w 0x1e7441785911482 0x1b5c000882709da 0x6443e7810901fe 0x75419340338282) (w 0x1644520853d18e6 0xca40008827105e 0x1d4150807b0f9e 0xc140b540338066)) (q (w 0x14a432440338066 0x200436987cf0002 0x8d400088270066 0x25ca019c0330002) (w 0xc8203dc56b0482 0xd9c6254109826a 0x110c1e58440829f 0x96c15c839882d3))) (q (q (w 0x29920c8cc250a86 0x95418e4193978e 0x20b211ac189031e 0x239a120c03314fa) (w 0x6142c0856b1426 0x162c2cc86f90dc6 0x7544978c7884b7 0x90416782df04b6)) (q (w 0x1bcc360880f0bc6 0x20bc2c5853d0b32 0x1f62019c033105a 0x2d2120c837112e) (w 0x1d8a05ac431120a 0x96e41b8745177a 0x62150c4b30025 0x3fc13740198966)))) (q (q (q (w 0xc16019881a8573 0x15fc5dd8ad70895 0x20f2190c5db0bba 0x1fcc3b5426784ce) (w 0x22c04c8012864f 0x1c52022c0450166 0x4a04cc1bd0362 0x2ce0d98c2b0186)) (q (w 0x2d3434183ad0591 0x1bc442e86fd0c3a 0x23d21c7c6fb113e 0x9de2c782771a5e) (w 0x1d0a164cc030591 0x8c41b5439b860a 0x327c26883c705f2 0x19b4200831b1672))) (q (q (w 0x1b8c37d889f0dfa 0xe62118c59d0df2 0x32ac10f439987da 0x82210dc21b0616) (w 0xd0c08e421f8136 0x47622684510afe 0x177c152824f0411 0x28c43c3424f8586)) (q (w 0x325c06e811c8587 0xea60dc868e8617 0x7b443c83850a75 0x196c103829305fe) (w 0x2b3c5c1420784b2 0x18c33685e919ea 0x2aa437e80df01ca 0x356206fc5a11536))))) (q (q (q (q (w 0x232c14f40e58702 0xa4e0c78189021a 0xa4419782f71439 0x7cc2d086fd0cb6) (w 0xcbe51181848523 0x15fc2ef89e30a45 0x15fc5e543818b06 0x12bc03f82910686)) (q (w 0x1bc4257811d01ba 0x2fbc0d342918b36 0xa4055818510ea 0x15fc2c383610056) (w 0x27942148451027a 0x25425784690652 0x1d3434c872e8053 0x69c13e8bee8057))) (q (q (w 0xe1629e86f486c3 0x2794506857f049d 0xd840c3424f895e 0x158a1d9c4af06c3) (w 0xfb41bf83b7879a 0x16c2f4437f80da 0x37c56780cd03ae 0x1874300866d0636)) (q (w 0x29f416d85a10dfa 0xa4c288873e81bf 0x29f437e82df0cda 0x1f2c40c84390b42) (w 0x11dc5414293901e 0xbdc072824e8773 0x15fc2c388190c56 0x12bc0fb810d165e)))) (q (q (q (w 0x7de47c881881cb 0x1c7c5068179169d 0x1ff403388ab1106 0xa940f5890f042a) (w 0x11bc22d4179895e 0x1c7c05d80bf169e 0x17b430688b301b6 0x1d2408c875d1026)) (q (w 0x14f405187fd0b62 0x35ac0988a9b00da 0xb5417b817901ba 0x63c18e831b05c6) (w 0x204c4a7875d03ee 0x18dc30e84af0fbe 0x1b8c37988690d82 0x1cfc40c8a090df2))) (q (q (w 0x168437e866d01ca 0x1de205dc7cb0526 0x2fe06e8107152e 0x8344a384270ff9) (w 0x52418e40db835a 0x2fc11080da81cb 0x2ea43bc86f90dc6 0x2dd437e866d01ca)) (q (w 0x89c28840bf8176 0x10e440c80bf0e7e 0x81c3bc40bf901e 0x404158801713ba) (w 0x204c2cb830b1022 0x2fc25782850fbe 0x166c37e865b0de2 0x17a06dc0bb0b1e)))))) (q (q (q (q (q (w 0x204c3158309019a 0x102202fc25903c2 0x20441ad8a0d01ba 0x204c02f87fd0522) (w 0x18dc33680bf0fbe 0x194406d873f03c6 0x2ec12c859b0dfa 0x39202fc8190b1e)) (q (w 0x41c08e88110052 0xa62578797036a 0x2fc0148a310ef1 0x19b4378858b00be) (w 0x2ec40c8b750dfa 0x2ec5dc88188053 0x7541d9881081b7 0xacc6248c290eba))) (q (q (w 0xa143cb8597129e 0x18dc336805f017e 0x2ec40c8b750dfa 0xa6014873f00da) (w 0x3741c0853d14a9 0x20441ad8323141a 0x1de401487fd0522 0x162c05f84af01b6)) (q (w 0x1be437186fd0cb6 0xa605d881916ea 0x544235821f0341 0xdb4176832904d6) (w 0x73c061801306be 0x4c1b682ec80bf 0xca403c8085196a 0x73c02f8115021e)))) (q (q (q (w 0x2ee0ee85fc80bf 0x2fe25d8155024d 0x5640ca82450ad5 0x1bf4336831b14fa) (w 0x1be437186fb113e 0x308469a40db8b42 0x3961f783f714ae 0x204c40780db1031)) (q (w 0x406014880d0fbe 0x4140d4834b18e1 0x11bc0178874821f 0x61c34a80ff08aa) (w 0x6ec14f80a3047a 0x52417182d505ee 0x62418e831b059e 0x1f7c409818f0402))) (q (q (w 0x21a436086fd0cda 0x2dd437c86e30de6 0xbe42381011032 0x12841b38c250abd) (w 0x97c0f681f30796 0x28fc61c81171516 0x162c17f80f70f62 0x1bf432d866d0de2)) (q (w 0x4565ba86f90dc6 0xa1c532820b041d 0x32541b541178512 0xbe40f9853d0ad6) (w 0xe403085ee8233 0x317408c8be914ca 0x1be4371865b0b16 0x1f2c5ba86fd1026))))) (q (q (q (q (w 0xa44068819005e 0xe3422040618fbe 0x16c42b28c950b8a 0xb8c4c585450ae2) (w 0x204c08b80610233 0x18dc32d858b098e 0x1bc442e86f310d2 0x1de40da86f90dc6)) (q (w 0x1f7c01787cb022a 0x40440c8b750dfa 0x18639f8029101a 0xca465386230ff9) (w 0x64a08bc01706a2 0x6940a881171812 0x45e0da87df1026 0x37443f801704c1))) (q (q (w 0xc5430882d5022e 0x162c40980611872 0x12dc37d86890cb6 0xbc3e581150ef2) (w 0x19b44a7875d0fbe 0x40440c8b750dfa 0x232c39f8029101a 0x20645ba86fd0cda)) (q (w 0x14dc6ab8a64802f 0x197419440618512 0x2aa08bc77910fe 0x45c4538ced013a) (w 0x2fc18e8153059e 0x12dc3cb875d0022 0x1c7c39f8779036a 0x2ae1e380e6813b)))) (q (q (q (w 0x309466583450ff9 0x106c54785c108de 0x2ac22084450ae2 0x19f4030809d05ca) (w 0x131c4098c5d0c7a 0x1bf431b866d0b16 0x1bc442e86f310d2 0x12dc5ba86f90dc6)) (q (w 0x203440c81150ef2 0x1c7c08087df0052 0xbf417c82f7002e 0x1cfc01787cb108e) (w 0x1841d68690802f 0x16c42b28c950b8a 0xb8c4c585450232 0x162c2638813002e))) (q (q (w 0x1bcc43486fd0c6e 0x1be437186f110ba 0xbc3e5811516ea 0x203408088190e7e) (w 0x19b418d87df0052 0x5e40c8b750dfa 0x21a43608bfb0145 0x1b8c378885d0de6)) (q (w 0xb54171831b0df2 0x2dd437e866d063a 0xb54030c33f005f 0x204c18e831b05c6) (w 0x1b8c37e866d0fbe 0x203440c8b750df2 0x2f7204ec0170052 0x296a051c0631212))))))))) (q (q (q (q (q (q (q (q (w 0x2f541e3835300da 0x7cc0f88c090bca 0x46462e867b05f2 0xe42f740ab81de) (w 0x31740558be914ca 0x3bc51881190cb6 0x1bc442e86f90dc6 0x28c2c586f310d2)) (q (w 0x2dd437e861d0c6e 0x28c408c80a304c2 0x18dc30e865b0b16 0x217437988690dfa) (w 0x2dd437c86e30de2 0x5c04e803981de 0xa440684c71032 0x5e08088130fbe))) (q (q (w 0xa637e866d141d 0x2761f283b706a5 0x111c251814f11c5 0x654478867f013a) (w 0x15e40f681f303e2 0x3dc3d88a3f0ae6 0x1bc442e86fd0cb6 0x27616a86f90dc6)) (q (w 0x2ca051caab0fb1 0x77413a40ab820a 0x39e24d8cb88167 0x406518856d11fd) (w 0xbdc08ac3070bb9 0x1b8c37e866d0636 0x2cc424b85a10df2 0x1f641c88786822f)))) (q (q (q (w 0x5261728a7a8233 0x1f2451982c706ed 0x10ec3aa414f8fa2 0x26e43a641518f9e) (w 0x4043be41538ed6 0x2d2080c65b0f9e 0xd7205ac42112fe 0x556003815711b2)) (q (w 0x2b2a0a8c1510e6d 0x2e2c08c4147828e 0x196c22680dd0233 0x5c210859b0dfa) (w 0x45a0abc2270b1e 0x20bc2cb880b0bc6 0xc2c12d4117844e 0x1bf4378865b0ca2))) (q (q (w 0x5540a9859b02a2 0x45c28b844b01ba 0x163c00b842102ae 0x269c2fd82bc822f) (w 0x16841fd86fb0d12 0x354c1a1838b1016 0x45e00b81170f4a 0x5c08b838b105d)) (q (w 0x5c5fc874c822f 0x544229880a82a3 0x45c00b85a10842 0x3740aa815282a3) (w 0x2fe421085170896 0x33a20a9c017022e 0x168437e806d03ae 0x544400874302af))))) (q (q (q (q (w 0x5c08b8bf902a6 0x168437e866d11f2 0xd0c19889a6822f 0x1a2400b8d531242) (w 0xa520a8c5a10df6 0x54e08b8355022e 0x1dda0acc5110e79 0x2dd45c586fd170e)) (q (w 0x5c0a887c90e7a 0x54608b835502a6 0x10c40958b1f028d 0x2be422588bf02aa) (w 0x51e00384210f4a 0x1b8c2cb85e30229 0x54c17885a10df2 0x51c0a88bf902b2))) (q (q (w 0x45608b80170872 0x1fc0098379104d 0x23c1a1848701ba 0x354c463844d120a) (w 0x1f3c00b81170842 0x23e08a882f0b16 0x1d840ea8361104d 0x19b44a78c491852)) (q (w 0x51c400806d0c6e 0x165c1598017022e 0x1bf404787430202 0x4543e7882f16ea) (w 0x7f407d408f800e 0xadc117895700ba 0x312418d89090172 0x33a418e8131121e)))) (q (q (q (w 0x19b414287e71052 0x168437e86370c3a 0x5c5fc874300da 0x17608a8439011e) (w 0x23c02e82471001 0x1d3202ec017022a 0x1745df80dd0232 0xdcc37e865b002e)) (q (w 0x23e2d080170de6 0x122c05cca410ed5 0x187409780d3086e 0x1b419885a10dfa) (w 0x2efc06e808f02de 0x5c02e8d530686 0x3ee0a78294811f 0x2540df8d050651))) (q (q (w 0x3ec03f87450e4a 0x3740e0837d00d6 0xf7c23781d3177e 0x23ac379886907a6) (w 0x166c37d86890de2 0xcc40b782950b16 0x4c4bf83431242 0x23c2188483120a)) (q (w 0x5c2108d5316de 0xd4401407f80ba 0x166c2188bc512fe 0x1fc3e4880b0b16) (w 0x2efc06e84210382 0x5c02e8d530686 0x1fe67d874c806b 0xd45fc81d30055)))))) (q (q (q (q (q (w 0x23e2c5801700ba 0x1fc04787ed02dd 0xd0c5df80dd0842 0x5c01a8bf91aa6) (w 0xe54401403580ba 0x74c218875b03b6 0x70401a87db1016 0xd600b842100ba)) (q (w 0x12e400984211209 0xd601a8017097a 0x205202ec1d70d79 0x1b2416d82d10c6e) (w 0x206203fca3d1aa2 0x23e520846f118e 0x2e000800b0225 0x22ea04aca411081))) (q (q (w 0xb9c31e40fb87ee 0xfc4267410185ae 0x45600389828227 0x28e208bc007034d) (w 0x1c1084119800e 0x51e003824a825f 0x49a0a7c0071675 0x1c4cb4127800e)) (q (w 0x2be00380ae82a3 0x520a9c007117d 0x1c1154015800e 0x566003829882ab) (w 0x2320b7c0070741 0x1c10d408d800e 0x1e00380be82f3 0xc9205fc6b902bd)))) (q (q (q (w 0x1b4408897b00ba 0x140c1fd84ef0002 0x1762858095011e 0x1416f80550ec1) (w 0x1d0c04a8481011e 0x15602e880f00ba 0xc842d4829702e1 0x15400084af0bc2)) (q (w 0x1ce41514055812a 0x1f2a02ec421021a 0x290441b408f878a 0x29043c3410d8002) (w 0x4360868b8b0332 0x130408e866303ed 0x20440cc8779020e 0x129a086c001021a))) (q (q (w 0x154086808f00ba 0x4d425a4055812a 0x2b2406e80a080bb 0x9640f983ff199e) (w 0x290400087d9106e 0x1743b540a1908e 0x108456d8a41120e 0x140c050884714e2)) (q (w 0x10202ec09500aa 0x129a020c62d05a2 0xb7c02640a1821a 0x2841558164809b) (w 0x15604a805500ba 0x42202ec02704a5 0x462050c4bf19ca 0x126c1c188bb045a))))) (q (q (q (q (w 0x22e2084c4c7092e 0xdd2086c2cb07de 0x17fc18e41198096 0x9640f98574823b) (w 0x1c1415f86b282bf 0x254a0b2c3fb0996 0x4d41d441718692 0x1ac1fe81708327)) (q (w 0x5c6657813c80d7 0x5ec13282370339 0x22c0d6848f0326 0x85c01d86448117) (w 0x2564371809f12e6 0x199433386690d82 0x27e0ee82dd063a 0x258a0bdc349066d))) (q (q (w 0x64e2c982e908f6 0x20941fd833b0625 0x66602a80231882 0xfec0008239106d) (w 0x1b8c6298562833b 0x1adc2d985450a86 0x1264269819312ea 0xfec2c9847b02ca)) (q (w 0xf643e887d9055e 0x25400080810332 0x309462982248333 0x151447586e3068e) (w 0x1adc2b785b10b66 0x64c4ba8b5b0d62 0x164c174847b09a6 0x1f8c40e882507f6)))) (q (q (q (w 0x68604a800100aa 0x441b82e917b1 0x34c0368302834b 0x14120d3c3fb0692) (w 0x314c47586e317ee 0x1ac435b849b184a 0x15bc2d985450a86 0x4444ba84d302ca)) (q (w 0xba40b2c47b0326 0x69c18f874d0b26 0x2541fd81a50692 0x6cc39641938342) (w 0x1e1c49c810f1342 0x125c24e86670146 0xd2400088a3063a 0x64c0d0819d05ba))) (q (q (w 0x43e04a8199050a 0xb74087859302c9 0xd241fd8129063e 0x2540d08193033a) (w 0x44cc8762821f 0x59604a80550ebe 0x3e424d82fd0321 0x71c08e802d01e6)) (q (w 0x4440f98be71146 0xd241fd87650eae 0x1dac16f80010ec6 0x6ac381411184b2) (w 0x1604134826b02f2 0x5e6318830d020a 0x424b849d0e9e 0x26cc26841918556))))))) (q (q (q (q (q (q (w 0x4443aa819107f6 0x1d7c3b581650e5e 0x43e04a8055021e 0x33c06b8865032d) (w 0xc74026802d0cc6 0x1f6c12c8b1303e6 0x2540008803100a 0xba42c980550ffe)) (q (w 0x43c405875b08f6 0x3f4332894e805b 0x1dda069c73d01a6 0x424b849d02f2) (w 0x327416340fd8556 0x227c2e184cf0b62 0x199433588eb10d2 0x33c06b85430cc6))) (q (q (w 0x3f40268b0b063a 0x11ec01687c901a6 0x202c3ad859305d2 0x43c40288030ffe) (w 0xb604a800100aa 0x20043b084e50901 0xb404a80550736 0xb41b7809e805b)) (q (w 0x8c3a0402d8172 0xb401080948047 0x19bc634402d9482 0x27e2038012809b) (w 0x350437483b100fd 0x77456281d701aa 0x1b0436f83b08173 0x18c00f8c3500fe)))) (q (q (q (w 0x266424c849b0172 0x13b42ca80ed01c6 0x186c5ef40cf83ba 0x35431a839700fe) (w 0x77456282170172 0x1b7c24983b08173 0x1fc35f86c110ba 0x2744031801f0be6)) (q (w 0x165427681dd126a 0x20f43fc84b5006e 0x20dc64589991016 0x6bc02f40378002) (w 0x402a87870146 0x17e3ec802d012a 0x7c39686c719d6 0x24d44e8806700b6))) (q (q (w 0x165427681dd07fe 0x202c3fc803708de 0x209400088371332 0x2e200fc09500aa) (w 0x38c4cc80cf021a 0x17c396806701da 0x202c00f80ef01d2 0x1fe441b883d1332)) (q (w 0x15404a88250002 0x7c2408094803f 0xde0d68a2e803f 0x317438785690655) (w 0x3642f7882b18da 0x71c51080650a9e 0x7cc07c817b01e6 0x17e1fd8349063e))))) (q (q (q (q (w 0x1f643d380370f0d 0x441b834902be 0x6b4109806a80cb 0x1f6403b87a10e5a) (w 0x58c03280dd00be 0x1d3441e8001106e 0x10c45bb814a80cb 0x28f40268ace80cf)) (q (w 0x18dc360831b042e 0x133c35e86b30cda 0x11bc01b8787093a 0x352429f854100ce) (w 0x209403b872d0802 0x441b883d00aa 0x7742ca880b012a 0x252463e8040806f))) (q (q (w 0x1f6412c81c7164e 0x1d3403281dd006e 0x7c1cd8837107a 0x254412802d0002) (w 0x254010881900aa 0x96402f8be6803f 0xb6047873e8043 0x209200fca41003d)) (q (w 0xb446964037806a 0x55c00f404185b6 0x1563f9801e809b 0x140a02fc0350e81) (w 0xd43e6404d809a 0x19e01a877a80cb 0x1f8a035c0351035 0x295c2b24077806a)))) (q (q (q (w 0x26dc08c407f874a 0x25601a801e811f 0x220204fc40d013d 0x211459c81390936) (w 0x18743fc872d1336 0x1b8c37d889f0dfa 0x25441288db0df2 0xb6c60440b9803e)) (q (w 0x342c4f382f9019a 0x1fe40778c1b025a 0x1804328865b107a 0x7c46d86fd0c3a) (w 0xb3c0508786819f 0x1dac05c8a7d01be 0x1f643fc883d00aa 0x202c4128819019e))) (q (q (w 0x7c04a8837009a 0x10bc00c83648173 0x1e1c07488b30e5a 0x1dac05c882f011e) (w 0x236c37e861d00aa 0x25440588251032 0x1e1a00cc01f009a 0x60c24e883d0592)) (q (w 0xca4039804480ab 0xd7c19440459502 0x30c09a801319da 0x1cb406e82cf035e) (w 0x163c5cc88f504ee 0x236c37e86510c3a 0x7c00b8aa1136e 0x33e41e8cfc8173)))))) (q (q (q (q (q (w 0x7bc3778271041d 0x2e406685ef019e 0xc9c0d18cbf0c02 0x165c02a87870146) (w 0x1fe4026880b0b1e 0x1bf431b861d0cda 0x1bec44f86f110ba 0x645b187d911b6)) (q (w 0x10da02ac01f006e 0x20bc193848b07f2 0x236c37986c100aa 0x6600f8019002e) (w 0x1d7a02ac0350ffd 0x11dc6b840a3806a 0x1dc404787548173 0x1f340e087ca819b))) (q (q (w 0x34e1d78d80819f 0x73446783b50165 0x6652080188167 0x1bf432886370165) (w 0x217437988690d82 0x7c2c7859d0de2 0x27c02240b385be 0x18cc17580d2808b)) (q (w 0x31e403d81c90202 0x1d1c02687930a7a 0x1bf431b80190e9a 0x1be437186f30d82) (w 0x77400f858f0b36 0x7c2c78a308033 0x1ee04a8824809b 0x1c1c0d689f918b1)))) (q (q (q (w 0x1bf432880191a16 0xbdc0cd80a481a7 0x3740818879010a 0x16460f40858032) (w 0x152c39680850276 0x8460588370462 0x4a42c788251016 0x1b8c37e86370cb6)) (q (w 0x34c263883d0df2 0x7c04a876b035a 0x1343c387f30032 0x165c2cd87d90562) (w 0x1bba010c01f0b1e 0x5140818c57055a 0x6d400f858f027e 0x1343c38095060a))) (q (q (w 0x165c15880210032 0x2ec010c01f0fb2 0x2cc3e6404d803e 0x10c06c4085812a) (w 0x9cc2bc825d066a 0x4a40ee89490e02 0x194431b86f30032 0x166c378885d0dfa)) (q (w 0x524042801f0b1e 0x166c02687cd05be 0x7c010858f012a 0x32d2010c01f002e) (w 0x1441c3404382e6 0x290403d404d867a 0x5f4169801280a3 0x3fc0268c4480f7))))) (q (q (q (q (w 0x6e4142807d027a 0x239c0208c9e809b 0xad43968183063a 0x1bf43368021050a) (w 0x21a413386f90dc6 0xc142c7859b0de6 0x10600f8019012a 0x2ac061808b0bb9)) (q (w 0x6408281b9061a 0x152c3c38aa10782 0x202c1fd8c0b169a 0xc142f18041009a) (w 0x8404a85970032 0x1be437186fb113e 0x7c028858f0b36 0x5405886a68083))) (q (q (w 0x642c7827903ba 0x5600f876b0042 0x1a2400a8ca71015 0xcc42c7859b0df6) (w 0x5600f876b03a2 0xb3c1698ced0681 0x54396804d1a12 0x1040dd81d10916)) (q (w 0x1bcc01080190ed6 0x290400f858f0b36 0x660388328802b 0x5c00f87f30029) (w 0x2c0b74015803e 0x186c23c8d4c8017 0x7e0778c83016e 0xc52010c01504c5)))) (q (q (q (w 0x20417f8c39013a 0x10637e866d050a 0x10e4182839f16e1 0x23c4a8404d85fe) (w 0x162c3a380410e62 0x2dd437e866d0e7a 0x25a020c0350e82 0x6a418b812300a6)) (q (w 0x2bc187809b17de 0x6dc25b848b0022 0x23c0354051802a 0x3132029c0670146) (w 0x10745f48bd502d2 0xa1404086730bd2 0x10645cb406781de 0x6240a881f880e3))) (q (q (w 0x7041234085802a 0x160e980048117 0xc7426682e30061 0x1dcc33186b10dba) (w 0x265417e8c2503e6 0x472018c0ef1916 0x25626480b9032a 0x944be8c350171)) (q (w 0xc941fd82c51296 0x2a04bc06d0692 0x2e00a817f031e 0xca40a9810b089d) (w 0x141c61f85048137 0xa2c5938577003a 0x3c443288eb12b2 0x197c331866701ea)))))))) (q (q (q (q (q (q (w 0x7cc17f8ba9132a 0x22cc4848ab4803b 0xca204ec0151732 0x28e0dc8b43166a) (w 0x1ce03980790651 0xd644778249028d 0xd7c05680130112 0x540d7801100e6)) (q (w 0x22600a817480f3 0x612052c0150179 0x540c340ab802a 0x2c600a812a815b) (w 0x248a059c015031d 0x5448c40b7802a 0x2f600a81168177 0x802069c01503c9))) (q (q (w 0x5410240d5802a 0x31600a80c481af 0x2ad206cc0150c1d 0x5428840df802a) (w 0x3c600a812e81db 0x322079c0150249 0x540e140c9802a 0x3e600a84e281eb)) (q (w 0x2c1a07ec01504dd 0x5407540ff802a 0x40600a827c81d7 0xa02082c01504fd) (w 0x54141410b802a 0x43e00a8294821b 0x622088c0150535 0x540bf4117802a)))) (q (q (q (w 0x49600a82a68233 0x49a095c01502d5 0x540064127802a 0x4600a8010801b) (w 0x4da057c015015d 0x540aa412d802a 0x4de00a8316825f 0x56209cc0150665)) (q (w 0x541bd413b802a 0x51e00a8234828b 0x7e20a4c0150571 0x54048414b802a) (w 0x54600a83a68123 0xcba046c0150119 0x540034153802a 0x4f41ab8018800f))) (q (q (w 0x27e4081813e802b 0x4fe0ea80aa8033 0x20220aacd131045 0x210207fc73d01fe) (w 0x5c40b41578902 0x57e035882c82b3 0x21a019c7430066 0x21e1118555017e)) (q (w 0x2ea205fc1211751 0x19b446641218f22 0x226c22084770d46 0x8220b2c0e916b2) (w 0x7a408841699422 0x3240ae821d0582 0x6b400c40c9918e 0x27e40bb800c8033))))) (q (q (q (q (w 0x44606b81e8801b 0x2ddc2188587020a 0x27646b58066820b 0xb3c052406781de) (w 0x5ae2c38a9482bb 0x54c055823b03d1 0x5ac07841538302 0x161c0a9416b817a)) (q (w 0x444044416f952a 0xa740b480a48113 0x464059800101e6 0x44616187d881e7) (w 0x313a0b4c3ab04a5 0x9b41cf85330cc6 0x3620b9c2ff093a 0x14cc3098ba11ad6))) (q (q (w 0x3bc24e8173073e 0x29cc1fb801e82e7 0x231a00fcd231a76 0xb8c0b64175826a) (w 0x1a8451f416d8a92 0x5d6538817482ef 0xf401d8177069d 0x5cc1cf86130036)) (q (w 0x2174617401b893a 0x1ac4336865b0c3a 0x2ec201dc0ef0d7a 0x4d201ec7fb14be) (w 0x38607084371392 0x2a24699805d16a9 0x754056405d8a7a 0x1b0426e8b55059e)))) (q (q (q (w 0x1c41b840ad8a7a 0x8438a4071973e 0x4f403a807d0652 0x1d60b18c7702b6) (w 0x1e140d6802102e1 0x44a010c0dd01ee 0x170c2d888bb0936 0x21a444f854705b2)) (q (w 0x253c332866b1616 0x11ec0a182e50b22 0x2e2c064809a8227 0x26e210817515f2) (w 0x32617f80f71329 0x5140a5800d0111 0x12c1508ac2827b 0x52e0dd80c7085e))) (q (q (w 0x22ea0adc4df0b75 0xe8c6908a0f01ce 0x19ac0778b5900d2 0x39e30e86bd0c36) (w 0x11602280790651 0x32946b58be101b1 0x5c665f80e9093a 0x3f419e80e1023d)) (q (w 0x38605980f10112 0x20f43b581c51905 0x239a078c0810fb2 0x1efc0658627159e) (w 0x20f43b587871a6e 0x1bf430e866d0ff2 0x1ea065c58d0b3a 0x6c3c240fd817a)))))) (q (q (q (q (w 0x47e07680810fae 0x292c56e8d211175 0x273c343866b0d7a 0x58430c861b0c3a) (w 0x72c42a806916b2 0x3b403680ef112e 0x2e0a8800a82e7 0x3b20a8c1970515)) (q (w 0x155407e4177912e 0x49439f40fd8aa6 0xc3c56c417982b2 0x42f082ee82f7) (w 0x362452c815a82fb 0x35c044813b065a 0x42c08b8149010a 0xc08140858166))) (q (q (w 0x221c04683688007 0x1d409a81030986 0x13740f3819480eb 0x29744a2856b0622) (w 0x1bcc37c88690dc6 0xcc2d0810f0b1a 0xa32046c0810b2e 0x26c087872f13d2)) (q (w 0x16aa081c42102ea 0x1cf4404812b06c6 0x2442081c103026b 0xa3a001c07d0006) (w 0x8432d80ab04ae 0x4743b486e9059e 0x1cac20081131672 0x1e142a781d50006)))) (q (q (w 0x7cc06486cf18e6 0x20e441a852709da 0xd9a001c53d0b22 0x1b8c0f6856b192a) (w 0x1a4334816d0b9a 0x14f407b8ba905fe 0x175c20085848043 0x53c2a9846f00ea)) (w 0x23640d68013190a 0x14f42c885e3077a 0x758f0a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,2765605499956534071127034593974007470725021751),(2,532378599572012775406767636576),(3,120407194837137),(4,136904298799256),(5,136903627808951),(6,64382716336878129972977797),(7,1013427027636846712),(8,8191075032089131901073),(9,14631420108),(10,5903665252851260735633),(11,1736825),(12,905324690842820761),(13,3579060199754809204761),(14,3800416628338969731103),(15,435579043897361970426733438490074404823046),(16,563006034353250335),(17,117655797940248),(18,53331213066245),(20,25301065773),(21,702645112874631192),(22,136903425179672),(23,37783396452452393107578905),(24,20771276762517267335106151722875543577),(25,136354475016216),(26,1761401),(27,8322490454),(28,309521583738530548281153871897),(29,874017707479728998392436858905),(30,562990087273627665),(32,557137398586688817594569777176),(33,4482925090337709421023516674891912),(34,36890498963368822306061158146894864516),(35,963856090553565245),(36,37783211994024354503123024),(37,123709689569481),(38,1008890435009437727),(39,436899197472710678),(40,314458462289900127654096774002877672915089),(41,64382716030584972034424860),(42,109959283654728),(43,176485911470140),(46,59490173658713957888403848011757224008),(47,83571004588056),(48,500916415749489589155353996635355904049177),(50,100063679004726),(51,983027765788411370493515849753),(52,68723436609558),(53,123153423269974),(55,14228062310),(56,846818996807803241366234521622),(57,110510717673609),(58,337598493987736419630522857356202322173982),(59,8120877123),(60,4503234736739358268219049884393607),(61,64382900799802073435840657),(63,8276134274198908866357628909338670),(64,1491011),(66,123709353812121),(67,4685786321251412089557916423700625),(68,12349489284),(69,968391031363395680),(70,1008923426734153752),(71,1013427027636904093),(72,990909029164712100),(73,968384433152589977),(74,2535568627545057761163854530232366),(75,309517050156031032579588636697),(76,1013398437380734992),(77,118211795820697),(78,89470841125416806524264454),(79,119860794826897),(80,571992680866178060984119435409),(81,828748653367804049),(82,12617973938),(83,1035913684591624284),(84,66527702081604),(85,12617924772),(86,15385543925357855277159),(87,990887586204721297),(88,1466515),(89,1499315),(90,127008694264021),(91,136903426252824),(92,123315045764145496264917058),(93,136901613240344),(94,12685000861),(95,30239120154649),(96,10469859425),(97,7637807818416556523665),(98,105015709941916),(99,15101288661),(100,56630687752223),(101,5829873757011929915417),(102,68009936571621875629932572),(103,1013420429291470902),(105,16712007833),(106,12282224793),(107,12349489325),(108,2435096330065307287556),(109,4612231012262926278722),(111,2435096331165020241924),(112,64685390567682753569202328),(114,3813571725621935597955852083652986855265189892),(115,5699666615676054014185330331295761),(117,828760196360495196),(118,6510264345),(120,792366256665333872525375119366),(121,136901949841564),(122,16711606436),(124,16711950519),(125,2150175605558518093897895155974188),(126,72241841077090839233274001),(127,1013419875374792728),(128,16845832356),(129,968391025926668312),(130,120960574890168),(132,2854809832739511301089085078449769952802455598),(133,12282265753),(134,16712007863),(135,1015832),(136,819742001922515060),(138,16845750444),(139,12416639129),(140,16711622839),(141,229256563490852),(142,7248412732),(143,9150404802561591484441),(144,30238650343432),(146,16711950489),(147,999886538988011665),(149,16711622809),(150,8191322751509583896729),(151,16845832366),(154,109959216431128),(155,16845865144),(156,127005875183751),(158,69521093846141270268199065),(159,12617924645),(161,8389361709),(162,12617965721),(163,175934142619773),(164,101167351931027),(165,1013427027636887705),(166,3800421130838347137049),(168,421967749342211455522163589187003234795524),(169,990895284061208733),(170,74961296923356459604303897),(171,8322482272),(172,2031828),(174,12349489213),(175,136354475016278),(176,8053940326),(178,20771337609746078179414447721841680409),(180,32039854998555396451901444),(181,66498779292601097099935901),(183,8117526769116613181597),(184,846835615257633331826428968985),(185,37783359518424152460943385),(186,118211795820701),(187,463924092832505881),(188,15101231128),(189,1071981520783532191),(190,16711950536),(197,20892398829585),(198,101165741318289),(202,1842040974185308206),(203,421967749342211455522458759613479662010372),(207,136904634335416),(224,123709488275657),(232,123709353918621),(233,123709488275613),(250,68726054035529),(253,463918594066161671),(255,136903426375863),(257,1040455772629557383),(268,32038858770779428822024222),(276,1612345297286537271),(281,15385070979221891088396),(288,8486321997214135164953),(289,1711436585126035507),(296,96722367567862344486404151),(298,101167016157245),(317,126451018555465),(340,4612208495364301086807),(349,1117009816046248056),(353,711636918966583351),(358,37783211944479260103925785),(377,116558702321757),(378,196819494387759),(396,68725651259452),(399,548888),(415,911161651756896341779875725342),(422,63145794036037720432734877042642092062),(435,4095636594410358423596),(436,1126026915469836478),(437,33551454981412405790564396),(447,1657504988081496089),(449,1040454674124497055),(450,563016481660018705),(455,113945169672346519912833049),(458,68726389489693),(460,123314344715804304030113858),(461,123159664394264),(462,1261087068822642710),(476,193522435891277),(478,14698586269),(505,1585335794821341257),(559,1008923428211163292),(565,824256599485046934),(566,2916419),(597,6715317473098871832630),(602,120960574890118),(622,229262469603388),(662,202315508736047),(668,196834057052207),(680,68726725287965),(686,436900842579345425),(693,24697086062),(701,562990087542087702),(734,68724375920657),(746,1878069771338547260),(770,3350797),(779,3449113),(781,3514649),(782,3547417),(786,3383583),(795,3547433),(798,1783483730447679532),(813,3547447),(822,3547457),(836,3514697),(847,522476936979750917),(851,66528238403592),(852,10551960982613777358867),(864,3416421),(871,495455339551670310),(881,3481969),(882,59378527404049),(887,8121122876),(890,544999333834596369),(909,7859249834636969386117),(916,40136201150484),(1015,68727597858861),(1021,202318528716817),(1057,1711436585663037499),(1063,68623545472857121149529425114755809284),(1070,3383639),(1076,3416445),(1091,138003005120645),(1099,463918595274367001),(1103,3514721),(1117,262470492037476332793191841836),(1120,3080313),(1123,14765711573),(1126,792319407985621443576091656223),(1132,117111747322013),(1136,3449209),(1139,8121122878),(1141,3383655),(1143,71939277553794800009076881),(1154,14295908557),(1159,162732620169241),(1162,3407932),(1186,24697086032),(1191,21475860509),(1196,3449129),(1198,24763482148),(1213,193520556802121),(1226,56629010030614),(1234,28522291280),(1240,3023201),(1242,59380138213456),(1243,120410818732189),(1256,19792887201800),(1263,34086538362900),(1298,196819494158374),(1305,100066027610166),(1306,109961632350269),(1314,2621629),(1323,15053020599039849799746),(1324,12819292332),(1326,3014763),(1330,66528238419976),(1339,233652731060232),(1342,991292),(1348,195721459195972),(1358,544999328264142856),(1371,108312969494662),(1376,19864428549),(1394,14295826579),(1401,122609976639518),(1405,20892398829576),(1413,68726725247005),(1415,1711436585126076507),(1435,2150158273491347520844867620093956),(1436,202317388062737),(1446,1585320400987488287),(1450,1603345246266908708),(1452,563003285842878486),(1466,25233956985),(1468,991299),(1474,8389599294),(1477,118211795476633),(1482,66525352976392),(1487,123709354033309),(1492,21475287071),(1494,1153058957453410463),(1524,1396163716931960851),(1544,1261055728110739473),(1554,37782953658532082238308398),(1556,162734633574408),(1562,15089828501747556081668),(1565,1603345245595476013),(1587,1035950523533221990),(1593,522476937315541028),(1594,140752388079727),(1600,9150598490336890331256),(1602,1117015316825890936),(1603,1126030763625930911),(1605,463924093772226582),(1610,24696946767),(1617,62569327548896197049720968),(1631,153937466564615),(1642,1261055729318748185),(1652,66525352632340),(1664,1008928926440464542),(1679,193520556679197),(1680,21475287087),(1689,196819494297679),(1691,21475205149),(1692,1585320401255981085),(1700,522476937315745828),(1701,463922444504342535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x8403a85510ed1 0x43c29e800309fe 0x542001c0230736 0x19540ec81df17d2) (w 0x3ac0568c7304ae 0x3243c085910a7a 0x843bf407583e6 0x2ce4389402180ea)) (q (w 0x14f40568b0b0dbe 0x63400c80a70b22 0x414087846f0042 0x8c00180010256) (w 0x90c0cb40038736 0x21a405c831b17d2 0x1b7c0ca866d0cb6 0x100459c811d0dd2))) (q (q (w 0x10c25a407583e6 0x49c008835900e6 0x4c26181af11de 0x1c42021c3bd11b2) (w 0x77c0ec874700ea 0x1ce2c8853d18e6 0x1cc02185510e5d 0x1b3c2a5854d0a9e)) (q (w 0x1cc427681f30a7a 0x43a2810f0192 0xe6c01180030e96 0x1c6405184aa8007) (w 0x2b405886df1672 0x11bc2c8853d01d6 0x408287d1021e 0xc39b87d70176)))) (q (q (q (w 0x4d4081839b0102 0x4dc5d64003811a 0xbdc39681af00f6 0x16342f182c3059e) (w 0xc6c6088cbf01e2 0x20407680db14fa 0x19b409485970566 0x1b8c52e86fd0c3a)) (q (w 0x20ba039c5a10df2 0x204039806b0072 0x168437c86e314ba 0x1f6406d806480e7) (w 0x1b8c52e80730f9e 0x1ce04085a10df2 0x328c00880790245 0x27c00984c30186))) (q (q (w 0x1e00381af11b2 0xec3318d1f109d 0x1c3b5804f003e 0x20441e87870e5a) (w 0x322c0f984390252 0x3bc4ca82fd05ee 0x2bec02c806301da 0x7cc0a681fb0316)) (q (w 0x441b80ed01de 0x31d4367401f9082 0xc427682f7092e 0x3bc03481f3132a) (w 0x175a01dc53d01da 0x4c1c18553025e 0x46c48a404f990a 0x2442c381d502ba))))) (q (q (q (q (w 0x13c19c848f120a 0x1da44db803b106a 0x47c2f1853d0aa2 0x1cc09480810566) (w 0x13e07680ef16b2 0x27c01085a30725 0x1e0438a803b012a 0xbf461280310002)) (q (w 0x3b40778069132a 0x3ec4da4021877a 0x1d604a81430077 0x8203ccc250e4e) (w 0x10e40948081000e 0x3b4077899505ee 0x1c0608074800f 0xbf402c8c2500f2))) (q (q (w 0xc40c58afb0686 0x7cc0a68c8b132a 0x3bc5ac80690102 0x39c608400781da) (w 0x1c6c022402181da 0x10c04f801107ba 0x4c0108725035e 0x1d8c1de88d918ce)) (q (w 0x5843bf853d0aa2 0x7c0278001000e 0xc076801b00e6 0x76401d40078102) (w 0x16440188c73012a 0xbe4405853d16b2 0x200c645899505fa 0x1c40288090002)))) (q (q (q (w 0x3b407780730102 0x9c0b440078006 0x2a245aa8945161e 0x297402f8d330a7a) (w 0x21a447586e3028a 0x1bc437c82cf0d82 0x16345ba86ef0de6 0x95402b4011821e)) (q (w 0xd9a00dc147022e 0x1b8c2af8c95048a 0x239c37c853d05aa 0x162c5ba8a7d0fde) (w 0xcc008801f821e 0x4f2008c0030b2e 0xc62010c0b3022e 0x1cbc17b847b05ca))) (q (q (w 0x46400580e101e6 0x43c01087430e96 0x117c68083688017 0x2adc006888714b2) (w 0x4e404d808901ae 0x45c06a8149028a 0x2c000874b0216 0xc0598011026a)) (q (w 0x41c1c481408007 0x2bcc0498779025a 0x1ff418f8023003a 0x14f463981d501a6) (w 0x20642c8801700de 0x564016873f016e 0xbcc585400b8006 0x3243bc80190eba)))))) (q (q (q (q (q (w 0xb440c853d0016 0x1ff4407873f016e 0xc0ac801700de 0xe4c1a18a248007) (w 0x149c0f98c2900b2 0x1bf431b859709fe 0x12c5ba86f111d6 0x28cc26e400b818e)) (q (w 0x2dd4379814b0016 0x2c02087368017 0xcc40e8400b821e 0x14f451a800d8152) (w 0x230408786f309ba 0x14f400640118006 0x43c2c680210056 0xc27f80110016))) (q (q (w 0x52c15d400b803e 0x3fc087800f024a 0xc0bc80030016 0x2e076806a8007) (w 0xe3c29c8c3b0431 0x1b0437e866d09da 0xadc37888eb0de6 0x3942968218801b)) (q (w 0x1dac0c18d391a6e 0x227c378885d0196 0x187465f82b70df6 0x2b0437986c108da) (w 0x29742c6800d0c6e 0xc7418d86f90dc6 0x168414286fd0cda 0x1e1c050872c8023)))) (q (q (q (w 0x440b18171013a 0xa14417800d106e 0xc6c378885d0c6e 0xb3c37c86e314ba) (w 0x187465f866d063a 0x11b42c680730dfa 0x168437986c10016 0xa419f400d8006)) (q (w 0x1b8c52e8285005e 0xc7418d82b70df2 0x2c2d086fd0cda 0x2c006880a8017) (w 0x168437986c108da 0x20ba006c00300e6 0x1c3ec401181da 0x3140794019905e))) (q (q (w 0x2cc00ec11901c2 0x3409488410032 0x6600180110872 0x7543358a450155) (w 0x7e09889d10c36 0x2cda00cc0191015 0x127416681651a96 0x65403f402181da)) (q (w 0x137437182f51086 0x199433488eb10d2 0x8e27685910cc6 0x864122823f0d9d) (w 0xc7418d82b705c6 0x1a7c1e180210046 0xef446c84ed0026 0xaa400087550fa2))))) (q (q (q (q (w 0x14f43eb85910aa2 0xc07680070fa6 0x860408019001a 0x206c39180ef0315) (w 0x1df42a581750086 0xe5405f86cf0ec2 0x441384ed03e6 0x8441687cf0a7a)) (q (w 0x6400680030102 0x36431286a88043 0x127418d89df0cc6 0x8ca011c0ed01d2) (w 0x65433281d90106 0x295c46688bb0c0a 0x14f42a883ef07ee 0x25144d88b4c804f))) (q (q (w 0x8c18082fb004e 0x157400f805b00c6 0x1544059849d01d2 0x14f407685910552) (w 0xee402e80e48047 0x227c5608cbf128a 0x1b044ac86170dc6 0x19a4335885d11d6)) (q (w 0xaa433186650cce 0x9e29e80ed0b22 0x91411f895d0ad5 0xb8c055821903aa) (w 0xc7418d82cf056e 0x20e43fa8023004e 0x2cc1428019001a 0x3b421c801d0006)))) (q (q (q (w 0x8405980030252 0x3841ca8760803b 0x22c0008119104e 0x8400e87e7105a) (w 0x6400680030252 0x200400387c8803b 0x4640524007803a 0xb3c00380218166)) (q (w 0x20044048027063a 0x6400e88050fb6 0xda003c003001a 0x348415b863d00ce) (w 0x1dac69b86ef0636 0x187442e8111011e 0x1bf4378866d0cb6 0x1f6441e858d1182))) (q (q (w 0x364058129001e 0x1e1c0de80e90739 0x2cc245808f02a6 0x8fc09f820e8033) (w 0x1dac0c182e10432 0x187431b80190196 0x1bbc37e82cf056e 0x163401b85a111ce)) (q (w 0x340598285107a 0x4a400780070006 0x364058003000e 0x131c0678ba900a5) (w 0xe401780cc8033 0x1b8c4a78a5d0032 0x2dd437e86f90cda 0x4a40078081098e))))))) (q (q (q (q (q (q (w 0x66003800d0006 0xcc410180a91039 0x10dc25a85830026 0x122c5cf83bd11b2) (w 0x11c37740138382 0x208c2c5853d0026 0x297403040138382 0x2de437c82b70dc6)) (q (w 0x16843f788e70dde 0x4a4009800f0b16 0xa1400680070006 0x1c00c80f90032) (w 0x239c017834c801f 0x1be401488690dc6 0x15401c85a10de6 0x5f429e88090b22))) (q (q (w 0x3400788050fb6 0x1e0018007098e 0x65404a8a571369 0x3bc69080311916) (w 0xc6c18e82b701da 0x3401087ca801b 0x9c154831d059e 0x3b440c85910a7a)) (q (w 0x5c0378003101e 0x1c0ac87df1026 0x1c0ac87fd0012 0x2102001c0030252) (w 0x904008400780e6 0xc08780070002 0x26076815e800f 0x940b387f501b1)))) (q (q (q (w 0x4cc4bd88c101c6 0x1be418e8cbf0262 0x29dc33486190d6e 0x20bc006c00300da) (w 0x4640cf400f8012 0x1c087800f0002 0x1e12003c00306de 0x1f5c4118ba91716)) (q (w 0x19b447085a10e96 0xfec4a286e90dc2 0x269437c400f8066 0x4600183fb0b42) (w 0x134469083f30211 0x227c4218229106a 0x1b9c336886911d6 0x12437486df0dba))) (q (q (w 0x14f42c889450f0a 0x1d2c41c87d7009a 0x178c18f800f0022 0xc01983fb000e) (w 0x95408d86de801f 0x42c08b894503aa 0x3c05980110e96 0x1c001803307f6)) (q (w 0x210c58788ba801f 0x764434854d0a9e 0x352436f81f50d9e 0x16444a284ed03e6) (w 0x1d1c39b87450a7a 0x3d2008c3fb063e 0x16441fd8d4903aa 0x1d0c3a280110a7a))))) (q (q (q (q (w 0x3c000852901a6 0x3e003800306de 0x26004800d1059 0x240398b950015) (w 0x3c001806d000e 0x5cc04b87d08013 0x2e04080ed04f6 0xe5440d80050ec1)) (q (w 0x2c3e78827112e 0x4094836f0102 0x4294810d0b2e 0xdbc003800f0012) (w 0x34c39f40058006 0x203c00b806f02ee 0x140ac80010a52 0x1f2a000c00306de))) (q (q (w 0x140ac800103fe 0x5ba000c00306de 0xb3c02380058916 0x1bcc33684dd04a2) (w 0xd4032859b0dfa 0x2c2a003c59100be 0x74c463876908de 0xdbc29e80071046)) (q (w 0xc0008159021e 0xb8c1b58b84800f 0x1bcc434884309ba 0x1be43718c950ad6) (w 0x1bc447582290a7a 0x5aa004c5910b3a 0x6dc245805102f6 0x24087400b896e)))) (q (q (q (w 0xb3c0028a328013 0x1cdc38c81bf09ba 0x167437986f50012 0x43c2c8853d06de) (w 0x5406e80708013 0x1754395869d1902 0x5bc19882cf0dca 0x14f424581d10376)) (q (w 0x361b78ae5018e 0x12dc04381150bbd 0x1e1441a854b045a 0x325417b82f906d6) (w 0xc545d482290ad6 0x6fc33286cd0dbe 0x16f4172872b09ba 0x1f5c572800d0ed2))) (q (q (w 0x1c29e80090e96 0x4001836f021e 0xdc420400782b2 0x2e07e800a8013) (w 0x3bc0ab858d1539 0x1b426380090fb2 0xdfc1b3856a801b 0x21a434486e31086)) (q (w 0x1be40ec81f303da 0x1a9c53286f30df6 0x14f403685a100ca 0xe5441a400f8b22) (w 0x208c0e98769016a 0x34040800f0023 0x40464380ae801f 0x122c25b854b0e32)))))) (q (q (q (q (w 0x1d543b8856b0ff6 0x253c66a8a5d0072 0x754336861d0dc6 0x162c35386fd0df2) (w 0x1b404084c70b42 0x1cac04c800a8027 0x15ec01e87850ed2 0x5540778121106a)) (q (w 0x3c21c80130fae 0x4a403682b3001a 0x4001836f000e 0x6f4002400782b2) (w 0xb3c17287110e5e 0x162c3778085070a 0x6c3a5400586de 0x4001810f000a))) (q (q (w 0x1600380b302b2 0x243c560803f01bd 0x19b431b801f129e 0x168403b8ce90dfa) (w 0x14004806d0166 0x42005c003000e 0x4004800b0fea 0xb3c09f400982b2)) (q (w 0x1b42c686ef0d4e 0x3605988410017 0x1c00280b30015 0x93405e400b8006) (w 0x6c423581a902a6 0x3a43c2830d096e 0x2cc245801f01ba 0xeb461a8398801f)))) (q (q (w 0x1ca4068811d08ea 0x1da41728b0b0af6 0x20e43fa853d001e 0x1b4004800d0016) (w 0xc0ac8007000a 0xdbc0be40058002 0x280010006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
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
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4105,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,(R u56 Z2031 56),Z3341⟩,⟨Z247,(R (R Z1339 u74 74) u122 122),(R Z2354 u42 42),Z3652⟩,⟨Z542,(R u32 Z1561 32),Z2613,Z3868⟩,⟨(R Z723 u74 74),(R (R Z1844 u44 44) u52 52),(R u121 Z2941 121),Z3975⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4128,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1065 85),(R u121 Z2093 121),Z3456⟩,⟨Z346,(R Z1391 u123 123),Z2395,Z3722⟩,⟨Z561,(R u37 (R u1 Z1666 1) 37),(R Z2645 u123 123),Z3908⟩,⟨Z771,(R u101 Z1895 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4165 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),(R (R Z2193 u44 44) u59 59),Z3524⟩,⟨(R u1 Z420 1),(R u85 Z1481 85),(R u127 Z2427 127),Z3776⟩,⟨(R (R Z615 u74 74) u108 108),(R Z1761 u114 114),(R u56 (R u50 Z2766 50) 56),Z3930⟩,⟨(R Z824 u96 96),(R u101 Z1940 101),(R Z3180 u64 64),Z4047⟩⟩,⟨⟨(R u20 Z153 20),(R u57 Z1251 57),(R u101 Z2310 101),Z3613⟩,⟨Z515,(R u32 Z1514 32),(R Z2482 u108 108),Z3828⟩,⟨(R Z670 u69 69),Z1808,(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3952⟩,⟨(R u50 Z901 50),(R u101 Z1998 101),(R u127 Z3296 127),(R Z4082 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4111,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z985 u84 84),Z2046,Z3394⟩,⟨Z287,Z1358,Z2366,Z3658⟩,⟨Z546,(R u127 Z1595 127),(R (R Z2619 u52 52) u59 59),Z3876⟩,⟨(R Z749 u16 16),Z1854,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3984⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4135,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1073 85),(R u121 Z2106 121),Z3467⟩,⟨(R (R Z379 u16 16) u24 24),Z1424,(R u127 Z2411 127),Z3746⟩,⟨Z565,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2696 u84 84) u114 114) u120 120),Z3913⟩,⟨Z775,Z1905,(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z4013 u126 126)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1159 85),Z2214,Z3564⟩,⟨(R Z455 u74 74),(R u85 Z1490 85),Z2437,Z3783⟩,⟨Z619,Z1773,(R u50 Z2771 50),Z3935⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1961 37),(R Z3184 u64 64),Z4053⟩⟩,⟨⟨Z159,(R u121 Z1274 121),(R u101 Z2320 101),Z3617⟩,⟨Z519,Z1519,(R Z2487 u108 108),Z3832⟩,⟨Z691,Z1813,(R u57 Z2916 57),Z3958⟩,⟨(R (R Z932 u84 84) u114 114),Z2011,Z3321,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4117 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R u20 Z1012 20) u24 24) u52 52),Z2055,Z3427⟩,⟨(R Z298 u69 69),(R (R Z1366 u28 28) u59 59),(R Z2376 u126 126),Z3665⟩,⟨Z551,(R Z1600 u96 96),Z2630,Z3895⟩,⟨Z756,(R Z1868 u108 108),(R u57 (R u50 Z2951 50) 57),Z3993⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4148,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R (R (R Z2166 u74 74) u108 108) u122 122),Z3510⟩,⟨Z403,(R (R Z1442 u84 84) u96 96),Z2415,Z3758⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1712,(R u37 (R u21 Z2716 21) 37),Z3919⟩,⟨Z807,(R u37 Z1911 37),(R u57 Z3111 57),Z4037⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1170 85),(R (R Z2221 u108 108) u123 123),Z3570⟩,⟨Z470,(R u32 Z1501 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3789⟩,⟨Z645,Z1787,(R Z2832 u63 63),Z3942⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1974 37),(R u127 Z3246 127),Z4058⟩⟩,⟨⟨Z172,Z1305,Z2332,Z3632⟩,⟨Z524,Z1543,(R u50 Z2551 50),Z3858⟩,⟨Z701,Z1822,(R u57 Z2924 57),Z3965⟩,⟨(R u20 Z944 20),Z2020,Z3326,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4122 u42 42) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2064,Z3436⟩,⟨Z333,Z1375,Z2383,Z3691⟩,⟨Z557,(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),Z2639,Z3902⟩,⟨Z762,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4156,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),Z2170,Z3517⟩,⟨(R u1 Z408 1),(R u21 Z1452 21),(R u127 Z2420 127),Z3762⟩,⟨Z599,Z1749,(R u101 (R u85 Z2745 85) 101),Z3926⟩,⟨Z814,(R u101 Z1933 101),Z3167,Z4041⟩⟩,⟨⟨Z141,(R u57 Z1239 57),(R u37 Z2296 37),Z3578⟩,⟨(R Z481 u42 42),Z1510,Z2470,Z3824⟩,⟨Z657,Z1798,(R Z2855 u120 120),Z3948⟩,⟨(R u50 (R u20 Z896 20) 50),(R u101 Z1988 101),(R u127 (R Z3259 u123 123) 127),(R Z4063 u126 126)⟩⟩,⟨⟨Z180,(R Z1312 u28 28),Z2344,Z3644⟩,⟨Z532,(R u32 Z1554 32),(R (R u50 Z2563 50) u52 52),Z3862⟩,⟨(R Z718 u74 74),(R Z1840 u44 44),(R u57 Z2928 57),(R Z3970 u42 42)⟩,⟨Z954,Z2026,Z3333,(R Z4099 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4107,(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,Z2033,Z3359⟩,⟨(R Z269 u5 5),(R (R Z1340 u74 74) u122 122),Z2356,Z3653⟩,⟨Z543,(R Z1579 u63 63),(R (R Z2615 u52 52) u59 59),Z3873⟩,⟨Z724,Z1847,(R u121 Z2942 121),Z3976⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4130,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R u121 Z2096 121),Z3458⟩,⟨(R Z349 u69 69),(R Z1392 u123 123),Z2400,Z3724⟩,⟨Z562,(R u37 (R u1 Z1672 1) 37),(R Z2646 u123 123),Z3909⟩,⟨Z772,(R u101 Z1896 101),Z3096,Z4008⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1143 21),(R (R Z2194 u44 44) u59 59),Z3525⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),(R u127 Z2428 127),Z3778⟩,⟨(R Z616 u108 108),Z1765,(R u56 Z2767 56),Z3931⟩,⟨(R Z827 u96 96),Z1958,(R Z3181 u64 64),(R Z4048 u126 126)⟩⟩,⟨⟨(R u20 Z155 20),(R u121 Z1265 121),(R u101 Z2311 101),Z3614⟩,⟨Z516,(R u32 Z1515 32),(R Z2483 u108 108),Z3829⟩,⟨Z671,Z1809,(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3954⟩,⟨(R u50 Z903 50),(R u101 Z1999 101),(R (R (R Z3316 u96 96) u120 120) u126 126),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4112 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z992 20),Z2048,Z3399⟩,⟨Z288,(R (R Z1363 u28 28) u59 59),Z2368,Z3660⟩,⟨Z547,(R u127 Z1597 127),Z2623,Z3877⟩,⟨Z751,Z1860,(R u57 Z2947 57),Z3986⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4136,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2109 121),Z3501⟩,⟨Z400,Z1430,Z2412,Z3752⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3915⟩,⟨Z776,(R u37 Z1906 37),(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z4014 u126 126)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),(R (R Z2217 u108 108) u123 123),Z3566⟩,⟨Z460,(R u85 Z1493 85),(R (R Z2456 u44 44) u64 64),Z3784⟩,⟨Z621,Z1774,Z2806,Z3937⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1969 37),(R u127 Z3239 127),(R Z4054 u42 42)⟩⟩,⟨⟨(R u20 Z160 20),(R u121 Z1277 121),(R u101 Z2322 101),Z3618⟩,⟨Z520,Z1520,Z2488,Z3833⟩,⟨(R Z694 u16 16),Z1814,(R u57 Z2917 57),(R Z3959 u126 126)⟩,⟨Z936,Z2016,Z3322,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4118 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R Z2058 u120 120),Z3432⟩,⟨Z300,Z1369,(R Z2379 u126 126),Z3666⟩,⟨Z554,(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32),Z2632,Z3896⟩,⟨Z757,(R Z1869 u108 108),(R u57 Z2953 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4149,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1102 u24 24),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3512⟩,⟨Z404,(R (R Z1445 u84 84) u96 96),(R u127 Z2416 127),Z3759⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u50 Z1724 50),(R u37 (R u21 Z2719 21) 37),Z3921⟩,⟨Z808,(R u37 Z1912 37),(R u57 Z3112 57),Z4038⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1171 85),(R Z2222 u123 123),Z3572⟩,⟨Z471,(R u32 Z1503 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3792⟩,⟨Z647,Z1788,(R u127 Z2849 127),Z3944⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1985 101),(R u127 Z3247 127),Z4059⟩⟩,⟨⟨Z174,(R Z1309 u28 28),Z2333,Z3635⟩,⟨Z528,(R (R Z1548 u96 96) u126 126),(R u50 Z2560 50),Z3859⟩,⟨Z706,Z1825,(R u57 Z2925 57),Z3967⟩,⟨(R u20 Z945 20),Z2022,Z3327,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4124,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),(R u57 Z2076 57),Z3437⟩,⟨Z334,Z1384,Z2387,Z3716⟩,⟨Z558,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),(R Z2641 u123 123),Z3904⟩,⟨Z763,(R u101 Z1889 101),(R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4157,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),Z2181,Z3519⟩,⟨(R u1 Z411 1),(R u21 Z1456 21),(R u127 Z2424 127),Z3763⟩,⟨(R Z612 u74 74),Z1751,(R u101 (R u85 Z2746 85) 101),Z3927⟩,⟨Z816,(R u101 Z1935 101),Z3168,Z4043⟩⟩,⟨⟨(R u20 Z149 20),(R u57 Z1242 57),Z2299,Z3579⟩,⟨(R Z484 u42 42),(R u32 Z1511 32),Z2475,Z3825⟩,⟨(R Z665 u69 69),Z1799,(R u56 Z2862 56),Z3949⟩,⟨(R u20 Z897 20),(R u101 Z1995 101),(R u127 (R Z3260 u123 123) 127),Z4079⟩⟩,⟨⟨Z182,(R Z1314 u28 28),Z2345,Z3645⟩,⟨Z538,(R u32 Z1556 32),(R (R u50 Z2565 50) u52 52),Z3863⟩,⟨(R Z719 u74 74),(R Z1841 u52 52),(R (R u57 Z2929 57) u59 59),Z3971⟩,⟨Z956,(R u56 Z2028 56),Z3335,(R Z4100 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z983 u84 84),Z2042,Z3380⟩,⟨Z284,Z1341,Z2359,Z3654⟩,⟨Z544,Z1591,(R (R Z2616 u52 52) u59 59),Z3874⟩,⟨(R Z745 u16 16),Z1848,(R u121 Z2943 121),Z3978⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4131 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R u121 Z2100 121),Z3460⟩,⟨(R Z352 u69 69),(R Z1393 u123 123),(R Z2406 u63 63),Z3735⟩,⟨Z563,(R u37 (R u1 Z1677 1) 37),Z2681,Z3911⟩,⟨Z773,(R u101 Z1901 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4011⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1144 21),(R (R Z2195 u44 44) u59 59),Z3528⟩,⟨(R u65 Z449 65),(R u85 Z1484 85),Z2430,Z3780⟩,⟨(R (R Z617 u74 74) u108 108),Z1770,(R u56 Z2768 56),Z3933⟩,⟨(R Z829 u96 96),(R u37 Z1959 37),(R Z3182 u64 64),Z4051⟩⟩,⟨⟨(R u20 Z157 20),(R u121 Z1268 121),(R u101 Z2316 101),Z3615⟩,⟨Z517,(R u32 Z1516 32),(R Z2484 u108 108),Z3830⟩,⟨Z678,Z1810,(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3955⟩,⟨Z926,(R u101 Z2000 101),Z3317,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4114 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R u20 Z1010 20) u24 24) u28 28),Z2050,Z3412⟩,⟨Z290,(R (R Z1364 u28 28) u59 59),Z2370,Z3661⟩,⟨Z548,(R u127 Z1598 127),Z2626,Z3879⟩,⟨Z753,(R Z1865 u108 108),(R u57 (R u50 Z2948 50) 57),Z3991⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4138,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,Z2148,Z3508⟩,⟨Z401,Z1436,Z2413,Z3755⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z2700,(R Z3916 u126 126)⟩,⟨Z804,(R u37 Z1907 37),(R (R Z3104 u108 108) u122 122),Z4034⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1167 85),(R (R Z2219 u108 108) u123 123),Z3568⟩,⟨Z462,Z1496,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3786⟩,⟨Z622,Z1782,(R u56 Z2812 56),(R Z3938 u126 126)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1970 37),(R u127 Z3240 127),Z4055⟩⟩,⟨⟨(R u20 Z161 20),Z1282,Z2325,Z3619⟩,⟨Z521,Z1525,(R u57 (R u50 Z2490 50) 57),Z3837⟩,⟨(R Z695 u16 16),Z1817,(R u57 Z2918 57),Z3962⟩,⟨(R u20 Z941 20),(R u56 Z2017 56),Z3323,Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4119 u42 42),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52),(R Z2060 u120 120),Z3433⟩,⟨(R Z326 u5 5),Z1372,(R Z2380 u126 126),Z3668⟩,⟨Z555,(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),Z2633,Z3897⟩,⟨Z758,(R Z1870 u108 108),(R u57 (R u50 Z2955 50) 57),(R Z3995 u42 42)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4151,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1103 85),(R (R Z2168 u74 74) u122 122),Z3514⟩,⟨Z405,(R (R Z1446 u84 84) u96 96),Z2417,Z3760⟩,⟨Z596,(R u50 Z1728 50),(R u37 (R u21 Z2720 21) 37),Z3923⟩,⟨Z810,(R u37 Z1913 37),(R u127 (R u121 Z3143 121) 127),(R Z4039 u42 42)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1230 u84 84) u96 96) u120 120),Z2276,Z3574⟩,⟨Z473,(R u32 Z1504 32),Z2463,Z3820⟩,⟨Z648,Z1796,(R u127 Z2850 127),Z3945⟩,⟨Z883,(R u101 Z1986 101),(R u127 Z3257 127),Z4060⟩⟩,⟨⟨Z176,(R Z1310 u28 28),Z2339,Z3639⟩,⟨Z529,(R (R Z1550 u96 96) u126 126),(R u50 Z2561 50),Z3860⟩,⟨Z707,Z1831,(R u57 Z2926 57),Z3968⟩,⟨(R u20 Z946 20),(R u56 Z2023 56),Z3328,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4126,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),(R u57 Z2080 57),Z3439⟩,⟨Z335,(R Z1389 u123 123),Z2389,Z3718⟩,⟨Z559,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),(R Z2642 u123 123),Z3906⟩,⟨Z765,(R u101 Z1891 101),(R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64),Z4000⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4158 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,Z2188,Z3521⟩,⟨(R u1 Z414 1),(R u21 Z1467 21),(R u127 Z2425 127),Z3764⟩,⟨(R (R Z613 u74 74) u108 108),Z1753,(R u56 (R u50 Z2764 50) 56),Z3928⟩,⟨Z818,(R u101 Z1936 101),Z3178,Z4044⟩⟩,⟨⟨Z150,(R u57 Z1245 57),(R u101 Z2304 101),Z3602⟩,⟨Z512,(R u32 Z1512 32),Z2476,Z3826⟩,⟨(R Z668 u69 69),Z1800,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3950 u42 42)⟩,⟨(R u50 (R u20 Z898 20) 50),(R u101 Z1996 101),(R u127 (R Z3262 u123 123) 127),Z4080⟩⟩,⟨⟨Z185,(R (R Z1337 u74 74) u122 122),Z2349,Z3649⟩,⟨Z539,(R u32 Z1558 32),(R (R u50 Z2567 50) u52 52),Z3864⟩,⟨(R Z720 u74 74),(R (R Z1842 u44 44) u52 52),(R u121 Z2939 121),Z3972⟩,⟨Z962,Z2029,Z3337,(R Z4103 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4109,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z984 u84 84),Z2044,Z3388⟩,⟨Z285,Z1353,Z2362,Z3656⟩,⟨Z545,(R u127 Z1592 127),(R (R Z2618 u52 52) u59 59),Z3875⟩,⟨(R Z747 u16 16),Z1850,(R u121 Z2944 121),(R Z3979 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4134,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1069 85),(R u121 Z2102 121),Z3465⟩,⟨(R (R Z378 u16 16) u24 24),Z1423,Z2409,Z3742⟩,⟨Z564,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2695 u84 84) u114 114) u120 120),Z3912⟩,⟨Z774,(R u101 (R Z1904 u69 69) 101),(R (R Z3100 u122 122) u123 123),Z4012⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1156 85),(R Z2196 u59 59),Z3563⟩,⟨(R u65 Z450 65),(R u85 Z1487 85),Z2435,Z3782⟩,⟨Z618,Z1771,(R u50 Z2770 50),Z3934⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1960 37),Z3183,Z4052⟩⟩,⟨⟨(R u20 Z158 20),(R u121 Z1271 121),(R u101 Z2317 101),Z3616⟩,⟨Z518,Z1518,(R Z2486 u108 108),Z3831⟩,⟨Z690,Z1811,(R u57 Z2915 57),Z3956⟩,⟨(R (R Z931 u84 84) u114 114),Z2009,Z3318,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4115 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52),Z2052,Z3417⟩,⟨Z293,(R (R Z1365 u28 28) u59 59),Z2373,Z3663⟩,⟨Z550,(R u127 Z1599 127),Z2627,Z3881⟩,⟨Z754,(R Z1866 u108 108),(R u57 Z2950 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4139 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R (R Z2164 u108 108) u122 122),Z3509⟩,⟨Z402,(R (R Z1441 u84 84) u96 96),(R u127 Z2414 127),Z3756⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3918⟩,⟨Z805,(R u37 Z1910 37),Z3105,Z4036⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1168 85),(R (R Z2220 u108 108) u123 123),Z3569⟩,⟨Z465,Z1500,(R (R Z2459 u16 16) u64 64),Z3787⟩,⟨(R Z644 u5 5),Z1785,(R u56 Z2813 56),Z3940⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1972 37),(R u127 Z3245 127),Z4056⟩⟩,⟨⟨Z163,Z1288,Z2329,Z3620⟩,⟨Z522,Z1532,(R Z2537 u114 114),Z3854⟩,⟨(R Z697 u16 16),Z1818,(R u57 Z2923 57),Z3964⟩,⟨(R u20 Z943 20),(R u56 Z2019 56),Z3325,Z4092⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4121 u42 42),Z35,Z35⟩,(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52),(R Z2061 u120 120),Z3434⟩,⟨Z331,Z1373,Z2382,Z3670⟩,⟨Z556,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2636,Z3901⟩,⟨Z761,(R u37 Z1875 37),Z3052,(R Z3996 u42 42)⟩⟩,⟨⟨⟨Z88,(R Z4152 u126 126),Z88,Z88⟩,(R u85 Z1104 85),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3515⟩,⟨Z406,(R u21 Z1449 21),(R u127 Z2418 127),Z3761⟩,⟨Z597,(R Z1734 u42 42),(R u101 (R u85 Z2742 85) 101),Z3924⟩,⟨Z812,(R u101 Z1932 101),(R u127 (R u121 Z3144 121) 127),Z4040⟩⟩,⟨⟨Z139,Z1235,(R u37 Z2278 37),Z3577⟩,⟨Z476,Z1507,Z2465,Z3823⟩,⟨Z651,Z1797,(R u127 Z2852 127),Z3947⟩,⟨(R u20 Z894 20),(R u101 Z1987 101),(R u127 (R Z3258 u123 123) 127),Z4062⟩⟩,⟨⟨Z178,(R Z1311 u28 28),Z2343,Z3641⟩,⟨Z531,Z1553,(R (R u50 Z2562 50) u52 52),Z3861⟩,⟨Z713,(R (R Z1839 u44 44) u52 52),(R u57 Z2927 57),Z3969⟩,⟨Z953,(R u56 Z2025 56),Z3331,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4127,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1064 85),(R u57 Z2083 57),Z3446⟩,⟨Z344,(R Z1390 u123 123),Z2391,Z3721⟩,⟨Z560,Z1659,(R Z2644 u123 123),(R Z3907 u42 42)⟩,⟨Z768,(R u101 Z1892 101),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u59 59),Z4004⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4159 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),(R (R Z2191 u44 44) u59 59),Z3522⟩,⟨(R u1 Z415 1),(R u85 Z1475 85),Z2426,Z3775⟩,⟨(R (R Z614 u74 74) u108 108),Z1756,(R u56 (R u50 Z2765 50) 56),(R Z3929 u42 42)⟩,⟨Z821,(R u101 Z1938 101),(R Z3179 u64 64),Z4045⟩⟩,⟨⟨(R u20 Z151 20),(R u57 Z1248 57),(R u101 Z2307 101),Z3610⟩,⟨Z513,(R u32 Z1513 32),Z2477,Z3827⟩,⟨(R Z669 u69 69),Z1801,(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3951⟩,⟨(R u50 (R u20 Z899 20) 50),(R u101 Z1997 101),(R u127 (R Z3263 u123 123) 127),(R Z4081 u42 42)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z1338 u74 74) u122 122),(R Z2351 u42 42),Z3651⟩,⟨Z541,(R u32 Z1559 32),Z2594,Z3866⟩,⟨(R Z722 u74 74),(R (R Z1843 u44 44) u52 52),(R u121 Z2940 121),Z3974⟩,⟨Z980,(R u56 Z2030 56),Z3339,Z4104⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
