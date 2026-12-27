import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2755178 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 876579) (lf 155655) (lf 155655)) (lf 7583703057) (lf 122610110881991) (lf 3162371)) (node (node (lf 43432789811215) (lf 138553498501216) (lf 43432789811215) (lf 43432789811215)) (lf 139100906021021) (lf 140202699612319) (lf 3522869)) (node (lf 153933305790472) (lf 98531217821735768159698950) (lf 68727060930637) (lf 3506533)) (node (lf 843815) (lf 14027448519) (lf 2007219) (lf 131951059927056))) (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (lf 1482805) (lf 6376087579) (lf 3490055)) (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (lf 8523341855) (lf 1013431976714764496) (lf 3227975)) (node (lf 981886983952621714) (lf 12101424440460528091144) (lf 69826572574767) (lf 3342703)) (node (lf 385059) (lf 53331750395921) (lf 136905641238745) (lf 1925144))) (node (node (node (lf 2617368583) (lf 1925187) (lf 2617368583) (lf 2617368583)) (lf 3422871575) (lf 1008927827197264028) (lf 3522841)) (node (lf 3556974613) (lf 1515697) (lf 1612349146650951718) (lf 3260753)) (node (lf 12819095703) (lf 876635) (lf 8855513644349823500462) (lf 3449251)) (node (lf 7315267629) (lf 132505178579089) (lf 16980599003) (lf 131951865233436))) (node (node (node (lf 1677795335) (lf 136352864600136) (lf 1677795335) (lf 1677795335)) (lf 12550824091) (lf 52232641437727) (lf 3162411)) (node (lf 47830433718279) (lf 4899512325) (lf 136355080093896) (lf 3490139)) (node (lf 1466531) (lf 7315497029) (lf 132507057856721) (lf 3441023)) (node (lf 7449468967) (lf 5570600981) (lf 9335178535360133824700) (lf 136350046027806)))) (node (node (node (node (lf 1204357) (lf 16107044899) (lf 1204357) (lf 1204357)) (lf 11879686289) (lf 972895731106496662) (lf 3252619)) (node (node (lf 927828394321764486) (lf 131956831289446) (lf 927828394321764486) (lf 927828394321764486)) (lf 16980091053) (lf 140202699514015) (lf 3473719)) (node (lf 50029859676187) (lf 118210990497927) (lf 110016824881924623630434348) (lf 3424615)) (node (lf 95668720124038) (lf 16040714439) (lf 1859795) (lf 10469212184))) (node (node (node (lf 78582687194285503361908741) (lf 136351522422836) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1387141674136125460) (lf 14832853147) (lf 3244301)) (node (node (lf 1220629) (lf 139654620758136) (lf 1220629) (lf 1220629)) (lf 12819226783) (lf 7315677221) (lf 3424585)) (node (lf 1279055281468424212) (lf 114912455614661) (lf 110620845065368920025317422) (lf 3457393)) (node (lf 1433773) (lf 62128917192721) (lf 136905574121656) (lf 17046683672))) (node (node (node (lf 79187223900077411688054791) (lf 16643981379) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 170427658059798) (lf 69825498701915) (lf 3440925)) (node (lf 3556941829) (lf 581699) (lf 131407143297191) (lf 3391829)) (node (lf 1302673) (lf 1794253) (lf 62129856946257) (lf 3187075)) (node (lf 11879686309) (lf 132506252353681) (lf 2072701) (lf 10603487262))) (node (node (node (lf 40133852209157) (lf 126458199326806) (lf 40133852209157) (lf 40133852209157)) (lf 33539064504349) (lf 105785658228184424664121374) (lf 3309867)) (node (lf 2080563207) (lf 112163408068740) (lf 893035) (lf 3342687)) (node (lf 3020201989) (lf 14832771277) (lf 1085498367650955440) (lf 9663873040)) (node (lf 11879702695) (lf 186922480205844) (lf 69826438225983) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 16912449571) (lf 1335431) (lf 1335431)) (lf 1466419) (lf 136904298930391) (lf 3350935)) (node (node (lf 44533509398541) (lf 16107044971) (lf 44533509398541) (lf 44533509398541)) (lf 139100905971869) (lf 193520556818512) (lf 3244349)) (node (lf 10404369013426501148690) (lf 127008023044231) (lf 139104127393965) (lf 3178861)) (node (lf 3288653833) (lf 1712209) (lf 16712114357) (lf 12080021528))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (lf 6936804533563976614036) (lf 139103322218715) (lf 3211543)) (node (lf 29139004465171) (lf 140200551768223) (lf 195720318304292) (lf 3162443)) (node (lf 14832345243) (lf 8560262142083443769540) (lf 132507192058063) (lf 3391859)) (node (lf 1532079) (lf 114912858284177) (lf 2056315) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 17046683715) (lf 10134610055) (lf 10134610055)) (lf 4228358203) (lf 53332690001951) (lf 3490079)) (node (lf 1237015) (lf 1630403) (lf 1071984270166769830) (lf 3539285)) (node (lf 1843345) (lf 1925327) (lf 1657386792662171728) (lf 3416479)) (node (lf 15906349229) (lf 712787) (lf 208915598884924) (lf 13087522846))) (node (node (node (lf 4899086345) (lf 136353804124246) (lf 4899086345) (lf 4899086345)) (lf 68723570810925) (lf 123710025195679) (lf 3211569)) (node (lf 118208171532435) (lf 56630687899719) (lf 1941739) (lf 3473761)) (node (lf 303109) (lf 15906611405) (lf 1007667) (lf 98965710602256)) (node (lf 16040452263) (lf 52232641372183) (lf 1720444884026638398) (lf 13422362659)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 417811) (lf 136354476007638) (lf 3482023)) (node (node (lf 1812127763) (lf 16912449643) (lf 1812127763) (lf 1812127763)) (lf 4228341791) (lf 23623114832) (lf 3277119)) (node (lf 102815008776339) (lf 1646665) (lf 69826572574823) (lf 3211631)) (node (lf 162730942447624) (lf 53331750412305) (lf 3080313) (lf 14362001432))) (node (node (node (lf 1543577607) (lf 15033983072) (lf 1543577607) (lf 1543577607)) (lf 9002857884217955877012) (lf 123709890863261) (lf 3408153)) (node (lf 29139004497941) (lf 1564849) (lf 61029808136231) (lf 3342667)) (node (lf 10551960982613777399830) (lf 8560262142083443769480) (lf 132507191861423) (lf 3252619)) (node (lf 1053944579064430754) (lf 123709085556937) (lf 8523833435) (lf 123155772080156))) (node (node (node (lf 13356032135) (lf 126457259802696) (lf 13356032135) (lf 13356032135)) (lf 8254873627) (lf 69825364451415) (lf 3424553)) (node (lf 17044108140551) (lf 5167980613) (lf 136904835915977) (lf 3473751)) (node (lf 417827) (lf 1679437) (lf 132507192107241) (lf 3539325)) (node (lf 3288719375) (lf 5839151123) (lf 1139548161054703836) (lf 126454441230366))) (node (node (node (lf 24740957921293) (lf 15033262176) (lf 24740957921293) (lf 24740957921293)) (lf 11658900734477227884572) (lf 140202833862863) (lf 3391797)) (node (lf 1261021641035644936) (lf 56630151012359) (lf 1941613) (lf 3375461)) (node (lf 1368103) (lf 7449747535) (lf 1666398938913718322) (lf 117657408552976)) (node (lf 3288719377) (lf 1540282755446259734) (lf 140204511707326) (lf 15033172003))))) (node (node (node (node (node (lf 286727) (lf 1925155) (lf 286727) (lf 286727)) (lf 11216124826914795126800) (lf 119311441649815) (lf 3187075)) (node (node (lf 43432789794823) (lf 139653010145376) (lf 43432789794823) (lf 43432789794823)) (lf 12685058221) (lf 140202699579599) (lf 3359031)) (node (lf 153933305774088) (lf 118211393167559) (lf 68727060930605) (lf 3539301)) (node (lf 6912532487) (lf 14966989007) (lf 2056419) (lf 136349106503696))) (node (node (node (lf 2483200005) (lf 12080472116) (lf 2483200005) (lf 2483200005)) (lf 33538661834773) (lf 8255135771) (lf 3178761)) (node (node (lf 10403111059) (lf 138554572243056) (lf 10403111059) (lf 10403111059)) (lf 11732696719070832476190) (lf 1859683) (lf 3342663)) (node (lf 1286173) (lf 1477220814650114056) (lf 69826438291535) (lf 3375473)) (node (lf 483375) (lf 62128917192777) (lf 136905641238713) (lf 16107044888))) (node (node (node (lf 2617434119) (lf 1597547) (lf 2617434119) (lf 2617434119)) (lf 4228177943) (lf 1135028616763637916) (lf 3244315)) (node (lf 29139004465157) (lf 104466222612656) (lf 131407277777095) (lf 3293521)) (node (lf 8191210140077751713934) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 3473785)) (node (lf 4094009381) (lf 132506252353737) (lf 16980598971) (lf 136349911810076))) (node (node (node (lf 40133852209159) (lf 138551887888456) (lf 40133852209159) (lf 40133852209159)) (lf 16845856923) (lf 69825364418591) (lf 3195179)) (node (lf 5838675991) (lf 630853) (lf 1117024664621465800) (lf 3162463)) (node (lf 1859747) (lf 5167947789) (lf 1085498367919587536) (lf 3473791)) (node (lf 4228243471) (lf 22817685572) (lf 1139544861982818492) (lf 138549069316126)))) (node (node (node (node (lf 1335429) (lf 16107462768) (lf 1335429) (lf 1335429)) (lf 16174686381) (lf 999917878962077846) (lf 3260675)) (node (node (lf 927837191354310790) (lf 136354877866086) (lf 927837191354310790) (lf 927837191354310790)) (lf 16980091037) (lf 8265145767599913156766) (lf 3506487)) (node (lf 50029859659795) (lf 127007083520135) (lf 139104396091597) (lf 3457383)) (node (lf 126455045701766) (lf 13893165199) (lf 1728691) (lf 10603446296))) (node (node (node (lf 10000343173) (lf 138550545711156) (lf 10000343173) (lf 10000343173)) (lf 1387137825643986964) (lf 14967070875) (lf 3244303)) (node (node (lf 15944596496403) (lf 139654889193596) (lf 15944596496403) (lf 15944596496403)) (lf 17114325167) (lf 6644342821) (lf 3457353)) (node (lf 1279055281468375052) (lf 119311039013063) (lf 110621361578709332567638062) (lf 3482023)) (node (lf 1417379) (lf 101553901283135817486237712) (lf 136905573990584) (lf 86871887822876))) (node (node (node (lf 10134560903) (lf 16644595832) (lf 10134560903) (lf 10134560903)) (lf 170428463366166) (lf 53332690034719) (lf 3522845)) (node (lf 99516339626131) (lf 680003) (lf 1071984270166999238) (lf 3424597)) (node (lf 1843359) (lf 1925325) (lf 62129856946225) (lf 3219847)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 68727732019261) (lf 10940039198))) (node (node (node (lf 4899020805) (lf 14362173526) (lf 4899020805) (lf 4899020805)) (lf 68723570860085) (lf 105785658223678075989245982) (lf 3326251)) (node (lf 5838725143) (lf 1630279) (lf 909419) (lf 3375457)) (node (lf 368677) (lf 15906513101) (lf 1085497268139327664) (lf 85771570872336)) (node (lf 12819243183) (lf 22817570836) (lf 1720444884832075870) (lf 548899)))) (node (node (node (node (lf 1597575) (lf 16912769148) (lf 1597575) (lf 1597575)) (lf 434227) (lf 136903762043081) (lf 3416479)) (node (node (lf 10035244958226898321416) (lf 16108052592) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 139100905906333) (lf 23623114846) (lf 3277117)) (node (lf 87421711769747) (lf 7896134315035445444742) (lf 1080994218401956012) (lf 3244397)) (node (lf 3288637449) (lf 53331750412361) (lf 16980549813) (lf 548888))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (lf 9002857885867424759972) (lf 123709890977949) (lf 3277079)) (node (lf 1946329107) (lf 12819341497) (lf 195719646969892) (lf 3195211)) (node (lf 121506572230805) (lf 7969930299079227113608) (lf 132507192058031) (lf 3424627)) (node (lf 1925295) (lf 132506252353743) (lf 8523849851) (lf 13087506460))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (lf 4094124083) (lf 69825498701903) (lf 3522847)) (node (lf 17044108140563) (lf 1728707) (lf 1071983720075411622) (lf 3359063)) (node (lf 123155906789520) (lf 1794243) (lf 1657386792662171696) (lf 3441021)) (node (lf 15906218125) (lf 745555) (lf 1711436586065690684) (lf 109961766567966))) (node (node (node (lf 4899151881) (lf 138552827412566) (lf 4899151881) (lf 4899151881)) (lf 68723570810909) (lf 123710025162959) (lf 3309873)) (node (lf 118208171532423) (lf 47833655336967) (lf 1958123) (lf 3490145)) (node (lf 3557072901) (lf 1695823) (lf 811091) (lf 9664225296)) (node (lf 16040583343) (lf 1540282755446358086) (lf 14093884496544365527102) (lf 13423108168)))) (node (node (node (node (lf 872488965) (lf 109963242962996) (lf 872488965) (lf 872488965)) (lf 12550840499) (lf 136354476007624) (lf 3514795)) (node (node (lf 3422740499) (lf 16913358972) (lf 3422740499) (lf 3422740499)) (lf 8523341883) (lf 15101321437) (lf 3350935)) (node (lf 837756402579759250) (lf 44535120453701) (lf 62129856897103) (lf 3244399)) (node (lf 162730942431240) (lf 53331750395977) (lf 3080313) (lf 15033171992))) (node (node (node (lf 2617319431) (lf 15435874371) (lf 2617319431) (lf 2617319431)) (lf 9002857885867424645268) (lf 139103322218653) (lf 3424537)) (node (lf 1946361877) (lf 12685090993) (lf 1612349146651181126) (lf 3490125)) (node (lf 10551960982613777399822) (lf 8560262142083443753096) (lf 140203773452495) (lf 3375481)) (node (lf 1417261) (lf 132505178579145) (lf 8523833403) (lf 126454307012636))) (node (node (node (lf 1122313) (lf 13422649416) (lf 1122313) (lf 1122313)) (lf 12819341499) (lf 52232909938719) (lf 3457321)) (node (lf 2080579607) (lf 5167980613) (lf 136905372803273) (lf 3490135)) (node (lf 811043) (lf 5436448837) (lf 132507192107185) (lf 3359103)) (node (lf 7449485359) (lf 6107586579) (lf 1139548161054703804) (lf 10604077086))) (node (node (node (lf 9887797121270329483268) (lf 15772418144) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685107381) (lf 140202833862815) (lf 3424565)) (node (lf 1261021641035644936) (lf 56630687883271) (lf 8389533805) (lf 3391845)) (node (lf 385063) (lf 6375989319) (lf 2056437) (lf 123154966773776)) (node (lf 7583703087) (lf 12617996332616565440534) (lf 140204511576254) (lf 15033720928))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1335403) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702673) (lf 999917878962176198) (lf 3195139)) (node (node (lf 9961593105863934074886) (lf 15435915366) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685058205) (lf 122609976598687) (lf 3408183)) (node (lf 1269787) (lf 127007486189767) (lf 8389501005) (lf 3359079)) (node (lf 6912598055) (lf 16040730831) (lf 2056403) (lf 138548129792016))) (node (node (node (lf 4630683653) (lf 15772057652) (lf 4630683653) (lf 4630683653)) (lf 33538661720085) (lf 12765696389844703002650) (lf 3326217)) (node (node (lf 12013756563) (lf 139654083887216) (lf 12013756563) (lf 12013756563)) (lf 12819325087) (lf 843875) (lf 3375433)) (node (lf 33537050976269) (lf 1477224663142154248) (lf 69826438291503) (lf 3408241)) (node (lf 876603) (lf 53331750363153) (lf 136904835801273) (lf 16643981336))) (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (lf 170428463464486) (lf 1826911) (lf 3277083)) (node (lf 1946329093) (lf 1597507) (lf 128108608413863) (lf 3342673)) (node (lf 10671595665) (lf 1695949) (lf 9372022478413690945710) (lf 3506553)) (node (lf 7315234853) (lf 123709085524113) (lf 17114816731) (lf 138548935098396))) (node (node (node (lf 4899020807) (lf 139651399532616) (lf 4899020807) (lf 4899020807)) (lf 9224227824150620029082) (lf 69825364353055) (lf 3244331)) (node (lf 2080563219) (lf 565253) (lf 136355549880520) (lf 3211615)) (node (lf 1351717) (lf 12249124497688531337228) (lf 1085498367919587504) (lf 3506559)) (node (lf 7449600047) (lf 22817685524) (lf 2089087) (lf 139648580960286)))) (node (node (node (node (lf 1597573) (lf 16643981347) (lf 1597573) (lf 1597573)) (lf 16174686353) (lf 999917328870719638) (lf 3293443)) (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 103915996946589) (lf 1843297) (lf 3522871)) (node (lf 50031738740763) (lf 127008023109831) (lf 139104396091565) (lf 3506535)) (node (lf 3288653861) (lf 16040845519) (lf 1126034062429536434) (lf 286744))) (node (node (node (lf 11074084997) (lf 139650057355316) (lf 11074084997) (lf 11074084997)) (lf 11363464594523139899412) (lf 14698569883) (lf 3293455)) (node (lf 29138736029715) (lf 17114325151) (lf 7315431461) (lf 3490121)) (node (lf 10537361557) (lf 114912455614601) (lf 110621361574202983892762670) (lf 3539313)) (node (lf 1532077) (lf 123709085573321) (lf 1121530463204868280) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (lf 16711622837) (lf 53332690001999) (lf 3359007)) (node (lf 99516339626117) (lf 811075) (lf 1071984270166999206) (lf 3473749)) (node (lf 1286289) (lf 1695939) (lf 62129856716849) (lf 3375485)) (node (lf 12684992677) (lf 8855378520966094717072) (lf 208915598884972) (lf 98966650126366))) (node (node (node (lf 1677860873) (lf 15772336214) (lf 1677860873) (lf 1677860873)) (lf 68723570860061) (lf 123710025195735) (lf 3457327)) (node (lf 5838659591) (lf 47834058006599) (lf 876643) (lf 3408225)) (node (lf 3557072901) (lf 14832738501) (lf 1007715) (lf 86871082516496)) (node (lf 12819226791) (lf 1761367) (lf 1720444884832075838) (lf 1335363)))) (node (node (node (node (lf 1335443) (lf 17046986878) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 136904298930377) (lf 3449251)) (node (node (lf 7674638247921714299016) (lf 16643981419) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9298010295745849426076) (lf 193520556818512) (lf 3326269)) (node (lf 120407194837147) (lf 8486430125394151096454) (lf 1135037413930401964) (lf 3309933)) (node (lf 162730942447652) (lf 62127843434569) (lf 2039929) (lf 1597464))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 9002857885867424759956) (lf 139103053766813) (lf 3326231)) (node (lf 3556941843) (lf 12819308721) (lf 195720318058532) (lf 3244363)) (node (lf 14832345237) (lf 8560226109437932765320) (lf 140203907735759) (lf 3506547)) (node (lf 1532067) (lf 123709085573265) (lf 8389615707) (lf 109961632350236))) (node (node (node (lf 11208417415) (lf 117661166649416) (lf 11208417415) (lf 11208417415)) (lf 8254890043) (lf 53332689936415) (lf 3375401)) (node (lf 1677910035) (lf 1859779) (lf 136905372803303) (lf 3408215)) (node (lf 303139) (lf 1925339) (lf 1657386792661942320) (lf 3473789)) (node (lf 3288719399) (lf 679955) (lf 208915598770236) (lf 117658348077086))) (node (node (node (lf 79791760533807327459983364) (lf 139652339056726) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 68723570745373) (lf 140202833862871) (lf 3326257)) (node (lf 86871553228934) (lf 56629748359175) (lf 1925347) (lf 3514795)) (node (lf 99517413499013) (lf 5436465223) (lf 811059) (lf 13087408144)) (node (lf 8781505959783715618958) (lf 1540282755446358038) (lf 140203773386943) (lf 14362001443)))) (node (node (node (node (lf 1409359877) (lf 117659824472116) (lf 1409359877) (lf 1409359877)) (lf 12148170899) (lf 6376087635) (lf 3547567)) (node (node (lf 5570224147) (lf 17046683755) (lf 5570224147) (lf 5570224147)) (lf 4228243487) (lf 15101321433) (lf 3547567)) (node (lf 981886983952629915) (lf 1477224663142154308) (lf 62129856897071) (lf 3285391)) (node (lf 385069) (lf 62127843418185) (lf 3080313) (lf 15435874328))) (node (node (node (lf 4764803079) (lf 15436636262) (lf 4764803079) (lf 4764803079)) (lf 4228276263) (lf 139103053652125) (lf 3473689)) (node (lf 29138736029701) (lf 1548473) (lf 1612349146651181094) (lf 3178833)) (node (lf 10551960982613777367054) (lf 745549) (lf 140203773452463) (lf 3408249)) (node (lf 3288703013) (lf 132506252353741) (lf 8255135803) (lf 10469859356))) (node (node (node (lf 13745036271623) (lf 15772221512) (lf 13745036271623) (lf 13745036271623)) (lf 12685107355) (lf 69825364451359) (lf 3506473)) (node (lf 47830836387863) (lf 598085) (lf 136355549880550) (lf 3539287)) (node (lf 1351843) (lf 7315529805) (lf 132507192074449) (lf 3383707)) (node (lf 4228243495) (lf 14698602707) (lf 1139548161054572732) (lf 15771877406))) (node (node (node (lf 9887797121271134789636) (lf 131956428636256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16980091067) (lf 140202699612375) (lf 3473717)) (node (lf 153933305790484) (lf 98530627489893313900199942) (lf 7584194637) (lf 3424613)) (node (lf 6912598055) (lf 7449731143) (lf 2007267) (lf 126453501706256)) (node (lf 3288702993) (lf 122610110882003) (lf 140203706269886) (lf 15435874339))))) (node (node (node (node (node (lf 1106053) (lf 1925283) (lf 1106053) (lf 1106053)) (lf 16174686383) (lf 999917878962176150) (lf 3227907)) (node (node (lf 9961593105864873598982) (lf 15772467302) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16980091061) (lf 140202699579551) (lf 3424567)) (node (lf 32437673631771) (lf 127008023060679) (lf 8389500973) (lf 3408231)) (node (lf 6912532487) (lf 14966972615) (lf 2056371) (lf 139647641436176))) (node (node (node (lf 4630814725) (lf 131953475846196) (lf 4630814725) (lf 4630814725)) (lf 1387141674136125476) (lf 14967087323) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17114325179) (lf 7315677253) (lf 3408201)) (node (lf 1279038238836817932) (lf 1477224663142137864) (lf 69826438094895) (lf 3441009)) (node (lf 10994736881380318609442) (lf 62127843385361) (lf 136905574121688) (lf 16912449560))) (node (node (node (lf 4765048839) (lf 16107724912) (lf 4765048839) (lf 4765048839)) (lf 170428463464470) (lf 53332690034775) (lf 3375389)) (node (lf 3557007381) (lf 565315) (lf 127008828350631) (lf 3375445)) (node (lf 1302685) (lf 1679555) (lf 1974385) (lf 3539321)) (node (lf 7315365933) (lf 132505178546321) (lf 17114816699) (lf 139648446742556))) (node (node (node (lf 1677795333) (lf 123159664394326) (lf 1677795333) (lf 1677795333)) (lf 1548349) (lf 105784551419033653416149022) (lf 3260715)) (node (lf 5838659603) (lf 109964384813188) (lf 1925227) (lf 3318163)) (node (lf 3557138469) (lf 14027432133) (lf 1085498367919390896) (lf 3539327)) (node (lf 91277957943850287122137102) (lf 186922480205844) (lf 69827243663423) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 1080961229026328720) (lf 123709622509769) (lf 3326211)) (node (node (lf 44531361882121) (lf 139653412798566) (lf 44531361882121) (lf 44531361882121)) (lf 139100905971885) (lf 193520556818512) (lf 3178813)) (node (lf 10404224882845128286226) (lf 118211393151111) (lf 132507057627309) (lf 3539303)) (node (lf 2617548809) (lf 8781650092566125265038) (lf 16980582645) (lf 1335320))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 1387141674136010772) (lf 9224371956933029675162) (lf 3522833)) (node (lf 1677893651) (lf 140200551866527) (lf 195720318304324) (lf 3539273)) (node (lf 12684861595) (lf 128107668906183) (lf 140203907735783) (lf 3359091)) (node (lf 1925293) (lf 132505178595529) (lf 136904768684216) (lf 98966515908636))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (lf 16644513972) (lf 69825498701911) (lf 3440927)) (node (lf 85771907383428) (lf 1614019) (lf 1044962122311188646) (lf 3490133)) (node (lf 1843357) (lf 1794255) (lf 62129722499121) (lf 3391869)) (node (lf 15906218149) (lf 1728595) (lf 1711436586065690684) (lf 10603749406))) (node (node (node (lf 40133852274697) (lf 131955757547606) (lf 40133852274697) (lf 40133852274697)) (lf 33538661785629) (lf 140202833862875) (lf 3178801)) (node (lf 84023517438318590189256710) (lf 56630151028807) (lf 1007723) (lf 3440993)) (node (lf 434213) (lf 15906480325) (lf 1007699) (lf 10939924496)) (node (lf 11745419407) (lf 47834326425623) (lf 1720444884831944766) (lf 1597603)))) (node (node (node (node (lf 1597587) (lf 12080144436) (lf 1597587) (lf 1597587)) (lf 483379) (lf 123159866687688) (lf 3457285)) (node (node (lf 1543675923) (lf 16644923512) (lf 1543675923) (lf 1543675923)) (lf 1564735) (lf 193520556818512) (lf 3211583)) (node (lf 102814874558611) (lf 8486466154191170060422) (lf 1957999) (lf 3342701)) (node (lf 162730271342600) (lf 62128917192783) (lf 3080313) (lf 13422362648))) (node (node (node (lf 7231862348606289805445) (lf 15033172035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9002839869819446395028) (lf 139103322218701) (lf 3375385)) (node (lf 15944596496389) (lf 1564857) (lf 1892455) (lf 3293515)) (node (lf 52231030431767) (lf 8560262138234951729288) (lf 140203907735727) (lf 3539315)) (node (lf 1925307) (lf 132505178595473) (lf 8389615675) (lf 117658213859356))) (node (node (node (lf 13355901063) (lf 123158724870216) (lf 13355901063) (lf 13355901063)) (lf 8254906427) (lf 69825498701855) (lf 3408169)) (node (lf 47830433718291) (lf 1613893) (lf 132506789404873) (lf 3424599)) (node (lf 319523) (lf 1053962173398220994) (lf 1657386792527724592) (lf 3506557)) (node (lf 4228259887) (lf 6107619411) (lf 139105067180253) (lf 123155906297886))) (node (node (node (lf 79174032212100) (lf 126458870415456) (lf 79174032212100) (lf 79174032212100)) (lf 11658617006051033448476) (lf 123710025162911) (lf 3375413)) (node (lf 13745439023113) (lf 56630687948871) (lf 2056427) (lf 3539297)) (node (lf 94569074278532) (lf 6376005711) (lf 679987) (lf 109960827043856)) (node (lf 1450033) (lf 1540278906820018198) (lf 140204511707358) (lf 14362632278)))) (node (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 837768498751226002) (lf 8255168603) (lf 3383707)) (node (node (lf 10134659219) (lf 17047576702) (lf 10134659219) (lf 10134659219)) (lf 8523341871) (lf 15101305049) (lf 3211591)) (node (lf 981886983818403986) (lf 12101424440460528091144) (lf 69826572574799) (lf 3309935)) (node (lf 483373) (lf 62128917192781) (lf 3080313) (lf 876568))) (node (node (node (lf 1543626759) (lf 876611) (lf 1543626759) (lf 1543626759)) (lf 4228276247) (lf 1135030266232520908) (lf 3490073)) (node (lf 1677893637) (lf 1548465) (lf 1612345298024710182) (lf 3244369)) (node (lf 10671579287) (lf 745551) (lf 9372026984762366017742) (lf 3424633)) (node (lf 4094042157) (lf 123709085556881) (lf 17114833147) (lf 15771861020))) (node (node (node (lf 1140924423) (lf 131954818023496) (lf 1140924423) (lf 1140924423)) (lf 12819325083) (lf 69825364418639) (lf 3522857)) (node (lf 1677910023) (lf 4899512325) (lf 131957033582792) (lf 3359067)) (node (lf 1368227) (lf 5436448781) (lf 132507192074417) (lf 3408255)) (node (lf 3154436111) (lf 14430134419) (lf 1139548160517701820) (lf 131951999451166))) (node (node (node (lf 25840603766799) (lf 136354475212896) (lf 25840603766799) (lf 25840603766799)) (lf 139100906021045) (lf 122610245099679) (lf 3506485)) (node (lf 1261021641035644936) (lf 98531217785703672605851654) (lf 7584194605) (lf 3457381)) (node (lf 319495) (lf 7449862223) (lf 2007251) (lf 15771762704)) (node (lf 7583703085) (lf 119311441748167) (lf 1148555359906676926) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bba456c2f107e5 0x124c457c63b0e82 0x22ce06080fd1163 0x8c611885810475) (w 0xa8411dc5b30bdd 0x22d61e883f48b03 0x22de2e6856f07c5 0x185430c87530d9a)) (q (w 0xb7425a86fd0dfe 0xaac0dc48b989f6 0x15bc2f748bb854e 0x22fe3a886fa917b) (w 0x18dc30f86d307f1 0x230e22888c18202 0x177e2f1857b0bbd 0x8a22f1c45107f1))) (q (q (w 0x1012462c2130182 0x1d7436948c78906 0x922465c6a51193 0x1a0a466c4bf0aea) (w 0x234631b88cf8eba 0x30410980fd048e 0x235622b858091a7 0x1bb446bc7510e9d)) (q (w 0x124c46dc5cd11b3 0x1246fc50511bb 0x912470c06100ce 0x19940d3829f02f6) (w 0x238e00286070c12 0x17b2472c0e301f9 0x16142fb48e78a32 0x4b4050811a91d3)))) (q (q (q (w 0x23ae12e8120825b 0x91a476c8c90c6d 0x1a2c477c5ef0ae2 0x1b6c30a861b0ec2) (w 0x15dc1fa48f18dae 0x23d6109824691e7 0x1d6a47bc3d107c9 0x23ee3a688f98eba)) (q (w 0x23f623983030815 0x173447fc8d70e49 0x2e411449018aa2 0x178e06e85e29207) (w 0x24162c88593114d 0x2204483c14b0fc5 0xa9415481b89213 0xaa625284ba854b))) (q (q (w 0x1e943cb84150f35 0x1d6c3ae873a9217 0x16fc2ee490d8b36 0x1b4c3ae86c6921f) (w 0x21fc0a587e09223 0x19ec3a086489227 0x245e3a586b2922b 0x24661438593121d)) (q (w 0x1d6c48dc75d0dd5 0x187c3978578923b 0x247e2c785a68e5f 0x19ea490c4d90b4d) (w 0xab42fd49238e82 0x1c2c39586d8924b 0x24a64678676924f 0x1b22495c5730965))))) (q (q (q (q (w 0x24be376892d8ea2 0x8b248dc91b0da5 0xfca498c12b122a 0x1bd437949339236) (w 0x108c12c8110926b 0x184c33c822a84b3 0x24de18384088847 0x1b2a49cc58f0b55)) (q (w 0xfa4324893b8e82 0x15bc2f5493d8256 0x25062df85da927f 0x16ba4a1c75d0e99) (w 0x77c122494589b6 0x1a0c12241df83c6 0x251e109822a83c7 0x20aa4a4c75d0e45))) (q (q (w 0x1c924a5c5910b1e 0x186c3a2494d8ea2 0x1ada379c6f30b36 0x69c1a186690dce) (w 0x25462d58860929f 0x254e2c9858f1051 0x255643085911035 0x164c4abc2870bb9)) (q (w 0x69c308866a92b3 0x256e2bf84088cd7 0x257633c87510e79 0x25864a3895f8b36) (w 0x17724b1c5750965 0xce24b2c2910b26 0x18d21b3c33706ce 0x1d4433c46358c22)))) (q (q (q (w 0x203c425801892cf 0x25a628585de9097 0x1bd433f496b887a 0x8ac4b7c6cf12db) (w 0x1b324b9c3e712e3 0xf9c4bac6ff0e56 0x24bc24c49778966 0x25ee2bb83e892f3)) (q (w 0x25e41f5422d845a 0x25f637a86ce92f3 0x1cfa4bfc4f90bbd 0x24b439e49818e82) (w 0x26163ae87049307 0x16e42f749878df2 0x262e2e0842e9313 0xd5a4c6c4370941))) (q (q (w 0x19a40d3498f886a 0x1d6e4a4875a8cd3 0x165a4a4c43b12c9 0x184c34249919306) (w 0x264e1098679048e 0x1f4400c4995928e 0x6c410f47d18f96 0x265e0af824d0312)) (q (w 0x1d4a4ccc9230ea5 0x26642e8499b8e82 0x267e27d85d4933b 0x195a4d0c213044d) (w 0x89a4d1c6790ea2 0x8a24cec273133a 0x245c38c49a58aee 0x26a629489a78686)))))) (q (q (q (q (q (w 0x1d844d5c7410dad 0x26be3a086a8935b 0x26ce19289b18dde 0x16fc2fb49b5892e) (w 0x1d843a08686936f 0x26e62f782450d0f 0x181a4ddc0710ed1 0x1433289bd8e72)) (q (w 0x270614781b8937f 0x196639387410cb1 0x1ad213fc27f1381 0x26f61a18005137a) (w 0x270630f874d0b99 0x123a4e1c935092d 0x1d3c2e848db91b6 0x23642e849c58c26))) (q (q (w 0x12c24e3c49911b3 0x113c1f949c98ada 0x1b243a886a69397 0x45421a842e939b) (w 0x27461098244939f 0xa0614082930371 0x12ca149c43d131d 0x24742f7498f82de)) (q (w 0x183e308860e93a7 0xf8c308c573095d 0x275630986c90df6 0x184c4ebc6ed0925) (w 0x276e37a86da93b3 0x5bc0ca49dd8d16 0x27860b788b893bf 0xf9a4f1c5b30b99)))) (q (q (q (w 0x31c1f249e58ae6 0x27a60a3878a93cf 0x84c12289eb8542 0x1b6c30d868b02f2) (w 0x187c36389e70f12 0xbac22783f30da6 0x9342d449ed87a2 0x1e444f8c59113df)) (q (w 0x1e424f6c4c513da 0x27ce26285a9049a 0x16cc22b82a11371 0xe9416e897893eb) (w 0x5243c48769018e 0x12d24fbc797028e 0x13e416e89f982de 0xe8c24b49fb8aca))) (q (q (w 0x1bac37c89fb0f46 0xa8412286830c3e 0x7a44fb878b08ae 0x5e40af82130312) (w 0xc1c3cb84c900b2 0x27cc26289ed0f32 0x15cc4c749f38f52 0x185436586fd07c6)) (q (w 0xc1c3cb82dd0ea6 0x16443c889ed0f32 0x6224f6c7a913e6 0x27ee2b289f783d2) (w 0x173427c84fb0f46 0x131402c89ed02be 0x163c3d385b30992 0x6224f6c7a913e6))))) (q (q (q (q (w 0x27f62fc89f383da 0x1640af89ff8af6 0x27ce4f985fc9403 0x280650085a70802) (w 0x1640af83d10f32 0x1b4c27d89c09407 0xcac2b483f30f46 0x10042d883130f32)) (q (w 0x17f42fc8445070e 0xb440c481ed03d2 0x280c02c815f05d6 0x13142d384c913da) (w 0x27060af81888657 0xcaa501c1ed00b2 0x132402c815f13fe 0x16fc4fe432b93da))) (q (q (w 0x27fe02c815f13fb 0x27b44ff832b0f4d 0x24cc249432b8992 0x27b62bb83e29267) (w 0x15dc11589d90cf1 0x23943db49d98182 0x8a413980c1028e 0x186c31c867f0426)) (q (w 0xf9436486cf0c26 0x5bc4ec49ff8182 0x1bac24949d993fe 0x24ca4ffc6d30c3e) (w 0x2764126881d07a2 0x169c2d484010916 0x280c2fc857b0b8a 0x12341758445070e)))) (q (q (q (w 0x24ce19584c9098a 0x27ca4ecc3a30931 0x132402c815f1266 0x236646c84929267) (w 0x27ce2b481cb0ac5 0x17da501c9ff0bc5 0x16bc2bd8a058802 0x15ec2d34a078b52)) (q (w 0x28262fe85f90802 0x27ce2b189f30a29 0x9222e3c5c70371 0x84c1fc8a0b93ba) (w 0x3744614a0d81c6 0x283e46b86389187 0x1974508c6f50d59 0x190630e86409427))) (q (q (w 0xea424b4a158206 0x13ec2b28826942f 0xb741f14a1989f2 0x287605d87ae9437) (w 0xf9250fc93b0ea5 0x1d4c36785d10ade 0x19ec33f86150c36 0x182430380049443)) (q (w 0x78e30f81e29447 0x15dc30a86cb07c9 0x28842e882290ea6 0x289e16e8864944b) (w 0xf941e88875060e 0x19fc30d86cf07d6 0x304109816f0456 0xfac4e6831e9453))))))) (q (q (q (q (q (q (w 0xcac4998a289457 0x1640af89fa9453 0x28b627d85cc93f7 0x19ec517c16f0455) (w 0x13ec2e687530c2a 0x24444e54a318b66 0x21ba519c3d107ca 0x173427c89fb1462)) (q (w 0x8ac33d86150ea6 0x1314183821302de 0x16cc1758a330992 0x27ee0a687b48cf7) (w 0x8ac518c57707c9 0x1dda51ac6790d92 0x1b403987b5029a 0x28d430986390206))) (q (q (w 0x19ec2d98a2504e6 0x5bc19580c11452 0x15a41b585148cf7 0x27c441645158aca) (w 0x12bc1268a189453 0xf8c0cc857303ee 0x186c36486fb0cba 0xc8c35386ad0c26)) (q (w 0xbac0bc82dd00e6 0x19ec19584c9098a 0x28640fb81988df7 0x186c3a7865d0b9a) (w 0xc8c35386ad0c26 0x20b403985b305ba 0xbac37d85a90b22 0x24cc26484c502f2)))) (q (q (q (w 0x272a37dc67b0656 0xf4450cc44f13fe 0x25544168307103a 0x255617585950b22) (w 0x2ec3e681470f5d 0x20742278a331406 0x280e175881b060e 0x280a51bc4fb10bd)) (q (w 0x1bec4aa85a9049a 0x131419589330cf6 0x28e6126882c9407 0x1bec4aa85a91406) (w 0x19ee26289330cf6 0x91237dc06d0201 0x185434186cb13da 0x18563a687530c3e))) (q (q (w 0x206a365c0730645 0x19ac390493385ba 0x27b61b085cc92ab 0x197a501c0730f69) (w 0x1874346465f8c3a 0x28ee1d183248d1b 0x1a0251ec0c1128d 0x26fc0d3461d8c3a)) (q (w 0x28fe05d8102937f 0x8a2520c9b10931 0xe8c18e4a219442 0x199633281a69487) (w 0xf92522c5750489 0x29262e68a47943e 0x292e1f2856f0b99 0x2922526c6c70e9a))))) (q (q (q (q (w 0xd0a527c5710aee 0x9ec0dc46b58d6a 0xf8c2b785d094a3 0x294e30986c90e9e) (w 0x1bc4394c72b0e51 0xc7252ac4990aae 0x295e16e84991362 0xb7418e4a598746)) (q (w 0x16fc50285a694b7 0x281643288630b1e 0x280602c815f1401 0x29760af89f70ad1) (w 0x296452b88a50722 0x1641758a051402 0x280618384c9098a 0x18e24cbc9970b19))) (q (q (w 0x1a9a502c6790ea2 0x284418e4a57917e 0x297e05d87b494b3 0x8d2530c8bf0cad) (w 0x30411541cd839a 0x36c15088d294c7 0x299e39586aa94cb 0x30450e4a698c7a)) (q (w 0x29ae052821e943b 0xfaa536ca690205 0x2872537c6130d92 0x8043b88103029a) (w 0x186c31e865d0332 0x28ec35586ad0c32 0x28ea30cc17900e6 0x1864060807314da)))) (q (q (q (w 0x131417585a9049a 0x126230cc58f0656 0x1b41d48103115e 0x1f4c0a487770d57) (w 0x93440d80c114ca 0x92a538c58f0b52 0x18645384a7381b6 0x19ec5008307098a)) (q (w 0x50c3e946198656 0x93440d8a6b14ca 0x142c1ab85c10b1a 0x7bc0f681e90aca) (w 0x16a40af81890362 0x100c1ff885d0b1e 0xb4442f85a70802 0x131c26484c500b2))) (q (q (w 0x7be2c7830d060e 0x238a538c58f0b51 0x35406f816702da 0x924531822904d2) (w 0x51c34186790f82 0x18dc31c861f0c26 0x211453281030fbe 0x84c06088091122)) (q (w 0x19e6039824d104e 0x287403982dd1455 0x934535842f0526 0x6cc0d882eb05a2) (w 0x170402c815f0312 0x142c1ab85c10b1a 0x19e452e85650722 0x13240bc82d10802)))))) (q (q (q (q (q (w 0x7a40d9858f061a 0x29c402c815f0312 0x19ec500861903de 0x7be26284c70656) (w 0x402149c5710bdd 0x7bc2d3440191a2 0x169a0f7c58f098a 0x13142c781ef07fe)) (q (w 0xffe496863883df 0x131e30186010009 0x6240d481e90a29 0x1324262805902be) (w 0x29ca0f4c8a31136 0x5243f185158542 0x19740cc82010f0a 0x1ab430f861b0d06))) (q (q (w 0xbac0398a3b0d4a 0xc1c4318a0102f2 0x29bc35341e983d2 0x180e0b7894a8c03) (w 0xcac33d81ef03d1 0x184c36483e483d3 0x186614287c483df 0x3f405480bb046a)) (q (w 0x1a2c1248211049a 0x1b6c30f861b0c6e 0xbac07183f70da6 0x21cc19583d102f2) (w 0x232433b465d83d2 0xf440718a3d07ee 0x196e395865a8cf3 0xbac33c46ad8c7a)))) (q (q (q (w 0x239447683f68cf3 0x19e2364c3d101c6 0x20ac0f4887302de 0xfda32ec32b0cba) (w 0x38c1098a019416 0xf4432e894b1477 0xcac0bc82eb10e6 0x13dc2e3465d83d2)) (q (w 0xf941ff80fc8b8f 0x29be1ff83e494bb 0x29d60aa815914c5 0x124a53bc3a90ef1) (w 0x1b43bc4a79888a 0x29f606f810094f7 0x182430388e1000a 0x182633d865c8c0f))) (q (q (w 0x1976060816f1469 0x17e231dc7410c75 0x57c4fb467b8b7e 0x272e1e889ca91c3) (w 0x92c14b867b1471 0xfdc36d861b0d16 0x186e1e880e31476 0x57c30d89fd10e9)) (q (w 0x186e2c785a902f2 0x1f340a38a1d07c9 0x187c36388f10542 0x272c2278a0d0da6) (w 0x27de0bc83d101c6 0x40c03681490ef1 0x299430987d50c72 0x207432ec0c10cba))))) (q (q (q (q (w 0x163c2d4824d13ee 0xbac0f486090c36 0xcac26484c500b2 0xcae109824883d3) (w 0x1732304c3a31035 0x40a309c6130e9e 0x5bc0cb461b817a 0x187c341824893ef)) (q (w 0x15c42e8461f81b6 0x25b411449fd8452 0x29a4080496d8c7e 0x28e603987d2946b) (w 0x1cc3658a1313ed 0x29fe50a86f69427 0x2a0637a87010969 0x2882541c75d0ca9))) (q (q (w 0x2552542c273018e 0x7942bc852902b6 0x1524135822306f2 0x17ac11d84e9038e) (w 0x1cd42e685d1091e 0x1bd43a686eb0ec2 0x1b5c36d875d0e82 0xf444e58a330da6)) (q (w 0x1b92111c44f0b66 0x11ac36bc343122e 0x245e3ab8a2c8db7 0x154a519c28314a1) (w 0x207a3adc5eb0eb6 0x1e6c4338a0d049a 0xe1c2d38313082a 0x17e42fe857b088a)))) (q (q (q (w 0x5e40c481ed1412 0x16416882eb02be 0x28260f484c9098a 0x242c4338a0d103d) (w 0xe1c1898319082a 0x15ec2c885f7088a 0x28242d485af140e 0xb44175859502f2)) (q (w 0x7a426484c500b2 0xf4451d882c870f 0x105443a85a70b22 0x284a264c2eb060e) (w 0x132443282eb05ba 0x5e43d488831452 0xe1e26281e9070e 0x1be2262c65f0329))) (q (q (w 0x12c2264c6830eba 0x281e11586838aea 0x1a743a086810dfa 0x1742340c7590ea6) (w 0x9cc06388f7143e 0x15a41b585649413 0x284e0398198941b 0x16aa514c4051039)) (q (w 0x7241194a3b8822 0x7260e585db0b0e 0x253a528c5190bd5 0x3ea083c1070212) (w 0x1d043b0410987fe 0x27364e68326950f 0x2a2605d810907cd 0x1bf2545c5911475)))))))) (q (q (q (q (q (q (q (w 0x11cc2024a8d9336 0xa560a78294951f 0x2a461ee846d0809 0x2a4e206849d0811) (w 0x2a56039806d0eed 0x2a5e143889b1465 0x1b4c3ae86c707c9 0x2a661e888b5143a)) (q (w 0x3ea54dc47b0bf5 0x29bc07d4a9d8c82 0x250e4a18704953f 0xfda523ca470ba1) (w 0x2a8e2608aa1924e 0x6b410d81770465 0x3ee53480fa954b 0xc8a534c1650461))) (q (q (w 0x14944a74aa794ae 0x15cc25f4aa98a46 0x2ab626c85ac9557 0x154c393c7410e4d) (w 0x13ec557c4bd0e12 0x1602558c4a50a32 0x9cc1164ab388c6 0x1d0437e422d818e)) (q (w 0x174c54684b08dfb 0x224a55ac50702d6 0x12ba55bc85d09b6 0x13e42ed497592ea) (w 0x2a1e54387089573 0xf9a385c72b0e15 0x2aee18c83d11266 0x2ad255ec181097d)))) (q (q (q (w 0x2a0c3824ab584ea 0x2a0e03f81068e0b 0x8b2367ca810d9d 0xfa2116c6cd0cfa) (w 0x1cac37f4a8192de 0x2afe26a85ae8dff 0xc9c2ab87270d51 0x8d2354c071074e)) (q (w 0x1772560c5dd0b0e 0xbac2674ac3893e 0x266c39f4ac582f2 0x2b1e2cb85d11337) (w 0x232439d4ac98b66 0x2b3617584be9597 0x2b3e2cb8acb07e9 0x26b445a4ad187a2))) (q (q (w 0x2b56486823a95a7 0xae015802d0461 0x260e2cb898307c9 0x6260f680550311) (w 0x2aca0f6c0a90461 0x2ace075846315a6 0x155a569c04f099d 0x22d247fc5cd11fe)) (q (w 0x118c488c8f71222 0x2b662c185f895af 0xe9c1934adb89a6 0x183e307800495bb) (w 0x4a40958079020d 0x2b7e23a840a80f3 0x1fc083827500f1 0x193c09e81390102))))) (q (q (q (q (w 0x1c419340798c92 0x193e28b85f880ff 0x1b4c3ae86c707c5 0x2b8625284bc8da7) (w 0x8da4c1c3d11305 0x1c9c39f41cd839a 0x1cfe23a84068e4f 0x154a534c26714d1)) (q (w 0x12fa3a7c74f129a 0x2b8e178894d894a 0x2b9627c85b10bb5 0x1e8a573c1cf0bbd) (w 0x17e2574c7690402 0x8044514aeb8b8e 0x135c19c47858f0a 0x8043bb4aed8786))) (q (q (w 0x1c0674aef90be 0x1d043844af1801e 0x2bce1d387688e13 0x2bd6144827d0371) (w 0x17b2329c69d0ca5 0x10544a24af78b66 0x17ec29b85c695f3 0xa5c2fd4afb8bfa)) (q (w 0x2bf62b885b1048e 0x171c0dc82af0bf5 0x2bfe16e8862855f 0x62a0c4c15f0311) (w 0x58410f418b82be 0x15162798544843f 0x150229fc4f30a7d 0xb4418a454189e6)))) (q (q (q (w 0xc4e1688312862b 0xb9a174c2cf05d1 0x103c47e42e7859e 0xc5e168831691fb) (w 0x144a2a1c4f30a85 0x5740bb451389e2 0x29ae1308a6a82ef 0xbf2284c4e90a11)) (q (w 0xb2418042fd8592 0xbfe16482fe8603 0x14b2295c4eb0a55 0x13ac294452d89d6) (w 0x72614781c88a53 0x1aa2552c1b51549 0x13ac55446a98402 0x2a662c88a989553))) (q (q (w 0x12471c15511c5 0x1814002460d8c1a 0x1630580048c0b 0x122014c6170051) (w 0x19840d340498c42 0x185e33181a68c17 0x79a0d3c667034d 0x1ac41a141e78cda)) (q (w 0x198635983428c43 0xd0a331c6b70685 0x1aec1b243438d72 0x199e36f842486cb) (w 0x15e2212c6e10849 0x1ccc2bc466d8e62 0x1ace39b85788d63 0x19322bcc7350af1)))))) (q (q (q (q (q (w 0x1d74333464d8eba 0x19b63a8866c8ccf 0x79a014c72b0051 0x1d0435841e78e56) (w 0x18fe37a863e8d63 0x122328c6f50ca1 0x1bd41b240498dea 0x109637a842486cb)) (q (w 0x18ba325c69d0c95 0x1d24371462f8d3a 0x182e3a4860a8d3b 0x1812310c7490c41) (w 0x1d2c30b46058e96 0x19863a586608c2f 0x1b02350c7390d41 0x1c7400246b78e3a))) (q (q (w 0x69e38e81a6800b 0x1b0a316c6e70c59 0x1b9c30646b98dce 0x198e37386628c1b) (w 0x1a52312c69b0c49 0x1a6c33a46958d36 0xd361a680188ceb 0x62169c2d30031)) (q (w 0x210c00c42cf859e 0xb1616280188d37 0x62168c2d10031 0xd1c00c42d585aa) (w 0xd4e1a98018868f 0x6235dc8310031 0x214c00c46c1909e 0x1b7e42380188d87)))) (q (q (q (w 0x62370c8350031 0x1e5400c46e3907a 0x1bd641c80188dcf 0x6238ec8190031) (w 0x1ecc00c472b8eea 0x5e00b83568033 0xd5a398c7ef06ad 0x4c1ab400d801a)) (q (w 0xd5e40387308027 0x1a6a398c16114d5 0x1fb4162469b900a 0xb560b182d4858b) (w 0x1b0235dc7f30d75 0x205436146c19026 0x1b7e40586de8d87 0x1b8a370c7f70dc1))) (q (q (w 0x1e3c37346e38ffe 0x1bd63fd86f48dcf 0x1caa38ec7e90e39 0x1eb400c472b8ede) (w 0x7262c981c88033 0x89a399c16f140d 0x259c45f816f12c6 0x4c00b884a8e6b)) (q (w 0x89a39bc897001a 0x1d4c30e86fd0d06 0x5bc27d85cf0eb2 0x1d0634682468e73) (w 0x7442ee47498ece 0x184c3af474b8a26 0x16644ae82288c27 0x253a3aec2130ea3))))) (q (q (q (q (w 0x12cc27481c106c2 0x1464410476f8962 0x1d2c2ec4775904e 0x4e4541813c8e97) (w 0x22d2040c13d0102 0x19642ab479591e2 0x80403683a90336 0x1ece37f84b08cb3)) (q (w 0x1ce4113856d0cfa 0x1ce42b884fb02de 0x134c28b85ec8e73 0x8ca3f7c5830b62) (w 0x2a9410d88198062 0x145c3a785cc9063 0x1d3e2fd85fd0b62 0x235c258856d0b99))) (q (q (w 0xf4c4de4835917e 0x2ec1f5483987aa 0x210e1d18326907b 0xc9a423c0bb12f1) (w 0xffc1f5484f94da 0x2ec4aec10310a7 0x25e6520832692c7 0x281e27e839f14a9)) (q (w 0x15cc11881650965 0x29061f583e30152 0x2902535c1cf0a25 0x20e2536c92d117e) (w 0xdc45354a8380c2 0x24b44bd822894d7 0x15c4510497b92ce 0x60c4df4a21944a)))) (q (q (q (w 0x16fc2fd417d82fa 0xc40e78176944b 0x17742c38233046a 0x20c411a40318bbe) (w 0x8140dc48318436 0x35451142058412 0x2a96183840c8413 0x2c062ba82170edd)) (q (w 0x129428c81810979 0x134c18384e49607 0x6540b58668960b 0x2c1e14f82430536) (w 0xd0a4c4c4491311 0xd0a584c397073e 0x125c2ab845309fa 0x183458389891612))) (q (q (w 0x19c03080d50c1e 0x3fa583c10301fa 0x123a585c1990486 0x13f42a84b0d8bd2) (w 0x2c462c28408961f 0x2c4e07f81910495 0x2b8258ac0b70205 0x112c2494b178302)) (q (w 0x40412181989633 0xa8406d88ee9637 0x128c58284cc91df 0x2c160bc818d0962) (w 0x5c458ec217137d 0x2c1258fc197048a 0x2c162a385170a96 0x2b962a88ae50bd9))))))) (q (q (q (q (q (q (w 0x154a586cb0d0aa9 0x652590c4e909d6 0xf8a591c15702aa 0x26fa592c2cb058e) (w 0x5ac0b8817f015e 0x2c2e0cd81991616 0x170423f83dd139d 0x2c9e320872c939f)) (q (w 0x8741ef80f1014d 0x1092053c0cb0226 0x1ad408784490b72 0x18441c8a230c86) (w 0x2c2c05d80bf015e 0xa6c150829f160e 0x2c8c39d88f90c82 0xe5c59087470cbe))) (q (q (w 0x1d0c3948b0d073e 0x2c6a065c745126a 0xf92089c65f0c82 0x1cb45864b078176) (w 0x1b41d481130dee 0xf940338a829617 0x91a541c0bb0206 0x37c3074b0d9462)) (q (w 0x40c08080bf015e 0x35405780fc9637 0x19c030860e9653 0x2c6e5948b1b1657) (w 0x2c6c596cb090931 0x26245908b25165f 0x23e449a87291646 0x1d0c320865f125a)))) (q (q (q (w 0x1d1c39e873b0e8a 0x24742494b318b3e 0xd0a4c4c4491312 0x155c2aa84fd0a3e) (w 0x2cbc58486f10e52 0x3541234b339636 0x5ec335860f042e 0x6640b8816b02fe)) (q (w 0x8641234b358336 0x2cac59a4b3781aa 0x2cb432d8b2b966e 0x18f431d88cf0dde) (w 0x2cd64c48b330c6e 0x167c59cc65b0e85 0x2cf64068b231677 0x225459087270b3d))) (q (q (w 0x2cfe05483e68e4f 0x1cf44968b250195 0x112424940cb8b3e 0x32e0658b309683) (w 0x1e1a598c4871449 0x111451287c7029a 0xe5c1cf8a830926 0x12bc27c89409687)) (q (w 0x2d1616382cd10a2 0xa5c24c83a91685 0x19b25a3c9350c82 0x66c0cc82410956) (w 0x13fc3344b498202 0x85c0bd818f0962 0x1834123824b0aea 0x2fc5a4806101ee))))) (q (q (q (q (w 0x124c1f283e3083e 0x126458d8b0907a6 0x197c320868d166e 0x1d1449a892d0e8e) (w 0x167c39e88bf168a 0x34c07e441f8b26 0x107a5a4c0af01a7 0x1d144968747168e)) (q (w 0x167c39e88bf168a 0x29e42fe441f8b26 0x1c9c065841e968b 0x5243c140cb967a) (w 0x2c2c393c7e1083f 0x22544068b350542 0x22f41f24b0b9092 0x1bb4375892d11f2))) (q (q (w 0x11f439b4b358926 0x2d1e33d8a25071a 0x2d2e05482b70461 0x2c325a6c577048d) (w 0x18e431b892d119e 0x2d2c586c0db01fa 0x2d1c14b82ad0fc2 0x17741b88513039e)) (q (w 0x2d2e45485bf1282 0x151c06588711616 0x59411c40cb8b26 0x170c2ee4b0b8152) (w 0x2d465a08b2c969f 0x2d4e24382ad1449 0x3f25aac0db0201 0x2af2055c0d50156)))) (q (q (q (w 0xdc42ee4b57894a 0x16fc4a08b4716b3 0x2d6e18188c6968f 0x11fe242847f0e6d) (w 0x281c54183970931 0x32e14380ca96bb 0x2c025afc5710489 0xb741934b01831a)) (q (w 0x9225b1c07316c3 0x5fc58e4b6582fe 0x2c4c1258247017e 0x146425d4b13966e) (w 0xe7c24c4b1d894a 0x2fc172802896cf 0x402014c17100ce 0x1db25b4c06101b2))) (q (q (w 0x12625b5c7ab029a 0x167c3a28b6d926a 0x5540ad84b096df 0x8fc1f0866c96e3) (w 0x12bc0c981010206 0x13bc27685ed0962 0x15342a78b71165e 0x1d1c3208b4116de)) (q (w 0x1cec47c873d117e 0x8fe2cf8745126a 0x4021f0c2ad1685 0x1f1a5a1c0db0326) (w 0xe7c541814707c2 0x2a0c58c8b6b072e 0x2c6c1cf83971612 0x11ac5a1876e87c3)))))) (q (q (q (q (q (w 0xf840d2834109da 0x24d40fd82010926 0x2c6c37483970e8a 0x8fc5b7854f16e2) (w 0x1cf449688bf164a 0x32c2cf87470c82 0x82606f8208834b 0x1db211fc0730201)) (q (w 0x91a1a0c14d028e 0x2c1444543e181b6 0x23e41228b030bda 0xa6c45f88cf130a) (w 0x18e431b85bb042e 0x2d045a88b2f0cd6 0x225440681ff03f6 0xa845894b059092))) (q (q (w 0x5243f04b1381b6 0x1a343208b131687 0x7fc0fd8b050dee 0x1e0c4248895101a) (w 0x164c2a38b4b0402 0x32c0d28871050e 0x213427d84ae8197 0x9da0d2c2c7059a)) (q (w 0x9543058b058d1e 0x9543358b089627 0x17542e684990b6a 0x2d4627d88349697) (w 0x1e163c2814d0f89 0x2dae0aa8b511021 0x13bc5b9c5cd1131 0x2a0c3c24b7589d2)))) (q (q (q (w 0x226424c8397073e 0x24b43a386410a8e 0x22fc0d28745126a 0x1e162cf873d16d6) (w 0x173427785b51611 0x2c6c3c284990a9e 0x24d446b87470c82 0x2dac45f81a50e8a)) (q (w 0x1e16065859f0e7a 0x16d412a86211609 0x17542e68397073e 0x2d4427d816b0aae) (w 0x1a625b5cb2111ae 0x1a6612882a3034e 0xd0c2aa837f092d 0x1f8a5bbcb211612))) (q (q (w 0x2ddc58c8b79828e 0x281c5ae87c51636 0x1d1449a892d0c82 0x2c8c39e88bf034a) (w 0x1ca459087470cbe 0x2daa5bbc59f0e86 0x12641cb839f1506 0x24b4320822116ee)) (q (w 0x22fc0d28745126a 0x197c59180cb0e7a 0x1ca43c28b210e8e 0x2c4a3c2c59f0e86) (w 0x2c4e2ea85cd09de 0x2d2c5b5c4ef0b99 0x17442da86da9697 0x153c24c4b779592))))) (q (q (q (q (w 0x16dc2e8454f9696 0x5343e1426d84da 0xe7c320893b1506 0x12643ac8753072e) (w 0x212444a880d0a9e 0x8043c181ff03f6 0x64c51f454f914e 0x190446b8b511626)) (q (w 0x8842a786f70dda 0x1e1445384fb101a 0x153e0ff81fb0196 0x20345a886391635) (w 0x212444a85b51612 0x1b443208b1a947f 0x5ac13b80bb07ca 0x15bc4068221147e))) (q (q (w 0x2c2434a85d504aa 0x295444a85cd0b6a 0x956453884909f6 0x2d743e1814d0f05) (w 0x1d5c320893b126a 0xea412a87590ea6 0x212444a880d14aa 0x32c3c288a709f6)) (q (w 0x76c2f640cb8a9e 0x10c263425583ae 0x12b4080819702ae 0xf8c03680bf015e) (w 0x1ae41e983ab07ca 0x142438887150c42 0x1264249835d06ee 0x7042a7c4e9164a)))) (q (q (q (w 0x24b43a3865f0c82 0x167c3a289350e7a 0x14344a047158632 0x28fe28b85668f0b) (w 0xeac5a5cb1b0d89 0x2dee58d834296bb 0x2d0422b81470fb6 0x2dfe06c89bc96fb)) (q (w 0x250428688bb1449 0x1f743e587e51703 0x2df40a380db0fbe 0x19045ae806d0202) (w 0x167c3a289350e8e 0xddc222859305c6 0x19045a54b7d8522 0x10c0cb4b838e8e))) (q (q (w 0x197c32080610202 0x24b45928b7c970b 0x275445f8b710632 0x1264249873d0e2a) (w 0x167c3a289350196 0x1ef45a08b7a970f 0x2e245c087c69713 0x2ec3e087ad0f7e)) (q (w 0x2e0c1d5806d0206 0x24d43a38641050e 0xddc22285930e8a 0x12642498b871703) (w 0x24b45928745126a 0xb8c45f8b710632 0x1cf4065871513aa 0x36c5bc4b838b3e))))))))) (q (q (q (q (q (q (q (q (w 0x2d2c1d5806d0202 0xddc54187c506ee 0x2e0c44c84990926 0x1c545b889d505c6) (w 0x1d1c32080cb0632 0x2c943a28935117e 0x1c562cf873d125a 0x2d2e31087110a11)) (q (w 0x2de627481c106ba 0x2dc44ea82dd16f9 0x1cf44968b25117e 0x1d1449a84930932) (w 0x289c1f14b7d8b3e 0x2de44a083d31682 0x124c1bb8b2509f2 0xb8c5c04b838932))) (q (q (w 0x2dc44ea8b7d05ba 0x2c9445f82871706 0x124c24c873d125a 0x164c2cf8745126a) (w 0x2e061e98a1a96fb 0x2c940e08b790a9e 0x153e24c849306ee 0x153c4ea8b7d15fd)) (q (w 0x197c32080cb0e2a 0x24d439e892d0e8e 0x2d2a2a7c59f0e8a 0x2d7c12a471589d2) (w 0x19ba5a5c1d703aa 0x1af25bcc2030c16 0x9125bec3ab0c42 0xc1c2024b838536)))) (q (q (q (w 0x2e260e08508970f 0x9225c1c2171705 0xb1c3654b8b8322 0x13b42584b8d8592) (w 0x2e462ba84be971f 0xd0a5bfcb7f0db5 0x141433ac2030cea 0x173412a81bf09d2)) (q (w 0x16cc564844908a6 0x75c0ea824a9727 0x2de4129866c972b 0xb2c3f5883f059a) (w 0x2b245c98255037e 0x91241fc8d70b66 0x13a45b54b9383ae 0x65c036883e96d7))) (q (q (w 0xd0c58d815702aa 0x1d1c32f8641164a 0x2dac39d88f9125a 0x1d1449a849906ee) (w 0x16cc2e685050892 0x20fe2cf873d11ae 0x2e5e0ab8155032d 0xeaa41fc0cb107d)) (q (w 0x11ac28283d31436 0x16dc34e86b90b9a 0x80c5bc866f0ce6 0x1752235c37716d6) (w 0xeaa34ec507037e 0xf8c34982dd0d6e 0x2ddc54183d304ee 0x2dac3a386410db6))))) (q (q (q (q (w 0x24d424c837711ae 0x1cf44968b250e8a 0xb8c4ea46b78b3e 0x68c35b4b778a0a) (w 0x235c34e892d08d6 0x2ddc3a289350932 0x294a235c59f0e7a 0xeac0d182dd04ee)) (q (w 0x19bc34786bd0406 0x2a0c2358b190c42 0x1a745b587470c82 0x24d424c837711ae) (w 0x2ddc4968b250e8a 0xeaa0d1c59f0e7a 0x80c03986730d72 0x197c0d181a1172e))) (q (q (w 0xddc46b869d0e8e 0x2ddc3a289350932 0x1cba0d1c59f0e7a 0x12b425381970482) (w 0x2c4c2da83d307c6 0xa405d80af16fe 0x7e40818101172e 0x2ddc0d1806d0122)) (q (w 0x19043a1873b164a 0x2dac49687470cbe 0xddc39e88d70d3a 0x167c3a289350932) (w 0x24629785668053 0x32c110883f0051 0x1d1449a84930a9e 0x11425f40298b3e)))) (q (q (q (w 0x76c0ea8ae08347 0x153e297888c88d7 0x19be03380bf0205 0x20e2339c6ff0e85) (w 0x2c941f283eb05c6 0x1ae605789bc8d6f 0x1af61bd837f0975 0x68a30cc2870c31)) (q (w 0x19043a341a38086 0x26f62ce8101107f 0x2a0e45584870fc5 0x15a25bfc2970489) (w 0x12942574b998a5e 0x2e7603981969737 0x2e7e2c982871281 0x2e8619f833d0755))) (q (q (w 0x2e8e06f80d50c09 0xa1c11c85870bb9 0x13ac2f54ba58b26 0x246444e4ba789de) (w 0x34c3074ba99132 0x922069c3430d72 0x80c10b86711746 0x76409e4ba396f2)) (q (w 0x20fc2cf41d983ae 0x2eae29785fc907f 0x135c5d6c3070995 0x1cc1924baf8a5e) (w 0x125c1bc85ea9763 0x13a45c74bb388a6 0x141c0df85ce971f 0x2ede1d28326976b)))))) (q (q (q (q (q (w 0x5da4e4c9c91769 0x2c2c0814bb58a1a 0x19040308b851617 0x29f60308a7c970b) (w 0xf925dcc023032d 0x66a04ec0af013a 0x9225ddc17100ce 0x1ab40cd4bbd831e)) (q (w 0xa1c4098a96977f 0x2f0629784d0952f 0x102a5e1cb3b0335 0x11142054bc581a2) (w 0xd6c1ae89d4978f 0x3441758bc69793 0x2c940368b5c978f 0x12642498bc906ee))) (q (q (w 0x1cf44968745126a 0x2d762cf87470c82 0x1f41d580870125 0x18ac35f80db02f6) (w 0x10c05d8a230c52 0x664081809d02d6 0x2c9433781010336 0x124c5e4837716ba)) (q (w 0x18bc49689350932 0x1cf43a286410cbe 0x32c2cf8b3d0e8e 0x10c41c407d8052) (w 0x66459283e309d2 0x197c49689d50202 0x1cf45e483930c82 0x2fc2cf89790e8e)))) (q (q (q (w 0xb745e1815512ba 0xa6014807d00e6 0x1f627484ed095d 0x922043c5bb0bd9) (w 0x1c2c3a1409381b6 0x1e121d5c59d013b 0xb42147c593051e 0xd7445b462b802e)) (q (w 0x2da4069462f86b6 0x14a2069c66f1632 0x1a8435a46bf8e42 0x3400986e08f0b) (w 0xc9a45bc86d002e 0x132a4d8c4971362 0xc1c297840d0b12 0x106c2034b3d89ae))) (q (q (w 0x2f2e282834296bb 0x132c0c485830bfd 0xc1c2978bc1167a 0x26ce4d984988313) (w 0x181a5e6c3d307c5 0x1a3432086b5166e 0x25e437b82e105b6 0x28d2303c0730932)) (q (w 0x19d251ac32701b6 0x2e5424c83a50736 0x235c46786ef0d3a 0x40431c86370c76) (w 0x19d606d844b08aa 0x15ac386839116d9 0x222c270850f162e 0x14d429785c50e6e))))) (q (q (q (q (w 0x17f42fd8afb0a2e 0x203c33a87e1055a 0x21840398849112a 0x22a40fb84451142) (w 0x2db645d8afa8ceb 0xe4427c80911115 0x66424c85cd0302 0x233c32d86ef15fa)) (q (w 0x18dc31e863b11ae 0x662048c1010c72 0x60458b8afd8e0a 0x2f3e28b852f1116) (w 0xab43f080db0121 0x1cc33a8bcf0bfa 0x11145b6820b10c2 0x228440788971152))) (q (q (w 0x229a048c0cb0052 0x11145b68091051e 0x22844548897101e 0xc9a048c0cb0052) (w 0x272233ac63d14ce 0x235c45f81c1037a 0x4e408686609393 0x2de410182990ce2)) (q (w 0xe941c9839b1392 0x193437781d90922 0x40431c86370c76 0x270c386410d81b6) (w 0x5243c18b17074a 0x17f428b852f1116 0x4343f08487055a 0x1cc4248895101a)))) (q (q (q (w 0x2baa086c8a110c2 0x76610582071176 0x171439b830d09a5 0x2db42fb850f0b06) (w 0xc8a4e1c897101e 0x2b6c1758aeb85ba 0x120c39b850f1176 0x222c2b389c308fa)) (q (w 0x12440bc81810722 0x196c53386ef0332 0x2f3c0ec863d0c76 0x17f24e1c80f112e) (w 0x36c3f08487055a 0x4345e789c30202 0x436450886100e6 0xa1c14788bb168d))) (q (q (w 0x24408688a7120a 0x21c444b880f1152 0x24606580291142 0x6042598a61032d) (w 0xa7c335410d894a 0x173459585070536 0x18f446b88cf0cb6 0x270e2d986390c6e)) (q (w 0x2c5c3508a7d0601 0x17a435a8641130a 0x181c16d86f70dd6 0x1cc4d989790932) (w 0x65a303c44908a6 0x2e5458047058e0a 0x203430349b3848e 0x21840488849112a))))))) (q (q (q (q (q (q (w 0xe9420f4b018052 0x115c3f088611602 0x17ba580c0290122 0x6040cb4b4791f2) (w 0x1bbc4d78b62979f 0x1c7c2944bd18922 0x15c404285f30c5a 0x91c020818102f6)) (q (w 0x233c47c813d0a2a 0x36c08086370c9a 0xb744b140418542 0x2d0a09ec7c3010b) (w 0xe941c987830082 0x1cc0488b0117a2 0x106065802910c2 0x2de2048c4d70311))) (q (q (w 0x28fa0c4c299053a 0x12c4316cb1709f2 0x1a1434488bf0e16 0x12940c981890496) (w 0xd6439b41898302 0x17ec4a785350b8a 0xa5c14c829d0bfa 0x19364248895101a)) (q (w 0x15ec2c382b70465 0x59428b85f70bfa 0x196c3858195162e 0x19341258a3f8d12) (w 0x36c22584550312 0x1e0c1e381490fc2 0x6ec44a880d00da 0x11145b6820b0506)))) (q (q (q (w 0x604450880f112e 0x197c58581969603 0x2c2e58b870f0c82 0x17ec28b857b0b0e) (w 0x2db414182ad0bfa 0x222c0c0880f112e 0x21c422288a90122 0x1006200824a97a3)) (q (w 0x36c22584550c9a 0x6ec5808bd10fc2 0x604407889716da 0x111445480911116) (w 0x2f2a225c8711142 0x235c05585cd0c1e 0x2ae37b86ed0c82 0x2aa326c06d083d))) (q (q (w 0x19040818a7d016e 0xd6c4b140ab8dee 0x1f0c055849916fa 0x2254406808d028a) (w 0x2dea055c3191092 0x190446b85cd0a0a 0x225440686f70dda 0x2fc4ae4b019092)) (q (w 0x35406f8a2305ca 0x91a5bdc849101a 0x2e54334829b042e 0x18dc4e188cf1392) (w 0x198c5bd81010c72 0x225440686b50686 0x2ac3c149c39092 0x2c0424c89c30742))))) (q (q (q (q (w 0x1c1425f40ab8b66 0x37c30782fd02e2 0x1c160c084a501aa 0x10324e1c29b0cd1) (w 0xf8c39b83cf0606 0x1f0c1ac82e3139e 0x2c6c06880bb0686 0x190449681010206)) (q (w 0x225440686f70dda 0x26cc59549c99092 0x22fc467865b0496 0x2c6c31c86370c7a) (w 0x203435a834316f6 0x1b3a4d9c849112a 0x8e41f184f902ca 0x16142c583cf0bb6))) (q (q (w 0x233c5a683e28d9f 0x40431c8637125a 0xc0c367840d01a2 0x2a43e189cf0e6e) (w 0xd64171895d12c6 0x5ac5df46cf9366 0xd0c4a78b1b03fa 0x5143e149b396fa)) (q (w 0xb8c1d089630f06 0xa6c14f84991366 0x225440689c90d9e 0x112422983191092) (w 0x111422b87e1050e 0x92c2f48b168d9f 0x18dc46789851367 0x1c124e4c1810202)))) (q (q (q (w 0x1c1635a83430d42 0x2ac45389050d9d 0x1f84438844908a6 0x1f84326844b08ae) (w 0x32c014844b08ae 0xdf425f40ab8082 0x112e0c084a5162e 0x85c10c829d137d)) (q (w 0x193606d80930496 0x1e0c1e38189147e 0x2034033806100da 0xa0c0dd8849112a) (w 0x225c5b681810416 0x62606d88a1101e 0x5942fd857b0471 0x65c10882970152))) (q (q (w 0x197c049824b01f2 0x1b3e06d868d0c82 0x145c2fe82970801 0x624367870f162e) (w 0x225c5b6828301b6 0x2444458181101e 0x1b458541899142 0x1e0c28b857b0b0e)) (q (w 0xab40a485fd0bf6 0xa0c0c081890fc2 0x203c0488b6d1116 0x28320c4c8a1112e) (w 0x12c2367c4d70a5e 0x19340b581950382 0x1c1c346865f117e 0x10942bc464d8e1e)))))) (q (q (q (q (q (w 0x8641ed85b50216 0x142c3028661114e 0x145c17e85670d3e 0x193458b84bf0896) (w 0xd644248895101a 0x222c085c181094a 0x1b43c1820d0d9e 0xeec18c806700c2)) (q (w 0x14bc0ec86ce87b7 0x20c17c8048884b 0x65c0fb81710216 0x1c3c386865f0332) (w 0x1260c080db0896 0xa74295816b12a9 0x92c58b8197042e 0x233c4c2865b0126))) (q (q (w 0x60406d86370c7a 0x222c08080490107 0x36c1dd83db084a 0x121c24187e10e6e) (w 0x203c454818908fa 0x21c444b8895101a 0xc6406580291142 0x1bb2024c0ab0082)) (q (w 0x18b42e6410b94da 0x1bb437588d7130a 0x19a20c4c5b30926 0x1834283829b053e) (w 0x17aa17cc5cd0bde 0x135c47c85690a2e 0x624249888b0dd6 0xd411c41898b66)))) (q (q (q (w 0x6e4174821b0066 0xcd4299850d0a16 0x135c18385690ad6 0x12fc35182fc806b) (w 0x19044c28b1b0896 0x60425286f70dd6 0x2f2438384be866b 0x1a8c2528b7d05fa)) (q (w 0x2d0a1edc6c51742 0x2254406844b0c9a 0x18b60c084a51092 0x2bc31c892d0d6d) (w 0x18b41ed860f1636 0x222c0c083350922 0x229c4828287006a 0x2254406880f0312))) (q (q (w 0x2ac18c8849112e 0x19c02d804910e2 0x1e0c1e3820d00c2 0x32c01488a100da) (w 0x234428a40358082 0x19bc17c41898202 0x235c47c8a7d1652 0x1bdc37686eb0c82)) (q (w 0x225440685b30926 0x7c40dc42f99092 0x160c2e184cf0996 0xf6e2ef85dd0a1a) (w 0x10f426585310e6d 0x10343e1858907ba 0x40408180d10176 0xa9458687e08c5b))))) (q (q (q (q (w 0x1f0c13280bb052e 0x6e421a84290436 0x175c29885330e6e 0x15ac2b4850d0a16) (w 0x1b161438897101e 0x170c268855b0bb5 0x81c0cc81b902f2 0x12424aac1f70416)) (q (w 0x1bbc3628a3f8722 0x18f431d865b12aa 0x135c18383db0c5a 0x18b61438897101e) (w 0x29f20c4c0db0311 0x255637b83350c82 0x18b44458b018926 0x203417c88a7120a))) (q (q (w 0xc6445088711092 0x1040658029006a 0xce2316c0490156 0xeec39b4b0b860e) (w 0x5e40c44b29875e 0x156c23f84d10fc2 0x6e42e185db0a16 0x2ca4362820b040e)) (q (w 0x241414383db084e 0x135c18382f9114e 0xcd2362c897101e 0x161c24986f7170a) (w 0x2414143850b0bb6 0x1f8423f82f9114e 0x1b1444581810312 0xc64424880d006a)))) (q (q (q (w 0x228402080ab0c5a 0x12401488710196 0x145434388d48053 0x2c7c30689c2806b) (w 0x6640cb81f902e2 0x2b32020c68d0cbe 0xddc2494049930a 0x2c6c4688b368157)) (q (w 0x32e35a83431446 0x3d217cc4f913a9 0x288a23fc40500ae 0x18b65b48b490cde) (w 0x1332343c5b311b1 0x135429785f70b06 0x17dc2c184ca8d8b 0x1354362852f03d2))) (q (q (w 0x2346346870e8d8b 0x1ad2158c2b115f5 0x32a46ac4530892 0x2cd2065c2e505c6) (w 0x78c32a49058176 0x2e5c53084b283c7 0x199a4e1c15502b6 0xd0c46a86c7021e)) (q (w 0x183c51183e30c8a 0x662087c839000a 0x233c32d85071746 0x18e431b863d13aa) (w 0x2bc05f810f14fa 0x25741d283930736 0x6244b185b312f2 0x1f4a087c29f0536)))))))) (q (q (q (q (q (q (q (w 0x20a333c865090e 0x12fa041c9850896 0x25e6252818115fa 0x1a2c530c63f01f1) (w 0x2bf63568100959b 0x14b42a94b1f8332 0x2cae17c89408a5b 0x2c3259ac4fb0aad)) (q (w 0x28e45018b438176 0xb0c0a4814d052e 0x21743f98b6d0506 0x52451c4b4d841a) (w 0x2c6c3514b698542 0x12fc34582fd0c7e 0x28e432685150896 0x6045a688650292))) (q (q (w 0x1fc40338061152a 0x2164252882f10b6 0x164412685a909aa 0x100406d87d2969b) (w 0x82c1618297055a 0x21743f98b6d0506 0xcd41d0849896f7 0x11244e480df0e0a)) (q (w 0x1ddc4aa849308a6 0x21940c487d30292 0x21645a6818116f6 0x13543f8885b105e) (w 0xa42c8824d0b52 0x82c10381b8866b 0xab40a387c68417 0x13dc2fb889e8743)))) (q (q (q (w 0x5840ae82328e0b 0x5940f6895c9393 0x2d363ec81ed821a 0x36c0808a6d0c71) (w 0x13545c2cb4d16f7 0xe842c8824d0b52 0x27244b1820b0586 0x1c125cac591049a)) (q (w 0x20c45ca470589e6 0x2e56382824d0b22 0xa0c3d68b6d0f8d 0xb744b18b95050a) (w 0x2d325cac70500e6 0x1025a6c07305ba 0x100435780d501be 0x6ec1d2818116c6))) (q (q (w 0x1dac3dd87bd0f62 0x258c0a48147054a 0xa5c03982dd1386 0x2d8c1d2877c8083) (w 0x18f43dd8a67029a 0x36c0c481010302 0x82c1618041169a 0x10603982dd12c6)) (q (w 0xb7402081ed110d 0x10641889c900e6 0x6042e8810f0c29 0x1eec3de87b10b66) (w 0xb744b189c30c32 0x104142826700e6 0x151c19a8b950083 0x164412685a909aa))))) (q (q (q (q (w 0x187c31b410f8052 0x1a8c3028b1b0432 0x112c25f82fd0d3e 0x129403380610c9a) (w 0x20c31b41ed8302 0x199c06d81ed0202 0x1fc442d882f10b2 0x22ea041c4d50a8e)) (q (w 0xe845c2428f851e 0xcd64b1820b0586 0xcd444f84871709 0x8da19ac8311392) (w 0x59405483a18b0e 0x43429b895d0bf2 0x1efc3d681b91176 0x9ec14187c70f76))) (q (q (w 0xb744b18335050a 0x16a426a808300e6 0x43c0148591049a 0x9ee09a80ce8107) (w 0x1fc44178b0110b1 0x104222802909aa 0x16a426a810f0106 0xa412685910a8e)) (q (w 0x22ec29e85fc8083 0x2d0a041c2831466 0x5341618a03052e 0x52451c8831040a) (w 0x28dc3a7410f952a 0x2894161886303ee 0x2ec4fd433590be 0x8c40b2819b15de)))) (q (q (q (w 0x18f432d8b0d0152 0xab43e980db0202 0x20c0878335052e 0x1c1426f87f310ca) (w 0xcd62c8824d0b52 0x34430ac2eb0819 0x404191858b0c3f 0x2a431c86a7046a)) (q (w 0x1cc16e895d14da 0x9342c883350c9b 0x8da3a7c0290082 0x584005815d019e) (w 0x1d3c1428083002a 0x9342d484df0e0a 0x20e02080290b22 0x1f1c353828514d9))) (q (q (w 0x289c1d18963064e 0xcd40398083114a 0x20e0208029049a 0x190449a8b41165d) (w 0x17343ac8757066b 0x20bc43185b3146e 0x1d3e42f87f110b6 0xe8c2d9860711b5)) (q (w 0x1f043de87b109f6 0xb744b189c30c32 0x2412303c28500e6 0x53451c87b508ae) (w 0x241654a814916d2 0x190408989891665 0x1ddc1d484990dee 0x216c3f881f7040a)))))) (q (q (q (q (q (w 0x44e417885d0fe6 0x29f4065851f15c9 0x190453688f90e52 0x1bdc37686eb0de2) (w 0x1ed2065c9890932 0x5240a687d31686 0xa5c06583a90eee 0x20c448281130586)) (q (w 0x216c417874f050e 0x1644126885f0fe2 0x21604287c08197 0x20c06586070c99) (w 0x104014824d0b22 0x44e16e89b08107 0x1fcc08788b10201 0x16c42fc410f90ba))) (q (q (w 0x22ec29e88d90c0f 0xa1c1418a3310c6 0x199c06d810f04ce 0x11143f9885d10ca) (w 0xa145bd87de821f 0x229404282dd090e 0x1114089428380e6 0x43c03982830746)) (q (w 0x9342c885a909be 0xa140858492821f 0x44a042c08505ba 0x1242042c0850746) (w 0x1cc042410b8dda 0x20c222810f0196 0x106014824d0082 0x20e536826714a5)))) (q (q (q (w 0x12ba042c4fb13a9 0x5243bb40cb917e 0x1eb414289c8821f 0xc0c184862a8227) (w 0x5c00986de8507 0x1bb4069462b9126 0x29545a883970c72 0x13ec0ff816b140e)) (q (w 0x19362da85cc81a7 0x199e18184850809 0x1d3e1b382e9066d 0x133c26581f11381) (w 0x241649783ea9163 0xcc24bcc20112f1 0xcc2017c339005e 0x99c2ea498985d2))) (q (q (w 0x124c49783e493f7 0x206640c82349407 0x26dc0f9c1f30a81 0x2d644a04a07944a) (w 0x11fe23f8406946f 0x250e58189430b99 0x2ae251cc4fb0b66 0x23441254a5584ce)) (q (w 0x2b840c685529573 0xb4a572c7290962 0x24742f54aef87be 0xcca580c493123b) (w 0x16cc2f54b1b85d2 0xa6414e866a965f 0x7b458c84010686 0xe5c0c080db01a6))))) (q (q (q (q (w 0x34e4aa8499073e 0x7b638783350e19 0x164419ac24d0b55 0xa402084131667) (w 0x2d3617583388083 0x1045acc48d082d 0x2dee4f8802896d3 0x105a5c2c0db0fa9)) (q (w 0x16a45cac5ab09b6 0x9340208591091a 0x52453b4b978052 0x34c4aa87d50932) (w 0x2da418c84d910d2 0xa443588330fea 0x2dec0208b9710de 0xa412685910b56))) (q (q (w 0x2a458687d481a7 0xb0c1188297055a 0x28dc28981c9039e 0x164414385bf1282) (w 0x1a8c18041c9849a 0x21a40f68b0292ab 0x72443a8b5909b2 0x34c43985a90b56)) (q (w 0x21ac1268b9710de 0x164402087f51066 0x1bc5db40d38052 0xb6c28284ae8393) (w 0x1af635e849683db 0x126253bc04705f9 0x61c12440ab8156 0x1994306820916b3)))) (q (q (q (w 0xdd425d4b698cd2 0x125a35ec6bd06f2 0x11f42024b7b88aa 0x2e8e4c0859a9743) (w 0x2ede17280bf07d5 0x15b42ff85170979 0x235c4c285d10b62 0x2efe2cb873d0e76)) (q (w 0x1332379c6f30925 0xe1e2f284cb070e 0x130c5e5c3890629 0x2f4649a87448987) (w 0x16cc4804bd38926 0x16cc3ad4bd58a32 0x25f41f4475b8a32 0x2f6629781d897af))) (q (q (w 0x2b4a5edc4c30bed 0xbc44da4ad3809a 0x124c48d83f4936b 0xb0c2ad89409237) (w 0x156e33d853715ea 0x22d25eec5190be1 0x15bc48d4bdf81d6 0x16ec2f74be191b2)) (q (w 0x165c5e8848e97c7 0x2aae55588ac97a3 0x2f9626581e90999 0x20f22adc28f0ab5) (w 0x274c2494be785ba 0x2fa606083e493a7 0x1c525f5c51f0bd5 0x249c25f4bed838a))))))) (q (q (q (q (q (w 0x2ab62098aac97df 0x15aa5f8c06f15b9 0x2a1c2f64bf38786 0x2fd64ba83e6950f) (w 0x12c25fbc2dd07d5 0xf5c48d4bf9894a 0x24342f64bfb888e 0x10741f2490d8b66)) (q (w 0x2ffe07183f697fb 0x1cf4600c92d1649 0x233c39d4c038b36 0x301e0398962980b) (w 0x2e363668a671719 0x205a604c13f01e9 0x299c3654c0b849a 0x1f3c06d81010c7a))) (q (q (w 0x1cc16382c9022a 0x4563c98413105e 0x1cc08a89630f61 0xb1c209882f0f26) (w 0x214e42980fc822b 0x28c60449638176 0x454216842b080e 0x302632080fc822b)) (q (w 0x93413388c5102d 0x30362c789390bba 0xfea607c0c107cd 0x1b52608c46311e2) (w 0x30565ff8c139802 0x305e41982cb0592 0x211426a8abd1075 0xb1c164831d0746)))) (q (q (q (w 0x30663858a67059a 0x1e4a60dc6cd1649 0x45608a8c17982e 0x307616582c917fd) (w 0x31c4f3896f0451 0x3086228891a983f 0x454611cc031091 0x300660086a6822b)) (q (w 0x30961e1840f0941 0x290e16382c91485 0x3042613c52f0bed 0x304607582cb0592) (w 0x30a600b800d0589 0x26441f14c2b8766 0xb34163898e985b 0x30c614585de985f))) (q (q (w 0x30ce16682c91579 0x30ca615c3bd1855 0x12242fe4c35930a 0xbc4c44c378a6a) (w 0x1d063a086dc9313 0x30ba61cc4d91075 0xb2c1f186cd0dfe 0x16c43974c3b858e)) (q (w 0x255a61ec2cd0596 0x163c2c387310262 0x206612688188e63 0x30461e86c707cd) (w 0x255e10982c70596 0x206461ecc3b102d 0xb142c7828b0e62 0x28ba398cc031092))))) (q (q (q (q (w 0x31c1f486d10c3a 0x84c3d882c70596 0x30fe30e870287d3 0x97440c83e9102d) (w 0xb14398811f04c2 0x300c424858f022a 0x36c163885287d3 0x1f3c3d887930176)) (q (w 0x110208bc119022e 0xdc4098811d0296 0x163c2ee85db022e 0x46626d85a6822f) (w 0x47611489150251 0x1e4a398c24d0469 0x294398881712ae 0xf82052c58f0142))) (q (q (w 0x19b43424c418426 0x29605281169887 0xb2c0638a810451 0x195c0cd4117858e) (w 0x205c10981169503 0x99c14582870f62 0x212408a83e9014a 0x2e408e40a59806)) (q (w 0x1cba08ac21304e6 0x30d4363411d8426 0x30d6592883b07d3 0x205a622cc331075) (w 0x2062623c66d0426 0xab4090481984ce 0x20662c888189893 0x206416280a10e61)))) (q (q (q (w 0x84c13388170b22 0x16cc39785d10422 0x1b1c42682cd0596 0x692050c97d0eae) (w 0x2c9436688198dfe 0x21143628c449897 0x2c9436389851896 0x2c940508851106e)) (q (w 0x2c9449689d68143 0x21240508445106e 0x30aa050c0a51806 0x97c2fd49d79082) (w 0x47437c425f84c6 0x164408ec1a5102e 0x1b2a131c2cd0596 0x20bc619870d1422))) (q (q (w 0x30ae16382c909b6 0xb2c383824d188d 0x311e61985b3059a 0xfcc36c870b1865) (w 0x311c2d784111066 0x111416582c91856 0x1b74320823e9857 0x20cc41783f301c6)) (q (w 0xb2c1648411082a 0x1cbc37c8c2e988f 0x169c2c888170426 0x30ac41d84d5188e) (w 0x16cc16682cb088a 0x1857 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,1116992219900461081),(21,846777897163235461),(23,8560262142083443769477),(24,9335151500565008548021),(26,4686035998004511760409),(32,968373432197234713),(36,1860096054423994406),(60,38365811920806453311848010813489267740165451972625),(62,23891632196),(63,1477224663142137873),(64,3189150858733424164177580376735060671508693009),(65,1878102211830980676),(66,229256563925060),(67,1720444884026376251),(72,9408924972110560551113),(73,1396143374825938969),(78,3088743),(80,123155705282627),(82,139098623885379),(83,968373436358566035),(85,23623114831),(101,229255422951492),(105,99512312578073),(125,1481698022776799240),(131,17613853160286055090968586459025743899),(132,1535741218305245192),(133,228704928907344),(134,56629412528136),(135,109961833676816),(137,1098979476296196124),(138,562979092425818137),(139,301774163939835933),(140,1121530463808848073),(142,76168968013089456968581187),(150,102265185853589),(158,9150287688077404217352),(187,11544076420),(190,2150190453584585897408795909439492),(196,571978045477560328),(197,15436406918),(209,1612345298024325127),(210,195729982103619),(211,14794766160564486242338),(228,12101501001654058819601),(230,9002839869819446468756),(236,9408924975959656243362),(239,170427658133519),(241,163281637883942),(243,128452426897000134244352014),(244,1121523314164293729),(246,1603350193397932105),(247,27985068052),(249,1080995317645164735),(258,1053944579265675409),(260,14647012050794166018052),(261,1085496165540438178),(271,102266662445202),(273,38388006918203397829607477),(278,15643401961846073491485),(280,846777897163456660),(285,1720444885033271358),(287,153936527040534),(298,1720444884831576111),(300,1270082716897075218),(303,140202632241307),(305,9298280544155191877699),(310,208915598368797),(317,121506035286148),(319,9335106447525834768546),(320,9335106447525364908189),(321,579421832775745762476176982148),(327,77078356138430072796651682),(329,1720444882952634419),(330,9298172426982104924332),(338,1053947327709200543),(340,196819964190790),(343,77077655076553892289593503),(344,77077913330971473979130015),(354,80273342496835),(359,887298196832829572),(360,896305396087570564),(361,950348591616016516),(362,124804368744580),(371,13423386756),(372,13691822212),(380,27986337860),(382,12027664488512367419398),(383,12027736546106405347334),(384,12027736550504854511622),(393,963883583378350214),(394,1035941177416278150),(395,1035945575462789254),(405,170427859386390),(410,136905573990581),(416,10536337424),(417,15053020595190753755202),(419,923326993851793540),(422,932334193106534532),(425,986377388634980484),(427,119860593524899),(434,15827792847988184350732),(435,8560262140434176327816),(451,9408961004756541432034),(464,9261364504478491115668),(469,2941049),(493,42041784871399085144496792393500557474),(496,1396149972701011993),(500,22884966467),(511,2793753),(512,279244069295800328),(527,136350113136656),(529,1878030185027371028),(530,77077913385045458048065698),(549,24025817167),(565,196819493986351),(575,8191327264458147086482),(609,1076488417469587590),(610,238047488950308),(611,14351864145614343290884),(612,2924855),(644,13429788193594314162220),(649,131957301805228),(650,1396185706023608345),(660,13503521126143398363182),(661,13503584177088541343790),(662,7464832944337904382840132078010414),(671,1144046262788341966),(672,1080995317645164718),(673,1144046262788145326),(674,1144045712428351662),(679,9408974517205159870566),(685,631425893596731169629520961698),(700,1927607717301207090),(704,1720444885033271327),(739,1148555905367113890),(751,139104060407996),(753,12618009843414641926169),(768,22079373332),(769,136905640345637),(770,14499438098204019703812),(771,140203706007675),(772,7379508339545664528436),(773,14352044302795457003554),(774,14942159955973048942596),(775,15089733908562725355524),(776,195720318181444),(777,210564866326636),(778,999917328870326343),(779,14499618255385133416482),(780,103915996545052),(781,1261037034399662085),(782,3547445),(783,999917328869679127),(784,14352044320389790793794),(786,3350793),(789,8855419053362740494448),(790,14647975838707213393945),(791,1711554783766782029),(794,3350807),(797,3449113),(799,3514649),(800,3547417),(805,3547421),(806,208915598770267),(807,140204511314031),(808,3514655),(809,3547423),(812,4169450602746844749841),(813,3481897),(814,963840145017446425),(815,3547433),(816,14499618272979467206722),(817,14942340130748496445506),(818,14610298719827390726178),(819,7969961829225025052831),(820,14905446625006743552034),(821,15089914065743839068194),(822,1878068121400131634),(823,18790686725),(825,3088741),(826,1265555480655724552),(828,896264158159601689),(829,140204713033918),(832,1715930835213123604),(833,195720317919268),(835,572025878663118908),(838,3547447),(842,3350845),(844,311992928758700115104102629406),(845,80273342496875),(846,208915598286893),(848,3252551),(852,508966136420270097),(853,508960085884698641),(854,2433305),(856,1896082519909613618),(857,1945622115810689074),(858,14610298737421724516418),(859,102762605728286570249764868),(860,17614096554156082120528953502209196036),(861,900800198816596040),(862,13209454080476299665487),(863,15053047628335000698926),(864,1134987379439861884),(865,1143994578694602878),(866,9408961006405741690977),(868,47833453633556),(869,1477220814650114073),(871,9408924972109419585712),(873,23019012164),(875,12950091770787864870978),(877,2555846082063747991168796903096350),(879,1080944183911415920),(880,963850593599782998),(881,1035908187637710950),(883,80273342496792),(889,8120967262),(890,1008886589873487968),(893,153933305790481),(894,3449189),(895,3481957),(898,15772401790),(900,3449191),(901,3481959),(906,307042983687519092713074475052),(910,810728206269186100),(915,136347495153680),(916,3481969),(917,657604719426961424),(919,1860053722890649650),(920,9187577530382676279444),(921,1603450799382765588),(922,229252738285621),(923,1117012568181407864),(924,68727060529205),(927,9408852906269715611798),(928,188570405322774),(932,210560637878294),(933,9335178535360402260172),(935,8560262138234951237764),(936,544968543817842708),(941,38388006967749042118574128),(942,66524480446484),(951,59152633711422697768003349213020979234),(954,8855473082259450224692),(962,12064648055249806393410),(970,572008835561537558),(985,233653469462564),(1000,711649014467035166),(1015,115461677079162465094197310),(1036,233663133261891),(1048,1098981675722277045),(1050,229256563884068),(1052,262468376417292007190525165572),(1054,186921540362265),(1055,2302073),(1057,12101573072442572177416),(1059,436893148883689497),(1061,1116972980930379896),(1063,2951807851951399534600),(1065,37385073246228),(1110,12618036868861838114889),(1111,2892057),(1112,1044962122311188614),(1113,436900844458418198),(1114,188022797295638),(1115,981902380337037398),(1116,68727060635684),(1117,1148546560659128482),(1118,1720444882952806462),(1119,3416421),(1120,3468379737509561810952),(1121,3579060201952221798408),(1122,169328817643545),(1123,9408812373322977894598),(1124,3383639),(1125,2810185),(1126,13209264929290070573078),(1127,3383607),(1128,2941239),(1129,34088417435670),(1130,119688342092277903713206338),(1131,3416445),(1132,563017030140936252),(1133,4612235516962065334352),(1134,563017030879158366),(1135,563017030140936269),(1136,11879637126),(1137,421971238626495623837598853285389619216388),(1138,153937466564628),(1139,14093884496544566927422),(1140,140203706269907),(1141,981888633220063378),(1142,2810137),(1143,14094708658023879139353),(1144,1544804497485185046),(1145,1540282755446104086),(1146,170428463489046),(1147,22817726484),(1148,3383679),(1149,3137917),(1150,1013428127551529110),(1151,4612235519711582486576),(1152,4612235519711716933712),(1153,11363464594523139842073),(1154,23689986068),(1155,138553565610014),(1156,138546787385374),(1157,977347096280104984),(1158,572025880273862718),(1159,1148557009576755388),(1160,51682885156884),(1161,136347495694366),(1162,2531613),(1163,235303877951601),(1164,140204712886453),(1165,436900846740586518),(1166,1589840495638331486),(1167,139104932921560),(1168,1121530463137759433),(1169,3449141),(1170,140204511576223),(1171,2941271),(1172,2548021),(1173,195718640336932),(1174,3416405),(1175,2892117),(1176,18135842874291025357209612),(1177,109963242938420),(1178,3514721),(1179,8523368657784919367830),(1180,139104932790456),(1181,3449173),(1182,3025572305850322812940),(1183,1720444884026638419),(1184,1148557009576886460),(1185,4686036011753440903271),(1186,1121528812863561912),(1187,169328347742228),(1188,1139548159779184797),(1189,136905640345652),(1190,196819494158374),(1191,2150158270771006118241827568320546),(1192,9002983995453285007432),(1193,139104663568436),(1194,15053002578593220976646),(1195,137993206013977),(1196,139104999932085),(1197,1103500670391599254),(1198,37385073229832),(1199,2531449),(1200,66524010545172),(1201,37385341706262),(1202,1139548159443640477),(1203,3416373),(1204,1139543211641512124),(1205,1139543210634739869),(1206,1265544484197122068),(1207,2793781),(1208,1535756613347213332),(1209,3025572302003441532948),(1210,187473981096004),(1211,441397848022745108),(1212,508963387439456264),(1213,1878038432035807252),(1214,3514709),(1215,139102986403949),(1216,3449209),(1217,8120885268),(1218,3383655),(1219,2941285),(1220,8560262142083645120710),(1221,9335052421375286984858),(1222,9335065933273479381197),(1223,195719646969909),(1224,2793593),(1225,169878707675158),(1226,279252316371206164),(1227,5071218968805295596035046741524614),(1228,3121461),(1229,3121529),(1230,4612235486722340978717),(1231,208915598811196),(1232,169328817643556),(1233,2531625),(1234,1387154318989631508),(1235,13540387581146570522690),(1236,2271904730338006202848682145497134),(1237,3449175),(1238,3137879),(1239,3449161),(1240,3579091732649990455304),(1241,108210298408848794958741526),(1242,31133418946813199999639560),(1243,140204713033950),(1244,4686022485557972975654),(1245,79169736343561),(1246,66522131382280),(1247,2150098843603384418178676142686212),(1248,11678310534),(1249,4563689480),(1250,229256563998780),(1251,563017030140821564),(1252,1098981675520925859),(1253,1540300898059345990),(1254,1535771458297954312),(1255,1139531116677685405),(1256,170428463489062),(1257,572024229395677246),(1258,27985281092),(1259,8892344073304956518467),(1260,193521630584905),(1261,3514711),(1262,2810167),(1263,162731278073894),(1264,68727060635701),(1265,208915733127276),(1266,186923621056532),(1267,186922480082973),(1268,10536337432),(1269,86320186122264),(1270,1711436586065436741),(1271,136905574121653),(1272,16712007861),(1273,76171219038350535755956428),(1274,4686035998005317124127),(1275,162731277991944),(1276,195720318058549),(1277,208919893876844),(1278,14020912673427993042964),(1279,23019135070),(1280,3210102802481169088534),(1281,53332622852116),(1282,2531609),(1283,9408979020254428250318),(1284,563017029469511709),(1285,188569599918102),(1286,1085498367650930864),(1287,3121433),(1288,3514697),(1289,1333105625097617433),(1290,238045945298952),(1291,1585329197751713809),(1292,572010484829143110),(1293,22817685577),(1294,98966515687445),(1295,3121493),(1296,68723503702036),(1297,14647012050793696116740),(1298,140204712902846),(1299,139651399532613),(1300,67103352927916547201744948),(1301,2951807853053796843528),(1302,208915598884977),(1303,169328347856916),(1304,22817431572),(1305,1053946228801650850),(1306,2951807851951802228744),(1307,9408979025752925774012),(1308,69827377897575),(1309,1121530462735098040),(1310,169328347742233),(1311,193528073035870),(1312,13135613107720949243972),(1313,1477242806694649923),(1314,170430946590758),(1315,563017029134024724),(1316,563017030879035412),(1317,1711554783767003156),(1318,226507784814612),(1319,68726724911124),(1320,14093884496544566927454),(1321,229256563556412),(1322,1139548161053663293),(1323,2924873),(1324,1932088225506574404),(1325,180325276262470),(1326,45081654640660),(1327,900805692213108757),(1328,1932057985513848840),(1329,1387137825643986969),(1330,69822545387545),(1331,3481929),(1332,828761847171096613),(1333,131957301944485),(1334,1878104411056021572),(1335,18858262548),(1336,139104932921528),(1337,1396149971895705625),(1338,169328347734041),(1339,12027664488512367419431),(1340,23624147041),(1341,963849490866053129),(1342,18790686727),(1343,194065480187912),(1344,228701640097800),(1345,9298163434072474353694),(1346,68723033915421),(1347,1616862093402554430),(1348,3025572288807624163336),(1349,1121520016703291573),(1350,3121509),(1351,8302007728900404797638),(1352,1013430327178879174),(1353,1013428127752831126),(1354,109960826658825),(1355,103915996954748),(1356,75264671878220008560730134),(1357,1148555359033999519),(1358,1950072384023330824),(1359,369308914816286728),(1360,1616840100485316630),(1361,33249260460539738727956502),(1362,8523395679382683590806),(1363,1607825203843858440),(1364,2576140873485644109582156943425570),(1365,886468435086361993005006110758),(1366,9187577554024458166456),(1367,34156213174254881468710950),(1368,4686036006804966998054),(1369,69827377684511),(1370,563017030207643677),(1371,1121525515468800072),(1372,197366498246678),(1373,12544596665889076969492),(1374,196819494387782),(1375,1121528813870317752),(1376,76473561092628550025388180),(1377,9335178535359395602620),(1378,1044962122310148135),(1379,68727665008700),(1380,69827377963068),(1381,3088727),(1382,1400633229484130312),(1383,544987237797478422),(1384,66526762426390),(1385,1044962122310688903),(1386,572025880273731646),(1387,572004983512416276),(1388,140203706310846),(1389,9408911461310067622054),(1390,12101573059248096681992),(1391,9408852906269715513494),(1392,196819964190758),(1393,1612345297286537254),(1394,1052357245388019490694873538658),(1395,1139531664621674661),(1396,131951059410968),(1397,180324806475784),(1398,72846304040972138493558920),(1399,968389929234120836),(1400,10470203527),(1401,648580474184736792),(1402,1139539361270186146),(1403,1720444885033402430),(1404,1121528813467541688),(1405,9408924967160610390178),(1406,163279154626568),(1407,138551887888453),(1408,572024230268117086),(1409,196821105123431),(1410,14314948152665208881180),(1411,186922479886361),(1412,123314603042287727034376258),(1413,70126220906306276918108296),(1414,34086941040660),(1415,1657386792661942349),(1416,1130522268155822230),(1417,940872212773482898478650900508),(1418,1261023840260128773),(1419,24025874535),(1420,193520556793887),(1421,65289669023569476798447748),(1422,1612358493171146822),(1423,216193674512613384),(1424,202317723689008),(1425,19864616995),(1426,2785347),(1427,3023129),(1428,9150670547930928717944),(1429,15385733114483342540868),(1430,123323420617485105863802946),(1431,1720444885033402462),(1432,1148557007630352543),(1433,16711876789),(1434,1657393389933035568),(1435,170428463259667),(1436,3088681),(1437,2433145),(1438,77077913371529712034717846),(1439,186926976614468),(1440,193522570109019),(1441,34086941073433),(1442,1585407272540422241),(1443,1860056473280430142),(1444,153933708468243),(1445,1720545490481061935),(1446,8560262142083443261511),(1447,1139544860908814523),(1448,229256563925028),(1449,140204712845471),(1450,153933708468232),(1451,24025817158),(1452,1396172512689307655),(1453,9408812373322977894601),(1454,74961665957369359581642902),(1455,170432557203494),(1456,180325276262408),(1457,180325276262425),(1458,170427657928711),(1459,193521630584909),(1460,3456759802610970293227335504126470134083764228),(1461,25502392427),(1462,9408924973759827640482),(1463,8120967248),(1464,23891640355),(1465,1711506405054054507),(1466,25503432811),(1467,27985420365),(1468,277330607474187983474303189008),(1469,1585320400517718047),(1470,2271892346101135253292025345753104),(1471,170437120507942),(1472,22817759305),(1473,170432825614374),(1474,963857187447447575),(1475,8523395679932775022793),(1476,13429788193594314162225),(1477,1396143375564062729),(1478,187471632031769),(1479,23891632164),(1480,1612345296145506342),(1481,1396143375564267558),(1482,75264635367614254721712312),(1483,1085467022508867609),(1484,9408924972660920287408),(1485,195720318345284),(1486,1333105624426512409),(1487,140204713017525),(1488,9408825884671951388870),(1489,3448953),(1490,1139531664151838868),(1491,210015244607582),(1492,990891432280555627),(1493,1148550411634589886),(1494,8781695141208057897161),(1495,9408924972110828986569),(1496,1477224663142154265),(1497,14094897809210108289103),(1498,1139543212782035076),(1499,22817218565),(1500,1333086381831946245),(1501,162730942341125),(1502,1396143374758756361),(1503,631416522428858316608166658086),(1504,9408924972660920205478),(1505,66523675000840),(1506,999917878962077719),(1507,972895723387936791),(1508,27985059917),(1509,1076486768202145926),(1510,22817759300),(1511,162734633418760),(1512,66526963810384),(1513,25300836446),(1514,4686036006805302992976),(1515,235850747641876),(1516,9408924973760431661218),(1517,77078245421930237054738566),(1518,14093884491596093440062),(1519,188022797295647),(1520,4612122919274128310294),(1521,1720444882952634427),(1522,9187550532977523703905),(1523,186921875906585),(1524,186922480082969),(1525,14093884496544566853711),(1526,307042983687519092713074475045),(1527,1544791303614152742),(1528,12101573059248096747537),(1529,8892393620598513279152),(1530,486442641329258516),(1531,22817611796),(1532,195720318345252),(1533,53332421566486),(1534,186923352809492),(1535,1540278906820018201),(1536,2695235),(1537,991299),(1538,3088695),(1539,40136738054169),(1540,238045945315348),(1541,136901613346868),(1542,762647537982378428755926867993),(1543,1531268957846544409),(1544,572004985928663071),(1545,2809923),(1546,391858252256141337),(1547,1753155),(1548,15680853987059948920899),(1549,3473475),(1550,188022327369753),(1551,369328158350393373),(1552,436896998113927190),(1553,2031683),(1554,8892344075504718635209),(1555,1148555360108077278),(1556,8634058124478225891395),(1557,616566985646790364021119279129),(1558,8120844356),(1559,23891304501),(1560,139104060407965),(1561,24025817155),(1562,1884227),(1563,1148550410023714975),(1564,1121524413809606723),(1565,548917),(1566,1474627),(1567,2924853),(1568,1396149972902338585),(1569,1400686560898859058),(1570,24026857539),(1572,9408821367326482063506),(1573,16912359491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755178,get4 s2755178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30562088c151065 0x169a623c2cb0592 0x4546054c4d89aa 0x41425081310f62) (w 0xb2c126811c820b 0x45642685b3059a 0xb2c16480e307f5 0x4c61508c40823b)) (q (w 0x47441984770f9e 0x15e435989db0d1a 0x16cc16682cb0426 0x261c61943fb888a) (w 0x1cc5534579834a 0x1364422882f034a 0x313e16382c909aa 0x136c628c6cb105d))) (q (q (w 0x22fc50881a5108a 0x20ec61987070e1a 0x313e16382c9189e 0xb246278c150b4d) (w 0x1e4c61e85910596 0x300c42480a50142 0xf7462485fa8143 0x11fa052c25f0b0a)) (q (w 0x11d4052873f01e6 0x29620880a1001e 0x97e2028057080d 0x4141de83b30025) (w 0x45442241059082 0x15fc1ee8a3b020a 0x416426841104be 0x211408a82631475)))) (q (q (q (w 0x21342d981051856 0x29605080a510a2 0x20dc61d80d3102d 0x2112052c3ed014a) (w 0x1e4a082c4db0af2 0x8e440b40a5814a 0x22fc07f8c2f0152 0xc8c35786a70c82)) (q (w 0x3443c98073022b 0x452131c2c70592 0xb1c164807301b6 0x98412e81770f26) (w 0x3c3e78121035a 0x2942c780a1000e 0x286a08ac4d9105e 0x11dc41b8c190d9a))) (q (q (w 0x136441782cb022a 0x20dc0208792822b 0x5da020c3ed0822 0x3cc1318121035a) (w 0x3c12f840b0b16 0x10461e4121800e 0x48407988ea8083 0x163c00781150816)) (q (w 0x20bc0508311014a 0x97a08ac04109b2 0x10408a842d0856 0x9742ed41158142) (w 0x4cc2f041218b1e 0x48408f82910472 0x13e42c2858b07ba 0x12bc12f881702ca))))) (q (q (q (q (w 0xb1c0208c2f0966 0x4862c7800f059a 0x30341268957102d 0x1f3c2428013087a) (w 0x84c60541339082 0x1ec449c81330126 0x6041638793107a 0x104c62887928267)) (q (w 0x2844090842b0266 0x1a3430e892d117e 0x30cc38787070e1a 0x45441d82c70592) (w 0x2c92052c0a1014a 0xf74009411587d2 0xd9c204840b0706 0x13402a84130672))) (q (q (w 0x48602085a6809b 0x15fc2d341338afa 0x133c02a80410812 0x45441d83110266) (w 0x2ffa020c0a1014a 0x1e4c03983231196 0x29616382cb0592 0x263c380897d1649)) (q (w 0x15f4569874e822b 0x1c26c830b0b4e 0x296052882e8267 0x10441980a10266) (w 0xb1c1658c0e8143 0x1b544968c0b04c3 0x98e2d48793183a 0x123420b84d913dd)))) (q (q (q (w 0x1054628430b8b22 0x2ffc36c8a67058e 0x20da1b3c2c90596 0x1e4c41983670616) (w 0x290c52b898e8617 0xb3416384d5108a 0x1b54496826086cf 0xc2c40b879317fe)) (q (w 0xc2e41982cb0592 0x2821f4ca570349 0x17ea020c0410616 0x1cc2050c5f703e6) (w 0x10461a41f38b22 0xc2e60e87928083 0x91c215cc050b35 0x104611442d8ae2))) (q (q (w 0x15e62c2825e8083 0x2b522f0c2130451 0x4c4eb47318542 0x1d3e0098c288e7f) (w 0x1cfe1d988410e7d 0x159a3a7c8410e9d 0x11b44c541eb83d6 0x11b4239874e9197)) (q (w 0x1ec4139811691d7 0x10dc21c884d022f 0x134618384d092af 0x36c620806d1599) (w 0x16ac15e890e9317 0x2e44c582a110a2 0x53c3b987cf0f62 0x163c21b81510296)))))) (q (q (q (q (q (w 0x1ec660188490f26 0x11d44198c130239 0x213422283fb10a2 0x84c3d889570942) (w 0x93451d411d8f26 0x474599881687f7 0x205a08ecc031092 0xb34163824d022a)) (q (w 0x16ac08acc031092 0x312a3d8cc031092 0x300c42487b10b1e 0x45e21981168f63) (w 0x11c42f982a10f9d 0x1d8408b84a1088a 0x1d3c42885b30d62 0x84c28b85310a5e))) (q (q (w 0x163c40b884d13e6 0x210426a85a70b22 0x20ca358c2cd0596 0x205c2c88a3b0616) (w 0x1c3445f89db131e 0x20ec08a8c330e0e 0xb1c3d888450d62 0x4746018849059a)) (q (w 0xe44600831e822b 0x1cc16482c7022a 0xc2e1ee825e823b 0x476417811d0f25) (w 0x4742d381051871 0x4162e48c031092 0x1dcc03883e90641 0xeb41da8845105e)))) (q (q (q (w 0xb1c164874f0e7e 0x45a08ec5c90722 0x164421788170426 0x474082857b0afe) (w 0x45460188490082 0x4164968a1a8083 0x1dcc03883210d4e 0x1d3c1d683b5105e)) (q (w 0xb1c16582c90862 0x160c3a541178722 0x30cc0bc883b09a6 0x1a9432f89850332) (w 0x80403883210d5e 0xe04422882f0ee6 0x1cfc1d683b5070a 0xe4416382c90e9e))) (q (q (w 0xaf42ee411d8b1e 0x45c08e85c1063f 0x21342c781151272 0x10660188490082) (w 0x21443e782a11821 0x20cc3a7846f08e2 0x45402088eb0706 0xb1c4c78c0a8083)) (q (w 0x22fc0d28939059a 0xb2403883210d4e 0xe446018849058e 0xef442283b9105e) (w 0x45402083bf0ee6 0x10462387928083 0x20da020cc031092 0x45653380411486))))) (q (q (q (q (w 0x45441784d91889 0x307406941158e16 0x45e02088370f26 0x205a08ec4130b55) (w 0x1c1c45f8c2f022e 0x1b6426c883b1866 0x1b6408b41a5822a 0x28445214115822a)) (q (w 0x6944178c330e1a 0x20ea08bc041106e 0x45440b811706ce 0x10441b81a5105e) (w 0x20ca08bc263022b 0x45608a81170242 0x306c08a858f1031 0x22c402684ce822b))) (q (q (w 0x16b2026c4d9060e 0x211426d8591049a 0x305c61e8413022a 0x982052c0a5022f) (w 0x2e5c40b4121971a 0x29408a88450242 0x20bc3c98041106e 0xebc2b44041822e)) (q (w 0x1060208c22814b 0xfda08ac3dd080d 0x17da08bc59d1596 0xa4411c412188ea) (w 0xbc1b782e8834b 0x23cc12442618662 0x101c1888aee84c7 0xf4408b42918816)))) (q (q (q (w 0xce01982e8822f 0x2b8c178818f0645 0xa6c14f894e859b 0xd9e2d988dc8643) (w 0x4721c1c5b31601 0x32430743b58b22 0x5c37343bf816a 0xfa63d0800d0026)) (q (w 0x10be21883dd1195 0x11c61d683b90025 0x233c07188f3048d 0x96c0dc46af9192) (w 0x96e2ee85d903a2 0x18aa09ac1350461 0x2e82315c893001a 0x9cc2e846b187ba))) (q (q (w 0x9c42e8473f8b66 0x1dce0768b648e9f 0x2324124804707ed 0x3b43a3873b0d1a) (w 0x1ec61ba82fe8f27 0x1f3e34589db1169 0xfe240cc83f01f9 0x20be1788ae3124e)) (q (w 0x25241dc7610bdd 0x10542d540958722 0x232e55084be90a3 0x12fa475c4570925) (w 0x249e0ad815705e2 0x22fc4abc4fb0961 0x275e16e84b29317 0x27ce0aa81571739))))))) (q (q (q (q (q (q (w 0x5544eb4a439676 0x20d439e4a5782b6 0xcee1e3833a9543 0x40a49fc93f07e9) (w 0x1c2c25e4acb80da 0x1674602824895a7 0x2c960ac815715df 0x1ff25b2c5130bb5)) (q (w 0x102c1758307097e 0x1fd43e4840f08ee 0x34407180db130a 0x55c2ce8b250e76) (w 0x1fc23e4c78d02b6 0x1f263c687c91486 0x1f2440684151665 0x2e5e0718248971b))) (q (q (w 0x233c1268a3b0fea 0x1fc403981970caa 0x5540ac8157171a 0x1f24406878d0b26) (w 0x27be2c989ee8f93 0x202425e854d0931 0x1fc426c84db0ffa 0x24d40cb8b2300e6)) (q (w 0x1a24345865b0e16 0x5640ab80e30492 0x1f243fc815b02aa 0x1e322a6c78d13de) (w 0x1f243fc89ef81a6 0x2bba2a6c54d0f93 0x20343c687c901c6 0x15360ac81570a9a)))) (q (q (q (w 0x20323e4c52f0cf5 0x38c5924b238b3a 0x16142064b25901a 0x101a5cec5ff171b) (w 0xfb44f74ba18b0a 0x27bc51d87f893df 0x19b24f7c591049a 0x56c0ac8c0187a2)) (q (w 0x302e5cb878c9807 0x13ec25887030d1a 0x5640ab84db1012 0x1534408815b02aa) (w 0x1a12606c9ef0fea 0x262e0ad81551316 0x302a607c92d11ed 0x27bc3fa815902ae))) (q (q (w 0x1534408898b1817 0x1c3c3468c0a9317 0x202426a87fd124e 0x1fc44f787f51316) (w 0x17aa493c9f1181a 0x2c8a4c5c5b3089e 0x2a842cc49ef924e 0x290c3c64aa189f6)) (q (w 0x2dc2521c927101a 0x204427d85990ce6 0x2024493880d0a9a 0xb5c02d89c28ce7) (w 0x103c1e1833115da 0x19cc26b80290ff2 0x1e3452187f1060e 0x2c92014c92707da))))) (q (q (q (q (w 0xa43fa878d124e 0x19ce27d8b708053 0x19842da83d30cd9 0xfb416e82fd0d3e) (w 0x20043f5800302b2 0x22fc2598b710a0a 0x153440881550e7a 0x261425f84bd06fa)) (q (w 0x1ff40ad89ef0e76 0x14aa001c1570052 0x6842d985b5134e 0x13ec28288010fd6) (w 0x204439e88bf16e2 0x12fc25e837d0a9a 0x56c4f7873b130a 0x300c0ab80290ffa))) (q (q (w 0x27bc39e80030fea 0x13341c483128007 0x29629a80a48053 0x5660ac8157172d) (w 0x5620d0c52f070d 0x1f9c0aa8a3d1252 0x10542d341598006 0x15364af8a748627)) (q (w 0x1fc23f5c26712fd 0x5643c647f994ae 0x200621d85dc82b3 0x2bd2493c61d0e1d) (w 0x15f41c3497f8a6e 0xe1e26a852f0b52 0x6824d3c96f07c9 0x1cc4e141a189aa)))) (q (q (q (w 0x270e3c687f105ba 0x5643fa84130ff1 0x28f43fcc67d0dfe 0xc3f3878d02aa) (w 0x16c175833693df 0x12cc0cb84bf05ae 0x295c3f8804d0ffa 0x1bfc4f785a70afa)) (q (w 0x19dc33e89850cb6 0x200c0ab878d147a 0x5643fa815b02aa 0x270a0acc0030fce) (w 0x1f9a0acc15909b6 0x204219bc00314ea 0x564404858f0ce6 0x169a339c67d0dfe))) (q (q (w 0x12f2339c6730ff2 0x13645b887fd0a96 0x1e344f981950fe2 0x20240ad815502ae) (w 0x196c33b898502b2 0x556339867d0dfe 0x5560aa83370f19 0x1f9c0aa854d1019)) (q (w 0x89a001c78d0006 0x25aa0aac61d04ce 0xdb401941578516 0x5662c789408067) (w 0xc20adc5bf146d 0xa1409a40318b26 0xcde1a58424826b 0x2caa212c5930ab5)))))) (q (q (q (q (q (w 0x5bc4b0454d8b1e 0x1c007827a8ab7 0x19ce252898e84f7 0x1e3654a89bb0f2d) (w 0x1f9e2ce81050e79 0x1fc62ce897b0e79 0x94404b81a3137d 0x654115822703ae)) (q (w 0x197c30e89d10492 0xc0c082130d1a 0x6540df82268feb 0x84c32f861d0fea) (w 0x78c0ca47f58302 0x2c5c0c0846b03ca 0x68c04b860c83c7 0x8ac2598249004a))) (q (q (w 0x19544b388bf119e 0x129402082130cae 0x25e001818102de 0x18743fa801d0455) (w 0x1aca235c0410426 0x2e2430685b507aa 0x1dbc01083610a96 0x11ac38184b30962)) (q (w 0x25c0cb8195007a 0x104334860b0e22 0x12940c084bf0896 0x13ac0b7821303c6) (w 0x1aca388c003162e 0xd8438a85b71072 0xf4c35947158006 0x70438887150b7a)))) (q (q (q (w 0x1c0c25984b10a96 0x13ac225804108d6 0x65c01e8195162e 0x152e2528181097e) (w 0x19ac39084fb0a51 0xbc4128829f038e 0x2e9c2e685d105da 0x1d5c1f9823b0bd6)) (q (w 0x1b1c4be88c911f2 0xc1e882dd07c6 0x16f60b9822a85db 0x65a38ac9cd07c5) (w 0x922390c18300c2 0x10d44b2476f8302 0xb3425947f98b82 0x1b344c28a670dfe))) (q (q (w 0x12941e88a1b0d8e 0x1ff61b785de859b 0x200e46788c904c5 0x20261ec80d707ed) (w 0x20361158c3f0965 0x3f4408c8ed1169 0x15c42bb8a4691db 0x944129824492cb)) (q (w 0x25ae52284bc84a7 0x3fa0edc1db03ae 0x1b94234497b81c6 0xbc41fb44698cc2) (w 0xb6c27e84ae8dcb 0xf7420642db8ae6 0x26fe28c85529377 0x270e07382190491))))) (q (q (q (q (w 0x38c2ce88030e75 0x2174102877693df 0x1caa102c3a30752 0x1dfc009800d002e) (w 0x28de23a840c93e7 0x2a6a521c56f17d5 0x22fc3994a45855a 0x1d1c39e861d148f)) (q (w 0x10c0774a578b3a 0x102a53ac247048a 0x102a54ac05500b2 0x253a027c04b009e) (w 0x12cc258836109fe 0xc1c54843618006 0xa84075824a9537 0x37422d83f495db))) (q (q (w 0x2c9621685ec9647 0x183c595c6a305fd 0x40407e803d017e 0x23245ff80031692) (w 0x16743a3873b0c82 0x253a5b8c0dd07a2 0x2e5e001845908be 0x29662cd8a590e89)) (q (w 0x41a5f5c9d50e79 0xc03c41078006 0x2aa60018aa880f3 0x131a0bec00302f9) (w 0xc00244c78006 0x18160018604800b 0x183a41cc0031071 0xc511460f8006)))) (q (q (q (w 0x1836001860c9447 0x202334c0030cd1 0xc33540818006 0x199600186648cd7) (w 0x185a305c0030c15 0xc0d346178006 0x1ade00186b6834f 0x253a589c0031625)) (q (w 0xc5bc494f8006 0x18b6001862c96f3 0x1a6235cc0030d71 0xc10446998006) (w 0x2da60018b688413 0xefa190c0030641 0xfc09d40038006 0x1834334403f8272))) (q (q (w 0x14a4511871a8273 0xefe26386228277 0x1552601c4111271 0x38c4764c0b8746) (w 0x1bd2608c0bb181b 0x21ec00b800d0026 0x305630783429827 0x305e21e843507d1)) (q (w 0x8cc015821d0dcd 0x109c1c683e88057 0x24641b8867b144a 0x306614385931282) (w 0x261412485750979 0x1cec60ec68d1837 0x308e2ce81810e8e 0x1e2c075845115a1)))))))) (q (q (q (q (q (q (q (w 0xfa2568cc19055a 0x1e6c21889b708f2 0x250448c837115a2 0xfa2614c2870b26) (w 0x30ae4db84270906 0x109c09a849d0881 0x1e944db824d0b56 0xdc461587991852)) (q (w 0x306445d81cf1232 0x164c4a087a10f1e 0x2b0c220449d850e 0x164c12685ab026a) (w 0x27458b4c29850e 0x30a43d2809d8b3a 0x16fc1f4853b0f3a 0x25040e7891906e2))) (q (q (w 0x1e3c45d82870b26 0x306424e85170f42 0x2a412682309857 0x114456889110f4a) (w 0x3ac61584310f36 0x164c4a081cf1232 0x22ec156878b050e 0x2b463d0878f1832)) (q (w 0x9ec07a84c31375 0xed41198231043a 0x16fc4f8824d1852 0x164c4a0891906e2) (w 0x2545b74c29850e 0x9ec1a7808b0056 0x2b0c3cd81530882 0x8c42c5821d08fe)))) (q (q (q (w 0xdc42df8233026a 0x1e940e982ab1232 0x17d456887991852 0x25040e581cf093a) (w 0x22ec15682870b26 0xadc3d0878f1832 0xdb43fe402b9832 0x177c2e084408117)) (q (w 0x84c51740958bb6 0x1b3437f86728397 0x19ea13dcbf705ba 0x2bcc3cb436d92fe) (w 0x15c4542447f8f46 0x2a9c257449d9412 0xa4418a840a8ffb 0x113422386b492ff))) (q (q (w 0x259c06389fc9413 0xb6460a49fd91ae 0x2a9e0698c1285b3 0xfb42088ac387d2) (w 0x2b461aa83510696 0x2bce10980e3048d 0x306623180dd07e9 0x226a614c2dd07cd)) (q (w 0x27042694c2b93c2 0x1dfc1068892985f 0x30d60b7819a9867 0x13cc26680590995) (w 0x1a8417f405989ea 0x13143a34c398d6a 0x164c2ed44c58b3a 0xbb261dc4f109ee))))) (q (q (q (q (w 0x122a61ec5b3089e 0xd4444f8705055a 0x2ce40cc448b86aa 0x176a59cc1810b3a) (w 0x6044e84c458b1e 0x312655485ec988f 0x1f74539c18114e5 0x239e2d988e69897)) (q (w 0x2094627c0c10ab5 0x1a345394c519876 0x291a629c59d0e8e 0x13dc6224a4792ce) (w 0x30407f4c4589e2 0x315e281894e98ab 0x13dc27982b90bf1 0x27be0c089ee98b3))) (q (q (w 0x1fd262dc1810331 0x197c4c2816f1776 0x34c3a3873b104a 0x139c0fb83e90b32) (w 0xd441aa84a51082 0xbac58e4c5d8696 0xf1444984dd0672 0x1cc3bf885d041a)) (q (w 0x227c25b805b00da 0x217420783ab18b2 0x2ce43d0859500e6 0x22dc0fb8c5d10f6) (w 0xce61a5835106aa 0x78c0e3826b0cd1 0x261411384b1012e 0x195c32a8967117e)))) (q (q (q (w 0x84c44d816f032a 0x93462288250302 0x129427381f70576 0xa6c0e38710812f) (w 0x259c1098c47044e 0x12c432a8985119e 0x12940b78657117e 0xaee62c889f03c7)) (q (w 0x5bc15d81810329 0x28ec56142bb83ee 0xd441aa88b70b22 0xaec41243ab8696) (w 0xce444b80970756 0x226c54b8c44812f 0x26cc40142bb8366 0x66432a88cf130a))) (q (q (w 0x1e840c080e300da 0x2ac4449820d13e6 0xd2c0fb81810576 0x316444f835506a2) (w 0x85c6004339812e 0xbec51186650b76 0x270c57084bf0a4a 0x5c40b5868d130a)) (q (w 0x13143a3873d0e76 0x210427381810b3a 0x316444f81f7094a 0x25e19c8897012e) (w 0x5bc0c081e30329 0x7dc04b88250673 0x30ea04bcc59113e 0xeae0d9889b152e)))))) (q (q (q (q (q (w 0x4cc26c88e10999 0x25c44384f509e6 0x195c4b38a3c878b 0x16ee412816f0336) (w 0x16ea4d9c1f7049a 0x7dc4d985ab0b22 0x21ea2ddc85d00e6 0x13ec2ab820502a2)) (q (w 0x1cb40db880703ee 0x268c113472d8cbe 0x99c0b782130336 0x226c15d8c45104a) (w 0x23042278c129367 0x2b4443680e302a2 0x5bc269882505d6 0x1cb40cc819b02f2))) (q (q (w 0x83c03985bb1366 0x6bc0fb84d51126 0xd541a8834b0366 0x227c04b888709ea) (w 0x13dc27982b90bf2 0x16447045bb90ba 0x13d427985bb099a 0xf122ddc097110e)) (q (w 0x13645f2887b082a 0x221c27a84f30b76 0x38c08b43c5812e 0x16ee0718802822f) (w 0x2baa396c0e307f1 0x1d1450888c180e6 0x225c42e88e18b3a 0x2a5e17589b3878a)))) (q (q (q (w 0x2eb408bc11710d9 0x13cc27a82eb152e 0xf1444b8097110e 0x25c44384f50996) (w 0xd441aa83e909e6 0x1b40cc4a978696 0x83e26b820e9563 0x1dfa561c0d31049)) (q (w 0x1f740cc806d0292 0x2b460fb81790a2a 0x2eec595c60f1655 0x13d456884d29673) (w 0x16743a3865f0d1a 0x25c44385f9113e 0x225c27b84f30572 0xd441aa83e9078a))) (q (q (w 0xe946194bbb8696 0x21740db8807040a 0xcbc460885c840b 0x1d145088bbb05d6) (w 0xf1444b8a970b3a 0xd2c1a8835507d2 0xd544d983e8865f 0x45a403c34b06a2)) (q (w 0x225c1758807060e 0xd441aa83e9078a 0x45e04b88870696 0x134c3ee81790a29) (w 0x201e27a84f308ee 0x6cc0d78151041d 0x27ca107c097110e 0xd2c0a8810100de))))) (q (q (q (q (w 0x1904071835506a2 0xf1444b859d0e8e 0x2702107c20f10ba 0x22dc40384d3152a) (w 0x13d40d98117041e 0x227c2ce87470d1a 0xae404b88870bf2 0x225c54b84f709e6)) (q (w 0xd441aa83e9078a 0x2ec208bc32f0696 0xbac183885d040a 0x221c27a84f309a6) (w 0x814247420f812e 0x113c2ce8745126a 0x13cc15c85f9113e 0x8161e2889709ee))) (q (q (w 0xdf410283191671 0x200c49f83d9008e 0x38c2278acf07f2 0x304c568820f10da) (w 0x232447c8a11022e 0x1cec3a2868d0cbe 0x21040fb859d0e8e 0xae404b85f9113e)) (q (w 0xf1444b84f709e6 0xd2c1a8835507d2 0x235c4968a4a812f 0x16602c89c0822f) (w 0x81616e83d107c5 0x1332107c16f044d 0x1544e0405980b2 0xcbe1bb8c148573)))) (q (q (q (w 0x1a3447c82930489 0xfaa149c7470e76 0xfc412543c5844a 0x71c25843f1929a) (w 0x13dc09048078386 0x7944a7412189e6 0x26ce22789b49183 0x26d617e860f0d45)) (q (w 0x2aaa4f9c2dd0ce5 0xefc03a4a4b85e2 0x13cc27b85f8877f 0x26145c88244952b) (w 0xfc44f74a978d1a 0x26143a3868d0302 0x1cc0cd43f18e76 0x23244c28a4a93df))) (q (q (w 0x2aae28e894e9497 0x311427982b30bf1 0x16444342b389ee 0x8bc33b89851606) (w 0x1e843df80b902de 0x6cc15d828b104a 0x25c2b2889309ea 0x311413384f109e6)) (q (w 0xace44d82b3113e 0x5bc5fc89870e21 0x6cc27980588577 0x9ac15d405989ea) (w 0x6ce27d873904e2 0x221a15dc985162d 0x93441280590366 0x173e2d985ce80b3))))))) (q (q (q (q (q (q (w 0x159444980590565 0x16627884f3012e 0xace02c8a711135 0x51c14b83e10fb9) (w 0x293413388cf0586 0x13ec06087bf1442 0x27c44128213150a 0x13cc04b85651126)) (q (w 0x1e84159805909e2 0xace0a787be80b3 0xd541a5848d0881 0xd5424f887a86ab) (w 0x1764622828b0b56 0xd562c784f709e2 0x105a4c3c3d1134d 0x1234538c0d307da))) (q (q (w 0x2b3e3d0805909b2 0x9cc3bf814d0f7d 0x20940b787390cb2 0x13ec2d587a1159e) (w 0x226c02c84d51126 0x122c2fc465986aa 0x122e27984f7113e 0x159c1c880731365)) (q (w 0x13c42798893156e 0x12f24d9c059012e 0x22fc3848bf9031a 0x1d6e3ad875f0ec2) (w 0x26cc27d851914a2 0xfb424585b3089e 0x1efa245c4a5091a 0x258c4128a6d050a)))) (q (q (q (w 0xf8406d88d30d0a 0xa5c2c687dd0422 0x1c142fc83fd090e 0x13d427984f7113e) (w 0x21b408e885d05ba 0x221c2d587a10916 0xff61aa889b0cb2 0x13d627d83a317a9)) (q (w 0x1a9c41288bf13e5 0x159c1c88b6301a6 0x21741fe84f51126 0x1e84245886d023a) (w 0x226c04b84f109e6 0xff632c888706aa 0x1d544c286fd15c9 0x122e252874d0ea6))) (q (q (w 0x135442e89e11125 0x311a27ac05909b2 0xb7433984c98992 0xa5c0d98059156e) (w 0x13cc27b889f0bf2 0x164441284f5110e 0x19661aa889b07fa 0x1be406489850fe9)) (q (w 0x19cc0b7827b0e06 0x21042738ab705ba 0x9ee44384a500b2 0x16cc13d84fb1285) (w 0x209427a88870cb2 0xd5444d83fd0b22 0x1aa40a8877e84f7 0x16426a889309f6))))) (q (q (q (q (w 0x16ac20a885d05ba 0xb3616e82cc87fb 0xd5444d83fd110e 0x105442e8a3b10da) (w 0xff613d887b0b56 0x12d437f822d0565 0x224c0b782dd09f6 0x16426c84d510ba)) (q (w 0x9ec43d83551136 0x13d61fe8591104a 0x5bc3bf80710219 0x2adc2b382dd0792) (w 0x25c27884f31126 0xa54161465980b2 0x6be04b81b7035e 0xa5c0b784c917f1))) (q (q (w 0x221c32c84fb035e 0xff42c8882509ea 0xd5444d827b10f6 0x6de227848e835f) (w 0x2614581427b8746 0x23c44798748852b 0x173450f8a1a86ab 0x1114459887a87fb)) (q (w 0x36c12688250e0a 0x17e43d082ad0fba 0x13cc27b81af113e 0x21b43e78af28993) (w 0x1f7406d84c90242 0x93415688250f42 0x17e414b8705088a 0x13cc27b81af113e)))) (q (q (q (w 0x6040f189f68993 0x1cc0d7824d104a 0x224c55b84d5110e 0x13d63d084c900b2) (w 0x89c33f893513b1 0x84c27a8c4504ce 0x6bc126882502de 0x221c26c885d1856)) (q (w 0x93441284f500b2 0x5546224659835e 0x6cc581889b0e1e 0x20940b782130992) (w 0x2f9a0aac1af049a 0x1efc113867f12fa 0x84c622828b04ce 0x6bc126882502de))) (q (q (w 0x1ce413982b28993 0x21ec42e84c91136 0x554443865909b2 0x209427a87a100b2) (w 0x276202cc1af049a 0x14c18a415594fe 0x12940b7895680a7 0x1d145088b62835f)) (q (w 0xace26b885d0b3a 0xe442b28059112e 0x25c27884f30ace 0x5bc0718ac28993) (w 0x1dfc03681970202 0xab462544f5878e 0x1d1c3468a95052e 0x221c02c88970b3a)))))) (q (q (q (q (q (w 0xacc3d044c98992 0xe442b28059112e 0x13c444984f30ace 0x60427a42b3812e) (w 0xa6c59b860489eb 0x80c0138b790ce2 0xc9c17a81bd03b6 0x1cc5d88199032e)) (q (w 0x21741e5808d0302 0x139c1a8834b09ea 0x221c2b383911082 0x1d1c32f86410d1a) (w 0x1d14508873b130a 0x13c427980970b2e 0x21ec44984c9113e 0x1992046c059112e))) (q (q (w 0x28445b042038412 0x225c1c8859d0e8a 0xf243bf806f00b2 0x13cc2b383c310ba) (w 0xacc046809709e2 0x1cb2046c7a11126 0x35407e4097889e 0x37c06a88e28567)) (q (w 0x85610a82268697 0xd4622985230bd5 0x12ca1e5c0af01fd 0x2532264c17105ca) (w 0x12620c1c18305f6 0x3043f844e78736 0x13d605c85e089e3 0x3144133828b0f7e)))) (q (q (q (w 0x225c2e483ab104a 0x235c51643ab80b2 0xeac44d86598b66 0x167c3a3861d0e7a) (w 0x16444b87a1011a 0x2b840c68bf8811b 0x19c603982fc8757 0xc9a396c51f0aa9)) (q (w 0x5fc511474980e6 0xa5c2fc477f8cca 0x21b427984f70d5e 0x1e842cf873b0242) (w 0x225c43d808d113e 0xa5c2fe412180b2 0x1114046889f09e6 0x111404687048f7f))) (q (q (w 0x38430741218242 0x1bcc44b40d781ae 0x1efc382c12100b2 0x1f7415685fe8f7f) (w 0x111427984f708a2 0x1f746208ac28f9f 0x1efc3e785ff055a 0x13cc27b8705088a)) (q (w 0x1d1c346808d113e 0x225c09087a10b3e 0x16cc528405980b2 0x4860e08550811b) (w 0x12f2279c43b1861 0x146452884f78ada 0x7740f284bc8e0b 0x129423581968f43))))) (q (q (q (q (w 0xb74536446b82de 0x1f3e16e892a8f7f 0x6623eec0c91445 0x1fc617f803d008e) (w 0x1fd61bf83770aa9 0xfda412c0ed0c1d 0x35e06b860f05f6 0x2cba420c2e307c5)) (q (w 0x16d4563485d86fa 0x1cf4496820490db 0x270c2758c14840b 0x2caa43dc181162e) (w 0x2bc05f837b040a 0x221e2df8948840b 0x3fa449c06d0335 0x11c0cb489780c2))) (q (q (w 0x38403083f71137 0x1a5c59182a281c3 0x7942f48343042e 0x35c42082490c0a) (w 0x6040c183f1162e 0x1cf449687470d1a 0xf445ff837b130a 0x1cec46480e3116a)) (q (w 0x260c05780bf0b3a 0xa8e34b82a281af 0x75c4208617172e 0x85c0cc816b16e2) (w 0x18407082f30496 0x35c102817f0f26 0x24b43a3865f0d1a 0x2ffc1bd89830e7a)))) (q (q (q (w 0x232407188b507a2 0x2dca06bc59d0e76 0xa1410882390b26 0x2e3c3de872f02ca) (w 0x35c27484ef09da 0x1044c180a90176 0x1cf439d88bf11ae 0xc2070c3d10b3a)) (q (w 0x53c3eb4205850e 0x69c34942f3828e 0x35a1f8c279034f 0x260c0608823102e) (w 0xf0c19840d781c2 0x135c19840e189ae 0x1a5e10b86688d27 0x1ea244fc027032d))) (q (q (w 0x23c63c887a70056 0x66a479c01d1771 0x1cba011c01d0046 0x2f02495c4ef09da) (w 0xdf42a8494389ae 0x7e4332495786ea 0x260e0a5878a83f3 0x35c5ef89b38f36)) (q (w 0x287e2ce873b1192 0x238a53fc29b17c5 0x287a54ac21302ce 0x7ec3324a1f8de6) (w 0x7f40fc4ab783fe 0x7541df819683f3 0x104511866503f2 0x7f6135821483ab))))))))) (q (q (q (q (q (q (q (q (w 0x1040be81d50329 0x7562958b1682fb 0x85612282570e5d 0x1732561cba91045) (w 0x10ec3de4acf8ae2 0xf444d47bd90f2 0x10c01c81969137 0x130244dc89b07ee)) (q (w 0x13060c08c470bd2 0xbfa568c52f0bf1 0x16445d4ae58302 0x6e602c81b89177) (w 0xa02152c0590549 0x164519428180b2 0x2bd602c8af49467 0xaba13fc05904fd))) (q (q (w 0x16400642af80b2 0x4e02c8012801b 0xf6a00bc059002d 0x1640ec43db80b2) (w 0x2ce602c8b6c83b3 0x82a212c0590849 0x164147420b80b2 0x2db602c8bd8851f)) (q (w 0x96a141c0590505 0x164026425b80b2 0x11c602c8470809b 0x1cba02cc05906d9) (w 0x2e0c0fc436d842e 0x10451183bf0322 0x85610b82148323 0x2eaa5b8c2ff07ed)))) (q (q (q (w 0x16dc1b64b73855a 0x2e0e006871c86db 0x2c12534ca690ba9 0xa642344b058c16) (w 0x2dc2234c321129e 0x2dc600080e710f6 0x5ac3f881d70cd1 0x60c1fb82170496)) (q (w 0x3b43c9817f1136 0x198c3508b711446 0x1a3422684471412 0x261446487470cbe) (w 0x26ca226c59d0e76 0xdec61c879388b6 0x39c4e183f70302 0x602083d10002))) (q (q (w 0x26cc230845b0d69 0x11a25b8c2e30082 0xdec3f881d70f26 0x60c1fb824b02d6) (w 0x288c076817f1136 0x261432f8b710d42 0x104172844d0002 0x24b450d83e305c6)) (q (w 0x1cec46483d10e7a 0x287c2ce87470d1a 0x5c360400181ae 0x406b879e8307) (w 0x35e0a387c08003 0x11360a481470ed5 0x11a61bd83770639 0xbcc3dc814b0f55))))) (q (q (q (q (w 0x5c0098b828f27 0x287e0a387cc8fe3 0x2dc63c580c10f99 0x60a5c1c0b30c1d) (w 0x207a0c1c00d0026 0x209a5c8c79b0182 0x1e425cbc7a30182 0x2ea650e8789018e)) (q (w 0x12d25dcc5170bf9 0xe242fb4bbb89f6 0x5c00980189783 0x113c2494bd9801a) (w 0x164c1438ac097bf 0xb6616f82d89583 0x2f8e05780bf0c1d 0x2102600c5210bd9))) (q (q (w 0x32409c4c2b925a 0xa42674c31816a 0x1f0c05d87a48053 0x1f1c05d87a89867) (w 0x1ee405d879a9877 0x2f7e49a8bde988b 0x312e3d580bb0f15 0x133a628c1c71609)) (q (w 0x1d943824c598946 0x22d436c89db0e16 0x133629984cc98bb 0xf441f383ff11c9) (w 0x3ac22888b498bf 0x2fbe5f78bfe98c3 0x1a12631c4810e6d 0x288c5044c0f981e)))) (q (q (q (w 0x56c28981589413 0x286c497827a98cb 0x24be2b885ec84f7 0x2ffa624c3211891) (w 0x140462b4bff9192 0x25d64ba83e28a03 0x25d44be856d122d 0x1f3248bc4fb07c6)) (q (w 0xa2c3d74c57924a 0x155c1bc855298cf 0x31ae3ab85cc98d3 0xaba33ac6750201) (w 0x37456b42af8562 0x2b5e29d89b68563 0x25d2244c48918c5 0x105c2d54c6385ba))) (q (q (w 0x11142288c5698db 0x117c01e8c3898af 0x1b5407f88b507ee 0x296a22fc3d10c72) (w 0x281407e4c398d4e 0x12ae25583e698df 0x1a6248bc2dd122d 0x152452441dd83ba)) (q (w 0x123c1e885b31316 0x1b1c49688f90dda 0x152622783d107ca 0x15aa638c3a90931) (w 0x285436843bb8776 0xbec17b8c14942b 0x31d61d4855498e7 0x69a3a0c7411169)))))) (q (q (q (q (q (w 0x69e0e18279053e 0x9e621884370e6d 0x31de0c382fb1401 0x1b920f7c1ef0d09) (w 0x1b4e16e83d10da6 0x2442372c44f1221 0x7bc5794c798182 0x31e422285fb052e)) (q (w 0x7be06083d10b7e 0xb9463dc9850a95 0x78c115880d0cee 0x31f6109816f094a) (w 0xfd254ac16d1529 0x23440c84a0b9416 0xce40f181970a96 0x6460c0821302de))) (q (q (w 0x2d40c880ed18ed 0x84c1e88c7d0192 0x261426083f28323 0x25ca260c8cf1192) (w 0x200263bc16f05ba 0x53c5d44c7f8516 0x5bc4b883e49903 0x27a24b8c21307a2)) (q (w 0x8845d48c8381d6 0x32144f58740990b 0x242c22789711752 0x163c3cb84d90b4e) (w 0x1e742ca82130442 0x135413d87a293d7 0xfb424684170b4e 0x2e4213dc31907a2)))) (q (q (q (w 0x163c5d4827b029e 0x31dc4f5879d0442 0x9ee10983d113d6 0xbc426086f913e5) (w 0x6461e8827b0322 0x1fa038c07115b9 0x320c3a0407f874a 0x17e44db8297088a)) (q (w 0x243c60b879d0a76 0x163c1108ba90516 0x31ea13dc2130b7e 0x12c438186f90cbe) (w 0x130610984a502de 0x250427c80c904f6 0x8845d4858f0516 0x6460c887a912e2))) (q (q (w 0x28213dc55f03b1 0xd3c21385f70ab2 0x25040ad890f0882 0x852213c5bf0b1e) (w 0xe345124215919e 0x29aa2afc5bf0bf2 0x161c4f885db09b6 0xa1c560823103e6)) (q (w 0x163c3c88797049a 0x280a4b8c1910152 0xf4449c890b089e 0x23c43c8824d0b2a) (w 0x25c60c889710b92 0x27ae143849f0061 0xc641f68939082e 0x6444b88791049a))))) (q (q (q (q (w 0x39e07388b48323 0x23b24b8c0e318f1 0x1bec3b84a6b81ba 0x1ebc36e814d0c82) (w 0x2b760718c11116a 0x2e561268b9513e1 0x22d42ba8ad30db1 0x1dd40c080e31416)) (q (w 0x246a569c3d11042 0x304622783d101c6 0xb8c1f34c798322 0x19fc4b3897d08be) (w 0xf440b78c77147a 0x117e10980e30182 0x117a189c4d90625 0x3044b8845918fa))) (q (q (w 0xb1c16c445f8082 0xc4c4f8881e858f 0x14543c942d989b2 0x1c3c52e868d0176) (w 0x38c0c0887d1606 0xfb440f8877172a 0x25c62c782d907a2 0x30ac4e184c918e5)) (q (w 0x1c3c383868d117e 0x2c5c5518459094a 0x1dd4569818101c6 0x169c12684db1042) (w 0xb644b884151272 0x10422f858f07a2 0x105c126893888b3 0x53c50e4971903e)))) (q (q (q (w 0x81450e4aa3849a 0x2b4e551849f029e 0x2a8e5698aa31271 0x38c03981091575) (w 0x27ac2d541099036 0x163c0848abb849a 0x11644b88aa30213 0x64463c845f07da)) (q (w 0x117e0a587cc88b3 0x1d0623182a10e81 0xf440b789a71479 0x1bfc39949718182) (w 0x269e36886cd0c3a 0x642535c45114d5 0x38c0f74aa392e2 0x20b414381f283df))) (q (q (w 0x2b72569c5870b7e 0x93456ec82d18ae 0x105a5cac0a915a6 0x2a8c5ca4c5789b2) (w 0x2b725cac19108b2 0x136c28981cf0462 0x2e542d585a9082e 0xfb42ee85db06e2)) (q (w 0x2b4c24681910b1e 0x2b4e22c8aa30152 0x2b4c14582871439 0x4d42134ad38322) (w 0x2b7620b81cf09b2 0x38c1e88ad314b9 0x2b742894ad38322 0x2b760ad89410b56))))))) (q (q (q (q (q (q (w 0x163c4418abb1059 0x2e562c78c7e9577 0x233c4c282fb10f5 0x116c17182e51042) (w 0x317c16c863706f6 0x42447286c9181a 0x29143e68b95143a 0x16fc020858f103e)) (q (w 0x4d416c84268213 0x319424f81cf18da 0xc421285ab1282 0x93414389c913e2) (w 0x163c1f68abb0212 0x2a8c56984590322 0x84c60782488063 0xf9209ac0e30213))) (q (q (w 0x1fac3994191934e 0xe5c35c42d9845e 0x125c5b38b4100c2 0x1b7432080bf0202) (w 0x113c45a88c90dd6 0x4d60608134884f 0x22d44ed8765174d 0x7bc3cf4459889e)) (q (w 0x7be0188459113a 0xa1c4f8842515b9 0x7bc4118ac3049a 0x17241f68459113a) (w 0x123401888050b1e 0x109616e8bf483df 0xc422cc0e30f3d 0x2ef451e41ef83de)))) (q (q (q (w 0x18dc33b868501fe 0x13bc109892b0cda 0x1e7c1e880c109da 0x2ec3de8ac089df) (w 0x105442d84250152 0x13a41e8824d1272 0x109643c879f09da 0x116421284ef1045)) (q (w 0x22ea018c03103de 0x2be440d41ef8a1a 0x2502212c81f104e 0x15a222cc7c903de) (w 0x2ca410584ed8a62 0x203c2e085c30e6e 0x1ae64c3822a89df 0x282a364c0eb0e81))) (q (q (w 0x1592399c0ed02fe 0x2db429787c903de 0x159600186a283df 0x28fa3a0c53d0cf5) (w 0x13242a547658dd6 0x1a2445f865b0e16 0x84c0b784a50d0a 0x1fae01887a48f7b)) (q (w 0x21ee4c288f90e09 0x1f823f5c0010fd5 0x53c0a3887f14d6 0x1b443208aca930f) (w 0x1f840a489e70f06 0xf444c387c30562 0x135c0f742b18182 0x261e4b887ea83df))))) (q (q (q (q (w 0x2524182841904c1 0x2ca427787370bb6 0x13be3fc84d702ae 0x22540a7842710fd) (w 0x13bc4508c331092 0x109e07183ed1866 0x38c277c3d114b9 0x222c43084271093)) (q (w 0xc44c3882912a6 0xadc2af44278fd6 0xdc461987f90e6e 0x2a411889411232) (w 0xdc428981cf1092 0x22a448c81ef1282 0x218440787eb084e 0x261c41489531116))) (q (q (w 0xac441441ef8062 0x1fac01881ef050e 0xa2445d87408563 0xac4454442795ea) (w 0x222c40781ef084e 0x60409a41ef8062 0xc43f58829026b 0x30340a38c328563)) (q (w 0x1b743468aed0fc2 0x1fac0718031116a 0x53c61947418302 0x92c2f484bc9293) (w 0x1b44363868d130a 0x38c1e884a507ca 0x113c43f89490302 0x1d0601887eb0e82)))) (q (q (q (w 0xec40cb805b0665 0x1e0c16b816505d6 0x1bec1f18239097e 0x1b1c10885750e16) (w 0x282c36c86370caa 0x38c0c088b51006 0x1fe444387370832 0xf441f680a91866)) (q (w 0x24642c9894106e2 0x51c3f043b1981a 0x30cc4a4887f08a2 0x1b4460e86c68833) (w 0x18fc472488787ca 0x17f414b824b0d16 0x111420c88870a2e 0x60407183d10762))) (q (q (w 0xc415887411152 0x60462e42b18fd6 0x218415881ee8763 0x4d40f742b18062) (w 0xac414388290fd6 0x4c35d40318062 0xc209ac017001a 0x18e408040318002)) (q (w 0x38c03983d1020a 0x13b2018c7eb0062 0x14340dc41ef875e 0x135426b88608563) (w 0x10663de8c46875f 0x13b632b86d51135 0xfd23a0c6391595 0x146c55547eb93ba)))))) (q (q (q (q (q (w 0x89e0b38226910f 0x2a6a44dc58f02b5 0x11f44dd4949881e 0x20e6165883892a7) (w 0xefa4c3c3d71645 0xb2459543bf8082 0x26ee2c78c64934f 0x221a280c4e90a01)) (q (w 0x16cc176488789d6 0x6160c281da85db 0xd820edc16f0a95 0x9cc4fe4361971e) (w 0x277606e8c208a97 0x25ea4fec58f0625 0x170c158497b80e6 0xa0614085dd0bbe))) (q (q (w 0x196c37f84c903b5 0x19dc33e8213130a 0x261432d81da8563 0x2a6e02d8b4c94d7) (w 0x269e28f8519134d 0x2a8e1dc83ad0019 0xcca555c8d1097d 0x15d450040338066)) (q (w 0x2c0a55dc0e317de 0x1eb255cc1811572 0x1e5a560c78f0176 0x1fac5764a5f94be) (w 0x1eea3f5c46301d6 0x6e2561c79d0176 0x2b4e2c9827f169e 0x177256ec0170fa1)))) (q (q (q (w 0xb62576c5830afa 0xb660b78967117e 0x1cc57ac83f0205 0x23061be88c09647) (w 0x7160e281bd0aad 0x19a2594c06d0ed9 0x2742595c26904de 0x1afa5a6c29f02f6)) (q (w 0x30c30646bf8cd6 0x83a595cb2b0162 0x259c5174b4f8426 0x30e06185bc972b) (w 0x11625d3c1811005 0x6045774459884e 0x3ac5d34aef8426 0x2ef60718aee974f))) (q (q (w 0x21825f7c0e30df5 0xd0a5fac78300de 0x22ec02c4c0d87ae 0x23cc5174c0f8512) (w 0x2fe4381865f0c3a 0x604109816f0982 0x23ce6378a2e8983 0x84c2608a55041d)) (q (w 0x9242b98aaa94ab 0x280655d85771402 0x92c555c8d1162d 0x28944db82970a2e) (w 0x11bc6134c1d8302 0x2b8e0c08ae29843 0x31760b882e10965 0x280261bc2ad186d))))) (q (q (q (q (w 0x317e0c08a0181c6 0x31960c082f11401 0x1d2a636c3ad0941 0x1d2e2df890f181e) (w 0x2b5a487c2a11571 0x6042354ab988f2 0x5bc5c7846b8cbe 0x303e0f0894e95af)) (q (w 0xfca0f7c4d703dd 0x319a1f9c2c90596 0x60443d4c67850e 0x27264e487e898df) (w 0x210a639c5191845 0x2092035c06b05c2 0x652170c3f301ce 0x19c58a43f382e2))) (q (q (w 0x2c56033861a904b 0x224a63bc027095d 0x2b9c56948938402 0x2d1c39d4ae784fe) (w 0x21616e8084968f 0x31e623a840f0809 0xb74406857712ed 0x266c2cc497782de)) (q (w 0x1f616e807c9337 0x3f263dc57f0809 0x26941f24c7f826e 0x321606080fc9907) (w 0x1dfa643c4d90995 0x13ec2a9477f82f6 0x8a44cc85d28aa7 0x229a114c273018e)))) (q (q (q (w 0x2ace3f080311566 0x28c12e812f0235 0x4b401b412f827e 0xb440d681d3039e) (w 0x97c2898329065a 0x4fc09785df080a 0x6d408d40378146 0x206201bc0a3006e)) (q (w 0x28743ea811b81b6 0x17043cc8959029e 0x4b6018814b0862 0x12841e18037080d) (w 0x4b41ee842f029e 0xde218814b0692 0x3d2096c25f0629 0x10bc08a825f0146))) (q (q (w 0x52c3cc80a387ba 0x52c051412f8062 0x1bc16e884e8147 0x4bc051877910aa) (w 0xf244ac814f1752 0x10c425083910b82 0xf32097c0370062 0xd3c01b812f02a2)) (q (w 0xde21884a10692 0x17742b082bd0b5d 0x1704218858f0bb2 0x17742ec81d10a26) (w 0xd2405188710b1e 0xc421884a10b82 0xa242ef4037806e 0x2072097c50d0147)))))))) (q (q (q (q (q (q (q (w 0xc4438413f8062 0x7461818404836b 0x31b20e9c2bd0bbd 0xb743fe425d88e6) (w 0xcb616e8b9a8653 0x159a1a4c06f15e9 0x103c0e843cd8712 0x1e3457a41d188e6)) (q (w 0x158601887f6885f 0x134a3fec031116d 0x2742427c4050b12 0x16242024c05980a) (w 0xe04009831498db 0x322623680368703 0x31ca427c517109d 0x11dc07a4c8b81a2))) (q (q (w 0x103c49b8405191b 0x1f441508a72991f 0x3d2648c6e708ee 0x32442058c938296) (w 0x10ac64786e3081e 0x325664684089923 0x103c6448283080a 0x2c6e0278b1a992f)) (q (w 0x3266238801308e6 0x103c6448283192e 0xd5c64988fc992f 0x13c44164c938022) (w 0xb4a278c8a90f52 0x324c1418c971932 0x2652649c40f1912 0x260c3c882a102de)))) (q (q (q (w 0x26560a78ba91032 0x325e09882d90d09 0x32663d287e11052 0x300c2788ba9132a) (w 0x22c13382bd050e 0x344025833305ae 0x53c0a583b9086e 0xc7a278c309081e)) (q (w 0x163c51d84090b0a 0x103c0a584371932 0x2564184814f1752 0x10dc20783091622) (w 0x2c444ad85d8863f 0x2bd43ae879092b7 0x2ea42bf85dd04ce 0xc7c2ca84dd126e))) (q (q (w 0x142c5888959029e 0xdbc199805b04c2 0xee4207843712b6 0x5bc540431f8612) (w 0x1e1c50e8201148e 0xc7c45287a9105a 0xdbc285833300b6 0x2c444ac895b09f2)) (q (w 0xee421b830909e2 0xc7e207814f02a2 0x298c46281c30101 0x1a1434589670ca2) (w 0x2e9438e82130262 0x640ae80db0542 0x1a6c36187d10e56 0x33c18f83470dce))))) (q (q (q (q (w 0x52c0a8814f088a 0xd6421b83b90942 0x20620780411926 0x3d218fc017001a) (w 0x194604084f1800e 0x132a18bc403062d 0x13d2201c53b061a 0x7407e44f584e6)) (q (w 0xbec500475d8202 0x11d45124787830e 0x40c01c86b6926f 0x1d6a4cacbb701fa) (w 0x13ec252808d0a32 0x89e13882268eb7 0xf9401c80211071 0x280607e810307d6))) (q (q (w 0x101250ec58b0809 0x2c3a540c2d105a6 0x15cc6144b0f873e 0x58c2674c9392ee) (w 0x1fdc1838c9982be 0x120c23e87f09937 0x1582048c091193b 0x1a843324c9f9806)) (q (w 0x26fc4ab81bd05fa 0x85430b495797f2 0x26fe17e88390d3e 0x5ac5fc81c10329) (w 0x1cf445f87470cbe 0x92410b861697f3 0x26fc29581a30e32 0x1d1c346873b0002)))) (q (q (q (w 0xf404d89b49943 0x1e8462d824b048a 0x197c3468181030a 0x58c0af84d28137) (w 0x57c0088028936b 0x1b5c233402982c6 0x1b5e23a89b682bf 0x253a651c2ef0639)) (q (w 0x2d43ee4ca586f6 0x329e1ea83e48fbb 0x1d1c39d898508d5 0x1fda655c59d1953) (w 0x164c4e44cad8002 0x2b5a657c7e9050e 0x1cf439d88bf130a 0x42a56bc59d0e8e))) (q (q (w 0x2f42085c3a3010a 0x235c4cf4bd18746 0x204c133848f0dda 0x16441268caf1392) (w 0x2f4440783a30fd2 0x2416482848e933f 0x267c1d182dd0182 0xa6c043499f8f1e)) (q (w 0x27260608c92810f 0x34c353871d125a 0x44005801516c6 0x4400a800b0dce) (w 0x2f464cf83a3089e 0x1c942ab8193064d 0x21445c84fb0d4e 0x258a45cc2dd0746)))))) (q (q (q (q (q (w 0x2d4c3e886e701b6 0x1584008800b002a 0x204c4dd828b0032 0x151c5e888151172) (w 0x2c00a82dd0356 0x7460a41ab8022 0x286c5fb83d505b6 0x2f3445f88050fda)) (q (w 0x267c234873d125a 0x28441938a5b007a 0x6ac425859f0e8a 0x44005801505ba) (w 0x13642d741ab8746 0x165c14a873a85b7 0x2b040d287e8852b 0x5740b080a90182))) (q (q (w 0x1fb43c282fc834b 0x29dc25d42fd900a 0x164c3f444bb897a 0x1c720d2c0c1034a) (w 0xc40d280d30ab6 0x1e3c008800b002a 0x4400a800b1096 0x1e3c00080d2834b)) (q (w 0x4400a800b1096 0x15863c780c10fd2 0x45e2cd81170e79 0x204c2b0878589f6) (w 0x54005884b034a 0xa140f941a58022 0x2f405b87e90f5a 0x8ca2b0c1610152)))) (q (q (q (w 0x5740b0859113f6 0x1ffc02686e08fdb 0x9ac07f871101c6 0x1ce431c870704e2) (w 0x1fcc0d28163148e 0x54008800b0356 0x1d6432088248e23 0x9342c887ed0226)) (q (w 0x19c2b087110fd2 0x15b43d94113834a 0x22fc34185bc8ac3 0x2c52341c17312ce) (w 0x1a0e05e86830c72 0x1fa4388c24d195d 0x69408988130d06 0x1a0e11087108227))) (q (q (w 0x13ec4094711834a 0x44e08987110f67 0x6040718c9b0ffd 0x196c31f819701fe) (w 0x84c2de867d0cfe 0x1c460338173017a 0x16f4402c9a3032d 0x136437182130302)) (q (w 0x2f40b980670e22 0x2c00a81130e3a 0x6940d587f30022 0x19dc535867c8227) (w 0xc464d45bd8426 0x16f451e471189b2 0x1c7438886e302de 0x4400580150d06))))) (q (q (q (q (w 0x3041e881908d07 0x13043ff84d91936 0x2a450788e48323 0x93406982370fda) (w 0x1c460ae81610b22 0x1ecc38881910e39 0x2c00a86831026 0x6940d587f30022)) (q (w 0x22c2089c78f0226 0x440b18c9b0cf2 0x6cc48f88128323 0x10543c781910dc6) (w 0x1fec126871d02de 0x54008800b0226 0x28f403388048323 0x6cc0c088130d06))) (q (q (w 0x5bc0c884d90dc6 0x2c3c7824d0e3a 0x204a0c8c0150022 0x13643718c9f0366) (w 0x1fec20a81910b5e 0x4400580150226 0x1fa42c88850834b 0x44c3fd8191034a)) (q (w 0x1fdc17883288323 0x137c03985af0822 0x1aec25b878f094a 0x696008800b002a) (w 0xa601484110b5d 0x27e405482370fd1 0x1b3431c86ff01fe 0x5740b08a1b13aa)))) (q (q (q (w 0xf44071807305ba 0x10442d086e70fee 0x1fec64f881309f6 0x2c0c886bb0226) (w 0x1eb20d5c0150022 0x27e437f822d029e 0x16ac2c8871d02de 0x1ffc16e80290356)) (q (w 0x64435d8547034a 0x1fec64f881309f6 0x4400580150226 0x27244b78a3c8053) (w 0x1c7437381a582de 0x64435d8029049a 0xa6008800b002a 0x2bd403681510e55))) (q (q (w 0xa442581130ff6 0x2ec00880150016 0x4400a800b0032 0xc1c64740298f1e) (w 0x44c0a787fa8323 0x104420240298052 0x5e426986e28227 0x2c9412585170a32)) (q (w 0xb4416a840d01a2 0x28fa0d5c02905a6 0x2c6459642f1888a 0x2bc05f860c8653) (w 0x1d2444f82088b43 0x1994639818100e6 0xe8c60585510382 0x1d1450887470cbe))))))) (q (q (q (q (w 0x14642cb87430e52 0x1a0e645840c8cf3 0x1a6c33c8c1308ee 0xd3416982d1058a) (w 0x1b9c014834706a6 0xa843e8829f0536 0x132c0f885428cf3 0x69435d41f1899e)) (q (w 0x1132265c2d5009a 0x5bc2ad88930172 0x212c2cc87470cbe 0x132c15087d10dce) (w 0x28ec55344cb8dce 0x150e1f68591049a 0x1c74388c3ed01a5 0x13923a4c6e70996))) (q (q (w 0x150c3a48c130322 0x151c0f884cb0e3a 0xd3416982d105aa 0x1794014834706a6) (w 0x164426e44cb8dce 0x212c64884e28a87 0xb442a3854307f6 0xfee265802905a6)) (q (w 0x138e64886790d75 0x1b8c01482d305a2 0x27c439b45438996 0xd4c1a683fb0a86) (w 0x1b9a1fdc029068e 0xfec2a1cc130e22 0xa41a98347069a 0x106c18c84ba87f7)))) (q (q (q (w 0x111446a8a810d42 0x1a6c0148a5106a2 0x1b8c28c83ed058a 0x255a20dc48d0996) (w 0x8ac1f38c29095a 0x106c2b8856f04ae 0x2c3c06087a1008e 0x1ca42528ae1163a)) (q (w 0x24b445f898511f2 0x1cf439d87430c3a 0x1a6c2ca85970e8e 0x1b8c28c86e707da) (w 0x11e1fd871d0996 0x95e35a86a10975 0xe5c1d1839f07a6 0x29345ea8a49130a))) (q (w 0x16cc06084a509f6 0x11c39b858f0d82 0xd341a982c50d36 0x1b9c1f68029068e) (w 0x1c7426586e30a32 0x4787f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991319),(1,1842008535035191302),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(17,162730942308357),(20,1335409),(21,140204712566808),(23,8560262142083443769477),(24,2072663),(25,66801121464007341129244808),(26,4686035998004511760409),(27,1139534415682822360),(31,10551960982613777399815),(32,67),(35,4969722711242288705275979610464319),(36,1860096054423994406),(38,1121523315976626377),(39,999917878961578119),(41,1035941177416278159),(44,9408979020801499439266),(53,1477242806694649861),(56,1477242805083996177),(60,4683326650489069007793946632492502229574647825),(62,23891632201),(63,1477234008990973969),(64,76776124611458376775385220),(65,1878102211830980676),(66,229256563925065),(67,210015244632123),(69,139101979844796),(70,14093884498193834369118),(72,631422266339539869743703294004),(73,1396143374825938969),(74,76473561164705936614850716),(75,12618144956902162350105),(77,589428544549207645122482391726453407735812),(78,8121073767),(80,9408965509455546138830),(81,139104060407981),(82,9408924972659309617328),(83,968373436358566035),(85,23623114831),(97,1387137825643929605),(101,229255422951492),(105,99512312578073),(107,131952066560028),(112,72846304040972138493558980),(115,188022797295635),(125,1481698022776799240),(130,27985068105),(131,2150128559605231334346751075393563),(132,391842307189686292),(133,563012082338611273),(134,56629412528136),(135,109961833676816),(137,9187491980683735875782),(138,999919528296767638),(139,68727597793300),(140,1121530463808848073),(141,66522534060052),(142,1121530462063894712),(144,13577312605486631493677),(150,569519521424225367597751271623),(151,139104395952301),(152,1396185707030241305),(153,1121523315305422983),(154,981897982156275784),(156,262463237744553761983627837444),(157,2271904729128194831414527776571396),(158,9150287688077404217352),(159,139102583685172),(170,4169401049956065902600),(171,139104395829405),(172,1148557009912430780),(173,1148557009576632508),(175,2150173131189928875084353894891550),(187,11544076420),(190,402911936794601760948778519102306039939076),(193,1135026966690889852),(194,1612459097813557295),(196,571978045477560328),(197,15436406918),(200,69823768085967386233159814),(208,1148554810352263394),(209,1612345298024325127),(210,4899381273),(211,314474250589888147270739992604),(213,520002968743257928020411708204521058345022),(215,1603350194404778037),(217,68727060881461),(218,139104865665144),(219,1585336894333050960),(220,102266259734690),(226,1657386790648389669),(228,12101501001654058819601),(229,20669964308),(230,9002839869819446468756),(232,1013428127752904905),(233,139104060407993),(234,110629920931010478137262126),(236,1148550412103983266),(237,13209201878894146633732),(238,38085074311364760010285086),(239,170427658133519),(241,163286000394293),(243,128452426897000134244352014),(244,1121523314164293729),(245,8892402629995650343087),(246,1603350193397932105),(247,1085494517682479280),(248,76775645027646455489872070),(249,1121499673456427156),(252,1783483730447704081),(254,1387177408666705956),(257,262463237744553761984097738756),(258,139102986371253),(260,1787965337627713540),(261,132503634845858),(263,169328817643570),(266,1860040527677186086),(271,102266662445202),(273,38388006918203397829607477),(275,1387177408264028205),(276,4612235516959112183837),(278,15643401961846073491485),(280,846777897163456660),(285,1720444885033271358),(287,153936527040534),(297,170428396429350),(298,1720444884831576111),(299,487302628465916385529978100308545297252418),(300,1270082716897075218),(301,76473782561661418252648610),(302,8302025743849005637833),(303,999917878962176135),(304,8744801644813093511366),(305,12618969113984703447062),(310,208915598368797),(316,9335169517714511872120),(317,1148550411768438946),(319,1139514621721690274),(320,76473561187221733714968733),(321,65894390187793823386845316),(327,9408979020801566482594),(328,69823657410009289765077124),(329,1697926884815781926),(330,69827109462119),(337,14462814841979846115358),(338,105014904504479),(340,196819964190790),(343,9408924967159402348703),(344,169881459507253),(345,153933305774099),(348,11678310551),(349,27716862055),(354,80273342496835),(355,32039854985041848588976134),(358,6912925769),(359,887298196832829572),(360,896305396087570564),(361,950348591616016516),(362,124804368744580),(364,1878140147598794772),(365,1121523315305423032),(368,15090976935049859096580),(371,13423386756),(372,13691822212),(374,572025878461734985),(376,193529013477473),(377,10536878110),(380,27986337860),(382,403595656811166602008797437958),(383,12027736546106405347334),(384,12027736550504854511622),(389,999919528296767623),(393,1121530463137833161),(394,1035941177416278150),(395,8486479664990051819654),(399,628950012817080541043446350025),(400,314468809833471633322033012780),(404,123323420617485105863606303),(405,170427859386390),(406,195720318345289),(407,2150170653798360943369593620054020),(410,136905573990581),(411,9408924972109419585698),(412,69825901010992),(413,72846340893919642593140872),(416,10536337424),(417,15053020595190753755202),(419,923326993851793540),(420,544975688764129297),(421,421971238626495623837598853285390089117700),(422,932334193106534532),(424,14093884496543895789647),(425,986377388634980484),(426,14130777969297078075414),(427,119860593524899),(432,7220817622970876512676089870794788),(434,15827792847988184350732),(435,572025879401341022),(438,1860055372158091323),(448,8486484173537817460935),(449,572025879535558750),(451,1148554810352263352),(464,9261364504478491115668),(469,13209472098723770982449),(471,1085495618804056136),(472,4685981958111276752918),(474,1121514518205628597),(477,8892393620597171101872),(479,21761550277852453192908804),(482,1531261260795387941),(485,1261021641035636744),(486,8892393607403165769904),(493,5132053817309384844316887846715554),(496,1396149972701011993),(500,119860593524760),(504,37480611392548597035008028),(505,162730942447621),(509,532368926173103904626326773823),(510,563017030879035465),(511,2793753),(512,279244069295800328),(513,9408884439714182652111),(524,6912720949),(527,136350113136656),(529,1878030185027371028),(530,75262421483539303261339700),(531,1148557008704086178),(533,2547833),(534,67628085788694),(535,900799098431676436),(549,24025817167),(550,10670538768),(556,9408979022454189777058),(559,123707138146334),(564,1477232909882040388),(565,1950255458347180085),(568,1013429776953188487),(575,1080973871396036632),(580,9408956492908697215096),(581,1715933587817988199),(590,68725315641373),(597,1531278304634773524),(605,886463599641378489965073776712),(608,7248601141),(609,1076488417469587590),(610,66523675017252),(611,1751936540138848260),(612,23891558405),(613,571993283299702797771083751487),(614,8892375605650314879142),(616,8781695141207319584934),(625,2509126512566498278475906859104798366130561087),(627,193520556679241),(630,1873545279245156359),(631,47830433710100),(632,86871553228933),(633,139104060448925),(634,1387177408263856153),(635,1612356293946564646),(640,309519165997544756919495245870),(644,13429788193594314162220),(649,131957301805228),(650,1396185706023608345),(660,13503521126143398363182),(661,13503584177088541343790),(662,7464832944337904382840132078010414),(671,1144046262788341966),(672,1080995317645164718),(673,4543799558062466382442566366838916),(674,1144045712428351662),(676,4686036006804564664340),(677,229256563433501),(678,15385733114483678085188),(679,9408974517205159870566),(681,1657393389933281328),(685,8120606740),(687,140204712779966),(688,233654476177444),(690,1472713365590810630),(700,1130525566757953671),(704,1720444885033271327),(720,1823994134646661126),(733,1860038328989302809),(734,169881459138564),(739,1148555905367113890),(743,1711437685778645052),(751,139104060407996),(752,169328817643540),(753,12618009843414641926169),(768,22079373332),(769,136905640345637),(770,1769950938648330244),(771,140203706007675),(772,7379508339545664528436),(773,1751958533056086060),(774,1823994134176776196),(775,1842008532686258180),(776,195720318181444),(777,210564866326636),(778,999917328870326343),(779,1769972931565568044),(780,103915996545052),(781,1261037034399662085),(782,3547445),(783,999917328869679127),(784,14352044320389790793794),(786,3350793),(789,1080983771162443888),(790,1788082988123414553),(791,1711554783766782029),(794,3350807),(797,3449113),(799,3514649),(800,3547417),(805,3547421),(806,208915598770267),(807,140204511314031),(808,628950012817067022544761184402),(809,3547423),(812,229256698241137),(813,3481897),(814,963840145017446425),(815,3547433),(816,14499618272979467206722),(817,14942340130748496445506),(818,1783483730447679532),(819,7969961829225025052831),(820,1819512527466643500),(821,1842030525603495980),(822,1878068121400131634),(823,18790686725),(824,98530627489892761056911366),(825,195719982514229),(826,2951807851951399550984),(829,140204713033918),(832,1715930835213123604),(833,549710364954037421884692111463),(835,572025878663118908),(838,3547447),(841,72846304000435343800713412),(842,3350845),(843,1819512526996881452),(844,38085074311364760144543774),(845,80273342496875),(846,208915598286893),(848,3252551),(852,508966136420270097),(853,508960085884698641),(854,2433305),(855,1860038328989499417),(856,1148538315999994054),(857,1945622115810689074),(858,14610298737421724516418),(859,12544263394565292081156),(860,391842307995107348),(861,900800198816596040),(862,13209454080476299665487),(863,277332120402588641210264829996),(864,1134987379439861884),(865,1143994578694602878),(866,9408961006405741690977),(868,69824827244575),(869,1477220814650114073),(871,9408924972109419585712),(873,56630687899670),(875,1148557009174143191),(877,2555846082063747991168796903096350),(879,1080944183911415920),(880,963850593599782998),(881,1035908187637710950),(882,572010484828651540),(883,80273342496792),(889,8120967262),(890,1008886589873487968),(893,153933305790481),(894,3449189),(895,3481957),(898,115465624213973144219402278),(900,3449191),(901,3481959),(904,118209647484953),(906,369339154808995848),(910,810728206269186100),(912,1333122116966621191),(915,136347495153680),(916,3481969),(917,657604719426961424),(918,13577375657530682368048),(919,1860053722890649650),(920,572025880273731615),(921,423386199231971335),(922,229252738285621),(923,1117012568181407864),(924,68727060529205),(927,1711437685778194461),(928,228700096462865),(933,9408979022452780269730),(935,1711436586065240109),(936,544968543817842708),(941,572025879736934494),(942,153933305790469),(946,226513421869150),(951,170431214927894),(953,170430141186055),(954,8855473082259450224692),(959,32038969451238373051219972),(962,68727597834260),(963,56630687506439),(966,13422952457),(969,6442696732),(970,572008835561537558),(976,1612345298024652847),(984,12027736547755672788998),(990,20871700533),(991,1878104411056021577),(996,1148557009375518910),(999,195718640377892),(1000,711649014467035166),(1006,1787965339506745350),(1011,8120844361),(1013,572004986935099423),(1015,115461677079162465094197310),(1016,981897982156111924),(1018,1657386791655301168),(1020,139102919237789),(1022,1139530566855147724),(1024,9335178535359395365021),(1025,1860038328989302806),(1027,195719646912557),(1028,1540278906014343187),(1030,3615868112362147184660),(1032,154487692648470),(1036,66522131382292),(1047,3800452665382795526166),(1048,1098981675722277045),(1050,229256563884068),(1052,3911083585281550499844),(1053,1891581670672023614),(1054,186921540362265),(1055,2302073),(1056,22817685581),(1057,12101573072442572177416),(1059,436893148883689497),(1060,5838675988),(1061,1116972980930379896),(1063,69823657410009292181127279),(1064,1121530462734983352),(1065,37385073246228),(1070,14093884498192559104071),(1078,68727597654076),(1085,15237582624166085640230),(1091,279808000370424893023302664236),(1097,1333127614524760081),(1099,1261021641035644935),(1101,1148557009912176828),(1110,12618036868861838114889),(1111,2892057),(1112,1044962122311188614),(1113,436900844458418198),(1114,188022797295638),(1115,981902380337037398),(1117,140200551743650),(1118,1720444882952806462),(1119,3416421),(1120,2251609936497299083896645445173292),(1121,3579060201952221798408),(1122,169328817643545),(1123,9408812373322977894598),(1124,3383639),(1125,31133455808773400576704534),(1126,13209264929290070573078),(1127,3383607),(1128,2941239),(1129,34088417435670),(1130,119688342092277903713206338),(1131,3416445),(1132,563017030140936252),(1133,4612235516962065334352),(1134,563017030879158366),(1135,563017030140936269),(1136,66525353000985),(1137,421971238626495623837598853285389619216388),(1139,14093884498193834369086),(1140,140203706269907),(1141,193522570108959),(1142,423386195406536724),(1143,14094708658023879139353),(1144,69277554475032),(1145,238718269719232532),(1146,170428463489046),(1147,22817726484),(1148,3383679),(1149,3137917),(1150,1013428127551529110),(1151,4612235519711582486576),(1152,4612235519711716933712),(1153,11363464594523139842073),(1154,436900846270709780),(1155,138553565610014),(1156,138546787385374),(1157,977347096280104984),(1158,572025880273862718),(1159,572019281995489302),(1160,51682885156884),(1161,136347495694366),(1162,2531613),(1163,68727060709449),(1164,140204712886453),(1165,436900846740586518),(1166,1589840495638331486),(1167,139104932921560),(1168,1121530463137759433),(1169,3449141),(1170,140204511576223),(1171,2941237),(1172,2548021),(1173,227056332455986),(1174,3416405),(1175,1720444884026376243),(1176,18135842874291025357209612),(1177,109963242938420),(1178,3514721),(1179,1148557008301646014),(1180,139104932790456),(1181,3449173),(1182,3025572305850322812940),(1183,115465033918161135642271766),(1184,1148557009576886460),(1185,9408924972109151125670),(1186,1121528812863561912),(1187,169328347742228),(1188,1040455223679312073),(1189,136905640345652),(1190,196819494158374),(1191,262470492037476332793191841836),(1192,9002983995453285007432),(1193,1148538315932745878),(1194,15053002578593220976646),(1196,139104999932085),(1197,76473265944738765915865238),(1198,37385073229832),(1199,2531449),(1200,66524010545172),(1201,37385341706262),(1202,68723503685652),(1203,3416373),(1204,1139543211641512124),(1205,13209264933140576059430),(1206,1265544484197122068),(1207,2793781),(1208,5838905369),(1209,3025572302003441532948),(1210,59380205240388),(1211,53880969142292),(1212,508963387439456264),(1213,1261055729318699028),(1214,3514709),(1215,4503229787095005882048728666259588),(1216,3449209),(1217,15099740184),(1218,3383655),(1219,1540281106178498585),(1220,8560262142083645120710),(1221,14093884498193632993367),(1222,9335065933273479381197),(1223,195719646969909),(1224,2793593),(1225,169878707675158),(1226,12545047036297509806100),(1227,5071218968805295596035046741524614),(1228,3121461),(1229,3121273),(1230,4612235486722340978717),(1232,169328817643556),(1233,2531625),(1234,1387154318989631508),(1235,314470926228392185669124931588),(1236,2271904730338006202848682145497134),(1237,3449175),(1238,3137879),(1239,3449161),(1240,3579091732649990455304),(1241,6442696728),(1242,130857387475107),(1243,140204713033950),(1244,4686022485557972975654),(1246,66522131382280),(1247,37726193086504432315337819394920136628416561594372),(1248,11678310534),(1249,170430141087763),(1250,229256563998780),(1251,563017030140821564),(1253,1540300898059345990),(1254,1535771458297954312),(1255,1139531116677685405),(1256,170428463489062),(1257,572024229395677246),(1258,27985281092),(1259,195719647010852),(1260,193521630584905),(1261,3514711),(1262,436896998113927193),(1263,162731278073894),(1264,68727060635701),(1265,208915733127276),(1266,186923621056532),(1267,186922480082973),(1268,10536337432),(1269,1139534415346991285),(1270,1711436586065436741),(1271,1333105625097601049),(1272,16712007861),(1273,195719982555189),(1274,4686035998005317124127),(1275,162731277991944),(1276,195720318058549),(1278,1139547610426384585),(1279,23019135070),(1280,102769025321349203754164244),(1281,53332622852116),(1282,2531609),(1283,9408979020254428250318),(1284,2150175607069896720337864199553028),(1285,3468379744108309430294),(1286,1085498367650930864),(1288,3514697),(1289,1333105625097617433),(1290,187468410421256),(1291,1585329197751713809),(1292,572010484829143110),(1293,22817685577),(1294,999917878962077875),(1295,98966583017502),(1296,68723503702036),(1297,1787965337157812228),(1298,140204712902846),(1299,139651399532613),(1300,67103352927916547201744948),(1301,2951807853053796843528),(1302,208915598884977),(1303,169328347856916),(1304,22817431572),(1305,103915996954786),(1306,2951807851951802228744),(1307,9408852905719624155286),(1308,69827377897575),(1309,1121530462735098040),(1310,169328347742233),(1312,13135613107720949243972),(1313,14093884491595489370191),(1314,140204511600799),(1315,229255422582804),(1316,563017030879035412),(1317,15237474527328594370598),(1318,226507784814612),(1319,68726724911124),(1320,14093884496544566927454),(1321,229256563556412),(1322,11364333897566137409589),(1323,66527701671956),(1324,544979540276461636),(1325,180325276262470),(1326,45081654640660),(1327,109961632350229),(1328,1932057985513848840),(1329,1387137825643986969),(1330,69822545387545),(1331,3481929),(1332,114854742080441801516089381),(1334,1878104411056021572),(1335,18858262548),(1336,8265118736104328798233),(1337,1396172513494687769),(1338,767606847874518218509843103762),(1340,23624147041),(1341,963849490866053129),(1342,18790686727),(1343,210015244501051),(1344,67103352950414751847989380),(1345,9298163434072474353694),(1346,68723033915421),(1347,1616862093402554430),(1348,3025572288807624163336),(1349,1121520016703291573),(1350,3121509),(1351,8302007728900404797638),(1352,1013430327178879174),(1353,1013428127752831126),(1354,6287861445940965769256792995545094),(1355,15976740411108122673190),(1356,75264671878220008560730134),(1357,8560262142083442728969),(1358,1950072384023330824),(1359,369308914816286728),(1360,68727597834276),(1361,1013429776953188485),(1362,8523395679382683590806),(1364,314470321470415540720478142508),(1365,20871757927),(1366,9187577554024458166456),(1367,34156213174254881468710950),(1368,1333091880531075089),(1369,1116979577530286167),(1370,563017030207643677),(1371,1783487581959700529),(1372,1148557008704381135),(1373,3800421137436423536665),(1374,196819494387782),(1375,1121528813870317752),(1377,126454307012629),(1378,1044962122310148135),(1379,68727665008700),(1380,69827377963068),(1381,153933305774097),(1382,1400633229484130312),(1383,208915598770227),(1384,1148555360108077246),(1385,9335043392732535292066),(1386,572025880273731646),(1387,8121016373),(1388,140203706310846),(1389,9408911461310067622054),(1390,65894058146376852752597022),(1391,9408852906269715513494),(1392,196819964190758),(1393,196819494297673),(1394,12027628456416746201094),(1395,9335043392732535234722),(1396,131951059410968),(1397,180324806475784),(1398,139103456428220),(1399,66527366127638),(1400,10470203527),(1401,1396163717401845785),(1402,66522131365896),(1403,1720444885033402430),(1404,1121528813467541688),(1405,9408924967160610390178),(1406,163279154626568),(1407,138551887888453),(1408,572024230268117086),(1409,196821105123431),(1410,32038784983802034472189980),(1411,186922479886361),(1412,123314603042287727034376258),(1413,70126220906306276918108296),(1414,34086941040660),(1415,1657386792662081613),(1416,1130522268155822230),(1417,114852565035825549130694684),(1419,24025874535),(1420,193520556793887),(1421,4503229787095079687060865711923332),(1422,1612358493171146822),(1423,216193674512613384),(1424,202317723689008),(1425,66525352632340),(1426,14093884495994609451030),(1427,3023129),(1428,711647907975208969),(1429,262463237855265752723526688774),(1431,1720444885033402462),(1432,1148557007630352543),(1433,16711876789),(1434,1657393389933035568),(1435,170428463259667),(1436,1148550411030200482),(1437,2433145),(1438,77077913371529712034717846),(1439,186926976614468),(1440,193522570109019),(1441,34086941073433),(1442,1585407272540422241),(1443,1697926886695092286),(1444,153933708468243),(1445,1720545490481061935),(1446,170432825565231),(1447,20670021685),(1448,229256563925028),(1449,140204712845471),(1450,153933708468232),(1451,24025817158),(1452,1396172512689307655),(1453,9408812373322977894601),(1454,74961665957369359581642902),(1455,170432557203494),(1456,180325276262408),(1457,180325276262425),(1458,76473782561672414241456300),(1459,193521630584909),(1460,421967749342159459622477478531062644752388),(1461,25502392427),(1462,1148550411634221218),(1463,8120967248),(1464,98966649946133),(1465,1148550411634589855),(1466,25503432811),(1467,27985420365),(1468,33853833920188962826453008),(1469,1585320400517718047),(1470,2271892346101135253292025345753104),(1471,170437120507942),(1472,22817759305),(1473,15089733905814147612676),(1474,963857187447447575),(1475,8523395679932775022793),(1476,13429788193594314162225),(1477,1396143375564062729),(1478,1130525566690705558),(1479,23891632164),(1480,123157382692885),(1481,1396143375564267558),(1482,229251731570708),(1483,131953475846165),(1484,9408924972660920287408),(1485,195720318345284),(1486,77077802650529023699435670),(1487,140204713017525),(1488,1130525566757953686),(1489,3448953),(1490,1139531664151838868),(1491,1860043277261791263),(1492,12080873493),(1493,1148550411634589886),(1494,8781695141208057897161),(1495,9408924972110828986569),(1496,1477224663142154265),(1497,14094897809210108289103),(1498,1139543212782035076),(1499,22817218565),(1500,140202632265839),(1501,1603350194404491300),(1502,544992185599565849),(1503,631416522428858316608166658086),(1504,1148555358832812231),(1505,66523675000840),(1506,999917878962077719),(1507,972895723387936791),(1508,27985059917),(1509,1076486768202145926),(1510,22817759300),(1511,162734633418760),(1513,25300836446),(1514,4686036006805302992976),(1515,235850747641876),(1516,981897982155915292),(1517,77078245421930237054738566),(1518,14093884491596093440062),(1519,235853767778391),(1520,4612122919274128310294),(1521,1842008533156143110),(1522,9187550532977523703905),(1523,186921875906585),(1524,186922480082969),(1525,25300926532),(1526,307042983687519092713074475045),(1527,153937466564625),(1528,12101573059248096747537),(1529,8892393620598513279152),(1530,9150485859658302169097),(1531,22817611796),(1532,207264854417446),(1533,53332421566486),(1534,186923352809492),(1535,1860034480363323417),(1536,14093884496544566591535),(1537,1139547610023649464),(1538,207262103019558),(1539,40136738054169),(1540,238045945315348),(1541,13577312605487772540976),(1542,123314344702294604793872450),(1543,2251609936497372893390938084573223),(1544,69825498636313),(1545,1008926177124515936),(1547,1139532215585316888),(1548,12618144951404268347417),(1549,15238406781248626540566),(1550,1148557008099401750),(1551,369328158350393373),(1552,9408965510005369086171),(1553,66527836299286),(1554,8892344075504718635209),(1555,1148555360108077278),(1556,186922480246804),(1557,27985068109),(1558,8120844356),(1559,8781690634857772073094),(1560,262463237744585288282276012038),(1561,136349911810069),(1562,162731278073864),(1563,140203907473567),(1564,228703787884614),(1565,139648446742549),(1566,572025878663061577),(1567,2924853),(1568,1396149972902338585),(1569,1400686560898859058),(1570,123155772080149),(1571,170431215026229),(1572,519972560624343503778511660765192823193644),(1573,86871887822869),(1574,1121530463808970968),(1575,8120606745),(1576,32947139568993738032529436),(1577,544992183921664025),(1578,1261037034399776776),(1579,9187528014429161201878),(1580,1044962120431878243),(1581,162734633517064),(1582,195719647010821),(1583,56630687875097),(1584,188022998622239),(1585,59380205240393),(1586,56630687899673),(1587,139100904914972),(1588,1657386792527716400),(1589,235303877951596),(1590,1022439175701061830),(1591,1860056472676524126),(1592,193521630584849),(1593,572023680713678870),(1594,13577312605487772336145),(1595,1603340847548768261),(1596,9408852905719624179910),(1597,1103503968993730758),(1598,69825901010964),(1599,10330604557878645956628),(1600,15100968981),(1601,1531393202123612180),(1602,153935184863254),(1603,9187550532427432140998),(1604,1139534415481471191),(1606,8302039254093836468358),(1610,557140423262826468505516392582),(1611,76472675230004019317645332),(1612,127558852591779),(1613,1044962120633180246),(1614,9408843898519966613556),(1616,155106782919362122704406676838812058020821978143463752803478192132),(1617,12101528027100852330564),(1618,2150170653798176453410861072367660),(1619,22817177619),(1620,207265056219189),(1621,66527567863861),(1622,14362632313),(1623,139100570279988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4408984111929 0x11c60983e785a6 0xa41a98347069a 0x106c271884a8837) (w 0xb4c16880471826 0xa41a38353069a 0x1a0a023c4cb0dc6 0x1b8c01482d305a2)) (q (w 0x90c639441b8996 0x1cec20d844510f6 0x106e26586e30b32 0x87c0d6827d16c9) (w 0x1b0452885b10b1a 0xb542a38445011a 0xfec26586e305a6 0x23e40148347008e))) (q (q (w 0x1034068876e808f 0xb4c16888cf008e 0x84c01484cb0dc6 0x1c12023c3fb0e3a) (w 0x1a24346870b0ece 0x35454a8a6284fb 0xb1434d824901be 0x1cc62a44e38426)) (q (w 0x34420986bb0cf3 0xb4c168840d1502 0x1a0c222827c8d07 0x18dc33b818109c6) (w 0x1b8c373829b008e 0x1cdc1fd871d0996 0xd1c1a9834d0836 0xa41f340478052)))) (q (q (q (w 0x163c4cb893884fb 0x145c36085b109a6 0x17c411d85ef0dc6 0xb4c16882d517ba) (w 0x84c38e43e78052 0x28b21fdc24d048e 0x24e4360841b8b66 0x1d7c34688d707f6)) (q (w 0x102406883e70ece 0xa402382d305a2 0xd3413e854287cf 0xfee0148353068e) (w 0x24b447c88bd1851 0xe8c24786ed0dd6 0x1aec1fd871d0182 0x11c1f384130dce))) (q (q (w 0xd1c1a6827d1826 0x2f621f3c02906a6 0x2a405d8235050a 0x2ec54e86f687f7) (w 0x1cac00c8c7100de 0x34400cc149028e 0xd4c1a3834d1826 0x104c37386bb0052)) (q (w 0x115c2068a810fa2 0x9f460983e7088a 0xd4c1a682d305a2 0x6aa13ec029068e) (w 0x1d1c3468047088a 0x6ae13e884b0b36 0x145c26981790525 0x6ac5ee85f10dc6))))) (q (q (q (q (w 0x11c16882d50b36 0x11e014827d1096 0x9f40d5c5971095 0x11e02387611302) (w 0x1a9c0a68bf10e55 0x1d2c220828b0a9a 0x1b0c08e86bb05ba 0xa41a38353008e)) (q (w 0x10340a380f484fb 0x42c423844517b2 0xb4416e827d0d82 0x1aec1d1848d05a6) (w 0xd1c1a9834d023a 0x1694204427d8052 0x121c2a080f51162 0x6c415385fb0bf2))) (q (q (w 0x163413e824d043e 0xb4c16882d50a8e 0x11c3618029069a 0x1f4406d88b28363) (w 0x1aea10fc445090e 0x1a0c2098639010a 0x93438e821f080a 0x1b0401482d305a2)) (q (w 0x11c36181b10b7e 0x34400c80f484fb 0xa416982d1081a 0x36c1fd8c088033) (w 0x123c3e8871d0dee 0x642228487043e 0xa41a38353069a 0x1aec1d180470d86)))) (q (q (q (w 0x6c42c3827d023a 0x17ec15680f48033 0x164438e821f081a 0xb4c16880190af6) (w 0x6601480470d86 0xfa20d8c4750225 0xb440d88c130032 0xd1c1a9834d05a6)) (q (w 0x6602386c30052 0x11d46098bd30356 0xd1c1a9834d088a 0x6ae02386c30052) (w 0x3d210fc2dd13a9 0x13ec360827d96a6 0x103463c86bb043e 0xa416982d10356))) (q (q (w 0x1c7210fc0470d86 0x45c2ea822501a6 0x9f436084fb16a2 0xfb4373821f1826) (w 0x10341a38353069a 0xa416982d10356 0x1cf446b80470d86 0x212c2ce80191096)) (q (w 0x136445840198032 0x6400088b6808f 0xa41a98347069a 0x87e3fe86c08357) (w 0xf9452485610d99 0xea4100855684fb 0xb4e27d8a56854f 0x60437184d9099d)))))) (q (q (q (q (q (w 0x221a1f3c2d502f2 0x12bc0b58b1705c6 0x1a2445f88350e16 0xfee27d82c50d0a) (w 0x22dc12480e307d1 0xd4c09a83e70032 0xa41688347069a 0x15b42da85b707f6)) (q (w 0x1cdc02386e30ae2 0xd341a981350356 0xb5401482d1068e 0xdb41f7824887f7) (w 0x270c3068669042e 0x12c417d816b02e2 0x261437e851d097e 0x1d343a9848b0d1a))) (q (q (w 0xfec2528a2d0eb2 0x1a6c1f380470dc6 0x1cdc27d82d1058a 0x22dc16a81350356) (w 0xd4c1a3834d0032 0xd4c00c821f0052 0x4d60148347069a 0xf444bd83ff1851)) (q (w 0x13ec1e883fc8357 0x6445b87fd0d82 0xa41a98347069a 0x15b44ba421f826a) (w 0xf4427d82dd043e 0x1ff43608135116e 0xd341a383530032 0x21461c40198052)))) (q (q (q (w 0x11cc12f41358746 0xb56236825e843f 0xd1e2b7856d18c5 0x1cf21a9c0db0df5) (w 0xd1c2e643e78cb2 0x18ac006801887df 0xee4238801707f7 0x1364182898887ff)) (q (w 0x132e1398c1e860b 0xf8a267c4d50ad1 0x138e49688bf0f9e 0xcaa2a0cafd0335) (w 0xe3420545438302 0x1cc5e7438d8712 0x15861868a8e8a9b 0x26f22c6c4a51019))) (q (q (w 0x1dfa2d2c06301be 0x2b405e85f184d6 0x9244a389a1044e 0x2b6109868d0c3a) (w 0x18ae13a85030ba9 0x4522c6c16f0b19 0xc1c070411588da 0x104c26d891e81c3)) (q (w 0x18be3178b6e88db 0x3232cc44f0d0d 0xc12141c2830606 0x321c0f88345070a) (w 0x16ec56283f883e3 0x2c5a182c0e31192 0x23ec5164385950e 0x28b22c0c5b30b02))))) (q (q (q (q (w 0x15cc1fe46838916 0x28b43a986fd095e 0x15b406546878b66 0x13ec2a889010e4a) (w 0x270c1ec8c428197 0x10d43f845518432 0x2c344108ba90a76 0x1e444db80db183a)) (q (w 0x96c5a987cd052e 0x226c64e85bf0556 0x1fa445d8289027e 0x18da12dc94b1056) (w 0x2ea406d80fd0576 0x109c14587911042 0x1f3433d85170fd2 0x289464e889b1662))) (q (q (w 0x96e415813f04b6 0x136406d890f1041 0x20b44a585a70f22 0x11b4413841304b6) (w 0x16e452842899056 0x1a7c350866111aa 0x2d9c35e82568577 0x6045af838484af)) (q (w 0xe1658b870f0d1a 0x2da455b84ff155d 0x129412480d50412 0x2c5c387868d0302) (w 0x1a7e0b583608cf7 0xd445288449129e 0xa7c14d867b0ae2 0x1d8c2648b0f070a)))) (q (q (q (w 0x261438588bf0e46 0x1dd42528b170e0e 0x169c3c884d91042 0x20b44a58823102e) (w 0x11b4413841304b6 0xe1640d882b027e 0xe1440f828908bd 0xa2640d882b027e)) (q (w 0xa4407980f11501 0x1cc50a8be681e3 0x1e443d78ba90512 0x210c0328300870b) (w 0x25aa180c3a314b6 0x1f3233dc68d0e12 0x124435ec14708ae 0xe9403f8a670de2))) (q (q (w 0x96c416814d0ee2 0xa2418c8933070a 0x1b0e0a68770870b 0x1e440a581890f99) (w 0x1e44039825b105a 0x6041c2881f0512 0x1f341d38a3484b7 0x209c0a8814b0ee2)) (q (w 0x1cc18c8c4d1266 0x2074144894b0822 0x1e4412d88210062 0x96e4158385103e) (w 0x1e440a58b550f99 0x18e44968be68513 0x1cc0a787af0512 0x5443b842898f22))))))) (q (q (q (q (q (q (w 0x24ec5f34385874e 0x96c2d98a2d0ea6 0x209c0a787af0f22 0x15ec15b85aa8de3) (w 0x1c1623a85fd0bee 0x1c26626857d0341 0x1eba1d3c3a70ce9 0x1f3406e8a89029e)) (q (w 0x1cc16e857b148a 0x28aa38ec3d10f22 0xbac0a783851752 0x1c7440e84750226) (w 0x1c24413857f00e6 0x169a089c2dd0f22 0x136418381f10afa 0x1bc440d84150a8e))) (q (q (w 0x16cc27d868283e3 0x20842a3877504b6 0x15e426181b0870b 0x130e23a84110b0a) (w 0x130c341c2b70bf5 0x1c1423a85a70b56 0x97c5e544c38822 0x130c2bf811318f6)) (q (w 0x104438284751036 0x20845558a728227 0x291402682970f9a 0x1e442bd857d0bf6) (w 0x1044382851708ea 0x29cc3e644c38226 0x25e2378c297055a 0xbac0a8877100da)))) (q (q (q (w 0x1bc42fd85850362 0x208458b870f0d1a 0x130c08c8313104e 0x145c23a87910226) (w 0x206a089c4110e0a 0x209c26d81b18512 0x130e20885a7070a 0x2ea4382c07312b9)) (q (w 0x136c0a784251266 0x10963c8848d0a8e 0x168c2128385104d 0x2a6c07c44258986) (w 0x1a2c385863f097e 0x1f3428a80db0d12 0x2ea440d83c30296 0x604413814f0512))) (q (q (w 0x10442528425070a 0x117a144c7911042 0x20741e881810fd6 0xc8a144c8210512) (w 0x81c2a2438585ea 0x1b457a42078ac6 0x53c3c887711752 0x1b462d442582a2)) (q (w 0x16a42be8be48987 0xf44501454589aa 0xc1c58e88208ac7 0x1dd424545a985d6) (w 0x16a463d8aad1042 0x13ec209874d130a 0x22ea38ec25b104e 0x145c44385f90376))))) (q (q (q (q (w 0x1c965d485628e47 0x1e4439289dd143d 0x53c40f472587a2 0x1c942288a1e8e57) (w 0xf444ee47258e56 0x1c96392881c8e57 0x1dfa39bcad917c9 0x2c5c4104749842e)) (q (w 0x26142fc85170a5e 0x1bec2008637052e 0x1f343b880db00da 0x2c5a3a5c147029a) (w 0x233c4c286f10c9e 0x13545068c9c8c9f 0x1fa429786c516da 0x4623afc113103e))) (q (q (w 0x9c30641198826 0x12fc33481c905ea 0x15d410c81bd16f2 0x299c124854d0332) (w 0xa7446789850cb6 0x100431b863d0532 0x46440d8073047e 0x36c0c0874b0af6)) (q (w 0x20842a38823102e 0x207c0a387cd0ebe 0x1e4441487250226 0x31c445783528393) (w 0x44c40f81c9104e 0x1b0c3c888290e4a 0xd4e1d486c28393 0x1e420e4c1c9143d)))) (q (q (q (w 0x7243d78933180e 0x15bc50144018632 0x1252361cba911ba 0x7ec49a894f072e) (w 0x122c557870d0c56 0x16d42db8723162e 0x12560c084a509f6 0x41c4df8297007d)) (q (w 0x147425f84c90bf2 0x261437e85170a36 0x1d343a9848b0ca6 0x12545168ab50eb2) (w 0x32743e683590302 0x2842528445090e 0x13645ad84fb1042 0x16bc2bd857f104e))) (q (q (w 0x206c209811d128a 0x1fa441188170802 0x1ebc089881f07da 0xfe414825b0392) (w 0x5fc17282e31071 0x1154049896314ba 0xe7c36d410781b6 0x292448083d3072e)) (q (w 0x17ec2fe85b10a2e 0x233c08387cd055a 0x1b0c5268a4f088a 0x1794411881709f6) (w 0x2ea412d87af07da 0x44c40f87910392 0x24cc60341079052 0x47608c81139036)))))) (q (q (q (q (q (w 0x1dc416b833b1265 0x40c565883d00b6 0x168c32786370d8e 0x1ebc5d4811d0af6) (w 0x208401f87910392 0x20a408388270ebe 0xfc2098112807f 0x7243d788290f22)) (q (w 0x1e445d48848807f 0xfe01f881d0392 0x98a083c2011561 0x1d9c3b0868d1356) (w 0xf1c2b485171316 0x136c37d8771041a 0xec42dd88270c6e 0x96c49088210302))) (q (q (w 0x38c01f882d089e 0x206a089c8290f22 0x20b412d8113187a 0x2c12089c829007e) (w 0x1d5c2e685d10a0e 0x1e545ef829b053e 0x38c0898a990246 0x96c2d98823089e)) (q (w 0xfc41688290f22 0xa6c14f8b048227 0x141c47c85ef023b 0x124c1b388d90dd6) (w 0xfc41688230b66 0x1e4405d81c984b6 0x128c02642639052 0xe8c37e881b095e)))) (q (q (q (w 0x1d6c46d87531042 0x96c2d984fb145a 0xd40a487cc8677 0x96c01f882d0302) (w 0x29321b3c8290f22 0x145c27c8b2f11f2 0x96c26a84cf0ad6 0xec6414803f105a)) (q (w 0x8341d883671041 0x98c1c883a50ee2 0x65c12185ee86cf 0x190432f88f901fe) (w 0x236c37b86eb095a 0x1cc1b3848f1362 0xfc41687910b66 0x90e414825b04c6))) (q (q (w 0x1c841f2844b1071 0xb9432f892d130a 0x1bb43758505095a 0x123c46d89050dee) (w 0x81e103856a86cf 0x13e413080491499 0x199c1b38391040e 0x60425280350f9a)) (q (w 0x15f42bf804d1042 0x90c40d84db0b4e 0x1e4412d85b31046 0x44c40e803f105a) (w 0xcc201ac2631052 0x261440d85a909b2 0xb5c41083910746 0xcec3ad88db0e9a))))) (q (q (q (q (w 0xd441384fb145a 0x20b4414825b0b66 0xd6089881d007e 0x96c5168c4d104d) (w 0x206c49986ca8093 0x206a103c2eb060e 0xf3c2c48a1b009a 0x24ec4d78207080a)) (q (w 0xd422280490ea6 0x20b42d98113103a 0x20a43c8825b007e 0x5ac08e85ec8093) (w 0x301c2718a5311f2 0x24cc28b86a70d4a 0x1345f282071036 0x1242be85a318f6))) (q (q (w 0x111412d85b31046 0x1e44089881d006a 0x12601f882d1052 0x1734103c5070641) (w 0x1a3446b8b770496 0x129425f870f0e0e 0x31ec20382eb01a2 0x16cc41188170afe)) (q (w 0x3122121c18104b6 0x1744283850504a6 0x1a3446b87630b9a 0x16cc38787070e16) (w 0x206c082868484c7 0xf3c06884db0496 0xbac202840b0b4e 0x2c5c25f88270bd2)))) (q (q (q (w 0x205c25282631606 0x90c0c0825b1046 0x112422980491042 0x44c40e8035088a) (w 0xd6414803f105a 0x17b43b3867b0ec1 0x41638e86088093 0x114c28085cd17aa)) (q (w 0xa6c40b84450892 0x96c2d98049053e 0x60412d875b104e 0x113c3ad4113904e) (w 0x96c4138113103a 0xfc41680351052 0x2e041a882628227 0x1c1c385892d0ec6))) (q (q (w 0x44c4a2881b15c2 0x96c2d98823102e 0xfc41680351052 0x24b45c041138302) (w 0x4e2121c70704c6 0x1bfc283821918ba 0x1b341fe872f042a 0x98e5c083d30d8e)) (q (w 0x92c0f682070659 0x1b44366868d0dfe 0x317441c4207894a 0x92434288bf16ee) (w 0x98c1038a1b0aee 0xbac17a840901a2 0x16ac2bf8243097e 0x6042d98823102e)))))))) (q (q (q (q (q (q (q (w 0x81e252825b1036 0x7b445682e11819 0x1c3437c89db18ba 0x113c5718a4b105e) (w 0x206c2528207103a 0x1dd42918525128a 0x205c25b81810226 0xd4414825b1046)) (q (w 0x12ba089c03f105a 0x1c7c29484fb1266 0x7b441188170cc6 0x28b2103c81b04b6) (w 0x16cc10386ff0eaa 0x236a103c51f04b6 0x1a12121c5b30bd2 0x15d41218245010a))) (q (q (w 0x206c1d18521040e 0x236a042c25b09f6 0x13ec2d980850892 0x20b440d83a304b6) (w 0x145c2a28827007e 0x20a401a81131042 0x2f942be85ac810b 0x206c09a825a840f)) (q (w 0x1514413820709b2 0xd408988210a2e 0x28a2121c2eb1052 0x16240858445089e) (w 0x2140bc824309a6 0x209c10384d91036 0xfc41685170a8a 0x96c01a81131042)))) (q (q (q (w 0x2afc41340859052 0x184a103c25b09f6 0x96c01f882d0b66 0x90e4148035040e) (w 0x209c51681051201 0x2cbc40e8445157e 0x21410382431316 0x20b42d981131042)) (q (w 0xd4414825b007e 0x21615d84ba806b 0x1dc2082c3550475 0x72441441138292) (w 0x24cc60387af0d7a 0xc6401f882d0f22 0x1e44608881c8393 0x20b40e4881b0826))) (q (q (w 0xd601a8829007e 0x41622780e30209 0x174405d85070239 0x1d3448887950b9a) (w 0x13642be830501c6 0xa242d988230626 0x1e4412d803f105a 0x7264148035103e)) (q (w 0x96c0e482ed1035 0x726414803f105a 0x31342be804d0361 0xd440f82890822) (w 0x6c6414803f105a 0xa240d881f1104d 0xfc4168035103e 0x105416d41b19052))))) (q (q (q (q (w 0x724231845e83e3 0xfc41681b1103a 0x401ac035103e 0x2db43678090807f) (w 0x11145df40918fd2 0x1094415881f0926 0x1bc4161826700b2 0x20b43f4824f0302)) (q (w 0x1d1449a87470d1a 0x20842ca87910b3a 0x130c3b84059806a 0x197c02c81f7041a) (w 0x1e44410859d0e8e 0x1bcc40f4059806a 0x20b401a844508ea 0x26f20d8c03f103a))) (q (q (w 0xab43e681c981b6 0x206c03981b10bfa 0x1e4402c852f0122 0xfc40e8035105a) (w 0x16622a8342807f 0x24603480631445 0x15dc1ea877f0491 0x1cec4c28b568363)) (q (w 0xb1a103c2eb0b2e 0x231a121c2f505de 0x10b45a3424f91d2 0x98e15080db0b36) (w 0x281a0d1c1a316b1 0x2ea41f2428988ea 0x96c41483cf1322 0xd4c5b742bb8b92)))) (q (q (q (w 0x172412d88290576 0x2ea463388008577 0x1f3406d88190176 0xaec40f87910296) (w 0x96c41485850afe 0x46c3e642bb8b92 0x20a43c8814b1752 0xb0e0a785c904b6)) (q (w 0x1e44131c45704c5 0xb6e229848e858f 0x111437942ed872e 0x2142298c6e85df) (w 0x2d4c4168775161e 0xc641f68823102e 0x2614252813f0a8e 0x1d0c394873b11f2))) (q (q (w 0xb0c40f88210b3e 0x2162e4825b1052 0x1dd44168a79136d 0x1f3458c82570a2e) (w 0x1d144c28935010a 0x2084252859f0e76 0xc641f68823102e 0x4fc161881f0a8e)) (q (w 0x2162e4825b1052 0x125c1cb862d0d69 0x1d1c3208823102e 0x1d1449a8b1916ce) (w 0xb0c40f87910b3e 0x95e2e4825b1052 0x2064125803b17c5 0xd0c06d8297137a)))))) (q (q (q (q (q (w 0x95c2228455144a 0x1a3449a8b671632 0x205c2cf87470e8a 0x96c41487911046) (w 0x20b4161881f0b92 0x1e44161881f04c6 0xee2e4825b1052 0x24d42228a170225)) (q (w 0xb0c40f859f0e8a 0x44e2e4825b1052 0x206412bc1471751 0x1f34089840d01a2) (w 0x4fc3c882bb0076 0xc1c2e4825b1052 0x29d201dc13f010a 0x209a042c57707aa))) (q (q (w 0x207a089c03b007e 0x20a437982bb8586 0x2652161c5c904b6 0x208c4e782f59752) (w 0x1cf449687470c82 0x115c3e684530b2e 0xaec08982c30f22 0x172412d8829027e)) (q (w 0x1fc40ab82f4860b 0xb0c2298791060a 0x1d1c39e8641125a 0x20a441181130b2e) (w 0xec41385c904b6 0x1744de41138576 0x23545be8a230412 0x2dbc4ca8bc9015e)))) (q (q (q (w 0x2edc22487470c82 0x205c2ce873d125a 0x44c1b983191046 0x96c41482bb0076) (w 0x14d44db42f58b92 0x20b417a8790860b 0xec4138113060a 0xb1c3e6403b8586)) (q (w 0xec2418485105a 0x172412d8829027e 0x26da01dc1130576 0xaee29a81138906) (w 0xb0e2298393091d 0x12d2163c5731435 0x85c60742f58386 0xc8448682470496))) (q (q (w 0x124a182c4930892 0x1714050433191aa 0xd461c98b7a8677 0x31c1a9c9a513cd) (w 0x1bb449686f70c3a 0xd9e3088c2886ab 0x2b7c1d8c3df01e9 0x25821e3c475080a)) (q (w 0xff630d80bd003e 0x1eda200c78d01fd 0x1b7a22fc7990172 0xa440544858032) (w 0x125601887988917 0x125e54280c712c9 0x128e16e8beb0b3d 0x40a25dc25118a1))))) (q (q (q (q (w 0x144405144c38172 0x2c00a86e68147 0xbac47044cf8022 0xa4405852f136a) (w 0x144662987fe8a03 0x2ebc28845018a02 0xa5c26785010d76 0x58c008800b002a)) (q (w 0xa440582ad0f96 0x2cba014c8bb195a 0x6d20b1c23b03ca 0x163c62644cf8b1e) (w 0x15e02b83168a03 0xda18bc24d1515 0x574573403788de 0x976207825c8a23))) (q (q (w 0x38216ac3dd05a9 0x120c12740e1881e 0xf761398496849f 0x1afa24bc4e90975) (w 0x84c0ed44bb89d6 0x138e16e84e283b7 0x13ba1edcc9907b5 0x1bc1d3451d8176)) (q (w 0x6c616581b0874f 0xb2e3d380c11055 0xfa2290c5c51841 0x2e62052c7a9014a) (w 0x37c5f1452396da 0xaca292c1030202 0x1a4031860f17c6 0x2e4c0ca40638a4a)))) (q (q (q (w 0x149613989028567 0x16f4010801d1019 0x6040f189a1032e 0x14a60b784a50426) (w 0x13ba12fc47504bd 0x1ed43cb812314be 0x261c35a4123829e 0x2ddc31f89db0c5a)) (q (w 0x48a277c6850d16 0xc5206ec7d301ba 0x12842bc84050772 0x2172091c585068a) (w 0xddc597454586f6 0x298433f458986f2 0x3ee07d8bf08b47 0x171a096c12d18f5))) (q (q (w 0x84c35c453d8a7a 0x16be10989728b53 0x19fc2dac57317ad 0x24222ddca2f101a) (w 0x19e22e3c48d01b6 0x17a6124868b0c7e 0xc5c41582130b8e 0x6043d38c6510e6)) (q (w 0x28bc05e81da8c13 0x1c2c32d868512ce 0x252c19a40bd8d12 0x2f4124433584b6) (w 0x1e9c19a82130c23 0x182443184150302 0x184e10980bc8c13 0x171e3d385c70c11))))))) (q (q (q (q (q (q (w 0x21cc33b83d117fd 0x11c0268a3d05d6 0x4cc19a857d0c06 0x22343d384150626) (w 0x69419a40478b8e 0x171e3d3804710c6 0x6ac05d814f0f89 0x218c2e3841110e6)) (q (w 0x2332023c7a7008e 0x1d1c39d868d130a 0x229a2e3c1810b3a 0x182602386038002) (w 0x42607181810211 0xb9446482e11169 0xc51789730cee 0x5bc10983d10e66))) (q (q (w 0xb8617285bc8007 0x65c0ca8201077d 0x20ac16585a88c37 0x27c22d4c82b02de) (w 0x315c19a462b89aa 0x88430483ed13e2 0xcd6301888d0b52 0x13241a189c30c1d)) (q (w 0x18dc45f8c2b119e 0x12940c083d10c72 0x18143d082a28b53 0x261410a89c30496) (w 0x180e2528181119e 0x21041a18be307c9 0x16a43ae86030d8e 0x38c228844f088e)))) (q (q (q (w 0xf4455d82f70f0e 0x13fc5c444478302 0x19a40b584b1032a 0x183c30687a10e2e) (w 0x30ac385875d0496 0x18dc32a86f90d1a 0x1b5436c8219042e 0x22d450588030dba)) (q (w 0x38c3c384a5088e 0x22041e8884d1132 0xcd619a81810c12 0x3b617d80ed1195) (w 0x1cda17dc3350f4d 0x12042fd43358a5e 0x2cac4a344478b8a 0x15ec1d044819342))) (q (q (w 0x16a615083e08743 0x2572301c4c91071 0x193e039860985ba 0x1b2c1ba80630685) (w 0x2ddc5088b8116c6 0x1cf43a28641125a 0x219a031c59d0e8e 0x30440e80d3029e)) (q (w 0x193e32780bb0f6e 0x7b62b981ed0c05 0x29d2301cbe312a9 0xf541a183210c6a) (w 0x162329c57707a6 0x109401a40599632 0x141c40385ce884b 0x58a2e7c8d7117e))))) (q (q (q (q (w 0x165401a4163889e 0xec251881a8cab 0x199e415825b1052 0x13e42798ba917ed) (w 0x167439e892d0cce 0x20a4415803b1036 0x316425944f384b6 0x5e40c0818f1042)) (q (w 0x8544438300831f 0xdf435a88390d42 0x138c0c984a91816 0x205c41184fd09fe) (w 0x1d0c394873b07da 0x194035892d179a 0xe8c52c82eb031e 0x2844279881f1086))) (q (q (w 0x167439e88bf0e8a 0x20a409f881b05ba 0x151c415803b09ca 0x1cf416e89d504b6) (w 0x20ac01d881b0b3a 0x155a035c25b1052 0x7ec310855306f2 0x2ec13b8b050d1e)) (q (w 0x175408b816b0b6e 0x1ca43268835145a 0x1cf43a188d716ee 0x13ec40b88230b3e) (w 0xd63c8806b006a 0x2c22035c3e70b39 0x4b209fc4fb0c9a 0x2a34196412d8afe)))) (q (q (q (w 0x174511418f87de 0xfe2f2803e80bb 0x40c08080d917c5 0x2d241a186b50122) (w 0x24658c84e706a2 0x366247835d0b99 0x98c59182570f99 0x206c32a88290f22)) (q (w 0xee01f882d0076 0x205c35a82090609 0x20a441186f30892 0x1bcc2298bb70caa) (w 0x20a20c9c6551052 0x235c49686550c5e 0x24b43a3868d0326 0x17340e38745126a))) (q (q (w 0x1cf446b85b30ba2 0x1e4432a88290b36 0xfc416803b1056 0x187c25f403b903e) (w 0x15dc1e785730492 0x840138bc2807f 0xec01a88268327 0x26a40c08bf8806b)) (q (w 0x31b45d6403b8642 0x1a6034832684af 0x26f201ac4250069 0xd3c19d406f80de) (w 0x14e1c5805284b7 0x1e8a182c3570505 0xc8219dc7c10176 0x22f42f5826f06f2)))))) (q (q (q (q (q (w 0x1cec30e88f90bc2 0xf4c2cd835b0e8e 0x31c4f383eb0ade 0xd4649a848f12fa) (w 0xa1c2c988310415 0xde62d9899c86bb 0x5ec346865f0565 0xab41f087d48567)) (q (w 0x31c2f0438b852e 0xab453987d487cf 0x29ec62d4425852e 0xd2224c1f7041a) (w 0x30142ce44a99466 0x12fe05d88188967 0x1f5406d814f0f6e 0x148a272c7990296))) (q (q (w 0x2152279c3c309ae 0xa1c01a45238c9e 0x11bc23c88b68aa7 0xb5410f801288df) (w 0x24d42738330843f 0x8fa198c59f0e8a 0x1d1c05b86410412 0x2de198859d1646)) (q (w 0x8fe183840f04ad 0x1d2212bc95f1189 0x15bc4e343318432 0x1bb4496827313ce) (w 0x29c442b44798932 0x16cc4e944e78f2e 0x187e17d88728aaf 0x22c2310c4b9012d)))) (q (q (q (w 0xc4c32ac3070afa 0xc4e20a84d90266 0x163212dc47d04b5 0xb861098a2f05c2) (w 0x3442438ba11249 0x2f404982490fbe 0x2de22c6c2130302 0x65c5a6866780da)) (q (w 0xce405e8253038e 0x604260852903c6 0x22442c688a50426 0x1954490458d82de) (w 0x222432ac4d90266 0x304510458d8b1a 0x24ac63f81dc8cf3 0x9c4372824907ea))) (q (q (w 0x84c2f080e315e6 0x1874320868d07a2 0x23dc36388c90da2 0x5bc51e467b8182) (w 0x1976018865c8d1f 0x199a308c1810c21 0x13a40e08b4d04a6 0x78c05e8529032e)) (q (w 0x84c0b784c10672 0x1a042e641c18302 0x199e06082e08673 0x130a340c4871249) (w 0x1d3a261c525140a 0x5f2352c2271332 0x26e42a880c90536 0x60425282e103c6))))) (q (q (q (q (w 0x1aca0bec21302de 0x83c34c85cb0566 0x32412485bd01d6 0xb843de84190a0e) (w 0x5bc0c084a50982 0x6da107c21307a2 0xbfc3d8837d123a 0x1ccc351817d0446)) (q (w 0x10410980030d4a 0xe22785b307a2 0x168a0bec2130c21 0x1e3405c852501b6) (w 0x52c0a887b50fa6 0x18e20dbc213029e 0x1ddc05c8acb172a 0x84c0a381490f6a))) (q (q (w 0x84c06088f28447 0x88c3e982ff81b6 0x116432e88748447 0xc43fb82e110d2) (w 0x11662c7846d0182 0x1eda114c4f90451 0x4c43ea81470e7e 0x14bc15b8ad88aa3)) (q (w 0x21d40d0c3870342 0x233c3ac88690aa2 0x30433b861d05c2 0x25c40b7821314c6) (w 0x116611184590c3e 0x36c3be81490fb1 0x19fc31f8c851596 0x13433380c1145e)))) (q (q (q (w 0x104c26d85a70afa 0x199c44645518426 0x88c2a884588b47 0x18e42bb84228447) (w 0x108e0608c8514ba 0x4e222cc44f0ac5 0x9c413581e5008a 0x246c05a80c913a6)) (q (w 0x28642d986590706 0x4e61e8844f08b2 0x1ea41c3820f0f39 0x1e6424a82fb0272) (w 0x16544a284131216 0x4e63cb879f0082 0x11443ce81811415 0x1e6c3c5833501d6))) (q (q (w 0x132c3c4814f028e 0x83e26d83d10426 0x11f427c83bb0149 0x15ec3ce85fb0982) (w 0x1ea420981190e12 0x83c17d40a589b6 0x1ea40528799092a 0x2fcc1148788814b)) (q (w 0xc3cd4119829e 0x84c26d879f0232 0xb0415b80a50b66 0xe11187970272) (w 0xfb400184950f4d 0x27d44f440038446 0x1e741bc81810f12 0x4640b7804d0f36))))))))) (q (q (q (q (q (q (q (q (w 0x169c3d3857d0b66 0xc3cc841308da 0xb0415b8213014a 0x88c3cb84db0272) (w 0x13626d89f08007 0x14743dc40a58f2e 0x13602680348233 0x29420b814b01b9)) (q (w 0x164402685ab07da 0x1360018035049a 0x21544a8831709cd 0x37612685910b2a) (w 0x2be409cc0d310cd 0x29402680dd076a 0xe0018035049a 0x1e04228881117dd))) (q (q (w 0xcec0a3814d0fbe 0x1e8c07183d114ba 0x134428887c809b 0x1644126800310be) (w 0xc5c388887c809b 0xc3d1804d10de 0x1344b88034809b 0x2482052c0030f46)) (q (w 0x104c32a40dd8afa 0x21bc209858c841f 0x1e8c0268035014a 0x2fa2026c00310be) (w 0x26143ef8487007e 0x1cec06d868d125a 0x167457787470e7a 0x2965de886f0302)))) (q (q (q (w 0x229207bc0f7032d 0x222445080a50382 0xff41a580fc814b 0x1904346821304d2) (w 0x8940e1859b0e8e 0x9ac2db8ac68383 0x29602680a48447 0x2b2114c67b1145)) (q (w 0x1d1c422889102de 0xf92056c8a30b36 0x121c060840d079e 0x2b406880db0fbe) (w 0x24b4114886f060e 0x2b642f859b0e7a 0x2d4c060811b0fbd 0x2284056803110de))) (q (q (w 0x2062056c0a5009a 0x2b7c3e080d10172 0x8a6183814f081e 0x8a419ac00110dd) (w 0x13445080ad10fa 0x4c2056c0a510be 0x22940a587df0856 0xd2e11283e48453)) (q (w 0x29fc1a881a71179 0xd2c1e7840d088a 0x89418380fd01a2 0xc451e88c510de) (w 0x1d1442288910b92 0x24b43a3861d0c82 0x166c39d88f90e7a 0x228c39f80d6834f))))) (q (q (q (q (w 0x98c3ef873d11ae 0x21f4450859b034e 0x29405688a50452 0x29602688a110be) (w 0x258408b84ad07d5 0x2b62cd873d125a 0x2d0a052c0a50f45 0xcec40c40d78542)) (q (w 0x53c0a587df01b6 0x69e02688a10f46 0x89602683351141 0xd411287110f45) (w 0x2960d3887d014a 0x841ad80df065d 0x126408183d507a6 0xf9441e849301fa))) (q (q (w 0x24b43a386410176 0x166c3a289350e7a 0x2ae0558994834f 0x16633580590de5) (w 0xe3a112c44304b9 0x278a114c30308e6 0xd3c112425d9336 0x43db4225868a)) (q (w 0xd2e26b8c9a865f 0x165c3a2893511d5 0xd6e018886686a3 0x22021bcc4111911) (w 0x27fc1fc4047808e 0x11141e784048707 0x42c09a891705d6 0xe1e3548768826b)))) (q (q (q (w 0xe3e24a81a510a9 0x19f437f82c713ad 0x9f2163c67f12fa 0x269a19cc3390ade) (w 0x272c4c588b5008a 0x15cc2d74045889e 0x271436a43bb92ee 0x1f4c0d2878a87f3)) (q (w 0x19fc2da898e87fb 0x31c116822f0dfe 0x1ea2116c16f04e6 0x1f4a117c865034a) (w 0x1940f6442b834a 0xb7453386ff064e 0xb740b783ba83db 0x218c01888548777))) (q (q (w 0xc433d82fa8887 0x229448b886488b3 0xbec2d684d509b2 0x164443a83d10062) (w 0x53c61d44db849a 0x136443284170356 0x21d426d87a913e2 0x139e06081aa89b7)) (q (w 0xd443a89710f51 0xd418b84db89b6 0x1c4426d4551845e 0x1544441822f006a) (w 0x136e26d820f0f52 0x5bc5178c3f1775 0xf8c01280448aa3 0x232447c893b01ce)))))) (q (q (q (q (q (w 0x15241e8874d0ea6 0x2ada022cc3d089e 0x27dc4ef80650fba 0x187411381fd0efe) (w 0x2d406487030cbe 0x10427d8551096a 0x39e0b782dd0426 0x8b42a4c14f0f11)) (q (w 0xd43cb822d85ba 0xc4e3cd83170626 0x1dcc11381fd1861 0x1c0c346861d0566) (w 0x13ec02089f90aa2 0x1e5a2a8c16f0426 0x164401a879f01ce 0x39e3cd81f10b56))) (q (q (w 0x84c1e884cb0a91 0x39c1268799006a 0x132073c79b0626 0x2ccc01a41f1845a) (w 0x1e6c07381f1045b 0xd464083ba81cf 0x1e8a0f8c4d513e2 0x1e641e881f1122e)) (q (w 0xc4c2ca80e71216 0x268c0e540e78f36 0x1e345748ba9186a 0x313401a8151029e) (w 0x163c24a83170822 0x39c023879b13fa 0x91c198824a81cf 0x1dfc30d41f18082)))) (q (q (q (w 0x195c27682e5016a 0x154413e827104d6 0x13ec0b7873916a2 0x17c2135c3d10082) (w 0x1a9a138c04104e2 0xd213ec07f09c6 0xa844e943139482 0x7b43aa433188ae)) (q (w 0x245c06583ef06fe 0xe8c27d82dd0216 0x42e1e889168197 0x1e8a022c0450835) (w 0x30f426d87090216 0xfb401884170f4e 0x7b618c80e7091a 0x1e8c073879f0195))) (q (q (w 0xfbe12682048197 0x177c27c814d070d 0xd41dd8ba90516 0x32c16e87a707de) (w 0x159418043878f46 0x305c421837300ca 0xeec2718ba90d4e 0xb74020822102de)) (q (w 0x1e340a4878a8603 0x1bb4247884308ae 0xfbe1d183190d4e 0x9341f782870f7d) (w 0xe1c180803511e2 0x12dc06587a705ba 0x32e3d181ed01ce 0x2d3403f8b7913bd))))) (q (q (q (q (w 0x1a1432b86a704e2 0x1a942718b4f03fa 0x5bc10985b3058e 0xeec06480b505ba) (w 0x2bb40f484cc83fb 0x163c14583db0502 0x68426d41e989aa 0x2ea40f487a703fa)) (q (w 0x151c3c7879f0776 0x32c26a89f1006a 0x11f421f41a181ce 0x14bc5b686c5141a) (w 0x136a0f4c4d5091a 0x1e7c3d381e903fa 0x1e6407385470f1e 0x13544f8803503da))) (q (q (w 0x15a20f4c1a10196 0x14c43b4820d076e 0x2ea43538c1700fe 0x5bc1dd82dd09c6) (w 0x27c401a81a103d2 0x32e07380cb09aa 0xc42d384130f31 0x32c3cb84d90b1e)) (q (w 0x83c135879881cf 0x13643cf89f1006a 0x13407387a70f2e 0x29a45a840cb8196) (w 0x2f6a073c4fb11ae 0x686358847d0616 0x2922017caa3005d 0x38c5c241e98176)))) (q (q (q (w 0x5c00983fa83db 0xb7427d868683fb 0x83e05d81aa841b 0x27c2089c53b0225) (w 0xfb4116841709b2 0x1efc353426b806a 0x9340a6877b00e2 0x219c209885705ba)) (q (w 0x18ac43e822d04d6 0x1c12038c035050a 0x32c16e8071188a 0x9ac433841310ae) (w 0x245c19d4071845a 0xf4406581ab029e 0x93431589eb008e 0x9ae01a8071045a))) (q (q (w 0x1054135814f0f69 0x38c28e8071045a 0xc5c20a85230196 0x8b401a80cb00e2) (w 0x1c406980ca80e3 0x104c431426b806a 0x140c56742718c3e 0xd2140c24703e2)) (q (w 0x8b462b828793e2 0x1c61f68071091a 0x8b6435841310b5 0x10aa038c07104d5) (w 0x226c0fe426b85fe 0x110c20a8866858f 0x43a180c0310b92 0x9ac33e865b1126))))))) (q (q (q (q (q (q (w 0x3041098a2f02de 0xc42f80710196 0x1a3c038410f8826 0x304055426b8196) (w 0x19fc49a897d0c7e 0x8b4087830104d6 0x43e06580710062 0x8b621a843d03f9)) (q (w 0x1c406581a5021d 0x5ce0b985ba821f 0xc42c78921071d 0x2aa135c10f00e2) (w 0x19fc31f897d126a 0x304109885b145e 0x17a2055c0cb00e2 0x104332877f0412))) (q (q (w 0x69405543018426 0x2482055c0cb00e2 0x217a185c10f0b1e 0xc2c055433b834a) (w 0x44c0d082c68157 0x247c2df838f084e 0x140424580710062 0x69442b41a1821e)) (q (w 0x3445378400858f 0x11cc0a883cf0816 0x3040fe8561061a 0x325c215430b9912) (w 0xc2c0a584370182 0x32c038826b058e 0x136c055810f0a02 0x163c08789210342)))) (q (q (q (w 0x136409988b08157 0x4ce0b78338821f 0x30402681a189f6 0x43c183861f04d7) (w 0xc6405580cb00e2 0x28b402640dd81ba 0x25f43ac83e50ade 0x30451e867f0c3a)) (q (w 0x2ac06e82710196 0x376038816f0632 0x32c06e81a510c5 0x4ca055c0710156) (w 0xc0206ec4fb0182 0xa6414e83d502ce 0x36c5868a5d0846 0x9ac038410f8182))) (q (q (w 0x2ac03881a50196 0x5041c640718196 0x4b2055c2890dae 0x32e2bd8c7b1782) (w 0xd2096c2850069 0x1540c54133849a 0x2df402e86b48283 0x24458c8b4908aa)) (q (w 0x18bc3ae84930932 0x1d1c32080db0202 0x24d439e88d7125a 0x1ba02ec59b0e8a) (w 0x135c268406f81b6 0x9ae2c482da849b 0x298a017c949005d 0x18742ba85730956))))) (q (q (q (q (w 0x30439e892d0e8e 0xa160608a0084e3 0x13c23880330941 0x17e2019c2d50612) (w 0xaba0f5c53703d6 0x87401a42af890e 0x77e0ef81e6843b 0xd20f3c28d0069)) (q (w 0x8cc01a417582ea 0x8de11b80348467 0xd211ac2350069 0x8c401a42398472) (w 0x33606680348463 0xd2146c5910069 0x86c01a42c78b26 0x7360e680348437))) (q (q (w 0xd213fc27f0069 0x29b401a40a7814e 0xc0648c803485b7 0xd2185c6190069) (w 0x34c01a4339974a 0xa3e147803481a7 0xd20f9c1f30069 0xed401a438792b2)) (q (w 0xed63fc8034871f 0xd2015c02b0069 0x8845c84205840a 0xfee1108b7087df) (w 0x2e5a200c2211751 0x2b4c01a44158442 0x10ae28880348847 0xb2a18bc3170069)))) (q (q (q (w 0xe8401a42218442 0xd761ae80348597 0xd21d0cb9f0069 0x20c01a40e781ce) (w 0xd609c80348107 0x4e643881ed1031 0x10d64388ab31151 0x57a21ec0df112d)) (q (w 0x16cc2f6823b06fe 0x16242a283248477 0xa6414e8668864b 0x14306863301de) (w 0x3240b6896081df 0x10fe5fe815e86ff 0x53c0a5845f0271 0x2d3410141398b2a))) (q (q (w 0x12f2101c2130492 0x4ca221c3e50ae6 0x19c10144558d1e 0x19e0ca819703fe) (w 0x111c45b82bd1135 0x24c21287d50abe 0x21a40c081330426 0x84c05e887500e2)) (q (w 0x2f603888690266 0x1c443486130265 0x1534033804c884b 0x2a5422a867d0cb6) (w 0x92414d80d501be 0x21ac05e842513a2 0x60409982131066 0x132033c07110d2)))))) (q (q (q (q (q (w 0x19c439854d035e 0x4cc33e86ff0cb6 0x4cc0b7807110d2 0x2f6566824880cf) (w 0x5bc0338a3d0265 0xa6c10140678266 0x59e0b6816713a2 0x19f4467865b0a9a)) (q (w 0x21ac0c0868f0cee 0x5b603888691066 0x21a40a7845f05c1 0x3456e41af80e2) (w 0x1c58d42038026 0xd140558475078e 0x103c1448389075a 0xffa055c9370dae))) (q (q (w 0x103c5854289875a 0x45418284088713 0x103c0e8821f01ea 0x10c421b8282822b) (w 0x1d1c54b873a83a3 0x23f41ef8650860b 0xffe2078ab90ac2 0x10262e2847d0bed)) (q (w 0x4562c5821d0229 0x3ba17dc03105f5 0xf5412482450346 0x60418244258aee) (w 0xa5c5dc82a8860b 0x111e39d8305130a 0x3f2197c32f0f85 0x24b4641445592da)))) (q (q (q (w 0x3a4124447192ce 0x19c3cc44ab82fe 0x5bc16e810c80cf 0x12438584f6897b) (w 0x13ec0c740498d12 0x19cc01281da831f 0x311a012c213145e 0x21a2024c1810092)) (q (w 0x31c2ad44cd8366 0x7840f284b289a3 0x13660fd855509ab 0x167c3a289351689) (w 0xe2c10980d289b7 0x167c3a3868d09b6 0x5443bc44db8f32 0x17f423d81ed0df6))) (q (q (w 0x1e642cf87470c82 0x12c223dc4db10ce 0x15d40f681f118ee 0xa41c582ad0376) (w 0x1a3445f847b052e 0x21ac2cf87470e7a 0xe2e2b384f90f32 0x16743a2893505e1)) (q (w 0x219c1de846e85e3 0xd2178c5fd05e2 0x1de434683c91882 0x20fc2cf86fb0e8e) (w 0xa5c15687d503da 0x1122178c79905e2 0x1fdc5b688691676 0xf24178838a8793))))) (q (q (q (q (w 0x27443442f18f32 0x21bc17885170a5e 0xe3278002813b 0x21bc3cc809d10e2) (w 0x1edc0a387d4813b 0x4e443380b704c6 0x20cc435816d10e2 0x17840e08946816f)) (q (w 0x1f540a387b708be 0x219c3a382630c3a 0x20cc43581390b36 0x2de05b804d10e2) (w 0x21c209cc00310dd 0x2dc09c803509ca 0x113c49f403590ea 0xfd205bc8f91192))) (q (q (w 0x4e64d483d701c6 0x8e201ec03d0c1d 0x12820b6c1e702ea 0x21b44a741758512) (w 0x2a4416a83148383 0x48c1c041e78822 0x48e2c284050942 0x4861bb81210fe9)) (q (w 0x79e038834f03cd 0x10e4e8804311e9 0x18c40d383210109 0x93a042c3d30cc2) (w 0xbd2127c2830a6a 0xf142714263838e 0x1f7438942d5925a 0xdd457542f18a12)))) (q (q (q (w 0xdc0ba42f5864e 0x12fa01bc40f08ea 0xb743cb417581b6 0x10dc29d81fc869f) (w 0x2ae01b86d70156 0x19040a78c3b01f9 0x1f9406d859d0e8e 0x3f60a5846d1152)) (q (w 0xd5c009800d1501 0x11d415d898d002e 0x103c64483c301fa 0x22a40be831681fb) (w 0x53c61d80db0236 0x1c408d88a88703 0x53c61d8381111e 0x3f4055814b0fca))) (q (q (w 0x19a07ec40f1912 0x133c0da88510062 0x6d601884e480cf 0x3f607e806780ce) (w 0xf0c15d898d07d1 0x103c23a8c890156 0x2ae07e87a9092a 0x53c07ec40105c1)) (q (w 0x91c0e88bc48703 0x17b422285710942 0x1cec34688f917ba 0x146420785990e8e) (w 0xa841c083170f4a 0x294144814b0f16 0x32243c780ab0632 0x25a21c0c495081e)))))))) (q (q (q (q (q (q (w 0x103c644828303a2 0x161424d840483a3 0x8e2141c5db0bbe 0x3d4004809f02ee) (w 0x156447e822900a2 0x142c13083e9022a 0xb1c0e882830a1a 0xe041e184190aa6)) (q (w 0x52c2078c890f1e 0x123424a89b30542 0xafc04540518156 0x135c070850b17e6) (w 0x3444c983e68117 0x177c4ad82670aa6 0x5e43f78386822b 0x1cec149816f11f2))) (q (q (w 0x16c57485991786 0x22c08a836f0666 0xee421b84a1088a 0xc1c1ff87a507d2) (w 0xa84028879d00e2 0x5443c489b30296 0x12542078c89029e 0x1da028c0ab091a)) (q (w 0x2c4402581910012 0x22e183840f0b0a 0x244c0988a470d09 0x22c1c380c115ea) (w 0x1c4183833300b6 0x13e402880ab091a 0x5441b784370772 0x2240fa408b881e)))) (q (q (q (w 0x2c440dc81410096 0xb0415b85dd0b86 0x1374601858f057a 0x984199848b02a2) (w 0x10dc1b780a30296 0xd1429f840f0772 0x22c28580ab0bca 0x325c26087d88097)) (q (w 0xadc0fa41158182 0x45421182050582 0x12c18480890316 0x544245808b0a7e) (w 0x52c21b80a30a16 0x14405585e5068a 0x322418f404b89f2 0x1dc1994089881e))) (q (q (w 0x54404082e9001e 0x103c04483ad0606 0x20600484f080ef 0x22447e814b00ee) (w 0x12e05585e50096 0x2314150892907c1 0x1de12b82131226 0x99c2a982bd1806)) (q (w 0xc0c2398c7b0506 0x103c02880ab091a 0x24e403b408b8096 0x177c1338553057a) (w 0x12c0458089086e 0x2ac2f2848d081e 0x1db2025c06700a2 0x1a1432b81311126))))) (q (q (q (q (w 0x26ca028c16f05b2 0x100461440678542 0x103203bc3cf029e 0x1dc623879d061a) (w 0x123403388f501a2 0x1254239804b0f2e 0x1cf449687470d1a 0x2ae4012879c80ef)) (q (w 0x187432f80770f52 0x261439e88bf0e8e 0x10041f540258e76 0x942ce407785ba) (w 0x5443c684bc804b 0x1e5c3d280710f3a 0x28f2012c0250096 0x694430408982ce))) (q (q (w 0x2162045c0250096 0x69403880ab8cce 0x22e012804b0116 0x1d4439e82dd05a9) (w 0x9406082130b3a 0xc8402141158116 0x9c1e986b705c6 0xdcc02083eb07ca)) (q (w 0x258410987510386 0x1cf449687470d1a 0x1f4c5a988650b3a 0x94060885b0236) (w 0x454025808b036a 0x1e6404e8034804b 0x1e92013c5470062 0x22ec512403594ca)))) (q (q (q (w 0xd4489404388ea 0x4bc02188a9091a 0x9c407802504f2 0x940d283e8806b) (w 0x10dc28581d28117 0x13460183790116 0x9e2a38027006a 0x177c13384010bc1)) (q (w 0x187421b850b02ae 0xd6013859d0e8e 0x1f4c16e8271095d 0x216a045c73d117e) (w 0x46c045407d80fa 0x30402585df09f2 0x1d1c30e88c504ce 0x80a045c0270b3a))) (q (q (w 0x9404584310236 0x22e0a580c1004e 0x1e5c03bc14f00ed 0x1cf4496804b0116) (w 0x9e01a80270b3a 0x169a01aca651151 0x22e038858f09be 0x22a01ac0351225)) (q (w 0x10c01a81158822 0x12c24684370146 0xe9a01ac0270916 0x1e0c48980db05ba) (w 0x7f40f388611142 0x12c2468151006a 0x1e92012c027004a 0x9c0258025022a)))))) (q (q (q (q (w 0x1cf44968076804b 0x313c025859d0f2e 0x6bc4384025804a 0x960128031036a) (w 0x161423985610245 0x1e943048860804f 0xb7406d80fa806b 0x22843c18bf51866)) (q (w 0x10e3d287e110c2 0x46c3e983490ed9 0x312c4778c3a80ef 0x1cec34688f900ee) (w 0x20ea03bc59d0e8e 0x23c43c582a11746 0x1284222804300ee 0x5440a581fd06d6))) (q (q (w 0xc0402585c9029e 0x154c2ef83870b62 0x32345884077804a 0x5c1ab82d11502) (w 0x1dc285821f001a 0xe1c2ef8585004e 0x9418b85530096 0x5d410140279912)) (q (w 0x11cc13c8bd907d2 0x10ec6448025062e 0x25fa03bc027086e 0x3400b835701ea) (w 0x57411c40a38026 0x3ee1a680cf02c2 0x176a08ac4e10ad1 0xf342024123976a)))) (q (w 0x8e416081230bae 0xf7c1638553046a 0x27c2034131843a 0xecc01283df0262) (w 0x9c21b80770146 0x4fc04b1912 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991319),(1,1121528812728401945),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496881),(17,162730942308357),(18,16980385845),(19,1139534415548580055),(20,140200551743609),(21,140204711510040),(23,574474001996506921287833665669),(24,2072663),(25,68010268680587348620255367),(26,1117002666803888136),(27,77078356133921527313391817),(29,513166913083113018779814682890805818417198),(30,15089756444153048276996),(31,108210298836752332747333670),(32,67),(33,74962256154069186779414648),(34,572025879736885335),(35,138555176222816),(36,572017632728301621),(37,16980385993),(38,16711024712),(39,999917878961578119),(40,5131994371099041293669969581776916),(41,126457260597391),(43,1035947224730230935),(44,58488486248570947843717449974024601631),(46,309521583959936518659500138521),(49,37783396452444696660688921),(51,69825431330840),(52,12101424440460393521157),(53,69827377963121),(55,544975689166823441),(56,2040039),(59,9335065933823235252382),(60,4683326650489069007793946632492502229574647825),(62,23892394091),(63,1477234008990973969),(64,10604437637),(65,1878102208072417332),(66,28318010485320630563050929932635490036392457912349),(67,210015244632123),(68,767615916330996509454077575193),(69,1139547611030290632),(70,14093884498193834369118),(72,871594416375427370498096619545),(73,1396143374825938969),(74,76473561164705936614850716),(75,12618144956902162350105),(77,589428544549207645122482391726453407735812),(78,140202094755926),(79,626470505961041929403647549572),(80,9408965509455546138830),(81,549711271869839666371033104542),(82,16107044936),(83,968361341596360756),(85,1035937870290264089),(86,68727597342740),(91,15237582622516415488022),(94,1844845557902167146504),(97,1387137825643929605),(101,77078060940978702150983880),(102,86321663090740),(105,53332085735449),(107,69821068976153),(108,114860939934234693262360653),(110,68727060471833),(112,8892371098751414640836),(115,15385413301177452208180),(118,3800470679781908987911),(119,17614015394803176750382607231600345092),(120,69823657410009289765150852),(123,10920643648214781845525),(125,604177308019109044740567367732),(126,10469826613),(130,4686035998007800348697),(131,1333127614658977809),(132,463918593931943956),(133,68727060750409),(134,56629412528136),(135,3911038535538361704452),(137,1148557008704299215),(138,74962293218733705947316400),(139,68727597793300),(140,8264843959346145730582),(141,66522534060052),(142,38387305766268417840873500),(144,13577312605487638372397),(145,76473782561672962923339908),(150,12684861492),(151,139104395952301),(153,16711622708),(154,7969961782489471787081),(156,3813579893894305767136115211115571867002716185),(157,2271904729128194831414527776571396),(158,9150287688077404217352),(159,1010273924621928677555189719106),(170,4169401049956065902600),(171,139104395829405),(172,1148557009912430780),(173,1148557009576632508),(175,2150173131189928875084353894891550),(177,14093884498192760496175),(182,73751042816591677388529716),(185,306273915074936837),(187,11544076420),(190,56628405805078),(193,1135026966690889852),(194,1612459097813557295),(196,571978045477560328),(199,68727060881481),(201,66525084385285),(208,68727060471828),(209,13209264929291949719559),(210,4899381273),(211,4464589500728956133401),(213,47833654960148),(216,93695662103708045326598148),(217,68727060881461),(219,8301935621819081334809),(220,102266259734690),(224,20771641868168217552428756250306920492),(226,1657386790648389669),(228,66522534060040),(229,20669964308),(230,9002839868169843277876),(234,110629920931010478137262126),(236,1148550412103983266),(237,1612451401232195588),(238,38085074311364760010285086),(239,1052342729202156314309305950246),(241,163286000394293),(244,4612235516961058168857),(245,9408965510005704491183),(246,117658347577367),(247,1085494517682479280),(248,11437458741348236705796),(249,1121499673254854708),(252,1783483730447704081),(259,13355655271),(260,1787965337627713540),(261,132503634845858),(262,69827377897545),(263,47833654992921),(266,1860040527677186086),(269,12550823988),(272,138546787033109),(273,68727597391925),(274,9298172441277165543580),(275,1387177408264028205),(278,1139542661952815261),(279,139651399532597),(280,846777896022474804),(281,9002857885867223318580),(283,9002839868169239298100),(284,9002857882567748780084),(285,519972560685190730473846523740230540312606),(287,71939646596775861007605961),(289,32040334654430960700399634),(294,8892402627247341117606),(295,5172611201924538642223916033581218),(297,170428396429350),(298,1720444884831576111),(300,1270082716897075218),(301,1148549861811642583),(302,69827377963116),(303,9408852906269715611783),(305,195717633646637),(309,14094897809210309615695),(310,208915598368797),(317,1148550411768438946),(318,436889300593049617),(319,1139514621251829812),(320,940928126220104126147932110852),(322,102769025321349203754393625),(323,16712007732),(324,1080987620258488521),(326,16712114228),(327,9408979020801566326836),(328,69823657410009289765077124),(330,69827109462119),(337,14462814841979846115358),(338,105014904504479),(339,1657386792527863825),(340,196819964190790),(343,9408924963311111651487),(344,169881459507253),(345,238047623241764),(348,11678310551),(349,1148557009375387855),(353,1585336894332985417),(354,80273342496835),(355,16980549684),(357,1130504672546816052),(358,6912925769),(359,887298196832829572),(361,563016481458528276),(365,1878104411055095860),(368,6912647188),(371,13423386756),(374,1585336895406874703),(375,14966268001),(376,2515296122367639844615600843431942),(377,10536878110),(378,1477224113386323976),(380,27986337860),(381,1015895),(382,403595656811166602008797437958),(383,3557023769),(384,140204712886324),(386,207264854622270),(389,103912170749980),(393,13135613107720948318260),(394,1035941177416278150),(395,136904298913844),(400,314468809833471633322033012780),(402,115464517409335317105287176),(404,123323420617485105863606303),(405,170427859386390),(406,195720318345289),(407,136353804419100),(408,69827176439839),(410,131955757621360),(411,9408924972109419585698),(412,1139531663010857012),(413,1080973869248323609),(416,10536337424),(417,15053020595190753755202),(419,8255275081),(421,1085494517279514710),(423,13422338072),(424,69827109330975),(425,12545173111796631052308),(426,194067829268509),(429,139103255052384),(430,9335137969974178758708),(432,7220817622970876512676089870794788),(434,15827792847988184350732),(435,13135613063733034123284),(438,1860055372158091323),(447,8120606725),(449,436900846740488214),(450,12101528023251822903303),(451,139104999931956),(452,70126220946838673564442760),(454,1076479072627450006),(455,1121514518205628468),(464,140204713017396),(469,13209472098723770982449),(471,1085495618804056136),(472,968389928965824646),(474,139102919041076),(477,4899381268),(479,21761550277852453192908804),(483,77077323008161509486608518),(485,1261021641035636744),(493,626471413245774517128526348476),(494,8389042205),(496,1396149972701011993),(500,119860593524760),(503,123151745196053),(504,37480611392548597035008028),(505,162730942447621),(508,188574633771068),(509,86864975609877),(510,109961766412318),(512,10469416981),(513,9408884439714182652111),(516,140203706245335),(522,131948911960085),(525,208915733127281),(527,136350113136656),(530,3992255358286323781031142260859408628232421380),(531,1148557008704086178),(533,1139531663682084916),(534,67628085788694),(535,900799098431676436),(538,1144050659156541560),(542,153933305774087),(543,56494339993990114379676901928931147796),(545,13209400041129396977684),(547,1697997262150230086),(549,24025817167),(550,10670538768),(554,2213848007114865426452),(556,53332152852505),(564,1477232909882040388),(565,1950255458347180085),(566,1139547611097391305),(568,229252201357332),(572,563003285104402461),(575,1080973871396036632),(576,762603103169222970812085280774),(578,131951194325124),(580,9408956492908697215096),(586,16980295704),(587,4021673968383801278492),(590,68725315641373),(593,8121057353),(596,103915527094324),(597,170427658002439),(601,66524614664230),(605,33854018585804027250196524),(607,66522399842326),(608,7248601141),(609,4611924736697375596552),(610,66523675017252),(611,1751936540138848260),(612,23891558405),(613,562995036955230237),(614,8486466112953711771701),(616,8120606749),(618,66527902998575),(620,13577348635932917932079),(625,27984994340),(626,123709420413014),(627,47833655189529),(631,770036487278471087828353933337),(633,9408924972110761762978),(634,1387177408263856153),(635,1612356293946564646),(649,131957301805228),(650,1396185706023608345),(654,47830702170134),(656,1148550411634614491),(657,117661166649369),(658,11363757328498918924313),(660,69825901068341),(661,13503584177088541343790),(662,7464832944337904382840132078010414),(670,9408970012505484394658),(672,216192575000985608),(673,170431214952470),(677,229256563433501),(678,1333122119449739289),(679,9408974517205159870566),(681,16980090932),(683,572025878663118910),(685,8120606740),(700,1130525566757953671),(704,572025879736860703),(720,1823994134646661126),(721,1135033558256492569),(722,66525352632327),(724,1396185706828914713),(739,66527366266902),(743,1878070871991271469),(751,139104060407996),(752,169328817643540),(753,12618009843414641926169),(768,22079373332),(769,252565762797351157964472492038),(770,1769950938648330244),(771,140203706007675),(773,1751958533056086060),(774,1823994134176776196),(775,1842008532686258180),(778,999917328870326343),(779,1769972931565568044),(781,6003873038891839809186222586249220),(782,3547445),(783,16913186940),(784,846789374361613980964590247961),(786,3350793),(790,1788082988123414553),(794,3350807),(797,3449113),(799,3514649),(800,3547417),(805,3547421),(806,208915598770267),(809,421971238626545148995989802887078400475160),(815,3547433),(817,14942340130748496445506),(818,1783483730447679532),(819,6912647193),(820,1819512527466643500),(821,1842030525603495980),(822,1878068121400131634),(823,18790686725),(824,98530627489892761056911366),(826,2951807851951399550984),(828,68723503702041),(832,140204511518879),(833,140204511576249),(838,3547447),(841,72846304000435343800713412),(842,3350845),(843,1819512526996881452),(845,80273342496875),(846,208915598286893),(847,7220817622970876512676089870794797),(848,3252551),(853,508960085884698641),(854,2433305),(855,1860038328989499417),(858,14610298737421724516418),(859,12544263394565292081156),(861,900800198816596040),(864,1134987379439861884),(868,69824827244575),(873,56630687899670),(877,2555846082063747991168796903096350),(880,963850593599782998),(881,1035908187637710950),(883,80273342496792),(889,8120967262),(890,1008886589873487968),(893,153933305790481),(894,3449189),(895,3481957),(901,3481959),(906,369339154808995848),(915,136347495153680),(916,3481969),(917,53332152672281),(918,13577375657530682368048),(919,1860053722890649650),(920,572025880273731615),(922,229252738285621),(928,228700096462865),(942,153933305790469),(946,226513421869150),(959,32038969451238373051219972),(962,68727597834260),(963,56630687506439),(966,13422952457),(969,6442696732),(976,1612345298024652847),(996,1148557009375518910),(999,195718640377892),(1000,711649014467035166),(1011,8120844361),(1018,1657386791655301168),(1025,1860038328989302806),(1028,1540278906014343187),(1032,154487692648470),(1036,66522131382292),(1050,229256563884068),(1052,3911083585281550499844),(1054,186921540362265),(1061,1116972980930379896),(1063,69823657410009292181127279),(1064,1121530462734983352),(1065,37385073246228),(1114,188022797295638),(1119,3416421),(1120,2251609936497299083896645445173292),(1121,3579060201952221798408),(1122,169328817643545),(1124,3383639),(1127,3383607),(1128,2941239),(1129,34088417435670),(1130,119688342092277903713206338),(1131,3416445),(1135,563017030140936269),(1137,421971238626495623837598853285389619216388),(1139,14093884498193834369086),(1140,140203706269907),(1141,193522570108959),(1142,423386195406536724),(1143,14094708658023879139353),(1144,69277554475032),(1146,170428463489046),(1148,3383679),(1151,4612235519711582486576),(1155,138553565610014),(1158,572025880273862718),(1160,51682885156884),(1161,136347495694366),(1162,2531613),(1165,436900846740586518),(1169,3449141),(1171,2941237),(1172,2548021),(1174,3416405),(1175,1720444884026376243),(1176,18135842874291025357209612),(1178,3514721),(1181,3449173),(1182,3025572305850322812940),(1184,1148557009576886460),(1185,9408924972109151125670),(1188,1040455223679312073),(1190,196819494158374),(1191,262470492037476332793191841836),(1193,1148538315932745878),(1198,37385073229832),(1202,68723503685652),(1203,3416373),(1205,13209264933140576059430),(1207,2793781),(1213,1261055729318699028),(1214,3514709),(1217,15099740184),(1218,3383655),(1220,8560262142083645120710),(1221,14093884498193632993367),(1236,2271904730338006202848682145497134),(1238,3137879),(1243,140204713033950),(1246,66522131382280),(1248,11678310534),(1249,170430141087763),(1254,1535771458297954312),(1256,170428463489062),(1258,27985281092),(1259,195719647010852),(1260,193521630584905),(1263,162731278073894),(1264,68727060635701),(1265,208915733127276),(1266,186923621056532),(1267,186922480082973),(1270,1711436586065436741),(1271,1333105625097601049),(1273,195719982555189),(1284,2150175607069896720337864199553028),(1288,3514697),(1289,1333105625097617433),(1293,22817685577),(1294,999917878962077875),(1297,1787965337157812228),(1298,140204712902846),(1299,139651399532613),(1302,208915598884977),(1303,169328347856916),(1304,22817431572),(1307,9408852905719624155286),(1308,69827377897575),(1309,1121530462735098040),(1313,14093884491595489370191),(1314,140204511600799),(1321,229256563556412),(1322,11364333897566137409589),(1326,45081654640660),(1327,109961632350229),(1329,1387137825643986969),(1331,3481929),(1337,1396172513494687769),(1338,767606847874518218509843103762),(1340,23624147041),(1342,18790686727),(1343,210015244501051),(1345,9298163434072474353694),(1353,1013428127752831126),(1359,369308914816286728),(1360,68727597834276),(1362,8523395679382683590806),(1364,314470321470415540720478142508),(1367,34156213174254881468710950),(1369,1116979577530286167),(1372,1148557008704381135),(1374,196819494387782),(1377,126454307012629),(1379,68727665008700),(1380,69827377963068),(1381,153933305774097),(1383,208915598770227),(1384,1148555360108077246),(1386,572025880273731646),(1387,8121016373),(1389,9408911461310067622054),(1392,196819964190758),(1394,12027628456416746201094),(1396,131951059410968),(1397,180324806475784),(1398,139103456428220),(1400,10470203527),(1402,66522131365896),(1403,1720444885033402430),(1405,9408924967160610390178),(1407,138551887888453),(1408,572024230268117086),(1411,186922479886361),(1417,114852565035825549130694684),(1419,24025874535),(1423,216193674512613384),(1424,202317723689008),(1425,66525352632340),(1426,14093884495994609451030),(1427,3023129),(1428,711647907975208969),(1431,1720444885033402462),(1432,1148557007630352543),(1434,1657393389933035568),(1435,170428463259667),(1436,1148550411030200482),(1438,77077913371529712034717846),(1439,186926976614468),(1440,193522570109019),(1444,153933708468243),(1445,1720545490481061935),(1446,170432825565231),(1447,20670021685),(1449,140204712845471),(1450,153933708468232),(1454,74961665957369359581642902),(1456,180325276262408),(1457,180325276262425),(1459,193521630584909),(1461,25502392427),(1462,1148550411634221218),(1463,8120967248),(1465,1148550411634589855),(1466,25503432811),(1467,27985420365),(1468,33853833920188962826453008),(1471,170437120507942),(1472,22817759305),(1473,15089733905814147612676),(1475,8523395679932775022793),(1477,1396143375564062729),(1478,1130525566690705558),(1479,23891632164),(1485,195720318345284),(1486,77077802650529023699435670),(1491,1860043277261791263),(1493,1148550411634589886),(1495,9408924972110828986569),(1496,1477224663142154265),(1497,14094897809210108289103),(1499,22817218565),(1505,66523675000840),(1507,972895723387936791),(1508,27985059917),(1509,1076486768202145926),(1510,22817759300),(1519,235853767778391),(1520,4612122919274128310294),(1526,307042983687519092713074475045),(1527,153937466564625),(1531,22817611796),(1532,207264854417446),(1533,53332421566486),(1536,14093884496544566591535),(1541,13577312605487772540976),(1545,1008926177124515936),(1547,1139532215585316888),(1548,12618144951404268347417),(1549,15238406781248626540566),(1553,66527836299286),(1554,8892344075504718635209),(1555,1148555360108077278),(1556,186922480246804),(1558,8120844356),(1559,8781690634857772073094),(1561,136349911810069),(1563,140203907473567),(1565,139648446742549),(1566,572025878663061577),(1567,2924853),(1570,123155772080149),(1571,170431215026229),(1573,86871887822869),(1575,8120606745),(1581,162734633517064),(1583,56630687875097),(1584,188022998622239),(1586,56630687899673),(1588,1657386792527716400),(1589,235303877951596),(1592,193521630584849),(1594,13577312605487772336145),(1596,9408852905719624179910),(1597,1103503968993730758),(1598,69825901010964),(1602,153935184863254),(1604,1139534415481471191),(1616,155106782919362122704406676838812058020821978143463752803478192132),(1617,12101528027100852330564),(1618,2150170653798176453410861072367660),(1619,22817177619),(1620,207265056219189),(1621,66527567863861),(1623,139100570279988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c50e81230471 0x27c06780fb0af2 0x10ec01282c70aa6 0x9c21b80770146) (w 0xd7204fc04b1912 0xe3418681150582 0x27c00580810816 0x12c03b80a30766)) (q (w 0x10dc6448025062e 0x2ec57a4077804e 0x1de0a580768103 0x1e343cb847f16c1) (w 0x2bd406d8c4a813f 0x1d14508809f137a 0x10c04fc78d0b3a 0x10ec01283170096))) (q (q (w 0x52c013807702a2 0x53c6198034804f 0xc5c43087a500e6 0x10ba01ac0250096) (w 0x9a021c79714be 0x15cc59f4077893e 0xb740bb84af0672 0x1704097850b001a)) (q (w 0x154c2ef84f9070e 0x5440a5809e8147 0x1dc02580a3029e 0x1cf445f892d004a) (w 0x2a4a04fc0350b3a 0x15a407a84e1061a 0x14e400480070296 0x144c0bb83b30416)))) (q (q (q (w 0x10ac0e7815d068a 0xc5c02580a90672 0x170c2c285530bbe 0x27c0128077070e) (w 0x10bc1a783668013 0x24b445f800902a2 0xd4025859d0e7a 0x154c03b85df09f2)) (q (w 0x5440214009804a 0x12c01a8009029e 0x2429184948013 0xbea004c04b0062) (w 0x135c11f4025987a 0xc7400e803c8063 0x2ba463a401d864e 0x31e201ac7a30ed2))) (q (q (w 0x5343bc403d860e 0x1c433388688087 0x1e6443380d30f32 0x30422a404b8012) (w 0x156c060849480ef 0xc041b88940813f 0x194a051c2c70aa6 0x1a34020835104d6)) (q (w 0x166c39d88f90e8e 0x3d64688abc819f 0xc4a07dc2dd04f9 0x99208ac93b0dfa) (w 0x83443041238436 0x50600088a88263 0x1be4064898503b5 0x3264f98c7d03c6))))) (q (q (q (q (w 0x1cf40aec16f09c5 0x160c61341618b3a 0x134a0b3c4830806 0xaac2c1840d0572) (w 0xc345d58c2711d2 0x1e6a0bac52f0906 0x159c1e0877b00de 0x2ce4156850f0fae)) (q (w 0x1c443f8b6d1756 0x5d4609833710ae 0x62e3fd852f0812 0x1e6c0c8c0730391) (w 0xcdc42b807110fe 0x14bc20481751826 0x62c24387d70ff6 0x62e075880282eb))) (q (q (w 0x21fc0ba800110cd 0xa7c60041af80e2 0x70e0388868836b 0x1bd20e4cc4f01a5) (w 0x1b9c1f681c90012 0x726242846d1096 0xbf433582170345 0x253426483430136)) (q (w 0x2ddc2528bf90896 0x24b445f8985179a 0x1d1c39e873b0d1a 0xb5c162869b0b3a) (w 0xd2c37181810632 0x26e16783ed090a 0xc6404d804d101d 0x1b0417382cf0032)))) (q (q (q (w 0x13204dc2e70392 0x203c17381a38632 0x6404d86e10002 0xf0c144409b859e) (w 0x73e657835c8393 0x180a022c04505f5 0x61c07641d18592 0x61e27589a881db)) (q (w 0x3ba019c40f0065 0x6dc3cb40ef8082 0xcac09b8492836f 0x2de20e9c181188e) (w 0x1a340378093042e 0x1b9a0edc59d0e8e 0x313c42541e78cce 0x1b9c0f386e300e2))) (q (q (w 0x1c416686e283cf 0x664258019009a 0x1b8406983170de9 0x79c373884b0032) (w 0x644de86e68033 0x36c0a587d083eb 0x1b9a0fac6e703ea 0x1b8a0fec1f500e6)) (q (w 0xf0c2078333040e 0x12140fe86bb01c2 0x7d402d80190136 0xfb40f380d28137) (w 0x386373809b0dea 0x79e32689e30db5 0x38437080010031 0x3641be81388033)))))) (q (q (q (q (q (w 0x113c0b1898b012e 0xf0c1c440978b66 0x14bc2c18c2e81b3 0x3340b640e1984e) (w 0x1ada066c5870af6 0x143228111067e 0x1ea002c0990072 0x23540cf84910732)) (q (w 0x279c1b18839000a 0x189c33f897d107a 0xe42638a23118a 0xd5423886390206) (w 0x2312002c0990182 0x304002812b122a 0x24c42bb893c800b 0x6e00f80210036))) (q (q (w 0x192449d892306a5 0x40c00d80050252 0x1606084710c72 0x6e32388cf1699) (w 0xa1446a85270be5 0x24b43b3883d06c6 0xa7c5a686850d1a 0x86134826f0cca)) (q (w 0x23e44e881e10be5 0xa1436886c70d1a 0x44419f833d0842 0x30400d8021024e) (w 0x9bc332829f0c86 0x23c248401b84d2 0x8631488d500f6 0x49c010835f0931)))) (q (q (q (w 0x1b44496864b0dda 0x6c2b7825907ca 0x190c13780c10206 0x233c471822a8037) (w 0x6c31c863712ce 0x35406f82130412 0x6e13782690182 0x84c061896f176d)) (q (w 0x36c00d80048043 0x23e437b8bb2800b 0x190413783210ade 0x234c52e82e30c6e) (w 0x144298c8500ee 0x6e05d82130042 0x17ea03bc0710f39 0x139203dc5fd0a7a))) (q (q (w 0x2dfc2ff408f8002 0xaa455e85170aea 0x2660c088cf130a 0x16aa06fc30710ad) (w 0x24bc1f041118266 0x1d1c39d868d11f2 0xa8a093c5990542 0xdec1fa41298c2e)) (q (w 0x1e84652412b87ee 0x2aa42f682a9165e 0x21da09cc5b3094a 0x58e43e888302ea) (w 0xed42bb8c4507c9 0x1a3449688f507c2 0x1e6c2ce87470e7a 0x254c51280d1052e))))) (q (q (q (q (w 0xd6c5a987d708fa 0x145c06d8c2282db 0x28c6098483136e 0xd6c5a987d70056) (w 0x67e036808082eb 0x277c0cb805f16f1 0x9a424080b10efe 0x5bc51782b304de)) (q (w 0x1874061865f169e 0x51c3eb40b18426 0x1d7453e86048187 0x79410c852b0e32) (w 0x308c124824b06fa 0x190434685470b8e 0x7d60c0859d0e8e 0x17ec22385850c29))) (q (q (w 0x36c3eb8487055a 0x1e6c2ce81f501a2 0x7d60d78877106e 0x176413f836903d5) (w 0xb1c2df850b02b6 0x7ae06987a682b7 0x2dca0c5c4510315 0xbc20fec7e31506)) (q (w 0x12d439a82630956 0x1a3445f816f0776 0x16743a3873d15fe 0x2ebc0c1886306b2) (w 0x17e45d585830906 0x14bc2048213109a 0x58443141838c3e 0x60c15589c1049a)))) (q (q (q (w 0x187c478852f03fa 0x584655888c82c3 0x1f9a0b0c89911e2 0x176a0c1c16f0f9e) (w 0x292101c2c70aa6 0x6044b54205834a 0x1cec4c287470d1a 0x4c00b809a840f)) (q (w 0x83621b8431001a 0x22343ce84f50f75 0x3444748a36843b 0x81c12582eb0a2e) (w 0x1a3423a8181088e 0x3400c421f8e8e 0x28da006c0170026 0x23a407084d300aa))) (q (q (w 0x11d461385830a5e 0x5e28785668027 0x4c186800d077a 0x2bd408d8b288027) (w 0x17ec15b81cc80ab 0x97c2bc857f0b16 0xce20784750066 0x218c3d380910fc5)) (q (w 0xa741f84091909a 0x2f2c20240e18532 0x17ec2fe85850af2 0x2c008809a8453) (w 0x2d4c3eb409b802a 0x121c114422b9102 0x1bc3b54235855a 0x145c2ff423f8f56))))))) (q (q (q (q (q (q (w 0x10cc127800c8493 0x3094207809b0872 0x4400c409b88ea 0x32005c0150016) (w 0x11f459c401188fa 0x55c60b800d025e 0x6606d8c84802b 0x4be3cb81350f45)) (q (w 0x3209ac1370de5 0x4de297840902ce 0x17ea0abc4090019 0xa5c06882eb171a) (w 0x1a346238543088e 0x643ce41678e8e 0x19045a98ad70fb2 0x93604f859f0e8e))) (q (q (w 0x1a343a2893503a5 0x643ce859f0e8e 0x74e2cf87470c82 0x102c2c282eb0131) (w 0x51c3dd4099880e 0x22343ec83dd049f 0x74e12681d315ae 0x1f7a126c0b5194d)) (q (w 0x2b5c43b4257828e 0x11d40b341d383a6 0x8720b3c59d03a6 0x1d1c30e8009029e) (w 0x23c0e981670b3e 0x31a4296416783a6 0x2dbc307813e83a7 0x1043a3868d0956)))) (q (q (q (w 0x235c5b5837f0426 0x167c39e892d049a 0x7ec14e81de827f 0x1a343a1817b09aa) (w 0x77e109859f0e8e 0x93451182230cc9 0x1a3425581df0082 0x89c1bf873d125a)) (q (w 0x84c2cf87470c3a 0x134c28b803483bf 0x2bb40bc8307029a 0x8b405a861b0f2e) (w 0x44c2ad816f0306 0x4fc3d38789084e 0x2c00c84ab09a2 0x197c320868d02ce))) (q (q (w 0x1ca439e88bf0e8e 0xdfc109859f0e86 0x2d4c1fd855a806b 0x2b2c226413f806a) (w 0x88444c87e3034e 0x1d1c320813f0f4e 0x4fe01a859f0082 0xea401c8285077d)) (q (w 0x302c0cc8397073e 0x4a426a81fb09b2 0x9343bf84b30656 0x4fc111822716d6) (w 0x190434685e5006a 0x235c3a3861d0cbe 0x24b402087430e52 0xdfc109859f0e7a))))) (q (q (q (q (w 0xd41f7855a806b 0xd420a855a806b 0x46a09fc009006b 0x46e09f87a70442) (w 0x2c84049818d14c5 0x1ca40ef82130f3e 0x1d1c3a1868d0c3a 0x241a049c11b0b3a)) (q (w 0x46e0498035027e 0x1cf408d854b0f25 0xd424680930b32 0x1e8c01b833a8127) (w 0x1f0201bcab9041a 0xdc45183dd029e 0xd60b380350126 0xb4c30f4037813e))) (q (q (w 0x43cc80c1006e 0xd601a8335006a 0x92c61182970491 0x6042cf87470d1a) (w 0x21dc12d8174806f 0x179447883ed01a6 0x34c4404093806a 0x179447883ed0126)) (q (w 0x34c4784093806a 0xfb401a809f8bca 0x215c1e78aa48237 0x37c0b6413f81a2) (w 0x44c27c800d0946 0xd408d80a30742 0x7ac44040938126 0x24e1f680350126)))) (q (q (q (w 0x16dc2558b8304ed 0x28b42ea8acf02d6 0x1e1427d8aa102e2 0x1e7c02083290d2a) (w 0x1cf446b87470d1a 0x28e2cb8745126a 0x28c36d84fb0c99 0xddc39e839f11ae)) (q (w 0x1e7c379859716de 0x24c1f685e50082 0xfb401a80d3006a 0x1a8c28d86708147) (w 0x183c2e38c230202 0x19bc53e8b4901b6 0x1e4c2cb87470c82 0xfc583883707da))) (q (q (w 0x26143a3868d0302 0x165c39e892d0e76 0x37e05188770f36 0x7c414c829d0cc9) (w 0x7fc28181d28227 0x36c38d8113033a 0xf92089c66f0c5a 0x31145918819027e)) (q (w 0x24c2f2811305e6 0x37c25b8879106e 0x24b43a386410d1a 0x165c3a187290e7a) (w 0x2c4a06fc0a30f36 0xa7427d8aa102d6 0x36c3ae84bf0502 0x1cf4346864111ae)))))) (q (q (q (q (q (w 0x1f5c3cd859f0e8e 0x28c43c80df090e 0x31e2049c0350126 0xdc051c2eb0b0a) (w 0x26406884750b8e 0xde2cc873b08ea 0x28da03dc02900f5 0x334242831101e6)) (q (w 0x2660538a450b0a 0x23c4574847f1669 0x2ec11f8a5e814f 0x5443c680a70206) (w 0x1904394814f0296 0x17942cf87470e86 0x111a053c093006a 0x11d43ce80a10146))) (q (q (w 0x1ec01983c68143 0x16640508033860e 0xd4005802b044a 0x53c053840f08ea) (w 0xca015c0930296 0x2b0a019c40f08ea 0xac0198055006e 0x103c0a7814b02a2)) (q (w 0xd40058093014e 0x21f406987a28057 0xce01583ed006a 0x1f0201bc40f006d) (w 0x6f458381db04ae 0x153462d803f030a 0x1e8c03988910302 0x24b43a3865f0d1a)))) (q (q (q (w 0x167439d89850e7a 0x5443c04093814a 0x1be05287a300de 0x1f7c04c80810f81) (w 0x24c444807b00de 0x11d405287a300e6 0xd4005802b0066 0xd406987988057)) (q (w 0xce000802b10ce 0xd610c83d50e5d 0xae015808f0065 0xce44087c910ed) (w 0x1be4468b310fb1 0x4203dc0b50efd 0x4651282bb02b6 0x25345fc84c91941))) (q (q (w 0x60458b844b094a 0x1cec4c2873d117e 0x9445c7807a8103 0x2d3c0b7855b13be) (w 0x1d1c30e865f0082 0xdfc2cd873d117e 0x6ec53c8afa80f7 0x1d1449a800b00f6)) (q (w 0x1ee14b802b0b36 0x1ec047c01103d5 0x151c00582fb013a 0x2b203dc2970056) (w 0xdfc01c80ef0182 0x89c39e892d049a 0x166c3a3861d0426 0x89c3bf832b0332))))) (q (q (q (q (w 0xdfc1098223049a 0x187432f868d0082 0x17245ba892d0e8e 0xe62cd873d11ae) (w 0x197c0c9802307d5 0x166c39e892d0e8e 0x188c1cc80748047 0x182c0e0817f16de)) (q (w 0x12b415981951786 0x17542b885b705ba 0x197c02085d114a6 0x235c2e48b750e8e) (w 0x166c39e8b770046 0x10414e80588127 0x12b45e6405984a2 0x2dbc1bb81e70db6))) (q (q (w 0x1640ee81950de6 0x1045bb80d30126 0x24d449687470cbe 0x235c2e48b750e8a) (w 0xe601c859b0e7a 0xe40b585071069 0x17941f6859b0e7a 0x404e403980f6)) (q (w 0xe601585470072 0xcc4338ca90021 0xac00582fb1102 0x7d2008c8790b36) (w 0x16643380338bca 0xe601580390002 0x2b0c0a5815100a9 0x2c5c0a7879d00ab)))) (q (q (q (w 0x145c2cc873b130a 0x27423a85fd0a5e 0x1ee01580010a8e 0x2e7201cc2970072) (w 0x92c28b82eb01a2 0x1a340c08207060a 0x153c2fe40938e8e 0x441778a250126)) (q (w 0x1dfa04cc5970056 0x1042598223049a 0x235c2e48b75125a 0x1e72050c5970e7a) (w 0x8c0508bab01a6 0x151c2f2809302c6 0x2642cb80010056 0x36c3ce40938072))) (q (q (w 0xbbc01940998fb2 0x1eea019c02b0126 0x1f640588019002a 0x223444282bb16a6) (w 0x151c32080410016 0x1d1c3468c470056 0xc440b040158b2e 0x218c20681fd0322)) (q (w 0x14bc59e89b711d2 0x1a3447a80d1002a 0x151c2f285970e8e 0xbbc000809f0056) (w 0x2b3c2568c2c802b 0x6041228195007e 0x235c3a3865f0d1a 0x165c39d89850e7a)))))))) (q (q (q (q (q (q (q (w 0x27e15680988127 0x14bc59e88e916b9 0xac2ca8093013e 0x24e0688039002a) (w 0xa40ec8391002d 0x11f42fa848f001a 0x7c404984450906 0x542e48b750046)) (q (w 0xcc01c802b0016 0x1cf446b87470d1a 0x362cb8745126a 0x7d200bcc47051d) (w 0x27401585e5001a 0x36000802b0a8e 0xac2a380150139 0x71c2e640158002))) (q (q (w 0x2c59c4023958e 0x2b4404c40338056 0x151c04e8033090e 0x9140c080290056) (w 0x8c2b885b1085a 0x340dd8039002a 0x235c3a3868d0002 0x2740fa85970e7a)) (q (w 0x401585470bca 0x7c43ae879c801b 0x221401481bb013e 0x2db415580128067) (w 0xcc29785210052 0x87c346864100f6 0x3404e85990e8e 0xac2a3800b0002)))) (q (q (q (w 0xeac442400d8072 0x382014c4e909d6 0x2d3c268806f037e 0x1d1c30e800d1952) (w 0xa404782970b36 0x340058015052e 0x1cec4c2873d117e 0xac2a3809d0b36)) (q (w 0xa5c00b40298002 0xa443b80111102 0x1d1c346802b0016 0x4d409440118b36) (w 0x2843bf81d70656 0x1041bf8223049a 0x2dd449687470d1a 0x1cf446b869d0b92))) (q (q (w 0x93c3ec40178b36 0x1e7402e81a70053 0xce020802b0a8e 0x20426484251435) (w 0x6145bb84a501a6 0x1a7400b80330302 0xac2a385e516ea 0x1d1c3468041001a)) (q (w 0x1cf446b88bf125a 0x42cd873b130a 0x400880590b92 0x2ebc04840118056) (w 0x17f444c8583090e 0x27414b87c90bf2 0x442978547002a 0x1d1c32080010056))))) (q (q (q (q (w 0x6bc2cd8745126a 0x2de200ac0110056 0x15dc129824503ae 0x286c529807f031a) (w 0xce49682dd09c6 0x1e5c19b84d7026d 0x1a7404e80d30066 0x1a3446b8a1116ea)) (q (w 0x5c3a3873d0e8a 0x151c00585e50b36 0x4008800d0056 0x219a00ac0150b92) (w 0x1794000801502c6 0xac00884b70a8e 0x14bc29080128023 0xdc3cb40138352))) (q (q (w 0x53c00840158f3a 0x60401f8a1a802f 0x1d1c34684750f3a 0x1cec4c2873d125a) (w 0xac2a3809d0b3e 0x1ea019c0110002 0x27401cc21f052e 0x167c000802b0a8e)) (q (w 0x27c03d403f8022 0x1cc01f8ac301fe 0x1d1c32080170066 0x216200bc0110b3e) (w 0xac2a3809d0072 0x5c008859f0002 0x26c01b80548067 0x27400b80150066)))) (q (q (q (w 0x44000802b0a8e 0x11d40098b38802b 0x27400681f70016 0x44000802b0a8e) (w 0x3c08f400d802a 0x14c02b83150286 0x461838692801f 0x1e6a009c2e502e5)) (q (w 0x31f43dd4015834a 0x51c0a68050802f 0x169c26f8319009a 0x1c406080170b1e) (w 0xae63e8858802f 0xce03884c10f39 0x1a200cc6390031 0xf4c52e403785be))) (q (q (w 0x2e4010801b000a 0xf541e98242800b 0x24b45188a2e8037 0x1e0c3a0802192ce) (w 0xe63d280c10292 0xe43f080210031 0xda00cc7a50182 0x6e201bc2df0c02)) (q (w 0x2c15240398016 0x14600584a8807f 0x82a029c00b066d 0x2c5b640558016) (w 0x166005829080af 0x9ea02ec00b01e1 0x2c27940698016 0x2e00582ae80df)))))) (q (q (q (q (q (w 0x150a03dc06d01f1 0xc1c01740819252 0x23e4938a2e805f 0x288a048c3931945) (w 0x2232049c0e901ca 0x55204fc7bb08f2 0x1e72050c0730182 0x28e0d280710192)) (q (w 0x1e5c06080710055 0x27341f5402b8146 0x5600a88568147 0x299c1f2801b1761) (w 0x28c31c863d125a 0x604044401b80e6 0x8ba044c61d0d1a 0x2952015c0190056))) (q (q (w 0x6943ce89f3187e 0x29e2c785bf00e2 0x1aac04f810f0681 0x221444483a3006e) (w 0x1bdc4ec40378182 0xc6c55e409f8c82 0x15cc04f88910036 0x18dc496898507ca)) (q (w 0x1cc081895d0c72 0x6e03880c1006e 0x6c3d189e10f4d 0x2ac3cb401b814e) (w 0x1e4a00dc0710036 0x2f406d822b0986 0x1c443b82130302 0xac00d8014806f)))) (q (q (q (w 0x81200ac0190822 0x1c411a401b8142 0x22c09787a68057 0x6e00a80190036) (w 0x22e00a808b0031 0x217c04581b310c5 0x64038801b10b2 0x1b4438784428037)) (q (w 0x122044c0890302 0x1e743d1851900ce 0x6c0d287a900e2 0x6dc43140678032) (w 0x540338857004e 0xfbc01b40678036 0x6c00c879b00e6 0xadc51d403780ce))) (q (q (w 0x1c423a80cb0452 0x22c01b88568117 0x6400a801b00ce 0x6e0478b16802b) (w 0x25f411683730d6d 0x19fc3dd8017087a 0x28bc00280130c72 0x1c4442888f0042)) (q (w 0x30417080410426 0x84c00d40058826 0x146406080888027 0x14455888d1132) (w 0x10418c80a500e2 0x4c06383f0800b 0xa7c019852909fe 0x1ea428c80490536))))) (q (q (q (q (w 0x1c4002879f0f3a 0x5418c80a50032 0x5f407b8012800b 0x60428c816f03c6) (w 0x9c3cd88771106 0x104c0388005008e 0x5418c80a50032 0xc640d080a4800b)) (q (w 0x6cc3ce40138182 0x6403880050026 0x1600a8319014a 0x2952009c2ff0fb1) (w 0x1c400984a50562 0x16fc34085bf0b1e 0x1c406e85a28027 0x4e0098319014a))) (q (q (w 0x1e9c0ac828b01f9 0x1e7426081b309f2 0x4c18c80a500e2 0x1600c8015000a) (w 0x1ea2009c1a500ed 0x13400981a50192 0x5600c80050a8e 0x16142e2800f0819)) (q (w 0xac34082ad035a 0x51c0058487186e 0x34406d83fd00e2 0x2c06080bc8017) (w 0x13403982130302 0x151c02680130a8e 0x1c0c383846a8017 0x1e7c3ce89f302ba)))) (q (q (q (w 0x13400a80710016 0x68c00c80050a8e 0x1600285470032 0x118c60c89ad0119) (w 0xfe445a400b87a2 0x3e454844f0b66 0xab402984891755 0x5600488a68027)) (q (w 0x1e6200bcc6510c9 0x12c43982730cf2 0xbec00dc019000a 0x31c4b284ca8043) (w 0x84139801b07a2 0x1edc22c87888037 0x149200dc01b000a 0x84c07182fb0102))) (q (q (w 0x219c3dc807110ee 0x64002801b0f36 0x150c0a581ec8037 0x2e42f08677119e) (w 0x21cc139807110d2 0x8600c80050096 0x123400c8009008d 0x2162015c01b004f)) (q (w 0x233c31f854312f6 0x38c2f086770cfe 0x6403880210172 0x8600d802b04e6) (w 0x9c002849d0f31 0x133200dc01b0042 0x8600c8071000a 0x82013c1b300ed))))))) (q (q (q (q (q (q (w 0x6c18c80a5093a 0x1004084401b8056 0x1eec00287b70f12 0x6e00d801900e2) (w 0x1417d804b10e5 0x5c44740218032 0x3043558042802f 0xae00d800510ce)) (q (w 0xfbc084403388b2 0x1c4015803310ee 0x9c010402b8032 0x1e8a010c02b0032) (w 0x21f4002886f08b2 0x53c00d40218042 0x64001801b8042 0x18844014003800a))) (q (q (w 0x8622788c9016e 0x6402684e70005 0x1da001c01b0a8e 0xc3cc8019059a) (w 0x6c2a3804d000a 0x114c2f540038032 0x2444c40058a3e 0x6e00488728033)) (q (w 0x1ba2013c0090f4d 0x57c233839d003a 0x1cf44968469179a 0x22aa00ec7451422) (w 0x262c43c402b801a 0x343f2403389d6 0x10e0068882806f 0xac00680091105)))) (q (q (q (w 0x12662780028057 0x215a025c00d10e9 0x6443c40538012 0x19e00687c68033) (w 0x2064f685051735 0x18740e5814f0801 0x1e6c00185990e8e 0xd443c540898092)) (q (w 0x13443c4808b828e 0x12400687a90112 0x1941c240038006 0x1cec47c83248093) (w 0x1a5a032c7451422 0x226125824702f6 0x22414c829d0cd5 0x22602083430cc6))) (q (q (w 0x235c0208021012d 0x1cec47c88c90e7a 0x38c2cd8745126a 0x20240958ae48043) (w 0x1a8451183d91386 0x82046c0e30082 0x1cec47c848d0066 0x233c60d40218b36)) (q (w 0x13dc2f382448067 0x2f7c635408f8ae2 0x414007829f092e 0xc2d985e501c6) (w 0x25e0018232801f 0x4ca04fc003046d 0xc11c40a18006 0x2ae0018230814f))))) (q (q (q (q (w 0xa32056c00304ed 0xc16340b18006 0x2de001821a816b 0x14205cc0030aa5) (w 0xc0e640518006 0x31e00182da8183 0x34a064c0030615 0xc0f940cb8006)) (q (w 0x34e001838e819b 0x23c206ec003050d 0xc08e40df8006 0x396001831681c3) (w 0x73a074c0030595 0xc07340ef8006 0x20e001808281cf 0x452078c0030259))) (q (q (w 0xc09140f38006 0x3f6001811081ef 0x7c2001c0030405 0x2f1c18240ff8126) (w 0x23c47c85ef0496 0x26143a3868d0302 0x243f1408f8e76 0x5ec232813a8207)) (q (w 0x1d745928b3702fe 0x36c150851511de 0x23e43a386410d1a 0x2182082c59b0e76) (w 0x229a084c87118ca 0x14c4314047808e 0x43e1ca872c80a7 0x44659185a50b41)))) (q (q (q (w 0x44e0ff81fb0cd1 0x16e433682411379 0xe7451188390d6a 0x5ec33481c502d2) (w 0x43c4f78a1302fe 0x1d1c32f873d0226 0x1cc2cc87430e52 0x3541e5410f8222)) (q (w 0x45607287a481ab 0x21c208dc0e51115 0x10c43f411d8386 0x12e02588708087) (w 0x47e3d2800d0f51 0x1e0c08386ad00f5 0x36c0a781511866 0xf446198a5c820f))) (q (q (w 0x19e25f80668247 0x24b45c08b770475 0x4ae0b283608253 0x253a096c1d11851) (w 0x15d439e8b770b9e 0x117423283e1042e 0x36c59281e111de 0x1454150873b11f2)) (q (w 0x4be2cd87470d1a 0x2de40fc805f1445 0x1dfc26281971696 0x12b4253803506da) (w 0x8c06783e305ca 0x16cc5bb825d145a 0x1a343cf80410f4e 0x235c49687470cbe)))))) (q (q (q (q (q (w 0x24d439d88f90e7a 0xd6065859d0e8a 0x25202fc0cb0115 0x2d41ac82e305f2) (w 0x109410a8aa88117 0x60458b8bf9094a 0x26143a3868d0082 0x10a407b40958e76)) (q (w 0x175c1f4803f0072 0x15ac299850b0a1a 0xf6c24c83910ad2 0x2d426b830703de) (w 0x2d0404a40398172 0x22fc06584a50992 0x16743a289350e7a 0x10a42858440807f))) (q (q (w 0x2dc2e182650006 0xe40778055056a 0x2d426b830707b6 0x2f345f640038172) (w 0x128c27182c30073 0x1e74001879705ba 0x1043d1808b007e 0x172439e892d0f3e)) (q (w 0x23ac3c580350172 0x16743a2893500be 0x13f44ea40038196 0x14042403f85c6) (w 0xf8c4ea856f09fe 0x4aa002c03f125a 0x15d410b80a71802 0x2cc53a82110ae2)))) (q (q (q (w 0x29d202ac0410152 0x1541f28ca70aee 0x66c0bf807480ab 0xc84089816b098a) (w 0x189431a80550536 0x24b432f83430cc6 0xb9401f8c71117e 0x1d1449a88eb000a)) (q (w 0x1d1c346873b11f2 0x32c020859d0e7a 0x15649a8b40807f 0xbb402a82dd007d) (w 0x1e244758003000a 0xd405a80b900be 0x1d1c346879f0082 0x24d439d88f90e7a))) (q (q (w 0xe065859d0e8a 0x129c348836d0159 0x7c420e8bcd0412 0x8c0708ad50476) (w 0x1a345648bb70b9a 0x23e446b892d0e8e 0x2ddc09785b30e76 0x19a2002c59d0e7a)) (q (w 0x15dc30684ad0566 0xa845398104806b 0x1e6c41b82f3007f 0x1562ce87470d1a) (w 0x11742ba82170d3d 0x7c42168c010a3e 0x49c47783e10eba 0x190434680db0542))))) (q (q (q (q (w 0x23e439e88bf0e8e 0x30c02fc59d0e76 0x1e6c43c883700aa 0xfc0a487d680ab) (w 0x16743a3868d106e 0x1e6c3dc819f0ef6 0xb944f284c880eb 0x8645c580d4810b)) (q (w 0x19a4332860d0412 0x6d404381210fea 0x1adc2b78a430a3e 0x10f403a808507ca) (w 0x21e441b8055188a 0x1d1c320868d0f36 0x23e439e88bf125a 0x16743a187290e76))) (q (q (w 0x32c43340038006 0xe00180558f32 0xc3d280cb10fd 0xbac07a824a8007) (w 0x604203840501a2 0x1fc06386a680eb 0x2840a682dd0ed2 0x32c043c0f1009a)) (q (w 0x1fc0a487688117 0x20c19886a70f16 0x20e2041c2dd0b66 0x25f450d8bf7018a) (w 0x159c27c832d0e02 0x115c24883910736 0x1da428b81490f16 0x24403f8049162e)))) (q (q (q (w 0x31c37786a70e0e 0x1e9c05c80ef01e6 0x1e2416e879f0106 0x28403887a30f3a) (w 0x32c001808b009a 0x20e0c0818880ff 0x1c443b81470fae 0xc3cd804d00e6)) (q (w 0x25743cd408b80fe 0x311416e879b00e6 0xc03f804d0116 0x37406984de80ff) (w 0x256050808b80e2 0x154001807f0a8e 0x1fe06081768007 0xe0c12882751181))) (q (q (w 0x2f8446f85571602 0x2b62d9844f17f6 0xee0f280410075 0x1e92059c2fb0005) (w 0x2b400740b58002 0x38c0108041112a 0x3e00180b3016a 0xc00780250099)) (q (w 0xa007c003008a 0x1b4c02640218002 0x8443f807110ee 0xc007879b01c6) (w 0x2b8411e88e68043 0xf444c288f90e5e 0x146425282fb0b66 0x443f807110ee))))))))) (q (q (q (q (q (q (q (w 0x3e010800f0006 0xbec007874d0835 0x253a001c0210006 0x7c4eb400f8102) (w 0x91c25c809315d6 0x4e435a8217048a 0x16cc25280810b9e 0x2b5422e8465121a)) (q (w 0x22fc3a3868d0542 0x23e44c2873d11ae 0x16643a28a110e76 0xc4047879c803f) (w 0x3fa010c003081e 0x6740bd825507e6 0x9615081870d6a 0x1e5a018c50504b9))) (q (q (w 0x145c0128021003e 0x2434222846508ba 0x1e7c02082a10e62 0x1d1c32f868d0b66) (w 0xc42cc873b11f2 0x1e6400180270f46 0x1e6408a80031306 0x10401f401f8006)) (q (w 0x862cc87470d1a 0x7c010814b0205 0x13ac09740218006 0x262012c041024e) (w 0x6c416b81390022 0x2c1c13683eb07a6 0x145db80230176 0x24b43a3868d091a)))) (q (q (q (w 0x1cec47c898511ae 0x16cc00183c3081e 0x1042cc873d16ee 0xc60a580028023) (w 0x329c1f580230069 0x9b421e8085022e 0x42011c0bb160e 0x52c3ed40118062)) (q (w 0xc01080250022 0xe42714011803e 0x2d8c17a8bc90946 0x123402982dd00e6) (w 0x24b4020801f0006 0x16643a28a110e7a 0x3c25d40218022 0x7842ba82170b9e))) (q (q (w 0x16a4275846508ba 0x10409387310a2a 0x235c45f87470d1a 0x3e2d985990e7a) (w 0x104001848d0009 0x1cf400f88bf00fa 0x8c00880210b32 0x4401085b300fa)) (q (w 0x190449688bf11ae 0x7c2cc87470e7a 0x139400140058082 0xc640524005800a) (w 0x57c5974011800a 0x4a45c08b770076 0x1234007807300ca 0x7c42f8891108a))))) (q (q (q (q (w 0x1cec47c873d125a 0x2445180110b32 0x11a002c0050006 0xc24680050012) (w 0x16402783b0801f 0x5443c14011970e 0x29cc345863f00f6 0x1f8406d814f1866)) (q (w 0x18ec03c40218296 0x54407c84450f06 0x262402d801106b2 0xebc017830701b2) (w 0x36c15080210236 0x52c3e18c330fc2 0xc6420783c3029e 0x4644a80410006))) (q (q (w 0xc8c2bb83750259 0x24b44678a670b52 0x5fc31c86370c7a 0x62408080830cea) (w 0x1f8416e80db00e6 0x7c007801110c2 0x394001814b000a 0x53c001400f8006)) (q (w 0x7c06b87d48023 0x52c00780110f6e 0x394450400f8006 0x3c4378003000a) (w 0x12007c001000b 0x3e018800f1566 0x40200fc07f013d 0x1842d040219022)))) (q (q (q (w 0x1e5a011c02111da 0x1403b81a3059a 0x8440664025801e 0x2b0c01480f10d92) (w 0x31940d5820f0152 0x14007804d00e2 0x13fc25a4005804a 0xa54002400f82d6)) (q (w 0x9e0138002804b 0x324199802d014d 0xf8c05480bb05ae 0x17450e83cf07ca) (w 0xc1c0e48b8718f6 0xa623b840f1292 0x43c334856d0369 0x1cc06a873b11f2))) (q (q (w 0x4442cc87470c82 0x7421f402d800a 0x3541ce802d14fe 0x1cc5b1800f05ea) (w 0x40c014805315fe 0x9c004888d00be 0x1d1c32080410036 0x284439e88bf125a)) (q (w 0x1cec47c80190e8a 0xc24680050b32 0x25400a400f804a 0x1400d8547001e) (w 0x14035800f8006 0x6651c8004802b 0x145457b8179109d 0x1604489401b8542)))))) (q (q (q (q (q (w 0x760028003091a 0x74222801b1225 0x1d643a6868d11f2 0x123420783070836) (w 0x1e9400c811b000a 0x14098800301ca 0x3c00a800301ca 0x5400c811c8037)) (q (w 0x4007c00f0036 0x6617d800e802b 0x3c1f680310869 0x1da00ac0150bca) (w 0x5400280191472 0x1eec00587aa8037 0x7a2005c00f000a 0x3c008800b07a2))) (q (q (w 0x1c400d84fb0b66 0x52c00c8005002a 0xbac4a140038006 0x2d9c5bb86ec800b) (w 0xc61d81168017 0x460b280e8801f 0x178c0bc80051115 0x2324228818b174e)) (q (w 0x5e414b8ada800b 0xbac31b818b0d5e 0x1144461852f0202 0x7b408487e11116) (w 0x3194065401587da 0x6e00187a88033 0xc4418019111d 0xc06580428033)))) (q (q (q (w 0x2fbc59382a6803b 0x9e05480e6804b 0x317c53982f709dd 0x23a414b80748053) (w 0x1c7c0ea402d8bfa 0x1b64011829d0e16 0x38c63084510052 0x8e0018c5f05ee)) (q (w 0xdb40fc80bf0119 0x2c7c54f88cf1192 0xf445f7806d0c6e 0x9c488402981c6) (w 0x318422880eb0daa 0x53c06d8066804f 0x400e814b006e 0xc642a3804d023e))) (q (q (w 0x18dc03d402f8006 0x36c28b87830066 0x30cc3f0802d02a2 0x103c04d814b08ea) (w 0x60408f8871003a 0x13401788a9094a 0xb600183190a8e 0x10401180290e4d)) (q (w 0xbec01788950302 0xb425283d101da 0xc642a3804d023e 0x53c43f40238006) (w 0x151c026802f0046 0x147419740238632 0xfb40718023005f 0x151c026811f005a))))) (q (q (q (q (w 0xda011c0030632 0x19040a5805b16aa 0x1d1c025801d01b2 0x223c2cc800109ae) (w 0x151c026811f1152 0xb600180230632 0x15a422880050ec9 0x135c3f0887f003a)) (q (w 0x4c03780570a5e 0x8c016800d1116 0xc642a3804d023e 0x53c00740058006) (w 0x32c00e802b09f6 0x1405288a90002 0x6001811f0632 0x1e0c39581450fc1))) (q (q (w 0xc6425287870052 0xbec44a887f0302 0x4006811f003a 0x7407181230006) (w 0xc000800d023e 0x2940838912801f 0x60408f8319000a 0x4006800f091a)) (q (w 0x2fc504400f8006 0x2974005891b015e 0x107a005c2fb07a2 0x1cac27d87e1004a) (w 0x29443f801d05f6 0x3408f8319000a 0x7a009c0030002 0x16140038af10d06)))) (q (q (q (w 0x52c1e38c7b143a 0x11d401e814f060e 0x233c0444007881e 0x118422d816b16ee) (w 0x842a086390c6e 0x38c03682010df6 0xbc0a78012803f 0x4c003804b01c6)) (q (w 0x4006800f1116 0x220a000c003023e 0x6c43a80cb01ca 0x22c02a40078006) (w 0x284058800510a2 0x104005400f8002 0x223c3c380e3113a 0x14052800100e2))) (q (q (w 0xc007801b0632 0x53c61d8a5c8017 0x6c071800b1106 0x2e001800f07a2) (w 0xea428b860711fd 0x5245748769155e 0x1294013878b055a 0x1dc3cd84fb0302)) (q (w 0xbec18c8005014a 0x2c40058851001e 0x1dea005c0010142 0x2943958879003e) (w 0x3c17d8319000a 0x405080b110a2 0x9405240138016 0x2c0078319000a))))))) (q (q (q (q (w 0x13ec1798341003f 0x14052814d0026 0x4e00782fb0632 0x1daa010c72b0231) (w 0x7c28e87ab0292 0x38c00984fb0042 0x28405888510016 0x29400782fb0002)) (q (w 0x4c08c8319000a 0x3c428800b01c6 0x600080b10142 0xf041db855d02ad) (w 0x1440638706800b 0x2e28b8537162e 0x49441c839b06c9 0x286c5fb85d3018a))) (q (q (w 0x25f43aa80910092 0x275438086ff0d4e 0x3e16e832d068e 0x3ec34080a90021) (w 0x1e343b481530146 0x13e42b38391000a 0x1a43c4800b001e 0xb3426f809d010e)) (q (w 0x28403b82dd031e 0x1e6c3cb80dd00e2 0x1e7c00d80df023e 0x502002c0030002) (w 0x220c00c80cb00e2 0xc002800110ca 0xe9420f80148017 0xf4408587151142)))) (q (q (q (w 0x7416e807305f6 0x14000886110fe 0x2f2005c00b001a 0x25c06d80a90422) (w 0x28407882f30156 0xb7408681650302 0x151c026807310ee 0x32c03880dd09be)) (q (w 0x2c407e841707da 0x3e00280010016 0xb740078c4512b9 0xfb402680cb00e6) (w 0x3f426f84170a8e 0x2c03880b101ba 0x1e62002c001000a 0x1e5c03b80e5059a))) (q (q (w 0xc0028001023e 0x22ac03188a88017 0x10444e8865144e 0x400580050012) (w 0x53c00240098006 0x21840058073027a 0x260008009001a 0x2c0008017000d)) (q (w 0xe001800900e2 0x53c369820f0f75 0x137c2a3804d013a 0xc0a580dd03da) (w 0x2c004807101ca 0x1000a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h32 h42 h44 h46 h50 h52 h58 h59 h64 h76 h80 h96 h106 h114 h123 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755178 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4005,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u20 Z1201 20),Z2201,Z3317⟩,⟨⟨Z309,Z4139,Z309,Z309⟩,Z1536,Z2424,Z3570⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1791,Z2767,Z3782⟩,⟨(R u27 (R u20 Z945 20) 27),(R u101 Z1985 101),(R u121 Z2934 121),Z3914⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4043,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1288,(R u37 Z2291 37),Z3347⟩,⟨⟨(R u65 Z437 65),Z4162,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1572 27),(R Z2482 u128 128),Z3645⟩,⟨(R Z670 u69 69),(R Z1841 u52 52),Z2815,Z3825⟩,⟨(R u21 Z1049 21),Z2026,Z3092,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4092,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u27 Z1355 27),(R Z2377 u106 106),Z3439⟩,⟨(R u42 Z475 42),(R u96 (R u80 Z1649 80) 96),(R (R Z2619 u52 52) u59 59),Z3692⟩,⟨(R u80 Z756 80),(R u37 Z1885 37),Z2855,Z3861⟩,⟨(R u21 Z1080 21),Z2053,(R u121 Z3137 121),Z3957⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4111,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 Z1490 85),Z2400,Z3517⟩,⟨Z521,(R u50 Z1728 50),(R (R Z2697 u84 84) u114 114),Z3739⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),Z2897,Z3883⟩,⟨(R u21 Z1142 21),(R u42 Z2126 42),Z3209,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4009,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1222 96),(R Z2220 u123 123),Z3322⟩,⟨⟨(R Z348 u69 69),Z4150,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1541 96),Z2428,Z3577⟩,⟨Z622,Z1800,Z2777,Z3787⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1996 101),(R u121 Z2942 121),(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z61,Z4047,Z61,Z61⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2311 101),Z3375⟩,⟨⟨Z459,Z4166,Z459,Z459⟩,(R u96 Z1587 96),(R u50 Z2548 50),Z3654⟩,⟨(R (R Z694 u16 16) u46 46),Z1845,Z2829,Z3829⟩,⟨(R u85 Z1060 85),Z2031,(R (R Z3100 u123 123) u128 128),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z113,Z4097,Z113,Z113⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2385,Z3454⟩,⟨(R u42 Z479 42),(R u37 (R u1 Z1672 1) 37),Z2639,Z3708⟩,⟨(R u96 (R u80 Z811 80) 96),(R u101 Z1891 101),Z2862,Z3866⟩,⟨(R u85 Z1103 85),Z2057,Z3158,Z3961⟩⟩,⟨⟨⟨Z156,Z4126,Z156,Z156⟩,Z1506,Z2406,Z3524⟩,⟨(R u27 Z529 27),(R (R Z1763 u106 106) u114 114),(R u37 (R u21 Z2710 21) 37),Z3757⟩,⟨(R u20 Z895 20),(R u101 Z1933 101),(R Z2910 u128 128),(R Z3895 u76 76)⟩,⟨(R u85 Z1156 85),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3231,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1235,Z2255,Z3328⟩,⟨⟨Z369,Z4154,Z369,Z369⟩,Z1545,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3601⟩,⟨(R Z644 u5 5),Z1811,Z2799,Z3810⟩,⟨(R u20 Z995 20),Z2011,(R u121 Z2976 121),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1335,Z2358,Z3424⟩,⟨Z465,Z1599,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3661⟩,⟨(R u80 Z701 80),Z1865,Z2838,Z3835⟩,⟨(R u85 Z1066 85),Z2044,Z3105,Z3947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4101,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1449 21),Z2389,Z3465⟩,⟨Z512,(R u101 (R u65 Z1698 65) 101),(R Z2645 u123 123),Z3715⟩,⟨(R u96 (R u80 Z823 80) 96),(R u101 Z1896 101),(R (R Z2880 u52 52) u64 64),Z3875⟩,⟨(R u85 Z1111 85),(R u57 (R u42 Z2067 42) 57),(R (R (R Z3181 u46 46) u58 58) u64 64),Z3968⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4130,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1518,Z2412,Z3546⟩,⟨Z551,Z1773,(R u101 (R u85 Z2736 85) 101),Z3761⟩,⟨(R u50 (R u20 Z899 20) 50),(R u101 Z1939 101),(R u57 Z2925 57),Z3901⟩,⟨(R u85 Z1168 85),Z2188,(R (R Z3236 u59 59) u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2272 u76 76) u106 106),Z3335⟩,⟨⟨(R u1 Z417 1),Z4158,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u27 Z1565 27),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3610⟩,⟨Z656,Z1818,Z2811,Z3820⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2020,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4086,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1339,Z2370,Z3433⟩,⟨Z471,(R u96 (R u80 Z1640 80) 96),Z2613,Z3670⟩,⟨(R Z747 u16 16),Z1869,Z2842,Z3854⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2048,(R u57 Z3117 57),Z3952⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4107,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1467 21),Z2394,Z3510⟩,⟨Z517,(R u42 Z1723 42),Z2681,Z3721⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,Z2886,Z3879⟩,⟨(R u21 Z1132 21),(R u57 Z2080 57),(R Z3205 u128 128),Z3974⟩⟩,⟨⟨⟨Z261,Z4135,Z261,Z261⟩,(R Z1524 u32 32),Z2416,Z3564⟩,⟨(R (R Z586 u16 16) u28 28),Z1784,Z2753,Z3775⟩,⟨Z936,(R u37 Z1961 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3908⟩,⟨(R u20 Z1188 20),(R (R Z2195 u44 44) u59 59),(R (R Z3259 u123 123) u128 128),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4006,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1206 u32 32),Z2205,Z3318⟩,⟨⟨Z318,Z4140,Z318,Z318⟩,(R u96 Z1537 96),Z2425,Z3572⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1796,Z2768,Z3783⟩,⟨(R u20 Z946 20),(R u101 Z1986 101),(R u121 Z2939 121),Z3915⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1294,(R u37 Z2296 37),Z3351⟩,⟨⟨(R u65 Z443 65),Z4163,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1577 u32 32),Z2488,Z3651⟩,⟨Z671,(R (R Z1842 u44 44) u52 52),Z2823,Z3826⟩,⟨(R u21 Z1050 21),Z2028,Z3093,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u27 Z1358 27),(R Z2380 u106 106),Z3445⟩,⟨Z476,(R (R u96 Z1654 96) u128 128),Z2626,Z3694⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),Z2856,Z3862⟩,⟨(R u21 Z1081 21),Z2054,(R u121 Z3138 121),Z3958⟩⟩,⟨⟨⟨Z150,Z4112,Z150,Z150⟩,(R u85 Z1493 85),Z2401,Z3519⟩,⟨(R u27 Z522 27),(R u50 (R u42 Z1729 42) 50),(R Z2698 u84 84),Z3750⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1912 37),(R Z2906 u128 128),Z3884⟩,⟨(R u21 Z1143 21),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),(R Z3210 u128 128),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4010,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 Z1223 96),(R Z2221 u123 123),Z3323⟩,⟨⟨(R Z352 u69 69),Z4151,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1542 96),Z2430,Z3578⟩,⟨Z631,Z1801,Z2793,Z3789⟩,⟨(R (R Z986 u84 84) u91 91),(R u101 Z1997 101),(R u121 Z2944 121),(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2317 101),Z3385⟩,⟨⟨Z460,Z4167,Z460,Z460⟩,(R u96 Z1588 96),(R u50 Z2551 50),Z3656⟩,⟨(R (R Z697 u16 16) u46 46),Z1849,Z2830,Z3830⟩,⟨(R u85 Z1061 85),Z2034,(R (R Z3101 u123 123) u128 128),Z3940⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4098,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2386,Z3458⟩,⟨Z491,(R u37 (R u1 Z1677 1) 37),(R Z2641 u123 123),Z3710⟩,⟨(R u96 (R u80 Z813 80) 96),(R u101 Z1892 101),Z2863,Z3868⟩,⟨(R u85 Z1106 85),Z2059,Z3167,Z3962⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4127,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1507,Z2408,Z3525⟩,⟨(R u27 Z531 27),Z1765,(R u37 (R u21 Z2716 21) 37),Z3758⟩,⟨(R u50 (R u20 Z896 20) 50),(R u101 Z1934 101),(R Z2911 u128 128),Z3896⟩,⟨(R u85 Z1157 85),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R (R Z3232 u59 59) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2257,Z3331⟩,⟨⟨(R Z374 u16 16),Z4155,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1546,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3602⟩,⟨Z645,Z1813,(R Z2802 u114 114),Z3813⟩,⟨(R u20 Z1001 20),Z2016,(R u121 Z2979 121),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1336,Z2359,Z3427⟩,⟨(R u42 Z466 42),(R u96 Z1633 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3663⟩,⟨Z704,Z1866,Z2839,Z3837⟩,⟨(R u85 Z1068 85),Z2045,(R u57 Z3106 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4102,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1452 21),Z2390,Z3467⟩,⟨Z513,(R u101 (R u65 Z1703 65) 101),(R Z2646 u123 123),Z3716⟩,⟨(R u80 (R Z825 u76 76) 80),(R u101 Z1898 101),(R (R Z2881 u52 52) u64 64),Z3876⟩,⟨(R u85 Z1112 85),(R u57 (R u42 Z2070 42) 57),(R (R Z3183 u46 46) u58 58),Z3969⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4131,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1519,Z2413,Z3550⟩,⟨Z556,Z1774,(R u101 (R u85 Z2742 85) 101),Z3762⟩,⟨(R u50 Z903 50),Z1958,(R u57 Z2926 57),Z3904⟩,⟨(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),(R Z3237 u59 59),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4038,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1268 121),(R (R Z2275 u76 76) u106 106),Z3337⟩,⟨⟨(R u1 Z420 1),Z4159,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u27 Z1566 27),(R u80 Z2465 80),Z3613⟩,⟨(R Z665 u69 69),Z1819,Z2812,Z3821⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2022,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4089,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1340,Z2371,Z3434⟩,⟨(R u42 Z472 42),(R u96 Z1643 96),(R (R Z2615 u52 52) u59 59),Z3677⟩,⟨(R Z748 u16 16),Z1870,Z2849,Z3858⟩,⟨Z1076,Z2049,(R u57 Z3118 57),Z3954⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,(R u85 Z1475 85),Z2395,Z3512⟩,⟨(R u27 Z518 27),(R u50 Z1724 50),Z2690,Z3722⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),Z2889,Z3880⟩,⟨(R u21 Z1133 21),(R u57 Z2083 57),(R Z3206 u128 128),Z3975⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4136,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1527 96),Z2418,Z3566⟩,⟨(R (R Z587 u16 16) u44 44),Z1785,(R u50 Z2764 50),Z3776⟩,⟨(R u27 (R u20 Z941 20) 27),(R u37 Z1969 37),(R u121 Z2931 121),Z3909⟩,⟨(R u20 Z1189 20),(R Z2196 u59 59),(R (R Z3260 u123 123) u128 128),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4007,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z1216 96),(R Z2217 u123 123),Z3319⟩,⟨⟨(R Z323 u5 5),Z4148,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u96 Z1538 96),Z2426,Z3574⟩,⟨Z618,Z1797,(R u50 Z2770 50),Z3784⟩,⟨(R u27 Z954 27),(R u101 Z1987 101),(R u121 Z2940 121),Z3916⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4045,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1305,(R Z2299 u46 46),Z3359⟩,⟨⟨(R u65 Z449 65),Z4164,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1582 96),(R u57 (R u50 Z2490 50) 57),Z3652⟩,⟨Z688,(R (R Z1843 u44 44) u52 52),Z2824,Z3827⟩,⟨(R u21 Z1057 21),Z2029,Z3098,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4095,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2382,Z3446⟩,⟨(R u42 Z477 42),Z1659,Z2630,Z3696⟩,⟨(R u80 Z805 80),(R u101 Z1889 101),Z2858,Z3863⟩,⟨(R u21 Z1083 21),Z2055,(R u121 Z3143 121),Z3959⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4113,(R u20 Z151 20),(R u20 Z151 20)⟩,Z1496,Z2402,Z3521⟩,⟨(R u27 Z524 27),(R u50 (R u42 Z1732 42) 50),(R (R Z2699 u84 84) u114 114),Z3752⟩,⟨Z883,(R Z1931 u46 46),(R Z2907 u128 128),Z3885⟩,⟨(R u21 Z1144 21),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3211,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4011,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1228 96),(R Z2222 u123 123),Z3325⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,Z1543,Z2435,Z3579⟩,⟨Z634,Z1808,Z2794,Z3791⟩,⟨(R u20 Z990 20),(R u101 Z1998 101),(R (R u121 Z2945 121) u123 123),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4049,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1313 u58 58),(R u101 Z2320 101),Z3388⟩,⟨Z462,(R u96 Z1589 96),(R u50 Z2560 50),Z3658⟩,⟨(R u80 Z698 80),Z1851,Z2832,Z3832⟩,⟨(R u85 Z1062 85),Z2042,(R Z3102 u123 123),Z3942⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1433 96),Z2387,Z3460⟩,⟨Z502,(R u37 (R u1 Z1678 1) 37),(R Z2642 u123 123),Z3712⟩,⟨(R u96 (R u80 Z817 80) 96),(R u101 Z1894 101),Z2869,Z3873⟩,⟨(R u85 Z1107 85),Z2060,(R (R (R Z3179 u46 46) u58 58) u64 64),Z3964⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4128,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1510,Z2409,Z3540⟩,⟨(R u27 Z532 27),Z1770,(R u37 (R u21 Z2719 21) 37),Z3759⟩,⟨(R u20 Z897 20),(R u101 Z1936 101),(R u57 Z2923 57),Z3897⟩,⟨(R u85 Z1166 85),Z2170,(R (R Z3233 u59 59) u64 64),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1242 57),Z2266,Z3333⟩,⟨⟨Z402,Z4156,Z402,Z402⟩,Z1551,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3604⟩,⟨Z648,Z1814,(R Z2804 u114 114),Z3816⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2017,Z3052,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1337,Z2365,Z3430⟩,⟨(R u42 Z469 42),(R u96 Z1637 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3665⟩,⟨(R u80 Z710 80),Z1867,Z2840,Z3840⟩,⟨(R u85 Z1069 85),Z2046,(R u57 Z3111 57),Z3949⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4104,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1456 21),Z2391,Z3508⟩,⟨(R u27 Z515 27),(R u101 (R u65 Z1704 65) 101),Z2678,Z3718⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1901 101),(R (R Z2884 u52 52) u64 64),Z3877⟩,⟨(R u21 Z1130 21),(R u57 (R u42 Z2074 42) 57),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3971⟩⟩,⟨⟨⟨Z163,Z4132,Z163,Z163⟩,Z1520,Z2414,Z3551⟩,⟨(R (R Z559 u76 76) u91 91),Z1775,(R u101 (R u85 Z2745 85) 101),Z3763⟩,⟨Z926,(R u37 Z1959 37),(R u57 Z2927 57),Z3905⟩,⟨Z1180,(R (R Z2193 u44 44) u59 59),Z3257,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1271 121),(R u37 Z2287 37),Z3339⟩,⟨⟨(R u1 Z421 1),Z4160,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u27 Z1570 27),(R u80 Z2468 80),Z3620⟩,⟨(R Z668 u69 69),(R (R Z1839 u44 44) u52 52),Z2813,Z3823⟩,⟨(R u21 Z1044 21),Z2023,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4090,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u27 Z1352 27),Z2375,Z3436⟩,⟨Z473,(R u96 (R u80 Z1644 80) 96),(R (R Z2616 u52 52) u59 59),Z3689⟩,⟨(R Z749 u16 16),(R u37 Z1875 37),Z2850,Z3859⟩,⟨(R u21 Z1077 21),Z2051,(R u57 Z3124 57),Z3955⟩⟩,⟨⟨⟨Z146,Z4109,Z146,Z146⟩,(R u85 Z1481 85),Z2398,Z3514⟩,⟨Z519,(R u50 (R u42 Z1726 42) 50),(R (R Z2695 u84 84) u114 114),Z3724⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),Z2891,Z3881⟩,⟨(R u21 Z1140 21),(R u121 Z2102 121),(R Z3207 u128 128),Z3976⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4137,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u96 Z1530 96),Z2420,Z3568⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1787,(R u50 Z2765 50),Z3778⟩,⟨(R u20 Z943 20),(R u37 Z1970 37),(R u121 Z2932 121),Z3911⟩,⟨(R u20 Z1194 20),Z2197,(R (R Z3262 u123 123) u128 128),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4008,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z1217 96),(R Z2219 u123 123),Z3321⟩,⟨⟨(R Z326 u5 5),Z4149,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u96 Z1539 96),Z2427,Z3575⟩,⟨Z621,Z1799,(R u50 Z2771 50),Z3786⟩,⟨(R u27 Z956 27),(R u101 Z1995 101),(R u121 Z2941 121),Z3917⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4046,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2304 101),Z3372⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,(R u96 Z1583 96),(R u50 Z2547 50),Z3653⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z1844 u44 44) u52 52),Z2826,Z3828⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2030,(R (R Z3099 u123 123) u128 128),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4096,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2383,Z3451⟩,⟨(R u42 Z478 42),(R u37 (R u1 Z1666 1) 37),Z2636,Z3707⟩,⟨(R u96 (R u80 Z806 80) 96),(R u101 Z1890 101),Z2859,Z3864⟩,⟨(R u21 Z1085 21),Z2056,(R u121 Z3144 121),Z3960⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4124,(R u20 Z155 20),(R u20 Z155 20)⟩,Z1500,Z2404,Z3522⟩,⟨(R u27 Z528 27),(R (R Z1762 u106 106) u114 114),Z2700,Z3756⟩,⟨(R u20 Z894 20),(R u101 Z1932 101),(R Z2909 u128 128),Z3886⟩,⟨Z1154,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3226,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1231 u84 84),Z2254,Z3327⟩,⟨⟨Z366,Z4153,Z366,Z366⟩,Z1544,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3598⟩,⟨(R Z639 u5 5),Z1809,Z2795,Z3792⟩,⟨(R u20 Z992 20),Z2009,(R u121 Z2973 121),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1314 u28 28) u58 58),Z2325,Z3399⟩,⟨(R u42 Z463 42),Z1595,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3660⟩,⟨(R u80 Z700 80),Z1852,Z2837,Z3833⟩,⟨(R u85 Z1064 85),Z2043,(R (R Z3103 u123 123) u128 128),Z3944⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1444 u76 76) u84 84) u91 91),Z2388,Z3463⟩,⟨(R (R Z507 u76 76) u106 106),(R u101 (R u65 Z1692 65) 101),(R Z2644 u123 123),Z3713⟩,⟨(R u96 (R u80 Z819 80) 96),(R u101 Z1895 101),Z2875,Z3874⟩,⟨(R u85 Z1109 85),Z2064,(R (R Z3180 u58 58) u64 64),Z3967⟩⟩,⟨⟨⟨Z159,Z4129,Z159,Z159⟩,Z1517,Z2411,Z3545⟩,⟨Z534,Z1771,(R u37 (R u21 Z2720 21) 37),Z3760⟩,⟨(R u50 (R u20 Z898 20) 50),(R u101 Z1937 101),(R u57 Z2924 57),Z3899⟩,⟨(R u85 Z1167 85),Z2185,(R (R Z3234 u59 59) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2271 u76 76) u106 106),Z3334⟩,⟨⟨(R u1 Z408 1),Z4157,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1553,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3608⟩,⟨Z650,Z1815,Z2806,Z3817⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2019,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z87,Z4085,Z87,Z87⟩,Z1338,Z2369,Z3432⟩,⟨Z470,(R u96 (R u80 Z1638 80) 96),Z2594,Z3668⟩,⟨Z743,Z1868,Z2841,Z3841⟩,⟨(R u85 Z1073 85),Z2047,(R u57 Z3112 57),Z3951⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4105,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1462 21),Z2392,Z3509⟩,⟨Z516,Z1712,Z2679,Z3719⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),(R (R Z2885 u52 52) u64 64),Z3878⟩,⟨(R u21 Z1131 21),(R u57 Z2076 57),Z3192,Z3972⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4134,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R Z1521 u32 32),Z2415,Z3563⟩,⟨Z567,Z1782,(R u101 (R u85 Z2746 85) 101),Z3764⟩,⟨(R (R Z932 u84 84) u114 114),(R u37 Z1960 37),(R u57 Z2928 57),Z3906⟩,⟨Z1182,(R (R Z2194 u44 44) u59 59),(R (R Z3258 u123 123) u128 128),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1282 u91 91),(R u37 Z2290 37),Z3341⟩,⟨⟨(R u65 Z434 65),Z4161,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u27 Z1571 27),(R u80 Z2474 80),Z3644⟩,⟨(R Z669 u69 69),(R Z1840 u44 44),Z2814,Z3824⟩,⟨(R u21 Z1046 21),Z2025,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4091,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u27 Z1353 27),(R Z2376 u106 106),Z3437⟩,⟨(R u42 Z474 42),(R u96 (R u80 Z1646 80) 96),(R (R Z2618 u52 52) u59 59),Z3691⟩,⟨(R u80 Z751 80),(R u37 Z1879 37),Z2853,Z3860⟩,⟨(R u21 Z1078 21),Z2052,(R u121 Z3132 121),Z3956⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4110,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u85 Z1487 85),Z2399,Z3515⟩,⟨(R u27 Z520 27),(R u42 Z1727 42),(R (R Z2696 u84 84) u114 114),Z3733⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1909 37),Z2892,Z3882⟩,⟨(R u21 Z1141 21),(R u121 Z2106 121),(R Z3208 u128 128),Z3977⟩⟩,⟨⟨⟨Z308,Z4138,Z308,Z308⟩,Z1533,Z2421,Z3569⟩,⟨(R (R Z589 u28 28) u44 44),Z1788,(R u50 Z2766 50),Z3780⟩,⟨(R u27 (R u20 Z944 20) 27),(R u37 Z1972 37),(R u121 Z2933 121),Z3913⟩,⟨(R u20 Z1195 20),Z2198,(R Z3263 u123 123),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
