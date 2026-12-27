import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2714911 : Store4 := (node (node (node (node (node (lf 155653) (lf 106115557138605) (lf 1007667) (lf 155653)) (node (lf 46730922074117) (lf 1679437) (lf 9445872510601273245884) (lf 46730922074117)) (node (lf 15101075617) (lf 9076798002144061571270) (lf 3318163) (lf 15101075617)) (node (lf 8781505959783715618958) (lf 14967070935) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 1543577607) (lf 12953575599) (lf 2056371) (lf 1543577607)) (node (lf 47830433718291) (lf 6376005711) (lf 3318163) (lf 47830433718291)) (node (lf 1026919682631049348) (lf 16711885013) (lf 105563317338136) (lf 1026919682631049348)) (node (lf 3557187603) (lf 15504023779) (lf 3557187603) (lf 3557187603))) (node (node (lf 10268778631) (lf 55531042086981) (lf 16712130775) (lf 10268778631)) (node (lf 155035032051730) (lf 15101206733) (lf 3326245) (lf 155035032051730)) (node (lf 11141415048) (lf 53332555817045) (lf 123158187999296) (lf 11141415048)) (node (lf 9002857884217955877012) (lf 495453140528414790) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 11745222791) (lf 14430101703) (lf 16980598971) (lf 11745222791)) (node (lf 1318945) (lf 50583239802900) (lf 3260741) (lf 1318945)) (node (lf 12684992677) (lf 15101305045) (lf 1753174) (lf 12684992677)) (node (lf 9224227824150620029082) (lf 139104127590605) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 2483101701) (lf 139101174472877) (lf 67076786634802) (lf 2483101701)) (node (lf 117108257235091) (lf 6241755205) (lf 141303956119745) (lf 117108257235091)) (node (lf 55528894275589) (lf 1108007568621101254) (lf 3252619) (lf 55528894275589)) (node (lf 4362477613) (lf 53332689952801) (lf 4362477613) (lf 4362477613))) (node (node (lf 4764917767) (lf 35738356260897) (lf 9224480056518695862450) (lf 4764917767)) (node (lf 1253401) (lf 14027448519) (lf 3293449) (lf 1253401)) (node (lf 11745419399) (lf 136904298930329) (lf 126454038577176) (lf 11745419399)) (node (lf 12148170899) (lf 59930162274341) (lf 12148170899) (lf 12148170899))) (node (node (lf 10268778629) (lf 14295867589) (lf 2023639) (lf 10268778629)) (node (lf 1794203) (lf 6107603027) (lf 3162411) (lf 1794203)) (node (lf 1433773) (lf 68725987057749) (lf 138551351017536) (lf 1433773)) (node (lf 16510337202) (lf 1108016365720846502) (lf 16510337202) (lf 16510337202))) (node (node (lf 7674638247921714299016) (lf 1035945575865442438) (lf 68726792364093) (lf 7674638247921714299016)) (node (lf 53330676293649) (lf 8117540287063797563540) (lf 3342663) (lf 53330676293649)) (node (lf 15906218125) (lf 14832804045) (lf 1835104) (lf 15906218125)) (node (lf 68723570860085) (lf 1957999) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 4630814725) (lf 16980091061) (lf 2007251) (lf 4630814725)) (node (lf 10268876933) (lf 14832771277) (lf 141303889002688) (lf 10268876933)) (node (lf 11611185285) (lf 15101272279) (lf 3342715) (lf 11611185285)) (node (lf 11879702673) (lf 53332488618016) (lf 11879702673) (lf 11879702673))) (node (node (lf 891803995215036551) (lf 35738289045536) (lf 16712114357) (lf 891803995215036551)) (node (lf 13745371906056) (lf 16040845519) (lf 3293463) (lf 13745371906056)) (node (lf 15503581351) (lf 6376104027) (lf 123157382692916) (lf 15503581351)) (node (lf 32988906012708) (lf 130307497681061) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 1207006484530069517) (lf 15369543813) (lf 136905708437720) (lf 1207006484530069517)) (node (lf 12684796045) (lf 14430150867) (lf 3326251) (lf 12684796045)) (node (lf 4094042157) (lf 12839492372788973043788) (lf 126458065109076) (lf 4094042157)) (node (lf 4228358203) (lf 66527500755045) (lf 4228358203) (lf 4228358203))) (node (node (lf 5570224147) (lf 118760544960648) (lf 68726725247036) (lf 5570224147)) (node (lf 1843361) (lf 9003002018649834291348) (lf 3260747) (lf 1843361)) (node (lf 7449485359) (lf 53332690034775) (lf 138553901154406) (lf 7449485359)) (node (lf 68723570810925) (lf 16040706222) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 11074183301) (lf 12953575611) (lf 2023635) (lf 11074183301)) (node (lf 12147925125) (lf 13758931085) (lf 3227907) (lf 12147925125)) (node (lf 15369281669) (lf 136903762043033) (lf 126453501706256) (lf 15369281669)) (node (lf 106114751766673) (lf 9445746397715736690848) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1188959098322862084) (lf 1153027620231151776) (lf 16443547861) (lf 1188959098322862084)) (node (lf 972865490711117960) (lf 6510223377) (lf 3293467) (lf 972865490711117960)) (node (lf 11879637129) (lf 4501428942933745877018) (lf 138550545711156) (lf 11879637129)) (node (lf 846776247694688404) (lf 1062975421309026468) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 11610988677) (lf 56630687948871) (lf 8389615675) (lf 11610988677)) (node (lf 990895282853150860) (lf 14430134419) (lf 3277119) (lf 990895282853150860)) (node (lf 7315365933) (lf 14832853205) (lf 123159664394326) (lf 7315365933)) (node (lf 8254906427) (lf 8389501029) (lf 8254906427) (lf 8254906427))) (node (node (lf 1220629) (lf 745549) (lf 9445872513900345131196) (lf 1220629)) (node (lf 15101075617) (lf 51682885648454) (lf 3178845) (lf 15101075617)) (node (lf 12819243183) (lf 15101321435) (lf 2064508) (lf 12819243183)) (node (lf 139101174472891) (lf 60480119504944) (lf 139101174472891) (lf 139101174472891))))) (node (node (node (node (lf 141838207991812) (lf 12953559221) (lf 811091) (lf 141838207991812)) (node (lf 46732801155093) (lf 5436448837) (lf 141304224751841) (lf 46732801155093)) (node (lf 123708011454617) (lf 999917878962176198) (lf 3342687) (lf 123708011454617)) (node (lf 1450033) (lf 14967038159) (lf 1450033) (lf 1450033))) (node (node (lf 2617319431) (lf 1564859) (lf 1859795) (lf 2617319431)) (node (lf 47830433718279) (lf 7449747535) (lf 3326211) (lf 47830433718279)) (node (lf 1368103) (lf 14564368537) (lf 116558433779736) (lf 1368103)) (node (lf 1378133375302656018) (lf 1876069) (lf 1378133375302656018) (lf 1378133375302656018))) (node (node (lf 1122439) (lf 55531042021381) (lf 2040055) (lf 1122439)) (node (lf 155037179789339) (lf 15101206673) (lf 3227943) (lf 155037179789339)) (node (lf 11812520072) (lf 68725987057755) (lf 125357211287616) (lf 11812520072)) (node (lf 1098981675319459988) (lf 495453140528414758) (lf 1098981675319459988) (lf 1098981675319459988))) (node (node (lf 927837190414786694) (lf 15503909063) (lf 2072701) (lf 927837190414786694)) (node (lf 35736342700049) (lf 46734747664404) (lf 3293509) (lf 35736342700049)) (node (lf 11611185293) (lf 15101305037) (lf 126458870415456) (lf 11611185293)) (node (lf 1548349) (lf 139104127590573) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4630585349) (lf 16980123837) (lf 2023669) (lf 4630585349)) (node (lf 12147925139) (lf 7315497029) (lf 141304157634784) (lf 12147925139)) (node (lf 1315079681447600132) (lf 123709622509781) (lf 3187075) (lf 1315079681447600132)) (node (lf 4362477585) (lf 53332555735073) (lf 4362477585) (lf 4362477585))) (node (node (lf 11208302727) (lf 35738221944865) (lf 16980582645) (lf 11208302727)) (node (lf 18143619768341) (lf 14027448463) (lf 3260685) (lf 18143619768341)) (node (lf 1368199) (lf 16711884953) (lf 136349643374616) (lf 1368199)) (node (lf 1532083) (lf 486445941139456068) (lf 1532083) (lf 1532083))) (node (node (lf 1122437) (lf 15369609413) (lf 2039929) (lf 1122437)) (node (lf 10805797013) (lf 5704933395) (lf 3244331) (lf 10805797013)) (node (lf 12483674284) (lf 68725987057741) (lf 1572928) (lf 12483674284)) (node (lf 16510238886) (lf 1108012517094375590) (lf 16510238886) (lf 16510238886))) (node (node (lf 7674638256168252850312) (lf 14564253893) (lf 68727664902236) (lf 7674638256168252850312)) (node (lf 1319065) (lf 9003002018649834406036) (lf 3162443) (lf 1319065)) (node (lf 1433647) (lf 16980353237) (lf 138553766936676) (lf 1433647)) (node (lf 35738221977645) (lf 7449927759) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 2508919334607006007301) (lf 16980091053) (lf 2007219) (lf 2508919334607006007301)) (node (lf 12147957909) (lf 15906513101) (lf 3162371) (lf 12147957909)) (node (lf 15369347237) (lf 136904298930391) (lf 83572547584016) (lf 15369347237)) (node (lf 106114751783057) (lf 123710025113761) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 1122313) (lf 35738154827808) (lf 16980549861) (lf 1122313)) (node (lf 17593863946248) (lf 1712209) (lf 3326231) (lf 17593863946248)) (node (lf 15503515783) (lf 8255152219) (lf 125356405981236) (lf 15503515783)) (node (lf 32988906012692) (lf 130307497435301) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 9731940485) (lf 125908377182341) (lf 140754200477912) (lf 9731940485)) (node (lf 846764701211852940) (lf 14698586323) (lf 3178801) (lf 846764701211852940)) (node (lf 7315267629) (lf 139103322218715) (lf 136353669906516) (lf 7315267629)) (node (lf 4094124083) (lf 8121032807) (lf 4094124083) (lf 4094124083))) (node (node (lf 3025491222364862709779) (lf 118761216065672) (lf 141304224653501) (lf 3025491222364862709779)) (node (lf 12953329817) (lf 1761367) (lf 3293515) (lf 12953329817)) (node (lf 4228243495) (lf 53332690001999) (lf 1884262) (lf 4228243495)) (node (lf 11658900734477227950124) (lf 7449747505) (lf 11658900734477227950124) (lf 11658900734477227950124)))) (node (node (node (lf 13221798021) (lf 12953575611) (lf 2023603) (lf 13221798021)) (node (lf 14295408773) (lf 15906480269) (lf 3252619) (lf 14295408773)) (node (lf 99517413499013) (lf 15101272277) (lf 136349106503696) (lf 99517413499013)) (node (lf 12953460881) (lf 9445746396616225063072) (lf 12953460881) (lf 12953460881))) (node (node (lf 9731907719) (lf 1153027620231053472) (lf 16443547829) (lf 9731907719)) (node (lf 118757994471572) (lf 12396644407632502292496) (lf 3178789) (lf 118757994471572)) (node (lf 96768164659336) (lf 14832853147) (lf 1474612) (lf 96768164659336)) (node (lf 1098981675319574692) (lf 1099004218327990436) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 918828891648401540) (lf 56630687883271) (lf 8255135803) (lf 918828891648401540)) (node (lf 104464343318670) (lf 1744981) (lf 3350935) (lf 104464343318670)) (node (lf 11879686309) (lf 16980353243) (lf 125358687682646) (lf 11879686309)) (node (lf 3959840795) (lf 7315693645) (lf 3959840795) (lf 3959840795))) (node (node (lf 29138736029715) (lf 745551) (lf 9445872513900345000124) (lf 29138736029715)) (node (lf 15100813465) (lf 51682885648406) (lf 3277149) (lf 15100813465)) (node (lf 16040468655) (lf 123710025162959) (lf 16040468655) (lf 16040468655)) (node (lf 12685107381) (lf 59380607877168) (lf 12685107381) (lf 12685107381))))) (node (node (node (node (lf 9798992004) (lf 139101174472885) (lf 811059) (lf 9798992004)) (node (lf 46732801122309) (lf 6241787981) (lf 141304224751809) (lf 46732801122309)) (node (lf 1351717) (lf 1108007568621101266) (lf 3162467) (lf 1351717)) (node (lf 4362477615) (lf 1843297) (lf 4362477615) (lf 4362477615))) (node (node (lf 4764803079) (lf 1564847) (lf 1859763) (lf 4764803079)) (node (lf 1252013892092182534) (lf 6375989319) (lf 3350935) (lf 1252013892092182534)) (node (lf 161631296610310) (lf 16711950553) (lf 123155503644696) (lf 161631296610310)) (node (lf 1482931) (lf 55531981545509) (lf 1482931) (lf 1482931))) (node (node (lf 9731907717) (lf 1459221260487196741) (lf 16577781975) (lf 9731907717)) (node (lf 1269907) (lf 1728595) (lf 3309863) (lf 1269907)) (node (lf 11812503688) (lf 68725718605909) (lf 126456722931776) (lf 11812503688)) (node (lf 12752142502) (lf 468430992672604198) (lf 12752142502) (lf 12752142502))) (node (node (lf 6493974569610265067656) (lf 14430036103) (lf 68727732019261) (lf 6493974569610265067656)) (node (lf 53328528744465) (lf 50583239688212) (lf 3342661) (lf 53328528744465)) (node (lf 15906218149) (lf 16980386013) (lf 136354475212896) (lf 15906218149)) (node (lf 35738222026805) (lf 130307430383788) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 2483200005) (lf 12685058221) (lf 2056437) (lf 2483200005)) (node (lf 14295408787) (lf 7315628109) (lf 141304157634752) (lf 14295408787)) (node (lf 1315106069726666756) (lf 14564384981) (lf 3219847) (lf 1315106069726666756)) (node (lf 11215908654132681342992) (lf 53332622934048) (lf 11215908654132681342992) (lf 11215908654132681342992))) (node (node (lf 13355786375) (lf 35738289143856) (lf 16712114405) (lf 13355786375)) (node (lf 18143619768329) (lf 16040714439) (lf 3211543) (lf 18143619768329)) (node (lf 1892519) (lf 9150593986187843240088) (lf 138548666662936) (lf 1892519)) (node (lf 1466515) (lf 486445941139456036) (lf 1466515) (lf 1466515))) (node (node (lf 1187977) (lf 15369674949) (lf 1153058410315284696) (lf 1187977)) (node (lf 10805747853) (lf 6107619411) (lf 3260715) (lf 10805747853)) (node (lf 1417261) (lf 68725718556749) (lf 117661971955796) (lf 1417261)) (node (lf 16510337190) (lf 1108016365720617126) (lf 16510337190) (lf 16510337190))) (node (node (lf 7674638256168252833928) (lf 972891882010476680) (lf 68727664902204) (lf 7674638256168252833928)) (node (lf 1319057) (lf 9002984002601856041108) (lf 3195211) (lf 1319057)) (node (lf 3288719399) (lf 16980353229) (lf 1867876) (lf 3288719399)) (node (lf 68723839311925) (lf 7449927727) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 11074117765) (lf 1564735) (lf 2056439) (lf 11074117765)) (node (lf 14295441557) (lf 14832738501) (lf 3187075) (lf 14295441557)) (node (lf 12148056197) (lf 16711885015) (lf 105562780467216) (lf 12148056197)) (node (lf 12953460909) (lf 8302034753247350751392) (lf 12953460909) (lf 12953460909))) (node (node (lf 13745036271623) (lf 141300197744817) (lf 16980549845) (lf 13745036271623)) (node (lf 17593863929864) (lf 6510223439) (lf 3244315) (lf 17593863929864)) (node (lf 11879637157) (lf 6376087635) (lf 126455917625396) (lf 11879637157)) (node (lf 29140413874196) (lf 1099008066820260036) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 11611021453) (lf 1026937276964839556) (lf 140754200461528) (lf 11611021453)) (node (lf 990895282853200020) (lf 14295916691) (lf 3309875) (lf 990895282853200020)) (node (lf 4094009381) (lf 15101305051) (lf 138552693194836) (lf 4094009381)) (node (lf 8254890043) (lf 8121032805) (lf 8254890043) (lf 8254890043))) (node (node (lf 14161191059) (lf 118761216049288) (lf 139104127525053) (lf 14161191059)) (node (lf 15100813465) (lf 52232641470535) (lf 3342667) (lf 15100813465)) (node (lf 7449468967) (lf 1576312652513886286) (lf 138555109113976) (lf 7449468967)) (node (lf 106115557187765) (lf 60480388137040) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 7231862348606289805445) (lf 12953575599) (lf 2056419) (lf 7231862348606289805445)) (node (lf 14295670933) (lf 1695823) (lf 3260675) (lf 14295670933)) (node (lf 125906229502117) (lf 136904298930389) (lf 1179664) (lf 125906229502117)) (node (lf 1466419) (lf 6913040483) (lf 1466419) (lf 1466419))) (node (node (lf 9731907719) (lf 1153027620096835744) (lf 16443416757) (lf 9731907719)) (node (lf 118757994471560) (lf 15101206735) (lf 3227941) (lf 118757994471560)) (node (lf 11812520100) (lf 9224371956933029675162) (lf 116561118134336) (lf 11812520100)) (node (lf 1098981675319574676) (lf 1099008066820014244) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 9731956871) (lf 1468220762757849094) (lf 1702428837122097210) (lf 9731956871)) (node (lf 122058542678170) (lf 51132995510293) (lf 3178821) (lf 122058542678170)) (node (lf 12685025453) (lf 123709890928845) (lf 126458199326806) (lf 12685025453)) (node (lf 12819341499) (lf 8389501005) (lf 12819341499) (lf 12819341499))) (node (node (lf 46730922074131) (lf 181425459019852) (lf 9445872513899808129212) (lf 46730922074131)) (node (lf 12953329809) (lf 47834259308566) (lf 3342685) (lf 12953329809)) (node (lf 11745419407) (lf 15101321431) (lf 11745419407) (lf 11745419407)) (node (lf 139100906021045) (lf 1007715) (lf 139100906021045) (lf 139100906021045))))) (node (node (node (node (lf 1089541) (lf 12953559213) (lf 679987) (lf 1089541)) (node (lf 10268876947) (lf 7315529805) (lf 141304224555201) (lf 10268876947)) (node (lf 55528894341157) (lf 1108004270019068102) (lf 3285391) (lf 55528894341157)) (node (lf 35737416605713) (lf 53332690051105) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 2617434119) (lf 1581121) (lf 1728691) (lf 2617434119)) (node (lf 1252047976952643590) (lf 7449862223) (lf 3178761) (lf 1252047976952643590)) (node (lf 1433767) (lf 15101272217) (lf 125354526933016) (lf 1433767)) (node (lf 12550840499) (lf 57731139018789) (lf 12550840499) (lf 12550840499))) (node (node (lf 10268778629) (lf 1459221259950268420) (lf 2023655) (lf 10268778629)) (node (lf 1532059) (lf 5839167571) (lf 3326247) (lf 1532059)) (node (lf 163831125229612) (lf 53332555767885) (lf 136352327729216) (lf 163831125229612)) (node (lf 135252682358950) (lf 495453140528185382) (lf 135252682358950) (lf 135252682358950))) (node (node (lf 7674566190327676371080) (lf 15503777927) (lf 68727731888189) (lf 7674566190327676371080)) (node (lf 53330676293657) (lf 9003002018649834406084) (lf 3293511) (lf 53330676293657)) (node (lf 15906349229) (lf 139103053717709) (lf 138553498501216) (lf 15906349229)) (node (lf 68723839311931) (lf 138554371571884) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 4630683653) (lf 139100905971885) (lf 2007267) (lf 4630683653)) (node (lf 117110136283283) (lf 14027432133) (lf 141304157438144) (lf 117110136283283)) (node (lf 12148121765) (lf 136903762043093) (lf 3309947) (lf 12148121765)) (node (lf 12953460911) (lf 53332622835744) (lf 12953460911) (lf 12953460911))) (node (node (lf 11208351879) (lf 35738289143840) (lf 16712114389) (lf 11208351879)) (node (lf 17593863946260) (lf 13893165199) (lf 3277079) (lf 17593863946260)) (node (lf 15503515783) (lf 1794139) (lf 1245208) (lf 15503515783)) (node (lf 1482805) (lf 468429893160960036) (lf 1482805) (lf 1482805))) (node (node (lf 1253513) (lf 14295801989) (lf 140754200477940) (lf 1253513)) (node (lf 12684894357) (lf 5839151123) (lf 3309867) (lf 12684894357)) (node (lf 3288703013) (lf 12839492374438441861196) (lf 123159530176596) (lf 3288703013)) (node (lf 135252682358950) (lf 7047274597) (lf 135252682358950) (lf 135252682358950))) (node (node (lf 1543675923) (lf 114362498449544) (lf 68727664771132) (lf 1543675923)) (node (lf 1581217) (lf 9003002017000365523092) (lf 3244363) (lf 1581217)) (node (lf 4228259887) (lf 1826911) (lf 136354877866086) (lf 4228259887)) (node (lf 68723839311917) (lf 131407143362735) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 13221601413) (lf 174826577149998) (lf 2023651) (lf 13221601413)) (node (lf 117108257235077) (lf 15906480325) (lf 3195139) (lf 117108257235077)) (node (lf 15369412773) (lf 14564384921) (lf 117657408552976) (lf 15369412773)) (node (lf 11879686289) (lf 9445746397716005191840) (lf 11879686289) (lf 11879686289))) (node (node (lf 13745036271621) (lf 869299194305052832) (lf 16980549813) (lf 13745036271621)) (node (lf 87971199090824) (lf 6510223437) (lf 3277083) (lf 87971199090824)) (node (lf 11208532105) (lf 8255168603) (lf 136351522422836) (lf 11208532105)) (node (lf 32988905898004) (lf 1099008066820260004) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 13758505101) (lf 1630279) (lf 8389615707) (lf 13758505101)) (node (lf 990895282853200012) (lf 14698602707) (lf 3309885) (lf 990895282853200012)) (node (lf 7315234853) (lf 139103053766869) (lf 1736788) (lf 7315234853)) (node (lf 4228341811) (lf 1941613) (lf 4228341811) (lf 4228341811))) (node (node (lf 945853788618653843) (lf 647245) (lf 9445872513900345131228) (lf 945853788618653843)) (node (lf 12953329809) (lf 52232641372183) (lf 3342673) (lf 12953329809)) (node (lf 7449600047) (lf 123710025195735) (lf 2031736) (lf 7449600047)) (node (lf 12953559227) (lf 60480388137008) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 1105927) (lf 1581247) (lf 2056403) (lf 1105927)) (node (lf 117110136283269) (lf 5436465223) (lf 3293443) (lf 117110136283269)) (node (lf 125906229436549) (lf 123709622493337) (lf 98966247473176) (lf 125906229436549)) (node (lf 3959857203) (lf 194620404039779) (lf 3959857203) (lf 3959857203))) (node (node (lf 10268778631) (lf 1613893) (lf 16712130791) (lf 10268778631)) (node (lf 972865490711117960) (lf 14027448465) (lf 3309861) (lf 972865490711117960)) (node (lf 96768164659336) (lf 1810525) (lf 117660629778496) (lf 96768164659336)) (node (lf 1098977826827436180) (lf 1892455) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 11745239183) (lf 1468229558850871302) (lf 16980599003) (lf 11745239183)) (node (lf 122058542678158) (lf 50583239802948) (lf 3227973) (lf 122058542678158)) (node (lf 15906250925) (lf 139103322218709) (lf 138552827412566) (lf 15906250925)) (node (lf 16845889723) (lf 8389500973) (lf 16845889723) (lf 16845889723))) (node (node (lf 29138736029701) (lf 14631420108) (lf 9335178535360133824700) (lf 29138736029701)) (node (lf 15100813457) (lf 51682885550102) (lf 3211615) (lf 15100813457)) (node (lf 16040583343) (lf 15101321423) (lf 16040583343) (lf 16040583343)) (node (lf 16980091067) (lf 1007699) (lf 16980091067) (lf 16980091067))))))
set_option maxRecDepth 65536 in
private def p2714911 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7322bdc36b08fd 0x70a0e2c1c50836 0x8340dcc1b90826 0x72208dc0990236) (w 0xb1c17d41c3834a 0x11ac1ff82de839b 0x16e14c805a8afb 0xa66240840d08f9)) (q (w 0xee61dc840f0779 0xf2209cc139046d 0x9fa1dec41b084a 0x101c17d447d86f2) (w 0xbc420882e88903 0xbc620f82ea85d3 0xb822bfc43508ee 0x10641844581858e))) (q (q (w 0xdec13083038606 0x160e07a80bc8613 0x86e10d82210295 0x154a110c39d0781) (w 0x148a2c2c32b0646 0x16162c2852b0642 0x161e2bc84850a95 0x114e22a840b08a5)) (q (w 0x15da22ac42b0899 0x98c1e545898b0e 0x163622481c88b17 0xc122c7c263060d) (w 0x924173459186fa 0x165616382e28b27 0x2f22cbc3270ad1 0x12b4052459981d6)))) (q (q (q (w 0x166e07580b6895b 0xba22cec1950295 0xf5c23f459f8492 0x168e22184508b43) (w 0x11e2250c4a10961 0x13ca23cc4130842 0x51c13e84cf0a02 0x169609581ca8963)) (q (w 0x169e04781a90379 0x13460a384a509a1 0x87c2d4c12b0389 0x16b609580308b57) (w 0x9ca2d7c4610295 0x12ca2d8c271051e 0x56c0a544b3894a 0x16ce132830682b7))) (q (q (w 0x1da2dac3d50a4d 0x16de04681ad018a 0x6f22dcc4470799 0x49c0e245bb8422) (w 0x16fe10f81c88b7b 0x51a2e0c40705c5 0x10dc2dd44cf899e 0x24405f45bb834a)) (q (w 0x171612683ba8b87 0x132c2e3c5090931 0x83c0a545c98006 0x171c27741fd83fa) (w 0x13ba2e3c27d0006 0xd6c19e45cb8a12 0xf841da45cd8192 0x7fc109814a8b9f))))) (q (q (q (q (w 0x128e25284a283ff 0x52a252c08b0b75 0xc8422645d18356 0x81c10d45d3885e) (w 0x3bc2eac23d0476 0x176615c838e8baf 0x126624d84990005 0x72224dc1ed08dd)) (q (w 0x6ea2edc1310ba2 0x31c06b45dd834a 0x17262e481468bbf 0x6ca2f0c11d0bb9) (w 0x7b404185e38802 0x132c0a345e58936 0x179e1fe83aa8997 0x52a277c4ef04f9))) (q (q (w 0x7ec0a541f583ea 0xffc23741fb841a 0x640de43ff85be 0x17ae04181b48bd3) (w 0xeda2f6c0c703c1 0x8fc17145ef87c6 0x125424980028be3 0x125610f82368927)) (q (w 0xd242f9c0830b01 0x17de07b82368beb 0x11422fcc0c904fd 0x94c1dd43218642) (w 0x17ee03f80b484a7 0x11ba2fec0c501a9 0xc822ffc1b30802 0x10a221fc42f087e)))) (q (q (q (w 0x16da300c2d5035a 0xcac22845b785aa 0x181619584528c07 0x11b2303c3d908d5) (w 0x18a304c3df03e2 0x13c05f406382fa 0x182e075832b017f 0xe520fac20103e9)) (q (w 0x8fc174420186fa 0xc8621783208c1b 0xbf4307c4030781 0x184e02f806a8c23) (w 0xc1a2f4c5e90bb9 0x81c0a5461585b2 0xe741e141f783ee 0x186619284508c2f))) (q (q (w 0xfc230dc1050371 0xe841e4461d855a 0xddc1aa83968c3f 0x12602485c28c43) (w 0x11422e1c3d908d9 0x17c0c04623885a 0x189609881c68303 0x56a313c36508f5)) (q (w 0xb41e5415b82f2 0x128e2518002805b 0x18a621d811f037d 0x70a312c4470c49) (w 0x78c30d462b888e 0x7140be80de8c37 0xe741e240df844a 0x18b61af82ea82fb)))))) (q (q (q (q (q (w 0x82610481f90295 0x114a317c21f0389 0x172c26f4631864a 0x16a26fc24704fa) (w 0xbc031405b802e 0x18e1888308805f 0x70a184c4310bb9 0x10e42e245cb8886)) (q (w 0x17be21985ee8b8b 0x176a129c43904a5 0x127c00145db888e 0x125e24b8002893f) (w 0x51a001c49d0005 0x13340a3449d8992 0x68e26a81a2828f 0x9f2264c4eb04f9))) (q (q (w 0x13c413e44cd89da 0x13ae279827c89ab 0xe7a13ec4f504f9 0x144422e439f8a0a) (w 0x1176287845c89db 0x132224ec50b0939 0x142c1cf44c98a16 0x125e2868496873f)) (q (w 0x12f2266c50d0999 0x142426144bd8a12 0x138628384e08987 0xa255c5070955) (w 0x141c0a340038a0e 0x135628384d4828f 0x12e2254c5010951 0x140427144b98a02)))) (q (q (q (w 0x139e28084e689c7 0x13aa24fc501093d 0x136c26044eb8a02 0x131e26d84c68983) (w 0x6d226dc5db0389 0x93c00244f1880a 0xd7c17582e905aa 0x67c2e444f3886a)) (q (w 0x111c1e544f58342 0x11ea282c12d0a03 0x107c283c3e502ce 0x10d417582e9052e) (w 0x62c11845098afe 0x143608a81be8a17 0x15b2287c3d50a65 0xf542b5451187aa))) (q (q (w 0x141e28384768aff 0x8ea2e4c12d0791 0xff4235423b843a 0xb242e343fd875a) (w 0x4141d742c98596 0xb7c03c84030372 0x17040d945db85ca 0x11ec0af85ae8b83)) (q (w 0x64c0a5415f8532 0xadc13e41998332 0xb5c2e642b5856a 0x1da2d7c45f0702) (w 0x22c06281a905b2 0x29c00184ae8353 0x12be230847a85b3 0x164a2e6c30d05d5))))) (q (q (q (q (w 0xafc036459386ce 0x17402a80648c67 0x18de15383f48c6b 0xc0231cc45908dd) (w 0x6f2180c44504c6 0xc34182463b834a 0x8940c0463d85a2 0x18fe0a884708303)) (q (w 0x185a320c0290789 0xeb20b8c17102da 0x9041644643873a 0xf02164c2e105ca) (w 0x1902322c2a5054e 0xe741d54027804e 0x10dc10285dc8c83 0xb442e646478af2))) (q (q (w 0xeae14683aa8b9b 0x8ba324c39d004d 0x192e23d821503c6 0x18fa2f3c5e708d9) (w 0xc342c7463f82a6 0xa1c2be464d85a2 0x136410b42878506 0x16ce22485b28afb)) (q (w 0x18ea327c46108fd 0xb441804651813a 0xc3c1754301861a 0xd241c6430f85a2) (w 0x176c0f183fe8ca7 0x176e10181b887ff 0x9c2130c26104fd 0x6f212ac5b104aa)))) (q (q (q (w 0x8c22d8c09d03f6 0x19141c7465582e2 0x195e019813e8c8b 0x1914151829f0781) (w 0x61e0c38232853f 0xe62151c1ed08d9 0x19161bf8399857a 0xb222ac48308a9)) (q (w 0x104002402d8056 0x196615c83908083 0x196e24984dd048d 0x8da32ec3e308fd) (w 0x20c1704207840e 0x198618a84508cbf 0x198e18d824d05cd 0x18a2106c20d0bc1))) (q (q (w 0xf3c1d645e18132 0x18fc1194629873a 0xcd417041ef83de 0x93c17443358662) (w 0xaf41ca463f8136 0x934176466586f6 0x19a607980ba8ccf 0x6e22c7c4450b1d)) (q (w 0x10d42bd466b822e 0x19b61d085c48af7 0x189a337c24d0771 0xc4c2c846278906) (w 0x10ac18e862c8b23 0xbac14a82ec8c5b 0xa5e14b83e4852b 0xe5a338c2b107e1))))))) (q (q (q (q (q (q (w 0x1064226439781e2 0x199e21c8666889b 0xc342c9c4350b25 0xb041ca467385a2) (w 0x80e101866a8ceb 0xeea1f3c16907cd 0xdfc1ca466b8742 0xb9c20f84768cef)) (q (w 0xa3e21a828f0526 0xa4e22282630799 0xcf202bc05701ad 0x7b40d8433d86aa) (w 0x10bc04a830e879b 0x11de1b582e6861f 0xc1233cc1050771 0x3ec05d467b85ae))) (q (q (w 0x19fe22481ce8cfb 0x1142340c42b08a1 0x13c2c146838826 0x9d602782748d0b) (w 0x1862343c12d0395 0x110c3114619885a 0x69421d81be8c47 0x1a2602780bc837f)) (q (w 0x8ba345c117037d 0x5ec1f8468d83da 0x1a3e0c7859c82f7 0x1a02348c447038d) (w 0xb1c17e46938656 0x1936222864c8d2b 0xf041e281750249 0x1a661d085048d2f)))) (q (q (q (w 0x193e0a581ff0c9d 0xaf4160c2c104fd 0x13d627a81b28d37 0x7c40d8815708e1) (w 0x1176275845c8d3b 0x1a603580cd00d1 0x27e21e809f0a19 0x4f2066c3d907f9)) (q (w 0x8940e2450d82f2 0x4c430f469f824e 0xb4418686668c3f 0x1a861a485808ccf) (w 0xc822cdc04f0b35 0x93417743218886 0x6ac0e346a38872 0x1a9e1a482e08d4b))) (q (q (w 0x5a614d816907c9 0x2da05fc327017d 0x110c22746a9809e 0x1aae2218602889f) (w 0x1832356c41f05dd 0x644309460d80f2 0x187e223861e8c27 0x114a357c1ab0bd9)) (q (w 0xd242ff46b1862a 0xa6c1f346b383da 0x5f61e8817c87cf 0x832324c3d10c91) (w 0x10e4331420d8876 0xa3e148828e8cc7 0x1992148c4410b21 0x11242d245918622))))) (q (q (q (q (w 0x13ce18d84f28b4b 0x16c2321c3d10c85 0xd3414345b1887a 0x1996026851a850f) (w 0x1ad61a0834704f9 0x36214dc29b07c9 0x4240da46b782d2 0x1aee05082fa8d73)) (q (w 0x1af601f812b0281 0x2842e3c2590b8d 0xdd235fc1cd05f2 0xb7a266c4cd09fe) (w 0x18a227fc27d068a 0x5d41fc462987b2 0x38c0c3417582da 0x97e274825e830f))) (q (q (w 0x103e207842305dd 0x13a601f812b0285 0x1b0604380910009 0x1572361c4d509f5) (w 0x492336c55b0cda 0x432092c49f098a 0xe842e446c58976 0x1b1e09381ca8b93)) (q (w 0x11fc32784150842 0x72c093814a8d93 0x1b2e20a842108c2 0x129e01c8493094d) (w 0x1024164833308b9 0xdb41ad827e8593 0xdb620283c286b7 0x12b222ec4490609)))) (q (q (q (w 0xdc42774497892e 0x49c2e844ad86e6 0x1b3622181c50392 0xba2343c4470d0d) (w 0x25e12780970646 0x12c2367c4470b91 0x1e435143df87be 0x1b4e24486308da3)) (q (w 0x2da12fc4a304bd 0xc9c2c146d58122 0x5641d646d7809e 0xd242f243ad82aa) (w 0x1b6e07382308db3 0x12c236ec1830461 0x4140db44b187da 0x1b860cf81b08dbf))) (q (q (w 0x17022e6c4350b99 0xc4410046e38106 0x115c198846a8403 0x73405585808dcb) (w 0xe3c1a182b48dcf 0x28c25146e9871a 0x7a423646eb8142 0x8fc2ca46ed88b2)) (q (w 0xd2437386528ddf 0x1a36073868c8ca7 0x1b9e26a84fb069d 0xc2e18582d108b9) (w 0xfd2142c28507f5 0xf741fa445d87b2 0x11c36a46f1856a 0x5cc0bb83c2808f)))))) (q (q (q (q (q (w 0x9b6159826c82e7 0x1b5615382a107f1 0xbf2379c0e30a15 0x96c17e46f5854a) (w 0xfea37bc6eb0946 0x8b2143c28707ba 0x74e0d181d703a6 0x42c20484650c85)) (q (w 0x12fc26b81d303e6 0x8cc24f81d1075a 0xe7405586490462 0x7460ed83388217) (w 0x74e12083ab05bd 0x76e272824709fd 0x1ac157805d04d1 0x13f41a7406b84de))) (q (q (w 0xbf417c86eb066a 0xb1c17082e30512 0xd1422b846e83e7 0x10040e881a2845b) (w 0x13e415284c88347 0xa2419a834f03e6 0x74616382e105c6 0xdcc05786eb0d69)) (q (w 0x7ce16382e1070e 0x11b2134c1050bb5 0xa2432d42af88b2 0xeae005865a866b) (w 0xe1c1d6c00b0169 0xb1c17182e103e6 0x72c223857283e7 0x1326073839088cb)))) (q (q (q (w 0x41e0f58107036d 0x2920f3c1e7055d 0x1ad426f84b30002 0xf2a052c3410512) (w 0x86c0e442af8266 0x135e02e80308967 0xd3c27d84e1048d 0x9641cf434f8512)) (q (w 0x102412384df09ba 0xd3e144834f08ce 0xe7e1a6834509dd 0x102226ec1e90dc1) (w 0x5c40d184cb08b6 0x1264251825f04fa 0xcd417141a3893e 0x754276433585c2))) (q (q (w 0xa3414241d58666 0xa1636a83310dce 0xcce2a584870ad1 0x116e12384e3097d) (w 0x125a05bc0b70a5d 0x60c11b406f80de 0xff430d8470892f 0x13b615e827e89cb)) (q (w 0x160403c826907f9 0x9a62bc854b07b2 0x14ba1fec25705f9 0x9a427cc53b0cbe) (w 0xf642724269858e 0x1334150863689cb 0x166a27dc3d90dca 0x13c05b44fd80f2))))) (q (q (q (q (w 0x3cc05486a100f2 0x160403c80be89ff 0x152c07984ff0ad2 0x15b2134c2690af2) (w 0x160413480790406 0x80c16384f88407 0x3c14384de8407 0xa1c0c185d6850f)) (q (w 0xe141b983710916 0x9a42bc82df0896 0x40c05f4269858e 0x80c03c82690ad2) (w 0xdd2081c54b0b02 0x8da101c27704f2 0x3bc10d82698d1e 0x6e40de810f034e))) (q (q (w 0x8e213bc58100f2 0x9da143c21f01f2 0xb1c27c8437040a 0x4e40e242778206) (w 0x3cc054821f016e 0x2de2c080790416 0x8f411c82190d1d 0x824347823a8433)) (q (w 0x9da0fcc21903f2 0x16ea05bc103016e 0x2dc2a5410380f2 0x14d403e86f6816f) (w 0x1a5a11cc2c70a3e 0x7b42384027804e 0x128c01282fc8477 0x39c03e86eb0166)))) (q (q (q (w 0x10040d8423d858e 0x14b424d851e84ef 0x8f4141827c86eb 0xb1c16f800f0992) (w 0x166c29742838b02 0xdc4141858100f2 0x9ba141c0b706e6 0x3d405f426f809a)) (q (w 0x7940f584ce8937 0x160403c84e48993 0x160403c868b0ada 0xa84153845c89cb) (w 0xb7c1418241099a 0x19e40d842a1858e 0x100411d81ed07ae 0x8fc1ba851f0a4e))) (q (q (w 0x139416380b705be 0x28c32d445d8542 0x1f426682a505fa 0xb7c007828308ba) (w 0x11761508581058e 0x8e4101c5030405 0x80a281c2570d32 0x14cc28182fd0dd6)) (q (w 0x1174145823b0a3e 0xb7c00782830542 0x139405b8581058e 0x9e414184fa8407) (w 0x8e40ed42a18406 0x14cc16382570d32 0xbf437581da8473 0xdd404182a10472)))))))) (q (q (q (q (q (q (q (w 0x80c13d8279066e 0x160416382df001e 0x11ba0edc4e5016e 0x7b41d4820384ee) (w 0x126c29842398476 0x139429d42398472 0x6c422d810c84f3 0xa2c23784010d3a)) (q (w 0x8e413c823b03da 0xb7c00784e503b6 0x2dc163858100f2 0xb82007c5790506) (w 0x3e00782c70206 0x15a405bc5970d09 0x76e1ce83ae8363 0xb8211cc1290281))) (q (q (w 0xb1c00784f909fa 0x8ee040823c801f 0x2fa11ec46907ed 0xd3426642798126) (w 0x19213dc3310692 0xcc4266428380be 0xa8611d81f28517 0x3a01ac0350165)) (q (w 0x79416442df8516 0xe7424c81a10366 0x52a164c2e30486 0x36406a8055018e) (w 0x55c36240d583fe 0x4423684930752 0x1b8c0d981b70802 0x55e04180a30142)))) (q (q (q (w 0xcde21d81170bb9 0xdd611282230295 0x48c2b681c5041a 0x1a1c2b983c70442) (w 0x8360d282a5054e 0xd34198853b099a 0x15ca1d4c00f0692 0x714091812d078e)) (q (w 0x9ec15282a7043e 0x165c3444123801e 0xb7c0ab86f484f7 0x3c1a68349058e) (w 0xea4091854b03da 0x48c05b852e8247 0x2de00783490ad2 0x1662091c0fb04f1))) (q (q (w 0x12940024279809e 0x69410285e90b56 0x152c2bc853b086e 0x7e608081f8840b) (w 0x7cc153c5690666 0x15e42a582050106 0x1ad20f9c52f016e 0xb8a102c3730542)) (q (w 0x83403c86e70512 0x3c19882c70b76 0x7cc10280b70af2 0xa12106c00f0a5e) (w 0x4405a81b70456 0x81405b81d10016 0xb1c04182e3001e 0x14bc0f9820d0a76))))) (q (q (q (q (w 0x7ce063826883a3 0x87c07980dd0416 0x13a2102c54b06de 0x16a410a82310306) (w 0x166c0488087000a 0x15e40e88205070e 0x15a2007c00f016e 0x2de0e8800f01ea)) (q (w 0x2dc0e8800f04f5 0x1bac1d682e2801f 0x81a05bc2c70476 0xcc13641d1832a) (w 0x1ba102c0b5071e 0x1a8436c806f810a 0x73416382f90052 0x81e20985ec810b))) (q (q (w 0x128c1d281d50811 0xb8c0da81b30d72 0x83608785dc83ab 0x18609480610061) (w 0x1ba094c0e90bb1 0x1be16382f90052 0x29627782c90149 0xcd20abc1ed02ad)) (q (w 0x6d40ea823b8022 0x10220eac2e305c2 0x6cc0da8467074a 0x9a4008834e84d3) (w 0x952134c1b3036a 0x191c09b8117022a 0xbe4329862f04ae 0x9c209bc2c705b6)))) (q (q (q (w 0x95c31780ef0272 0xb8c17c821f047e 0xd2404185790416 0xcb409b84f90a76) (w 0xb1c17982db0ad2 0x4de007852f0896 0x7d40dd81350929 0x3e40e181270816)) (q (w 0x14ec0d2821f0c5e 0x105c09a83ba8273 0x72411b856d0816 0x1afc0ce81f70486) (w 0x28c1c2834504d2 0xa2411f821f05f2 0xb1c32f808305c6 0x4b42b9812701f2))) (q (q (w 0x4dc09c81cd0c5e 0xa1a07cc00f0a5e 0x3e42bc83330412 0x4dc1c2862f024e) (w 0x3cc2a540f98a96 0x4e62d58004826f 0x4dc3548091010e 0x1ad207cc0f90a96)) (q (w 0x2de073838d016e 0x9041ce81ef0345 0x15b41cf83ff0216 0x2ac040868b0932) (w 0x694343857300f2 0x17c033410b8a76 0x3440fd82c3009a 0x38c34583370a3a)))))) (q (q (q (q (q (w 0x2c12180b50ada 0xb8414483450d7e 0x28c078810b05c6 0x96405b85690142) (w 0x14ec0d286870ae6 0x3e40e682c705f2 0xf5c364405f801e 0x15b4082810f0c86)) (q (w 0x15cc10883370376 0xcfc21b81a50d0e 0x17c2bc810305c2 0x81202fc2c70a76) (w 0xb6c2b4832d01ce 0xbe412b844b05e6 0x14bc04182e3047e 0xfb41fc4067858e))) (q (q (w 0x5cc11880e30576 0x13dc08384cf02e2 0xa243758335093e 0x197c033838505c6) (w 0x20c0ea819f080a 0x73405180a102ae 0x14bc17c825900be 0x2de00782c701f2)) (q (w 0x2d4071826f0a39 0x1a6c05b823f0016 0xa2412b86e7065e 0x96404182e3070a) (w 0x197c0ab806705f2 0x3e40e6805f058e 0xfc2033c00f0a5e 0x894121825f053a)))) (q (q (q (w 0x4b40e7856d0b72 0x19c2b984470d32 0x55c17181d5033a 0xbe412b805f0106) (w 0x14bc0e680a30142 0x17e07c800f058e 0x17a033c1a50d0d 0x24e02f80930b36)) (q (w 0x73402f80a900dd 0x1be00780930a76 0xa2401482590149 0xb1c170834105c6) (w 0x1a1c21285048053 0x2a40428028814b 0x17c052857300de 0x73416382f904ae))) (q (q (w 0x3c07c80930a76 0x7e2007c05f0362 0x43c1ba4029890e 0x1be1ce81d280bf) (w 0x111c34c861d0b91 0x24e0fb81f2810b 0x1af4274822302b5 0x55408640a98b52)) (q (w 0x63c0fb40b78366 0x1862068c2190baa 0x18741e440f98886 0x3ec19480ba8217) (w 0xee41f3801c8177 0x71a00ec2510232 0x1b1c0fe4137844a 0x55e051849e82ab))))) (q (q (q (q (w 0x7140adc17f0c39 0x4b40528687077a 0x5c607780d0814b 0x8941ba81fb0419) (w 0x6c600785768347 0x6c421881a30b95 0x6ee09580048347 0x14120e1c21b0b79)) (q (w 0x10940e283bd02b6 0x14ea0adc4430396 0x44c2f741a38346 0x7561aa827e83a7) (w 0x52a0f7c03b0c69 0xfc2c141f387c6 0x816021823883f3 0x6e40d3810f0295))) (q (q (w 0x65c0f741a7837a 0x88e1ee83de841b 0x752112c365072d 0x178c15141d586c6) (w 0x68c041823983da 0x90636b83d90a5e 0x15e20adc12d02b5 0x1232120c56d0482)) (q (w 0xc942d14243844e 0x97e1ba86cc84ab 0x3e612180f90481 0x90620584170775) (w 0x123a121c32b04f1 0x8c1e24269844e 0x9be2f883b884db 0xba07cc0f904d1)))) (q (q (q (w 0x37406d819b06fe 0x16f40fb8093046e 0xbe080821f0c5e 0x152a049c00f0a8e) (w 0x24e07c80930912 0x36e10f81d104bd 0x15942a081d181de 0x24e07c800f0126)) (q (w 0x24c29584ff0ae9 0x9a600780f90a8e 0xb1c2ba83490cbd 0x3c0d1809304d2) (w 0x9a4121852084d3 0x17cc0d1424381f2 0x90c04985490692 0x3cc06d409381f2))) (q (q (w 0x3ce072865881b7 0x24e13481d10125 0x3e634782350d49 0x2120e8c3d70545) (w 0x18c209bc12d026e 0x14ba11ac1b10126 0x90e0d880930c0a 0x9a60d186d90ad1)) (q (w 0x20c13486a70a81 0x8d40d182c70486 0x24c0b842358af2 0x96c2e34093846a) (w 0x2140bf81c4846b 0x12121c12d0d9e 0x1aa402380870152 0x44171404781d6))))))) (q (q (q (q (q (q (w 0x12b2054c1b5066a 0x68c163806f0592 0x1be1b9809308c6 0x14aa074c0e90a15) (w 0x7ac0864269808e 0x4da13dc1b3036a 0x20c0574137888e 0x1252143c0e7050b)) (q (w 0x191423e429d8336 0xdc3754225844a 0x170411d81b68543 0x6c424185688477) (w 0xf8c13742bb8126 0x180c297426f8226 0xa1c161c4430856 0x118c0d885870346))) (q (q (w 0x1ba143c2bb0126 0x28c23185870106 0x56c2b981a30586 0x6c404982bb050e) (w 0x1bc137856c80df 0xb0c04182c704be 0x1be0d180930362 0x24a137c6ab0a41)) (q (w 0xa1e0d884430d26 0x141ad80c501ad 0x5140368111057e 0x13402a819703de) (w 0x84c094851301da 0x6c4049828704be 0x10ac13782bb00de 0x31604981b1090a)))) (q (q (q (w 0x3b40cb804d00d5 0xe3c15982b90a3a 0x8fc179815b04be 0x20c0d880e705c6) (w 0x68c15d806f018a 0x3c2c4406b858e 0x1ae035809308c6 0x1da037c42b089d)) (q (w 0x1bc04940778836 0x1842037c06b0362 0x862049c0a304b6 0x78c0db40c581de) (w 0x68e1d382e28253 0x47e128811f0775 0xcd2085c10b0795 0x4b40e241b18342))) (q (q (w 0x6b40e341ef843e 0x29605285728427 0x1b2a10cc24b0b9d 0x12125c41d03a6) (w 0x111c133817f0426 0x4b434c86cf010a 0x946357814a8427 0x7ca137c37509b5)) (q (w 0xdd412841f388c2 0x187a128c47f07c6 0xf8c13f814b07de 0xa6422f846107c2) (w 0x7cc14c428788f6 0x12c20f9c1ff08f6 0x69404f429987d6 0xaee2158626813f))))) (q (q (q (q (w 0x7208fc43b023d 0x10cc0f9401d8096 0x946219825083e7 0xbbc1d98165052d) (w 0x6f4210847f084e 0x2740dc843706d6 0x941d5409d8422 0x6e6076820c82cb)) (q (w 0xb920dec1ff04a1 0x6f41dc833f047e 0x92c0a4811307c6 0x1ac1e7856d04be) (w 0x56c215844f0ae6 0x6f612581bc80d7 0x73a035c06b0aed 0x1412106c4150842))) (q (q (w 0xaac1f8421187fa 0xc403082730b72 0x14ea018c267025e 0x186297806b0106) (w 0x18403580790c15 0x18ec0d2815480c3 0x1ac03c842b0886 0x40c035406180c2)) (q (w 0x14dc04182688207 0x186081806100d6 0x362035c1fd034d 0xaf433b405b80b6) (w 0x105c21281c88207 0x187c0bf84da825f 0x15b41e8857282ab 0x1ae21b806a834f)))) (q (q (q (w 0x10dc0fe84af0295 0x184288800e84a3 0x3c1e9857284d3 0xa5e1e9853484e7) (w 0xe840e981550109 0x85436e408584d2 0x184042827282ab 0x49c28681c680c3)) (q (w 0x904239847504a2 0x83c0d281170772 0x6840da4085866e 0x6dc08484f483a7) (w 0xf426b420f820e 0xba201ec13304ce 0x26c06c41338032 0x51c2be424180a6))) (q (q (w 0xd5c1b3827e828f 0x5ee0bd813e84a3 0x832134c1790295 0x11fc02c827386ea) (w 0x16604d86b701b2 0x36423f80170d59 0xd7c078809b0d6e 0xaae0308556802f)) (q (w 0x8cc05a81830cad 0xab40bd42bd8dbe 0xef40da8505020a 0x5ee096819d084a) (w 0x1215fc0450009 0x1641ba85b70372 0x12c00240598a3a 0x6b40bd802d0587)))))) (q (q (q (q (q (w 0x83a016c447084a 0x8a4107417b8992 0x2bc05081568593 0x55e0d986b90452) (w 0x4b4223802d0395 0x2c1d7402d8a76 0xc602180308453 0x1216fc19f0365)) (q (w 0x15c1f242e5811a 0x6440a5864f018e 0x2342fe4057832e 0x6dc0a78232832f) (w 0xdac28442e983d6 0x141413582ee8657 0x842135c41d083e 0xbbc20786eb058a))) (q (q (w 0x141c140824904fa 0xdac21a832b04d6 0x9ae073822e8423 0xc618d803109e5) (w 0xc2140c07909e5 0x155c2b4802d00f2 0xa1c108403180c2 0xe3c0f1837306e2)) (q (w 0x10d40c582b90466 0x39c1c2849106d6 0x52413742118a96 0x84428e80ed01aa) (w 0xb403f807906d6 0x10fc15581ef0062 0xb629d80610aae 0x40a018c2cd05f5)))) (q (q (q (w 0xb4297414981e2 0x35607680d4805b 0x10d41ab82d305cd 0x9be19185928423) (w 0xc7421a844d0c59 0x2e416a8040850f 0xdac191809705d6 0x1b0c1a84095812a)) (q (w 0xfac12c8220812f 0x25621a80948173 0x9d2155c3230d11 0x86213ac24d0646) (w 0x3ac04a42c58846 0x3ae07582aa812b 0xaae1fa828d012d 0xb5603f807b0945))) (q (q (w 0x14ba155c2ab0721 0xbd41e042fb81d6 0x82c11b42f58806 0xcae28e819b01ee) (w 0xe3c15c854b043e 0x17ec0848228865b 0x1a402e80048213 0x7fc06a815f0482)) (q (w 0x16dc02680ed0c26 0x10d415c84910a3a 0xacc11383850896 0xcb41c6833f071e) (w 0x24278802680d3 0x2bc05a82f70dd6 0xdc41b9809681ab 0xdc41b982aa812f))))) (q (q (q (q (w 0x35626380d482bf 0x35403f807b0ded 0xdc415a815e81ab 0x125a06ac2f501aa) (w 0xa341fd80ef0416 0x1842318391012e 0xae4195415f843e 0x1a42a5821f02be)) (q (w 0x13ac264823282bf 0x602114c2b707e6 0x62c0de851d024e 0x19041fd856d0306) (w 0xcfc04b8289051a 0x118c06a83e90722 0x3541f6822900c2 0xdc41b9806108c6))) (q (q (w 0x14ec17d815f00d2 0x274075802d0ae6 0x82c14e851c80d3 0x39407380e10a96) (w 0x14a2034c2fb00d2 0xb14137409787a6 0x84413882a904fe 0x10d4191804f04ea)) (q (w 0x3560d38097049a 0x103c23f80790251 0xdac075c41d086a 0x57e1e985448253) (w 0x78420c80cb0d45 0x4d40d582370966 0x71412585c50296 0xdac10d812f0b7a)))) (q (q (q (w 0x1a40d383e30416 0xee408281288197 0x21414b8435076a 0x1a406581a7049a) (w 0xdac04d840e8197 0x69c12681190b8a 0x1b440da412980d2 0x73a097c19d084e)) (q (w 0x60e20c841f0c96 0xaf40f1827308f5 0x10d40c186a300f2 0x4fa097c12f01ce) (w 0xcc09581cf02aa 0x1e404680b5000a 0x105c21283b1081e 0x7cc093812e8067))) (q (q (w 0xf8c1c2844b0922 0xdac01985c5020a 0x32c0af80e70252 0x3541268085052e) (w 0x3aa019c069034e 0xcc1da83b9020a 0x934042829706d6 0xce0348435034e)) (q (w 0x7f2034c3d50a85 0x17c2ee813d02f2 0x25401681a50d22 0xce019812d086a) (w 0x149202fc54b054e 0x102042c033012a 0x19f402480bd0112 0x14bc042831f01ea))))))))) (q (q (q (q (q (q (q (q (w 0x16f4047806a8083 0x88412d812480d7 0x75c20440858c2e 0x13bc10b82cd03b2) (w 0xe001849909b2 0xb22044c2cf0d75 0x55a047c10900fe 0x15a205ec1a100f6)) (q (w 0x183432040338066 0xc24f83db02f6 0x2f40bd4003873a 0x5cc18d800300f6) (w 0x2c2001c0b9073a 0x96c0be80230502 0xa05cc01f0146 0x5cc1af80b9011e))) (q (q (w 0x17c0d38033073a 0x1ac00240038082 0xc29d809f0b52 0xfa40424003842a) (w 0x64403d807f0302 0x78c0ff820f024e 0x6e414d806480d7 0x15c002803b00ba)) (q (w 0x10d400b81970af6 0x1aa02bc0ff06be 0x15c032c1ff02d6 0x15e379851d0172) (w 0x1409580590419 0xd7c21a8017032e 0x2e4032851d01fe 0xcc379851d00ae)))) (q (q (q (w 0xc02f8041034e 0xc04e853a8007 0x52413f40038ada 0x198c10884230432) (w 0xd7c21a831b049a 0xe2b980030066 0x27400180950059 0x5e34185be8007)) (q (w 0xe5a019c40d040d 0x68411d404186a6 0xdec1cc4057880e 0x87c2c640598622) (w 0x1961a1827c80bf 0x2cc01180250789 0x161413c40238c92 0x1ae14c83f4804b))) (q (q (w 0x41420081d10771 0x2160f681b70366 0xb82047c3630ce9 0x104414840958596) (w 0x27e16e8470813b 0x1f603e8081093d 0x1952037c3cf00dd 0x155a05cc39d02e6)) (q (w 0xe4205ec5770642 0x6c09940cb8696 0x35607e86328037 0x12ca075c4010b85) (w 0x16cc17240ff8ba2 0x199c00c830d05a2 0x35413f41098aae 0x76a06ac36906b2))))) (q (q (q (q (w 0x4142c78573034e 0xc3411f856d05a2 0x49605e85570212 0xcfc21a80cd0af1) (w 0x41400c801b05da 0x1854002401b85a2 0x111413182710086 0x4a63148578819b)) (q (w 0x15cc094843508ed 0xb44082801b019a 0x42409285110ada 0x155c1868557017a) (w 0x5640a982328037 0x4262d381ba819b 0x10641b0805b05dd 0x66c09a80f90916))) (q (q (w 0x16e10d80d1046e 0x3161c2848b0189 0x58c090843900b5 0x15b200ac0d9002a) (w 0x119410d81130252 0x140ce812b038a 0x1e400c808d036a 0x15a41b08101002a)) (q (w 0xc29d844b018a 0x7da00ac1050ac2 0x5600a81610386 0x16f40e281f50211) (w 0x10f408781150436 0x6c05e8557002a 0xbf4152828a802b 0x6607380ab0902)))) (q (q (q (w 0x155c00183d90af1 0x16e05e801b0ac2 0x51a00cc4070031 0x334119822f02de) (w 0x6dc101828d0032 0x45c29d81ed033e 0x15e4082805b0ada 0x6c2b085570006)) (q (w 0x6605e80150a96 0x78c29d843d0ca1 0x100400c846d0546 0x15842ab80030af2) (w 0x2f400a854b0036 0x69434f85b08033 0x41400c83cd0a76 0x542a580030af2))) (q (q (w 0x155c05e801b0ac2 0x19ea00ac55705f6 0x53c0db401986ee 0x21c05d401b82a2) (w 0xe04130830680b7 0x23616886730c7a 0x37205dc0c701a5 0xe0c13f40c581de)) (q (w 0x39c11940d18702 0x11240d681ca81a7 0x9241b482e681b3 0xc1c181840b01a2) (w 0x376168830d04ca 0x3e606e809b05c9 0x342084c36901a1 0x1da068c1090b3e)))))) (q (q (q (q (q (w 0xc0c13083050676 0xb4406e824f000a 0x102c182407781a2 0xb4403b82eb01bb) (w 0x374176407781a2 0x1de06882d100ee 0x1dc14a80d101b9 0x8da03bc0f905a2)) (q (w 0x7dc2ef40d183ee 0x1da06ec1930332 0x5fc1f84077861a 0x7740ae826881f3) (w 0xbe420180268213 0x99c157402785fe 0x77431d4113888e 0x1d621d80750c56))) (q (q (w 0x1d421481df0c55 0x10ec0d283a1088e 0x59c04581c080eb 0x4c40a5811d076e) (w 0x1d421d81a50742 0x69407c81ce80eb 0x1d41e48501055a 0x44a03ac4470742)) (q (w 0x47c03a80050742 0x6240a340758742 0x2640024115830a 0xdf418540998116) (w 0x47e2418286823b 0x372062c21f0189 0x1ec0e940dd81fa 0x8e1e88022824b)))) (q (q (q (w 0x1a52094c3d30ae1 0xb8414480b102ca 0x137a097c595058e 0x4bc0e68001054a) (w 0x20c29c412f8d2a 0x1bbc04241318a5a 0x4a2099c083010b 0x57c14b81a7010a)) (q (w 0x1411f827104ce 0x1e404380910b2a 0xbc0078123017e 0x3d4027832700c2) (w 0x15fc03a8128809f 0x4da03ac00f00c2 0x28c05080a9033a 0x1a6412b82fd010f))) (q (q (w 0xe8c03a85390262 0x3c296857f0252 0x4ba03ac061058e 0xa241a28521010e) (w 0xb1c2ca82e1010a 0x7410940858746 0x13c03a808500f2 0x25a00ec061005e)) (q (w 0x3c00e815f0266 0x76017804f00ea 0xe9c02b80a3025d 0x6dc0d985950512) (w 0x7b404185e5045a 0x3c00e80690b6a 0x76017804f00ea 0x742878067034d))))) (q (q (q (q (w 0x81404c402f801e 0x45c19b868b03f6 0x740078243052e 0x86c0e3401d805e) (w 0x11141d0858a805f 0x1840018550809f 0x120c18e822480af 0x1842a880570ade)) (q (w 0x10427640678aba 0x120c14780670726 0x154402b856f063a 0x174a020c55d00c2) (w 0xe6c06782bb082a 0xc741b284830082 0x1842a880570ade 0x15442b7811f0aba))) (q (q (w 0x1062ae806100ae 0x13b41ca406786fa 0x1041b280f10b5e 0xdec1bb827e80d3) (w 0x23a034c04100d2 0x19e034806701e2 0x10603383110081 0x1554216806f0ad5)) (q (w 0x19e04e855f085e 0x954033815b0ae1 0x1a61b0863e80cf 0x32a037c0c90679) (w 0xdcc1b8827d056a 0x10cc32e40758dd2 0x1a618d8068810b 0x21e0fb80dd0505)))) (q (q (q (w 0x167a037c37900dd 0x6b4002409186ba 0x236186808c812f 0x242015c02b0389) (w 0x15c2ae40918636 0x236224808c80af 0xc2033c0670acd 0x16c002403186e2)) (q (w 0xca407d804903f2 0x16e36c854c8093 0x2662f3809f0365 0x262024c0490a5d) (w 0xf3c0f683d901d6 0x23c081827e8133 0x27e15880f8813b 0x9da050c1ed0bfd))) (q (q (w 0x33411982a3029e 0x43c29d40a383d6 0x2fe08d853a8153 0x14ea045c08b0a75) (w 0x45c29d40c9834a 0x3360d781208197 0x14ea067c3090a75 0x6a429d40dd83f6)) (q (w 0x3d62d8853a81d7 0x14ea07cc5e10a75 0xcdc29d40fb837e 0xb60d7802c821f) (w 0x2417184070bd5 0x56c2a8400b8016 0x1842ae41178aa6 0xb041cd4117822e))))))) (q (q (q (q (q (q (w 0x16418881d50c42 0x46e030857880b3 0x1208fc2d304fd 0x183c17c41218b6e) (w 0x48e1b983eb04b2 0x312094c1e505bd 0x802062c08f0bf2 0x5a406b412f8d36)) (q (w 0x155c030856081af 0x29c000803880c3 0x17602e85ac8073 0x45a098c0c90b49) (w 0x17d408d411780ae 0x4d6219866a8267 0x21a06ac05301a9 0x204005408781ee))) (q (q (w 0x8e1ce80228017 0x7da040c21b01a1 0x71411b80d1824e 0x240da40f7843e) (w 0x6c209bc07f0162 0xa24123413f880e 0x44410d414985c6 0x3da088c1410d22)) (q (w 0x25424f414f8336 0xdf42a6407d80fa 0x49c02a8080812b 0x1560cd813b00da) (w 0xbcc0168003022d 0x36006810c8103 0x4361d0811904a5 0x3340a581ab0221)))) (q (q (q (w 0x50c0a08195031e 0x32c07d40cd825a 0x4460f482de81f7 0xd0c1a5846900d5) (w 0x4422d827a80d7 0x4617082e3068e 0xe74011825d0d2d 0x45e0cd85f68047)) (q (w 0x13408b80d10285 0xa8405a40d18336 0x68c008413b815e 0x54609682928287) (w 0x32021c0430585 0x79c26e811107b2 0x28c0c284c109a2 0x7b407380d300ea))) (q (q (w 0x54e0f48638801b 0x5120aac03b057d 0x86a025c04b0232 0x15408b806d02c6) (w 0x63c07f40558336 0x10ac330406d832a 0x45e2bb80ff8892 0x48201dc03b00b9)) (q (w 0xcfc186863f0b66 0x15d41a4855305a2 0x123c2e9405d822e 0x123c22941198882) (w 0xe141138145862a 0x158a02ec11700ba 0x1742b440418082 0x110400c869a82af))))) (q (q (q (q (w 0x3c4189837d072a 0x2720abc33f02ae 0x15941be80f10b5e 0xc440ab833f00ba) (w 0x2760ab805d0aca 0x1742b280f100b1 0x89c0ab809d091a 0x6420a806e80b3)) (q (w 0xd242a4405d85ae 0xa0a04ec53d0a82 0x46404e41578322 0xc5400b411980b2) (w 0x46607f81190882 0x49c0a582090109 0x17c0e284210356 0x1642a3833f043e))) (q (q (w 0x35c23f405f8232 0xce23080c70066 0x3dc01980df0b39 0x82c1b780ef043e) (w 0x199407e80548067 0xe3c15982b90a36 0x3940a7851a80ab 0xcfc019805501c2)) (q (w 0x1642a385650416 0xce08c852b00be 0x122c02c81710a8d 0x21a019c1190066) (w 0x3bc1208053008a 0x15607780f6808b 0xcfc18885910189 0xcc02c85470202)))) (q (q (q (w 0x1ac202fc03306fa 0x104418240858912 0xdf4189844108a2 0xc5c019c03300be) (w 0x19a401f86c080bf 0x151c019805f0b32 0x174097403f80b2 0xc3c340809c80bb)) (q (w 0x16418c8441067e 0x166019803f01b6 0xfc02c83190d09 0x1b402a40338066) (w 0x6413f403f8892 0x9fa00cc31100c6 0x2ec0a5405580de 0x51202cc15703fe))) (q (q (w 0xc54220801701fe 0x5c042854a802f 0x89c08b8144802f 0x17fa02fc577002e) (w 0x7b402485570106 0xe1408e845500ce 0x1104019801700be 0x25a00bc577062a)) (q (w 0x8740c786250096 0x4b41d081130216 0x10341784033888e 0x12e02180cc8093) (w 0x39401a405f835a 0x18e0348120806b 0x19e2a580db0a5d 0x1552036c3210aed)))))) (q (q (q (q (q (w 0x158408d806d00c2 0x16dc09c406f802e 0x1140aa80d4810b 0x1162db80850336) (w 0x12043c6230ad9 0x16c2ac403b8076 0x344079851680b7 0x15340378349043e)) (q (w 0x156429f801700da 0x4cc2ab4017802e 0x8d200bc01700da 0x25e1a583870112) (w 0x15da00bc0170ad1 0x2f200bc01700ce 0x15a403780170db2 0x1b4012852280cf))) (q (q (w 0x19c2b480170d66 0x19c297401780de 0x15dc00b80790c16 0x15dc369854a802f) (w 0x56c2b94025802e 0x19c04c808680cf 0x1b42bb83250aae 0x5e0378025002e)) (q (w 0x962a280450a31 0x1822022c0570ae1 0x151202bc1f10bc6 0x7bc2ae8067807e) (w 0x106020857080db 0xfea037c0a7026d 0x8405a4087856a 0x3640254099815e)))) (q (q (q (w 0x2761b585cc8097 0x15a205dc5610aae 0x152a014c5790052 0x26401c406d80da) (w 0x18a01cc0af016a 0x2f62ac8517007a 0x2f2062c1510a9a 0xe205ec5570602)) (q (w 0x1284254814701d2 0x31e09480e7099e 0x12a40a3850b0071 0x4a4066c4cf0942) (w 0x7c000806e81a3 0x18040ce800504f6 0xe84086820d039e 0x6223812d0ada))) (q (q (w 0x8ac1fb820d0b41 0x1562037c20f03c6 0x1bc00f808d00c6 0xac421a82510002) (w 0x2f42ab83e9013e 0x38c0968579018a 0x16bc1b2812e8003 0x7e16d80610ad2)) (q (w 0x31c06880e10002 0x133c26584a1097a 0x62bc85730252 0x403c80830175) (w 0x124423c40018af2 0x4b422381cf07ae 0x8540bb81e307ee 0x112c1c286db01a6))))) (q (q (q (q (w 0x18e0c28227002e 0xf2c1b282630ab1 0x104c21283d708fe 0x5dc10681cf07ee) (w 0x8cc11881e3042a 0x1be0968447030a 0x7c06286710179 0x5ac03780e101c6)) (q (w 0x42b9857900c6 0x1c40a1400180da 0x2c16c81a1024a 0x20c14280b50042) (w 0x1a64288401f81ce 0x5c2b982630002 0x2042bc40018ac2 0x1542000c0170002))) (q (q (w 0x18e03c8083013a 0x19c0f580d30081 0x6e2b880630036 0x141421283750cfd) (w 0x6c131814d025a 0x414336401b8002 0xbc019805e8083 0xbe223812d0a7e)) (q (w 0x14029809b00b1 0x4d2019c0ed0b6e 0x6dc11f855b020a 0x153404185c1020e) (w 0x145c026803d0066 0xbc0f5814d030e 0x114000802d029a 0x62bc80170036)))) (q (q (q (w 0x6e2b0803f0a95 0x6c179800300c1 0xa7c011402d802e 0xdc0d0827b073a) (w 0x12f42618039014e 0x132c25484a109ce 0x2bc05a8099099e 0x39c00b812905d2)) (q (w 0x49405c80108047 0xb6401181a100e2 0x2d40058021003e 0x2342ab8083050a) (w 0xb4073800105e6 0xe00185608023 0x460088061002e 0x20c09f80b70bd5))) (q (q (w 0x1f40388148803f 0x12ec25f849309c6 0x152a00fc083003e 0x3c402e40238052) (w 0x8400f40298622 0x20c05780b50016 0x7e2d7812e8017 0x862b4811d0aad)) (q (w 0x5c010800300c1 0xd94070801e8007 0xf4405c80cc803f 0x15a400f800b05d2) (w 0x4a408d82db00c2 0x8c0018083002e 0x212000c0010022 0x42bc400380d2)))))))) (q (q (q (q (q (w 0x2e32685568003 0x137422c85c30081 0x13c025401183d2 0x15cc2a58561025a) (w 0x9ac0088114803f 0xe14005805b01a6 0x7c00086d903da 0xd416a400b8ae6)) (q (w 0x39403a86eb0276 0x15440428007004a 0x502008c1330a8a 0x4b42db8043002a) (w 0x400580110266 0x3400581330aae 0x15b2005c0010016 0x4141eb866f07b2))) (q (q (w 0x155c26e86ed0023 0x34c051816f028e 0x7b407386d90d1a 0x8f200ac0010036) (w 0xbdc1e1838d02da 0x1014268869707da 0x240db81b503e2 0x2d404c84c70dd6)) (q (w 0x4441e98075015e 0xd2c0324009802e 0xce404480c0803f 0x861b882cd08ae) (w 0x7c0108223010d 0x127425c84d3031a 0x6ca00fc4d1099e 0xe2c035817506da)))) (q (q (q (w 0xfb400b811107a6 0x2c403984a68047 0xf0c17b8405026e 0xe2417a8175078e) (w 0xf4c1f6809301ca 0x16dc01d4025802e 0x95c00380850a2a 0x9404480270932)) (q (w 0x13bc26284b70186 0x4cc2ab84eb09aa 0xfb404980e50246 0x19ba012c01707a6) (w 0x2140098543020a 0x13840038051048a 0x12d424c83d70956 0x2b42358607096e))) (q (q (w 0xc422b80210112 0x4cc2ab802506e2 0x7c01183ed0126 0xf4c091811101ca) (w 0xfd2003c0170012 0xfb400383dd056e 0x4441e98123003e 0x5400480e5002e)) (q (w 0x402b80010016 0x96c201826c800f 0x1bac16a86f70166 0x1fc00b83d300ea) (w 0x25c17f400980f6 0x8d2009c031070e 0x24c30882d50de2 0xc403d807f07a6))))) (q (q (q (q (w 0x8600b80090156 0x7c11181f108e1 0x4c0a9802107da 0x2407280ab0062) (w 0x48c000800700fe 0x5c005801507a6 0x1e0008015001a 0x40c024811f00a9)) (q (w 0x3c41b0831b0122 0x155c001854a8013 0x6c00b8569003a 0x440db4003800e) (w 0x7b400480790472 0x15a400b801d0aae 0x2603c80088017 0x400180070015))) (q (q (w 0x3c404780188017 0x153404a83110892 0x2600580830012 0x242ac80770a9d) (w 0x2600580070106 0x1584050833f0051 0xc00580090ad2 0x11c2978001000e)) (q (w 0x504084802a8003 0x2fa001c12b027a 0x406440078002 0x2e00080ce8013) (w 0x3aa006c00101b9 0x407a40118002 0x5600080f88027 0x32a00bc0010115)))) (q (q (w 0x405440198002 0x76000810e8037 0x4c200fc00101f5 0x5c00240018002) (w 0xc00f8009002a 0xdd2001c01d0032 0x440e48005000e 0x600084490012)) (q (w 0x16005801b04bd 0x110c00286c70019 0x1a7c00940058012 0x42b040078012) (w 0x1c2ab81a7001e 0x2942bb8003077e 0xa 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2714911 : (runProg 5 (evenMask 217) (s2714911,get4 s2714911 0) p2714911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h56 h58 h59 h63 h64 h75 h78 h79 h81 h91 h92 h100 h116 h120 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u84 := (R (R (R Z4033 u20 20) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u130 := (R Z3330 u207 207)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2714911 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1537,(R u57 Z2925 57),(R u1 Z5 1)⟩,⟨Z474,Z1905,Z3210,Z474⟩,⟨(R u78 Z819 78),Z2217,Z3756,(R u78 Z819 78)⟩,⟨Z1180,(R u79 Z2421 79),Z1180,Z1180⟩⟩,⟨⟨(R u1 Z90 1),(R u79 Z1587 79),(R u121 Z2941 121),(R u1 Z90 1)⟩,⟨Z516,(R u37 Z1960 37),Z3326,Z516⟩,⟨(R Z934 u81 81),(R u100 Z2263 100),Z3925,(R Z934 u81 81)⟩,⟨(R u57 Z1245 57),(R u121 Z2516 121),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 Z176 100),Z1729,(R u121 Z3028 121),(R u100 Z176 100)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z2048 100),Z3496,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z2330,Z4070,(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨Z1339,(R (R Z2615 u59 59) u179 179),Z1339,Z1339⟩⟩,⟨⟨(R u79 Z343 79),(R u100 Z1796 100),(R u121 Z3138 121),(R u79 Z343 79)⟩,⟨Z777,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3637,Z777⟩,⟨(R u85 Z1107 85),(R u78 Z2368 78),(R (R Z4132 u63 63) u127 127),(R u85 Z1107 85)⟩,⟨Z1496,Z2796,Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1541,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z38 1)⟩,⟨Z489,(R u37 Z1910 37),Z3309,Z489⟩,⟨Z903,(R Z2221 u75 75),Z3854,Z903⟩,⟨(R u56 Z1197 56),Z2444,(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨(R u1 Z103 1),Z1609,(R u121 Z2945 121),(R u1 Z103 1)⟩,⟨Z565,(R u101 Z1985 101),Z3357,Z565⟩,⟨(R u84 Z968 84),Z2268,Z3933,(R u84 Z968 84)⟩,⟨(R u121 Z1271 121),Z2560,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u100 Z182 100),(R u100 Z1749 100),(R u121 (R u91 Z3041 91) 121),(R u100 Z182 100)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u57 Z2070 57),Z3517,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1060 85),Z2341,Z4077,(R u85 Z1060 85)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u92 92),(R Z2642 u116 116),(R (R u91 (R Z1390 u75 75) 91) u92 92),(R (R u91 (R Z1390 u75 75) 91) u92 92)⟩⟩,⟨⟨Z402,(R Z1817 u97 97),Z3178,Z402⟩,⟨Z797,Z2165,Z3651,Z797⟩,⟨(R u85 Z1112 85),(R u78 Z2373 78),(R (R Z4140 u63 63) u127 127),(R u85 Z1112 85)⟩,⟨Z1507,Z2806,Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u78 Z1545 78),(R u121 Z2933 121),(R u1 Z45 1)⟩,⟨(R u78 Z496 78),(R u101 Z1933 101),(R (R Z3315 u120 120) u127 127),(R u78 Z496 78)⟩,⟨(R u84 Z921 84),(R u100 Z2254 100),Z3872,(R u84 Z921 84)⟩,⟨(R u84 Z1214 84),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩,⟨⟨(R Z139 u75 75),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2976 121),(R Z139 u75 75)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1998 101),Z3428,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z980 91),(R u37 Z2278 37),Z4041,(R u91 Z980 91)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2574,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R u100 Z1754 100),(R (R Z3102 u92 92) u116 116),(R (R Z271 u5 5) u14 14)⟩,⟨(R u78 Z714 78),(R u121 Z2093 121),Z3525,(R u78 Z714 78)⟩,⟨(R u21 Z1078 21),(R Z2354 u14 14),Z4117,(R u21 Z1078 21)⟩,⟨(R u21 Z1449 21),Z2649,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u1 Z421 1),(R (R u100 Z1868 100) u116 116),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z421 1)⟩,⟨(R u79 (R u78 Z807 78) 79),Z2169,Z3666,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1133 21),Z2383,Z4152,(R u21 Z1133 21)⟩,⟨Z1518,(R (R (R Z2856 u117 117) u120 120) u127 127),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u91 Z1580 91),(R u121 Z2937 121),(R u65 Z69 65)⟩,⟨(R u78 Z502 78),(R u101 Z1938 101),Z3321,(R u78 Z502 78)⟩,⟨(R u84 Z925 84),Z2259,Z3911,(R u84 Z925 84)⟩,⟨Z1222,Z2486,Z1222,Z1222⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z1655 u92 92),(R u121 Z2980 121),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z613 u75 75),(R u56 Z2031 56),Z3447,(R Z613 u75 75)⟩,⟨(R u84 Z1021 84),(R Z2299 u173 173),Z4048,(R u84 Z1021 84)⟩,⟨(R Z1335 u92 92),(R Z2590 u116 116),(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩,⟨⟨(R u78 Z290 78),Z1782,(R u57 Z3112 57),(R u78 Z290 78)⟩,⟨(R u78 Z723 78),(R u121 Z2106 121),Z3610,(R u78 Z723 78)⟩,⟨(R u21 Z1085 21),(R u78 Z2362 78),Z4124,(R u21 Z1085 21)⟩,⟨(R u21 Z1462 21),(R u56 Z2764 56),(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩,⟨⟨Z459,(R u37 Z1875 37),Z3206,Z459⟩,⟨(R u79 Z813 79),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3742,(R u79 Z813 79)⟩,⟨(R u85 Z1157 85),(R u79 Z2412 79),(R (R Z4167 u63 63) u127 127),(R u85 Z1157 85)⟩,⟨Z1530,(R (R (R u56 Z2884 56) u64 64) u184 184),Z1530,Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u78 Z1538 78),(R u57 Z2926 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z475,(R u37 Z1906 37),Z3302,Z475⟩,⟨Z822,(R Z2218 u75 75),Z3757,Z822⟩,⟨Z1182,(R u79 Z2426 79),Z1182,Z1182⟩⟩,⟨⟨(R u1 Z91 1),(R u91 (R u79 Z1591 79) 91),(R u121 Z2942 121),(R u1 Z91 1)⟩,⟨Z521,(R u37 Z1961 37),Z3327,Z521⟩,⟨Z936,(R u100 Z2264 100),Z3929,Z936⟩,⟨(R (R Z1256 u17 17) u27 27),Z2541,(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z1732,(R u121 (R u91 Z3029 91) 121),(R u100 (R u84 Z177 84) 100)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z2055 100),Z3501,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z2332,Z4071,(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R Z1340 u92 92),(R (R Z2616 u59 59) u179 179),(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩,⟨⟨(R Z349 u69 69),(R u100 Z1799 100),Z3158,(R Z349 u69 69)⟩,⟨Z794,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3639,Z794⟩,⟨(R u85 Z1108 85),(R u78 Z2370 78),Z4134,(R u85 Z1108 85)⟩,⟨Z1500,Z2797,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u78 Z1542 78),(R u121 Z2930 121),(R u1 Z39 1)⟩,⟨(R u78 Z491 78),(R u37 Z1911 37),(R (R Z3311 u120 120) u127 127),(R u78 Z491 78)⟩,⟨(R (R Z904 u17 17) u20 20),Z2250,Z3866,(R (R Z904 u17 17) u20 20)⟩,⟨(R u56 Z1202 56),Z2450,(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨(R u65 Z117 65),Z1620,(R u121 Z2973 121),(R u65 Z117 65)⟩,⟨Z566,(R u101 Z1988 101),Z3376,Z566⟩,⟨(R u91 (R u84 Z970 84) 91),(R u100 Z2269 100),Z3937,(R u91 (R u84 Z970 84) 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z2562 u58 58) u178 178),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u100 Z1750 100),Z3052,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u78 Z698 78),(R u57 Z2074 57),Z3521,(R u78 Z698 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2343,(R (R Z4078 u63 63) u127 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u92 92),(R Z2644 u116 116),(R (R u91 (R Z1391 u75 75) 91) u92 92),(R (R u91 (R Z1391 u75 75) 91) u92 92)⟩⟩,⟨⟨Z404,(R u100 Z1846 100),(R (R (R Z3179 u58 58) u64 64) u190 190),Z404⟩,⟨(R u79 (R u78 Z804 78) 79),Z2166,Z3661,(R u79 (R u78 Z804 78) 79)⟩,⟨Z1129,(R u78 Z2374 78),Z4146,Z1129⟩,⟨Z1511,(R u56 Z2812 56),Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u78 Z1546 78),(R u121 Z2934 121),(R Z61 u130 130)⟩,⟨(R u78 Z497 78),(R u101 Z1934 101),Z3317,(R u78 Z497 78)⟩,⟨(R u84 Z922 84),Z2255,Z3895,(R u84 Z922 84)⟩,⟨Z1216,Z2470,Z1216,Z1216⟩⟩,⟨⟨Z141,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2977 121),Z141⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z2011,Z3430,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z982 91),(R u37 Z2284 37),Z4042,(R u91 Z982 91)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2586,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z284 78),Z1758,(R (R Z3103 u92 92) u116 116),(R u78 Z284 78)⟩,⟨(R u78 Z718 78),(R u121 Z2096 121),Z3545,(R u78 Z718 78)⟩,⟨(R u21 Z1080 21),Z2358,Z4121,(R u21 Z1080 21)⟩,⟨(R u21 Z1452 21),(R u56 Z2652 56),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨(R Z429 u137 137),(R (R u100 Z1869 100) u116 116),Z3199,(R Z429 u137 137)⟩,⟨(R u79 Z809 79),Z2170,Z3668,(R u79 Z809 79)⟩,⟨(R u21 Z1140 21),Z2387,(R (R Z4153 u63 63) u127 127),(R u21 Z1140 21)⟩,⟨(R Z1525 u14 14),(R u56 Z2869 56),(R Z1525 u14 14),(R Z1525 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u79 Z1582 79),(R u121 Z2938 121),(R u65 Z71 65)⟩,⟨(R u78 Z503 78),(R u101 Z1941 101),Z3322,(R u78 Z503 78)⟩,⟨Z926,(R u100 Z2260 100),Z3915,Z926⟩,⟨(R u84 Z1225 84),Z2487,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u84 Z173 84),(R Z1657 u92 92),(R u121 Z2981 121),(R u84 Z173 84)⟩,⟨(R (R Z614 u75 75) u92 92),(R Z2033 u36 36),Z3488,(R (R Z614 u75 75) u92 92)⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z2311 101),(R (R Z4049 u63 63) u127 127),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1336 u92 92),(R Z2591 u116 116),(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩,⟨⟨(R Z296 u69 69),Z1785,(R u57 Z3124 57),(R Z296 u69 69)⟩,⟨(R u79 (R Z771 u75 75) 79),Z2117,Z3613,(R u79 (R Z771 u75 75) 79)⟩,⟨(R u85 Z1103 85),(R u78 Z2365 78),Z4125,(R u85 Z1103 85)⟩,⟨(R u21 Z1464 21),(R u56 Z2765 56),(R u21 Z1464 21),(R u21 Z1464 21)⟩⟩,⟨⟨Z462,(R u37 Z1879 37),Z3207,Z462⟩,⟨(R u78 Z816 78),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3746,(R u78 Z816 78)⟩,⟨(R u85 Z1159 85),Z2413,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u78 Z1532 78),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1539,(R u57 Z2927 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z479,(R u37 Z1907 37),Z3303,Z479⟩,⟨Z883,(R Z2219 u75 75),Z3765,Z883⟩,⟨(R u56 Z1191 56),Z2435,(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 (R u79 Z1596 79) 91),(R u121 Z2943 121),(R u1 Z92 1)⟩,⟨(R (R Z533 u15 15) u27 27),(R u37 Z1969 37),Z3328,(R (R Z533 u15 15) u27 27)⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),(R u100 Z2266 100),Z3931,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2551,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z1733 u33 33) u36 36),(R u121 Z3039 121),(R u84 Z179 84)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2064,Z3505,(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z2335,Z4072,(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u92 92),(R (R Z2618 u59 59) u179 179),(R (R u91 (R Z1388 u75 75) 91) u92 92),(R (R u91 (R Z1388 u75 75) 91) u92 92)⟩⟩,⟨⟨Z400,(R u100 Z1800 100),Z3167,Z400⟩,⟨Z795,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3641,Z795⟩,⟨(R u85 Z1109 85),(R u78 Z2371 78),Z4138,(R u85 Z1109 85)⟩,⟨Z1501,(R (R Z2802 u117 117) u120 120),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u78 Z1543 78),(R u121 Z2931 121),(R u1 Z43 1)⟩,⟨(R u78 Z492 78),(R u37 Z1913 37),(R (R Z3312 u120 120) u127 127),(R u78 Z492 78)⟩,⟨(R (R Z906 u17 17) u20 20),(R u100 Z2251 100),Z3868,(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1203 u20 20),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z1203 u20 20),(R Z1203 u20 20)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2974 121),(R u65 Z118 65)⟩,⟨Z570,(R u101 Z1996 101),Z3424,Z570⟩,⟨(R u91 (R u84 Z971 84) 91),Z2272,Z3938,(R u91 (R u84 Z971 84) 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2563 u58 58) u178 178),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u100 Z1752 100),(R Z3099 u116 116),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u78 Z708 78),(R u57 Z2076 57),Z3522,(R u78 Z708 78)⟩,⟨Z1076,Z2346,Z4114,Z1076⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u92 92),(R Z2645 u116 116),(R (R u91 (R Z1392 u75 75) 91) u92 92),(R (R u91 (R Z1392 u75 75) 91) u92 92)⟩⟩,⟨⟨Z405,(R u100 Z1866 100),(R (R (R Z3180 u58 58) u64 64) u190 190),Z405⟩,⟨(R u79 (R u78 Z805 78) 79),Z2167,Z3663,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1130 21),(R u78 Z2375 78),(R (R Z4147 u63 63) u127 127),(R u21 Z1130 21)⟩,⟨Z1513,(R u56 Z2813 56),Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1553,(R u121 Z2935 121),(R u65 Z67 65)⟩,⟨(R u78 Z498 78),(R u101 Z1936 101),Z3318,(R u78 Z498 78)⟩,⟨(R u84 Z923 84),(R u100 Z2257 100),Z3903,(R u84 Z923 84)⟩,⟨(R u84 Z1219 84),Z2483,(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨Z146,Z1641,(R u121 Z2978 121),Z146⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u56 Z2019 56),Z3445,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z1016 84),(R u37 Z2287 37),Z4043,(R u84 Z1016 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2588 u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1763 u97 97),(R (R Z3104 u92 92) u116 116),(R u78 Z287 78)⟩,⟨(R u78 Z720 78),(R u121 Z2100 121),Z3560,(R u78 Z720 78)⟩,⟨(R u21 Z1081 21),(R u78 Z2359 78),Z4122,(R u21 Z1081 21)⟩,⟨(R u21 Z1456 21),(R u56 Z2658 56),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨(R u65 Z441 65),(R (R u100 Z1870 100) u116 116),Z3204,(R u65 Z441 65)⟩,⟨(R u79 Z810 79),Z2181,Z3670,(R u79 Z810 79)⟩,⟨(R u21 Z1142 21),(R (R Z2406 u15 15) u63 63),Z4165,(R u21 Z1142 21)⟩,⟨Z1527,(R (R (R u56 Z2880 56) u64 64) u184 184),Z1527,Z1527⟩⟩⟩,⟨⟨⟨Z87,(R u91 Z1584 91),(R u121 Z2939 121),Z87⟩,⟨(R u78 Z504 78),Z1958,Z3323,(R u78 Z504 78)⟩,⟨Z927,Z2261,(R (R Z3917 u63 63) u127 127),Z927⟩,⟨Z1235,(R u57 Z2490 57),Z1235,Z1235⟩⟩,⟨⟨(R u100 Z174 100),(R Z1658 u92 92),(R u121 Z2982 121),(R u100 Z174 100)⟩,⟨(R (R Z616 u75 75) u92 92),(R u100 Z2042 100),Z3491,(R (R Z616 u75 75) u92 92)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z2325,Z4068,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨(R Z1337 u92 92),(R Z2593 u116 116),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1787 u33 33) u36 36),(R (R Z3129 u53 53) u63 63),(R u79 Z331 79)⟩,⟨(R u79 (R Z773 u75 75) 79),Z2135,Z3632,(R u79 (R Z773 u75 75) 79)⟩,⟨(R u85 Z1104 85),Z2366,Z4126,(R u85 Z1104 85)⟩,⟨(R u85 Z1475 85),(R u56 Z2767 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z463,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3208,Z463⟩,⟨(R u78 Z817 78),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3749,(R u78 Z817 78)⟩,⟨(R u85 Z1167 85),(R u79 Z2415 79),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1533,(R u57 Z2923 57),Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u78 Z1540 78),(R u57 Z2928 57),Z35⟩,⟨(R u78 Z486 78),(R u37 Z1908 37),Z3306,(R u78 Z486 78)⟩,⟨Z901,(R Z2220 u75 75),Z3823,Z901⟩,⟨Z1196,Z2439,Z1196,Z1196⟩⟩,⟨⟨(R u1 Z102 1),Z1606,(R u121 Z2944 121),(R u1 Z102 1)⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 Z1972 37),Z3351,(R (R Z538 u15 15) u27 27)⟩,⟨(R u91 (R u84 Z967 84) 91),(R u100 Z2267 100),Z3932,(R u91 (R u84 Z967 84) 91)⟩,⟨(R u121 Z1268 121),Z2557,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1735 u33 33) u36 36),(R u121 (R u91 Z3040 91) 121),(R u84 Z181 84)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u57 Z2067 57),Z3506,(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2340,Z4076,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R u91 Z1389 91) u92 92),(R (R Z2619 u59 59) u179 179),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩⟩,⟨⟨Z401,(R u100 Z1801 100),Z3168,Z401⟩,⟨Z796,Z2164,Z3649,Z796⟩,⟨(R u85 Z1111 85),Z2372,Z4139,(R u85 Z1111 85)⟩,⟨Z1504,(R (R Z2803 u117 117) u120 120),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1544,(R u121 Z2932 121),(R u1 Z44 1)⟩,⟨Z495,(R u101 Z1932 101),(R (R Z3314 u120 120) u127 127),Z495⟩,⟨(R u84 Z920 84),Z2252,Z3871,(R u84 Z920 84)⟩,⟨(R u84 Z1213 84),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2975 121),(R u65 Z126 65)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1997 101),Z3427,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z972 84),Z2276,(R (R Z3939 u63 63) u127 127),(R u84 Z972 84)⟩,⟨Z1288,(R (R Z2565 u58 58) u178 178),Z1288,Z1288⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u100 Z1753 100),(R (R Z3100 u92 92) u116 116),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u78 Z709 78),(R u57 Z2080 57),Z3524,(R u78 Z709 78)⟩,⟨(R u21 Z1077 21),(R Z2353 u14 14),Z4115,(R u21 Z1077 21)⟩,⟨(R u91 (R Z1393 u75 75) 91),(R u56 Z2648 56),(R u91 (R Z1393 u75 75) 91),(R u91 (R Z1393 u75 75) 91)⟩⟩,⟨⟨(R u1 Z408 1),(R (R u100 Z1867 100) u116 116),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z408 1)⟩,⟨(R u79 (R u78 Z806 78) 79),Z2168,Z3665,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u21 Z1131 21),Z2382,Z4151,(R u21 Z1131 21)⟩,⟨Z1515,Z2851,Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1579 u15 15) u27 27) u63 63),(R u121 Z2936 121),(R u65 Z68 65)⟩,⟨Z500,(R u101 Z1937 101),Z3319,Z500⟩,⟨(R u84 Z924 84),(R u100 Z2258 100),Z3908,(R u84 Z924 84)⟩,⟨(R u84 Z1220 84),Z2484,(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨Z152,(R Z1653 u92 92),(R u121 Z2979 121),Z152⟩,⟨(R (R Z612 u75 75) u92 92),(R u56 Z2025 56),Z3446,(R (R Z612 u75 75) u92 92)⟩,⟨(R u84 Z1018 84),(R u37 Z2290 37),Z4047,(R u84 Z1018 84)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2589 u116 116),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z288 78),Z1765,(R u57 Z3111 57),(R u78 Z288 78)⟩,⟨(R u78 Z721 78),(R u121 Z2102 121),Z3603,(R u78 Z721 78)⟩,⟨(R u21 Z1083 21),Z2361,(R (R Z4123 u63 63) u127 127),(R u21 Z1083 21)⟩,⟨(R u21 Z1458 21),Z2753,(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩,⟨⟨(R Z455 u75 75),(R u37 Z1873 37),Z3205,(R Z455 u75 75)⟩,⟨(R u79 Z811 79),Z2188,Z3696,(R u79 Z811 79)⟩,⟨(R u21 Z1144 21),Z2409,(R (R Z4166 u63 63) u127 127),(R u21 Z1144 21)⟩,⟨(R u78 Z1529 78),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u78 Z1529 78),(R u78 Z1529 78)⟩⟩⟩,⟨⟨⟨Z88,(R u91 (R u79 Z1585 79) 91),(R u121 Z2940 121),Z88⟩,⟨Z505,(R u37 Z1959 37),Z3325,Z505⟩,⟨Z929,Z2262,Z3923,Z929⟩,⟨(R u57 Z1242 57),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u84 Z175 84),Z1712,(R u121 Z3027 121),(R u84 Z175 84)⟩,⟨(R Z617 u92 92),(R u100 Z2044 100),Z3495,(R Z617 u92 92)⟩,⟨(R (R u84 Z1038 84) u116 116),Z2329,Z4069,(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1338 u92 92),Z2594,(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1788 u33 33) u36 36),(R u121 Z3137 121),(R u79 Z334 79)⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3635,(R u79 (R Z775 u75 75) 79)⟩,⟨(R u85 Z1106 85),Z2367,Z4131,(R u85 Z1106 85)⟩,⟨(R u85 Z1488 85),(R u56 Z2768 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z473,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3209,Z473⟩,⟨(R u78 Z818 78),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3752,(R u78 Z818 78)⟩,⟨(R u85 Z1170 85),(R u79 Z2417 79),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u78 Z1536 78),(R u57 Z2924 57),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2714911 ok2714911)
