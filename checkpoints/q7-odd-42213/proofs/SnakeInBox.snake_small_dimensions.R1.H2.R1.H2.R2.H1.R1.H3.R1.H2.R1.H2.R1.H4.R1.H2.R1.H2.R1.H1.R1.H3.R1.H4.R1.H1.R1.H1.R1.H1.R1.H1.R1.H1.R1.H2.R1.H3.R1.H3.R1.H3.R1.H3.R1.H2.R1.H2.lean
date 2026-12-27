import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s1885740 : Store4 := (node (node (node (node (node (lf 57349) (lf 50583239802900) (lf 105564391079976) (lf 57349)) (node (lf 123708011454609) (lf 140202699579599) (lf 123708011454609) (lf 123708011454609)) (node (lf 12752191638) (lf 16980484301) (lf 12752191638) (lf 12752191638)) (node (lf 14362984647) (lf 3187075) (lf 14362984647) (lf 14362984647))) (node (node (lf 73733) (lf 999917878962176198) (lf 116561118134336) (lf 73733)) (node (lf 468400752277356552) (lf 6913040483) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 35738222026805) (lf 129757943038128) (lf 35738222026805) (lf 35738222026805)) (node (lf 1679437) (lf 3309863) (lf 1679437) (lf 1679437))) (node (node (lf 3556941829) (lf 68725718605909) (lf 139653010145376) (lf 3556941829)) (node (lf 7449485359) (lf 468430992672604198) (lf 7449485359) (lf 7449485359)) (node (lf 69823350956079) (lf 2056315) (lf 69823350956079) (lf 69823350956079)) (node (lf 7449747535) (lf 3342667) (lf 7449747535) (lf 7449747535))) (node (node (lf 2147647496) (lf 53332690001999) (lf 2147647496) (lf 2147647496)) (node (lf 1378133375302656018) (lf 15638257893) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 6778691653) (lf 139105000063164) (lf 6778691653) (lf 6778691653)) (node (lf 6510223377) (lf 92368640737296) (lf 6510223377) (lf 6510223377)))) (node (node (node (lf 2483200005) (lf 990910679573217428) (lf 125355600674856) (lf 2483200005)) (node (lf 55528088969221) (lf 1843297) (lf 55528088969221) (lf 55528088969221)) (node (lf 12953526453) (lf 69826438291503) (lf 12953526453) (lf 12953526453)) (node (lf 4765294601) (lf 3260675) (lf 4765294601) (lf 4765294601))) (node (node (lf 9887797121270329483268) (lf 136903762043093) (lf 126456722931776) (lf 9887797121270329483268)) (node (lf 127555698237576) (lf 486445941139456036) (lf 127555698237576) (lf 127555698237576)) (node (lf 35738221977645) (lf 811091) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241755205) (lf 3309867) (lf 6241755205) (lf 6241755205))) (node (node (lf 5704687637) (lf 6510321749) (lf 139653278580836) (lf 5704687637)) (node (lf 1450033) (lf 130857454854342) (lf 1450033) (lf 1450033)) (node (lf 1581121) (lf 8523833435) (lf 1581121) (lf 1581121)) (node (lf 7449862223) (lf 3309923) (lf 7449862223) (lf 7449862223))) (node (node (lf 270233571573268492) (lf 69825364418639) (lf 270233571573268492) (lf 270233571573268492)) (node (lf 33538661720085) (lf 136904835915945) (lf 33538661720085) (lf 33538661720085)) (node (lf 125908377247941) (lf 2089087) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101206673) (lf 1376296) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 4764803079) (lf 1761367) (lf 139649252048936) (lf 4764803079)) (node (lf 10773348927599370608644) (lf 53332622835744) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 16711688377) (lf 17114718415) (lf 16711688377) (lf 16711688377)) (node (lf 57179302821896) (lf 3244301) (lf 57179302821896) (lf 57179302821896))) (node (node (lf 3422740499) (lf 136354476007638) (lf 125358553464916) (lf 3422740499)) (node (lf 4094042157) (lf 15839592677) (lf 4094042157) (lf 4094042157)) (node (lf 68723839311917) (lf 2056403) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832771277) (lf 3309875) (lf 14832771277) (lf 14832771277))) (node (node (lf 5838659603) (lf 6241820749) (lf 139654620758136) (lf 5838659603)) (node (lf 11215841098488869093392) (lf 7047274597) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 35738289045536) (lf 17114816731) (lf 35738289045536) (lf 35738289045536)) (node (lf 14966989007) (lf 3211631) (lf 14966989007) (lf 14966989007))) (node (node (lf 532513) (lf 15101321435) (lf 532513) (lf 532513)) (node (lf 32988905898004) (lf 1117020816129425576) (lf 32988905898004) (lf 32988905898004)) (node (lf 1630279) (lf 69827176546366) (lf 1630279) (lf 1630279)) (node (lf 5704933395) (lf 1753174) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 2751537159) (lf 51682885648454) (lf 126455917625396) (lf 2751537159)) (node (lf 1324114368627269638) (lf 1013431976714764448) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 136901614280873) (lf 15906709713) (lf 136901614280873) (lf 136901614280873)) (node (lf 1695949) (lf 3309861) (lf 1695949) (lf 1695949))) (node (node (lf 5704425491) (lf 1810525) (lf 138552827412566) (lf 5704425491)) (node (lf 7315234853) (lf 1892455) (lf 7315234853) (lf 7315234853)) (node (lf 139101174472885) (lf 16712007864) (lf 139101174472885) (lf 139101174472885)) (node (lf 13758931085) (lf 3162443) (lf 13758931085) (lf 13758931085))) (node (node (lf 2214780949) (lf 139103053717709) (lf 2214780949) (lf 2214780949)) (node (lf 11879653521) (lf 8121032805) (lf 11879653521) (lf 11879653521)) (node (lf 869299194036617376) (lf 68727664771132) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040845519) (lf 3252619) (lf 16040845519) (lf 16040845519))) (node (node (lf 6510092321) (lf 140202833862863) (lf 6510092321) (lf 6510092321)) (node (lf 12349513876) (lf 1639370194458083372) (lf 12349513876) (lf 12349513876)) (node (lf 5839052807) (lf 140204511707326) (lf 5839052807) (lf 5839052807)) (node (lf 14698586323) (lf 2031736) (lf 14698586323) (lf 14698586323))))) (node (node (node (node (lf 141838207991812) (lf 46734747664404) (lf 116559507521576) (lf 141838207991812)) (node (lf 55528357437477) (lf 14967038159) (lf 55528357437477) (lf 55528357437477)) (node (lf 1507478) (lf 139104127590605) (lf 1507478) (lf 1507478)) (node (lf 15436726471) (lf 3195139) (lf 15436726471) (lf 15436726471))) (node (node (lf 139273) (lf 999917878962176150) (lf 117660629778496) (lf 139273)) (node (lf 101166882300040) (lf 194620404039779) (lf 101166882300040) (lf 101166882300040)) (node (lf 4362575931) (lf 1007715) (lf 4362575931) (lf 4362575931)) (node (lf 5436448837) (lf 3326247) (lf 5436448837) (lf 5436448837))) (node (node (lf 5704425477) (lf 6241869909) (lf 126459138850916) (lf 5704425477)) (node (lf 4228243495) (lf 495453140528185382) (lf 4228243495) (lf 4228243495)) (node (lf 1581247) (lf 8523849851) (lf 1581247) (lf 1581247)) (node (lf 6375989319) (lf 3178833) (lf 6375989319) (lf 6375989319))) (node (node (lf 1270064576834265106) (lf 69825498701911) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1482805) (lf 136904835916005) (lf 1482805) (lf 1482805)) (node (lf 5704818693) (lf 139104999932092) (lf 5704818693) (lf 5704818693)) (node (lf 12396644407632502292496) (lf 98965710602256) (lf 12396644407632502292496) (lf 12396644407632502292496)))) (node (node (node (lf 4630683653) (lf 972894631594852500) (lf 126455112319016) (lf 4630683653)) (node (lf 55528894341157) (lf 53332690051105) (lf 55528894341157) (lf 55528894341157)) (node (lf 12416622761) (lf 1648378493358686254) (lf 12416622761) (lf 12416622761)) (node (lf 5436399625) (lf 3293443) (lf 5436399625) (lf 5436399625))) (node (node (lf 1671309) (lf 136904298930391) (lf 138551351017536) (lf 1671309)) (node (lf 483373) (lf 468429893160960036) (lf 483373) (lf 483373)) (node (lf 4362575925) (lf 811059) (lf 4362575925) (lf 4362575925)) (node (lf 7315497029) (lf 3326251) (lf 7315497029) (lf 7315497029))) (node (node (lf 1474709) (lf 6510321741) (lf 138553901154406) (lf 1474709)) (node (lf 35737416622121) (lf 15973802182) (lf 35737416622121) (lf 35737416622121)) (node (lf 35738356260897) (lf 8523833403) (lf 35738356260897) (lf 35738356260897)) (node (lf 7449731087) (lf 3342691) (lf 7449731087) (lf 7449731087))) (node (node (lf 999903581619568782) (lf 12913288357932669026382) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 32988906012708) (lf 16712016101) (lf 32988906012708) (lf 32988906012708)) (node (lf 14228750533) (lf 69827243663423) (lf 14228750533) (lf 14228750533)) (node (lf 1728595) (lf 1474612) (lf 1728595) (lf 1728595)))) (node (node (node (lf 2617434119) (lf 52232641470487) (lf 105565196386356) (lf 2617434119)) (node (lf 56628003282983) (lf 53332488618016) (lf 56628003282983) (lf 56628003282983)) (node (lf 16711622825) (lf 139654017630414) (lf 16711622825) (lf 16711622825)) (node (lf 57179973926920) (lf 3277079) (lf 57179973926920) (lf 57179973926920))) (node (node (lf 1220629) (lf 6376104027) (lf 136353669906516) (lf 1220629)) (node (lf 7315267629) (lf 15571132612) (lf 7315267629) (lf 7315267629)) (node (lf 8389140541) (lf 2048210) (lf 8389140541) (lf 8389140541)) (node (lf 15906513101) (lf 3350935) (lf 15906513101) (lf 15906513101))) (node (node (lf 5838659591) (lf 8389369941) (lf 139654889193596) (lf 5838659591)) (node (lf 11215908654132681342992) (lf 57731273498665) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 35738154827808) (lf 2072701) (lf 35738154827808) (lf 35738154827808)) (node (lf 14027448463) (lf 3244399) (lf 14027448463) (lf 14027448463))) (node (node (lf 794657) (lf 123710025162959) (lf 794657) (lf 794657)) (node (lf 103916265447573) (lf 1941613) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839118407) (lf 69827176415294) (lf 5839118407) (lf 5839118407)) (node (lf 6107619411) (lf 1835104) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 73735) (lf 51682885648406) (lf 136351522422836) (lf 73735)) (node (lf 1384489) (lf 1013431976714698912) (lf 1384489) (lf 1384489)) (node (lf 136902151184553) (lf 15906709681) (lf 136902151184553) (lf 136902151184553)) (node (lf 1794253) (lf 3326245) (lf 1794253) (lf 1794253))) (node (node (lf 172037) (lf 53332555817045) (lf 125359358771296) (lf 172037)) (node (lf 7315365933) (lf 61029808136231) (lf 7315365933) (lf 7315365933)) (node (lf 12886450356) (lf 16711876792) (lf 12886450356) (lf 12886450356)) (node (lf 14832738445) (lf 3195211) (lf 14832738445) (lf 14832738445))) (node (node (lf 2147663892) (lf 1826911) (lf 2147663892) (lf 2147663892)) (node (lf 12953460881) (lf 66527500738601) (lf 12953460881) (lf 12953460881)) (node (lf 1613893) (lf 563017030879117372) (lf 1613893) (lf 1613893)) (node (lf 1712209) (lf 3187075) (lf 1712209) (lf 1712209))) (node (node (lf 12953329809) (lf 15101321423) (lf 12953329809) (lf 12953329809)) (node (lf 12617949332) (lf 1639378441399271468) (lf 12617949332) (lf 12617949332)) (node (lf 6912794631) (lf 140204511576254) (lf 6912794631) (lf 6912794631)) (node (lf 14698602707) (lf 2064508) (lf 14698602707) (lf 14698602707))))) (node (node (node (node (lf 1409359877) (lf 50583239688212) (lf 117659019165736) (lf 1409359877)) (node (lf 29139809902597) (lf 17114587351) (lf 29139809902597) (lf 29139809902597)) (node (lf 12752191638) (lf 1957999) (lf 12752191638) (lf 12752191638)) (node (lf 15436792007) (lf 3227907) (lf 15436792007) (lf 15436792007))) (node (node (lf 335881) (lf 999917328870719638) (lf 123158187999296) (lf 335881)) (node (lf 127555698294953) (lf 1876069) (lf 127555698294953) (lf 127555698294953)) (node (lf 68723839311931) (lf 1007699) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241787981) (lf 3162411) (lf 6241787981) (lf 6241787981))) (node (node (lf 5704687637) (lf 53332555767885) (lf 136354743648356) (lf 5704687637)) (node (lf 7449468967) (lf 15973810407) (lf 7449468967) (lf 7449468967)) (node (lf 17114341567) (lf 8389615707) (lf 17114341567) (lf 17114341567)) (node (lf 7449731143) (lf 3211615) (lf 7449731143) (lf 7449731143))) (node (node (lf 1786011) (lf 69825498701903) (lf 1786011) (lf 1786011)) (node (lf 33538661834789) (lf 16712016103) (lf 33538661834789) (lf 33538661834789)) (node (lf 6778560517) (lf 1139548160517701820) (lf 6778560517) (lf 6778560517)) (node (lf 15101206735) (lf 105562780467216) (lf 15101206735) (lf 15101206735)))) (node (node (node (lf 4630814725) (lf 990909030104334484) (lf 136350717116456) (lf 4630814725)) (node (lf 55528894275589) (lf 53332622934096) (lf 55528894275589) (lf 55528894275589)) (node (lf 16711622837) (lf 1648386740299874350) (lf 16711622837) (lf 16711622837)) (node (lf 5436383241) (lf 3326211) (lf 5436383241) (lf 5436383241))) (node (node (lf 7674638256168252833928) (lf 136904298930389) (lf 139650862661696) (lf 7674638256168252833928)) (node (lf 163831125229612) (lf 486445941139210276) (lf 163831125229612) (lf 163831125229612)) (node (lf 68723839311925) (lf 679987) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315628109) (lf 3178801) (lf 7315628109) (lf 7315628109))) (node (node (lf 1736853) (lf 8389402717) (lf 139653412798566) (lf 1736853)) (node (lf 35737416622097) (lf 1908841) (lf 35737416622097) (lf 35737416622097)) (node (lf 35738289143856) (lf 17114833147) (lf 35738289143856) (lf 35738289143856)) (node (lf 4058707078566841466894) (lf 3178861) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 1318945) (lf 12913288357382577635406) (lf 1318945) (lf 1318945)) (node (lf 32988906012692) (lf 15638241449) (lf 32988906012692) (lf 32988906012692)) (node (lf 15302492357) (lf 69826438225983) (lf 15302492357) (lf 15302492357)) (node (lf 5839167571) (lf 1572928) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 4764917767) (lf 47834326425623) (lf 123157382692916) (lf 4764917767)) (node (lf 56627600613383) (lf 123709890961569) (lf 56627600613383) (lf 56627600613383)) (node (lf 106115288703145) (lf 16040960209) (lf 106115288703145) (lf 106115288703145)) (node (lf 57179973910536) (lf 3244315) (lf 57179973910536) (lf 57179973910536))) (node (node (lf 172051) (lf 8255152219) (lf 138552693194836) (lf 172051)) (node (lf 4094009381) (lf 15839568068) (lf 4094009381) (lf 4094009381)) (node (lf 68723570810925) (lf 2039929) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832738501) (lf 3178821) (lf 14832738501) (lf 14832738501))) (node (node (lf 1252047976952643590) (lf 139103053766869) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 106114751733905) (lf 8121032807) (lf 106114751733905) (lf 106114751733905)) (node (lf 106115557171377) (lf 68727664902236) (lf 106115557171377) (lf 106115557171377)) (node (lf 14966972615) (lf 3285391) (lf 14966972615) (lf 14966972615))) (node (node (lf 6510092321) (lf 140202833862871) (lf 6510092321) (lf 6510092321)) (node (lf 12617973941) (lf 68726792429645) (lf 12617973941) (lf 12617973941)) (node (lf 6912860231) (lf 69826371108926) (lf 6912860231) (lf 6912860231)) (node (lf 5839151123) (lf 1867876) (lf 5839151123) (lf 5839151123)))) (node (node (node (lf 2751537159) (lf 47834259308566) (lf 138550545711156) (lf 2751537159)) (node (lf 468396903785332744) (lf 1013431976446263456) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 1116998273120764072) (lf 130857723298000) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1794255) (lf 3211559) (lf 1794255) (lf 1794255))) (node (node (lf 434197) (lf 68725987057755) (lf 136354475212896) (lf 434197)) (node (lf 3288719399) (lf 495453140528414790) (lf 3288719399) (lf 3288719399)) (node (lf 1564735) (lf 136904768684216) (lf 1564735) (lf 1564735)) (node (lf 5436465223) (lf 3244363) (lf 5436465223) (lf 5436465223))) (node (node (lf 1476558856) (lf 53332690034775) (lf 1476558856) (lf 1476558856)) (node (lf 3959857203) (lf 7047258153) (lf 3959857203) (lf 3959857203)) (node (lf 5704884293) (lf 68726725247036) (lf 5704884293) (lf 5704884293)) (node (lf 6510223439) (lf 3219847) (lf 6510223439) (lf 6510223439))) (node (node (lf 15100813457) (lf 17114603743) (lf 15100813457) (lf 15100813457)) (node (lf 103366442524820) (lf 16980484325) (lf 103366442524820) (lf 103366442524820)) (node (lf 56630687948871) (lf 140203706269886) (lf 56630687948871) (lf 56630687948871)) (node (lf 1744981) (lf 2080894) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 4630585349) (lf 990910679573217476) (lf 123156577386536) (lf 4630585349)) (node (lf 55528894308389) (lf 17114587343) (lf 55528894308389) (lf 55528894308389)) (node (lf 1556630) (lf 69826438291535) (lf 1556630) (lf 1556630)) (node (lf 7047012421) (lf 3252619) (lf 7047012421) (lf 7047012421))) (node (node (lf 1376393) (lf 123709622509781) (lf 125357211287616) (lf 1376393)) (node (lf 127555161366664) (lf 486445941139456068) (lf 127555161366664) (lf 127555161366664)) (node (lf 68723570860085) (lf 1007667) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315529805) (lf 3244331) (lf 7315529805) (lf 7315529805))) (node (node (lf 5704425477) (lf 68725987057749) (lf 138553766936676) (lf 5704425477)) (node (lf 7449600047) (lf 15571148998) (lf 7449600047) (lf 7449600047)) (node (lf 2089151) (lf 8389615675) (lf 2089151) (lf 2089151)) (node (lf 5302181903) (lf 3318163) (lf 5302181903) (lf 5302181903))) (node (node (lf 6241624097) (lf 69825364451415) (lf 6241624097) (lf 6241624097)) (node (lf 29140480991253) (lf 15638257833) (lf 29140480991253) (lf 29140480991253)) (node (lf 11953940565911115702276) (lf 139104060407996) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 14027432081) (lf 125353990062096) (lf 14027432081) (lf 14027432081)))) (node (node (node (lf 1543577607) (lf 990910679573102740) (lf 138549740404776) (lf 1543577607)) (node (lf 10773132750418941878276) (lf 53332622934048) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12953526441) (lf 17114718439) (lf 12953526441) (lf 12953526441)) (node (lf 57179973926980) (lf 3350935) (lf 57179973926980) (lf 57179973926980))) (node (node (lf 1543675923) (lf 136354006221012) (lf 123159530176596) (lf 1543675923)) (node (lf 3288703013) (lf 129757943210180) (lf 3288703013) (lf 3288703013)) (node (lf 4362575917) (lf 67076786634802) (lf 4362575917) (lf 4362575917)) (node (lf 14027432133) (lf 3211569) (lf 14027432133) (lf 14027432133))) (node (node (lf 1237015) (lf 68725718556749) (lf 138555109113976) (lf 1237015)) (node (lf 35737416605737) (lf 66527500755045) (lf 35737416605737) (lf 35737416605737)) (node (lf 35738289143840) (lf 16980599003) (lf 35738289143840) (lf 35738289143840)) (node (lf 14027448519) (lf 3342701) (lf 14027448519) (lf 14027448519))) (node (node (lf 270353) (lf 123710025195735) (lf 270353) (lf 270353)) (node (lf 29140413874196) (lf 16712016041) (lf 29140413874196) (lf 29140413874196)) (node (lf 15302557893) (lf 69827176546398) (lf 15302557893) (lf 15302557893)) (node (lf 6107603027) (lf 1736788) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 1122313) (lf 52232641372183) (lf 125356405981236) (lf 1122313)) (node (lf 1324083581899038726) (lf 1013431976714764496) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 136902151184565) (lf 16040960177) (lf 136902151184565) (lf 136902151184565)) (node (lf 181425459019852) (lf 3178789) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 3556941843) (lf 6376087635) (lf 125358687682646) (lf 3556941843)) (node (lf 3020201997) (lf 129757943210180) (lf 3020201997) (lf 3020201997)) (node (lf 8389107765) (lf 16712007896) (lf 8389107765) (lf 8389107765)) (node (lf 15906480325) (lf 3342661) (lf 15906480325) (lf 15906480325))) (node (node (lf 1761431) (lf 139103322218709) (lf 1761431) (lf 1761431)) (node (lf 12953460905) (lf 7047274537) (lf 12953460905) (lf 12953460905)) (node (lf 869299194305052832) (lf 68727664902204) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040714439) (lf 3342703) (lf 16040714439) (lf 16040714439))) (node (node (lf 4362346513) (lf 15101321431) (lf 4362346513) (lf 4362346513)) (node (lf 103366442524820) (lf 68726792429613) (lf 103366442524820) (lf 103366442524820)) (node (lf 6912925767) (lf 140204511707358) (lf 6912925767) (lf 6912925767)) (node (lf 14430150867) (lf 1884262) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 2751537157) (lf 51682885550102) (lf 139650057355316) (lf 2751537157)) (node (lf 468400752277372936) (lf 1013430876934635680) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 1548349) (lf 130857723101360) (lf 1548349) (lf 1548349)) (node (lf 14631420108) (lf 3227943) (lf 14631420108) (lf 14631420108))) (node (node (lf 696341) (lf 6510321755) (lf 138553498501216) (lf 696341)) (node (lf 4228259887) (lf 495453140528414758) (lf 4228259887) (lf 4228259887)) (node (lf 69823350956091) (lf 136904768684216) (lf 69823350956091) (lf 69823350956091)) (node (lf 6376005711) (lf 3293515) (lf 6376005711) (lf 6376005711))) (node (node (lf 2147663880) (lf 69825498701915) (lf 2147663880) (lf 2147663880)) (node (lf 3557187603) (lf 8121032745) (lf 3557187603) (lf 3557187603)) (node (lf 6778626117) (lf 139105000063196) (lf 6778626117) (lf 6778626117)) (node (lf 6510223437) (lf 1179664) (lf 6510223437) (lf 6510223437))) (node (node (lf 15101075617) (lf 14967070935) (lf 15101075617) (lf 15101075617)) (node (lf 1556664) (lf 15906676941) (lf 1556664) (lf 1556664)) (node (lf 56630687883271) (lf 3162371) (lf 56630687883271) (lf 56630687883271)) (node (lf 50583239802948) (lf 98967321215016) (lf 50583239802948) (lf 50583239802948))))))
set_option maxRecDepth 65536 in
private def p1885740 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdca22ac1770431 0x7b410d44578686 0x116e192837288b3 0x87a22ec04501d9) (w 0xbf40b6445f82ee 0x7e41a7835f040e 0x118e011805e88c3 0x9c613d8271033d)) (q (w 0x822232c32d0435 0xd7a233c35f0662 0x7b41004469869a 0x11b601e80ec88d7) (w 0x10aa237c32d0256 0xaf2238c43f00fe 0xd341b144738542 0x11de17e846888eb))) (q (q (w 0xdea23cc3dd0775 0x51c082447b828a 0x11fe19482aa88fb 0x120610c832506dd) (w 0xd9a1b0c34d06c1 0xf1c1df448385fa 0x121605681970752 0x71e0e381cb0901)) (q (w 0x72e056838f0755 0xd9a1d5c32b0555 0x7b4101448185e6 0x12261a48372890f) (w 0x2b2245c32d0405 0x116c10d43a98752 0x123e1a18358891b 0x862248c32706b1)))) (q (q (q (w 0x11e41e8449384c6 0x125e1858495832e 0xdda24cc12b02a5 0xf641c2449b869a) (w 0x127e00183a7093b 0x65c001849d0779 0x12860b081fe893b 0xaaa181c3030561)) (q (w 0xe3c1c644a3810e 0xe3e19482a6871b 0xd3c19944a583fe 0x12a60248200894f) (w 0x4b41ac44ab8492 0x21c16e82aa895b 0x12c603c828e895f 0x182259c229066d))) (q (q (w 0xb7404e44b5807a 0x12e60ed8292896f 0xa25dc34306a9 0x8021c2c387070a) (w 0x5841024387865a 0xe1e1c380ee897b 0xce225fc1430201 0x58420b44c18222)) (q (w 0x13160e583d68987 0x2b2263c1ab06a9 0xc9c076449f893e 0x12b6256812d008a) (w 0xa9a1d3c3a70159 0x940c844c98646 0xef61de81968997 0x13360ff832506b1))))) (q (q (q (q (w 0xf82267c2fd0561 0x8121f0c0250046 0xc9c1b944d1807e 0xe041bf800289a7) (w 0xe06124846a86ff 0x1cc14744d5807e 0x1366022846a89af 0x80226dc04f043d)) (q (w 0xd341bc44dd807e 0x13860f6821c89bf 0x1312271c1110845 0xdcc063830b027e) (w 0x21c25b44c586de 0x1396012805e896f 0x3b2273c04100c1 0x1cc25a44e98922))) (q (q (w 0x9403044eb804a 0x13be0f9849289db 0x88a1c0c0490701 0x11e41e2422383ee) (w 0xce2136c26d032e 0x6dc1584479821a 0xcac15444f18566 0x94c23544f381de)) (q (w 0xcf227ac04908d7 0xfc235433d8452 0x13de175833888d7 0x80227cc22b0675) (w 0x8b419d44fb84a6 0x13fe172833889fb 0x14060f684c30405 0x40a14ec2770539)))) (q (q (q (w 0x89c1114503809e 0x14160bb821c8447 0xa1bbc30f06ed 0xa8415f438d871a) (w 0x142617e82b48a0f 0x5dc285c2a10581 0x143e0bb81908a1b 0x822288c17709c1)) (q (w 0xd0c1b8420984ae 0x14560b084468a27 0x71a286c2d10a19 0xe2c00141c784d2) (w 0xe0e1c180028717 0x2b2001c3890005 0xec407040ad874a 0xe261dc819681c3))) (q (q (w 0x65a1d2c3bb032d 0xf040cb43b1877e 0xee61e582a2832f 0x2b2151c3c90545) (w 0xf6c1c440ad87b6 0xe0e1ee83828713 0xe7a1d2c3dd0749 0xf54001439f87b2)) (q (w 0xe2e1e3838a8007 0xe6a1d8c3c70761 0xecc1d1439b8766 0xece0cd84608747) (w 0xab21ddc08709e5 0xeac07543bf810e 0x37424f43ab810e 0x6ac24240df81be)))))) (q (q (q (q (q (w 0xf0615482ab0166 0xe121e3c1770831 0x86c10f81f502f2 0xf2e16c84488793) (w 0x8321eac30f0589 0x92426843d982b6 0xf7601f806087b7 0x3f6102803301f9)) (q (w 0x127a230c48b01d9 0xdea049c093012a 0x15c080437b869a 0x122612f84888203) (w 0xe4a245c03b00c1 0xe00980550006 0x1560848057097d 0x7fa1c9c0330405))) (q (q (w 0x97c14744bf8476 0xa140a2837a89e7 0x13ce11f84f2850b 0x65228bc0350715) (w 0x80228cc02502c2 0xd1c1ac451b8472 0x2fc0608370868f 0xdc4182831e8a3b)) (q (w 0x148601980608a3f 0xbea291c14706f5 0xeb2292c389079a 0x34e06983ad815a) (w 0xbea1e1c3890785 0x42407b45278166 0x53c09e810681ef 0x13c07d811f07da)))) (q (q (q (w 0x94030805f0066 0x14ae1a683328a53 0x154294452d83ee 0x2c41ae405580e6) (w 0xd1e09283468163 0xbd40d184c906a9 0x14be00a82c08a53 0x14c606080bd0a0d)) (q (w 0x14ce00f804300c1 0x40a29ac2a10551 0x72415e45378212 0x4e407b45398386) (w 0x14be009852e81ef 0x3d229dc2a1054d 0x14fe084853d8272 0xd61de80350709))) (q (q (w 0xf3a2a0c057020d 0x149e29385438396 0xd2e09f834b06e5 0x14ba2a2c1ad054d) (w 0x940c945478542 0xa440e0836e8a93 0x4fc0a7454b84ca 0x132626483568a9b)) (q (w 0x2720f0c1e10329 0xbe41aa454f8012 0x2c605980b08aa3 0x154e0d181a70949) (w 0x126a2aac39f0131 0x13c08345578622 0x150609e85408ab3 0xea2092c1250a99))))) (q (q (q (q (w 0x5422a6c0cb019e 0x1541f8455b8282 0x1576012819480ab 0x6422afc34b0909) (w 0xa84155456182ca 0x146616e85188ac7 0x11f225fc1ef097d 0x47c266456580ae)) (q (w 0xd0c1b740fd81fa 0xc0412c8468899b 0x78601181e088d3 0x5422b3c01b00bd) (w 0xbd415345698a62 0x5d40c7456b82be 0x14e629c82908adb 0x15be0e081bd0579))) (q (q (w 0xf4418645398a72 0x15c6096835687a3 0xa9a2b9c2fd06bd 0xb54205457585e6) (w 0x4f402781048aef 0xb8c157457988be 0x144029838c855f 0xef40cb83c90af7)) (q (w 0x71e0e381cc8793 0x54a0e6c25706cd 0x802058c1310162 0x80a11bc233046e) (w 0x7a414d457d808a 0xc4413c837c8aff 0x160e16f81908b03 0xa1e188828706f9)))) (q (q (q (w 0x8222c2c02300c1 0x4dc2364587845a 0x1626172833688db 0xcda2c5c2e3066d) (w 0x364053458d85d6 0x8ac19b458f802e 0x4cc038814e8b23 0x165613e829a8b27)) (q (w 0x6cc103833106bd 0x91c25641b3835e 0xbc604d82f0895b 0xa6a2cbc075029d) (w 0x314186459983b6 0x81e12b8206861b 0x155a2cdc30509bd 0x42c07c427984f2))) (q (q (w 0xcde11683368aaf 0xaf416080c5012d 0x37e06f80ec8b3b 0x16a09ac13506b1) (w 0x4f40a7459f80e2 0xaa617982a88b43 0xd5a112c0570449 0xc3c26f45a38266)) (q (w 0x1696177833889bf 0x3f22d3c1b702d5 0x75c0c040fd82c2 0x12020ebc2c7058a) (w 0xd241974481823e 0x12c613184b08b53 0xf522d5c07902a5 0xb3c28545ad85ca))))))) (q (q (q (q (q (q (w 0x151e16785468a17 0xeca0d8c1b10365 0xb3c29a41b384aa 0x14d60d285528767) (w 0x14a22a9c2eb099d 0x9140cb4529834a 0xa84251423b8476 0x145e01d85168947)) (q (w 0x3ba2bbc2df0aed 0x44c19c45af811a 0x146e28d835e8b63 0xcea0dbc1b706cd) (w 0x9402e45b3821a 0x7d4028821c8b6b 0xbbc2d845b782ee 0x16ee11782988b73))) (q (q (w 0x16f615081770579 0x9ae1d283c504d5 0x93e12784c703fd 0xaac15380b905f5) (w 0x43c08243c58652 0x89c10341058286 0xd24133836e898f 0x99c13484848b7f)) (q (w 0x117606e845c8b83 0x69614881a5051d 0x14bc1c583a1012d 0xe141e945c3805e) (w 0x124c0e281790616 0x21c20243d388aa 0xe7c04b45c5886e 0x6d40db4097874e)))) (q (q (q (w 0x9a40b98218836f 0x172604580ea8b8f 0xc2a2e5c10b01e9 0x12427445cd8182) (w 0x57424e45cf84a6 0x3bc19584ae8ba3 0x12be043838681df 0x2822e9c2e10589)) (q (w 0x20414f45d5810e 0x41c0b884da8baf 0x176603c815089b7 0x23a263c1f7098d) (w 0x116c22a45db8012 0x177e09e85588bbb 0x2822eac0250ba9 0xd0c1ab45e1804a))) (q (q (w 0xe861c583a08bc7 0x21c07545e58b3a 0x17a602284608bcf 0x22604481650555) (w 0x3f22f5c1610405 0x1042d740fd848e 0x3ae06e80ea8b5f 0x17b6132830706dd)) (q (w 0x17be022816108c1 0x5dc0f982670431 0x20c06780a08be3 0x33e1e181e28107) (w 0x25604a817f0a15 0xa4a0f1c269032d 0xf0e0ef81950352 0x77c0af85450525))))) (q (q (q (q (w 0x17ce08781588a8b 0x17d60a0813f0751 0x93a2f9c1430be5 0x31c15f424f83da) (w 0x58407740c38186 0x58423f40ef810e 0x3a415542bf8942 0x11fe25084bd0652)) (q (w 0x8722fbc27d0a45 0x17e62bd838d02fe 0x17ee0cb82670695 0x9a410c81c50999) (w 0x17fe03880608bfb 0x18060f4807d053d 0x15fa301c1ed0bd5 0x51c1be460584fa))) (q (q (w 0x137a1bec30f04fa 0xfc30144df828e 0xbde17b83568c0f 0x182621285f70859) (w 0x27405080bd0131 0xf942bf84248133 0x16c2bd823a813b 0x7b4100828b04c2)) (q (w 0xf96027853684c3 0xcbc04880ab01c1 0xe741cc82350132 0xee401281730792) (w 0x1442bd83830716 0x58c0d4821900a6 0x804071817703da 0x11640f682030432)))) (q (q (q (w 0x65a048c607007e 0x85c2bd8549037e 0x1c4037809c8157 0xa2c036823904b6) (w 0x8dc0d480ab0a66 0x2440f682010406 0xfc2da804f0a6e 0x8640c485fe8123)) (q (w 0x17204ec1ed0406 0x18210bc21d0312 0x804130828b000e 0x104211ac1ed0406) (w 0x1c2fb857b03c6 0x1c427d8061081e 0x8dc10b8235080e 0x80410181a9013a))) (q (q (w 0x80a04ec09103da 0xf940f1c1ed042e 0xfc048809d0802 0x10542fb841e8123) (w 0x4ac078409d883a 0x90c1e44217810e 0x6a40f6821902e6 0x9860f682010406)) (q (w 0x982033c06701e1 0x50c0834261807e 0x10c0b182028517 0x9860f682610087) (w 0x6a411b80ab03c5 0x9840f682010406 0x3861c580e08157 0x104a055c03f0155)))))) (q (q (q (q (q (w 0x7b4021426180e2 0x5cc0cb40438156 0x22c07840ab8af6 0x90c05543998252) (w 0x3403340ab8352 0x8640c480610156 0x114100820308b2 0x10c04881ed07fe)) (q (w 0xf96022860280cf 0x15ec003807109cd 0x11f42088269032e 0x100408e81e3009e) (w 0x7b410082030352 0xffc0228067046e 0x6a619a80910086 0x96c0d4807f0b75))) (q (q (w 0x8440fe840700ce 0xffc02282010472 0xcd404881ed0086 0x10c04883ff0702) (w 0x19e09882f68087 0x246187827d0935 0x4c60b181730939 0x12720d4c555074d)) (q (w 0x11e023824304a2 0x262002c0050a9d 0xd240cb4237873a 0xa8e1d882a285ef) (w 0x4c2075c12701d5 0x1102093c15d02f2 0xc3c2e941318a46 0x5e400e81908693)))) (q (q (q (w 0xe601c8046803b 0xfd41fe834907ed 0xe601c820282f3 0x3fa1cec07d0afd) (w 0x7b426e4413828e 0x13ee06b85f289bb 0x1672299c00f0325 0x42c021452f8a5e)) (q (w 0x48409483a88087 0x105602284148a6f 0xc36239830d0a15 0x142e17682fd056d) (w 0x11f22a7c0430825 0x148c20e447d809e 0x153c26e825b048e 0x91c235809c848f))) (q (q (w 0x11411a409d8a9e 0x96c0984235813a 0x4c62358235087e 0xa24238807f0c11) (w 0x33424c42358b76 0x1a405b80df0052 0xe141c8839500c6 0x1c422e80f1001a)) (q (w 0x14c02882350256 0x80c13581c3043a 0xcd40f6821103fa 0xa24119823904b6) (w 0x94c04e80490262 0x361fe84dd04a2 0xa6006847d08b1 0xa6014804307d5))))) (q (q (q (q (w 0x7b40b981270071 0x4a42e440398486 0xa602280288087 0xa410080510071) (w 0x11640f68219002a 0xfea006c3fd001a 0xfb423580298a7e 0x58c2e8403987d6)) (q (w 0x1a6057815280c7 0x80a04ec03f03c5 0x144029803f00c6 0x9a413381ed013a) (w 0x31c185409d801a 0x7fc0178046815f 0x86422c80150406 0xbe00681ed0b8e))) (q (q (w 0x15ec07083b90b51 0x1440b18161024e 0x541a58177005e 0x27422c81ed0432) (w 0x15f2006c00d0072 0x53200ac00d03da 0x532017c3710b9a 0x142c1fd40398a3a)) (q (w 0x8640b180aa808f 0x5404e845903da 0x16c2006c00d09b2 0xbb4158401585d2) (w 0xbbc19f409d85fa 0x2de12d84548157 0xac2063c30302d5 0x1dc23140cd8b4e)))) (q (q (q (w 0xa601483ec81c3 0xe4a01cc1410071 0x6c02e412782b6 0x150c17c413180a6) (w 0x58e28a8202829b 0x12a20e1c38b0be9 0x148c22841ff8472 0x110a10ec25b04c6)) (q (w 0xdea11ac2e505d6 0x7661a6837903b2 0x7b42f584f707e9 0x91e0a180fe8487) (w 0x91a128c11109fd 0x12041dd42538222 0x94c1f6426b81e2 0xbf417082b084a7))) (q (q (w 0xb6c26783f485d3 0x1022181c2cd07d2 0x14f2185c57705d2 0x43c123433f822a) (w 0x94e12983f886f3 0xd4c1fa80c7008d 0xb6416682df0616 0x11e12981fd001a)) (q (w 0xb64063c2d502f1 0xb6c267842684a7 0xc0419042db859a 0xc8616c800c8617) (w 0xfd21bdc3010a35 0x12602481ed0bd6 0x14021c8c0250bfd 0x1262a98049007e)))))))) (q (q (q (q (q (q (q (w 0x11140f681ff0905 0x52409d41ff87ca 0x12420d81ff008e 0x4ee255843a8093) (w 0x17a0ffc27b052d 0x1e427640198032 0xe4e085810284f7 0x1812169c2d30945)) (q (w 0x2cc293407d80fa 0x3de07b83ec872b 0x173a1dcc2d10b79 0x43420943bb826e) (w 0x11e42f5823487cb 0x104e2818504846b 0x1240f6810d046a 0x8d603b85848093))) (q (q (w 0x12601f804907f1 0x114616f82d90811 0x116602483030019 0x110426f8381083d) (w 0xf2c006438189be 0x2461c080910092 0xe0622482cf0899 0x3409d82cf07ed)) (q (w 0x106209dc04903da 0x24409d8417059e 0xe0209dc049001a 0x34048813b0bee) (w 0x5c416340918092 0x10ec1c0c4930277 0x3416681ed0642 0x122048c0490122)))) (q (q (q (w 0x8e430043218642 0x8bc11a820107ce 0x7b410881fd008a 0xc8420b8091066a) (w 0x110a023c049008e 0x11c190800d05aa 0x27422c40478092 0xb5420c4047808e)) (q (w 0xfdc16783f48123 0xb3409d84e0845f 0xe4c0278049001a 0x3e2023c459008e) (w 0x11c117413b8066 0xff2023c049001a 0x274023404987aa 0x21c135404788b2))) (q (q (w 0xcdc13d83f284d7 0xfe41f483ef05ca 0x23406f4321808e 0x9c21c9c39901e2) (w 0x1b414f82990362 0x130421041b184ae 0xa6603984ec84e3 0xce419b81110849)) (q (w 0x44427e427184e2 0xa641728270853f 0x1002138c321008e 0x9c6190827104a2) (w 0xc8613882990819 0xba422282dd04d5 0x10cc12b840d0836 0x9c4190843d008e))))) (q (q (q (q (w 0xc8612d852284e3 0xf2219cc4ed07d1 0x840ee818b09de 0xe6603983388317) (w 0x140a065c0cb0ab5 0x16c1388335023a 0xf2e0388420823b 0x95c13582e9084d)) (q (w 0xf2c038842505b6 0x9c408e80470732 0x1002130c11d04c2 0x47608e826100e2) (w 0xa2a130c04707dd 0x4741f485b5009e 0x167c2ef814e823b 0x9c61f5812b00e2))) (q (q (w 0xfb216dc23909ad 0x136c164427184e2 0x116c1b7813d060a 0xb261318381064a) (w 0xe4a1c0c5370725 0xea20a5c1410296 0x5b2091c123025e 0xde4138412f835e)) (q (w 0x1c155411d823a 0x4a403480f0800f 0x4a60b4819e80d3 0x26208ec03d0239) (w 0x5041e94099810e 0xf240f985bf0912 0x8da138c26303ba 0x4741f542378706)))) (q (q (q (w 0x660298018823b 0xd21c1c0530acd 0xa4201ac05303ba 0xdc13183c304e2) (w 0x4fc2a642718082 0xf260a9814f0787 0xf621e5c1f30435 0xf4e13583ab0066)) (q (w 0x14aa103c16d040d 0x6021ecc19f03f2 0x6061bb82cb03aa 0x514234828707b1) (w 0x75609c83ea828b 0x7e60cf81f90665 0xfda165c4eb07d1 0x45c07a43778b5a))) (q (q (w 0xefa08bc3ed0272 0xcc4179820d02b6 0xcac154835e8273 0x95c1e985e70662) (w 0x4e41b1420d810e 0xcc106811f039a 0xfd409cc25704d6 0x132a135c2df041b)) (q (w 0xaa60bb850902b6 0x11a41a6827903f1 0xb74044427987fa 0xcae23b83fc8113) (w 0xd7e0bb8503043d 0x67a1dfc06f08c5 0x6ce0d984670602 0x12d2032c06500d5)))))) (q (q (q (q (q (w 0x44419d406b80e2 0xc0419882068677 0x3ce07981cd06c6 0xfa20e6c313063d) (w 0x2dc14b41398272 0x161c0d981eb03ca 0x7fa05bc22d04ae 0x6ce12b81b303ca)) (q (w 0x2da079c25701e5 0xbac19b40b78a42 0x51c2cd83b883cb 0x137c1fb414787ea) (w 0x10c04b4147828e 0xd20ffc32d012f 0xa440d284f30076 0x94039806100be))) (q (q (w 0x51c1fe826307d2 0x92c149403587e6 0x39c1d9414783be 0x39e0a98393072a) (w 0xff4103c14507d9 0xc7c0aa80fe8497 0xa44036806482ab 0x5540ed81d303a2)) (q (w 0x10a42ac845e80cb 0x1424174812900ca 0xc14241834f05fa 0xd041b9813d06de) (w 0xb6c12582630ae6 0x135a032c24b04c6 0x19401a415584c6 0x7460bb84ca80cb)))) (q (q (q (w 0x54c0ed80c9063d 0xdbc18280790522 0x47c2b9834105fa 0x74e19582630906) (w 0xff2125c5a1050d 0x12e418f42878622 0x67c14381530192 0x96412a823905fa)) (q (w 0xff212ac1d3023e 0xbf403a825506c2 0x1940e982390962 0xa2401ac3f3006a) (w 0x7e00f848a80cb 0xed203ac0af06dd 0x14bc10f40af86fe 0x74e22a81770652))) (q (q (w 0x148211fc23f051d 0x3540514255802e 0xe7c2f683bc8147 0x11540e9832503e6) (w 0xe9406283d081ab 0xff2062c3b90a1a 0x694032809b01aa 0x69406a41d3840e)) (q (w 0x4741fb40d58136 0x7640fc41d383a6 0x11d408f8597027a 0x11520ecc34d08d2) (w 0x8e40ec420788de 0x1a0ecc1d3051e 0x107a003c4e7011a 0x1940ec820701aa))))) (q (q (q (q (w 0x9c403040d583a6 0x11340d282910316 0x74c06a841903b2 0xc841fe40d5823a) (w 0xa206ac0d504c6 0x4f407f402986a6 0x3d4085811f0b2e 0x19406a80290216)) (q (w 0x3d611780d580e6 0x3d20c5c2d50899 0x75a032c065013a 0x35407ac2cd0422) (w 0x145c1e1406580ca 0x1c4030814f02a6 0xfa413583ea81ab 0x15dc1f482a9006a))) (q (q (w 0x17ea0d2c3f70052 0x5942b78093071a 0xa8404a850d0106 0x14c05740838346) (w 0x1c400f805f02ce 0x7442a481a30106 0x11c0bb80250b6e 0x6941f4827907ee)) (q (w 0xeda01ac577006a 0x7c02f81670af6 0x1941f9401f80e2 0xfb41bc803480cb) (w 0xee41b6845e8107 0xa840bb852f0127 0x5fc1938096815f 0x4fc283847306de)))) (q (q (q (w 0x151c0ff40978282 0x59e15d821f0432 0x10c2a38051093d 0xd2c269848d0612) (w 0x69626985af06ea 0x70a0e9c27900c9 0x86c23281f50086 0xecc0d580e68087)) (q (w 0xe0404580590556 0xe2c19785f50a6e 0x5fc0218051042a 0x25c1b581670582) (w 0x10e0a0813f0542 0x52a02cc36d0771 0x10c00080070082 0x17a000c2a100b2))) (q (q (w 0x1dc01182350b86 0xcbc109805a800f 0xf041a080e501d2 0x14c408f812106c6) (w 0x10e1508151029e 0x1b403b857f07bd 0x96c13482670086 0xd4c0008257034a)) (q (w 0x2bc2a383a08003 0x1582021c5b70126 0x5dc02180598042 0x2c0c840438136) (w 0xf8c0118235000e 0x1434184825b073a 0xa841e383b90bba 0x53c08f85ca800f))))))) (q (q (q (q (q (q (w 0x10c12b800700e2 0x1940e9809b0002 0x8bc1fa80350106 0x5dc2db85e48003) (w 0xd404e8000800f 0x2e08e800187ee 0x14c02f403581ee 0x94038811f01aa)) (q (w 0xd40e983e901f6 0xa400540358016 0x2c1c883e88017 0xfb2005c0350066) (w 0xb9c0eb4029867e 0x2c0008211006b 0x2e16c83f48003 0x101a021c00107f1))) (q (q (w 0xfac1f984eb0596 0x1de1d680d080cb 0x65a041c02500d5 0x18401d857b047e) (w 0xa4402f81dd03be 0x102416881388077 0x22c16b820c8117 0xb7409c408b80ca)) (q (w 0x19404584430816 0x940d880b68117 0x106c20c83ff045a 0x19600080650116) (w 0x94039821d0075 0xee000843d081a 0xd7a045c3e50821 0x101c0458263021a)))) (q (q (q (w 0x13c08681028117 0x94032807900be 0xec08b808b07e6 0x6ca01dc3f700ca) (w 0x10c11684fd01e6 0x47201dc03b00ca 0xec02182e508f2 0x10e08580a48077)) (q (w 0x882032c04504f5 0x2aa045c1f7044e 0x15c11140938226 0x2ae02383f0812f) (w 0xfc4057c00104c1 0x414f83f8816f 0x12c10440d587de 0xfc41f781f7044e))) (q (q (w 0x12dc05e80a081cb 0x13e2050c087004a 0x14fc07240e78222 0x2ae05580d581aa) (w 0x39605580e707f1 0xfc26884af0985 0x8e41f483f50a7e 0x1662073c37901aa)) (q (w 0x39c28c827700fe 0x2ae1fa80ab01aa 0xd9c10182f3071d 0x10240b085e9023e) (w 0xfc055845107fe 0x39c29f80e501aa 0xf8403040ab86f2 0xad2073c08100da))))) (q (q (q (q (w 0xd9c08f85e902b6 0xfac06a80ab05fa 0x14fc1f540ab8a7e 0x174001809e81e7) (w 0x47c0ab80250192 0x80419681f101da 0xfa40a18387010a 0xde4055803f0472)) (q (w 0x39c07980d5008e 0x3941bc803f0606 0x4ec030400381aa 0x21603f84fa80bb) (w 0xcca04fc0d70149 0xd440fc40ab83ee 0x3962b7856c81ab 0xcca073c283033d))) (q (q (w 0x9fc07340f38682 0x3de0ad850e81cf 0x352081c1cf0305 0x3ba06ac19d0336) (w 0x1fc14e4117808a 0x9d411081030243 0x15e02b828a8207 0x13b4027810507d1)) (q (w 0x7a42eb410580b6 0xa8406185688273 0x8400d80068187 0x8616b81d0800f) (w 0x17a09dc11109ed 0x54a009c01b0026 0xb200dc0bb0166 0xb7c2f0414180f6)))) (q (q (q (w 0x59e08a809e8297 0x6520bfc2290125 0x79c18541838046 0x67608d85a48337) (w 0x4820d2c22b0b19 0x9340aa412183d2 0x6ae0ad83da82ab 0x126a0d8c3c50405)) (q (w 0xdca0d9c3110502 0x7140c7407580ea 0x70e13281dd06de 0x71613281dd0519) (w 0x85a05ac0b50559 0xc5414b41cf807a 0x74e012858283a3 0xfe40e9804307d1))) (q (q (w 0xc5c0b8815b08f2 0xac416382b3058a 0x7660fd84a68087 0x1212021c2e10085) (w 0x53c1ae80bf034e 0x2c6058834702a6 0xd5c01781ad0929 0xd641198343091e)) (q (w 0x144c22b81c90686 0x7260998596805f 0x7640f5837b033d 0xfc02383f10666) (w 0xfc429681b307de 0xfea0d9c34d015e 0x4f41f681b30b26 0xbe40b2818e83b3)))))) (q (q (q (q (q (w 0xe120b2c3b10382 0x12140b281c10a66 0x87c10c81f303ea 0xe9c2e083cf099a) (w 0x25a0b2c3a90396 0x94003409784ee 0x40e0818184800f 0x2920c2c2d50895)) (q (w 0xada052c0d7021e 0x178a093c557024e 0x49c08f81dd85e6 0xda412941278b96) (w 0xa8c19741e7801a 0x7ac018806283d7 0x8040c3824109c2 0xb6412781ed090e))) (q (q (w 0x99c03a4031801a 0xc2031c3d7032e 0xc60f685fd0686 0x32031c2f700c5) (w 0x14c018407581ea 0x49c048804503c6 0x15dc16681ed05aa 0x62c0238185045e)) (q (w 0x360f3800d00ea 0xc61a2823306b1 0x14e0e081bf0999 0x103c17785b1081d) (w 0x10e4303844680eb 0x24611684350456 0x24402184130895 0x10e40f683eb021a)))) (q (q (q (w 0x24611684350456 0x13dc08880710855 0x11403a802500c2 0x58c048822d086a) (w 0x10d40f68091008a 0x246115822d0872 0x107207ac33b0855 0x1d401285b300d6)) (q (w 0x113a03ac09101ea 0x10fa048c075001a 0x1772048c09109aa 0x14ea07ac2630af2) (w 0x14941534127859e 0x9401f85fe82c7 0x57c2948194830b 0x2c6058829282bf))) (q (q (w 0x2f605e80c10585 0x11b409b824d0921 0x42608483ea8183 0xe2c06585370791) (w 0xe0c13d8041006e 0x19421a82290872 0x162c207818780f2 0x114c02183eb002a)) (q (w 0xd0c2b840158b5a 0xfbc11481d68317 0x10c1f582e3095a 0x562a9858b002a) (w 0x5600a813b07d9 0x10fa0e0c3270ae1 0x1ac1f5407580ea 0x4ec2038025084a))))) (q (q (q (q (w 0x1102035c22d0086 0x62e1f584250316 0xfac21084f50845 0x79e1dd83ea83c7) (w 0x79c0f5c0830805 0xbcc0c5822b03c6 0x4ec02183eb055e 0x1ac2a980750b5a)) (q (w 0xb8c11581d68317 0x4b420a846083c7 0x56c0f18425085e 0x10c1f5806b0316) (w 0x16242a980750276 0xe4a00ac5b9002a 0x704076406b8262 0x109c08b842080eb))) (q (q (w 0x15602a83ea8263 0x62e00a81cf0875 0x62e0c582510849 0x62e0c585b9080d) (w 0x62c0e0c47907d5 0x4c4200418b85ca 0xfd408b83ee8263 0xfac27f811307d2)) (q (w 0xb9419b801508f2 0xb741d5418b8316 0x11412484bc839f 0x78c032840883c7) (w 0x162411481310316 0xfac27f81110b72 0x7ac00a82e508f2 0x16e42c482290262)))) (q (q (q (w 0x11e41f584ff0222 0x138a032c01505ca 0xfac08e84050106 0x13fc2dc82e508f2) (w 0x103c0c383ea823b 0x11e408e842b0b72 0x444032858905ca 0x114a0c3c18b09fe)) (q (w 0x19408e818707aa 0x4c11b406585ca 0x10401282dd096e 0x4e0128061006e) (w 0x10dc2e284e300f2 0x62c00a82b9080a 0x11e41f584ff0b72 0x21c009411d85ca))) (q (q (w 0x1e421884030027 0x4741148131095a 0x16e40c580150572 0x19427f81110b12) (w 0x476172847907d6 0x4c6262817302c9 0x62c03281550239 0xb941ea842c80cb)) (q (w 0x10440098448823b 0xfac2dc80150572 0x47403c82e508f2 0x62c27f811100ca) (w 0x4b40e740138b5a 0x19612e83ca802b 0xfaa002c0050715 0xcc410541118232))))))))) (q (q (q (q (q (q (q (w 0x54405e81228233 0xec4136836d0b2e 0x4b427440bd828e 0x48e11e828e823b) (w 0x1a6038803d00d1 0xfaa07cc0f907d5 0x3ec1f5410d821a 0x12e071804a81f7)) (q (w 0xfaa071c11507d5 0x3f41f5410b8216 0xa601483ea81fb 0xfaa02ec05d07d5) (w 0x10c1f5411582ce 0x11e02380908087 0x2461a182f30b45 0x4c203ac12d00e9))) (q (q (w 0x97c09141318686 0x5740ef818e828f 0x4fe09f81ca82ab 0xdfa0aec46b008d) (w 0x5541cb81950022 0x7c4292808f0a6a 0xafc25080bb0012 0x2625f84a5038a)) (q (w 0x14941cd85db0559 0xd92008c2450476 0x23e1a083230aea 0x6c205ac0bb0169) (w 0x70c1c48011079a 0xd4c11c8245011e 0x4605a811f097e 0xd4c00880090409)))) (q (q (q (w 0x149419181c28013 0x58a008c2ad0556 0x80c19283290386 0x11fc122801101d2) (w 0x12fc1a980b50012 0xc1c13481c68013 0x20c02a401180a6 0x20e2dc83e880a7)) (q (w 0xfa2047c03d0671 0xbbc1f440b581ae 0x556126835c81d3 0x53c03480bf01bd) (w 0x18402d8153001e 0x67a007c03d0256 0x15202dc26f04e6 0x76c0c1406985a6))) (q (q (w 0xfb409c829707be 0xd542f182390266 0x5ac11382b105e6 0x37e1a1815b00b6) (w 0xbfc0d783130639 0xb541fe80df0332 0x37e0d283f907ee 0x4a408181d90b01)) (q (w 0x7dc11380d50116 0xfe413a84f102d6 0x8e40e84103834a 0xff406f84bb058a) (w 0xac417984cf07f6 0x13c40b5822700b6 0x37c1a4810281bf 0x74c0b8808a81bf))))) (q (q (q (q (w 0xfa40ad816900b6 0x6941fc80df05da 0x80c0f780ce80b7 0xfb2045c03f046a) (w 0x6440de808b00ae 0xfbc0b581a10aba 0xbb41f4802500b6 0xa240ad80df059a)) (q (w 0x16c04b816e80b7 0x22e2dc83f880b7 0x4c206fc0010076 0x40e1a5816502ee) (w 0x40c2e080710249 0x4cc03385e30072 0xb641a1808507da 0xe8c04c8108810b))) (q (q (w 0x840b9806301fe 0x740a1802503a6 0x4fc031401d85b2 0x19c0b98039005e) (w 0xfb40e980210266 0xd0c04283e9003a 0xbe01083e8803b 0x4c116809307ee)) (q (w 0x6840ad801d07f2 0x5a406f83fb07ea 0xdda00ec05b07e2 0xbe1168093005e) (w 0x13c070807d07bd 0xbc1fc81d9020e 0x741fe81b502b6 0xbe02d83f107da)))) (q (q (q (w 0xbc027c07f0b29 0x6d40d7801d07fa 0xfdc0bb81d2803b 0xbb417083f907d2) (w 0xfda017c15b05d6 0x74c0b88177058e 0x56c1f4813b07f2 0x29402d83f1005e)) (q (w 0x5b402d83f1005e 0x740b64063803a 0xac404883fa810b 0x18c1f682eb099e) (w 0x7741584091810a 0x2bc1fd8133005e 0x2441fc402f87da 0x18c02d83f1005e))) (q (q (w 0x3540cf402f810a 0x7941fc81d90b02 0x18c042802f07fa 0xbac066401d803a) (w 0x741f7800d07f2 0x740b7805b07e2 0x740d583f2803b 0x1e4007402f87de)) (q (w 0x741f980d707da 0x4bc0cc81cc801f 0x49c179800f02da 0x56c1fb8563011a) (w 0xd2c056400f87ea 0xbec29283cd04be 0x69c0d6829280b7 0x1e4061853900b6)))))) (q (q (q (q (q (w 0x2e41f4800f0052 0xa84093856300d2 0xff41fa815b07ee 0xfcc1f8802f0a5a) (w 0xfa2007c3fb003a 0x47c0ea82e70756 0x56c06d81b70336 0x122428e849680c7)) (q (w 0xfb42a085d906e2 0x70c0d083df00c6 0x2ac0b6834103c2 0xfd40ad800f0572) (w 0xfc4017852d07fa 0x2c1fd801d07e6 0xfa42c78190801f 0x7840b883df03a6))) (q (q (w 0x741f9815b058e 0x5405d80d280c7 0x52c15680eb0142 0x1540f080870756) (w 0x56c03182e707d2 0x741f9800f07ea 0x1cc12a40158016 0x30407180a301f2)) (q (w 0x48a042c01d07e6 0x3441d783a50062 0x1e4061813302a6 0x23404283ec811b) (w 0x14ec17a85630172 0x7841ef82a101ca 0xfcc1fa83f702b6 0xfdc03483e9003a)))) (q (q (q (w 0x56c007800b002a 0x3e1fa801d07e6 0x56c0bf806907d1 0xfdc1fa801d07e6) (w 0x3c1fc802f0026 0x51c2af400f87e2 0x561a182630a96 0x1e40e485df09c9)) (q (w 0x36c0a0406987da 0xfec0f083df00d2 0x4bc01d80270372 0xfcc0ad809b02da) (w 0x1a6007802f003a 0x6440bb803507ed 0x35c03d802d002e 0x6e4097806907d2))) (q (q (w 0xfcc0ad81e107be 0x3c108816d003a 0xa8407280c4806b 0x5c05382e707ee) (w 0x542ac806500be 0x32405980bf05ea 0x7242d584c9027a 0xd41f680790266)) (q (w 0xfd40ad800107f6 0x3c00e83f3005e 0x2a2000c06907d2 0xfa417780170226) (w 0x5600083f900d2 0xfe400980f707ed 0x600780150002 0x12400ac2d107ed))))) (q (q (q (q (w 0x5201ac2cd07ea 0x5600083f50026 0x541fc82c9045d 0x3c00082cd006a) (w 0xfb2000c01d07e6 0xfa42f18133014a 0xbcc26783fb05be 0x3e16680010562)) (q (w 0x20a00ac11b013d 0xfe400983f705ae 0xa94063400f801e 0x201ac00f0002) (w 0x92a032c2cd019a 0x541f680790266 0x35409482d707d2 0x5e401a83f900ca))) (q (q (w 0x133c1fd800f07fa 0xa9400e83f3059a 0x841f8400f8002 0x4c1fb815b0966) (w 0x16e41f4800105d6 0x417584f102d6 0x3c1708062802b 0xd600a83f90002)) (q (w 0xf407d811f02a9 0x741f9803305e6 0x7412683f280c7 0x194079835880cb) (w 0xbc0fb80fb023e 0xd1409a855080cb 0xe341e78197047a 0x77c03280370082)))) (q (q (q (w 0x15741f8817502f6 0xbb41f4802103a6 0xd41fb80630562 0x741f9815b0066) (w 0x4152801507f2 0x3041f9400f801e 0x4cc1ae4035803a 0x45415883ed05e6)) (q (w 0xd4126839905da 0x3c00e83f30002 0x5c40738224801f 0x2dc1f481f703a6) (w 0x56c00783fb013a 0xfe4000802f02d2 0x14c1f94001802a 0x410883ed098e))) (q (q (w 0xec1f8400f87d2 0x3e00780010a12 0x3c1f7818507d9 0x147a007c3fb07d2) (w 0xa9c0f480d905e6 0x8d4192832907be 0xfbc01f81610bd6 0xff400584c70a82)) (q (w 0x428483f50366 0x6e00d805a802b 0xa4415e825f0179 0x6c153818d0312) (w 0xa8406185390a8a 0x36405382e707ee 0x8d403083df002e 0xfcc03c82110016))))))) (q (q (q (q (q (q (w 0x3c0d983fd002a 0x428483f507da 0x42c07c401587f6 0x3c00a8033007a) (w 0x22a00ac00f0116 0xfec0078015016e 0xf40398104801f 0xc1f981490052)) (q (w 0x15200ac3fb001e 0x4284803b011e 0xc1f9807307d2 0x3c1fd801507de) (w 0xfc0778054802b 0x58400485ee8037 0xa40ce83f90016 0x54023801b07d2))) (q (q (w 0x524000850907ea 0xfec007800307e6 0x11c14283f08007 0xfec007800307fa) (w 0x240a283ee8013 0xfec007800307fa 0x2602a83f28007 0xe2005c2cf0619)) (q (w 0x5f4008400f8686 0x5616c815e8023 0xfa200dc2ed07d1 0x44c1f4401d85ce) (w 0xbe08783e88053 0xfa201ac0e307d1 0x42c1f4403781b2 0xee08883e88073)))) (q (q (q (w 0xa013c09b004d 0x6c159403f8776 0x10617582b28037 0x13a2023c0c10005) (w 0x83c01e81370472 0xfcc11380010096 0xc01f83ef008e 0x123c13e83fc807f)) (q (w 0x83c11c8003026e 0xff2029c0010096 0x4dc11c848f08f6 0x14c025820f0232) (w 0x472029c0010006 0x12c107803d0472 0x14c1f680010006 0x3c035814c8097))) (q (q (w 0xf7c06e807d07fa 0x3b407880b9035a 0x4b408e8075046a 0x3e01f83f10006) (w 0x50c05a802f02b1 0x2d2017c0f1010e 0x47c0ab80c90baa 0xbe0a182d9005e)) (q (w 0x14e159831b0569 0xc642f1804f07f9 0x47c15982b505e6 0xbc1fa805302ae) (w 0x1fc00180010286 0x8b41fc800f07da 0xad2007c03d0096 0xbc1ad83f505e6))))) (q (q (q (q (w 0x4741f6846d064e 0x8e414a803d026e 0x12c11683f9001e 0xfca007c0030002) (w 0x90a007c00f008e 0x3c1f780450052 0xfc2014c03f07e2 0x3c1f7803f001a)) (q (w 0x10408b83f4801b 0xfbc00683f90052 0x1442006c001001e 0xfdc006810d0a06) (w 0x1e402e400f8026 0x43401284fd07e6 0x704074800f07de 0x91c1f6400f801a))) (q (q (w 0xfe4006810d001e 0xfcc07e83ee801f 0x6c2c8833d07ea 0x400180e90076) (w 0xfe400783f1001a 0x43427c80088027 0x4c007800d07e2 0xf741f7400987f2)) (q (w 0x147403b400f812e 0x54409e81008027 0xd0c09280670026 0x400d83f50006) (w 0xff2009c00d0072 0x8c01c80130aca 0xfb40078025001a 0xb40dd802a8027)))) (q (q (q (w 0x4c04080298536 0xf7c01b81e9002e 0x9dc00780250046 0x7f402680f8801f) (w 0x36c0144013801a 0x1bc1ef827703d2 0xd4013800f00da 0xfb2009c013001a)) (q (w 0x4e007801300e2 0x1bc1f6812107bd 0x4c1f7822700e2 0xc4058400f801e) (w 0xa3c0998293037e 0xfb403c8003049a 0x3e02b800f07e6 0x4e007815d07e1))) (q (q (w 0x75a00bc2d90011 0xf5a00ec01d001e 0x31400581f30bf2 0xefa005c5b702ee) (w 0x17c406781970af6 0x64c2b7800b01ea 0x15ac02c80070072 0xfdc150800d02ee)) (q (w 0xfc40018017003a 0x2a003c009001e 0x15ac04485490ade 0x1241fb82a102ee) (w 0x3c1f88003002e 0x2e1fa80070012 0x60200ec0330531 0xfcc118801d0232)))))) (q (q (q (w 0x4178830f06fa 0x3c00983ef066a 0xff41fa80070012 0x141d4400b8016) (w 0x32c09280670352 0x14407c810907da 0x64276805f0066 0x3c1f88017001a)) (q (w 0x1c01280030686 0x42412340058572 0x14038801787da 0x22424e4005801a) (w 0x2542db80110be2 0x5400283f70542 0xfc4001800b004a 0xfd40038009001e))) (q (w 0x5c012801e8007 0x5dc01081930346 0x94152804307ee 0xc00d801305be) (w 0x3c1f88001001a 0x12 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885740 : (runProg 5 (evenMask 217) (s1885740,get4 s1885740 0) p1885740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h36 h44 h58 h59 h64 h76 h78 h79 h81 h91 h100 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1885740 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z2140 u44 44) u58 58) u170 170),Z4019,(R u1 Z3 1)⟩,⟨Z823,Z2425,Z823,Z823⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u120 Z2793 120),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z3318,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z2217 u123 123),Z4068,(R u36 (R u12 Z156 12) 36)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2490 57),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1501,(R (R u120 Z2911 120) u128 128),Z1501,Z1501⟩,⟨Z1905,Z3505,Z1905,Z1905⟩⟩,⟨⟨(R u12 Z473 12),Z2335,Z4140,(R u12 Z473 12)⟩,⟨(R u21 Z1133 21),(R (R Z2618 u59 59) u179 179),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1562,Z3105,Z1562,Z1562⟩,⟨(R u37 Z1961 37),Z3670,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2387,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1256 u17 17) u27 27),(R u120 Z2674 120),(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩,⟨(R u36 Z1726 36),(R (R Z3206 u122 122) u128 128),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2029 36),Z3900,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2166 u122 122),Z4026,(R u1 Z43 1)⟩,⟨Z899,Z2435,Z899,Z899⟩,⟨(R u91 Z1421 91),Z2824,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u36 Z1822 36),Z3323,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨(R Z270 u5 5),Z2252,Z4072,(R Z270 u5 5)⟩,⟨(R (R Z1039 u82 82) u83 83),(R (R Z2563 u58 58) u178 178),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1511,(R u57 Z2926 57),Z1511,Z1511⟩,⟨(R u37 Z1910 37),Z3524,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u14 Z478 14),(R u14 Z2342 14),Z4147,(R u14 Z478 14)⟩,⟨Z1182,(R (R Z2645 u83 83) u123 123),Z1182,Z1182⟩,⟨Z1606,(R u57 Z3117 57),Z1606,Z1606⟩,⟨(R u37 Z1972 37),Z3773,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R (R u14 Z692 14) u142 142),Z2399,(R (R u14 Z692 14) u142 142),(R (R u14 Z692 14) u142 142)⟩,⟨Z1305,Z2682,Z1305,Z1305⟩,⟨Z1755,Z3211,Z1755,Z1755⟩,⟨(R u120 Z2057 120),(R u81 Z3982 81),(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2170,Z4033,(R u1 Z92 1)⟩,⟨(R Z908 u17 17),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u91 Z1427 91),(R u120 Z2840 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u164 164),Z3375,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R (R u36 Z1842 36) u44 44) u164 164)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z2274 u76 76) u100 100),Z4116,(R u1 Z420 1)⟩,⟨(R u21 Z1078 21),(R (R (R Z2589 u82 82) u113 113) u122 122),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1515,(R u121 Z2940 121),Z1515,Z1515⟩,⟨(R u101 Z1933 101),Z3560,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u12 Z516 12),(R u14 Z2347 14),Z4166,(R u12 Z516 12)⟩,⟨(R Z1205 u56 56),(R u36 Z2650 36),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3143 121),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z1986 101),Z3820,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R u14 (R u12 Z789 12) 14),(R u79 Z2412 79),(R u14 (R u12 Z789 12) 14),(R u14 (R u12 Z789 12) 14)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2697 u100 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨Z1765,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1765,Z1765⟩,⟨(R u57 Z2074 57),(R u81 Z3998 81),(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4043,(R u12 Z149 12)⟩,⟨(R (R Z962 u17 17) u27 27),(R Z2484 u128 128),(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,⟨Z1435,(R u120 Z2897 120),Z1435,Z1435⟩,⟨(R u101 Z1889 101),Z3495,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u14 Z466 14),Z2329,Z4131,(R u14 Z466 14)⟩,⟨(R u21 Z1083 21),Z2594,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1539,(R (R (R Z3100 u122 122) u123 123) u128 128),Z1539,Z1539⟩,⟨(R u101 Z1938 101),Z3661,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u12 Z566 12),Z2372,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u120 Z1227 120),(R u36 Z2661 36),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R Z1657 u128 128),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u101 Z1998 101),Z3854,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u12 Z796 12),Z2416,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R Z2776 u53 53) u56 56),(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨(R u36 Z1774 36),(R (R Z3259 u123 123) u128 128),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u121 Z2096 121),(R u81 Z4012 81),(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z2141 u44 44) u58 58) u170 170),Z4023,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z896,(R u79 Z2426 79),Z896,Z896⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2796,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z3319,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R Z2219 u123 123),Z4069,(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R Z1036 u82 82) u83 83),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u14 Z1503 14),(R u57 Z2923 57),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u37 Z1906 37),Z3506,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u12 Z474 12),(R u14 Z2336 14),Z4141,(R u12 Z474 12)⟩,⟨(R u21 Z1140 21),(R (R Z2619 u59 59) u179 179),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u91 (R u79 Z1585 79) 91),(R u57 Z3106 57),(R u91 (R u79 Z1585 79) 91),(R u91 (R u79 Z1585 79) 91)⟩,⟨(R u37 Z1969 37),Z3689,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z2388,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,⟨Z1288,Z2675,Z1288,Z1288⟩,⟨(R u36 Z1727 36),(R (R Z3207 u122 122) u128 128),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R Z2035 u56 56),Z3901,(R Z2035 u56 56),(R Z2035 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2167 u122 122),Z4027,(R u1 Z44 1)⟩,⟨Z901,Z2439,Z901,Z901⟩,⟨(R u91 Z1422 91),(R (R Z2829 u53 53) u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u36 Z1825 36),Z3325,(R u36 Z1825 36),(R u36 Z1825 36)⟩⟩,⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),Z2255,Z4077,(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86)⟩,⟨(R u21 Z1046 21),(R (R Z2565 u58 58) u178 178),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u14 Z1512 14),(R u57 Z2927 57),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u37 Z1911 37),Z3525,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R (R (R (R Z506 u66 66) u73 73) u76 76) u78 78),(R u14 Z2344 14),Z4152,(R (R (R (R Z506 u66 66) u73 73) u76 76) u78 78)⟩,⟨Z1187,(R (R (R Z2646 u83 83) u113 113) u123 123),Z1187,Z1187⟩,⟨Z1609,(R u57 Z3118 57),Z1609,Z1609⟩,⟨(R u37 Z1974 37),Z3774,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R u79 Z774 79),(R Z2406 u15 15),(R u79 Z774 79),(R u79 Z774 79)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2684 120),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z3226,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨Z2064,(R u81 Z3984 81),Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2183,Z4035,(R u1 Z102 1)⟩,⟨Z943,(R (R (R Z2461 u44 44) u64 64) u176 176),Z943,Z943⟩,⟨(R u91 Z1429 91),(R (R Z2858 u87 87) u117 117),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u164 164),Z3427,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R u36 Z1843 36) u44 44) u164 164)⟩⟩,⟨⟨Z459,(R u37 Z2278 37),Z4121,Z459⟩,⟨(R u21 Z1080 21),(R (R (R Z2591 u82 82) u113 113) u122 122),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u14 Z1516 14),(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u101 Z1934 101),Z3613,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u12 Z521 12),(R u14 Z2348 14),Z4167,(R u12 Z521 12)⟩,⟨(R Z1206 u56 56),Z2651,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3158,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z1988 101),Z3821,(R u101 Z1988 101),(R u101 Z1988 101)⟩⟩,⟨⟨(R u14 (R u12 Z790 12) 14),Z2413,(R u14 (R u12 Z790 12) 14),(R u14 (R u12 Z790 12) 14)⟩,⟨Z1326,Z2753,Z1326,Z1326⟩,⟨(R u36 Z1770 36),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u57 Z2076 57),(R u81 Z4000 81),(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4047,(R u36 (R u12 Z150 12) 36)⟩,⟨Z989,(R Z2485 u128 128),Z989,Z989⟩,⟨Z1438,(R u120 Z2898 120),Z1438,Z1438⟩,⟨(R u101 Z1891 101),Z3496,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z2330,Z4133,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u21 Z1085 21),Z2613,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u93 93),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z1547 u78 78) u86 86) u93 93),(R (R (R Z1547 u78 78) u86 86) u93 93)⟩,⟨(R u101 Z1940 101),Z3663,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2382,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u120 Z1228 120),Z2662,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1712,(R (R Z3183 u58 58) u190 190),Z1712,Z1712⟩,⟨Z2011,Z3866,Z2011,Z2011⟩⟩,⟨⟨(R u79 Z811 79),(R u79 Z2417 79),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R Z2777 u53 53) u56 56),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R u36 Z1775 36),(R (R Z3260 u123 123) u128 128),(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R u121 Z2102 121),(R u81 Z4014 81),(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z2143 u44 44) u58 58) u170 170),Z4024,(R u1 Z37 1)⟩,⟨Z897,(R u79 Z2427 79),Z897,Z897⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2806,(R (R u91 (R Z1392 u83 83) 91) u123 123),(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z3321,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z2222 u123 123),Z4070,(R u36 (R u12 Z161 12) 36)⟩,⟨(R (R Z1037 u82 82) u83 83),Z2541,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1504,(R u57 Z2924 57),Z1504,Z1504⟩,⟨(R u37 Z1907 37),Z3517,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u12 Z475 12),Z2340,Z4145,(R u12 Z475 12)⟩,⟨(R u21 Z1142 21),(R (R (R Z2642 u83 83) u113 113) u123 123),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u79 Z1589 79),(R u57 Z3111 57),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u37 Z1970 37),Z3752,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R (R (R (R Z669 u69 69) u73 73) u78 78) u93 93),Z2390,(R (R (R (R Z669 u69 69) u73 73) u78 78) u93 93),(R (R (R (R Z669 u69 69) u73 73) u78 78) u93 93)⟩,⟨Z1293,(R u120 Z2678 120),Z1293,Z1293⟩,⟨(R u36 Z1728 36),(R Z3209 u122 122),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u120 Z2045 120),Z3903,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2168 u122 122),Z4031,(R u1 Z45 1)⟩,⟨Z903,(R (R (R Z2456 u44 44) u64 64) u176 176),Z903,Z903⟩,⟨(R u91 Z1424 91),(R (R Z2830 u53 53) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u36 Z1831 36),Z3327,(R u36 Z1831 36),(R u36 Z1831 36)⟩⟩,⟨⟨Z405,Z2261,Z4078,Z405⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2567 u58 58) u178 178),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1513,(R u57 Z2928 57),Z1513,Z1513⟩,⟨(R u37 Z1913 37),Z3545,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R (R (R (R Z507 u66 66) u73 73) u76 76) u78 78),(R u14 Z2345 14),Z4153,(R (R (R (R Z507 u66 66) u73 73) u76 76) u78 78)⟩,⟨Z1190,Z2647,Z1190,Z1190⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z3132 121),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,⟨(R Z1983 u167 167),Z3810,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨Z777,(R Z2408 u15 15),Z777,Z777⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2686 120),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z3231,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨(R u57 Z2067 57),(R u81 Z3988 81),(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2185,Z4041,(R u1 Z103 1)⟩,⟨Z946,Z2474,Z946,Z946⟩,⟨Z1431,(R u120 Z2888 120),Z1431,Z1431⟩,⟨(R (R (R u36 Z1844 36) u44 44) u164 164),Z3445,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R u36 Z1844 36) u44 44) u164 164)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u37 Z2284 37),Z4122,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u21 Z1081 21),(R (R (R Z2592 u82 82) u113 113) u122 122),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1518,Z3052,Z1518,Z1518⟩,⟨(R u101 Z1936 101),Z3632,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z2361,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,⟨Z1225,(R u36 Z2655 36),Z1225,Z1225⟩,⟨Z1643,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1643,Z1643⟩,⟨(R u101 Z1995 101),Z3823,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u14 Z793 14),Z2414,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z2770,(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨(R u36 Z1771 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u57 Z2080 57),(R u81 Z4002 81),(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4048,(R u36 Z151 36)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2486 u128 128),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R Z1446 u76 76),(R (R u120 Z2906 120) u128 128),(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨(R u101 Z1895 101),Z3500,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z2332,Z4138,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u21 Z1130 21),(R (R Z2615 u59 59) u179 179),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1553,(R (R Z3102 u122 122) u123 123),Z1553,Z1553⟩,⟨(R u37 Z1959 37),Z3665,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2383,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1242 57),(R u36 Z2663 36),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z1723 36),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2016 36),Z3868,(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩,⟨⟨(R u79 Z812 79),(R u79 Z2418 79),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R (R Z1340 u82 82) u122 122),(R u120 Z2790 120),(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨Z1782,(R (R Z3262 u123 123) u128 128),Z1782,Z1782⟩,⟨Z2117,(R u81 Z4016 81),Z2117,Z2117⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z2164 u122 122),Z4025,(R u1 Z39 1)⟩,⟨Z898,(R u79 Z2428 79),Z898,Z898⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2823,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩,⟨(R u36 Z1821 36),Z3322,(R u36 Z1821 36),(R u36 Z1821 36)⟩⟩,⟨⟨(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100),Z2250,Z4071,(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100)⟩,⟨(R (R Z1038 u82 82) u83 83),(R (R Z2562 u58 58) u178 178),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1507,(R u57 Z2925 57),Z1507,Z1507⟩,⟨(R u37 Z1908 37),Z3521,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u14 Z477 14),Z2341,Z4146,(R u14 Z477 14)⟩,⟨(R u21 Z1144 21),(R (R (R Z2644 u83 83) u113 113) u123 123),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R u57 Z3112 57),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u37 Z1971 37),Z3756,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u14 Z687 14),Z2394,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨Z1296,(R u120 Z2680 120),Z1296,Z1296⟩,⟨(R Z1737 u33 33),(R (R Z3210 u122 122) u128 128),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u120 Z2053 120),Z3910,(R u120 Z2053 120),(R u120 Z2053 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z2169 u122 122),Z4032,(R u1 Z90 1)⟩,⟨(R Z904 u17 17),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u91 Z1425 91),(R u120 Z2837 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u164 164),Z3328,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R u36 Z1839 36) u44 44) u164 164)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2273 u76 76) u100 100),Z4115,(R u1 Z408 1)⟩,⟨(R u21 Z1077 21),(R (R Z2588 u113 113) u122 122),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u14 Z1514 14),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u101 Z1932 101),Z3546,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z512,Z2346,Z4165,Z512⟩,⟨Z1193,Z2649,Z1193,Z1193⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z3137 121),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z1985 101),Z3817,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u14 (R u12 Z788 12) 14),Z2409,(R u14 (R u12 Z788 12) 14),(R u14 (R u12 Z788 12) 14)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2691 120),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨(R u57 Z2070 57),(R u81 Z3996 81),(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨Z141,Z2188,Z4042,Z141⟩,⟨(R (R Z957 u17 17) u27 27),(R Z2482 u128 128),(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨Z1433,(R u120 Z2889 120),Z1433,Z1433⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3488,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u12 Z462 12),(R u37 Z2287 37),Z4125,(R u12 Z462 12)⟩,⟨(R u21 Z1082 21),(R (R Z2593 u82 82) u122 122),(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u14 Z1519 14),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u101 Z1937 101),Z3641,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z2367,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,⟨(R u120 Z1226 120),(R u36 Z2657 36),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R Z1656 u128 128),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u101 Z1996 101),Z3825,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u12 Z794 12),(R u79 Z2415 79),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨(R (R Z1337 u89 89) u122 122),Z2771,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u36 Z1773 36),(R (R Z3258 u123 123) u128 128),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2093 121),(R u81 Z4004 81),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4049,(R u12 Z155 12)⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2487 u128 128),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1500,(R (R u120 Z2909 120) u128 128),Z1500,Z1500⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3501,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R u14 Z2333 14),Z4139,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u21 Z1131 21),(R (R Z2616 u59 59) u179 179),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1557,(R (R Z3103 u123 123) u128 128),Z1557,Z1557⟩,⟨(R u37 Z1960 37),Z3668,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2385,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1245 57),(R u36 Z2667 36),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u36 Z1724 36),(R (R Z3205 u122 122) u128 128),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2022 36),(R u81 Z3899 81),(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩,⟨⟨(R u79 Z813 79),(R u79 Z2421 79),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R u120 Z2791 120),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩,⟨Z1785,Z3317,Z1785,Z1785⟩,⟨(R (R (R Z2138 u44 44) u58 58) u170 170),Z4017,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885740 ok1885740)
