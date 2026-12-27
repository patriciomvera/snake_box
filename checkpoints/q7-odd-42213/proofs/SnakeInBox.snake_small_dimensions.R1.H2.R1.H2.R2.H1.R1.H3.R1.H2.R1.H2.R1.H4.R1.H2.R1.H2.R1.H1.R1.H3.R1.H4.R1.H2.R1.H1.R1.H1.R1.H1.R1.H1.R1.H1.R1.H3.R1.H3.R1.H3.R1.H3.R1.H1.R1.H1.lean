import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2692196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044888) (lf 57349) (lf 57349)) (lf 876589) (lf 132505178579089) (lf 17181909176)) (node (node (lf 11342585993) (lf 125356405981236) (lf 11342585993) (lf 11342585993)) (lf 132503030800529) (lf 1810525) (lf 3424537)) (node (node (lf 1677910035) (lf 16643981419) (lf 1677910035) (lf 1677910035)) (lf 21475328048) (lf 1876069) (lf 3293511)) (node (lf 1351843) (lf 1679555) (lf 7449927727) (lf 3285391))) (node (node (node (lf 4630585349) (lf 16107421808) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 14295916691) (lf 1153060609606779068)) (node (node (lf 96217938911367) (lf 15436636262) (lf 96217938911367) (lf 96217938911367)) (lf 33538661834773) (lf 139103322218701) (lf 3309863)) (node (lf 1261025489527685140) (lf 55531042021381) (lf 61029808365607) (lf 3342675)) (node (lf 99517413531813) (lf 6241755149) (lf 1657386792662171728) (lf 3408249))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 121510330671253) (lf 141303889133792)) (node (node (lf 1204243) (lf 15772319828) (lf 1204243) (lf 1204243)) (lf 846776247694688404) (lf 123710025195735) (lf 3309873)) (node (lf 846764701211852940) (lf 12027664488512300269574) (lf 893035) (lf 3162463)) (node (lf 56627600613383) (lf 6375989319) (lf 1007699) (lf 9663873040))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7583703087) (lf 1108003719927611542) (lf 3178761)) (node (node (lf 29138736029701) (lf 131956428636256) (lf 29138736029701) (lf 29138736029701)) (lf 1548349) (lf 1585320401323032608) (lf 3350935)) (node (lf 8191210140077751713934) (lf 13960265924) (lf 132507057823949) (lf 3375461)) (node (lf 1333091880732508196) (lf 53331750395921) (lf 1126035161941164210) (lf 136349106503696)))) (node (node (node (node (lf 1204357) (lf 1335454) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 132506252353681) (lf 8255135803)) (node (node (lf 13758505101) (lf 131953475846196) (lf 13758505101) (lf 13758505101)) (lf 1466419) (lf 1567305453124927564) (lf 3162395)) (node (node (lf 5838675991) (lf 136355548954736) (lf 5838675991) (lf 5838675991)) (lf 1597507) (lf 1603340847750594596) (lf 3244363)) (node (lf 1351717) (lf 1925327) (lf 132507192058031) (lf 3408241))) (node (node (node (lf 4630683653) (lf 11275624488) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 1744981) (lf 210014909087838)) (node (node (lf 1187857) (lf 1925315) (lf 1187857) (lf 1187857)) (lf 1387141674136125460) (lf 14832804045) (lf 3424553)) (node (lf 155037179789339) (lf 15369609413) (lf 1612349146651181094) (lf 3490133)) (node (lf 125905424130181) (lf 15906513101) (lf 1657386792527724592) (lf 3506553))) (node (node (node (lf 2617368583) (lf 15436374118) (lf 2617368583) (lf 2617368583)) (lf 11879702671) (lf 990909030104334484) (lf 3227907)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 20804157462) (lf 123710025097375) (lf 3473717)) (node (lf 990895282450497676) (lf 13893165191) (lf 1941739) (lf 3318163)) (node (lf 96218610196615) (lf 14966989007) (lf 679987) (lf 92368640737296))) (node (node (node (lf 13745036271621) (lf 125355600674856) (lf 13745036271621) (lf 13745036271621)) (lf 7583703085) (lf 6376104027) (lf 3244303)) (node (node (lf 10182836929063844724740) (lf 15301697636) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12685107381) (lf 141302345490593) (lf 3473729)) (node (lf 6509830169) (lf 13960265864) (lf 132507057627309) (lf 3359079)) (node (lf 101716168335525) (lf 12396716473473078771728) (lf 2039929) (lf 1335320)))) (node (node (node (node (lf 1335431) (lf 1597598) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 6107603027) (lf 141304224768237)) (node (node (lf 918828891648401540) (lf 14228676692) (lf 918828891648401540) (lf 918828891648401540)) (lf 483379) (lf 139103322218715) (lf 3277089)) (node (lf 118208171532435) (lf 811075) (lf 130307497435301) (lf 3440973)) (node (lf 55528894308389) (lf 1679437) (lf 1080995317913796782) (lf 3539313))) (node (node (node (lf 13221568645) (lf 1597475) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 51132995510293) (lf 210014909087838)) (node (node (lf 82209907429036952849072136) (lf 16644595832) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101716973740181) (lf 53332690034775) (lf 3195179)) (node (lf 14698111123) (lf 15369543813) (lf 127008828350631) (lf 3424599)) (node (lf 8412490009117514285188) (lf 13758931085) (lf 141303419347153) (lf 3416479))) (node (node (node (lf 9597689991) (lf 16107044899) (lf 9597689991) (lf 9597689991)) (lf 16040452263) (lf 1540282755446358086) (lf 3326211)) (node (node (lf 12013723795) (lf 15772336214) (lf 12013723795) (lf 12013723795)) (lf 12416614568) (lf 1008928926708908190) (lf 3408183)) (node (lf 122606352326811) (lf 127008023109831) (lf 1941613) (lf 3440993)) (node (lf 783718705347707014) (lf 16040714439) (lf 2023635) (lf 116557896908816))) (node (node (node (lf 9740061023700435124228) (lf 131952670539816) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7583703057) (lf 8255168603) (lf 3522835)) (node (node (lf 14295408787) (lf 16913301604) (lf 14295408787) (lf 14295408787)) (lf 139100905971885) (lf 9445746397716005126304) (lf 3178821)) (node (lf 15100813471) (lf 745549) (lf 9298240007368015970476) (lf 3506535)) (node (lf 101716168319113) (lf 132506252353743) (lf 3080313) (lf 1597464)))) (node (node (node (node (lf 873787397950718084) (lf 15302115428) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925307) (lf 6107586579) (lf 141304224653501)) (node (node (lf 96216999387271) (lf 15033983072) (lf 96216999387271) (lf 96216999387271)) (lf 12550824083) (lf 16980353243) (lf 3309861)) (node (lf 18143619768341) (lf 1859779) (lf 1062975421309026468) (lf 3293521)) (node (lf 55528894275589) (lf 6241755205) (lf 62129856946257) (lf 3506547))) (node (node (node (lf 11074183301) (lf 14228414548) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 12544200348022960848916) (lf 141303956250849)) (node (node (lf 7674638247921714299016) (lf 123159530176596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101716973625493) (lf 6510338127) (lf 3326251)) (node (lf 10805747853) (lf 8412670172895966150788) (lf 1108012517094375590) (lf 3178845)) (node (lf 3154452519) (lf 1695823) (lf 1085498367919390896) (lf 3441023))) (node (node (node (lf 11208351879) (lf 2064419) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 12617996332616565440534) (lf 3482023)) (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (lf 8254890043) (lf 53332555735073) (lf 3522871)) (node (lf 8191075032088930599054) (lf 8486466157489704943750) (lf 13429734148749317144620) (lf 3539297)) (node (lf 22542605918217) (lf 1712209) (lf 2056371) (lf 126453501706256))) (node (node (node (lf 11342520455) (lf 13087703092) (lf 11342520455) (lf 11342520455)) (lf 132503030849681) (lf 16846151899) (lf 3277079)) (node (node (lf 14295670933) (lf 136354877866086) (lf 14295670933) (lf 14295670933)) (lf 12819316910) (lf 6913040483) (lf 3293509)) (node (lf 303139) (lf 745539) (lf 62129856897071) (lf 3309933)) (node (lf 828755251310133384) (lf 16174948557) (lf 17181909238) (lf 15301640216))))) (node (node (node (node (node (lf 155653) (lf 16643981336) (lf 155653) (lf 155653)) (lf 876591) (lf 16175079633) (lf 2056315)) (node (node (lf 756683911430455428) (lf 126455917625396) (lf 756683911430455428) (lf 756683911430455428)) (lf 797232803100295312) (lf 53332555817045) (lf 3473689)) (node (node (lf 47830433718291) (lf 16644923512) (lf 47830433718291) (lf 47830433718291)) (lf 21475328032) (lf 55531981545509) (lf 3342663)) (node (lf 1368227) (lf 1794253) (lf 7449731119) (lf 3309935))) (node (node (node (lf 1409392645) (lf 16644292728) (lf 1409392645) (lf 1409392645)) (lf 4094009381) (lf 14698602707) (lf 1139548160517701820)) (node (node (lf 113810124955783) (lf 876611) (lf 113810124955783) (lf 113810124955783)) (lf 29140480991253) (lf 15101305037) (lf 3326247)) (node (lf 1261021641035644936) (lf 11953868503918561476612) (lf 56631493189671) (lf 3375445)) (node (lf 125905692598437) (lf 100344827939109294114897932) (lf 1657386792662171696) (lf 3424633))) (node (node (node (lf 1543577607) (lf 15301640227) (lf 1543577607) (lf 1543577607)) (lf 11142328842871013425166) (lf 120960574963908) (lf 3162371)) (node (node (lf 1543675923) (lf 131955623329876) (lf 1543675923) (lf 1543675923)) (lf 846777897163456660) (lf 123710025195679) (lf 3326257)) (node (lf 990879889287708812) (lf 12027736546106338197510) (lf 909419) (lf 3211615)) (node (lf 6912598055) (lf 7449731143) (lf 1007667) (lf 10604380176))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (lf 3288703017) (lf 1108007568553853078) (lf 3211529)) (node (node (lf 46730922074117) (lf 136354475212896) (lf 46730922074117) (lf 46730922074117)) (lf 4094124085) (lf 123710025212065) (lf 3375425)) (node (lf 1318945) (lf 114362498449544) (lf 132507057823917) (lf 3391845)) (node (lf 1333088032240467976) (lf 62128917192721) (lf 16712130791) (lf 16912613392)))) (node (node (node (node (lf 1335429) (lf 11275583528) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 8855446076609906966672) (lf 16980599003)) (node (node (lf 11610988677) (lf 136351522422836) (lf 11610988677) (lf 11610988677)) (lf 434227) (lf 1567303803656110156) (lf 3195163)) (node (node (lf 5838659603) (lf 16913399920) (lf 5838659603) (lf 5838659603)) (lf 565315) (lf 1603336999258325028) (lf 3260747)) (node (lf 29140078370853) (lf 1794243) (lf 132507191861423) (lf 3441009))) (node (node (node (lf 4630814725) (lf 12080021539) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 51132995625029) (lf 25636585582)) (node (node (lf 44533509398537) (lf 16107044931) (lf 44533509398537) (lf 44533509398537)) (lf 1387137825643986964) (lf 16980353237) (lf 3457321)) (node (lf 10671579283) (lf 13758931077) (lf 1612345298024710182) (lf 3539285)) (node (lf 125906229502117) (lf 14027432077) (lf 141303419363565) (lf 3539321))) (node (node (node (lf 2617434119) (lf 1925155) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 120960574849172) (lf 3252619)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (lf 170427658059798) (lf 122610245099679) (lf 3506485)) (node (lf 990895282853150860) (lf 15503909063) (lf 1958123) (lf 3342687)) (node (lf 127005338443943) (lf 16040730831) (lf 1666398938913718322) (lf 98965710602256))) (node (node (node (lf 22541666164741) (lf 126455112319016) (lf 22541666164741) (lf 22541666164741)) (lf 3288670225) (lf 6241869907) (lf 3326223)) (node (node (lf 10182981044251920580612) (lf 15772450916) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 139100906021045) (lf 1153045214564942032) (lf 3506497)) (node (lf 6509830161) (lf 13960249480) (lf 139104127590605) (lf 3408231)) (node (lf 101716705222823) (lf 15101206735) (lf 3080313) (lf 11274616856)))) (node (node (node (node (lf 1597575) (lf 14228373588) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 5704933395) (lf 141304224768189)) (node (node (lf 1216014781417381894) (lf 14362001475) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 417811) (lf 15101305051) (lf 3178789)) (node (lf 118208171532423) (lf 1614019) (lf 129757741859012) (lf 3178833)) (node (lf 55528088969221) (lf 5436448837) (lf 1080995317913600174) (lf 3359091))) (node (node (node (lf 10000375941) (lf 1335363) (lf 10000375941) (lf 10000375941)) (lf 15906349229) (lf 1531274456545771588) (lf 141304224751857)) (node (node (lf 82209907429036952849055752) (lf 2064451) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103915996995749) (lf 6510338139) (lf 3244331)) (node (lf 981886983952621714) (lf 125908377247941) (lf 1108016365720846534) (lf 3473751)) (node (lf 8412526037914533249156) (lf 15906611405) (lf 141303419117745) (lf 3359103))) (node (node (node (lf 10134560903) (lf 16107462768) (lf 10134560903) (lf 10134560903)) (lf 12819226767) (lf 1540282755446358038) (lf 3350935)) (node (node (lf 14161207443) (lf 131955757547606) (lf 14161207443) (lf 14161207443)) (lf 16644513972) (lf 1843297) (lf 3424567)) (node (lf 87421577519247) (lf 118211393151111) (lf 62129722662989) (lf 3473761)) (node (lf 1035923583015338118) (lf 16040845519) (lf 2023603) (lf 117657408552976))) (node (node (node (lf 9740061028098481635332) (lf 136350717116456) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 91882494582086001678942224) (lf 14967087323) (lf 3178773)) (node (node (lf 117110136283283) (lf 15435915366) (lf 117110136283283) (lf 117110136283283)) (lf 16980091061) (lf 1153045214564843680) (lf 3195205)) (node (lf 123705863954577) (lf 647235) (lf 9298226494919463764140) (lf 3539303)) (node (lf 101716705222793) (lf 123709085573265) (lf 3080313) (lf 14227767320)))) (node (node (node (node (lf 1089541) (lf 15436333158) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 102157552558725185994768402) (lf 139104127525053)) (node (node (lf 113809185431687) (lf 15301640259) (lf 113809185431687) (lf 113809185431687)) (lf 837768498751226002) (lf 123709890928845) (lf 3326245)) (node (lf 13745439023113) (lf 1613893) (lf 129757741613220) (lf 3342673)) (node (lf 88253503491431971867082756) (lf 7315497029) (lf 62129856946225) (lf 3539315))) (node (node (node (lf 13221666949) (lf 14362001443) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 1531274456545656852) (lf 141304157634800)) (node (node (lf 7674638256168252850316) (lf 125358553464916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 846777897163571364) (lf 6376087639) (lf 3359023)) (node (lf 12684894357) (lf 1630279) (lf 1108016365720617126) (lf 3277149)) (node (lf 56628003282983) (lf 5436465223) (lf 1153054011731607728) (lf 3473791))) (node (node (node (lf 11208417415) (lf 2064547) (lf 11208417415) (lf 11208417415)) (lf 3288719401) (lf 1108007568553951430) (lf 3514795)) (node (node (lf 29138736029715) (lf 126458870415456) (lf 29138736029715) (lf 29138736029715)) (lf 12685107355) (lf 1585320401457348688) (lf 3178813)) (node (lf 8191210140627843104918) (lf 14027382981) (lf 13429734148749316948012) (lf 3228003)) (node (lf 26940786663433) (lf 62128917192783) (lf 1859795) (lf 9664552976))) (node (node (node (lf 92918464454789) (lf 116560312827956) (lf 92918464454789) (lf 92918464454789)) (lf 97318390276241) (lf 14967070875) (lf 3326231)) (node (node (lf 117110136283269) (lf 16913317990) (lf 117110136283269) (lf 117110136283269)) (lf 12819316894) (lf 106993846205060452603936802) (lf 3342661)) (node (lf 319523) (lf 876635) (lf 7584211023) (lf 3342701)) (node (lf 828759099802173576) (lf 14027432081) (lf 140754200477880) (lf 15435874328))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2064408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876603) (lf 15101206673) (lf 1007707)) (node (node (lf 9731940485) (lf 12080472116) (lf 9731940485) (lf 9731940485)) (lf 1080961229026328744) (lf 53332555767885) (lf 3490073)) (node (node (lf 1677910023) (lf 2064491) (lf 1677910023) (lf 1677910023)) (lf 21475229728) (lf 59930162274341) (lf 3162443)) (node (lf 1466531) (lf 1695939) (lf 110620845065368920025317422) (lf 3342703))) (node (node (node (lf 2483134469) (lf 2064542) (lf 2483134469) (lf 2483134469)) (lf 7315234853) (lf 14430134419) (lf 1153060608667254972)) (node (node (lf 113811198828687) (lf 1925187) (lf 113811198828687) (lf 113811198828687)) (lf 33538661720085) (lf 16980386013) (lf 3375401)) (node (lf 1261025489527685128) (lf 11953940561512599404548) (lf 61029808136231) (lf 3391829)) (node (lf 99517145063557) (lf 14027432133) (lf 13577312605488510795824) (lf 3449251))) (node (node (node (lf 2617319431) (lf 15302156388) (lf 2617319431) (lf 2617319431)) (lf 11879702695) (lf 120960574963860) (lf 3187075)) (node (node (lf 3422740499) (lf 136353669906516) (lf 3422740499) (lf 3422740499)) (lf 3422871575) (lf 123710025162959) (lf 3375413)) (node (lf 990895282853200020) (lf 14430101703) (lf 876643) (lf 3244383)) (node (lf 6912532487) (lf 7449862223) (lf 811091) (lf 9663963152))) (node (node (node (lf 13745036271623) (lf 117659019165736) (lf 13745036271623) (lf 13745036271623)) (lf 26941055115281) (lf 9076798001593970114710) (lf 3227913)) (node (node (lf 46732801155093) (lf 16913268832) (lf 46732801155093) (lf 46732801155093)) (lf 4094074925) (lf 141302345490641) (lf 3408193)) (node (lf 2214797329) (lf 114362498449544) (lf 139104396091597) (lf 3457381)) (node (lf 1333091880732508168) (lf 12396644407632502292496) (lf 16712130775) (lf 1294360)))) (node (node (node (node (lf 1597573) (lf 12080889908) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 1728595) (lf 16980598971)) (node (node (lf 13758472325) (lf 16912908340) (lf 13758472325) (lf 13758472325)) (lf 3959857203) (lf 1567305453124878412) (lf 3178785)) (node (node (lf 5838659591) (lf 16913465464) (lf 5838659591) (lf 5838659591)) (lf 581699) (lf 13134568224772871192612) (lf 3293515)) (node (lf 55528357437477) (lf 1925339) (lf 131407143362735) (lf 3457393))) (node (node (node (lf 10000343173) (lf 12080930868) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 51132995624981) (lf 25636585566)) (node (node (lf 82209907356971112272592904) (lf 16107724912) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1387141674136010772) (lf 16980353229) (lf 3522857)) (node (lf 12550660251) (lf 15369674949) (lf 1612349146650951718) (lf 3359063)) (node (lf 125906229436549) (lf 14832738501) (lf 141303419363537) (lf 3187075))) (node (node (node (lf 4764917767) (lf 1335403) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 1761367) (lf 3260675)) (node (node (lf 12013707411) (lf 126458199326806) (lf 12013707411) (lf 12013707411)) (lf 20804059158) (lf 122609976598687) (lf 3522869)) (node (lf 88521357615255) (lf 14430036103) (lf 1925347) (lf 3375457)) (node (lf 127004935774343) (lf 14027448463) (lf 2056439) (lf 9664225296))) (node (node (node (lf 22541666230281) (lf 11275165736) (lf 22541666230281) (lf 22541666230281)) (lf 7583703081) (lf 8255152219) (lf 3522833)) (node (node (lf 10182981059645083369476) (lf 131956697071716) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 16980091067) (lf 1013431976714698912) (lf 3522881)) (node (lf 1297089471455625232) (lf 647245) (lf 139104127590573) (lf 3424615)) (node (lf 101716168335497) (lf 16174948559) (lf 3080313) (lf 12080021528)))) (node (node (node (node (lf 1335443) (lf 14362591318) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 6107619411) (lf 139105067180253)) (node (node (lf 1216014783430647814) (lf 14362894422) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12550840499) (lf 139103053766869) (lf 3195173)) (node (lf 86871553228934) (lf 1630403) (lf 129757741858980) (lf 3211601)) (node (lf 55528894341157) (lf 6241787981) (lf 1076488969238724782) (lf 3391859))) (node (node (node (lf 11074117765) (lf 1597603) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 1531274456545771540) (lf 141304224751841)) (node (node (lf 6493974569610265067656) (lf 2064579) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103916265447589) (lf 53332690001999) (lf 3260715)) (node (lf 10805797013) (lf 125907840311429) (lf 1108016365720846502) (lf 3490135)) (node (lf 8412526040113556504708) (lf 15906480269) (lf 1153054011731837136) (lf 3383707))) (node (node (node (lf 11208302727) (lf 16643981347) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 1540278906820018198) (lf 3416479)) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 16644513960) (lf 53332690051153) (lf 3473719)) (node (lf 122606218076311) (lf 127007486173319) (lf 62129722662957) (lf 3490145)) (node (lf 1384489) (lf 16040714383) (lf 2056419) (lf 123154966773776))) (node (node (node (lf 92918464454791) (lf 16912810024) (lf 92918464454791) (lf 92918464454791)) (lf 97318524493969) (lf 16846135515) (lf 3277077)) (node (node (lf 12147925125) (lf 15772467302) (lf 12147925125) (lf 12147925125)) (lf 16980091053) (lf 1153045214430625952) (lf 3227973)) (node (lf 15100813457) (lf 745551) (lf 1957999) (lf 3178861)) (node (lf 828759099802173604) (lf 132505178595473) (lf 3080313) (lf 14362001432)))) (node (node (node (node (lf 1409359877) (lf 1294443) (lf 1409359877) (lf 1409359877)) (lf 3288703013) (lf 14430150867) (lf 1153060609606910172)) (node (node (lf 96217938927759) (lf 15302418532) (lf 96217938927759) (lf 96217938927759)) (lf 1482805) (lf 139103322218709) (lf 3211559)) (node (lf 18143619768329) (lf 55531042086981) (lf 1892455) (lf 3162451)) (node (lf 88255274378863047984037892) (lf 5167947789) (lf 62129856716849) (lf 3252619))) (node (node (node (lf 13221798021) (lf 14362632278) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 121510330785989) (lf 141304157634784)) (node (node (lf 7674638256168252850312) (lf 126458065109076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846777897163571348) (lf 6376054863) (lf 3457327)) (node (lf 12684796045) (lf 56630687948871) (lf 9076870067985174806694) (lf 3293533)) (node (lf 2751782919) (lf 6376005711) (lf 1153054011597390000) (lf 3506559))) (node (node (node (lf 13355901063) (lf 98967321215016) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 999917328870719638) (lf 3547567)) (node (node (lf 46730922074131) (lf 15033262176) (lf 46730922074131) (lf 46730922074131)) (lf 12819325083) (lf 1585320401457348640) (lf 3195197)) (node (lf 8191210140627843104910) (lf 13356277897) (lf 13429720636300764741676) (lf 3309923)) (node (lf 26940786647049) (lf 53331750412305) (lf 1859763) (lf 15771762704))) (node (node (node (lf 9731907717) (lf 117659824472116) (lf 9731907717) (lf 9731907717)) (lf 132503030833321) (lf 16846119067) (lf 3375385)) (node (node (lf 954862087049461892) (lf 16107044971) (lf 954862087049461892) (lf 954862087049461892)) (lf 12819218590) (lf 15504023779) (lf 3211591)) (node (lf 417827) (lf 12175328519692063703106) (lf 7584210991) (lf 3211631)) (node (lf 828759099802157192) (lf 132506252353741) (lf 140754200477880) (lf 876568))))) (node (node (node (node (node (lf 1106053) (lf 1294371) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 16174948497) (lf 1007675)) (node (node (lf 11611021453) (lf 15772057652) (lf 11611021453) (lf 11611021453)) (lf 1080961229026328720) (lf 1567305453124927572) (lf 3522841)) (node (node (lf 47830433718279) (lf 2064619) (lf 47830433718279) (lf 47830433718279)) (lf 175925887369248) (lf 1603340847750594628) (lf 3195211)) (node (lf 1859747) (lf 1794255) (lf 132507192058063) (lf 3375473))) (node (node (node (lf 2483200005) (lf 11274616867) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 14698569875) (lf 8255299679)) (node (node (lf 927837190414786694) (lf 1597547) (lf 927837190414786694) (lf 927837190414786694)) (lf 1387141674136125476) (lf 139103053717709) (lf 3408169)) (node (lf 1261025489527668744) (lf 14295867589) (lf 1612349146651181126) (lf 3473749)) (node (lf 125906229469349) (lf 14832771277) (lf 1657386792661942320) (lf 3473785))) (node (node (node (lf 4764803079) (lf 15435874339) (lf 4764803079) (lf 4764803079)) (lf 12819243183) (lf 117112082825364) (lf 3195139)) (node (node (lf 82814444134824463330082835) (lf 16913170516) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 20804157478) (lf 123710025162911) (lf 3391797)) (node (lf 990895282853200012) (lf 15503843527) (lf 1007723) (lf 3293535)) (node (lf 88859811084653856798556166) (lf 14027448519) (lf 811059) (lf 10939924496))) (node (node (node (lf 22541666164743) (lf 123156577386536) (lf 22541666164743) (lf 22541666164743)) (lf 3288702993) (lf 1794139) (lf 3326217)) (node (node (lf 46732801122309) (lf 126459138850916) (lf 46732801122309) (lf 46732801122309)) (lf 1423171021246464044) (lf 123710025113761) (lf 3440961)) (node (lf 53328528744465) (lf 13289160840) (lf 139104396091565) (lf 3539301)) (node (lf 1333091880732491784) (lf 12396716465226540220432) (lf 16577781975) (lf 286744)))) (node (node (node (node (lf 1204359) (lf 1294403) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 5839167571) (lf 16846119099)) (node (node (lf 13758734477) (lf 14227767363) (lf 13758734477) (lf 13758734477)) (lf 3557187603) (lf 123709890978005) (lf 3244321)) (node (lf 10256777027746147745798) (lf 680003) (lf 1603340847750348836) (lf 3342667)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 1080995317913796814) (lf 3482023))) (node (node (node (lf 11074084997) (lf 548899) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 46734814781461) (lf 25636487262)) (node (node (lf 82209907429028706310520840) (lf 16643981379) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 101716973740197) (lf 1826911) (lf 3162411)) (node (lf 14698143899) (lf 14295801989) (lf 13208364209366475784230) (lf 3408215)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 141303419363505) (lf 3219847))) (node (node (node (lf 4765048839) (lf 1925283) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 52232641372183) (lf 3293443)) (node (node (lf 10403111059) (lf 14362173526) (lf 10403111059) (lf 10403111059)) (lf 136901614280873) (lf 1008928926708973774) (lf 3359031)) (node (lf 88521357615247) (lf 15503777927) (lf 2056427) (lf 3408225)) (node (lf 127005338427527) (lf 14966972615) (lf 2023651) (lf 13087408144))) (node (node (node (lf 9739988966106397196292) (lf 15771959336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 62125695639569) (lf 6376087635) (lf 3391763)) (node (node (lf 12147925139) (lf 136354743648356) (lf 12147925139) (lf 12147925139)) (lf 12685058221) (lf 1153045214564941984) (lf 3547567)) (node (lf 10805829777) (lf 630851) (lf 8855504637150434525356) (lf 3457383)) (node (lf 101716705222821) (lf 14027448465) (lf 3080313) (lf 548888)))) (node (node (node (node (lf 1597587) (lf 15033679968) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 5839151123) (lf 141304224653533)) (node (node (lf 87420906365063) (lf 15033172035) (lf 87420906365063) (lf 87420906365063)) (lf 12148170899) (lf 14832853205) (lf 3227941)) (node (lf 117657878806662) (lf 1728707) (lf 125909249589412) (lf 3244369)) (node (lf 55528357404677) (lf 7315529805) (lf 1974385) (lf 3424627))) (node (node (node (lf 13221601413) (lf 14227767331) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 1531270608053633044) (lf 141304224686305)) (node (node (lf 7674566190327676371080) (lf 117661971955796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103916265447573) (lf 6510338135) (lf 3309867)) (node (lf 12684894363) (lf 125908377182341) (lf 1071983720075411622) (lf 3539287)) (node (lf 1368103) (lf 8707854109071898083468) (lf 1153054011731837104) (lf 3408255))) (node (node (node (lf 13355786375) (lf 16644333688) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 16913186902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094124083) (lf 53332690051105) (lf 3506487)) (node (lf 7010483411371519295630) (lf 127008023044231) (lf 62129722466349) (lf 3514795)) (node (lf 26940786663461) (lf 8781650092566125265038) (lf 2056403) (lf 125353990062096))) (node (node (node (lf 9731907719) (lf 12080144436) (lf 9731907719) (lf 9731907719)) (lf 132503030849705) (lf 14967070931) (lf 3211543)) (node (node (lf 14295408773) (lf 131956831289446) (lf 14295408773) (lf 14295408773)) (lf 1135011022429913260) (lf 1859683) (lf 3260741)) (node (lf 1335331) (lf 876623) (lf 7584211047) (lf 3195245)) (node (lf 792726454291169416) (lf 15101206733) (lf 141303956299961) (lf 15033171992)))) (node (node (node (node (lf 2483101701) (lf 1925278) (lf 2483101701) (lf 2483101701)) (lf 4094042157) (lf 14698586323) (lf 1153060609606910140)) (node (node (lf 113810124972175) (lf 15435874371) (lf 113810124972175) (lf 113810124972175)) (lf 33538661834789) (lf 15101305045) (lf 3227943)) (node (lf 18143619751945) (lf 46734412128261) (lf 61029808365639) (lf 3227987)) (node (lf 88255274414894044026257412) (lf 7315628109) (lf 62129722499121) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 15033172003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154436111) (lf 117112149942421) (lf 141304157569248)) (node (node (lf 7674638256168252833928) (lf 14227955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 828761849185206420) (lf 12913153249393756520526) (lf 3178801)) (node (lf 14832279693) (lf 56630687883271) (lf 1925227) (lf 3342685)) (node (lf 6912548903) (lf 7449747535) (lf 1007715) (lf 3539327))) (node (node (node (lf 13356032135) (lf 11274838056) (lf 13356032135) (lf 13356032135)) (lf 3288719377) (lf 1108007568553951382) (lf 3383707)) (node (node (lf 46732801122323) (lf 15772418144) (lf 46732801122323) (lf 46732801122323)) (lf 12550824091) (lf 1585320401457250336) (lf 3326269)) (node (lf 8191210140627843072142) (lf 14027366537) (lf 139104396091621) (lf 3342691)) (node (lf 10920688686960707141640) (lf 62128917192781) (lf 1728691) (lf 131951059927056))) (node (node (node (lf 11342520453) (lf 123157382692916) (lf 11342520453) (lf 11342520453)) (lf 132503030833297) (lf 9224371956933029675162) (lf 3408153)) (node (node (lf 1237015) (lf 16108052592) (lf 1237015) (lf 1237015)) (lf 4094042145) (lf 8634112179769926238370) (lf 3227975)) (node (lf 811043) (lf 1695949) (lf 7449927759) (lf 3244399)) (node (lf 385069) (lf 123709085556881) (lf 16712122552) (lf 1925144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x243e19e84b508a1 0x1d42488c4ab0c45 0x245634089138f4a 0x245e07a81a50585) (w 0x18b248cc40f08a5 0x1741eb491b8b82 0x92c09984c902be 0x1d8a48ec213048e)) (q (w 0x24863c4891f8f62 0xaa2491c3b10121 0x249e145892581ca 0x1b3a494c7b50e59) (w 0x24b633e892b8f6a 0x24be14581210592 0x6e4163493181ca 0x1a4c359819d040e))) (q (q (w 0x190c32486450c96 0x4240904933800a 0x24de2bb862a926b 0xb2249cc9290cf9) (w 0x1b5c49dc62d0b86 0x1cd432b865b0f72 0x1724229493d8e62 0xec0788018927f)) (q (w 0x11124a0c443088a 0x251630e89438bae 0x1eca4a3c28b0591 0x174423149498f6a) (w 0x13141a2845d88ba 0x252e197844688c7 0x16fc318494d81f6 0x197c3d9862e8c63)))) (q (q (q (w 0x231c2af88ba929f 0xb3c2ff49519186 0x25562e6861c92a7 0x1e7a4abc4f90a4d) (w 0x17bc4acc7b30f6a 0x195c3d185f092b7 0x1c8a4afc75112bb 0x258e39689618f6a)) (q (w 0x1b92318c6310a4d 0x1ebc38349658f62 0x25a63da874c92cf 0x25b626f896b8f66) (w 0x1e4e32f87930b95 0x25be32f87b30c59 0x1cca4b8c34d00c1 0x1c924b9c76f0f1e))) (q (q (w 0x25de3a789758f62 0x1cb24bcc55f0a25 0x25f6228897b92d2 0x14e24a7c94f0e99) (w 0x1d5c3aa497f8696 0x137c4c0c6eb0eab 0x25964b286c69307 0x261632a86c70555)) (q (w 0xaaa4c3c34b08c1 0x2626394865b0d96 0x18a24c5c4c708bd 0x196c3de498d8b82) (w 0x26461938442931f 0x264e32a87a10be1 0x265e21b89958e4a 0x6840d388eb0435))))) (q (q (q (q (w 0xd3422e49998302 0x267616786009337 0x1b9a4cfc7b50dc5 0x2686182895d92ba) (w 0x1a2a4d1c40306d1 0x1b8c182468b8f5e 0x18ac4d2c7b30cbe 0x26a649586e2934f)) (q (w 0xaf24d5c305058e 0x264c36349ad8ba6 0xb1a4c9c28b0556 0xc9c225423f847e) (w 0x26c61da8622935f 0x13d24d9c6cf058d 0xa2c15549b58806 0x26e63da8786936f))) (q (q (w 0x18924ddc5c30c55 0x1ec43c449bd8abe 0x1adc3a4870c937f 0xaf24e0c20706fa) (w 0xd3400c49c3852e 0x81c32986b8938b 0x1b1c3d887a08d73 0x272620e8444938f)) (q (w 0x142a4e5c91b08a1 0xbcc31049cd8b8e 0x27462bb862e939f 0xe3a4e9c4ab0889) (w 0xda24eac4970952 0x19ea4ebc367074a 0x1ec4363467b8ca6 0x215c458801893b3)))) (q (q (q (w 0x276e2b286249163 0x1d5c36549dd895a 0x262421b49df8e52 0x1c9a4f1c28b13c3) (w 0x10dc4f2c7650f1e 0xd3423049e78a16 0x267e4cf87b293d3 0x1ca24d2c9a50c5d)) (q (w 0x277c21b47298eae 0x17ee16785fa93d7 0x18824e2c3151389 0x60c0fc49ed89d2) (w 0x154431249ef8302 0x1e8e3d287a293e3 0x25d43d049f38dce 0x27de3da876893eb))) (q (q (w 0x16d24fcc6050c59 0x170c31649fb8abe 0x27fe305847e93fb 0x10da500c4a109d5) (w 0x1adc1034a038b92 0x26e64dc87b28d6f 0x7ea502c62f0b4e 0x19643d34a07839a)) (q (w 0x273a32cc78d0bda 0x5c43f24a09894a 0x11cc1d6838e9417 0x283627984f5079e) (w 0x4c6213813108fd 0x16f2507c5750c5d 0x1882508c56704fa 0x246c2294a138b9a)))))) (q (q (q (q (q (w 0x20244088018942b 0x285e4d483029023 0xc0a4a0c9d51281 0x1b1c32a89d58dca) (w 0xa2c50dc2a91433 0x287e23a85e0943b 0x12a419380f70895 0x107c210838f0032)) (q (w 0x12a44d749419282 0x234c13689aa9443 0xa2c46b8a238c66 0xf64031836a944b) (w 0x286650c82a6944f 0xb1a4d9c65f1365 0x1ec43534a17942e 0x1aa43d286e69453))) (q (q (w 0xf3c23d84ce9457 0x145a516c15f02ae 0x183c2f04a2f865a 0x28c625b84508c1f) (w 0xaa2519c65f0e5a 0x5843f24a358b92 0x1ee439a89ca946f 0x1b4c36b86570cb6)) (q (w 0x1cc24e5c4b7058e 0x28e63dc87318f4a 0x17243168a3b88a2 0x272e25b89cb0b86) (w 0x1b4a51ec16f02bd 0xb1c369c7b90f4a 0x1e743244a3f8c5a 0x290e00286b31483)))) (q (q (q (w 0x144c28b82310ae1 0x8ac11881fc948b 0xbc410d4a478ae2 0x292e3d286a89493) (w 0x1c22524c2eb1491 0x29061be80051482 0x1b3a526c02b03c5 0xa2c153496992d2)) (q (w 0x29463ce8708949f 0x11fa529ca330e45 0x4bc23f4a558932 0x29560978a5494af) (w 0x145252cc56b0a25 0x171c1634a5b8ad6 0x297e14582c694bb 0x298617682f50435))) (q (q (w 0xbe2531c1910a15 0xb760af815905ba 0x141a328c6530ca1 0x1c943b184330b8a) (w 0x1d5426d46538caa 0x29963ab87348ec7 0x1f41b54a678dae 0x29ae07789c294d3)) (q (w 0x272a536c9170032 0x6440f04a6f8676 0x29be0db8a6e94e3 0x1782539c34b0fea) (w 0x133c23b8a758c16 0x29de2f185f888ef 0x143a53cc1890555 0x26041814a7b8322))))) (q (q (q (q (w 0x25f426e4a7d89ba 0x29fe207845092fb 0x2a0632f86cf14bd 0x2a0e2dd822b0b69) (w 0xc12542c97b09b9 0x2a0c2b94a8784da 0x7ac0e84a838b6a 0x299c1654a89848a)) (q (w 0x1a1e32e86869517 0x137a546c34b116d 0x5a41824a8f87c6 0x2a4e32480049523) (w 0x294c21a4a958c96 0x28a43924a53881e 0x2a5e2e484349453 0x1b1e36387250556))) (q (q (w 0x219254cc169150d 0x2a1e0b489cb150e 0x48254dc4230c1d 0x36421d4a9d81fe) (w 0x244e48986a8953f 0x1b62356c65d0d59 0x2a8616386d98cba 0x26da551c1cb0435)) (q (w 0x19743664aa581ca 0x1b3652182068cbb 0xdf2521c6b3040d 0xba410d4aa78e12) (w 0x1e3c3c642ef85de 0x16a4554c7530f1b 0x17641604aab89c2 0x29c2557c9cf155b)))) (q (q (q (w 0x5bc05f4ab184da 0x2ad648f86a69567 0xaaa55bc22d0579 0x35414d4ab981ca) (w 0x2aee4fe82c681ab 0x2af632f86cf0f66 0x2afe0b484df0e9a 0x1452560c6e70609)) (q (w 0x24b40934ac38ada 0x492562c0e514be 0x19fa563c2cd125a 0x190c0024ac992ea) (w 0xb3c5364acb8c8a 0x1954392843494db 0x196c36b82cc959b 0x196e08484550e6a))) (q (q (w 0x29cc20781b70676 0x1b12567c34b11ae 0x1e3c3554ad19252 0x1152569c6830d57) (w 0x103c08489351272 0x1cd44c7862895ab 0x137c2e18a31077e 0xdf40c884b51572)) (q (w 0x192c3788709064a 0x1432186490c8a 0x10dc033806b0206 0x1c8c3a681270242) (w 0x394207867d0d8a 0x263e241848502d2 0x115256bc40f1461 0x2b240904ad99516))))))) (q (q (q (q (q (q (w 0x5f455c4adb886a 0x178c4a94add82f2 0x2b86082812495bf 0x7c322866100e1) (w 0x195410386c70d5e 0xb8c172827104c2 0x285c4d586d1020a 0x28941638ac51262)) (q (w 0x20ec46788d30516 0x18cc0db833b14a6 0x23f232ac0e502d2 0xc94352898f1562) (w 0x1432186450de2 0x40c08386c515ba 0x84242830b0242 0x10dc0b4867d024e))) (q (q (w 0x1b1e20780e50e46 0xf8c1ee88fd06f9 0x198438486c700e2 0x190c32486450c96) (w 0x41c010830b000a 0x2b7421b84df0206 0x1c8c3a68121024e 0x1cb432f867d0d8a)) (q (w 0xcec20784b71462 0x3940b48633036e 0x190e32a8483090a 0x2a94325801f1525) (w 0x197c10386c50d66 0x41417182e504c2 0x285c4d586cf0202 0xa2c1638ac51262)))) (q (q (q (w 0x19263d286808c8b 0x1956090864b8dce 0x19144694681860a 0x190c449883b119e) (w 0x190e0b48633036e 0x6dc19d89cb10f9 0x1ace25b897c8c8b 0x1b4363c18903bd)) (q (w 0x5bc09a87d30582 0x3fc40a815f02c2 0x11dc36786a9059a 0xd1c144865f0cae) (w 0x93c12686e30dce 0x744543826d1446 0x234c1798a6d10ca 0x5a4321864514de))) (q (q (w 0x178c19d83150c66 0x17c0db818309a6 0x29cc1a58acf0a62 0x14c60c18a8888ef) (w 0x11de2f184770bf1 0x2a32321c28b0595 0x11dc0db833b1396 0x19164e588d088ef)) (q (w 0x250232bc59d09bd 0xc541a583470c8a 0x17c0db81830676 0xcdc28b447788ee) (w 0x197e25b84dc8c8b 0x512354c0e1024d 0x1eb434447098256 0x115c4bd84de8d13))))) (q (q (q (q (w 0x25ee19b844a9283 0x197a4bec4b710c9 0x2604270465f8e9a 0x263e14482be9303) (w 0x1b3c4e5c7b50d49 0x16ea511cab10d9f 0x107422f4a258c66 0xdf44b3874294db)) (q (w 0x29be135830692cf 0x26e631489b90b45 0x29ce18289a90599 0x112a543c4c709d9) (w 0x1ab40f04a898636 0x2a4e20e8446951b 0x1422562c7b50ec1 0x2b8e1558acf8b8e))) (q (q (w 0x187c2ec82290575 0x27405e4ae58456 0x2ba62bb862895cf 0x1ee2562cac50f65) (w 0x13f429c4aeb8f4a 0x131422d4aed8bc6 0x108c260845a95df 0x1cb64e5872c95e3)) (q (w 0x258e48c89630869 0xb0a379c7af0de5 0xf442c94af38312 0x15fc2c089c095eb) (w 0x2be62e2852a95ef 0x1db42d187a50f15 0x1e943dc862a8f17 0x1e2c2944afb8eda)))) (q (q (q (w 0x248649085a28f17 0x171c3ab87710a55 0x15dc29347358e6a 0x2bfe2bb85a295fb) (w 0x2b62580c5bf0a4d 0x13d239ac4550e6a 0x141a581c4a107ee 0x2bac3b649e593ca)) (q (w 0x1ece4b087b295d7 0x13d23b7c78f0edd 0x124c27749618946 0x272c3b44b058982) (w 0x1d963c787648ed3 0x18024e5c5e30bfd 0x176415e4b078c72 0x2be657c84549613))) (q (q (w 0x14aa585c9290f3d 0x2c2c2294b0d8676 0x1882587c40f0bd6 0x15d42994b11894a) (w 0x2bce06c8af29627 0x27d62f589f50869 0x157c30f4b15881e 0x230c2bb88bc962f)) (q (w 0x2c6e02b85389633 0xaea58ecb0b0bd5 0x177415f4b1f8bba 0x2c8e2f3853c9643) (w 0x12592c4030b75 0x130422e46518ca2 0x2ca63c485a0964f 0xafa595c0970179)))))) (q (q (q (q (q (w 0x13e42944b2d835a 0x2cc63cf85ea965f 0x10d42d189bf0e49 0x26fe1a783688e4b) (w 0x1f7a55bcab7057d 0x1bb2599c26d04d6 0xd40a546ed8dde 0x2cde27c852a966b)) (q (w 0xf5a59cc2290509 0xcb40d84b3b813e 0x18ba59ec2bf088e 0x1e943b64b3f95d6) (w 0x2d0624e84448edb 0x2c4a5a1c4af09dd 0xf1c1b54b138676 0x2d1e27e8532968b))) (q (q (w 0xd824b1c40f12c5 0x294437a4b498636 0x6c2528c32506fa 0x248a01ac035045e) (w 0x60401a422f806e 0xa6e0c2829a806b 0x163a2cac54b0b29 0xc541ac458f8a96)) (q (w 0x16462a5859086b3 0xce227fc31909fd 0x60c0e843398626 0x74e0c181d283a3) (w 0x15ba2c9c54b0b25 0x15242b8456f8a92 0x15ce2a485728ae3 0x6ba0d8c1810361)))) (q (q (q (w 0x6040d941af8302 0x6d60c081b48367 0x352491c5e50bf1 0x17942ff40d585be) (w 0x2bd62a58af49697 0x156a2aec5410ab9 0x15042ac455b8a82 0x71e0bd81c68ab3)) (q (w 0xc9220dc30f0835 0xc341a043258616 0xd0e18683428683 0xc8a0cdc1790335) (w 0x150c2c243238616 0x13ee2a284fa8b0b 0x67a0cec1790339 0x1e4503419f82f2))) (q (q (w 0x2b961788ae4940f 0x291a506c3131419 0x150c57b4a478a92 0x2476124891c95ef) (w 0x12499c1791265 0x191c002464f8c9e 0x1632680048c8f 0x31a326c66f018d)) (q (w 0x1abc10340c78ce2 0x19c635882068cdf 0x90a103c6b5040d 0x1af412146af8d76) (w 0x1ac6382837c8487 0xdf235ac70706f9 0x1c341be46bb8e16 0xdf6387837c8d7b))))) (q (q (q (q (w 0x106a1d1c7110745 0x1c8420d47058e3e 0x106e38e841a8e0f 0x13ea385c75b09f5) (w 0x1d7427d470d8ebe 0x1c3e3ca85ca89f7 0x172a388c7970b95 0x1e642e5471d8f36)) (q (w 0x1abe3da86ae8b97 0x1c3a326c7b10c99 0x1e3c121470f8f62 0x1c463d287108487) (w 0x19b2342c7570d09 0x1bbc063466d8dde 0x1bbe3d68740818f 0x1ac2337c7ad0cdd))) (q (q (w 0x1eb420d46b18f5a 0x1a563d786948837 0x1dda36ec7af0db9 0x1ebc323471f8f5e) (w 0x19c63d786708c8f 0x199235ac7af0d69 0x1e7434b46658f3a 0x1a7e3ce869e8d2f)) (q (w 0x1bfa37ac79d0de9 0x1e7438246ff8f3a 0x1c2e3ce870a8e0b 0x1237bc7810ded) (w 0x1e0410340058f02 0x1aee3c086ba840f 0x1c0237cc7490df1 0x1d2438c47018e92)))) (q (q (q (w 0x1c863a4873c8e33 0x193a39ec7490e8d 0x1d2435e464f8e92 0x19ae370866a8d7b) (w 0x1a8a34dc6e10d35 0x1b8433346a38dc2 0x1b7e37086de8ccf 0x62361c6e10d85)) (q (w 0xe1400c46e19152 0xc5e18b8018870b 0x62189c3130031 0x229c00c47419062) (w 0xc2618480188e8f 0x6218ac3150031 0xe0400c43198632 0xe2e1c580188703))) (q (q (w 0x623a4c8610031 0x224400c4757913a 0x1d7645a80188eb7 0x623afc8ad0031) (w 0x228400c4777912a 0x1e3e3f880188f03 0x623cac8990031 0x1f3c00c479790f2)) (q (w 0x5e00b838e8033 0xe3a3ccc835071d 0x4c1c7400d801a 0xe3e42787988027) (w 0x13fa370c84f0dc1 0x61406a44ff830e 0x5de0bb874081ab 0xc223a0c84d0e8d)))))))) (q (q (q (q (q (q (q (w 0x61c18c43099066 0x1c360bf870c8633 0x1c2a27dc17f09f5 0x20a43a4470b82fe) (w 0x1d2642287568e8f 0x1d723abc8390eb5 0x214c3af475b90b6 0x1d7e41e87768ebb)) (q (w 0x1e3a3bbc8490f01 0x21043ca47818fd2 0x1e5641687968f1f 0x247200cc7c70031) (w 0x6445714797801e 0x1e6e4ae83068f33 0x1e760c889cd054d 0x112c210832f062d))) (q (q (w 0x1b323d2c49d088a 0x63c3d6c28f051a 0x1e723d7c2ad0552 0x22c23cec9d9123e) (w 0x240c0068013002e 0x100c198836a8f63 0x1f1e36c82c88f6b 0x8cc31047cf8f7e)) (q (w 0xebc2eb87f18ade 0x12744a284450896 0x7e411481b49063 0xaa241ac1cd140e) (w 0xa2c430c5ed138e 0x224614b82be90f3 0x27cc1814895834e 0x15dc44148998bde)))) (q (q (q (w 0x9c44d0489d9112 0x229e0d282be9143 0x13aa3f8c7f10c39 0x24f448c48a987e2) (w 0x22d624084dc915b 0x247604483fb017d 0x180c29e85750c55 0xe415d49458baa)) (q (w 0x27363788322938f 0x52a4f9c6ed0609 0x10445204ae3806a 0x8c42b74b4d8826) (w 0x188415d83b3169f 0x2d462e685d30c3e 0x27644ba8a030551 0x6ec0e086cc96a7))) (q (q (w 0x1eac3768a988383 0x40454a46cd8bea 0x2d5636688c49533 0x13e42bb81bf0a51) (w 0x2d6625989f896af 0x2d6e1ed83df06f9 0x188a5aec0ef0ead 0xb042b78b5f8bb2)) (q (w 0x52c01a80870112 0x2d8e2a985a096c3 0x18ba5b2c5d708c1 0x6fc5974b678b3a) (w 0x19bc36d82e696d3 0x15042a185a296d7 0x5ec0bc81e096db 0x132c2118a5496df))))) (q (q (q (q (w 0x44406b4a558c16 0x3bc0958297084a 0x1af43bc855c96e3 0x374082865096e7) (w 0x2dd6093812501c6 0x2dde08080dd0241 0x2de603580670ca1 0xdf25bacb7716ea)) (q (w 0x138426f84850972 0x2df65ba8b7b96b6 0x13725bfcaad0c45 0x12cc5ac896b92d6) (w 0x15ec1be4b818906 0x2e0e2d485a70aa6 0x2df45ad87530f1a 0x4041644b8596ea))) (q (q (w 0x6e435c86510522 0x7940c9818d037a 0xa4c1644b8783ce 0x2e1a5c5c1011713) (w 0x1aac5bccb8b16f2 0x1924495875116f6 0x2e045c2867d0d06 0x17d435587a696f7)) (q (w 0x2db25c2c85516de 0x10da32cc9010cb2 0x2e364ba8b8781b2 0x10ca54ec1631539) (w 0x12cc26e4b8f8906 0x12044f84b918906 0x2e4e27085a913e3 0x10d25cac3b30add)))) (q (q (q (w 0x1d344ba89491236 0xb225cbc4dd0e9e 0x2bcc2854b998b92 0xc2c188889b086e) (w 0x2e445ad4af3861e 0x75416a8af316ea 0x1e3432081691726 0x1a1c4ba891f0eaa)) (q (w 0x1eac3d087a90f4e 0x134c2fa8b850cb2 0x2dea2facb550b2e 0x23bc457890110aa) (w 0x1834310465982d2 0x2d542fa865895e7 0x2d8411a822e8beb 0x3e4311814b0892))) (q (q (w 0x165c0ea85d90956 0xb0232cc41d02c6 0x12ac07c814b006a 0x19660b181d50cb2) (w 0x2d5625580f916c1 0x2de45ac8b5b1705 0x19645aa87d296f3 0x165c0ea816302ce)) (q (w 0x19d600286748cb3 0x12ac5aac0f90889 0xc8a5c9c41d1707 0x2e6e28385090326) (w 0x2e7635887390915 0xc225cfc1bf0a55 0xc125d0c0f301f6 0x17cc3d586ed0cb2)))))) (q (q (q (q (q (w 0xd241b146598bea 0x12bc07f893a9747 0x26425d2c45b08c2 0x132c3d84ba7894e) (w 0x2e4c46a4ba9899a 0x2bf22fac6590bea 0xbcc2fa465989f2 0x2eae2e182c68beb)) (q (w 0x2fa5d6c0ff08bd 0x2caa5d7c08500fa 0xf7c2704b2b80ee 0x5fc28488429763) (w 0x9b42fa4bb382f2 0x2a660828a988beb 0x266a5dac5770b41 0x252449d499b8226))) (q (q (w 0x1d643a686d91277 0x1eac3768a90976f 0x3642224bb98be6 0x2ef620e8b549777) (w 0x1c3a4f4c11313d1 0x177c2224bbf8522 0x2ebc59588b09783 0x2f1616a82c29787)) (q (w 0x22c25e3c18901b2 0x24325e4c1110226 0x18aa2fac5f50d9a 0xc2c21946cd847a) (w 0x8f43174bcb861e 0x5ec0258aca979b 0x374282812503c6 0x10d4219806d01c6)))) (q (q (q (w 0x1ac438c841107ce 0xef42ad87750ef2 0x2f2c27084dd072e 0x1a1c11081690a82) (w 0x1e844ba87ab0d5a 0x14162f987a90eaa 0x2f3e2a385430c55 0x1eac3438b750e35)) (q (w 0x2f4413583e697a3 0x49402581e297a3 0x2f4e356868700ce 0x2ecc4ba8bcb17a1) (w 0x1414329831d123e 0x138426e83bd0f42 0x1ea43aa85f502d2 0x1dd42ad45058be6))) (q (q (w 0x8841cb8bd18d62 0x15045e84bd58a82 0x1b325ebc22117a3 0x18a25ecc23b1756) (w 0x2f6e2df84f90b0a 0x1c4e1f386b10e25 0x1bcc35a83111735 0x116a5eec3e70e2a)) (q (w 0x156a5efc5e70696 0xa441634be18442 0x142c33781d717c7 0x20bc18583110eea) (w 0x1b642a08bd10ab6 0x2f963d0891f0f56 0xa419186510df5 0x64c52043238616))))) (q (q (q (q (w 0x141c28785450622 0x4145f28bb30646 0x12cc06187a1123e 0x9741f08127024a) (w 0x2e6a12ec06d04ca 0x1c7c5f08bdd0a8a 0x9961f387150de6 0x143c2e381d7058d)) (q (w 0xe4c1cb86f38a0e 0x247c3d586d904ca 0x12cc12e85f30f42 0xef42f987ab0d0e) (w 0x137427085050bea 0x17cc3d4875502d2 0x14162a2850884bb 0x14aa37dc5850c55))) (q (q (w 0x1b0c1be471f8b8e 0x290611d82cc8d87 0x1372076c67501d9 0x134295467582d2) (w 0x8f411d8b2e9767 0x1ac071812697bb 0x2fa63b287a697cf 0x2fae27c85f10a12)) (q (w 0x10d421d831d1699 0xf142934bed9796 0x12c5d94bef8782 0x2fc634387aa9767) (w 0xf9a5f9c4f90a0d 0x143a5fac37506e2 0x122a5fbc399073e 0x1aec54a873b01ba)))) (q (q (q (w 0xbcc5e2448b954e 0x2e6c218850697f3 0x2fee1cf8bd69737 0x151435a877d0df5) (w 0x2fdc2848beb0b7e 0x1e7c4a487a1123e 0xb544c74bfd8be6 0x75c09382c701b2)) (q (w 0x2fec5fe818903ba 0x17d40ea84690972 0x1eac34386d904ba 0x263e12d81690be6) (w 0x2ffe2a385430c51 0x2f14600c2e10605 0x6240ee812701b2 0x1eac34386ed03aa))) (q (q (w 0x2fea601c5f302d2 0x16fc3164c0596b2 0x1e8448f8c050a12 0x30162f9879f1292) (w 0x3014603c3bf0c5d 0x300c2f9879f1292 0x17d44c78c0389be 0x17cc3d4875504ba)) (q (w 0x13e45cd425d82d2 0x1bd4303862b0b0a 0x1ad455389c10efa 0x2e6e303862c931f) (w 0xdbc1bc8be50a0d 0x9741b9830b0622 0x1e8448f825b04c6 0x141a12ec5f50be6))))))) (q (q (q (q (q (q (w 0x2fc42f94be5873e 0x30261a58532980b 0x18a2605c4f91765 0x303625c84df077e) (w 0xc4a282c5410a09 0x10b43c94c0f807a 0x76c0df812709f6 0xa4418182c705b2)) (q (w 0x10b6131825b0d6e 0x10b2570c06715c1 0x2f9c5bb8ae10c9e 0x1e7c37686d90d0e) (w 0x2e4c45d85f10f56 0x23c444d884311d2 0x78a216c25d02d2 0x2e4c4784c11804e))) (q (q (w 0x67c5e94c139176 0x1adc521864f0d2e 0xb640df86fa8d2f 0x1e141488303058e) (w 0x2f9c5bb8b750d2e 0x137427083bd1826 0x1b6434389490eaa 0x1eac3cf87a90dda)) (q (w 0x5a412d82630be6 0x226c42188e9053a 0x5c00987488d2f 0x10b434b46fb801a) (w 0x79a12ec5f504ba 0x261a216c19300d6 0x9744d04697883a 0x2dde602812084bb)))) (q (q (q (w 0x2b4e0938ad303cd 0x2f4e1b283b10671 0x2f1e0938bc703cd 0x2f1212ec16904b9) (w 0x6046074ae395c6 0x303e4f987aa980b 0x3fc609c4af08b9 0x1a1c3568bc6982b)) (q (w 0x2a5438b4bc783aa 0x1b45f683e701ba 0x194a38bcbcb00ce 0xb9a329c393072e) (w 0x80438a879b0dba 0x1b438b83e7040a 0x816170879a8403 0x2f9c14e8201178e))) (q (q (w 0x13741de86530d0e 0x1ea44ba875509c2 0x17cc5c287ab0f42 0xcec60942018bea) (w 0x1b7625c862c87cf 0x1e9a38bc6070c55 0xf5a5c2c5f10ede 0x27c1fa858706a2)) (q (w 0x5c18a4bc7899a 0x305e00687489827 0x306612d82630d6d 0x17cc3d487551805) (w 0x7744c781269807 0x1eac3438bd717fa 0x1e7c4a487a1123e 0x263e131825b0be6))))) (q (q (q (q (w 0x2fdc0c480f917f1 0x11a425c898e97af 0x2f5c4c7c3051806 0x224c41d81d511ae) (w 0x247c3d586ed119e 0x1bca5ebc5f30f42 0x9ac5ea82650726 0x13841de84b31342)) (q (w 0x17d42148bd709ba 0x247c3d586d91126 0x17cc3d487550f42 0x263a132c25d1196) (w 0x233c449883b090a 0x1bce2f987ab0dda 0x194c13583bd0e25 0x1bcc10084dd09c2))) (q (q (w 0x17d413288b71722 0x1d543d088cf1126 0x97446585f30f52 0x97625588d68403) (w 0x5c00680130ebd 0x5a4100426591a2 0x1bce0b78bc28403 0x2f0e411898f96e2)) (q (w 0x28ae1828a2b03c9 0x2cf24b5c96b0c59 0x253414b80f3156e 0x11740898822956f) (w 0xb5455b88b1069a 0x10744a68857095e 0x2cf63df862c956f 0xc0a5eacb9b1381)))) (q (q (q (w 0x2daa5ebc6490dce 0x96c131862d0c0e 0x192c0934bf98606 0x12b424c87b08c97) (w 0x1f842038bc297fb 0x188a5e1c25904d6 0x101c4c74c038c1a 0x263e12c826b0fc2)) (q (w 0x2dd432486e7060a 0x240442a848506fa 0x194c1be4c1b915e 0x19243aa8b7509c2) (w 0xc1437286e70dd6 0x2adc4628c1b131e 0x75425c84b31046 0x263e457890110aa))) (q (q (w 0xdf255bcbc31211 0x1d545ba84df077e 0x269437386eb0c92 0x21542428ab7060a) (w 0x23145c088af1202 0xc1255bc90d1726 0x1d34376894917f2 0x263c55b84dd0eb2)) (q (w 0x23bc4808855053a 0x80446a85f51212 0x17d659f8b688403 0x263e5e48ba908b9) (w 0x1b8c49dc92b1275 0x1a1c0924ab7860a 0x2f0e3b481e49727 0x6fc2858ab503c5)))))) (q (q (q (q (q (w 0xf0c2954ab589f2 0x2fe60df84f916d2 0x86a5efc41d17bd 0x183429c853304a2) (w 0x189431085670baa 0x30762c387b09837 0x1ec260fc34b06d1 0x2ea610c3ed07f2)) (q (w 0x27743d84c23810a 0x2c364fb8b0c984b 0x187a100c1690401 0xef426e4c278c1a) (w 0x2dd44968b8a9853 0x30ae553837d152a 0xc12616c5890a75 0x159c30f464b8c96))) (q (q (w 0x3012524c21b1492 0x1b643b94c2f8026 0x1af2619c2c71863 0xb3261ac4b90966) (w 0x12cc553492d925a 0xe446154c378972 0x2e3e2088b8e9857 0x305a4d9c9b30d49)) (q (w 0x2aea60bc8eb0026 0x1efc3174abb9292 0x18cc17989dc9873 0x6fc5e1852a9877) (w 0x27cc3ac4bc389f2 0x13824f9c26d09be 0xaea61ec48507c2 0x14e261fc1850302)))) (q (q (q (w 0x304a620c4650bb6 0x2092609c345069a 0x10745d24c438c66 0x206c5be834b1026) (w 0x19243aa8b5716b2 0x1bac49589f71292 0x9b418286e30dce 0x20642f28c431042)) (q (w 0x2e96403881d101e 0x310e16080350281 0x23fc00b80130eb9 0x2e965d28200988b) (w 0x311e371892b0591 0x169a624c0f30629 0x10744a64c4b96b6 0x313e195836a989b))) (q (q (w 0xd2c22e4c5187f6 0xd14266845a98a7 0x315e03b836898ab 0xfbc1b44c59869a) (w 0x12b4006834518b7 0xbcc03e80f516c2 0x275c19c836698bb 0xc9c1c7831298bf)) (q (w 0x132c08880f9088e 0x3154626845b08c2 0x125c1c74c61883a 0x111c4e48327062a) (w 0x31546268c6101f2 0x27a42f28b71083a 0xe3a630c5e5083a 0xc6418a818514ea))))) (q (q (q (q (w 0x101c03e836898c7 0x14cc12881d098cb 0x31943f14c678a72 0xbbc0a04c658eb6) (w 0x5bc5d7812f04f2 0x19245604c69801a 0x2c4838c689583 0xdac01b803b0656)) (q (w 0x1d6c3f1840700fa 0x18fc5b88c65068a 0x9b45bd4c6589a6 0xc243a0875d18d3) (w 0x5de3ab874902ee 0x1f440b78a5518b9 0x2edc26f4c6b9182 0x116c23084af01fe))) (q (q (w 0x31be17982c098db 0xf401d8c6d0bbe 0x1f41b4836707b2 0x1f6c5998b7a98db) (w 0x1f143ef87d70f9a 0x3142636cc6d0f9b 0x31a447f4c5180fa 0x317429f884b114a)) (q (w 0x212e0ea816f14aa 0x31444258a55182d 0x31ac63683450f9a 0x18cc5b881d502ee) (w 0x5de63085e518ca 0x1f44009807713ad 0x101c1b4484b9182 0x1f8c632c07718bb)))) (q (q (q (w 0x1dc3e64c698c66 0x13344258c6918be 0x44c4f4845d0846 0x5dc2f28007069a) (w 0x5de1008ba518c2 0x13fa3e6c3c906d1 0x20c62f44ff8a9a 0xda401883609097)) (q (w 0x31ae19c836098d3 0x118425780ff156d 0x6fc5154c6d88b6 0x32639c8bd18e3) (w 0x9ac6368423120e 0x212c63483ed07f2 0x23ea636c0a903aa 0xc143718abd037e))) (q (q (w 0x12bc29c8c7584d6 0x317c22e85db00aa 0x31b4003811313d2 0x31de5e188fa98db) (w 0x210c44d8c2b182d 0x10942118c7711d2 0x2b845f380ff08be 0xc143738649024a)) (q (w 0x31cc25784b90966 0xd14036826b18ea 0x18cc636833b0696 0x305426f4c178bca) (w 0x1bac3248755024a 0x31a41ec83050dce 0x27ca425c1d51096 0x31c447b49f387c6))))))))) (q (q (q (q (q (q (q (q (w 0x154257853913e6 0x27a462f845d0bb6 0x2a442580070226 0x2dea054c26b00da) (w 0x23dc44f88f3108e 0x2df4476484b9786 0x212c47488431136 0x1b9c37586490eaa)) (q (w 0xd2c63983051702 0x305c13580a90676 0x5dc0368ba518c2 0x111a054c2010bca) (w 0x25dc21a417781e6 0x271c15e484b89ba 0x271e029836292ef 0x1f419583fb06c5))) (q (q (w 0x30dc37f834093e7 0x30c41664b7b8972 0x179405485f896fb 0x109418b4ba58402) (w 0x305619c83629787 0x2ea5d2c1691749 0x2d260bc279013a 0x2e9446b4c2b812e)) (q (w 0x188415b844498c3 0x18042e685d118db 0x9645604c718bf2 0x162c1be8a2516ea) (w 0x99410d83b907da 0x1894306860b0ace 0x120c61d82f3139e 0x120463888b7090a)))) (q (q (q (w 0x224c41d883d11a2 0x2dd63198169119e 0x31c2639c33b06d1 0x2922638c6330956) (w 0x126414a82650b16 0x234455782c10c2a 0x29261798565107a 0x29240778b2b0ebd)) (q (w 0x101c0b78baf0362 0x101c2de8a250ace 0x75412c826b0fa6 0x80463088150c66) (w 0x194c61b4a49974a 0x2b8426e84e1152a 0x19243aa8b8b17ce 0x1b9437386eb1256))) (q (q (w 0x22dc52483050dc6 0x20ec1008b7518e2 0x5a446588cf1126 0x2de2100cc61174a) (w 0x24ac4a48a4b0f1a 0xc1437186e70dd2 0x20ec10088d304da 0x5a446588cf1126)) (q (w 0xf2c2c94201974a 0x2dd65ee83049493 0x1c3a5bccbcb111d 0x2fbc26f4c6188de) (w 0x31c6027834097df 0x7da614cc2909c1 0x70c1634c7580c6 0x2a640e282ca98ef))))) (q (q (q (q (w 0x31e635b8a430c9e 0x31ee1df83bb0a4d 0x99c1834bef97de 0x66e112819a98fb) (w 0x10ea4cac9951795 0x13725e5c32101c6 0x1d543d4495f92be 0x320619681b098ff)) (q (w 0x1324641c3eb09e5 0x56412980a6990b 0x1c3c3db40a782b6 0x94e31a85fc82b7) (w 0xbee17d821305f9 0xd6209fc13f016d 0x138c4f642fd879e 0x321e31b861c93db))) (q (q (w 0x1872644c49d0895 0x1e342d04c8b8abe 0x323e01e81b0991b 0x2c6a648c78d0b4d) (w 0x158428d4b1b80aa 0x1d3449484529927 0x325e2e08452992b 0x141a64acc9509b9)) (q (w 0x18cc2fe4c998aa2 0x326e1f185a88bfb 0x2aae13883e31555 0x145a640c32f1901) (w 0x1bc41924c9d9642 0x181c4e046f19596 0x18bc31683c30afa 0x327e494894908a2)))) (q (q (q (w 0x32862b181ab0a29 0x11de29984770a69 0x144a651c4fd0a29 0x10742304ca589fa) (w 0x32a60778746994f 0x11da640cc810895 0x18a2655c5e309fa 0x25cc2934cad8af6)) (q (w 0x15446464caf88ae 0x157c4aa85fc991b 0x25ce4b9852a9963 0x110a659c34b06c1) (w 0xcb42214cb5883a 0x32e624e8624996f 0x10da65dc4030b79 0x3d459649e593ca))) (q (q (w 0x32f627c8508965b 0x118a654c0f51951 0x126c00983eb138e 0x271e1a6848f0882) (w 0x10d265fc40309e5 0x1152237c46908de 0x2c7658e8cc18212 0x17aa661c30f061a)) (q (w 0x3944cb4cc597d2 0x1e7a663c30b061e 0x332e2f78cc99256 0x333e1458ccd8592) (w 0xaa2668c4fd0bc1 0x4bc4074cd38516 0x110c01d844499ab 0x1b543b7852a99af)))))) (q (q (q (q (q (w 0x336e0b4812099b3 0x42466ec4b71279 0x337e186830f1982 0x3302670c5751955) (w 0xaa2671c30f061a 0x28cc3cf4ce593be 0xc3c4cb4ce78bde 0x330c4494ce98616)) (q (w 0x33b620184ea99d7 0x33be07b832f0895 0x33c606580f70611 0x226a679cc010c45) (w 0xc2c2a8855f0a0e 0x25746794cf58622 0x2fa65f4850699e7 0x188467bc2e11131))) (q (q (w 0x2fa65f485ec99f3 0x13c267dc3110616 0x14ca67ec6370812 0x69c1614cff868e) (w 0xc3c1868ce69a03 0xc3c16c8bbe99cf 0x3644cb4bbf8622 0x340e2f38c08932f)) (q (w 0x1152682c4c7101d 0xc22683c30f061a 0x2652684c017001a 0x127c44749958902) (w 0x4ac4074995932a 0x34362f384609a17 0x6ba687c32d088d 0x179c4c34d118462)))) (q (q (q (w 0x6b414b8308930f 0xd9a689c2c3057a 0x2c744494d158696 0x31ae6348c6a9a2f) (w 0x32ee65d84030aca 0x131c0b8840309d9 0x15dc5c285269a33 0x1cda68dc5e7113e)) (q (w 0x13f45174d1d8f8e 0x335c20e8cea9a3f 0xb52675c309093a 0x348615e82c1034a) (w 0x17a4663887705e6 0x1e82691c5df0fde 0xc3c2f78d23171a 0x262a5c6c88f0616))) (q (q (w 0xa54164813301fe 0xbcc69085d30512 0x1b644ba843701b2 0x21dc44987ab0f42) (w 0xc3c6638cc30bde 0x223c5c685e90616 0x1fbc66a8ceb0fde 0x2e3668583091166)) (q (w 0x2f645df821f16d5 0x25244d08ceb8606 0x1e843cf86ed0db2 0x20bc66385ef0f56) (w 0x1fbc690c1691146 0x107467889d29a47 0x348c4478ce71126 0x2e364598b8d112e))))) (q (q (q (q (w 0x224c20e84ab19ad 0x1e92691c30919be 0x1fba678c83319e2 0x33c667888971a46) (w 0x217c66f81ad0401 0x3d416787ef0582 0x1d9a691c2f312ee 0x180c3c94a8d951a)) (q (w 0x217a692c311061e 0x6dc0ec825903ee 0x49c0318a5f060a 0x62437686d90d0e) (w 0x39421b89e30e56 0x349e185830f02d2 0x1ef41828b6709bd 0x24a453286ed0e9a))) (q (q (w 0x2d9e56b84b70e6e 0x21dc693cd270fdd 0x33c444783091a46 0x32691cb8d115e) (w 0x34a627a84c90752 0xc3c07289eb124d 0xbcc43b87ef0616 0x34a427749eb85c2)) (q (w 0x1884306813302e2 0x18d445284a50c4a 0x223c691889713d6 0x2e344578cd519e2) (w 0x18d450449eb8612 0x1acc62a889299e3 0x1fbc0b4830f061a 0x348e24084ad001a)))) (q (q (q (w 0x33c444b88a5139e 0x245c054885e9a53 0x224c0b480f51a26 0x225c4528d228153) (w 0x174c2ec85df19e2 0x52c0a6845e9a27 0x145c0068037099a 0xb3c42f82010ad6)) (q (w 0x337c44980a9055e 0x225c07a85dd114a 0x174c2ef8d2919e2 0x17641798d130c46) (w 0x35416f81330fde 0x2e344578cd513d6 0x248c44940378612 0x5361f984f28153))) (q (q (w 0x117a16fc65d0ecd 0x1b1415449eb8bca 0x342c01b4b8d8f26 0x11141d68446806f) (w 0x337e623830299ab 0x275a685c26b0609 0xdc4594d138696 0x24dc5758526806f)) (q (w 0x348e188830d0aee 0x11622e5ca650b95 0x1166187830d0212 0x117a694cd051125) (w 0x203a695c45b00ba 0x349c44b4d2d9336 0x34aa693c9230c6a 0x149a697c5e5083a))))))) (q (q (q (q (q (q (w 0x18cc4558577167e 0xc4418685f91a63 0x34c2699c4af0bca 0x22ca698c311061a) (w 0x34b601b8d2d1a66 0x11741e484230025 0x17941b489d708c2 0x1192699c05500b6)) (q (w 0x18e42fc4d358226 0x134269cc5e51a6f 0x16c23d853b07a6 0x17942308d2b0226) (w 0x22ca69dc5db06ae 0x34fe2fc8d3d8c6a 0x145269dc5e51a76 0x34cc29c4d418abe))) (q (q (w 0x227c1ab8d3b1a87 0x179401b88a51a5a 0x34ee02d84609a5b 0x12dc49e81090fdd) (w 0x3516187830d1462 0x351e24084ab16f1 0x14526a4c17109dd 0x17346784d4b856a)) (q (w 0x17442fc4d4d8bf2 0x14bc2e18c329a9f 0xc4418685771a46 0x29946714d23837e) (w 0x1fbc08482c90dae 0x22cc6a688770516 0x34b444988971a7a 0x34b46a288929aa3)))) (q (q (q (w 0x12045bc4d2d9aa2 0x354e31988b29aa3 0x33326aac41d174d 0x34844574ccd8b86) (w 0x33ca690c7ef1a5a 0x2dac67a828b1a4a 0xc0c5ec8bbf043e 0x1bb436c891f1292)) (q (w 0x26843d587a10f3e 0x12ac451882f0bde 0x5a4269863d0c82 0x223c3f78d2d115e) (w 0xfb41b54bbf9a42 0x34862eb862099eb 0x266a673cce71125 0xd342324d57899a))) (q (q (w 0x4cc08985d70b9a 0x11f623e800f0c1a 0x11f4257895b0c59 0x354223ec8af0c06) (w 0x21dc3d089cf12ea 0x35464478cc70bde 0x11f46a884ab19f1 0x2efc3f7803702d2)) (q (w 0x339c4598d2d115e 0x1fba23ecd2d115e 0x2efe187830d163a 0xc12673cd2d115e) (w 0x20be451882f19d6 0x20bc08c84bf1275 0x10dc24487390dde 0x1b644ba894916f2))))) (q (q (q (q (w 0x1eac3d0879f0dda 0xdcc2148cc70bde 0xde41b7830b061e 0x107468d8d2a86df) (w 0x18dc455836f111e 0x224c44b8311061a 0x17342eb8d2a86df 0xde609b862086e7)) (q (w 0xdcc1b784a509de 0x225c67388930fde 0xdc69688af08fa 0x224c23e88971a0a) (w 0x131c4cd403799ce 0xde01b88b288fb 0x1bbe2f78b0b1a0d 0x13c2451c3f709d9))) (q (q (w 0x5c44074b0b8806 0x13d431b88b299cf 0xcb42254ceb8806 0x33ae6738cea99f3) (w 0x33aa682c4210889 0x4c6844995932a 0x309e2af8c2699d7 0x33aa683c4c9101d)) (q (w 0x8d42b84ceb914a 0x203a68dc51b1a13 0x4444074d2d8986 0xdc14b842501ae) (w 0x145a06bccc31126 0xcc468d4d5189fa 0x13b418483ab035a 0xbcc0a184c708fa)))) (q (q (q (w 0x2de4240880f028a 0x17bc3d08ce712ea 0xdc661889301ae 0x265c3f78429132a) (w 0x110a06bc30b061e 0x2e8468b841d138e 0xeae18788a5061a 0x322424d85db1489)) (q (w 0xcb41d5844b1a1e 0x22943f780d7111e 0x132427640d7932a 0x10745df8892932f) (w 0x271c5a088b2938f 0x27fe26089fe938f 0x13145ef8659113d 0x1e7c4fb89ff0026))) (q (q (w 0x330c2f688931166 0xeac1938441087e 0xc344e38ba10fde 0x35c44d8037114a) (w 0x223a06bc9951156 0x35e06c80d719d2 0x339c25282f30289 0x35e01b80d71166)) (q (w 0x1fba1d5cce5086d 0x35c4478877198e 0xdbc078830881af 0x131c5a08cd709de) (w 0x3304449880f083a 0x134c187830d0fde 0x17bc3cf8929093e 0x35e67388b301ae)))))) (q (q (q (q (q (w 0x1e7c1708d250c45 0xdbe14585ed10f2 0xea422185d70c39 0xd2c29d4879874a) (w 0x126c5bc49958bce 0x339c27a49c78902 0x11643978975138e 0x34f42578d290fde)) (q (w 0x271e044814688b3 0x2de6251817109d9 0x35c4578459101e 0x203e084894688b3) (w 0x217c16787ef10ee 0x227c2bb852f037e 0xc342f285e31126 0x341c675452f8622))) (q (q (w 0x339c2794ba19a5a 0x15c222cc4591742 0x34f422c4ba18466 0x319a22cc0d7115e) (w 0x124c23f4ce58696 0x33a631a85f899cf 0x341e1e48d2d19d5 0x35e06b8d3f115d)) (q (w 0x33ac23f84911165 0x173422c803707d6 0x116468380d70ba2 0x180206bc45907ee) (w 0x1ccc36c876f0a5e 0x1fbc2fc8ce30e6e 0x351444b40a98152 0x34cc633445981ae)))) (q (q (q (w 0x217c5d284fd15da 0x35c44b88a5059e 0x14be449834b0bca 0x16745d2c6d91871) (w 0x2edc55b82c909be 0x2f7c4c384af01fe 0xa2c693888f083a 0x225c0b4852f10ee)) (q (w 0x224c2f285ff01ae 0x319a297c8b308b2 0x30e61a585e51a86 0x34c2297c52f0fdd) (w 0x107422d8ce3895e 0xb3c43b8d27111e 0x348c42f85e50bfe 0x22cc054852f113e))) (q (q (w 0x11fa683c4591126 0x33ac305849519c6 0x355420e8d07068a 0xb3c43b8d27111e) (w 0x227c691885f0bfe 0x224c2f280370a5e 0xde05488b308b2 0xd9a054c96d0c5d)) (q (w 0x13f461c452f83e2 0x22ac6a985f892db 0x224a01bc5e5006e 0x2fa01bc03708b2) (w 0x26f222cc4010112 0xf2c2db4ce385e6 0x289c2704ceb8b7a 0x12ac2214d07824e))))) (q (q (q (q (w 0x35c0b488969a2f 0x223c663882e9a37 0x1e843d586d90dda 0x22bc2f7879f1292) (w 0x341a417cd1b006e 0x111c22180d90902 0x346c417832d083a 0x1eac3d486870eaa)) (q (w 0x225c66185ef1126 0x35e01b88af01ae 0xdbc4478bbd10ed 0x154418780d9086e) (w 0x22cc661889319f6 0xc2c2f787a112ea 0xdc45780d71136 0x330c4e4889286df))) (q (q (w 0x20be1b78037115e 0x331c43b82f316fd 0x15441b7882f111e 0x142c0c488b319f6) (w 0xc442f787a1123e 0x22bc06b889b0616 0x1e844ba8d47006e 0xdc45785ef1166)) (q (w 0x35e1968360806f 0x16da1b7c34507da 0x74429a482f8b16 0x330e1968cb496ff) (w 0x117a01bc0370fdd 0x344428947ef8846 0xdaa663c5db0a2e 0x18dc4de4cfb8806)))) (q (q (q (w 0x344624e84429a0f 0x188a68dc4af09d9 0xebc19c4d238902 0x24d2692c36118d2) (w 0x24fc1654d2781ca 0x3400b87569a53 0x2f0a696c8c10026 0x179c22e845f06ae)) (q (w 0x34c612585929787 0x34ce0d382950575 0x16da69ec33d15ad 0x1894530858904ee) (w 0xec22083389a7f 0x1a5e2f386968883 0x8b46a1c03d035d 0x351e28a8d458a26))) (q (q (w 0x157c4de861d0baa 0xfbc59d4d538c66 0x35660b487e49677 0x300e10d8a611805) (w 0x356e06f80e70ca1 0x3400980170f01 0x108c4ff4d5d8ffe 0xfdc00949ff8922)) (q (w 0x24fc1644d5f87d6 0x3586494892b0212 0x311647f800d1889 0xac606682b10535) (w 0xb246b1c6d90e55 0x35962078109086a 0x26423d6c7ad0551 0x359e2ed89918936)))))))) (q (q (q (q (q (q (q (w 0x24a4165804f08a9 0x4343d5879f0db2 0x35ae1dd83429ad3 0x9b416386cf16dd) (w 0x5f40bd863910a2 0x35b625b8a148d9f 0x1b5c36c8a650f7e 0x80408482cb1adf)) (q (w 0x5f40bd86cf107e 0xb3c41387e70a02 0x214462e87c48d9f 0x2d5c13580630676) (w 0x1dbc5b781e30a56 0x211c16386d50d56 0x5ec36785f90bc6 0x209c0bf817902fa))) (q (q (w 0x12dc48c46cf859e 0x1c443dc862c8f8b 0x2f5e5eb81208e23 0x192e036826b0c95) (w 0x2e605e81390171 0x49a09cc0fb114d 0x1422453c5ef17e2 0x26342294bf18aa2)) (q (w 0x31760368126931b 0x5ec6b8cccb058d 0x9b45b74d7382fa 0x35d631a860096df) (w 0x35de2f88cc90595 0x21526bcc17d02f6 0x5f40bd86351ae2 0xd2c29588469af7)))) (q (q (q (w 0x201c263845d0676 0x3fc08489f71076 0x5ec2f88d790f3e 0x3532403c7e702fe) (w 0x201e40388551af6 0x114a6bcc1090595 0x1f1441f4a8b9516 0x343a3e2c109100e)) (q (w 0x1f1441b85f90ba2 0x1a14532812101b2 0x5ec08482cb0dae 0x210c3f3816902fa) (w 0x201c41f86010d9e 0x1b3c491883a8d9f 0x1f160d58ac28d9f 0x28ba403c41d1a1d))) (q (q (w 0x35cc42a48438bb6 0x209a367c6cf1ae7 0x18cc167885116de 0x1aac3cf85f310aa) (w 0x209e36786d51256 0xb1a5b7c4fd1811 0x209e0be817b104e 0x15dc42a863310a1)) (q (w 0x1dbc3cf85290be6 0x5ec16386d51256 0x35ca0bfc17f02fa 0x209c0bf88471396) (w 0x2cfc294417f8d9e 0x209e369862a8d9f 0x175c2324847858e 0x5f40bd8d7890a3))))) (q (q (q (q (w 0x5fe0bf885890ab 0x21560848d6f10a9 0x112259fc1cb1859 0xea41b54c09865a) (w 0x35be1d48512985b 0x15ba6bcc17b14bd 0x35e26bdc3b5046a 0x35e60bf882b1256)) (q (w 0x1a925d8c4851761 0x2b743f34d7d9502 0x1b1256ec17f1056 0x5ec56e8a819502) (w 0xab26bfc17f1056 0x111417080d91502 0x17e42e685d10c42 0x5e40bd8635093a))) (q (q (w 0x35fc41b817f1056 0x12ac3104a8190b2 0x175c2244d7f85c2 0x2a2606c8a888893) (w 0x20fe5408855107d 0x5ec16389850da1 0x5fc415817902fa 0x5ee41f87e682f3)) (q (w 0x35ca0becd790d89 0xf2427a417b82f6 0x1f9e302870e82ff 0x16a233ac4b70ce9) (w 0x137a415c39f072a 0x5a4183483f87b2 0x26164ef843490ab 0x5e2540c0d913a5)))) (q (q (q (w 0x216425589c901b2 0x20da0bcc17b1076 0x5e60be817915ba 0x16dc2de83cb0b29) (w 0x5f66658a5e82f7 0x20de2b283fd0b79 0x2d0241dc4ab1391 0x2bac5744859883a)) (q (w 0x13ee18884fa95bb 0x1c32385c3110e15 0xed468443118622 0x11061d684408e1b) (w 0x11da4f5c41d13d5 0xe9c43c44778bc6 0x262e2f2898a90f3 0x32c2665c5e319a1))) (q (q (w 0xe1c3cb4cb18c66 0x20d600388348f2f 0x192a5b9c54116e5 0x17344a2464b82ca) (w 0x32ee31b8cba928b 0x14de29b85cf0a75 0x194a29dc0791069 0xec62f4653872a)) (q (w 0x2043f0483586ce 0x1e44584d0990e6 0x6444c94d7390e6 0xeb41d881469af3) (w 0x120c242837c9b03 0x298e27c8a629b07 0x30ba671c4a519c5 0x250c4e74c2f802e)))))) (q (q (q (q (q (w 0x298a6c2c4ab01f2 0x35ec0a54cc5998a 0x1e826c4c6251b0f 0x297a6c5c5f116a6) (w 0x363e0df8d8d8db2 0x6fc5ee89b303c1 0x2ecc061864e9367 0xaac28582cb0052)) (q (w 0x1a944ec891f1256 0x13e401b828b0d4e 0x2f760bc81bf0322 0x14241cd859b17c1) (w 0x7846c787670a16 0x1adc337877517ba 0xa2c4d984f9037e 0x5e45b485430322))) (q (q (w 0x182420c871c9367 0x2f761cd8bd08833 0x1c7456584111399 0x26cc5ee86090832) (w 0x14241cd859b0442 0xdc6c787670a16 0x11c0f08b6917f2 0x13e40df852b03c6)) (q (w 0x664155441982f2 0x1bc60bc86f08b37 0x26ce2b3827f0b79 0xb8421a89df0559) (w 0x273630e861f0902 0x52c00481710265 0x4ce01a81b10292 0x277e3058499139d)))) (q (q (q (w 0x18025eec6330bf1 0x17342fc4be18c66 0xebc3124bf9962e 0x24ac4948d289b23) (w 0x364e20284f49a53 0xb7e15582df0a15 0x24e609089391231 0x14a26cac2d7058d)) (q (w 0x365e11e8a5d94ba 0x1bea6ccc1090245 0xbc431246fb91d6 0x31fc27042f18ace) (w 0x154c2834c7f8bd6 0x312607d8c489b37 0xa4c1654d9d888a 0x19cc0744d9f8216))) (q (q (w 0x67a074c1791596 0x34a43cf4da1843a 0x156a6d1c1090bda 0x17142858507044a) (w 0x5fe0bf84ee9b4b 0x424085810d01d1 0x36a625286229b4f 0x36ae11d82410b4d)) (q (w 0x1e62656c5c11959 0x1eac3d0865d123e 0x8845b94dad8be2 0x31f26d7c5a10b4e) (w 0x311c1804c7d82ca 0x12c0874c478516 0x2f0a6d8c2c9058e 0x5400484c70222))))) (q (q (q (q (w 0xe6c2aa89c09b67 0x36d60bc850b0a12 0x2bc62f3834b15e1 0x36de30284bb0c51) (w 0xd0a666cccd0c55 0xc7c21b4db98e06 0x12ec25e89c09b77 0xa344924dbd82f2)) (q (w 0xffc1f9800c9b7f 0x137c1ca84dc9b83 0x37162f28bdc9b87 0x1eba57bc17915ed) (w 0x5e40e047af82f2 0x2b2e0bc8aca8383 0x191a002c1790009 0x5e45a6464782f2))) (q (q (w 0x19460bc8650969b 0x193a54ac1791529 0x5e435b464f82f2 0x1ae60bc86b88d6f) (w 0x19ba521c1791485 0x5e4338466f82f2 0x81e0bc82068ce3 0x2f525f6c17917d9)) (q (w 0x5e44e04bd582f2 0x30660bc8c189383 0x122a5b5c17916d5 0x5e4076448b82f2) (w 0xc8e0bc832281db 0x31e254cc1791531 0x5e464f4c7982f2 0x1eb60bc87ac993f)))) (q (q (q (w 0x1d1a0bcc1791ab5 0x18cc4614d5b81e2 0xcbc1b34dc7918e 0x193c35081c69b93) (w 0x373632786b69b97 0x373e38982671381 0x16e26e8c0e51435 0x15dc3674dd38b2a)) (q (w 0x2b2c3304dd589f2 0x6446ecc0711baf 0x1a626edc2ab0b36 0x7c6eec19d0c9e) (w 0x39455c8ddb03ba 0x376e25e862e83bb 0x377e25884831095 0x24e26f0c4b70c5d))) (q (q (w 0x4c3c74de38212 0x379646f8017001a 0xeec6f3c65106f9 0xa418e80c3009a) (w 0x10cc228891909b6 0x25d43988755086a 0x103c3db87b90f7a 0x12646ae4de9896e)) (q (w 0x171c2944deb895a 0x1e7c36c89f70596 0x5440a54ded8f56 0xeb46c841518292) (w 0x37be0c882aa9b23 0x37c60fd802f03e9 0x8ce11a82330295 0x14dc11ac1831545))))))) (q (q (q (q (q (q (w 0xaa40138ddc9547 0xa942874df3854e 0x7341ab85389beb 0x30c0744df78bce) (w 0x12d42588aa69bf3 0x37f611e85849bf7 0x37fe1d983a909d9 0x187a700c1890a29)) (q (w 0xd0a701c5490a9e 0x297a702caa70dfe 0x4346f34e07837e 0x152419685129c13) (w 0x38040f04e0b8a9a 0x48a700c54d0a92 0x6fc6d14e0d81ca 0x1a944958e069b47))) (q (q (w 0x2a3654685089c1f 0x115a708c33b0a6d 0x19446dc4e138212 0x385648889069b73) (w 0x385e16585c91981 0x1eac3cf86d91252 0x6dc19d81090bde 0x340c46885350a66)) (q (w 0x187270cc54b0a9a 0x144a70dc5490a9e 0x83c6a1c5151a86 0x31fa70ec54d0a92) (w 0x16c0e84e1f8902 0x16d431b89069c43 0x152c2a48e238812 0x8541078283050a)))) (q (q (q (w 0x16451e881e9c4b 0xbe40e884cf00b6 0x152c29985370bce 0x15341c683890432) (w 0x85410782831c4a 0xec06583148713 0x5a40848ab68197 0x337422b438d896e)) (q (w 0xe343ff44cf896e 0x389446f8259147b 0x179c1ab8b7e956f 0x8542a58ab711a2) (w 0xc021c4c3890a9a 0x266428a4ab784b2 0x152410c821511d6 0x5a43ff49998a9a))) (q (q (w 0x38964818b7f9342 0x9642a6854b08ee 0x1b6455d4e2791be 0x17bc55dc7ab0f3e) (w 0x38ae14482ba9c53 0x1b640848b991981 0x2e663cf89290f56 0xc041708da9120d)) (q (w 0x1bb412c85490a9e 0x38b671385ef0f56 0x14d40f58253120d 0x152c71689030bc6) (w 0x7ae71383890a9a 0x335a129c41d1a21 0x27021c4c49d083a 0xe5c1138c7b18ee))))) (q (q (q (q (w 0x1c5c2e185bf0c0a 0x15dc49b8aff0b4e 0x23d412c88a50a7e 0x25244fb892b03d6) (w 0x153c1708e1498f7 0x12042194e158a92 0x38b622782cc9c4f 0x89c2844b37966e)) (q (w 0x5943ff4e2f8446 0x31ec47f82810fba 0x1e343cf82591342 0x96418085eb0f4e) (w 0x31ee2f587ab0dda 0x38c617182e50d71 0x241a4b2c9650601 0xe34719c8df0c6a))) (q (q (w 0x18042ff85e511a2 0x241a71bc2591c6b 0x23446b284811c36 0x39414585e50bee) (w 0x386e2cd8c789acb 0x4040e1892b13b2 0x1b8c37282e305ca 0xc146e889311356)) (q (w 0x23d412c88a50a7e 0x38e6072828b03d6 0x17e471c81691c65 0x145444388eb1aca) (w 0x152471b81ef059e 0x5a445a4d658a9a 0xa6c06688df1392 0x27ac2f0898b095e)))) (q (q (q (w 0x234440f85e5083a 0x1bac07f81090eaa 0x221c70a8301188e 0x9642a682190a9e) (w 0x22d41678e34916b 0x240c12c8d651182 0x80245ac7ff18f6 0x17e431c88df071a)) (q (w 0xa1412c87ff05a2 0x262e4378215041e 0x179446f8a3d11a1 0x96430085ff0c72) (w 0x237c25b8abe947b 0x23442da83d90812 0x262c55fc5e50bee 0x15242a58a3d0ffe))) (q (q (w 0x85410782850506 0x21bc0f588f5037e 0x15242a58abe9317 0xc5c1a68c64957f) (w 0x237c1c688d1084a 0x2afc2fc85e10c72 0x28f401e82af0ffe 0x262c28985151c3a)) (q (w 0x1524427854f037e 0x7ac47a82590a9a 0x83c142828310de 0xa3c0e041eb842a) (w 0x22d40f5484f851a 0x262e54a8c3683d7 0x1b640df871f058d 0x1c7e3cf89f70f56)))))) (q (q (q (q (q (w 0x15242a58e2311bd 0x85410782850506 0x9645bf420f916a 0x7ae10781eb1206) (w 0x2be2037cdd700dd 0x368a107c33f021a 0x1eac36c81bf166e 0x17b210ac79f13ee)) (q (w 0x174c15d42838e3e 0x2aec36c8e2c916b 0x28f60df87ab0e3e 0x1e1255fc05f1a75) (w 0x174c2ff4af98d72 0x1da45974b37857e 0x248c468476994e2 0x23d42bb862f096e))) (q (q (w 0x16dc47f854d08ee 0x2dfe2a4854b03d6 0x2dfc632c4a511bd 0xb8418186e31292) (w 0x153c2a4861d1c06 0x5a46324b7f920e 0x241c30e8b7f0ffe 0x8025bfc5490a9e)) (q (w 0x292c1668e010212 0xc1437186e71256 0x18ba632c26d02d2 0x42466e893f0f9e) (w 0x23d42bb87cf896e 0x23fc2a6854b08ee 0x18d446f87ff0c66 0x2d2c4684c7b96fe)))) (q (q (q (w 0xac44e94d3b98f6 0x234420e85e10432 0x17dc2a6854f18f6 0x319210ccb7f1a76) (w 0x23fc167886f037e 0x237c23b88f50c66 0x1ffc2a6854b0c6a 0x772632cb7f1a76)) (q (w 0x1974182812704e2 0x10d439586ed0d0e 0x2e5c257845f081a 0xb8417286230902) (w 0x286c07f8101020a 0x221c072828b1262 0x22942a4854f18ca 0x17dc0b4863311fe))) (q (q (w 0x1ffc10c88c11a76 0x23445bf863511be 0x149451f421998f6 0x12dc66e84cf127e) (w 0x241a5bfc1090f9e 0x154c4e042198432 0x28ec5744c658aaa 0x31ee0c882a69477)) (q (w 0x16da69dcc310a59 0x35960f585490a96 0x6ba6d1ca991485 0x12dc7094dd78072) (w 0x380e08081209c03 0x66e285819b0a0d 0x141e06080970dc1 0x79a709c49f150d))))) (q (q (q (q (w 0x194270ac18d04c6 0x1ac03380bd0a0e 0x141e0f588a500c6 0x388e0c983210a15) (w 0x16e2716c4bd06f9 0x23fc0f585490a96 0x8c1d0848a9c67 0x2cc0f281270092)) (q (w 0x12e4135806d0162 0x138426f87dd08d2 0x1d5471983d9080e 0x1ea434386ad0cda) (w 0x229429f85f30f56 0x18dc46f816910de 0x86448188ff120e 0x12647f8d650ffe))) (q (q (w 0x221c2458c0b1331 0x229429f80e501c6 0x3644e488c1090a 0x1eac3438125024e) (w 0x23d4240879f13ee 0x2c62a5854d1a06 0x30dc2458e031529 0x12e423488a50a7e)) (q (w 0x382c5f988ea8167 0x12141cc839f1182 0x2c403480650166 0x12dc4688d0311ea) (w 0x137c3ee84690972 0x16e41ec840718fe 0x7ac2a685490a96 0x1e8448f87ab0d0e)))) (q (q (q (w 0x240c2f987a90eaa 0xbcc48840b18432 0x5a405840b3910e 0x23fc483863711be) (w 0x152c47f80490b6e 0x1263ff81eb0a92 0x16a2058c0e51b15 0x27022a6c5530ca6)) (q (w 0x154c2be857b13f2 0x14fc2d485a70aaa 0x9b43d3878d114a 0x17cc3cf89491736) (w 0x16de10c89030092 0x79431482410d71 0x1ad428386051c2a 0x14fc1f287150e36))) (q (q (w 0x207c3d586ad114a 0x10140b181eb175e 0x2e6c0b287dd11be 0x11421f2c79f1292) (w 0x2ca283c3bb195a 0x194c1c988c114f6 0x16dc28383e50aa6 0x1e8448f85490a9e)) (q (w 0x17cc3cf89491252 0x12413682191206 0x1f742028a8711a2 0x1ffc40f84a502ca) (w 0x36a2059c8df02c6 0x153c70e83e585e6 0x346c05945078a92 0x21bc202850711d6)))))))))) (q (q (q (q (w 0x12940b287dd02c6 0xf92059c8df0ffe 0xc121f2c5490a9e 0x17cc3d586ed0166) (w 0x21bc13682191206 0x179c5b740b38092 0x2ce05989068a0f 0x16de1de857b0b4d)) (q (w 0x221a329c40509d9 0x1ae45ad471587ca 0x23fe10c8e2491d7 0x23fa4ccc39f18fd) (w 0x12443780b304da 0x21be38b89c08167 0x9b4180459d8b3a 0x40c083865091ff))) (q (q (w 0x32b61ed89c096df 0x23d268dc2e50e29 0x1242a58ae90a6e 0x114c19d85c1036e) (w 0x24a44a48d2908ae 0x1ffc08485ef0f3e 0x16822a5c2191206 0x179c70c4d658442)) (q (w 0x1e7c4a489d111ea 0x240c02487ff0be6 0x152e2a588d10432 0x122247ac0e50e29) (w 0xe6435dc6bb0e76 0x1c52701c3c11b17 0x17cc3d586d9101e 0x241c3ff82191206)))) (q (q (q (w 0xbfc058471591be 0xe541cf83990b52 0x2c62f587a70f1a 0x1c5c13482610d6d) (w 0x1c84358857b0b6e 0x14fc05884890e72 0x1e7c4a48049114a 0x25d423787a70f1a)) (q (w 0x23d42a585eb0f42 0xf9444382191206 0x2c646f89070ffe 0xb8c2bd8bed1265) (w 0x18ac025802b1a36 0xb1c1648ab910c2 0xf942e485c1110e 0x2e2c05884350876))) (q (w 0x23d402488a50a7e 0x25d43d5865d0db2 0x17ac3cf89490f42 0x240c3ff88df120e) (w 0xb18432 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(26,125355601207437),(27,67),(36,1925232),(55,19948161548430509430849540),(83,549707643026093256057979797638),(84,495449291633590304),(88,129199059410977),(89,1925288),(92,7674638250120938897544),(99,130869245464505973024653331),(101,7342691439533838475398),(106,12081062043),(107,125908377272518),(116,19949194593122984313012228),(118,25389877416323669033009156),(152,1126021967399051411),(153,37887561966790434683153743409923268756),(156,7859141737249454235781),(159,66800826099900788803485832),(166,9445746397715132317841),(168,8228238752157246062732),(173,1724945734069534770),(187,959382182505652371),(188,15089819494550180372486),(189,9445818463007295275182),(190,8120606758),(191,1153045214430617760),(205,881501563282706316697627066372),(206,10773348923201055662084),(207,10773348927599370608644),(215,810742502202318980),(216,1026915284316102788),(217,1026919682362613892),(218,1026919682631049348),(224,2150190453584585897409895756611588),(227,10847144907794660253702),(232,95668787273862),(233,126455515504774),(238,3434430467545675139617442544597636995849723910),(245,1925297),(256,8412530502476195242009),(258,103911969390624),(259,1806001728584532012),(263,13209409044479287279623),(266,113945723074670930222719001),(268,2040043),(279,108313439240333),(281,1067474069577007252),(282,8634116660276118233255),(287,170427658133519),(289,15680227885003563122702),(297,1139534415213011140),(302,121510397911126),(306,981902380337037398),(321,66527366266921),(333,102266662445202),(344,102266997989525),(366,8191138083033805144206),(367,30528992813381748808515604),(375,1053946228801650850),(376,9445872508950931742893),(381,1564830),(382,1035950524204638342),(388,80273342496835),(392,224307217989731),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(401,3099395315889445421062),(402,1459221259950268420),(412,1026937276964839556),(416,1468220762757849094),(417,1468229558850871302),(428,1035945575865442438),(439,1085493418707820751),(441,138003609215111),(444,9445872513898733904027),(446,15053020595190753755202),(448,923326993851793540),(450,932334193106534532),(452,1139534415213011077),(453,986377388634980484),(454,53332152811545),(455,119860593524899),(465,126941195970631135958433804),(469,25692699239116721896177684),(498,139103993340085),(499,118207567093831),(524,7261835529744121292993717613133828),(525,14351972260597132320786),(534,10920927381589449711621),(544,125359158239381),(548,1130524467044843668),(556,8892253978219376681096),(558,122060220711062),(561,123709488226454),(567,1531276106215890964),(571,1121527164602957921),(574,123709487833223),(581,17614157431096058850378155918396276740),(615,53332152991766),(637,222108194734179),(639,15436906723),(642,195720251220004),(643,130857387729111),(663,891820490775404709),(664,101716705206406),(667,130857387475110),(669,8523422683936004055175),(678,126044094007425630628061232),(684,1639371844329701420),(685,1639371844329504812),(686,1639370194458083372),(695,1080994217999302828),(696,1135039063399170220),(697,1135037413527748780),(706,13503521126143398363182),(711,131957436235982),(712,131957436235950),(713,131957436039342),(714,131407076245678),(717,11363649242107861958661),(718,519970234150792705786515481399957096087596),(731,1657386791655301168),(741,1544801748974714930),(762,495452590638350377),(765,1153058410314768553),(766,1139547611433148600),(775,9076816018191502762162),(792,14094924821460748582982),(801,170427859386390),(802,1031448573777313925),(803,1769950938648330244),(804,3449113),(805,22541666254865),(806,126033542186047456325828627),(807,1823994134176776196),(808,1842008532686258180),(809,1013431976714305681),(810,1445673074249875476),(811,106389641590200916993515552),(812,1612350795918647366),(813,391858252255903769),(814,3547445),(815,1855536378965319712),(818,3252489),(819,3350793),(821,3350799),(822,3547409),(823,1751958533056086060),(824,1769972931565568044),(826,1585320401323089945),(829,3350807),(832,216190375977730068),(834,3514649),(835,3547417),(836,3186971),(837,3219739),(842,3219749),(843,127008023158934),(845,3350821),(847,3252519),(849,3350823),(852,10330415389651463372805),(853,3481897),(854,3547433),(855,15237506027234533883918),(856,14352044320389790793794),(857,3579082729299630407712),(858,14499618272979467206722),(859,1819512527466643500),(860,1842030525603495980),(861,32040076413534073967444034),(862,14942340130748496445506),(865,11252991316006586122306),(867,10921215611965601529864),(870,210014908588079),(871,495452590437023782),(873,3137847),(876,3547447),(878,210014908981327),(879,3350845),(880,129202415255684),(886,3547457),(887,66526292500502),(888,30225949706249592599789572),(889,74961075454362627395952760),(890,3252549),(891,3285317),(892,3318085),(893,1026940575633997924),(895,3252551),(896,3318087),(898,14647120165776485146642),(899,15052948535398095282194),(900,8117414157133750108307),(901,218259904036963),(902,138554573168781),(903,1878068121400131634),(904,549493036917866546),(905,277330608654923736974124138512),(906,15771369559),(907,25636487227),(908,3318097),(910,1945622115810689074),(911,207264854622249),(912,3318109),(914,279807698323446442251235229716),(916,3514709),(918,2810153),(920,3449175),(922,3800421137436423536662),(926,3318111),(928,80273342496875),(931,756685010740740136),(932,1026900988382969956),(938,3514721),(939,954843394345042004),(941,138548264091780),(942,1080944183911415920),(943,963850593599782998),(945,1932097572764876880),(946,3481957),(948,33249260523574189116170278),(950,3449191),(951,3481959),(955,1035908187637710950),(960,80273342496792),(965,34156213174254881468710950),(966,3481969),(967,1008886589873487968),(969,1860053722890649650),(970,810728206269186100),(971,557135889458790364289495687303),(972,107605761626495690282967060),(973,66524480405536),(974,15385039458423552778281),(977,3449209),(978,9335065928322052685958),(982,51177427936563469212387987540404125700),(983,51177427936563469212387987541813526534),(984,1117012568181407864),(985,3137877),(986,1085493419378278533),(994,1139536614974202029),(995,29058547734),(998,122609439654024),(999,60479649800217),(1011,1878054926790836274),(1015,1108007568822427798),(1016,77380587633869427754893516),(1027,125908511531156),(1031,170430141210649),(1032,86871217586308),(1043,20871856238),(1045,1657386791521067056),(1047,9445818463005751771311),(1048,77380587588826834210037908),(1050,1026937276561793160),(1051,9445872508951267483824),(1053,139102651064468),(1055,1585381974309847072),(1057,125908377297060),(1059,67077591679014),(1061,29319919527918515347783700),(1063,2150190453584401461496005454520324),(1064,9261373532570748764310),(1066,1441205211099430937),(1068,1139534415213011092),(1079,7748152847443435870651825453908012),(1084,1153060607123661005),(1096,828761848245551251),(1098,8449437547607555735699),(1100,8120664096),(1102,1080990366486618164),(1104,66528037044241),(1105,1013431976714674336),(1107,544953148775759880),(1108,9445818456959444811983),(1110,51682885672982),(1112,1116972980930379896),(1114,1112492474403037348),(1141,2292174757820739162940200808988716),(1146,9335110970910227767317),(1151,175929444237353),(1159,12618036870511105556559),(1160,1139548160517644476),(1161,2892073),(1162,2892057),(1163,846777897163497605),(1164,1540282755446382614),(1165,25636356179),(1166,923334691372802184),(1167,3416421),(1168,1607847196761096240),(1169,17181909207),(1170,11363577188362316300313),(1171,1387155418501259289),(1172,3383639),(1173,3383607),(1174,18857902102),(1175,238708374114582548),(1176,382835107532316694),(1177,421967749281312230811522458248172875595780),(1178,1261055726567235604),(1179,210014909112423),(1180,28412966877236173258014740),(1181,27716730902),(1182,23019110422),(1183,1540282755446104086),(1184,29319919505397767626555414),(1185,138003474981012),(1186,1720513061868585126),(1187,20804182038),(1188,3383679),(1189,117112082432133),(1190,117112082702469),(1191,23690330206),(1192,1067469667436363860),(1193,136905707921577),(1194,1153060609405583580),(1195,1612349146651205702),(1196,3137913),(1197,3137657),(1198,2629753),(1199,544988887534764064),(1200,1153045213625295008),(1201,3468402264857574031380),(1202,20737130544),(1203,12950091770787864870978),(1204,2892087),(1205,549492487162134560),(1206,9187532518029124100264),(1207,27716960350),(1208,7932847631706153353351),(1209,1544791303614152742),(1210,3416405),(1211,846777897163571333),(1212,1139543212245663940),(1213,1031445275242299525),(1214,963862685744357416),(1215,1108012517094514854),(1216,1445708812874547232),(1217,1445708813008764960),(1218,1391662868097286164),(1219,127008023134358),(1220,1535756613347213332),(1221,262472608284849956897687650308),(1222,14094852763866106617878),(1223,74961333834901890245099640),(1224,123709354033357),(1225,66524010545172),(1226,130857387614374),(1227,8302025739450421870751),(1228,4464603011528778162208),(1229,122060220391559),(1230,140754199945385),(1231,3137857),(1232,8120565792),(1233,132506252263560),(1234,60479448154144),(1235,67077591662624),(1236,2629943),(1237,27491012231200),(1238,1112492474403037332),(1239,120960574922900),(1240,9335178522163913654413),(1241,9445872508950126370961),(1242,1153054010859290784),(1243,169328347742228),(1244,4501514521223411515440),(1245,25636487219),(1246,9445872508951536042172),(1247,127007552766087),(1248,262470492037476332793191841836),(1249,846777897163325587),(1250,968383332164452484),(1251,8117490733720645353617),(1252,120960709206164),(1253,16711999672),(1254,5192923331761277002917761473871892),(1255,1153060609606779061),(1256,210014305050718),(1257,139102516822164),(1258,27917778976),(1259,13758939272),(1260,3416373),(1261,9445872508950931939516),(1262,1153060609002676412),(1263,140754468692149),(1264,25692699239112873404039188),(1265,3136315825087020564500),(1266,32644723813297375276466196),(1267,30528992889958886600376340),(1268,1108003719927292039),(1269,1121518367436087446),(1270,9335178524913900683425),(1271,101166412488840),(1272,1153060605445120093),(1273,112713230590085),(1274,544986138151632916),(1275,3383655),(1276,25636356187),(1277,9445872508952140095696),(1278,25636356147),(1279,1139534415481462938),(1280,9445872500154973159629),(1281,1531270607113969684),(1282,508967237341282352),(1283,1040432680804884615),(1284,1153060609606820021),(1285,15100813336),(1286,77379886544987041975279776),(1287,25637544030),(1288,9445872508950126370985),(1289,1153060609405452476),(1290,1720563080452825110),(1291,32988704587808),(1292,270245118056103968),(1293,270245118056071188),(1294,32988905865236),(1295,9076816019291618558130),(1296,14295867540),(1297,11474383776134128279590),(1298,9335174030111373131952),(1299,13154000905),(1300,2793769),(1301,216195324652552200),(1302,554661822473859659052858130574),(1303,125909249728676),(1304,1540284404713799750),(1305,1860039978257104966),(1306,1387154318989631508),(1307,8191210137328704143384),(1308,3137879),(1309,36876406926329292692013126),(1310,207264854761513),(1311,67076517937190),(1312,170427591024662),(1313,1783483730447679532),(1314,76171182126845240645615812),(1315,76171182140342292813521032),(1316,131957436063918),(1317,3449129),(1318,10920783262552881692677),(1319,169328817643556),(1320,262473514794756239832709087236),(1321,3579082729299831734292),(1322,139102919516319),(1323,9224371956933029675167),(1324,1139536614974398660),(1325,1139536614974398628),(1326,1612459098283761702),(1327,20804182054),(1328,1139539361270186146),(1329,13134545706772720951337),(1330,3514711),(1331,2810167),(1332,114362363814021),(1333,103366442524819),(1334,1108007568553975958),(1335,1441184868859117585),(1336,10920927384338698674214),(1337,26390829465622),(1338,9335160511064878760114),(1339,17181909223),(1340,1387199398496583700),(1341,13134568224770857803817),(1342,436900847075950624),(1343,1540282755446382662),(1344,139102516822037),(1345,633901471333153051283839123660),(1346,1544788004811014176),(1347,8302025743298779676831),(1348,120960573808661),(1349,3468379744108309430294),(1350,32644723813277031559643172),(1351,12987016787982039646225),(1352,175928370397209),(1353,118211795779732),(1354,1787965337157812228),(1355,1531274456545517588),(1356,1787965337627713540),(1357,9076816018191838306482),(1358,1261096416483418132),(1359,1531305793096949828),(1360,29058547750),(1361,71939720383737310022566057),(1362,1387155418031357977),(1363,14610298737421724516418),(1364,3023201),(1365,4169450602750602903569),(1366,1130506872711053460),(1367,77380587498732848476881044),(1368,10920981453922841731110),(1369,7674638255618497020040),(1370,3800484180132679155720),(1371,21476286524),(1372,11363577184513824161817),(1373,25300811814),(1374,27716730918),(1375,1108003719927357575),(1376,18857984032),(1377,1139536614974136484),(1378,3137893),(1379,171154379704025096),(1380,2793753),(1381,1751936540138848260),(1382,1878051627853299732),(1383,1603340847750209572),(1384,2810165),(1385,14508622630536774728974344),(1386,3210116313278843133972),(1387,1540284404713824326),(1388,3210102802481169088534),(1389,27808430166941764950343700),(1390,1616859344019447902),(1391,136904701288617),(1392,1261030437799796743),(1393,614087176374680818892150145172),(1394,9445872477612233072813),(1395,62870636662092569238446216),(1396,1720442135448969310),(1397,3137895),(1398,1121523316177813670),(1399,9076811512392852299974),(1400,127008694296791),(1401,1153060607593251003),(1402,131957435981998),(1403,33551491928950896100589612),(1404,1652879341253935148),(1405,24093081710),(1406,1612350795918622790),(1407,1657386792527913008),(1408,1612356293946564678),(1409,1153060607928934560),(1410,1153045214363574432),(1411,136905372737720),(1412,1130506872912519316),(1413,9445818456959444811936),(1414,1860096054423994406),(1415,544987237797502998),(1416,1153060609606820028),(1417,1108012517093662791),(1418,544986138285875220),(1419,9445872513900143747260),(1420,1080990368634101844),(1421,1108012517093875847),(1422,544983389171138585),(1423,1022420481855627428),(1424,1022418282630906004),(1425,8781690634858913120422),(1426,1153054011731746992),(1427,1013430327111630998),(1428,1873559574775955536),(1429,7674638256169192398983),(1430,1031425481885761669),(1431,1612349146651205670),(1432,3375225),(1433,131951059410985),(1434,8117414159882596286597),(1435,1121497474433056916),(1436,1080961229026295973),(1437,8781650092015765151889),(1438,28992028766),(1439,9076883578782177681577),(1440,1139534415078768788),(1441,1153045214430232671),(1442,113812809744520),(1443,1108016365720871110),(1444,13960265797),(1445,16711868600),(1446,262468981064678267941168398340),(1447,1080994217999302821),(1448,633901773785977887723682726069),(1449,15384967400829514850324),(1450,120960574963893),(1451,1612350795918647337),(1452,25636380763),(1453,123314603042287727034376258),(1454,7822234720708013883476),(1455,1139540462862303411),(1456,42041703709569996652487871197344858257),(1457,13577312605488041033805),(1458,1130538760830238870),(1459,4169401057656674238496),(1460,1612349146651205673),(1461,3910984495093021786156),(1462,202317723689008),(1463,15089828501747556081668),(1464,118209647992979),(1465,32946918338680239438708780),(1466,13209309965288424726560),(1467,544953148775776276),(1468,1013431975909367967),(1469,262472608284894998395076755462),(1470,24092393494),(1471,549495785898303513),(1472,53332421550112),(1473,139102516822197),(1474,2941049),(1475,1531305792627163204),(1476,20803928083),(1477,20803952659),(1478,36875853429412795251048468),(1479,1531277205727518788),(1480,1585320401255964704),(1481,1950076232515371016),(1482,1080994217999442092),(1483,3579091739247865233428),(1484,207263780880409),(1485,25636356155),(1486,32039965719555534293139522),(1487,1612345298024710185),(1488,1135039063399170237),(1489,936862535100989575),(1490,20871757918),(1491,139102516822221),(1492,9150589481488032718968),(1493,20804755494),(1494,1108007568553951255),(1495,936845490254913669),(1496,12987016787981436035104),(1497,1612345298024325127),(1498,1657386792527913040),(1499,23690199062),(1500,66526963433497),(1501,120960574963733),(1502,120960709206197),(1503,8120885315),(1504,120960574709908),(1505,8523395679379461947524),(1506,9150431836806961201300),(1507,8892371093253319286929),(1508,9150553421901131186296),(1509,12544240884268098854917),(1510,210013029539887),(1511,3129451),(1512,33853944744784538091667500),(1513,68916594074378699415814276),(1514,7748142940296344128765738736795692),(1515,270233571506176020),(1516,210027525054511),(1517,945896810859050859097854951470),(1518,139104933036273),(1519,127008492937429),(1520,139104932995256),(1521,20804231206),(1522,13134536697925876686916),(1523,10330559509787811454981),(1524,544994935318528068),(1525,544994935452770340),(1526,6896281739058667973788143892611076),(1527,108211847827261846859669536),(1528,1603411766250586148),(1529,1603340847884836932),(1530,1513271053555212304),(1531,1603336998922854436),(1532,9445872513350387933372),(1533,33853944758301934177763377),(1534,1139547059999326328),(1535,25636462686),(1536,21476384800),(1537,76473266007791356970631330),(1538,108312969494662),(1539,210013029802063),(1540,1031445275242807444),(1541,1612345298225651719),(1542,14094897806459651350560),(1543,25300434976),(1544,10920657160112907026437),(1545,70730204196258027511496836),(1546,68916594074382001775902852),(1547,72845455265533977341075596),(1548,1819512527466668073),(1549,42540427923886377548694640211252445346),(1550,74962293223237856001622136),(1551,127008023117960),(1552,1117025213370474616),(1553,7674638256168252850309),(1554,633901773822875873974379053176),(1555,9445872508951535780027),(1556,1585320401323024416),(1557,53198639737299335484866695),(1558,130305886814344),(1559,8634058124478226407589),(1560,2941239),(1561,24092491814),(1562,14942340134597927993410),(1563,14610298741271156064322),(1564,9187532518028922773672),(1565,1139547611097309365),(1566,12986944723789791100945),(1567,103366442524835),(1568,74357461301979076122427542),(1569,564557484106178380711456882836),(1570,1080983771162443888),(1571,32988905996310),(1572,7859209291242790887558),(1573,8276134276315008738097187422486576),(1574,118211795656837),(1575,114362967720069),(1576,13758505093),(1577,127008492937366),(1578,1108003719927685279),(1579,114362498031751),(1580,118211459817607),(1581,113812742217864),(1582,10330361346455935025169),(1583,1026937276561686660),(1584,15385134050510751096882),(1585,5132058759699407531524040141357188),(1586,2292182188181463838263381710028846),(1587,9076838540037124849798),(1588,13960265861),(1589,1026937277233332422),(1590,633901773896568271928531820725),(1591,1139510223473770644),(1592,1468220762757849127),(1593,13959757895),(1594,792726454291169289),(1595,170431214927919),(1596,421967749342159459622477478531062644752388),(1597,11363649245956354228265),(1598,1441184869127495697),(1599,544988887400448032),(1600,8117526753722108256404),(1601,1153045214564835488),(1602,1153045213557817503),(1603,9335178533710866424028),(1604,1139534415078654100),(1605,9445872513900143747292),(1606,1914160141344555088),(1607,1026929028479910053),(1608,1914091971422060592),(1609,1085493418036592804),(1610,29319919527919614859411478),(1611,1540298698834763798),(1612,1603411766250586180),(1613,13577312604388260708369),(1614,8449491592453157060756),(1615,68623687457153195983484299110966116396),(1616,1085493419445756077),(1617,129757876101284),(1618,129757876101316),(1619,1108003720128938134),(1620,815243901531111464),(1621,1121527164602982497),(1622,18777495616067495222851165422361100332),(1623,33249260510085932839911446),(1624,9335174030110769250488),(1625,127008023118020),(1626,120960709206212),(1627,125908847075538),(1628,9445872506202488479932),(1629,76473450448213247631343792),(1630,1603340847884836900),(1631,1153054010859307168),(1632,1540278906820018201),(1633,125908847091925),(1634,4464575992129231691817),(1635,8449559153044570308740),(1636,3088695),(1637,9224493560170953719986),(1638,210014841978902),(1639,8120606742),(1640,9224480049372071608498),(1641,169328817643540),(1642,117112082899092),(1643,120960574963845),(1644,1400676115538296870),(1645,1261061223655587860),(1646,188572754436118),(1647,32988704538646),(1648,1121523316177100897),(1649,9445872508951536083125),(1650,9076838540038265700486),(1651,9224385468831423414426),(1652,139104933036257),(1653,1153054011597381808),(1654,1153054010859307228),(1655,14765695109),(1656,1139548161390158005),(1657,9335178530961012760608),(1658,132505044287624),(1659,12684566560),(1660,125908847075476),(1661,132506252247176),(1662,76473450434700800018350225),(1663,1108016365720846543),(1664,8449455563656138137748),(1665,130857387704535),(1666,120960574455955),(1667,9335137994716412084412),(1668,1116968032187777040),(1669,175924612169745),(1670,1040449725517054102),(1671,125908377288852),(1672,1139534415078768836),(1673,127008023093384),(1674,127008023019656),(1675,139102516822212),(1676,1085491220020125855),(1677,1139539913440993325),(1678,23018749974),(1679,127008962683044),(1680,1153060607593439420),(1681,1139548160517439581),(1682,1067478470241157318),(1683,10330568541177731350553),(1684,1860038328989302806),(1685,1108007568553951367),(1686,981901280825409620),(1687,1121518367436087431),(1688,131957436039345),(1689,8449455565305607004329),(1690,74357129229057803179778183),(1691,136905708413153),(1692,136905372737751),(1693,1400679964164538406),(1694,12618036870511105581135),(1695,5192923329041194579903115133526178),(1696,1139543212245663908),(1697,8707894651362471149736),(1698,71335072983966311997833381),(1699,8707894651363075195048),(1700,1153045214564941983),(1701,8707894651363075236021),(1702,1153060609539711157),(1703,17181909203),(1704,127008962543780),(1705,76473745654667421699965096),(1706,139102651064525),(1707,118211392823431),(1708,10603995169),(1709,7859069662060277170216),(1710,119860593524760),(1711,1053966022494265479),(1712,227055460081689),(1713,2793783),(1714,13577312605486631493677),(1715,124809670992077),(1716,1697904893777821703),(1717,1468229559052197894),(1718,1720563080654151702),(1719,1031448573509214404),(1720,8120582182),(1721,9150242661430939549736),(1722,139104932864184),(1723,66523809234966),(1724,544991083806138388),(1725,131957302001805),(1726,19931766822),(1727,1153060609606721597),(1728,923346238124064922),(1729,123314344747336099095494722),(1730,140754468642997),(1731,72544293960510362747142292),(1732,633901773527669423098173849748),(1733,32040076413534073967386690),(1734,29058572326),(1735,238051180060713),(1736,1153060606586691772),(1737,1153045214430232721),(1738,170428396429350),(1739,13209264929288661360678),(1740,1261055726097432584),(1741,13134590742771008118852),(1742,66498779337645340180627590),(1743,170430141087763),(1744,10773348927599706152964),(1745,262463237744553761984097738756),(1746,110025384171170425272369220),(1747,3210030734989714432004),(1748,1139548160517742780),(1749,1657386790648406055),(1750,4464598510126361813012),(1751,7464206541841843005539712053641282),(1752,11438233373678686634002),(1753,1040455223410417811),(1754,484580867991042345405566264820243863289892),(1755,210014103625815),(1756,30830486412040401280090116),(1757,12544168821175965876229),(1758,262472003526792244406432153644),(1759,11363577188362718978073),(1760,8634089656273022886021),(1761,1585320401457225760),(1762,139104932995287),(1763,1157562007659872340),(1764,117111277027461),(1765,252559716987521837668862312452),(1766,262463237744553761983627837444),(1767,18611342099260499994968268333337944110),(1768,3136216737648679845913),(1769,72846488530926476014780590),(1770,508963389520461862),(1771,810742502202318997),(1772,19948751844240868136501252),(1773,210014103593039),(1774,247607956756593339174915981316),(1775,29319808824936074953621524),(1776,210014103674967),(1777,3468379745756368805908),(1778,1008926177124515936),(1779,262470492037476332790507159556),(1780,7768425352015874300990411751727170),(1781,139103053660184),(1782,1697917539570728982),(1783,11363649242107862130708),(1784,828759099802173573),(1785,51177306242105847302383458256748167174),(1786,107598382897322867665838101),(1787,1040455773166313607),(1788,19949194593124084025966596),(1789,119687567288493311217205314),(1790,13503521126143398363185),(1791,1067476821644779680),(1792,1540284404713701401),(1793,262472306053471627631756091458),(1794,262474119257666047147430658054),(1795,170431214952489),(1796,2150158273491163044391430826115076),(1798,10330559516384411435016),(1799,163284389371945),(1800,130857387212871),(1801,8302003224201131196575),(1803,103374594950228147397926934),(1805,231997674965759239698600960165566782870690562478080018),(1807,995362044612575264),(1808,95668787273879),(1809,13134536697925339521029),(1811,1531345375045763140),(1812,8120942630),(1813,846777897163456563),(1814,123314344738327250707513410),(1815,1603336999258267693),(1816,1842030525804879918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692196,get4 s2692196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf94443828b03b9 0xc0c18288a11a36 0x19743768049114a 0x48409381050202) (w 0x17ac3d5868711ea 0x2c43ff82191206 0x30aa058c8df120e 0x4f407886e100ea)) (q (w 0x58c0b2881f0fba 0x226405987ff03d6 0x188c1c4844505c2 0x2c4460849d083a) (w 0x15242a7871511a2 0x237c48382191206 0x2ce13089c08163 0x15242a786410c3d))) (q (q (w 0xc0c17084d30b2e 0x240c2f987ab0dda 0x1ffc0b480490432 0x385a024c0b1120e) (w 0x2c60848047008a 0x19420f5c40509e1 0x1a7210cc37d1716 0x24da1c4c1c70ce2)) (q (w 0x14fe2bb83e59602 0x25ea2a4c607126d 0x6dc166454b81ee 0x1b862df85288a9f) (w 0x2702107c1c5041d 0x75c15347159762 0x1b6432e830114be 0x1433c41d78dda)))) (q (q (q (w 0x5ac68540059b62 0x1f760da81f68cf3 0x1ada3ffc0e71529 0x218635e881f831a) (w 0x221e03381070245 0x2282452c04f03c9 0x1346fc48a182ca 0x24a42078b0f08a2)) (q (w 0x230601b85f10f3e 0x10ca468c6371411 0x1c246fc31d17ca 0x1cfc24448f582ca) (w 0x11542288b6f08de 0xe64185879f1252 0x25d42078435086e 0xdd41a149038f42))) (q (q (w 0x2dbc381873f0912 0xd9c0318123020e 0x35ac22849078676 0x2826333807092f7) (w 0x19c4524be586fa 0x22965b7865108aa 0x12f4615cdfd0e2d 0x1dfc6158a429a17)) (q (w 0x346e2df862a9857 0x342e60c826d1a15 0x2b8e17984a515c5 0x2b8c6b5c1711015) (w 0xc742194ae38bd2 0x367c2a18de69bf3 0x1ad2705c1bf16d2 0x367c37e81d90a0a))))) (q (q (q (q (w 0x2c47058db90686 0x366423783990642 0x1a1c36c8435086e 0x1e8448f89750f56) (w 0x33041e0803713ee 0x24a40848919081e 0x36e270ac5f10f3e 0x385e06e80e30782)) (q (w 0x85470b81bd0599 0x8563d586d91c2a 0x24642078cc1006e 0x17c43cf89290212) (w 0x5940588be49c2f 0x366423783990642 0xdc21a8437126a 0x24642078cc10782))) (q (q (w 0x2b8c43a4e198212 0x237c54a8dfb10ce 0x247c28084f9067e 0x24642078cc1006e) (w 0x37407180d90212 0x1e7c494886d1c32 0x1b6434387a112ea 0x2b8e70b85f10f56)) (q (w 0xf0470ec0371b71 0x42448c840f1982 0x21b470c80dd01c6 0x1e844ba879f1252) (w 0x17c43d586d90d0e 0xb32571cae31c2e 0x33045718e17809e 0x1e7c36c89290212)))) (q (q (q (w 0x2b8e20785f10f56 0x1ac270cc06d03cd 0x122448187390782 0x10d421b839908de) (w 0x1ce63d08975081e 0x2ddc481cb6f1b05 0x103c21a84d7096a 0x38962f887a112ea)) (q (w 0x1154719c04f03c5 0x330271ac10700ce 0x42448c840f042a 0x8562f8879f1252) (w 0xe6419080b10431 0x10d421b8d9908de 0x24642078cc10782 0x40c37842198212))) (q (q (w 0x38e60848b0e9c6f 0x38ee31186030c51 0x1bc2671c63719c5 0xd9271ec1030616) (w 0x294446e87db080a 0x18c035806d09ae 0x48c5bb833b0782 0xc2c1cc810908aa)) (q (w 0x10d421b846f0636 0x1eac3438ae3081e 0x1e7c49487a112ea 0x79271fce390be2) (w 0x368471a4e4184da 0x1a6e34d88a50ca2 0x28f416681bd1b71 0xf0437787ab0db2)))))) (q (q (q (q (q (w 0x17c43cf892908aa 0x42471c86ef881e 0x229671f80e301ba 0x36860f18da103c9) (w 0x1bc271ac3990de1 0x845284e3f8042 0x390e22a81230782 0x389426b8021024d)) (q (w 0x10dc21a87ab0d0e 0x17c43d08975081e 0x11bc0848e429c4b 0x21b442f8ae31c72) (w 0x1e7c49487ab0d0e 0x103c21a84370732 0x22942f887a112ea 0x24642378e4295c7))) (q (q (w 0x103c21a84370732 0xb32723c1091c8b 0x36e4724cccd0a4a 0x252442f8e170782) (w 0x103c49484551232 0x37407187ab0db2 0x17c43cf810915c6 0x149431748a5914a)) (q (w 0x221471e8e4295c7 0x385e18588871252 0x151c2a2828f0f25 0x38f60918e451c7e) (w 0x38f418588871c6d 0x11bc44389291c2e 0x10d421b83990616 0x1eac3438e15081e)))) (q (q (q (w 0x17c43cf87a112ea 0x38b2443ce39114a 0x21dc10a4e158976 0x6f41a1421581ca) (w 0x1eac36c8a3d059a 0x33041e081090e06 0x103c2f8879f1252 0x39443b82150d36)) (q (w 0x1eac356879f1252 0x38e420780dd0be2 0x366210ac887114a 0x1a1c10a80e300d6) (w 0x2ffa10ac5f10f56 0xab234dc79f1292 0x23d2443c2e5032a 0xc8439c48f5808e))) (q (q (w 0x25d420780e5086e 0x21b442f85f10f42 0x38e410a88a510ba 0x24a43d586871c8e) (w 0x394436885f0f3e 0x1e844ba821510ba 0x38e239cc8a50be2 0x21b407287391c4a)) (q (w 0x229410a885d10be 0x1e7c236896e8e73 0xf0c6ed48a58be2 0x42c328837d12df) (w 0x11440268949006e 0xe64190840f1252 0x229458785f10f3e 0x1e844ba8437086a))))) (q (q (q (q (w 0xd82452c40f0be2 0x382c6dc4e178806 0xdec2a28793018a 0xc84452854706ee) (w 0x27dc3d586d9006e 0x25d421a84370732 0x24a4228804d0f42 0x2c3c20785f10f3e)) (q (w 0xdde2af85bc818b 0x1e4a1bdca0f0a6d 0x1c0427d48a5858a 0xdd423683430f26) (w 0x6fc52686f089f7 0x25bc7024a4d9c7e 0xac0f182c509f6 0x293471f89490de2))) (q (q (w 0x1ab41cc804d0216 0x1e7c49484510f56 0xdc587840f0be2 0x1e844ba8435086e) (w 0x316062840f0be2 0x316062869b0be1 0x360a27dc2d90f25 0x74608469b8ca2)) (q (w 0x7401381e692df 0x98c57c8dfc949b 0x9044608a4d04da 0x28f43178abb0786) (w 0x24a422887ab0d5a 0x25245cd8bff081e 0x31439c85f10f3e 0x151c2a28792818b)))) (q (q (q (w 0xeec1e185a09183 0x62c17282ac95f3 0x382e17283009823 0x2a543278a431832) (w 0xf0c302837c9c4b 0x1bc2716c62f0c5a 0x197408589b70322 0x24a4228804d0f56)) (q (w 0x10dc1cc8b0f0f3e 0x1e844ba840f086a 0x26da71bc0370be2 0x197471b8e39831e) (w 0x389271bc5f10f56 0xdc5cd8a5f0372 0x1343d586d90dda 0x2c3c207892908a2))) (q (q (w 0x17c43cf894917fe 0x38dc06280df01ce 0x15f431740c5818a 0xa2c0c589329c4b) (w 0x25c03049338322 0x38f61dd84de9c6f 0x122439d86f70649 0x129446c46f78732)) (q (w 0x390e2af851a8e77 0x182652186090f25 0x392e0f081b91485 0x38d621a8e35086d) (w 0x38e2726c4a51049 0x30647254e3981ce 0xa2c15382e505c6 0x38ce0238e329c97))))))) (q (q (q (q (q (q (w 0x1154025804303c5 0x9ac0b64e339c66 0x393e15283010606 0x1aea728c1711615) (w 0x20ae2db84691056 0x79214fc29f0f25 0x12dc37b4e5380c6 0x25d421a843708de)) (q (w 0x1eac32e8e390f42 0x392a72ac40f0be2 0x230435686ed1c9e 0x1a3454a864f0f3e) (w 0x35a472a80df1596 0x38e401b840f0516 0x3142f887ab0cba 0x1a3606284b70e72))) (q (q (w 0x392e5fb84690911 0x392c219831d1c29 0x644207828b1182 0x1cfe01b81790e7e) (w 0x12d46fd8d831bf1 0x37c0bc8a950e7e 0x35a43468191136e 0x103c1458e391182)) (q (w 0x19743cf80c5006e 0x1e8448f89750f56 0x6e452f468d8be2 0x37e625b80c48e7f) (w 0x37ee43f86371111 0x368419286f90d31 0xf0422a80430096 0x60008a510002)))) (q (q (q (w 0xa437cc03714a1 0x38e62ea85129c2b 0x79a5c4c10b1711 0x194401580211a16) (w 0x435e837d0f06 0x28f45c48bcf097a 0x24a43d586ad0db2 0xe64237879f1292)) (q (w 0x25d42078435086e 0x601b85f10f42 0xdc1368a4d01d1 0x392e2b681ae9a17) (w 0x1eac36c8b890ddd 0x98c33846ef8be2 0x1614074877d149a 0x6f40dc85431a16))) (q (q (w 0xb241668ccd0522 0x5b41814e4f806e 0x181c1038b6b0d22 0x2304615870b0f26) (w 0x96c131826b058a 0x740138a4d03c6 0x393c0868d0b1b4e 0x103c25e8b89147a)) (q (w 0x1ab436c86ed006e 0x17c43cf89490f56 0x1ce4062868d0002 0x81e024821a8003) (w 0x298210dc0491419 0x12417746918092 0x1c2e0248a4485df 0x32460c0491505))))) (q (q (q (q (w 0x124009400d8092 0x5e02480168027 0x304a506c0491835 0x12461c4a458092) (w 0x2a0e0248d3e94c3 0x357a4b6c04912d9 0x1246014c138092 0x306e0248dc09807)) (q (w 0x2a8a615c049185d 0x12411a4aa38092 0x8d638083428093 0x13ea074c03701d1) (w 0x7546fc43438522 0x30be006879489f7 0x261cc26d0b51 0x60ea80c5096e))) (q (q (w 0x1d6a119c2330add 0x304c0068d0b802e 0x207a69fc3f707d6 0x4c3bb481f8c9e) (w 0x1bba6afc00d002e 0xdc190831d1c12 0x31425e84bb0002 0x17c43d586d91712)) (q (w 0x9c5fb46ef83aa 0x10dc72786bb1b4e 0x28f45c486ef0866 0x252427d84bb097a) (w 0x1b643568975123e 0x17c43d587a10f3e 0xdc34680c5081e 0x600081d5042a)))) (q (q (q (w 0x17c43cf8949179d 0x1faa000c001018b 0x27d210ac0010e72 0xa2c6b444fb81ca) (w 0x30ba377c1790d1b 0x145239cc0170026 0x168a2b1c1a30ac6 0x5c3a349f58f1a)) (q (w 0x103c3774c2f801a 0x35a6042803e8ddf 0x32726e0c04708a9 0x4c6854c9d834e) (w 0x8741804d0b801a 0x1ada6fcc2a71be6 0x21fa704c2e305ca 0xafa727c7f701ca))) (q (q (w 0x142a72ac1850302 0x10142794e5789f2 0x2004072888889e7 0x220407287f89cb3) (w 0x3976044856e9cb7 0x397e0a58623010e 0x39861f7834706c9 0x7ea58ec40f1639)) (q (w 0x9d405a4e638502 0x50c0a581530d22 0x27405a4143810a 0x9dc13e8206816b) (w 0x391a732c1f702a7 0x4b410342198432 0x1a440a58145010e 0x399e1cc84369c8f)))))) (q (q (q (q (q (w 0xb0c2ec81a71cbd 0x18272fc2f3057a 0x1a42734c1c90142 0x22405f814b04ea) (w 0x3d43c04e6b87f6 0x1e41b24e6d81de 0x39c609587949cdf 0x39ce1728195054d)) (q (w 0x37ce6f982e30d6d 0x30ba057c0af02d9 0xb946ee416d8026 0xc846f34c2f8056) (w 0x20404e80b69bbb 0x4f609e82ef080a 0xdf273ac2611341 0x2e446e18b6f0776))) (q (q (w 0x12dc08c80e309be 0x6245f843bb861a 0x2442ec89b096df 0x52c15e8e5f0342) (w 0x862048c9170586 0x1b6434389751252 0x17c43d587a10f3e 0x26c612081c68433)) (q (w 0x2fc666682cd0a4a 0x161421982691055 0x191c3388785063e 0x71c34e86a30d6a) (w 0x14941208291009e 0x115466682c9059a 0x8d4350431f881e 0xf0c2928241038e)))) (q (q (q (w 0x2524000862f1576 0x24a42078451009a 0x8d658785eb0f3e 0x13c323869d17e1) (w 0x2c745c582cd01c6 0x225c3fb81090432 0x25243d586d90002 0xf0e25b85eb0f3e)) (q (w 0x161606e80e30ca1 0x1e844ba8001063d 0x1e343cf89491252 0x12f425d84b70f4e) (w 0x1eac36c8b89006e 0x2ed43fd431f8bd6 0x145c72184fd1002 0xe4c1cd87f9034e))) (q (q (w 0xa4328837d063a 0x39a416e4b0f8636 0x1e04051834900f2 0x514097812b1aba) (w 0x5c417983910036 0x10cc24086bb1b4e 0x1e844ba840f161e 0x12bc10a87a70f1a)) (q (w 0xf0c25e84bb096e 0x1eac36c8b89006e 0x1f9408680ff0bd6 0x28e18f8109100a) (w 0x13f44008afd0ff5 0x69c28b8e4309ee 0xdf432883210ff2 0x2c5421b831b0732))))) (q (q (q (q (w 0x42408688050146 0xdc5c4831f089e 0x25d43d586d9081e 0x17ac3cf89f70f42) (w 0x28e25e84bb042a 0x149c29586271149 0x145c27b84fd0ff6 0x194419087f9034e)) (q (w 0x8645c4844f021a 0xc2c1cc837d063e 0x36458a84370636 0x1eac36c840f0146) (w 0x1e7c4fb87a112ea 0x12f425d82150bd6 0x8562be862a8147 0x247c4ba84f911bd))) (q (q (w 0x2ba430286ba8433 0x28c11a43c3867a 0x130c26487388147 0xc7c08487ec8c4f) (w 0x13c2051c0a3046a 0xc0218fc63707e2 0x12ec6c548a58d9a 0x237e25b830b097a)) (q (w 0x38e257ec57d0b45 0xb22587cc8b0abe 0x2bc4d04b15889e 0x37ca057cbd9047e) (w 0x8645dacdf905ca 0x1a7403980af038e 0xe541d0868f0cc2 0x2a5456586470c9e)))) (q (q (q (w 0xdc21b80e70d76 0x1e844ba866d0dda 0x1b6452f879f1292 0xa2c2f587ab0cba) (w 0x42c25e84bb11be 0x1eac36c8b1508aa 0x24a4000828b0d1a 0x103c05185eb0f3e)) (q (w 0x297c4d8862e8743 0x2c5458e83a091bf 0x26c62618d5c8743 0x1b6414584b70741) (w 0x8d405185eb0f56 0xa2c0578bb48743 0xc741ce8393006e 0x12ec25e837d00e6))) (q (q (w 0x19743768001096e 0x1b643cf89490cda 0x1bbc21984fb0f56 0x198454a868f0c9e) (w 0xdc34680e71596 0x103c1d0843501be 0x28c2f587a112ea 0x1ce27c87e68003)) (q (w 0x1bc2000c0010469 0xaac1cc802b0a06 0x31400040a3886e 0x2be58388888003) (w 0x169a062caf50a69 0xeec22842359552 0x103c53287551232 0xe8631a8b10873b)))))))) (q (q (q (q (q (q (q (w 0x14d21ddc1a31585 0x124c3d844fb8b12 0x10dc56489348cc3 0x9ec379468d881e) (w 0x25cc660468f880a 0x182c2648c248ddf 0x234467e86370de3 0x300a4b9c90d05e6)) (q (w 0x25c13a80b71cba 0x3bc458868f0de6 0x342420289730122 0x245c40181650fc2) (w 0x140442b81d505e6 0x1a3e0b18001121a 0x25ce240800111c6 0x2c2a554c4c90f61))) (q (q (w 0xbcc46886370de2 0x1aea378c171121a 0x12ec25e8ac9863a 0x24406c8de30d1a) (w 0xbcc0b888030de2 0x2c2e24088e3121a 0x2c2a18fc4c9063d 0x25ce01b800112e6)) (q (w 0x1bc404880d915b5 0x129417981710d1e 0x238c4b988030212 0x246000890d081e) (w 0x1a3e25b8cdd1231 0x24440189738212 0x441140918002 0x12bc6a440918122)))) (q (q (q (w 0x1a145328e449617 0x2c5636886d712ea 0x36414488030592 0x2c7617982c30576) (w 0x2c725dac6371915 0x2c7600088ef034e 0x2432580c5771601 0x2c7601b8001163a)) (q (w 0x81a5f8c24702bd 0x4244014c259586 0x2460008091163a 0x309258ec34f1069) (w 0x9141798d33163e 0x194258fc1f903fa 0x3096487837d041e 0x14d2699c6ed0f21))) (q (q (w 0x2c7a6d3c62b0aea 0x14da4f7c1a713de 0x171c3e34b1f8496 0x13c6dc47c78e56) (w 0x1b6449482cd1982 0x37ce08487670ec2 0x330271cc6d10591 0x2994090812311ea)) (q (w 0x31a47ac1090d0a 0xbcc58440c78252 0x168a584c0d919e2 0x71439a4e5d843a) (w 0x56c38b4e5f867e 0x39e630382911cef 0x25244ddc9bb0591 0x1d8473ec6d91cf7))))) (q (q (q (q (w 0x12f425d8db50ece 0x4242078e79115a 0x15dc17782391cf3 0xafc15e81891216) (w 0x39fe27c80d91caa 0x216c412813d0fc5 0xb845eb816302ca 0x4242e988b5057e)) (q (w 0xafe6188b2e827b 0x62473c81c3059a 0x15dc27c8109027a 0x174c5838e7f1216) (w 0x23c430086350bfe 0x180431a880511f6 0x4f604880371396 0xb0a73cc239040d))) (q (q (w 0xdfc60a4e7f85e6 0x14dc1258d311492 0x1e40e68a07069e 0x1e0473689c2940f) (w 0x17f41798917140e 0x37a24e1c4290bc6 0x1c3c28586050862 0x20044e887b7123e)) (q (w 0xaf42fe81890512 0x36417989ad0586 0x3a0627c84b7081e 0x39be1a483ed1cdd) (w 0x26b419c8d5d1cda 0x18cc2fe8c3b13be 0x3092741c2f3122e 0x246424183210216)))) (q (q (q (w 0x1cc43b68435086e 0x1edc3dc89750432 0x3a04741880113a2 0x12dc3fc840f0852) (w 0x1fdc40289c30ff6 0x270e09e8091006e 0xb0c14a81a1040d 0x1b5c5c54e81857a)) (q (w 0x2392741c65111ea 0x4f4742c1090d1e 0xcf44a04e879386 0x57225ac4b507b6) (w 0x8641be415d8256 0xb242c288db0da2 0xa242fe8041140e 0x26b43c784bd0976))) (q (q (w 0x245c53588ad057a 0x10a446c810905e6 0x25cc06c8037081e 0x29ac503878e9283) (w 0x17f4744c2f3122e 0x3a2e21488db0bc6 0x279618e839f13c9 0x103c74584f90d76)) (q (w 0x149446d4e8b91b2 0x1e3c731862b140e 0x29ac04081b70b86 0xb2466082f3122e) (w 0x24a44a487d5059a 0x1cac39181650db2 0x12ec745843515b6 0x10a408488ad097a)))))) (q (q (q (q (q (w 0x281a731c037081e 0x378a503c5e30bfa 0x398c25b8e8b82d2 0x4f44e18e871282) (w 0xca45d0413d8122 0x22d428b89418a2a 0x69c2ff8b070b9e 0x15e40e185289387)) (q (w 0x2cde0d38b368af3 0x72416582ef1c55 0x1e3c03c81f9036e 0x42458a80ef01ea) (w 0x25cc06c80371082 0x270c0d38501100a 0x270e09e8091166e 0x2cde3c08e6d1129))) (q (q (w 0x25cc3c780ef1129 0x1e403f8d75166e 0x24409e89c313de 0x222c6ba888d0123) (w 0x1fb24e1c0010122 0x25cc43f4b378122 0x24459b89c31c57 0x1ec42c58b248123)) (q (w 0x182c2b28153040e 0x215c31086250c1a 0x129431b84031422 0xb3c000890d05e6) (w 0x129437849c38122 0x17641198da88de3 0x6245fb42338582 0x37407182331be6)))) (q (q (q (w 0xe44240840f01b2 0x10dc3e389e49423 0x103c35d81711422 0x243447188ef0212) (w 0xe5459447c78002 0x1aec2bb8219073e 0x24341798ac90f8e 0x12f44118037081e)) (q (w 0x200c08488ad0976 0x23bc47189c31212 0xe5604882cf0002 0x171c0278d9b1c09) (w 0x1d9416682c91982 0x1c8c39386d91252 0x42420784330e56 0x69404682328f8f))) (q (q (w 0x514020812b1162 0x5c406c85850296 0x2c40914233894a 0x1c8c36b86871252) (w 0x10d447a8e830e56 0xc841be86670466 0x4240ea840f063a 0x15dc73e40b191de)) (q (w 0x10cc3e3872b0e46 0xe5448682f30162 0x12f425d89c31212 0xdc20788ad1046) (w 0x238c47788030212 0x2c60008091059e 0xb345c580451bb1 0x19f40b286d90246))))) (q (q (q (q (w 0x24646b08de30e6e 0x1a3c05842338212 0x24416788030212 0x34240fb40b18002) (w 0xc0c180816504b2 0x8421b439583aa 0xb0406c82330246 0x6dc144839505c2)) (q (w 0x75420782cd0592 0x1cdc34386d90dda 0x42448c872f12ea 0x199e0b888228467) (w 0x8ba47acac10249 0x7240fb814b04ea 0x208c4588d7302e2 0x2b0c28b82070662))) (q (q (w 0xb042ee8295052e 0x75406c82f3094a 0x20aa117c1a710ae 0x1e341ca89c385fe) (w 0x1cac39381b70dda 0x2c5421b868d059a 0xe640848001081e 0x341c48484bd0d76)) (q (w 0x24340d3850105e6 0x11a4240800111c6 0x2434471822f1006 0x384447c43958002) (w 0x18ac49b8cc10aea 0x6dc2e189291292 0x10d416682c90e46 0x2424084840f162a)))) (q (q (q (w 0x140417984a51a0e 0x200c1178233072a 0x4471890d034e 0x200c08480b10d1e) (w 0x40488037059e 0x2c60228dca8123 0x2b1a117c639197d 0x424456423380c6)) (q (w 0x22b4585880c872b 0x18d43f68109094a 0x21fc44680011116 0x12946a449e58122) (w 0x2792561c6351423 0x2443f681090d1e 0x1dbc3de86308123 0x15fc228873314ca))) (q (q (w 0x238a318c33d097a 0x19824f2c90d0de2 0xca428d46618946 0x12427d4b0b8ac2) (w 0x128439c44fb840e 0x6644f14b258922 0x66445287ac9653 0x1cac32e82ad110e)) (q (w 0x10dc5a986e50f6e 0x2cde000890c914b 0x14da57ec26115f9 0xa7c3914bf78aea) (w 0x32ba14fc43713ce 0x10d2657c4bd067a 0x25d43c689271386 0x22b436886d513b2))))))) (q (q (q (q (q (q (w 0x394084880f1262 0x134c048840f100a 0x2cdc31c890b1166 0x6a4198851a9387) (w 0x378e1fb87b09ac3 0x37ce376865d1bf1 0x24a434287291c89 0x145a6fcc6c50d96)) (q (w 0x5ac5554e458b9e 0x398e08489309557 0x74a736c1690122 0x74e0fe81f9048a) (w 0x2012741cdf30f7d 0x270e4e188e512e6 0x10da743c57b1381 0x15ec6dc45038a06))) (q (q (w 0x3a3e1f887b09d1b 0x1f8a4bdc97b09b5 0x58c0b284af09e6 0x20140848931115a) (w 0x2012279c9c30122 0x13ce27988e51cda 0x7d24e1c1691cc5 0x379a731c1810306)) (q (w 0x2742736c33f067a 0xcec5fb4aeb95d6 0x1adc0ca8db49d23 0x1dbc35e86070af2) (w 0x1214241891f0e1e 0x258c657872f0e66 0xa2c25b840f1232 0x3092749c57709f2)))) (q (q (q (w 0x1cc43b6859b0c0a 0x1ee432e82190e1e 0x103c4e887bf0f6e 0x42c27c828b096e) (w 0xf8c2d347319d26 0x38d40158436984b 0x3a4e4ec89750556 0x5ac74ac2710609)) (q (w 0x4a434486929d2f 0xb94171819d0906 0x10d4001810b0c9a 0x25d474982a90556) (w 0x4a6207828b13b2 0x36aa326c09f0179 0x237c6e587bb0f1a 0x1a26323869d14be))) (q (q (w 0x25d421b8ac90869 0x377618e8ddc9593 0x10dc21a802b0ded 0x1b444ec89750556) (w 0x3a66145840f0592 0x27441be87e70f6d 0x200a3f3c4f90c62 0xc845944e9b8002)) (q (w 0x1c8c2928a329653 0x37a4219862f11be 0x37d41804a33881e 0x8ec376891f0ab6) (w 0x372c3df87b703fe 0x12146c1863111be 0x7542078a5f1466 0x191c34e81790ef6))))) (q (q (q (q (w 0x37c073868f021a 0x12147164a338122 0x29943df843315ae 0x1b4436b86d912ea) (w 0x1ecc5c74df5881e 0x5e46fa8a3316b2 0x1ece048868f021a 0x38b446f8a671461)) (q (w 0x103c1be8de90c62 0x2462519c09103aa 0x260c74b4a679a3a 0x70c304498382d6) (w 0xb1c739897b09f2 0x1b6432e89290e9e 0xa2c395872312ea 0x25ee1f189828c13))) (q (q (w 0x2b5c317852511bd 0x297c34e89291292 0x1c8c0cc86d90c8e 0x103c21b89e30e56) (w 0x260e347810b021a 0x191a4f1c6090869 0x1c4331868b018e 0x1cac171865d0b36)) (q (w 0x2f92063c4370756 0x594063831d0642 0x2b2433f81210246 0xa7c45240c781ca) (w 0xa3c6ee85c70b86 0x290c2a98afc853f 0x166c3288a9506fa 0x1cac17282e30cba)))) (q (q (q (w 0xeae6ee84370756 0x2b2406387890206 0x3940ea840f053e 0x370409140c78122) (w 0x1a2e083867f0e5e 0x22bc20780c71592 0x24240488e9b01ca 0x238c25d84bd0c6e)) (q (w 0x198a063c00109e6 0x7c038819d0d2a 0x676090812302ca 0x10dc21a80030ded) (w 0x67433f89751d26 0x103c1548ab905ca 0x10d2001c0e51bf2 0xa0cec4371b16))) (q (q (w 0x3a6c45781d50516 0x406384bb0122 0xaa46178ab88007 0x25d40ce40c781ca) (w 0x3a6c08480028d2b 0xc34a868a8007 0x22bc20784bd0976 0x24474d800101ca)) (q (w 0x10d419089028007 0xa34ac40f086e 0x15ec6ed4003896e 0x10dc4fc8d8b0def) (w 0x1cbc53289750f7a 0x394207891912c6 0x1e241d548a58122 0x229214fc29f1592)))))) (q (q (q (q (q (w 0x28c38843ab8212 0xeac48440a3886a 0x22bc27988e30c6e 0x3a2c0018e9b0002) (w 0x24474d80e50006 0xcec1ec83688007 0x49c56b84df00c6 0x25d434389290e9e)) (q (w 0x38fa1d5c72b0e46 0x38e2388c1070206 0x103c25e84bb1592 0x1b644a348a58516) (w 0x326a481c9190e6e 0x2fd43b14ad784e2 0x2e045ac816b0f7a 0x1ecc18e84311466))) (q (q (w 0x193c35081790e36 0x1c6e04880df01ce 0x27443f382190f6d 0x37d43444763881e) (w 0x754241843116b6 0x2440bc80e701be 0x1f9e2568e6a8f67 0x15ec6ed86d30d11)) (q (w 0x7542418d8316b6 0x28ca5f2c6510122 0x3a62304c4350c12 0x3a0c3164a338976) (w 0x322c4de860305c2 0x54c4174bf58516 0x33aa617c2ed0d22 0x157c6178c2702a6)))) (q (q (q (w 0x2b6c2338e029937 0x5943d8868d15aa 0x13c43f083f707d6 0x22bc20784af03d6) (w 0x7ae47181710212 0x7aa346c1091205 0x208c07288e3094a 0x5a449841eb8d1a)) (q (w 0x4279810903d6 0xe0488e9b0006 0xc27986350fed 0x22964528a3283d7) (w 0x7ac0728ad58212 0x13cc31a88970122 0x1a343fb41eb8006 0xc04881eb0c6a))) (q (q (w 0x2b6e25b81eb89e6 0x8d4547c16b151d 0x51a11ac3e304e2 0x2b6c4814ceb8256) (w 0x2b3436849038122 0x1cc474987b69a3b 0x362e145840f13a2 0x37d4391894911bd)) (q (w 0x136a6e0c40f0866 0x119c5ad868912d2 0x370418d8e611aba 0x5e40ea87fb0f66) (w 0x39c233c64f0d42 0x1f9c0858037021a 0x240c3f2816f0102 0x18cc400897b0f82))))) (q (q (q (q (w 0x7ac06c8adb0006 0x136e27987e90122 0xb941718c770d6d 0x1d8c3df8df30db2) (w 0x193c26d87b393a2 0x2b6c0ea80e702f2 0x42c086828b006e 0x18cc40080911206)) (q (w 0x182226dc4f30006 0x2a545f286a10dfa 0xc7432786470ca2 0x136c6c5840f1652) (w 0x13cc00186331002 0xdc481810d0216 0x182604881eb15b6 0x3a4c65587b7141d))) (q (q (w 0x260a4b4c0370ff2 0x362c3fd89690c12 0x754207880109b6 0x7ac27980030c66) (w 0x244145803715b6 0xe54481810b021a 0x1a4450641eb95b6 0x28443f244db967e)) (q (w 0xa7425784b71c9e 0x24407281eb09e6 0x12940b889b48c13 0xa7472788010fca) (w 0x24407281eb09e6 0x37cc0bc87629207 0x2744170810d0f7e 0xa2c1d087fb14ce)))) (q (q (q (w 0x393c2fc85cd0bc6 0xc14e81d51206 0xdc06f81eb09e6 0x1d8e304809101ca) (w 0x1fe464d8deb17e9 0x2004347810d0e36 0x7ac27981d50fd2 0x244072803701be)) (q (w 0x119a38dc7630c12 0xdc073868f021a 0x5bc04087e701be 0x18244bd87c10fca) (w 0x1fa406c871b0ec6 0x1ecc279809101ca 0x1a3c08681790c9e 0x18243b1871b0516))) (q (q (w 0x75406f80e7006e 0x194418844678122 0x12bc5058cbe8623 0x350441b83388c13) (w 0x31a41b081f103e6 0x2b220f9c4031346 0x29fc3978e9300e6 0x43408581f30676)) (q (w 0x1fec318860914ce 0x17e414585cf0bc6 0x10a43fb880117c2 0x119c0f58091081e) (w 0x1ce2798003006e 0x1a32304c4af1421 0x119c048807315aa 0x12046f44073806e))))))))) (q (q (q (q (q (q (q (q (w 0x36e471684db06ea 0x136e32884b70676 0x299436c87bd11bd 0x1a8426d8a310e6e) (w 0x2ca44c1864f063a 0x1fec2f187e912d2 0x1a3414581d5081e 0x1a3c085810d096e)) (q (w 0x360c4f1837c89b7 0x194454a831d0dfa 0x103c59489830c8e 0x1a3c085810d096e) (w 0x297c5718a7e8d43 0x4a4368872f0f6e 0x75420786310d42 0x43425b803708ce))) (q (q (w 0x4a604880730d1e 0x1a3409484db1001 0x24401b8073096e 0x119c0f584f30006) (w 0x4a62978e4480e7 0x17e42f1853f0ff5 0xa7c749876b0f6e 0x424086810b089e)) (q (w 0x103c25e84bb114a 0x1cc23381eb0006 0xa7e01b80910516 0x2b2226dca770ff5) (w 0x25d474980a30c0a 0x18c43df87b70cba 0x43408584db13a2 0x103c14f868d14ce)))) (q (q (q (w 0x1cc23381eb0006 0x28e01b80910516 0x294c14fcde91c59 0x2f94328831d06ea) (w 0x25a459489830d42 0x4340858d8b0ff6 0x28c25b868f0d1a 0x119c039828b006e)) (q (w 0xc04881d5081e 0x28e348862080e7 0x119e0c08d4110a5 0x10620f5c1eb0c01) (w 0x1b1419084db93ee 0x13e470782ab05be 0x24ca279c28b0322 0x1b641a1852f831e))) (q (q (w 0x114238dc72b0e46 0x262421a476394ca 0x63c188871a8f67 0x1cac32e82a90556) (w 0x154453d43118516 0x1c6e24084310c4a 0x14cc0db833b15b1 0xf5416e47e78a6a)) (q (w 0x2bb21eac58d07a6 0x94412a8257145a 0x13474648df8b26 0x1d8435684da9207) (w 0x13e40c885090ece 0x24ac5f144db8516 0x28c46db8e6c9267 0x25a4085891892d3))))) (q (q (q (q (w 0x25a62bb840f096e 0x25a246fc3d511bd 0x86453287bb1c46 0x1dac3b8876f123e) (w 0x25a627c840f16ae 0x2c544ec81911549 0x42440789838da2 0x1d943cc498981ca)) (q (w 0x268e39587270cba 0x42414589830595 0x268e4d184349307 0x260a4f1c0351559) (w 0x161c29b498381ca 0x1c02a8c149417 0x2be057887e945b 0x16ea533c22d035d))) (q (q (w 0x26142cd4a7b8b0e 0x6f4545498581ce 0x2be47024a7f821a 0xdb41ba829e9517) (w 0xa7e07381791b72 0xdd62898e4b0a2d 0x2ab619881ad0a2d 0x3542564c05b0a71)) (q (w 0x106256ac3310352 0x247c355876f1c46 0x64427c86d10daa 0x27c43cc4adb8516) (w 0x27644ba891f086a 0x27c606285388f33 0x1bca007c00f18cd 0x4ac04487b107de)))) (q (q (q (w 0x2b8e0a2814b025e 0xdda4c1c1bf1305 0xd1c50543778806 0x29661948a589417) (w 0x2c7253dc3ed14f5 0x29dc4014af980f2 0x2cfe7168a30963b 0x18543d883471419)) (q (w 0x18562e688570c16 0x12044ee86250c42 0x103c25b81691096 0x18545884a0d81ca) (w 0x124460e46158aca 0x185431285b50942 0x222c50688e30806 0x81a30acb1d14ee))) (q (q (w 0x2e6c35b4a0d8ace 0x1ef452f8e730372 0x1cdc53286d90cba 0x193c3d9829f1462) (w 0x12dc53f8191130a 0x1a3c085840f0516 0x261653b88ee853f 0x2ffc01b8e3d0d29)) (q (w 0x252439487551462 0x24e436286cb1252 0x103c0c880e5055a 0x3942588c169096e) (w 0x238c4838451095e 0xc8418e84811622 0x10dc21a88230636 0x1b2c49486850e52)))))) (q (q (q (q (q (w 0x103c07282ad0d8a 0x241e0c888af0a3a 0x200a573c27915cd 0xb8453b888b120e) (w 0x269230ac615130a 0x193c60c86b70b06 0x40c34a84370642 0xb9417183ab020e)) (q (w 0x39458881691272 0x12dc4578901081e 0x24a44a48b3e820f 0x2ca415586510d8a) (w 0x22b4085828b081e 0x41c40143ab896e 0x18dc44588ef11c6 0x33fa083c6150c66))) (q (q (w 0x5a442546158b0e 0x2b6c703469581ca 0xa7a483c7fb1097 0x1ce214fc03711e6) (w 0xb44057498587da 0x15443b28cbc815f 0x64415689cd0d92 0x2b6e2c585b4939b)) (q (w 0x239c47489830ff1 0x23cc4c489069307 0xdc4c1884b006e 0x267c4fe4907820e) (w 0x2bc4b987ec9307 0x2f42057c597120e 0x212c47c49078906 0x41c057888b11de)))) (q (q (q (w 0x41e11485bc815f 0x17342e78d47162d 0x18cc2fc86330abe 0x1c0d7499f815e) (w 0x350c08385149623 0x187c24c85d51842 0x1452083c55f0c4a 0x1ec258ecd430452)) (q (w 0x12b424c8c2115b6 0x1a446a185d51916 0x215c2af810705ea 0x188a057c99f015e) (w 0x3a42083c60b0932 0x270c4014adb836e 0x222c057863711c6 0x270c3f540af933e))) (q (q (w 0xb44583499f90ba 0x2cfc4cf8866967f 0x14da057c0af10e6 0xb1c2ba899f836e) (w 0x28c44fe862f0676 0x1c8c36c89291292 0x2f5259fc4b70e56 0x30443d74be58906)) (q (w 0x103c4d14bf58cba 0x252425b89fc9347 0x305620784350e46 0x2ac40f3804500dd) (w 0x1acc39b816b0d5a 0x12dc0c8803708a2 0x1cb422946b384da 0x36e4027804d14e2))))) (q (q (q (q (w 0x12dc01b826d0d66 0x103c60a87b28d67 0xa7e425829e8e5b 0xa7c3d9c84b11b5) (w 0x363c3df89d0853f 0x236447384b714e3 0x2da60ac29f11da 0x29dc60a4c1d87de)) (q (w 0x23da60ac0af0902 0x2ba454544f389e6 0xdc7198a3116da 0x1a9c39787890f6e) (w 0x120c279826d0f32 0x64420784b7090a 0x2a2e3c485a289e7 0x236c13685770f32))) (q (q (w 0x180c4d184f311c2 0x103c31286210aa2 0x2ffc02683aa89e7 0x24a425b8a311232) (w 0xc7401b86c51292 0xab43658729086e 0xf0a4d1c40f0322 0x236c13686591056)) (q (w 0xc744d188e111ba 0x1ca401b8435086e 0x1b2c4fb89490f1a 0xb8415686c50d92) (w 0xf0e207819109e6 0x18842a886031371 0x19743d744f38c4a 0x258c395818b009a)))) (q (q (q (w 0x103c21a872d14a6 0x34f4528404d896e 0x2d4c49481e70056 0x1e243c380630d5a) (w 0xea42d180b70f22 0x18743f88551076a 0x1f5c136889b11d2 0x23b425b8577046a)) (q (w 0x1efc19f8bf48317 0x62c30186291476 0x27402684850906 0x13cc17086910472) (w 0x8d440c87d702de 0x239c13684b70aee 0x211444d88ed11b2 0x103c53b83c311d2))) (q (q (w 0x38ca026cc15015e 0x1d840bc86ad1252 0x1acc38d8d830ece 0x12dc27985430af6) (w 0xdc06f80e7081e 0x62e136819101ca 0x23da11ac6e50601 0x15dc27943b59096)) (q (w 0x62e25b826d0316 0x38cc0f38a8f00dd 0x1e74353872f0e9e 0x103c25b818b05c2) (w 0x39401b80df01ce 0xed43d9826d0322 0x29dc72d829f0862 0x1360578c15009a))))))) (q (q (q (q (q (q (w 0x1be479889f1311 0x18943cc85511515 0x36dc2828e6c8317 0x25243b2828f0cb2) (w 0x1b143648b8d13ee 0xb844e682ad0c06 0xc2c190831d0316 0x103c27c857713ce)) (q (w 0x1fea0c5c26d0322 0x12941da818b00de 0x2c0c26186fa80df 0x20640b88a11190a) (w 0x2bc53b806f0317 0x248465e406f809a 0x180c1468e7683cf 0x15442aa861d0382))) (q (q (w 0x15dc3b481e70a82 0x6441da826d09f2 0x29dc3fd818b006e 0x39c057840f094a) (w 0x13403780e501be 0x29dc398886a809b 0x21c4434885f10da 0x5fc261816c80df)) (q (w 0x12940b88a111606 0x1324275418b9016 0x62c433428f87d6 0x3943f5406f80de) (w 0x2bc026806f0317 0x1be1ee84de809b 0xa7e5ff8ac50a09 0x103c1458a7f0755)))) (q (q (q (w 0x6443968485096e 0xdc25b8191053e 0x2b4a1d5c9c30ff2 0x10da1dac06d02ca) (w 0xf0e190842d1452 0x6e4279c64f1c11 0x2e2471983010d67 0x24a435586e514be)) (q (w 0x1b1436489d91256 0x103c1458b290556 0x225c46e826d0322 0x18d41d588e111b2) (w 0x2ac21d5c04d015e 0xa9a38dc1b91afa 0x29fc3278e0912ca 0xa2c0c8826d081e))) (q (q (w 0x15f4743472d8e36 0x12dc14f872c8f33 0x64401b80df01ce 0x237401b872c853f) (w 0x1e7411a472d8c6a 0x193c1be8e09063a 0xdc06f80e702f2 0x6f45118946846b)) (q (w 0x9b438d8235021a 0x237439684bd0976 0x39c31a8e59053e 0x2bc1d58e5b01be) (w 0x1b643444235809a 0x15ec6ed87bf0e62 0x1a84086810b07b6 0x21b42078b290d1e))))) (q (q (q (q (w 0x25f4434887110be 0x8d40c5844d10ce 0x136057804d0c6a 0x15d42bb8cab0ff5) (w 0x8d616886008317 0x297a14fc78d1871 0x15f40dc862f0da6 0x1b4c4e843ab9c12)) (q (w 0x18bc67088f68d13 0x3a4c36887b71c0e 0xa2c3478a7f0216 0xdc25b8501081e) (w 0x1c6e46f8caa8d43 0x26943db84d91599 0x9b42bb89d1140a 0x1ae46c184348e5b))) (q (q (w 0xb8c0dc83110af6 0x297c5ff862f05ca 0x1b9436887b70602 0x29fc538810b1d26) (w 0x1a84136828b0d1e 0xdc25b8501081e 0x49c38884368d43 0x24e4207867d0e46)) (q (w 0x27f41728a1a8e23 0x12143888949193e 0x103c0b486951bbe 0x21c43f58037096e) (w 0x1a5628086a110da 0x38d418d801b06e9 0x236c18884fd086e 0x22b453f8a710216)))) (q (q (q (w 0x219c280840f0516 0x2dca350c8dd112e 0xc440ce4711872e 0x43474986d11c0e) (w 0x12ec1458a330216 0x225c46e86a1097a 0x103c34a88e110ce 0xeaa188c6350a02)) (q (w 0xdc06f80e70c9e 0x12dc53f43ab896e 0x15140ad8bfe8d2b 0xa8434a83ab0a8e) (w 0x240a0adc4b7081e 0x28c448c862f13a2 0xc0437189291292 0x37c073840f02b6))) (q (q (w 0x1fac13684b7006e 0x393c18880e51cb2 0x13411a86350622 0x388c34d404d815e) (w 0x2e24487820f086a 0x24a44fb8975123e 0xc0437186e51256 0x7820adc4f9081e)) (q (w 0x83c2bc8e23103e 0x29dc3968882841f 0x8d625b8889081e 0x5a41ce86eb0609) (w 0x8d43f684b704da 0x189a11ac889110a 0x2a82188c4ef1606 0xeae36787bf0b8e)))))) (q (q (q (q (q (w 0x29dc44181bf0c5e 0x2844406462790ba 0x189e43f8627095e 0xc466428b250621) (w 0x8d453b889d0c4d 0x2be026885d015e 0x2bc3f686351c55 0xea43f8404d809a)) (q (w 0x8d63568e52815f 0x3822057c0af0c39 0x1ab4526462784c2 0x1a6e30488ac8d2b) (w 0x12b41fd8089076d 0x2692350c56b0652 0x1b3e25b8b671626 0x22bc48089891005))) (q (q (w 0x1cc6026888b10e6 0xaa23d7c9831435 0x20da3d9c28b12ca 0x5c470947d78c6e) (w 0x119e0c38466903f 0x2d321bbc63706ed 0x179c620430f861e 0x20de61f8e809057)) (q (w 0x3192425c30d1c09 0xc34736489b8a82 0x240e0868e5e91d3 0x365a487c3771975) (w 0x64420c49218386 0xc361868e2c8833 0x2b8a49cc2cf1cfd 0x2c0a1496382de)))) (q (q (q (w 0x14162828db48287 0x29aa0f9c63703e5 0x2f0415e497d85e6 0x260e17980f90956) (w 0x50a186cbff0619 0x178c2fe414382de 0x268e31a8a769313 0x83a4dcca2d0a61)) (q (w 0x27dc49987651b3e 0x1c9c36c86ad1252 0x13e40df872b0e46 0x157c6a58b16841f) (w 0x1ba42a889f49267 0x26e453d49c38a2a 0x37941f683471416 0x18cc4d189df1876))) (q (q (w 0x387466049b99312 0x1b64494868b1712 0x1cac39189750d17 0x12ec25e83c3033a) (w 0x26e447088ad04da 0xdc207842911b2 0x1a3c4d188dd0a3a 0xca461549cd8212)) (q (w 0x3294651860b13cf 0x17f42af89330c2a 0x27d627e85e30c66 0x2bb4633805b11bd) (w 0x13f42f183471676 0x2bb402d81589447 0x4c41c5834f012e 0x37943058499025e))))) (q (q (q (q (w 0x2104350816f1446 0x1f5425781319346 0x2ab44fa864b115a 0x268c40b89cd09fa) (w 0x566084868f089a 0x10d448c84690d75 0x1b5c4ba821914ca 0x6fc16686310da2)) (q (w 0x103c46d88dd11b2 0x206a35dc1090d1e 0x58c5a1469b8d36 0x1a1453289351232) (w 0x1a6c0df82cd0dae 0x1aec31a8109094a 0x16d412582068d37 0x2c5416646bb8b7a))) (q (q (w 0x236c46e8935837e 0x273628081090d1e 0x2734511c6351a99 0x56601b81590d36) (w 0x281234dc63314ed 0x20041368b5b0af6 0xc843288d830d36 0x103c21a84370906)) (q (w 0x1b3a4e6c4b70ffa 0x237c400816304da 0x1fe427e8cab13ea 0x43408587e5139a) (w 0x1fdc3478b3f01fe 0x103c22685e31346 0xb6451f46cf806e 0x63432786b70522)))) (q (q (q (w 0x15440ad8a8d0326 0x160451285b504b2 0x43408585f50aea 0x6fc31984b70d1e) (w 0x35741f687f709f2 0x277c3fd87fd0ff2 0x18cc6a686331876 0x130c24884ea82b7)) (q (w 0x1b3c01b815a831b 0x1aea0adc04d02b2 0x35742ea83ed0f8a 0x30ec4ef861f184e) (w 0x157c31987e905e6 0x56e026815902b6 0x1fe440089690fed 0x6722fac7fb0ffa))) (q (q (w 0x3754318820f0976 0x17d40df826d09a6 0x1fec3fe87f91002 0x12dc3964631881e) (w 0xeac4e846bb881e 0x120439243ab8aee 0x1c9630f86210aa2 0xb8415a89c30601)) (q (w 0x18042e685cf0e4a 0x200413685770bf2 0x56c318840f0ff6 0x13401b81590d9e) (w 0x200435d87f68c63 0x56c31886350ff6 0x56602681590d9e 0x22b443384af1585)))))))) (q (q (q (q (q (q (w 0x1fac40581090d1e 0x1c442d3415982b2 0x18943068a0c82b7 0x16ea318c6910c42) (w 0x24235dc3ed0b16 0x1ff403946cf910a 0x151c2a2871c8e23 0x1a3440788a50db2)) (q (w 0x1a3c01b840f0516 0x56438886cf0212 0x1c7646e80908d1b 0x24614e87fd0121) (w 0x424347829d0e39 0x1a3404882cf1aea 0x2624444409182b2 0x2c0c4d841599106))) (q (q (w 0x12940b88a1102fe 0x1c762618aa88d1b 0x24448080030e61 0x1cb62ea86228e4b) (w 0xda429b83cd0b25 0xd3c0e680611cd2 0xf36001887280c3 0x208a452c06318e5)) (q (w 0x3872378c7250de2 0x200a46fc57b0aee 0x24221cac091072a 0x1a3c411872513ca) (w 0x25a604888030212 0x1c8c4ba820f0d15 0x9b41e1819d0e56 0x24044b483cd081e)))) (q (q (q (w 0x200c084868f115e 0x2441ca84bb097a 0x1a3c37888e2833b 0x83e04888030212) (w 0xd3c1cac1cf163d 0x2ab43e288b1050a 0x24d447c43c389fa 0x101453586f30786)) (q (w 0x21cc16a864b0fc2 0x238c41188af1202 0xbcc0ce88ef0d1e 0x200c0848725041e) (w 0x24448080030122 0x15340de884a8123 0x1e34166845516ae 0x1ba4495892913ee))) (q (q (w 0x12f420786e30dca 0x320cec8ad0976 0x3872107c3f707d6 0xaaa1e1c455037a) (w 0x1ebc18143cd831e 0x153602a836488ab 0x114a345c58b040d 0x86453288e90976)) (q (w 0x1cd416686d10dae 0x23644dc88db037e 0x86646e840f0852 0x42437785c715b1) (w 0xd3c0e78aec8ddf 0x2d841908e26839f 0x2cfc07482f302de 0x36420787f90bea))))) (q (q (q (q (w 0x1a3c08680c3053a 0x1fac4bd87c10fca 0x3a22fac801096e 0x62c31787bf0d2a) (w 0x12dc400826d053a 0x17d4347810d0186 0xc04111819e8beb 0x1a6435586e303c2)) (q (w 0xb3432786d51256 0x67e46d81bf1206 0xc840c9801d1569 0x173c49987f901d2) (w 0x29dc2fc87fb0b9a 0x30c14e86330c02 0x1fac2fa868f021a 0x862074c03712e6))) (q (q (w 0x64e179863317f2 0x236c3e383471691 0x2df45ab421991ba 0xfbc10c85f5837e) (w 0x120424c84ad1bca 0x58c0b287d516c2 0x237446c819d060a 0x219c470826d05e6)) (q (w 0x42445684bb097a 0x1b40b288f4833b 0x13f455681308433 0x140410c87d5033e) (w 0x9b440b84af033a 0x4240c988e1115a 0x1fdc43380e301ba 0x13414e803701d2)))) (q (q (q (w 0x24406c840f089a 0x4c6198836681d3 0x96c1318b9b16d5 0x1ef40b48a910606) (w 0x200c072839d0dd6 0x12dc43989010122 0x3a5a074c0e911c6 0x64e0b583e31302)) (q (w 0x4ca0cec09f1839 0x1894557860d0462 0x5c4278413393be 0x13451180e8833f) (w 0x129409989ce809b 0x278c6d4413385e6 0xbcc2528d870296 0x36433381330c6e))) (q (q (w 0x1cc402680e90122 0xe765f882dc8267 0x13c60b8871d09e1 0x273c2ec82d50579) (w 0x394252888b05e6 0x3a404880d91006 0x1e5c3d84667809a 0x8643f086a112c6)) (q (w 0x22c41038c130212 0x514097812b025a 0x1294136885702e2 0x6ac0d6882305e6) (w 0x36440182f3178a 0x242443981330122 0x13407486670c6e 0x1b8449b404d8e62)))))) (q (q (q (q (w 0x31da099c1bf01d3 0x132333c581174a 0x394388468f8d9e 0x1a3e02680910d1e) (w 0x13434782cf17c1 0x69c50387808d2b 0x1fec49c81a512fa 0x364167842912e6)) (q (w 0x1a66026868f0122 0x236c1798d011d11 0x24406c84290d32 0x1a54026868f059e) (w 0xcc403c83128d2b 0x1a6664e889513de 0x151c46e8b7f0ff9 0x395434a8699027a))) (q (q (w 0x1a3c04880d9059e 0x2c24048413d809a 0x13409e868f059e 0x4f62b78c028123) (w 0x1a3e13482610d71 0x13234ac2f3106d 0xe04889010006 0x28c455d8adb0c5d)) (q (w 0x1e7c4a48929096e 0x124426184ee809b 0x1a661f589968123 0x328a001c0010005) (w 0x2a0a367c4fd1a8a 0x165c233855f094a 0x2bcc10346f18c6e 0x3418c471185e6)))) (q (q (w 0x1882392c013002e 0x3fc4a347318baa 0xab40cc87ac8e6b 0x268c45c4797910e) (w 0xdd401c8c888f5b 0xdd627e832d145e 0x1b3e2af86cf1a0d 0x274a3d7c3f309d9)) (q (w 0x4823e3c0f10842 0xe42254837922a 0xc0c31383049097 0x21407b814a8c4f) (w 0x240e11881b4912b 0x48ac1f51be2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,16979255381),(2,767548818697252895871090081796),(6,119860593524869),(7,9076838540037124849811),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(26,125355601207437),(27,67),(36,1040433780048076967),(38,1697984059621957714),(48,72544072333835562562683015),(55,12986944728737727643665),(57,92915846799445),(72,9445872500154771439775),(81,9445872513898734010530),(83,549707643026093256057979797638),(84,495449291633590304),(87,77380587633869427754893521),(88,252559716987521837668862337028),(89,2292174755704676234238832587186220),(90,53199193144132843315757192),(92,7674638250120938897544),(98,74357793383910846921818278),(99,419244493120719170420333786172812253347846),(101,7342691439533838475398),(106,12081062043),(107,125908377272518),(116,14094924823110485860390),(118,25389877416323669033009156),(131,139104060399804),(148,9113723005591992344745),(152,125907370049669),(153,14094924823110485860393),(156,7859141737249454235781),(158,626470203840285498540880658594),(159,66800826099900788803485832),(161,5131994374424140808038049784070277),(166,9445746397715132317841),(168,8228238752157246062732),(169,1085469776657326242),(172,76473745397935297656569908),(173,61146779990771098353455371528865972268),(174,8191210140627843047566),(182,981897982156013608),(187,959382182505652371),(188,15089819494550180372486),(189,9445818463007295275182),(190,8120606758),(191,1153045214430617760),(197,9187509935151881396248),(198,9445872500154771832991),(201,62128917282833),(205,881501563282706316697627066372),(206,7637672709877039988872),(207,9445746397716005126303),(215,810742502202318980),(216,1026915284316102788),(217,1026919682362613892),(218,1026919682631049348),(224,2150190453584585897409895756611588),(227,10847144907794660253702),(231,1121523316177625223),(232,95668787273862),(233,8486331029157569429638),(235,1950091627557437481),(238,3434430467545675139617442544597636995849723910),(243,34156213174254881670037540),(245,9187307303954639675477),(249,626470505997975948301130211497),(256,8412530502476195242009),(258,103911969390624),(259,102266259734690),(263,123709689569413),(266,210014909112367),(268,216195323780055057),(269,9445746390018014355616),(279,1121528813467713696),(281,617014041818374166),(282,1950133958419488806),(287,170427658133519),(289,15680227885003563122702),(297,1139534415213011140),(302,121510397911126),(306,981902380337037398),(321,66527366266921),(327,1153045214430617759),(333,102266662445202),(335,1914091971287842857),(344,102266997989525),(351,1400679964164792358),(366,8191138083033805144206),(367,30528992813381748808515604),(375,103915996954786),(376,9445872508950931742893),(381,1564830),(382,1035950524204638342),(388,80273342496835),(390,1837678660996923463),(391,32039670540121858879045636),(392,77380587521246447157895220),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(399,76473450434699699634307231),(401,3099395315889445421062),(402,1459221259950268420),(412,1026937276964839556),(416,1468220762757849094),(417,1860040527677202491),(428,1035945575865442438),(439,1085493418707820751),(441,138003609215111),(442,76473081517835373134643368),(443,1139543212245655728),(444,9445872513898733904027),(445,1720502064537452638),(446,15053020595190753755202),(448,923326993851793540),(450,932334193106534532),(452,262474118076930293647676858374),(453,986377388634980484),(454,53332152811545),(455,119860593524899),(458,1040440377453437063),(462,8191151593832687255694),(464,1139548161390158012),(465,126941195970631135958433804),(469,62129319952422),(474,1771072098453726330897),(477,1139536614974136489),(481,56826565841011078729856006702510522372),(486,11363433067675876753413),(490,8818584112557280452758),(498,14094924823110485860422),(499,118207567093831),(524,886454532439467931273647169540),(525,14351972260597132320786),(534,10920927381589449711621),(544,125359158239381),(548,1130524467044843668),(554,423371353878691860),(556,8892253978219376681096),(558,122060220711062),(561,123709488226454),(563,139103590178928),(567,1531276106215890964),(571,1121527164602957921),(574,123709487833223),(581,17614157431096058850378155918396276740),(602,34155954870289456265691158),(615,53332152991766),(621,3984960646211776618500),(632,633900261816956547207403921528),(633,262463237855265752722788368388),(637,609139345632452554493869236386),(639,15436906723),(641,102762421355449467036540948),(642,59152937974807478921969944492704645156),(643,130857387729111),(663,6287809440369762416709180925820934),(664,101716705206406),(667,130857387475110),(669,8523422683936004055175),(671,1720571877821046854),(676,210014305050683),(677,125908847075461),(678,936857587298918535),(679,20805115926),(684,1639371844329701420),(685,1639371844329504812),(686,1639370194458083372),(689,1085493419445690537),(695,1080994217999302828),(696,1135039063399170220),(697,1135037413527748780),(700,1612350795918622767),(706,15089819494548301324294),(711,131957436235982),(712,131957436235950),(713,131957436039342),(714,131407076245678),(717,11363649242107861958661),(718,519970234150792705786515481399957096087596),(731,1657386791655301168),(741,1544801748974714930),(762,508963389520027670),(765,1153058410314768553),(766,1139547611433148600),(772,1153060607928557663),(775,9076816018191502762162),(778,1108018014988288207),(787,14906410425567597207584),(792,9445872508950931685538),(801,170427859386390),(802,1031448573777313925),(803,1769950938648330244),(804,3449113),(805,22541666254865),(806,62871780364728738858016904),(807,1823994134176776196),(808,1842008532686258180),(809,1013431976714305681),(810,1445673074249875476),(811,106389641590200916993515552),(812,1612350795918647366),(813,391858252255903769),(814,3547445),(815,1855536378965319712),(816,1117016417478754424),(818,3252489),(819,56631157473327),(821,3350799),(822,3547409),(823,1751958533056086060),(824,1769972931565568044),(826,1585320401323089945),(828,175928370339857),(829,3350807),(832,216190375977730068),(834,3514649),(835,3547417),(836,170981642264670),(837,8892407117650882560162),(838,1153060607928557592),(839,1842034377115516977),(840,139100905914530),(842,9334881263145949929620),(843,127008023158934),(844,1013430876330262687),(845,139104932995303),(847,3252519),(848,139103590523025),(849,3350823),(852,10330415389651463372805),(853,3481897),(854,3547433),(855,15237506027234533883918),(856,14352044320389790793794),(857,2150098844510337023798629854396420),(858,14499618272979467206722),(859,1819512527466643500),(860,1842030525603495980),(861,1153054009650970799),(862,14942340130748496445506),(865,11252991316006586122306),(867,10921215611965601529864),(870,210014908588079),(871,626470506182461410585037144232),(873,3137847),(876,3547447),(878,210014908981327),(879,3350845),(880,1612356293946564646),(886,3547457),(887,3800421137436423536665),(888,9335137995816192188585),(889,74961075454362627395952760),(890,3252549),(891,210014304919631),(892,32040223973969267557703684),(893,1026940575633997924),(895,3252551),(896,3318087),(898,14647120165776485146642),(899,15052948535398095282194),(900,8117414157133750108307),(901,9298240002969432588484),(902,138554573168781),(903,1878068121400131634),(904,77380587498728999716487330),(905,277330608654923736974124138512),(906,3925084980185476497832361012339842531199385632),(907,25636487227),(908,3318097),(909,41377089719107900363156569928919859297),(910,9150598493085333971064),(911,207264854622249),(912,3318109),(914,124809201172684),(916,3514709),(918,1139540463332327612),(920,1153060608063275196),(922,20804984885),(924,981897982156111924),(925,1139536064882180192),(926,3318111),(927,170427859460137),(928,80273342496875),(931,756685010740740136),(932,1026900988382969956),(938,3514721),(939,954843394345042004),(941,138548264091780),(942,1080944183911415920),(943,963850593599782998),(945,1932095923027591238),(946,3481957),(948,33249260523574189116170278),(950,3449191),(951,3481959),(955,1035908187637710950),(960,80273342496792),(965,34156213174254881468710950),(966,3481969),(967,1008886589873487968),(969,1860053722890649650),(970,810728206269186100),(971,6247244631740855176926266120110086),(972,279808000481105357465559973932),(973,66524480405536),(974,15385039458423552778281),(977,3449209),(978,9335065928322052685958),(982,9335174024612069245012),(983,8302034753246746378385),(984,1117012568181407864),(985,32988905996308),(986,1085493419378278533),(994,1139536614974202029),(995,16980287635),(998,122609439654024),(999,60479649800217),(1003,1139543211977056432),(1006,564555066070044689668406050948),(1011,609138438938087789090121859094),(1015,1108007568822427798),(1016,77380587633869427754893516),(1023,119989023840511190087385094),(1027,125908511531156),(1031,170430141210649),(1032,86871217586308),(1039,1013428127954239647),(1043,20871856238),(1045,8523395679381877997718),(1047,9445818463005751771311),(1048,77380587588826834210037908),(1050,1026937276561793160),(1051,1589788262325731348),(1053,139102651064468),(1055,1585381974309847072),(1057,125908377297060),(1059,67077591679014),(1061,990909029164556421),(1063,2150190453584401461496005454520324),(1064,9261373532570748764310),(1066,1441205211099430937),(1068,1139534415213011092),(1072,17614319690372888063741565640026431525),(1079,7748152847443435870651825453908012),(1084,1153060607123661005),(1091,1387164214124453908),(1096,828761848245551251),(1098,8117526762517664243845),(1100,8120664096),(1101,279807395833728110513388732462),(1102,1080990366486618164),(1104,66528036986897),(1105,1013431976714674336),(1106,13959225353),(1107,544953148775759880),(1108,9445818456959444811983),(1110,51682885672982),(1112,1116972980930379896),(1114,1112492474403037348),(1120,77380550699847784177729740),(1128,1139548160853287093),(1135,4169464099250867585028),(1140,262474421489161483201370275844),(1141,2292174757820739162940200808988716),(1146,216190375977730056),(1151,175929444237353),(1153,1067478468093321348),(1155,2271899775857433903283341997129772),(1159,9335137992516516233392),(1160,1139548160517644476),(1161,2892073),(1162,71637267356225689452093606),(1163,846777897163497605),(1164,1540282755446382614),(1165,25636356179),(1166,923334691372802184),(1167,3416421),(1168,1612459097813557295),(1169,17181909207),(1170,11363577188362316300313),(1171,1387155418501259289),(1172,3383639),(1173,3383607),(1174,18857902102),(1175,238708374114582548),(1176,382835107532316694),(1179,210014909112423),(1181,27716730902),(1182,23019110422),(1183,1540282755446104086),(1184,76171182104325591295041700),(1185,138003474981012),(1186,1720513061868585126),(1187,20804182038),(1188,3383679),(1189,117112082432133),(1190,117112082702469),(1191,23690330206),(1192,1067469667436363860),(1193,136905707921577),(1194,1153060609405583580),(1195,1612349146651205702),(1196,3137913),(1197,3137657),(1198,2629753),(1199,544988887534764064),(1200,1153045213625295008),(1202,20737130544),(1203,12950091770787864870978),(1205,549492487162134560),(1206,1121523316177952936),(1207,1333088032240345093),(1208,7932847631706153353351),(1209,53332153114649),(1210,3416405),(1211,846777897163571333),(1212,1139543212245663940),(1213,62128917299217),(1214,139100570427539),(1215,1108012517094514854),(1216,1445708812874547232),(1217,139102516609205),(1218,8892312543159427432500),(1219,127008023134358),(1221,262472608284849956897687650308),(1222,14094852763866106617878),(1223,74961333834901890245099640),(1224,123709354033357),(1225,66524010545172),(1226,130857387614374),(1228,4464603011528778162208),(1229,122060220391559),(1230,140754199945385),(1231,130857387474983),(1232,8120565792),(1233,139104932913377),(1234,60479448154144),(1235,67077591662624),(1236,2629943),(1237,27491012231200),(1238,1112492474403037332),(1239,120960574922900),(1241,9445872508950126370961),(1242,1153054010859290784),(1243,169328347742228),(1245,210027525554198),(1246,9445872508951536042172),(1247,127007552766087),(1248,262470492037476332793191841836),(1250,968383332164452484),(1251,8117490733720645353617),(1252,120960709206164),(1253,16711999672),(1255,1153060609606779061),(1256,210014305050718),(1257,139102516822164),(1258,27917778976),(1259,13758939272),(1260,3416373),(1261,9445872508950931939516),(1262,1153060609002676412),(1263,140754468692149),(1264,25692699239112873404039188),(1267,1031444175261311141),(1268,1108003719927292039),(1269,1121518367436087446),(1270,9335178524913900683425),(1271,9335083926778918805640),(1272,9076879075184429351078),(1273,112713230590085),(1275,3383655),(1276,25636356187),(1277,9445872508952140095696),(1278,25636356147),(1279,1139534415481462938),(1280,9445872500154973159629),(1281,1531270607113969684),(1282,508967237341282352),(1284,15089616805076205092868),(1285,132506654990502),(1287,25637544030),(1288,1153060607929073823),(1289,1153060609405452476),(1290,1720563080452825110),(1291,32988704587808),(1292,270245118056103968),(1293,270245118056071188),(1294,32988905865236),(1295,9076816019291618558130),(1296,14295867540),(1298,9335174030111373131952),(1299,13154000905),(1301,216195324652552200),(1303,125909249728676),(1304,1540284404713799750),(1306,1387154318989631508),(1307,8191210137328704143384),(1308,3137879),(1310,207264854761513),(1311,67076517937190),(1312,170427591024662),(1313,1783483730447679532),(1314,8043748802220791185540),(1315,76171182140342292813521032),(1316,131957436063918),(1317,3449129),(1318,1333091880732368901),(1319,169328817643556),(1322,139102919516319),(1323,9224371956933029675167),(1324,139103590695117),(1325,1139536614974398628),(1326,1612459098283761702),(1327,20804182054),(1328,1121523315976626344),(1329,13134545706772720951337),(1330,3514711),(1331,851279296895164548),(1332,114362363814021),(1334,1108007568553975958),(1335,1441184868859117585),(1337,26390829465622),(1338,9335160511064878760114),(1339,17181909223),(1340,1387199398496583700),(1342,436900847075950624),(1344,139102516822037),(1345,633901773564598946092073427106),(1346,1544788004811014176),(1347,8302025743298779676831),(1348,120960573808661),(1352,175928370397209),(1353,118211795779732),(1354,1787965337157812228),(1355,1531274456545517588),(1356,1787965337627713540),(1357,9076816018191838306482),(1358,1261096416483418132),(1359,1531305793096949828),(1361,8781690619463803961513),(1362,1387155418031357977),(1363,14610298737421724516418),(1365,508966138031079441),(1366,125909249466501),(1367,77380587498732848476881044),(1369,7674638255618497020040),(1371,21476286524),(1372,11363577184513824161817),(1373,25300811814),(1374,27716730918),(1375,1108003719927357575),(1376,18857984032),(1379,171154379704025096),(1380,9076838540037124710535),(1381,1751936540138848260),(1383,1603340847750209572),(1384,2810165),(1386,127008962322565),(1387,1657386792527863825),(1388,3210102802481169088534),(1389,127001042673703),(1390,1616859344019447902),(1391,136904701288617),(1392,1261030437799796743),(1394,9445872477612233072813),(1395,72845455265533977341075592),(1396,1720442135448969310),(1397,197369921331294),(1398,1121523316177813670),(1399,9076811512392852299974),(1400,127008694296791),(1402,131957435981998),(1403,33551491928950896100589612),(1404,8523422699328428482695),(1405,24093081710),(1406,202317723697199),(1407,1657386792527913008),(1408,1612356294147891270),(1409,1153060607928934560),(1410,1153045214363574432),(1411,136905372737720),(1413,132506520756388),(1414,1860096054423994406),(1415,9445872508951536042180),(1416,810742502202318983),(1419,9445872513900143747260),(1420,1080990368634101844),(1421,1108012517093875847),(1422,8707894651362471190696),(1424,1022418282630906004),(1425,8781690634858913120422),(1426,9335065932723052249140),(1427,1013430327111630998),(1429,7674638256169192398983),(1430,1031425481885761669),(1431,1612349146651205670),(1432,3375225),(1433,131951059410985),(1434,8117414159882596286597),(1435,138555108810837),(1436,1080961229026295973),(1437,8781650092015765151889),(1438,28992028766),(1440,1139534415078768788),(1442,113812809744520),(1443,1108016365720871110),(1445,16711868600),(1447,1080994217999302821),(1448,633901773785977887723682726069),(1449,15384967400829514850324),(1450,120960574963893),(1452,25636380763),(1453,123314603042287727034376258),(1454,7822234720708013883476),(1455,1139540462862303411),(1457,13577312605488041033805),(1458,1130538760830238870),(1460,1612349146651205673),(1461,3910984495093021786156),(1463,1603411770545578082),(1464,118209647992979),(1465,32946918338680239438708780),(1466,13209309965288424726560),(1467,544953148775776276),(1468,1013431975909367967),(1469,262472608284894998395076755462),(1471,549495785898303513),(1472,53332421550112),(1473,139102516822197),(1474,2941049),(1475,1531305792627163204),(1476,20804460563),(1477,20803952659),(1479,1531277205727518788),(1480,1585320401255964704),(1481,1950076232515371016),(1482,1080994217999442092),(1483,3579091739247865233428),(1484,207263780880409),(1485,25636356155),(1486,32039965719555534293139522),(1487,1612345298024710185),(1488,1135039063399170237),(1489,936862535100989575),(1491,139102516822221),(1492,9150589481488032718968),(1493,20804755494),(1494,1108007568553951255),(1495,936845490254913669),(1496,12987016787981436035104),(1497,1612345298024325127),(1498,9335178533710396661980),(1499,23690199062),(1500,66526963433497),(1501,120960574963733),(1502,120960709206197),(1503,8120885315),(1505,8523395679379461947524),(1506,9150431836806961201300),(1507,8892371093253319286929),(1508,9150553421901131186296),(1509,12544240884268098854917),(1510,210013029539887),(1511,3129451),(1512,33853944744784538091667500),(1513,68916594074378699415814276),(1514,7748142940296344128765738736795692),(1515,270233571506176020),(1516,210027525054511),(1517,945896810859050859097854951470),(1518,139104933036273),(1519,127008492937429),(1521,20804231206),(1522,519969070893764614699611662069070693777452),(1523,10330559509787811454981),(1524,544994935318528068),(1525,544994935452770340),(1526,6896281739058667973788143892611076),(1527,108211847827261846859669536),(1529,1603340847884836932),(1531,127006881923183),(1532,9445872513350387933372),(1533,33853944758301934177763377),(1534,1139547059999326328),(1536,21476384800),(1537,9335115471767049961634),(1538,108312969494662),(1539,210013029802063),(1540,1031445275242807444),(1541,1612345298225651719),(1542,14094897806459651350560),(1543,25300434976),(1544,1387137825308483604),(1545,123709689569415),(1547,72845455265533977341075596),(1548,1819512527466668073),(1549,1013429776952729733),(1551,127008023117960),(1552,1117025213370474616),(1553,7674638256168252850309),(1554,13577312605487772336145),(1555,9445872508951535780027),(1556,1585320401323024416),(1558,130305886814344),(1559,633901773564598932895853519010),(1560,2941239),(1561,24092491814),(1562,14942340134597927993410),(1563,14610298741271156064322),(1566,12986944723789791100945),(1569,564557484106178380711456882836),(1570,1080983771162443888),(1571,32988905996310),(1572,7859209291242790887558),(1573,8276134276315008738097187422486576),(1574,118211795656837),(1575,114362967720069),(1576,13758505093),(1577,127008492937366),(1578,1108003719927685279),(1579,114362498031751),(1580,118211459817607),(1581,113812742217864),(1582,10330361346455935025169),(1583,1026937276561686660),(1584,15385134050510751096882),(1585,5132058759699407531524040141357188),(1587,9076838540037124849798),(1588,13960265861),(1589,1026937277233332422),(1590,633901773896568271928531820725),(1591,1139510223473770644),(1592,1468220762757849127),(1594,792726454291169289),(1595,170431214927919),(1596,421967749342159459622477478531062644752388),(1597,11363649245956354228265),(1598,1441184869127495697),(1599,544988887400448032),(1600,8117526753722108256404),(1601,1153045214564835488),(1602,1153045213557817503),(1603,9335178533710866424028),(1604,1139534415078654100),(1605,9445872513900143747292),(1606,1914160141344555088),(1607,1026929028479910053),(1608,1914091971422060592),(1609,1085493418036592804),(1610,29319919527919614859411478),(1611,1540298698834763798),(1612,1603411766250586180),(1613,77380587593330982384902306),(1616,1085493419445756077),(1618,129757876101316),(1619,1108003720128938134),(1620,815243901531111464),(1621,1121527164602982497),(1622,18777495616067495222851165422361100332),(1623,4058747620859629395990),(1624,9335174030110769250488),(1625,127008023118020),(1626,120960709206212),(1627,125908847075538),(1628,9445872506202488479932),(1630,1603340847884836900),(1631,1153054010859307168),(1632,1540278906820018201),(1633,125908847091925),(1634,4464575992129231691817),(1635,8449559153044570308740),(1636,3088695),(1637,9224493560170953719986),(1638,210014841978902),(1639,8120606742),(1640,9224480049372071608498),(1641,169328817643540),(1642,117112082899092),(1643,120960574963845),(1644,1400676115538296870),(1645,1261061223655587860),(1646,188572754436118),(1647,32988704538646),(1649,1139543212245655733),(1650,9076838540038265700486),(1651,9224385468831423414426),(1652,139104933036257),(1653,8117414157133750100108),(1654,1153054010859307228),(1655,14765695109),(1656,1139548161390158005),(1657,9335178530961012760608),(1658,132505044287624),(1659,12684566560),(1660,125908847075476),(1661,132506252247176),(1662,76473450434700800018350225),(1665,130857387704535),(1666,120960574455955),(1667,9335137994716412084412),(1668,1116968032187777040),(1669,138553096519884),(1670,1040449725517054102),(1671,125908377288852),(1672,1139534415078768836),(1673,127008023093384),(1674,127008023019656),(1675,139102516822212),(1676,1085491220020125855),(1677,25636487267),(1678,1400670067352027156),(1679,127008962683044),(1680,1153060607593439420),(1681,1139548160517439581),(1682,1067478470241157318),(1683,10330568541177731350553),(1684,1860038328989302806),(1685,1108007568553951367),(1686,981901280825409620),(1687,1121518367436087431),(1688,131957436039345),(1689,3023169),(1690,74357129229057803179778183),(1691,136905708413153),(1692,136905372737751),(1693,1400679964164538406),(1695,138553566380241),(1696,1139543212245663908),(1700,1153045214564941983),(1701,8707894651363075236021),(1703,17181909203),(1704,127008962543780),(1705,76473745654667421699965096),(1706,139102651064525),(1707,118211392823431),(1708,10603995169),(1709,7859069662060277170216),(1710,119860593524760),(1711,1035947774888738918),(1712,129757741392005),(1713,2793783),(1714,13577312605486631493677),(1715,124809670992077),(1716,7231862348606625349765),(1717,123706333732904),(1718,1720563080654151702),(1719,1031448573509214404),(1720,8120582182),(1721,9150242661430939549736),(1722,139104932864184),(1723,66523809234966),(1724,544991083806138388),(1725,131957302001805),(1727,1153060609606721597),(1728,923346238124064922),(1729,123314344747336099095494722),(1730,140754468642997),(1732,633901773527669423098173849748),(1734,29058572326),(1735,238051180060713),(1736,1153060606586691772),(1737,1153045214430232721),(1738,170428396429350),(1740,1261055726097432584),(1741,13134590742771008118852),(1742,66498779337645340180627590),(1744,732948758531360015135107252228),(1745,262463237744553761984097738756),(1746,110025384171170425272369220),(1747,14094420484831191548026),(1748,1139548160517742780),(1749,1657386790648406055),(1750,4464598510126361813012),(1751,7464206541841843005539712053641282),(1752,11438233373678686634002),(1753,1040455223410417811),(1755,210014103625815),(1757,12544168821175965876229),(1758,262472003526792244406432153644),(1759,11363577188362718978073),(1761,1585320401457225760),(1762,139104932995287),(1763,1157562007659872340),(1764,117111277027461),(1765,252559716987521837668862312452),(1766,262463237744553761983627837444),(1767,18611342099260499994968268333337944110),(1768,3136216737648679845913),(1769,72846488530926476014780590),(1771,810742502202318997),(1772,19948751844240868136501252),(1776,210014103674967),(1777,9150598490336890830968),(1778,1008926177124515936),(1779,262470492037476332790507159556),(1781,139103053660184),(1782,1697917539570728982),(1783,11363649242107862130708),(1787,1040455773166313607),(1789,9482765963555997745204),(1790,13503521126143398363185),(1791,1067476821644779680),(1792,1540284404713701401),(1795,170431214952489),(1796,1819512527668027438),(1797,175925417607213),(1798,10330559516384411435016),(1799,163284389371945),(1800,130857387212871),(1802,32040223973969267557703701),(1803,132506252263620),(1804,10920688686960572833809),(1805,231997674965759239698600960165566782870690562478080018),(1807,995362044612575264),(1808,95668787273879),(1810,210014304976943),(1812,8120942630),(1815,1603336999258267693),(1816,1842030525804879918),(1819,59847953106111429574983815),(1821,115461750888668854173417566),(1824,1333127614860410888),(1825,1139543212245418148),(1826,135805055565988),(1827,626464157218677832465725423761),(1828,14094708654725948563478),(1830,15101304990),(1831,1008905279020638229),(1835,1603338098971279396),(1836,1080962874132307989),(1838,13577312605488510509093),(1841,101166882300067),(1842,72844643581776435227148424),(1843,12544204851622588293140),(1847,1085481322804486279),(1848,6641544024097335312436),(1849,1387164214124494893),(1850,66528037167136),(1852,102266125434927),(1853,227069955784726),(1854,238071984275478),(1858,1135030257238843417),(1863,74962293160180313788874872),(1866,175929444007953),(1867,175929444540433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ce24a84a70f61 0x175c3058ba70f61 0x1f7610487dc926b 0x3824096808b1cf1) (w 0x3dc32781450296 0x96463a408b8036 0x50a49cc307024e 0x6a4322407b80f6)) (q (w 0x38243cb414389fa 0x142e010850a92c7 0x15945d385d7190d 0x2626327862692d3) (w 0xaa24cbc0751c6d 0x42466749b1851a 0x15d47088b989373 0x4244a48ccd0bde))) (q (q (w 0x153e084892b0a9e 0x2b6c4c649c39662 0x15ba4e6ce011a52 0x81c601812d138e) (w 0x1c224e3c27b04ea 0xfcc696470981e2 0x3160628aec93c7 0x7dc13a89c709fa)) (q (w 0x7dc14089c78bc6 0x2254384878f039a 0xaa415582e10312 0x1f544ec84ab1082) (w 0x336c36888e3102e 0x48c031828b128e 0x2256084812102c6 0xb94156821d060d)))) (q (q (q (w 0xdac193871c93cb 0x208c3f0840509da 0x1c764d184a5118a 0xc38e88951171) (w 0x48c0318cdb1386 0x424090816502c6 0x19f449589468e3b 0x1c76084871d112b)) (q (w 0x42449489491399 0x1b6459e49cd896e 0x336c4e6867c93eb 0x222c2f18ce910fe) (w 0x1c764e181090e3a 0x27641ba8def11dd 0xc462828b0da2 0xdd6084894710e6))) (q (q (w 0x238c44ac89519b5 0xb444e5810906ea 0x21fa1bac71d1386 0x5646ba826d071a) (w 0x270c445851d05a2 0x56638e837510ba 0x9046ae83911381 0x18ac1aa84bb097a)) (q (w 0x180c30589450c5a 0xd560db87fd006e 0x15444008afd0711 0xd543108da90c6e) (w 0x42c045852f0f02 0x1c244a38a5f021a 0x1fa401b851d02e2 0xb8c17087e50ffa))))) (q (q (q (q (w 0xc3f984ab05ca 0x12dc48d804c8117 0x1fdc026c79f1292 0x334c04588030bde) (w 0x1b6432e89490f1a 0x17bc3d5879f0f4e 0x1eca045c8031326 0x1fb21aac2e504d2)) (q (w 0x28c2045c1590116 0x372c19d859b15a2 0x4340db82410a6e 0x14744a38a5f1712) (w 0xdd62ba828b006e 0x22a297cd7f0551 0x42c327470994ee 0x29942cd8d6d021a))) (q (q (w 0xdd436886d713b2 0x62c1aa86b70ff2 0x246c31786070afa 0xa2c3fe80370c5a) (w 0x271a085c1d5096e 0xb840c4862702c6 0x166c15482ab0c9e 0xdd640087fd0fd2)) (q (w 0x2bb418a84210885 0xdd43fc8ad5065a 0x18425580810fd2 0x3fc08681b70102) (w 0x251c52f8b890fca 0x1efc37686d90cba 0xdc4bd87c10216 0x12dc14580030fe6)))) (q (q (q (w 0x1b22085c8010fee 0x2d6c6f7889b053e 0x15ec1aa86b90ff2 0x18bc303857d0316) (w 0x1ff401b862d16b2 0x1c6c3fc418b8516 0x251c6f7816301fe 0x1bb436c865d060a)) (q (w 0x9b43f2818b0f7e 0x18cc400810b0fd6 0x1fb4145844d0e12 0x22c4d187f7096e) (w 0x12ac051408b82b2 0x17543018da68147 0x9c43cd410b8b9a 0x62e0ba8cfc82b3))) (q (q (w 0xe3c00980170625 0x262214fc3370666 0x36c070811f00ce 0xcce13b8914823f) (w 0x1e9219bc1691131 0x295a1baccf90a76 0x14ee255860b083e 0x12ac42b837511c5)) (q (w 0x1efc6b68003118a 0x251c36b86d914ca 0x1aca1bac1091372 0xa9408f81df037a) (w 0x24ac62386ab0dc6 0x21cc4a3826d0daa 0xdd44dc89011212 0x38401b810901b2)))))) (q (q (q (q (q (w 0x72c199411f81b6 0x18dc37886311506 0x77e0848d6c837b 0x208c3058e8f09e1) (w 0xa9c170862113ba 0x21cc36788ef0322 0x77c4718637037a 0x1b644ec8a650f7e)) (q (w 0x12ac4a386d10dae 0x47c4dc8857118a 0x47e08480030516 0x222a0dec04d0be5) (w 0x22c169811f1386 0x107c1c78314823f 0xd3c19783270842 0xda41b58445068e))) (q (q (w 0x2c6c0c18316854b 0xd742ed84210a72 0xa94222844b0062 0xf2c6f242a58bc6) (w 0x10342ed83270fce 0x14ec15289d30896 0x1efc40b8a15095e 0x251c36b86d914ca)) (q (w 0xa2c08485e301b2 0x22c08f89a30956 0xdd63698a148667 0x1ace25b894719ba) (w 0x47a199c1090666 0x1acc19980030f5a 0xf2c39c43338212 0x176c20f832708ee)))) (q (q (q (w 0x21fc4e9844b054a 0xc43d84ab1346 0xccc08f808b01b2 0x12542538738823f) (w 0x11de20a84528667 0x5c434c44bb8976 0x107c19380130d9f 0x1bc63d284451912)) (q (w 0x12743f4808b01b2 0xc08f87f30fee 0x2b2c33980ea8e13 0x1c243f240eb806e) (w 0x5bc7234673823e 0x200c0de86728e13 0x6c18b41bd823e 0x3ac03089d30f8e))) (q (q (w 0x30c3e087e50102 0x1acc4bd80ff021a 0x1fb440085ff05a2 0x1fdc25b85e30fd2) (w 0xc3f981bd1346 0x1a6c08f808b01b2 0x9c43e44061837a 0x2ccc438408b84da)) (q (w 0xcec4cb40c38116 0x2de04b80b681d7 0x4361d283cb0025 0x6f631b849d1369) (w 0x19ce3ce8a890559 0x110a38dc96518f5 0x1e7624a871d883e 0x1e9614581bf1aed))))) (q (q (q (q (w 0x2764494893f0551 0x1f9e090867f0cfa 0x17c248ac08103f5 0x1b146f749659bda) (w 0x19744b78dee9313 0x136c65e87670d5a 0x136e0df828b0322 0x322c587860b053d)) (q (w 0xb2c2e28cd8938f 0x1bbe37785c915b2 0x81a503c5d70885 0x18341dd8153105e) (w 0x1bba417c55f0baa 0x28360df86ef8212 0x13aa511c3eb09d5 0x17546a54a2987ee))) (q (q (w 0x322c65889bd1aa6 0x12bc3f34a2d8abe 0x28c66a78b408fcf 0xb42519c38f062d) (w 0x12742e685d118da 0xbc43884a3b9aea 0x96e12d830485e3 0x81a388cd850fd9)) (q (w 0x5a43f54a5184f2 0x281c3104a539132 0x295e13689a0940f 0x1d1a535c34906cd) (w 0x29c60b78baf1656 0x2cea53dc06b0d51 0xfbc0b64a7f8496 0x176c28c4a8987f6)))) (q (q (q (w 0x2a362bb8db69517 0x2a3e07080db0ca1 0x1fea326c3ef0c99 0x18bc2288525009a) (w 0x24a425b8abb1236 0x11462f9879f1292 0x1142550ce2f18f9 0x1e7c494894903be)) (q (w 0xcb41b24aa98be6 0x1aa40cc850a9563 0x7c010850e8a17 0x2ad600683168a1f) (w 0x2b0e0c08187145d 0x2b1668f81a700c1 0x25a2566c6371b09 0x6346ae4969893a))) (q (q (w 0xdac02b8360831b 0x18bc2278ccc95a3 0x1fda569c5770cb2 0xa3c0c64ad99552) (w 0x18dc3f289690806 0x2b4c400418d893a 0x27dc4a487f9031a 0x63656c85f30f3e)) (q (w 0x2e62147c26915fd 0x1eac36c81091c92 0x32569c79f1292 0x17ca56dc3ed07f2) (w 0x6360c68ad395a6 0x3572571c1750ca5 0x1e742ed8a590d9e 0x1f9424e832d196e))))))) (q (q (q (q (q (q (w 0x2bf20c6c18d15b2 0x56e0ff826102b6 0x1fec0c6cad30319 0x3e437846cf9372) (w 0x212440d86cf1106 0x2aa40c688db093a 0x9be1378e18831b 0x632367ce2f16d5)) (q (w 0x153c3fb46f180c2 0x2aa40c685ed0f3e 0x188c5a782c09553 0x1bc45668aa895b3) (w 0x2b641d78622959b 0x32242eb85df05e6 0x2b34378849d1682 0x2b3637880f91552))) (q (q (w 0x85e10b821305e1 0x7da579c5110581 0xd3c1b04b098496 0x1e7407983171826) (w 0x2aa424e8c81196e 0x2b142b686f1035a 0x347c19681810a26 0x6360c68acd09fa)) (q (w 0x1afa359c1090d65 0x133a378c2730cde 0x337464b44cf8212 0x2aa625b810916fe) (w 0x2b6247ac10911e9 0x175c2ef8911075e 0x3e41798b830896 0x36442b74ac58956)))) (q (q (q (w 0x2b362c38b468adf 0x48251aca350869 0x18e44854ad981ca 0x13243d74b0f91ca) (w 0x62427b85148f5f 0x1aac3b781e10a52 0x14cc02f81d09627 0x32dc0574b158a6a)) (q (w 0x107c248860b0806 0xc1469985a4815f 0x1f4c466857704e2 0x100c2fc85e511a6) (w 0x18742a883d914ee 0x5660ac88d2963f 0x1fc2594c4911a91 0x562595c60b0706))) (q (q (w 0x1884170813713fe 0x100c00181630c16 0x56624884ef09d6 0x17ac3128c8d0f4d) (w 0x15dc1ec84ef026e 0x100c20287df0fb2 0x1f4c4ff8af109d6 0x1244275840502b2)) (q (w 0x58c58f41378006 0xde44ff4159880a 0x13bc305815911aa 0x4dc001849109d6) (w 0x13ac0578812826f 0x2be09b8b290922 0x4de0c281870bc1 0x21f20acc1650f85))))) (q (q (q (q (w 0x1d5a1bcc87b0006 0x20f44ffc18d0006 0x2c7e00a800b0022 0x288a594c34508b5) (w 0x58c4534b3d898a 0x2ca62628b28967f 0x320a5a1cc69062d 0x131c4084b49898a)) (q (w 0xc4c5228e16969b 0x4c00b800d188a 0x2cf62528b3c969f 0x2d5e13280031a59) (w 0x116c5b0c5db0a79 0x176c22d4b678bce 0x94a5b6c5171c8a 0x4c00b838f0626))) (q (q (w 0x94e1ff8c1b1a5a 0x2ba0a6c4c50299 0x131c5084b7d8982 0x1184263811496ff) (w 0x2d962e68b64971b 0x2a765a48a9d08c5 0x2e9625c857b0c5d 0x38c09380210875)) (q (w 0x1d3c4ba87590d0e 0x49400e81209783 0x71419f86ee803b 0x65e0cb8508867f) (w 0x1bbe203827f017d 0x484093804317d9 0x19043124be19796 0x145c01881f697e3)))) (q (q (q (w 0x178c5a34bf58352 0x10c010830e968f 0x484093843b086a 0x114023852a97ff) (w 0x1c4a023cc0b024a 0x290260ac25f04c2 0x306e4d085ef1992 0x49414880451b99)) (q (w 0x306c16482cd003a 0x1eac36c8b8b0d0e 0x256c5ec4c1b8bde 0x174c2ef845a92b7) (w 0xc5418b845a983b 0x1ae43bd855c9857 0x1ae61ef8b628abb 0x374a3bdc16514dd))) (q (q (w 0x22e21d2c37f074a 0x21925b1c003031a 0x14e261cc87d0402 0xd2c61dc183030e) (w 0xde261fc83d0bce 0x29da620c87d031a 0x60c5914c458c72 0x58c1174b23830e)) (q (w 0x31966e2885a988f 0x12fa636cc3f1091 0x3fc666496792ce 0x1e7c07f8e7c98e7) (w 0x27fc61f4c758f56 0x2c8e1a58b2298f7 0x296a63ec9ff10b5 0x1462640c1870302)))))) (q (q (q (q (q (w 0x14660c381810abe 0x12451c4a31145 0x1614580df01ce 0x10d23ffc0df0ffd) (w 0xe3a06fc0df0826 0x22c2641c4cb099a 0xf4c5ef4c898bd6 0x320c4084b239646)) (q (w 0x320e008800b002a 0x1d2425985530915 0x7426f84e10b42 0x1d543c68ac30242) (w 0x7141f181670d0e 0x643d587a90f4e 0x45459d85f312ca 0x15dc641845d01fe))) (q (q (w 0x2c8c3bb85910fd2 0x8442cb83b9068a 0x1d7c6aa884d1066 0x4400a800b13fe) (w 0x330c32087f0803b 0x741c784950c16 0x1d7c26985971aaa 0x5400588b113fe)) (q (w 0x2954404401d8022 0x5400589ff0ebe 0x20cc5bd49658022 0x25244e84b23909a) (w 0x36ba5bdc5eb0f3e 0x641f181671762 0x32041c783451676 0x440058015108a)))) (q (q (q (w 0x13c5914c839066 0x320c32c86b9165e 0x12bc25984b91012 0x16442bb896516f6) (w 0x27fc3af82110b2e 0x147400880150016 0x1d543cf89f70fd2 0x17ac3d3878d0f52)) (q (w 0x394637882c92cb 0x6160c0818501b2 0x27fe2948c710a4d 0x544b28c7b1091) (w 0x7441c80110016 0x4400a800b1162 0xa2c2cd401d90b6 0x398c04082869093))) (q (q (w 0xa1e41482cf03f2 0x1d94342850f024d 0x66415686c90d96 0x24e4414496581c2) (w 0x2d4c372867f17ce 0x28bc28b88390636 0x60c0c08965108a 0x1c5249cc0e1030e)) (q (w 0xee43c6874f02b6 0x10dc1c7872712ea 0x4dc5c0840d0846 0x1ddc2fc86110aee) (w 0xc3af8c3f0bca 0x145428b88390636 0x544228c81145e 0x61c0c080110016))))) (q (q (q (q (w 0x7442d884d1066 0x1d9c32e8848826f 0x166a0adc0e10a1e 0x6644ec891f159e) (w 0x19fc0ad81268c23 0xb8c17281370c22 0x4de07081691272 0x20e400189230ebd)) (q (w 0x5a4515415b945e 0x1d1c0df806b04da 0x30fc5a58777059e 0x28bc41c80030ebe) (w 0x604008800b002a 0x20b400e885b030e 0x254c4144715826e 0x543af82010bca))) (q (q (w 0xe32422c0110016 0xb3c3a3884984da 0x4400a800b0bfe 0x2aa43bb4939803a) (w 0x1c5442289390bc6 0x540058137105a 0x145209bc01d0022 0x23d238ac1870302)) (q (w 0x1c54422806b04da 0x740b481370aa2 0x6041058597050e 0xa1e00e82110306) (w 0x142c08484f918d9 0x1b2c3b2868519b6 0x5a4145859b0d92 0x1e5438a874901c2)))) (q (q (q (w 0x5409b8551050e 0x30fa09bc0110016 0x540ad428780c2 0x61c0c080110016) (w 0x7dc040801882b7 0x2c00a825904e2 0x1c560c181810022 0x211616489a91521)) (q (w 0x23d613687151051 0x21145c5828b01d9 0x336c0928045030a 0x1b9c4958649059a) (w 0x5a44198a910dc6 0x24e461f404591ea 0x7600e85e3050e 0x20cc5ac85771895))) (q (q (w 0x25243c68651109a 0x1b8c3748101020a 0x4dc4198a91008a 0x216c00e877711ea) (w 0x1fa4008800b002a 0x1162f180c4803b 0x216c31a8a3b19d1 0x281a062c01d1082)) (q (w 0x3b624e8cb90ade 0x1e5406287150f65 0x36407682e1056e 0x82c2cb815b1062) (w 0x35d4008800b002a 0x74420885b0c6a 0x1d7c5bf8808818b 0x18d406288390006)))))))) (q (q (q (q (q (q (q (w 0x4442d801d1082 0x3172062c0150016 0x179c4bf40ed82ca 0x56e24f8bbc826f) (w 0x2c0628c7d1161 0x2a1a105c011002a 0x642028173094a 0x1d7c00e88411142)) (q (w 0x31445887e90416 0x216c00880150016 0x1014543401d9012 0x82e2f2845a818b) (w 0xa1e0db853d0eed 0x6440884a50189 0xe2c6ae816302ca 0x1d6c00e8381070a))) (q (q (w 0x37940b48d5c8a7b 0xe041c2838b0a7a 0x2041b3453d803a 0x27442ba82868adf) (w 0xc5418c89a5157a 0xc143718949003a 0x1c562578c2a850f 0x14f400e826d050e)) (q (w 0x7438a47b38bca 0x15bc00c47158bca 0x1d1c38a828704e2 0xc5418985e50f66) (w 0x3224143c53d003a 0x18bc32b8de48adf 0xd0238ac4af098e 0x1adc29387010782)))) (q (q (q (w 0x274449b87170b7e 0x11942f387770aee 0x3fc08288110e2a 0xc1413482611836) (w 0x1bb44fb89490eaa 0x15bc3d5879f0f52 0xc541c583090e82 0x7418b8381070a)) (q (w 0xa1c458853d089a 0xe2c1c283811aba 0x38c3274287803a 0x9442c9453d81ba) (w 0x27fa2b7c5390a66 0x1ece55387158dfe 0x1d6a404cb8d0415 0xe041c2828716ae))) (q (q (w 0x1d6a418c01d0716 0xc4c41884430956 0x319a418c01d062e 0x131469548338bc6) (w 0x21162608d2a9083 0xd92426cd6f0e15 0x1dc05b48f5805e 0x24e61a38c6a816f)) (q (w 0x2fba4b2c16b14dd 0x184c15e4a3b89f2 0xd4456646138bb2 0x8a4118817a94df) (w 0xcb40d9417b8412 0x212a114c44319ae 0xcb4663484b807a 0x8a642581b30452))))) (q (q (q (q (w 0x1fba425c26d03c1 0xf3c14f4acf8996 0x10745e1846108e6 0xf4c22d4b238bce) (w 0x11725bfc5e70a66 0x319a5c6c3d107a6 0x125c0064ac99592 0xd445774c4b8952)) (q (w 0x13e416f4aef8bce 0x5de210817698bb 0x31b61a7807706c9 0x1fba62ec19118b9) (w 0x132c14f4c6f8982 0x31f61a58e1698f7 0x1112640c5b106d5 0x176c28b4c83892e))) (q (q (w 0x13b2644c32d1a1e 0x3cc2224c8d893e 0x30d435b4c978842 0x327e2b085bc993b) (w 0x291652283450019 0xf2c02d80d31685 0x2bb42b78b8d16fe 0xd2c2f28cab09fa)) (q (w 0xdfc1e5893881a7 0x291249cc5330ade 0xa1c6b0856b14aa 0x116c22f8d2b0222) (w 0x1c2a5a1c379105a 0x17442e78991065a 0x2bee57d8b689947 0x272a658c4c71019)))) (q (q (q (w 0x22740994cbb85a2 0x27dc4a48cbb1106 0x9b40ea83050dc6 0x22341bc8dc51112) (w 0x30dc3028ae88267 0x332637e86ff0d6a 0x2ca099c4290265 0x38bc5d88717174a)) (q (w 0x1d543dd83050606 0x1dc43b786ed123e 0x13e432c87730ed6 0x9845b540b39702) (w 0xc14181871704d2 0x1dcc3b786ed0f76 0x108c5a14cd9910a 0x13dc52c8a450996))) (q (q (w 0xcec05988810a4e 0xde44428877105a 0x109414340b38852 0x3fc5fa8461132e) (w 0x3a5c16482590f96 0x1efc37686d9060a 0x16fc27b81b70c56 0x1794293852d0b8e)) (q (w 0x16fc291884689ef 0x2fbc3d945238b8e 0x1c54521452d9762 0xc1438b8ba504d2) (w 0x1d643a686ed1292 0x1c565c085790a5a 0x13e429184f71101 0x227466c80b30e2a)))))) (q (q (q (q (q (w 0xc44288771106 0x21744068dc51112 0x10a41bc85e50266 0x27cc3e540b3911a) (w 0x4444bd8739050e 0x27a462a84af0996 0x24e42ed845b08c2 0x20b4059834b01a6)) (q (w 0xde46e288890bca 0x2ce406888d0852 0x2cc069c1690fd9 0x6fc5d58afa8167) (w 0x4ce5b487730db2 0x17940598ce910fd 0x2ce446842906f2 0x223431a81710621))) (q (q (w 0x132c52284608623 0xde620e8d5514da 0x444143833319ad 0x20341bc89e918aa) (w 0x179420e8dc51112 0x2cc43d888d105a 0xc46188880c8167 0x1844418aa90fd9)) (q (w 0x21fc44680b310fa 0x100460b40b38622 0x5bc2c587390112 0x44c0888c2a8623) (w 0x1db452e43799786 0x5d427a44f78db2 0xd2c32c88828a47 0x13dc3dc458b8676)))) (q (q (q (w 0x27fa27bc62b0f7e 0x4b40a047159992 0x117c23c85e08f67 0x1782066c0c9019a) (w 0x111c23a8b2301a2 0x179c20e80cd088a 0x179c53740cd89fa 0x11e62b08ca488eb)) (q (w 0x229a2f0c83709c1 0x1334406483782ce 0xd7e1af844a908f 0x1fb243ec41d08b5) (w 0x129443f49f382ce 0x2b4011812694bb 0x179443e402380d2 0x21f62ed870a815b))) (q (q (w 0xf92536cd0f065a 0xf962bb89f71292 0x16ae31185ab0c41 0x29be2ed8d030bae) (w 0x268257dc5c10c55 0x37ec5be4b2382d6 0x2cc4458c4110fe 0x2cc591888a9687)) (q (w 0x2eae08887949647 0x3104661836f0665 0x222a199c0b31116 0x2c921b7c0b31772) (w 0x31041b7887f1652 0x2c742ed85cf04b2 0x2cc44587ed0abe 0x21fc170885486df))))) (q (q (q (q (w 0x1bb41b78bb50c46 0x2c742ea85eb0f56 0x222c3f682590abe 0x814311436f8166) (w 0x8162af80b31116 0xa043e582591645 0x18340b2820514ba 0xdbc14081530f96)) (q (w 0x81641682590fda 0xdbe05989a11115 0x8141bb80d310fd 0x203452a873881a7) (w 0xee41ee87cb0d42 0x370c26f8bcd1b9e 0x310444288771736 0x1e7c4a4836f0b2e))) (q (q (w 0x17cc3d487551722 0x8141bb887f01a6 0x2cc445833310f6 0x10d41c98e1490ab) (w 0x16e42ba8afb0866 0x12e444283d909aa 0x1be401088a694bb 0xc4438444318862)) (q (w 0x222c6208a55105a 0x97c43743118166 0xc442dc426784ce 0x36413387cb080e) (w 0x221443b8afb086e 0x16e41fc898484cf 0x295421882670aea 0x297470f84e1090a)))) (q (q (q (w 0x1e844ba8c41110a 0x1d545c8879f1292 0x2cc44585f30f52 0x1fb442a880d0972) (w 0xddc43f80d306de 0x157c199887b040a 0x141c44e40d38a02 0x295440642058aea)) (q (w 0x99e059888b1882 0x35541968a4506c1 0x222c1028c408623 0x14e2102c0d30166) (w 0x179c1a584fd04a2 0x1172199c58f0b26 0xf94441436f98e6 0x12bc1b7833b0696))) (q (q (w 0x17ac3cf89490c5e 0x31040698889040a 0x39ea069c0b31116 0x310422e80ff1256) (w 0x222c59880b31116 0x162a102c4af0166 0x22046208205170a 0x816059888b01a6)) (q (w 0x8142f689590c5d 0x2aea102c0b31116 0x22741a58575133e 0x165c2f68c41040a) (w 0x22721b7c0b31116 0x165c620820518a6 0xdbc25780b31116 0xb340db8b668863))))))) (q (q (q (q (q (q (w 0xdbc257843101fe 0x15d42f687ab0db2 0x165c102889d0696 0x816059888b1882) (w 0x2cea1b7cb910a59 0x2341db4431971a 0x38bc3cd452d8656 0x120c5cd8bd51b9e)) (q (w 0x29c25784dd09be 0x255c5f7852b0482 0x247c4fb89490eaa 0x17ac3d0879f0f52) (w 0x21dc543887f02d6 0x13e41a2833b110a 0x34c440834b1106 0x355443d83910f96))) (q (q (w 0x14b43ca812b0222 0x22241fc8565095a 0x20b452a8a45040a 0x2cc4458c41069a) (w 0x162e5f284dc814f 0x2f4454a832117e5 0x2a842c58b91186e 0x1d540238bef16ea)) (q (w 0x1a1c48f89f71292 0x1e843cf87a90dda 0x21fc3f685f30f56 0x304053816302e2) (w 0x12b443d852d0f2a 0xe441fc85651aaa 0x221443b8a55148a 0xd341028889105a)))) (q (q (q (w 0x31041a5888309f2 0x34c44080b31116 0x2c9427540a78f96 0x222443f8dfb0806) (w 0x29c406458b840a 0x17ac38f885c814f 0x31041a588830676 0x7da2c7c0b31116)) (q (w 0xa0404085b916de 0x14ac2ba81b70b1e 0x1e7c48f89f712ae 0x13e419d85eb0f42) (w 0x222c620834b1106 0x101c06988810166 0x29e1028889014e 0x21fc1bf8cb10b15))) (q (q (w 0x162e059888b1882 0x2d0c2c58b3d0e71 0x310443f82051bf6 0x19e22c5c0b31116) (w 0x51a2c7c7ab0dda 0x2240b780b71ce2 0x163e170858f0f96 0x305c3ca869119d5)) (q (w 0x1f2c044816f016e 0x12b4296858f12ca 0x22242b283f9105a 0x17ac3d586ed040a) (w 0x2034059888b0b16 0x266c5d5458f90ba 0x369421b45b988ba 0x1e42c283650636))))) (q (q (q (q (w 0x1734679482d8082 0x1e54212811108ca 0xdf43f68169105a 0x12cc25c880d0ef2) (w 0x221443b84af186a 0x25d405388811882 0x162c2f587a1123e 0x814059888b01a6)) (q (w 0x7fc5ed8e2e8ef3 0x97c6e741ff85ce 0x1b6c3be81ff0f36 0x247c35886b50e26) (w 0x1e7c4a48b9b0f42 0x17ac3d4875509be 0x224559880c83ff 0xf743e582810102))) (q (q (w 0x5a45c884df03fe 0xe4444288770fda 0x1ea43aa888907f2 0x1de4059888b0bd6) (w 0x21ec2c784ad0a5a 0xe441fc85651aaa 0x222c06988811882 0x162c10288890166)) (q (w 0x12bc2dc880c8b1f 0x163c13387388b73 0x310463485b884cf 0x222413383ed014e) (w 0x163e059888b040a 0x221443b89f903fd 0x99c1dc82051102 0x1d546e1879f1292)))) (q (q (q (w 0x222c06985eb0f52 0x1f2c4f9858b0166 0x162c13380a71676 0x17ac3cf8949141e) (w 0x20342c780b31116 0x2cc4458c41108e 0x13f46fb40a784ce 0x38c187843281a7)) (q (w 0x8161ab8d0c83ff 0x99e03c83491561 0x34bc4f580c90629 0x32c23f458b815a) (w 0x87c182458f8886 0x306c358c3370b73 0x17cc3d586ed02d2 0x335c2c589c88db7))) (q (q (w 0x16fc3c5458b883a 0xeea389c57709ee 0xd746a843bb89fa 0x13f40f681f10a72) (w 0x7c4c9435d8bc6 0x2da39cc6a901c2 0x1dd42ac477987f6 0x127c6c945598cde)) (q (w 0x3124687477d82ea 0x17e406b85d10692 0x1e562e282de8f17 0x121e2468371090d) (w 0x183a246c427143d 0x1914189460f884e 0x20c43ae46458a2e 0x191632281ad0ebb)))))) (q (q (q (q (q (w 0x29d23e5c01d10a5 0x390446947ed8846 0x3d43ae480d90ca 0xc3fa482d81de) (w 0xc43248478fe6 0xc46a485390c6 0x125c2214855918a 0xc4c1b3485d883e)) (q (w 0x170c6b8486f862a 0xaf414b883090ef 0x119a43dc2c3035a 0x464181401d803a) (w 0x7fe0ff843a88cf 0x21fe247849b0f61 0x1f2a32dc40f0cb5 0x126c51445198a32))) (q (q (w 0x62e252818a9103 0x2112442c5e30a65 0x5cc06248458846 0x222631a8a30818b) (w 0x20ba445c01d1935 0xfcc129482f803a 0x15762a0855c84a7 0xde244ec35116fd)) (q (w 0x15042ac43798bce 0x106614584188a83 0x1122acc57f195d 0xe3c5a7404589fa) (w 0xe961d783a492af 0x8621dac26b0769 0x80c60a421984d6 0x31e18580c692b3)))) (q (q (q (w 0x24e2185c9591b9d 0xdc00249398bc6 0x2014072888c800b 0x11e6194847892b3) (w 0x67e24984c3033d 0x4ac4b2c00d0eb9 0xca44ab4985825e 0x165c63e847515e2)) (q (w 0x254e2f2895292af 0x267e46580031175 0x4944f9c1050b09 0x15a41db49f9824e) (w 0x9a460d408f811e 0xbcc0a543b7860a 0xb5c1644569894a 0x179c27e897e85af))) (q (q (w 0x1de6044877892ff 0x3412507c6371971 0x38c0914a1f81e2 0xffc6af4a2980d6) (w 0xc0c688bc9463 0x13d4582825294bb 0x206a53ac175094a 0x5d41298aa1950e)) (q (w 0x94e52e88cd094a 0x94c558ca551035 0x2332129ca5d119a 0x28c2558c0031562) (w 0x131c40d4a3187e6 0x2ac45188aa09567 0xc4668175094a 0x11be23789669463))))) (q (q (q (q (w 0x29d431a825311f1 0x18d43be42539462 0x94c466818d11f2 0x206a129ca31117a) (w 0x5fc2778d5f0986 0x297447c8635094a 0xfac6af417f919a 0x21e40bf84e7015e)) (q (w 0x22f452e88f90c6a 0x206a0bfc8cd0006 0x5fc27a84e782e2 0x297447c84a50c6a) (w 0x2acc277417f919a 0x5fc31a84a509ce 0x21e6508881a89cf 0x5fe43c8ab302fd))) (q (q (w 0x94c3ec88a10ff5 0x139c47c863711ee 0x634431417f82fe 0x1cc463425390ea) (w 0x139e263882480e7 0xda243cc80f11ae 0x12bc1ba4a3183da 0x21e408486d714ca)) (q (w 0xa1a1bac805111a 0x4440a281470066 0x26146858acf0926 0x242c0b8899b1146) (w 0xb842f284e7104a 0x2b463540339a72 0xa1e1bf834507d6 0x31466f81650fc5)))) (q (q (q (w 0x342c567849301fe 0xcc41281711146 0x139c14585e5050e 0x1f8c24980c4850f) (w 0x3fc66f8165104a 0x374446347ef8fde 0x145c3f18d6702ca 0xca41b581f10102)) (q (w 0x109403c838490f3 0x29145948c6906d2 0x1fbc69f88791a16 0xa74168828b10b6) (w 0x10944cd83848fdf 0x2ca41f5882518d2 0xa1c3f78033068a 0x139c2f2885b0bfe))) (q (q (w 0xd2c08b4033900a 0x3f401d802d06ce 0x8ba01dc0c915f2 0x42440240fd86ea) (w 0x24140f5411791ae 0x7ae46b88c710ea 0x1dbc36c87bb1375 0x9640fa422f8ee6)) (q (w 0x1e3428285a30312 0xb2436886d5123e 0x1c5c315889b0b86 0x1fbe24f8b54850f) (w 0x2ce36c880f0166 0x2cc3df8db7050d 0x8bc2948579036e 0x328c47884f90ab2))))))))) (q (q (q (q (q (q (q (q (w 0x23ec2bb85ff0ba2 0x2c1c4e588051216 0x235c43a88b303d6 0x2232059cb4b022e) (w 0x21d405982cf0066 0x45e0b28e948067 0x342c20f8bbb0241 0x5d427683ff07e6)) (q (w 0x223469388c7093e 0x235c4028109059e 0x7ae43a80b30066 0x7ac0b1849f0ca5) (w 0x24ac37181170fc6 0x223440786d70d0a 0xcc46b82cf06ea 0x1cc43a80b3100a))) (q (q (w 0x21d401988d7120a 0x1cc07e890a80e7 0xcc46b882502e2 0xce43a80b3059e) (w 0x9b438985511625 0x23c4039c577037e 0x107c69f40b38daa 0x127c07c82a5088a)) (q (w 0x3f601981d505a2 0xb320f5c0730da9 0x23ec0df85f50166 0x2014019810901fa) (w 0x2cc0ad88d68167 0x2ce01981d505a2 0x4cc4788ca30bfd 0x272c48588fb0aee)))) (q (q (q (w 0x2cc07ec033160e 0x2da42ba88c0850f 0x123c68543758a02 0xdd4478878b196e) (w 0x264416686d50ede 0x100c47d85d1037e 0x242c5878a770bf2 0x134c42d8109050e)) (q (w 0x75407e82d1100a 0x2cc48542878066 0x3f414388d71a72 0x3f62bb81328167) (w 0xd2c2ed84e70415 0x4ce01981d514c2 0x23c42e181eb058d 0x6fc2bb80fd09ee))) (q (q (w 0x2e2c51483c283d7 0x1b543418733059a 0x1d6a105c109081e 0xd3c04e825502ba) (w 0x178c29c80450a6a 0xf52022c4fd02e6 0xcec2b788851592 0x2ab402281b70cb6)) (q (w 0x201401981d509fa 0x5cc2f180b3118e 0x196c45281e4808b 0xd841d68c6a813b) (w 0xb5c2e386ce82bb 0x1bb436c83010592 0x57419d8cc10e6e 0x114478809d0372))))) (q (q (q (q (w 0x13b410586ab0eca 0x12bc25e8173080a 0x86445688250fc6 0x235c14e840f0212) (w 0x23ec4e5813305a2 0x20140ea890503d6 0x9b42cb80b3118e 0x311c09240458066)) (q (w 0xda448c8063095e 0x1b5c19d868514ca 0x6fc08482cd0cb6 0x34e420188fb11ae) (w 0x1144858b0f14ee 0x231c402803309a6 0x1dbc20c40338166 0xb2c0f186d500d6))) (q (q (w 0x1062022c1911c1e 0x1b444ec8def01c2 0x27636a876f0d56 0x66c3498b8b1595) (w 0x247c27c8e57004e 0x2ce4518a44804f 0x32da097c12f19cd 0x1bba099c41f091e)) (q (w 0xcc59b419b810e 0x9ac51541b99d0a 0x6e60dc880483d7 0x179c2658ac908c9) (w 0x36746eb420b8846 0x58c3cd42879812 0xdc39c84f286eb 0x1dfc1368dfc8787)))) (q (q (q (w 0x41401b8a991b96 0xd5c5b0846487e7 0x15d41f9801b0eb6 0x1c5c36e81b7095e) (w 0x2dc416c8d951736 0x241410f8b8b16d6 0x209407f88fb0bce 0x1b6c08283c3111a)) (q (w 0xcdc01b890511ae 0x1b644ad8b8b0d0e 0x5a43d586ed060a 0x1e7c494894903be) (w 0x4c63143f38be6 0x182c4a28347002e 0x120431085cd0bae 0x165c5ad864118fe))) (q (q (w 0x1ad43c283911bfa 0x71c00d869d0d46 0x1c5c36e81b71b96 0xfcc5b582d91b2a) (w 0x2d6417085e909a6 0xf0c10f879f1292 0x256c01b86db020a 0x1b645c586ed060a)) (q (w 0xcdc2f987ab0d0e 0x1f62207c51d02d2 0x357c1388353132e 0x1ad43c283911bfa) (w 0x6c34e86a30eee 0x1b740db8dcb038e 0x295416c8d950e2e 0x21ac5b883f316d6)))))) (q (q (q (q (q (w 0x77c466881b1106 0x1e7c4a48b591252 0x4141e180ff043e 0xc144ad80370db6) (w 0x1a1c36c8b8b0dda 0x5a419b85f30f56 0x13e45f44353881e 0x29e053888c8787)) (q (w 0x13da1f9c34f18ad 0x9fc528440f837e 0x123e0b889608833 0x146a273c53d0d6d) (w 0x244c13745298752 0x110c114884284df 0x331c0178a2e8453 0xa419245598bb6))) (q (q (w 0x15e60db897e864b 0x29122facd1b0a4d 0x18dc4fd465b871e 0x1a761e382648d07) (w 0x24413246a38752 0xf0429340919606 0x124425082648d57 0x6fc43b84f68d9f)) (q (w 0x17e02f83668ddf 0x4a389c10118f1 0x3282399c8451082 0x445d477f89fa) (w 0x18dc5004785831a 0x133426586fa8f17 0x12dc49f8cde8df7 0x1de23cdc16919ba)))) (q (q (q (w 0x2c04574477982de 0x235c0dc88c68fb3 0x210e5e58bec9083 0x211607b80f10eb9) (w 0x11243bc0f71295 0x2747034045837e 0x15c67d409d8516 0x86e201821b05fa)) (q (w 0x12dc64a85c112d5 0x116145804490f3 0x4ba441c47d0eb9 0x2484121412f8986) (w 0x223611f85810386 0x16040e18bd90485 0x126c4d7423f847e 0x228e1a483608487))) (q (q (w 0x31a2452cc2917c1 0x43fa48ad8696 0x291423248c18fe6 0x205400188129227) (w 0x24866e18b9c9233 0x232249fca5d1199 0x1e14465494b96c6 0x10943e6845a8f0b)) (q (w 0x20c41ae834b0666 0x13f46fb89cb0bc6 0x25861718dbe8f9b 0x332a307c60f002d) (w 0xcd400649af884e 0x18431a88c8866b 0x27ee01988e49377 0x1372500c0031191))))) (q (q (q (q (w 0x1954548494f929e 0x115e54284568cab 0x20c2514cc350c4d 0x13d2515ccef143e) (w 0x176c5644a5187fe 0xd442628aef08ba 0x2a16089820494eb 0xd2c4c385db1271)) (q (w 0x6444ec86729543 0x2ac61a589388ce7 0x1c6a559c201014d 0x261a38dc28d05c6) (w 0xcbc5344abb8bb6 0x321f9c3f30f1e 0x34b2249c4a30926 0x14da251c499095a))) (q (q (w 0x2d722c3c58706a2 0xc0dc4a6981ea 0xda42d68a488373 0x20cc12880551593) (w 0x148a128c4fd15da 0x34943114523894a 0xb02574c48107b2 0xb7a577c29701e6)) (q (w 0xb4257cc28b0322 0x11da580c44b01f6 0x4341b444778962 0x2c4e1b38537161f) (w 0x28ac1a78079039a 0x2c8e34d8804963b 0x20ec3e380f71061 0x2c9454287e4964b)))) (q (q (q (w 0x1fcc03087f5083a 0x2cde31f89229663 0x2c8c4008b311009 0x337a591c9cb059e) (w 0x12c0024b3d82c6 0x251c52f82ab000b 0x2d0e14586d90cba 0x20123ccc2e50f31)) (q (w 0x2d3e5918429108e 0x1b4c4a3495392a6 0x118425780ff0c5e 0x135c3174b5d88b6) (w 0x2d8e5a187be96c3 0x176c5b3c57516b9 0xbd40e581371546 0xbb61a5869105da))) (q (q (w 0xea40a4847b1ab9 0x34946bd803b0792 0x176c311898708b6 0xd2c1768ab10baa) (w 0x29c21485e30b2e 0x1204591880512a6 0xbb62808b4f0fd2 0xea66ae8a550fc9)) (q (w 0x18c42b281cb0b0e 0x2d3c3f486331506 0x6240b18a1888f7 0x4440958a5b02ae) (w 0x2fd452a87811aba 0x95412b858d0fca 0xb8434881cb0496 0x55e06984fd0fd2))))))) (q (q (q (q (q (q (w 0x188c0c48b630215 0xea427e856b14b6 0x55c22685930396 0x2d84313410b8516) (w 0x24ac36c86e30f7e 0x1af457681b714be 0x15d408583b906a2 0x200417687f91956)) (q (w 0x1214241880508f6 0x29c5a78b23006e 0x42e24087fd12a6 0x55e3fb89a313f5) (w 0x14163410b8216 0x1b64002c28b0592 0x183414c8cca85db 0x1efc57d84328753))) (q (q (w 0x14d42ba8b430e56 0x301421283a90092 0x296c65281890636 0x29c22685e30ad6) (w 0x13f40858b2312a6 0x20141dd8b4f01a6 0x3442578a3688f7 0x1efc3f6862f01aa)) (q (w 0x16342ba8b431aba 0x81c29a825504ae 0x1e0421283a90092 0x2c8c2f181890352) (w 0x34c27e80a7089a 0x3463f483bb169e 0x10941d4804912fd 0x2c2429a40d58776)))) (q (q (q (w 0x1fda024c049040e 0x18ac1d085751956 0x1efc21985c10d22 0x297c36886d912ea) (w 0x84c30689f1036e 0x3543c080310092 0x11ec0688d510636 0x178c27e80d30776)) (q (w 0x29c59187e9169e 0x126402810b12a6 0x178c1a58b670a6d 0x3fc0db882a81a3) (w 0x1c2206ac94714be 0xfbc0e581151bd6 0x3442308009000e 0x176c41a8c5f06d2))) (q (q (w 0x1f041a58ab10102 0x178c2cb80490326 0x29c3f48b230852 0x268c3fb810b12a6) (w 0x2002024cb4f100a 0x2014024810b9b8a 0x280445c4049969e 0x2c5457a825084ab)) (q (w 0xea653b84fd0bc6 0x320a0ebc28b03ad 0x2c6c4df447b883e 0x161e55d8a608a6b) (w 0x2014384c4fd14b1 0x33441598622906b 0xace3058495083e 0x2014024896d108d))))) (q (q (q (q (w 0x16342558c0292a7 0x2cc43e282b31aba 0x178c28889530852 0x32ac27e88050fd2) (w 0x28bc42342b382ae 0x200427e82b312da 0x1244028a770c66 0x107c14342b3906a)) (q (w 0x15bc4b681cf108e 0x1fa42f183870b26 0x32ac024863309fa 0x29dc30b8d5102ae) (w 0x20141598ca50ada 0x27c42a68c66850f 0x35742c683d10796 0x18cc41a82b3050e))) (q (q (w 0x201427e8cab14ee 0x1240ab85e30ff2 0xace33c87d0850f 0x16a428483df10c1) (w 0x18b45cd889b0b7e 0x252448f878d16b2 0x1ba42a1857d0af6 0xc144d286e30dca)) (q (w 0xb421efc26d006e 0xa1c2808049158a 0x20142f18bdd0bfe 0x153616885fe8a23) (w 0x15be14e80491975 0x5546f5882d0289 0x35641798c5513d2 0x116c25783df02c6)))) (q (q (q (w 0x29841a585870bb6 0x29c3f588471002 0x1444402869b0ade 0x178c0248157050e) (w 0x5544168c428093 0xc1440b816313d2 0x238449d826d0dc6 0x29dc31a80490402)) (q (w 0x17744b6844d0d36 0x116c257858701fe 0xd2c56f8a610bb6 0x137a0aac2f30bc6) (w 0x5a45db84dd15d2 0x124179815510ce 0x17544b68a770c6a 0x116c257858701fe))) (q (q (w 0xd2c56f8a610bb6 0x2edc32b41558bc6 0x1f3c1c68dc702af 0x12400184b70212) (w 0x182c14b89ae850f 0x73c2c68b570eba 0x32ac55683a914b2 0x95434d8adf09fa)) (q (w 0x73e53b863502aa 0x73c1008169050d 0x18d40aa885304aa 0x55653b8adf0092) (w 0x2d1a0e7c0a71082 0x83c634425184a2 0x9561288c6a841f 0x18fc3c78adb1159)))))) (q (q (q (q (q (w 0x205c08981110996 0xd2c53085db08b6 0x21d2143c5870bc6 0x11340aa80490402) (w 0x2ea1d4cadf12da 0x95e698859304ae 0x3884298824f0175 0x14c04182570a6e)) (q (w 0x32cc1b482550762 0x29d427284e9041e 0xea41438c4515e2 0xd2c2c385db08b6) (w 0x2b7c0aa81cf14c2 0x29c2f185ff14ee 0x73e084881482ab 0x552061c0c314e5))) (q (q (w 0xc5a127c0a70fde 0x178c29a82a501f6 0x2ad212ac4210bb6 0x95e1fb83eb1826) (w 0x20cc24d83470019 0x95c29a8255062e 0x93c2ed841f0842 0x2b7c2f18c450f96)) (q (w 0xd9a127c155014e 0x28ca12ac34f1636 0xd1c2548257801a 0x108421e82551066) (w 0x178c56f85db083e 0x1e3c267875e850f 0xec619d81770753 0x5a1d4c33b0751)))) (q (q (q (w 0xec419383a9092e 0x1241a3834b069e 0x27ea1a3c287129a 0x44440543b18956) (w 0x8044328587087b 0x5dc1968adf0092 0x133e0b488788937 0x5a4272c9cd0cbd)) (q (w 0x120402483b10936 0x120427280488763 0x14dc5878d148937 0x2f7c55f805308e6) (w 0x80443287470b0e 0x29dc56f804904a2 0x126a100c5e3129a 0xa1c024820102d2))) (q (q (w 0x55412783b1068e 0xfbc6f24201814e 0x3e423d84a907e6 0x30a128c1650faa) (w 0x14dc46481b70212 0xfbc1f683cb17be 0x1241d380130792 0x282c255863e8187)) (q (w 0xda419380550026 0x94424b80c306c2 0xd1c1d882010f1e 0x2b7c0248287129a) (w 0x93c0aa80a714ee 0x14c02d8b128187 0x8061978b0080b7 0x176c20f810d0a65))))) (q (q (q (q (w 0x178c07c84450896 0x94407c82a484a3 0x94418c883284a3 0x178c2ff8201192e) (w 0xd3c1d4425195be 0x325c10082510696 0x17fc0aa824f0186 0x29c56f80490bc6)) (q (w 0x177c21f8af28187 0x806009896482ab 0x802127c109099d 0x5d45284201802e) (w 0x2c140a6820084a3 0x2a20a6c17504a2 0x94661b8aa70af6 0x2b84143cbb11bcd))) (q (q (w 0x18144b342a597ce 0x170441382c8868f 0xbbc05343b18b92 0x95e009825685df) (w 0x2e9413482610b39 0x2e445d884e1060a 0x1d3c372803702d2 0x77409343f38f6e)) (q (w 0x376412f8a4283bb 0x49c08081051532 0x5a466d830505c6 0x2ae46f7859b0446) (w 0x276434286e3124e 0xdc36886d71256 0x47c46580e50516 0x88e02480c3053a)))) (q (q (q (w 0x19243aa8d831149 0x1b9c37584b912ea 0x90418289a50dca 0x4146e586510476) (w 0x5a44a382c71716 0xdc28e8def0b36 0x47c46580e50516 0x10fe02480c3053a)) (q (w 0xb945ec81db0711 0xc0c1718305024e 0x76e1458169058e 0x2bb40f48b1103a1) (w 0x30c14e83d10b1a 0x1264256820083a3 0x133e6b184368937 0x13960cc879513c1))) (q (q (w 0x12bc07f81571355 0x2d7422d8461036e 0x24e42ed816901a2 0x140414585e30696) (w 0x30c14e811f116e 0x13a634d88c30092 0x18bc55f835717ed 0x32d466b84af0626)) (q (w 0x1f2c2f1841d0b16 0x240c08345118d36 0x20458e81cd03ee 0x1f4c2558cef1456) (w 0x234c136827110ca 0x1b6412c87bf0a22 0x285c16389ab05c2 0x30c14e811f0516)))))))) (q (q (q (q (q (q (w 0x1f1c280869b0092 0xb8c50d45118956 0x292412587dc8a63 0x1e41a783690a6e) (w 0x272c67782d10eba 0x30c14e8511036e 0x140425587c70d36 0x13a602484e902d2)) (q (w 0x129e24a84a70401 0x205a288c4e90f59 0x238420e8b25150a 0x144453b86351376) (w 0x1a6c061829d09d2 0x1e3c066829e89d3 0x129c0698143196a 0x13f44e5889d05a2))) (q (q (w 0x18d44dd88d9083a 0x1f2c061829d14ee 0x3fc49740cd8d36 0x20ec59280d9040a) (w 0x232c20e869b11da 0x5a4061829d023e 0x992069c049019a 0xd740e8879d1a2a)) (q (w 0x47c68f832d14b2 0x13f402480c3053a 0x32ac16883bb1396 0xa7406680d31396) (w 0xccc45b40cd8186 0x30c14e869b023e 0x268c45c8cab0092 0x34e27480cd1176)))) (q (q (q (w 0xd441e58a3115d9 0x22e41688cab01a6 0x22dc45d89cb1346 0xa7408f84e9019a) (w 0x133a066c0490186 0x35440db82cb0636 0x744576840d01fe 0xa2c1a8889d171a)) (q (w 0xeec27e80cd01ca 0x272c061829d05a2 0x1a6c65583330092 0xe2411c89f081a7) (w 0x7720a1c51d036e 0x1b5c13889d90d0a 0x50c52f89ab0da2 0x24c41718101020a))) (q (q (w 0x234c0b483551ba2 0xb440ea80d3119e 0xdc2f184fd1396 0x1a6c14e811f0516) (w 0x12406680c301ca 0x1a1437281da81a7 0x1b1436589d91292 0x24c41118105087e)) (q (w 0x334072851d02d2 0xa7408f80d3119e 0x9420a1c0490186 0x1a6c55041d196b6) (w 0x3fc0a180d30852 0x30c02481691262 0x126c03d40d3819a 0x241e4840b022a))))) (q (q (q (q (w 0x7b44eb8c5f06d2 0x34422d803b039a 0x1a6c55885db130e 0x178c2ff82d10852) (w 0x33414e89bb0696 0x268c06980c314ee 0x2b543e685068077 0x26ec47082d10076)) (q (w 0x34c53b89a30bfe 0x30c14e85e30d36 0xd740e58ac88077 0xd2c4b6850712fe) (w 0x18fa03dca771396 0x3292066ca770076 0xb441ae8a771902 0x34e4e580c3053a))) (q (q (w 0x50e1ad85ad168d 0x13ec0e5c2990c1d 0x14d41b483a9002a 0x2b542b180d30286) (w 0x11e430a82d106ba 0x272c53b807b019a 0x30c14e85e309fa 0x3c423d407b8092)) (q (w 0x5c004807b0672 0x111c158848c819b 0x109c2f185ff0886 0x22e40dc88c881a7) (w 0x76e01d88408287 0x76c09b81ed1a29 0x34c061829d05a2 0x17fc00b81cb019a)))) (q (q (q (w 0x107c43b40cd8bc6 0x22142d68c6a81a7 0x72c1a581da8397 0x29dc03d803b0c7e) (w 0xea4069800c8397 0x124066834b069e 0x372443740d38396 0x30ec29c81cd03da)) (q (w 0x33416881cb01a6 0x178c2ff80c3053a 0x34e29a8c66819b 0x29dc06686150c7d) (w 0x2092066c03b0bc6 0x31ac1e48d0b0996 0x178c0ed834b08b6 0x3342ed807b0076))) (q (q (w 0xda40f682d080f7 0xa741e983c90a6e 0xd2c22d85ff0186 0x2afc06841cb8bc6) (w 0x32d466b80c90626 0x72c39284731392 0x178c1a5898708b6 0x3262ed81870186)) (q (w 0x3244fd86b311ad 0x30c02480cd00f6 0x12a4221407b8076 0x344a064c07b064e) (w 0x3352066c13703da 0x14e41d4842101e2 0x95402481ed00fe 0x272c06681db064e)))))) (q (q (q (q (q (w 0x18fa024c5e300f6 0xc9c024836b07f2 0x1ec01d80cd03b6 0x1342024ca771396) (w 0x1fc03c83190222 0xd2c689898708b6 0x178c2ed80c903b6 0x12403d838306fe)) (q (w 0x30c14e85e30a9a 0x80201dc03b0066 0x36c497404987ee 0x30e16780a680f7) (w 0x20540b984c90121 0x1efc37681170fa6 0x1fd446685770c5e 0x1fc2048c4af11a6))) (q (q (w 0x33665b80c9974e 0x1a2440740d1893a 0x230c45e87f3026f 0x1794048800301a2) (w 0x17e405385cd0ba2 0xec0198635133a 0x4ec4da4091895e 0x34624e84450c42)) (q (w 0x322c67d85650671 0x138c0038079190e 0x7cc1e7821b06b2 0x17342e785d101a2) (w 0x2c1c01d8dc50bf2 0x24604880330c72 0x2bc4408a231ab9 0x134c4fd8635093a)))) (q (q (q (w 0x179442340d18122 0x34401986350bf2 0x4ee31a80ae81a3 0x3ce16780f31121) (w 0x61e212811108bd 0x13bc0e782e11679 0xa2c2528a110742 0x18d42fc85cd0bca)) (q (w 0x24606880910066 0x29c1678d750065 0x33a401940918122 0x2fb20e5c5e501a3) (w 0xfcc1dc89750c22 0x4142a884810936 0xb84498861f0c42 0x22dc4678dd101ca))) (q (q (w 0x211c3e7828b02d2 0x165c2fc85cd0bca 0x199c47580a883b7 0x6540f341dd8aee) (w 0x1c520cac2690aaa 0x25243c68ba50d72 0x15dc36286c913ee 0xafc52f41ed89f2)) (q (w 0x1efc5d289fe83e7 0x10c2102c5770ee6 0x212a10dca45099a 0x12ac6774223837e) (w 0x308c125859084a3 0xfdc260816c8533 0xa7e5a484f509de 0x182c24a858f0889))))) (q (q (w 0xafe16b8b6a8563 0xc0c4a3826104d2 0xb2e37686d9060a 0x8bc16587bf0be9) (w 0x3fc19d886d02d2 0x21c42bb863510ce 0x21d401d886b0c66 0x1dcc29f42cf8fd6)) (q (w 0x1d641b742d78f7e 0x15dc33e868713ee 0x6660cc82de86a3 0xa6418b42df8642) (w 0x315459d809f084a 0x20a40b68a45099a 0x2999512 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,16979255381),(2,11437368682000677011477),(6,119860593524869),(7,9076838540037124849811),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,16980418723),(17,693328631907169929454030012421),(19,567642497698300296165215706077469910147078),(25,16913473761),(26,125355601207437),(27,67),(29,2040039),(34,3800484171886341857302),(35,886449696736189497494751879175),(36,1080987620258488526),(38,207273444778071),(45,1040451373978804359),(47,107763347816583),(48,139103724535895),(55,12986944728737727643665),(57,1914155743297986601),(61,238708374114582547),(69,92368641335345),(71,8892321549808993599661),(72,16711950505),(78,463926290513469465),(81,9445872513898264248482),(83,1474612),(84,495449291633590304),(86,1121518367436087494),(87,1153060607929073883),(88,252559716987521837668862337028),(89,68010268689594547740885152),(90,53199193144132843315757192),(91,7674566198024459092103),(92,7674638250120938897544),(97,136901614182452),(98,1013430876867125393),(99,51177306289150288878322039418528088070),(100,633901773896658352168087757010),(101,7342691439533838475398),(102,77380587633869427217965266),(104,16712122593),(105,9076838540037796184232),(106,11438021779274065297461),(107,125908377272518),(111,1531274456545533971),(116,14094924823110485860390),(117,51083240913905368058355783),(118,1261030437329993745),(121,9187437914945131675795),(126,62129320009769),(131,139104060399804),(133,1139547609351716888),(134,1076480171736342663),(139,175929443950609),(143,1139537711398051865),(148,9113723005591992344745),(151,1126023616599310495),(152,125907370049669),(153,125909182669013),(155,4169428083102863237145),(156,7859141737249454235781),(157,1139547610023706843),(158,626470203840285498540880658594),(159,66800826099900788803485832),(161,123159665344608),(166,9445813953359683182737),(168,8228238752157246062732),(169,1085469776657326242),(170,71637304380335269904613557),(171,34156250018198481895948310),(172,86871082541081),(173,123709488275637),(174,1026942225304125638),(182,981897982156013608),(187,117111143178387),(188,15089819494550180372486),(189,1153054011194450085),(190,8120606758),(191,139103657795686),(194,1139500321626857493),(195,1108007568553533587),(197,1139543211977195665),(198,139102516093015),(201,62128917282833),(202,4169459613248996679725),(203,13134568224772871004165),(204,30528992813381748808384517),(205,1085462628690698376),(206,7637672709877039988872),(207,1153045214363517087),(215,810742502202318980),(216,1026915284316102788),(217,1026919682362613892),(218,1026919682631049348),(220,712789),(222,1139543211977121952),(224,2150190453584585897409895756611588),(227,10847144907794660253702),(229,16711950551),(231,117658347577367),(232,8276203600957061104903746220474400),(233,8486331029157569429638),(235,238048294379561),(237,5192923331458160230414752072605749),(238,153825244208536713577582187589123183050784),(239,1720563080654151705),(243,34156213174254881670037540),(245,184668477590741000),(246,765081100343942793081735790658),(249,495452590638014502),(255,6896281736338326593711902633959430),(256,131956026753228),(258,130576016304479398815080534),(259,102266259734690),(261,69823804997472680739668127),(263,123709689479301),(266,210014909112367),(267,9445872508950931792053),(268,22541666271249),(269,539806844529100956085009957009),(273,1333127619021185060),(276,8449599694788139319464),(279,24092983318),(281,617014041818374166),(282,1950133958419488806),(287,15681453008141989330991),(289,123709353992340),(295,53332488675353),(296,16980287621),(297,756671263690883112),(298,1108012517094359175),(299,981900731069595794),(301,175925014896672),(302,121510397911126),(306,981902380337037398),(307,8449568166842706763911),(311,13023910245339240800273),(321,66527366266921),(323,3925084980185476497832361012339828235668865028),(327,1657386792527913005),(332,2743318368711237723819623905636292868787191848),(333,102266662445202),(335,77379554481079563276517416),(338,32156158279432902574545803394912750924600711520274),(344,626464763342024317485643481222),(345,11806871049466463027241),(351,93695662004625555123961878),(357,1950120768172195862),(359,9482747959606607274024),(363,237502095745094),(366,8191138083033805144206),(367,30528992889942942473682949),(374,15975267724133226709013),(375,103915527094324),(376,77380587593326032837787810),(381,1564830),(382,1035950524204638342),(388,80273342496835),(389,2271892346101135253292024943034417),(390,1837678660996923463),(391,32039670540121858879045636),(392,76473007681313984837451938),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(399,76473450434699699634307231),(401,3099395315889445421062),(402,1459221259950268437),(409,1080995317578129614),(410,1031444175261311109),(411,66526963531801),(412,1026937276964839556),(415,56630687506439),(416,1468220762757849094),(417,1860040527677202491),(419,304565289740626086699383488578),(424,46691425526704804458858558907237285920),(425,4464589503479815667737),(426,62125964107796),(431,990909030036832393),(439,3992312526887182991684210175118659438808416288),(441,138003609215111),(442,88518806700080),(443,1139543212245655728),(444,8523395679379462021252),(445,1720502064537452638),(446,15053020595190753755202),(448,923326993851793540),(450,932334193106534532),(452,262474118076930293647676858374),(453,986377388634980484),(454,53332152811545),(455,119860593524899),(458,1040440377453437063),(462,8191151593832687255694),(465,126941195970631135958433804),(466,8892366584155462828206),(469,62129319952422),(472,7382654998),(474,184667377609375761),(475,792318199318128296972865708054),(481,544994935452770372),(486,11363433067675876753413),(490,8818584112557280452758),(495,4169419077553345601568),(498,227056735281222),(499,118207567093831),(505,125732454681516985518039065),(519,67077592113193),(524,1085469776657268881),(525,14351972260597132320786),(534,10920927381589449711621),(542,968366288996032552),(544,125359158239381),(548,1130524467044843668),(552,66526963752984),(554,423371353878691860),(555,29319919527919614054105110),(556,8892253978219376681096),(558,122060220711062),(561,123709488226454),(563,1441184867785302037),(567,56494339993990114379708428226505752596),(570,1085494519158989007),(571,1540284404982276118),(572,132506655170765),(573,14698586260),(574,123709487833223),(579,191321466445908),(581,17614157431096058850378155918396276740),(583,1153045213625295007),(585,123709890871429),(589,139104328851662),(593,1139532215988371540),(595,1139542661952872654),(602,34155954870289456265691158),(605,188022595969046),(621,486445391383273513),(626,30528513198035832360042501),(627,2150145887743171632728846970822662),(632,633900261816956547207403921528),(633,262463237855265752722788368388),(635,67077592113190),(639,15436906723),(641,102762421355449467036540948),(642,59152937974807478921969944492704645156),(643,130857387729111),(645,881497936505247464562423439365),(647,1603340847749865477),(652,139103590449315),(657,1153060607928959121),(660,1031439227391869092),(662,1062970472298815621),(663,762648444787428103910462996500),(664,265741518428700692),(666,1108012517094457479),(667,130857387475110),(669,1139532766214004895),(670,14942245541958624911366),(672,4132561619849797025836),(676,210014305050683),(677,125908847075461),(679,1860113647817908249),(684,69218862436280206116585609),(685,1639371844329504812),(686,4021840609816753848364),(692,9335065910729732423820),(696,1135039063399170220),(697,1135037413527748780),(700,127008962699303),(706,15089819494548301324294),(709,9187478468785342161058),(714,131407076245678),(717,11363649242107861958661),(725,9335178533711067709628),(731,1657386791655301168),(732,175925954453536),(741,1544801748974714930),(752,29319845686869884097708052),(765,1153058410314768553),(766,1139547611433148600),(772,1153060607928557663),(777,9482766002593493065876),(778,1108018014988288207),(787,14906410425567597207584),(792,9445872508950931685538),(801,170427859386390),(802,594280438199043157025853948038),(803,1769950938648330244),(804,3449113),(805,22541666254865),(806,7637744768021773295752),(807,1823994134176776196),(808,1842008532686258180),(809,1013431976714305681),(810,3578884540675630743572),(812,1612350795918647366),(813,981902930092851399),(814,3547445),(816,1117016417478754424),(818,3252489),(819,56631157473327),(821,3350799),(822,3547409),(823,1751958533056086060),(824,1769972931565568044),(825,126038634221539773659914281),(826,1585320401323089945),(828,175928370339857),(829,3350807),(832,216190375977730068),(833,9335137999664482885840),(834,3514649),(835,3547417),(837,8892407117650882560162),(838,1153060607928557592),(839,1842034377115516977),(840,139100905914530),(842,9334881263145949929620),(843,127008023158934),(844,1013430876330262687),(846,8043744301370278731862),(847,3252519),(848,139103590523025),(849,8744738593318865789014),(852,10330415389651463372805),(853,13208364209366475989071),(854,3547433),(855,15237506027234533883918),(856,11806461196058358972441),(857,53332152852505),(858,14499618272979467206722),(859,1819512527466643500),(860,13577312605488041173069),(861,1153054009650970799),(862,14942340130748496445506),(865,11252991316006586122306),(867,10921215611965601529864),(870,210014908588079),(871,9335065932723589333078),(873,3137847),(876,3547447),(877,4464589500728956100630),(878,210014908981327),(879,3350845),(880,1612356293946564646),(886,3547457),(887,66527836299305),(888,277330607474187983474303238160),(889,74961075454362627395952760),(890,3252549),(891,210014304919631),(892,32040223973969267557703684),(893,8412719718539650654308),(895,3252551),(896,3318087),(898,14647120165776485146642),(899,15052948535398095282194),(900,139103724937421),(901,9298240002969432588484),(902,138554573168781),(903,1878068121400131634),(904,1153060607122374680),(905,421967749342159459622477478531062644793348),(906,4259929636046356571905761915381018138847576130),(907,25636487227),(908,3318097),(909,454896001514602537),(910,120960977641668),(911,207264854622249),(912,3318109),(916,3514709),(918,1139540463332327612),(920,1153060608063275196),(921,9076811512392852275335),(922,20804984885),(924,10330721645971466559493),(925,1139536064882180192),(926,3318111),(927,170427859460137),(928,80273342496875),(931,756685010740740136),(932,1026900988382969956),(938,3514721),(939,954843394345042004),(941,138548264091780),(942,131951194325124),(943,963850593599782998),(945,1932095923027591238),(946,3481957),(948,33249260523574189116170278),(950,3449191),(951,3481959),(955,1035908187637710950),(956,112710613344391),(957,1441184868859060241),(958,140752589594769),(959,1085494519158710445),(960,80273342496792),(962,1139536064412590180),(965,9335137992517187403981),(966,3481969),(967,1008886589873487968),(969,1860053722890649650),(971,6247244631740855176926266120110086),(972,2292187139941215088357867507892277),(973,436896996637483030),(974,139102919499972),(977,3449209),(978,544992183317766166),(983,8302025738897511932049),(984,1117012568181407864),(985,6936818032816711434380),(986,1085493419378278533),(994,1139536614974202029),(995,16980287635),(999,60479649800217),(1003,1139543211977056432),(1004,14094924823110016024646),(1011,552147553871704218008820039700),(1014,9335160511064878801074),(1016,77380587633869427754893516),(1023,14647097636781151133702),(1027,125908511531156),(1028,616568496804028899145200844934),(1030,89469366052500624518725640),(1031,170430141210649),(1032,86871217586308),(1039,1013428127954239647),(1045,8523395679381877997718),(1046,131953543258246),(1047,77380587638373577205080233),(1048,80273342496881),(1051,4464548928746804092936),(1053,139102651064468),(1055,1585381974309847072),(1056,16913187028),(1057,6896281739058667973788144228270086),(1058,131955690741894),(1059,139102583947288),(1060,508960090045620249),(1062,9298240002969432629444),(1063,2150190453584401461496005454520324),(1064,9261373532570748764310),(1065,1139528367697362984),(1066,1139547059529613432),(1068,1139534415213011092),(1070,14698586308),(1079,729663413110751364),(1085,69217939977471082215030897),(1086,9298240002968425955524),(1087,9150598491986426708088),(1089,8855450583504914628740),(1091,1387164214124453908),(1092,1139547610023633044),(1093,9445872508951535935657),(1094,15681344921750932439087),(1098,436878302590976020),(1100,8120664096),(1101,279807395833728110513388732462),(1104,66528036986897),(1105,114363102429319),(1106,479174070493839378320782106385083955093524),(1107,544953148775759880),(1108,9445818456959444811983),(1112,1116972980930379896),(1114,1112492474403037348),(1120,117661972242456),(1128,1139548160853287093),(1135,4169464099250867585028),(1140,262474421489161483201370275844),(1146,936857587298902149),(1151,175929444237353),(1155,2271899775857433903283341997129772),(1159,9335137992516516233392),(1160,1139548160517644476),(1161,609133602755144512689226924182),(1162,828759099802173585),(1163,846777897163497605),(1164,139102583947422),(1165,25636356179),(1166,923334691372802184),(1167,3416421),(1168,58488181990143066294456934038170517536),(1169,17181909207),(1170,11363577188362316300313),(1171,1387155418501259289),(1172,3383639),(1173,3383607),(1174,18857902102),(1175,238708374114582548),(1176,382835107532316694),(1177,9335169515514951745656),(1178,9335183041157240832120),(1179,210014909112423),(1181,27716730902),(1182,23019110422),(1183,1139537163924217958),(1184,76171182104325591295041700),(1185,138003474981012),(1186,1720513061868585126),(1187,20804182038),(1188,3383679),(1189,1139533865389334624),(1191,495449291633688608),(1192,1067469667436363860),(1194,1153060609405583580),(1195,1085494519159070935),(1196,138550545391637),(1197,170432422879279),(1198,2629753),(1199,544988887534764064),(1200,1387155418434150425),(1201,8194856082979735404881305390972934),(1203,262472306053458114634320543810),(1204,1139543211977121997),(1205,549492487162134560),(1207,1333088032240345093),(1208,7932847631706153353351),(1209,53332153114649),(1210,3416405),(1211,846777897163571333),(1212,1139543212245663940),(1213,62128917299217),(1214,139100570427539),(1216,1445708812874547232),(1217,139102516609205),(1218,8855365009064680710278),(1220,15200572009439448866836),(1221,262472608284849956897687650308),(1222,14094852763866106617878),(1223,74961333834901890245099640),(1224,123709354033357),(1225,66524010545172),(1226,130857387614374),(1227,59848063818106017361830023),(1228,4464603011528778162208),(1229,122060220391559),(1231,1139536064413335652),(1232,8120565792),(1234,60479448154144),(1235,67077591662624),(1236,2629943),(1237,27491012231200),(1238,1112492474403037332),(1240,1387141674538803220),(1241,9445872508950126370961),(1242,1153054010859290784),(1243,169328347742228),(1244,66526292385817),(1246,9445872508951536042172),(1248,262470492037476332793191841836),(1249,127001713893401),(1250,968383332164452484),(1251,77380587593330983257678030),(1252,120960709206164),(1255,1153060609606779061),(1256,210014305050718),(1257,139102516822164),(1258,27917778976),(1259,13758939272),(1260,3416373),(1261,9445872508950931939516),(1262,1153060609002676412),(1263,140754468692149),(1265,68010121088617062100770900),(1266,11807303344999421444116),(1267,1031444175261311141),(1268,1108003719927292039),(1269,1121518367436087446),(1270,9335178524913900683425),(1271,9335083926778918805640),(1273,15089819494548301340693),(1274,20871856222),(1275,3383655),(1276,123622995615119364820508680),(1277,16913473632),(1278,25636356147),(1279,108210888628097960200814670),(1281,1531270607113969684),(1282,508967237341282352),(1283,9445872497405590012092),(1284,15089616805076205092868),(1286,463918595072925721),(1287,9335137998564702724284),(1289,1153060609405452476),(1290,1720563080452825110),(1291,32988704587808),(1292,270245118056103968),(1294,32988905865236),(1295,14765695123),(1296,14295867540),(1298,9335174030111373131952),(1299,13154000905),(1300,6490650879657526347626970867998752),(1301,120960574341233),(1302,77380587629366377950445736),(1303,125909249728676),(1306,102770058275970783923052564),(1308,3137879),(1309,108211847827263496127111200),(1310,207264854761513),(1311,67076517937190),(1312,170427591024662),(1313,1783483730447679532),(1314,981902929958592674),(1315,76171182140342292813521032),(1317,3449129),(1318,1333091880732368901),(1319,169328817643556),(1321,756671264361775144),(1322,139102919516319),(1323,66528037117984),(1324,139103590695117),(1326,1139537157682937943),(1327,20804182054),(1329,13134545706772720951337),(1330,3514711),(1331,851279296895164548),(1332,954862636805177428),(1333,113812607926407),(1334,9298240002968560173204),(1335,76473450461721297935818940),(1336,62870636630566821218623528),(1340,1387199398496583700),(1341,10330415394599735599109),(1342,436900847075950624),(1343,67103020832468479694332049),(1344,139102516822037),(1347,8302025743298779676831),(1348,981899629007347752),(1349,1062975420302393508),(1350,1720437186975457367),(1351,15089733919008555704326),(1352,175928370397209),(1353,118211795779732),(1354,1787965337157812228),(1355,1531274456545517588),(1356,1787965337627713540),(1357,9076816018191838306482),(1358,84634253119417909069946900),(1359,1531305793096949828),(1362,1387155418031357977),(1363,14610298737421724516418),(1364,56631359103001),(1365,508966138031079441),(1366,125909249466501),(1367,77380587498732848476881044),(1369,8412152194057900466201),(1371,21476286524),(1372,11363577184513824161817),(1374,27716730918),(1375,1108003719927357575),(1376,18857984032),(1377,15369674915),(1378,1139542662422634677),(1379,171154379704025096),(1381,1751936540138848260),(1382,9076883578784258318534),(1383,1108005919286091926),(1384,13960249479),(1385,66527366406169),(1387,1657386792527863825),(1388,10330559516384881221654),(1389,132505782591621),(1390,1616859344019447902),(1392,1261030437799796743),(1393,123709958094993),(1394,9445872477612233072813),(1395,72845455265533977341075592),(1397,197369921331294),(1399,959370086870974611),(1400,127008694296791),(1403,33551491928950896100589612),(1404,3726683693039764185108),(1406,202317723697199),(1407,1657386792527913008),(1409,1153060607928934560),(1410,1153045214363574432),(1411,136905372737720),(1413,132506520756388),(1414,1860096054423994406),(1419,9445872513900143747260),(1420,1080990368634101844),(1423,139102583545977),(1424,1022418282630906004),(1427,1013430327111630998),(1428,1108009217821393103),(1429,9445872508401713119451),(1430,1031425481885761669),(1431,1612349146651205670),(1433,131951059410985),(1434,8117414159882596286597),(1435,1135044011402985687),(1436,1080961229026295973),(1437,8781650092015765151889),(1439,725146062138015752),(1440,1139534415078768788),(1442,113812809744520),(1444,1153045214095073440),(1445,16711868600),(1446,8302039254093500825732),(1448,633901773785977887723682726069),(1449,15384967400829514850324),(1450,120960574963893),(1451,9335034403677772824780),(1452,25636380763),(1453,123314603042287727034376258),(1454,9076766473646993424437),(1455,1139540462862303411),(1458,138003139313814),(1461,3910984495093021786156),(1462,8449608703087040037028),(1464,118209647992979),(1465,32946918338680239438708780),(1466,13209309965288424726560),(1467,544953148775776276),(1468,1013431975909367967),(1469,66528037625950),(1470,1153060607929049303),(1472,53332421550112),(1473,139102516822197),(1475,1531305792627163204),(1476,20804460563),(1477,20803952659),(1479,1531277205727518788),(1480,1585320401255964704),(1481,1950076232515371016),(1482,1080994217999442092),(1483,3579091739247865233428),(1484,207263780880409),(1485,25636356155),(1486,32039965719555534293139522),(1487,1612345298024710185),(1488,1135039063399170237),(1489,936862535100989575),(1490,210014305001551),(1491,139102516822221),(1492,9150589481488032718968),(1494,1108007568553951255),(1495,936845490254913669),(1496,12987016787981436035104),(1497,1612345298024325127),(1499,23690199062),(1500,66526963433497),(1502,120960709206197),(1503,8120885315),(1504,13023815693936053395461),(1506,9150431836806961201300),(1507,8892371093253319286929),(1508,9150553421901131186296),(1509,12544240884268098854917),(1511,3129451),(1512,33853944744784538091667500),(1513,68916594074378699415814276),(1515,270233571506176020),(1516,210027525054511),(1518,139104933036273),(1519,127008492937429),(1520,56497869158021764166160151371535556628),(1521,20804231206),(1523,10330559509787811454981),(1525,544994935452770340),(1526,6896281739058667973788143892611076),(1527,108211847827261846859669536),(1528,76473708756679523212951740),(1529,1603340847884836932),(1532,9445872513350387933372),(1533,33853944758301934177763377),(1534,1139547059999326328),(1535,56497869158019043824780075127055523860),(1536,21476384800),(1537,9335115471767049961634),(1538,108312969494662),(1539,210013029802063),(1541,1612345298225651719),(1542,14094897806459651350560),(1543,25300434976),(1544,1387137825308483604),(1547,72845455265533977341075596),(1548,1819512527466668073),(1549,36573917050347925769756694),(1550,122060220711091),(1551,127008023117960),(1552,1117025213370474616),(1554,13577312605487772336145),(1555,9445872508951535780027),(1558,130305886814344),(1559,633901773564598932895853519010),(1560,2941239),(1561,24092491814),(1562,14942340134597927993410),(1563,14610298741271156064322),(1564,68916667681155480130322457),(1566,12986944723789791100945),(1567,15503482966),(1572,7859209291242790887558),(1573,121510330744965),(1574,118211795656837),(1575,114362967720069),(1576,13758505093),(1578,1108003719927685279),(1580,118211459817607),(1581,113812742217864),(1582,31133566403653505653219348),(1584,15385134050510751096882),(1586,136905372655779),(1588,13960265861),(1589,1026937277233332422),(1590,1040445876286398599),(1591,1108009218089869462),(1592,1468220762757849127),(1594,25301278830),(1595,170431214927919),(1596,421967749342159459622477478531062644752388),(1597,69219231389185426411004063),(1599,544988887400448032),(1602,1153045213557817503),(1604,125908376912020),(1605,9445872513900143747292),(1606,1013431976244936864),(1607,1026929028479910053),(1608,1914091971422060592),(1609,1085493418036592804),(1610,29319919527919614859411478),(1612,1603411766250586180),(1614,262472608284849956900372332588),(1615,9445818459157528420528),(1619,1108003720128938134),(1620,815243901531111464),(1622,18777495616067495222851165422361100332),(1626,120960709206212),(1630,1603340847884836900),(1631,1153054010859307168),(1632,1540278906820018201),(1633,125908847091925),(1634,4464575992129231691817),(1635,8449559153044570308740),(1638,210014841978902),(1639,8120606742),(1641,169328817643540),(1643,120960574963845),(1645,1261061223655587860),(1647,32988704538646),(1649,1139543212245655733),(1650,9076838540038265700486),(1652,139104933036257),(1654,1153054010859307228),(1655,14765695109),(1656,1139548161390158005),(1658,132505044287624),(1659,12684566560),(1661,132506252247176),(1667,9335137994716412084412),(1668,1116968032187777040),(1671,125908377288852),(1672,1139534415078768836),(1675,139102516822212),(1676,1085491220020125855),(1678,1400670067352027156),(1680,1153060607593439420),(1681,1139548160517439581),(1682,1067478470241157318),(1685,1108007568553951367),(1686,981901280825409620),(1689,3023169),(1690,74357129229057803179778183),(1691,136905708413153),(1692,136905372737751),(1693,1400679964164538406),(1696,1139543212245663908),(1706,139102651064525),(1707,118211392823431),(1708,10603995169),(1709,7859069662060277170216),(1714,13577312605486631493677),(1716,7231862348606625349765),(1717,123706333732904),(1721,9150242661430939549736),(1722,139104932864184),(1724,544991083806138388),(1728,923346238124064922),(1729,123314344747336099095494722),(1730,140754468642997),(1732,633901773527669423098173849748),(1734,29058572326),(1735,238051180060713),(1738,170428396429350),(1740,1261055726097432584),(1741,13134590742771008118852),(1744,732948758531360015135107252228),(1745,262463237744553761984097738756),(1749,1657386790648406055),(1750,4464598510126361813012),(1752,11438233373678686634002),(1753,1040455223410417811),(1755,210014103625815),(1757,12544168821175965876229),(1758,262472003526792244406432153644),(1761,1585320401457225760),(1762,139104932995287),(1763,1157562007659872340),(1765,252559716987521837668862312452),(1768,3136216737648679845913),(1772,19948751844240868136501252),(1776,210014103674967),(1777,9150598490336890830968),(1778,1008926177124515936),(1781,139103053660184),(1783,11363649242107862130708),(1790,13503521126143398363185),(1791,1067476821644779680),(1795,170431214952489),(1796,1819512527668027438),(1797,175925417607213),(1798,10330559516384411435016),(1805,231997674965759239698600960165566782870690562478080018),(1810,210014304976943),(1812,8120942630),(1815,1603336999258267693),(1816,1842030525804879918),(1819,59847953106111429574983815),(1821,115461750888668854173417566),(1825,1139543212245418148),(1826,135805055565988),(1830,15101304990),(1831,1008905279020638229),(1835,1603338098971279396),(1836,1080962874132307989),(1838,13577312605488510509093),(1842,72844643581776435227148424),(1843,12544204851622588293140),(1847,1085481322804486279),(1849,1387164214124494893),(1850,66528037167136),(1854,238071984275478),(1867,175929444540433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692196 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a1acc4951655 0xf64538435b92ee 0x70c0e284e686bb 0xe8603289f88707) (w 0x21921d4c9f306f9 0x2ae21ddc8730002 0x19742e385c50a06 0x3943d089750f56)) (q (w 0x155472e8508879f 0x109e0728bfe87a7 0x2822129c00104a5 0x29a218cb5b07c6) (w 0x39f43cf443f977a 0x3e4053448d8f56 0x56e0ad80a681f3 0x29c21fec3fd0f15))) (q (q (w 0x2a5403487c91512 0x44c65444c990be 0x58409a815e899f 0x57e266816c826b) (w 0xa5c053416188e6 0x15f436685a6852f 0x24140c688be88e7 0xc56988bc89a3)) (q (w 0x139e0c684e39386 0x27740448c170d21 0x18dc18f819f1a5a 0x12940b988390812) (w 0xffe1ff89e28813 0x15a2274c9b90fe5 0x2dc27480a7105a 0x12943d782010112)))) (q (q (q (w 0x131c45b840902e6 0xffc2918635118a 0x5cc25286530986 0x7dc15c81fa87ff) (w 0x6860d080a68813 0x29a14dc29d0535 0xaf405342bb8576 0xb0616080a6857b)) (q (w 0x29a161c2c3014d 0x3d405344c3922e 0x3be07780a681eb 0x29a15bc2b7014d) (w 0xae405340fb81f6 0x6960d280a68573 0x29a157c2af014d 0xba40534295852a))) (q (q (w 0xbae17580a685d3 0x29a0d3c1a7014d 0x6b405341ab8356 0xb4614e82d0835b) (w 0x6ba169c29d05a5 0xa740d941af853a 0x6d614e81b48367 0x29a17bc29d05ed)) (q (w 0xbcc05342b5856a 0x13a64e780a685e7 0x29a27dc5fb014d 0x2c84053450395ca) (w 0x14465c180a68a13 0x29a28ecb71014d 0x2f14053453396a2 0x14fe55780a68a73))))) (q (q (q (q (w 0x29a2a6ccf1014d 0x4e40534555965a 0x158e14e8cc68273 0x29a2b4cc4d014d) (w 0x277c053456f99c6 0x161e6c280a68af7 0x29a2c6cc49014d 0x2344053458f916a)) (q (w 0x164e14e8e4e8b23 0x29a2cec29d1cb1 0x260c05345a9935a 0x178e3e280a68b5b) (w 0x29a2fac97d014d 0xa7408f45fb955a 0x183e34a80a6823f 0x29a030c29d00c1))) (q (q (w 0x85c053461193de 0xbc617880a6842f 0x299a329cac5014d 0x184c0534657853a) (w 0x5de0bb80a68c27 0x29a32fc29d12b1 0x20b405346458c8a 0x1a5643d80a68d13)) (q (w 0x1562114c29d0451 0x2bbc053429d853a 0x1a6e53480a68ab3 0x29a364c77f014d) (w 0x2d54053415582aa 0x3ce07980a68e4b 0x29a267c4cf014d 0x280c2cd40a78812)))) (q (q (q (w 0x172455c44098642 0x8400f877f886e 0x231401d88bc8043 0xf3607083cc8f2b) (w 0x17445d384ab0fe1 0x23242fc81db0b9a 0x140426d88650122 0x193a0edc5770b2e)) (q (w 0x38240938101003e 0x37441a88aa5125e 0x1eb60b4828b01ca 0x4a40f88b45094d) (w 0x173c1968a2f0886 0x197410241298ba2 0x374470487010f5a 0x39449781050516))) (q (q (w 0x9844d547ad82d2 0x31c21d47c58386 0x12041f989d912ea 0xb8408281010c42) (w 0x22dc0728dd1125e 0x17e430085cd0252 0x232c2cb828b119e 0x2ec2063c16903aa)) (q (w 0x12e461a8d831782 0xb8c718864f03ba 0x40408283551c12 0x24c45c080e51ba2) (w 0x24406388c88253 0x1b5470340c791ae 0x232c063886500e6 0x17e42558954818f)))))) (q (q (q (q (q (w 0x24446487ad116e 0x7cc43285510386 0x31c27c809d03b6 0x235c2bb8893119e) (w 0x1e5400188cc818f 0x1261f5804883b7 0xfae14a82e90581 0x13d21f9c51d1105)) (q (w 0x2d243308b051bc6 0x19142ed8d0e8cc3 0xd841b580570b1a 0x1c34545405782ee) (w 0x6b407d803f088e 0x145a01fc1771162 0x3c41c045098a12 0x10744c8458d99de))) (q (q (w 0x15dc24685ec8c8b 0x31bc32d84608e1b 0x11865948733022a 0xd342318b270025) (w 0x3fc667882288c7 0x179423e864508c6 0x207c408446382b6 0x33bc231875d0806)) (q (w 0x100c40f446381e2 0x118c39984610eba 0x191420e8cef01e2 0x11fa222c41d088a) (w 0x127c22240cf819e 0x12442508a44888b 0x22dc27188c688c3 0x2c0c057820088c7)))) (q (q (q (w 0xccc28340af9692 0x27644ba8a348923 0xca42b0851289c7 0x2541f080228ac3) (w 0x19a461b865104e6 0x106c38287070d7e 0x24ac52082be8047 0x336c340821f0cfa)) (q (w 0x5a446780d917ae 0x176c52c8200812b 0xd9c2218633078e 0xcb442e8a0706d6) (w 0x189431988d2857f 0x6d42cd823103da 0x235c25582bf1196 0x233c0fb87f501c2))) (q (q (w 0x233400d82591126 0xa2c04888c90076 0x13e40cc41ed916e 0x343c22388cb0636) (w 0x1d7c070842101e2 0x6c0f680790fea 0x22dc145803b119a 0x322473988ca8333)) (q (w 0x364070818918f2 0x15dc38b8a1d054e 0x285c0e18893119e 0x23341458cdf0202) (w 0x1b8c4a4892b0076 0x7b618186e513b2 0x84c64581b51cc9 0x2f7431885cd0412))))) (q (q (q (q (w 0x6dc0f688d30c66 0x1e43fa8169142e 0x1f1c25582510ebe 0xa2c04888c9107a) (w 0x219446b82bf916e 0x1fd401d88cd013a 0x185c46b43c79196 0xcb412e82288837)) (q (w 0xd2406b4447916e 0xecc0098a6d07da 0x17e4289875f0c2e 0x17442ed841f035a) (w 0x5dc6878c890896 0x22dc07c88b7065a 0x17e420d844281af 0x28bc722851b0bb6))) (q (q (w 0x1a7220dc8b7065a 0xdac1b3885d074e 0xcb422385ff03e2 0x144a223c41b116e) (w 0x176c1b583670d46 0x8a438e844303e2 0xcb42ff841b088e 0x146a06bc0d7116e)) (q (w 0x2b6c1b54229834e 0x111e2bb88d28837 0x185e2e18c330dc1 0x1b5427b876f0dc1) (w 0x103a27bca5f0aee 0x9040be46318aee 0x19161f78ba28483 0x1a1c63f8a27024d)))) (q (q (q (w 0x252a32dc5ef0f56 0xa746874669893a 0x1a06196807f005a 0x158403c8cf50025) (w 0x176c20f8563062e 0x2b0c221854b143e 0xfb4133454b865a 0x108412b8563062e)) (q (w 0x228a133c32d1586 0x22c22b1c01307da 0x7c40b386010cb6 0x101c2d880830032) (w 0xd9c1b08a2f0a26 0xc543c083190f1e 0x99c68780d901e2 0x158c24f84811586))) (q (q (w 0xcb42a584a9092e 0x59c340841a82cf 0x59e196854b092e 0x95c2b185fb0709) (w 0x2884687847b0bb6 0x59c0bb8ac301f2 0x107c12b4167865a 0x20dc00c41778842)) (q (w 0x2aa447c41f18f02 0x804350863a84af 0x4cc24f877d0f5e 0x59447187e11046) (w 0x58c401816702d2 0x106e03b864484cf 0x107e49489491319 0x176c22184ab1219))))))) (q (q (q (q (q (q (w 0x12ac3854421865a 0x10840b3832d0952 0x28ac03c829c8843 0x242419684210886) (w 0x12ac43e429d82ce 0x3e42258d0f1442 0xa760b3832d053a 0x2354210c0f9100d)) (q (w 0x21fc1a4803e88f7 0x4cc0248363093a 0xfe14e832d02ce 0x4cc02bc04900ad) (w 0xd260b3832d1586 0x152e19680f90895 0x238c0b388491211 0xd2623d88030692))) (q (q (w 0x8a430883b3148d 0xcb42a5834910e6 0x22c21a4c29d02ce 0x156405380fb00be) (w 0x15c45d0822b0582 0x29ac458405f8766 0x24cc160855901f6 0x177402f80a78c36)) (q (w 0xcb40d38229145e 0xb0202fc29d02ce 0xcb40538ba101f2 0x29e1d9829d02ce) (w 0x29c0d584ab0ae1 0x28ba053c3b302ce 0x283207dc5dd055e 0x9bc3f042298676)))) (q (q (q (w 0xd941ec83ef09c2 0x238c24089330452 0x201c46a890d1212 0x13f40c482b911f2) (w 0x3ec05385130a36 0x99c4018167065a 0x21cc01f8349053a 0xdaa01fc54b00be)) (q (w 0x59c47181330092 0xd9a02fc32d053a 0xcb46618933068a 0x2632053c90d053a) (w 0x24a44a484b70aee 0x1ef46db8b9c81f7 0x32543a68a651b86 0x12dc2bb841f08a6))) (q (q (w 0x2aa402f4133896a 0x29c46a811f11f2 0x17e4868803007e 0x29e0ec884f0555) (w 0x21d208fc4cb02bd 0x266c6ad415f8956 0x272466b880b023e 0x107443a8ba702be)) (q (w 0x57e1298865023f 0x57c439863919d9 0x76402484ea83b3 0xcc31a849d0276) (w 0x180209dc15f10e6 0x18cc2c381d985a2 0x21ac55487ea8453 0x8ae08f88650076))))) (q (q (q (q (w 0x57c439813b10ce 0x4dc02b88668277 0xcb43ce87eb1552 0x219401d886b1052) (w 0x165c09d84af023e 0x33a202bc15f10e6 0xb4415b89ed0b9a 0x22241ac804909ea)) (q (w 0x4ec6ba8635093a 0x15c0af88730b2e 0x57c115887280af 0x21c202bc05710ce) (w 0x57c43980570452 0x8942d1405790ea 0x47e1728269054e 0x171c07282e30551))) (q (q (w 0x57e17189b08277 0x9a42d182270601 0x202c28e835c844f 0xdbc16281dd0276) (w 0x5a41658b910152 0x21942bb885f10da 0x197402b88630372 0x1bb408b87c90756)) (q (w 0x165c31a814c8277 0x21cc3f581170f92 0x1efc376886516f6 0x218c0dc887513a2) (w 0x96409d414d80ae 0x1fac0a688671522 0x1db43c68755044e 0x1ee43dd87bd0dda)))) (q (q (q (w 0x4ee2bb89d10f7e 0x21d40a6c6331459 0x8a609d887103bb 0xbcc115c2ed0551) (w 0x27f4301862305c2 0x1e7c32e89490c5a 0x6e443a85ef0f56 0x21d42af805710c6)) (q (w 0x4ec438822910e6 0x17bc0ee88728453 0x94e09d88710f46 0x218c133c1b910c9) (w 0x2494179426f80ae 0x18a471d85c305c2 0xa743588af6853b 0x217c0b48b911b86))) (q (q (w 0x2e6c2af87510dce 0x1eac32e82530f72 0x21d40a688730bde 0x218c114813b10e2) (w 0x131c676422980ae 0x219c129c6371016 0x21c413788750452 0x3d40a5413b8276)) (q (w 0x8745274229810a 0x218c01d83ba843b 0x12406942a780ae 0x179c27e8af112ae) (w 0x179c00740d38696 0xbc294840a801f 0xd9c54483cb15b6 0x14d2157c33118d2)))))) (q (q (q (q (q (w 0xabc3a38255021a 0x141c2f384fd001e 0xa9c007c0d30696 0x202a069c13b10d6) (w 0xd2c069810d8416 0x4ec43584fd054e 0xd2c27e810c81a7 0x6243bf400f801e)) (q (w 0x39428985150636 0x160728004821b 0x15dc2398dab0dc1 0x1e343cf894913ee) (w 0x9842d3413b8f4e 0x9562dc88988417 0x244c3f580ff0db5 0x17542eb860b0ac2))) (q (q (w 0x341c31188670b9a 0x217c414886d0abe 0xa9e43a80d3095e 0x175c22d833b07c9) (w 0xabe43886230b9a 0xf9437e8c710dc1 0xa3c1de86710c56 0xabc2a885a115fa)) (q (w 0x1134257886d0e2e 0x1e343cf894913ee 0x15dc17085ed0f4e 0x1bf44ff42af90e2) (w 0x1c5c31586710b7e 0x1b3411d86e0858b 0xb8415382ae85db 0x21d4007886b01a6)))) (q (q (q (w 0x1e7c4a48716854f 0x113443682c4855f 0x17b43cf894913ee 0xabc2ae43498aee) (w 0xd241b683bd0b42 0x15dc2f687a70f1a 0xef46b285b6855f 0x10cc19284348693)) (q (w 0x30dc38a86f50b8a 0x2a1a192c57709aa 0xf64192886706ea 0x21b42ab82210b4e) (w 0x1e844ba844d10be 0x202c3cf894913ee 0x1e9c3c685770692 0xa3c02b88630bda))) (q (q (w 0x8862f687a70f1a 0xe5c5b984710c55 0x4ec17683bd15fe 0x217c2bb8221055e) (w 0x1e343cf894913ee 0x33b209dc5ed0f4e 0x294c43342218c6e 0xa9c09d88710442)) (q (w 0x21ac06984af0a02 0x116a007c875001e 0x4ee2f2845f059e 0x144c147cc050a29) (w 0x266c09d85db084a 0x17e425786191016 0x195c15a413b8bca 0xa9e28985150662))))) (q (q (q (q (w 0xdac15a802f0cad 0x2e84194851707ee 0x35ac6ff42a7854e 0x11fc02442af9742) (w 0xbdc01782db06d6 0x146c15a8657045a 0x5b40678318845b 0xabc11683290662)) (q (w 0x176c594845f1a56 0x4ec31f82a70baa 0x2d2c0ee80d3095e 0x3c43985e50bf2) (w 0x117c21e8318819f 0x4ee2f285db1a56 0xb020b6c2d11695 0x5b40d68115099e))) (q (q (w 0x117c695813b0012 0x34c25785dd0bb6 0x33c00788730bca 0x17ec21e88308013) (w 0x12bc22f8d2b02da 0x17940ee887101a6 0x3e004800f10e6 0x33e257899b1015)) (q (w 0xcc4098802f16d9 0x29140178c2c822b 0xcc428981150a2e 0x109421180cf062e) (w 0x12bc4148009001e 0x251a004c26f01a6 0x1be2007ca5f0096 0x10cc21a839301c6)))) (q (q (q (w 0x10ec1c98bfe805f 0x7fc1f087c881a7 0xb2412c804b14e2 0x10bc28e8305058e) (w 0xbc2e480d301ca 0x137443283d90972 0x1d5433a84e11722 0x1bb436c868712ea)) (q (w 0x1eac3d087a91016 0x1204280886d0bde 0x15c43181690012 0x202c0b78298805f) (w 0x64c4a787c9019e 0x12b424c81690902 0x21c42bb85e50012 0x21d402b88531b8a))) (q (q (w 0xbc439803b10d6 0x2a7c160402f8fd6 0x33e2f28ce88097 0x219c00484a510e9) (w 0x2a1c4054009805e 0x4566e28874805f 0x23d209dc30b1771 0x2a540208747180a)) (q (w 0xf6442f886d186e 0x10cc2e2850c82db 0x6240b6831d072e 0x12b41798a450a72) (w 0x37428e88750932 0x137427080d901ca 0x247c3aa8bcb114a 0x1e843d4868712ea)))))))) (q (q (q (q (q (q (q (w 0x21b424085ef0f56 0x5a400488691052 0x21cc3f5805710c6 0x302c09241dd822a) (w 0x2a541a5806510d6 0x1f241f08c3702da 0x14e401a814b02de 0x39406e82f30a3a)) (q (w 0x1374270887501b2 0x217c4368bcb114a 0x7740b4800910d2 0x1e844ba87ab0d0e) (w 0x1ea43aa879f13ee 0x45443987eb0bde 0x4ea032c05710c6 0x21b426a8b9b180e))) (q (q (w 0x1e7c4a4859710be 0x17bc3d487551722 0x12143f5816910e6 0x2ee209dc05710c6) (w 0x10c0388e3104be 0x2b6445384090606 0x197434386ed01ca 0x17bc3d089750f56)) (q (w 0x2e2c264416d82d2 0x1eac36c8bb904b2 0x5a435841ff8bde 0x49c02181fe845b) (w 0x14743d586870242 0x360c61b866502da 0x295409d84df0972 0x1ea43aa816910ea)))) (q (q (q (w 0x21cc03284850bde 0x2443487eb022a 0x21b442f805710c6 0xe843e441ff9016) (w 0x14e401a814b02de 0x7fc06c80e30916 0x360c600866502da 0x4ec26f84b9186e)) (q (w 0x1d545c88065090a 0x1eac3d486ed0d0e 0x21a442f886d0bde 0x15c43181690012) (w 0x77408a88730fd6 0x129412940359016 0xd643a803510ce 0x6244ff85991979))) (q (q (w 0x3642c285390e06 0x21b463f8bff084e 0x1e8448f897510be 0x11c3d487551762) (w 0x1a1c3cf89f709f2 0x15c43185f30f56 0x5a4004886910e6 0xd0c5b540658fd6)) (q (w 0x244c181840d04aa 0x16145bb896301fe 0x1942418d830d7a 0x21b427c8b75008e) (w 0x24434885f1052 0x197434386ed089a 0x2ec43cf89f70f56 0x21cc2f987a90eaa))))) (q (q (q (q (w 0x1fac0b4805710c6 0x11e1dc838706fe 0x202c53880c11bb1 0x2ee412c808b04e2) (w 0x2b6428588a70086 0x21a442f80e5079e 0x247c3d586870012 0x15c43185f30f42)) (q (w 0xf1435a406582d2 0x10c433184df0b42 0x10c287848300e2 0x1a1c5bb88a7114a) (w 0x1e8448f89750f56 0x1d545d887a70f1a 0x29fa021c5f30f52 0x126c59c8161148a))) (q (q (w 0x36245388539095a 0x2a240b7851d05e6 0x10c3e480d901ca 0x21c4434882915ae) (w 0xd42f486410012 0x17bc3d3878d09a6 0x218c4058a550fd6 0x10e436885f00ae)) (q (w 0x17340b0804706a5 0x189430f84ad0936 0x190443887eb05e6 0x202c26980350bd2) (w 0x28a441f404790da 0x1bb442f886d00ca 0x1ea43aa8bb10f56 0x19602b88630bde)))) (q (q (q (w 0x1940218551008d 0x21d43f5803510e2 0xf4c38b82e68087 0x1e1c3dd86df0606) (w 0x1dbc0728b5b0dda 0x2294270877313ee 0xd442bb8b9106de 0x11e48f897509f2)) (q (w 0x12e435c83d31381 0x1e345ba87170966 0x1bb44fb894913a2 0x21b43ac874d0ea6) (w 0x2443484f910be 0x82c4e040658aee 0x137a038c4b909aa 0x1c5c0388e25195a))) (q (q (w 0x1dbc3c387bb07a6 0x2ec41b7804713ee 0x21b448f80651722 0x13e402b886310be) (w 0x11e2bb800910d2 0x11c3a7876b06dd 0xec43584f90aee 0x217c436804310e6)) (q (w 0x21c4226800910d2 0x1fac02b8863006a 0xa7a004c7eb02d2 0x21d425286351ad6) (w 0x303a021c00910ce 0x2b8c3e4808b02ca 0x1240174047895e 0x11c4e8886b15e2)))))) (q (q (q (q (q (w 0x17bc3cf89491ad6 0x21d4252804310e6 0xd4438800910ce 0x326431140098fd6) (w 0x99a017c6030b7e 0x2602b88630012 0x1f4201ac4a113b5 0x3c6e5404387fe)) (q (w 0x15e56e8658808f 0x19630f8b950c41 0x3a2038c6410e21 0x22e2bb89f71292) (w 0x30608081051595 0x3a600683351925 0x4563e880030fa5 0x88c09dc08b0d49))) (q (q (w 0x29605283d682c3 0x584469863317f1 0x17a401d81db0312 0x14542ea861e82c3) (w 0x5b6179855f0c66 0x7540ec41dd9872 0xce456841ff8c6a 0x159469282fd000e)) (q (w 0x100c01d861d09d6 0x82e31a85f90b9a 0x1dcc12c823506d5 0xb042958a250882) (w 0x574179833b07a2 0x17e42e9820b0d9e 0x5b44cf84f90806 0x18d401d88cd03fe)))) (q (q (q (w 0x88e08e822e82db 0x1a943708305101a 0x15dc045840f0dc6 0xec46688d304da) (w 0x33ea11ac1d50fea 0xddc20189b3191e 0x96413580630fa6 0x18cc0ea81e103c6)) (q (w 0x2c3435241e18312 0x5b410581e102ba 0x233446584f9037e 0x18820f0c4030076) (w 0x7845a0849d056e 0x2c1c2fc85cd0ba2 0xec46688cb013a 0x1a2a0f0c7f50c66))) (q (q (w 0xbcc0bd8683184e 0x1b3c0ff816d07e2 0x20f40f0814d093a 0x23340df81d50c66) (w 0x244004414d8076 0x18cc0ec414d829a 0x7743fa416d83aa 0x5b40ea814d1192)) (q (w 0x59c179816083bb 0x53446487f51566 0xec466816d037e 0x18cc2c3416183ba) (w 0xe401e844883bb 0x26f4310817b036a 0x18cc01d82e104ba 0x5a450c403983ba))))) (q (q (q (q (w 0xa2c3fa814d1192 0xe60c481dd0072 0xf6645882f138d 0x4e40fa81c90ebd) (w 0x85c17885d302a6 0x20f406184fb01e6 0xb841e340f38c66 0x18cc2e686211916)) (q (w 0xe425580f30852 0x18cc2fc81610012 0x99435d82068073 0x18342b2856702a6) (w 0x20f431086250c16 0x3ce0b080090c66 0x19744a4823f1c35 0x1cac39187270db2))) (q (q (w 0x41408088430516 0x126413283b91262 0x39417182e5095a 0x23340b48893119e) (w 0x1fd401c88b70076 0x3cc240814d1192 0xc74286413985c2 0x2a643938c370eca)) (q (w 0x54e08284b917da 0xc8439387650a19 0x54c04a417b9796 0x187c0c4855102f6) (w 0x17342c780d9172e 0x4e406184fb0b52 0x18cc44988cf09f2 0x23340b0800902d2)))) (q (q (q (w 0x1fd401c88b70076 0x3cc240814d1192 0x1584132413985c2 0x2c5c2ea860b105e) (w 0x18cc17081391196 0x144a09cc1610012 0x182c4178d4113ce 0x54e2af86330baa)) (q (w 0x327c2e781ef0bf9 0xeb41d38e430a26 0x9920bdc55f0c66 0x322c0bd888b0932) (w 0x584004863302a6 0x5ee1458dd082a7 0x30bc30f85cd09f6 0x1fd40b48633107a))) (q (q (w 0x584004814d1192 0x78609c8039116e 0x1b2c33f872917c1 0x78e072892709c6) (w 0x17d42208e6f0ebd 0x30c27d85a90986 0xee40f0861b03c6 0x233c256849904ca)) (q (w 0x58400481690c66 0x23243fa8039116e 0x54c4658139029a 0x5ec17941538902) (w 0x22dc09c815301e6 0x23243fa81690072 0x6fc11a4039829a 0xe401d88cd0012))))))) (q (q (q (q (q (q (w 0x163a09cc4fb01e7 0x4e41798533034e 0x4e607980c30072 0x89c31787171939) (w 0x1e3437187bf0d72 0xb2436a892b0db2 0x8e40d382891196 0x25430782c3057a)) (q (w 0x234c2bb8893119e 0x2324061803b119a 0x1fd401c80f30c6a 0x1ae44e040958272) (w 0x79c48f82690f12 0x1c5c5d2889b0a0a 0x53627c857716b2 0x45c32c80eb0fa5))) (q (q (w 0x1ee4075c6ed0eda 0x232c418814d0f7e 0x6240d381a5052e 0xb0c15e8239049a) (w 0x233444988cf0c1e 0x30c46987f50076 0x232417d809501fe 0xe407981390c6a)) (q (w 0xcec4cb868882a7 0x2cbc32c87d3036e 0x1ee4376876d022e 0x58646985770f7e) (w 0xbe4123824d03e9 0x5340c482bb052a 0x58431585c30f8a 0x234c2bb8893119e)))) (q (q (q (w 0x5a4061803b119a 0x17fa0bdc2fb0fea 0x232c0f0c1a70b1e 0x30c01c815302f6) (w 0x4e431a88c901e6 0x7820a9c09501fe 0x16409a417b8186 0x30c418807903f2)) (q (w 0x1c01681d280b3 0x62415d829700b2 0x170c25787c5029a 0x233c0b0862b0c5e) (w 0x5a406185771126 0x234c01d88cd0fea 0x1ee40e480ea800f 0xa5c0a688310f7e))) (q (q (w 0xaf411c8189034a 0x232c003860f0586 0x3fc0a981cf02f6 0x233444988cf012a) (w 0xe446987f50076 0x18d446480f30186 0xafa003c2f30272 0x1c079828b1ba2)) (q (w 0xb617087f502d2 0x3cc01680911191 0xec06388cc805b 0x24543e940598fea) (w 0x5a41828e9704b2 0x1e4408f82c4812b 0x25244ec8ba513ee 0x25437186e50dda))))) (q (q (q (q (w 0x15dc46784f7036e 0x1c0b4828b0f8a 0x1fd407980911192 0xec466803911a6) (w 0xa2c3e28128812b 0x66454c40c782d2 0x6dc37682cb060a 0x7cc5218701040a)) (q (w 0xb8c1728e0909f2 0x22dc06b81ed1196 0x15dc44988cf018e 0x23240b4828b0f8a) (w 0xec46687f50122 0x16401680950bee 0xe446980f3000e 0x1f4c4ae877a800f))) (q (q (w 0xb8440a81730fea 0xb631b849d137a 0x9941e18615127d 0x15442e6860b0636) (w 0x283c3988621140e 0x26d44b4816319ee 0xe631b849d1196 0xf4004802d0379)) (q (w 0xb631b849d0072 0x2201ccadb06c5 0x69c004403d83fa 0x2566188b9e80b3) (w 0x35e26684cb1bc9 0x10746aa82b11489 0x38c418140eb869a 0x24d431040f384b6)))) (q (q (q (w 0xe5c1a3411f9266 0x16f413b85948253 0x27d44a341358b6a 0x5366ac88168273) (w 0x54e3e081690fa9 0x5860b2816b0fed 0x5ae5f8827f046d 0x51609580ef0289)) (q (w 0xd20bdc4030d05 0x12ac25140358c6e 0xe6c07283228333 0x33144c98101020a) (w 0x2acc0c884db0f4a 0x61459f8b02834f 0x22c46aa83810eae 0x6f63ae86371b8a))) (q (q (w 0x100c1b385230105 0x22c40d3878f0c6e 0x1ddc226875d1b8a 0x20e3c080090e92) (w 0x17c4041833b0e3d 0x1d746e288b10eee 0x179c67240838012 0xce45a6878a839f)) (q (w 0x69c3c784450806 0x113400487490106 0xc640e787770f02 0x20e3ae8dc51162) (w 0x20c2af828f12f1 0x1d6c041c3190eba 0xdfc31b8134834f 0xce41d784030eb6)))))) (q (q (q (q (q (w 0x11343ae8c3f088a 0x1d6a09ac1a70626 0x761898135003a 0x76431082b71681) (w 0x2c1c04885cd0ba2 0x63424e885717ba 0x1d7c3ae885b0c6e 0x1d5a09ac313003a)) (q (w 0x1d7c09a81a78372 0x16542da401d803a 0xc4c01d875d0422 0x4d4319875a826b) (w 0xebc1bf875d07f2 0x298c55941358672 0x5a45f78bd0839f 0x1d543cf89f709f2))) (q (q (w 0x2fcc11285eb0f52 0x25d448f8b8f1cae 0x1fa43bb85eb0f42 0xc6c1848831187e) (w 0xce41c887490626 0x743c781351162 0x19ba09ac1a70eae 0x2f443ba84b31736)) (q (w 0xe5c4cc41a78ab6 0x5a45ba8bef034e 0x1bb418487411062 0x1e7c4a489f70f56) (w 0x89427c87a90eaa 0x17bc3d0891f1cae 0x1d2418d87770786 0xc4c61f801d0f1e)))) (q (q (q (w 0x215c632875c834f 0x1fa43af8313034e 0x1fa418941a78626 0x4d40c6875a83a7) (w 0x2aa43c74135834e 0x1ddc0e981a7003a 0xc4c09a88570076 0x746a0875a803b)) (q (w 0x763ae8319180a 0x3444240824f0f1d 0x215c5ee85d10886 0x743ae875f163e) (w 0x204209ac0830fd2 0x2df41c784a1018a 0x3b400c8637153a 0x241a062c75d0fd2))) (q (q (w 0x28ec6d689e50736 0x5a455981cf114a 0x27dc3aa80c50f1e 0x1a1c32e8975123e) (w 0x1e843cf87a90dda 0x1ddc45885f10f56 0x6143af8c3f1b8a 0x2409a87570372)) (q (w 0xc243a088310eba 0x1d6c00e85190e92 0x1a46d140c58fd2 0x7dc12c8bb8826b) (w 0x69e0b488a700c6 0x3640c28a931071 0xd140de838e830b 0x33ec5be836100c6))))) (q (q (q (q (w 0x69c3c786370806 0x1d746e288b1030a 0x1d6c00e81830302 0x1e3a0c0c0c50fd2) (w 0xec3bb8aa90122 0x6043af8b1f10ae 0x2463ad87e9018a 0x24418b801d1a2d)) (q (w 0x7c43c740c58eb6 0xd8403180810806 0x39400e831510de 0x371445887810eae) (w 0xe2c0628b570106 0x1d6c04883850702 0x131c11040838eba 0x60e06185fc8303))) (q (q (w 0x2455988090f1d 0x1d742f287810306 0xe2c5ab8317062a 0x2441c283810eb6) (w 0x20c06287570372 0x6160dc84d08307 0x242024c4030091 0x3e434d4091802a)) (q (w 0x6f649f81da834f 0x54a06bc4c701ad 0x59c536415382c2 0x2be65f80ae82c3) (w 0xc420e7c445121d 0x39c16f41d39586 0x76611e82ec81cf 0x820edc1690ca9)))) (q (q (q (w 0x9ec004402181c6 0x78613e800881c7 0x220d0c1a10011 0x9dc00441e38502) (w 0x7be13a800883db 0x22040c0810011 0x1e4004407580ea 0x6960d2800880f3)) (q (w 0x220e4c1c90011 0x68c00441cd839a 0x6a60d480088347 0x2203fc07f0011) (w 0x30c00441e983d2 0x7c60fa80088187 0x220fac1fb0011 0x7540d8400983ee))) (q (q (w 0x6be0ea81ae8363 0xb520d9c1d50365 0x75414241f783aa 0x7560ea82d083f3) (w 0x4ca03dc10100f5 0x2fec21d41338372 0x9e4ba80270786 0x10bc215831d17fd)) (q (w 0x1ddc27c8343004e 0x1b7425784650bce 0x3fc08286071736 0x8b45ec8c1b16d6) (w 0x5a418283031722 0x2d5c18b83151062 0x2441c083850716 0x1d6c0018ab30e92))))))))) (q (q (q (q (q (q (q (q (w 0x1bb43a083090106 0x25d43d586870db2 0x1d543cf89490f42 0x3143ab85ef0f52) (w 0xe0c188b10f02 0x1642013c21f1835 0xc5407f84650b9a 0x1d7440884c7062e)) (q (w 0x2d5c001878f0106 0xe0406283850716 0xc0a041c75b0122 0x620fdc9a1004e) (w 0x20c0fd81650316 0x1eac3768811098e 0x1d04001878f0bde 0xe2c5ab875d0612))) (q (q (w 0x1d6c0488381070a 0x1e040c188b1018a 0x1d7400e831912f2 0x16428b40038eb6) (w 0x145c11881ae8033 0x30c2ff401d8a26 0x48c00f82aa8107 0x2b044fc401f81c2)) (q (w 0x173c5d4845e8123 0x2f2428d85150652 0x23ca062c51b0662 0x81a091c9010076) (w 0x1f620c1c1e103da 0x2ea0c5c7bd0ee2 0x1fca028c0bf00a2 0xa05dc805031a)))) (q (q (q (w 0xccc1e5853518d2 0xd2c2f3850709fa 0x7fe6258cee83fb 0x81603f80790005) (w 0x82e1a781cd0a6d 0x14e1a68053194d 0x25244e883e707c9 0x12bc57586588423)) (q (w 0x179465389eb0676 0x1cc36a82cc842f 0x1ce2ff80c3037e 0x9640db81890011) (w 0xc1452f8e071572 0xa2c37686d90cba 0x89610886e28443 0x19cc4a482e11c75))) (q (q (w 0x72113c6a70d4a 0x3dc001401d8bb6 0x2d7207bc83b0f8e 0x4ec0f2405d80ba) (w 0x78401e413b84da 0x7960dc88b883c3 0x8b6226894b11c9 0xa60158029136d)) (q (w 0x13da118cbe31831 0x742214235837e 0x2b6c627401d865a 0x91e6c787aa8473) (w 0x15410381a10079 0x131445440558392 0x94e1988002849b 0xa02ac05503e1))))) (q (q (q (q (w 0x3600b8013001a 0x68c04380e3046d 0x5e347837c8027 0xc14481a50581) (w 0x3fc08982c90d12 0x5fc47d41a38a3a 0x22404d820084bb 0x1f0a028c051017a)) (q (w 0x3204dc17502e2 0x9c46124175813e 0x4e2b6801284cb 0x366a0d0c1a103c1) (w 0x177402541e1863a 0x12e28d85150636 0x5400580110005 0x4600088c88017))) (q (q (w 0x268200ac2950575 0xf741be89f90156 0x17bc3d58687006e 0x38c05f426782d2) (w 0x99a043c16f010e 0x44c71b426787c2 0x1d61ab81cd00ea 0x7363ae89c51a69)) (q (w 0x9a607a8b350581 0x1a520e6c00b0399 0xa5454d426f8d12 0xa4c209879284eb) (w 0x46c3498da084ef 0x3662060c96f0182 0x336a035c06b149a 0xdc327853d0202)))) (q (q (q (w 0x6be29681ae8237 0xd7a13dc0590011 0xd8402d83a70b1a 0xc9c1a5869706ce) (w 0x5d405e405b8016 0x78c0bac16f08b2 0x5d41fa800c84fb 0x18ba13fc1e308b2)) (q (w 0xa432342418482 0x36c400286770876 0x37c1458037001e 0x135c0798d8281bf) (w 0x3c27942818972 0x75e36c873f03ae 0x992142c28d0a61 0x5a132ce971a66))) (q (q (w 0xa3605489a507b6 0x28a400b8c910dd1 0xa32147c4b909aa 0xa3614284550f32) (w 0x2a644ec89750041 0x189c0ed80910dca 0x360c35e8aa7002e 0x39414284850906)) (q (w 0xa3c146401782d2 0x2462428483050a 0xa320edc02b0df1 0x121424180170972) (w 0x88200bc16901ca 0x9943df87db0102 0x5c2a18123179e 0x5a146c169006e)))))) (q (q (q (q (q (w 0x5e40e8428f9202 0x15dc0e280910ffe 0x121424187fb09ee 0x197411540918076) (w 0x274450287bf05fe 0x136426b87fb0aee 0xec14587fd0122 0xa344018037089a)) (q (w 0x26941ee86f08123 0x74625c80a90cce 0x31dc0e183411a75 0x74435a89c10dfa) (w 0xa14172810515ee 0x20040b48dd11262 0xa2c01d88f70b3a 0xdc04888fd1212))) (q (q (w 0x2462428483089a 0x120e8c16f04fd 0x39a115c3031352 0x28fc477838909f2) (w 0x188c2ea86030ac2 0x9fe2b2828b1202 0x1ec2146c32109c9 0x30d432783b904fe)) (q (w 0x22bc4808e091382 0x34ea13fc2e505c2 0xa5e57b8c770386 0x119447787091751) (w 0xd2c537828d0bce 0x1bf41a0829711f2 0x11346c186b50ca2 0x240424284830902)))) (q (q (q (w 0x3632146c28b115e 0x18bc4d287bf0476 0xa3411dc4b90b06 0xb841728a5504fe) (w 0x208c07f8101020a 0x5a44988dd1050a 0x12140488dc501ca 0x200c14584810906)) (q (w 0x76a048c0911b8a 0x27645a982ad110e 0x34240ba87e083b7 0x38c40ed89d484ff) (w 0x12142418d831382 0x97c13f41db850a 0x265213fcc2104b2 0x8ac50e428d8aea))) (q (q (w 0xf7417286f08457 0x15fc0548455134a 0x2a614281db0972 0x3084684827d0fc1) (w 0x9f64968cda83b7 0x25d434280210d51 0x1b4436b865113b2 0x41411d8c771b06)) (q (w 0xa2c49880a90202 0x15ac3968a588043 0x41c2d8811e8153 0xda41708c2107da) (w 0x3646b989c5143a 0x2c4e48251143e 0x231440181690902 0x12bc09c411f8122))))) (q (q (q (q (w 0x180c5b2837301fe 0x28ac50f80c9138a 0x242420e805f04a2 0x47c064c6410016) (w 0x2442698481118a 0x80209ccdc5023f 0x8ee0058a4518b6 0xdac0f783af1805)) (q (w 0x2241fd8087017e 0x204c52a816f0476 0x2c6413287d10102 0x47c09c803b1186) (w 0x24600584810122 0x4f205fc9e91041 0x1fb414d820d0426 0x13fc1b483c90402))) (q (q (w 0x14c6aa8cc3069a 0x2442c580f7143e 0x47c09c85e50076 0x1f42048c00b0902) (w 0x269410082710d42 0x295446184af099a 0x117c0888002823f 0x296428d85db0352)) (q (w 0x266c2f283290ad6 0x4c603f81308273 0x335c5d480eb131d 0x244486413d9aaa) (w 0x2442698b368353 0x29e400442018352 0xda449d85b30d8a 0x329c0298abf01fe)))) (q (q (q (w 0xa2c07889c50006 0x335c49184af01b2 0x179420e858b1392 0x39401040538016) (w 0x12040b48053118e 0x23ec48288b30b2e 0x6a410088050076 0x132c00640218122)) (q (w 0x23e04781ae8123 0x2622078c4cd18f5 0x36407f828b1276 0x17c4e4869711de) (w 0x23e40108481095e 0x5aa0d4c8f917be 0x5ae3488c030366 0x110c27c831b15f1))) (q (q (w 0x17c4e488ef01b2 0x107401084810352 0x2314457828e80bf 0x5aa0d4c90900be) (w 0x1594044852d182e 0x1f840b78bc70f62 0x30842808191076a 0x320b5c00b14aa)) (q (w 0x5ac4778479159a 0x208c1a585e714aa 0xa0b5c0e509a6 0x1de429681470256) (w 0x5bc3d885650112 0x32095c40714aa 0x51e2af8479020e 0x23140d4816b11f1))))))) (q (q (q (q (q (q (w 0x1204010890d00be 0xca40478b0a82d7 0x304457b829c811f 0x1b944a489d91736) (w 0xee46c180f30dc6 0x23bc2af808f0f62 0x3940b48481013a 0x12144118a551842)) (q (w 0x5ac48088af0906 0x84486805f118a 0x24c357408f8352 0x30644e08067014e) (w 0x29ec09380ed15ee 0x192433589611822 0x1b943738d8313b2 0xa0425c8c350dc6))) (q (q (w 0x22bc4808021011e 0x394242848302d2 0x200c0b5805f118a 0x1fec0b483de80bf) (w 0x330c25788e70076 0x2c01d88f70b16 0x227c479801680cf 0x19c3ca87fb0076)) (q (w 0xec010848111ee 0xec47d8dc500be 0x7043b4401780be 0x15dc136871b032a) (w 0x1a8410d800c80cf 0x230a047c00b14aa 0x3644e48093846a 0x29e00b80210902)))) (q (q (q (w 0x330c476828b18b9 0x120465a831b046a 0x5c01080a70126 0x2bdc1318e0a8127) (w 0x1efc1408b9b0c5e 0x297c49586d90dc6 0x8d447e80a7837e 0x24c01b84850906)) (q (w 0x2012049c0170042 0x17c0498dc5013a 0x209204ec0170042 0x23c42c58cb501e2) (w 0x37140058481118e 0x27604e805f0126 0xdc2428483014d 0x24c04e8dc5120a))) (q (q (w 0x5e010805f002e 0x2362010c17f11b5 0x33a440b405f888a 0x85a049c5e501e2) (w 0x17c470857700ba 0x27244228093088a 0x179420e858b196a 0x176005803b0042)) (q (w 0x179402e8ce91171 0x17600b84811b8a 0x27ea049c04909d9 0x238202ec01700ba) (w 0x371401d8021046a 0x434170872c813b 0x1edc32e8975124e 0x35c4e8856b0f7e))))) (q (q (q (q (w 0x1cd410840a7895e 0x291409840ed9256 0x61c4cd81390006 0x179440b8a55014e) (w 0x12046e288e10fee 0x27446c803b0042 0xbd4009409d8016 0x1b645c5864e8027)) (q (w 0x71436287bf12c6 0x3b4073866713a2 0x237427c828b09ee 0x29e2c987f7112e) (w 0x258c0f087210911 0x7140e186c50ec2 0x11a427c84f701da 0x164c44b88dd014e))) (q (q (w 0x238401d8021013a 0x33a400b805d1b8a 0x17600b89fb0bca 0x131c0b88a550125) (w 0x238c04ec8230127 0x39e02e8481002e 0x2a1a078c5c1126d 0x120468c40f38806)) (q (w 0x208c02e801711c6 0x5c4330410d80ba 0x238c086863b1046 0x5e02e80e7002e) (w 0xff45be824d0019 0x7bc05a405d8c6e 0x2c20e813c816b 0x3084634898e81cf)))) (q (q (q (w 0x39c5d4849501d6 0x32086c00b1aaa 0xe2098c4a9092e 0x1fc1978387068a) (w 0x12ac064403983fe 0x103468e407f921a 0x179c1a5846501aa 0x2e5c47c80ff095e)) (q (w 0x240400b80c7125e 0x3944848169115e 0x238c401807f118a 0x2ec461a84dc80ff) (w 0x1a1c37587590c4e 0x43448640c98d0a 0xe4c187410d9046 0x10d421d84e10056))) (q (q (w 0x27644ba8759154a 0x4f6072867f0d0e 0x9fc1f089811521 0x1a454c8a43154e) (w 0x12e40ed813d024e 0x2e5c1728a55020a 0x2e044118931050a 0x22bc4808017143a)) (q (w 0x231448680e502d2 0x238c401807f021a 0x25d454b8dee821b 0x12ac073416b93b2) (w 0x4aa073c823121a 0x624062412b97fa 0x10d42e4840d1572 0x39400b89d912ea)))))) (q (q (q (q (q (w 0x2f9c6d18ad882ff 0x2404372867f04b6 0x287417182e5115e 0x5fa0d4c0e502d2) (w 0x6a40b588ef0abe 0x208c00b890d01ca 0x200c03f80e7118a 0x81a03fc10d11c6)) (q (w 0x2c348410d8016 0x5fe00582ee82d7 0x29120d4c00b0709 0x2c60141af8016) (w 0x32e00580ca8367 0xde2051c00b0145 0x2c20c41c18016 0x2ce00580b283ff))) (q (q (w 0x1182100c00b1225 0x2c4e242078016 0x3ae00580ea841b 0x1520c1c00b0305) (w 0x3c421a400b8016 0x19fc33e89751292 0x1f5c0d781ce80ab 0x572078c63716fa)) (q (w 0x129404e415d840e 0x1fe486807f013b 0x2d40b587b30219 0xb5c61b830c839f) (w 0x1b643ff81790f7e 0x5e627b8005038a 0x19745c5896118f1 0x6a2103c28b0db2)))) (q (q (q (w 0x8bc32c41a99aae 0x2d7410b833b01fe 0x84e2bb841d0bca 0x2b210bc2250609) (w 0x129c0e981af0792 0x2e9c1968cc30f3a 0x27a440d40ad883a 0x179401d841d01ee)) (q (w 0x61c00d820c83a7 0x4142578dd908ba 0x2e5c03d812701fe 0x206c06489310326) (w 0x5a40e988bd01ca 0x179401d88f30ff6 0x1ee01b801700fe 0x2d7407586fb1031))) (q (q (w 0x10741098ba7015a 0x23a064c5770bca 0x20411d40eb81fe 0x47c13281390fa2) (w 0x15dc3f9816914aa 0x1efa08fc07f0192 0x31c0318bcf0442 0x5a40728055024e)) (q (w 0x1a8411d40c7806e 0x27020e9c0810273 0x1421c85a50736 0x25244ba878d047e) (w 0x170430284b91256 0x269437186e50dd2 0x3a5c17282e3134e 0x1f04115827107c6))))) (q (q (q (q (w 0x1ff452a81d302a6 0x5c226811f018e 0x162bb80370516 0x47e40980c70fc9) (w 0x8ec0b782591239 0x1f4452a8a910102 0x1fcc07682650dc6 0x32c6c0421b8aee)) (q (w 0xdac04381cf05c2 0xfec04489d70f2e 0x8ec0b781790ef2 0x1d843e081e10102) (w 0x9940e281c30d8a 0x13e40f98a5501da 0x86c06387fd0ff2 0x15dc064811f000a))) (q (q (w 0xdc03f8017089a 0x2b402f400580f6 0xa1409a405f8426 0x1f543e28931024e) (w 0x1fdc01b828b02a6 0x1ee2c9835511ba 0x29c00184af030d 0x8ec46c8c510ef2)) (q (w 0x295403d808103a6 0x22e42c98055102e 0xec00288db00be 0x2cdc00b807f0bca) (w 0x1fc2f280d100fe 0x107405f80f6800b 0x156485807f0bca 0x6bc00d83911315)))) (q (q (q (w 0x266c0c3845d0eba 0x41408084af159e 0x20844988b9701fe 0x5c02a88c30b3a) (w 0x1fc47e88ab0bca 0x1440088e102d2 0x1603f85e501a2 0x54a00dc1d51695)) (q (w 0x6c0024055811e 0x4c4029400580fe 0x14e2f2841d18aa 0x14e0298dc51049) (w 0xc0d780630471 0x266c0c3845d024e 0x12bc25c8acf027a 0x24bc5cb80ff020a))) (q (q (w 0x179446389050cbe 0x37144128dc502d2 0x6c6e289fb00a6 0x5e03f8005002e) (w 0x1400b8dc51009 0x17043b1400580fe 0xcf425e80570316 0x323429d8048802f)) (q (w 0x12dc471882302e2 0x21544018137095e 0x1446a806111f2 0x376200dc909121a) (w 0x7c0928ad701b6 0x1a1c32e878919b6 0xe645f98767123e 0x1141458169073e)))))))) (q (q (q (q (q (q (w 0x11ac2e58476808b 0xa2c0228b9d08da 0x42427c833f0372 0x1d646ec8b92808b) (w 0x2d6c2a984e11556 0x38406d8a8f06fa 0xc1a029c169112a 0xa8426f8cbd0b3e)) (q (w 0x1c3c3a681210546 0x24a43768687123e 0x11ac23b87370e5e 0x12d427c8b9d08da) (w 0x197400f405782d2 0x105c3ac88e90d0e 0x325426e85c9082a 0x15e0b4805708ae))) (q (q (w 0x1bca02fca390975 0x200a03dc40703c6 0x2354486806104ae 0x13c4411407f800a) (w 0x238c201863712d2 0x243442a84ab00fe 0x33200dc01b000a 0x1fe2fc85cd0ba2)) (q (w 0x32003c00711ad 0x1fea043c79d0836 0x29e01d88db0d66 0x15e258837100ad) (w 0x32022c04500a6 0xda44eb80ad87de 0x330408b833b0faa 0x24ac29d8a650dc6)))) (q (q (q (w 0x205c25783b10dae 0x15dc09b8109101e 0x12ac51580791552 0x2fe00d8005000e) (w 0xdac22185db1099 0x11447840c7865a 0x28ac0208079018e 0x12d448280370372)) (q (w 0x1164fd81690212 0x42425a833f00a5 0xf64568405382d2 0x58406c88450bc2) (w 0x15c02940c7865a 0x120425480c711e2 0x27ec0b48109008a 0x6e401b80bf120a))) (q (q (w 0x6c0028007014e 0xb243698de0808b 0x1fe2029c5770516 0x38dc196833b0cb2) (w 0x1f040db8779010e 0x1b643b68e97058e 0x3fc3df87b90dda 0x15dc02987e51bc2)) (q (w 0x12ac51580790516 0x1fdc00d8007014e 0x1144028005008a 0x143598006808b) (w 0x33bc00e40538036 0x226c02f8a8c803b 0x5c3b481e70376 0x23642bb81910e36))))) (q (q (q (q (w 0x1c44b826d003a 0x12ac002803b11b6 0x89a00bc01b13f6 0x10b42a885531b7a) (w 0x1da403381e70376 0x15dc0c8871b032a 0x5c081801d11b2 0x225c46e89fb0956)) (q (w 0x1c01d805311b6 0x114136801b000a 0x6c01d87fa802f 0x5e00b8045046a) (w 0x1d3420a892109b9 0x12d425b80fb0266 0xec0de888f117e 0x6c00381b9118e))) (q (q (w 0x22e40848169000a 0x6c00381b9002e 0x211c463401d800a 0x6c00280070372) (w 0x23da00bc017003a 0x1c470803b1552 0x200400d8017000a 0x129403f4017802e)) (q (w 0x45c04d401d8c6a 0x24ac25786e309de 0xca022c80f026e 0x7600b801b003a) (w 0x134c01084a50089 0x5c01986350076 0x1c0dc801d1186 0x1f9200ec0050036)))) (q (q (q (w 0x7401986350d1a 0x6a00bc01b002e 0x14ba00ec005000e 0x17342e889fb1502) (w 0x1efc0ef88b90bf2 0x1b5c36c89d914ca 0xa2c00d880f0da2 0x6d40044021803a)) (q (w 0xc10481ed0392 0x9443e380a3040a 0x1f9a022c5cd02ce 0x3644da8ced02c6) (w 0x17443108b4105c2 0x742fc849d0b9a 0x14e00d8033002e 0x29943df86091429))) (q (q (w 0x203c36b86d91026 0x8400d803300a6 0x72010c01d0212 0x27ea010c0210372) (w 0x5c01086330d66 0x236200ec01b003a 0x17e2010c1671a6e 0x6c00b8633008a)) (q (w 0x743f9801d100a 0x740b68804808b 0x6e4022801b002e 0x16002801d0fea) (w 0xaa200bc00f0711 0x24fc47d401b88ce 0x10e0218812803b 0x1b644a3810103ad)))))) (q (q (w 0x14e02188c6808b 0x36407288591185 0x17e00080ba80af 0x12033c25d11b5) (w 0x127402e40799372 0x3c279801a80bb 0x384145888d0592 0xc7c006407f81b6)) (q (w 0xa2c63b8712810f 0xb9410e83008137 0x1b64023817c8147 0x11e00285f30f56) (w 0x297a053c3530009 0x1b640af8017802e 0x142f987ab0cba 0x177))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8120885333),(1,9798992004),(2,983093),(3,16711860310),(4,792724804889280552),(5,56221839806623085169639464),(6,14631420108),(7,20804182023),(8,1008923972396122197),(9,1139536611417137192),(10,846779546632224820),(11,767554864654552587065868255272),(12,1031448572635545640),(13,96725429033764857116303383),(14,126458199482470),(15,93097618525725993520513029),(16,9187586566721136001120),(17,63331308279165466588157442845904941668255772596136906351931467902182674808838),(19,299613528476526778445830758422),(20,169329421623301),(22,76473450434696401501757526),(23,107603732989098573951705156),(25,16913473761),(26,1139543211977056444),(27,67),(28,1085485721991553064),(29,2040039),(30,828759099466383400),(31,1117018615964434484),(33,1139534415010627600),(34,130870130980293949803143172),(35,30830043609106845318397956),(36,15101280465),(37,841870561786871402707760619572),(38,207273444778071),(40,594277112988789785409853915271),(41,123709285892112),(42,76473007708335578977320993),(43,626470203729582465514830241813),(44,125905154768936),(45,1040451375120163021),(46,9335137992517187461333),(47,8120885272),(48,139103723774005),(50,77380587633869427754631340),(51,15435874400),(53,89470841220003394889129989),(55,12986944728737727643665),(56,76473708756672925403611160),(57,75264709100481375212306454),(58,8523364123394603802664),(60,5838905369),(61,74962292862903151668166696),(63,578539513209545451957140033410633310609429),(64,9731907624),(65,136905706864680),(67,626470505961059945454511587487),(69,227056735281190),(71,9335083943819872485521),(72,1004420928229703839),(73,1139534415548571807),(74,1400676115538296873),(77,51509735027119074660960467526594256900),(78,1139547060267835512),(81,175942530408493),(82,71939277558301698171461791),(83,3911169164118287777817),(84,1139536614571745468),(86,119860794851473),(87,9445872500154973216928),(88,252559716987521837668862337028),(89,8302034752147771941024),(90,52896408282395678191190056),(91,7674566198024459092103),(92,7674638250120938897544),(93,32040297594294781849436180),(96,6003840850637946191236890502553621),(97,136901613223976),(98,614089594558483054609860649080),(103,139104932864215),(105,56497869158019043824793587025449263124),(106,11438021779274065297461),(107,1004420928095117408),(111,841892929828687448547950764056),(113,97318390079528),(115,136353871995000),(116,8892362087703264919685),(117,9335083943819872444439),(119,10000425012),(120,1139543211977138352),(121,8892344074404871012511),(122,10000310324),(124,14295408692),(126,62129320009769),(131,139104060399804),(133,1139547609351716888),(134,12483674284),(138,1139528367697166352),(139,175929443950609),(141,122414069849558376064794628),(145,8053940326),(148,2495006284217796097584514317533250),(149,5132063720829071825452995427049592),(151,1126023616599310495),(152,14832804046),(156,76473413559224851749806216),(157,508963385493471240),(159,66800826099900788803485832),(161,123159665344608),(162,8117414157133750100020),(163,9335137995816192032956),(166,15033679905),(168,8228238752157246062732),(169,15033565217),(170,71637304380335269904613428),(171,34156250018198481895948310),(172,86871082541081),(173,123709488275508),(174,76472970819354333479076048),(175,169328750534676),(179,16175112405),(181,16980091054),(186,72845824349043035328356488),(187,117112150016204),(189,1139543212849668321),(191,12685000756),(192,9335137992517053243551),(193,132503634845736),(194,8121049175),(198,139102516093015),(201,62128917282833),(203,13134568224772871004165),(204,139103053660244),(205,1085462628690698376),(206,7637672709877039988872),(207,1153045214363517087),(208,8892159400976323084328),(209,767595367839059364034300510248),(210,90718635196456),(211,81922609545268),(212,968387730009636996),(213,125905692565556),(214,125905155432500),(215,119861197504711),(216,1026915284114505769),(217,1139540462862188716),(220,712789),(224,1040453574142976132),(227,10847144907794660253702),(228,96218475716648),(229,16711950551),(230,609139043068906731107169484932),(232,8892312515667676954664),(236,1720571877149515823),(237,74962293128622674830229520),(238,1139547611097374772),(241,132503030603816),(242,123159530176599),(244,101716034101288),(245,184668477590741000),(246,132503030849576),(247,97318524297256),(248,828759099600830504),(250,828759099600601128),(251,16644513833),(252,1080961229026328617),(253,96718530158654018220662806),(254,1080990919531618450),(255,132503634845841),(256,74357129242571351646634134),(258,9799016488),(259,71946615462317898899647576847123947524),(261,130857386958888),(262,118210855846020),(263,123709689479301),(264,1860104853671256167),(266,210014909112367),(267,7932775553768532344864),(268,22541666271249),(273,1616852741580333065),(276,8117414157132810461236),(277,387356301225009184),(278,123153423269975),(280,14906365385719207501862),(281,617014041818374166),(288,1720441584417677359),(289,123709353992340),(291,207264854482985),(294,9445818456959310553295),(295,53332488675353),(296,16980287621),(297,125907303022726),(298,175929980985376),(307,299613529620355535199514337297),(308,8117414167029421744180),(311,72543998632441403465932852),(314,9076816018191838306356),(315,1860053722890674195),(317,8449401510561984184360),(318,436870056253767700),(321,66527366266921),(323,3925084980185476497832361012339828235668865028),(326,127008022773871),(330,12550823988),(338,32156158279432902574545803394912750924600711520274),(345,11806871049466463027241),(347,103916265185332),(348,101715899752500),(349,846777896962129972),(352,846774597487591476),(354,7748766866912437647288652347588652),(361,16644513845),(366,8191138083033805144206),(372,12685107252),(373,139100906020916),(377,16980090932),(411,66526963531801),(412,1026937276964839556),(416,1468220762757849094),(417,1860040527677202491),(425,4464589503479815667737),(429,846777896961876020),(443,1139543212245655728),(445,1720502064537452638),(446,15053020595190753755202),(449,2150190459327278751536607739977749),(452,262474118076930293647676858374),(454,53332152811545),(458,1040440377453437063),(462,8191151593832687255694),(465,126941195970631135958433804),(466,8892366584155462828206),(468,2150158272886700134584116373020693),(475,792318199318128296972865708054),(486,11363433067675876794373),(490,8818584112557280452758),(498,227056735281222),(501,102815344263220),(505,8855450583504914513972),(528,125908511531060),(543,120960709206068),(546,15101255893),(547,1080981565763018838),(552,66526963752984),(556,8892253978219376681096),(561,963886876610691097),(567,56494339993990114379708428226505752596),(570,1085494519158989007),(572,132506655170765),(574,123709487833223),(579,191321466445908),(582,25300942870),(583,1153045213625295007),(584,1080990919531618510),(585,123709890871429),(589,139104328851662),(605,188022595969046),(627,139096341798937),(628,1153060609606778932),(641,9445872477611964604468),(643,130857387729111),(644,8449491592452016078900),(648,139102516822068),(654,118208171499572),(670,14942245541958624911366),(671,77380587498732847335899188),(672,4132561619849797025836),(676,210014305050683),(677,125908847075380),(678,1139548161390157876),(679,1860113647817908249),(682,1031425481684066356),(688,132506520928461),(692,118211795263540),(695,1139543212245655604),(697,1135037413527748780),(700,127008962699303),(701,140754468692020),(706,15089819494548301324294),(707,140754468642868),(711,1112492474402897972),(717,11363649242107861958661),(725,9335178533711067709628),(726,139102516609076),(731,1657386791655301168),(753,1139536614974136372),(762,139100570148916),(765,125909249073204),(777,9482766002593492795444),(779,67627347927078),(792,67077793439785),(801,170427859386390),(803,1769950938648330244),(804,3449113),(805,22541666254865),(806,7637744768021773295752),(807,1823994134176776196),(809,1139542662422634548),(814,3547445),(820,9335047914476721348704),(822,3547409),(828,175928370339857),(829,3350807),(834,3514649),(835,3547417),(836,131951395651636),(844,1013430876330262687),(847,3252519),(848,139103590523025),(853,13208364209366475989071),(854,3547433),(859,1819512527466643500),(865,11252991316006586122306),(867,10921215611965601529864),(868,1085494519158644788),(876,3547447),(878,210014908981327),(880,1612356293946564646),(886,3547457),(887,66527836299305),(889,74961075454362627395952760),(891,210014304919631),(895,3252551),(902,66528037625878),(903,1878068121400131634),(907,25636487227),(908,3318097),(911,207264854622249),(912,3318109),(914,120960574963764),(924,10330721645971466559493),(925,1139536064882180192),(926,3318111),(938,3514721),(956,112710613344391),(962,1139536064412590180),(966,3481969),(970,116556286443604),(973,436896996637483030),(977,3449209),(986,1085493419378278533),(995,16980287635),(999,60479649800217),(1003,1139543211977056432),(1031,170430141210649),(1045,8523395679381877997718),(1053,139102651064468),(1056,16913187028),(1064,9261373532570748764310),(1066,1139547059529613432),(1094,15681344921750932439087),(1100,8120664096),(1101,279807395833728110513388732462),(1104,66528036986897),(1107,544953148775759880),(1120,117661972242456),(1135,4169464099250867585028),(1151,175929444237353),(1160,1139548160517644476),(1164,139102583947422),(1165,25636356179),(1167,3416421),(1169,17181909207),(1172,3383639),(1173,3383607),(1179,210014909112423),(1181,27716730902),(1182,23019110422),(1184,76171182104325591295041700),(1185,138003474981012),(1186,1720513061868585126),(1187,20804182038),(1188,3383679),(1189,1139533865389334624),(1192,1067469667436363860),(1195,1085494519159070935),(1197,170432422879279),(1198,2629753),(1199,544988887534764064),(1200,1387155418434150425),(1203,262472306053458114634320543810),(1205,549492487162134560),(1208,7932847631706153353351),(1209,53332153114649),(1210,3416405),(1213,62128917299217),(1218,8855365009064680710278),(1225,66524010545172),(1226,130857387614374),(1229,122060220391559),(1231,1139536064413335652),(1232,8120565792),(1237,27491012231200),(1243,169328347742228),(1244,66526292385817),(1248,262470492037476332793191841836),(1249,127001713893401),(1256,210014305050718),(1257,139102516822164),(1268,1108003719927292039),(1275,3383655),(1276,123622995615119364820508680),(1277,16913473632),(1279,108210888628097960200814670),(1289,1153060609405452476),(1310,207264854761513),(1317,3449129),(1322,139102919516319),(1323,66528037117984),(1326,1139537157682937943),(1327,20804182054),(1342,436900847075950624),(1354,1787965337157812228),(1362,1387155418031357977),(1364,56631359103001),(1369,8412152194057900466201),(1371,21476286524),(1374,27716730918),(1379,171154379704025096),(1383,1108005919286091926),(1392,1261030437799796743),(1393,123709958094993),(1395,72845455265533977341075592),(1400,127008694296791),(1406,202317723697199),(1407,1657386792527913008),(1428,1108009217821393103),(1433,131951059410985),(1437,8781650092015765151889),(1440,1139534415078768788),(1445,16711868600),(1452,25636380763),(1453,123314603042287727034376258),(1455,1139540462862303411),(1461,3910984495093021786156),(1467,544953148775776276),(1468,1013431975909367967),(1469,66528037625950),(1470,1153060607929049303),(1472,53332421550112),(1475,1531305792627163204),(1476,20804460563),(1477,20803952659),(1480,1585320401255964704),(1483,3579091739247865233428),(1484,207263780880409),(1485,25636356155),(1490,210014305001551),(1492,9150589481488032718968),(1494,1108007568553951255),(1495,936845490254913669),(1497,1612345298024325127),(1499,23690199062),(1500,66526963433497),(1503,8120885315),(1504,13023815693936053395461),(1507,8892371093253319286929),(1508,9150553421901131186296),(1511,3129451),(1512,33853944744784538091667500),(1513,68916594074378699415814276),(1516,210027525054511),(1518,139104933036273),(1519,127008492937429),(1523,10330559509787811454981),(1525,544994935452770340),(1528,76473708756679523212951740),(1538,108312969494662),(1542,14094897806459651350560),(1548,1819512527466668073),(1550,122060220711091),(1551,127008023117960),(1552,1117025213370474616),(1555,9445872508951535780027),(1562,14942340134597927993410),(1563,14610298741271156064322),(1566,12986944723789791100945),(1578,1108003719927685279),(1580,118211459817607),(1584,15385134050510751096882),(1588,13960265861),(1589,1026937277233332422),(1590,1040445876286398599),(1594,25301278830),(1602,1153045213557817503),(1638,210014841978902),(1641,169328817643540),(1654,1153054010859307228),(1659,12684566560),(1680,1153060607593439420),(1681,1139548160517439581),(1692,136905372737751),(1696,1139543212245663908),(1706,139102651064525),(1707,118211392823431),(1716,7231862348606625349765),(1722,139104932864184),(1724,544991083806138388),(1729,123314344747336099095494722),(1738,170428396429350),(1753,1040455223410417811),(1757,12544168821175965876229),(1761,1585320401457225760),(1762,139104932995287),(1763,1157562007659872340),(1765,252559716987521837668862312452),(1778,1008926177124515936),(1781,139103053660184),(1790,13503521126143398363185),(1796,1819512527668027438),(1798,10330559516384411435016),(1810,210014304976943),(1812,8120942630),(1815,1603336999258267693),(1816,1842030525804879918),(1819,59847953106111429574983815),(1826,135805055565988),(1830,15101304990),(1835,1603338098971279396),(1843,12544204851622588293140),(1850,66528037167136),(1867,175929444540433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2692196 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2ec07080db008d 0x8545dc8128808f 0x15f471285a70b6e 0x11c130800515fa) (w 0x1e7c3d389490f1a 0x742023c0050be6 0x30d403740bb8102 0x562037ce091382)) (q (w 0x20410288a71b66 0x2bc40248c1f00c6 0x242c46988e100ae 0x18dc0574057800a) (w 0x78c3f187d30faa 0x4644c9818903e2 0x12bc182816302ca 0xb8c00b824117b2))) (q (q (w 0x251c169801b036e 0x1bb42f4828b14be 0x25243d5865d0db2 0x15c00285f30f3e) (w 0x5e02380a700ce 0x190c706801f0161 0x119445f80ff04ee 0x103431484af17be)) (q (w 0x1a1c32e870f1292 0x1eac3d0879f0db2 0xa2c1a585e70bda 0x150c2a288f3119e) (w 0x1400b85470406 0x1f1c0d4800c802f 0x6e52a8d550072 0x1334265805b0019)))) (q (q (q (w 0x12bc1bd401f97be 0x1b6452f80d5036e 0xe63cf89490f56 0x205c0a98a550175) (w 0x1e401b8016808f 0x39441d88bc802f 0x594021405781b2 0x1bb432e80a28087)) (q (w 0x1400b85ef0f56 0x1eac0c78044802f 0x23cc02b85ef1326 0x11202bc037000a) (w 0xdc145865d079a 0xe61a58038808b 0x15c002805b8bde 0xfec0564057802e))) (q (q (w 0x29e23a814680f3 0x35e452f857911e1 0x209400f88c701ca 0x142f787ab0db2) (w 0x7e00b805711f6 0x1844678045002d 0x17bc3d5801f003a 0x26e446b4017800a)) (q (w 0x1400f8017008b 0x7e52a8174802f 0x28c18182e30135 0x1ce401b8bcf128e) (w 0x197434386d90dda 0x17bc3cf89490f56 0x15e00b800502d2 0xdf43028c610c59))))) (q (q (q (q (w 0x15fc29083e90746 0x1e7c4a487a30f42 0x1eac36c8a5f0516 0x18bc2df86aa80c3) (w 0x26e5e7862b058a 0x150403081650e71 0x94243809b0aee 0x1c6439080290b36)) (q (w 0x57c7048e310c9e 0x334c4468b8b001e 0xa2c051807f136e 0x1a1c36c86ed0f4e) (w 0x2f3c4fb87ab0cba 0x17b43cf8949089a 0x3e00b8057000a 0x27fc25f86ff0e89))) (q (q (w 0x16fc30285270782 0x27dc2c0862b0c5e 0x142f6879f1292 0x104425f891a804b) (w 0xac2bf873d086e 0x2a94103809b0d6e 0x1e844ba86ed0146 0x1e7c4a48bcf13ee)) (q (w 0x19744b080e5004a 0xa600285ed0f56 0x5c02b844d001e 0x26c0168446801f) (w 0x1bb440780a3116e 0x27dc3d5865d0db2 0x142f6879f1292 0x10a015c0051296)))) (q (q (q (w 0x7640128305031a 0x27dc3d586ed0056 0x252c2f6879f1292 0x40144025800a) (w 0x15c002800f004a 0x11c470400f802e 0x3e01b800e804b 0x1447284450089)) (q (w 0xae0078057118e 0xac0dc88b30051 0x3e007801700ae 0x2ebc001807700a1) (w 0xa610781c0802f 0x250c0bb812f0019 0x5c424f82430d32 0x5e03c80168057))) (q (q (w 0x5ac12680350019 0x7b431b8b7d094a 0x10e007880501e2 0x1fcc05d81530455) (w 0x20143f2801b14aa 0x3c3fa88010086 0x121412f806e808b 0x54c5c880df060a)) (q (w 0x1ff401b82e505c6 0x2ec3e087f3008a 0x197436c86ed14aa 0x1d543d089750f56) (w 0x201400d85ef0f52 0x1fd440080430fee 0x3c3f28005001e 0x2bc41a580288037)))))) (q (q (q (q (q (w 0x16c3fa4029898e 0x26a021c00f000a 0x2a400640458146 0x223402240479bd6) (w 0x252402187fb0aee 0x1bb436c865d13ee 0x17bc3d5879f0f4e 0x14007801b0516)) (q (w 0x6e002800f00be 0x17b412380390ff5 0x6e00780050036 0x12440fe84251651) (w 0x17c3fa40398bce 0x1600780050036 0xd43eb82e1156d 0x2dec22783e4801f))) (q (q (w 0x134c32085868037 0xbcc4884035800a 0x17a401a4043800a 0x1421088d6806b) (w 0x4340028274808b 0xd4c2a48b6a80a3 0x1e6a02bc005066e 0x5a4084838d004e)) (q (w 0x201448288b3004f 0x56c46b4045808a 0x116002804511ca 0x242c38689c30039) (w 0x114084844d02ce 0x13c46f4045900a 0x12345cc8b8b059a 0x1ab403586d90212)))) (q (q (q (w 0x17cc3d5868704da 0x186002842080b7 0x1e7c24680ff0421 0x17a4038406b8aee) (w 0x1ac2f9406f800a 0x14442ef82c080d7 0x1c600280f905e6 0x1fe25589430085)) (q (w 0xd602281670069 0xd433480050a95 0x20a01ac04500c2 0x20e2f28045800a) (w 0xfa051c0050b0d 0x1fa01ac005006a 0x112a01fc00501f2 0xbcc4e9804302aa))) (q (q (w 0x250c00284ab01f2 0x10e00284ab01f2 0x1a03fcaa911f5 0x201403080a99552) (w 0xd401d88fb13f6 0x141758c26806b 0x2b600281dc80c3 0x43201ac0430069)) (q (w 0x6a4098404387d6 0x1420e87250a3a 0x14691804a815f 0x35042ea82f30097) (w 0x2fe00280b18abe 0x17bc3d08975100a 0x16401a88030fe6 0x7bc16e40c7800a))))) (q (q (q (q (w 0x11c00b84cd013e 0x295428e816f0346 0x1eac36c800505e6 0x1bb474b87c1100a) (w 0x20042f787e50f56 0x31e3fa80c71006 0xd04087867b0e05 0x15fc28f82931766)) (q (w 0x1bbc38f82c7059a 0x27dc3d586d9037e 0xe72064c5f30f3e 0x25c03b864d099a) (w 0xbcc00180470226 0x142fa8a5502de 0x1f9440280bf035a 0x1fcc2f787a112ea))) (q (q (w 0x1f040028803006a 0x17bc3d586ed0cf2 0x31c40187f503ee 0x44c03b8970808f) (w 0x140c0fc82450492 0x2954179801704de 0x1f940b181530bea 0x7dc400826d1342)) (q (w 0x11c32080c7100a 0x11e3fa800509a6 0x15dc31881bf0c2d 0x11e0238802818f) (w 0x17cc51e804d14b9 0x11a026c44d1082 0x6e446240cb88a2 0x11c01a80cb019b)))) (q (q (q (w 0x32e0b48cf6808f 0x257c2578bad16ed 0xb0431180d90902 0x17542ee85db0196) (w 0x231c4a88d410b9e 0x5a401a8501116e 0x32e00280590b2e 0x18c27089f91b05)) (q (w 0x6dc2dd827b07b2 0x1c5c6ca8c0d0aea 0x87c31e8b6b05b2 0xc0c05f825912b6) (w 0x5a42698305179e 0x1a1c36c86ed00b2 0x25243d089750f56 0x17bc3d487550f3e))) (q (q (w 0x2c205fc0050196 0x2fa058c00500b2 0x9a05fc047006e 0x32e01b8973117e) (w 0x7fc05cc0770171 0x6cc3e880a1080e 0x3640d381ab0c96 0x2d7c30686130576)) (q (w 0xd417986250c46 0x14044a888c7000a 0x28601a88130b2e 0xcec3768b3b0565) (w 0x17cc14185750f56 0x204c23a88bd0dde 0x284240895f095e 0x32c05f81f7116e))))))) (q (q (q (q (q (q (w 0x346023803502d2 0x11e42c480510019 0x3440cc40518a0e 0x2fc0fb88c70142) (w 0x28602380350196 0x1c5c0df8c0d1bf9 0xc0c60c823105b2 0x1e0c0b48bcf060a)) (q (w 0x2b845f3811b01a3 0x1b6434389490eaa 0x1eac3cf87a90dda 0x165c0b480a10bde) (w 0x11c01a80cb017e 0x3426681cc8143 0x14fc2e6856b01ea 0xbcc2748bf11a42))) (q (q (w 0x2fe002851d14aa 0x204c46384d30c82 0x3560028059006a 0x193409f824b0085) (w 0x6bc03c8b3b013e 0x126c256801302de 0x14040805914aa 0x257c3e884af0027)) (q (w 0x5a406a84810326 0xd440988c71186 0xd445b88c314ae 0x15dc139404382d2) (w 0x1b044fc81c700d2 0x30d46c1869f152a 0x1c5c6ca8c0d186e 0x12145b582d91736)))) (q (q (q (w 0x9ca034c005043e 0x161429e8b5b0d82 0x138425c80d304ce 0x87c082806912be) (w 0x7ec1818b8b12b6 0x5a45e783051722 0x1eac34386d90dda 0x1e7c4a487a112ea)) (q (w 0x1a62f787a90eaa 0x9b406840798086 0x2f9c08d8169060a 0x25243aa807915c2) (w 0x1ea437686d90d0e 0x10c2f787ab0f3e 0xdc06580a102d2 0x208a021c035008e))) (q (q (w 0x157c6a085db018a 0x1640dc890d11aa 0x144848035118a 0x26461080b880f3) (w 0x192c0d987e104f2 0x155406c81ab0006 0x188c5af86130576 0xbcc2fa81070c4a)) (q (w 0x14240890d0abe 0x8641d4864a8133 0x16bc61340a187c2 0x6bc04f83d703fe) (w 0x1f84350812b0de6 0x138425784b90142 0x23145c0890109ba 0x41c6108169006a))))) (q (q (q (q (w 0x27e00282f30abe 0xc14570811b0461 0x2f0437686d90d0e 0x23e40df809f0eb2) (w 0x5a448088c5014e 0x1401a882305e6 0x6e448688d50bea 0xd446281f70132)) (q (w 0x11c01b80791212 0x208a03cc0050086 0x1904240890d017e 0x23144b988d509a6) (w 0x2ea40094099806a 0x1402c80bf0d42 0x64c41187e1121a 0x165c32080590132))) (q (q (w 0x23144b988d509a6 0x10c0238005006a 0x2f9c143409980f2 0x19243aa8b8b174a) (w 0x1bac020892b1292 0x2e0413786e30dce 0x5a413681f7060a 0x240401a88c5006e)) (q (w 0x10c02380790b2e 0x26448682f3000a 0x1fd2020c0050086 0xd43f981b90216) (w 0x242021c041100a 0x17ec001899b1aae 0x2a2023c0050ac2 0xd43ca8dc71246)))) (q (q (q (w 0x8cc1b540798bd2 0x146c56785b101fe 0xc0d6833101d2 0x11c2ed89e918aa) (w 0x209428e8091800a 0x5a406188fb037e 0x17945a58dc51246 0xec03c81b9000e)) (q (w 0x1e60218041000a 0x5600282e90029 0xc07a80310a11 0x540c1800b007a) (w 0x2e00280590a3a 0x192c13e80eb0fbd 0x1b1c16040319042 0x26ac37382891496))) (q (q (w 0x3fc0478b33060a 0xbcc5a580c3158e 0x4e43ef403d800a 0x295401e806300da) (w 0x6fc410803101b2 0x6e40038b4b0186 0x23dc01a88c31216 0x1e400281690076)) (q (w 0x1fca018c0410086 0x3fc10b403d806a 0x1fec061807304da 0x142f2803b1696) (w 0x18e0df808a8087 0x6e43fa80430061 0x1ca021c041007a 0x1fec0a6805501fe)))))) (q (q (q (q (q (w 0x20140dc87f50bca 0x10426980050076 0xf6021803d0062 0x9b431885c31355) (w 0xd43ca8043837e 0x2d2c06181690bd2 0x5a40214055800a 0x1e60028b4b0186)) (q (w 0x1d545c58ba50549 0x1bac49589490c92 0xc145c086e30dce 0x1e4091826d02d2) (w 0x17a45a580c300aa 0x2aa445b4055800a 0xc401e8055006a 0x1a03cc041006e))) (q (q (w 0xf402a807912e6 0x1e601b80410062 0xa045c1b9000d 0x233203ec07700fa) (w 0x15403c88bd12e6 0x10401d8037006a 0xb02018c03d0062 0x1407c403d800a)) (q (w 0x15600282b68083 0xa5203cc0050571 0x14179408f800a 0x27e00284e88133) (w 0x140a050c00502fd 0x1428e40a7800a 0x2e60028b6a8153 0xd6a062c0051565)))) (q (q (q (w 0x1421f40cb800a 0x34e002854c81a3 0x15ba06ac0050ad1 0x142bd40d9800a) (w 0x37e002858e81b7 0x17d2070c0050bc5 0x1432940e5800a 0x3ae00286c881d3)) (q (w 0x3ba076c0050b59 0x1434440ef800a 0x3d600280f481e3 0xfaa07bc0050451) (w 0x141f940f9800a 0x66002801881f7 0x162061c0050185 0x140d24059800a))) (q (q (w 0x40e00281448203 0x682039c00500e5 0x141374107800a 0x43e00282688217) (w 0x1fda002c0050181 0x2004402803101b2 0x46601887f68183 0x17bc3d089750161)) (q (w 0x10d2058c0351172 0x1408dc46f1cce 0x38a416683c10b92 0x2c40df871f058e) (w 0x1b6446e80370a02 0x1e844ba87ab0d5a 0xd401888b90bde 0x304470844d11ca))))) (q (q (q (q (w 0xc445c80110062 0x13f402840b1806a 0x236c2f3847501d6 0x4401888e10162) (w 0x4601880351172 0x30c018800b102d 0x27a4129836a8017 0x54c2ed840700fa)) (q (w 0x205c0548091008e 0x236c00581bf1246 0x238c01885e50076 0x30401888e10022) (w 0x22e400888e30116 0xa005c031006a 0x2a423e82050f6a 0x4600580d9104a))) (q (q (w 0x1724325811b00a5 0x25d416682c7000a 0x1eac3d086d90d5a 0x150c2bf8e290be6) (w 0xdc01a85010dde 0x160df844d0062 0xddc053824b0219 0x11e31b806102f6)) (q (w 0x34e400280d91219 0x255c02388fa800b 0x14607a8002808f 0x34e40fb8005008d) (w 0x16060800b0022 0x1401a80d91081 0x321400640058016 0x11e25280928023)))) (q (q (q (w 0x2c00288211216 0x14e0dc88c28017 0x1400588d3006a 0x2e07c810c800b) (w 0x460b8819f0021 0x2fc35080d70025 0x16400285970062 0x1bb440b81170faa)) (q (w 0x17a42f786410f56 0xc408c80050b2e 0x4c04188e28027 0xf5428340138062) (w 0x42c46d8de50226 0x18c04c80db0d42 0x1e7c3ea8163029a 0x19040fb88a11342))) (q (q (w 0xc42cb85e90bde 0x4c002826d0232 0x1cc08e813a80c3 0x179446d81bf0086) (w 0xc403088e30076 0x239400281190026 0xc401a81430062 0x18603580668027)) (q (w 0x2432035c031000a 0x20c0358073813a 0x16146dd40918026 0x12fc3a1874b0c8e) (w 0x181429383c112ce 0x274408285bf0b82 0x1b64666862b1716 0x27dc3d089750f56)))))))) (q (q (q (q (q (q (q (w 0x15dc2f9879f1292 0x165c01c80908127 0x200a048c013000a 0x1ac4028013019e) (w 0x4ec11186e080d7 0x6fc2bb80430c62 0x244002803100ce 0x27ec486403180d6)) (q (w 0x165c01c80128087 0x2302018c031000a 0xe601a8463006a 0x82c71b857518e9) (w 0x154457f88cd069e 0x183401e804b01e2 0x38c0868099011e 0x165c004825903de))) (q (q (w 0x1e343d0897500b2 0x45c08a80810f4e 0x1fd42f787ab0dda 0xf2025c0350002) (w 0x6404c831b170e 0x172449b88cd09fa 0x6dc16382890b86 0x25d44a488150096)) (q (w 0x1e843cf88410db2 0xe400085ef0f56 0x1640188005006a 0x37c31a89408033) (w 0x11430085cf1c8a 0x16401a88c50186 0x210404588548073 0xd400c8039008b)))) (q (q (q (w 0xc400980050b2e 0x210427387f28033 0xe601a8031116e 0xd3c05e839503f1) (w 0x10140858077012e 0x7dc4508115102a 0x165c42080e11182 0x58c47f82e10bd2)) (q (w 0x9b43d586ed060a 0x1e7c03188cd09fa 0x1401a80190bda 0xc400980390002) (w 0xd406387948003 0x1401a8019008a 0x502000c0310002 0x123c00840058142))) (q (q (w 0x2a403e801e8023 0x3d401e4013880e 0x209425580d08033 0x2ba00fc8151026) (w 0x1fd43f9803181aa 0xe6018801e806b 0x40b480c50045 0xd0c27c83528047)) (q (w 0x181c5cd8c0d0046 0x2d64082821f0172 0x7ec1818b8b12b6 0x1a1c33689490eaa) (w 0x1e7c3d486ed0db2 0x8e2f78bb90f56 0xe445d88bf118a 0xd40b480c5006e))))) (q (q (q (q (w 0x8a01cc001003e 0xe446a88cb119e 0xd401b80c502d2 0x22e2011c001003e) (w 0x7c01188c90062 0x8e06581b0803f 0x7c2cb806f1009 0xe606a8002806b)) (q (w 0x17cc1a982110f3d 0x40628031103a 0x20744ae83b6808b 0x44401c404b806e) (w 0x11407f804b0226 0x39c00f803502d2 0x95473a8056806b 0x1fcc01cc0c502d2))) (q (q (w 0x1eac3cf86ed1292 0xd445f88c50bda 0x201201ac001003e 0x252401c80458146) (w 0x17b43d5879f0dda 0xd445b88d5119e 0x400f85970c82 0x23240188816803f)) (q (w 0x2f4200fc01f1172 0x62472b8beb063a 0x15d44ca80090ff6 0x365438b86dd036e) (w 0x9644ad80b90c0e 0x54c4d0889904aa 0x1b6437682050176 0x2d643d0891f0f56)))) (q (q (q (w 0x20042f7879f1292 0x295400087f90152 0x25245e78037100a 0x7c3f285ef0f3e) (w 0x3dc05b80028063 0x346f584010112 0x26452a816f178e 0x20043e087fb0152)) (q (w 0x1bb433c80c9100a 0xc43f285ef0f56 0x183408640318fee 0x407181ef00ca) (w 0x5bc0548017006b 0x1f9401cca550132 0x7e412289448097 0x5c1a580a700ca))) (q (q (w 0x1fec02bc0010132 0x2954025806303ee 0x1f04054816f100a 0x165c3208e970fca) (w 0x25243d586ed0062 0xc63fb85ef0f3e 0xdc025c0c500d1 0xc7472b40598002)) (q (w 0x104400489670312 0x36545cd8343036e 0x15fc05c84f91292 0x27dc3d0891f0136) (w 0xc0c3cf8949179e 0xc144ad825904aa 0x17bc3d586d90dda 0x1c5c0db828c80c7)))))) (q (q (q (q (q (w 0x18c46d80b91b2a 0x9544ad80a9040a 0x1b6437683050606 0x1e7c4a48bcf0f56) (w 0x18e00088d90bde 0x18f40cd85730b79 0x78c03e840708b2 0x58c0a980250152)) (q (w 0x205c470803700c6 0x400f803100b2 0x1f5400988e4804b 0x1bb4182825904d6) (w 0x52009c5ef0f56 0x284000808f0046 0x101c0cd8ae7021a 0x58c0a980a900fa))) (q (q (w 0x238401281f70026 0x7c0188059102e 0xcac4c280048027 0x2146b4819d016a) (w 0x1600180f10202 0x2a40b78a55002d 0xc1412c88e5002b 0x1bb408b87d50b2e)) (q (w 0x1200bc5ef0f56 0x20400b81630152 0x45c3ea859700ea 0x236c2f787ab0dda) (w 0x2a452a8056800b 0x7dc182816311ca 0x1e7c4a4800504da 0x1f5440b85970c82)))) (q (q (q (w 0x17bc3d586ed022e 0x4c02c809311b6 0x17bc3cf8949179e 0x1601b801f0062) (w 0x8345e940139006 0x2ea410040178002 0x2342e985df0047 0x2a40a58017021e)) (q (w 0x25c40e483a4804b 0xce4096814f0306 0xc00b83650292 0x40548205041a) (w 0x2d7c2b280228063 0x20aa011c5d30bbe 0x83400b803102a2 0x9401e81e90202))) (q (q (w 0x9661080a9040a 0x2411b81c90365 0x1594311860d0306 0xc00b83650672) (w 0x26403c80f5041a 0x9200bc001040a 0x308400b80990046 0x49200bc0a914aa)) (q (w 0x19f426f83050156 0x5a449d8bb70dc6 0x7b40e481f4804b 0xd9419c85650366) (w 0x32c083820d0006 0x9407f8023002e 0x295410281db1842 0x242421488230152))))) (q (q (q (q (w 0x448680990902 0x188c2e688508063 0x8341b283390aca 0x26401180170196) (w 0x295461080a9040a 0x29408640178002 0x15942b381af001a 0xf42ec8b5f0b56)) (q (w 0x2f2408080f501f2 0x208c52a8c21002e 0x243404c8031095e 0x8e48484290902) (w 0x2f6471783831b95 0x247c4a48abd060a 0x37408286ed0db2 0x1d643a7874d1782))) (q (q (w 0x2e5c01285bf0c0e 0x5a453e896b09ba 0xd9425683388063 0x8145e4820d002e) (w 0x452a8c210152 0xdf405589f8802f 0x1a143aa8c3d09c2 0x6dc16389ab0dae)) (q (w 0xf40c182890012 0x5c08080f501f2 0x12bc25c890d0132 0x81403d87e10062) (w 0x10a401188230152 0x2e044778901006e 0x448488e302d2 0xd400a88228013)))) (q (q (q (w 0x2642cb897b0fc2 0x7340808018802b 0x5425788230152 0x348404f85cd0bb2) (w 0x165c240890d0132 0x1f8401c890c802b 0x190400a81931046 0x31447180090b2e)) (q (w 0x7c00288e30026 0x12c3fa80058002 0x235400f88c91126 0x142002c001000a) (w 0x20c002400981de 0x4c00380048027 0xcec04a82cc8027 0x6fc22f845b01fe))) (q (q (w 0x4c0628804802b 0x31440040178002 0x4c00280171b8a 0x1b40f540178002) (w 0x663fb87d502a6 0x66c0048c050015 0x1f462c8ae706d6 0x640b780a9080e)) (q (w 0x236c0df88e1102e 0x4c002803b002e 0x1fe407e87fa8013 0x14009803b0002) (w 0x400980c50012 0x2407e80128017 0xec00588db11b2 0x1fd2002c001000a))))))) (q (q (q (q (q (q (w 0x144648013018a 0x114440140058002 0x6140134009800a 0xefc361400b806e) (w 0x137c1398dc30976 0x87c11e8bb7127a 0x1f3c0b4879b004a 0xdc25b8901071a)) (q (w 0x14004800b0212 0x30c07688048013 0x3b403f40138012 0x30c01d80050026) (w 0x2aa43f940138012 0x17a400980178f2a 0x1422680090116 0x4e074890a8013))) (q (q (w 0x6c200cc1b90fe5 0x94401f80710ace 0x634484801f8002 0x8e0048805000a) (w 0x2c0fb80ed1219 0x2e00480050046 0x2c462804d0011 0x3a2005c0050372)) (q (w 0x244028001003e 0x2f741708a128013 0x1fc3cd84810c66 0x4c01d8109049e) (w 0x2c00280090002 0x113404580168013 0x2400580050bd2 0x2e02f88028013)))) (q (q (q (w 0x4241c681570f9d 0x2400284b702d2 0x165c32080450027 0x4c02f40178012) (w 0x140dc8017118a 0x23bc3c288f0802f 0x165c074401f8002 0x201400080090047)) (q (w 0x94074807e804b 0xec0048597000a 0x62004c001002e 0x2600480050026) (w 0x1411680ad11c5 0x24470800911ca 0x400488e50046 0x16002800903ca))) (q (q (w 0x18dc201815d19d9 0x602004c00100ba 0x206400084d30e76 0x447688cb000a) (w 0x2d02009c00111e2 0x17342e8862100aa 0x267c6ba849d0042 0x18dc009844d003e)) (q (w 0x23b400284d311e2 0xd1424940138002 0x2de4079800318d6 0x11f420181710152) (w 0x10401540178002 0x36007800c8033 0x111400480171049 0x130400688248013))))) (q (q (q (q (w 0x1bb400484c7098a 0x262f780050f56 0x129406d8171010d 0x1bb448c8637001e) (w 0x1401685ef0f56 0x2082004c00911ae 0x1400488d3008e 0x5a004c0091216)) (q (w 0x142228823098e 0x360028d390012 0x100c008400f902a 0x2446a800f0c72) (w 0x2084006c005001a 0x240418908801f 0x31a200bc00d11a6 0x131c02480fb0166))) (q (q (w 0x54002842302e2 0x4c01d88f709f2 0x242400784c70bca 0x3446980050012) (w 0x200c02f8009802e 0x14942a7801c801b 0x42466682cd1732 0x25243d586d9089a)) (q (w 0x3400485ef0f3e 0x18dc0518854801b 0x113400284d30086 0xca006c009001a) (w 0x18e42fc85cd01a6 0x2082006c00d000a 0x14c00680050032 0x31c004c009001a)))) (q (q (q (w 0x18b418d802e801b 0x3e03e84af06c6 0x201400280470fe9 0x20460f40138fca) (w 0x142698061080a 0xa43e140158012 0x142698061002a 0x1eac3768009022e)) (q (w 0x4200ac0130bda 0x228441287e3080a 0x4c2cb80050c76 0x11c40c40118012) (w 0x3a00bc001000a 0x39343e18ae301ca 0x3074065400f800a 0x12400784c70382))) (q (q (w 0x19c002834b15e2 0x247c4a488ff05c2 0x1eac3d0879f0dda 0x4400b85ed1142) (w 0x2400284d3001a 0x3e009801503ee 0x3e00780730009 0x12006c00d0f29)) (q (w 0x31b2007c00f0396 0x3dc00187790672 0x233404c84a50206 0x5cc00c88b70126) (w 0x22843e98405102a 0x134c00388d711aa 0x224c0098009000a 0xe000800f119e)))))) (q (q (q (w 0x17b4246801b0f3d 0x1e00485770006 0x3e00186f70011 0x65a008c05f0005) (w 0xa441c48dcb1136 0xb34027857d0b8e 0x2e6425d848d0592 0x6145df80110212)) (q (w 0x24a43d0891f000e 0x3c3d586d91712 0x242f6879f1292 0x17a4001844d003e) (w 0x1c02d800a800f 0x1e00485e90006 0x10c00080230011 0x6003800509a6))) (q (w 0x400380cd0005 0x134c6ba80428013 0x240618007000a 0x140dc800c800b) (w 0x380030002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h62 h63 h64 h76 h78 h91 h100 h108 h116 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3936 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1048 21),Z2053,(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R u100 Z186 100),Z4042,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1227,Z2329,Z3434⟩,⟨⟨(R u27 Z515 27),Z4156,(R u27 Z515 27),(R u27 Z515 27)⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2541,Z3649⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),(R u63 Z2824 63),Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3977 u15 15),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),(R u121 Z2100 121),(R Z3207 u122 122)⟩,⟨⟨Z343,Z4090,Z343,Z343⟩,Z1294,Z2369,Z3505⟩,⟨(R (R Z588 u28 28) u44 44),Z1732,Z2607,Z3706⟩,⟨Z920,(R u37 Z1914 37),(R (R Z2880 u52 52) u64 64),Z3859⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,(R u21 Z1142 21),Z2161,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z406,Z4119,Z406,Z406⟩,(R Z1339 u122 122),Z2409,Z3550⟩,⟨(R u78 Z718 78),(R Z1787 u36 36),(R u37 (R u21 Z2710 21) 37),Z3750⟩,⟨Z946,(R u37 Z1969 37),(R u57 Z2924 57),(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z139,Z4021,Z139,Z139⟩,(R u32 Z1191 32),(R Z2220 u108 108),Z3351⟩,⟨⟨Z473,Z4137,Z473,Z473⟩,Z1500,(R (R Z2461 u44 44) u64 64),Z3613⟩,⟨Z776,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2791,Z3775⟩,⟨(R (R Z1011 u28 28) u52 52),Z2026,(R (R u121 Z2945 121) u122 122),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3962 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),Z2057,(R u57 Z3124 57)⟩,⟨⟨(R u78 Z288 78),Z4046,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1235,(R (R Z2353 u14 14) u62 62),Z3441⟩,⟨⟨(R u27 Z522 27),Z4162,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1659,(R (R Z2563 u52 52) u58 58),Z3665⟩,⟨Z883,(R u101 Z1896 101),Z2839,Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),Z2117,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z353,Z4094,Z353,Z353⟩,(R (R Z1311 u28 28) u58 58),(R u78 Z2373 78),Z3510⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1750 100),(R (R Z2616 u52 52) u59 59),Z3713⟩,⟨Z925,(R u101 Z1934 101),(R (R Z2885 u52 52) u64 64),Z3863⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4004,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1158 85),(R Z2168 u122 122),Z3321⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2417,Z3568⟩,⟨(R u78 Z722 78),(R u100 Z1798 100),(R u101 (R u85 Z2736 85) 101),Z3756⟩,⟨Z968,(R u101 Z1986 101),(R u57 Z2928 57),Z3900⟩⟩,⟨⟨⟨Z152,Z4026,Z152,Z152⟩,(R u32 Z1197 32),(R u37 Z2278 37),Z3385⟩,⟨⟨(R Z480 u14 14),Z4142,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u78 Z1532 78),Z2471,Z3617⟩,⟨(R u32 Z796 32),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2795,Z3784⟩,⟨Z1017,(R Z2036 u36 36),Z3052,(R Z3921 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3968 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),(R u57 Z2070 57),Z3186⟩,⟨⟨(R Z296 u69 69),Z4082,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u27 Z1248 27) 57),Z2358,Z3472⟩,⟨Z551,(R u37 (R u1 Z1678 1) 37),Z2586,Z3674⟩,⟨Z898,Z1905,(R Z2854 u127 127),Z3832⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),Z2135,(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨Z378,Z4098,Z378,Z378⟩,Z1317,Z2383,Z3519⟩,⟨(R u78 Z651 78),(R u100 Z1754 100),Z2636,Z3719⟩,⟨Z932,(R u101 Z1938 101),Z2899,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4009,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1168 85),(R (R Z2191 u44 44) u59 59),Z3327⟩,⟨⟨(R u65 Z446 65),Z4128,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1441 u76 76) u91 91) u96 96),(R Z2432 u127 127),Z3574⟩,⟨Z754,Z1808,Z2753,Z3760⟩,⟨(R Z983 u91 91),(R u101 Z1996 101),(R u121 Z2937 121),Z3907⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4030,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u32 Z1202 32),(R u37 Z2290 37),Z3410⟩,⟨⟨(R u78 Z492 78),(R Z4146 u62 62),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1544,Z2485,Z3632⟩,⟨(R u78 Z807 78),(R u37 Z1875 37),Z2803,Z3791⟩,⟨Z1029,Z2045,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3927 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3973 u15 15),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1073 85),(R u57 Z2083 57),Z3199⟩,⟨⟨Z332,Z4086,Z332,Z332⟩,(R u121 Z1280 121),(R u78 Z2365 78),Z3495⟩,⟨Z566,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3694⟩,⟨Z903,(R u37 Z1910 37),Z2862,Z3840⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3996,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,(R Z2142 u58 58),Z3307⟩,⟨⟨Z402,Z4115,Z402,Z402⟩,Z1328,(R u63 Z2390 63),Z3525⟩,⟨(R u78 Z708 78),Z1763,(R Z2644 u116 116),Z3742⟩,⟨(R u27 Z941 27),Z1958,(R Z2908 u116 116),Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4013 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R Z2196 u59 59),Z3335⟩,⟨⟨Z459,Z4133,Z459,Z459⟩,(R u21 Z1456 21),Z2450,Z3579⟩,⟨Z772,Z1817,(R Z2775 u62 62),Z3764⟩,⟨Z992,Z2011,(R u121 Z2941 121),Z3911⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4037,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1218,(R u101 Z2316 101),Z3427⟩,⟨⟨(R u78 Z504 78),Z4151,(R u78 Z504 78),(R u78 Z504 78)⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R u57 Z2490 57),Z3639⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1882 37),Z2813,Z3816⟩,⟨(R Z1039 u116 116),(R u100 Z2049 100),(R (R (R Z3099 u108 108) u116 116) u122 122),(R Z3932 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3937 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1052 21),(R u100 Z2054 100),Z3105⟩,⟨⟨(R Z188 u76 76),Z4043,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1229 u96 96),Z2330,Z3436⟩,⟨⟨Z516,Z4157,Z516,Z516⟩,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2551,Z3651⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),(R u63 Z2826 63),Z3824⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3978 u15 15),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1081 21),(R u121 Z2102 121),(R Z3209 u122 122)⟩,⟨⟨Z344,Z4091,Z344,Z344⟩,Z1296,(R u78 Z2370 78),Z3506⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1734 u36 36),Z2610,Z3707⟩,⟨Z922,Z1931,(R (R Z2881 u52 52) u64 64),Z3860⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4001,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1154 u31 31),(R (R Z2164 u108 108) u122 122),Z3317⟩,⟨⟨(R u1 Z408 1),Z4120,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1340 u122 122),Z2412,Z3551⟩,⟨(R u78 Z719 78),(R Z1788 u36 36),(R u37 (R u21 Z2716 21) 37),Z3752⟩,⟨(R u27 Z954 27),(R u37 Z1970 37),(R u57 Z2925 57),(R Z3897 u15 15)⟩⟩,⟨⟨⟨Z141,Z4023,Z141,Z141⟩,(R u32 Z1193 32),(R Z2221 u108 108),Z3352⟩,⟨⟨Z474,Z4138,Z474,Z474⟩,(R u32 Z1501 32),Z2465,Z3614⟩,⟨Z777,(R (R u100 Z1866 100) u108 108),Z2792,Z3776⟩,⟨(R (R Z1013 u28 28) u52 52),Z2031,(R u121 Z3027 121),(R Z3916 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3963 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),Z2061,(R u121 Z3137 121)⟩,⟨⟨(R u78 Z290 78),Z4047,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2354 u14 14) u62 62),Z3443⟩,⟨⟨(R u27 Z528 27),(R Z4163 u62 62),(R u27 Z528 27),(R u27 Z528 27)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u52 52) u58 58),Z3666⟩,⟨Z894,(R u101 Z1898 101),Z2842,Z3828⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),Z2122,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z372,Z4095,Z372,Z372⟩,(R (R Z1312 u28 28) u58 58),(R u78 Z2374 78),Z3512⟩,⟨(R u78 Z645 78),(R u100 Z1751 100),(R (R Z2618 u52 52) u59 59),Z3715⟩,⟨Z927,(R u101 Z1935 101),Z2887,Z3864⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),(R (R Z2169 u108 108) u122 122),Z3322⟩,⟨⟨(R u65 Z437 65),Z4125,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2421,Z3569⟩,⟨(R u78 Z723 78),(R u100 Z1799 100),(R u101 (R u85 Z2742 85) 101),Z3757⟩,⟨Z969,(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3901⟩⟩,⟨⟨⟨Z155,Z4027,Z155,Z155⟩,(R u32 Z1199 32),(R u37 Z2281 37),Z3390⟩,⟨⟨(R Z481 u14 14),Z4143,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1533,(R Z2482 u108 108),Z3618⟩,⟨(R u32 Z797 32),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2796,Z3786⟩,⟨Z1020,(R u100 Z2042 100),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3970 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),(R u57 Z2074 57),Z3188⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4083,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u57 (R u27 Z1251 27) 57),(R u78 Z2359 78),Z3488⟩,⟨Z556,(R u101 (R u65 Z1692 65) 101),(R (R Z2588 u116 116) u122 122),Z3689⟩,⟨Z899,(R u37 Z1906 37),(R Z2856 u127 127),Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3991,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1111 85),(R (R Z2138 u44 44) u58 58),Z3301⟩,⟨⟨Z379,(R Z4099 u62 62),Z379,Z379⟩,Z1319,(R u63 Z2385 63),Z3521⟩,⟨(R Z670 u69 69),Z1755,(R Z2641 u116 116),Z3721⟩,⟨Z933,(R u101 Z1939 101),Z2905,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4010,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1169 85),(R (R Z2193 u44 44) u59 59),Z3328⟩,⟨⟨(R u65 Z447 65),Z4129,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1443 u76 76) u91 91) u96 96),Z2435,Z3575⟩,⟨Z761,Z1809,Z2765,Z3761⟩,⟨(R Z988 u91 91),(R u101 Z1998 101),(R u121 Z2938 121),Z3908⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4031,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1205,(R u101 Z2304 101),Z3412⟩,⟨⟨Z495,Z4148,Z495,Z495⟩,(R u78 Z1545 78),(R Z2486 u108 108),Z3633⟩,⟨Z812,(R u37 Z1878 37),Z2804,Z3792⟩,⟨Z1032,Z2046,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z3929 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3974 u15 15),Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),Z2086,Z3204⟩,⟨⟨Z333,Z4087,Z333,Z333⟩,(R Z1282 u91 91),Z2366,Z3496⟩,⟨Z567,Z1712,(R (R Z2593 u116 116) u122 122),Z3696⟩,⟨Z904,(R u37 Z1911 37),Z2863,Z3841⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3997,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1130 21),(R (R Z2143 u44 44) u58 58),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z403,Z4116,Z403,Z403⟩,(R Z1336 u122 122),(R u63 Z2394 63),Z3536⟩,⟨(R u78 Z709 78),Z1765,(R Z2645 u116 116),Z3746⟩,⟨Z943,(R u37 Z1959 37),(R Z2910 u116 116),Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4014 u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1187 32),(R Z2217 u108 108),Z3337⟩,⟨⟨Z462,Z4134,Z462,Z462⟩,(R u85 Z1481 85),(R (R Z2456 u44 44) u64 64),Z3598⟩,⟨Z773,(R u100 Z1845 100),(R Z2777 u62 62),Z3769⟩,⟨Z995,Z2019,(R u121 Z2942 121),Z3912⟩⟩,⟨⟨⟨Z179,Z4039,Z179,Z179⟩,Z1220,(R u101 Z2317 101),Z3430⟩,⟨⟨Z505,(R Z4152 u62 62),Z505,Z505⟩,(R (R (R Z1602 u91 91) u96 96) u127 127),Z2511,Z3641⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1885 37),(R u63 Z2814 63),Z3817⟩,⟨(R Z1040 u116 116),(R u100 Z2050 100),(R (R Z3100 u116 116) u122 122),(R Z3933 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3938 u62 62) u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1057 21),(R u100 Z2055 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u78 Z284 78),Z4044,(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1230 u96 96),Z2340,Z3437⟩,⟨⟨(R u27 Z520 27),(R Z4158 u62 62),(R u27 Z520 27),(R u27 Z520 27)⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2560,Z3661⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1894 101),Z2829,Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3979 u15 15) u62 62),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1083 21),(R u121 Z2106 121),(R Z3210 u122 122)⟩,⟨⟨Z346,Z4092,Z346,Z346⟩,Z1305,(R u78 Z2371 78),Z3508⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1735 u36 36),Z2613,Z3708⟩,⟨Z923,(R u101 Z1932 101),(R Z2883 u64 64),Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1156 85),(R (R Z2166 u108 108) u122 122),Z3318⟩,⟨⟨(R u1 Z420 1),Z4121,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u27 Z1355 27),Z2413,Z3563⟩,⟨(R u78 Z720 78),(R u100 Z1796 100),(R u37 (R u21 Z2719 21) 37),Z3753⟩,⟨(R u27 Z956 27),(R u37 Z1972 37),(R u57 Z2926 57),Z3898⟩⟩,⟨⟨⟨Z146,Z4024,Z146,Z146⟩,Z1194,Z2222,Z3353⟩,⟨⟨Z475,(R Z4139 u62 62),Z475,Z475⟩,(R u32 Z1511 32),Z2469,Z3615⟩,⟨(R u32 Z794 32),(R (R u100 Z1867 100) u116 116),Z2793,Z3780⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2033 u36 36),(R u121 Z3028 121),(R (R Z3919 u15 15) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3964 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),Z2064,(R u121 Z3138 121)⟩,⟨⟨(R u78 Z291 78),(R Z4048 u62 62),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u57 Z1242 57),(R (R Z2355 u14 14) u62 62),Z3469⟩,⟨⟨(R u27 Z532 27),(R Z4165 u62 62),(R u27 Z532 27),(R u27 Z532 27)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2566 u58 58),Z3668⟩,⟨Z896,(R u101 Z1901 101),Z2851,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),Z2124,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z375,Z4096,Z375,Z375⟩,(R (R Z1314 u28 28) u58 58),(R u78 Z2375 78),Z3515⟩,⟨(R u78 Z647 78),(R u100 Z1752 100),(R (R Z2619 u52 52) u59 59),Z3716⟩,⟨Z929,(R u101 Z1936 101),Z2893,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),Z2170,Z3323⟩,⟨⟨(R u65 Z440 65),Z4126,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2426,Z3570⟩,⟨Z751,(R u100 Z1800 100),(R u101 (R u85 Z2745 85) 101),Z3758⟩,⟨Z972,(R u101 Z1988 101),(R u121 Z2935 121),Z3904⟩⟩,⟨⟨⟨Z158,Z4028,Z158,Z158⟩,(R u32 Z1200 32),(R u37 Z2284 37),Z3399⟩,⟨⟨(R Z484 u14 14),Z4144,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u78 Z1536 78),(R Z2483 u108 108),Z3619⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 Z1873 37),Z2797,Z3787⟩,⟨Z1023,(R u100 Z2043 100),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3923 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3971 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R u57 Z2076 57),Z3192⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4084,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1268 121),Z2361,Z3489⟩,⟨(R (R Z559 u76 76) u91 91),(R u101 (R u65 Z1698 65) 101),(R (R Z2589 u116 116) u122 122),Z3690⟩,⟨Z901,(R u37 Z1907 37),(R Z2858 u127 127),Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R (R Z2140 u44 44) u58 58),Z3302⟩,⟨⟨Z400,(R Z4100 u62 62),Z400,Z400⟩,Z1325,Z2387,Z3522⟩,⟨(R u78 Z698 78),Z1757,(R Z2642 u116 116),Z3722⟩,⟨Z934,(R u101 Z1941 101),(R Z2906 u116 116),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4011,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),(R (R Z2194 u44 44) u59 59),Z3331⟩,⟨⟨(R u65 Z449 65),Z4130,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1445 u76 76) u91 91) u96 96),Z2437,Z3577⟩,⟨Z763,Z1810,Z2766,Z3762⟩,⟨Z989,(R u101 Z2000 101),(R u121 Z2939 121),Z3909⟩⟩,⟨⟨⟨Z173,(R Z4032 u62 62),Z173,Z173⟩,Z1214,(R u101 Z2310 101),Z3417⟩,⟨⟨(R u78 Z502 78),Z4149,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u78 Z1546 78),(R Z2487 u108 108),Z3635⟩,⟨(R u78 Z818 78),(R u37 Z1879 37),Z2806,Z3810⟩,⟨(R Z1037 u116 116),Z2047,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3930 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3975 u15 15),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1077 21),(R u121 Z2093 121),(R Z3205 u122 122)⟩,⟨⟨Z334,Z4088,Z334,Z334⟩,Z1288,Z2367,Z3500⟩,⟨Z570,Z1729,Z2594,Z3697⟩,⟨Z906,(R u37 Z1912 37),Z2869,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),Z2148,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z404,Z4117,Z404,Z404⟩,(R Z1337 u122 122),(R u63 Z2399 63),Z3540⟩,⟨(R u78 Z714 78),Z1782,Z2646,Z3747⟩,⟨(R u27 Z944 27),(R u37 Z1960 37),(R Z2911 u116 116),Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4017,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,(R Z2218 u108 108),Z3339⟩,⟨⟨Z463,Z4135,Z463,Z463⟩,(R u85 Z1487 85),(R (R Z2458 u44 44) u64 64),Z3599⟩,⟨Z774,(R u100 Z1848 100),(R Z2778 u62 62),Z3773⟩,⟨Z1001,Z2020,(R u121 Z2943 121),Z3913⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4040,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1221,(R u101 Z2322 101),Z3432⟩,⟨⟨(R Z509 u76 76),Z4154,(R Z509 u76 76),(R Z509 u76 76)⟩,(R (R (R Z1604 u91 91) u96 96) u127 127),(R u121 Z2516 121),Z3644⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),(R u63 Z2815 63),Z3820⟩,⟨(R Z1041 u116 116),Z2051,(R (R Z3101 u108 108) u122 122),(R Z3934 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3961 u15 15),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z2056 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u78 Z287 78),Z4045,(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z1232 u96 96),(R (R Z2352 u14 14) u62 62),Z3439⟩,⟨⟨Z521,(R Z4159 u62 62),Z521,Z521⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3663⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1895 101),Z2838,Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3981,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),(R u121 Z2109 121),(R u63 Z3225 63)⟩,⟨⟨(R Z349 u69 69),Z4093,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1310 u28 28) u58 58),Z2372,Z3509⟩,⟨(R (R Z591 u28 28) u44 44),(R u100 Z1749 100),(R (R Z2615 u52 52) u59 59),Z3712⟩,⟨Z924,(R u101 Z1933 101),(R (R Z2884 u52 52) u64 64),Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4003,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1157 85),(R (R Z2167 u108 108) u122 122),Z3319⟩,⟨⟨Z429,(R Z4122 u62 62),Z429,Z429⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2415,Z3564⟩,⟨(R u78 Z721 78),(R u100 Z1797 100),(R u37 (R u21 Z2720 21) 37),Z3755⟩,⟨Z959,(R u101 Z1985 101),(R u57 Z2927 57),Z3899⟩⟩,⟨⟨⟨Z149,Z4025,Z149,Z149⟩,(R u32 Z1196 32),Z2276,Z3359⟩,⟨⟨Z479,Z4141,Z479,Z479⟩,(R (R Z1525 u14 14) u62 62),Z2470,Z3616⟩,⟨Z795,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2794,Z3783⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2034 u36 36),(R u121 Z3039 121),(R Z3920 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3967 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨⟨(R u78 Z293 78),Z4081,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u57 Z1245 57),Z2356,Z3471⟩,⟨(R Z534 u15 15),(R u37 (R u1 Z1677 1) 37),(R (R Z2567 u52 52) u58 58),Z3670⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),(R Z2853 u127 127),Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3989,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),Z2126,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z376,Z4097,Z376,Z376⟩,Z1316,Z2382,Z3517⟩,⟨(R u78 Z648 78),(R u100 Z1753 100),(R Z2620 u59 59),Z3718⟩,⟨Z930,(R u101 Z1937 101),Z2894,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),Z2188,Z3325⟩,⟨⟨(R u65 Z443 65),Z4127,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1435,(R Z2429 u127 127),Z3572⟩,⟨Z752,(R u100 Z1801 100),(R u101 (R u85 Z2746 85) 101),Z3759⟩,⟨Z981,(R u101 Z1995 101),(R u121 Z2936 121),Z3905⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4029,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1201,(R u37 Z2287 37),Z3403⟩,⟨⟨(R u78 Z491 78),Z4145,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u78 Z1543 78),(R Z2484 u108 108),Z3620⟩,⟨(R u78 Z805 78),(R u37 Z1874 37),Z2802,Z3789⟩,⟨Z1026,(R u100 Z2044 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3972 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R u57 Z2080 57),Z3198⟩,⟨⟨Z331,Z4085,Z331,Z331⟩,(R u121 Z1271 121),(R u78 Z2362 78),Z3491⟩,⟨(R (R Z562 u76 76) u91 91),(R u101 (R u65 Z1703 65) 101),(R (R Z2591 u116 116) u122 122),Z3691⟩,⟨Z902,(R u37 Z1908 37),Z2859,Z3837⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3995,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R (R Z2141 u44 44) u58 58),Z3304⟩,⟨⟨Z401,Z4114,Z401,Z401⟩,Z1326,(R u63 Z2388 63),Z3524⟩,⟨(R u78 Z700 78),Z1758,(R Z2643 u116 116),Z3724⟩,⟨Z936,Z1957,(R Z2907 u116 116),Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4012,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨⟨Z455,(R Z4131 u62 62),Z455,Z455⟩,(R u21 Z1452 21),Z2439,Z3578⟩,⟨Z771,Z1811,Z2769,Z3763⟩,⟨Z990,Z2009,(R u121 Z2940 121),Z3910⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4036,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1215,(R u101 Z2313 101),Z3424⟩,⟨⟨(R u78 Z503 78),Z4150,(R u78 Z503 78),(R u78 Z503 78)⟩,(R Z1548 u96 96),Z2488,Z3637⟩,⟨Z830,(R u37 Z1880 37),(R u63 Z2811 63),Z3811⟩,⟨(R Z1038 u116 116),(R u100 Z2048 100),Z3085,(R Z3931 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3976 u15 15),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1078 21),(R u121 Z2096 121),(R Z3206 u122 122)⟩,⟨⟨Z335,Z4089,Z335,Z335⟩,Z1293,(R u78 Z2368 78),Z3501⟩,⟨Z576,Z1730,Z2606,Z3701⟩,⟨Z908,(R u37 Z1913 37),Z2875,Z3858⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,(R u21 Z1141 21),Z2152,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z405,Z4118,Z405,Z405⟩,(R Z1338 u122 122),(R Z2404 u15 15),Z3545⟩,⟨(R u78 Z715 78),Z1785,Z2700,Z3749⟩,⟨(R u27 Z945 27),(R u37 Z1961 37),(R u57 Z2923 57),Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1190 32),(R Z2219 u108 108),Z3341⟩,⟨⟨Z469,Z4136,Z469,Z469⟩,(R u85 Z1490 85),(R (R Z2460 u44 44) u64 64),Z3604⟩,⟨Z775,(R u100 Z1857 100),Z2790,Z3774⟩,⟨(R Z1010 u28 28),Z2025,(R u121 Z2944 121),Z3914⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4041,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1224,Z2325,Z3433⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R u32 Z1620 32),Z2537,Z3645⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),(R u63 Z2823 63),Z3821⟩,⟨(R u21 Z1044 21),Z2052,(R (R (R Z3102 u108 108) u116 116) u122 122),(R Z3935 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
