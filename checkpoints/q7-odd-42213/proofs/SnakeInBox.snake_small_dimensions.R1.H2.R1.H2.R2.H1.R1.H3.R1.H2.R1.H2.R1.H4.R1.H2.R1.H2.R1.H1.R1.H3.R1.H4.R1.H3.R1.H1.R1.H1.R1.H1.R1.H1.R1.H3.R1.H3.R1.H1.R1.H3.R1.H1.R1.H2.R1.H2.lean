import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2651218 : Store4 := (node (node (node (node (node (lf 155653) (lf 516143) (lf 1007667) (lf 15301640227)) (node (lf 1252047976952643590) (lf 7315497029) (lf 3187075) (lf 1597547)) (node (lf 127005875364007) (lf 136903762043093) (lf 3375433) (lf 127005875364007)) (node (lf 1466419) (lf 8781695141208057757862) (lf 3449251) (lf 1466419))) (node (node (lf 1409359877) (lf 1614019) (lf 16712130775) (lf 11274838056)) (node (lf 1237129) (lf 16040714439) (lf 3293455) (lf 14362083414)) (node (lf 1044931881915957412) (lf 68725987057749) (lf 3490133) (lf 1044931881915957412)) (node (lf 1387137825643986964) (lf 893035) (lf 3539327) (lf 1387137825643986964))) (node (node (lf 13355901063) (lf 954875284410613892) (lf 16980599003) (lf 12080382004)) (node (lf 1368227) (lf 5839151123) (lf 3375401) (lf 15301697636)) (node (lf 4094009381) (lf 6510338135) (lf 3473761) (lf 4094009381)) (node (lf 855784546461073558) (lf 110016824881924623630434348) (lf 16912449552) (lf 855784546461073558))) (node (node (lf 12013723795) (lf 180325276237892) (lf 1153060609606910172) (lf 15772074038)) (node (lf 125905424130181) (lf 120960776315090) (lf 3359031) (lf 138554572243056)) (node (lf 16040468655) (lf 59930162520101) (lf 3211631) (lf 16040468655)) (node (lf 4094074925) (lf 132507192058063) (lf 11274616867) (lf 4094074925)))) (node (node (node (lf 9518817198302440767492) (lf 12819292335) (lf 1666398938913718322) (lf 876579)) (node (lf 1237127) (lf 15906480325) (lf 3260675) (lf 2031811)) (node (lf 8486285992611741450374) (lf 6376104027) (lf 3490121) (lf 8486285992611741450374)) (node (lf 3959873587) (lf 132506789404901) (lf 3391869) (lf 3959873587))) (node (node (lf 11074084997) (lf 1613893) (lf 16577650871) (lf 11275075624)) (node (lf 50029725442067) (lf 62128917192783) (lf 3162391) (lf 15772336214)) (node (lf 385069) (lf 68725718556749) (lf 3424599) (lf 385069)) (node (lf 12148162724) (lf 1941739) (lf 11274616848) (lf 12148162724))) (node (node (lf 2751537159) (lf 5839118407) (lf 2072701) (lf 15772057652)) (node (lf 29140078370853) (lf 14698602707) (lf 3506473) (lf 138553766936676)) (node (lf 15906250925) (lf 14967070935) (lf 3228003) (lf 15906250925)) (node (lf 1107989974220062870) (lf 132507057823917) (lf 12080021532) (lf 1107989974220062870))) (node (node (lf 46731190509587) (lf 12175328519692063703106) (lf 1153060608667254972) (lf 14227767363)) (node (lf 125906229436549) (lf 1761367) (lf 3506487) (lf 125906229436549)) (node (lf 1450033) (lf 1603336999258325028) (lf 3375473) (lf 1450033)) (node (lf 8389107757) (lf 1974385) (lf 12214255651) (lf 8389107757)))) (node (node (node (lf 1597573) (lf 175926021685296) (lf 2023603) (lf 16107044899)) (node (lf 14429642887) (lf 6375989319) (lf 3350935) (lf 14227865684)) (node (lf 10920688686960707141640) (lf 14832853147) (lf 3244363) (lf 10920688686960707141640)) (node (lf 12148170899) (lf 132506789404841) (lf 3506557) (lf 12148170899))) (node (node (lf 4764803079) (lf 5704818693) (lf 136905708339416) (lf 131952670539816)) (node (lf 1827007) (lf 6510223377) (lf 3326231) (lf 15301640288)) (node (lf 1417379) (lf 105181121531399715726917660) (lf 3359067) (lf 1417379)) (node (lf 34638307680279) (lf 1941613) (lf 1597456) (lf 34638307680279))) (node (node (lf 9740061023700435124228) (lf 127008023109831) (lf 1711436586065690684) (lf 12214362166)) (node (lf 55528894341157) (lf 51132995510293) (lf 3309867) (lf 2031846)) (node (lf 1433647) (lf 193520556818524) (lf 3391845) (lf 1433647)) (node (lf 12819341499) (lf 139104127590573) (lf 14362001436) (lf 12819341499))) (node (node (lf 46732801187861) (lf 1695939) (lf 210014909087806) (lf 786499)) (node (lf 30239724216359) (lf 1540282755446259734) (lf 3375425) (lf 30239724216359)) (node (lf 3288702993) (lf 1062977070778040484) (lf 3482023) (lf 3288702993)) (node (lf 139100906021045) (lf 1657386792662171728) (lf 1335363) (lf 139100906021045)))) (node (node (node (lf 1335443) (lf 565315) (lf 1859763) (lf 16912449571)) (node (lf 118209782145171) (lf 7449731087) (lf 3514795) (lf 15772319828)) (node (lf 1333091880732491784) (lf 68725718605909) (lf 3375445) (lf 1333091880732491784)) (node (lf 1482805) (lf 136904835899561) (lf 3408255) (lf 1482805))) (node (node (lf 10134560903) (lf 125908377247941) (lf 8389615707) (lf 12080144436)) (node (lf 319523) (lf 5839167571) (lf 3211559) (lf 16107044960)) (node (lf 1053944579064430754) (lf 1826911) (lf 3318163) (lf 1053944579064430754)) (node (lf 1396146124410372118) (lf 68727060930605) (lf 15301640208) (lf 1396146124410372118))) (node (node (lf 10035389090457605750792) (lf 5436399685) (lf 141304224768237) (lf 12214599734)) (node (lf 88255274378863047984037892) (lf 1531270608053633044) (lf 3424565) (lf 2031723)) (node (lf 4228243471) (lf 1859683) (lf 3539301) (lf 4228243471)) (node (lf 4094124085) (lf 1957999) (lf 876572) (lf 4094124085))) (node (node (lf 1237015) (lf 1053962173398220994) (lf 17249042680) (lf 1884227)) (node (lf 100617059377319) (lf 9076798002144061571222) (lf 3506497) (lf 100617059377319)) (node (lf 62125695639569) (lf 127008828350631) (lf 3391859) (lf 62125695639569)) (node (lf 4228341815) (lf 141303419363565) (lf 14362001443) (lf 4228341815))))) (node (node (node (node (lf 286727) (lf 4228341815) (lf 811091) (lf 15302156388)) (node (lf 1237139) (lf 7315628109) (lf 3195139) (lf 16107044931)) (node (lf 127005338427527) (lf 14564384981) (lf 3408201) (lf 127005338427527)) (node (lf 3691421747) (lf 9076843046387410583718) (lf 3187075) (lf 3691421747))) (node (node (lf 2483101701) (lf 1630403) (lf 16712130743) (lf 13087604776)) (node (lf 1777815) (lf 16040845519) (lf 3522833) (lf 125358687682646)) (node (lf 1044928033423917192) (lf 53332555767837) (lf 3539285) (lf 1044928033423917192)) (node (lf 1387141674136010772) (lf 909419) (lf 229392) (lf 1387141674136010772))) (node (node (lf 13356032135) (lf 1026932878448541828) (lf 16980598971) (lf 125356405981236)) (node (lf 1466531) (lf 14430150867) (lf 3408169) (lf 15772450916)) (node (lf 7315234853) (lf 6510338127) (lf 3490145) (lf 7315234853)) (node (lf 1107989974220161190) (lf 110016824868412175078228012) (lf 286748) (lf 1107989974220161190))) (node (node (lf 14161207443) (lf 180324605132808) (lf 1153060609606910140) (lf 131953610063926)) (node (lf 99517413499013) (lf 118761551708356) (lf 3408183) (lf 16913465468)) (node (lf 12819226791) (lf 59930162274341) (lf 3244399) (lf 12819226791)) (node (lf 4094074909) (lf 132507192058031) (lf 11275624488) (lf 4094074909)))) (node (node (node (lf 1106053) (lf 4228358193) (lf 2056439) (lf 1925155)) (node (lf 1499287) (lf 1695823) (lf 3293443) (lf 16912449603)) (node (lf 8486322024707295297670) (lf 104576584825608357357961242) (lf 3539273) (lf 8486322024707295297670)) (node (lf 3691405331) (lf 136904835916005) (lf 3416479) (lf 3691405331))) (node (node (lf 13221568645) (lf 5704884293) (lf 1153058410315186392) (lf 125355600674856)) (node (lf 1270046982634954770) (lf 6510223437) (lf 3211543) (lf 131955757547606)) (node (lf 483373) (lf 51132995575837) (lf 3473751) (lf 483373)) (node (lf 103366241173668) (lf 1958123) (lf 12080021520) (lf 103366241173668))) (node (node (lf 1140924421) (lf 5839052807) (lf 68727732019261) (lf 131953475846196)) (node (lf 55528357437477) (lf 14430134419) (lf 3522857) (lf 1884267)) (node (lf 12684992677) (lf 14967038159) (lf 3309923) (lf 12684992677)) (node (lf 9076653868811560468630) (lf 139104396091597) (lf 12214255644) (lf 9076653868811560468630))) (node (node (lf 46732801122323) (lf 1695949) (lf 8255299647) (lf 14228676692)) (node (lf 6641602578041397330052) (lf 1540282755446358086) (lf 3522871) (lf 6641602578041397330052)) (node (lf 3288719401) (lf 1603340847750348836) (lf 3408241) (lf 3288719401)) (node (lf 8389107741) (lf 62129856946257) (lf 12215148598) (lf 8389107741)))) (node (node (node (lf 1204359) (lf 21475344432) (lf 2056419) (lf 16107462768)) (node (lf 14429905047) (lf 7449731143) (lf 3416479) (lf 125358553464916)) (node (lf 1333091880732508196) (lf 1810525) (lf 3293515) (lf 1333091880732508196)) (node (lf 12550856883) (lf 136904835915945) (lf 3539325) (lf 12550856883))) (node (node (lf 2617434119) (lf 6778560517) (lf 140754200363224) (lf 16644374568)) (node (lf 999903581216882830) (lf 7583965201) (lf 3293467) (lf 1884256)) (node (lf 1532077) (lf 139103053766869) (lf 3440987) (lf 1532077)) (node (lf 34638307581975) (lf 68727060930661) (lf 14227767312) (lf 34638307581975))) (node (node (lf 11342520455) (lf 127008023044231) (lf 1711436586065559612) (lf 13087719478)) (node (lf 55528357404677) (lf 1531274456545771588) (lf 3326251) (lf 16913318012)) (node (lf 3288719399) (lf 1585320401457348688) (lf 3424613) (lf 3288719399)) (node (lf 16845873339) (lf 130307497500845) (lf 786460) (lf 16845873339))) (node (node (lf 46732801122309) (lf 1794255) (lf 210014908956734) (lf 1597536)) (node (lf 30239321546759) (lf 119311441649815) (lf 3408193) (lf 30239321546759)) (node (lf 7583703085) (lf 1044961022799544484) (lf 3506545) (lf 7583703085)) (node (lf 139100905971885) (lf 1657386792662171696) (lf 1597603) (lf 139100905971885)))) (node (node (node (lf 1597587) (lf 581699) (lf 1728691) (lf 16912769148)) (node (lf 12282159239) (lf 100949364644900102929432590) (lf 3547567) (lf 131955623329876)) (node (lf 128104447402149) (lf 51133398294557) (lf 3391829) (lf 128104447402149)) (node (lf 33538661834773) (lf 136905372803241) (lf 3441023) (lf 33538661834773))) (node (node (lf 11208302727) (lf 125907840311429) (lf 8389615675) (lf 13087703092)) (node (lf 417827) (lf 6107603027) (lf 3227943) (lf 2031712)) (node (lf 1417261) (lf 53332690034775) (lf 3375457) (lf 1417261)) (node (lf 1396149973036613654) (lf 68726792429645) (lf 1884176) (lf 1396149973036613654))) (node (node (lf 1204243) (lf 4765294601) (lf 139105067180221) (lf 125356540198966)) (node (lf 99517413531813) (lf 1531274456545656852) (lf 3473717) (lf 2031851)) (node (lf 7449600047) (lf 13060772240729089523746) (lf 3178861) (lf 7449600047)) (node (lf 4094124061) (lf 7584211023) (lf 16107044892) (lf 4094124061))) (node (node (lf 47832446984211) (lf 6241787981) (lf 17249042672) (lf 1884355)) (node (lf 96218610196615) (lf 9076770979996205891734) (lf 3522881) (lf 96218610196615)) (node (lf 7583703057) (lf 131407143297191) (lf 3424627) (lf 7583703057)) (node (lf 516155) (lf 8892402629997261095088) (lf 14362632278) (lf 516155))))) (node (node (node (node (lf 548871) (lf 4228309039) (lf 811059) (lf 1884195)) (node (lf 12282159251) (lf 14027432133) (lf 3227907) (lf 16107724912)) (node (lf 127005875298439) (lf 16711885015) (lf 3424585) (lf 127005875298439)) (node (lf 3959857203) (lf 9076870068535266164902) (lf 3219847) (lf 3959857203))) (node (node (lf 2483200005) (lf 1728707) (lf 16577781975) (lf 116559507521576)) (node (lf 14496743560) (lf 6510223439) (lf 3178773) (lf 15436791894)) (node (lf 1044931881915957384) (lf 53332555702301) (lf 3359063) (lf 1044931881915957384)) (node (lf 103366241173668) (lf 876643) (lf 286736) (lf 103366241173668))) (node (node (lf 1122313) (lf 1026937276495052932) (lf 16846119099) (lf 15436513332)) (node (lf 1859747) (lf 14698586323) (lf 3424553) (lf 131956697071716)) (node (lf 7315365933) (lf 6376087639) (lf 3514795) (lf 7315365933)) (node (lf 1107989974220161174) (lf 139104396091621) (lf 1335324) (lf 1107989974220161174))) (node (node (lf 945853788618670227) (lf 180325276237832) (lf 1153060609606779068) (lf 16644489270)) (node (lf 125906229502117) (lf 120960574963908) (lf 3424567) (lf 125906229502117)) (node (lf 16040452263) (lf 1603340847750594628) (lf 3285391) (lf 16040452263)) (node (lf 8389107765) (lf 131407143362735) (lf 12080021539) (lf 8389107765)))) (node (node (node (lf 1204357) (lf 175926021685296) (lf 2023651) (lf 1335403)) (node (lf 1761431) (lf 5436465223) (lf 3318163) (lf 16913031292)) (node (lf 1384489) (lf 14967087323) (lf 3162443) (lf 1384489)) (node (lf 12282405043) (lf 128108608659625) (lf 3441021) (lf 12282405043))) (node (node (lf 13221798021) (lf 6778626117) (lf 140754200477928) (lf 15436415016)) (node (lf 119859250946194) (lf 62128917192781) (lf 3277079) (lf 16644751446)) (node (lf 10994736881380318609442) (lf 68725718556701) (lf 3490135) (lf 10994736881380318609442)) (node (lf 12617949348) (lf 1925347) (lf 12214255632) (lf 12617949348))) (node (node (lf 2751537157) (lf 47834057990151) (lf 68726792364093) (lf 16644472884)) (node (lf 55528894308389) (lf 8043744303020015894674) (lf 3162411) (lf 1925350)) (node (lf 15906218149) (lf 122610177982670) (lf 3342691) (lf 15906218149)) (node (lf 4228358203) (lf 139104396091565) (lf 548892) (lf 4228358203))) (node (node (lf 29139004465157) (lf 1679555) (lf 7449862207) (lf 14362001475)) (node (lf 8412490009117514285188) (lf 1540282755446358038) (lf 3391803) (lf 8412490009117514285188)) (node (lf 7583703087) (lf 128108474179749) (lf 3441009) (lf 7583703087)) (node (lf 68723570810925) (lf 62129856946225) (lf 548899) (lf 68723570810925)))) (node (node (node (lf 1335431) (lf 21475328048) (lf 2056403) (lf 2031651)) (node (lf 12282159251) (lf 5302181903) (lf 3449251) (lf 15436775508)) (node (lf 1333088032240467976) (lf 53332555817045) (lf 3342667) (lf 1333088032240467976)) (node (lf 12282388627) (lf 136905372803301) (lf 3359103) (lf 12282388627))) (node (node (lf 4764917767) (lf 55531042086981) (lf 2056315) (lf 138549740404776)) (node (lf 1335331) (lf 62128917192721) (lf 3178789) (lf 876640)) (node (lf 1433763) (lf 139103053717709) (lf 3490139) (lf 1433763)) (node (lf 1396149973036711974) (lf 62129722662989) (lf 14362001424) (lf 1396149973036711974))) (node (node (lf 11342520453) (lf 963883583311200390) (lf 14020088513050138345532) (lf 116560447045686)) (node (lf 55528894275589) (lf 12544200348022960848916) (lf 3375413) (lf 16107044971)) (node (lf 4228243495) (lf 193520556818512) (lf 3457381) (lf 4228243495)) (node (lf 16845889723) (lf 9298240007368015970476) (lf 15301640220) (lf 16845889723))) (node (node (lf 10182836931262867980292) (lf 1925327) (lf 210014103650366) (lf 15301640259)) (node (lf 10846892702916925472774) (lf 9076798002144061571270) (lf 3440961) (lf 10846892702916925472774)) (node (lf 3288670225) (lf 1062975421309026468) (lf 3539313) (lf 3288670225)) (node (lf 138551150198956) (lf 1657386792661942320) (lf 14227767331) (lf 138551150198956)))) (node (node (node (lf 873787397950718084) (lf 680003) (lf 1126035161941164210) (lf 98967321215016)) (node (lf 14429642887) (lf 14027448519) (lf 3383707) (lf 16644735060)) (node (lf 128104447402121) (lf 68725718605853) (lf 3424597) (lf 128104447402121)) (node (lf 1387141674136125476) (lf 1080992019110461608) (lf 3473791) (lf 1387141674136125476))) (node (node (lf 13355786375) (lf 125908377182341) (lf 1007707) (lf 116560312827956)) (node (lf 811043) (lf 5704933395) (lf 3309863) (lf 16912449632)) (node (lf 3288703013) (lf 6510338139) (lf 3408225) (lf 3288703013)) (node (lf 11437260579116744491030) (lf 68726792429613) (lf 16107044880) (lf 11437260579116744491030))) (node (node (lf 1543675923) (lf 5436399625) (lf 141304224653501) (lf 15436529718)) (node (lf 99517145063557) (lf 121510599237829) (lf 3506485) (lf 16912449643)) (node (lf 11879702695) (lf 15504023779) (lf 3309933) (lf 11879702695)) (node (lf 8389107771) (lf 7584210991) (lf 2031644) (lf 8389107771))) (node (node (lf 47832446984199) (lf 7315529805) (lf 17249009904) (lf 876611)) (node (lf 127005338443943) (lf 9076798002144061472918) (lf 3547567) (lf 127005338443943)) (node (lf 132503030849705) (lf 9076870068535266394310) (lf 3506547) (lf 132503030849705)) (node (lf 4228309039) (lf 1007715) (lf 786467) (lf 4228309039))))) (node (node (node (node (lf 286739) (lf 12819325111) (lf 679987) (lf 1884323)) (node (lf 14429642899) (lf 14832738501) (lf 3252619) (lf 2031683)) (node (lf 6715398561535624495238) (lf 16711885013) (lf 3457353) (lf 6715398561535624495238)) (node (lf 3557187603) (lf 9076870067985174806694) (lf 3375485) (lf 3557187603))) (node (node (lf 4630683653) (lf 1859779) (lf 16577781943) (lf 117659019165736)) (node (lf 32437539397651) (lf 7583965263) (lf 3227925) (lf 14362173526)) (node (lf 1044931881915941000) (lf 68725987057693) (lf 3408215) (lf 1044931881915941000)) (node (lf 12617949362) (lf 1007723) (lf 1335312) (lf 12617949362))) (node (node (lf 1140924423) (lf 1630279) (lf 1135045110511911098) (lf 12080472116)) (node (lf 1351717) (lf 14295916691) (lf 3457321) (lf 16644866148)) (node (lf 11879686309) (lf 6376054863) (lf 3539297) (lf 11879686309)) (node (lf 1107986125593821334) (lf 132507057823949) (lf 11274616860) (lf 1107986125593821334))) (node (node (lf 29139004465171) (lf 180325276221448) (lf 1139548160517701820) (lf 138550679928886)) (node (lf 125905692565637) (lf 120960776315076) (lf 3473719) (lf 125905692565637)) (node (lf 16040583343) (lf 1603340847750594596) (lf 3342703) (lf 16040583343)) (node (lf 4094009373) (lf 1080995317913600174) (lf 12080930868) (lf 4094009373)))) (node (node (node (lf 1335429) (lf 21475344444) (lf 2023635) (lf 1925283)) (node (lf 12282159239) (lf 7449747535) (lf 3326211) (lf 117661971955796)) (node (lf 26940786663461) (lf 16846135515) (lf 3195211) (lf 26940786663461)) (node (lf 12550840499) (lf 136905372803303) (lf 3473789) (lf 12550840499))) (node (node (lf 1543577607) (lf 6778691653) (lf 140754200477912) (lf 15771959336)) (node (lf 33537051025429) (lf 7584096337) (lf 3293463) (lf 138552827412566)) (node (lf 1433773) (lf 68725718491165) (lf 3539287) (lf 1433773)) (node (lf 1499191) (lf 2056427) (lf 548880) (lf 1499191))) (node (node (lf 2751602697) (lf 12027664488512300269574) (lf 1711436586065690716) (lf 138550545711156)) (node (lf 55528088969221) (lf 1744981) (lf 3244331) (lf 16108011632)) (node (lf 15906349229) (lf 1585320401457348688) (lf 3375461) (lf 15906349229)) (node (lf 94905178124558541550665754) (lf 139104127590605) (lf 14227767324) (lf 94905178124558541550665754))) (node (node (lf 46731190509573) (lf 1794253) (lf 210014909087838) (lf 14362894422)) (node (lf 1368103) (lf 1540278906820018198) (lf 3350935) (lf 1368103)) (node (lf 3288703017) (lf 1062977070778040516) (lf 3457393) (lf 3288703017)) (node (lf 68723570810909) (lf 62129722499121) (lf 1597475) (lf 68723570810909)))) (node (node (node (lf 1597575) (lf 1597507) (lf 2056371) (lf 2031779)) (node (lf 14429642899) (lf 7449862223) (lf 3482023) (lf 14227955796)) (node (lf 1333091880732508168) (lf 53332555816989) (lf 3359055) (lf 1333091880732508168)) (node (lf 6863008549520194945170) (lf 132506789388457) (lf 3383707) (lf 6863008549520194945170))) (node (node (lf 4765048839) (lf 55531042021381) (lf 1024123) (lf 100067638165556)) (node (lf 303139) (lf 1728595) (lf 3309861) (lf 1925216)) (node (lf 1532079) (lf 138553297944780) (lf 3178845) (lf 1532079)) (node (lf 1396149973036711958) (lf 62129722662957) (lf 786448) (lf 1396149973036711958))) (node (node (lf 1216014783430647814) (lf 1035941177349128326) (lf 1711436585126035516) (lf 117659958689846)) (node (lf 88253503491431971867082756) (lf 1531274456545771540) (lf 3391797) (lf 16108052592)) (node (lf 7449468967) (lf 193520556802128) (lf 3506533) (lf 7449468967)) (node (lf 1548349) (lf 9298226494919463764140) (lf 1884188) (lf 1548349))) (node (node (lf 10182981046450943836164) (lf 1794243) (lf 141304224751857) (lf 15302418532)) (node (lf 10846928735012479320070) (lf 8191327264458147414166) (lf 3473729) (lf 10846928735012479320070)) (node (lf 7583703081) (lf 128108608413863) (lf 3359091) (lf 7583703081)) (node (lf 1564735) (lf 1657386792527724592) (lf 14228414548) (lf 1564735)))) (node (node (node (lf 1089541) (lf 811075) (lf 16712130791) (lf 100066832859176)) (node (lf 14429905047) (lf 14966972615) (lf 3178761) (lf 138552693194836)) (node (lf 128104447385737) (lf 53332555767885) (lf 3473749) (lf 128104447385737)) (node (lf 1387141674136125460) (lf 1117020816129425576) (lf 3506559) (lf 1387141674136125460))) (node (node (lf 13355835527) (lf 1026937276964839618) (lf 1007675) (lf 117659824472116)) (node (lf 1351843) (lf 6107619411) (lf 3326247) (lf 15436906596)) (node (lf 7315267629) (lf 53332690001999) (lf 3440993) (lf 7315267629)) (node (lf 105015642841255) (lf 110016382146554406048989228) (lf 2031632) (lf 105015642841255))) (node (node (lf 1812127763) (lf 5436383241) (lf 141304224522429) (lf 12214689846)) (node (lf 125906229469349) (lf 990910679573217476) (lf 3522869) (lf 16644964464)) (node (lf 12819243183) (lf 1876069) (lf 3342701) (lf 12819243183)) (node (lf 68723570860085) (lf 13503521126143666798638) (lf 16912449564) (lf 68723570860085))) (node (node (lf 1252030384766599174) (lf 6241755205) (lf 3162371) (lf 1925187)) (node (lf 127005875314855) (lf 9076798001593970114710) (lf 3227975) (lf 127005875314855)) (node (lf 132503030833321) (lf 9076870068535266394278) (lf 3252619) (lf 132503030833321)) (node (lf 516151) (lf 1007699) (lf 1335392) (lf 516151))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7060e084110391 0x7120e4c5810a7d 0x10dc23946e5831a 0x1ba615c82ec8dcf) (w 0x1bae22783ff05a5 0x125424b858d0a3e 0x8bc1b585530aaa 0xffc23944978766)) (q (w 0x1bbe2c585508ddb 0x1404378c5970a49 0x1bd62cb84e08de7 0x14f437bc58b0b11) (w 0x81407881b48df3 0x12d426780d9025a 0x11fc2428481090e 0x10641bf46fb8012))) (q (q (w 0x10040db46fd8822 0x166c27486ff88e6 0x14a429684950932 0x1c0e15c82d68e03) (w 0x72382c5970b29 0xbf2383c0830112 0x15aa17bc2f7081e 0xfc422782fd8dee)) (q (w 0x193c1e286428e13 0x102c230470b8c96 0x14942cb85188e1b 0xae417582d50e1f) (w 0x1c462c584f285ab 0x14ea389c5850a1d 0x1c5e2ca87158b2e 0x15dc204471986aa)))) (q (q (q (w 0x160426c4577893a 0x1c7637a84d48e37 0x146a38fc40306d1 0x1c8e29e87218b16) (w 0x150a38ac7150a49 0x1c9e27c87258a8a 0x1cae108872986aa 0x1472396c71109ad)) (q (w 0xffc237472f8b02 0x11ca399c2eb0e63 0x165c278473583fe 0x1ce6255807e8e6f) (w 0x69a39dc6f509e1 0x165c2b4473d8822 0x123624684ae8e7f 0x9a426885390a25))) (q (q (w 0x108c21744af825a 0x1d0e0c881a68e83 0xa5614a82990e65 0x134a14cc1d708c9) (w 0xb82269c12d0922 0x1bb417547338586 0x1d1e20283688e8b 0x84a3a4c18d034d)) (q (w 0x1d361aa874b8e4e 0x4e2258c4910961 0x162c26b474f828e 0x185c344801c8ea3) (w 0x14842a284dc8d13 0x1d5616c81a10ea7 0x15c428f47578306 0xda416c87598aaa))))) (q (q (q (q (w 0x1d7639183568eb7 0xb6a39bc7370b29 0x1514290475f8eba 0x2fc06081228ec3) (w 0x1d9621e84728ec7 0x1d9e207841b038d 0xb623b4c31308c9 0x1344096476b880e)) (q (w 0x1cfe39f859489a3 0x11c23b6c47507ea 0x1bb4176476f8e7e 0x17ec33787068ee3) (w 0x10a40e34707811a 0x1dce06080c30bd6 0x16323bac73b041d 0x16042c647778e36))) (q (q (w 0x1dde3bb84528ef3 0xf5e1eb83fb08f5 0x1a4a3bdc43708a5 0x7fc0da477d86e2) (w 0x7fc3ba81b48eff 0x1c4638885888eeb 0x162c2614781841e 0x5dc0ce811309ae)) (q (w 0x160427a44d7819a 0x111420e4783898a 0x1dde3bb819c888b 0x67a3c2c1ef064e) (w 0x1c4c2b04787880e 0x8042b0c3df04d2 0x166c29687448e27 0x139427484950932)))) (q (q (q (w 0x1d160ff8341036a 0x166c3c4c5810a51 0x101c39a82eb0f17 0x1d161a087450802) (w 0x14fc3c6c5810a09 0xd543c8c2650f1f 0x166c2c084e48f27 0x1e5623981b509cb)) (q (w 0x133c3cbc57f0909 0x5341ea47998012 0x49a3cdc36f06e6 0x1e761ea8149029a) (w 0x13123cfc1f30271 0x44c2b687a18b02 0xdcc1d880c707ee 0x7c43cf47a386de))) (q (q (w 0x14423d2c1a70f3f 0x1e5e13480090f2e 0x1e9e249858908a5 0xd5c3d4c6f908a5) (w 0x1eb60c1819c8f57 0x6a23d7c3fd06cd 0xd0417547b1831a 0x146c2c585028f67)) (q (w 0xf3e1e783708f6b 0xda23dbc1830369 0x1c5c23947b9819a 0x123e248848e8f77) (w 0x1544169840306c9 0x4e2248c4930a36 0x6a40d382070296 0x10722a8c18d0dca)))))) (q (q (q (q (q (w 0x8a41b747bd8326 0x1bc42c347bf85a6 0x1f0e2a2852c8f83 0x1f1e17587c589d2) (w 0x4e23e4c0cd0225 0x14ec1a847cb8326 0xbac292849d0f9b 0x1f3e19082b9093b)) (q (w 0xb5a3e8c1ff0f6d 0xd523e9c32300e2 0x1be41ab47d5855e 0xd44393820e8df3) (w 0x1f6615c82ea8faf 0x83a3c0c78108a5 0x1f760cf87db8e5a 0xd423efc2af06ad))) (q (q (w 0x5dc08b47a98f52 0x99428484990992 0x1f140dc47e1855e 0x14262a285088f8b) (w 0x3343be44c98992 0xbe23bec19d018e 0xad41aa47e38692 0x1f9e11782d28fcb)) (q (w 0xb5a3f4c72f0b19 0x1634290845307fe 0x136426e84950932 0x121c24280088933) (w 0x125428e82d6890b 0x67c2c68407090f 0x1eca26cc49908a6 0x137615c82d70e1e)))) (q (q (q (w 0x111228ec3410f9d 0x8bc32144458592 0x1f3e26985668e1f 0x113a3f5c22f0cb5) (w 0x1f2c0e247ed8502 0x9823f7c0c10202 0xd5c29f84950a0a 0x1fce0c681a48fe3)) (q (w 0x10720e4c1c90989 0x4e43f7819303aa 0x132a3fac1010182 0x126c27544cb8936) (w 0x1fde0c8801c89d7 0x9923fcc0fd0271 0x126c26f47fb855e 0x1e663cc812c89bf))) (q (q (w 0x67a3fec78f06ad 0x1ffe20084998932 0x4b2400c2af04c1 0xff41b244cf899e) (w 0x144628882689007 0x6b40d380dd0fed 0x1c4638884568fef 0x162416983ff08a5)) (q (w 0x15ba402c4930a36 0x201e2a0856f8ae2 0x1fc2404c35707ee 0x9823f8c2af045e) (w 0x1bbc281480b845e 0x203e0bb87c8901b 0x13ec1fb849b0ae9 0x20460a581a68937))))) (q (q (q (q (w 0xb62409c5710a0d 0xf441b848158f6a 0xdcc11482d8902f 0x206e20084729033) (w 0x11fe240847f0011 0x1206249851b05ad 0x131a249c4f30429 0xc8c1a844c78ae2)) (q (w 0x1f7e29e87de8a37 0x1dea40ec22905a5 0xd0424e45898b12 0x207e15c87b2893b) (w 0x1f3a410c22304a9 0x11cc0ad83df03f6 0xc4c170482388de 0x4e422c87bc904b))) (q (q (w 0x3f43cf87f68f7b 0x6343d248278182 0x1cd2414c0c1020e 0x125629484950b36) (w 0xf5a415c23d06e5 0x6b40c8801d01d2 0x1e021ebc42d034e 0xbe2416c43703fe)) (q (w 0x1004229482f8672 0x20ce38a83549063 0xd04313483585e2 0x7a42cf8822906f) (w 0xd442a187a90a8a 0x10c241cc341086e 0xddc20f883b860e 0x20fe3938356907b)))) (q (q (q (w 0x190c13082290f45 0x140430e880b02ee 0x149431b859701fe 0x192c3d982af0e8a) (w 0x193c31f84770572 0xde412380ef0c7a 0x107c2188305107a 0x13c2d647a386ee)) (q (w 0x1d14331861f0fc2 0x210e02785b49083 0x189c422c6ab0fc2 0x40423b83051082) (w 0x91c07788271052 0x10c4182825504ea 0x88c0218377083e 0x3bc3a28666904f))) (q (q (w 0x2141664829848e 0x7440e986e5083a 0x1ec40d3814b0272 0x1abc414818d0202) (w 0x9d413987a3104e 0x304218830504aa 0xddc0218223083e 0x107c216883d06f2)) (q (w 0xabc41947a386ee 0x19543318827903e 0xc8c26e48298682 0x209c318484180e2) (w 0x209e3128627106e 0x211e2a2855706d5 0x107c424c3050861 0x207a426c3771097))))))) (q (q (q (q (q (q (w 0x98428385710a56 0x1fd2427c22f0a0f 0x3ac00682cd0146 0x1e6c1b783730792) (w 0x213c36485070452 0xde411182470182 0x107c21887a30332 0x28e07f86af06ee)) (q (w 0x28c283c2b10b81 0x88c12a827304d6 0x1ef2051c84d0086 0x341b88817059a) (w 0x8fe11f8241005a 0x64c00682cd0839 0x11641e8813901d6 0x213a22cc36f06e6))) (q (q (w 0x1ef642085db055e 0x1b142dc804f0fc1 0x11dc41388450f7a 0x28c135823f08b2) (w 0x66408080ef048e 0x213412a82730182 0xddc1bc87a301fe 0x28e0218223083e)) (q (w 0x13142c0853f06a9 0x5dc1a086930f92 0x8fc34d8459055e 0x1a7c347862508ee) (w 0x95413582730146 0x88c06080ef109a 0x3fc08081990086 0x107c1bb83790f46)))) (q (q (q (w 0x28e1bb841f085a 0x28c13a884904a9 0x10c111841f1076 0x165c26040a386ee) (w 0x1d14414423f89c2 0x17421bcc24701de 0x60c3ba845983c6 0x20ec07783790cae)) (q (w 0xddc20f842d08ee 0xde642680a30f46 0x3bc3a288490d5d 0x107c1bb8667048e) (w 0x1f4a051c3790146 0xde615c83230eba 0x12660f780710931 0x672262c07109b1))) (q (q (w 0xecc22744e18fb6 0x17440f784c48e8b 0xddc20f8431060a 0xd04262c0a30642) (w 0x1f3a3aec0a3086e 0x56c20483df017a 0xfac0ef819b051e 0x11bc37383a1028a)) (q (w 0x15f42278453069e 0x15142c3853b0b36 0x14a429685970b02 0xae440f84dd0a4a) (w 0x1d742628321086e 0xfae0518437048e 0x131619381ef0f51 0xddc20f883b0b9e))))) (q (q (q (q (w 0xfac05184370146 0x149616182f889bb 0x14a634c86a9060e 0xd0441e88490d1d) (w 0xddc20f83eb09ba 0xac42a1835687d7 0x5d410a84f90a8a 0x14b60ba821489bb)) (q (w 0x18f405182470a39 0x18fc20f83771076 0x7d21f5c3eb109a 0xfa423d45438296) (w 0xc9c41c80a30892 0x95414580a30b9e 0x213434780430446 0xddc41d85f50d2e))) (q (q (w 0x5741eb475d883e 0x63400e810701c6 0x1fdc0d681a70322 0xac42da40e38182) (w 0x16242c5853d06ae 0x75c3ae851d0642 0x9d4135829d01c6 0x107c42683eb04aa)) (q (w 0xddc0218223048e 0x28e051844906f6 0xddc071c41f0859 0x22c0e240a38146) (w 0x9d621b873484ab 0xc1c215429d8682 0xfae20f842a87af 0xdcc2c4c28906e1)))) (q (q (q (w 0x1e8e16182e28ebb 0x153a24cc32d0931 0x10141b347bd8b2e 0x1dbe3b783f28f9f) (w 0x118c20b81470349 0xcb416b41478292 0x105e3de85948293 0x107c1c5835d0705)) (q (w 0x1ed63da82668b2b 0x11443bcc7790aa5 0x10c0e347bd86d6 0xa841f347db8082) (w 0x1fde1ae837e8feb 0xfd2413c5810ad9 0x16042a948298ad2 0x1d663ac83648aa7))) (q (q (w 0x20e615c870f05b1 0x11423b9c0930ee5 0x91c1c3483d8766 0xecc3de484187b2) (w 0x211c29047bd845e 0xdac3bc84548a43 0x15562b8855488ab 0x107c2b8c38b0861)) (q (w 0x21161c784328ef3 0x6a40d381d10a85 0xfdc41385048a87 0x141602782b304ce) (w 0x118a413c1010385 0x57c3a74847878a 0x113c17e83f682bf 0x1d3e20c81a485fb)))))) (q (q (q (q (q (w 0x22426c4190351 0x13c133448f891e 0x214608281c6909f 0x71a429c0e90351) (w 0x21560c686e502c6 0x1b9242bc73708e9 0x20440d44859884e 0x5dc0ba85bc9023)) (q (w 0x21760e9841c90b7 0x154227dc4fd09f5 0x5e4370455190aa 0xd741be485f8b82) (w 0x218e01582e290c3 0xb4a3dec4370f79 0x7ac2e545218a42 0x7ac2eb48658cce))) (q (q (w 0x13ec10948678da6 0x21ae11786c890d3 0x111a0cbc0c3032d 0x88c12b43af875e) (w 0xb3611282cc84af 0x90a120c2210481 0x88412242438442 0x41e0608106848b)) (q (w 0x422085c0c10215 0xeac1f341098182 0xf561d483d487cf 0x3aa076c0bf01d9) (w 0x108c37240eb817e 0x1b96211842c888f 0x57a436c3030f45 0xeac3fa415f817e)))) (q (q (q (w 0xf0e1d083c28feb 0xefa1e0c3a10781 0x2e407b43bf8742 0x3d605c80f481ef) (w 0x35a127c21b049d 0xe8c1ef40d7816e 0xd6e1d2835a87bf 0x95206cc0b701b1)) (q (w 0x7cc0a342558846 0x1fbe21387ee828f 0xa521d4c3a90f39 0x5e42824295868e) (w 0x141605b86fa82f3 0x22245c48b0011 0x122400444838906 0x4b6266812c8013))) (q (q (w 0x9a20e7c4ed039d 0x143c13444898a1a 0x13b62898268899b 0xa6a134c51504d1) (w 0x14c4185429b8a2e 0x143e29a830a8a1b 0xd6a185c5330615 0x15341ad45138a92)) (q (w 0xd6e2a5835a8a2b 0x102228bc5790811 0x15f420445318af6 0xa6e2cb829a8813) (w 0x73a286c5970a19 0x162c28b41cf8b16 0x14c62c085308a2f 0x128a287c5450a1d))))) (q (q (q (q (w 0x160c25444a389fa 0x4b62c1812c8953 0x120a244c5830911 0x161426644838b0a) (w 0x129e2bf84a6899b 0x13fa25dc57f0975 0x15fc28944fd8afe 0x262b2800889ff)) (q (w 0x12ca250c5390941 0x14e424544b38a72 0x13b629c84ec8917 0x7225fc4ef097d) (w 0x89400e427184e2 0x886110801c844b 0x72277c5ef0039 0x85c00e45138d02))) (q (q (w 0x88e111801c842f 0x72113c2270039 0x9dc00e426d84da 0x14ce311801c84ef) (w 0x7229ac6770039 0x1a3400e45398cd6 0x1526342801c8a8b 0x722a5c66f0039)) (q (w 0x19ec00e454d8ca6 0x15e6339801c8acb 0x722bdc63b0039 0x6c13c401d8b62) (w 0x15f62f982788037 0x9e2008c01104f1 0x183c2be4017802e 0x13be05a84ee84f3)))) (q (q (q (w 0x85a289c60d0a25 0x31411342178be2 0x145605e8514844f 0x13fa1adc0bd06b5) (w 0x178c29944ff817a 0x14d630185348a67 0x151229cc5f70a71 0x184c2a445458c36)) (q (w 0x152e2fd854a8a93 0x15922a6c5eb0a99 0x17fc2bc45658c0e 0x15ee2f3857a8af3) (w 0x70200ec5a70039 0x1d1c0ce457d8fde 0x6143cc457f819a 0xa40764187830e))) (q (q (w 0x15fa2c0c1a91022 0x1a222bfc7510dde 0x1b6c00880170036 0x23c04282208b07) (w 0x23c04286888b0b 0x165e3e7819c8b17 0x164c2c684df0aa6 0x169e06683b308a2)) (q (w 0x3fc2d8c4270705 0x17ae27581b68bc7 0xdc40c783c903e9 0x37c42681ad0352) (w 0x6440d445ef872e 0x92c24245f381be 0x183617682f10582 0x183e0c680dd0351)))))))) (q (q (q (q (q (q (q (w 0x188e0f281eb0b91 0xd9a31dc7010dd1 0x6741fe84db0aaa 0x194e1d980cd0b4e) (w 0x194a335c22905c9 0x1cd22d3c5a70802 0xabc1fb4653887e 0xecc10a84f70ade)) (q (w 0xaec3cb466f82ee 0xabc1334673857a 0x19ee3fe82668cef 0x100c0d680c706d1) (w 0x1a0639086ef05a6 0x1d44390876b033d 0x13663ff84d88d0b 0x1a362108301085d))) (q (q (w 0x69a37dc0ef0225 0xcf43b24747831e 0xaa415682688ecb 0xfd423683548553) (w 0x1e5e0bb82148ed7 0x1e661d083a307e5 0x1e7605c80b70225 0x1daa3e7c31504d1)) (q (w 0xf0a3b5c5470aea 0xd421e1c4ed0aba 0xc5419e87650e2e 0x1ff60c581b68fdf) (w 0x11923ffc33d06a1 0xc5c3ff486f8886 0x21c601682428fff 0x21ce1a583490b05)))) (q (q (q (w 0x21d608c836307ed 0xf6c21f831f095d 0x1d9423a8473069e 0x21e61d883f090ef) (w 0x2dc05e83670c01 0x13ac38286fe90f7 0xd9237fc5470a76 0x87c33a868b0766)) (q (w 0x114436e487d8432 0x113a43fc3a1074e 0xd2c17b4881874e 0x10ee21d84528697) (w 0x220e10e821905a5 0x9f4244855b0781 0xdaa09fc3a1027e 0x12c413443c1804e))) (q (q (w 0x221e1d28366910b 0x452440c3a11101 0x1242444c0b9016e 0x10ea445c3bb046a) (w 0x9c1b4443b83ba 0xf0606783c0911b 0x11ba447c2a50a21 0x11ca448c3a70746)) (q (w 0xd92449c1fb087e 0xec423048958506 0xd54147846e912f 0xe84443428f8686) (w 0x22664018450910f 0x14d244dc02d0441 0x2276008801b002e 0x226a44fc1f708e5))))) (q (q (q (q (w 0x158c1ef489b817e 0xe841d283648ac7 0x228e21f84709143 0xcde1718287066d) (w 0x2296276855d077d 0x1342453c56707bd 0xdfa454c16b02de 0x152a455c3e30202)) (q (w 0x1aa400d8011002e 0xd543c78266915b 0x13c438284728f1f 0x84c3c18116915f) (w 0x1e463c883568f07 0x12ba457c8af041d 0x1c1423a48939126 0x215e42b82129163))) (q (q (w 0x1342459c44308cd 0x74c3a348b5840a 0xb8c14382428e8f 0x22e600688b785c2) (w 0x32c0f483bd08a9 0x115638f82d2877b 0x90a38fc4370f51 0xb8c14388bb8022)) (q (w 0x7ac3c048bd85c2 0xcf42764781864e 0xcf428848bf8686 0x1c8416c48c18686) (w 0x22c6458853a9187 0x2316161830105c1 0x692463c72706a1 0x1242464c0c3017e)))) (q (q (q (w 0xd92465c3210766 0x1bd40db48cd8dde 0x1c4410a48cf89e2 0x41a1dcc1e90772) (w 0x1c461c1837d02ca 0xd44468c72305ad 0x2356165822491a7 0x235e1a8871708dd)) (q (w 0x209a46cc43708dd 0x11ec21748278412 0x2376190849691b7 0xa94130829106a9) (w 0x8b41dd83648523 0x2386441866891bf 0x238e26784bb01e9 0x239610d821904c1))) (q (q (w 0xb4a127c24f04c1 0x982473c5570ec2 0x50c06b48e9848e 0x1084182842e91d7) (w 0x23be158835491db 0x1dba478c5170b31 0x11823b7c3b3086e 0x109c42848f3878a)) (q (w 0x23d62b783f490a3 0x23de0e3803b0149 0x23e61a8871505d9 0x166247dc3b106c9) (w 0x10ba3d3c4370f4e 0xad440448fd88ee 0xa7c12b48ff82f6 0xb2c17d890185f2)))))) (q (q (q (q (q (w 0x201c1ab49038842 0xc4c47c490587ea 0xb41b680ec920f 0x1be637c84569213) (w 0x242e0d4881101d9 0xa4c1ee843f095d 0x1c14175847508e6 0x3941b8490d8de2)) (q (w 0xe3c216490f8792 0x8bc2904911883e 0xdf4051837e8a43 0x24561ae83709227) (w 0xdba48bc3950859 0xec448cc38b06ba 0x247616182fa9237 0xd4248bc477122d))) (q (q (w 0xd7448947bb8f76 0x10b248fc41f0716 0x11ba490c41f0716 0xa5414d492387b6) (w 0x1c1437883db0492 0xf143868916852b 0x1c3639f83f08537 0x992492c8111211)) (q (w 0x1d6416c49278a02 0x2e405d81b49253 0x24b61ae841c9257 0x7d22d3c1e50b4d) (w 0x1c84169492f829e 0x220e19088829263 0x6b40d381911135 0xd040ff87009267)))) (q (q (q (w 0x24d61c786788e03 0x1bc43d949378d06 0x24ee1ec891e9273 0x19e440584750cea) (w 0x146a49ec8130b3e 0x1d4c0cf451b8682 0x86410d8800927f 0x250606f81ac9003)) (q (w 0x67a4a1c8010d05 0x109417d494580e2 0x87c10c87b8928f 0x17ae2f5852e9293) (w 0x19b428c86f1103d 0x87410d830505a6 0xe544a1494b8432 0x204c2aa89490cea))) (q (q (w 0x86410e82d30a3e 0xbe414f82fa9287 0x108418082f8929b 0x15dc26a819e8603) (w 0x254619a88c4929f 0x254e170828705c5 0xda219bc33705c1 0x69a4aac4db0aaa)) (q (w 0x233c107495783ae 0x256e409880092b3 0x11c24aec1750425 0xe2c1f5495f83fe) (w 0xbd402082f887d7 0x2586210884885eb 0xdca4b1c3c506e1 0xf3e1e789658482))))) (q (q (q (q (w 0x259e0c181ff036d 0x19d4400880d0f71 0xe4c1c586830c42 0x25a610f8219071e) (w 0x25ae10e821b0f65 0x1a2c3d9878b0539 0x25b610e821b08ee 0xabc13089390a01)) (q (w 0x25be10c821d0436 0xdca4b8c1830a2d 0x24fc16c497386ba 0x5cc0bb88e2927f) (w 0x16002867d0bda 0xace0bd82b307e9 0xbd233ec14f07a9 0x107c33c42f58592))) (q (q (w 0x25d61c9843091c7 0xfd24bbc78d09e9 0xabc49e497982ee 0xbac334852b0f86) (w 0xd0410e821b060e 0x25ee0f2819c927b 0x6724adc95b0a55 0x1dfa4bec0c70ea2)) (q (w 0xfd4200816d000a 0x19440ff84711146 0x8641f68364800b 0xe4c424497f843e) (w 0x84a4c1c4211303 0x19d44bf84fb03fe 0x15cc00283d9123e 0x13ac28087050a12)))) (q (q (q (w 0x239428186ef0a16 0x194433882af0cf2 0x1c6638c8474800b 0x10c2472c005126d) (w 0x25fe47289378842 0x19444bf896d0cd9 0x10cc00286830ce2 0x25b421648e591ca)) (q (w 0x1434183050cda 0x24d432888e50ce2 0x1647180050d06 0x292328c3030e65) (w 0x143434733811a 0x1f8e16487e2800b 0xbe2471c0ef022d 0x108c21848e58592))) (q (q (w 0x23de04788f6926b 0x1a1c4b6c7790cf1 0x2616045800492ff 0x15f434181f71279) (w 0x10b4489814d07f2 0x24641b986710cda 0x25fc33f83050716 0xd740028427130a)) (q (w 0x19b44ad87b2829b 0x87410d83030ce2 0x5360a686868cff 0x19e249ec51d0d15) (w 0xc1c217414d829a 0x86c47e893c92b7 0x19e41c7883b0cd2 0x10b249ec0050846))))))) (q (q (q (q (q (q (w 0xc844a5497f88ee 0x19a449e897f0d16 0x108c33c838f1076 0x144b786830d0e) (w 0x238419185cc927b 0x95a470c6690e42 0xa7c1bb82578086 0x106c21882f905f6)) (q (w 0x24c21481c1038a 0x1a2a4a5c305000a 0xe744a188fd0642 0x2924a1c9690c42) (w 0x10a42188943023a 0x1a1c18280050126 0x47649e866d029a 0x46e002811b0f61))) (q (q (w 0x4243ed80b105ed 0x6fc18280930852 0x2384281410982c6 0x4241c786831002) (w 0x10c408e86390236 0x252c18280050852 0x24f433686870cd2 0x18e44b486788213)) (q (w 0x4240e3818d0862 0xc1400280930852 0x42649e866d0d0e 0x1a1c08dc3050f45) (w 0x19c4084893d0cda 0x47607f81c68213 0xcda015c02b0149 0xb1c17080650622)))) (q (q (q (w 0x8f40028217032a 0x7dc43440658212 0x18840e0850b02ee 0x114029803b04c6) (w 0x1410c821b014a 0xee33f844900ca 0x1a1a032c4231075 0xb1c4a9414d860e)) (q (w 0x19e40828243042e 0x19b20b1c109000a 0x10dc2bb41bf85f2 0x153c0b181c70302) (w 0xac343842310fa 0x1410f821d029a 0xee01d84490212 0x98c0a6c0450149))) (q (q (w 0x1a1c183857f0a06 0x20ea188c2190436 0x19fe34384230736 0x1a0c00283110c42) (w 0x19fc07643118076 0x6340d48811005a 0x42400283110c72 0xc461af803b0d06)) (q (w 0x18e2292c4290a49 0x75c00281e50e92 0xe5441d43118622 0xc4433a86870846) (w 0xee002803b0d06 0x65410b81050cf1 0xc1c00281090056 0xce41a081be842f))))) (q (q (q (q (w 0x16bc0bd82b50e56 0x78c10b81c103ee 0x106c0c686390b9a 0xc1c47e86830ce2) (w 0xec34580050846 0xc1c4b681628077 0x1a1c18381090056 0x58c01d81c682c7)) (q (w 0xee00286870846 0x108c41d83930cf1 0x16ba0b1c687000a 0x155c2848263009e) (w 0x18e40b186211292 0x226c11e86750f62 0xec04780850b0a 0x1410c85f10436))) (q (q (w 0x25b4122403b8212 0x25ac33841638056 0x1a0c1c7897e837f 0x19c444188010d16) (w 0x14211803b0cd2 0x14ac40985270e42 0x58a0dfc1bf0cf2 0x6fc3368093060a)) (q (w 0x1a1c002803b0212 0x4400d85388077 0x2352084c699002e 0x109417b82f904a6) (w 0x10a41ca884882c7 0x37c0c781a4837f 0x91621381c2842f 0x52c188c02d01d5)))) (q (q (q (w 0x16161b8814b86de 0x235a2d7c35d0bc5 0x123a2e6c321086e 0x20122f8c06b00e6) (w 0x61c0cf46218642 0x16be1c685ae830f 0x19d63bf823f0f39 0x19e60ff83410ee1)) (q (w 0x181233fc38b0c09 0x8bc1b44699883e 0x2dc05d897a9003 0x21f63e186e89093) (w 0xc842bb853b069d 0x17d415782b90682 0x2ec18283070bf2 0x1022441c437017a))) (q (q (w 0x2ec15c834110fa 0x2d42a8487d817a 0x170a46ac4230c16 0x2ec46a85e50f0a) (w 0xadc28b4785816e 0xd042fc842105f2 0x7fc27187950672 0x2e43c285e90efe)) (q (w 0x1e1621b80bd0176 0xc8415c85770f99 0xc1c2fc85f50682 0x2ec21b8785060a) (w 0xf6c4424785817a 0x11bc18f831500fe 0x14ec2cd834f0e6a 0x2ec2bb853110fa)))))) (q (q (q (q (q (w 0x17b405e80070006 0x1fe15c83410c12 0x96c2d788890bc1 0x91c3f382d30c02) (w 0xc7c26687388f9b 0x1ba42f486050f9a 0x1bc414a877f103e 0x14ec27584cb0e42)) (q (w 0x2ec05c85470a7a 0x18242f680070006 0x1fc21e82b90682 0xabc1a08355055e) (w 0xc1418385f90bea 0x1e1430c84770c22 0x1e0bb86748007 0x7dc2f484470bc9))) (q (q (w 0x854109877f03c6 0x2ec05c84fb09d6 0x1fc2a387d480ff 0x169203fc3410b86) (w 0x1fe03f85c382f6 0x4443c184cb0ed5 0x13ba088c0b70172 0xe4c02980551206)) (q (w 0x13bc08885e089df 0x108421885a5056a 0x44605285c3008a 0xc088807f0bf1) (w 0x1e1430c84770c22 0x1f0c33c40038bfa 0x6e427585a109d2 0x17e42fe80bb0172)))) (q (q (q (w 0x1e4045808d0bd2 0x5dc3ce40038006 0x1ea2088c4cb00ff 0x1e92277c32703d6) (w 0x63405a860b0412 0x169404584468b4b 0x170e18382e28b4b 0xadc114822f0bea)) (q (w 0x2ec377851706d2 0x15422f6c0bd016e 0x17d42fc887d00f2 0x2d4218883b060a) (w 0x186421b84230c16 0x236a05ac5fd0b4a 0x2d41c786111106 0x169430c85fd0c0a))) (q (q (w 0x2dc40040b58846 0x27c0e345a5817a 0x16962d286008c13 0x1fda305c427104d) (w 0x2d430a46758202 0x19e639882ec816b 0x1842398c41b0351 0x1a642164007800e)) (q (w 0x1e161c986048f07 0xe3c30247a58f06 0x5dc3eac6110f9b 0x178427384c70f3a) (w 0x1dfa3c1c7830f4a 0x1e0c3fbc0bb0172 0x17e23c1c0b50bd2 0x1e0c30a482791da))))) (q (q (q (q (w 0x1fe03f86108f07 0x21f60ff84e71255 0xfd40bb89810bc1 0x11d41a085f9055e) (w 0x15bc3bf84eb0b42 0x17f405d80b910fa 0x7fc23b8611083e 0x21f605a85e90f06)) (q (w 0x220e37a84f10425 0x7fc05d80b90efe 0x21ec1f680b50bd2 0x247c3c184770c22) (w 0xfb62fe887d07b2 0xfb42ac84eb1255 0x185405a85e903fe 0x11dc00343ed8c0a))) (q (q (w 0xfd2003c0bb0172 0xa241204783855e 0xe542f6860090fb 0x1084217843108f6) (w 0xc141f68619086e 0x2d42f4877f09c6 0x145a2f6c0b90176 0x221605e80bb0572)) (q (w 0xecc1b381110ab1 0xfb430c80bd016e 0x44633f86010faa 0x44608887850bc1) (w 0x20ec3eac4110351 0x10dc1a0846e9113 0x22142cc873491ab 0x2d42f484370682)))) (q (q (q (w 0x18642fe85ed0bf2 0x1a6441d40b587da 0x185408880b50bea 0x4461588356816b) (w 0xdfc1f6c2a11041 0x17943a888488bdb 0x203c30045f9816a 0x18141c583930bc2)) (q (w 0x179405c86991076 0x18542fc84c3016a 0xe3c41d48498bea 0x18443028885883e) (w 0x21262fa86151092 0x17e63fb85f909c5 0x17a4211867f0859 0x10b246bc6150bf2))) (q (q (w 0x180446e86110f9a 0x212405b85fd11ae 0x17e42f486150846 0x17e400186148bf3) (w 0x17f626f819c8bf3 0x153c302838b0b49 0x2f405d84350aee 0x1e74105819c8b4b)) (q (w 0x13ac26584df1256 0x1804423807e8417 0x75c23283130fce 0x1d4439084c7033a) (w 0x2ec3fb84e309ce 0x1fe05a85e5016e 0x10d428b84e30fa1 0x179405e80bb0172))))))))) (q (q (q (q (q (q (q (q (w 0x186415c807f016a 0x1e942f0407f8bf2 0x10b203fc61500fe 0x17a2302c4230f0a) (w 0x1e9630a807f0dca 0x118c1d8867f10f5 0x1d44377819d03ae 0x5dc2d2879d0986)) (q (w 0x17843d287cd0c22 0x2ec03f85e90c0a 0x2d42f282b9016e 0xc2fc86190c2a) (w 0x1a641eb407f8c2a 0x1696001807f0bea 0xc21746058f0a 0x108c03f85f5060e))) (q (q (w 0x169633f85a48c23 0x179405b80bb0415 0x178430885e9016a 0x1bd43e8420b8c0a) (w 0x118c0eb819d09aa 0x1c05d80b9082a 0x18442f486050bc2 0xd9c1d885f90c32)) (q (w 0x2dc05e820b0ab2 0x8a417180b50bca 0xc1c105855906d2 0x1fc2fa80bd016e) (w 0x1c2d28600800f 0x1fe21e8516800f 0x1eca003c0070c29 0x2d6147828d07fe)))) (q (q (q (w 0x209a05bc4270ce9 0x84a001c003000e 0xb412040078ed6 0xe00186148173) (w 0x13fa05dc21f06b5 0x87c28a40bd843e 0x87e16183008417 0x24b2180c41f1225)) (q (w 0x11dc14d435b883e 0x4fe1f7813e8537 0x240a1f7c3291115 0xe841e144ff8026) (w 0xee60b983b88787 0xe1214ac3470529 0x22e21c0c381081a 0xa9c14a4385858e))) (q (q (w 0x17c43e782d2852b 0xaac15280490ce6 0xc039826104c6 0xc5418f82688a2b) (w 0x73405e84ce8b4b 0x1b9c237814502b6 0x145c2cf8881089e 0x1ba429387c30dee)) (q (w 0xc15c818b00f6 0x56c0e684ce817b 0x113c373846f028a 0x1f0c37b859f1102) (w 0x92c03e82ef0a4e 0x1425284a708fe 0x22d2253c003035e 0x113c3738145039a))))) (q (q (q (q (w 0x1f0c37b859f1102 0x133a2f0c0030a4e 0x161c448844f028a 0x81428b85770b32) (w 0x179600181b1039a 0x9a403a80af0a1d 0x1bdc28b88810336 0x179423985990b3e)) (q (w 0x178417582490416 0x1f4242848b091e 0xc25381af000a 0xc2c05780aa894f) (w 0x156c1df83db09da 0x5140e68205025a 0x220422786e708de 0x178437b859f0966))) (q (q (w 0x1ba429387c30f12 0x6bc00280bd094e 0x8ac118822f0572 0x82c2bb40ab8006) (w 0x92c03d81b1091e 0x1c1417582ed0dce 0xc0d780050de2 0x114c05582d6815f)) (q (w 0x8c405785870a32 0xf7a055c2b9045e 0x134c2b3820b0766 0x73410281450812) (w 0x113c22982490362 0xbb4373846f1122 0x1bc4382859105d6 0x2ac16985190ec2)))) (q (q (q (w 0x682055c0030572 0x1ed416940af81aa 0x4b615c822f017b 0x25fa0d8c7530345) (w 0xa2423441cd8736 0xb8c49281a8840b 0xc1c217840f0822 0x102614380b88617)) (q (w 0xf1414d836f06e2 0xb642f885a4894f 0x1b92259c0030fce 0x25540d0450f8736) (w 0x114c3f481488ab7 0x90a0a4c401080e 0x1be21b6c02d06da 0x22722f0c2af0766))) (q (q (w 0x7cc23445e58d86 0x2b405945e9879a 0xca43f682d2815b 0x1d2059c6f70e42) (w 0x1d6001847f094a 0x1dd22fac7af1079 0xfd22fcc18303ca 0x248a300c15302ae)) (q (w 0x233c106460587fe 0x256a308c1ff0306 0xcc040461588f6 0xbda040c1b7036a) (w 0x58a01cc039007a 0xedc2574097812e 0xc1b483670502 0x10f41a2846e8503)))))) (q (q (q (q (q (w 0xd141a384ae8c33 0x13ec10646758006 0x9ec1a8467f8b26 0x11dc215469986aa) (w 0xc411442b8842 0x1dae00188768df3 0x2223fc00308fd 0xc24140098006)) (q (w 0x19ce00186728907 0x1212247c003091d 0xc24544858006 0x134600184d08917) (w 0x133a269c00309a5 0xc30644cf8006 0x1e1600188928c1b 0x22a2257c003095d))) (q (q (w 0xc486479d8006 0x61e00181868f4b 0x24d2001c0030be1 0xc0c35645f18732) (w 0xe6435f47b5860e 0x107c32e47cd8726 0x12bc11683648f9f 0x1fde182868e8fdb)) (q (w 0x143a411c3070d35 0x12f407a450f88ee 0x122c26848278916 0x1fde3da87f69093) (w 0x21de1cd83930d9d 0x9a243dc6fd038d 0x122c25b48818006 0xd1c23a40d981b2)))) (q (q (q (w 0x224e157876c9117 0x9a244ec34108e9 0xd414688a9891e 0xd3c013823500ba) (w 0xb5c16982eb0dd2 0x167c39087890e4a 0xd0415c85990b36 0x8540fc879c851b)) (q (w 0x92413048b5841e 0xa1c10248b9854a 0x233e06681a0840b 0x48609280290241) (w 0x14923fcc0c10ff1 0x9406c45258126 0x82a06cc19d033e 0x1ce246bc24b0006))) (q (q (w 0x17403a47398906 0x71407c87ca91c3 0x251207cc4230382 0x8ac45447cb83c6) (w 0x476213811c9207 0x208246ec0cd11b9 0x33408c490d807a 0x10dc1a080aa9227)) (q (w 0x1ec03e88a88157 0x244e02789129247 0xc461b8831106dd 0x2b2492c07b05d9) (w 0xfe0098041007e 0xbe2056c2471015 0x9406b492b8ece 0x5040a2836681af))))) (q (q (q (q (w 0x7640f084d28283 0x24b6396820c828b 0x113a49ec08b038d 0x1ce221cc4390632) (w 0xc1449a494380d6 0x252618086cc928b 0x25223dfc7210f7d 0xeae35b83ad0756)) (q (w 0xeb61578341069d 0x9861b2880d04c1 0xeac31783930d99 0xeac1c786cc8c5f) (w 0x231c10a46d78dae 0x231e0638118901b 0x131c26584f7000d 0x3bc4078648800f))) (q (q (w 0x198404581c1088e 0x1b5c31781f703fe 0x14a405682f68c93 0x1aa43c68305011a) (w 0x84c19c834109ea 0xe7420f86490e9a 0x1c1f4810d0d86 0x1b5c3178177055e)) (q (w 0xeac366838b0756 0xedc1da84ae800f 0xeae3f487e6815b 0x1c35b4529889e) (w 0x18be0eb820c800f 0x20f2324c0cd0339 0x8bc16c46618cfe 0xda447583648cff)))) (q (q (q (w 0x32c0b781188d53 0x33c11b83688d6f 0x133c0798484846f 0x1b360bb83f68d87) (w 0xd5a36bc1770419 0x7ec26847e9863e 0x5dc317483d8402 0x2ce15c80b28c5f)) (q (w 0x1eda003c0070db5 0x12b2087c20d021e 0x122a004c0810012 0x8c416d44ad81e6) (w 0x13b406584d08db7 0x8d444a82d291d7 0xbac14988d8846b 0xae433f4895868e))) (q (q (w 0x4640a980f691b3 0xdc08a40f7822a 0x54e1158268806f 0x2526134824b091d) (w 0x252e0f080d10345 0x255611882491151 0x22a24b4c1050705 0x25ae037831b0656)) (q (w 0x25b601080250231 0x25be1d383a50aed 0x25ee06481e10345 0x250e01d80731285) (w 0xa4c4c0c43d04d1 0x15da4c2c47508e6 0x8ac4aa88d7087a 0x15de03582b9045e))))))) (q (q (q (q (q (q (w 0xd439cc03b0e71 0x14dc124848891af 0x2ea13fc27f0662 0xc6428840bb89da) (w 0x17439c43318652 0x54e0a982d28913 0x83202bc15900ad 0x92c4aa41598366)) (q (w 0xc401b41b38456 0xcc0178114806f 0x98a017c03705de 0x15e201bc24b0092) (w 0x1a44b54537811e 0x25561c4836e8e73 0x3aa3fec07b0ff9 0xd744aa43d187a2))) (q (q (w 0x4e6003813892ab 0x15422bec0070af9 0x1c3cd4551800e 0x57e003815e8f37) (w 0x423cfc0070f3d 0x1c00b4011800e 0x6e003801a802f 0x22ea45ec0071179)) (q (w 0x1c07c48bb800e 0x1e00387f881f3 0x15ea29bc0850a6d 0x5c2b247f98022) (w 0x1fe24c3c0110036 0x6a23fcc01b002e 0xfda4c4c0c3017e 0x25ca4c5c173076e)))) (q (q (q (w 0x4f41064973871a 0x134206cc19d01b2 0xbba09ec1d903c2 0x1424c6c07d0496) (w 0x37c4b9498f82f6 0x5f40bf813892e7 0x82410381389323 0x784068819c8413)) (q (w 0xace1ec82b29327 0x178a4cac18d0239 0x3d24cbc11d0832 0x123c0a9415582aa) (w 0x54e03780690e72 0x240a0abc15701e9 0x12fc07a49038462 0x86610c890281eb))) (q (q (w 0x1fa25fc3dd08e1 0xff4239407f8416 0x266e1ee83f29333 0x1ac03984850661) (w 0x21224cec2d905a6 0x181a4cfc06b00e6 0x265a4d0c0c3023a 0x55c23a49978722)) (q (w 0x123c03f41578f6e 0x1fe118822f1206 0x19124d1c08b0aa1 0x17b41c149a581fe) (w 0xdfa4d3c3930bdb 0x201c1fa49a98fea 0x162c4ca86d0900f 0xc8c468460f8c1e))))) (q (q (q (q (w 0x265615c88d18a36 0x22c0e380c10aa1 0x26b621189ab831a 0x2434092460f8c1e) (w 0xa8409c817f121b 0x1bf42f181670fea 0x64c20c81c10726 0x19144d7c423038e)) (q (w 0x183c32685e705d2 0x183e30789a50116 0x38a3efc7210fbd 0x24ec32249a58726) (w 0xeac3bd49b188de 0x26d60f5832d1367 0xb624dbc3e306fd 0xa54390898d02a6))) (q (q (w 0xae427884f30de2 0x23e2108c1ff0422 0x177419182b90682 0x1f7e3ef87e69373) (w 0x1c8437782351309 0x1bc29e83fd091e 0xd04146849d08e6 0x7fc4ca851b0fde)) (q (w 0x1f411ac3230572 0xa362ee89b900f6 0x26e61a087010dd1 0x1994002828d0d75) (w 0x6f407a85a4851b 0x11d440d83db07ba 0x6f6307828c81eb 0x53c1b8838d0da1)))) (q (q (q (w 0x6a4426818f03ea 0x37c0d6844901be 0x249a0fac1bd0d8e 0xdc2146c2950492) (w 0x2072493c3c5072e 0xec429e83750e42 0x1b7c15a88ff06ae 0xc8c42689270b7e)) (q (w 0x4e21bac0df0bba 0xae41ba481d902e 0xa1c12043758d76 0x7d41ba86e2850f) (w 0x20720dec1bd0d8e 0x5743cf82170e9e 0x114a0fac123024e 0xae44da42178756))) (q (q (w 0xeae401874486eb 0x183c33383750b95 0x2ae19080aa86eb 0xae405589b50ba5) (w 0x15542c883aa8e8b 0x1f9c1d9851f0ec2 0xdd63a283748757 0x1f9c390853d0a35)) (q (w 0x1af42ef85918646 0xf521bac2b906ea 0x1d161b983710512 0x6a41b8818f125d) (w 0x37c1cc8941109a 0x1ac2401c65b0e9f 0xdc240ec74f0156 0x2074401487d90fa)))))) (q (q (q (q (q (w 0x200e30781bd06ea 0xdd4401874f0d91 0xc8c3ef4375837a 0xae436785d70e9f) (w 0x1d3c33147df8d66 0x1f7a401c5cb0cb2 0x269a40ec39b0726 0x23fe07e812300a6)) (q (w 0x104440e897f0fbe 0x6b442681a90f3e 0x1afa40ec2e91312 0x1e7c20887cd11fe) (w 0xba40d6884d0352 0x13ec2ba47cd8c06 0x1f3640e87cc91ff 0x20760b080530249))) (q (q (w 0x24be0e682b91005 0x1f7a473c8e706d1 0x1f7e0de8375039a 0x1bc414a898d12d5) (w 0x16c3ad83690a9e 0xba44d3857906b2 0x84202dc22f0572 0x16c029812502d2)) (q (w 0x16e11783930636 0x1c1423883d906fd 0x239c28c83fd06b2 0x7c4003805b0fce) (w 0x36c06382b903ae 0x73435c822f01ba 0x16e1c981ff0ba6 0x1c2bc881d0df9)))) (q (q (q (w 0x69c0c781910272 0x37406d80bf00b6 0x1c8c3f3405b8726 0xae42c885da8423) (w 0x1e942b5898a903b 0x23a24a0c54f0dde 0xd643d283830a02 0x25041b58369076e)) (q (w 0xae418f831503fe 0x23a61578341045e 0x1f9c391c7230759 0xae440e88e912d7) (w 0x36c06381f1000e 0xf94486838291d3 0xc0409c800702c2 0x23a40d38419031e))) (q (q (w 0x73406d80bf00b6 0x24bc3ef82e90726 0x6f41ba87cd000a 0x164435940078c1e) (w 0x6f420f82b90bae 0x26543594007800e 0x1c543d9405b8bae 0xf963628161875a)) (q (w 0x1c84481815305b5 0x23e429e87ef00f6 0x92c1a083ad03fe 0xae419183e50492) (w 0x1ac42ea81cd0d8a 0x54c20f86be82a7 0x183c00280070cb6 0xdc2003c375037a))))) (q (q (q (q (w 0x54e0d6884d08ba 0x7d606f876303e9 0x1540298227079d 0xe6406f85f303ea) (w 0xdd40de82cf000e 0x6f620f8974800f 0x10fc0c488f11145 0x8d403e88f886eb)) (q (w 0xd0415c832300d2 0x63c06d8138879f 0x1e921f2c1a7035a 0x2ac320445d907a) (w 0x193c003860f0c6e 0x1de43224591800e 0x1d663ac82d28e2b 0x3d23b1c8ff0425))) (q (q (w 0xabc0ff880b0496 0x191420f81cd0c96 0x1c84409859f0fce 0x149c29587c309d6) (w 0x43415c86e90a5e 0x16443078637000a 0x19041a086430c9a 0x843c740f5800e)) (q (w 0x34c1fe82808f9b 0x1e9439a812b0252 0x1f3441c85190e0a 0x1ec38785a5091e) (w 0xc544a080f500fa 0xc7c0ff8341055e 0x1c32186370c82 0x34e15c860f000a)))) (q (q (q (w 0x3d614a85011171 0x192c07a80d312d5 0xae4322841f039a 0x190c320864d0b22) (w 0xa1a069c0070e1e 0x1034493836f01c2 0x192c385829b122e 0x4ae1cc835f0892)) (q (w 0x7fc449817b0b55 0x18dc322891f07b2 0xd04167864d0256 0x24641ec88788257) (w 0x4ac06941cd923e 0x1c32085910c1e 0x34e11783aa800f 0x1e6a095c3810da1))) (q (q (w 0x1f5421642818482 0x1d62143c39901be 0x26344ce43ab845e 0x13a41a387210f86) (w 0x7fc0db863b09c6 0x264448645918306 0x265c0c986fd0542 0x1d5a307c0ff023a)) (q (w 0x9a4242800301aa 0x1c2e18c83290662 0x92413a878b0fb1 0x1f43858759868e) (w 0xae42c8470b80f6 0x8bc15c870a8b23 0x1e2e0b6899a8e17 0x19d4257824d05d5)))))))) (q (q (q (q (q (q (q (w 0x67c0c2878b030e 0x61e07f89ae830b 0xd1c1a280bb0a2d 0x164431d84e30456) (w 0x10dc0c182b9036e 0x137c06c40bb83fe 0xc6448140d989f6 0x148c2c9899d0ef6)) (q (w 0x1f403d875901b2 0x79415c81ff0176 0x1c6c2b640bb8306 0x164607f89a6849b) (w 0x3e233ac42306ba 0x1f0437440f98412 0x25f4093471b8ef6 0x18440db816909c6))) (q (q (w 0x15e40c181ff00aa 0x26cc32d41698cb2 0xc840f282b90156 0xc841a0871a8c23) (w 0x20c30881688e37 0x7941cd808b0112 0x11e423d8079000e 0x17fc0c386b28107)) (q (w 0x79438d808985d2 0x16344a1848682d3 0xae428e877b006a 0x224243c32103ca) (w 0x5a600381af02d2 0x145c0ce836108a1 0x85a28bc7510dee 0x145c27181b70e16)))) (q (q (q (w 0x1ac40c1843703fe 0xec0f282b90cb2 0x184630880068a2f 0x11e400381690a2e) (w 0x8bc49440838106 0x794243871a82d3 0x1c2e0388994890f 0xba404581870da5)) (q (w 0x1c2c2ef471b8c36 0x1e9635e80070f17 0x1d4c3e540838106 0x2223a9c1830fa6) (w 0x1f0623c80898116 0xea614480550751 0x1c3e081af090d 0xd7c08680ba8f83))) (q (q (w 0x140418659000e 0x57408547cd8f82 0xcc06c85a08217 0x17e44dc81ff053a) (w 0x79426c806b0306 0x43424380d98642 0x1f34003835f000a 0x1c6c041c0830f82)) (q (w 0x1d4c2ef447988f2 0x16622fcc2b9000e 0x199a38dc2291262 0x20c35e84790bf2) (w 0x11e61ed84ae8107 0x17e61948319095d 0x121a3e0c2291235 0x1b8c35d80070156))))) (q (q (q (q (w 0x26c21185908f9b 0x16461cc86e48137 0x34a3efc4870d65 0x1f7c00340d38642) (w 0x1f3404189a5035e 0xd7c28b80068107 0x145c1af86108a2f 0x43405d86588a2f)) (q (w 0xe6421640bb800a 0x43400280d88c23 0x145c05d8487000e 0x20e3d28083000e) (w 0x12ca05dc41f134d 0x84a06cc80b0496 0x205433b448782da 0x1c1425c81568a2f))) (q (q (w 0x135424186f50f4b 0x60c3ab81a10462 0x5ec10947cd83fe 0x126e24d820c8fbf) (w 0x168441384fb090d 0x121e0ff87350f2a 0x1e56271859902ad 0x209c2ce856f0c01)) (q (w 0x12e40ff87d102ae 0x263c1fb41578906 0x139c409856f04ce 0xb4c141827b02ae) (w 0x1c840c1807f04d2 0x1cc23f849f0006 0x9243e3815684f7 0x43415c827b054e)))) (q (q (q (w 0x7fc31d807b00fa 0x10f43ca800700e6 0x1cc24184870972 0x1f40038183021a) (w 0x9ee0ff863b00f6 0xbba243c8330dd1 0x1f2c16c82d704fe 0x13a43a887210f86)) (q (w 0x60c15c81b709c6 0x207c18f898484ff 0x1c843e185a105a6 0xae427184e909d6) (w 0x12e62f586e885df 0x13a615a87290fbd 0x35427584830f49 0xb643ab85230a32))) (q (q (w 0x1ec03e81ff0572 0x13940ab40d59372 0x169415483db1116 0x7fc003810d062a) (w 0x8bc06a4483891e 0xd140ff827e8bd7 0x60c0ff84b884ff 0x180638585dc8973)) (q (w 0x2243cac6bb000e 0x1c03885d28113 0x78c481893e8f4b 0x9fc03e807b0ba6) (w 0xd1c33882b90f4a 0x19640038183068a 0x9fe04184490112 0x240a13dc67104f5)))))) (q (q (q (q (q (w 0x1f6439a8249087a 0x24fc26a86f10e0a 0x9ec2e981e30f96 0x7fc31d807d00f6) (w 0x9fc04486590306 0x1c15c86710d72 0x226041879508ee 0x61c367427b8682)) (q (w 0x184c331808b04ff 0x61c2dd47a585d2 0xba43e1c08b1342 0x1e923e5c7950f8f) (w 0x1e96041879508ee 0x1bc429d87e50f95 0x22413d86e90f4a 0x1f2e00380710b96))) (q (q (w 0xba4309827f0cc5 0x1f0c29d87e484ff 0x250c01a82eb0de2 0x1f942d682b905d2) (w 0xd417586f10a76 0x11dc13f82b91286 0x9ec04480830f2a 0x9fe3e58079000e)) (q (w 0x1fac15781cd0cb9 0x1e543d287e50f8e 0x14ec295856f0112 0x1c8416c82290de2) (w 0xae413d86e90a4e 0x61c2eb41cd84fe 0x1c2c3ca82e91342 0x1f9213fc0070112)))) (q (q (q (w 0x16b615a817b100e 0x224003870b0b95 0x7360e6807904fe 0x1c0e6827b0971) (w 0x12e638585da84ff 0x1e5423b80070112 0x1fc17747a58106 0xabc146815709c6)) (q (w 0x14400181830572 0xec03d847f093e 0x9ec274827f00fa 0x4340e681ff0112) (w 0x1463d2800700e6 0x76401184eb0a09 0x24fc28b852303c2 0x1f340c182d901aa))) (q (q (w 0x9ec03d87a50112 0x73413f807d00a2 0xae408680070076 0x120c24084e280ff) (w 0x1fc06ac23102ae 0x22408682b9055e 0x1ec03e803b04f6 0x1e9400381cd04fe)) (q (w 0x16941a7405180a2 0x204c29e848f1172 0x145c28f87210046 0x1f415c82d90eae) (w 0x8e157848700f6 0x1443ca89a50d65 0x21dc372865c80ff 0x26942eb4089934a))))) (q (q (q (q (w 0x1c03880510f2a 0x1c8440980d882af 0x8bc15c85270a56 0x73627485ba81b3) (w 0x9ee002850f0d05 0x8c4117848f0415 0x22213fc93f129e 0x17aa044c79500a2)) (q (w 0x1034493428d8682 0xbbe4d286bf0c22 0x31c17789a50d9d 0x1f403d828d0f9a) (w 0x43415c80891372 0x9ec0ab8051000e 0x1fc1a080830f2a 0x13b409d845c8107))) (q (q (w 0x1e418f831501f2 0x36429e86e9075a 0xb6407a85190e42 0x19742c886bf045e) (w 0x1c01d89a50c0e 0xd040ab80510f2a 0xae4041807f055e 0x1f403d80d480a3)) (q (w 0xd0415789b90046 0x55c08682b900fe 0x6bc00280070106 0x31c40c402380a2) (w 0x1fe3e282ec80a3 0x20e066822f0ea9 0x22635989210d61 0x10f437881b30f65)))) (q (q (q (w 0x67c49f827f09aa 0x72408c40d58572 0x3d6108834e81b3 0xb5a07cc2b1109d) (w 0x1afa0abc2b90e46 0x1fea0e4c38f072a 0xae44b54211809e 0x9fe1f6871084f7)) (q (w 0x20c146c4050eb5 0x91c07785948107 0x1bc426382eb022a 0x20a177c4d509b6) (w 0x1b02041c0cd045e 0x1bcc3ec43ed82d2 0x3cc03f426384c6 0xc8c2ee407f80fa))) (q (q (w 0xdbc1e8837288bb 0x120629e834e87a3 0xf8c1f082790271 0x104c22084430602) (w 0x24e21e5c3cb079a 0x109c43d43cd848e 0x121e40d81a08907 0x1dd410787371035)) (q (w 0x1614423449f83fe 0x11dc1e2840b081a 0x1c14237440b872a 0x722282c3d90a32) (w 0x14822c2c2b90106 0x1c1444f4521819a 0xe3c38585d68b23 0xe3c32284770dca))))))) (q (q (q (q (q (q (w 0x14822f5c4770dca 0x11dc1d883cb0ed2 0x12cc0c1865e8797 0x1d8445c8037033a) (w 0x15642ab850309be 0x334117836b0afe 0x672308c0050572 0x169426f88e7080a)) (q (w 0xdc259848f0a46 0x15fc1d085031172 0xae4066822f0c22 0x12ce0358073000a) (w 0x10d43f385050601 0x11a423183130826 0x1be21e5c4770796 0x25bc28484351172))) (q (q (w 0x153c2ab84650e0a 0xae4290836b0626 0x119611780cd0682 0x197428c87050e69) (w 0x118c18984350fce 0x119623283b108d2 0x12cc0cd81e10796 0x11dc1f482b90106)) (q (w 0xf2e38585d50682 0x12cc0cd81e108c9 0x16140e483410572 0x11dc1f483cb071e) (w 0xae425980828337 0x1c8440985148797 0x9243d985270a56 0x35400182d10b4a)))) (q (q (q (w 0x60c03f89b900f6 0x38a06ac2b90682 0x75c1e586bf0392 0x17220cdc4770336) (w 0x26e403e807b046a 0x66c32386430c6e 0x38a0cdc5eb000a 0x1acc071c38f08ee)) (q (w 0x2e20cdc19b0393 0x104c1b78371040a 0xe541e28477108e 0x66c20589168173) (w 0x1b941c7862c8337 0x1d4c2e3420588ee 0x18a4102861f0572 0x1aea0cdc19b0c3a))) (q (q (w 0x66e0cd864d0c02 0xba102c3891229 0x8d600184cb0de2 0x221a1e5c2090af9) (w 0x1eda205c891082e 0x7f4078880f047e 0x13cc0ac86e8847f 0x135c26a87510de2)) (q (w 0x1fc245813d033a 0x60c06681770572 0x23d4295407f847e 0x169415482ed07b6) (w 0xec15c80031286 0xba0acc3150682 0xba154c4c30a4e 0x16842cd84cb0f12))))) (q (q (q (q (w 0x11bc1ee84788827 0x7840ec83fd0826 0xaa4377857f06d2 0xb4418f831502b2) (w 0x102c03f81770572 0x1ac01d8341019a 0x544257407f80e6 0xf0a154c28b02b3)) (q (w 0x9f64bc83f304fa 0x104e1ec891f0cb9 0x4f407888830fa1 0x105e0ff81770916) (w 0xa62232c00b04fd 0x25ec2574299886a 0x9f2234c4df052a 0x147c26f856f12f6))) (q (q (w 0x83213ec1770a46 0x148c13e84fb08da 0x1fc13d447982ee 0x15dc0c1894280ff) (w 0x1c8437882d30dd2 0x58429e853b0496 0xd0401d82b9075a 0xdc45c888082c3)) (q (w 0xb46168831f062a 0x240c0d980490ff5 0xb4c1a7833f0676 0x1c843c6872505a2) (w 0xae42b5856d0ae6 0x1ae20d9c06b055e 0x804234433b8972 0x1db42ba856903f6)))) (q (q (q (w 0xabc1a081770f06 0xf0c41e849a875b 0x22c1e5813b08d3 0x13b409e80d50cb6) (w 0x180c1d683dd07b6 0xabc0bb84490d82 0xec0ab831f062a 0x2242259c2b90106)) (q (w 0x1e0c1d685690e0a 0x12ca1d6c34102ee 0xc541d683d9123e 0x12ce01d8157063e) (w 0x1bea234c4ed08d1 0x82426d81c1098e 0x11a409d80c912f6 0x12cc303865d0116))) (q (q (w 0xf6c276813d01aa 0xc541d683a307ba 0xec1578157063e 0xae404181770892) (w 0x8ac30c84ae81ab 0x1a14382829512f6 0x15a40fd820109be 0xfd43b685750ad6)) (q (w 0xbbc0d1415782ee 0x8a412f8373018e 0x1862115c35d0716 0xb64342827d0b32) (w 0x11240ab82a70456 0x68a0abc2b90106 0xec406383f3049a 0xb64114891906e6)))))) (q (q (q (q (q (w 0x55c1a3834504fa 0x5dc22485d303c6 0xd741c586b50ce2 0xae404180d50d62) (w 0x1c84028811282af 0x14629785270996 0x8c44bd83c30309 0xb643a8856f0656)) (q (w 0x11e427984f70e06 0x11b42e981e3041a 0x3bc02882eb068a 0xf6c1be837f048e) (w 0xe2c1ae815707b2 0x19c40bb8449083e 0x20c06a86b10d6a 0x14606a86b30572))) (q (q (w 0x142c28080c90469 0xb441ed83c304d2 0x25e41fb831f062a 0x112415c81b302c2) (w 0x1fc157803b02ee 0x224439f879880ff 0x1fe0bb834100fe 0xa9c14a83db1051)) (q (w 0x97447185948107 0x15bc1758979048e 0x166c2ce84cb0f12 0x3260bb86190b42) (w 0x144038807f0ba5 0x1c2c2e340518676 0x20e2028c0510c52 0x20f43b5407f86be)))) (q (q (q (w 0x1e0c36683dd076e 0x13b4382856f0a7a 0xc5428c851f0e42 0x191c13d807f063e) (w 0xd040bb80830c72 0x16b42d5407f855e 0x1fc321891f07b2 0x1fe32586450682)) (q (w 0x25b406ac4c90ced 0xc8c2e440218042 0x92c244411384f6 0x1bc44b687b30dd2) (w 0x15d42b481ff0996 0x247c1ec87831126 0x5dc03f81130c86 0xae432586450682))) (q (q (w 0x2384265896c80ff 0x4b413387390a16 0x1fc3204113845e 0x1460cd80510c3a) (w 0x177203fc7290429 0x21a4291415783c6 0x45e024811682c3 0x60c0ff892d033d)) (q (w 0x66e1818524830b 0x22aa0cfc18d10a5 0x87433941a3884e 0x1d601d80748367) (w 0x2382115c4291255 0x23241f242318076 0x9364c48550846b 0x2b20a4c32d0291))))) (q (q (q (q (w 0xe5425340ad8742 0xa56101837484fb 0x2612153c3910c1d 0x224437c421b8436) (w 0x86e448821a85a3 0x9f648b840d04f9 0x234a177c2b911a5 0x16a18ac5cb0646)) (q (w 0x207435c405b81c6 0x1ae446885da863f 0xd0418a433b8572 0xc5615c89ad0cb2) (w 0xd1e2d2804d091d 0x9ee117827b0a2e 0x9ea18fc31f0d89 0x1d2c28d427b8572))) (q (q (w 0xe8c13d83758baa 0x26e4449807d00f6 0x5dc04181ff0682 0xeb602688a884f7) (w 0x9ec35881610cfd 0xec15c831f02ee 0x58618a805b03fe 0x9ee1a0893b1125)) (q (w 0x16841bf84cb0df5 0x324063873507b2 0x8a410c8373087a 0xd741c5841f0572) (w 0x1ec03e81770106 0xeb2064c1ff0c76 0xb54131832b0636 0x215c1ec837d048e)))) (q (q (w 0x18ec03e807b0192 0xd741c5841f03fe 0x862064c1770106 0x132c37887fd005e) (w 0xae42ba856909d6 0x1ff44c68218805f 0x46426086f50de2 0x31c01786cd04be)) (w 0x8a41b783730762 0x17c1770572 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1491011),(3,761166616981053492),(4,6287759922768338584462920419164164),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496784),(16,34155733378734739530358789),(17,92915846799445),(21,118760477474949),(23,21194327484257361262430242313145041232762279223337),(27,1477228511097069575),(28,999917878961578119),(29,67),(31,8191336262859966857351),(40,9335173996571569872981),(43,1216014784571498502),(45,9335174030101238685716),(50,136904768659639),(58,1918587496001439842308),(63,436900846270644272),(64,93702007797182400056147986),(65,62128246087728),(68,140754199281760),(75,69823657410009289765052548),(77,75264155684703895750516887),(81,1121523314164293729),(85,563003285574426679),(86,279807395833728110513388732462),(87,11363649242107861958661),(89,15385147574503235821645),(90,115465403821309382422569039),(91,8781695141208258961583),(92,9335174030110769184956),(93,75264155684703894810968198),(94,3394583760616229994504),(100,22747195278750032546705964065499088869995105722388),(105,4612194980717128228946),(106,1337631218246123528),(107,10773132750418941878293),(108,1589797059492610056),(113,139104932995303),(117,810742502202318980),(118,1026915284316102788),(122,30528956037008634526974032),(123,89471357580214822426968070),(124,1477234008655208465),(131,819750800968704134),(132,981901280825409620),(133,1035927981732978822),(135,792375319181330021054232731685),(136,193520556802065),(137,79327843560506539936118918958112477534475136740163590),(139,1333091880732508167),(141,136903627808964),(142,1040432131183288470),(144,1044931881915957381),(149,1117023565042466982),(150,3726656681889508229128),(156,102266259734690),(158,1819512527668027438),(159,37480722203630075017445425),(160,1603336999258267693),(162,1842030525804879918),(163,1153060604975915181),(164,4612068857384486019092),(165,584377824689863841435209760933),(166,14496743433),(169,9482765992151152500900),(170,1324092927747874822),(171,16643498037),(172,433311053604868139712348897324),(175,105015844151461),(176,626472923923203926743652311060),(177,69823657410009289765077124),(180,3984951637365402255380),(188,508966136084504593),(194,270246217769156628),(195,75264155630643656852258966),(203,837769598330101906),(205,122060220833975),(207,125906363785349),(209,8892375605650314944687),(216,1535760461839237140),(217,32039670540121858879045636),(222,136904701575337),(223,1121528813736091831),(224,104465886920854),(228,139104932995168),(230,1035890043212513342),(231,126035017979635242799349786),(250,9335097462316812542088),(258,1085497268072390820),(260,105015642783906),(261,27381235811),(264,12101573072442370629649),(267,37783433323425292444385340),(269,15054263590886797008958),(271,1121518367436087446),(272,887298196832829572),(273,896305396087570564),(274,950348591616016516),(275,124804368744580),(277,8191327264456335212694),(280,1918587497101152796676),(282,103366241140905),(283,13134536697925339521029),(287,4169419054460850004009),(288,116561924366468),(289,125358017388676),(290,1040435979809603750),(294,135252212621462),(295,99143944872889204607582214),(298,136901949841586),(299,126457663250599),(304,3984951637365066612804),(308,15053020595190753755202),(310,923326993851793540),(312,932334193106534532),(314,210015110283319),(315,986377388634980484),(316,119860593524899),(317,616563963479319867583623577648),(318,1139547611097506004),(319,4990064567963310287404147288637574),(320,623994323909329235074583462020),(323,1153058409173917865),(326,30528513261094473547677716),(327,1720568579890094159),(328,1585447395251576900),(330,495449840583925815),(332,1153060607592718397),(333,1139547611097506012),(334,1720443783642538039),(339,72846303991414398502846614),(340,512560070679870683213390626860),(345,202326179454993),(358,981902380739747986),(360,14093861973047596662828),(375,3579091739247999885332),(378,9076798003793396162695),(379,999917878962077846),(382,37783433377477284535599152),(384,9187550532977523703905),(389,9445854490153905987752),(392,71335183677961894102401192),(394,9187293748074371268628),(399,1080989262411391061),(408,119688268305299409180672066),(411,1135026967362052306),(413,1080925489059242004),(419,17614238568164229386743444048581828614),(421,972895730905170070),(429,9224493560170953719986),(438,128106796458149),(442,68912461503745603184082992),(444,3579060210201847570461),(448,1071984270166769830),(450,125358822826131),(468,76171182140357686848725125),(469,3984951637365872042066),(471,138555311210682),(476,68727060791341),(478,37783433323425291303231529),(479,13429734148748914294828),(480,13134568224769045602309),(485,1040432130780577942),(486,1860096054021251154),(487,2150185511194673953719777109450773),(488,626467786025566774630070681732),(490,1135039063399170220),(491,1153058410315186389),(495,1648379043718479918),(499,131957436039342),(501,1153058409308528856),(502,68912756696692826124730388),(503,1878069770868924493),(516,121510263562405),(517,58830650851364),(521,9187509973085032554550),(523,18777495539306447115631093946192543748),(533,9335174030110970544343),(540,1711436585126027349),(541,208915598639163),(546,9076816018191838306482),(547,1121500773102297238),(554,107606942186586264648056868),(556,117653516034101),(558,136345952165973),(562,4990064567963310287404147288637573),(575,1751936540138848260),(576,1873550777609060432),(577,8781695141205171814550),(578,1787965337157812228),(579,115463779390918944658587668),(580,243207025671061508),(581,1823994134176776196),(582,3318039),(583,1842008532686258180),(584,15385071001765033975876),(585,27917778992),(586,188574432215095),(587,4612194980716792684580),(588,562996686222671901),(589,4169450593402741030960),(590,436899747228958790),(591,51681073487910),(592,3318031),(593,3547409),(596,3186967),(598,122406174453919455710953476),(600,3350807),(605,3252519),(607,1720442135448633391),(610,4612235510914549719069),(611,3481897),(613,3547433),(614,14499618272979467206722),(615,1783483730447679532),(616,1819512527466643500),(617,1842030525603495980),(620,4612100396326377136148),(622,436899745416683537),(623,3547445),(624,279256165802983460),(626,3137847),(628,508960090515554321),(629,3547447),(630,14942340130748496445506),(631,563017030140936221),(637,3547457),(638,3252551),(639,9187514495383337353363),(643,138546787393617),(646,124826092304153396034289690),(647,1139547611097129129),(648,14610298737421724516418),(649,80273342496875),(653,1585320400987529245),(654,563003285574426694),(660,37783433354955438108090450),(662,175925887311889),(664,1896082519909613618),(665,756685010740740136),(666,1026900988382969956),(667,100615448461408),(668,954843394345042004),(673,138551284375730),(674,1134987379439861884),(676,1080944183911415920),(677,963850593599782998),(678,819735405523927094),(681,3449189),(682,3481957),(685,30528992813381748808515604),(688,277332120402534598015944507438),(689,1783487032539594798),(690,126453636186244),(695,3481969),(696,1121531562649493720),(700,80273342496864),(701,810728206269186100),(702,1040435979809554582),(703,15385039458423552778281),(704,1026920232789541001),(705,136354073264332),(708,8560320698774472663204),(709,136351724003460),(712,227061969928286),(714,1121523316177813670),(715,107605761626495690752827428),(722,123314344747336099095494722),(723,563012082606710825),(727,1040457421293019305),(728,8560329705973257527462),(737,136903493566660),(742,563010433071169621),(752,4612194980717128286268),(753,8560329705973257527465),(754,1026940575633997924),(756,9445872508950931742893),(758,74357498236005668575559814),(759,1135039612617924777),(760,1121522215793647785),(761,125906229469331),(762,940942028867029695485570416676),(764,2535563671855448907461402672087084),(766,1950091627557437476),(770,1720437186371412047),(772,1108003718115508390),(773,127005875388591),(774,119998505593084561080893444),(778,1135044011805769941),(784,15385147560759206117436),(785,12080619581),(791,1441255792191193129),(797,3468379745758382317590),(804,11363649245956354228265),(808,14765711573),(809,210013029621815),(816,37783433377473434231472176),(821,120960574963781),(823,4612194980717128024105),(826,75264155698214694632628358),(827,1477242806694608904),(828,14094852763866106617878),(829,436899746759081992),(830,1135039063399170237),(831,1531279404348096532),(832,126037453485803870320500804),(836,136349240836228),(838,140754200223957),(844,193520556818509),(852,881501563282706316697627066372),(859,1333121018059104264),(865,17613609726801645310645872814238875652),(870,1657386792527724585),(875,1441214007326769193),(877,1531274456545263621),(882,140754200363191),(883,210015110283326),(885,114860497212369227316109380),(886,210013029818430),(887,3416421),(888,3383639),(890,3383607),(891,3416445),(894,1071984270166614182),(895,1589822349669490710),(896,1544788004340949014),(897,1531274456680013844),(898,3383679),(899,10134519894),(900,37783433377478385121067088),(902,1724940787072729168),(903,1026919676791791668),(904,609136625549358428175966994566),(905,277332120402534598015944507455),(906,1121522215793623092),(907,3137889),(908,495449291633590334),(909,1724986965352947794),(910,2548021),(911,563003286044246076),(912,3416405),(914,3514721),(915,2892097),(916,176478126587984),(917,3579091732649252192304),(918,2629941),(919,3449173),(920,14161453220),(921,14497276040),(922,210014908956727),(924,262471398990104467994314973190),(925,2629943),(926,16577429685),(928,140754200232119),(929,12617949331),(930,76171182117838041390612644),(931,16845856949),(932,12617965749),(934,436900846270660656),(935,4169419077552741957661),(936,3416373),(938,25692699239112873404039188),(940,562997787882020919),(941,30528992889958886600376340),(942,1044961022799618212),(943,3579082728199984545812),(945,24763678768),(946,210013231210558),(947,116010759012502),(950,4169459608299785142320),(951,4612194985665198800944),(952,14094852755069543628822),(953,118209782243382),(954,32989040230438),(955,37783433282875301464260644),(956,136904701681880),(957,208915598639164),(958,51180065060858213260039120084116324393),(959,170427993702438),(960,563017030140674077),(961,1657386792662081584),(962,7748142940296344128765738736795692),(963,1387154318989631508),(964,3449175),(965,9297717512835561070645),(966,3449161),(967,436900846270709768),(968,436899746759098376),(969,436900846270726152),(970,1116985623434682453),(971,175929444237353),(973,76171182117838041390874820),(974,1819512527466668073),(975,1139514621721690274),(976,3449129),(977,118761685950660),(979,210564866080828),(980,4612235510914550038588),(981,4612235510914415722556),(982,1387141674270367780),(983,1603349094557589540),(984,12282405028),(985,1540284404713799750),(986,14564368470),(988,13134536697924198768681),(989,549492487162134590),(990,4612194980716322717732),(991,1032513327947685111154065711186),(992,1121523316177084485),(996,10920927384338698674214),(999,136905775038518),(1000,170427993727014),(1001,12544222866021097578525),(1002,16577372324),(1003,436900847075967036),(1004,1540282755446382662),(1005,1107994922022486151),(1006,279256165802983444),(1007,175929444253713),(1008,4169401048307872350216),(1009,1108005919353659542),(1011,1531279404817883218),(1012,1585320400853270605),(1013,1026920776303419446),(1014,484580037223544979833145699940831188074540),(1015,53332421550142),(1016,4169419077553211744326),(1017,103366375415972),(1018,131957435981998),(1019,136903760986196),(1020,981897982156111924),(1022,1396163717401862163),(1023,193520556793885),(1024,1603336999258464292),(1025,8855256866043808333878),(1026,15385147558010427047996),(1027,1589832798251384880),(1028,4169450602750603296816),(1029,1477236208819634246),(1030,436900847075950640),(1031,10920981453922841731110),(1032,12148162733),(1033,3481929),(1035,9335097462319832473764),(1039,1540284404713824326),(1040,117661570228358),(1041,1121528263174127700),(1042,118761551708253),(1045,8560320698775009263749),(1046,68725651243063),(1047,9076770979996205498463),(1048,1711436584052031539),(1050,3579091736498750930966),(1051,963862685744357416),(1053,136905708339413),(1055,176478126571600),(1056,9076838540034976899143),(1057,117653515870217),(1058,1153058409979633880),(1060,262463237744553761983627837444),(1061,136904768807127),(1062,15235195044),(1064,1040432131183132807),(1066,1107986125795221654),(1067,60479448268848),(1068,1040435979809628310),(1069,16106528809),(1070,9076816013242291151026),(1071,1135039055814598697),(1072,9076870068535266418886),(1073,972894631594369157),(1074,138550679412790),(1075,16913317949),(1077,1135032458745126981),(1078,14430150852),(1079,1153060607593251003),(1080,125358017388709),(1081,136354408882380),(1082,7464659628802952667877398832029704),(1086,70126147164364328347664516),(1087,208924121587772),(1089,20871364656),(1090,136905372786901),(1092,1121523864859746468),(1094,13134536697922051022853),(1095,119687567288490562035482690),(1096,25636462686),(1098,14094852772111974023247),(1099,1153060609606778989),(1100,114861087508179586625601596),(1101,108312969494662),(1102,1720435537305329726),(1104,195720251220036),(1106,2271899778577775274351287710793772),(1107,1837530228068040750),(1108,262470492037476332790507159556),(1110,981902380337037398),(1111,67076518035516),(1112,194071185047614),(1113,1139540462862303419),(1114,14906410421716219519017),(1115,1026939476592181380),(1117,1026940575633998021),(1118,8412697201091874013390),(1119,14942340134597927993410),(1120,14610298741271156064322),(1121,1878047779361161236),(1122,136903963369685),(1123,1333156202632519688),(1125,126035128889805808591347780),(1126,1878060425020194884),(1127,11363649242107862130708),(1130,1720443784515035223),(1131,319785261900906500),(1132,1531279404482338836),(1133,1135044011805769944),(1134,37783101282034714451288105),(1135,1603350193599430733),(1138,9076798003793396162710),(1141,17614319690372888063741565640026431525),(1142,17181909207),(1143,193520556818449),(1145,9445872513900143747292),(1147,1108004267871322247),(1148,3579091739247999860758),(1149,1603411766250586180),(1150,1139547611433148632),(1152,609136020532996765652402487430),(1154,4169459609949858037808),(1155,8153897781426362400790),(1156,1049447026616762533),(1157,1026920232789540996),(1159,8892375604550803300525),(1160,140754200436967),(1161,10920927384338698674193),(1164,1121526065091354820),(1166,9076770979996407218326),(1167,1121527164602982497),(1168,140754200355045),(1169,2150158273491163044391432973639684),(1170,12617996332616565317651),(1174,169878707732528),(1177,108314513285254),(1178,136904768684215),(1179,136904768684247),(1182,135252212596902),(1186,136904768676023),(1187,8523368657784919343254),(1188,2150158273491163044394182490865668),(1189,1387164214124453908),(1190,9076770979996205965462),(1192,1139547609352544461),(1193,118761551708365),(1194,1085497268072390852),(1195,12148162621),(1196,279256165937201174),(1197,140754200477909),(1198,175926021529617),(1199,210014909087799),(1200,16712007895),(1201,9335137996365948010660),(1202,70126147164364328817426564),(1203,170427993726998),(1204,74357498236005667501957255),(1206,1333091880732368901),(1208,15385134050509878386741),(1209,1040457421158785193),(1211,2695489),(1216,15053097165180512075842),(1217,136904701567145),(1219,126458468614348),(1220,1482915),(1222,1540278906819895303),(1225,1387164214124494893),(1226,436896998315237396),(1228,210013365452862),(1231,2150145887743171664255145149112326),(1232,100616656674966),(1233,135252212621474),(1234,140754200354985),(1236,609139043437913678974176051366),(1237,16510279861),(1238,16711606453),(1239,616563962926232836933973983382),(1240,945861454095721041457677320244),(1243,74357830281905344559308966),(1244,436896998315450390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2651218,get4 s2651218 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2651218 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc10988c309e5 0x1ad42e980c9068a 0xcec0bb808304f6 0xae40b0838b06ba) (w 0xc5402d81ff0076 0x7fc1a081cc805f 0xbc35980c98d9e 0x16a2017c31500b6)) (q (w 0x38c318805b89d2 0x7fc01786290682 0x144017862d062a 0xe841d283ec805f) (w 0x228401141618046 0x8bc33f851f0aaa 0x23c33a41cd8572 0x1b040114219830e))) (q (q (w 0xae41cc816084bf 0x19d400a821882c3 0x197c0b486c10d96 0xba401183a1074a) (w 0x166444841698572 0x191c35a89710682 0xae401183a7074a 0xa1a0b4c02f02d2)) (q (w 0x97a10cc0df02a6 0x5a40b08219039a 0x26542ee402f805e 0xbe01786bb005e) (w 0x121a0b0c60b0da1 0x130c26087050ea2 0x108c4d5805082d3 0x8662bf84c2839b)))) (q (q (q (w 0x8fc40784ad0279 0x175c1e786be84bf 0x38c01d865d0d96 0x196a131c2cf04fa) (w 0x8c2143c2b91006 0xae43a78113009a 0xdd40bb82af0076 0x5dc3b680830746)) (q (w 0x1f40cc831f055e 0xa1c1a081ff0c76 0x1d3c2e3411384c6 0xae408986310c56) (w 0x146c2e5411384c6 0x5dc3c185730e4a 0x168a143c6630826 0x1c944ae82d58a36))) (q (q (w 0x11d42d0859f09f6 0x7fc064891f07b2 0x16a143c341050e 0xa1c318861f03fe) (w 0x16e1a082630226 0x1c844c687390fcd 0x84c27884f30de2 0xec15c86b10ba6)) (q (w 0x13c2db41138d6a 0x2240a980c70232 0x1e84359835f0716 0x20c089821309ea) (w 0x7fc0e486b902ee 0x73402d86290cb2 0x23e2028c02f00a2 0x1a4191849d11ae))))) (q (q (q (q (w 0xae40d785dd00de 0x84a02dc341005e 0x1f5c27d81db0f3a 0x146c191848b0a8e) (w 0x1742ee834100de 0xbc03e86d90d0e 0xd0433281ff0c76 0x14431986bb00b6)) (q (w 0x14606a8118805f 0x16e15a883f0fbd 0x1bbc382899906d1 0x29206ac4c30982) (w 0x2b41b241138b02 0x72623b884482a7 0xbc4d286cb0045 0xabc3868890839b))) (q (q (w 0xe8c35a86d50682 0x11dc01780230742 0x5b426941cd839a 0x1e54017416d82e6) (w 0x902017c1cd0db2 0x52c1024173850a 0x21bc09c414b86ba 0xa3c38941cd8f3e)) (q (w 0x1a6444886ed08de 0x8741ff85470b42 0x98e4038354843b 0xf2c06180c1038d) (w 0x26844d740c3884e 0xcd42c1428581fe 0x79c26842878666 0x1064122428f83b6)))) (q (q (q (w 0x91c1ec81f7070e 0xbb417886790dda 0x91621386f10e0a 0x165a18ac2af0d99) (w 0x6c110431b819a 0x8f411c8279002e 0x994116894884f3 0xa4c2b1426584ce)) (q (w 0xa4e17886790c1a 0x19e4176815b0dd9 0x33435842938526 0x1dc218fc38b0232) (w 0x7fc4b3870109ca 0x1c14149432b8682 0xcd43fc42938de2 0x129403b433b8666))) (q (q (w 0x249203bc03b08fe 0x1ffc44743758582 0x1f821d2c69906aa 0x92c02482f10066) (w 0x86013802085e3 0x1f402e84170e55 0x5dc0ff832b0042 0x8615783410076)) (q (w 0xe9e157817700fd 0xbaa08ec08b0239 0x5ec2d443ad9082 0x12424543c382ee) (w 0x1bb41d684748797 0xf3e0f185d2875b 0x229a1f2c66b0afd 0x53418f43ed89a6)))))) (q (q (q (q (q (w 0x85427a87a10116 0x5dc03285d303c6 0x72435c81bd0c52 0xacc1bf414d860e) (w 0x1924358835d0716 0x174c07781e30b6e 0x1bd43a8856f0fa2 0x84c27884f309ee)) (q (w 0x53432c818303fe 0x1ae40de862902ee 0xc1c20f81c90c82 0x24b4324414d8d76) (w 0xc7e0c186488567 0x52a185c30b0865 0x1f3a0a5c3c50712 0xb741b743f38846))) (q (q (w 0x9e422088f287eb 0x247c48c83e105ba 0xc2a16ec1c9078a 0x8cc1b4430b860e) (w 0xc1c3a04369819e 0x104e1838432881b 0x902219c5e90399 0x175a1e8c3d104d6)) (q (w 0x11a6316864903c6 0x73445a8151051d 0xc4c18b84ed0bd2 0xd541a88699054a) (w 0xa3e14788b4839b 0x11b6155832506ad 0x7f423cc16b0425 0x4fc08c428f851e)))) (q (q (q (w 0x33c026836b04ce 0x13b411680370916 0xdae1008478827f 0xf9418d8415112d) (w 0x8cc33b431b8dde 0x2d41aa43e5809a 0x268a05ac7050de2 0xa941aa4415884e)) (q (w 0x11bc0ad83de88f3 0x1014446848887bf 0xd44c9894b01a2 0x10f417682eb05a2) (w 0x1c143b840d1857e 0x78c27042bf8de2 0x11be20986d085d7 0x61408c804d082d))) (q (q (w 0x5dc0b4807d00f6 0x3340ff832b0042 0x1b2c35f86cf0682 0x18b4322803b0d66) (w 0x8623786d108ee 0x8436880650cb9 0x15543d787348043 0x11a426a84db0e0a)) (q (w 0x5a606681830762 0x118c18981d70fad 0x78c2fe418588c2 0x10d439a85d70b42) (w 0x7fc1a08169030a 0x1acc0c186bf019a 0xe7423b86450c5a 0x1d0432e8021073e))))) (q (q (q (q (w 0xe7c1ce8477060e 0x5a618580218042 0x103c39e845f05c1 0x1b420c2c3070862) (w 0xe740c2416982d2 0x84368816908ee 0x13c06c83548043 0x7fc0ab84e081b3)) (q (w 0x137c18d41578306 0xc6e2a3853d02d3 0x92c12c821901ed 0x5a429340f7819a) (w 0x17f410e41698a5e 0x97407b4219880e 0x12ec0b482190f66 0xc6c3ff8355074a))) (q (q (w 0x3de0f18341019a 0x1c1411680d10f09 0x137c377857f0de2 0x5bc2a3853d0a76) (w 0x20341a8828b02d6 0x78c07b8313050e 0x17741a086d90d0e 0x1934066815707d2)) (q (w 0x1cd2068c6330d8e 0x13ec382820f0532 0x3de0ff85470a76 0x1ecc3c2825d0d6d) (w 0xa9437887050f42 0x13c427a84fb043a 0x7343ff83550d32 0xfa4219815101ee)))) (q (q (q (w 0x1d9409f40f78682 0x1c143c6807b051e 0x1bfc27d84cb0dde 0x151c29e853b0a7e) (w 0xc4c14383510516 0x1a1c22481ff01ee 0xd042ee86170db2 0x109c30b89a281ef)) (q (w 0x18cc36380f70cca 0x1432068c02101a2 0x2b416080a9062e 0xf94366848508d6) (w 0x15bc267821305e2 0x76c27d86f10f1a 0x14fc2a083dd03ce 0x98c1d385470a76))) (q (q (w 0x20c1a082af06aa 0x1a1c2ee80a982ee 0x34436f86c70db2 0x34623e86330d76) (w 0x3660ba82b101b1 0xdac168843d0f09 0x8b412484fb0e0a 0x1e4c06585470a76)) (q (w 0x13c06c83550f1e 0x18cc2df83410562 0x3de34386d90d8e 0x185c0ff84150cc9) (w 0x3441f480f6827f 0xe3c1eb40d18d76 0x84068841f08ee 0x5dc43a867681ef))))))) (q (q (q (q (q (q (w 0x15bc40984c7055e 0x34420f895a82af 0x1cb432441698042 0x17220e6c1e3042a) (w 0x78c1d342198152 0x21c212cc5d5043b 0x69c20d82e312a6 0x6a212ec307035a)) (q (w 0xb84173841b1212 0xc1c12e81f308be 0x107c41d814d03e7 0x8606881690042) (w 0x6120a6c57f0925 0x2a42d1418583e6 0xec066840b01b2 0x7ce1a082590682))) (q (q (w 0x33406cc0d90b79 0x7ce1a081f30d8a 0x190c32382190c95 0x8520f9c03b03e6) (w 0xd542a384fb0786 0xabc174883703c6 0x7cc30e85c70c62 0x5a407b8021030a)) (q (w 0x8bc465402181a2 0x156c203875a81a3 0x218207bc0cd045e 0x1e1c16b416987c2) (w 0x7ce23b82dc830b 0x1da10cc0f10d85 0x12142888331063a 0x5dc0e640778076)))) (q (q (q (w 0x97619385e084b3 0xdfc1be8043020d 0x18f4017863e8087 0x22b40178108820f) (w 0xd0c1ed84748213 0x7fc21b866084c7 0x195c0178654850f 0xb0604588588533)) (q (w 0xdca16bc0930499 0x1e3410842dd8716 0x8540f185ce8423 0x11408c84c709ee) (w 0x2a42e742f1814a 0x1a5c33482f10fee 0x1a4c3488177019a 0x18f41c986250716))) (q (q (w 0x22c1c7869b135a 0x15f40b384828153 0x18f2178c12f0202 0x18942e789ad043a) (w 0x17dc1748341030e 0x2514347421d8116 0x87634880a9043a 0x173a18dc0a91269)) (q (w 0x10dc0e281f70f02 0x1a6c34880e30d3e 0x1df20e2c423043a 0xfe446a85a109be) (w 0x60420c830107b2 0x108c0f2842d038a 0x18f4071869f0152 0x18943fb8691135a))))) (q (q (q (q (w 0x17dc10e869b054e 0x1a54045831b060a 0x7160f2820c8153 0x486090817f0411) (w 0x82606080c50705 0x169c301838b0e89 0x31405f81310892 0x1dcc2a641318c26)) (q (w 0x87600a800f0032 0xe3c1c981310a65 0x5400780190c0e 0xa9c4c485e6854f) (w 0x1de42b242a792c2 0xc6e00a800f0032 0x14cc0bb81cd0b89 0xc6c29a86070726))) (q (q (w 0x108447e84310c26 0x26242bd8183060a 0x87400c800f002a 0x20820e6c2a70c36) (w 0xe3c1c1837f07c2 0x3140608607083e 0x87600a8617039a 0x31406080150175)) (q (w 0xe2c4d485948177 0x186c01785390042 0x107c05d85330262 0x26242bd821d0c0e) (w 0x30430b81cd0bf6 0x3c00c8135018a 0xf1410240bb802a 0x30400a85ec8263)))) (q (q (q (w 0x1240d94015818a 0xb9c1898456826b 0x90a0e6c22906c6 0x1cc004421d92a6) (w 0x1d72004c18300d6 0x1e0a062c0c5017e 0x34424042438ec6 0x1a22068c2af0642)) (q (w 0x89411182fb060a 0x108434442a78176 0xa9e1748707054e 0xe0c1be816507cd) (w 0x1c2e1853882cb 0x88411281990a26 0x9b413882a7115a 0x170a003c0bb04ee))) (q (q (w 0x66605d82250442 0xec41d989190bc9 0x10743a383ae8637 0x8941138423031a) (w 0x9dc15381990212 0x89605d827104da 0x14d411781790039 0x89c20f87110716)) (q (w 0x1c29982250446 0x88408485450636 0x9c415381990a72 0x159405d827704da) (w 0x169c0118532800f 0x22b401785450a26 0x9dc1368271054e 0x76003857b0176)))))) (q (q (q (q (q (w 0x742f2838b0f35 0x88411383e90aca 0x9c415388ad005e 0x7605d827704da) (w 0x42620f83931075 0x5e600e85390aca 0x14d401085a70a89 0x159420f81650716)) (q (w 0x15ec111822707d2 0x14cc00e8539000e 0x9c415388ad02f2 0x1a2405d827704da) (w 0xffc1fe83aa800f 0x1542a5401d889e 0xdb4171417980a6 0x8960d6819992a6))) (q (q (w 0x1d4437b88310c91 0x1c843778454844f 0xc1c10e85c284db 0x9de1fc8918843b) (w 0x5a218dc48b051d 0xb4173416984a2 0xc761e3836e805b 0x90a198c1e509c1)) (q (w 0x5dc0e2424382ee 0xcfc1528834838b 0xc3414f8278867f 0x1094161816305f6) (w 0xb761ae82dc86c7 0x1dc13a829708e1 0x9403380330e0a 0x1f744ac832f09e2)))) (q (q (q (w 0x1dd4416820f0662 0x7ac0ff84370306 0x19e04382fa804b 0x9d203bc3410e3d) (w 0x1c42197c6230f4e 0x13c09643319042 0xdb61c78644825b 0xf6c0ee81e90bf1)) (q (w 0x7fc0bb876f050e 0xe96027867a873f 0x1c242b583fd1199 0x1f9a1d5c3b307e2) (w 0x42432243f1880e 0x102e32782e9020e 0x105620f838b1075 0x41c20580210c8a))) (q (q (w 0x23b2083c64f05d2 0x1fd4241440b88ee 0x191220bc2f305e2 0x10b6083863f1306) (w 0x10ce083808d0c7d 0x10cc4a6833b1189 0x108432783050586 0x19da19dc1070c7e)) (q (w 0x1d3c1f283b5026a 0x1e3448f86430e1e 0x202429f83d907b6 0xabc0bb8357120a) (w 0xc8c32281c90c96 0x1724182833b0c7a 0x41c31f864f0c8e 0x20ba083c42d0c3a))))) (q (q (q (q (w 0x41c3204135856e 0xdc41d48372820f 0x1c144d840e181c2 0x3441a786430a76) (w 0xabc08384370642 0xbbe19082ee8677 0x18f21d4c1890431 0x18420e433b8676)) (q (w 0xb84171830f06c6 0x1861ae84250586 0x25520b4c42502d1 0x182187c279078e) (w 0x234472400d801a 0x18da030c421060a 0xd8e0838423053a 0x11ca0b4c38902d1))) (q (q (w 0xa941a743c787be 0x94c4a3434f8686 0x65404c81c687bf 0x11ec34640998852) (w 0xf9632681070892 0x18dc2c385910381 0x221412b832f0ef6 0x17240f58107086e)) (q (w 0x253419c882507ca 0x41c210821f05f6 0xb0c181808d0c9a 0x27604e83de84af) (w 0x1312197c1ff12b9 0x1e1c3e943df886e 0x1c842a384df00e2 0x1bdc44c43e58a7a)))) (q (q (q (w 0x59c1f3442d8dde 0x2d61a080b48867 0x259c040805d0341 0x7fc0c184e709b6) (w 0x2dc0b381ca8343 0x69a227c4270202 0x21620e8c18d03a2 0x1d22031c1d100c6)) (q (w 0x109c031841d03a6 0x6aa031c18d06ba 0x53e0728371029e 0x53c09c8095089d) (w 0x6341ae801900c6 0x4e4166885c8033 0x20841e482730356 0x18e00580e906e2))) (q (q (w 0x6ac1ea81f10271 0xdcc1b8823b029e 0x41411180e900c6 0xdfc1be80b70182) (w 0x640c6835d084e 0x6341ae814e80c7 0x4143ed85b0812b 0x2de0c6835d084e)) (q (w 0x3061fc86e50d11 0x9c4110816506de 0xd7421380b70446 0x2ec0cf80630032) (w 0x9e418e801680c7 0x72c0ea841d058a 0x6341bd88210082 0xd740d1890f0272)))))))) (q (q (q (q (q (q (q (w 0xf842138063002a 0xdcc4158220816f 0x53c07480c0829f 0x6405b8383020a) (w 0x109c031801506ba 0x4140a7889b06de 0x641ae80b70706 0x2de2138063002a)) (q (w 0x41411180e9029d 0x641ae837f06fa 0x3062138063002a 0x3a4003c0070a91) (w 0x113c3fa41a3829e 0x68c08285b10082 0x5400c818d06ba 0x2dc060842700c6))) (q (q (w 0x226c43640158182 0xd7400a8019029e 0x94c4b440418176 0xf841ea4063884e) (w 0x6ac1b8801103e2 0xd74110889b0476 0xdcc07482a6816f 0x25409c8445016e)) (q (w 0xe0c1be82090202 0x18c00c818d084e 0xf5205bc35d002a 0x107408089b708b6) (w 0x4422282c90272 0xdcc1b8823b0356 0x109c04a822301d2 0xd740318019031a)))) (q (q (q (w 0x6600a80b704a2 0x3c05f80c512c9 0x5403180410032 0x23c428400f86ba) (w 0x67c0034015831a 0x3e0078389002a 0x3c21380850499 0x18940178626801f)) (q (w 0x12640388148802b 0x10613c836e8033 0x18fc35784990ba1 0x12543ec40858d1e) (w 0x2560c9815e811f 0xf144aa84090261 0x6dc0aa81b8816f 0x3060d882d8817f))) (q (q (w 0x19a030c34900c1 0x7bc00c40678596 0x3161d183ec8033 0x9b2080c249067d) (w 0xec0044105845e 0x4c625f84d08013 0xfec1bf815d0085 0x4600880068293)) (q (w 0xd744b980df10f9 0x9a41a283c6829f 0x1a4a0aac9810ace 0x1fa20aec6a3005e) (w 0x2442bc415f8556 0x5cc0a441a3810e 0xd7421280e901be 0x5261c48955040a))))) (q (q (q (q (w 0x1b4a0b9c6dd0045 0x1bbc40041ab837a 0x6e61d7835a8363 0x43a0e5c28d0ea9) (w 0xb52087c4eb09f6 0x167c27d8725065e 0x247c1ec84750b42 0x1b8c35e81ff0682)) (q (w 0x75611f813c83a3 0x1dfa0f7c3410d79 0x100421f84eb0432 0x1ec40f808f0a5e) (w 0x1c1410d41f19372 0x1f9c07a85190556 0x123c0f882490b4a 0x7fc15c80cf0196))) (q (q (w 0x33e4dc807b00fa 0x3d42cc82ab02a9 0x7c615c85a5020a 0x134c1ac83d90529) (w 0x3bc07883830702 0x123c02681150d6e 0xae4123824903e2 0x33c4dc807b00fa)) (q (w 0x149c1fe81b0822b 0x35408a881f011e 0x7fc364886b019e 0x1af434586dd03a2) (w 0xe3c1f4841f0c6a 0x23e36981ef0dc6 0x3d406a83470231 0x20c364886b019e)))) (q (q (q (w 0x1f403d82af04f6 0x5dc1a089b903fe 0x1af415c868b0dba 0x1b8436986e30c6a) (w 0x26b40834083811e 0x20e37180830cce 0x20e041878b0d79 0xc1c0d5408f82e6)) (q (w 0x33e371808f0d3e 0x1de410e841b1215 0x164250805681ab 0x13ec251895d051e) (w 0x20d41aa824b0a8e 0xd04027810102ea 0x17042ef86dd0a0e 0x22c33380790d7a))) (q (q (w 0x23435780cf0c6a 0x218c014873080af 0x16406a86d280b3 0x33c02b80a50dc6) (w 0xcdc03086e280af 0x15e02b86af0586 0x15e02b83070dc5 0x2584476839b08f5)) (q (w 0x1a7c04786af0dc6 0xa42a240cf80ae 0x32e06588008053 0xe416580290e61) (w 0x217c463402985f2 0xe5426582fb0e62 0x1e4c4358547048e 0x18d4283878f06aa)))))) (q (q (q (q (q (w 0x1144b086bd019e 0xc1405080290672 0x1a7c04786af0842 0x292014c6e300ae) (w 0x1a7c04786af060a 0x13ec18d403980ae 0xd5c33d85470092 0xa404680388143)) (q (w 0x1a7c04786af0dc6 0x8dc0d9402980ae 0xe9201cc40311be 0x15e35182b1045e) (w 0x33e19082570c79 0x3561dd83290a51 0x33e32080cf020d 0xce432084ef0b91))) (q (q (w 0xcba080c107086e 0x1e4208ac5a109f6 0x190406782f7048e 0xabc0468101008a) (w 0x192c04680a50c82 0x2d2067c93706da 0x2d627884f90e4a 0x972027c04f0b55)) (q (w 0x6f4322410183d6 0xa72027c04f0c3a 0x221430a4115822a 0x11243228119883e) (w 0x192a0b9c63d020e 0xd8c218867706da 0x146428f87051026 0xc8415c870f0fce)))) (q (q (q (w 0x18fc027810702e6 0x1c543218641019e 0x33e0ff820e809f 0xb4c17680270461) (w 0x166c39087890e06 0x30c09d82d10b32 0x92c12486450116 0x1474277833b0c6e)) (q (w 0xc8421b83410156 0x18f415c8641020e 0x13c182863f060e 0xfbc29e815e804f) (w 0x9a41df8438809f 0x54402141078abe 0x9c326413b818a 0x57e0d987e6804f))) (q (q (w 0x3340d0856f0629 0x60c159813d091a 0x8fc35381ff02ee 0x6dc02e88ce82e7) (w 0x1d942d084eb09be 0x97c3c183db015a 0x7fc0c182b303b2 0x2ba02ec177047e)) (q (w 0x44b680810e3a 0x684263856f00ba 0x4f424680cd0cda 0x7fc0bb81830566) (w 0x60b9823f0d4e 0x17c0e781db0ba1 0x3c4056843f0102 0x1bd4279877f036e))))) (q (q (q (q (w 0x19b43b284cd0956 0x13c438282630d4e 0xed40ff81770426 0x10040c4813080bb) (w 0x1d9413184ed00ba 0xedc1da866d0d4e 0x5dc10984f10e0a 0x69a02ec6a103fe)) (q (w 0xe24487405f8302 0x80c0e740af86ba 0x1a7a098c43f0312 0x43c3d6413d8646) (w 0x62c1d4410f89be 0x1abc047869e82e7 0x6861a082ee82eb 0x77c0ad80351091))) (q (q (w 0x1ac03987bb03da 0x10dc03b85cd11f2 0xae41a081a1093a 0x24cc3d140358642) (w 0xc8419385ce80ef 0x686183829882b7 0x19620d5c8d50cad 0xe2c1ae83f90602)) (q (w 0x6ce05b829a8363 0x1de420a83050531 0xdc40748310839f 0x9ac3cd83d50482) (w 0xdf409781031042 0x10e1ae804306fe 0x18844c185990355 0x8a406f802703ca)))) (q (q (q (w 0x199c1fc836f06e2 0x196418083d9039e 0x3a6490838b06ba 0xabc01383790b95) (w 0x19644c18657029e 0xe2c1ae81cf01c2 0x3a632a80e90cc6 0x3a2081c38b029d)) (q (w 0x1de2074c779060e 0xc1432b412f860a 0x235438d836e829f 0x196418083d90362) (w 0x73c333838b06ba 0x15aa0d5c9210572 0xbf43c183b10f7e 0x6ac3318177055e))) (q (q (w 0xd7432c830107b2 0x199c074861f0716 0x195c32a82b9039e 0x10dc3bc8307025e) (w 0x1952074c1cf0cce 0x1de40748321060e 0x3a632c81cf0cce 0x5d20d5c1f30365)) (q (w 0x6c649a8065060a 0xc1c05441b38716 0x18842cc88d4839f 0x24841fc836f0452) (w 0xd741c5830107b2 0x746007802703ca 0x640e883050ba1 0x3c01381b3039e))))))) (q (q (q (q (q (q (w 0x24d20d9c38b126a 0x74618381cf8716 0x6cc0efc47b1241 0x26e04d82848367) (w 0x26a0e7c305039d 0x3fc2f885af082e 0xf420f6c38b06ba 0xbc440b83e701ce)) (q (w 0x3c0f6808b0186 0x6cc1c5835d0602 0x3a41c5806501d2 0x30e07481b30356) (w 0x3c287814b0171 0x39e0e780e88173 0x2a40a5c02f0d41 0xe2c07381df00ca))) (q (q (w 0x2e2073c0e90186 0xf140e4829b07ea 0x174a05cc38b06ba 0x2e435e86910032) (w 0x39c0e8800f004e 0x26a00cc0c301d2 0x70420c85e305e6 0x24d407f841f0386)) (q (w 0x106408e40b98726 0xe4c0b387f50bc6 0x22c24140c38172 0x30e1c980ff0186) (w 0xc1432a80230cad 0x107c073c65f1076 0x30e0de80c30726 0x23c074c2b901a5)))) (q (q (q (w 0x196400c865b005e 0x804056411d8cc6 0x1c14376860503f6 0x91c40582610a02) (w 0x23417c82fb0672 0xabc00284030576 0x6ae3a785ca82cf 0xadc0d5416782ce)) (q (w 0xc143f5865902ce 0x198c20f811d0cae 0x22da08ec0190cb6 0xac08d41678586) (w 0x234183801902ce 0x59e08e86550237 0x8433381010b95 0x6432d81670cae))) (q (q (w 0x195433186590186 0x75c3de411d823a 0x2a43d881a7018e 0xbc2e84167831a) (w 0x107c4d541ab8b9e 0xbc010869a8367 0xc8411385988387 0x7dc1a0869b0dce)) (q (w 0x79435c82550232 0x9c31886c50dc2 0x30c0e1811d0366 0x14b42de41cf8032) (w 0x7940ce875109e6 0x67606686e10c62 0x6040e186310d8a 0x4740d98027039e))))) (q (q (q (q (w 0x3620e7c0190186 0x33417b80d98672 0x36411541d18126 0x24c4a281d106ee) (w 0x1ae436280cd060a 0x4740d980270c62 0x73c35580190186 0x106c05182fa81b3)) (q (w 0xc1420f82550382 0x28c17b41cf8126 0x28e04983050456 0x47405180b1039d) (w 0x2c622c87968147 0x13d42da87a11225 0x2a401081770162 0x6406180a30232))) (q (q (w 0x2c608e80a901b2 0x1a8c206802108f5 0x47405180a90162 0x1752058c0190186) (w 0x73e15786a306f2 0xbc0bb884300a1 0x33446e822f02ea 0x28c05882cf039e)) (q (w 0x72a058c01901b2 0x5207bc0f70806 0x171a0e5c6270042 0x72c31a81cf8202) (w 0x2c431580d90146 0x9a051c0c30032 0x28e08e80a30366 0xecc37786f70be9)))) (q (q (q (w 0x1ac408c81668163 0x8434841678892 0x59c35e81b3805e 0x59e20f82d70d42) (w 0x8bc0bb83cf0299 0x59c01386290d62 0x842d386bc829b 0x9c314811b0d42)) (q (w 0x53434886b102ce 0x64061811d01b2 0xe3c4a240a38146 0x36603286908187) (w 0x46e05180c30cb1 0x10dc44a80d502a9 0x149c2cc80370006 0x794060857f0a06))) (q (q (w 0xbc04182b9045e 0x33435a867107d2 0x46c35080d9021a 0x1ac432c80a3071e) (w 0x48429b40038032 0xe3c4c181870172 0xc31480ff0bfe 0xb02001c0a30cb2)) (q (w 0x9c0c680e30a86 0xe05186590006 0xde2c685530f71 0x20e15c834101e9) (w 0x12440984fd049d 0x2f428f83431182 0x8bc06a82d301ea 0x20e1908083086e)))))) (q (q (q (q (q (w 0x155413380490071 0x195a01cc22f1026 0x2e615c804992c2 0x1c14024834105a1) (w 0xb4c0418519054a 0xfa421b83bd0172 0x197c00280a3071e 0x195411780030642)) (q (w 0x28a024c0190cb6 0x1260248083910a 0xe3c20f80e70861 0x126024861f0146) (w 0x28c0e482e90341 0x7240a780490cce 0x12605180490cce 0x189c35183f10c91))) (q (q (w 0x137c382872f11aa 0x1dec2c985870b1a 0x3da05cc1e50642 0x28a05ec22f019a) (w 0xdc22940c19222 0xf841288380806f 0x12406180a281ab 0x9c1ec80b88187)) (q (w 0x10640c683010136 0x124051838f0032 0x26ac013409b8006 0xc00c83d90172) (w 0x107c02480c301fe 0x9c0f280368173 0x2e418083591356 0x28c190838f083e)))) (q (q (q (w 0x3fc313822f0006 0x107c49e80c30092 0x30c04d8049086e 0x6600c80c30d46) (w 0x28c00c88850151 0x30c35740198092 0x6405180c108ee 0x1241c781b08033)) (q (w 0xde05180c108ee 0x161c03984890525 0x147422984d90496 0xec04180a90642) (w 0xd0402480a307d2 0x79400184370032 0x26ac0244003806e 0xe20f8003004e))) (q (q (w 0x28200cc079017d 0x1d3c33d82bd009a 0xabc0d780050646 0x1260c18258806f) (w 0xe4c1ae80e10205 0x20e41d869a809b 0x173a03fc17b00fd 0x1fdc21b834109de)) (q (w 0x107c41d8691037a 0x8cc132409b8726 0x2b43d9836504b6 0xdd43b286530dda) (w 0x1c143c6869306b2 0x247c18086ef0de2 0xf6c29e853b0a7e 0x1c641aa83d907ba))))) (q (q (q (q (w 0xabc34b81af000a 0x1fdc1a0800303fe 0x38c0de80830d22 0x107c04d81090d3e) (w 0x1ad401140838726 0xa011c0830d42 0x26e01180830156 0xc01381830109)) (q (w 0x1742042c449059e 0x1aac02686a30202 0x8d2026c449059e 0x7a40ee834302b2) (w 0x13c3f787bb03ae 0x7fc2da82b10f56 0x1342f786a3086e 0xc8404d86a7010a))) (q (q (w 0xc0d780050892 0x5e2026c0230106 0x6aa027c1f50be6 0x1c840af40858646) (w 0xed41ed804b0062 0x2024482867b0a7a 0x8bc15781110fe2 0x1a9c167808502f6)) (q (w 0x16d4017804f0d46 0x1f72025c02f0d56 0x22027c07103c6 0x13c0d540098066) (w 0xe4c02580270306 0x8c071800303fe 0x20c167804d02ea 0x6dc00481b48047)))) (q (q (q (w 0x260c01140098306 0x1e04880068047 0x115a019c14b0d21 0x12e37b88050f82) (w 0xc642b081291149 0x2cc44a895f08a2 0x1bc438286f70096 0x6bc00284f109e6)) (q (w 0x10dc15c800306be 0x11341e080748097 0x1ff43f388d9131a 0x13ac39086ef0f12) (w 0xae42d085990b36 0xf741ed8152809b 0x11d432983fd087a 0x1c140d780050e6a))) (q (q (w 0x13e27986ef09e2 0xe7a03ac1ff0005 0x31c24b804d097e 0x6b404486a10d22) (w 0x7ac01388ed0616 0x6bc00281d703ca 0x8c31486b500ea 0xfa423d84370006)) (q (w 0xf6402140838892 0x1c141eb830508e2 0x1ac4278838b07d6 0x11ec04182870dae) (w 0x6bc20f83e902ee 0xc011862900ea 0x83a021c4370892 0x1ad403a86b10096))))))))) (q (q (q (q (q (q (q (q (w 0x1a4418286a10086 0xcb42e9404b860e 0x1a4415c804b042e 0x10dc18283070d42) (w 0x5ac15983be8097 0x13b42b0855d0252 0x11c41848283052e 0x10c2041c45104ea)) (q (w 0x1ae41c7841f0096 0xf6409d404b8086 0x1dfc07884d2810b 0x13ac37b80b3020e) (w 0x257c2d08599009a 0x1d640c08419010a 0x46435081a70d22 0x7a40ee802712c2))) (q (q (w 0x12c0eb81e503d6 0x10dc02186b9071e 0x6bc002841f0892 0x8c31486b500ea) (w 0x20ec34840438006 0x84a025c41f005e 0x21627d804d82ee 0x82044c6290b42)) (q (w 0xbc348804b0716 0x1ae40bb88828137 0x9a050c62901c6 0x1e44b381b700be) (w 0x233c079899e80bf 0x7640f087c9047e 0x5dc0d780050306 0x2ce0d380268147)))) (q (q (q (w 0x13d43a887a10146 0x106c348821309e6 0x1ad420f82f9043e 0xc140eb81770006) (w 0x1fb2051c38b0d62 0x2142ac40b98282 0xf741ed80ad0172 0x11cc23a83fd087a)) (q (w 0x1ac405183390ca6 0x1ad40d780050716 0x212c00181d700be 0x22404d86a10142) (w 0x17e31480e30d72 0x1a82025c38b0095 0xca025c04b025e 0x892019c9611076))) (q (q (w 0xc1432882c308be 0x32c0b9408591da 0x6ec0db801f080a 0x6bc00280790346) (w 0x106c089401f8d6a 0x13c19c801f05f2 0xc140428691045e 0x9c01981b30d42)) (q (w 0x1bbc02586b1063e 0x13c427986f50ea2 0xc20f805f041a 0x18a407186b902ee) (w 0x1d401180430d7a 0x1dec43f8082803f 0x10dc08785930b42 0x7940c181af000a))))) (q (q (q (q (w 0x1e00381628067 0x1a021c077004d 0x2341a54007812e 0x13e03880bc8097) (w 0x7414b80390b1d 0x8bc06880d30756 0x7615783210766 0x2c201cc0791299)) (q (w 0x1bdc1d9842d039a 0xce0ff803280bf 0x20ec12082770501 0xd74224841f1242) (w 0x1de00f891f0716 0x63c1ad81d3034d 0xb3423d83e30272 0x107c07589211076))) (q (q (w 0x247c1c580bb0046 0x6e2041c26f003e 0x3940cb8041059a 0x6bc041813307a6) (w 0x4c1c5835d0006 0xb72020c26f04d6 0x9fc03b80410b12 0x8c00181af083e)) (q (w 0x247c1c5835d0892 0xe2c48f8465003e 0xc0d7841f06ba 0x16a020c01f0046) (w 0x4542dc405b83fe 0x8c00180410c56 0x20c1204041803e 0x2bc1fc891906e2)))) (q (q (q (w 0x2c009883b1242 0x7c48f802304fe 0xc0d7835d0716 0x1124490847b083e) (w 0x1e5a009c0410d46 0xf643c1857509f6 0x79400f86a3123e 0x1aac0bb8013004e)) (q (w 0x1de01180410c4e 0x112400183e90065 0x189c009802700ee 0x16d2009c0230082) (w 0x10c43fb832100ae 0xd7c00f841f071e 0x10601186270026 0x15ac02f81eb0ba1))) (q (q (w 0xabc34787f70d9a 0x10435583b3003a 0x7c01186270d4e 0x106c412401d8026) (w 0x173c337805b12ae 0x10601385db0b46 0xecc02bc4dd0b79 0x85427986f708ae)) (q (w 0x216c02081eb064e 0x60c2d3819c8083 0x7c01180030082 0x4b2020c0130892) (w 0x3a402dc5bd0562 0x7400f80410642 0x1c1414e40418026 0x7c15786cd0ad2)))))) (q (q (q (q (q (w 0x4c1d98003003a 0x1a6c190805a80bf 0x7c020830700be 0x18c2020c01d0026) (w 0x7c0118041039e 0x56c3dd40138026 0x7c44284370682 0x4e0098075003a)) (q (w 0x112400ec47b11d9 0x112401940418026 0xe3c4b080128067 0x8434940138082) (w 0x16e3518041805e 0xc00f81ff0485 0xc14025405f87b2 0xf0c42b883700ef))) (q (q (w 0xc1ec801f03fe 0x17e02f80230542 0x215c1a080770d55 0xa8402f863110b6) (w 0x7fc01183d907c2 0x57202fc01f0006 0x12a03bc305060e 0x104351804b84a2)) (q (w 0x17c48f86c900ee 0x17e00f80130046 0x1c941ab83230ba9 0xabc0ff821309f2) (w 0x1dc0e486c502ee 0x1b2400f80030c56 0x1a4a03bc0230026 0x104351807712a2)))) (q (q (q (w 0x4c01186c90bca 0x1de097804180be 0x168427d832f0b65 0x5d43478015113a) (w 0x247c1ec81ff0026 0x20ec0018023003e 0x1041c5841f00ee 0x59409b803e80ef)) (q (w 0x5d407183e70866 0x6bc20f834d0662 0x17c00180130046 0x10448f838b06ba) (w 0x4bc03b82cf003e 0x16c030803f8082 0x10600980230d92 0x16d202dc41f0ae2))) (q (q (w 0xd0427a86ab0422 0x91c42d88570426 0x90448c83c502ca 0x16c1838175002a) (w 0x6bc20f83310016 0xc0ff80130046 0xd7401f826f04e6 0x10448f83d90716)) (q (w 0x2e020812f003e 0x60c03a82eb0bbd 0xa401380cd0006 0x4c01186350016) (w 0x1cc1e581d4807f 0x2f4159805100d6 0x6bc0028183019a 0x8bc312404183fe))))) (q (q (q (q (w 0xa4423684ec80b7 0x13cc281853d051e 0x1fbc02b81d70d02 0xc8c027802703fe) (w 0x18c434d85db045e 0x7c0d780050daa 0x72400580030046 0x114399404f807e)) (q (w 0x13dc31781ac808b 0x1140288157018e 0x1160ff8177045e 0x4c425880a70101) (w 0x2b4134818903b6 0x15bc3b286cd076a 0x13cc27b86f50e0a 0x84c1ee83db09e2))) (q (q (w 0x11434b85cf0486 0x6bc002802703fe 0x7c15782e90006 0x102022c1770016) (w 0x9642ec85cf045e 0xc0bb80450306 0x106005804f003e 0xbec27584bd0031)) (q (w 0xc403785470916 0x101c15b82bd048e 0x1fc43af867b06ae 0x171c02d83230e9e) (w 0x107c15780410c4a 0xc01181af000a 0x6600f804f0016 0x2544199804b1175)))) (q (q (q (w 0xd7c00c87a3118a 0x23aa00cc03f0016 0xff41fb8367055a 0x1d9439a8653015a) (w 0xf6c38286ef0ade 0x13cc27b83a307ba 0x14109885709e2 0xc60ff8177035e)) (q (w 0x1a9c347822f006d 0x5400180310682 0xfc00580230032 0x1a6c020c1ab003e) (w 0xfc00c81c9005e 0x11402086aa808b 0x10600c803f0392 0x10c4112841b034d))) (q (q (w 0x17424d802703ae 0xabc0bb81ff0002 0x10401086270d56 0x107c01f81c90032) (w 0xd7c0018023003e 0xdc0d540018016 0x6611780150d4e 0x1fdc00c80e30d55)) (q (w 0xc1418381750016 0xc01180130002 0xc40e14019803e 0x7c00c834101c6) (w 0x54005835f0006 0x4182830702ea 0x1cc2000c0230026 0x42001c2e1005a))))))) (q (q (q (q (q (q (w 0x1c62005c01b002e 0x22c41a8401187b6 0xccc19a800a8027 0x60c0ff87dc8017) (w 0x66000862c802b 0x10ca00dc27905bd 0xb0c45e401f8546 0x8e22380268043)) (q (w 0x9a016c191004d 0x694013403781b6 0x1060d48026807f 0x9a022c1ad004d) (w 0x634013404b81ba 0x1460c78026809f 0x9a02bc0df004d 0x1fcc013405b81ca))) (q (q (w 0x17e126802680bb 0x9a035c7b1004d 0x20440134073828e 0x1de3cf802680eb) (w 0x9a041c855004d 0x22240134085909a 0x25e0cf80268113 0x9a04dc743004d)) (q (w 0x4fc01340a18faa 0x3e00780268147 0x9a053c149004d 0x16401340298052) (w 0x2be057802680b3 0x1a52001c003004d 0x2c634e80278002 0x2e6058802f0d49)))) (q (q (q (w 0x2fe10c81170915 0x612017c02f011d 0x2562047c7510e42 0x1ab2060c18303c6) (w 0x10ba061c6a50002 0x103c0cc40cb8142 0x32e4ad84130196 0x18ca068c0ef0255)) (q (w 0xabc38c40198032 0x4e402d805c81a7 0x5202dc08300ee 0x23ec233405d83c6) (w 0x261a041c43507fa 0x134206cc5830002 0x2fe0d78005017e 0x2fa05cc0010171))) (q (q (w 0xba05fc1fd03f2 0x209422940ab8156 0x56c09e85de81b7 0x422e80b081bb) (w 0x1c8437b86ea81bf 0x38e093801881c3 0x2ca02bc0570031 0xb402040e58836)) (q (w 0x8bc158875e81cf 0xf407282fa81d3 0x6201ec091014a 0x21c27f405380a6) (w 0x36a043c3050002 0x48c00c40db8dee 0x7ec0b784d281cb 0xdac0a2820f042a))))) (q (q (q (q (w 0x34e06986de81d7 0x1a078c26b061d 0x108c47b40078176 0x28e00080a281e7) (w 0x1fa01ac035005d 0xe6c00c407f856a 0x3de0bf801881eb 0x6201bc0370031)) (q (w 0xe5c00c41018732 0x41e1c680188207 0x62084c3910031 0x15400c410f82fa) (w 0x12e025801880ab 0x6207dc0fb0031 0x3fc00c40fd81fa 0x44e08f801881ff))) (q (q (w 0x3b200cc1250031 0x4341ce40ed821a 0x45e02780b2821b 0x46634480010ac9) (w 0x182208dc0550132 0x4365411d8852 0x43c09c411f8db2 0x10641d6412181ee)) (q (w 0x1e40e081c703ee 0x1bc421380ff048a 0x4044b041238e0a 0xb1c0798118824b) (w 0x12c03541278836 0x4ae02a80a48253 0x1e8a096c9011239 0x64c090412f847a)))) (q (q (q (w 0x21b208ec11d0032 0x15c0444131847a 0x4de02580448267 0x24d403581270331) (w 0x4b6161812c824f 0x10208dc0ff0235 0xb61c2802d00ae 0x4ca09dc097024d)) (q (w 0x42c07241338202 0x25400c410b81c6 0x38a04ac1c1038e 0x435940f781ee) (w 0x46209fc6bb027b 0x14c02a811301ce 0x25604a80e48227 0x50608480fd136d))) (q (q (w 0x29e1e2800f014d 0x51602980550231 0x5b41344147832a 0xde01b80f68293) (w 0x3fc049811b0129 0x18e083835d00c6 0xdcc144867d0089 0xd74083805706e2)) (q (w 0x46e028804081ef 0x2bc02b81410272 0xfa0a0c0bb06ba 0x8a4070414b80a2) (w 0x3f400c40e18762 0x1b6a00cc109021e 0x1dda05fc0bf12da 0xf4021410f83ca)))))) (q (q (q (q (q (w 0xf6181865108be 0x1a021c33301b1 0xc0c4a940078606 0x2640a2414d8586) (w 0x47608480ff023a 0xcf415580eb04d1 0x461a1801081d7 0x7fc107873b0011)) (q (w 0x47605d811c829f 0x1a7200ac14f0029 0xc4c2ee83230ca2 0xc8c00085d6829f) (w 0x53c462814f0162 0x3c42c1414f8626 0xc8c2eb40f182d2 0x556054865482a7))) (q (q (w 0x53c35d814f0279 0x4e605d8138829f 0x9c203bc0bb00ed 0x2ec00641578176) (w 0x16e05d805a801b 0x6a05dc0bb0241 0xb0c4a687e30016 0x3600681188037)) (q (w 0x10944a687e31179 0x23417487b50586 0xd5c1f2869c8243 0x5660a782e90f6a) (w 0x4820adc3e506ad 0x1a7404687b50036 0xba401280150dc6 0x177421281e30db2)))) (q (q (q (w 0x1ed409540258da2 0x94c3f881190d3a 0xe1a090c2e9048e 0x106409082ff003e) (w 0x2640e081c70ece 0x24c03180ff0d8e 0x1b7c0a780250cca 0x7e36884250d76)) (q (w 0x4bc33280490d8d 0xd4c19c80070336 0x56c27c869d0e4a 0x7c0bb821502b2) (w 0x1b7c0a782af0da2 0x7e35d85dd03c6 0x8617487b50041 0x274078812f0019))) (q (q (w 0x3616182e90f6a 0x3aa012c4f3019d 0x56c1a8834f09e6 0x1c40f183e5011e) (w 0x3543f180208093 0x3bc0468303001a 0xba400a87750d3a 0x78c00f8183084a)) (q (w 0x199200ac5dd0da2 0x7c0848015023a 0x1d4401240638da2 0x541c486c7063e) (w 0x1b442ee81e3003e 0xa7c010401580c6 0x66c006891d0fc6 0x53c024869d0606))))) (q (q (q (q (w 0x177400f86d90d0e 0x18c36884250d76 0x5600a86650126 0x1cca004c4e30011) (w 0x540438145060a 0x55c048894c803f 0x2c01c80c08043 0x108400088c50bae)) (q (w 0x13ca005c2c3060a 0x7140f2843701b6 0x40ff800b0da6 0x1972005c2c3060a) (w 0x6c23d40258002 0x24c032840d021a 0xc14210800b004a 0x1242eb400b8002))) (q (q (w 0xec00086cb0d2a 0x7c00086b30016 0x33a005c14f002a 0x4367401b83c6) (w 0x10c2005c0150016 0x7e182842101ea 0x4b44a68953002d 0xc1421080010586)) (q (w 0x2f200bc061011a 0x1a5406681050012 0x197417481ff0d7e 0x5c00f83950002) (w 0x197401986d28013 0xfa400080090856 0x43a004c01f060a 0x10dc0668217080e)))) (q (q (q (w 0x436986bf03ca 0x240df88fd0152 0x7c1828421002e 0x260a780150016) (w 0x22a2005c7290035 0x2d4155806d087a 0x6c005805d115e 0x1ec0ff834103c6)) (q (w 0x1774005c32b00fa 0x2435686d90d0e 0x14ec1d38122802b 0xabc1a081e306aa) (w 0x199436f86d10bba 0x5e00486ad002a 0x3fc0e381470129 0x22c36884270212))) (q (q (w 0x5433280170037 0x23bc393852c802b 0x1ab41a081e30b7e 0x1aec2ee80150012) (w 0xd0403f85ba802b 0x4fc00085d703c6 0x1b3c00a80090186 0x2a200bc0150002)) (q (w 0x2e434f4033881a 0x175a01cc0c3005e 0x11dc019865d0016 0x24061803b002e) (w 0x2e00a80010d96 0x2c36983df0bad 0x2406183410002 0xd2005c13f002a)))))))) (q (q (q (q (q (q (w 0x24061800b0076 0x4fc00a80010d96 0x22fc23c84ec8013 0x10a005c46d0ffe) (w 0x2144b14015866a 0x5e00480570206 0x15c01680a10041 0x2409882c30606)) (q (w 0x94403381188043 0x17a016c425013a 0x108401e40338126 0x1b4201ac00911da) (w 0x194400a8131005a 0xa401a83030586 0x24099402d8012 0x41c07e86fc807b))) (q (q (w 0x7fc38c86d107b2 0x2403b82af0682 0xf436f86650d76 0x5c0358041008a) (w 0xdaa00bc00900ae 0x76c2a380c509f6 0x4c1a8828b03ce 0x4e18980150fae)) (q (w 0x13c406883ff0799 0x33c24f88af07c6 0x7fc1a081d700ee 0x76c15440158012) (w 0x4e4192831703ce 0x110c3dd88af0b06 0x5423384350882 0x255411c85dd0026)))) (q (q (q (w 0xec3688389015e 0x7fc1e283e90682 0x560048017023e 0x2423b83070195) (w 0x3e00786d0807b 0xf400a86650012 0x1b44051874c802b 0x5c36f8177055e)) (q (w 0x5e00480150682 0x10e00483070275 0x5c00080c90cba 0xb409f80c3002a) (w 0xbd200ac0090052 0x39c06c8119061a 0xc0c32881310142 0x53400480570042))) (q (q (w 0x7fc45740178186 0x1140eb8341086e 0x5c0048057002a 0x343684017827e) (w 0x1b444398006801b 0x30c0a68131001a 0x5408a85be800f 0x1e00b8007027e)) (q (w 0x3600484290065 0x24003800f0cc9 0x3e1ca8960800f 0x108400a844911b5) (w 0x1fdc0618007001e 0x33a007c007059e 0xa742d084fb10ce 0x4f400bc0010892))))) (q (q (q (q (w 0x3e0078007002a 0x3e0078025000d 0x1e0078043000d 0x14c071811b0175) (w 0x3e004810300ae 0x5608c80550215 0x39c0508141001e 0x3e004810300ae)) (q (w 0x3ec03b814b0271 0x14c07180e500e6 0x3f403b40218012 0x5402a813701ca) (w 0x2407380210232 0x5408386d0802b 0x3c23e80570052 0x3dc36840158012))) (q (q (w 0x2400780150892 0x2e005828e801f 0x2a00ac8b30271 0x52010c4fb0e4a) (w 0x177200ac3e300ee 0x960ff84370f02 0xb600486650052 0x2dc05380af0029)) (q (w 0x1c01683c50da2 0x1b7a00ac6ad0012 0xb633281ff009a 0x1c9436880df06ad) (w 0xabc003802d09f2 0x3e00780150dbe 0x1c34e80ab0cc9 0x3841b8400f801e)))) (q (q (q (w 0xbc061401586e6 0x1c13e869a805b 0x1b3a019c0090052 0x30c01480010816) (w 0x240078033005e 0x10e00380b08067 0xe544b080c30156 0x3c000865d001e)) (q (w 0x12600e80c2808b 0x114331869b0156 0x3c00380330892 0xbc09280c2800f) (w 0xabc0a983568067 0x5dc10984f90e4a 0x1c00081ff0066 0x52019c00f0086))) (q (q (w 0xabc1ab853d010a 0x1c00780570202 0x14c200ac0090642 0x134c0c582bd0416) (w 0x10ec22581fd017e 0x1c8437b87970426 0x14fc1d084fb0996 0xd5c40485470a7a)) (q (w 0xc841dc8177055e 0x1c1af8033002a 0x3c000865d0086 0x3e0048040800f) (w 0xfa00ac0090165 0x2402740338012 0x1060048050807f 0x17a011c0090045)))))) (q (q (q (q (q (w 0x2403540458012 0x13e0048074809b 0x222028c00900ed 0x2404b40558012) (w 0x176004809a80af 0xa202fc0090d51 0x2402c40298012 0xe004800280b3)) (q (w 0x12a02dc00900b5 0x24093404b8012 0x18e00480ca80c3 0x45a032c0090225) (w 0x2409b40678012 0xde004803680d7 0x4a2036c00901ad 0x1c09f40098012))) (q (q (w 0xce0638032800f 0x10a402b858b0089 0x81c02d4057800e 0x8e00380230852) (w 0x27c01181bf0039 0x5200ec00700ae 0x74061402383ae 0x8e01187a8803b)) (q (w 0x1c01f83410642 0x10c09f802f086e 0xac45b4007803a 0xb0c4368303011a) (w 0x30c34e801d800e 0x3e025800e8057 0x1b404084a90969 0x41420382bd0286)))) (q (q (q (w 0x1c8416982db0922 0x12dc02f4043845e 0x14f4275804280af 0x4442df40438a8e) (w 0x1b1c2ee83230086 0x10e33281ff000e 0x16e197897701f1 0x2e279853d0015)) (q (w 0x1994021805b0b7d 0xac00386c7045e 0xd8402b402b8d76 0x1bbc08284910916) (w 0x14f40378069008e 0xac408880e90cf6 0x194a021c22f0646 0xaa023c3550e2e))) (q (q (w 0x462006c6ad001a 0x112015c05d00d6 0x7c006405780f2 0xfc21b8022803f) (w 0x12400f80c28047 0xd4061401f801a 0x1afa00fc00d003e 0x16ea01ac0070002)) (q (w 0xec2eb86950086 0x3400f80350002 0x11200fc00d027a 0x16c2d140438126) (w 0x1e042e785d5045e 0x116003843703fe 0x85c277808d0269 0xa443285cb0cb6))))) (q (q (q (w 0xa421b8043000e 0xc14210804502aa 0x23b423b802901ba 0x1c0008961021a) (w 0x7600e800d003e 0x30c00e813d0019 0x7600386c6801b 0x14409c80410029)) (q (w 0x660848019006e 0xe04062828b1041 0x54407e83e302e2 0x14402387190e56) (w 0x16fc01582b103ae 0x7fc084801900a6 0x341a082e90da2 0x6601286df0052))) (q (w 0x6436f801b0cc9 0x3d423b84128033 0x6400080290d9e 0x34174802d0162) (w 0x2600480608037 0x103c208800f0439 0xc1c00380f50862 0x1f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,120960776315013),(2,1491011),(3,229),(4,1121515068766740520),(5,125732196386550512024363037),(6,86),(7,136905372639272),(8,508960089576169534),(9,5131996863600669157392519543463965),(10,1540274),(11,1121465033202262071),(12,136346958831656),(13,68177237909544),(14,2031716),(16,1072185735226439616119483736093),(17,824227457795866716),(19,16711843924),(20,2064508),(22,14362312789),(23,8322211925),(24,4169419077553345716265),(25,12617924645),(26,2039908),(28,136903560691836),(29,67),(30,139104932995285),(31,1499315),(35,436900846270636087),(37,11074052136),(38,1499300),(39,1458349),(40,16980091054),(42,136904768659620),(43,16510279703),(44,118761551110277),(48,1121515068766740612),(49,140754200232149),(50,15637487656),(51,1540279),(65,107603732989098573951705156),(85,53332153114679),(86,279807395833728110513388732462),(88,1736788),(90,176478126530639),(100,1080990360916385847),(105,9150665984950156378174),(118,1026915284114505769),(121,1121515066753433735),(134,1080992019110461481),(159,96),(164,279806488733480985624857493553),(170,136903425425462),(176,136351724224687),(270,1121521665836728452),(351,1860038328989499414),(436,1603336999258103813),(450,125358822826131),(505,16712130614),(631,563017030140936221),(695,3481969),(887,3416421),(898,3383679),(922,210014908956727),(928,140754200232119),(946,210013231210558),(1003,436900847075967036),(1041,1121528263174127700),(1053,136905708339413),(1101,108312969494662),(1148,3579091739247999860758),(1155,8153897781426362400790),(1169,2150158273491163044391432973639684),(1178,136904768684215),(1196,279256165937201174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2651218 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x3c411847b00c5 0xb3c00d84490032 0x3405580b0801f 0x872012c00f003f) (w 0x20ec02a840f0096 0x8c32e402b800e 0x55419080010682 0xc8402b88f88047)) (q (w 0x3201bc3410572 0x6c012800f0046 0x106c019400f8032 0x8a41d882e506ce) (w 0x10d41fe808308ce 0xc9405a89228033 0x75c3eb820f12b2 0xff421e801906d2))) (q (q (w 0x1bbc0ff83410802 0x842cf400b8016 0x4c00587350b42 0x1b641a081ff0bba) (w 0x2e003800d0d8e 0x29415b8079120d 0x142009c2e705c6 0xfc00cc06702c2)) (q (w 0xec014800b0cca 0xbc34e400b801e 0x1772005c00d0016 0x10dc006834109de) (w 0x198a005c00b0037 0xc1c08680c9126a 0xa40038001007a 0x3e005800f001a)))) (q (q (q (w 0x54076845f0005 0x1d0401f804d009e 0x5c0064003800e 0x226c02c8012802b) (w 0xfc02680f300c2 0x418383850cba 0x341a08015000e 0xe2003c00f0016)) (q (w 0xdc32e400f85d2 0x3c01380ab07e6 0x1c0058001001a 0xd941168148800f) (w 0x1d941fe80ad07ee 0x1bbc382856f0e6a 0xf7429e853b0a82 0x34c0088355008e))) (q (q (w 0xd0400e86d9055e 0x6bc002800707d2 0xa2002c00d03fe 0x14332803f0032) (w 0x1e415f40058036 0x1941aa80a50a76 0x7fc183802b055e 0x14003800d0682)) (q (w 0xd0401880348017 0x2c0028007001a 0x197418380088017 0xc32e40098002) (w 0xa418380090002 0x18a000c0050016 0x112423d8005060e 0x600383e90002))))) (q (w 0x34174802d0161 0x400f40038002 0x1400080030046 0x13f001a) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h51 h52 h58 h59 h63 h64 h74 h76 h79 h80 h92 h100 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u76 Z804 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2651218 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 (R u32 Z1562 32) 63),(R u57 Z2925 57),Z4001⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 Z1911 37),Z3318,Z4093⟩,⟨Z980,Z2252,Z3652,Z980⟩,⟨Z1235,Z2643,Z3861,Z1235⟩⟩,⟨⟨(R u1 Z37 1),(R u101 (R u65 Z1692 65) 101),(R u121 Z3028 121),Z4020⟩,⟨(R u80 (R u76 Z596 76) 80),(R u101 Z1996 101),Z3388,(R Z4124 u112 112)⟩,⟨(R Z1037 u92 92),Z2341,Z3713,(R Z1037 u92 92)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u37 (R u21 Z2710 21) 37),Z3886,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1760 u100 100),(R u121 Z3137 121),(R Z4041 u112 112)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2080 57),Z3508,Z4142⟩,⟨(R u21 Z1081 21),(R u63 Z2388 63),Z3761,(R u21 Z1081 21)⟩,⟨(R Z1388 u92 92),Z2777,(R Z3916 u72 72),(R Z1388 u92 92)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z3205 u122 122),Z4060⟩,⟨Z925,(R (R Z2166 u74 74) u122 122),Z3572,Z4163⟩,⟨(R u85 Z1159 85),Z2548,Z3820,(R u85 Z1159 85)⟩,⟨(R u32 Z1511 32),Z2838,Z3981,(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u79 Z1596 79),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4005⟩,⟨(R u79 (R u76 Z543 76) 79),(R u101 Z1937 101),Z3323,(R Z4098 u60 60)⟩,⟨Z985,(R u37 Z2278 37),Z3658,Z985⟩,⟨(R u57 Z1248 57),Z2674,Z3874,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z64 65),Z1712,(R u121 Z3041 121),(R Z4025 u112 112)⟩,⟨Z625,Z2019,Z3422,Z4128⟩,⟨(R u21 Z1044 21),Z2346,Z3719,(R u21 Z1044 21)⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),(R u101 (R u85 Z2736 85) 101),(R Z3900 u72 72),(R (R (R Z1338 u74 74) u92 92) u122 122)⟩⟩,⟨⟨(R u36 Z151 36),(R u36 Z1770 36),Z3158,Z4045⟩,⟨Z894,(R u121 Z2102 121),Z3514,Z4146⟩,⟨(R u85 Z1106 85),(R u79 Z2421 79),Z3769,(R u85 Z1106 85)⟩,⟨(R Z1392 u92 92),Z2792,(R Z3944 u78 78),(R Z1392 u92 92)⟩⟩,⟨⟨Z466,(R u37 (R Z1888 u5 5) 37),(R Z3210 u122 122),Z4081⟩,⟨Z929,Z2170,Z3578,Z929⟩,⟨Z1182,(R (R Z2565 u52 52) u58 58),Z3826,Z1182⟩,⟨(R u32 Z1515 32),Z2859,Z3985,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u121 Z2938 121),Z4009⟩,⟨(R u76 Z547 76),(R u37 Z1969 37),Z3328,(R Z4115 u112 112)⟩,⟨(R Z1010 u28 28),(R u101 Z2311 101),Z3665,(R Z1010 u28 28)⟩,⟨(R u121 Z1271 121),Z2680,Z3878,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z92 1),(R u36 Z1727 36),(R (R Z3102 u92 92) u122 122),Z4030⟩,⟨(R u80 (R u79 Z760 79) 80),(R u36 Z2029 36),Z3430,(R Z4133 u112 112)⟩,⟨(R u85 Z1061 85),Z2353,Z3733,(R u85 Z1061 85)⟩,⟨Z1353,Z2753,(R Z3905 u72 72),Z1353⟩⟩,⟨⟨(R Z162 u12 12),Z1808,(R (R Z3180 u58 58) u64 64),Z4051⟩,⟨Z901,Z2135,Z3524,(R (R Z4151 u51 51) u60 60)⟩,⟨Z1129,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3776,Z1129⟩,⟨(R u85 Z1475 85),Z2797,(R Z3951 u78 78),(R u85 Z1475 85)⟩⟩,⟨⟨Z478,(R u101 Z1894 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4085 u112 112)⟩,⟨Z941,(R (R Z2195 u44 44) u59 59),Z3614,Z941⟩,⟨(R u32 Z1196 32),(R Z2589 u122 122),Z3830,(R u32 Z1196 32)⟩,⟨Z1533,(R (R Z2880 u52 52) u64 64),Z3991,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R u1 Z1666 1) 37),(R u121 Z2943 121),Z4013⟩,⟨Z554,(R u37 Z1974 37),Z3337,Z4119⟩,⟨(R (R Z1015 u28 28) u52 52),Z2335,Z3707,(R (R Z1015 u28 28) u52 52)⟩,⟨Z1288,Z2688,Z3882,Z1288⟩⟩,⟨⟨(R u65 Z116 65),Z1755,(R u57 Z3111 57),Z4036⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2067 57),Z3500,(R Z4137 u112 112)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2382,Z3756,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2768,(R Z3910 u72 72),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R Z378 u16 16),(R u36 Z1819 36),Z3186,(R Z4056 u112 112)⟩,⟨Z906,(R (R Z2141 u44 44) u58 58),Z3566,(R Z4156 u60 60)⟩,⟨(R u21 Z1143 21),Z2488,Z3783,(R u21 Z1143 21)⟩,⟨(R u32 Z1501 32),Z2806,(R Z3955 u78 78),(R u32 Z1501 32)⟩⟩,⟨⟨Z512,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3313 u96 96) u112 112) u127 127),(R Z4089 u51 51)⟩,⟨Z967,Z2219,Z3618,Z967⟩,⟨Z1201,Z2636,Z3835,Z1201⟩,⟨(R u32 Z1554 32),Z2887,Z3997,(R u32 Z1554 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u63 Z1566 63),(R u57 Z2926 57),Z4002⟩,⟨(R u79 (R u76 Z539 76) 79),(R u37 Z1913 37),Z3319,Z4095⟩,⟨Z981,(R u76 Z2253 76),Z3653,Z981⟩,⟨(R u57 Z1239 57),Z2644,Z3866,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z38 1),(R u101 (R u65 Z1698 65) 101),(R u121 Z3029 121),Z4021⟩,⟨(R u80 (R u76 Z598 76) 80),(R u101 Z1998 101),Z3399,Z4125⟩,⟨(R Z1039 u92 92),Z2342,Z3715,(R Z1039 u92 92)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u37 (R u21 Z2716 21) 37),(R (R Z3896 u72 72) u78 78),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1761 u100 100),(R u121 Z3138 121),Z4042⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z2093 121),Z3509,Z4143⟩,⟨(R u21 Z1083 21),(R u63 Z2390 63),Z3762,(R u21 Z1083 21)⟩,⟨(R Z1389 u92 92),Z2778,(R Z3941 u78 78),(R Z1389 u92 92)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z3206 u122 122),Z4061⟩,⟨Z926,(R (R Z2167 u74 74) u122 122),Z3574,(R Z4165 u60 60)⟩,⟨(R u85 Z1166 85),Z2560,Z3821,(R u85 Z1166 85)⟩,⟨(R u32 Z1512 32),Z2839,Z3982,(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1608 32),(R u121 Z2935 121),Z4006⟩,⟨(R u79 (R u76 Z544 76) 79),Z1958,Z3325,Z4099⟩,⟨Z988,Z2299,Z3660,Z988⟩,⟨(R u57 Z1251 57),Z2675,Z3875,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z65 65),(R u36 Z1723 36),(R Z3099 u122 122),Z4026⟩,⟨(R (R Z639 u5 5) u15 15),(R u36 Z2022 36),Z3424,Z4129⟩,⟨(R u21 Z1046 21),Z2347,Z3721,(R u21 Z1046 21)⟩,⟨(R (R Z1339 u74 74) u122 122),(R u101 (R u85 Z2742 85) 101),(R Z3901 u72 72),(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨(R u36 Z154 36),(R u36 Z1774 36),Z3167,Z4046⟩,⟨Z896,(R u121 Z2106 121),Z3515,(R Z4148 u51 51)⟩,⟨(R u85 Z1107 85),(R u79 Z2426 79),Z3773,(R u85 Z1107 85)⟩,⟨Z1393,Z2793,(R Z3945 u78 78),Z1393⟩⟩,⟨⟨Z469,(R u101 Z1889 101),(R u63 Z3226 63),Z4082⟩,⟨Z930,(R (R Z2191 u44 44) u59 59),Z3579,Z930⟩,⟨(R u32 Z1187 32),(R (R Z2567 u52 52) u58 58),Z3827,(R u32 Z1187 32)⟩,⟨(R u32 Z1516 32),Z2862,Z3986,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u121 Z2939 121),Z4010⟩,⟨(R u76 Z548 76),(R u37 Z1970 37),Z3331,Z4116⟩,⟨(R (R Z1011 u28 28) u52 52),Z2329,Z3668,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u121 Z1274 121),Z2682,Z3879,(R u121 Z1274 121)⟩⟩,⟨⟨(R u1 Z102 1),(R u36 Z1728 36),(R (R Z3104 u92 92) u122 122),(R Z4031 u60 60)⟩,⟨(R u79 Z776 79),(R u36 Z2030 36),Z3447,(R (R Z4134 u51 51) u112 112)⟩,⟨(R u85 Z1062 85),Z2361,Z3737,(R u85 Z1062 85)⟩,⟨Z1358,Z2764,(R Z3907 u72 72),Z1358⟩⟩,⟨⟨(R u76 Z175 76),Z1811,(R (R Z3181 u58 58) u64 64),Z4052⟩,⟨Z902,(R (R Z2138 u44 44) u58 58),Z3525,(R Z4152 u51 51)⟩,⟨(R u21 Z1130 21),(R (R Z2459 u16 16) u64 64),Z3778,(R u21 Z1130 21)⟩,⟨(R u85 Z1482 85),Z2798,(R (R Z3952 u78 78) u112 112),(R u85 Z1482 85)⟩⟩,⟨⟨Z479,(R u101 Z1895 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4086 u112 112)⟩,⟨Z944,Z2205,Z3615,Z944⟩,⟨(R u32 Z1197 32),(R Z2591 u122 122),Z3831,(R u32 Z1197 32)⟩,⟨Z1544,(R (R Z2881 u52 52) u64 64),Z3992,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R u1 Z1672 1) 37),(R u121 Z2944 121),Z4014⟩,⟨(R u79 Z555 79),Z1983,Z3339,Z4120⟩,⟨Z1019,Z2336,Z3708,Z1019⟩,⟨Z1294,Z2691,Z3883,Z1294⟩⟩,⟨⟨(R u65 Z117 65),Z1757,(R u57 Z3112 57),Z4037⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2070 57),Z3501,(R (R Z4138 u60 60) u112 112)⟩,⟨Z1076,Z2383,Z3758,Z1076⟩,⟨(R (R Z1366 u28 28) u59 59),Z2770,(R (R Z3911 u51 51) u72 72),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z406,(R u36 Z1822 36),Z3193,Z4057⟩,⟨Z920,(R (R Z2143 u44 44) u58 58),Z3568,(R Z4157 u60 60)⟩,⟨(R u21 Z1144 21),(R Z2511 u51 51),Z3810,(R u21 Z1144 21)⟩,⟨(R u32 Z1503 32),(R u63 Z2814 63),(R Z3957 u78 78),(R u32 Z1503 32)⟩⟩,⟨⟨Z528,(R u37 Z1907 37),(R (R (R Z3314 u96 96) u112 112) u127 127),(R Z4090 u51 51)⟩,⟨Z968,Z2220,Z3619,Z968⟩,⟨(R u32 Z1202 32),Z2639,Z3837,(R u32 Z1202 32)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z2908,Z3998,(R u63 (R u32 Z1557 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u63 Z1571 63),(R u57 Z2927 57),(R Z4003 u51 51)⟩,⟨(R u76 Z541 76),(R u101 Z1932 101),Z3321,Z4096⟩,⟨Z982,(R u76 Z2259 76),Z3654,Z982⟩,⟨(R u57 Z1242 57),Z2645,Z3868,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z43 1),(R u101 (R u65 Z1703 65) 101),(R u121 Z3039 121),Z4023⟩,⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R u36 Z2016 36),Z3412,(R Z4126 u51 51)⟩,⟨(R Z1040 u92 92),Z2344,Z3716,(R Z1040 u92 92)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u37 (R u21 Z2719 21) 37),(R Z3898 u72 72),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z141,(R Z1762 u100 100),(R u121 Z3150 121),(R Z4043 u51 51)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2096 121),Z3510,Z4144⟩,⟨(R u21 Z1085 21),(R u63 Z2394 63),Z3763,(R u21 Z1085 21)⟩,⟨(R Z1390 u92 92),Z2790,(R Z3942 u78 78),(R Z1390 u92 92)⟩⟩,⟨⟨(R Z455 u74 74),(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z3207 u122 122),(R Z4062 u60 60)⟩,⟨Z927,(R (R Z2168 u74 74) u122 122),Z3575,Z927⟩,⟨(R u85 Z1168 85),(R (R Z2562 u52 52) u58 58),Z3823,(R u85 Z1168 85)⟩,⟨(R u32 Z1513 32),Z2851,Z3983,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u121 Z2936 121),Z4007⟩,⟨(R u79 (R u76 Z545 76) 79),(R u37 Z1959 37),Z3326,Z4100⟩,⟨Z989,(R u101 Z2304 101),Z3661,Z989⟩,⟨(R u121 Z1265 121),Z2677,Z3876,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z71 65),(R u36 Z1724 36),(R (R Z3100 u92 92) u122 122),(R Z4027 u51 51)⟩,⟨(R (R Z669 u69 69) u78 78),Z2025,Z3427,(R Z4130 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2348,Z3722,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R u101 (R u85 Z2745 85) 101),(R Z3902 u72 72),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩⟩,⟨⟨(R u36 Z157 36),Z1783,Z3178,(R Z4047 u60 60)⟩,⟨Z898,Z2112,Z3517,(R Z4149 u51 51)⟩,⟨(R u85 Z1109 85),(R (R Z2429 u112 112) u127 127),Z3774,(R u85 Z1109 85)⟩,⟨(R u21 Z1449 21),Z2794,(R Z3947 u78 78),(R u21 Z1449 21)⟩⟩,⟨⟨Z476,(R u101 Z1890 101),(R u63 Z3231 63),Z4083⟩,⟨Z932,(R (R Z2193 u44 44) u59 59),Z3591,Z932⟩,⟨(R u32 Z1191 32),Z2583,Z3828,(R u32 Z1191 32)⟩,⟨Z1518,Z2863,Z3989,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u121 Z2940 121),(R Z4011 u60 60)⟩,⟨(R u79 Z550 79),(R u37 Z1971 37),Z3333,(R Z4117 u51 51)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2330,Z3670,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u121 Z1277 121),Z2684,Z3880,(R u121 Z1277 121)⟩⟩,⟨⟨(R u1 Z103 1),Z1729,Z3105,Z4032⟩,⟨Z830,Z2031,Z3488,(R Z4135 u112 112)⟩,⟨(R u85 Z1065 85),Z2372,Z3739,(R u85 Z1065 85)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2765,(R Z3908 u72 72),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1813 u100 100),(R Z3183 u58 58),Z4054⟩,⟨Z903,(R Z2139 u44 44),Z3563,Z4154⟩,⟨(R u21 Z1140 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3780,(R u21 Z1140 21)⟩,⟨(R u85 Z1488 85),Z2803,(R Z3953 u78 78),(R u85 Z1488 85)⟩⟩,⟨⟨(R Z480 u12 12),(R u101 Z1896 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4087⟩,⟨(R Z959 u51 51),Z2217,Z3616,(R Z959 u51 51)⟩,⟨(R u32 Z1199 32),(R Z2592 u122 122),Z3832,(R u32 Z1199 32)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z2884 u52 52) u64 64),Z3995,(R (R Z1550 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 (R u1 Z1677 1) 37),(R (R u121 Z2945 121) u122 122),Z4017⟩,⟨(R u79 Z556 79),(R u101 Z1985 101),Z3341,(R Z4121 u60 60)⟩,⟨Z1025,Z2339,Z3710,Z1025⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2696 u100 100),Z3884,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z118 65),Z1758,(R u63 (R u57 Z3117 57) 63),Z4039⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2074 57),Z3505,(R Z4139 u112 112)⟩,⟨(R u21 Z1077 21),(R u63 Z2385 63),Z3759,(R u21 Z1077 21)⟩,⟨(R Z1367 u59 59),Z2771,(R Z3914 u72 72),(R Z1367 u59 59)⟩⟩,⟨⟨(R u1 Z408 1),(R u36 Z1825 36),Z3199,(R Z4058 u51 51)⟩,⟨Z923,Z2154,Z3569,Z4158⟩,⟨(R u85 Z1156 85),(R u121 Z2516 121),Z3816,(R u85 Z1156 85)⟩,⟨(R u32 Z1504 32),(R u63 Z2815 63),(R (R Z3958 u60 60) u78 78),(R u32 Z1504 32)⟩⟩,⟨⟨Z532,(R u37 Z1908 37),(R (R (R Z3315 u96 96) u112 112) u127 127),Z4091⟩,⟨Z969,Z2221,Z3620,Z969⟩,⟨Z1215,Z2641,Z3840,Z1215⟩,⟨(R u32 Z1558 32),(R u57 Z2923 57),(R Z3999 u112 112),(R u32 Z1558 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u79 Z1591 79),(R u57 Z2928 57),(R Z4004 u51 51)⟩,⟨(R u76 Z542 76),(R u101 Z1936 101),Z3322,(R Z4097 u60 60)⟩,⟨Z983,(R u76 Z2265 76),Z3656,Z983⟩,⟨(R u57 Z1245 57),Z2646,Z3873,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z44 1),(R u101 (R u65 Z1704 65) 101),(R u121 Z3040 121),Z4024⟩,⟨Z624,(R u36 Z2017 36),Z3415,Z4127⟩,⟨(R Z1041 u92 92),Z2345,Z3718,(R Z1041 u92 92)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),(R u37 (R u21 Z2720 21) 37),(R Z3899 u72 72),(R (R (R Z1337 u74 74) u92 92) u122 122)⟩⟩,⟨⟨(R u36 Z148 36),Z1765,(R Z3155 u127 127),Z4044⟩,⟨Z883,(R u121 Z2100 121),Z3512,(R Z4145 u60 60)⟩,⟨(R u85 Z1103 85),(R u63 Z2399 63),Z3764,(R u85 Z1103 85)⟩,⟨(R Z1391 u92 92),Z2791,(R Z3943 u78 78),(R Z1391 u92 92)⟩⟩,⟨⟨Z465,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z3209 u122 122),Z4063⟩,⟨Z928,(R (R Z2169 u74 74) u122 122),Z3577,Z928⟩,⟨(R u85 Z1170 85),(R (R Z2563 u52 52) u58 58),Z3825,(R u85 Z1170 85)⟩,⟨(R u32 Z1514 32),(R Z2856 u127 127),Z3984,(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u121 Z2937 121),Z4008⟩,⟨(R u76 Z546 76),(R u37 Z1961 37),Z3327,Z4114⟩,⟨Z990,(R u101 Z2310 101),Z3663,Z990⟩,⟨(R u121 Z1268 121),Z2678,Z3877,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z90 1),(R u36 Z1726 36),(R (R Z3101 u92 92) u122 122),Z4029⟩,⟨Z677,(R u36 Z2028 36),Z3428,Z4131⟩,⟨(R u85 Z1060 85),Z2349,Z3724,(R u85 Z1060 85)⟩,⟨Z1341,(R u101 (R u85 Z2746 85) 101),(R Z3904 u72 72),Z1341⟩⟩,⟨⟨(R u36 Z160 36),(R Z1791 u51 51),(R (R Z3179 u58 58) u64 64),Z4048⟩,⟨Z899,Z2117,Z3521,(R Z4150 u51 51)⟩,⟨(R u85 Z1111 85),(R (R Z2456 u44 44) u64 64),Z3775,(R u85 Z1111 85)⟩,⟨Z1470,Z2796,(R Z3950 u78 78),Z1470⟩⟩,⟨⟨Z477,(R u101 Z1891 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4084⟩,⟨Z936,(R (R Z2194 u44 44) u59 59),Z3613,Z936⟩,⟨(R u32 Z1193 32),(R Z2588 u122 122),Z3829,(R u32 Z1193 32)⟩,⟨Z1519,Z2875,Z3990,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1659,(R u121 Z2941 121),(R Z4012 u60 60)⟩,⟨(R u79 Z551 79),(R u37 Z1972 37),Z3335,Z4118⟩,⟨(R (R Z1014 u28 28) u52 52),Z2333,Z3680,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1282,Z2686,Z3881,Z1282⟩⟩,⟨⟨(R u1 Z104 1),Z1732,(R u63 (R u57 Z3106 57) 63),Z4034⟩,⟨(R u21 (R u1 Z836 1) 21),Z2064,Z3495,(R Z4136 u112 112)⟩,⟨(R u85 Z1066 85),(R (R Z2379 u78 78) u112 112),Z3742,(R u85 Z1066 85)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2766,(R (R Z3909 u72 72) u112 112),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1814 u100 100),(R (R Z3184 u58 58) u64 64),Z4055⟩,⟨Z904,(R (R Z2140 u44 44) u58 58),Z3564,Z4155⟩,⟨(R u21 Z1142 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3782,(R u21 Z1142 21)⟩,⟨Z1500,Z2804,(R (R Z3954 u51 51) u78 78),Z1500⟩⟩,⟨⟨(R Z481 u12 12),(R u101 Z1898 101),Z3301,Z4088⟩,⟨(R Z962 u51 51),Z2218,Z3617,(R Z962 u51 51)⟩,⟨(R u32 Z1200 32),Z2630,Z3833,(R u32 Z1200 32)⟩,⟨Z1553,(R (R Z2885 u52 52) u64 64),Z3996,Z1553⟩⟩⟩,⟨⟨⟨Z35,(R u37 (R u1 Z1678 1) 37),(R u121 Z3027 121),Z4018⟩,⟨(R u79 Z557 79),(R u101 Z1995 101),Z3351,Z4122⟩,⟨Z1031,Z2340,Z3712,Z1031⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2697 u100 100),Z3885,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1759 u100 100),(R u63 (R u57 Z3118 57) 63),Z4040⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2076 57),Z3506,(R Z4141 u51 51)⟩,⟨(R u21 Z1080 21),Z2387,Z3760,(R u21 Z1080 21)⟩,⟨Z1378,Z2776,(R (R Z3915 u60 60) u72 72),Z1378⟩⟩,⟨⟨(R u1 Z417 1),(R u36 Z1831 36),Z3200,Z4059⟩,⟨Z924,(R Z2164 u122 122),Z3570,(R Z4162 u60 60)⟩,⟨(R u85 Z1157 85),Z2541,Z3817,(R u85 Z1157 85)⟩,⟨Z1507,(R Z2829 u51 51),(R Z3959 u78 78),Z1507⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u37 Z1910 37),Z3317,Z4092⟩,⟨Z971,Z2222,Z3645,Z971⟩,⟨Z1221,Z2642,Z3854,Z1221⟩,⟨(R u63 (R u32 Z1560 32) 63),(R u57 Z2924 57),(R Z4000 u112 112),(R u63 (R u32 Z1560 32) 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
