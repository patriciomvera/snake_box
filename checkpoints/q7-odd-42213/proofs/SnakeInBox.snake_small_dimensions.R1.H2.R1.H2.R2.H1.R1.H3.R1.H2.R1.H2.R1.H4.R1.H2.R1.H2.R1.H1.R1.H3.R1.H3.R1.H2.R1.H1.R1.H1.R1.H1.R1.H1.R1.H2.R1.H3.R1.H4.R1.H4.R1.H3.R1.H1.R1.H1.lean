import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s2595794 : Store4 := (node (node (node (node (node (lf 155653) (lf 12819341499) (lf 69826572574767) (lf 155653)) (node (lf 3025491222364862709779) (lf 14631420108) (lf 2039929) (lf 3025491222364862709779)) (node (lf 29139809902597) (lf 51682885648406) (lf 3227907) (lf 29139809902597)) (node (lf 7449600047) (lf 23757373539) (lf 123154966773776) (lf 7449600047))) (node (node (lf 11074117765) (lf 1548461) (lf 1144045712428351662) (lf 11074117765)) (node (lf 47830433718291) (lf 5436465223) (lf 2072701) (lf 47830433718291)) (node (lf 10847144907794660253702) (lf 136354476007576) (lf 3309861) (lf 10847144907794660253702)) (node (lf 11215841098488869093392) (lf 495453140528185382) (lf 123159664394326) (lf 11215841098488869093392))) (node (node (lf 1122313) (lf 17114325167) (lf 1007699) (lf 1122313)) (node (lf 18143619751945) (lf 6510223439) (lf 69827176546398) (lf 18143619751945)) (node (lf 15637749897) (lf 139103322218715) (lf 3227973) (lf 15637749897)) (node (lf 483379) (lf 7047274537) (lf 483379) (lf 483379))) (node (node (lf 9731940485) (lf 56630687883271) (lf 2056403) (lf 9731940485)) (node (lf 120956615032972) (lf 132505178579089) (lf 17249067249) (lf 120956615032972)) (node (lf 11879686309) (lf 1843297) (lf 3195235) (lf 11879686309)) (node (lf 4228177943) (lf 1639371844329504812) (lf 4228177943) (lf 4228177943)))) (node (node (node (lf 1204359) (lf 9224227824150620029082) (lf 13503584177088541343790) (lf 1204359)) (node (lf 29138736029715) (lf 7315529805) (lf 8523849851) (lf 29138736029715)) (node (lf 11342749829) (lf 118211661586583) (lf 3326211) (lf 11342749829)) (node (lf 11879702671) (lf 1062977070576468132) (lf 139648178307096) (lf 11879702671))) (node (node (lf 13221798021) (lf 16980091061) (lf 62129722499121) (lf 13221798021)) (node (lf 5838659603) (lf 7449731143) (lf 68727664902204) (lf 5838659603)) (node (lf 95668787273862) (lf 8255152219) (lf 3195179) (lf 95668787273862)) (node (lf 16174686383) (lf 9076870068535266394310) (lf 138553498501216) (lf 16174686383))) (node (node (lf 2751537159) (lf 140750240579760) (lf 679987) (lf 2751537159)) (node (lf 17593863929864) (lf 7583965261) (lf 1153061709118619886) (lf 17593863929864)) (node (lf 483375) (lf 16980386013) (lf 3162443) (lf 483375)) (node (lf 12550824083) (lf 8121032745) (lf 12550824083) (lf 12550824083))) (node (node (lf 9731956871) (lf 127008023044231) (lf 9224480056518695862450) (lf 9731956871)) (node (lf 12819062927) (lf 1728595) (lf 17249050873) (lf 12819062927)) (node (lf 11611185293) (lf 53332555735073) (lf 3178861) (lf 11611185293)) (node (lf 4161060886) (lf 139104396091597) (lf 4161060886) (lf 4161060886)))) (node (node (node (lf 2483101701) (lf 1423171021246464044) (lf 132507192058031) (lf 2483101701)) (node (lf 10268876947) (lf 14027432133) (lf 8523833403) (lf 10268876947)) (node (lf 810742502202318980) (lf 9076770979996205891734) (lf 3211543) (lf 810742502202318980)) (node (lf 16040452263) (lf 1892455) (lf 1474612) (lf 16040452263))) (node (node (lf 2617434119) (lf 8523341871) (lf 508966138500743216) (lf 2617434119)) (node (lf 14429659287) (lf 4058707078566841466894) (lf 9445872513900345000124) (lf 14429659287)) (node (lf 26940786663433) (lf 14832853147) (lf 3326251) (lf 26940786663433)) (node (lf 16174686381) (lf 9076870068535266164902) (lf 139653412798566) (lf 16174686381))) (node (node (lf 2751537157) (lf 13691822212) (lf 2007267) (lf 2751537157)) (node (lf 155037179535378) (lf 6510223377) (lf 1153061708850118846) (lf 155037179535378)) (node (lf 1532079) (lf 69825498701915) (lf 3293515) (lf 1532079)) (node (lf 32988906012708) (lf 132506789404841) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 13892968591) (lf 43985163288584) (lf 16980549813) (lf 13892968591)) (node (lf 12751945870) (lf 14698602707) (lf 141303956250849) (lf 12751945870)) (node (lf 8707709976289488437388) (lf 53332488618016) (lf 3244399) (lf 8707709976289488437388)) (node (lf 1384601) (lf 16980484269) (lf 1384601) (lf 1384601)))) (node (node (node (lf 4630814725) (lf 139100906021045) (lf 140203773452463) (lf 4630814725)) (node (lf 12147925125) (lf 14832738501) (lf 17114816731) (lf 12147925125)) (node (lf 2751782919) (lf 123709622509721) (lf 3293473) (lf 2751782919)) (node (lf 1450033) (lf 61029808136231) (lf 1966192) (lf 1450033))) (node (node (lf 11208417415) (lf 1564847) (lf 9445818464107209818288) (lf 11208417415)) (node (lf 1253401) (lf 16040714439) (lf 2089087) (lf 1253401)) (node (lf 468400752277372936) (lf 68725987057755) (lf 3178813) (lf 468400752277372936)) (node (lf 16174686353) (lf 7584161895) (lf 16174686353) (lf 16174686353))) (node (node (lf 2751668233) (lf 6912925767) (lf 2023651) (lf 2751668233)) (node (lf 1794203) (lf 123709085573265) (lf 17249067261) (lf 1794203)) (node (lf 7315267629) (lf 69825364451415) (lf 3178845) (lf 7315267629)) (node (lf 12685058213) (lf 1941613) (lf 12685058213) (lf 12685058213))) (node (node (lf 936845489248256136) (lf 745551) (lf 16712130775) (lf 936845489248256136)) (node (lf 158331889188880) (lf 52232641470535) (lf 9482770506747171700960) (lf 158331889188880)) (node (lf 4228243495) (lf 140752589652184) (lf 3252619) (lf 4228243495)) (node (lf 1531963) (lf 69826572574823) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 141838207991812) (lf 12819325107) (lf 69826438291535) (lf 141838207991812)) (node (lf 10403111059) (lf 1679437) (lf 16712016089) (lf 10403111059)) (node (lf 1315075283132653572) (lf 47834259308566) (lf 3252619) (lf 1315075283132653572)) (node (lf 4058562945784431820814) (lf 1892579) (lf 1245208) (lf 4058562945784431820814))) (node (node (lf 13221601413) (lf 16980091053) (lf 1974385) (lf 13221601413)) (node (lf 1677910023) (lf 6376005711) (lf 68727732019261) (lf 1677910023)) (node (lf 127005338443943) (lf 1794139) (lf 3211559) (lf 127005338443943)) (node (lf 11216124826914795126800) (lf 128108608413863) (lf 131955757547606) (lf 11216124826914795126800))) (node (node (lf 1140924423) (lf 1564861) (lf 1007667) (lf 1140924423)) (node (lf 17593863946260) (lf 7583965263) (lf 69827176546366) (lf 17593863946260)) (node (lf 8560081976655523119240) (lf 15101305051) (lf 3293509) (lf 8560081976655523119240)) (node (lf 417811) (lf 8121098345) (lf 417811) (lf 417811))) (node (node (lf 11611021453) (lf 12027736550504854511622) (lf 2056371) (lf 11611021453)) (node (lf 120958896783508) (lf 132506252353681) (lf 17249067233) (lf 120958896783508)) (node (lf 12685025453) (lf 53332690051153) (lf 3228003) (lf 12685025453)) (node (lf 4161159206) (lf 16980517101) (lf 4161159206) (lf 4161159206)))) (node (node (node (lf 9798992004) (lf 1548349) (lf 13503584176538181550126) (lf 9798992004)) (node (lf 29138736029701) (lf 6241755205) (lf 8389615707) (lf 29138736029701)) (node (lf 12148121765) (lf 1108004270019068102) (lf 3350935) (lf 12148121765)) (node (lf 16040468655) (lf 1099005867595432100) (lf 98967321215016) (lf 16040468655))) (node (node (lf 1105927) (lf 16980091053) (lf 508967238281003088) (lf 1105927)) (node (lf 5838659591) (lf 5302181903) (lf 68727664771132) (lf 5838659591)) (node (lf 1384489) (lf 6241869851) (lf 3244331) (lf 1384489)) (node (lf 132503030849681) (lf 9076870068535266394278) (lf 139653010145376) (lf 132503030849681))) (node (node (lf 1140924421) (lf 1613893) (lf 67076786634802) (lf 1140924421)) (node (lf 14563877015) (lf 5436448785) (lf 9445881521099734106302) (lf 14563877015)) (node (lf 163831125229612) (lf 16980353229) (lf 3195211) (lf 163831125229612)) (node (lf 102266662445202) (lf 16175145191) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 11745239183) (lf 117661570228358) (lf 16980582645) (lf 11745239183)) (node (lf 104463940632718) (lf 6107619411) (lf 141304224686305) (lf 104463940632718)) (node (lf 15906218149) (lf 53332622934096) (lf 3309933) (lf 15906218149)) (node (lf 1482921) (lf 139104396091565) (lf 1482921) (lf 1482921)))) (node (node (node (lf 4630585349) (lf 1423205656064114732) (lf 140203907735759) (lf 4630585349)) (node (lf 12147925139) (lf 14832771277) (lf 17114833147) (lf 12147925139)) (node (lf 1368103) (lf 1108004270018969750) (lf 3195163) (lf 1368103)) (node (lf 16040583343) (lf 61029808365639) (lf 1753174) (lf 16040583343))) (node (node (lf 4765048839) (lf 1432213954964701230) (lf 132507192107185) (lf 4765048839)) (node (lf 118207768879239) (lf 14027448519) (lf 9445872513899808129212) (lf 118207768879239)) (node (lf 26940786647049) (lf 16846119067) (lf 3178801) (lf 26940786647049)) (node (lf 11879653521) (lf 9076870067985174806694) (lf 139654083887216) (lf 11879653521))) (node (node (lf 22541666230281) (lf 1630279) (lf 2007251) (lf 22541666230281)) (node (lf 155037179789339) (lf 7583965201) (lf 1148555360443678910) (lf 155037179789339)) (node (lf 12483674284) (lf 53332690001999) (lf 3342667) (lf 12483674284)) (node (lf 32988906012692) (lf 136904835915945) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 44533509529617) (lf 57179302821896) (lf 2007221) (lf 44533509529617)) (node (lf 12751913102) (lf 14430134419) (lf 17249018097) (lf 12751913102)) (node (lf 3288719399) (lf 123709890961617) (lf 3260783) (lf 3288719399)) (node (lf 2039977) (lf 15906480301) (lf 2039977) (lf 2039977)))) (node (node (node (lf 9463472261) (lf 16980091067) (lf 131407143362735) (lf 9463472261)) (node (lf 810731505810817156) (lf 15906480325) (lf 17114816699) (lf 810731505810817156)) (node (lf 6912548903) (lf 136903762043033) (lf 3326241) (lf 6912548903)) (node (lf 62125695688745) (lf 495453140528414790) (lf 2031736) (lf 62125695688745))) (node (node (lf 13355901063) (lf 17114325167) (lf 9445818464106941382832) (lf 13355901063)) (node (lf 18143619768341) (lf 13893165199) (lf 69827243663455) (lf 18143619768341)) (node (lf 468400752277356552) (lf 68725987057741) (lf 3277119) (lf 468400752277356552)) (node (lf 434227) (lf 62129454243881) (lf 434227) (lf 434227))) (node (node (lf 92918464454791) (lf 5839052807) (lf 2023635) (lf 92918464454791)) (node (lf 14698111123) (lf 132505178595473) (lf 141304358969585) (lf 14698111123)) (node (lf 4094009381) (lf 69825364418639) (lf 3277149) (lf 4094009381)) (node (lf 9002857884217955877012) (lf 68727060930637) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 936845489248239752) (lf 181425459019852) (lf 17114783975) (lf 936845489248239752)) (node (lf 158336117121040) (lf 52232641470487) (lf 3162371) (lf 158336117121040)) (node (lf 3154436111) (lf 140752589652176) (lf 3187075) (lf 3154436111)) (node (lf 4228358203) (lf 62129856897103) (lf 4228358203) (lf 4228358203))))) (node (node (node (node (lf 1106053) (lf 12550824091) (lf 69826438291503) (lf 1106053)) (node (lf 7748434236364146507923) (lf 5436448837) (lf 9445854497302812360920) (lf 7748434236364146507923)) (node (lf 1315079681447600132) (lf 51682885550102) (lf 3260675) (lf 1315079681447600132)) (node (lf 11879702695) (lf 1099008067021586628) (lf 123155503644696) (lf 11879702695))) (node (node (lf 11074183301) (lf 2072765) (lf 62129856946257) (lf 11074183301)) (node (lf 47830433718279) (lf 7449747535) (lf 68726792364093) (lf 47830433718279)) (node (lf 127004935774343) (lf 6376104027) (lf 3309863) (lf 127004935774343)) (node (lf 11879702697) (lf 127008828350631) (lf 126458870415456) (lf 11879702697))) (node (node (lf 22541666164743) (lf 1564849) (lf 811091) (lf 22541666164743)) (node (lf 13745371906056) (lf 62128917192783) (lf 69827176415294) (lf 13745371906056)) (node (lf 385069) (lf 16980353243) (lf 3342661) (lf 385069)) (node (lf 12550840499) (lf 66528037642281) (lf 12550840499) (lf 12550840499))) (node (node (lf 13758505101) (lf 127008023109831) (lf 1859795) (lf 13758505101)) (node (lf 120958896783500) (lf 1080987069898670284) (lf 141304224751857) (lf 120958896783500)) (node (lf 15906250925) (lf 53332690051105) (lf 3309923) (lf 15906250925)) (node (lf 4161159190) (lf 16175177933) (lf 4161159190) (lf 4161159190)))) (node (node (node (lf 1089541) (lf 68723570860085) (lf 140203907735783) (lf 1089541)) (node (lf 1243006692703223812) (lf 7315497029) (lf 8389615675) (lf 1243006692703223812)) (node (lf 11611185285) (lf 972895731106496662) (lf 3178773) (lf 11611185285)) (node (lf 12819226791) (lf 1099008066618687652) (lf 1376296) (lf 12819226791))) (node (node (lf 2617319431) (lf 1564735) (lf 508967238281003056) (lf 2617319431)) (node (lf 10256777027746147745798) (lf 7449862223) (lf 9445872513900345131228) (lf 10256777027746147745798)) (node (lf 26940786663461) (lf 6376087635) (lf 3260715) (lf 26940786663461)) (node (lf 11879686313) (lf 8781695141208057757862) (lf 131956831289446) (lf 11879686313))) (node (node (lf 22541666164741) (lf 5167947781) (lf 2023669) (lf 22541666164741)) (node (lf 119307280490633) (lf 62128917192781) (lf 1153061709118619838) (lf 119307280490633)) (node (lf 1433773) (lf 1135030266232520908) (lf 3244363) (lf 1433773)) (node (lf 1482805) (lf 16712016103) (lf 1482805) (lf 1482805))) (node (node (lf 13892722831) (lf 126457663250566) (lf 2040053) (lf 13892722831)) (node (lf 10335993998) (lf 5839151123) (lf 17249050865) (lf 10335993998)) (node (lf 15906349229) (lf 53332622934048) (lf 3342701) (lf 15906349229)) (node (lf 1482905) (lf 132507057627309) (lf 1482905) (lf 1482905)))) (node (node (node (lf 2483200005) (lf 12685107381) (lf 140203907735727) (lf 2483200005)) (node (lf 10268876933) (lf 15906513101) (lf 16980599003) (lf 10268876933)) (node (lf 3154452519) (lf 1108003719927611542) (lf 3244315) (lf 3154452519)) (node (lf 16040452239) (lf 61029808365607) (lf 1835104) (lf 16040452239))) (node (node (lf 13355786375) (lf 1564859) (lf 9445818464107210014896) (lf 13355786375)) (node (lf 14429642899) (lf 16040730831) (lf 9335178535360133824700) (lf 14429642899)) (node (lf 468400752277372964) (lf 1126020867820241050) (lf 3244337) (lf 468400752277372964)) (node (lf 16174686377) (lf 1908841) (lf 139654889193596) (lf 16174686377))) (node (node (lf 1677860873) (lf 5839118407) (lf 2007219) (lf 1677860873)) (node (lf 1269907) (lf 62128917192721) (lf 141304359002361) (lf 1269907)) (node (lf 3288703013) (lf 69825498701911) (lf 3227987) (lf 3288703013)) (node (lf 29140413874196) (lf 16712081641) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 792713258540826760) (lf 57179973926920) (lf 17114800375) (lf 792713258540826760)) (node (lf 104463940632718) (lf 14698569875) (lf 17249018081) (lf 104463940632718)) (node (lf 4228259887) (lf 141302345441489) (lf 3285391) (lf 4228259887)) (node (lf 2039961) (lf 1135039063399170220) (lf 2039961) (lf 2039961)))) (node (node (node (lf 10000343173) (lf 1548469) (lf 1080995317645164718) (lf 10000343173)) (node (lf 1237015) (lf 13758931085) (lf 16846119099) (lf 1237015)) (node (lf 6912598055) (lf 123159866687640) (lf 3178789) (lf 6912598055)) (node (lf 62125695672361) (lf 495453140528414758) (lf 2064508) (lf 62125695672361))) (node (node (lf 13356032135) (lf 2089151) (lf 9445818463007429755056) (lf 13356032135)) (node (lf 13745439023113) (lf 16040714383) (lf 69827243532351) (lf 13745439023113)) (node (lf 11879653543) (lf 1567305453124927564) (lf 3350935) (lf 11879653543)) (node (lf 3959857203) (lf 8121032807) (lf 3959857203) (lf 3959857203))) (node (node (lf 84122371432581) (lf 6912794631) (lf 2023603) (lf 84122371432581)) (node (lf 12550627475) (lf 132506252353741) (lf 17249067257) (lf 12550627475)) (node (lf 7315234853) (lf 12913153249393756520526) (lf 3211615) (lf 7315234853)) (node (lf 4228276263) (lf 68727060930605) (lf 4228276263) (lf 4228276263))) (node (node (lf 1204243) (lf 1695949) (lf 17114783959) (lf 1204243)) (node (lf 1351717) (lf 47834326425623) (lf 3187075) (lf 1351717)) (node (lf 7449468967) (lf 140752589619408) (lf 3219847) (lf 7449468967)) (node (lf 4094124083) (lf 62129856897071) (lf 4094124083) (lf 4094124083))))) (node (node (node (node (lf 1204357) (lf 16845856923) (lf 13503521126143398363182) (lf 1204357)) (node (lf 1220629) (lf 6241787981) (lf 2056315) (lf 1220629)) (node (lf 11611218085) (lf 119311441649815) (lf 3293443) (lf 11611218085)) (node (lf 12819243183) (lf 1099008067021586596) (lf 131951596797976) (lf 12819243183))) (node (node (lf 13221666949) (lf 12685058221) (lf 62129856946225) (lf 13221666949)) (node (lf 5838675991) (lf 6375989319) (lf 68727664902236) (lf 5838675991)) (node (lf 127005338427527) (lf 6241869907) (lf 3162411) (lf 127005338427527)) (node (lf 11879702673) (lf 131407143297191) (lf 131956428636256) (lf 11879702673))) (node (node (lf 1677795335) (lf 2105533) (lf 811059) (lf 1677795335)) (node (lf 17593863946248) (lf 6510223437) (lf 69826371108926) (lf 17593863946248)) (node (lf 483373) (lf 15101305037) (lf 3227975) (lf 483373)) (node (lf 12148170899) (lf 7584161833) (lf 12148170899) (lf 12148170899))) (node (node (lf 11610988677) (lf 118211393151111) (lf 1728691) (lf 11610988677)) (node (lf 120958896734348) (lf 1080978823360118928) (lf 141304224751841) (lf 120958896734348)) (node (lf 12684992677) (lf 53332689952801) (lf 3342691) (lf 12684992677)) (node (lf 3355754518) (lf 16175177901) (lf 3355754518) (lf 3355754518)))) (node (node (node (lf 1409359877) (lf 68723570810925) (lf 132507192058063) (lf 1409359877)) (node (lf 1243022085866012676) (lf 7315628109) (lf 8523833435) (lf 1243022085866012676)) (node (lf 12148056197) (lf 1108004270019068054) (lf 3277077) (lf 12148056197)) (node (lf 11745419407) (lf 1099008067021340836) (lf 117659019165736) (lf 11745419407))) (node (node (lf 4764803079) (lf 8523341883) (lf 508967238012370992) (lf 4764803079)) (node (lf 118207768879251) (lf 7449731087) (lf 9445872513900345131196) (lf 118207768879251)) (node (lf 22542605918217) (lf 6376087579) (lf 3309867) (lf 22542605918217)) (node (lf 11879686289) (lf 9076843046387410583718) (lf 136354877866086) (lf 11879686289))) (node (node (lf 1677795333) (lf 178125984538628) (lf 2056437) (lf 1677795333)) (node (lf 972861642219094152) (lf 7584096337) (lf 1153061709118554302) (lf 972861642219094152)) (node (lf 1532077) (lf 53332690034775) (lf 3260747) (lf 1532077)) (node (lf 33538661720085) (lf 15638257833) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 11745222791) (lf 57179973926980) (lf 2072821) (lf 11745222791)) (node (lf 12751945878) (lf 1522266157846519826) (lf 17249050849) (lf 12751945878)) (node (lf 15906218125) (lf 53332622835744) (lf 3211631) (lf 15906218125)) (node (lf 2039989) (lf 16980484301) (lf 2039989) (lf 2039989)))) (node (node (node (lf 4630683653) (lf 1548475) (lf 140203773452495) (lf 4630683653)) (node (lf 12147957909) (lf 14027432077) (lf 16980598971) (lf 12147957909)) (node (lf 56628003282983) (lf 136904298930391) (lf 3211553) (lf 56628003282983)) (node (lf 8781505959783715618958) (lf 56631493189671) (lf 1884262) (lf 8781505959783715618958))) (node (node (lf 13355835527) (lf 17114325179) (lf 8892402629997261095088) (lf 13355835527)) (node (lf 14429642887) (lf 14027448463) (lf 9445872510601273245884) (lf 14429642887)) (node (lf 468396903785332744) (lf 1810525) (lf 3326257) (lf 468396903785332744)) (node (lf 132503030800529) (lf 66528037642343) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 2751602697) (lf 6912860231) (lf 2056439) (lf 2751602697)) (node (lf 1532059) (lf 132506252353743) (lf 141304359002337) (lf 1532059)) (node (lf 4094042157) (lf 69825498701903) (lf 3277139) (lf 4094042157)) (node (lf 32988905898004) (lf 1117024664621465768) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 936845489248256140) (lf 57179973910536) (lf 16712130791) (lf 936845489248256140)) (node (lf 53328528744465) (lf 1761367) (lf 17248952545) (lf 53328528744465)) (node (lf 7449485359) (lf 123709823844560) (lf 3342703) (lf 7449485359)) (node (lf 136351522816152) (lf 1957999) (lf 136351522816152) (lf 136351522816152)))) (node (node (node (lf 13221568645) (lf 16980091061) (lf 1144046262788145326) (lf 13221568645)) (node (lf 1677910035) (lf 15906480269) (lf 1144052860663316666) (lf 1677910035)) (node (lf 6912532487) (lf 136354006220952) (lf 3227941) (lf 6912532487)) (node (lf 62125695639569) (lf 468430992672604198) (lf 2080894) (lf 62125695639569))) (node (node (lf 7305658333200028598407) (lf 17114325179) (lf 1007715) (lf 7305658333200028598407)) (node (lf 18143619768329) (lf 1712209) (lf 69826438225983) (lf 18143619768329)) (node (lf 11342749833) (lf 1567320846287716428) (lf 3178821) (lf 11342749833)) (node (lf 3557187603) (lf 66527500754985) (lf 3557187603) (lf 3557187603))) (node (node (lf 92918464454789) (lf 56630687948871) (lf 2056419) (lf 92918464454789)) (node (lf 103364428988556) (lf 123709085556881) (lf 141304358904033) (lf 103364428988556)) (node (lf 7315365933) (lf 12913288357932669026382) (lf 3318163) (lf 7315365933)) (node (lf 3422871575) (lf 62129722466349) (lf 3422871575) (lf 3422871575))) (node (node (lf 1543675923) (lf 1794255) (lf 16577781975) (lf 1543675923)) (node (lf 29140078370853) (lf 51682885648454) (lf 3195139) (lf 29140078370853)) (node (lf 4228243471) (lf 1859683) (lf 1179664) (lf 4228243471)) (node (lf 4501284810151336230938) (lf 69826572574799) (lf 4501284810151336230938) (lf 4501284810151336230938))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13122dbc25905fd 0x8ec0a945b98912 0x11042624237846e 0x12dc22784b28477) (w 0x12de23e830a8967 0xe3a2ddc2590609 0x78a1c4c38908a2 0x40c0a58231022a)) (q (w 0x13f4281851d0a56 0xe3e00184fb0a02 0x16f622d84610991 0x7922dfc055018d) (w 0x112418045c18886 0x17160dd81e48b87 0xc4a2e3c4930959 0x171a186c30d08b6))) (q (q (w 0x1672189c46b09aa 0x54a2e3c59907c6 0x152a2e4c2350472 0x138c1bc45cb8afa) (w 0x173e1db842e8b9b 0x13022e8c23d0999 0x175617f85d38882 0x2b2289c57d0a25)) (q (w 0x5ec0f140ad8a22 0x6ec0ea417b82fe 0x14461f184b282ff 0x9ec297855f0aa1) (w 0xabc2ea45d78296 0x87c25842ab8556 0x142c29842af88e2 0x125c0a945318296)))) (q (q (q (w 0x25e04b85908bab 0xfa61a583e90965 0xcd22ecc48f0989 0x14bc0a545db892a) (w 0x3b606c80ec8a5f 0x36e17a80db0669 0x7bc09481510395 0xf641c342f583e6)) (q (w 0x177e24484aa8bbb 0x178614882950709 0x127423445e385ca 0x9ec2e5856e893b) (w 0xd5417f45e5880e 0x17a611681e28bcf 0x3ca2f5c1bb03c5 0x5ac1fa45ed813a))) (q (q (w 0x3d22f7c3850716 0x6ec0e840f581aa 0x3641a283348be3 0x54a2f9c2f1092a) (w 0x142210dc21b0456 0xccc24f45098a16 0x20c18482f508d2 0x20e01e80f101e6)) (q (w 0x11a217ac489094d 0x110c0f14309892a 0x127e167836e8667 0x4a2285c2cf06e1) (w 0x8f426845f583e6 0x4a22fbc477074e 0x54a09ec185027a 0xb3c13a45f98936))))) (q (q (q (q (w 0x17f602c85fb878e 0x48c21d858f0b46 0x9ac15985f5030a 0xe8c1d3803d04a6) (w 0x17d612985fc8b1f 0x17fe1aa80a70609 0x29c300c1bb03cd 0x180c2fa858a8c07)) (q (w 0x10ec2ff85b28c07 0x614301826b0566 0x44c12981ef0252 0xf1c09c45b3807a) (w 0xe8c1d385b28c07 0x20a2c7c1f30b1e 0x4a40a8818f031a 0xf423b858f03e6))) (q (q (w 0x160c23684a1074a 0x140400140838bee 0x11b41c243a58a06 0x6340c282488a03) (w 0x140e06b80ee830b 0x12722c7c053018d 0xa34253449d85e2 0x13f42b483e08b67)) (q (w 0x54a302c27b0a92 0x35c07246078246 0x182e0dd81d28c13 0x78a295c52b0295) (w 0x153413d460d888e 0x89c10a81528a9b 0x183e0318170842b 0xa308c3f1070d)))) (q (q (q (w 0x3ba27dc4fd09f6 0x29c18144fd81aa 0x185605180c68c27 0x10d230bc08b0191) (w 0x16342fe85990b8e 0xf412981f3027a 0x12842c183a70746 0x11240f343a389d2)) (q (w 0x16621d3c0a70606 0x20c2c185f509e6 0x1632041c3a30b3a 0x20e04183a383e6) (w 0xdba2fac06300ed 0x7d4041461985a2 0x186e06580f28107 0x816103820508d1))) (q (q (w 0x81e1ee820f0951 0x172e13d85cb0ab9 0x180a2fbc5f70b3d 0xa6c1c3460380b2) (w 0x20c27a85aa8c3b 0xb4c218461f8bee 0x17dc26e861e8c43 0x187e02c80c48bef)) (q (w 0x188e21d82950869 0xe6a312c2650639 0x18a61818627888a 0x39a315c3f90981) (w 0xbc4185462d80c6 0x85c11081528c5f 0x18c615c841e842f 0x175a0b4c16901cd)))))) (q (q (q (q (q (w 0xe7a319c403080a 0x46c1d04635888a 0x18e624484c08c6f 0x9da31dc2530765) (w 0x18fe02b863d85a6 0x12c2320c6350605 0x35c10446438692 0x191606b80e28413)) (q (w 0x165a323c3e3095d 0x18e2324c59907f2 0xecc1eb464b87f2 0x142628480028c9b) (w 0xc0a327c05704ed 0xfe4216465184b2 0x132e2fc84ca8ca7 0x19562bf819f0b31))) (q (q (w 0x130a32bc3830751 0x10542fc46598912 0xe3232dc4d1099a 0x115c268465d88be) (w 0x11bc30844cf899e 0xaae1ad82aa89a3 0xa283c5070005 0x141400144ff89fe)) (q (w 0x1416293814a8007 0x52a293c5290295 0x152413d414b8a5a 0x14b62a5827a8a53) (w 0x9ea2a4c54f04f5 0x154c13d454b8aa2 0x153e2aa82ee84f7 0xe02177c55705dd)))) (q (q (q (w 0x159c1c045518ac6 0x15562b083808aa7 0x14121c0c5650701 0x15ec29445058af6) (w 0x13fe2be84fe8a53 0x14b2293c57d0a4d 0x15f42aa452d8afa 0x147e2bc851e8aab)) (q (w 0x151a2a0c5790a81 0x15e42a745478af2 0x15462bc85508a9f 0xa2abc5750ae5) (w 0x15d40a540038aea 0x15262ba85488297 0x150a28cc55f0a31 0x157c28345438abe))) (q (q (w 0x152e2af854a8a0f 0x14da28dc53d0a35 0xf1c31f45378a7a 0xbb412d83a48a7b) (w 0x18822afc301060a 0xb3c13b45618786 0x12c40b285d48ac7 0x124c26645658966)) (q (w 0x6bc0d381528acf 0x15d604f83a48ae7 0x9ea2bcc3510bb1 0xc42166c2c5059a) (w 0x2d4042457b88c2 0x3540e3808585e6 0x70c0f241c78126 0x159a2eac09f0afb))))) (q (q (q (q (w 0x11240f245d988fa 0x136411e85d88c23 0xe001850e8bb3 0x79a287c11b073d) (w 0x13642b346218232 0x197e11e82488c7f 0x31a2bac0a30ae9 0xfe4215466180b2)) (q (w 0x141429c82108cc7 0x8cc0a5853a8423 0x92229dc1fb0467 0x7042254665845a) (w 0x19a624684aa8ccf 0x2a335c47d09a5 0x130a336c0b5016e 0x131a337c17502ee))) (q (q (w 0x922338c17502ee 0xccc33746738b92 0x197a199c17502e6 0x1414299467589c2) (w 0x78a0d1c1a30a67 0x78a33bc1c1045e 0xc047467982ea 0x23e24884c48007)) (q (w 0xd5c1b782a50981 0x19f616082748cf7 0x2a33fc07f0005 0x16406446818052) (w 0x11602286148d07 0x79a342c015026d 0x94c1864687825e 0x101a345c09d0d13)))) (q (q (q (w 0x1244261468d8ae2 0x196c0d882488d1f 0x5c2348c4e1047a 0x134a1f5c06307d6) (w 0xd14140469388be 0x125c25a434b8696 0x1a5e11b865a8d2b 0x8dc265469989c2)) (q (w 0x132e27081b10352 0x92234dc23d099d 0x125c257469d8372 0xd5c1a8854a8d3f) (w 0xd5c1a8854c8d43 0x1a96205842c8d47 0x1a9e0d881a902a5 0x1aa604e82530629))) (q (q (w 0x4a2355c48b094d 0x1ab61d783a90322 0x1da357c2f30015 0x1d20d5c1ab00d6) (w 0xad420f46b180d2 0x15d408f81e68d67 0x1ad6297852b0a0e 0x12e41d485f70755)) (q (w 0xae413645f788ea 0x186607b86188d6f 0x1ae623d840d0995 0xe1a35dc6350b6d) (w 0xeaa35ec3e70216 0xe1a041c3a90106 0xe0c28046bf8706 0xe0c04146c1879a))))))) (q (q (q (q (q (q (w 0xc02041c477079a 0xffc26046c3814e 0xaae15582b08d8b 0x159a158c3ff04aa) (w 0x137426646c788ea 0x1b2e02a863c8d93 0x11a6236838308d1 0x1b36267819501e5)) (q (w 0x1322367c46f0961 0x12b2368c47b081a 0xc42369c3e308de 0x5ac088431188fe) (w 0x1b5611284b282d7 0x1b5e112844d0961 0x12ba209c413099d 0xfc423784930446))) (q (q (w 0x12be28f81028447 0x33a36cc3ef0969 0x6e04a80e70036 0x190a067c2d906f9) (w 0x1354363464389ce 0x1b1e1e6848489ab 0x1b6e185803b061d 0x121236ec34706f1)) (q (w 0x13c623c831709e2 0x1b1e23b846d0d8d 0xc520ecc1d9070d 0x118436d426784ce) (w 0xf8c34f46df88ae 0x1b860b783f48d3f 0xdda323c46f0c8d 0xd0c19a46e3868e)))) (q (q (q (w 0x1b6e17886da8dcb 0x1ea234c47708d1 0x79a170c2e100ca 0x9a435746e78b86) (w 0x1abe23f830d061e 0xea20c5c18b083d 0x11fc13546e988f6 0x9ea375c3ab075a)) (q (w 0xec2376c28f064a 0x175a377c40d08f6 0x442378c22f0462 0x14040b386f38052) (w 0x1444256845f070e 0xdba37ac4e507c6 0x12ca37bc275017e 0x1a5237cc22509da))) (q (q (w 0x133234ac1530436 0x1bee230845b09ae 0x1bf605385c303c9 0x12b40b6820102a5) (w 0x142437644ad8962 0x12ac0e984a9002a 0x11f431746ff83a2 0x1c0e10784aa8e03)) (q (w 0x40a1f9c3f30719 0x141c28f80ab0c42 0x1072382c52f0a56 0xc0a383c195057a) (w 0x1c2605581e70066 0x3222e9c5d30601 0xa34137405380a6 0x1c361fb84ce8e17))))) (q (q (q (q (w 0xc5214dc29b04a1 0x1c46269870f88c2 0x1302389c461061d 0x1baa38ac48906aa) (w 0x9aa38bc3ad0566 0x1c6e1d587198572 0x19ec15084410bcd 0x12161ea84848543)) (q (w 0x10d421e82b50841 0x1c7601482508bcf 0x1b8238fc22507d1 0x136411146e1853e) (w 0x1c7e276871e8447 0x1b220dcc1b90ce9 0x11bc34f447588ea 0x1b2623686f48d3f))) (q (q (w 0xec2158c35b0561 0x1b221d6c3ad08b2 0xb0c15843b187aa 0x1b262a9844a8563) (w 0xd1624a8345055d 0x1c7230fc0a70c3d 0x28418146f58532 0x1c8e12c872185da)) (q (w 0x78a392c31f06f1 0xe72393c1fb03fa 0x5d60bb81750c1a 0x312306c2590735) (w 0x15741af4729814e 0x70c0f3472b8a5a 0x554082472d8152 0x1cbe23e8314820b)))) (q (q (q (w 0x1cc616e834706f5 0x1cce0b9817d085d 0xbba362c4410d89 0xd64260432d865a) (w 0x1704261448f891e 0xd641ad85d68b83 0xb7c16c82808e6b 0xdbc143836c8e6f)) (q (w 0x164c18d85828e73 0x24404a800a8637 0x141c29281208123 0x14962a4855a812b) (w 0x156e08185070a41 0x9ea39dc2cf085d 0x111c1ce473d8a12 0x1d0608d873f83ce))) (q (q (w 0x1d0e08e82310bd5 0x5b60b7816d01cd 0x5be29485590679 0x542ad432b8656) (w 0x10aa2adc1d103a6 0x1d161ff84c10546 0x11fc0928269075d 0xd4c1a7854c8e8f)) (q (w 0x18ee089863a8e93 0x1d2e0dd80a703c9 0x1c761c2871d070d 0xeaa3a6c3550b71) (w 0xf41d4474f8796 0x15442a647518756 0x1d5613583b28ea7 0x78a1cac39503c5)))))) (q (q (q (q (q (w 0x4e23abc1bb0236 0xfe439d47598236 0xf742eb475b8776 0x1d7e08d86008ebb) (w 0x9ba3b0c20d0c15 0x94c1d6476384b2 0x1d9e05386e68ecb 0x184a3b4c02704a1)) (q (w 0xe123b5c1e70892 0x112a379c3870de6 0xc641be476d85da 0x1dc605483008edf) (w 0x1dce05386110c25 0x1aea056c4ff0159 0x2ac32046bb84b2 0x46c35d464184c2))) (q (q (w 0x1dd602c813a8d77 0x12a23bbc2f90895 0x1bdc18247798912 0x1bde16782590772) (w 0xdaa3bdc3390c65 0x9b23bec2cf06aa 0x22435a477f806e 0x15d429547818116)) (q (w 0x1e160de81d08f07 0x130233bc6770345 0x15a23c3c3570806 0xa2c1b847898a0a) (w 0x3ea3c5c2c704ee 0x1e3e297878d8a32 0x1e4608d8059026d 0x4e23c9c05904ed)))) (q (q (q (w 0x4641d2479582f2 0x8bc34747978a56 0x122c19284a68f33 0xdbc19c82cc8f37) (w 0x294284479d86da 0x83425440a18142 0x100429540a5891a 0x1e860ab85d68f3f)) (q (w 0x1e8e21781590855 0x29c017802d0ed5 0x1e962938522805b 0xf6c25382870855) (w 0x1e963d281208f4f 0x1b523d4c3db0855 0x7a236ac4ef0692 0x10fc1ce47ab8226))) (q (q (w 0x1ebe1fc862b0f5b 0x84e28285390425 0xe9229cc2250491 0x14ec37f47b18156) (w 0x12be257852a8dff 0x10c2320c11f0c81 0x6409d47b382be 0xca6194844a8f6b)) (q (w 0x12a23dbc2a90c71 0x55c21844a9891a 0x4dc08281388f73 0x3ae06b80ea820b) (w 0x196a3ddc1570425 0x1c92110c6910442 0x1ed232dc4ef0692 0x3c34246918026))))) (q (q (q (q (w 0x3c00a813a8d0b 0x1ef60ac813a8f6b 0xe3a3dfc22f011d 0xfa1c7c1bb01fe) (w 0x7ec262403f80d2 0xe0c37447c18922 0x112a3e1c3cb081a 0x66c29547c58702)) (q (w 0x8343c247c7833a 0x1f26271837a8f0b 0x10c237cc3e30df1 0x1f2e166827b051a) (w 0xe82040c0a90101 0x1f3608d8757097e 0x79408d84bd0d91 0x10343a747cf83ce))) (q (q (w 0x1f123a7c47b0706 0x148225dc4bb07f2 0xf2c1c245218a86 0x15f6054857c8f8b) (w 0x133a3e8c3f10221 0xe7c1fb84470bd2 0x1f123e9c11b0c6e 0x77422547c58706)) (q (w 0x102c0cd84308fab 0x96c18147d78856 0x1234333425b8156 0x1f6604e86508ccf) (w 0x1c223edc6f10e55 0x105410b47098376 0x13840da84cf0cea 0x10c13a4415847a)))) (q (q (q (w 0x133c38380f28087 0x1b3612086cc8fbb 0x38c03180d702a5 0x8223efc21b01ce) (w 0xff4217445588aa 0x1f860bc812087fb 0x9da3f1c4010985 0xb5c1bd47e5850e)) (q (w 0xa1c13747e789d6 0x1fa63538248850f 0xf4e1e9871b075d 0x604108c15f0421) (w 0x134608384d08e37 0xa023f5c4110755 0xde439882d70686 0xa2413742d786fa))) (q (q (w 0x1fbe1f881528fdb 0xe2c1c380270535 0xa6e1ed875c804f 0x1d761a183470501) (w 0x25223ac23d08e9 0x36414047338e66 0x1fce12885ee8fe3 0x1faa3fac34906f1)) (q (w 0x117c24b81530c0e 0x1fe602380c48fef 0x134a3fdc3f70759 0x2a3fec0f30e0e) (w 0x10fc30647ff81aa 0x20060bc853a8c1b 0x140a3c4c78907c1 0x11dc1e9423f847e)))))))) (q (q (q (q (q (q (q (w 0x98412f873c87a7 0x1fee12987fa84c3 0x9d2401c15b0425 0x4041c7480585a2) (w 0x1f363e682fe871f 0xeaa403c2250c85 0xdea404c41b030a 0xb44327480b8566)) (q (w 0x1c6638c86ac901b 0x14a2c7c0f70b1d 0x14c43e7405381ee 0x204611b8566901f) (w 0x442403c46b100d 0x88c408481382ce 0xf2c38f871c8447 0x1c761c1846f07c6))) (q (q (w 0x11bc1c287d10715 0x204634f86a68fa3 0x86a40ac4190755 0x205221ac4350822) (w 0x205623d81530c0e 0x5863798161070d 0x1afa3fdc1130ff5 0x125c3f746bf8796)) (q (w 0x205e1dd86528fdf 0x1c6240cc38f03a1 0x1fbc259481b800a 0x1f423f7c21b0962) (w 0x207600287d184a2 0x1cea024c0490bf5 0xd243f7481f878e 0x208e07f81d09043)))) (q (q (q (w 0x1c403781950ea9 0x1d5627185d080df 0x194a321c46b0c85 0xefc3ac4653876e) (w 0x2060e180808eb3 0x20823f7c46f0fdd 0x63c037482188de 0x5d608e817480df)) (q (w 0x2020c7c23d0441 0x13840c7408185da 0xb24028873c831f 0xf1c1e085ac8443) (w 0x1cf60af842c8b5b 0xf1c137822104e5 0x209608081d48443 0xe0c1e684170bed))) (q (q (w 0x117c22884b08bef 0x209e16c83768963 0x159612481a70ac9 0x3ca150c2a106dd) (w 0x61c0a9482980da 0x1acc15983b2830f 0xcbc28980d28d67 0xfdc3b2877281a7)) (q (w 0x29c3d580a70b82 0x148c0698300865f 0x25409082ed0102 0x5e4023804f03f6) (w 0x1d2c0f387290c16 0x252040c0a70376 0x2042c840d385da 0x174a090c12b0722))))) (q (q (q (q (w 0x17fc37385138ff6 0x5fc34380808ecb 0x162a343c0a70376 0x48439486870c3e) (w 0x8c406941218722 0x29c37e86e70602 0xd54053876481a7 0x48609085828b17)) (q (w 0x79c343c0330609 0xf0c21547658156 0x157c154868c8f57 0x1ffa2afc3050ba6) (w 0x1a3607180e700c2 0x8ea3fdc28504e5 0x157c2e983010302 0x1ffe08c80028abf))) (q (q (w 0xcc2ff865b0b29 0x79c17b812b012a 0x1d2c11881bb014e 0x1c1607f87049057) (w 0x224045882b03ed 0x34a090c1210722 0x34e05386e70d0e 0xa02090c1210b21)) (q (w 0xf3441083ef1012 0x201c36a84b1092a 0x16542738349044a 0x1b1a258c12108ee) (w 0xd8417b8687863a 0x48609084b109d2 0xa02258c1bb0e09 0x8b431f40db81b6)))) (q (q (q (w 0x4842cf847b0e96 0x10a31fc5910243 0xbac180404385a6 0x160a403c3590e0b) (w 0x1434046463f8c7e 0xf7c3cf408d89f6 0x1f1c1648431085e 0x540e843df8a9a)) (q (w 0xbb43b8450d811a 0x1e7e03f808c8ee3 0x1f1e11881150bd5 0x1dc43e781790a61) (w 0xbb4054872d0afa 0x182c0ad81bb071e 0x2ac31047cf82fe 0x1f3e0dd87cf0c43))) (q (q (w 0x46417d85070975 0x1a3c3e081e50afa 0x4043e7822f0e4e 0x12ea393c1bb02fe) (w 0x1a3c0f284c505f6 0xe3c283822f0922 0x182a347c1bb0c42 0x186a286c1bb0a1a)) (q (w 0x1724140837900e2 0x5b41f787ef01b2 0x21c1a484b301c6 0x82c0f8858d0e4e) (w 0x1c62cc84ef0b22 0x15f43b8822f101d 0x3fc34782ed0152 0x1f1c30581d1002a)))))) (q (q (q (q (q (w 0x16342cc80710376 0x164431f859503e2 0x1c7c3f880e280e3 0x82c04383490fce) (w 0x186e23786be8967 0x5fc35fc0fd0b8e 0x74238fc4230942 0x6ec38f84b30d7e)) (q (w 0x165425080710846 0x12b2038c5910b3e 0x104a120c4930482 0x46c1d34413847a) (w 0x46c12c83a68927 0x12b6116870c874f 0x12ce05387730c52 0x14441d8845f03b1))) (q (q (w 0x7661ea83e30da6 0xa021d8c0870189 0x18d43e646bf85ba 0x18d608d82590792) (w 0x1ed238fc22f0a5d 0x1dc4393c08d0f76 0x1dc411788188f77 0xe3a3e0c1bb0c42)) (q (w 0x1f040e88621011e 0x1992047c1bb0ee2 0x46c3d746658332 0xcfe292833e8f5f) (w 0x185a292c5c30ec9 0xd5415045c3809a 0x13040c084068543 0x1f36220823b0f83)))) (q (q (q (w 0xe341c4838307ad 0x4ec12583d901fa 0x67c02b864f0862 0x1ec605487b08c9f) (w 0x93a34dc4d90d35 0x202613a826f0026 0x203e04580890a11 0xcfa40cc1f10c7d)) (q (w 0x1bea39cc36d0e72 0x1f52120c4d70482 0x194225ec5c1097a 0x55432945c18c22) (w 0x18a40f083a08c23 0xfe430684c28ca7 0x16ec25f86288c1b 0x9ca37dc0a70ee6))) (q (q (w 0x157427f824d009e 0xbac156835f0e56 0x19043098629060a 0xd7e3918259014e) (w 0xe6a198c3310699 0xf8c36a434d877e 0x103e20786568737 0xe922aec3cd0751)) (q (w 0x4543cb46138116 0x1cae14683e08caf 0x22c32b857503cd 0x11523cbc1bb0112) (w 0xf40944455889e 0x8223eac3ab0752 0xde2104c45708ba 0x125436748218682))))) (q (q (q (q (w 0x31c35482748d9f 0x12042f987248d53 0x11f43aa47258682 0x1c431a85969057) (w 0x7c43aa858d0b3e 0x164418c859306c2 0x12541a082af0dae 0x15fa157c8210e4a)) (q (w 0xfbc36a463580aa 0x94c1fb864c8dab 0x1b5e15982808c9b 0x1c9627783190fe9) (w 0x1d8a2bdc4570af5 0x99437447558772 0x3c06146e9882e 0x7c0a14763818e))) (q (q (w 0x157200fc1090716 0x1d3a0a1c4770706 0x208a2aec7c3007a 0xf443fb47f5841e) (w 0x208619c827a8fef 0x117622e84670615 0xe2a233c2d30c9d 0x122c14d4823879a)) (q (w 0xd642db482d891a 0x5ac280482f85d6 0x5ae1ea846d0716 0x1b8a30dc3e30c35) (w 0xa2c14346e385be 0xd762e5835c850f 0x1c422e5c25704dd 0x3cc23e82bb057a)))) (q (q (q (w 0x47c12e83a0857b 0x1c46159826c823f 0x6823b7c4e30edd 0x202c13545338a66) (w 0x20c6058830c9017 0xf6c25348338632 0xea40c8841e906b 0xeec3d74191875e)) (q (w 0xe340b38168875f 0x22427f416782da 0x5b612a854a82d3 0xb1c3d7c33b06e1) (w 0x103e132840e906f 0x1d2242c4f30909 0x31a41cc07b056e 0x184a41dc0470062))) (q (q (w 0x11c30a46138112 0x1c5e38b843a8c2b 0x1dd241ec20d0cad 0xa1412747758792) (w 0x11b41c18822850b 0x55c0aa81d69047 0x19b633686ae83af 0x12f241fc3170d8d)) (q (w 0xbe639f82f9072e 0x92215dc2bb0efd 0x70432b4397842e 0xf1c0ce8430897b) (w 0xeac01e880a8caf 0x11dc1e683830286 0xeac01e813c8287 0x13d441f403d8752))))))) (q (q (q (q (q (q (w 0x6a410d8810827b 0x103e23f840e8e7f 0x1c04136c6db04d9 0x1b5e36b830c8db7) (w 0x1c0602780470749 0x1dfe3e1855d04d5 0x12da3e1c4e10da1 0xace15a82b30b7a)) (q (w 0x103a25bc4ed0e7d 0x1f04262440f8796 0x1304154826e898b 0x98a39fc3570582) (w 0xbe1378277005e 0x98e1ab82c106d5 0x7ec253871b0c71 0x9be24485b90bbe))) (q (q (w 0x177e1c183cf0e8d 0x10dc21e84e10841 0x1c6e23e86988843 0x212188c2690621) (w 0x3dc2df408581ba 0x9d4142827281bb 0x15cc10b86088b7f 0x2dc13341a7834e)) (q (w 0x18260c9841e84cf 0x13461c183cf09a1 0x8e011829d04a1 0x61a0b4c08b02d1) (w 0x5fa0b1c20102c6 0x61e30b808b0022 0x3ae2b9823501d5 0xc22100c4730d79)))) (q (q (q (w 0x42c1f9423585e2 0x264005430988e6 0x204c07343f38126 0xa7c14e86c08d7b) (w 0x12ac0fd8210853b 0x1f1437a861a8423 0x112412d429f87c6 0x7943f081e68c37)) (q (w 0xbd412687ec8deb 0x18cc29782870a0e 0xe543334633880a 0xd6431982fb0382) (w 0x9642dc857d0b82 0xbac31942fb8c82 0x8bc25f87710b6e 0xbee12c864105f6))) (q (q (w 0xa1c17a82890e15 0x16e40c08638850f 0x170606b80f0872b 0x212209c4e10825) (w 0x11b424240858392 0x76623681d8890b 0x1fda120c4530481 0xee4306445388ae)) (q (w 0x18361df86368773 0xf7a319c3c10f21 0x4ac23343df878e 0x193e1e3864e88cf) (w 0x1b421a1c34306f5 0x112a385c4df0932 0x5742f847478ea6 0xbd23a9c20f0ef2))))) (q (q (q (q (w 0x14a42ac829b067a 0x4d633c81348a53 0x19e60fe81fb03c9 0x13b41f1865d0c8d) (w 0x18c072479188de 0x1f0611c85c9042e 0xdea278c3d509e1 0x1f861a487c589de)) (q (w 0x18e23dbc2a70f6d 0xe82151c2a50546 0x17e2152c1790302 0x1b7436b47ed8832) (w 0x36437246d786fa 0x1b961cc85d28dbb 0x64c135803b01e5 0x1be31882b900de))) (q (q (w 0x1ab413e80050fe5 0x1bc0c9c3830322 0xae624c84cc80df 0x49c1d68037032d) (w 0xb343d740378796 0x1e741a9834f04f6 0xe561aa83948f3b 0x14b438087fb04e9)) (q (w 0x1026204856f0ae2 0x13c2296c2550cf9 0x111c28744f188da 0x1ebe2fb877e8cfb) (w 0x846244821105e9 0xe860b981770741 0xcec1b58289094d 0x1fa627687e88fef)))) (q (q (q (w 0x195a3bac1990ee9 0x104c3bf465787ba 0xffc32b86f08eff 0x1ee43bc47fb859e) (w 0xdaa3dcc29b0de2 0x1fe2162c2c506a6 0x56429947f98146 0x4d20acc42b085e)) (q (w 0x7b42c84135822a 0x85610a85908a67 0x16ca10fc21f0b21 0xf2c10045b38516) (w 0x11ec15c42018706 0x70411781fe8573 0x186c310480b8922 0x204611c82168c37))) (q (q (w 0x8ee11d86c50de1 0x15cc0d785c90b81 0x12f60e184bc8b83 0x16421ccc3990bfd) (w 0xf9c2f341ef83de 0x91612285c90472 0x4da219c43302c1 0x28c1c7817f017a)) (q (w 0x17ac3af822f013e 0x1fdc37845e78236 0x1b1624487530b72 0x101408e81750305) (w 0x15d208ec23102f6 0x834334417b830e 0x19e40bc88028307 0x1db2202c1e703ca)))))) (q (q (q (q (q (w 0x89434e41bf837e 0x1a9c10b86448cd3 0xcec3bd41a98352 0x2438c87d48c8b) (w 0x94088809b029a 0x261e6838308ee 0x26e27984dd083d 0x8d233cc4e90d8d)) (q (w 0xa7c36941cb8396 0x762229c4d108a6 0xf421d41d9853e 0xe1c08786f28877) (w 0x9f42f783f504a2 0xea40a6812704d6 0x49e1c187d50756 0xa4404d843d083d))) (q (q (w 0xa40a6825104fa 0x11b428081610de6 0x26e23681d88053 0x7660e980890ab5) (w 0x10aa135c2b505c9 0xa5c1354291878e 0xa5e05b831084d7 0x37a188c5090f39)) (q (w 0x5ac3f940df8662 0x72a0b5c00504a2 0x9f440e4007800e 0xe0c318841f0d5a) (w 0x9460f585908397 0x149213ec34f0e09 0x80c26a40ab8156 0x11a2101c46b046a)))) (q (q (q (w 0x2a0e4c4970392 0x10cc01e40b38166 0xdcc0a1403d8706 0xf341c184770876) (w 0x7d42c141438d8e 0x79425e81e8846b 0xdce20f87d48663 0x1aba1fac417099d)) (q (w 0x83c41e40b38166 0x1aba0e8c1d1082f 0x72a057c0b3015e 0xf3423b85f70836) (w 0x5860b281608167 0x1da0b2c61d1045 0x1de0c5841f032a 0xe0c093881b0fe5))) (q (q (w 0x38403082e68397 0xe0c0b240e18fe2 0xb2c13d4165879a 0x70c12d800284f7) (w 0xffc14d41c38892 0x1e00387d084b7 0x7bc0e681210b25 0x2a090c2350172)) (q (w 0x26a07ac30701ea 0x26e23584e508a6 0x6440ca801f01e9 0x54c375818b0c12) (w 0x13442ef88150c0e 0xf341c1846b08ee 0xa0200fc1210136 0xc4c1b94007800e))))) (q (q (q (q (w 0x1b043798299029a 0x11dc00f800707de 0x48423581ef039a 0x1e04d83cd0706) (w 0xfbc20f82030501 0x73423b86f30faa 0xf341c1846b03de 0xcd200fc151029e)) (q (w 0x11dc17882050696 0x1c24b838308d6 0xbcc0e440f58242 0xa040b281090016) (w 0x1c00f85df01ea 0x1e04d812108d6 0x18941d481f30165 0x11dc11a80b9062e))) (q (q (w 0x73404d83cd0706 0x19e4090800703de 0x6ec0e881e6800f 0x26e0b08248803f) (w 0x1a3203bc5e300ed 0x26c2fc40b3810e 0x106423a823d042e 0x11b40f781cd09ba)) (q (w 0xe1a04dc3cd0706 0x11b40f781cd0052 0x1a72014c3cd0706 0x10441f382170b92) (w 0x99403b40f589e6 0x11dc07a81930dc2 0xf341c1846d000e 0x166203bc09b0052)))) (q (q (q (w 0x85c33940f58522 0x13cc01e841107ce 0x1dc2bf82d101ea 0x11dc04d802907b2) (w 0x11b41b081ef039a 0x4ac04183f7079a 0x4f42ca403d8746 0x26e08986ee80ef)) (q (w 0x1af201ec03d00ed 0xa7438c8009000a 0x72c093834702ca 0x7bc0e682350172) (w 0xe0c236803d000e 0x1623b81f3079a 0xa438c83e502d5 0x7cc00287af0286))) (q (q (w 0x13d42368383079a 0x1c0f781cd08ee 0x13743434005807a 0xf400282350172) (w 0x2e418e84848013 0x11dc01e8005046a 0x240f9806f0053 0xe0c236800708ee)) (q (w 0x142d08083079a 0x5a40614005807a 0xf4c01586f50a46 0x6ec1c881e70226) (w 0x1405382f703de 0x262c68383046a 0x45429587970c3d 0xae0dd80a703ce))))))))) (q (q (q (q (q (q (q (q (w 0x1405386610011 0xa341274009846a 0xb4c1e3853d0862 0x153201ec0fb033e) (w 0xb3c296840b0f52 0x14fc33382eb007a 0x13ec28b856f0702 0x8bc0b483a50a0e)) (q (w 0x1640dd874b0c42 0x187c0458089078e 0x6ec3fa802b0292 0x7bc00282350722) (w 0x1c2ce83a30012 0x6ec3fa802a800b 0x140148598800f 0x2623c862e800b))) (q (q (w 0x63a014c21d0b21 0x2d427e402b88fa 0x22c062403d847a 0xbe437d406f809e) (w 0x1de05383f90c56 0x1e9c1ad82310a51 0x123c31c86590f32 0x19c421740838912)) (q (w 0xd438840f58802 0xaec03185f500ea 0x48613f86da806b 0x1d2093c7230e01) (w 0x1fc209ec0f102c6 0x3be41480ef0dc6 0x10ba0a1c44f0cb9 0x7620a4c4010cde)))) (q (q (q (w 0x1224103820d037a 0x5460f68070829f 0x58626c847b0445 0x12042ca81510cb5) (w 0x8ea0a8c16105ee 0x158c1268691033a 0x16641ef83a500a2 0xfdc08983ad0796)) (q (w 0x174c37382530552 0x2ac180830504fa 0x58e1aa87bf0ee2 0x1f3c04787c70f75) (w 0x29c2c181ed0b22 0xd540b180ab0f7e 0x5842cf84a102a2 0x23c40c858c811f))) (q (q (w 0x23e047858d03d6 0x2ae12c83bd0df5 0xfa403281ab0435 0x13ac3f383430502) (w 0x1f020a8c34905c6 0x17240d785f501d2 0x1c41dc859681d3 0xa042f9859302c3)) (q (w 0xd84413837705be 0xd242cf8599045a 0xd840e6816082c7 0x5862cf85930b32) (w 0x8a40718097063d 0x135c27381610b22 0x8b406c85f30686 0x1cdc3e241618692))))) (q (q (q (q (w 0xdd40b041658692 0x59406c834501e2 0x5862c8815100d2 0x5840b2c3f30d19) (w 0x5861a485910452 0x90403886510b2d 0x176c2c9809d05d2 0x1cdc06c85f301da)) (q (w 0xd241b080690fc2 0x4f20b0c161039a 0x38410d801d00d6 0x166c005864300c2) (w 0x1fc424a82af01b6 0xb7c1ba82d90e6e 0x1f840b081510692 0xecc0558596803b))) (q (q (w 0x160c01d80390c12 0x1a404b80ed01e2 0x1644114816501c6 0x135c2cf882702a2) (w 0x164c1bc84e70b36 0x176c232845b0be6 0x741bb873701b2 0x1f64077403b8692)) (q (w 0x73403881630b2e 0x176c2c982e90076 0x1cdc26b80d90be6 0x54400e837706f2) (w 0x202200ec3610692 0x15040fe84250eee 0x15341c084ab094e 0xd6439a854b02de)))) (q (q (q (w 0x10041fc83c30562 0x1fec294403b8912 0xb3c32b40718802 0x9da04bc5d70a52) (w 0xea06dc5b30592 0xac42008097028e 0xaca01dc35906aa 0x164204bc76f09c6)) (q (w 0x76c2c840e1844e 0x3be239859081db 0x164204cc0990b21 0x11c42c840938126) (w 0x4f60e2859081e3 0x16420a8c2190b21 0x43c2c8410b8216 0x5860e681f6821f))) (q (q (w 0x1642088c1cd0221 0x73431f4163838e 0x5ae184859082cb 0x165a0c5c2010b21) (w 0x64e2cd8191800a 0x1dbc04b81210d7d 0x16640b0847d0632 0x85433a41958256)) (q (w 0x6c40a68423032a 0x4820cac47d0d32 0x67c09d41218632 0xab41ae413b878a) (w 0x6ae24484c30b72 0x6be15187b704e9 0xe220dec5750189 0x9d422881130c9a)))))) (q (q (q (q (q (w 0x92c07e83d9085e 0x158416984670272 0x67c02b863d0276 0x4ac1e184230902) (w 0x4e431d827480af 0x4ac24081608277 0x79c3e38782838b 0x8bc1c741c78376)) (q (w 0x72e04588248393 0x3fc2f5822f038d 0x19bc3d041c78202 0x1d14216879b03f6) (w 0x1e9c31c86590ef2 0xf442c541cd8912 0x10542cf80ab0b2e 0x162a0e8c58d0b26))) (q (q (w 0x1b9c08d85970796 0x7442c98355014e 0x1b9c289830483a3 0xc7c27b82d683b7) (w 0x165424081eb8172 0xedc03b41d183a2 0x7b61e1859880ef 0x29c19784bf03b5)) (q (w 0x1c5404141db879e 0x1efc17580708107 0x36c01d86fd0602 0xffc053848900b2) (w 0x20c0ed858d0106 0x7b424480770b2e 0x166201dc5930846 0x78a01dc03b03a2)))) (q (q (q (w 0x46c1df82590cfa 0x1664229858c80e3 0x64c1e183c908de 0x164c04784ef0b2e) (w 0x196203bc1930b2e 0x1c6c2cc41d18de2 0x126426441db8b3e 0x63c2cf41e388fa)) (q (w 0x118c3b480ec831f 0x144432387910532 0x7b6077821f09da 0x173207fc0ff0f79) (w 0xc520fbc76f0526 0xa3c1f041fb8162 0x5f40c085ea83fb 0xf140cd842f0303))) (q (q (w 0x51c0fe80a48403 0x80e0cd83fc83fb 0x1d9c2ff86e501a5 0x34e0458355014e) (w 0xbfa102c4590d25 0xd4c1fd825f0c4e 0x8663b18310842b 0xe9210dc3550ba5)) (q (w 0xbac361421d8112 0x60426142238bca 0x18404c80e6844f 0xde4123801a8133) (w 0x2be18c80b1015e 0x22114c2cf0f55 0x2623c831704da 0x5ce33781730f59))))) (q (q (q (q (w 0xe1411dc681070d 0x1413f80088483 0x92e08780ec8013 0xc62f580310b89) (w 0x37e011829901bd 0x16da126c1f10b19 0x1f4c222859f097e 0x1634038860d0a1e)) (q (w 0x1dc12c83bd03e2 0x160c27787250b26 0x1de0fa859a80e3 0x1632038c0710b06) (w 0x166c2c981f3074e 0x195430141f180e2 0xc5c067811b0b32 0x13bc27881f30b1a))) (q (q (w 0x8e40cb40cf80e2 0x8943f78185034a 0xd241bd82b7056a 0x65e05c816109de) (w 0x64c0f880cf00e2 0x1c42408196819f 0xd043674071819e 0x13bc11286d50502)) (q (w 0x9442c6407180e2 0x15fa0cbc3c9019f 0x740f8c59908ce 0x65c128858d0736) (w 0x1c407881ef0b36 0x7600e857e80e3 0x15a078c231044d 0x4ac240864f089a)))) (q (q (q (w 0x100c1ad82aa83e7 0x28c27d42278546 0x1d4c38f409f813e 0x13406440a38462) (w 0x1664324873a8193 0x13742d542518b3e 0xf0435d426d89ea 0xa1417e822084ff)) (q (w 0x80429f86010586 0x40425884fb082e 0xbac17681bb0c42 0x5b41394221841a) (w 0x14bc028801701b6 0x8840bf8135011a 0xbb4175850d041a 0x1fd431083c90882))) (q (q (w 0x122c2a5416d8376 0x154c12a82c90896 0x5c08d827304ee 0x1f5a110c0510d0a) (w 0x122c251854b0592 0x194415386c90912 0xe943d887710606 0x14bc29885770442)) (q (w 0x4d42f887850a56 0x1fd431083c902fe 0x20b435241358376 0x15dc096844b0912) (w 0x14ac298872d0aa2 0x88608081bb0962 0x956374845f0f85 0xeac12981130ed5))))))) (q (q (q (q (q (q (w 0x26a142c0a70752 0x8b43b981e904a6 0x10340538285040a 0x6c40b8409b88f6) (w 0x25e18c8096840b 0x1e7a142c3db0cc5 0xa760188291802a 0x24e06a809301c5)) (q (w 0x7da06ac1430969 0x11bc14f41f78632 0x8ae11583ea853f 0x48201bc411006d) (w 0x11f434b412188fa 0x80e1dd82028547 0x96a0b9c17702e5 0x97c11341778802))) (q (q (w 0x96e08084b0844f 0x163212fc3bd05f5 0x6942c641ad835a 0x6ce0d9858c834b) (w 0x16320dac1b50b19 0x6dc2c642ab87a2 0x17e02f858c836f 0x163202dc05b0b19)) (q (w 0x48c2c641418282 0x496092858c8247 0x1632083c1070b19 0x4fc2c641098212) (w 0x4a60958128827f 0xf5a088c12b0221 0x4ac0b042af8256 0x58621184668257)))) (q (q (q (w 0x1de20f9c42303e5 0x1bfa07fc20f01fe 0x10fc396818106a6 0x183413f87570fea) (w 0x190412c850f0236 0x4a213fc1bb077a 0x12b40f4418d831a 0x1fdc15482228567)) (q (w 0xd541ca87150bfe 0x1ffc09c42238912 0xec2ce42b58f6a 0x23e04785968077) (w 0xcc12c806f0129 0xecc09482aa856f 0x1b44206845f0752 0xd8c0a485d68587))) (q (q (w 0x526244833b06ae 0x3cc23082bb03f5 0x7ee058847d0ffa 0x1332164c5450b7d) (w 0x44216bc4cf0fda 0x70425d40218042 0xb660b285968223 0x85a16fc3390d89)) (q (w 0x17a433542e38832 0x18dc28783f7088e 0xaec07942e78236 0x6940a942bb861a) (w 0x6400b817e834b 0x4d60b6813485e7 0x5fc305820d04b5 0xbee14f851085f3))))) (q (q (q (q (w 0xfdc11684cb0491 0xbf608d874103d2 0x1f4a17fc7410b2d 0x10d417d430184b2) (w 0xbee25b83cb07c6 0xc0e15581230fd5 0x126c20c81ad02a5 0xc1e26684cf0492)) (q (w 0x7dc140823d0571 0xae41404309812e 0x48414042b987ea 0x1cba04bc1f7012e) (w 0x11ec16183b30072 0x1b4422f840d0b7a 0xb741f684388073 0xe601c82650502))) (q (q (w 0x104409180370e2d 0x6d41cb83830556 0x1e41358074806f 0xfdc38385cf0332) (w 0xfc408383868243 0x55c3d9412388de 0x1ff401a823683ef 0xc2a01ac47d061a)) (q (w 0x133c23086df0d6e 0xca211bc47d099a 0x1a24402426b864e 0x37606e8055013a) (w 0x194a161c06d0501 0x7ea16ec22d0e1a 0x8f411b41fb847a 0xc461268321046f)))) (q (q (q (w 0x92424d81ad0349 0x12c31e41a5899a 0x44007817e8097 0xd2007c2f30ac6) (w 0xc2a008c47d0e26 0x1ec269871108c2 0x2c02f80610242 0x8f401e8011016e)) (q (w 0x160c06e857f0366 0x166416781fb0642 0xef42ca847d0902 0x138418840118b2e) (w 0x762008c4810022 0xfdc103820b023e 0x8f42678487034a 0x11f42cc81bb1056))) (q (q (w 0x1c41de859d09c6 0x12e404b8583031e 0x33c008859708fa 0x68406081d68023) (w 0x1f2c14583a10a16 0xd3c28485350e92 0x1c8402a8127008e 0x4c12685830dee)) (q (w 0xb3c10a875504ea 0x4e1de82590b2a 0xd612684b30b05 0xef4009859909c2) (w 0x442cb859304b2 0x96427180348027 0x4c2cb8593077a 0x30a008c0cf0022)))))) (q (q (q (q (q (w 0xdfc2ee401382f6 0x1d8410784ae806b 0xb9202ac60b02fe 0x1ec41c8171052a) (w 0xb3c399406380c6 0x9541404097801e 0x188c20684e103c6 0x6d4270840d0556)) (q (w 0x16c05b803e8243 0xba01fc269024a 0x15342a08547049e 0x18c0a94125859e) (w 0x1a34072802501ae 0xb940358293042e 0x17c41c807b00ea 0x6cc01f866d00c2))) (q (q (w 0x120419080dd0afe 0x165412685830022 0x2002012c5990786 0x11041b284ab0e06) (w 0xb43848765018e 0x2243008179012a 0x29c3a5859d0116 0x942c981650102)) (q (w 0x12e412685830376 0x962ca80110722 0x160a016c0110242 0xb42c9824d0136) (w 0x9600880250556 0x8f426782e3060d 0x94008847b09c6 0x1c3c2664011819e)))) (q (q (q (w 0x1f4c116809d04a6 0x9623e87570ebe 0xb9a016c25d0091 0xc3c186846104a6) (w 0x1263af809d08fa 0x17e1a580910fbd 0x199a030c1f70a75 0x138c18440758aa6)) (q (w 0x3f43ba824880f7 0x3bc01480ed047a 0x48611e82d681cb 0x183a093c13d0939) (w 0x4f610f810b07e2 0x165419086890bf9 0x4bc30041658b06 0x4ec30585f10522))) (q (q (w 0x207c21883f7094a 0x18a097c2cf078a 0x54c005810d00ba 0x8fc01e82170ae6) (w 0x8f4079806900d6 0x11f402b857f0162 0x1d202ec0110b32 0x8cc08c850905d2)) (q (w 0x171430080890616 0x27410080c504a6 0xb3c02c85fd0092 0x11f4240832102ca) (w 0xf140dd81cb0fea 0x17642ce805d0b06 0x12e400885990b2a 0x39412380ec80c7))))) (q (q (q (q (w 0x2c043845d021e 0x2dc05a80c504a6 0x59402c85fd013a 0x18c07784810642) (w 0x16642ca805d0b06 0x1474082405d8022 0x18e342809f017a 0xc64024807b0b2d)) (q (w 0x442cc83c500ba 0x922024c011038a 0x7c42b980758052 0x20ac11e844f0936) (w 0x1741e2848109c6 0x12600885990092 0xb5421783f70d35 0x16641e2857f0caa))) (q (q (w 0x159a02ec0110b2a 0x89432f85730412 0x167402e823d09b2 0x20b41a7874680bb) (w 0xe0c09782c506d6 0x18841e2843107b6 0xb3c100816d0376 0x23417c407b8b2e)) (q (w 0x17c2046c1bb0c42 0x15f43968061025a 0x165c23d807b011a 0xb3c007827f0402) (w 0x2e402e83c50972 0x166402485930b2a 0x44240812b0022 0x20d205ac53300f7)))) (q (q (q (w 0x864130844306ca 0x1d9c39681e7009a 0x46c32087590926 0x3161e280a704fa) (w 0xa3441682ed0e8d 0xc2968115097a 0x1e4c32b84310f6a 0x187c02c861b0c06)) (q (w 0x1ec053827d059e 0x160c02e80c5078a 0x1242c98595016a 0x8ca062c0110b32) (w 0x3960f481e70382 0x12a424683db0e8d 0xc030823305da 0x9dc00b81c30662))) (q (q (w 0x46c13e82cf0a5a 0x1ca41e280e50232 0x66c0ce80e50262 0x160c02e80a7018a) (w 0x12e42ca807b016a 0x1242c980110b32 0x5e2ce80710007 0x8f43ae80cb1051)) (q (w 0x1f241be82d30afe 0x133c1fb842f057e 0xf142c184e3047a 0x17600885990006) (w 0x120402e80b90255 0x93c13b405d8022 0x29429f83db0852 0x17ac396823309f6)))))))) (q (q (q (q (q (q (q (w 0x17c400a812d0266 0x188432f820b0c16 0x5c1e284b90376 0x66c0cc80490b26) (w 0x166402e84e3033a 0x160a02ec0030022 0x1ee02e80618a66 0x13602687b50e51)) (q (w 0x1f24090829902d5 0xafc23d82b90706 0x133c1fb842f05fe 0x138c053805d078a) (w 0x1664024859300f6 0x2d611680030022 0xf7408d856f0d49 0xa9c01984ff028a))) (q (q (w 0x1bf42ea833103d2 0x12e402680b50ee6 0x442cc8017078a 0x1ec0248593014e) (w 0x1741168074802f 0xc00b819909c6 0x7043c78762809b 0x67402681e50662)) (q (w 0x29c00b819b033e 0x164c001836100f6 0xe00885990092 0x5e3a7855d0319) (w 0x129a024c1bb0fe9 0x14aa026c4ab02be 0x1c2c01c405d837a 0x1c6c0a684df081a)))) (q (q (q (w 0x138401285328073 0x1d60018011077e 0x18c02981b90afd 0x160c01280e105fa) (w 0x12e423e81db00ea 0xefc00184e10846 0x164a012c0110236 0x165c1df80250602)) (q (w 0x1654008800309c2 0x138400b84ce804b 0x94001840d0022 0x164c12c82dc802f) (w 0x138429980750eae 0x9600883bf0006 0x4400184810329 0x29c15982fe80eb))) (q (q (w 0x942c180750b26 0xefc00184e10236 0x4600b80110b2e 0x4435c80390efd) (w 0x25a008c0170006 0x5e2ea85eb0062 0x160a012c5750c01 0x442cf4031849a)) (q (w 0x1aa4023814e8073 0x122410384570292 0x17cc06c859d066a 0xc9419b82cf05e2) (w 0x68203ac50b093e 0x1e8c376853701ba 0x165c32481730452 0x142c167801104a2))))) (q (q (q (q (w 0x180203dc49f06ae 0x31c0448047012e 0x994186809d0186 0x1d4140807b0722) (w 0xd8424080b90642 0x1d62cc80310072 0xe44336800d0249 0xc9401c807b06ae)) (q (w 0xa0c17b849f0a16 0x120405c832100ea 0x362cc803106c2 0x182a03ac3230501) (w 0x1e203dc17f1006 0x6dc03c40978586 0x10431a806d05b6 0x17cc141878b0502))) (q (q (w 0x4a03cc59d067e 0x1a8c30a8187043a 0x2d6008859f106e 0x15d204bc2e1012d) (w 0x25c02080c70c2e 0xb1c2bf86a3036e 0x17cc1b882bf05a2 0xd4405a859d00f2)) (q (w 0x34018859f06ae 0x13b433440418022 0x1e416f859c80f3 0xb042bf833701d2) (w 0xdbc30c836d057e 0x44018859f0082 0xb6c140400d801a 0x1060db82e1012e)))) (q (q (q (w 0x25e1188181098d 0x167403d82250165 0xffc01f82df0167 0x15fc2cc81590c92) (w 0x167c04b87bf066e 0x16c020403f8022 0x16e2ce80b30be6 0x9d42ba80470de9)) (q (w 0x1cfc154852305e6 0x191436285270a56 0x122419c87530c72 0x1efc04b803f00b6) (w 0x167c19b836906ca 0x3dc2bf81bb0022 0x5e1fc8016807f 0x5a02dc799045e))) (q (q (w 0xccc0ac4017897e 0x5e02d8017085e 0x10409f822b0b91 0x16e0d985f300f2) (w 0x9dc02780c100a9 0x1d4c07885d70b66 0x16c2ce84890306 0xd9c1a880170b32)) (q (w 0xfc13180f70afe 0x10200bc0110b3e 0xfdc19184370282 0xbd431c86c507b2) (w 0xb3c2cc805b0b3a 0x98c00b836b057e 0x3dc2bf81b3007e 0x34008859f0062)))))) (q (q (q (q (q (w 0x8140118388801b 0x1a5200bc3e7020e 0x171c14f846f0246 0xc61c185990b3a) (w 0x5fc00580870109 0x38a01fc0fd0212 0xfc1c5802701be 0x154c22582e9052e)) (q (w 0x35c12685310642 0x54c2e481f908aa 0x1d4c0788217002e 0x120401884a10912) (w 0xe0c18180110b3e 0x6ec2cb847f0b32 0x341da83c3077a 0x8406a400d86c2))) (q (q (w 0x39c22f802302ce 0xd32010c46f096a 0x1e1c2018257087e 0x89428187e8804f) (w 0x150c127873e8063 0x1e142b581010c0a 0x12240a380a503fa 0xa0201fc3390676)) (q (w 0x11e424240418bc2 0x6ec0e381d480b7 0x71c2f840798236 0x21c0d482490416) (w 0xf5408d824500f2 0x64c27984b9000a 0x16c1d183370636 0x6242f6405b85ee)))) (q (q (q (w 0x1594124857f0b1e 0xcdc11287ef0472 0x1e61d184e908d6 0x1d5c378819d102d) (w 0x165403c8582810b 0xcec14d808480f3 0x16743ab8231045e 0x165c1d7835106ae)) (q (w 0x83c2eb4085800a 0xe8a04bc60b0ec2 0x1e42ca8599010a 0xac2cf405b80b6) (w 0x27411e87dc8057 0x46c0dd859f03ce 0x167c01584dd0b2e 0xae02d83a3000a))) (q (q (w 0x93a02dc2390491 0xac2cd40798032 0x1e404581d48057 0x5c2e44085849e) (w 0xde200bc0371022 0x166c19b84f5062e 0x6c336402b8056 0xae03b802a8037)) (q (w 0x1de106820f0a55 0xdb41b882c70d45 0x1da059c615074a 0x11f42e840778aea) (w 0x30616085ca816b 0xaea061c19f0eb5 0x1d72062c757045a 0x2be41980af04ca))))) (q (q (q (q (w 0x1d5a065c3a30b35 0x13a4112875b0cca 0x3562cc80050b2e 0xd4410181830535) (w 0x122432586630f0e 0x166416780d50b3a 0x35600285ad0b2e 0x35e08b81730271)) (q (w 0x167c18b80d50b29 0x3662cd802b0196 0xf6405b823b0a01 0xfdc383842b01e6) (w 0xf4241845f099e 0xb3c23680b5047a 0xf626e80050b32 0x1b3426782bd0839))) (q (q (w 0x46c0f3809d047a 0x16b401e40b58376 0x9b405a403d800a 0xf400285a50972) (w 0x166c18b80d90196 0x2d606a859e807b 0x1405a84dd046d 0x1d7c0e58076816b)) (q (w 0x1de0dd860b0e86 0x166c01580b50195 0x27436b40b5807a 0x165c0dd811b03ce) (w 0x1654004800509ea 0x166c06580b5007a 0x1a8416682848013 0xf54004403d86a2)))) (q (q (q (w 0x91401840b58b36 0x27427980050b3a 0x64408d81bb03ce 0x35403b859e81ab) (w 0x2ec3af40778322 0x22c044859f0166 0x2d42c1819100ee 0x166c00480cb0056)) (q (w 0xac27885948057 0x1082015c0090b36 0xf9c22f84990082 0x104c23a814d0362) (w 0xf5426d80050546 0x166c004802b08da 0x18b2004c59b03ea 0x1672015c5c90486))) (q (q (w 0x40c2f8404180e2 0x141d3859680ef 0x242c982350196 0xe6437340058b36) (w 0xb22004c3550436 0x5f41cf40a18142 0x2d606980808167 0x92065c0330b7d)) (q (w 0x164a012c52b0f4a 0x167c002800d016a 0x1452069c5830b2a 0xd442e280d10aea) (w 0x12443df822f03fe 0x74c04485f1002a 0x342c940d18376 0x35600280ab001b))))))) (q (q (q (q (q (q (w 0xef40c081750e75 0x3542cf40d9800a 0x1ad40ae861081ab 0x17c40e980150112) (w 0x1ea00ac0050376 0x1e640dd83bd023a 0x1b2a03dc00507f2 0x122407d87a7010a)) (q (w 0x14ac2a0801300f6 0xfe43cc852f0a32 0x140dd83bd023a 0x6ec08e852b0c26) (w 0xfe43cc83bd023e 0x55c39e407b800a 0x4743cc801500f6 0x3542d385ab07f2))) (q (q (w 0x1406983bd0376 0x21601e864a802b 0x147c007821300ed 0x1e6416787a30a56) (w 0x1e642978531010a 0xb3c1fc80d90f46 0x542c385850b12 0x5600280d3077a)) (q (w 0x1de1ff83570981 0x5600281c50029 0x4da042c1c50009 0x73c2a185070196) (w 0xf240c184ab0a5e 0x1e543f140cb800a 0x1e43c240d38336 0x15042a3852f005e)))) (q (q (q (w 0x127c35186a106aa 0x52017c2cf106e 0x10400ac0050006 0x3c40a7802480f3) (w 0x12241038615030e 0xbcc02580fa81ab 0x1fe429780250a32 0x3c43a983c30ec2)) (q (w 0x1e32012c0050912 0x25405180330086 0x22405d860103ca 0x122407880250116) (w 0x9600281bb0786 0x942cf80d500f1 0x167c03c801506c2 0x154c135833c804b))) (q (q (w 0x185404f880f0ab2 0x81c06d80cb0376 0x2242cf848901a6 0xd842e18683018e) (w 0xce02c80050786 0x722021c76100b9 0x18040f2801f0232 0x72c02180890176)) (q (w 0x34c103801f8376 0x1402c83c30912 0x1e400a80330b3e 0xd8403d4025804a) (w 0xb4c00e859c8067 0x141e180330f46 0x76012801507f2 0x5400e80710b69))))) (q (q (q (q (w 0x1224103807a803b 0x541b0801d0b3e 0xc0024015804a 0x2f40504003802a) (w 0xe0018598802b 0x9c200ec7c7003d 0x7e2d980fb0596 0x203c0c1856d03f9)) (q (w 0x1e30f861b000e 0x882001c0030b05 0x1240bf876102da 0x9600287c70562) (w 0xbb405488070e8d 0x17c41ed81010d1e 0xce24481bb0ef2 0xcc00281cf0269))) (q (q (w 0x1652012c2b1004a 0x104006c005001a 0x10e00885b08067 0xda025c0390009) (w 0x165c3a584f7045a 0xc16c80b50b52 0x26c2da40378066 0xb642cb82ab006e)) (q (w 0xce04280030066 0x74201bc06f0abd 0x19ec262840706a2 0x1f3202ec489106e) (w 0x1e62a7832d04f2 0x15bc2b881690025 0x3c43a9805d0c2a 0x16407f801d0912)))) (q (q (q (w 0xc21180050792 0x762ca800d0066 0x165c27b82ab002d 0x5e0428003003a) (w 0x1f6c28c8047003d 0x141c41d82b706b6 0x201c30080370146 0x1d2c078808b0112)) (q (w 0x2d40408753014e 0xcc00184230912 0x108c003401d802e 0xc00b8033003a) (w 0xe6c2ce40078096 0x342006c00d0006 0x6ec3c04017841a 0x740378054803b))) (q (q (w 0x6ec1de811d0ea6 0x1e2417a401f800a 0xbcc13b82c706d2 0x4c00f8575017e) (w 0xef408e852b003a 0x1400b87530376 0x18e41c9826a802f 0x152c3c4879b05ea)) (q (w 0x9cc13b82570596 0x15d405f80fb05e6 0x14ac00f85190026 0xef408e87610a5e) (w 0x4e00287530376 0x202c14784030655 0x83405281830f32 0x1d4c00b8013003a)))))) (q (q (q (q (q (w 0x141de81bb023a 0xc00680070846 0x25c1f086aa801b 0x30413b82c706d2) (w 0x61c179804f0ada 0x1d841de86b50a62 0x182c0bf815b0376 0x3401c4013800a)) (q (w 0x2ac002400d800a 0x5fc202860a802f 0x4a00ec1bb014e 0x1c8c1de874b054a) (w 0x108c00e800504b2 0x5c00283bd06be 0xab405984088027 0x1944314844505d6))) (q (q (w 0x1c8c12c83bd0b76 0x4c0458015000a 0xef412c8423002e 0x1c001800d000a) (w 0x141de85e68007 0xe00180070096 0x160a003c32d0895 0xa740f240038006)) (q (w 0x360dd822f0f0a 0xa1c113825f03a1 0x141de882f04b2 0xf2401f81828027) (w 0x1042ca4015800a 0x5dc0a482f4802f 0x7632c85b90af2 0x18da00fc33b1041)))) (q (q (q (w 0xa019c75f0d16 0xfe40198037849a 0x1d5c11680308067 0xc05880370b2e) (w 0x31401b40318b3a 0x3e201fc0030162 0xfc2cb4047901a 0x1cac0238836807f)) (q (w 0x15a400f82f50f12 0x14bc28285310a32 0x2e42cb8027002a 0x1f1c00280490006) (w 0xc642ca8027806e 0xc42118003007e 0xcc2cc40318096 0x902019c0310b2e))) (q (q (w 0xf641bf806900fa 0x15fc056846f01e6 0xb40078229073a 0x2e42cc83f90186) (w 0x1d7c00180b105ee 0x143ab822d0236 0x1a402f400f806e 0x3cc2c0882900d6)) (q (w 0x3c2d3846f02c2 0xdc2408757045a 0xc0588319000a 0xf4315400f8b3a) (w 0x14c424480a3004e 0x1f1c3ab822f0092 0x165c0078595006e 0xabc00180330632))))) (q (q (q (q (w 0x1424080370062 0x994418400f8096 0x8941a5801a804f 0x3c00180b1004e) (w 0x1c742cc401b8b3a 0x69c3584027801e 0x8403280cd0122 0xdc02b83ef0afe)) (q (w 0xa041128003000a 0x1aca010c34b0be6 0x17042f585f50226 0x1b411682390b92) (w 0x15c010857f1052 0x2c4007847f0706 0x9c211801b0006 0x1401b80110b3a))) (q (q (w 0x20342d9824e8037 0x17403c80f90002 0x154428c856f0896 0x14bc293814b0a82) (w 0xc05c80150a56 0x6ec007839105ee 0x6c24480490f8e 0x1401b80110b3e)) (q (w 0x149c00f81828003 0xbc07c85170a36 0x4167807703e6 0x1f1c00d80490912) (w 0x4400180b90b3e 0x3c1c88005006e 0xc05785948003 0xdc1e4800f0002)))) (q (q (q (w 0x1c9c0bf4001800a 0x1efc3b8825b0be2 0xc05c862106aa 0x3e01b87c70376) (w 0xc05c800d0ec1 0xc143db86c4801b 0xe9434281e104fa 0x343b8852b05f2)) (q (w 0x1243e3874d06aa 0x5601b81bb0c42 0x6bc13b827b0345 0xbac17980510f6a) (w 0x6fc22582f9011a 0x3429585310aa2 0x4c24487c70376 0xc05c80370092))) (w 0x1b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1761333),(1,1245237),(2,983093),(3,120897083408421898657611794),(4,4685936918815997894678),(6,4686036006255278612533),(7,4686031498257134968885),(8,2089081),(10,4686036001856762339381),(11,1015904),(14,314474553079782135336167489580),(15,1837537373954220110),(17,1613965),(18,2576175538829575275205625771270168),(20,1548340),(21,120959098060945),(26,1099005863433969763),(27,434216),(28,1032313),(29,1135024762365354009),(32,1843324),(33,126452293902438),(34,22542136057863),(38,68727664771117),(41,436871705521192977),(45,140750106263727),(48,426008),(49,31433989956032501456756757),(56,2072801),(58,13826097243),(59,572024230469443663),(65,4686036006805437218903),(71,1139477233158373463),(73,120958896726068),(76,990895281846394932),(100,184665178586120197),(103,426024),(105,38387896287282397079478280),(107,4685941425711475925000),(109,4612235519711314026504),(117,97316846575758),(119,2007092),(122,4685981958661032509487),(130,88255421988844984502124548),(133,11611185204),(136,122106193763040056035655739),(147,74357940935341591244529716),(148,95668719894569),(157,4990062091780815244786372289306632),(158,1139507474359001140),(161,138004548583588),(168,139100906020916),(176,9150684000998402629649),(177,14429610036),(178,74961665925809523546529833),(183,432396697558696012),(194,140750106255527),(197,132506654711860),(203,8121032756),(213,38388006891177951707627582),(215,572025879132758024),(230,4686036006805437251688),(245,1117025213840277529),(246,139104395493428),(247,2039860),(258,8892393596405767504012),(264,4686035995257410584622),(271,16980090932),(273,38388006963242143553609753),(293,9002857882566674915380),(307,1108003719927685255),(311,572025878461775924),(336,572010484829118496),(343,1117024664621465641),(346,31433989987559347847315464),(375,1801489334743490578),(378,69827377856604),(381,140754468872423),(471,572019281996005417),(472,81915294171144),(519,132506655056079),(558,118761685827763),(603,16980517041),(632,136905372737751),(644,224851335888900),(652,3318049),(656,2662693),(660,2576175538829280073252304631316526),(663,222105241501740),(665,1253428),(668,140754468454576),(676,220458121805900),(682,26374619235),(683,3285359),(701,1130522268155822230),(711,436871705521209361),(729,68727664648261),(732,69827377741886),(740,1564844),(746,4160954387),(754,33854018585810625662386222),(761,16980336855),(765,508960088904769544),(770,4132561614353581309996),(793,56627600588825),(796,69827377872990),(812,69827377872958),(816,22542136057878),(827,38387527064138660698177552),(831,234199826416320516),(833,22542136057876),(847,1153060609002537147),(848,1824027674583752780),(876,9335178535359059959996),(878,137454054760658),(888,4685878361574743728172),(892,16980517084),(920,140753663434957),(924,4575229431126910681120),(936,9076870068535266394247),(939,56629010014249),(940,544992182982221832),(958,572019281593335895),(969,468418346275381273),(973,68726725271643),(986,468400752277233669),(988,172884213875440682694501311267380109197358),(991,8523595835),(1010,468425493705162760),(1027,69825095983126),(1044,113812205387921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595794,get4 s2595794 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595794 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x165c3ab822d0a71 0xdc27684b705f6 0x3c00085a30b3a 0x142ca80110b3e) (w 0x600085928027 0x4c00080150b3d 0x10400280110b2a 0x167c00680008027)) (q (w 0x3600280130022 0x42cf8015001d 0x3e00280110b2a 0x10404183f90049) (w 0x34007859f0002 0xdc00180b90022 0xdc00283c9000a 0x49a001c5330003))) (q (q (w 0x406740058002 0x1a0c0318660801b 0x1a7a007c0010792 0x7ba009c00102a2) (w 0x2411140158002 0x15540034009814e 0x16e4203856f0aae 0x1e24481af0cb2)) (q (w 0x77c08d81150086 0x31c03f806303c2 0x402c83c90d06 0x35c0aa86768037) (w 0xf2408d86330eb2 0x1484127402180b2 0x1e4c00c85b3020a 0x18cc3ac802100e6)))) (q (q (q (w 0x122402c83c90236 0x6e00d80198002 0x4540f081df000d 0x1a0c063807f00c6) (w 0x1e00080590792 0x3f40e680350739 0x3bc08d863307f2 0xad2010c001078a)) (q (w 0x16e40d5879b084e 0x1fc03181e10cb2 0x122406d8683018e 0x9600083c500b2) (w 0x9e0b785b30fc9 0x181414485b30f25 0xf2424482f5009a 0x6bc1378351005b))) (q (q (w 0xbe00083c900b2 0x122402c80270059 0xb60008060804f 0x108c007811b000d) (w 0x1e008859f001a 0x16400c81af0bc9 0x16e431c8231032e 0xcec19c800706ca)) (q (w 0x442cf84230b3a 0xcdc37c8001001a 0x167c211802e800f 0x54a007c00d0022) (w 0x13b4009810b00b6 0x410f81ed096e 0x24003800e8027 0x442cf80130b3a))))) (q (q (q (q (w 0x19fa003c02d0846 0x67c029858f0f6a 0x32428440098002 0x8b401585d5010e) (w 0x2dc03480eb0492 0x242bf80990016 0x58c01483c5008a 0x3d43dc400f8002)) (q (w 0xd941b485b90f7e 0xcec19c801f001e 0xf142448077066e 0x442007c0110b3e) (w 0x175432c801d05de 0xd4435085490de2 0xbd4026826f07b6 0x122417b8077001e))) (q (q (w 0xd842ce803b09f2 0x341e280110b3e 0x592007c0010b32 0x4e2cc8361016e) (w 0xd5415088070e71 0x2c0098593014e 0x114004857f0132 0x12842cc83c50172)) (q (w 0x87c008859f0126 0x1b6414040098002 0x172419088290af6 0x2dc13480eb027a) (w 0x2c03480ef0be6 0x410f80930132 0x4c04785928027 0xd942bf83af0b2e)))) (q (q (q (w 0x2e41b0800901ee 0x341e280110b3e 0x1c19b800f0b32 0x92c0054009805a) (w 0x117404e80b70762 0x1642fd825302ca 0xd8407781630642 0x4e00085990172)) (q (w 0x46008877d0b3d 0x164c000821f0025 0x3400780090022 0x166c01680070b32) (w 0xa2003c00103de 0x40b140098002 0x4600080ee801f 0x62a009c0010421))) (q (q (w 0x61409440018002 0x165200cc3ab0ea2 0x1c00b401d800e 0xbdc1c8801a802f) (w 0x6e00b802d001a 0x1c013873100e9 0x1640d7801d09ee 0x165c20783c9005a)) (q (w 0xe400d8017001a 0x1b7413382808037 0x50c005845908ca 0x8140118067071a) (w 0x66412485c907ce 0x44319813901fa 0x241e0811b00b2 0x3427b8731001e)))))) (q (q (q (w 0xa02005c01d005a 0x10440a980050e62 0x13dc00880090032 0x103c1e580010706) (w 0x2c27885af08fe 0x600e801b001a 0x74000801503d5 0x14ba000c599005a)) (q (w 0x165a002c19d0336 0x120415785830042 0x5c00080030846 0x109c09d4009801a) (w 0x6ac1fb879b084a 0x122406d86590b72 0x77409c400b878a 0x14642aa80050896))) (q (q (w 0x4c07d83270a2e 0x8bc24483c501a6 0x6bc005822f0a52 0x16401280d301b6) (w 0x44001858302c2 0x120424482f7000e 0xe440068017078a 0x4004847f0706)) (q (w 0x400a859a8003 0x1c401d859a8003 0x54000801d005a 0x401c859a8003) (w 0x2a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h33 h36 h42 h44 h53 h58 h59 h64 h78 h79 h92 h96 h100 h106 h111 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2595794 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1475 85),Z2815,(R u1 Z5 1)⟩,⟨(R Z429 u137 137),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3052,(R Z429 u137 137)⟩,⟨Z897,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3321,Z897⟩,⟨(R u21 Z1144 21),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3909,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 (R u78 Z1540 78) 96),(R Z2858 u117 117),(R u65 Z67 65)⟩,⟨Z516,(R u37 Z1959 37),Z3158,Z516⟩,⟨(R Z959 u17 17),(R (R Z2275 u100 100) u106 106),Z3495,(R Z959 u17 17)⟩,⟨(R Z1203 u32 32),(R (R Z2619 u59 59) u179 179),Z4124,(R Z1203 u32 32)⟩⟩,⟨⟨Z141,(R u79 Z1599 79),(R u57 Z2924 57),Z141⟩,⟨Z576,(R u36 Z2016 36),(R (R (R Z3232 u59 59) u64 64) u191 191),Z576⟩,⟨(R u92 Z1035 92),Z2358,Z3635,(R u92 Z1035 92)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u36 Z2657 36),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u78 Z284 78),Z1785,(R u121 Z2940 121),(R u78 Z284 78)⟩,⟨(R (R u78 Z719 78) u80 80),Z2053,(R u96 Z3299 96),(R (R u78 Z719 78) u80 80)⟩,⟨(R u85 Z1103 85),Z2435,Z3767,(R u85 Z1103 85)⟩,⟨(R u27 Z1358 27),(R (R Z2776 u50 50) u53 53),(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1496,(R Z2830 u53 53),(R u65 Z25 65)⟩,⟨Z462,(R u37 Z1908 37),(R u57 Z3106 57),Z462⟩,⟨(R u114 Z925 114),Z2211,Z3327,(R u114 Z925 114)⟩,⟨(R u85 Z1158 85),(R u114 Z2590 114),Z3939,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u78 Z1545 78),Z2875,(R u65 Z71 65)⟩,⟨(R u27 Z528 27),(R u37 Z1970 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u27 Z528 27)⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z2284 37),Z3519,(R (R Z983 u81 81) u91 91)⟩,⟨(R u96 Z1217 96),Z2641,Z4139,(R u96 Z1217 96)⟩⟩,⟨⟨(R u36 Z151 36),(R u96 (R Z1656 u80 80) 96),(R u57 Z2928 57),(R u36 Z151 36)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z2023 36),(R Z3258 u111 111),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1050 21),(R u78 Z2371 78),Z3661,(R u21 Z1050 21)⟩,⟨(R u121 Z1280 121),(R u36 Z2667 36),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u79 Z331 79),Z1811,(R u121 Z2945 121),(R u79 Z331 79)⟩,⟨(R u79 Z764 79),Z2064,(R u96 Z3303 96),(R u79 Z764 79)⟩,⟨(R u85 Z1108 85),Z2450,Z3810,(R u85 Z1108 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2793,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1521 u14 14) u32 32),Z2839,(R u1 Z38 1)⟩,⟨(R u78 Z486 78),(R u101 Z1932 101),(R u57 Z3118 57),(R u78 Z486 78)⟩,⟨(R Z930 u81 81),Z2220,Z3424,(R Z930 u81 81)⟩,⟨(R u85 Z1168 85),Z2594,(R (R Z4039 u42 42) u106 106),(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u27 Z1571 27),(R (R Z2885 u64 64) u184 184),(R u1 Z102 1)⟩,⟨(R u79 Z545 79),(R Z1983 u167 167),Z3207,(R u79 Z545 79)⟩,⟨Z995,(R u101 Z2311 101),Z3525,Z995⟩,⟨(R u96 Z1223 96),Z2645,Z4153,(R u96 Z1223 96)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1760 u97 97) u100 100) u106 106),(R u121 Z2932 121),(R u36 Z157 36)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z2029 36),(R Z3262 u111 111),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1066 85),Z2385,Z3668,(R u85 Z1066 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2680,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u121 Z2979 121),(R u79 Z346 79)⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u121 Z2102 121),Z3307,(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨Z1128,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3821,Z1128⟩,⟨(R u96 (R u92 Z1437 92) 96),(R u114 Z2797 114),(R u96 (R u92 Z1437 92) 96),(R u96 (R u92 Z1437 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1533,Z2850,(R u1 Z45 1)⟩,⟨(R u78 Z502 78),(R u101 Z1936 101),(R u121 Z3143 121),(R u78 Z502 78)⟩,⟨(R u27 Z944 27),Z2256,Z3473,(R u27 Z944 27)⟩,⟨Z1182,Z2613,(R (R Z4120 u42 42) u106 106),Z1182⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u79 Z1587 79) 96),Z2909,(R u65 Z128 65)⟩,⟨Z565,(R u101 Z1996 101),Z3211,Z565⟩,⟨(R (R Z1014 u28 28) u148 148),Z2332,Z3598,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u96 Z1228 96),(R u36 Z2653 36),(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R u36 Z161 36),(R u36 Z1773 36),(R u121 Z2936 121),(R u36 Z161 36)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2046,(R u96 Z3294 96),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u21 Z1080 21),Z2394,Z3742,(R u21 Z1080 21)⟩,⟨(R u92 Z1325 92),Z2753,(R u92 Z1325 92),(R u92 Z1325 92)⟩⟩,⟨⟨(R Z404 u80 80),(R u37 Z1879 37),(R u121 Z3028 121),(R Z404 u80 80)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z2181,Z3311,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1140 21),(R (R Z2484 u80 80) u111 111),Z3854,(R u21 Z1140 21)⟩,⟨Z1447,Z2811,Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1484 85),Z2823,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z443 65),Z1905,(R u92 Z3098 92),(R u65 Z443 65)⟩,⟨(R (R Z906 u17 17) u50 50),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3322,(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1154 u151 151),(R u121 (R u114 Z2516 114) 121),(R (R Z3929 u42 42) u106 106),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1541 96),Z2859,(R u65 Z68 65)⟩,⟨(R u27 Z520 27),(R u37 Z1960 37),Z3167,(R u27 Z520 27)⟩,⟨Z969,Z2276,Z3500,Z969⟩,⟨(R Z1206 u32 32),Z2630,Z4129,(R Z1206 u32 32)⟩⟩,⟨⟨(R u36 Z148 36),(R u96 (R u92 Z1633 92) 96),(R u57 Z2925 57),(R u36 Z148 36)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u36 Z2017 36),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z1038,(R u78 Z2359 78),Z3639,Z1038⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u36 Z2664 36),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1791 u33 33),(R u121 Z2941 121),(R u78 Z287 78)⟩,⟨(R (R u78 Z720 78) u80 80),Z2057,(R u96 Z3300 96),(R (R u78 Z720 78) u80 80)⟩,⟨(R u85 Z1104 85),Z2437,Z3769,(R u85 Z1104 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u114 Z2790 114),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1500,(R Z2832 u53 53),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z473,(R u37 Z1910 37),(R u57 Z3111 57),Z473⟩,⟨(R u114 Z927 114),(R Z2217 u111 111),Z3328,(R u114 Z927 114)⟩,⟨(R u85 Z1159 85),(R u114 Z2591 114),Z4017,(R u85 Z1159 85)⟩⟩,⟨⟨Z88,(R u78 Z1546 78),(R (R Z2880 u64 64) u184 184),Z88⟩,⟨(R u27 Z532 27),(R u37 Z1971 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u27 Z532 27)⟩,⟨Z989,(R u37 Z2285 37),Z3521,Z989⟩,⟨Z1218,Z2642,Z4140,Z1218⟩⟩,⟨⟨(R u36 Z154 36),Z1712,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u36 Z154 36)⟩,⟨(R u92 Z601 92),(R u36 Z2024 36),Z3259,(R u92 Z601 92)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u78 Z2375 78),Z3663,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1282 u81 81) u91 91),(R u114 Z2674 114),(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1813 u97 97) u100 100),(R u121 Z2973 121),(R u79 Z334 79)⟩,⟨(R (R u79 Z771 79) u80 80),(R u57 Z2076 57),Z3304,(R (R u79 Z771 79) u80 80)⟩,⟨(R u85 Z1109 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3816,(R u85 Z1109 85)⟩,⟨(R u96 (R u92 Z1431 92) 96),Z2794,(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1524 u14 14) u32 32),Z2840,(R u1 Z39 1)⟩,⟨(R u78 Z491 78),(R u101 Z1933 101),(R u121 Z3132 121),(R u78 Z491 78)⟩,⟨Z936,(R Z2221 u111 111),Z3443,Z936⟩,⟨(R u85 Z1170 85),Z2606,(R (R Z4114 u42 42) u106 106),(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1577 u15 15) u32 32),Z2889,(R u1 Z104 1)⟩,⟨Z547,(R u101 Z1985 101),Z3208,Z547⟩,⟨Z1001,(R u101 Z2322 101),Z3545,Z1001⟩,⟨(R u96 Z1225 96),Z2646,Z4164,(R u96 Z1225 96)⟩⟩,⟨⟨Z158,Z1765,(R u121 Z2933 121),Z158⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z2030 36),(R Z3263 u111 111),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2387,Z3670,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2682,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z373,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 (R u114 Z2981 114) 121),Z373⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R u121 Z2106 121),(R u96 Z3308 96),(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨(R u21 Z1130 21),Z2472,Z3822,(R u21 Z1130 21)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R u114 Z2798 114),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u78 Z1536 78),Z2851,(R u65 Z62 65)⟩,⟨(R Z509 u106 106),(R u101 Z1937 101),(R u121 Z3144 121),(R Z509 u106 106)⟩,⟨(R u27 Z945 27),Z2259,Z3475,(R u27 Z945 27)⟩,⟨Z1189,(R (R Z2615 u59 59) u179 179),(R (R Z4121 u42 42) u106 106),Z1189⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1588 96),Z2910,(R u65 Z129 65)⟩,⟨Z566,(R u101 Z1997 101),Z3225,Z566⟩,⟨(R (R Z1015 u28 28) u148 148),Z2343,Z3610,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2654,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z173,(R u36 Z1774 36),(R u121 Z2937 121),Z173⟩,⟨(R u78 Z651 78),Z2047,Z3295,(R u78 Z651 78)⟩,⟨(R u21 Z1081 21),Z2399,Z3746,(R u21 Z1081 21)⟩,⟨Z1339,Z2767,Z1339,Z1339⟩⟩,⟨⟨(R Z405 u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3036 121),(R Z405 u80 80)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z2183,Z3317,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1141 21),(R (R Z2485 u80 80) u111 111),Z3866,(R u21 Z1141 21)⟩,⟨(R u21 Z1449 21),Z2812,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1490 85),Z2824,(R u65 Z19 65)⟩,⟨Z455,(R u37 Z1906 37),Z3099,Z455⟩,⟨(R (R Z908 u17 17) u50 50),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3323,(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1156 85),(R u114 Z2588 114),Z3931,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 (R u78 Z1542 78) 96),Z2862,(R u65 Z69 65)⟩,⟨Z521,(R u37 Z1961 37),Z3178,Z521⟩,⟨Z972,(R u37 Z2278 37),Z3505,Z972⟩,⟨(R u96 Z1213 96),Z2636,Z4134,(R u96 Z1213 96)⟩⟩,⟨⟨Z149,(R u96 (R u92 Z1637 92) 96),(R u57 Z2926 57),Z149⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2019,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1044 21),(R u78 Z2365 78),Z3641,(R u21 Z1044 21)⟩,⟨(R u121 Z1268 121),Z2665,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u78 Z288 78),Z1808,(R u121 Z2942 121),(R u78 Z288 78)⟩,⟨(R (R u78 Z721 78) u80 80),(R Z2058 u100 100),Z3301,(R (R u78 Z721 78) u80 80)⟩,⟨(R u85 Z1106 85),Z2439,Z3773,(R u85 Z1106 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u114 Z2791 114),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,Z1507,Z2837,Z35⟩,⟨(R (R Z481 u14 14) u42 42),(R u37 Z1911 37),(R u57 Z3112 57),(R (R Z481 u14 14) u42 42)⟩,⟨(R u114 Z928 114),(R Z2218 u111 111),Z3412,(R u114 Z928 114)⟩,⟨(R u85 Z1166 85),(R u114 Z2592 114),(R (R Z4023 u42 42) u106 106),(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1553,(R (R Z2881 u64 64) u184 184),(R u1 Z91 1)⟩,⟨(R Z534 u15 15),(R u37 Z1972 37),Z3205,(R Z534 u15 15)⟩,⟨Z990,(R u37 Z2287 37),Z3522,Z990⟩,⟨(R u96 Z1219 96),Z2643,Z4150,(R u96 Z1219 96)⟩⟩,⟨⟨Z155,(R u36 Z1725 36),(R u121 Z2930 121),Z155⟩,⟨Z606,Z2025,(R Z3260 u111 111),Z606⟩,⟨(R u85 Z1060 85),(R Z2376 u106 106),Z3665,(R u85 Z1060 85)⟩,⟨Z1288,(R u114 Z2675 114),Z1288,Z1288⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1814 u97 97) u100 100),(R u121 (R u114 Z2974 114) 121),(R u79 Z335 79)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u57 Z2080 57),(R u96 Z3305 96),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u85 Z1111 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817,(R u85 Z1111 85)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z2795,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1527 96),Z2841,(R u1 Z43 1)⟩,⟨(R u78 Z496 78),(R u101 Z1934 101),(R u121 Z3137 121),(R u78 Z496 78)⟩,⟨(R u27 Z941 27),(R Z2222 u111 111),Z3445,(R u27 Z941 27)⟩,⟨(R u85 Z1171 85),Z2607,(R (R Z4115 u42 42) u106 106),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u79 Z1582 79) 96),Z2907,(R u65 Z118 65)⟩,⟨(R u79 Z551 79),(R u101 Z1987 101),Z3209,(R u79 Z551 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2325 u111 111),Z3547,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u96 Z1226 96),Z2647,Z4167,(R u96 Z1226 96)⟩⟩,⟨⟨(R u36 Z159 36),(R u36 Z1770 36),(R u121 Z2934 121),(R u36 Z159 36)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2031,Z3291,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1077 21),Z2388,Z3701,(R u21 Z1077 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u114 Z2684 114),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z3026 121),(R Z400 u80 80)⟩,⟨(R (R u79 Z776 79) u111 111),(R u121 Z2109 121),(R u96 Z3309 96),(R (R u79 Z776 79) u111 111)⟩,⟨(R u21 Z1131 21),Z2478,Z3823,(R u21 Z1131 21)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z2803 u117 117),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 (R u78 Z1538 78) 96),(R Z2855 u117 117),(R u65 Z63 65)⟩,⟨Z512,(R u101 Z1938 101),(R u121 Z3150 121),Z512⟩,⟨(R u27 Z954 27),(R (R Z2271 u100 100) u106 106),Z3488,(R u27 Z954 27)⟩,⟨Z1195,(R (R Z2616 u59 59) u179 179),(R (R Z4122 u42 42) u106 106),Z1195⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u79 Z1589 79) 96),Z2911,(R u65 Z130 65)⟩,⟨Z567,(R u101 Z2000 101),Z3227,Z567⟩,⟨(R u92 Z1020 92),(R (R Z2351 u14 14) u42 42),Z3613,(R u92 Z1020 92)⟩,⟨(R u57 Z1242 57),(R u36 Z2655 36),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z178,(R u36 Z1775 36),(R u121 Z2938 121),Z178⟩,⟨(R u79 Z656 79),Z2051,(R u96 Z3297 96),(R u79 Z656 79)⟩,⟨(R u21 Z1083 21),(R Z2404 u15 15),Z3752,(R u21 Z1083 21)⟩,⟨(R u27 Z1352 27),Z2768,(R u27 Z1352 27),(R u27 Z1352 27)⟩⟩,⟨⟨Z406,(R u101 Z1889 101),(R u121 Z3037 121),Z406⟩,⟨Z883,Z2185,Z3318,Z883⟩,⟨(R u21 Z1142 21),(R (R Z2486 u80 80) u111 111),Z3868,(R u21 Z1142 21)⟩,⟨(R u21 Z1452 21),Z2813,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1493 85),(R Z2829 u53 53),(R u65 Z21 65)⟩,⟨Z459,(R u37 Z1907 37),Z3105,Z459⟩,⟨(R u114 Z922 114),Z2205,Z3325,(R u114 Z922 114)⟩,⟨(R u85 Z1157 85),(R u114 Z2589 114),Z3936,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u78 Z1543 78),Z2863,(R u65 Z70 65)⟩,⟨(R u27 Z522 27),(R u37 Z1969 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u27 Z522 27)⟩,⟨Z981,(R u37 Z2281 37),Z3517,Z981⟩,⟨(R u96 Z1216 96),Z2639,Z4137,(R u96 Z1216 96)⟩⟩,⟨⟨(R u36 Z150 36),(R u96 (R u92 Z1645 92) 96),(R u57 Z2927 57),(R u36 Z150 36)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z2022 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1046 21),(R u78 Z2370 78),Z3645,(R u21 Z1046 21)⟩,⟨(R u121 Z1271 121),(R u36 Z2666 36),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u78 Z290 78),Z1809,(R u121 Z2944 121),(R u78 Z290 78)⟩,⟨(R (R u78 Z723 78) u80 80),(R Z2060 u100 100),Z3302,(R (R u78 Z723 78) u80 80)⟩,⟨(R u85 Z1107 85),Z2444,Z3774,(R u85 Z1107 85)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u114 Z2792 114),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1518,Z2838,(R u1 Z37 1)⟩,⟨(R (R Z484 u14 14) u42 42),(R u37 Z1913 37),(R u57 Z3117 57),(R (R Z484 u14 14) u42 42)⟩,⟨(R u114 Z929 114),(R Z2219 u111 111),Z3417,(R u114 Z929 114)⟩,⟨(R u85 Z1167 85),(R u114 Z2593 114),Z4024,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u27 Z1566 27),(R (R Z2884 u64 64) u184 184),(R u1 Z92 1)⟩,⟨Z542,(R u37 Z1974 37),Z3206,Z542⟩,⟨Z992,(R u37 Z2291 37),Z3524,Z992⟩,⟨(R u96 Z1222 96),Z2644,Z4151,(R u96 Z1222 96)⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R Z1737 u33 33) u42 42) u50 50),(R u121 Z2931 121),(R u36 Z156 36)⟩,⟨(R Z613 u80 80),(R u36 Z2028 36),(R Z3261 u111 111),(R Z613 u80 80)⟩,⟨(R u85 Z1062 85),Z2383,Z3666,(R u85 Z1062 85)⟩,⟨Z1305,(R u114 Z2677 114),Z1305,Z1305⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 (R u114 Z2977 114) 121),(R u79 Z343 79)⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),(R (R Z2086 u33 33) u42 42),(R u96 Z3306 96),(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨(R u85 Z1112 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3820,(R u85 Z1112 85)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R u114 Z2796 114),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 (R u78 Z1529 78) 96),Z2849,(R u1 Z44 1)⟩,⟨(R u78 Z497 78),(R u101 Z1935 101),(R u121 Z3138 121),(R u78 Z497 78)⟩,⟨Z943,Z2255,Z3470,Z943⟩,⟨Z1180,Z2610,(R (R Z4117 u42 42) u106 106),Z1180⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1583 96),Z2908,(R u65 Z127 65)⟩,⟨(R u79 Z556 79),(R u101 Z1988 101),Z3210,(R u79 Z556 79)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2329,Z3551,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1227,Z2652,Z1227,Z1227⟩⟩,⟨⟨(R u36 Z160 36),(R u36 Z1771 36),(R u121 Z2935 121),(R u36 Z160 36)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2045,Z3293,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u21 Z1078 21),Z2390,Z3703,(R u21 Z1078 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2698 u100 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z403 u80 80),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z3027 121),(R Z403 u80 80)⟩,⟨Z795,Z2170,(R u96 Z3310 96),Z795⟩,⟨(R u21 Z1133 21),(R (R Z2483 u80 80) u111 111),Z3825,(R u21 Z1133 21)⟩,⟨(R u92 (R Z1444 u91 91) 92),Z2806,(R u92 (R Z1444 u91 91) 92),(R u92 (R Z1444 u91 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z1539 96),(R Z2856 u117 117),(R u65 Z65 65)⟩,⟨(R u27 Z515 27),(R u101 Z1941 101),(R Z3155 u117 117),(R u27 Z515 27)⟩,⟨(R u27 Z956 27),(R (R Z2273 u100 100) u106 106),Z3491,(R u27 Z956 27)⟩,⟨Z1201,(R (R Z2618 u59 59) u179 179),(R (R Z4123 u42 42) u106 106),Z1201⟩⟩,⟨⟨Z139,(R u79 Z1595 79),(R u57 Z2923 57),Z139⟩,⟨Z570,Z2011,Z3231,Z570⟩,⟨(R u92 Z1029 92),(R (R Z2354 u14 14) u42 42),Z3632,(R u92 Z1029 92)⟩,⟨(R u57 Z1245 57),Z2656,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z179,Z1782,(R u121 Z2939 121),Z179⟩,⟨(R (R u78 Z718 78) u80 80),Z2052,Z3298,(R (R u78 Z718 78) u80 80)⟩,⟨(R u21 Z1085 21),(R Z2406 u15 15),Z3756,(R u21 Z1085 21)⟩,⟨(R u27 Z1355 27),Z2769,(R u27 Z1355 27),(R u27 Z1355 27)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1895 101),(R u121 Z3039 121),(R u1 Z408 1)⟩,⟨Z894,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3319,Z894⟩,⟨(R u21 Z1143 21),Z2488,(R (R Z3907 u42 42) u106 106),(R u21 Z1143 21)⟩,⟨(R Z1470 u157 157),Z2814,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
