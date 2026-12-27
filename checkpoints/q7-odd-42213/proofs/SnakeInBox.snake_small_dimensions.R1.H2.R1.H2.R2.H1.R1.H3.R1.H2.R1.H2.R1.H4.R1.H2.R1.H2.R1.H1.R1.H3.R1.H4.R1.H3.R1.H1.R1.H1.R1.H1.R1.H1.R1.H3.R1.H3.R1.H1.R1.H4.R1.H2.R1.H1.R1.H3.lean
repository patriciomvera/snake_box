import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2649930 : Store4 := (node (node (node (node (node (lf 57349) (lf 8707709976289488437388) (lf 7583965261) (lf 68727664902204)) (node (lf 13892722831) (lf 32988905898004) (lf 8389369933) (lf 3277117)) (node (lf 990895282853224588) (lf 139100905971885) (lf 9076870068535266394278) (lf 12080021539)) (node (lf 100617059377319) (lf 5436399685) (lf 1974385) (lf 1597547))) (node (node (lf 1089541) (lf 16040452263) (lf 5839151123) (lf 7449862207)) (node (lf 1204243) (lf 101717107957927) (lf 1135028616360984732) (lf 3277149)) (node (lf 10805813393) (lf 105015844192430) (lf 1117020816129425576) (lf 16107044899)) (node (lf 22542605918217) (lf 1925327) (lf 8892402629997261095088) (lf 15301640278))) (node (node (lf 2617319431) (lf 91882494582086001678942224) (lf 120960574963908) (lf 3260675)) (node (lf 10182981046450943836164) (lf 16711622837) (lf 6174670880) (lf 3219847)) (node (lf 29139809902597) (lf 1630403) (lf 68727060930605) (lf 136350717116456)) (node (lf 8560118009301034107016) (lf 14832738501) (lf 2056403) (lf 136354877866086))) (node (node (lf 11342520455) (lf 3691405331) (lf 14832853147) (lf 3309861)) (node (lf 14698127515) (lf 8389107771) (lf 1062977070778040516) (lf 10469269532)) (node (lf 125905692565637) (lf 125907840311429) (lf 9298226494919463764140) (lf 12214517814)) (node (lf 3288703013) (lf 14966989007) (lf 1153058410315186360) (lf 3288703013)))) (node (node (node (lf 286739) (lf 7449485359) (lf 663569) (lf 141304224768221)) (node (lf 927837190414786694) (lf 103366442524850) (lf 51132995575837) (lf 3293509)) (node (lf 104464343318670) (lf 1135011022429913260) (lf 9076870067985174806694) (lf 1335363)) (node (lf 127005875314855) (lf 4698177544) (lf 62129789829200) (lf 16643981379))) (node (node (lf 2483200005) (lf 8781505959783715618958) (lf 981901281160872082) (lf 7382745150)) (node (lf 5570224147) (lf 1107989974287311026) (lf 6376054863) (lf 3309923)) (node (lf 303139) (lf 4094042145) (lf 909419) (lf 16912769148)) (node (lf 26391030841352) (lf 1679437) (lf 1007715) (lf 16107044950))) (node (node (lf 4765048839) (lf 97318390276241) (lf 52232641372183) (lf 3350935)) (node (lf 1252047976952643590) (lf 4094124083) (lf 15504023779) (lf 92368640737296)) (node (lf 55528894341157) (lf 5704884293) (lf 110016824881924623630434348) (lf 13087703092)) (node (lf 876591) (lf 15906480269) (lf 1728691) (lf 16643981419))) (node (node (lf 86321394720901) (lf 12148170899) (lf 16846119067) (lf 3260711)) (node (lf 1286173) (lf 4094074909) (lf 1062977070777794724) (lf 100066027552796)) (node (lf 8412490009117514285188) (lf 1026932878448541828) (lf 62129856897071) (lf 15772074038)) (node (lf 7315234853) (lf 16040714439) (lf 2056315) (lf 7315234853)))) (node (node (node (lf 1335429) (lf 4228243471) (lf 132505178579089) (lf 141304224522429)) (node (lf 114908697059469) (lf 1499191) (lf 139103053766813) (lf 3162443)) (node (lf 122058542678158) (lf 516155) (lf 136905372803303) (lf 704547)) (node (lf 127005338427527) (lf 745551) (lf 141303419363565) (lf 14227783764))) (node (node (lf 11074084997) (lf 7583703087) (lf 50583239802948) (lf 17249042672)) (node (lf 29139004465171) (lf 101717107974313) (lf 6376054863) (lf 3342701)) (node (lf 1351843) (lf 4161142816) (lf 1958123) (lf 13087604776)) (node (lf 128104447402121) (lf 6241755205) (lf 811059) (lf 15301697636))) (node (node (lf 13355835527) (lf 797232803100295312) (lf 51682885550102) (lf 3162391)) (node (lf 12349341832) (lf 16845873339) (lf 59930162274341) (lf 116557896908816)) (node (lf 99517413531813) (lf 5704818693) (lf 139104396091597) (lf 126455917625396)) (node (lf 1532077) (lf 7449747535) (lf 16577781943) (lf 136355548954736))) (node (node (lf 95118293049477) (lf 6863008549520194945170) (lf 8389369947) (lf 3195179)) (node (lf 103914386186381) (lf 8389107741) (lf 60480052543558) (lf 125354795368476)) (node (lf 30239321546759) (lf 6912925767) (lf 7449927727) (lf 14227767363)) (node (lf 12685025453) (lf 16040714383) (lf 1007707) (lf 12685025453)))) (node (node (node (lf 1597575) (lf 12819243183) (lf 5839167571) (lf 1153060609606779068)) (node (lf 7674638247921714299016) (lf 34088551858214) (lf 139103053652125) (lf 3293515)) (node (lf 2214830097) (lf 4228341815) (lf 132506789388457) (lf 15436374118)) (node (lf 8486285992611741450374) (lf 1794253) (lf 141303419314385) (lf 15772319828))) (node (node (lf 13221798021) (lf 7583703085) (lf 50583239688212) (lf 3195139)) (node (lf 46731190509573) (lf 136901614297257) (lf 6376005665) (lf 3309935)) (node (lf 1351717) (lf 581699) (lf 68727060930661) (lf 126455112319016)) (node (lf 8560118009301034123428) (lf 14027432133) (lf 2023651) (lf 138553766936676))) (node (node (lf 2751537159) (lf 3691421747) (lf 8255152219) (lf 3293463)) (node (lf 118759605141640) (lf 9224227824150620029082) (lf 59380406452260) (lf 15771762704)) (node (lf 125906229469349) (lf 55531042021381) (lf 139104127590573) (lf 136351522422836)) (node (lf 1925295) (lf 7449862223) (lf 141303956185305) (lf 1925295))) (node (node (lf 918828892453707908) (lf 32988906012708) (lf 68725718605853) (lf 3326251)) (node (lf 121508719730829) (lf 103916399665309) (lf 128108608413863) (lf 136349911810076)) (node (lf 56628540137479) (lf 56630687883271) (lf 132507191861423) (lf 15301640259)) (node (lf 15906218149) (lf 7583965263) (lf 16846119099) (lf 15906218149))))) (node (node (node (node (lf 155653) (lf 1433647) (lf 7583965261) (lf 68727664771132)) (node (lf 11745222791) (lf 103915996995749) (lf 6241755165) (lf 3350935)) (node (lf 12819062927) (lf 139100905971869) (lf 8781695141208057757862) (lf 12080930868)) (node (lf 96218610196615) (lf 4765294601) (lf 62129856946257) (lf 1925315))) (node (node (lf 1409359877) (lf 12819226767) (lf 14698586323) (lf 8188182622)) (node (lf 1543675923) (lf 105015642841255) (lf 1826911) (lf 3342685)) (node (lf 1319057) (lf 4228358193) (lf 1117024664621449384) (lf 16107462768)) (node (lf 26940786663433) (lf 1794243) (lf 9445818464107209818288) (lf 15435874390))) (node (node (lf 4764803079) (lf 97318524493969) (lf 120960776315076) (lf 3293443)) (node (lf 47832446984211) (lf 16711622825) (lf 1859683) (lf 85771570872336)) (node (lf 55528894308389) (lf 1728707) (lf 68726792429645) (lf 138549740404776)) (node (lf 385069) (lf 15906480325) (lf 2056371) (lf 138553901154406))) (node (node (lf 9731907717) (lf 92484965266054652776169490) (lf 14967070931) (lf 3326245)) (node (lf 120407060603027) (lf 68723570860085) (lf 1062977070778040484) (lf 10940022812)) (node (lf 125906229436549) (lf 125908377182341) (lf 1957999) (lf 125356540198966)) (node (lf 4094042157) (lf 16040730831) (lf 1153058410315055288) (lf 4094042157)))) (node (node (node (lf 9518817198302440767492) (lf 4228243495) (lf 7583965201) (lf 141304224768189)) (node (lf 1187857) (lf 101167217918116) (lf 105181121517887267174711324) (lf 3342661)) (node (lf 122056529363086) (lf 1135011022429847708) (lf 132506789404901) (lf 1597603)) (node (lf 127004935774343) (lf 5369282568) (lf 62129789829168) (lf 16644595832))) (node (node (lf 4630683653) (lf 1450033) (lf 1744981) (lf 67077592039486)) (node (lf 12013756563) (lf 1107986675685277862) (lf 778327) (lf 3342691)) (node (lf 319523) (lf 4161241136) (lf 876643) (lf 98967321215016)) (node (lf 26391030824968) (lf 5436448837) (lf 1007699) (lf 16643981398))) (node (node (lf 11208302727) (lf 132503030833321) (lf 51682885648454) (lf 3178773)) (node (lf 14563942537) (lf 12819341499) (lf 1876069) (lf 98965710602256)) (node (lf 55528894275589) (lf 6778626117) (lf 110016824868412175078228012) (lf 116560312827956)) (node (lf 10994736881380318609442) (lf 1695823) (lf 1126035161941164210) (lf 16644923512))) (node (node (lf 95117487743109) (lf 12550856883) (lf 9224371956933029675162) (lf 3309863)) (node (lf 33537319477269) (lf 8389107765) (lf 1892455) (lf 13087506460)) (node (lf 1368103) (lf 1026937276495052932) (lf 7584211023) (lf 131953610063926)) (node (lf 7315365933) (lf 13893165199) (lf 1024123) (lf 7315365933)))) (node (node (node (lf 1597573) (lf 7449600047) (lf 131955422773452) (lf 139104127525053)) (node (lf 114908697043081) (lf 34638307680279) (lf 139103053717709) (lf 3195211)) (node (lf 122058542629006) (lf 4228309039) (lf 132506789404841) (lf 1335382)) (node (lf 127005875298439) (lf 12175328519692063703106) (lf 141303419363537) (lf 125358553464916))) (node (node (lf 13221568645) (lf 3288703017) (lf 50583239802900) (lf 17249009904)) (node (lf 46731190509587) (lf 12416639157) (lf 14967062734) (lf 3211631)) (node (lf 1368227) (lf 4026925088) (lf 1925347) (lf 116559507521576)) (node (lf 97318121808009) (lf 7315497029) (lf 679987) (lf 15772450916))) (node (node (lf 13356032135) (lf 1080961229026328744) (lf 16711885013) (lf 3211543)) (node (lf 14496825480) (lf 12819325107) (lf 59380406698052) (lf 9664380944)) (node (lf 95119098552453) (lf 6778560517) (lf 139104396091565) (lf 12080472116)) (node (lf 1925293) (lf 6375989319) (lf 2039929) (lf 138554572243056))) (node (node (lf 112710479093893) (lf 1482805) (lf 6241869853) (lf 3244331)) (node (lf 121506572230797) (lf 68723570810925) (lf 60480052543526) (lf 126454307012636)) (node (lf 56628540153895) (lf 5839052807) (lf 110620845065368920025317422) (lf 14228676692)) (node (lf 15906250925) (lf 8781650092566125265038) (lf 1007675) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 16040468655) (lf 6107603027) (lf 1139548160517701820)) (node (lf 7674638256168252850316) (lf 34088551858198) (lf 1135028616763703500) (lf 3342667)) (node (lf 270365) (lf 4228309039) (lf 136904835899561) (lf 1925155)) (node (lf 8486322024707295297670) (lf 1925325) (lf 141303419314353) (lf 131955623329876))) (node (node (lf 882795696314450053) (lf 3288670225) (lf 121510599237829) (lf 3219847)) (node (lf 46732801187861) (lf 16711622839) (lf 6308986960) (lf 3342703)) (node (lf 29140078370853) (lf 680003) (lf 62129722662989) (lf 11275165736)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 2023635) (lf 15435915366))) (node (node (lf 2751537157) (lf 3959857203) (lf 6376087635) (lf 3326231)) (node (lf 118759605141640) (lf 1548349) (lf 130307766132933) (lf 131951059927056)) (node (lf 125905424130181) (lf 97926681115943859833552900) (lf 130307497500845) (lf 138550545711156)) (node (lf 1925307) (lf 7449731087) (lf 141303956185273) (lf 1925307))) (node (node (lf 9731956871) (lf 32988906012692) (lf 6241820749) (lf 3244337)) (node (lf 846764701413228684) (lf 139100906021045) (lf 127008828350631) (lf 138548935098396)) (node (lf 88858040197222780681601030) (lf 98531217821735768159698950) (lf 131407143362735) (lf 15302418532)) (node (lf 12684992653) (lf 7583965263) (lf 1135045110511911098) (lf 12684992653))))) (node (node (node (node (lf 286725) (lf 3288719399) (lf 5436448785) (lf 68726725247036)) (node (lf 13892706439) (lf 103916265447589) (lf 8389369885) (lf 3178821)) (node (lf 14966546575) (lf 139100905906333) (lf 9076843046387410583718) (lf 12214255651)) (node (lf 127005338443943) (lf 5436399625) (lf 62129856946225) (lf 16107044931))) (node (node (lf 2483101701) (lf 16040583343) (lf 14295916691) (lf 8188182590)) (node (lf 5570207763) (lf 855785096552530086) (lf 6376087639) (lf 3318163)) (node (lf 10805813393) (lf 4228358177) (lf 1925227) (lf 16644333688)) (node (lf 26391030841380) (lf 1925339) (lf 9445818464106941382832) (lf 876630))) (node (node (lf 2617434119) (lf 132503030849705) (lf 52232641470535) (lf 3318163)) (node (lf 47832446984199) (lf 1116994424628740264) (lf 6913040483) (lf 9663963152)) (node (lf 55528088969221) (lf 1859779) (lf 68726792429613) (lf 100067638165556)) (node (lf 483373) (lf 13758931085) (lf 1859795) (lf 16107044971))) (node (node (lf 11342520453) (lf 12282405043) (lf 14967070875) (lf 3211559)) (node (lf 14698111123) (lf 68723570860061) (lf 1044961022799544484) (lf 92369446043676)) (node (lf 6641602578041397330052) (lf 1026937276964839618) (lf 7584211047) (lf 126456051843126)) (node (lf 7315267629) (lf 14027448463) (lf 1121531562716496056) (lf 7315267629)))) (node (node (node (lf 1106053) (lf 3154436111) (lf 7583965201) (lf 139105067180253)) (node (lf 2951695242168969052168) (lf 103366241173668) (lf 139103053766869) (lf 3293511)) (node (lf 122058542678170) (lf 1564735) (lf 136904835916005) (lf 14227767331)) (node (lf 100617059360903) (lf 5369266184) (lf 62129789599792) (lf 16912449603))) (node (node (lf 4630814725) (lf 3288719401) (lf 51132995624981) (lf 141304224751857)) (node (lf 14161240211) (lf 1107989974287311014) (lf 778319) (lf 3178861)) (node (lf 417827) (lf 4161241120) (lf 1007723) (lf 100066832859176)) (node (lf 101716168335525) (lf 6241787981) (lf 1007667) (lf 16912449622))) (node (node (lf 13355786375) (lf 132503030833297) (lf 51682885648406) (lf 3293461)) (node (lf 14564139169) (lf 12685107379) (lf 59930162520133) (lf 100065222246416)) (node (lf 88255274378863047984037892) (lf 5167947781) (lf 139104396091621) (lf 12080300084)) (node (lf 1433773) (lf 5436465223) (lf 16712130791) (lf 16912449643))) (node (node (lf 95118293082253) (lf 12282388627) (lf 1810525) (lf 3326247)) (node (lf 51129505521685) (lf 4094009373) (lf 56631493189671) (lf 116558702215196)) (node (lf 30239724216359) (lf 1630279) (lf 7584210991) (lf 136351656640566)) (node (lf 3984766962290204639244) (lf 16040845519) (lf 8389615707) (lf 3984766962290204639244)))) (node (node (node (lf 1204359) (lf 4058562945784431820814) (lf 114912791199888) (lf 1153060609606910172)) (node (lf 6493974569610265067656) (lf 30239992635415) (lf 121510330736797) (lf 3244363)) (node (lf 1318945) (lf 516151) (lf 136904835915945) (lf 15302156388)) (node (lf 6715398561535624495238) (lf 1695949) (lf 141303419347177) (lf 126458065109076))) (node (node (lf 11074117765) (lf 62125695672361) (lf 46734747664404) (lf 3162371)) (node (lf 46732801122323) (lf 136901614297269) (lf 6376104017) (lf 3244399)) (node (lf 1466531) (lf 1597507) (lf 2056427) (lf 11274993704)) (node (lf 128105521225897) (lf 7315628109) (lf 67076786634802) (lf 131956697071716))) (node (node (lf 891803995215036551) (lf 1080961229026328720) (lf 16644776148) (lf 3227927)) (node (lf 14497022112) (lf 12819325083) (lf 59380406698020) (lf 125353990062096)) (node (lf 125905692598437) (lf 55531042086981) (lf 132507057627309) (lf 15772057652)) (node (lf 1433763) (lf 7449731143) (lf 141303956299993) (lf 138555109113976))) (node (node (lf 112711552966797) (lf 29140480991253) (lf 68725718605909) (lf 3260715)) (node (lf 121508719730843) (lf 68723570810909) (lf 56631426072614) (lf 15771861020)) (node (lf 56627600613383) (lf 6912794631) (lf 132507192058063) (lf 704579)) (node (lf 12684992677) (lf 1712209) (lf 16980599003) (lf 12684992677)))) (node (node (node (lf 1597587) (lf 12819226791) (lf 5704933395) (lf 1153060608667254972)) (node (lf 7674638256168252850312) (lf 30239925518358) (lf 1135028616763703452) (lf 3178845)) (node (lf 270353) (lf 12819325111) (lf 136905372803241) (lf 1335403)) (node (lf 1384489) (lf 1695939) (lf 9445818464107210014928) (lf 136353669906516))) (node (node (lf 1105927) (lf 7583703081) (lf 120960776315090) (lf 3227907)) (node (lf 46732801122309) (lf 12416622761) (lf 6308986912) (lf 3252619)) (node (lf 24741763391493) (lf 811075) (lf 62129722662957) (lf 15771959336)) (node (lf 8560118005452542083208) (lf 15906513101) (lf 2023603) (lf 15772467302))) (node (node (lf 2751602697) (lf 3557187603) (lf 14967087323) (lf 3178789)) (node (lf 10537361555) (lf 4094124085) (lf 128108474179749) (lf 136349106503696)) (node (lf 99517413499013) (lf 125908377247941) (lf 8855504637150434525356) (lf 13087719478)) (node (lf 1053944579064430754) (lf 4058707078566841466894) (lf 141303956054201) (lf 1053944579064430754))) (node (node (lf 96216999387271) (lf 29140413874196) (lf 8389369941) (lf 3326257)) (node (lf 990879889489084556) (lf 139100906021021) (lf 131407143297191) (lf 11274616867)) (node (lf 88859811084653856798556166) (lf 127007486173319) (lf 1080995317913600174) (lf 15436636262)) (node (lf 15906349229) (lf 5436465169) (lf 2072701) (lf 15906349229))))) (node (node (node (node (lf 286727) (lf 4228259887) (lf 925777) (lf 141304224768237)) (node (lf 13892968591) (lf 846777897163571364) (lf 68725718556749) (lf 3227973)) (node (lf 14966841499) (lf 851282596235411612) (lf 9076870068535266164902) (lf 12215148598)) (node (lf 100616656707719) (lf 5369282628) (lf 62129856716849) (lf 16107724912))) (node (node (lf 4630585349) (lf 16040452239) (lf 14698569875) (lf 8188051518)) (node (lf 3422740499) (lf 9076653869361651925158) (lf 778331) (lf 3162467)) (node (lf 1335331) (lf 4228259873) (lf 893035) (lf 16912449571)) (node (lf 22542538801160) (lf 1053962173398220994) (lf 9445818463007429755056) (lf 1925206))) (node (node (lf 4764917767) (lf 132503030849681) (lf 47834326425623) (lf 3326211)) (node (lf 1252030384766599174) (lf 4228358203) (lf 106993846205060452603936802) (lf 10939924496)) (node (lf 29140078338053) (lf 1613893) (lf 110016382146554406048989228) (lf 12080144436)) (node (lf 876589) (lf 15906611405) (lf 1859763) (lf 16108052592))) (node (node (lf 11342585993) (lf 12550840499) (lf 14698569883) (lf 3227943)) (node (lf 981886983818403986) (lf 4094074925) (lf 1062975421309026468) (lf 98966515908636)) (node (lf 8412526040113757855906) (lf 954875284410613892) (lf 62129856897103) (lf 12214689846)) (node (lf 4094009381) (lf 14966972615) (lf 1153058409375531192) (lf 4094009381)))) (node (node (node (lf 1204357) (lf 7449468967) (lf 132505178595473) (lf 141304224653501)) (node (lf 2951695242168969035784) (lf 103366442524836) (lf 121510733455517) (lf 3342663)) (node (lf 999903581619568782) (lf 4228341815) (lf 128108608659625) (lf 14228414548)) (node (lf 127005875364007) (lf 647245) (lf 62129655382064) (lf 16913031292))) (node (node (lf 9463472261) (lf 62125695688745) (lf 51132995510293) (lf 17249042680)) (node (lf 115460667555987) (lf 1107989974220161190) (lf 6376087639) (lf 3309933)) (node (lf 811043) (lf 34088887386144) (lf 1941739) (lf 11274838056)) (node (lf 101716705222823) (lf 7315529805) (lf 811091) (lf 126459138850916))) (node (node (lf 11208351879) (lf 132503030800529) (lf 47834259308566) (lf 3326229)) (node (lf 14564139145) (lf 12685107355) (lf 55531981545509) (lf 13087408144)) (node (lf 88255274414894044026257412) (lf 6778691653) (lf 132507057823917) (lf 125356405981236)) (node (lf 1417379) (lf 6376005711) (lf 16712130743) (lf 16913358972))) (node (node (lf 112710479126669) (lf 12550824083) (lf 6241869909) (lf 3162411)) (node (lf 51131384569869) (lf 8389107757) (lf 61029808136231) (lf 10469687324)) (node (lf 56628003282983) (lf 5839118407) (lf 7449927759) (lf 138550679928886)) (node (lf 11879686309) (lf 14966972559) (lf 8389615675) (lf 11879686309)))) (node (node (node (lf 1335431) (lf 11879702695) (lf 1728595) (lf 1153060609606910140)) (node (lf 7674566190327676371080) (lf 34638307581975) (lf 139103053717661) (lf 3260747)) (node (lf 2214830097) (lf 516143) (lf 136905372803301) (lf 15435874339)) (node (lf 8486322024707362447522) (lf 1679555) (lf 141303419347121) (lf 14227955796))) (node (node (lf 13221601413) (lf 3288702993) (lf 414377900465750036) (lf 3187075)) (node (lf 29139004465157) (lf 12416639145) (lf 6376103969) (lf 3285391)) (node (lf 1859747) (lf 565315) (lf 1941613) (lf 125355600674856)) (node (lf 6789194545579406164104) (lf 6241755149) (lf 2056439) (lf 136354743648356))) (node (node (lf 1122313) (lf 1466419) (lf 6376104027) (lf 3277079)) (node (lf 14497022088) (lf 16845889723) (lf 55531914428452) (lf 126453501706256)) (node (lf 99517145063557) (lf 46734412128261) (lf 139104127590605) (lf 131953475846196)) (node (lf 1532079) (lf 5302181903) (lf 136905775325369) (lf 1532079))) (node (node (lf 918828891648401540) (lf 33538661720085) (lf 51133398294557) (lf 3309867)) (node (lf 121508719763613) (lf 95509714816837451367415836) (lf 60480052314150) (lf 131951865233436)) (node (lf 56628540203047) (lf 56630687948871) (lf 132507192058031) (lf 1597526)) (node (lf 11611185293) (lf 663631) (lf 16980598971) (lf 11611185293)))) (node (node (node (lf 873787397950718084) (lf 11745419407) (lf 6107619411) (lf 8255168575)) (node (lf 7674638256168252833928) (lf 34088551759894) (lf 1135028616763637916) (lf 3195229)) (node (lf 1319069) (lf 12819292335) (lf 1080992019110461608) (lf 1925283)) (node (lf 26940786663461) (lf 1794255) (lf 9445818464107210014896) (lf 138552693194836))) (node (node (lf 1543577607) (lf 7583703057) (lf 118761551708356) (lf 3252619)) (node (lf 10182836931262867980292) (lf 136901614280873) (lf 6308888608) (lf 3187075)) (node (lf 55528357437477) (lf 1614019) (lf 68727060930637) (lf 131952670539816)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 2056419) (lf 131956831289446))) (node (node (lf 9731907719) (lf 3959873587) (lf 14832853203) (lf 3227941)) (node (lf 12550643867) (lf 4094124061) (lf 130307497435301) (lf 138548129792016)) (node (lf 125906229502117) (lf 117111747289221) (lf 9298240007368015970476) (lf 116560447045686)) (node (lf 1417261) (lf 14027448519) (lf 1153058410315186392) (lf 1417261))) (node (node (lf 11745239183) (lf 270245118056103956) (lf 6241820701) (lf 3309875)) (node (lf 990895282853224602) (lf 103915996946589) (lf 9076870068535266394310) (lf 11275624488)) (node (lf 88859811120685952352403462) (lf 113263053914246) (lf 1076488969238724782) (lf 1925187)) (node (lf 15906218125) (lf 663629) (lf 68727664902236) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x112a3ebc3710895 0x1be23ecc3770952 0x16f415647db892e 0x99415442a5854a) (w 0x1f760ab828e855b 0x11323efc5eb0c4d 0x16ac21847e18832 0xd3c26c47e38bfe)) (q (w 0x189a3f3c5390fcb 0xdc41c447e98b56 0x1fb61b884508fd7 0xa623f7c4810979) (w 0x5340e5831b02da 0x18dc31f865d0ce6 0x1fc600586350c7a 0x1fce2de85c70a01))) (q (q (w 0x10f23fac5650c49 0x16b414d47f78846 0x16cc22647f98c4e 0x1ff62e0843c8ff7) (w 0x96414d47ff8c2a 0x9bc13683209003 0x201620c84329007 0x19a2403c0dd01f5)) (q (w 0x16dc30a46698d6e 0x202e26284f09013 0x1a4a406c4190895 0xb043a0480f8d82) (w 0x16bc26b4811857a 0x20562d586229027 0xb0c3ac48178896 0x189a408c8110e56)))) (q (q (q (w 0x194c0634819862a 0x207608f81089037 0xa6240fc5bd0511 0x42a106c211041a) (w 0xf2430d4821823e 0x209612c827c9047 0x1872413c5ad0c45 0x191432c48298a9a)) (q (w 0x19dc35286988c8b 0xa2232cc1cb0726 0xf6c40b482b84d2 0x192433c43d787ae) (w 0x1fa422543db8396 0x20b62d884d68cf3 0x1d32417c3030c31 0x34a418c735057a))) (q (q (w 0x1af432a4833823e 0x20d624b843c8cab 0x20de39582b70e89 0x20dc15e82b30e59) (w 0x1b9415b86e8906f 0x196e324865a9073 0x7bc0ee483b818e 0x1c943c5801e907b)) (q (w 0x1cec15b87668f17 0xadc161876c907f 0x12642a8861c9083 0x211620c84349087) (w 0x1782423c3030511 0x4cc0de4849857e 0x14dc30e484b8262 0x213e2f88626909b))))) (q (q (q (q (w 0x21462dd85c90555 0x72a429c46d0c31 0x159431446778cee 0x109c071846a90ab) (w 0x11ae3f4844c81c7 0x1812423c265108d 0x96413d48578a72 0x216e242860290b3)) (q (w 0x21762b085a10c61 0x217e18a823d0661 0x180a430c62d0f52 0x15c06d48638bd6) (w 0x219e08a811090cb 0x1d12434c2c10e95 0xa62435c2bb0582 0x50c13c486d862a))) (q (q (w 0x21c61e1855e90df 0xf9c439c4650965 0x9e243ac1110212 0x203c359487785ea) (w 0x21e62b9880f8726 0x21ee43685ad1031 0x1af431e487d8956 0x157a43fc00b0ce6)) (q (w 0x220627084e503f2 0x157c0f981f90381 0x221618081dc9107 0x1384443c5370b1d) (w 0x222e23684409113 0xa24442c2fb1109 0x18e431d881a911b 0x120425d463b8016)))) (q (q (q (w 0x224612c8278911f 0xa2a449c5a909a9 0x12ac225489584ca 0x22662ab84e2912f) (w 0xa6244dc2db0511 0x96414c489d8b62 0xbf418281dc913f 0x228e0a184d69143)) (q (w 0x44408582d50641 0x191e3248646914b 0x21c2324c269015d 0x70427281f30b2e) (w 0x165e15f815909c6 0x21c621885af09a5 0xa2418e81f503b9 0x229e13282ad0516))) (q (q (w 0x189a454c26b0b95 0x50c0d248ab8bd2 0x119e23385ca915b 0x17fa457c26b03b9) (w 0xc5444f48b18bd6 0x11fc05d84329167 0x22de175827a916b 0x65245cc4070981)) (q (w 0x6a20d7c217035e 0x101c1c548bb847a 0x22fe43e876a917b 0xbac460c5410c01) (w 0x231611583329187 0x12fa463c5850c01 0xd3c21c48c9881a 0x23361a784309197)))))) (q (q (q (q (q (w 0x18f631f863d0015 0x203231fc0df0219 0xd3c3a7480d8956 0x23461ed86ba919f) (w 0xaa2469c34f0ec5 0x22be099818f115e 0x172a46ac265050d 0x774457826b05ae)) (q (w 0x7a46bc18f0266 0x6140ee48d984d2 0x21fe43f81ca91b7 0x130246ec2b51129) (w 0x19cc0e548df8812 0x23862d484d28ce7 0x77234ac6950725 0x236217fc2ff05f2))) (q (q (w 0x2366147828902ae 0x10c4471c5ab0c05 0x239e1a7838691cb 0x8f445648e9880e) (w 0x23b60fa828891d7 0x9c2477c47f1171 0x1a408040ab8156 0xb6606f82d891e3)) (q (w 0x138a479c2b50559 0xd1c21a48f58ab2 0x23e62d6862691ef 0x11ec21848fb90da) (w 0x18dc31a800a91fb 0x18de23f84bc8c6b 0x6ba47fc47d0979 0x11fc37441af8266)))) (q (q (q (w 0x240e1a0837e9203 0x84c2b9831111a1 0xa72468c6230c4e 0x11b421e490584b2) (w 0x77430388a8920f 0x242620387a89153 0x61415f888511b1 0x994446490b8266)) (q (w 0x2172446c133032a 0xa3c134801f02c6 0x180242ec5e10512 0x50c0d3490d85d6) (w 0x244606e80fe921f 0x180a489c0531205 0x245e13d89158b5a 0x110a48cc24d0135))) (q (q (w 0x7442fd491b86c6 0x7462e0853511ae 0x12f248ec4ab0e69 0x374057491f8956) (w 0x1094491c26d1243 0xb0443e874c924b 0x114c2f2892790d6 0x24a627c85cd02d6)) (q (w 0x25404e806f0825 0x5ac493492b824a 0x1d2c406874c925b 0x12fa497c92906da) (w 0x20343af4931822a 0x48c04e493390fa 0x27408a8860926b 0x22f402b805d0da6))))) (q (q (q (q (w 0x24cc39a87a90ec2 0x223410b818f0c5a 0xe841b6816b1216 0x14c1bf83eb07be) (w 0x46c477488d8682 0x5ac43e876e91df 0x77416582ac9217 0x63c46e828903ea)) (q (w 0x22343d6890b04ca 0x24b41bf83a1125e 0x14c1a085cd0266 0x249c2f0488d9252) (w 0x13e42e6816b111a 0x2ec23f8804911b 0x1ccc40687349217 0x24a602c88bc924f))) (q (q (w 0x1eb249bc063012d 0x22a249cc36d101a 0x3c27188f50852 0x22a61b283670072) (w 0x3c49dc4290b95 0x15640ee816504d6 0x181e27084e50c0e 0x24f63d0890b0de1)) (q (w 0x24fe48588e90ded 0x1b4c4a0c05d1179 0x47c49f49438f52 0x1ed44a086d4928b) (w 0x7bc04c8943128a 0x250a4a0c0cb0076 0x1c4035893d127e 0xf7c49388d71282)))) (q (q (q (w 0x181c31685e507d6 0xaec49c83951152 0x4cc139818f06da 0xdfc1cf800f0852) (w 0x13e427d888d0312 0x1ae02983410b9a 0x34246bc9430e69 0x21d2493c2bb005e)) (q (w 0x40430485cb0546 0x24f2304c1331142 0x235c304893d927e 0x10a40358927126e) (w 0x18b41f583df001e 0x24e41ca88a90c0e 0x14c1bf839f06da 0x22341398189031e))) (q (q (w 0x17341a084f909f6 0x239c3d0406b8266 0x2082304c36d1212 0x7c304893d01ba) (w 0x18b4454860700d6 0x63c13981331272 0xfac1f3839f072a 0x13ec029834106fe)) (q (w 0x17341b6888d0312 0x22b43c9406b89f2 0x22a43cd8607047a 0x1ac3cf87330c5a) (w 0x5ac1bf8395073e 0x9cc02983410266 0x13ec4468189031e 0x17342f085cd09f2))))))) (q (q (q (q (q (q (w 0x1792035c2bb09f2 0xe841bf460788a6 0x173415d860700d6 0x1ae27c80530682) (w 0x27404a83bf0825 0x1cb443e87348c13 0x22fe45f87a89153 0x235e1b6816b1265)) (q (w 0x1d82473c0670139 0x5ac46b89279166 0x13e42e682c30c0e 0x1b3246bc06b111a) (w 0x22f402b805d126a 0x219c430493390fa 0xd9a430c4530bbe 0x1e8404c8889006e))) (q (q (w 0x15c02e88e90da6 0x242445e88610f22 0x22fc11e89330ec2 0xe541a0836d0b9a) (w 0x21861f583df07ce 0x2184433c62d0b49 0x6544548217043a 0x13e4099816b11ae)) (q (w 0xf7c03584fd09f6 0x2186029834106fe 0x22ca444c0e101fd 0x21843b788a982d6) (w 0x422035c88d00d6 0x8f4199486181ba 0x39c05685ca911b 0x22fe16185e6815b)))) (q (q (q (w 0x9ea46bc12301b1 0x17fa474c2f50176 0xa8c49d49098a72 0x47c410887501ba) (w 0xbd430142a38682 0xfac0e882a30dde 0x173415d837f073e 0x17f427d80530682)) (q (w 0x24ce035847d0856 0x12ac499816b124d 0x249e03585eb0946 0x24d62f588190ec1) (w 0x24d449983e706fd 0xd041b68927101a 0x249e03585eb00a6 0x1214499c11b0979))) (q (q (w 0xa8c49cc6ed126b 0xe7c1f383eb03a2 0x173415d860706fe 0x13ec27c80530682) (w 0x1d7a0e8c06b0bfa 0xa8e0b586071166 0x119a056c5fb0159 0x2ac08f80ad08d2)) (q (w 0x87408981110157 0x6540eb81d9043e 0x14c09982a30586 0xf9c48940ad84e6) (w 0x119e16186068547 0x17340e882a30159 0x1ac2fe84fb09f2 0x2ac08940ad924e))))) (q (q (q (q (w 0x75c10f821d10ea 0x181c15d82c3032a 0x13e402985cd0266 0x1e4403585fd09f6) (w 0x2b425184ab0f4e 0xcca055c273124e 0x15c06840ad8476 0xa8e034893683a3)) (q (w 0x222234c2cf0611 0x37408544fb843e 0x249e16085e49227 0x24b249bc11d0981) (w 0x1034260492d8156 0x2ae055892e881b 0x1d7a497c1f50615 0x24ee0b5818f10fa))) (q (q (w 0x1bb4242811b123d 0x1ac099893b05fe 0x14c1a0837f0742 0x2ac49686070f22) (w 0x217249dc5cd09f2 0x7c0ca815d042e 0xa3c144826904ca 0x181242ec13311b2)) (q (w 0x93c47348d98a6e 0x24f623e886291cf 0xf7c42e82db1276 0x2ac1bf83a1072a) (w 0x14c1a085cd125a 0x1ac2fe84fd09f2 0x2ae2d7889680d7 0x20621bfc2bb0bc1)))) (q (q (q (w 0x13f625584f98bd6 0x177a42ec4530bbd 0xd1c221492d8b9a 0x24fe29b858a9277) (w 0xaa24a0c40b0b1d 0x16c426a49438576 0x18aa4a3c27d128b 0x13c2315c4f10b52)) (q (w 0x7bc14349498b5e 0x7ce0f986170b86 0x188a4a5c07f0139 0x1324282494d8aca) (w 0x13ca4a7c5cd0a1a 0xfa42be4951898a 0x25560fb810092a7 0x255e2b785710cb1))) (q (q (w 0xa2a4acc5af09e9 0x185a4adc0db0062 0x17ac311495d8a6e 0x1064467843492bf) (w 0x258e29c860092c3 0x158c4b2c36d0a11 0x25a618687de92cf 0x17924b5c16b0555)) (q (w 0x24ba4b6c5cd0a1a 0x24be14582890596 0x25be02e840b0719 0x13624b8c07f0451) (w 0xa2409c85c312ba 0x63c153495d851e 0x25d64ac844e92e7 0xa3a4bbc34709ad)))))) (q (q (q (q (q (w 0x37c07f49798062 0x25f62a6861692f7 0x1e524bfc6170f9d 0x1e8a4c0c79b0aca) (w 0x1ea24c1c7950832 0xdc4227498586e2 0x20f610c883c930f 0xa1a4c4c04d0a09)) (q (w 0x171c145498b8b8e 0x191e323800a931b 0x13da4c7c05d0719 0x1fc088499186e2) (w 0x26560eb830a9327 0xaaa4cbc1630515 0x266613282ad043a 0x266e20585650b19))) (q (q (w 0xa2a4cec5d112e5 0xc3415248ed91da 0x162a4d0c16b133f 0x8ec36d49a38aca) (w 0x87c08849a5847a 0x4024d3c31f054a 0x131427a49a9806a 0x266445349ab86e2)) (q (w 0x26462b28990914f 0x26b6025804f0129 0x10fa4d7c3470075 0x17ac31249b18066) (w 0x26d62df84e69367 0x5a24dbc34f0f71 0x13ea4dcc03503ee 0x4c44dc44fb809e)))) (q (q (q (w 0x65e09981969373 0x17ea138c13504e1 0x14c42bf45fb8a6a 0xd9619f83648aff) (w 0xd9a214c3430851 0xcfc1b44367867e 0xdae19f836a86d3 0x66a0cac1330329)) (q (w 0x4cc0cc419b8266 0x15f6298857c8333 0x157a2aec52f0ab9 0x14bc2b0455f8a5e) (w 0x5a609881688ac3 0x59a0b2c13102c9 0x173c47941678262 0x20f6098883c91e7))) (q (q (w 0x152a4a9c53112a5 0x149c2a4454b8a4e 0x151e29385468a93 0x5fa0bdc12b02f5) (w 0x4ac0be417f8256 0x98e096826282fb 0xdea1adc33706b5 0x14a42b9437b8672)) (q (w 0x131e29584c68ae7 0x53a0a6c1290299 0x173c4a1414f8252 0xa8e09282a29287) (w 0x22ba0f9c30103e5 0x14bc44148af8ba2 0xf5e25883d69107 0x1fc24abc52912ad))))) (q (q (q (q (w 0x190c00547f18252 0x18e631c800a8c87 0x72a005c6410015 0x19c40e546418cde) (w 0x72e33a81ca8cdf 0xe4a131c67f04c5 0x1a4c1c946718d22 0x19fe34b83928ceb)) (q (w 0xe4a348c6990725 0x1aac26343938d36 0x1a5e35484c68d27 0x1942263c6a7098d) (w 0x1afc32046518d7e 0x19c635f86708c83 0x1a7a263c6bf098d 0x1b0431c46998d82))) (q (q (w 0x19be360866e8c73 0x197a33ac6c10ce9 0x1af4333465f8d7a 0x1a1e35e86868ccf) (w 0x72a005c6b70015 0x1adc33f41cb8d6e 0x1936352864c8cff 0x1a32344c6a50d11)) (q (w 0x1a94321468d8d4a 0x1a4635286908c87 0x19b2331c6830cc5 0x1a0c327466d8d06) (w 0x19f6341867c8c9f 0x7a341c783003d 0xd0c00f439d873a 0xcfe19f801e8687)))) (q (q (q (w 0x7a34dc781003d 0xd0400f4335866a 0xd161a2801e8683 0x7a1cbc397003d) (w 0x1cc400f43a38746 0x1a963bd801e8d3f 0x7a353c773003d 0x1e1c00f46a98f1e)) (q (w 0x1ade3bb801e8d57 0x7a35ec75d003d 0x1d2400f46bf8efa 0x1b3e367801e8d83) (w 0xe9a00fc6eb003d 0x1c2c1d3401d803a 0x4e00983a68dd7 0x1baa00cc019074d))) (q (q (w 0x1c7c34143a78e3e 0x1a6e38e869a8d07 0xd1219ac7090669 0x4bc3494345826e) (w 0x1a5e09786968d27 0x1a7a263c12f098d 0x1c54352469f8dfe 0x1a9e38786a68d4b)) (q (w 0x1aaa354c7290d51 0x1c4c35b46ab8e46 0x1af638386bc8d6f 0x1b0235fc7190d7d) (w 0x1b1c36746c18e06 0x7e371801e8d8f 0x165a367c8af0549 0x50c4a345978a36)))))))) (q (q (q (q (q (q (q (w 0x1c2e0a184d88dd7 0x1c7e0a1882d04f1 0x1cc612e825b10fd 0xa2c476803102d1) (w 0x6400e878a8e93 0xcca3aec7cb0026 0x1744282477385d2 0x92c18347778312)) (q (w 0x187430a85a70bee 0x18623bdc5190a9a 0x17043bec55d03fa 0x9a414547818786) (w 0x14e44a0478382b2 0xecc32c4787847e 0x135426b852703ca 0x22be1b887508f1f))) (q (q (w 0x114421083730c79 0x15943a84941889a 0x8fc19849478eae 0x26f60ab828a9377) (w 0xcfa3bec77d0c29 0x26fe221843d084a 0x18724e0c1890a01 0x11b425e49c3892e)) (q (w 0x271e1a38440938b 0x27264b185ad10dd 0x2524e5c5f31031 0x163a4e6c2190446) (w 0x26e408049cf880e 0x101c1c649d1851e 0xa3c09c84d693a7 0x15724eac4310b5e)))) (q (q (q (w 0x99c14449d783f2 0x276e253884e93b3 0x27761fd84030725 0xa342ae85c30c35) (w 0x4044dc806d00de 0x27860b9895093bf 0x278e29385290b15 0x279609581290349)) (q (w 0x279e34886af0a95 0x10c24f4c2610535 0x129c25e49eb88de 0x21324f7c46f13db) (w 0xf1c2ae49f188da 0x27d602b81aa93e7 0x18624fbc5f70c31 0x72c34048ab9156))) (q (q (w 0x11cc4f641cb85ee 0x27e601c836893db 0x1a404f49fb8786 0x27fe2d6829893fb) (w 0x15ac2f9847b0cb1 0x276c31486270976 0x280e0b8829c9403 0x13024d6c9ad00a9)) (q (w 0x18043e64a058806 0x258a503c5270a5a 0xdc1b449638bd6 0x40422083c51413) (w 0x283629685fe9417 0xb94507c5ef0c05 0x81c104862485cb 0xcec19b84309423))))) (q (q (q (q (w 0x81c10486289427 0x19c43568548942b 0x28660f28a178a4e 0x81c10289ff1421) (w 0x286e0f2854893ff 0x13524b8c31f12e1 0x16c427a4a1d8a56 0x28362938a0c943f)) (q (w 0x28860958129034d 0x21c2511c1e30c09 0x283a1aac54306aa 0x11c27a4a2585c2) (w 0x8241028950944f 0x28a626284d492a3 0x135a513c045144d 0x13142694a2b8056))) (q (q (w 0x28be1fb8694945b 0x28c61d883b509b1 0x28ce14685c30c31 0x149c50d83db0d61) (w 0x14b429486229437 0x28de2f98626946b 0x13145134a398622 0x28f616d832c9477)) (q (w 0x188a51fc5370c29 0x290625684bf07a2 0xcb250ec5271439 0xfdc1c54a438622) (w 0x291e01c833e948b 0x1a92524c18f055d 0x292e009801d0032 0xaba511c1e51445)))) (q (q (q (w 0xc343134a4d8326 0x291e0988a46949f 0x29461d583af10e1 0x168a529c6b50ae5) (w 0x12b43134a55849a 0x149c29584d294af 0x296e2f9862494b3 0x297621f83c1093d)) (q (w 0x295252fc3c10075 0x103c04d4a558ac6 0x125c36f4a618102 0x5ac1574a638d86) (w 0xeac1d787e294cb 0x1a4435785468fc7 0x15ca534c1eb14cf 0xb845214a6b8d76))) (q (q (w 0x8b411986769487 0x29be18b833094db 0x7400980190d6d 0x28e432c4a718f4e) (w 0x29d620d843094e7 0x135a53bc5f70c35 0xf041b44a79898a 0x3c53dc43d087e)) (q (w 0x127c090809694fb 0x127e1cf8081081e 0x12f253fc5f70c2d 0x4c1b44a81890a) (w 0x121417886029507 0x12b42538690950b 0x12b42538694950f 0x27ae20d89ea9513)))))) (q (q (q (q (q (w 0x1302545c3df0825 0x102425f4a8d880a 0x4d40988286951f 0x2a4e23e876e9523) (w 0x2a564ea82db11c9 0x21c623e853910e1 0x1f1c00e80190d55 0x2a662f685fe952f)) (q (w 0x1fe254dc2ef0665 0x8840ca47f9862a 0x40254ec50509fe 0x1fc04d4a9f80de) (w 0xc7c4b94aa1848e 0x2a8e17f828892e7 0x2a964dc85c90519 0x2a9e39b82b10ec5))) (q (q (w 0x150e1a5854309a5 0xda2554c66702f9 0x5dc14c4aab8786 0x5e414e4aad8626) (w 0xf441e684f0955f 0x2ace1b683869563 0x2ad604e802f0135 0x127625083990939)) (q (w 0x1e2250c0c502f9 0x2ade04d809d005e 0xa9231bc11b0c6d 0x15942c44ab982d6) (w 0x2af62b2895e9577 0x2a5255fc54d0c29 0xdc439c4a95869e 0x262602589889583)))) (q (q (q (w 0x2b0e155804b01ad 0x134a562c2eb10ad 0x101c25f4ac78a6e 0x2b2e02f869e9593) (w 0x5a2566c62d0bc5 0x1392567c03909ba 0x23b40b44ad1931a 0x17cc32c4ad38516)) (q (w 0x18a431383d50ada 0x108c2204ad58896 0x2b664ac87d695af 0x2b6e18682a502d6) (w 0x138a56ec3710fbe 0x17822a7c54f02be 0x14442f04adf8b9a 0x1ac2804ae18b9a))) (q (q (w 0xc7c4a1406b89fe 0x2b9626484e295c7 0xe4a573c3711019 0x1782574c3f70c9e) (w 0x10643eb4aeb8a2e 0x2bbe03180d095db 0x2bc628684c909c1 0x65403f82170129)) (q (w 0x2bd60b589aa95e7 0x2baa57bc193129d 0x13240354aeb8c5a 0x178257cc5cd0a1a) (w 0xf7257dc5cd0a1a 0x15ac1b783d787ae 0x15344048aea87bb 0x2bf64768ace9013))))) (q (q (q (q (w 0x131457fc34f09ad 0x2c0e0f880949603 0xcca45cc4811171 0x10ca582c2ef1446) (w 0x172a22dc45708b6 0xbac4e44b078992 0x2c260fe830a9393 0x284a585c06501b5)) (q (w 0x9a45234a1388fa 0x2c36220828f0512 0x16d2463c8c70c49 0x158c57c4b0f84b2) (w 0x2c4e25586369623 0x46c58ac3150659 0x225a58cc2e9162f 0xa3a58dc33b0672))) (q (q (w 0xa2258ec2bd02b2 0x91c04a4b1f857a 0x2c8e174827a9643 0x7e40b24b258176) (w 0x2ca626f8440964f 0xcb2595c4970c35 0xb041444b2d85d2 0x40401780d2965f)) (q (w 0x2cce18a832a9663 0x34259acb1b0ee9 0x10fa59bc12300ce 0x10f259cc43d0782) (w 0xbac1964a5d94ba 0x2cf611d83309677 0x2cfe2e685110bbd 0x1fd2496c50d1259)))) (q (q (q (w 0x15342714b41862a 0x22641b384e49687 0x156e2ad81649133 0x2d1612c83150535) (w 0x138a5a0c5eb1681 0x5cc43e4b47850a 0x2d2618a862890fb 0x12ea5a5c2591645)) (q (w 0x128c27c4b4d87ea 0x2d460ac828a969f 0xcca5a9c4250879 0x153453f4b55822e) (w 0x2d5e0ff855e94ff 0x34a5acc4c909c9 0x170430a4b5b80ae 0x230617788c096bb))) (q (q (w 0x102e11f840b0b19 0x157a5afc2c10bc5 0x14542f24b6183fa 0x2d9611e858c96c7) (w 0x112a5b3c2eb0c09 0x9e219dc33b0672 0x175c1444b6985d6 0x1bc04f4b6b8b7a)) (q (w 0x4e42744b6d8822 0x2dbe08d877289d3 0xcb25b8c19d0a41 0xcc1b44b738236) (w 0x2dde15d85e496eb 0x13825bcc26d0555 0x1792593c4e5164e 0x4741994b7b8b9e))))))) (q (q (q (q (q (q (w 0x2dfe22985e296fb 0x28fe269846d147d 0x6aa5c0c62d0bc1 0x6241554b838476) (w 0x2e1e01980d6970b 0x2e262e782bb0c0d 0x2e2e2e7851d0c0d 0x2e363bb85c70555)) (q (w 0x3625c7c5111701 0x199c0bf4b91822a 0x2e560fb81649727 0x64009801d0d4d) (w 0x99c1434b978f32 0x9142cf4b9982b2 0x2e6e30e88a10aee 0x140a5cec5d1054d))) (q (q (w 0x115c1c94b9f9206 0xc6c32c4ba1876a 0xe40b24ba38632 0x2e9e27081f5174b) (w 0x18542df8ba989c6 0x2eae316854d1052 0x13c427a820f02f5 0x2ebe2648776975b)) (q (w 0x29de0ee88a114ed 0x2ec605a80bd0c8d 0x19225d9c47d11c9 0xb2c0ee4bb5884a) (w 0x186430a81fd176f 0x1f1c0098a969773 0xd401781b6952f 0x1cc6398827a805f)))) (q (q (q (w 0x17ac17ac2f510b5 0x2eee179860290b7 0x12ea5dec45501a9 0x23942258bbf8702) (w 0x18ea5e0c41908fa 0xa0412c825d005a 0x2eba31dc42f04f6 0x280c0a64baf8a1e)) (q (w 0x19cc321865f018a 0x7a43024bc38cee 0x113a5e2c2f304f2 0x2f1e062829d0092) (w 0x3425e4c37109e9 0x4b45b44bcb8246 0x10642da4b698252 0x1c3622987110e1a))) (q (q (w 0x229a5e6c4ab0fc1 0x173c093c71b024e 0x1c0443b86e08e37 0xaec06a871b023e) (w 0x1c1238dc129025a 0x4ac38d887790da 0x4b42f5870d025a 0x19d440d470d825e)) (q (w 0x2cdc51086fc8e37 0x47406886c500ae 0x101c25584bf022a 0x18b439085dd0e22) (w 0x21da510c70d0e4e 0x21de096812b0576 0xc3438288f30e01 0xccc198886d05d2))))) (q (q (q (q (w 0x47c370812d0256 0x2f3e43b80d5022a 0x8f436280670df9 0x21dc06b8bcf047e) (w 0x1c9c31687211442 0x2da438046c58e1a 0x1c9e23e84c08e1b 0x2f2243bc23d13c9)) (q (w 0x10fa4f2c12f0256 0x12ac56e4a2188a6 0x25ce2e8897295bb 0x174438b89e50e21) (w 0x25de4bb844096d3 0x1c5a093c2b3024d 0x2da4093471793ca 0x205640a844c824f))) (q (q (w 0x2796096812b10d9 0xa2a093c1270e0a 0x21dc3904b698b92 0x21de16d861a8e43) (w 0x16325e4c3b3070d 0x144438b4bcf880e 0x1c5e28a871697a3 0x181c5e9c5bd0515)) (q (w 0x17ac255862297ab 0x102424284c097af 0x2f6e23e880497b3 0x2f7621280dd0c91) (w 0x69a5efc2bd166d 0xfa44814be180ae 0x3425f2c50117c7 0x49c3864be780c2)))) (q (q (q (w 0x173428886068e1b 0x173c15c85e497d3 0x2fb6174827897d7 0x1572426c2db1099) (w 0x2ef25f7c3c903fe 0x11540694bf18856 0x4a40958be10856 0x11ec5024be18dfa)) (q (w 0xadc4598704940b 0x1c040958bf117c2 0x4b413e412b824e 0x2f8609387010252) (w 0x22d4370811f0255 0x4ae09387010832 0x1782370cbd10e41 0x1c5e2e782b90e2e))) (q (q (w 0x1c141bfc5cf06fd 0x1bf4370812b13ca 0x4ac4f287050e2e 0x1102095c12b0d8a) (w 0x173c5bb46c58b82 0x1bf6121894a8dc3 0x107c382c5f10b69 0x11aa097c12f025a)) (q (w 0x12fc38bc325018e 0x1c862558009000e 0x12f25bbc3ad0915 0x4bc3908b770e2e) (w 0x193c32886a30956 0x9e417480c10c96 0x1409689e517c2 0x1c340948009000e)))))) (q (q (q (q (q (w 0x1609387010256 0x29041e685ab112d 0x2613582d8800f 0x27c2093c2eb1279) (w 0xe41b3412985b6 0x4b6115859e8257 0x1a5a002c0050e21 0xcf4349412f867a)) (q (w 0x131e19e84c68b3f 0x1aa328c3c916ad 0x1734583406b8b9a 0x1a5e31688088d27) (w 0x2e82351c2b71715 0xaf45a847018a4e 0x1c461608bd48e1b 0xd5238bc48d0fed))) (q (q (w 0x149c4f34355890e 0x127e1ca849e8e43 0x2e6a1eec4b107b9 0x16e428347f78a26) (w 0x9a438645038a06 0x1c362128a7c8a0f 0x2eaa404c3ad14a1 0x121c3f149e58a2e)) (q (w 0x279e25587d68fc7 0xe4a1eec3f907b9 0x228a1fcc46f08f6 0x170459448a3898a) (w 0x125c30c861d1466 0x27ec22049f18606 0x20bc519861d0b82 0x1c2a417c4970606)))) (q (q (q (w 0x4a638f88cd0252 0x18744fdcbef0201 0x28c513887e94a3 0x9f413c8207058e) (w 0x96444f829d034a 0x9e243fc00502e6 0x96443f81a503c6 0x8c13e487f82e6)) (q (w 0x21fe59a825910fe 0x21fa53ec38309ad 0x5cc0d389e10a52 0x167c2da487f898a) (w 0xdc406182930c8e 0x112c22687df06e6 0xd3c1a88005166a 0xa4e20c84310832))) (q (q (w 0x17824f0c4191199 0x169a583c5cf0572 0xa72594c553049a 0x15d40354b5782e6) (w 0x2e6e28e8b809717 0xa2a5d0c3c30c39 0x16ec2de843f15fa 0x2bf622982c10bc6)) (q (w 0x138c5d5c3c10255 0x153434b84e117a3 0x10d45d883f897ab 0x2c1a5f0c005119a) (w 0x22742794bef8a3a 0xda244ec209040e 0x13c25f8c03909ba 0x2fd62628bf386e2))))) (q (q (q (q (w 0x112c1c38417138d 0x292e3d98a4a97ef 0x2fe62a983010c39 0x39a5fdc04102f5) (w 0x2ff60888113023e 0x2ffe06182610539 0x1431a864b017d 0x300e15e8bbc9803)) (q (w 0x1102602c1e1029d 0x102436d4c0786d2 0x11f425d4c09880e 0x30c0628c009817) (w 0x814107858c981b 0x16340f28720981f 0xbbc3014c118b12 0x88c0fd8bb69827))) (q (q (w 0x43441080fd01fe 0xa6402280c8976f 0x1e0c3864c158536 0xecc29e86588f07) (w 0x305e00284d709aa 0x30662f884af0c45 0x1425784b10cb1 0x30762e284409837)) (q (w 0x307e25f83ad0979 0x255a468c00511a1 0x145004957800a 0x1e3e002878e9403) (w 0x2a31ac0050c69 0x1431c400b800a 0x191e00286468c73 0x190a31ec0050c79)))) (q (q (q (w 0x1433b4643800a 0xf6e00283da8cef 0x1902339c0050ce5 0x143374641800a) (w 0x250600289408cdf 0x1962539c00514e5 0x145364659800a 0x72e00281ca94db)) (q (w 0x2b5250dc0051435 0x145d14ad5800a 0x18ee002863a9747 0x2ec2398c0050e61) (w 0x145e14bb1800a 0x2f0e1fb8658800b 0x2faa610c2eb10c5 0x114c3d54c238a36))) (q (q (w 0x145428d87ae984b 0x30a62e68764984f 0x30ae3cf862d0f35 0x2fba616c4530f35) (w 0x19ac0be4bef8c5a 0xadc3b74c2f8c86 0x1a8633f86a09863 0x19ac0bd4c3396ee)) (q (w 0x30d60518a270c86 0xdcc2b9863d0d69 0x30de3eb889707aa 0x1e4261cc2370cb1) (w 0xaaa61dc5d3184a 0x143c2804c3d8fe6 0x1cd261fc4c90312 0x1b7a620c7a10286))))))))) (q (q (q (q (q (q (q (q (w 0x15fc2d04c438812 0x5343218660988b 0x49403380d8988f 0x19cc333817a9893) (w 0x1be462486dc82f7 0x129423784bc9893 0x313625586289897 0x29b2627c6470725)) (q (w 0x31461968333061e 0x314e1fb836f070d 0x18525d0c3c11741 0x7f40804c558b86) (w 0x4cc46d4c5783fe 0x2666159899891b7 0x9e413d8029188d 0x188c1e78588988f))) (q (q (w 0x9dc26c4c598ad6 0x112a62dc34f086a 0x206a62ec4b106de 0x75c183481b8c72) (w 0x52413c4c5f839a 0x318e15888d498c3 0x1a52632c0a31801 0x15ca633c4a9094a)) (q (w 0xacc4cb4c698412 0x31ae1a48c4e932f 0x2b325c2c5d11709 0x50c3f34c6d8b9e) (w 0x31be2f587f48fcf 0x14224b2c16b12c9 0x14d430b4c718312 0x174461f4c738a5e)))) (q (q (q (w 0x31d60268902987f 0x6aa4e0c5d11381 0x14c27f4c778286 0x14cc2988c798a02) (w 0x17ac255829298f7 0x31f663987ce8527 0x196263fc173113d 0x5cc0d44c818a82)) (q (w 0x32161b883869907 0xaba643c36d0a05 0x2cac37a4c898ba2 0x50c3aa4c8b8f9e) (w 0x14bc29a8614991b 0x110c5ba80da991f 0x11b423e879908a6 0x13825bac39b0976))) (q (q (w 0x74c5d2c4e3174a 0x1132648c5330a5e 0x1445fe4c938186 0x13c5fe4c95802a) (w 0x186c3e74c97802a 0x1444524c9988da 0x994159828a9937 0x240a64fc755193b)) (q (w 0x31ee63d8ca18742 0xc842598c951941 0xe840ed8c7b0ba2 0x39a63dc1d9074a) (w 0x444073c1130242 0x6542598015009e 0x13fc28185d10642 0xe941d081db0a62))))) (q (q (q (q (w 0x7640e982510a66 0x1440738c9a8227 0x76c19083a5002a 0x44a073cb9f03b2) (w 0x494069411398f6 0x4e40a18c9e832b 0xacc5694b9f834a 0x50c3aa8c7b84ca)) (q (w 0x326e3d9873d0356 0x31f616d82eb18f9 0x16cc12e881b089d 0x31ec3aa8c7d04f2) (w 0x31ec64682910efe 0x3401e8c9b00b6 0x8ac1d0836d1206 0xf63d387b30e7a))) (q (q (w 0xf4284816b173d 0x8ac29985310ba2 0x142c3d9859b0e7a 0x7640e982530226) (w 0x2e7e1158b32807b 0x1e9a646c03d0ed2 0xc543ef8c9b8956 0x323416d8c730f9e)) (q (w 0x44c2cd803d0ed2 0xf60ec81d304a6 0x1f3a089c3150661 0x163c23685390c2a) (w 0x1f1c20386330976 0x145428785130f66 0xf4115852f0a6a 0x14c44e04c739936)))) (q (q (q (w 0x39c28149c18a66 0xcc408e86d90742 0x31cc4e08769062a 0xf411585330a62) (w 0x39c0b588fa81cf 0x27043b48c9b062a 0xa92073cc73007a 0x31ce07384a3149e)) (q (w 0x16ac63988190ed1 0x128c01e81b50896 0x1e9c02980e706da 0x1da418a867898e7) (w 0xf43d38c731382 0x27061b680e70946 0x305c33281e70cdd 0x15b42d485f102fa))) (q (q (w 0x18a440c80450ad6 0x23ec3fc8b331472 0x8ac3bf8525062a 0x39c251819d09d6) (w 0x144c3e3850f0f66 0x27044814c73807a 0x174463849c18742 0x140a638c5330a62)) (q (w 0x31c43b4853118e6 0x5ac43d4c73807a 0xf4638876918e6 0xf64e080e70946) (w 0x1f1c3198c6f12fd 0x14d408e86d9049e 0xf43de85d30a5e 0x2ccc19882db01cf)))))) (q (q (q (q (q (w 0x2fca43dc22b062a 0x1f1c2b287f50b52 0xf43de86d9049e 0x12f43ef8c9892ff) (w 0x14d416d80e70956 0x8ac19587a70a5e 0x270615b82a481cf 0x21ec3b480e7061a)) (q (w 0xba41758c8a81cf 0x31ce297853505b6 0xc344e083150ed1 0x7ac26a4c8b8656) (w 0xbac1954c8d83ce 0x326e2b28bce9933 0x1ef464fcae70f4d 0xf6a650c799007a))) (q (q (w 0x1f5a651c2dd05ce 0x114c6504ca58fd2 0x1f3a650c0e70f96 0x3dc1854ca7991e) (w 0x6cc06d82890c22 0x76c0e98711087a 0x181c2de85bb0bce 0x31cc19541b38586)) (q (w 0x1da418a81b30eaa 0x235a0d9c22b17d6 0x327c3cc48d780ce 0xf43de8ca10366) (w 0x9e2073c0e70f96 0x21b20d9c2eb0282 0x287c4364beb82e6 0x191c3474c9f82e6)))) (q (q (q (w 0x328617786588d1f 0x6aa654c34f1145 0xacc02d87550282 0xa943b4877f1036) (w 0x1fa45138769061a 0x114464f85af0842 0x1e9c25583710fae 0x1cf401e87bd0456)) (q (w 0x2b62073c0e71957 0x3144ba4ad986e2 0x11f4653497586f2 0x5cc56c4ca788da) (w 0x17b423a85fe995b 0x5cc50f8298995f 0x32c616d8616943f 0xa9418684ab0cf1))) (q (q (w 0x1ef41b8887d0ed2 0x1da415d873d007a 0x1cf401e87bd10fa 0x8ac5e74cb38f4e) (w 0x32cc28e87c70aca 0x32ce01e87bd01ce 0xc3418a82a50ed1 0x32cc43d87ca996b)) (q (w 0x21ee08a83308f97 0xc34115889b0655 0x206a659c2b3054a 0x1f5c56c842102ea) (w 0x1ec34180210fda 0x43408886f501ba 0xe8425984ab0236 0x1ef43d3877f074a))))) (q (q (q (q (w 0xcac1868115007a 0x206a65bc22b0666 0x32dc1284cb9816a 0xc3415281b50e7a) (w 0x74c2cd8c7d0656 0x1d54148822b03b2 0x25fa128c0e71966 0x94c04581b5133e)) (q (w 0x7640e9825104aa 0x1e9a128c7a701ce 0x954045825312fe 0x1da2045c1d303b2) (w 0x1cf2129c2510f96 0x9443b4825310fa 0x9463d3803d0f7a 0x94e655822b1915))) (q (q (w 0x150c3b48c1b09f1 0x1d543e7826505c2 0xb6c63e8c8d0c2e 0x13145fa857104a6) (w 0x14d42cd85190f66 0x1ef43bf852f0a4a 0x32ac12887a7007a 0x32d4045425181ce)) (q (w 0x39c65581b504a2 0xdc405584f48117 0xf43de808b02d6 0xf6c35d403d8f4e) (w 0x31fc03587bc8117 0xb0c160873d0eaa 0x1da418a85330a62 0x50c51440e78576)))) (q (q (q (w 0x9462f58600836b 0x1ac20c89e70f79 0x14cc22987990f4e 0x39e07385e70a62) (w 0x15945c48b490ed1 0x14cc298806b0f7a 0x1e9c255862d0f8e 0x2bb43cc40e781ce)) (q (w 0x14cc298806b0f7a 0x39e07387a70956 0x1da2129c4ab1591 0x39c3e78b8909f2) (w 0x1e62073c7a70956 0x1ac3de80e715ce 0x39e3d385310a66 0x258a12ac1731165))) (q (q (w 0x2dfc3cc47cb85d6 0x267e20384ba92ff 0x101c645c4ab0975 0x32ce20c84309957) (w 0x1e9c65ac56517e9 0x146c3d985150f7a 0x32de073851d0f8e 0x1cf2438c34f10e1)) (q (w 0x16cc3eb4cb7996e 0x32f60b989aa9977 0x173c25d8ca712fd 0x32dc43e84ab0ed2) (w 0x14bc29885a307ea 0x14443de87a7007a 0xda24bfc0e70f8e 0xe6c2368443170e))))))) (q (q (q (q (q (q (w 0xdc440687990bb2 0x145c28887bd12fe 0x3525c3c0e70f8e 0x32fe25e8ca7822a) (w 0x25fc2ec84ab170e 0x1d524bfc7a701ce 0xa94479816b11d6 0x32dc18683150ed2)) (q (w 0x8f43d9833112fe 0x1ef2479c97f196e 0x32dc11e8b879936 0x14344794cc192fe) (w 0x1962479c0e71982 0x2782660c53d0a76 0x18543cc8cc388da 0x1e9c06a85d908a6))) (q (q (w 0x454073852f0a6a 0x1ecc5ba87cf11e6 0x23cc08a897f080e 0x2e1a479c7a70956) (w 0x8f407388f30a1a 0x1ef2479c97f196e 0xb0c39e851118fe 0xb043aa80e7062a)) (q (w 0x25fe47982bb0ed2 0x1f1c5bac23d0655 0x1d5418a8c7d12fe 0xb0c16087690e7a) (w 0x39c47985db0576 0x23ce1a7843481cf 0x2a524bfc4710975 0x96c13c4a9588fa)))) (q (q (q (w 0x12b42b78622970f 0xd3c23a8a7498fb 0x107c257844a94eb 0x19043564cb786e2) (w 0x4fc11981aa998b 0x5141ac84d6998f 0xe341d884c086b3 0x11b46474cc987fe)) (q (w 0x332e1888a5a991f 0x333633981710c79 0x1802667c23d0b1d 0x1962668c5ef05c6) (w 0xdb46384cd38902 0xb6c30e4c718f7a 0x6241524cd588da 0xbbc11c832a99af))) (q (q (w 0x336e4ee84be99b3 0x42a66ec47b0981 0x19bc33240f381e6 0x17fc1d6858899bf) (w 0x337c0be45898a7e 0xc5c188867699bf 0x338e03d810899c3 0x325c27d8bdf0331)) (q (w 0xab415281110ba2 0xe941d081db03b2 0x9431e42ad8566 0x2ffc0d281a9018a) (w 0x15cc634820f053e 0x149434a86750d66 0x18404444fb8efe 0xe840ec8bdf01a2))))) (q (q (q (q (w 0x325e0ec88a5057a 0xe4a672c0330885 0x17c4194ce787aa 0x33ae0f0827899d3) (w 0x13e45998cb10f9d 0xab229ac52f0a6a 0xcc436c830d0246 0x1f7c3e74cb19192)) (q (w 0xab437a8847061a 0xacc65881150236 0x8f431985350ed2 0xe84259858101ce) (w 0x34229ac4ab074a 0x13fc2858cb18e92 0x1f5c1b687bd0ba2 0xab418687e9112e))) (q (q (w 0xe8425985330a62 0x99415984ab074a 0x12fc20486d899db 0x33b4677c1150246) (w 0x1cf429a87c70956 0x1ec06e868299db 0x43437a86d90042 0x46c08e8639114a)) (q (w 0x15cc60f86b3022a 0x5b444b83d509f6 0x23ec3f4862913b6 0x1fe418a80c50186) (w 0x33b43b4832110fa 0x12cc3bf81db03b2 0x14d425583a50742 0xc3465241d98e7a)))) (q (q (q (w 0x9945c287bd055a 0x12cc25581d9057a 0x12ac67783a50742 0xcc461c86d8855b) (w 0x45409183d5183e 0x276c64b820f112e 0xc5447d87e90c52 0x149451c82ad0ed2)) (q (w 0xe941d084b30efe 0xcca0ecc1d90956 0xab629784bd19aa 0x1e6456a84031401) (w 0xcac2b68c7305ce 0x14943f4862913b6 0x27f2201c4ab0efe 0x374209868300c6))) (q (q (w 0x47437a86d900f6 0xe841cd82ad0236 0xab60868111007a 0x11c4461856b19a5) (w 0x17ac1758bd710c6 0xc3418b82ad0f9e 0x160411e86330806 0xe84259877f0a4a)) (q (w 0x28e40ec8755074a 0xab639e84ab01ce 0x1ecc0b389af0e3d 0x1a404f85991922) (w 0x37403d868300c6 0x47419286f50db2 0x1d5401e81d30236 0x27bc32c41678e7a)))))) (q (q (q (q (q (w 0x149463982e70f32 0x1f5c46844038efe 0x8cc32c85f1083e 0x307c1fb84030666) (w 0x4440868167097e 0x1dfc292830d062e 0x28e41d283a10966 0x1cf415687c70956)) (q (w 0x29f20b3c1d90eaa 0x5ac3d9890f0286 0x174427f85090a16 0x1f5c2d4836d0f7a) (w 0x14c43f48627112e 0x1c7a201c4ab0a66 0x323c25d4533869e 0x100c0b385a307ea))) (q (q (w 0x12ac01e852f0a62 0x1f1c39e81d90eaa 0x2440804167855a 0x11b437a84150222) (w 0x218c49a85a3061a 0xc2431782eb0fbe 0xab43e381670f9e 0xe6c0ed853103a6)) (q (w 0xe84259803d0a5e 0x7643aa84ab074a 0x8ec3b9403d81ce 0x47c09186f50db2) (w 0xd341c64091822a 0xf5427d8c3707fe 0x276c0e882ad112e 0x30c0b687e90c52)))) (q (q (q (w 0x21f43fc88b3062a 0x24401e8769058a 0x39c255877f0e7a 0x13ca01ec1d90eaa) (w 0x2462b2894d0b52 0x335c0b58ad90f79 0x31c2073c2b71382 0xc343f488970fae)) (q (w 0x9e2073c4ab01ce 0x19bc31c82e7028e 0x83c277817d0cca 0x3143f48629112e) (w 0x1fe445983150186 0x28e43bf852504b2 0x39c3b441478956 0x1d5401e819d028e))) (q (q (w 0x194068403d83b2 0x51e08d84c081cf 0x23320b3c4711785 0xffc26041d188fa) (w 0x120454641d38902 0x76e062863c83b3 0xab6195819f113d 0x13ca184c17912e9)) (q (w 0x1e9a1a6c20b0426 0x95c532403d807a 0x227c0cf82788737 0x195a1d0c2590656) (w 0x10e2005cc150016 0x7ac2c743a586a2 0x23341a788128807 0x13ce08e8b3c882b))))) (q (q (q (q (w 0x13ee59285b31169 0x232c2d7827709ad 0x2f431e4525919a 0xf641e7858c8a5f) (w 0xccc1768ce08a63 0x112c0238c648a6b 0x1a0e59a84190fc2 0x3ae19880eb0655)) (q (w 0x257a36cc0c50c8d 0x12c422586f587aa 0x1d5620c88f28e7b 0x18023b4c8090981) (w 0x8140bf477f8a8a 0x69a3ccc1a70356 0x17a431147a78092 0x17bc30047b38c36))) (q (q (w 0x6a40e1817e8f7b 0x53e3cc8c05029e 0x18e432186650cc2 0x69c60281a88f8f) (w 0x20260f381aa8f9f 0x204e293852d1219 0x14d653685350661 0xa02131c64304c5)) (q (w 0x339a4bac2e70292 0x3384313862908b2 0xbbc3bf49af8c86 0x1974333814e8eff) (w 0x211a4fec6710d2a 0xa543e748478566 0x19b40a742958b6a 0x53e263859f0cba)))) (q (q (q (w 0x53c2da845913f9 0xa520a7c7c7014e 0xe4c2cf866108b2 0x53c06186470c86) (w 0x10641b7838306e2 0x53e02383b1166a 0xa563358645018d 0x112c3f08351029d)) (q (w 0xb843de414f8832 0xd441b78c4e898f 0x10cc0a784348f8f 0x278a0a7c7550832) (w 0x28d40a749fd847a 0x26be32389ae829f 0x2152500cb930ce5 0x313a532c0911342))) (q (q (w 0x122605c84770912 0x29f601180290355 0x206a546c2b30edd 0x11c40d40b98172) (w 0x213a592cb350896 0xd243e787c7052e 0x11c3218661069e 0x19863f084190896)) (q (w 0x1f3e09d82e70501 0xa040d5832311f1 0x2cf6013802d04fa 0x26ba5c9c0bd1971) (w 0x10d43e783b1167a 0xf542f88392935f 0x6aa59ec6290c4e 0xc644274bc383ca)))))))) (q (q (q (q (q (q (q (w 0x50c09d87f10f8e 0x11c12c80c3104a 0x10d41d887e10896 0x1982427c4190866) (w 0x198620c844b0706 0x1bac14081eb0a91 0x50442745498286 0x2cd440d484f904a)) (q (w 0x2c9261cc047180b 0x18a2592c7e10832 0x4ec3f84c718ada 0x26ba3f8c14304b2) (w 0x2e4a4d7c27d04ba 0x323e59a8c73808e 0x2e2648c07b00a9 0x1e6205cc0a3166a))) (q (q (w 0x195c33a86690fb2 0x27ac23d80c70ca6 0x8c01580290862 0x28d459a80b90d06) (w 0x28c20c844b008e 0x198421840b98fc2 0x28d459a8c6508fe 0x28c20c844b008e)) (q (w 0x31a2330c0b90fc2 0xf6c34882350d72 0x189c59e83d50be6 0xa5c0b9847b0c52) (w 0x69c21889eb142a 0x8c015802914fa 0x2cd40a780b90cc2 0x28d420c844b0fc2)))) (q (q (q (w 0x17cc16386268173 0x33841078628829f 0x19641c18a150352 0x11ec2378a350d22) (w 0x97413d836f029e 0x2cd40a0813b164a 0x106421984350896 0x28d459a8433135e)) (q (w 0x1f8420c844b008e 0x112c0238b351726 0x32aa1c1c7e10832 0x5b41ea857308f6) (w 0x31fc44f8629167a 0x213c5d886bb062a 0x28d459a80b90706 0x1f8420c844b008e))) (q (q (w 0x2cd40a0881a8173 0xdc4348812e8707 0xbac3e6412f86de 0xed42a54661940e) (w 0x121c23a86948cd3 0x121e1718b8688eb 0x11c341c0a31809 0x19b40bf484f8896)) (q (w 0x26be1b783710726 0x27ae05e81411049 0x10c2592c3b30c09 0x96c5364b87977e) (w 0x2efe01f838a9727 0x1f1e1a483730f8d 0x4a23d3c0430f4d 0xfc0d34129869e))))) (q (q (q (q (w 0x1e9e3d3844f008a 0x2e5205cc4ab0171 0x21dc13d4b95806a 0x325e061844e90ef) (w 0x5cc63f862109ed 0xdcc02c838889ef 0x32e6670832a98ff 0x12224fec9fd0f89)) (q (w 0x142c27040b38166 0x27a606189e88913 0x592669c0230719 0x13242444cd58ab2) (w 0x77601e81dc8913 0x229a367c03d0d9d 0xf42cb48a7807a 0x228601e88a08b2f))) (q (q (w 0x220217fc03d05fd 0xf441e4881807a 0x221601e8884907b 0x62009c03d0025) (w 0xf400e4019807a 0x2a0e01e8a82803b 0x2ee2551c03d1545 0xf43fb4bb9807a)) (q (w 0x29de01e8a768fef 0x236a5dbc03d176d 0x28343e6403d807a 0x335e55c81a691b7) (w 0x113a673c3130ced 0x82c4d94ced807e 0x10640e84cef841e 0x2ce059843499e3)))) (q (q (q (w 0x33ce009801d0d79 0x63c123857712e1 0xacc1328cb099eb 0x33de00e86a89963) (w 0x2b425e3c259178d 0xa2a568c1590a32 0x1a7a67cc1350262 0x2eb267dc013003a)) (q (w 0x1a401d4bad944e 0x33fe2d6827899fb 0x33da5acc50f16b1 0x5f267bc0130032) (w 0xb9c33b44ed89da 0xbc43724d0185ba 0x341667f86029a07 0x341e0628373089d))) (q (q (w 0x186c036806f0ab9 0x4435e455d8202 0x1c435e4d098036 0x3fc06f80dd03ba) (w 0x1b0a684cd090202 0x2ef2685c11f0246 0x47c3724d0d823e 0x2d660ac8b589a1f)) (q (w 0x22ba688c07f0129 0x772689c36d175e 0x342268ac2450496 0x772684c7071142) (w 0x40407f806d01be 0x13b42da4d179142 0x318e0ac8c6289db 0xc7618f831d03b9)))))) (q (q (q (q (q (w 0xa3c2e181590ab9 0x2ef268cc3030512 0x2e1c2254d1b822a 0x211c3954b878832) (w 0x300a68ec72d0dca 0x315c30d4c03823e 0x7400c801e9a3f 0x4744644d218026)) (q (w 0x348e647844a9193 0x3745db4d258832 0x25464a8832e9a4f 0x10641b787c70165) (w 0xb9c63040b388ee 0x1f1e1368b8488ef 0x33ca67dc01919f5 0x9945c24cf38032))) (q (q (w 0xc4c11883309a53 0x22844bd81dc9a57 0x2e142e3877692f7 0x27a4105817c9a5b) (w 0x170c4114bff97fe 0xa2468c815100ee 0x1de3ee828f0202 0x13b23eec1891739)) (q (w 0xa6c14e861f0636 0x60c03081b689db 0x3466107817c9047 0xe22697c5d11331) (w 0x34c61a884350046 0x2b02635c35118d5 0x20dc39688a70ba2 0x10046694ac18dfe)))) (q (q (q (w 0x1aec1ab8573086a 0x199433686750c72 0xf54277820f02fa 0x30c31488fb0be2) (w 0x11c05c83151032 0xd5e3f084190896 0x1cbc255844b1582 0x31aa200c0b90832)) (q (w 0xeb41c34ac1866e 0x334e2b68624875b 0x2702693c01b1a4d 0x20ec1fc4d33863a) (w 0x11c19c80a3170e 0x317425587e10896 0x346c25f4b878832 0x10ac5c384350702))) (q (q (w 0x12ac20c844b0ba6 0x1c12200c401057a 0xd5c20047058b3e 0x1064255844b0672) (w 0xc342d486268803 0x1d3c01482a509ae 0x22bc6898c650312 0x1d1439587470166)) (q (w 0x10c422580470802 0x1f8420c84350146 0x2ce05c88370956 0x112c0598d13119d) (w 0x1cac20c87450956 0xd5a059c0b90802 0x10043a380b30956 0x6140c58d088167))))) (q (q (q (q (w 0x10060f482788317 0x2e1e3128c690655 0x18fe18e863f03b9 0x162a684ca110655) (w 0x228468f4d138ada 0x171c157831f063a 0x2e1438c4d1f8b7e 0x144c6964d35826a)) (q (w 0x10d4639844a9a6f 0x2cc20c8b350fc2 0x53413e4c738956 0x206c33182e704ba) (w 0x2cc05c83f90c76 0x1f84023842f066e 0x112c62e834f06a2 0xcde63984ab0832))) (q (q (w 0x10cc2558d230fc1 0xcde05983370832 0x9f413d81e70299 0x167c62d8c6083cf) (w 0xc6433787010b6a 0x1994336820b0c3e 0xdc4276829d0536 0x2cd412c84190892)) (q (w 0xeb41c9420b8962 0x34c4061864718d6 0x2f1c05c820b089e 0x2cc19b8b350832) (w 0x18a2105c4b1095e 0x1c12224c89f1a32 0xd441a78c6b0c8e 0x2cd4105835689db)))) (q (q (q (w 0x12c4635420b866e 0x2cd45e38431095e 0x10641058433016a 0x2cd41ab80b3066e) (w 0xc343ee40b3866e 0x14b45f986250f76 0x1ec2105c52b0a52 0x2fcc3dd834f16b2)) (q (w 0x2cc39d852b0a52 0x1ec219bc3470172 0x95c19b8a5916a2 0x1cec295852d0b6a) (w 0x2cc3a984190172 0x2e439d8753057a 0x95c10543378166 0x14b42da82590ece))) (q (q (w 0x1cec19b852b0832 0x2e441f80b30172 0x106429685b504b2 0x2ce05983370a56) (w 0x4c438188dd0e49 0x82e2e788a68173 0xcde28a8be50a09 0x1f021abc9530a01)) (q (w 0x1064694861f8fae 0x135a31dc4ab0166 0x18ea331c7b9136e 0x2e605980b90416) (w 0x2e32105c8af1019 0xdb410585150312 0x12fa31dc5cf101a 0x2cdc3658701823a))))))) (q (q (q (q (q (q (w 0xa9411289528e0b 0x2e431d87588fbb 0x4cc45340b98166 0x173c31dc2650556) (w 0x20fe63a81be9037 0x254c1f481dd0496 0x14543f98777044a 0xaac13585c7054a)) (q (w 0x145456f47778b9e 0xae4158875891bb 0x140205cc0b30172 0x47446f4a598aee) (w 0x2b7e12281c091bf 0x300c37c847f13c1 0x23325a8c0b30856 0xb6c4314b5988fe))) (q (q (w 0x139c1a388e4971b 0x2634133830b03fa 0xb6c2fe81590516 0x10ac6018159051e) (w 0x103436e48e588fa 0x23943db440d8fa2 0xa3a472c0b316a2 0x14642714bc78606)) (q (w 0x15640ee4be58a9a 0x316e58986f897e7 0x1032630c2190221 0x11fc4c68b3717ca) (w 0x5645e386f90236 0x31ce47a81dc881b 0x23943ea80b30819 0x10360598b510f6e)))) (q (q (q (w 0x22145cc898b18e5 0x23960de81c1042e 0x2e420c81d10edd 0x2b7e28e8ade83a3) (w 0xa4a5a8c47d0c05 0x184354429388fa 0x14543e14b9980ca 0x2b7c318884913ce)) (q (w 0xbfc2de82691732 0x2b7e394828f0516 0x198a639c4ab1031 0x4e42658c730b52) (w 0x3032331c41915be 0x99c58f4adf8052 0x1bea639c2ff03ba 0x744678866316b2))) (q (q (w 0x23620e8c40d0832 0x263416d84e308fa 0x1d8c28d8159163a 0x138c1e1855e8cc7) (w 0xa4c33148d989ca 0x198e0e8840d0172 0xa2c27182671611 0x56428d8b1d131a)) (q (w 0x346617f828e9613 0x7040de82171612 0x146c0ac85071732 0x74433187290f72) (w 0x46c12941d1881a 0x2c265ac86f28cc7 0x348e25584190fae 0x2332694cb590dd1))))) (q (q (q (q (w 0x14546914d3188da 0x18419b4d39978e 0x34e46918185037a 0x263414588850b7a) (w 0x348e5e38cf9051e 0x16f45cd88ef0f69 0x348c5e386f10516 0x86c03081be9a47)) (q (w 0x6142e38501066e 0x86e1818c73163e 0x29e43b285151a52 0x1b5a69cc41911a6) (w 0x17640df82431192 0x60c03084ab1066 0x2c7c13486bf12ba 0x1efc584830318e6))) (q (q (w 0x55c0a881310832 0x7442068b01069e 0x7446918b9b0272 0x4c410d4b09881a) (w 0x140210dc51502a2 0x1bda639c6250ac6 0x14f456a4d3b9626 0x11ec237831509b2)) (q (w 0x2334255834f0832 0x2e6c09c84191a76 0x2cd469c8b090436 0x348c0a881390262) (w 0x86e05c840d03a2 0x2c0456acb130de5 0xc0c20685cd0272 0x348c10d81d1103e)))) (q (q (q (w 0x32aa10dc40d03a2 0x2c2637987bf08fe 0x1a94129811517cd 0x55c1818b1f04d2) (w 0x1ed258fcb9b0f6a 0x34e65cd847f1956 0x2c7e69c8b1f0de1 0x2c7c2e68ae70f5d)) (q (w 0x7442068d230436 0x263430784e28437 0x212c4724b1f851e 0xd1444c484b82b2) (w 0x141c425806500c2 0x10ac10d851b02b2 0x344a0e8c1d1081a 0xc0c4ae421b9422))) (q (q (w 0x147431685e6881b 0x23962e68b629133 0x1f7a5b1c20303b9 0x5440ee4d23862e) (w 0x34e6144828f04ce 0x32ca640c53f1901 0xa4c3a24d3d88fa 0x2e60e8875b0172)) (q (w 0x74425584070e09 0x1d442e68b9b0eae 0x1d6405c84ab15da 0x10c205cc1d10166) (w 0x83c31241d1947e 0x28fe6078c2e8e0b 0x2cc05c819d1021 0x34fe1b388808173)))))) (q (q (q (q (q (w 0x146c0ac8bd31091 0x19403083449093 0x141c28c884b17ca 0xafc4244d4182b2) (w 0x10d413a84d69093 0x345441f42758b6a 0x34dc13587f307d2 0x342241fc189170a)) (q (w 0x158c2814d09862e 0x1dde0c487769a6f 0x173c2648189066d 0x35161a78bb29a87) (w 0x1b726a3c3471765 0x47c069806711be 0x1be4059842b08aa 0x35161758d449a93))) (q (q (w 0x1f0a6a5c1270171 0x1ca4255877715da 0x353631782c31a96 0x353e62187010dbd) (w 0x35465d88c5307f1 0x10641a78d07086a 0x233405c876f0f1a 0x352c3dc8d4d0832)) (q (w 0x355608f80e69aa7 0x220e1e180651105 0x2d220cdc2170335 0x355e57c85630956) (w 0x35343b7862f1aa6 0x2b9c3e14d4d9a96 0x35366a58d4d1aa7 0x342662ccc50a8d)))) (q (q (q (w 0x22d46a44d59856e 0x11f405c80b30832 0xaba6a4c0b30faa 0x146c5834d5b863e) (w 0x357e07080fc9abb 0x354a6b0c51b0bc1 0x35246a682c311ba 0x14543df4d499a96)) (q (w 0x173419b4d4b8a3a 0x34de1b68d36866f 0x31246a6c11d151d 0x312625580b31626) (w 0x34cc0aa8249036d 0x11546244d5380ce 0x4744dd4c498856 0x199418a84489377))) (q (q (w 0x353436e4d638c72 0x359e06980671acb 0x10646358d510861 0x341c05a84a50952) (w 0x2ffa6a8c0b90832 0x31ac4c38c670cce 0x106468388450692 0x12a40598789033a)) (q (w 0x31ac21a4bff894a 0x35445ff80c50186 0x10643c484a9094a 0x47c6b34bff8166) (w 0x106405c88b50df2 0x10ac22a8bff0166 0x21060598c491082 0x2ffe124824303b9))))) (q (q (q (q (w 0x32cc1fc87d90891 0x2ec418a819d0832 0x2f3406286390cca 0x112605c80b5017a) (w 0xc941ed8c4b19b5 0x240c2844c4985ce 0x11261a784489897 0x402635c30f19cd)) (q (w 0x17a440c4cdb85b6 0x1efc4c2844a99cf 0x1c8c3b582c30eee 0xae43bb4d518832) (w 0x359e57687be8eef 0x12ac59b87010dad 0x210415c8d350eee 0x12ac20c87d7080e))) (q (q (w 0x2cdc38086cc9a6b 0x210416184070956 0x21043168d511a6a 0x358a380c4ab1a92) (w 0x2cd4061841913ce 0x1c042558bcd018a 0x10d405c80bd033a 0xd446b14d358832)) (q (w 0x10644f38d351aa3 0x31459a84ab033a 0x2e43808bcd0186 0x266e11f899a8e03) (w 0x2bb46a58b070ec9 0x1382583c2c311ba 0x35542dc849906ce 0x1bcc6b086970a9a)))) (q (q (q (w 0x2b9c3d78c270f7e 0xb0c46e8b070892 0x1c046a488410856 0x12ac05c8b350176) (w 0x2e469287e08893 0x2cdc36b4b078956 0x2c1c18a89bb184f 0x2374224841913ce)) (q (w 0x112642087010586 0x1d946ae88f30f5d 0x1c0442082c311ba 0x1c0620c89e70892) (w 0x211406280c31aa1 0x106425589e7179a 0x2cd405c8449033a 0x17a40e844498e02))) (q (q (w 0x9d61a784c504ea 0x228430c47018832 0x4c45f28722908b 0x1fc60a087f091bb) (w 0x10c227bc4f70895 0x240a276c3f909da 0xfc44524b0780a2 0x253a5f2c57b07da)) (q (w 0x884112822710ea 0xdcc5f04d258afa 0xd3c20c83dd112e 0x3526204898e9a6b) (w 0x352e28885170f5d 0x35463b185170ed5 0x352c3a8834f12b9 0x279c3a8495d8a22)))))))))) (q (q (q (q (q (w 0x35864f0874e9abb 0x2a72692cbe51a49 0x291c2704be397c6 0x18fc06e855911ea) (w 0x15ec1f883ed1042 0x253a410c4c90a1a 0x20842be89030442 0x64c3ee8af69043)) (q (w 0x213437547dd9042 0x23cc3d846eb8502 0x21362fa86189043 0x113257bc22710e9) (w 0x15b432c4d63818a 0x138466a84e49ad3 0x35ae1ab850499ab 0x1fcc0ee8af70a09))) (q (q (w 0x772150c26b0542 0x1ac2bb8575074e 0x154c2df85f50bee 0x154c0ee45518aa2) (w 0x35b60c788a095ef 0x30f24a5c2471295 0x240ee4c3d8ba2 0x35be2bc859c8013)) (q (w 0x2bc26b8c31d1571 0x2f4628b84c917a2 0x16dc2dc8ba912f9 0x2ea628b862d0a9a) (w 0x35ce5d281ef09c5 0x35d62fa84910c35 0x352a6bbc16b1a6d 0x106423688cd13ce)))) (q (q (q (w 0x250a6bcc62d06fe 0x170c3eb8719063a 0x10642a98d790c32 0x18b41bf84ab0a22) (w 0x106446687ae9af3 0x35e430e846d0fae 0xdfc25585110832 0x50c3f24d798c5a)) (q (w 0x243e0b5890e8fcb 0x1f5c16d85330f5d 0x144420c84ab1af2 0x1444105862d06fe) (w 0x23326bcc62d06fe 0x214e316855110a6 0x214c698cd310c39 0x1f9429b8d3090a7))) (q (q (w 0x34c631687e58832 0xf2c4028bb109d9 0x186423684911496 0x358c3d884eb0aa2) (w 0x210c20c84ab04b2 0x30c3168b130de2 0x2e2c52544ed979a 0x13b430b8d750b7e)) (q (w 0x1bc4421887d0f5e 0x2cd43168d310ec6 0x21f46a544ed9626 0x160427687e51aa2) (w 0x2d3443344ed8c5a 0x12f408e86d5048e 0x154638a88a10956 0x9ec5d88c5d07f1))))) (q (q (q (q (w 0x106425582591ac6 0x1f946a585508fcb 0x21f445087af0aee 0x1ec438a87630de2) (w 0x2c4c27682db0a66 0x144442944ed966a 0x18b420c8ae70ea2 0x2b7c4c345338e9e)) (q (w 0x3584580847f12c2 0x1d1459a84190ea2 0x130c0e845518e9e 0x22842bb806b0b7e) (w 0x15442888b130dce 0x1c0c3a788cf0a66 0x18b420c8d7909da 0x13b616d871e83a3))) (q (q (w 0x13842718ba10255 0x1534316897d0b7e 0x1fc590412b8a2e 0x12ac25e811d0dae) (w 0x22d437988a101f2 0x279c23684190e32 0x177c20c80cf019a 0x4ac31685170bc2)) (q (w 0x15344f28bd10856 0x21aa299c42b1752 0x154631685e10522 0x1d442a8887d0e89) (w 0x27945d48bd10a66 0x10ac0e8854d0a2e 0x144413a873883a3 0x9d6316841906fe)))) (q (q (w 0xf2c30c85f519f5 0x3144668be108da 0x1cec3168843179a 0x22d4372834f0e5e) (w 0xdfe13a872d0832 0x2f340628c2f10d9 0x10d410180bd016a 0x1bfc275837f1142)) (w 0x1b9412c834f0e5e 0x9d43968419116a 0x1cac31687010e72 0x4eb)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,47834192273440),(4,619027450555921858451016532125),(5,212945636320753039272520499204),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,6789194545579405975685),(30,1040433780048076967),(53,1121527164670107874),(59,5132043907440586483128774136430749),(69,1652879341253935148),(72,62129319952422),(85,6644490310),(86,32988100558865),(89,8120885333),(92,761166616981053492),(113,9224371956933029240979),(115,101166412464261),(117,34088081924117),(121,8191349752216157274253),(137,3691380768),(147,8389304373),(148,77380586962747861326274601),(149,9335174030110769184956),(150,9445818464107210014769),(151,262473515126851682402793218114),(163,6174670877),(166,10773348923201055662084),(167,6308732987),(178,810742502202318980),(179,2535563671855301324501613740933164),(180,1026915284316102788),(189,262460819745340580137078677510),(190,10847144907794660253702),(191,10847144912193109417990),(197,5132021624519657917793249841618998),(202,118757793079432),(203,1035927981531660455),(204,1035923583082487942),(205,1035927981732978822),(215,833265998501306502),(217,562979093835227141),(218,486445391383273513),(229,307041168527758110209454997532),(232,626472924402814813590828785705),(233,8389238816),(236,68724644380689),(237,119989097627488584571437060),(238,102266259734690),(243,88255274419400942389723140),(249,9445872477612233072813),(261,1035926876180881460),(262,30239925592079),(269,67077793480751),(296,8389492796),(297,7584014368),(298,56628540252201),(305,163425616602537183589726994436),(312,837769598330101906),(314,5132066196707858952943766128468008),(329,68725315903543),(330,1328591578431897606),(336,334876401347877435380370235192985477464224),(337,936835043887792261),(338,104465954168998),(342,2287666511357753499685),(364,9224227824150620029085),(370,68725651234845),(378,68727664451613),(383,851279847053607069),(388,56630687752199),(398,105015642783906),(410,80273342496835),(411,9187519004477435986054),(413,6308945987),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(422,56631426015279),(426,68726255427661),(427,609139043437913678974176051366),(428,454917444138770437),(429,11953940565911115702276),(434,125358554316997),(435,116561924366468),(436,125358017388676),(437,125358554259588),(445,12027736550504854511622),(449,16322454104337234301960198),(457,15053020595190753755202),(459,923326993851793540),(461,1107989974219120679),(462,932334193106534532),(464,279256165937225769),(465,986377388634980484),(466,50583239294981),(467,119860593524899),(470,51132458647620),(491,4058707082415199346758),(493,1842030525603495980),(494,7584014415),(508,15053020596840490975298),(512,490925348289396781),(513,508950742452011053),(517,7584202769),(518,77380587336599411989717060),(522,55531511914532),(532,119860996235410),(548,92915846799445),(557,52232909922324),(563,1121531562716471465),(564,1135011022027194523),(565,51682885484566),(570,119688268305299409180672066),(571,55528894382125),(579,68723436593188),(580,1085497268072390852),(590,138553297895580),(591,76171218961774492844654728),(592,727939573918184966781059522583),(611,8389492795),(628,1062977070777794597),(630,851235859474063401),(633,4161085457),(635,31133049957879182753439785),(636,8389378103),(637,5704687645),(638,8389320759),(641,1071984270166769830),(643,125906229469331),(658,3726656680788855595061),(663,119989023840511190087385094),(664,62128782958640),(666,14905446625006407909405),(673,68726255534157),(675,13429734148748914294828),(676,901257829432690471489281269780),(677,13429788191944442740780),(679,8892375604550803300525),(685,71637304344289428509073540),(686,5132068672287477190466749028606097),(687,1135039063399170220),(688,1135037413527748780),(697,13503521126143398363182),(702,131957436039342),(703,131407076245678),(708,563017031214809165),(715,636377351706831180215142916232),(719,224307217989731),(765,138555311210682),(771,1121531562716471480),(772,72543150028157623897014408),(783,9150620954451239428178),(789,495452590168391742),(794,1751936540138848260),(795,6308929565),(796,1769950938648330244),(797,135252279746741),(798,1787965337157812228),(799,67102135280663800927486109),(800,1751958533056086060),(801,1823994134176776196),(802,3318039),(803,1842008532686258180),(804,115460868882579),(806,3318037),(807,3350805),(808,138554573168781),(810,3252503),(812,262470492037476332793191841836),(813,3350807),(815,3252517),(816,16912310325),(817,7584014365),(819,3252519),(820,13429788191944442880044),(822,3350823),(823,1769972931565568044),(824,14352044320389790793794),(825,1783483730447679532),(826,14499618272979467206722),(827,1819512527466643500),(828,51682885550142),(830,3350833),(831,14794766178158820032578),(833,243207025671061508),(835,3252549),(836,3318085),(838,3318087),(839,1472713363241877508),(840,14942340130748496445506),(841,9224493560170953719986),(842,14610298737421724516418),(843,9335174030110769250488),(844,3219805),(845,80273342496875),(847,756685010740740136),(848,12876304794493026664514),(849,1121528812662087849),(850,1026900988382969956),(851,954843394345042004),(852,1134987379439861884),(853,1080944183911415920),(859,80273342496854),(862,819735405523927094),(863,1035908187637710950),(864,810728206269186100),(866,138003474981060),(867,657604719426961424),(871,1040435979876753580),(876,123615875086332472095555588),(880,136904768684215),(885,633901772789227611178028793876),(890,68725785616455),(894,7674633757517434462344),(898,67074370428967),(901,486444289657053225),(902,125358822826131),(904,1121523864859746468),(907,139102919524565),(909,2150158270771006118239627001348102),(911,454900949786730537),(912,307042076661112988414421516332),(915,68725181644832),(920,2150098844208105591415719610859524),(926,68725315878991),(932,8412544059460740776073),(938,55531176370196),(942,1117012568181407864),(948,454914145604182048),(953,29140279623709),(955,1121523313090568354),(957,5192923329040936262423041348542620),(958,77380587633869427754893516),(959,68727664844845),(960,633901773527709959895014596805),(961,7969952807730374058131),(963,68727060865041),(965,1116972980930379896),(967,2048766033420227578026672261546020),(972,88859811120683203371794438),(979,391858250309730311),(985,9335115471767988977758),(990,68726724984891),(995,1040432681274646675),(997,68727060865077),(999,29140078370836),(1003,56631157776466),(1004,56630687973455),(1005,9335169515514951041052),(1006,344407132413728640570574067527984182722717),(1007,8389378110),(1008,51682885672982),(1009,68725181653069),(1010,262471399063922969488625426485),(1011,4612194980716322660393),(1012,6308913214),(1013,56630687858696),(1014,56631157776406),(1015,68725785600032),(1016,2150098843603716500108249126813702),(1017,1071984270166614182),(1018,67077793439806),(1019,5192923329041194566386265514852509),(1020,6308683798),(1021,51682885394454),(1022,138003475005653),(1023,9445872506202152960213),(1024,34088551882774),(1025,105015374364819),(1026,50583374045204),(1027,846764701413171340),(1028,274745968568901640),(1029,60480052568134),(1030,5839167558),(1031,13540387581146570522690),(1032,101712879058984),(1033,8389484597),(1034,60479448473622),(1035,60479448473670),(1036,8188051511),(1037,136901547188405),(1038,104464141992078),(1039,135802304004277),(1040,1026879544617484308),(1041,6789194548878142374023),(1042,30240126828564),(1043,7382745139),(1044,9445872508951536042172),(1045,103366442524819),(1046,55529901023268),(1047,9445872501803636400285),(1048,101710597357608),(1049,14496800904),(1050,1139529467276443805),(1051,101708449873960),(1052,833251696594714652),(1053,1842001935952134150),(1054,105015844151461),(1055,72846340961464290282643618),(1056,1116985623434682453),(1057,9445872508949925167261),(1058,77380587633858429014261917),(1059,139100503318685),(1060,1153058409173917865),(1061,76473118411300978417803400),(1062,1153060607593504956),(1063,28412966863737468869582852),(1064,116010826260646),(1066,62129319952446),(1067,563012082607030332),(1068,32989040254996),(1069,8389042205),(1070,1153058410315186389),(1071,62126098292768),(1072,855771900667912334),(1073,8389361724),(1074,118759605141513),(1076,1121512867863625780),(1077,136901613240372),(1078,3691397158),(1079,454896551270432809),(1080,68727060865109),(1081,14966964379),(1082,109414158958734),(1083,76473782525632611971645460),(1084,2271904730338006202848682145497134),(1085,10805035056),(1086,56630687752233),(1087,3800484172986658922532),(1088,76171182117838041390874820),(1089,623994324093810170665763152005),(1090,1139514621721690274),(1091,130299711848496),(1092,990912327162527901),(1093,117112082825309),(1094,62126433837088),(1095,68725785624653),(1096,32989040255012),(1097,67627213692964),(1098,101167352160420),(1099,5839142982),(1100,9335174030109896540329),(1101,101167217918013),(1102,463901001477644326),(1103,34088551882790),(1104,1139514621251829917),(1105,463926291520200745),(1106,999899184512630926),(1107,1107986675685302434),(1108,11207630901),(1109,9445872497403911454782),(1110,454892702644117542),(1111,1035926876180766772),(1112,8389492828),(1113,3691421734),(1114,46734747541533),(1115,68723033915412),(1116,68727060668448),(1117,62125158744072),(1118,7583875080),(1119,1153058409375531177),(1120,68727664943149),(1121,563017031214342189),(1122,11878760480),(1123,4612235519708495314993),(1124,7584071697),(1125,55531511914516),(1126,55531511914578),(1128,36876370046356342671261740),(1129,1026920776303419446),(1130,846777897297813668),(1131,118759605215377),(1132,76171182117838041390612644),(1133,16912310364),(1134,9335083949867857633392),(1135,753681),(1136,67627213692996),(1137,68725651431484),(1138,1121523315305283753),(1139,8892267485169968095374),(1140,562996686222671901),(1141,508962286787174438),(1142,101167217918125),(1143,7583997981),(1144,8117414157133615865989),(1145,55531042127892),(1146,9335097462319832473764),(1147,108307600261140),(1148,6308741171),(1149,51681207705638),(1150,46734747738180),(1151,68725785665568),(1152,819740900330217526),(1153,13826056326),(1154,30240126844950),(1155,118761551708253),(1156,563017031214735452),(1157,47834460495901),(1158,68727664902197),(1159,752156666665181192),(1160,990895282853224595),(1161,999887088743768206),(1162,68725651243059),(1163,563000534983155732),(1164,72845455256526777146785932),(1165,1031445275444158597),(1166,11275067432),(1167,6174728224),(1168,115460667580563),(1169,115461003124883),(1170,117110270566547),(1171,1121531562716496053),(1172,62127104925703),(1173,72543150028155974629572744),(1174,1153058409308528856),(1175,9298019301845659697308),(1176,10805297232),(1177,6308986909),(1178,8389378077),(1179,6174670865),(1180,954848891298889812),(1181,120960776314949),(1182,8389304380),(1183,130299712094256),(1184,14647138180723541983236),(1185,136901949841586),(1186,59380406312996),(1187,1080990366486618164),(1188,60480052420678),(1189,8892267488468502978696),(1190,67077793439838),(1191,1121523316177813670),(1192,3800484176835419430944),(1193,131957435981998),(1194,8117414164280978440349),(1195,33551491928950896100589612),(1196,56630419439654),(1197,7969822201691711471749),(1198,42540427931314017747319759131598561332),(1199,8389509214),(1200,8412525993378942713876),(1201,68727060865084),(1202,9076870067985173766183),(1203,9076838540034976899143),(1204,12818817118),(1205,1107986675685277735),(1206,1121523316177961144),(1207,62126970707985),(1208,8781474434586324025489),(1209,1040432681274720431),(1210,55528894341140),(1211,8117526774608332341284),(1212,846777897163235461),(1213,76472675441738631538278557),(1214,9445872513900143747260),(1215,68725785714768),(1216,1080990368634101844),(1217,126458065109075),(1218,131948912369735),(1219,56630687973398),(1220,9076843046387410083975),(1221,1022420481855627428),(1222,124806919266468),(1223,43985028849681),(1224,62129319895078),(1225,999903582626250897),(1226,1135011021691650204),(1227,1031424932129947781),(1228,135252212621487),(1229,7584145425),(1230,8523251547150365376687),(1231,7584071772),(1232,101167351193639),(1233,62129655570480),(1234,131951059410985),(1235,999900284628361376),(1236,8117414159882596360325),(1237,56631627538470),(1238,490277454196684836151487430791),(1239,17614096576439003012277370320161398790),(1240,972894631594369157),(1241,8389509182),(1242,1130533264211607716),(1243,1135032458745126981),(1244,125355601207437),(1245,7583809553),(1246,828761849185247365),(1247,8117540287060575830148),(1248,104465886945446),(1249,9445872506201682968733),(1250,14831829024),(1251,120960574963781),(1252,563012082606710825),(1253,6308716599),(1254,7047444454062500708488),(1255,7584186416),(1256,564567155771016743521914978461),(1257,7583858696),(1258,56826302738913760392159300),(1259,1080994217999302821),(1260,103366643876021),(1261,745534),(1262,15053052129185043718210),(1263,42041703709569996652487871197344931985),(1264,55531511930965),(1265,7584178224),(1266,76473745654667421699965096),(1267,6912925778),(1268,47832917008403),(1269,382836208453361669),(1270,6107168797),(1271,6107602976),(1272,9445872502353392214173),(1273,1080994217999442092),(1274,75319768064036),(1275,1153060607593251003),(1276,125358017388709),(1277,72544293960510362747142301),(1278,16107003945),(1279,3691388975),(1280,262474118076966323544475885574),(1281,247725470047715335),(1282,62128111853600),(1283,16912310332),(1284,125358017388685),(1285,68916889244808477129572509),(1286,8389484636),(1287,68725651243067),(1288,8187682863),(1289,8389304387),(1290,6308634671),(1291,307042983687519092713074475052),(1292,307042983687519092713074475057),(1293,307042983687456031321362907180),(1294,7181475876),(1295,463909248687333417),(1296,136903493566660),(1297,68725651152941),(1298,8389361723),(1299,56631425687559),(1300,59380540940324),(1301,454917440850272261),(1302,59380540940356),(1303,14610298737421925843010),(1304,55531578957860),(1305,9445872497403912167588),(1306,876638),(1307,6308741179),(1308,770107),(1309,56631627014151),(1310,12684083232),(1311,2292164849161604518157858751168516),(1312,8187928608),(1313,8389091360),(1314,5302173704),(1315,108312969494662),(1316,9076838520244908998831),(1317,1026940575633997924),(1318,9076838520244908998791),(1319,12818792542),(1320,633901773527669423098173849757),(1321,14610325770565971460142),(1322,77380144848943668064821359),(1323,8187928638),(1324,74357830281905344559308966),(1325,7382483003),(1326,9298140916629932490908),(1327,8154384208672582598789),(1328,8892262985418631422092),(1329,8154420226473410658320),(1330,828762944334258270),(1331,2271899778577775274351287710793772),(1332,2271899778577775274351287710793789),(1333,15053047628335000698926),(1334,1819512527466668073),(1335,3221610528),(1336,119860593524822),(1337,262471701406026817888745537580),(1338,68726255476821),(1339,76473265944715673285705885),(1340,56631627382820),(1341,1026939476592181380),(1342,26391030702085),(1343,9445872508951535780027),(1344,68725785231389),(1345,1026940575633998021),(1346,8389607453),(1347,1824016129577287746),(1348,1783483732930953282),(1349,131955422757063),(1350,1135008823070654518),(1351,6308495377),(1352,103366442524835),(1353,1135007167897313334),(1354,828761845627920469),(1355,1080983771162443888),(1356,68726725247067),(1357,68722698330144),(1358,609136625549358428175966994566),(1359,8117490733720645378193),(1360,8892267488468502978700),(1361,6789217068525882196125),(1362,8412665660499171803277),(1363,8412548563055132721192),(1364,14647174186978827886598),(1365,130307430326404),(1366,56628540227631),(1367,463901001544548359),(1368,56631426162767),(1369,13355319364),(1370,7674638256168252850309),(1371,515044718053547161499015979150),(1372,104465954168871),(1373,62129655570512),(1374,68727060881502),(1375,9445872513900143747292),(1376,32039855016569794759639046),(1377,9076770962951963558023),(1378,563012082607030325),(1379,130298906689604),(1380,7584071712),(1381,6198763614035793444904),(1382,9335174032860353593528),(1383,1049447026616762533),(1384,8892362075607160758441),(1385,8412544059460740776068),(1386,1035913683047997525),(1387,120960977641668),(1388,56631157776422),(1389,55617339674526364237086783),(1390,828762945139564631),(1392,1153058409979633848),(1393,136901480038575),(1394,1062977070912282788),(1395,6912925781),(1396,10219973647879052558402),(1397,9335174032860353700024),(1398,56631157776469),(1399,101165808361605),(1400,1121526065091354820),(1401,450660955346235410771977764998),(1402,91816133959767),(1403,9335137999111840972962),(1404,136905171460325),(1405,1153058409308528824),(1406,9445854490153905987752),(1407,55531914567716),(1409,57128128270896396512624776),(1410,68725651120160),(1411,13826056335),(1412,8855473069063632773205),(1413,972878685924491397),(1414,66498779337639293068157062),(1415,549493036112338997),(1416,136904701681775),(1417,5839167517),(1418,4026982432),(1419,4026982429),(1420,3691421725),(1421,712771),(1422,125906699329705),(1423,77682819007702241488838820),(1425,29140413816852),(1426,563000536124137532),(1427,70126147164355531113824388),(1428,77380587593332631719485585),(1429,9335178530960543547549),(1430,34088417493021),(1431,136901815607474),(1432,8117540273316546453637),(1433,4026982448),(1434,67),(1435,12349415569),(1436,118761551708365),(1437,68723637919776),(1438,123314344733815953424924734),(1439,1153058409979633880),(1440,68727060881463),(1441,9335137996365948010660),(1442,3691421718),(1443,71335183677961894706487477),(1444,7382745143),(1445,30240126771220),(1447,14966300727),(1448,68727664713788),(1449,120960776315027),(1450,32988570296337),(1451,463901001544704022),(1452,55531042127901),(1453,14496825353),(1454,1153060608667254995),(1455,1153058410315055285),(1456,1135039063399170237),(1457,102266125434927),(1458,62129789599785),(1459,68726725247029),(1460,116010826244260),(1461,1121532111465447605),(1462,72845344589573134576918664),(1463,3557163037),(1464,1117020816129425449),(1465,4161241117),(1466,62126568210473),(1467,105181121517887267174752284),(1468,1107986675685179539),(1469,1121523865061097655),(1470,4026925073),(1471,1153058410315030712),(1472,9335174032860353724600),(1473,22542404427784),(1474,1040432681274720425),(1475,110621214004751793209720892),(1476,136904768659639),(1478,12684599388),(1479,9335174032860353716408),(1480,118759604944929),(1481,14905446622258300067881),(1482,98967322140813),(1483,981901280825409620),(1484,1135000024628928636),(1485,9335174032860353331369),(1486,8523251547150365376678),(1487,11878760503),(1489,262470492037476332793527459884),(1490,71335183677961894102401192),(1491,584377824689863841435209760933),(1492,76473745681695617137934504),(1493,121510263562405),(1494,88859848212345678522023959),(1495,1040457421293019305),(1496,15089819494550180372486),(1497,68725181546556),(1498,117110136324243),(1499,8191345249716242981018),(1500,77380587633858430155210914),(1501,563017029805056045),(1502,136353670430880),(1503,43985162919943),(1504,563001636306985020),(1505,490917101146767368),(1506,563000534513369133),(1507,1139511872942538909),(1508,59928753053766),(1509,12349218952),(1510,5839167510),(1511,7584202800),(1513,135802035544228),(1514,626472924403049034315885871288),(1515,8389509207),(1516,68721624457233),(1517,68725315903508),(1518,117110136348819),(1519,12148088977),(1520,2150185507567711995911055348244486),(1521,609138741206458775315741474950),(1522,1076487318427582624),(1523,101166412464263),(1524,1121528813870293176),(1525,56628540227625),(1526,29140413874205),(1527,1139547611097129129),(1528,128106796458149),(1529,9335119980315284979874),(1530,60480052568151),(1531,8117526710835718258758),(1532,9445872508950931742893),(1533,10846928735012546469897),(1534,8191336257911895769230),(1535,837766848812695697),(1536,19949194611137382822494212),(1537,1117009267968516253),(1538,243207025469734916),(1539,8412706206641659936900),(1540,16107307089),(1541,68725785665616),(1542,215421516141055859897210675204),(1543,62127776063527),(1544,2515298598550835422096582739853378),(1545,68727664771117),(1546,10256777048639016419346),(1547,18777495625973433720823837405930176548),(1548,7382720599),(1549,262472003526792244406432153644),(1550,124809335447748),(1551,6308864032),(1552,8389361717),(1553,1121522215793647785),(1554,119311306784854),(1555,1035929080707203088),(1556,1121532109115932726),(1557,9482747966750479745108),(1558,1121528263174127700),(1559,252559716987521837668862312452),(1560,1135008822265348150),(1561,20605184100368234344513846969725632540),(1562,17115798285296357108853676720672382980),(1563,2271904726710675305647187232440324),(1564,319785261900906500),(1565,136903760986196),(1566,8781695141205239062694),(1567,1071983720276615337),(1568,1026913079789002789),(1569,138548129792081),(1570,596758434119235748101247860910),(1571,2028404386586195586886435954900998),(1572,153825244025970265622962894810497159700526),(1573,74357719596934552553308294),(1574,7382687806),(1575,262470492037476332790507159556),(1576,14905446626106859135008),(1577,5839118404),(1578,1153060608667254963),(1579,1067474069577007261),(1580,67077793480783),(1581,1116978477548626005),(1582,5839142991),(1583,103915929854108),(1584,999896435800670350),(1585,1031427681043259561),(1586,19949194611138482535448580),(1587,14610298740171107565634),(1588,13503521126143398363185),(1589,1819512527802261548),(1590,9335174030109896540343),(1591,68727060881470),(1592,62128715710511),(1593,74357498236005665353973822),(1594,13826056329),(1595,454892702644117512),(1596,9076870068535266394247),(1597,1026921332502495364),(1598,8188125263),(1599,47833319546887),(1600,2535581007852476998544656895000622),(1601,463901001410486280),(1602,56630687957060),(1603,1071984270166507591),(1604,1040435979809603750),(1605,6174728272),(1606,55531914371117),(1607,3136266277794537988117),(1608,891803995416363143),(1609,423386199232012307),(1610,8191336262859966857351),(1611,391858252256043027),(1612,68723637919792),(1613,7584145456),(1614,12282405028),(1615,56629546901545),(1616,2535563670948496279326199804018734),(1617,1842030525804879918),(1618,56631157776446),(1619,14497021985),(1620,463926292661051433),(1621,7584055383),(1622,463922444504588329),(1623,68726725238869),(1624,1026921332502495392),(1625,50583374045252),(1626,62129320009815),(1627,6912958551),(1628,1819512527600877612),(1629,56631157776435),(1630,463926292795285545),(1631,118759604600924),(1632,2292182188181463838263381710028846),(1633,121502813577301),(1634,277331515939669825596911108140),(1635,55528357437448),(1636,5167644680),(1637,901179),(1638,17613609726801645310645872814238875652),(1639,62129655382057),(1640,68726724976693),(1641,67077793103919),(1642,626467786025566774630070681732),(1643,7010591510949131485192),(1644,68727060545581),(1645,990879889488969789),(1646,46734613520416),(1647,262474118076930293647676858374),(1648,222108462866476),(1649,855771900466569351),(1650,990910679572619397),(1651,16845094967),(1652,118757793079431),(1653,270245118056210477),(1654,391858252255666183),(1655,8388993063),(1656,68726255444053),(1657,981897982156128310),(1658,1085494516071653521),(1659,1135026966690889852),(1660,12349513891),(1661,981897982156013608),(1662,7231862353554427674757),(1663,67623992074276),(1664,1819512527668027438),(1665,756690507694317608),(1666,563000534983155748),(1667,47834259185671),(1668,8187772975),(1669,10804756496),(1670,136353670430877),(1671,92369781587996),(1672,6494042131851214160008),(1673,62129655119919),(1674,1085469776657326242),(1675,76472675441733133845897361),(1676,6789217066326187851933),(1677,136353670430753),(1678,9334809135724735299612),(1679,5132058764837858679126544958619805),(1680,981897982155915292),(1681,8389378095),(1682,75264487784653366614212768),(1683,999920074294010003),(1684,6715317459903188713526),(1685,62126098341920),(1686,8560329690579155214505),(1687,127005875413167),(1689,824253301151547554),(1690,34156065568768297435414581),(1691,1044962118283944007),(1692,6936804533563708219554),(1693,1080949679992791125),(1694,68725315903556),(1695,623994323909329235074583462020),(1696,9335137994713660301481),(1697,9187519006127642976390),(1698,68726255427637),(1699,108310284640316),(1700,4563738641),(1702,770065),(1703,138548129792094),(1704,9187527987483609169974),(1705,69217792399008297049669777),(1706,101166412439685),(1707,1121523316176904247),(1708,100616656650376),(1709,1107986125593895078),(1710,1035926876180856884),(1711,990912325283455116),(1714,136349106503774),(1715,8855473044873840091221),(1716,2292187139941215097370564656316460),(1717,74357793388417197140197542),(1718,76473081337668295208485021),(1719,77380144848956864553672879),(1720,828762948294164519),(1721,71335183677961894102442152),(1722,1139540462795194525),(1723,1044962114592628775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2649930,get4 s2649930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2649930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c2ce83e10215 0x12444508cfb0af2 0x22d437280f50932 0x4ac57585df019a) (w 0x153428b89e51752 0x1cac37f82750e6e 0x1064215862d03a2 0x314c63f8be081eb)) (q (w 0x7461a784190257 0x1eca13ac7890f92 0x12641bfc5a10ac6 0xc1401c83670772) (w 0x2e9427084e31ae6 0x1534215850b0992 0x2c4c37c861f0956 0x9d43db84190956))) (q (q (w 0x3d607a87590e82 0x178a13ac50b15c9 0x2922299c5cf0576 0xc743674551863a) (w 0xc742e382a08b3b 0xaec06c42a18b3a 0x187e3218d008bc7 0x9e2380c16d11d5)) (q (w 0xaec06a48539a02 0xf2c101865890cf 0x233e2fb8bf2916b 0x186c2ac831d0011) (w 0x29263f882788013 0x2cd425583171891 0x349457c4adf85ba 0x159457c876495cb)))) (q (q (q (w 0x5b44594b018ac6 0x2d363218d011643 0x2be45c5c56316c9 0x2f4612d86589743) (w 0x18723bec3bd0ef9 0x233e4508619119e 0x18525f0c2cb060d 0x14dc667477d8efa)) (q (w 0x12ac6b34bf38c2a 0x34960c78d5a9893 0x1ed2698c36719a9 0xdcc44b41d183a2) (w 0x11bc1ee83931762 0x2cd420c8cab08f6 0x1cda6a5c23d13c6 0x47c3ee4d5b8eaa))) (q (q (w 0x47c3eecae50576 0x31240e88af90e46 0x1f143c28b130dee 0x358611e8bce83a3) (w 0x34043e786911971 0x14a42b6856b0d22 0x201423d846f1ac2 0x250a65cc23d166a)) (q (w 0x358e18e81dd04d6 0x7460e88d4b1971 0x1b9437f8d0f0fb9 0x8c468047dd95f2) (w 0x1cdc3ee87389973 0x1cfc5898d3513ce 0x10640e8873b0e5e 0x101c5d0896083a3))))) (q (q (q (q (w 0x2be42b18bce8fbb 0x1f746ae49618e9e 0x274a3eec4190eae 0x2e8643580d100ae) (w 0x2e845e68a7d1819 0x278423f86e7023e 0x258411e8747069e 0x1d5c6ae823d0fba)) (q (w 0xd3c1c647dd8832 0x2e86069805712c3 0x3d40e887dd0e55 0x1f7609d827883a3) (w 0x18a2150c2a10aa1 0x2b7c23d846f1ad2 0xb9c1ee84ab100a 0x1744692446f85ba))) (q (q (w 0x3d423787d08aa3 0x7443ac87c90f12 0x2fcc2e1855088df 0x1be4236876d119e) (w 0x101c40287e50c66 0x1c943c487c91626 0x1f4420c88f30f6e 0x3d43ac874108de)) (q (w 0x1f3c67047e583a2 0x10d41a4869116ea 0x1f943e087d7095e 0x1f2420c83dd08de) (w 0x1f443a087590f12 0x1e2a237c0f503a2 0x89c62547e580be 0x265a56fc0870106)))) (q (q (q (w 0x4dc46e499784ca 0x286e0f28a1a91bb 0x31925f9cb351801 0xaf46a04c01966a) (w 0x2a465488d38981b 0x354a097c33d025d 0x149c640433d856e 0x31962938cc09897)) (q (w 0x2b7a5eac51717a9 0x47c5db421f843e 0x5de0bb889c95bf 0x296a03bc30300ed) (w 0x144c41f489d8632 0x21fe0a1887e907f 0x2cf24d7c373135d 0x6240c54a5b8672))) (q (q (w 0x234651a88d08317 0x305a59ec5b91a3d 0xc0c4154bb7943a 0x2c340068aaa982f) (w 0x186c2e4844109be 0xa3c24b82890b86 0x27c441744df8606 0x4be295812e905f)) (q (w 0x296a19cc339135d 0x228400449af946a 0x27c609b8b3c8013 0x1ed252dc5cd171d) (w 0xc0c40f4b0d91e6 0x2bac2dc8bd4967b 0x2f5631b86e8971f 0x2b52640c16b15b1)))))) (q (q (q (q (q (w 0x296c4238ad595ce 0x33044f387649983 0x1bc2660c41914b6 0x21ac40d4d1f9626) (w 0x330c4e84d2584e6 0xc0c08f8ae50ec6 0x106425587d70eca 0x34942558bd51987)) (q (w 0x2f56139886b1982 0x2cf45c0887d12b9 0xb0431682730606 0xb0452d895d95aa) (w 0xfe402d864695ab 0xd3c4f089d31703 0x2c3620c8b0c9983 0x17640b481f90c2d))) (q (q (w 0x354068806b0062 0x26ec3148d0b0ac6 0x171c58683150956 0xc0c5e38b2f0b86) (w 0x2f5456a82c101d2 0x14a46608d1e8bb3 0x2f3431480c50186 0x34ec1ee83150956)) (q (w 0x2f5456a8b350bb2 0x2c3658886288bb3 0x17c440c4b118956 0xc5458885d89a4b) (w 0x21f43df45d997aa 0x3140618cc09a6b 0x278c43e8bcd0f5e 0x330669a823d07ba)))) (q (q (q (w 0x3440b1805f0d7d 0x48c5848bc7182e 0xc5443e89bb0dae 0x5cc4c84b099a6a) (w 0x17645848cc09323 0x2f5459a8ad50582 0x48c5728d5a8bb3 0x296c39f89bb0d92)) (q (w 0xc5414885d90582 0x2b9c39c4ad597aa 0x7442ec8ad517ab 0x2b563a980b88bb3) (w 0x186430e85f715ed 0x20842244af79142 0x33063d884489043 0x208620c851b1041))) (q (q (w 0x34d66a180170eed 0x1ec469a89e70f75 0x1064224876711e6 0x14ac58787529a6b) (w 0x34d420c84490a5a 0x2c7c424452b8bb2 0x330215fc2bf02b2 0x14ac41082bf0eaa)) (q (w 0x170c15742bf8bb2 0xf7432c452b8b6e 0x1f24420846e8a5b 0x211c62d446f857e) (w 0x1db415f846f0bb3 0x7ac2c54755857e 0xc744c9863e8b17 0x20864b987c08c7f))))) (q (q (q (q (w 0x10ac5898c030df1 0x132447b84e09083 0x1edc2a6850b0832 0x1d0443e87c111e6) (w 0xafc23784191082 0x3743f248418eaa 0xc0c07f8b3101a6 0x2c4c40286f908da)) (q (w 0x48c215845508de 0x21043e889bb0dba 0xafe15f8755062a 0x742237c0e10219) (w 0x1d562e782bb0c76 0x234c4f0840d1201 0x296c316895d0ec6 0x103621582c1171e))) (q (q (w 0x12ac2068aed0e71 0x34a2206c2c114b6 0xb0420c87631986 0x21402f89ac900b) (w 0x2a5c35586db1a16 0x126425d84070812 0xdb430d8d7508da 0x5a41c481ef03f2)) (q (w 0x841a8805b0b86 0x20ac6008b2f1372 0x9cc0748303178e 0x30020f7c0c50582) (w 0x10645ac896100b6 0x7bc69d8d1f080e 0x12ac3f080c504e6 0x277a0f7c40d100a)))) (q (q (q (w 0x11b437286c90606 0x27845ac8d0f1376 0x1cfc3968737062a 0x7be206841903de) (w 0x7e63b58b011ac1 0x7e418a8b0d1611 0x1b220fcc4ab0582 0x1ce44dd8ae50246)) (q (w 0x1cfc39687d7062a 0x12ac20681ef03f2 0xafc0e887550832 0x3d46a587d083a3) (w 0x3d63a082bf0eb2 0x171c4c485950c35 0x28cc3c585bd0b86 0x3fc4dc80dd051a))) (q (q (w 0x34c466846d0202 0x3004181811f0042 0x21f43e08b130df2 0xafc20c842b08aa) (w 0x12ac3f080c504e6 0x1d0407a85d90eda 0x30020f7c1d10f6e 0x1f4411e8b1314fa)) (q (w 0x31413982bf03de 0x17643b684ab0fc2 0x7be0e8874101ea 0xd9c24c83c50201) (w 0x1f0428584c909c2 0xc0c215854d10fa 0x300401086f9023e 0xafc06282731626))))))) (q (q (q (q (q (q (w 0x1764255876d0fc2 0x1f4411e8a7c83f3 0x7bc5898c0103f2 0x17643b687e1018a) (w 0x1d0425580f504e6 0x2b2207ac2bf03a2 0xbec4ec41d18236 0x10643eb876483df)) (q (w 0x18f463384bc83f3 0xbee03180d2857f 0x2cfa1a8cc611149 0x12ac51a440d8c5a) (w 0xf6a07ac0f50892 0x2a422ecc2390462 0x35dc3144755910a 0x2016255889711f6))) (q (q (w 0x201207ac0b301e9 0x171c1544841862a 0x2e9c13a48d38b72 0xc3431448f78992) (w 0x140c2e38563055e 0x174444b836d0a0a 0x30e4226495d8956 0x25862558841112e)) (q (w 0x264e44289f703b9 0x23424d6c5bf0c31 0x33d457b49d9998e 0x50c37549df892e) (w 0x278667083308dd7 0x1cc2490c4251241 0x27de4ba82810296 0x23aa519c04102fd)))) (q (q (q (w 0xc94314856d1402 0x16414082dd05ce 0x50c25581ab0286 0x109441a4a91847a) (w 0x1b8c24b86a6952f 0x2b9600d8011002e 0x2bb609a81330555 0x2c261968cb90661)) (q (w 0x2bb42ce4b0d99c2 0x204088459d8ba2 0x2cc61f0809c963f 0x8a259fc0810222) (w 0x124c3ae4b59831e 0x8640ee4ba7891a 0x37c0388b629807 0x190c07f81011a02))) (q (q (w 0x124c6904b638042 0x8e46704c39891a 0x158c3f982ae98b7 0x16ac3f48623061a) (w 0x25762e884ab12ba 0x27da630cd0113ed 0x19da65cc317064a 0xcca660c2df05da)) (q (w 0x340262dc32d18b6 0x70e5868c5b0386 0xcca586c25b04f5 0x330e173828103c2) (w 0x18cc3f485131081 0x333a68fc3150956 0x1fa44024d21880e 0x12422848058956))))) (q (q (q (q (w 0x22ca024c0c5053a 0x18f214ecb450942 0x125c42244a180b6 0x34a62bd8508908b) (w 0x16dc2df85e918e5 0x110c3c087fe98e7 0x32223c0c497106a 0x293e2f48a4f0b86)) (q (w 0x30fc1b68563102d 0x7419f4c3f975e 0xd8c1ae83a70032 0x741a184409a6b) (w 0xe9c00c80131506 0x2a0e0c78af6874f 0x233a69cc18912b9 0xc142ce4d3b831e))) (q (q (w 0x2a0a6a0ca4f0c32 0x144c69c4a838266 0x352e1b486c49a87 0x20544a083d514a5) (w 0x1a141ad494188a2 0x354e0c78a4e94a7 0x205422682130fd1 0x4ec00248159282)) (q (w 0x34e437440058286 0x8f417689e09283 0xc4453649e198b6 0x352a6adc333065a) (w 0x404478855d00de 0x964002455d892e 0x8c46174005966a 0x2ccc45980c5047a)))) (q (q (q (w 0x2d742204231968a 0x352e1dc83bd16bb 0xa7633986670539 0x12bc20f884f1029) (w 0x67c0be44af966a 0xba4075827913fe 0x18e432586650182 0xc5412c8b350c6a)) (q (w 0x192c06040eb9166 0x1a420cfcb350c6a 0x307c25f89ed07f6 0x324a0e1c11b0386) (w 0x48468b43fb8842 0x12fc4f68a2e909f 0x16cc13c4a2f983e 0x357618a88049927))) (q (q (w 0x1132494c3731251 0x359e0cf86830842 0x29f4255892916de 0x34dc44b4929847a) (w 0x21b43f4862902d6 0xcba69bc3150956 0x28c0cf8b4d0236 0xc545a28a7d018a)) (q (w 0x34da197cb35047a 0x8f45b74d3784b2 0x35a6241865896df 0x1b224b3c9670895) (w 0x1f1a6bbc23d047e 0xc7c29547c7856e 0x35e65288619119e 0x142407083ed0965)))))) (q (q (q (q (q (w 0x87c43a881d0222 0x35e418288a1063a 0x190a1f6c5d113e2 0x259c3144d7980b2) (w 0x17a443b49678fd2 0x8c243bc62711f2 0x96442c82790052 0x280a118cb450186)) (q (w 0x10942204a03818a 0x35f62a881dc9af7 0x18742e185f70aa6 0x1e9c6274d7f8c32) (w 0xac1a584af18ba 0x1c7c14085b304ba 0x12be59a814310de 0x29aa49dc93b0e3d))) (q (q (w 0x6244e04a6b87b6 0x9e401480ea9383 0x362075c25910b2 0xb0c4724c4f93ea) (w 0x21bc1cd88ac91cb 0x294624b8a508737 0x15642e185f71af9 0x32aa6bec61d0c32)) (q (w 0x1b8c6be8d8188da 0x293c0998d3a9afb 0x12ac6be84970c32 0x1b0c41c8b36949f) (w 0x35026bec6e51a77 0x22826a0c03d056e 0x350437f85230542 0xa8618282fd0ba2)))) (q (q (q (w 0x24ac2db85bf1a51 0x1fc6a5877d1516 0x19c42786fd0486 0x1cb43668707007a) (w 0x294417e83050542 0x23240e18d7d092e 0x18cc59a84eb0462 0xa7201ec4ab146a)) (q (w 0x80c3b5825908ee 0xbf418288a11a82 0x28d4275849714a2 0x1ed439f87231472) (w 0xc544e0876a8543 0x1bdc08d832d061a 0x12ac01e873f0542 0x63c1f6403d8c66))) (q (q (w 0x350437f88cf0543 0x12ac52782fd060a 0x15ec28143ed892e 0x1bf46a584131516) (w 0x143c0c58067109e 0xfb439686cd0e0e 0x23240e18d7d092e 0x28d459a84eb0462)) (q (w 0x35743b543ed8956 0xfb439f850f1a72 0x1bc201ec633007a 0x4cc6b6439b8736) (w 0xe6c528852312ba 0x67a1cdc19d0ba2 0x6ac12e802b0082 0x23ac437871f0502))))) (q (q (q (q (w 0xc341cd87630286 0x8f411881c30656 0x28d459a84eb01ea 0x96443741c38956) (w 0x13ac0e187b5095e 0x333a0e1c4ab146a 0x1ac42038cab0cd2 0x8c6265813b07b6)) (q (w 0x18621cdc9290501 0xfb616d82e90fb6 0x179a334c2e910dd 0x142c47b47db95fa) (w 0x102436b48f78a9a 0x1c2e4e3870a9383 0x25de20b85af12ed 0x2cfc08488730221))) (q (q (w 0x7c42d1487380fe 0xba437449c78aa6 0x2a2e1618b7e949f 0x30a2153caf5054d) (w 0x2ea42ef4afd8b9e 0x114c1618898967f 0x16ec2eb843c96ff 0x34d42fa8abe8baf)) (q (w 0x2be457885750876 0x1f6a5d4c40d0a9a 0x135a3edc4530582 0x26aa614c14506a6) (w 0x199c35a496b92d6 0x110450480fc8d6b 0x6441be85089413 0x114c29941918af6)))) (q (q (q (w 0x27942df8b469a73 0x153455f86971052 0x114c45f46978a2e 0x2d1e2bf85a2917f) (w 0x28a41a58c8d142d 0x13140a188a310de 0x352e5fc89929a83 0x13da6b6c24f037d)) (q (w 0x13de0b9837112b2 0x256666a839506cd 0xba430c84970de5 0x335639c886f05b6) (w 0xac53687a70c85 0xa042d9825b04ba 0x50c50e886f0e3e 0x1f5c14b87e8943b))) (q (q (w 0x24746becad90fda 0x350243fc87f1b07 0x2fd42d9841f0ade 0x83c5354d418fae) (w 0x1fa4314889707aa 0x28d418a88b31472 0x96443f84770956 0x16cc23b817a90ff)) (q (w 0x1fb43eb85711476 0x28e451a89ab17ea 0xba450e877282f7 0x35040bd4a3b8236) (w 0x16042fe84ab1636 0x11dc2b988269a83 0xfdc33a86590d66 0x12fc60f89ed142a)))))))) (q (q (q (q (q (q (q (w 0x28e451a811b0ee6 0xc7c43a8508942b 0x27c457b821f0aee 0x343c24b85099506) (w 0x1cb42e88a150dca 0x12ac2c086ff0e72 0x1a445364a159636 0x19146804d8587ee)) (q (w 0x113405184af018e 0x2bdc10189770f4e 0x1c6437984970dd6 0x50c2558a350b02) (w 0x1962375cb1b1476 0x276c31481a5041e 0xf2c1ff83250652 0x11b461c84bb097a))) (q (q (w 0x28d43718a4f1afe 0x23426bfc2e705b6 0x18644bb85e918ba 0xb6c1738d7f092e) (w 0x28d42c086eb095e 0x28ec0a184ab1472 0x21fc6a08a151636 0x50442944af8b02)) (q (w 0x10840638c050c8a 0x1f5c0b781750b66 0x1ec427b8ad90fda 0x22a0b7c7370956) (w 0x3ac62e857305ce 0xfec50187e90c52 0x28e412c8b21062a 0x307c4f68d8489ef)))) (q (q (q (w 0x1bae08d8773097e 0x1bc424b811f0a11 0x13dc3b185d10dd6 0x12ac51c816f0f5e) (w 0x1ec438a87790e6e 0x12be2c080f5095e 0x13de0e68247156d 0x16a41078c29186d)) (q (w 0xfec3f4862911f6 0x142625583151032 0x83c55446eb8e56 0x18a447d8a2f0fae) (w 0xc5408d80c50fd2 0x1cec48e86e50ff2 0x31441018cc090a7 0x11cc3488bf91326))) (q (q (w 0x12f460f83f708da 0x314243fc11b097e 0x120c2604a159982 0x8b41984a3b87fe) (w 0x285650a83131553 0x1bac417850910a5 0x14d2284cb350b02 0x234229ac9ed0d22)) (q (w 0x1bae20f85f10fae 0x27402b8cc714e6 0x2bdc101824700fe 0x1b2c29a86e70242) (w 0xfd41fb840908da 0x160425f84bd183e 0x12ac51c87530e06 0x17c3604c298e8e))))) (q (q (q (q (w 0x91c4398063186f 0x125c57b8925063e 0x46c08e86e70d96 0x1c0c3958c29022a) (w 0xe040554c298e8a 0x286c0f084d909aa 0x80c32c8cc10666 0x11b43488bf91326)) (q (w 0x28ec25f84bd07ee 0x1b9451c811b13da 0x1cbc37f873b123a 0x32c2055c5810bfa) (w 0x264e37486c30246 0x12fc1fb84090a6a 0x12ac59a882f183e 0x46c65886e897f3))) (q (q (w 0x28d451c8bf9022a 0x30a441780ab0956 0x331a055c4af0a12 0x1acc31c866f00b6) (w 0x23ec62e820f0ae6 0xfec06287e90c52 0x28e465e87f9062a 0x19be02e8b828a13)) (q (w 0x29b41018cc10665 0xfdc23686911a96 0x307c25f84bd13da 0x12ac378811b1472) (w 0x1de439b874f105e 0x12bc05587b10e2a 0x12be0408ab68157 0x2aa25c1ca7d1acd)))) (q (q (q (w 0xc645244aa9862e 0xc6612c8a0307f6 0x9e45018a370fe1 0x28d412c83fb0632) (w 0x26c0fd8ab68633 0x2f84167810883f7 0x295431147f1860e 0x25f453f85e903ba)) (q (w 0x1f5c0d08c929407 0x8ac2d141a195b2 0x28de25f833307ea 0x29261f283e10221) (w 0x85c12382af0d99 0x4cc157870694ab 0x168c1838a55119e 0x45408e8a49138e))) (q (q (w 0x20641868563146e 0x34d425586270c46 0x153462a82730882 0x17dc2f485c10b6e) (w 0x20a416d8abf0bea 0x46c2bc8a36855f 0x352c22086e51a6a 0x153437f872b105e)) (q (w 0xb6c55f85f50b82 0xc1e15784ab1052 0x168e1238c8112e1 0x47437386cb119e) (w 0x188c2b18a370236 0x23dc3a8887d0e8a 0x2afc2f4854d0e06 0xabc255882905b6)))))) (q (q (q (q (q (w 0x26646a542af860e 0x28dc08d86e90dc6 0x12ac31188190ac6 0x17a416d82af105e) (w 0x153455f88290b6e 0x7ec12687f0855f 0x20427b8a0304e6 0x4745728c3914c6)) (q (w 0x12f41fa81150236 0x3d42fe84ab0976 0x124c24b846d0a9a 0x91c0fd4307855e) (w 0x298c4428087081e 0x4743738ae51872 0x17f448f81150236 0x124c24b846d01ea))) (q (q (w 0x57c27b81dc83f7 0x298c146840f0102 0x4743738ae51872 0x170c48f81150236) (w 0xc1c0fd897d14fe 0xabc23684970926 0x2ae05580f50bfa 0x30120afc24703b9)) (q (w 0x9743fd802b0f4e 0x50c43782810b66 0x1b920fdc3190e3e 0x28743ab42af94a2) (w 0xc1e11e87850f6a 0x1a4227bc5371a41 0xccc62d85871832 0x1fc641786f68b0f)))) (q (q (q (w 0x161c39f83070a6a 0xccc25f8c1f000e 0x12ac51c8a351636 0xf465a8738860f) (w 0x1cfc372882f0e56 0x46c08a85d30e6e 0x20bc3ab4587860e 0x20a63da86f703f6)) (q (w 0x251c4bec5511141 0x271e38186e70e8a 0x271c0fd81c30f5d 0x333c2b2853718aa) (w 0x2ccc08a85d316ca 0x2c6c08d8829047a 0x20a420382db0956 0x12ac58d83070236))) (q (q (w 0x264a0e1c2db0b0e 0x7ec37349c7905e 0x271c0e184970de2 0x161c414823d1666) (w 0x2c6c183811b023a 0x70e05582db0956 0x2b2408a811b055d 0x1bda157c73f123a)) (q (w 0x1fc43ab430794a2 0x161e3da870b0a6a 0x307c4f089ed0d21 0x170456485868e17) (w 0x1c30e86190a6e 0x12f425f8c1f08da 0x28e451a8b1b055e 0x13dc30e45878956))))) (q (q (q (q (w 0x46c18384f79b02 0x70c1578587022a 0x16ac3eb41c38156 0x1bac34842af929a) (w 0x12fc60f8ce1000e 0x12ac1998233065a 0x27b40038690860f 0x8cc67084bf183e)) (q (w 0x161e2558333065a 0x1f143c282db060d 0x17c35546eb8e7e 0x12cc1f082a3012e) (w 0x249408480e101e2 0xc643b5863f063a 0xc14467875700fe 0x1bdc36d8497105e))) (q (q (w 0x1bac08a811b023a 0x1e14391873f0956 0xc6616d81c30156 0xc62375c21d0a01) (w 0xabc39c478584a6 0x20bc39584ab007a 0x8c23f8c5d30dca 0x17f41cd823d13c6)) (q (w 0x2ccc2558a3901ea 0x8f419581c3062e 0x1e1408a811b0fe2 0x8c616d83190156) (w 0x125c5e782a1128d 0x1c0c37387451142 0x1fc411e8b330462 0xb6c3c281150236)))) (q (q (q (w 0x242118c3190156 0xa94379809182d6 0x221413282b30aa2 0x8c441786e30dd2) (w 0x2ccc255832b061a 0x45408d87f1047a 0xc6405582db0f0a 0xc34640852a8463)) (q (w 0x1dac6a987bf0c4e 0x77425585e91032 0x187430c85590bee 0x12ac39184bd08da) (w 0xa8605581c30462 0xc944c281a10711 0x110431387bf068e 0x17a42fa80190322))) (q (q (w 0x1aac2ab85b70b82 0x187430c89ad0eae 0x20bc47888cf1222 0x47437b86db092e) (w 0x1c8c15081150236 0x70c11884ab0e7e 0x125c45541a18156 0x46c3f886e5064a)) (q (w 0x13dc2558253022a 0x2ae05582310342 0x31aa0d0c2b3114d 0x70e199832d0472) (w 0x33840a4894508ed 0x1dcc19682071436 0x1cbc429423185d2 0x11042dd81a08543))))))) (q (q (q (q (q (q (w 0x99463d828b0072 0x1cb437f872b106e 0x1c34882a10462 0x28e460f84bf0b02) (w 0x17f425589ed0c66 0x1cec39780ab0ba6 0xa8608d80e90e6e 0x11b418cc91d0979)) (q (w 0x11da150c11b0542 0xe044688149105a 0x206468e817b0737 0x30cc20f85f1112e) (w 0x307c25e84bf000e 0x1cec39780f50bfa 0x2b2a0bdc91d0b02 0xc34492887300c6))) (q (q (w 0x13de599832b0e5a 0x17c00c840f0139 0x2444070869f00de 0x14ae07f88f10202) (w 0x28c0a58047033d 0x1fa443b8279112e 0x1cac19388f908d6 0xb6c307830309ee)) (q (w 0x213c03f82470a56 0x3d408a811d0d92 0x2ac48e84970dfe 0xa8439b817b0dca) (w 0x2ac2e9863282f7 0x4020bdc17b0543 0x122a235ca0b154a 0x17c06845518d42)))) (q (q (q (w 0x125c4fd8b2a8ab3 0xcec1fd86d88c1f 0x1a843fd80488d43 0xcee1fd833b0c8e) (w 0x1a862b383771015 0x14d4003c007097d 0x307c51a85359472 0x1b660bd8b350236)) (q (w 0x2e0a371c5810c65 0x152445681ab0082 0x1a461b45498286 0x91c550892510e6) (w 0x1d1424b8d17063e 0x1e1637386cb0e06 0x264c181849708d5 0x142453685490f0a))) (q (q (w 0x45408e83f51472 0x1a4425e84bb0d5a 0x3d42fe85510ce2 0x160436c8b3502f6) (w 0x6943368a328a13 0x15cc09f8cc70d76 0x98a2a4c81911a2 0x16d40d280a7028a)) (q (w 0x7ec2a484c509de 0x112c0238327064a 0x7ee18b8819089a 0x12fc3eb838513b1) (w 0x17c44ed8c1903f6 0x142420f844b1472 0x7ee2c08b3502f6 0x4fc2d484c511a1))))) (q (q (q (q (w 0x28c41d884d304c7 0x98c26c44ef876a 0x12ec1d783ab09a6 0x16040bd81fb09de) (w 0x38450441fb946a 0xdbc5fb42638846 0x13660fd84bb08da 0x13641e683d1102d)) (q (w 0x2ac2e9863303f6 0xf362e881a083f7 0x12fa0fdc4ab03f5 0x12ac29a44d987ee) (w 0x1ec40bd84ef8236 0x2342284c1fb0ef2 0x1d3c18382e702de 0x116440c8763108e))) (q (q (w 0x17f400384bd0aa2 0x1de43d8817b01ea 0x142437884ab0b02 0x2d643b1416f83f6) (w 0x20643d7830d0ac6 0x11641b889db1832 0x1ec425d8bf70aa2 0x1a920bdc4ab0ef2)) (q (w 0x1bc02f83691af6 0x91c55082a3013a 0xdbc0bd42a380fe 0x1fc15183f517ee) (w 0x47436a8d17048e 0x3d42fe816f022a 0x1bc424b84ab0e2a 0xcca0b7c1fb0a12)))) (q (q (q (w 0x307a0bdc2ed0466 0xda2183c4ab0236 0x38422080fd00d2 0xa8c2078a4b0846) (w 0x45408e86d51a2e 0x1bc460f84970e2a 0x12ac0b783a9060e 0x494307416f83f6)) (q (w 0x5be0b782a083f7 0x132447b8d7306fd 0x15ca150c54d0a16 0x16ac3f486230426) (w 0xc1e09c82748547 0xdc42d78bad08a1 0xf34150437f8fae 0x214c396837f0e72))) (q (q (w 0x19ac2778b350dfe 0xfdc3198a350d22 0x12f425f847307ea 0x2cd40b780ab0ba6) (w 0x9e21e6ca3b01d2 0x12ac1e644ef9726 0xf34236891e879b 0x129423984bc879b)) (q (w 0xa841398d1c8a13 0xcca150c7391032 0xa8446882331012 0x116422587d7070a) (w 0x17f41fb8c33083e 0xf3459a816f01ea 0x307c05585d30c66 0xfd425e846d146a)))))) (q (q (q (q (q (w 0x174c37184ab097e 0x329439c42a18156 0xc0c27b88f7064e 0x5bc123852b05b6) (w 0x125c427807f022a 0x1b2408d86e50dfe 0x174c31982a1023a 0x16431a43cd8156)) (q (w 0x112c1c580270842 0x122c1b78c530d3a 0x64c00f448b8aa2 0x1ba41b180a112ba) (w 0x111c42084e112c2 0x1bcc40a850b0992 0x21ca223c371166a 0x2418e84f7848e))) (q (q (w 0x23dc16287190dae 0x153459583050606 0x4e414687848013 0x359c0f68a490f9e) (w 0x34d41868327064a 0x1104313881911a2 0x170c2f485f50c16 0x111c06880090b82)) (q (w 0xe341b8805700b6 0xedc1d88c7f070e 0x12ec245838f076a 0x4542e980f50bfa) (w 0xa8459a811d0236 0x28d40b7854d079a 0xc1c0d540098156 0x7b61b883850de6)))) (q (q (q (w 0xa8c40c8a27018d 0x11442d585af0842 0x28e453681ed0896 0xce20f6c6b9146a) (w 0x213c10185731692 0x4e413a87191382 0x28e453681a90356 0x28d42a68371070a)) (q (w 0xc1e35c83ff07ee 0xd1c63f84a10711 0x112c20b84210882 0x1a5432b81ed060e) (w 0xfdc1ff86910cfe 0xa8459a811b0012 0x28d40b7854d079a 0xc9c09e81aa8013))) (q (q (w 0x111c31388d100b6 0x1f5c22583910236 0x211c457413d883e 0x69409c82750eca) (w 0x1f3c35d866d02fe 0xc5c1938b830ae6 0x189c311881911a2 0x153408d80f5027a)) (q (w 0x113402387d70722 0x4f62f8841f0896 0xf34150816f0012 0x19fc32b81ec8013) (w 0xf2c1ff813d0d22 0x11b424b8c390976 0xa8459a811b0012 0x28d40b7854d079a))))) (q (q (q (q (w 0x1b8c05585d30c66 0x2625580ab0ba6 0x1eba055c2b30c75 0x1dca09ec7631a86) (w 0x19ec0e381c90482 0xfec19d863d0726 0x12fc20483f7183e 0x12f423982590092)) (q (w 0x5fe05b8b4a82df 0xaf43aa416f82de 0x17f46928550838f 0xa720e4cb3501ea) (w 0xc541738629041e 0x28d451c80eb1166 0x164c6438bf681d7 0x1ad42b941ed87ea))) (q (q (w 0x83c3eb8c5d02fa 0x23ec31487e9018a 0x240ce83150ff2 0x1a645bb429d8b02) (w 0x1f5c1bf841f0cca 0x8c41bf813c8543 0x27b451786910cce 0x28e451a8581033a)) (q (w 0x112a118cc1f000e 0x107c2f8813d0736 0x307c1188c330542 0x67400384bf097a) (w 0x1a52118ca350b02 0x16ac20f866718fa 0xc1e51a87d706fe 0x5242d88a2b0d05)))) (q (q (q (w 0x2344023847712ea 0x107c2f8844d0896 0x189c50b88e08673 0x31c0518cb912ea) (w 0x113422580470702 0x195c25d86b30546 0xce433f85510cea 0x31e08d8a35166a)) (q (w 0xd4c210803f1809 0x314c62e84510716 0x4f406383f706de 0x8c42c0819d060e) (w 0x16a446840c7966a 0x4f451884d30292 0xed41d8838706e2 0x31c1c783ff0976))) (q (q (w 0x2f7c36640c78b02 0x2f7c36b413d8e8a 0x4f609e8d430ea2 0x12fc60f8409060e) (w 0xa52118c19d166a 0xdfc22880450842 0x4f41b88ad90fae 0x17f40638231023a)) (q (w 0xa74004819d01ea 0x1c8c0e38756818f 0x5bc42786f6827b 0x19c09186fd027a) (w 0x2b2420487230db6 0x31c59a8009033a 0x12f423684bf07ea 0x70c6958cc082df))))))))) (q (q (q (q (q (q (q (q (w 0x49406841c38d22 0x3152118c6f7038f 0x2e1404f863303fe 0x62469981230492) (w 0x1a54333837f0f7e 0xadc03382310a12 0x1c8c3e2876b0db6 0x174c56483f70812)) (q (w 0x31c59a8009033a 0x11b425f83f5183e 0x1b320b7c16f097a 0x3c456f42958246) (w 0x90c495809507c2 0x213c2ae86fd00fe 0x47424b86db00ce 0xa8e08a87230dee))) (q (q (w 0x240ce80f501d5 0x339c3be433987f6 0x19c42786fd0c66 0xe0638186e70d96) (w 0x2741df802f00f1 0x90c0c28067012a 0x1b0c37981cd00fe 0xaf467c80770eaa)) (q (w 0xdc41b983390702 0x11b408a85d317ee 0x46c15184070976 0x5bc08e8009018e) (w 0x157416d803c805f 0xadc41c86cd0eca 0xf6004819d0ba6 0x1b1a19ccb370d85)))) (q (q (q (w 0x1b3436b87c701ce 0x47408a8be7166e 0x39c01e883681cf 0x240ce8bf706e2) (w 0x101c25d846d022a 0xbc08d82a3023a 0xbe0b780c70012 0x239c37e80810afd)) (q (w 0x347c2d0812300ce 0xcec0bf86cb049e 0x30343bd8a350726 0x2cd42e985190a9a) (w 0x5fc09e403d81d2 0x19c091833b0dfa 0xf43e286db0726 0xfdc204846d08e6))) (q (q (w 0x12f460f8ac907ea 0xbc59a8009097e 0x28d40e4403d8236 0x12fc1fb8c1f007a) (w 0x35f407540c7897a 0x3d412c804907f6 0x1da024c009033a 0x1d5c24b8077857a)) (q (w 0x143c42540e78dee 0x1b9c3798067057a 0x143c6ae40eb8d86 0xdc40758077115e) (w 0x101c25d846d17ee 0xa7408e804901ce 0x2401e80c7022a 0x20fc3a8403d805e))))) (q (q (q (q (w 0x1260ce88370e8a 0x31a4120882719d5 0xba43b9832d040e 0x19f4359837f0092) (w 0x28d41c986750cda 0x307c1fb840908e6 0x2cd40ce84bf097a 0x46c2c088dd181a)) (q (w 0x1de01e802f0012 0x19b41bf8c3f0f7d 0x11cc3b587c50726 0x12f460f8ac907ee) (w 0x46c59a819d097e 0xf4017800900ee 0xb9c46285a080ef 0x116460c88d10ac6))) (q (q (w 0xa840248a350aa2 0x12f460f83f507ee 0x67407a85fd097e 0x30342a68519166a) (w 0x1bca024c58111ba 0x1b0c4a0833d1902 0xffc5fb40c78dd2 0x1bf2073c371060e)) (q (w 0x213c3fb818503da 0x125c366876500ce 0xadc41f8c2681d7 0x31c24b80e701d6) (w 0x153428c8b35033a 0x45408e858111ba 0xf401780090092 0x19c118404980ee)))) (q (q (q (w 0x31e3b586db056e 0x39e25f8ac90812 0x21ca075c19d1a75 0x213c2818243044a) (w 0x1b34287818b00ce 0x309a09ec7070eca 0xdc409e82b7175e 0x11b40758bf706da)) (q (w 0x47406384070976 0x1dc02480e7022a 0x260178009007a 0xbe091807f11cd) (w 0xd6a01ec0c303b5 0x1261c58387004e 0x319a004c4ab0011 0x1bca03bc0490d0e))) (q (q (w 0x31e38c811b108a 0xc240cf8421192d 0x108460240e786e2 0x9e2075c7d70fda) (w 0x32340e5413d8706 0x5fe18b832a82df 0x62e30d89d70519 0x139a0e4c0a3033d)) (q (w 0x1d620edc16306c6 0x1d043db87c1036a 0x247449986e4836b 0x1ebc33486f283db) (w 0x8c612c81ed10fa 0x9063a8887d0e55 0x175c41a846d0462 0x114c42e85e70b76)))))) (q (q (q (q (q (w 0x1f020dac009036a 0x8c63db8741197a 0x21bc3d7429d8012 0x90412c81ed10fa) (w 0x185c41a846d05b6 0x179c2db85bb0bae 0x14dc14e845310ba 0xabc39f41b5836a)) (q (w 0xa7639c81ed923a 0x6ac150c05b1699 0x31406188590547 0x50c5a2832f047a) (w 0x21f43dd87af0f7e 0x21f43a84307966a 0x8c4316829d060e 0x6d600480f5036a))) (q (q (w 0x279a118cab915b1 0xa760a182e91926 0x1be424b8977112d 0x1d640a18371053a) (w 0x243db87410f82 0xc4418b878e853b 0xf2c196841f0666 0x1ba467989e70236)) (q (w 0x2d7424b8493149e 0x18b438b83470a6e 0xabc3b584d71452 0x1d8c26281430956) (w 0x2e243b287450e5a 0x2cd40da829d08a6 0xa766c18738836b 0x33542e0860d0879)))) (q (q (q (w 0x31c25e430784b2 0x185c236849718be 0x12ac1838ce70c2a 0x90414e887d0f5e) (w 0x148428f862d08a6 0x107c50c40c7836a 0x46c4f383cb0666 0x124c52786e919e6)) (q (w 0xd2c29b8b5d092e 0x50c4518a29068e 0x35443b287450e5a 0x160459a85fd018e) (w 0x18b422985330e2e 0x31e0da85210a3e 0x1d020dac4ab055d 0x15e409642418fb6))) (q (q (w 0x11045d386130666 0x1be408d896b0b76 0xa2416d882f0012 0xa2c52381dd04ca) (w 0x3c00688ed03de 0x1db463d82650566 0x1c943db852110fa 0x1f6c00480c70482)) (q (w 0x198c3e8400f818e 0x4b641780090df2 0x4b40f7c7db018d 0x25aa007c0c7001e) (w 0xe430884410b76 0x31ec159828b0512 0x1db413280090f6e 0x31c316874110fa))))) (q (q (q (q (w 0x3a096c009001e 0x10f2120c12d0c66 0x249c2dd881f0c22 0x90414ec4530582) (w 0x31c007812d0a3e 0x240f787c0801f 0x147c14e412d801e 0x3c3e0812d0c5a)) (q (w 0x1962007c0c70012 0x6443c540c78622 0x210c4888b63074e 0x1be424b811f15ee) (w 0xba42db85bf0bea 0x1f243c482db07da 0x31406182790e4a 0x4b60048259168a))) (q (q (w 0xe140a183730f31 0x28bc3338c93112e 0xba42558143097e 0x64600487c90f12) (w 0x102436e824712e1 0x2a0c57b8577097e 0x13ac0c886f9092e 0x4b43b684ab0e4a)) (q (w 0x243db87590286 0x1be44ef86dc8323 0x1db40c8811b023a 0x50c0078725025a) (w 0x243a087b70eb2 0x1e24255887e825b 0x20bc37c87250f92 0x1c940d041918012)))) (q (q (q (w 0x1d040c8876d0ba2 0x4b6007812d0012 0x2a420c8c11b097d 0x94c2758d371252) (w 0x198c37c882f0eb2 0x1f443db87c901ea 0x3c09685230012 0x4b631980090e82)) (q (w 0x125c0f7ccf5109d 0x906392811b0df2 0x7ba157c4ab097d 0x90425e846d0e4a) (w 0x242558d4d0dba 0x1a442778332860f 0xc1c37c82e913da 0x90415783f707fe))) (q (q (w 0x353436e87c90f12 0x243db84ab0286 0x3f403783688483 0x1e2c21280dd0882) (w 0x125c068806300be 0x9640918bed0df2 0x1b74120876d058a 0x3c13981431a9a)) (q (w 0x12ac00487410f6e 0xc1e54786dc8483 0xc0c23581150242 0xc262558009092e) (w 0x33845548cc10659 0xfdc1ff89ed0d22 0xcbe0bd811b055e 0x46c3a087c90f12))))))) (q (q (q (q (q (q (w 0x1d6400483090df2 0x4b6004812d0482 0x1734316851110b9 0x1b0a120c00f025a) (w 0x1e02184c11b023a 0x30c151433b88a6 0x2d1412c886f018a 0x28d411e8b350dd2)) (q (w 0x198c151c4ab0286 0xdce33186e6867b 0x2dbc378433d867a 0xcf619e874f0703) (w 0x1dac0a182e91121 0xcf43da87570dee 0x1cfc0e886e4867b 0x90419d8d39067a))) (q (q (w 0x4b43ed84ab025a 0x10fc59c89f88677 0x114c1478b2f0b92 0x1724567828a867b) (w 0xc04308843d0886 0x1cb219ec453067a 0xf0c0c54383862a 0x110c2e085c91656)) (q (w 0x137c18185dd106a 0x342c06d418b892e 0x12ac49880d4870b 0x2e2c0354391880e) (w 0x171420383910bb6 0x1b6c27681fa8723 0xe443da87571a9a 0xd1c41a85c10316)))) (q (q (q (w 0x12ac22984970886 0xb0419e829c83f7 0xcf668580d4853b 0x353433182a30576) (w 0xa8e1c084ab08a6 0x1daa1c0c12301a9 0xe042ed82bb1a6e 0x114c1518d4d0db6)) (q (w 0xdcc3ab42a38956 0x6420fdc1fb0546 0xa8e39f8407123a 0x89c2bd84b317f9) (w 0x22842ed806b044a 0x343c30780d505fa 0x2a5c2e085c50846 0x1bfc15186e5106a))) (q (q (w 0xa74229800f03f6 0x3e096833b0482 0x16ec0198989137d 0x35f2096c43d0b8a) (w 0x118424d41fb8956 0x9060a18afe844f 0xb6c056c11d0159 0xa8e3168ba8853b)) (q (w 0xbf6178848510c5 0x67a19dc16d1999 0x18f434a847508f2 0xecc2a34373966a) (w 0xf3c2d7844a8723 0x121442b439b9562 0x16dc2de82d8874f 0xefe1128320876f))))) (q (q (q (q (w 0xf363a580f50e99 0xfb600480f50d4d 0x23a223c34f1459 0x3d45cb445981de) (w 0x15ac314446194e2 0x31ac195446b895a 0x11de17987dc88eb 0xe4a23cc5c91671)) (q (w 0x18bc2d3448b88e2 0x1d7a26bc5130943 0x152a276c76101ea 0xa92277c3db0d62) (w 0x14ae15d830d15ea 0x14ac299c4ab1949 0x1c3c453452b8f26 0x139229ac2bb0b9e))) (q (q (w 0x27d406b45498a1a 0x157640386a68a97 0x17c031830500da 0x1b4468580d10b3a) (w 0x12ac3318d4d0dda 0x50c15d854b1876 0x1e4c4e4879f047a 0x1d2c28a87330a1a)) (q (w 0x152e288879b0a6a 0xaec2e786310bc1 0x17f42c0854b0ae7 0x1b3c1128c3c8af7) (w 0x1d2a2bfc1cd031e 0x15722c9c53516de 0x1674036805f00c6 0x45408e80d10da2)))) (q (q (q (w 0x164c37688a1097e 0x1ccc2bd879f080e 0x15fc38784ab0eee 0x15763c882bb0a96) (w 0x15ee15d854b16f5 0x30ec25589690551 0x1e6c52d879f0af6 0x164e2e782bb0aba)) (q (w 0x1686035856317ad 0x1e7c2a585930b8e 0x15743cd8c3b14b6 0x14aa2a5c57b0576) (w 0x30ec2a5879515d6 0x1e7c15d8c6d0b9e 0x2b644d08ca48a57 0x12ac2a587950576))) (q (q (w 0x47c42d86ec8abb 0x14ac3a582bb01aa 0x14ae2ae8c3b0a6a 0x18a418680910549) (w 0x24425587908123 0x152c3ca82bb1302 0x3112048c52b0f36 0x23ca295c3950772)) (q (w 0xf32120c2410b5e 0x2c9a29ac74d0012 0x143446c454b8a2e 0x73c2fe89c90e2a) (w 0x73e39181370262 0x2bb22aec2c119f1 0x6c35e85cf0576 0x1c4c0fd80170022)))))) (q (q (q (q (q (w 0x14042ba89028af7 0x1c642e685110a0a 0x1c9409b81330af6 0x15ec3924593802e) (w 0x169e29c89ce8af7 0x4dc0998017066d 0x14341ab894e866f 0x1ca407a86a7001e)) (q (w 0x173419b869f039e 0x1b042c9857b0e32 0x4cc39287130aba 0x4400d81d5026e) (w 0x153413a41cf802e 0xcde25587de83ab 0x4400d83ed0e52 0xa343814357802e))) (q (q (w 0x4c409a82db05d6 0x107c22b844a8abb 0xeb61d883ac8af7 0xc3418a8c890d79) (w 0x1c64099813506ae 0x4ce00b80110036 0x1c4a1abc4fd0d79 0x4c427141338266)) (q (w 0x12ac53943b1826e 0x2fd42a285710ade 0xed429b83b10d4a 0x17ac43186010af6) (w 0x15741b8871d0e12 0x6c00b83ed0e52 0xa5c3f643b18022 0xfb41288728852f)))) (q (q (q (w 0x164e008801b002e 0x16c195862101d5 0x146434f81730346 0xe1c1d885830d56) (w 0x139c1a383890082 0x4c42ae85930a6e 0x4cc1b88715026e 0x440e783ed0e52)) (q (w 0x112a075c01b002e 0x16a42d78603096a 0xd1c1c384f10347 0x15742c9853709ce) (w 0x1ca438a81370262 0x4400d801707da 0x68c27a44f186e2 0xd1c1c384f101d6))) (q (q (w 0x1c542c9853709ce 0x15741b881370262 0x73c09983ed0e52 0x3ae00b80110036) (w 0x1ca42ae84b50c05 0x4400d801707da 0x15ec2a28a72826f 0x17ac3018601026e)) (q (w 0xdc438e87090736 0x83c26285430aba 0xfb43948bf51356 0x4de008801b002e) (w 0x4c409a82bd0515 0x190c3de86768263 0x224405884d10292 0x27dc1c3802701ce))))) (q (q (q (q (w 0x10429081310d82 0x174c26581370716 0x1c741b883b109d6 0x83c38480b30aba) (w 0x4cc0758bf51356 0x4400d83ed0e52 0x18e2073c1cf002e 0x30d4332844f0842)) (q (w 0x1b044fb80e717f6 0xe1c01380410262 0x83c0ce81370716 0x13145fa89ab0a42) (w 0x15741d880eb0996 0x1c241f6872906e2 0x5c008801b0e3a 0x73c09984eb0ba6))) (q (q (w 0x39e59c83688083 0x6c00880410d6d 0x2f40054011802e 0x14ba00bc259016a) (w 0x1074219401b816a 0x3ae2388a988083 0x17ac18a88c71665 0x31544be861c8263)) (q (w 0x4d611c858a8267 0x141427f82210af9 0x2e451086a6826f 0xcfc1a182730d36) (w 0xe8c1cb839d14e2 0xcfc51040b98022 0xaa20d1c0110686 0x68c23085fb05ae)))) (q (q (q (w 0xad41ce83970746 0xd0c2e782650b96 0x292a0e7c3450022 0x88629b853915e2) (w 0x1aa4110847d0bfd 0x68c353833f08c2 0x441d18397073a 0x1434352834f11c2)) (q (w 0xd142e68221153a 0x1aa405c8341067e 0xe741cb83a308c2 0x73c0d186a70022) (w 0x73c4c886bc8347 0x68c35f80b90d3e 0xe8c1ce839714e2 0x2d0435440b98022))) (q (q (w 0xe741cb8a7101ea 0x1a7a0d1c0110746 0x1a6c22441cf8892 0xe8c1cb839d14e2) (w 0x157c27342218022 0x7d44aa423982ca 0x31ba16bcc5709ce 0x66415d82a5061a)) (q (w 0x27245258239039a 0x68c35e82210d3e 0x1b0419f83450b02 0x29c407a86a90172) (w 0x441d18397073a 0x27240e741a389d6 0x29c407a86a90d36 0x441d18397073a)))))))) (q (q (q (q (q (q (w 0x22020e7c0b90d82 0x1afc0e78a4b0a1a 0xcfc1a285810346 0xe5c1ce8a7101ea) (w 0x119a0d1c0110746 0x1afa0e7c5cd0a2a 0x68c35381cf036a 0xe8c1cb839d14e2)) (q (w 0x272435442218022 0x4dc28686a5001e 0x16040da86bf0b9a 0x2e43608341068a) (w 0x88434f81a30d4e 0xe8c1cb839d14e2 0x129425d40b98022 0x1aa40d1c471080e))) (q (q (w 0xe5c1ce8a7107da 0x2e43c580110746 0x8bc60781a48443 0x143c164869f1896) (w 0x111409786bf0b6a 0x1a1c09c804906e2 0x12a4633888109ce 0x12ec52585370a7e)) (q (w 0x160448486030bfe 0xcfc19a869b068a 0x29c41f686a90166 0x441d18397073a) (w 0x101c11080b90f16 0x1a9c1a1833f1116 0xe5c1ce8a710166 0x2e43c580110746)))) (q (q (q (w 0x1e2c1f686a90bd6 0xe5c1ce8a710172 0x257a05cc0110746 0x3a097c5310ad6) (w 0x17c35b42218d2e 0x19435b423980c6 0xd344a8434180c2 0x2fc421f439b898a)) (q (w 0x111614783b19672 0x21ba13fc91504fd 0x39c510444f922a 0x12a434840e788a6) (w 0x13c60b9890489a3 0x25227ac0390885 0x2b21f2c09f07ca 0x8f464c450585d2))) (q (q (w 0x14be29c8a288a43 0xcca298c1cd0af9 0x349a0f5c1eb03ca 0x19340604543823e) (w 0x3f423481008abb 0x46608c8bd888d3 0x2d521d5c3ab06b5 0x13242a4457b85e2)) (q (w 0x160e247843c8a93 0x162e28b862d167d 0x32422c9c36319f9 0x1ec43a8873042e) (w 0x16be22980d4842f 0xbc458a45cb8576 0x11f43f184c08baf 0x51e24281468bb7))))) (q (q (q (q (w 0x2a722eec5391161 0x2dfc3ab45e19206 0xf340e78751036a 0x143430345f18eb6) (w 0x21f42fdc7510b9a 0xf342f8872b001e 0x6d42fd45f18eb6 0x1d6c1e68aeb0eae)) (q (w 0x182e0da87508bf7 0x3c5f781cf0eae 0x1d6c1e685cf0bf6 0x17ec2f887448bf7) (w 0x1d5c229858a8be3 0x1d6c1e6800f036a 0x158c5a4886a8b17 0x3c2c5875115f2))) (q (q (w 0x17c43ad83cd0956 0x30f21e6c5f10586 0x1d322c5c57f12a6 0x220c27243cd879a) (w 0xf320adc15b09c6 0xcea2f8c4071816 0xcc04f45fb84be 0xce1b2836b078a)) (q (w 0x163a1b2c5f10e95 0x14c0d74235846a 0x3ea029c4ff0a02 0x9bc05741af81be) (w 0x13fe0238c0086d7 0x2aba280c4fd0e89 0xd2447e458f944e 0x188c1ea83868be3)))) (q (q (q (w 0xdea306c4ad07ee 0xdee1c3838d0086 0x12ea30ac1210c7d 0x328231ac4ad07ee) (w 0x189c4af8213029e 0x123c6af414f8bd6 0x19360f183308c7f 0x300a32bc31509e5)) (q (w 0x49403c466785aa 0x15f203cc099013a 0xf141b34669844a 0xb0c3a143c5806e) (w 0x1e25580068cf7 0x19f616581f11805 0x1a0e03382c31ad9 0x293234cc0b90d55))) (q (q (w 0x22ec3d4469d8ba2 0x174405546ab8e6a 0x1ccc07a87348157 0x1ad669a84e08d67) (w 0x1d343d688e90ddd 0x3d43d546b98f22 0x156c2a446bb8f3a 0x14342648d350d6a)) (q (w 0xf6422b88788a93 0x189c31282090b0a 0xed42fe8a070656 0xbac43185eb121a) (w 0x9ae135883c8413 0x181410383af0cb1 0x2c145128333065a 0xe541cc84b28ab7)))))) (q (q (q (q (w 0x12245d581d48b0b 0x16b443646c18a9a 0x2e1c1da880e8d87 0x115c2f588630c02) (w 0x1f7c1ec85eb0c06 0x59c25f46cf9366 0x22a0b3cc1f097a 0x1802045cc6913fe)) (q (w 0x1b66177832b03ca 0xf442a38353070d 0x1b8e294869107ba 0xeb445883af1791) (w 0xf445df863c8dfb 0x107c21086590dc6 0x1ac44af84510896 0x19dc1ed86731836))) (q (q (w 0x1b8e09288f088a3 0x13ba341c51d0d05 0x14a453544ef8a4e 0x14ae1e1852a8e07) (w 0x5a384c5d10555 0x28d40a74017966a 0x156e506855a829f 0x1d82385c11b0e15)) (q (w 0x14dc274470f9666 0xd1c2178b671a0a 0x7d4080442f85d6 0x11a2274cb9508d2) (w 0x1222328c65118ae 0x7344ca47178a6e 0x17b422b86028e33 0x1e8407a87928bdb)))) (q (q (q (w 0x1c8e1ff8cdc8e3b 0xea392c2b31779 0xee4234810103ea 0x78426a47558776) (w 0xb24163829a8eef 0x3d40048794858f 0x1bd61e986f48593 0xf461e883cf12bd)) (q (w 0x1de63a180090e65 0xe261c583ab0711 0x11ba1d5c0b30fa9 0x12a42a8446f823e) (w 0x11b449b477b894a 0x1fc23486df1886 0x2ffc019477d839a 0xd7c3aa83610112))) (q (w 0x54c01d800d072a 0x336a019c1dd00e2 0x474260832d08da 0x33dc04086df1886) (w 0x1ca40ee80710066 0x37c2378111062a 0x2e6406882bd1862 0x19c10d01ba)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,5839118368),(4,139102516093015),(5,212945636320753039272520499204),(7,1139536064345866327),(8,163),(9,119860593524869),(11,25995041347460474903633926),(12,119860593524871),(13,14647097636781151133702),(14,119860593524883),(15,702641815212294172),(23,1085481871151014033),(25,5111716922928060315505607750754428),(30,14647106643980540108804),(32,50583239294995),(36,11953940565911384195142),(41,609138438975003871658649239729),(53,1121527164670107874),(59,2150183034710132468656011087495234),(60,515044718053547153251739172996),(69,2271904730338006148794490091348012),(72,136903426236500),(85,15503646901),(86,4026867729),(89,8120885333),(92,80273342496881),(99,262470492037476332793527386156),(113,9224371956933029240979),(115,1121521665836728452),(117,8389492827),(121,8191349752216157274253),(122,16979255381),(137,3691380768),(140,8388845585),(147,8389304373),(148,77380586962747861326274601),(149,2150185508172285604197210702389289),(150,574474001812039479450957791369),(151,68727060684848),(152,68727060529207),(153,633901773380108981307044020381),(154,62129789444141),(155,74357793388417197140459718),(158,148569127168390504817866457094),(163,8389263389),(166,10773348923201055662084),(167,37782400256209871622914109),(173,623994323909329235072704127109),(175,8892168410377017901201),(178,810742502202318980),(179,309517049823850011719637499936),(180,1026915284316102788),(183,2515281264670128415047038104092700),(187,56628540219439),(189,24741763350557),(190,10847144907794660253702),(191,4026925103),(197,636377653938335624569996877981),(200,6308888605),(202,118757793079432),(203,1035927981531660455),(204,1035923583082487942),(205,1035927981732978822),(207,3099179116718851145732),(208,135252212621474),(209,68727060783191),(215,846779545021554828),(217,562979093835227141),(218,7584145495),(225,2292174755704676234238832385720349),(227,101165607035016),(228,3099179117818564100100),(229,307041168527758110209454997532),(231,136904701550761),(232,7584071709),(233,8389238816),(234,1139543212379906212),(236,68724644380689),(237,8707894651364685815941),(238,102266259734690),(243,88255274419400942389723140),(245,7315234848),(246,1080956276458577960),(247,626470506182420855094754123921),(249,9445872477612233072813),(252,8486321980721460846646),(253,6912925751),(260,563006032944021557),(261,1035926876180881460),(262,30239925592079),(267,7010550965915081572487),(269,67077793480751),(271,1108012517094187151),(272,633901773859769363221779382359),(275,1135028616360984731),(280,7010591510953292709975),(282,508966136889843753),(284,80274080735318),(288,454910295165706260),(296,8389492796),(297,7584014368),(298,56628540252201),(305,68916889271831725234978973),(309,860288146155643045),(312,837769598330101906),(314,1085497268072390820),(319,4612100382582011887636),(329,68725315903543),(330,100066363097104),(331,3800452665382124576807),(334,12683911185),(336,2150098844510410864819219732701190),(337,9335174030110903541973),(338,104465954168998),(339,609123930094064865856539369559),(342,2287666511357753499685),(343,5839126560),(351,2150163225251246353881547277385732),(355,33539064520726),(356,1139537157682937943),(363,69219342092158518741434525),(364,9224227824150620029085),(370,68725651234845),(378,68727664451613),(381,118757994406021),(382,1024029),(383,851279847053607069),(387,1116971880478916640),(388,10470162465),(396,92365151076384),(398,105015642783906),(407,3911101593080641617949),(410,80273342496835),(411,8389320766),(412,828755250637930512),(413,2150098843603716459575852614696964),(414,118759604060176),(415,887298196832829572),(416,92918531563606),(417,950348591616016516),(418,124804368744580),(422,56631426015279),(424,999899184713957518),(426,68726255427661),(427,6715272442052011335767),(428,454917444138770437),(429,11953940565911115702276),(434,9187433410791989821492),(435,116561924366468),(436,125358017388676),(437,115461271535763),(441,2535563671855190644012429787316228),(445,12027736550504988786756),(447,10847149437785720930344),(448,14497022097),(449,100066832932904),(450,972878683708817424),(452,11953940565910712549380),(456,13429734148748914237484),(457,15053020595190753755202),(459,923326993851793540),(461,463926290983280672),(462,932334193106534532),(464,279256165937225769),(465,986377388634980484),(466,50583239294981),(467,563012082606768157),(469,1135043453861421141),(470,6241755206),(472,1049457474729033893),(475,1112493574183149725),(479,131404458836150),(482,14228693133),(486,136901278269492),(488,8389271631),(491,4058707082415199346758),(493,1842030525603495980),(494,7584014415),(498,7637744768020833730696),(502,9334710100518767632471),(508,15053020596840490975298),(509,51682885427219),(512,490925348289396781),(513,508950742452011053),(517,7584202769),(518,1139547611097522392),(522,55531511914532),(532,119860996235410),(535,70126146709430938404036629),(546,70427898945374173921738933),(547,59380540940373),(548,92915846799445),(551,4612140932571314167849),(552,20771398479255693815495819495978942508),(556,230281028074191991083542650888),(557,52232909922324),(560,1139530566720929996),(563,1121531562716471465),(564,76170444013856571874582668),(565,7583948862),(567,122060489080989),(570,14905446626106859192364),(571,562979093835259945),(572,118761551667379),(579,68723436593188),(580,1085497268072390852),(581,123315045764143296235012162),(590,138553297895580),(591,76171218961774492844654728),(592,76171477306279466083418288),(599,515045625780947561594479673489),(611,8389492795),(616,122407650373616278826483778),(619,623996742093041385605606801577),(620,6308880416),(623,1139527816062607517),(628,76170444013854373186896029),(630,139102449483830),(631,37480722248663321169739820),(632,463901001746030614),(633,4161085457),(634,990910679572848773),(635,8892186423675210309768),(636,8389378103),(637,5704687645),(638,8389320759),(639,2619671861042086060036),(640,819754096617250868),(641,1071984270166769830),(642,29139809837073),(643,125906229469331),(644,50033617797149),(656,563012079989465129),(658,3726656680788855595061),(661,72846340956972236466946222),(662,2292174755705008275632159359090732),(663,563012082741321764),(664,131957436039341),(665,6912925758),(666,139100301500468),(673,122060555919507),(675,13429734148748914294828),(676,41376907172466382389112919395623305348),(677,616566985794377865346520776836),(679,8892375604550803300525),(680,2515281262251981731506388558430236),(684,101165808361607),(685,309512818435974972918718758944),(686,14942241017468008153092),(687,1135039063399170220),(688,1135037413527748780),(697,1135044011403051191),(701,68722698199057),(702,131957436039342),(703,1044962119492493487),(705,986407079945846941),(706,1827021),(707,32039744250527062098706461),(708,563017031214809165),(709,72544109506568879393398950),(711,463924641380319239),(713,69218862224589580804358277),(715,636377351706831180215142916232),(718,127005942538412),(719,224307217989731),(720,9187523510829667295319),(721,596759036774116903571264618583),(723,68727060865072),(727,136903493353632),(741,136903493345440),(747,68723167985693),(748,1842034377115516977),(749,68725181620256),(750,68727060865116),(752,609136625549358432574013505670),(753,1121515066753286280),(758,68725852823612),(760,5704925261),(765,2150098842696874520912291057254404),(771,1121531562716471480),(772,72543150028157623897014408),(773,1035926877925728308),(774,8187928644),(775,626473226597592426628607377565),(778,8191178622027722629265),(783,262463237855265752722788368388),(789,495452590168391742),(794,753743),(795,6308929565),(796,1769950938648330244),(797,135252279746741),(798,1787965337157812228),(799,986405427121201292),(800,1751958533056086060),(801,1823994134176776196),(802,3318039),(803,1842008532686258180),(804,115460868882579),(806,34088954470432),(807,3350805),(808,76171182140351088638034077),(810,3252503),(811,3691323409),(812,262470492037476332793191841836),(813,3350807),(815,3252517),(816,16912310325),(817,7584014365),(819,860284847150874779),(820,131957436039359),(822,3350823),(823,2751758353),(824,14352044320389790793794),(825,1783483730447679532),(826,14499618272979467206722),(827,1819512527466643500),(828,51682885550142),(829,1135044007711178792),(830,105016045478050),(831,14794766178158820032578),(833,1121528809709158545),(835,3252549),(836,3318085),(838,3318087),(839,1472713363241877508),(840,14942340130748496445506),(841,9224493560170953719986),(842,14610298737421724516418),(843,77380587629366377950445736),(844,131951194325124),(845,80273342496875),(846,1040435979809603719),(847,756685010740740136),(848,508963389520404559),(849,1121528812662087849),(850,1026900988382969956),(851,954843394345042004),(852,1134987379439861884),(853,1080956275317325832),(857,139102449369128),(858,71335183677961896652873934),(859,80273342496854),(860,9298113875237132746802),(861,139104865648760),(862,819735405523927094),(863,1035908187637710950),(864,9335137995816192155860),(865,8254840870),(866,138003474981060),(867,657604719426961424),(871,37783064411067312673112124),(876,68727664525357),(880,136904768684215),(881,990895282651799685),(885,74357719601440902302130351),(890,8389255239),(894,8389238854),(896,4169419054460850004009),(897,33854018585804027250196524),(898,67074370428967),(900,1040432681274720422),(901,34156065537238150966222877),(902,125358822826131),(903,100061329981488),(904,1121523864859746468),(907,1085494519158833261),(908,138551150108828),(909,2150158270771006118239627001348102),(910,139103523471460),(911,454900949786730537),(912,307042076661112988414421516332),(913,5704884256),(914,1117009268102832288),(915,68725181644832),(920,2150098844208105591415719610859524),(926,68725315878991),(932,8412544059460740776073),(942,1117012568181407864),(948,454914145604182048),(953,29140279623709),(955,486444291670286381),(956,6198664521646495924264),(957,2515281262856555335292242820087836),(958,623976187918795404922003226748),(959,68727664844845),(961,7969952807730374058131),(963,68727060865041),(965,1116972980930379896),(979,391858250309730311),(985,9335115471767988977758),(997,68727060865077),(999,29140078370836),(1003,56631157776466),(1004,56630687973455),(1005,1153058408100176040),(1007,8389378110),(1008,51682885672982),(1010,9150242665829321703544),(1011,4612194980716322660393),(1012,6308913214),(1013,56630687858696),(1014,56631157776406),(1015,68725785600032),(1017,1071984270166614182),(1018,67077793439806),(1020,6308683798),(1021,51682885394454),(1022,138003475005653),(1023,9445872506202152960213),(1024,34088551882774),(1025,105015374364819),(1026,1044962112981942327),(1027,846764701413171340),(1030,5839167558),(1032,101712879058984),(1033,8389484597),(1036,8188051511),(1037,136901547188405),(1038,104464141992078),(1040,74960190042182734035484774),(1041,6789194548878142374023),(1042,30240126828564),(1045,103366442524819),(1047,1153060607123431581),(1048,101710597357608),(1049,14496800904),(1050,1139529467276443805),(1051,101708449873960),(1053,1842001935952134150),(1057,9445872508949925167261),(1059,139100503318685),(1060,1153058409173917865),(1062,1153060607593504956),(1063,9335043388883439165585),(1064,116010826260646),(1066,62129319952446),(1068,32989040254996),(1069,8389042205),(1071,62126098292768),(1072,855771900667912334),(1073,8389361724),(1074,118759605141513),(1075,136903694672032),(1076,1121512867863625780),(1077,136901613240372),(1078,3691397158),(1079,454896551270432809),(1080,68727060865109),(1081,7010555477762052857992),(1082,109414158958734),(1084,2271904730338006202848682145497134),(1085,10805035056),(1086,56630687752233),(1090,1139514621721690274),(1091,130299711848496),(1092,990912327162527901),(1093,117112082825309),(1094,62126433837088),(1095,68725785624653),(1096,32989040255012),(1097,67627213692964),(1098,101167352160420),(1099,5839142982),(1100,9335174030109896540329),(1101,101167217918013),(1102,7382458423),(1103,34088551882790),(1104,1139514621251829917),(1106,999899184512630926),(1108,11207630901),(1110,454892702644117542),(1111,1035926876180766772),(1112,8389492828),(1113,3691421734),(1114,512560070679870683213390626860),(1115,68723033915412),(1116,68727060668448),(1117,62125158744072),(1118,7583875080),(1119,1153058409375506601),(1120,68727664943149),(1121,563017031214342189),(1124,7584071697),(1125,55531511914516),(1126,55531511914578),(1128,4501510013224797978668),(1129,124807321944247),(1130,846777897297813668),(1131,118759605215377),(1133,16912310364),(1135,753681),(1137,68725651431484),(1138,136904701575337),(1141,508962286787174438),(1142,101167217918125),(1143,7583997981),(1144,8117414157133615865989),(1145,55531042127892),(1146,9335097462319832473764),(1149,51681207705638),(1151,68725785665568),(1152,819740900330217526),(1155,118761551708253),(1157,47834460495901),(1158,68727664902197),(1159,752156666665181192),(1160,990895282853224595),(1161,999887088743768206),(1163,563000534983155732),(1164,72845455256526777146785932),(1165,1031445275444158597),(1166,11275067432),(1167,6174728224),(1168,117109935022227),(1169,115461003124883),(1170,117110270566547),(1171,1121531562716496053),(1174,1153058409308528856),(1175,9298019301845659697308),(1178,8389378077),(1180,954848891298889812),(1181,66498890031566697129222185),(1182,8389304380),(1183,130299712094256),(1185,136901949841586),(1188,60480052420678),(1189,8892267488468502978696),(1191,1121523316177813670),(1193,131957435981998),(1195,33551491928950896100589612),(1196,5132024103121443089841977275252868),(1197,7969822201691711471749),(1198,1044962119425245271),(1199,8389509214),(1201,68727060865084),(1202,9076870067985173766183),(1203,74357461319966529617059902),(1204,12818817118),(1206,1121523316177961144),(1207,62126970707985),(1209,1040432681274720431),(1212,846777897163235461),(1213,76472675441738631538278557),(1215,68725785714768),(1216,1080990368634101844),(1217,126458065109075),(1219,56630687973398),(1220,9076843046387410083975),(1221,1022420481855627428),(1222,124806919266468),(1223,43985028849681),(1227,125906363785349),(1228,135252212621487),(1229,7584145425),(1230,8523251547150365376687),(1231,7584071772),(1233,62129655570480),(1234,131951059410985),(1235,999900284628361376),(1236,8117414159882596360325),(1239,1837520330114523198),(1240,972894631594369157),(1241,8389509182),(1242,1130533264211607716),(1243,1135032458745126981),(1244,125355601207437),(1245,7583809553),(1246,828761849185247365),(1249,9445872506201682968733),(1250,14831829024),(1252,563012082606710825),(1253,6308716599),(1254,7047444454062500708488),(1256,564567155771016743521914978461),(1257,7583858696),(1258,56826302738913760392159300),(1261,745534),(1262,15053052129185043718210),(1266,76473745654667421699965096),(1268,47832917008403),(1269,382836208453361669),(1270,6107168797),(1271,6107602976),(1272,76472933903327293913432221),(1273,1080994217999442092),(1278,16107003945),(1279,3691388975),(1280,262474118076966323544475885574),(1282,62128111853600),(1285,68916889244808477129572509),(1286,8389484636),(1287,68725651243067),(1288,8187682863),(1289,8389304387),(1290,14905446623357140467741),(1293,37480832969660160073408558),(1295,463909248687333417),(1296,136903493566660),(1297,68725651152941),(1298,8389361723),(1304,55531578957860),(1308,770107),(1309,5167644701),(1310,12684083232),(1311,2292164849161604518157858751168516),(1312,8187928608),(1313,8389091360),(1314,5302173704),(1315,108312969494662),(1317,1026940575633997924),(1319,819740898182479925),(1321,14315123807345938309124),(1323,8187928638),(1324,74357830281905344559308966),(1325,1139547611097522360),(1326,9298140916629932490908),(1327,8154384208672582598789),(1328,8892262985418631422092),(1330,828762944334258270),(1331,2271899778577775274351287710793772),(1332,2271899778577775274351287710793789),(1335,3221610528),(1337,262471701406026817888745537580),(1338,68726255476821),(1339,76473265944715673285705885),(1340,56631627382820),(1341,1026939476592181380),(1342,26391030702085),(1344,68725785231389),(1346,8389607453),(1347,1824016129577287746),(1348,1783483732930953282),(1349,1153058410315030697),(1350,1135008823070654518),(1351,6308495377),(1353,1135007167897313334),(1354,828761845627920469),(1355,1139529467276009619),(1357,68722698330144),(1358,609136625549358428175966994566),(1359,8117490733720645378193),(1361,6789217068525882196125),(1363,8412548563055132721192),(1364,3154452512),(1365,130307430326404),(1366,56628540227631),(1369,13355319364),(1370,7674638256168252850309),(1373,62129655570512),(1374,68727060881502),(1375,9445872513900143747292),(1376,32039855016569794759639046),(1377,9076770962951963558023),(1378,563012082607030325),(1379,130298906689604),(1380,7584071712),(1382,9335174032860353593528),(1383,1049447026616762533),(1384,8892362075607160758441),(1385,8412544059460740776068),(1386,810740847498403892),(1387,120960977641668),(1388,56631157776422),(1389,55617339674526364237086783),(1390,828762945139564631),(1391,999920074428227738),(1392,1153058409979633848),(1393,136901480038575),(1395,6912925781),(1396,10219973647879052558402),(1397,9335174032860353700024),(1399,101165808361605),(1400,1121526065091354820),(1401,450660955346235410771977764998),(1403,77380587593326032367927453),(1404,136905171460325),(1405,1153058409308528824),(1406,136905774383158),(1408,9187509973085166886966),(1409,57128128270896396512624776),(1411,13826056335),(1412,14905478176593488027680),(1413,972878685924491397),(1414,32989308690452),(1415,549493036112338997),(1416,1121523316176904254),(1417,5839167517),(1418,4026982432),(1419,4026982429),(1420,3691421725),(1422,125906699329705),(1423,999912929481719953),(1424,30240126918697),(1425,29140413816852),(1426,563000536124137532),(1428,77380587593332631719485585),(1429,9335178530960543547549),(1430,34088417493021),(1431,136901815607474),(1432,67405252188283597323616392),(1433,4026982448),(1434,67),(1435,12349415569),(1436,118761551708365),(1437,68723637919776),(1438,1139546507760279709),(1440,68727060881463),(1441,9335137996365948010660),(1442,3691421718),(1443,633898146602645627224366383278),(1447,14966300727),(1448,68727664713788),(1449,120960776315027),(1451,463901001544704022),(1453,14496825353),(1455,1153058410315055285),(1456,1135039063399170237),(1459,68726725247029),(1460,116010826244260),(1461,1121532111465447605),(1462,72845344589573134576918664),(1463,62125964075037),(1464,1117020816129425449),(1465,4161241117),(1466,62126568210473),(1468,1107986675685179539),(1470,4026925073),(1471,1139547611097374889),(1472,2150165700526935801816025128837126),(1476,136904768659639),(1478,12684599388),(1479,9335174030110769184952),(1480,118759604944929),(1483,981901280825409620),(1484,1135000024628928636),(1485,9335174032860353331369),(1486,8523251547150365376678),(1487,11878760503),(1488,972865487220940880),(1489,262470492037476332793527459884),(1490,71335183677961894102401192),(1495,1040457421293019305),(1496,15089819494550180372486),(1497,68725181546556),(1498,117110136324243),(1499,2292162378722577750530310229311524),(1500,77380587633858430155210914),(1501,563017029805056045),(1502,136353670430880),(1503,43985162919943),(1504,563001636306985020),(1505,490917101146767368),(1506,563000534513369133),(1507,1139511872942538909),(1509,12349218952),(1510,5839167510),(1511,7584202800),(1512,2150158270771006118239079124811820),(1513,135802035544228),(1514,1035920279111114792),(1515,8389509207),(1517,68725315903508),(1518,117110136348819),(1519,12148088977),(1521,609138741206458775315741474950),(1522,1076487318427582624),(1524,1121528813870293176),(1525,56628540227625),(1526,29140413874205),(1527,1139547611097129129),(1529,1918587496001439842308),(1530,60480052568151),(1531,8117526710835718258758),(1536,1918587497101152796676),(1538,243207025469734916),(1539,8412706206641659936900),(1540,16107307089),(1541,68725785665616),(1543,62127776063527),(1544,2515298598550835422096582739853378),(1545,68727664771117),(1546,10256777048639016419346),(1547,1139511872942481555),(1549,262472003526792244406432153644),(1550,124809335447748),(1551,6308864032),(1552,8389361717),(1553,1121522215793647785),(1554,119311306784854),(1557,9482747966750479745108),(1558,1121528263174127700),(1559,252559716987521837668862312452),(1560,1135008822265348150),(1565,136903760986196),(1566,8781695141205239062694),(1568,1026913079789002789),(1569,138548129792081),(1571,2028404386586195586886435954900998),(1572,1080990361923018837),(1573,309519165997544756919495245870),(1574,7382687806),(1575,7969822190138114252836),(1578,1153060608667254963),(1579,1067474069577007261),(1580,67077793480783),(1582,5839142991),(1584,1000287592003346619396503273478),(1585,1031427681043259561),(1586,279807395833728110513388732462),(1587,14610298740171107565634),(1589,1819512527802261548),(1591,68727060881470),(1592,62128715710511),(1593,1130531065322324030),(1594,13826056329),(1595,454892702644117512),(1596,9076870068535266394247),(1598,8188125263),(1599,47833319546887),(1601,463901001410486280),(1602,56630687957060),(1605,6174728272),(1606,55531914371117),(1607,3136266277794537988117),(1608,891803995416363143),(1610,8191336262859966857351),(1613,7584145456),(1614,12282405028),(1615,56629546901545),(1617,1842030525804879918),(1618,56631157776446),(1619,14497021985),(1620,463926292661051433),(1621,7584055383),(1622,463922444504588329),(1623,68726725238869),(1625,50583374045252),(1627,6912958551),(1629,56631157776435),(1630,463926292795285545),(1631,118759604600924),(1632,1819512527667970077),(1633,29140078297108),(1634,277331515939669825596911108140),(1635,55528357437448),(1636,5167644680),(1637,901179),(1639,62129655382057),(1640,68726724976693),(1641,67077793103919),(1643,7010591510949131485192),(1644,68727060545581),(1645,990879889488969789),(1647,262474118076930293647676858374),(1648,222108462866476),(1649,855771900466569351),(1650,990910679572619397),(1652,118757793079431),(1654,391858252255666183),(1655,8388993063),(1656,68726255444053),(1659,1135026966690889852),(1661,981897982156013608),(1663,67623992074276),(1664,1819512527668027438),(1665,756690507694317608),(1666,563000534983155748),(1667,47834259185671),(1668,8187772975),(1669,10804756496),(1670,136353670430877),(1672,6494042131851214160008),(1673,62129655119919),(1674,1085469776657326242),(1676,6789217066326187851933),(1677,136353670430753),(1680,7584186409),(1681,8389378095),(1684,74357461319989076585472166),(1686,8560329690579155214505),(1687,127005875413167),(1688,5132024103121443089840328007811204),(1690,1031444175731146949),(1692,140754200207543),(1694,68725315903556),(1695,623994323909329235074583462020),(1698,68726255427637),(1699,108310284640316),(1700,4563738641),(1702,770065),(1703,138548129792094),(1706,101166412439685),(1707,1121523316176904247),(1708,100616656650376),(1709,1819512527600820256),(1712,7584202793),(1713,1121496924207546530),(1714,136349106503774),(1716,2150165702038093076343659325390877),(1717,74357793388417197140197542),(1719,77380144848956864553672879),(1720,828762948294164519),(1721,71335183677961894102442152),(1722,1139540462795194525),(1723,92368641335345),(1724,14942159959821339664388),(1726,56631157776439),(1728,14831984727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2649930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c67b80730ef9 0xaf423781110066 0x43406e8b9901a2 0x1c64dd87d28067) (w 0x345431784d7168d 0x1ca40ee80710aaa 0xeec66d832c80e3 0x1d4618831500e2)) (q (w 0x77423780850032 0x47406f87290106 0x1b7c5cc80d10586 0x37401986a900f6) (w 0x1122019c111021a 0xb0440d40718f9a 0x19bc36f4073879a 0x1d609c87431796))) (q (q (w 0xb6c0568bcb0dbd 0x1d63a18075051e 0x18c4bc829d0dbd 0x192203ac74300ea) (w 0x33dc35480df084e 0x1fc040807b03ba 0x20e037806d0e52 0x1eb443e8c5d0115)) (q (w 0x272c11987cd0b02 0x18a411e87d30946 0xc34251832b0fd2 0x3c407c881d15be) (w 0x21e03f82db0e52 0x1fc0438b9f0129 0x48c39482db05fe 0x48c1dd8101010f)))) (q (q (q (w 0x33dc1f083508113 0x19f440e408b8246 0x22404580e101f6 0x174c39480d1058a) (w 0x25c04a82910e86 0x57452f40898246 0x37c07081dd19ee 0x201c07d81010d52)) (q (w 0xca045c72905fe 0x27a04bc103020a 0xb6c07e83bb173e 0x5a0aec12301f6) (w 0x200444f80450166 0x11743cf8033061a 0x21640ae8cf70c7e 0x25c07d80fd05b6))) (q (q (w 0x344045875b058a 0x1ec040807f0246 0xab2019c2910ba6 0xbfc3ad8891062a) (w 0x1d0c06e80fb05b6 0xcc03180670d52 0x1ec03f81230e52 0x22e13689428067)) (q (w 0x21d204bcd570755 0x5764a9821f044a 0x233210fc7011a01 0x191c406836f07f2) (w 0x30c0628419028a 0xfe420a429d979a 0xf6c2b1889c855b 0x331c0b5816d0a06))))) (q (q (q (q (w 0xab4323805b034e 0x30c062836d06de 0x1ee4406829d179a 0x1d0c3c687cd012e) (w 0x25e3e183ab0a22 0xa7425d8b810355 0x101c58883dd0f72 0x2f3418a80c50186)) (q (w 0x1e343e6823d0956 0x1f4c3e183ab0e86 0x32b43a14097812e 0x2c4c37d4097812e) (w 0x25e2558096853b 0xeac04b80730edd 0x1b4025809480e7 0xc740cc804f049a))) (q (q (w 0x132446982ab15c6 0x13e15d85cf0b8e 0x27c52389890a55 0x35cc27189a70a86) (w 0xf0c1e085850772 0x13c2a583c506ce 0x13e15d8aef0b9e 0x1aa4136890f0555)) (q (w 0x2bbc068805700be 0x1b7c05d86fb024a 0x1ee44db8d4d086a 0x13a156c2bb0b9e) (w 0x9cc2158729024a 0x1dbc03982ad1a9e 0x10641d58743012e 0x1ee2027c29d0956)))) (q (q (q (w 0x144428b87c31952 0x1d0c1d58073009e 0x1f341a7812a809f 0x1d0c3dc84190f1a) (w 0xa760da87c28257 0xeac039812b0a1a 0xeaa039c04f0fa6 0x13c04b876f0ae6)) (q (w 0xad42f2404f80e6 0x13e038804e80e7 0x138c1e2815508d1 0x1c6264865115e2) (w 0x12a425284830385 0x46c2038ac90982 0x45c62182ae812f 0x45e37d8bdf0dbe))) (q (q (w 0x23b4167871903b9 0x109413486491056 0x2b422c84c08257 0x17c36f8c430476) (w 0x4ac08d87430d52 0x15c39486fb022e 0x1304664877a8257 0x1b7c621811d097e)) (q (w 0x1aa20aac78d0f9a 0x10ac0aa805f17ba 0x4ae09580e900ae 0x556031805f0d51) (w 0x25b407385c915a5 0x36c3c18b98855b 0x37452e42af857a 0xd46212864901ca)))))) (q (q (q (q (q (w 0xf4c22b80ef0aa1 0xe2c260808f1992 0x47411d80ad097e 0xd440aa86df1886) (w 0x1e343e680d300ae 0x23e15787430856 0x3be4d8803116d1 0x12fc22b848309a1)) (q (w 0x142432c42af8982 0xabc20283fd06a3 0xb7c2798a150626 0x1e343e6833305da) (w 0x1d0c11d86fb022a 0x48c36f811f022e 0x3bc095408f811e 0x1eb40478a8d01ae))) (q (q (w 0x8b41fb8350811f 0x28ec19882df055e 0x46c5b9817b142a 0xce019808881af) (w 0x1e410e83df1921 0x199c0ee8cf70d52 0x44416a80e101ba 0x1a403680830216)) (q (w 0x1b7c37d803300de 0x1f3418a84f301ae 0x33406787290f1a 0xaf43a187ad151a) (w 0x22604784530faa 0x33dc0b583e71921 0x3fc354848f11f6 0x3be2518107176a)))) (q (q (q (w 0x37c354821703b9 0x21c077881d01ba 0x1bc034806d0106 0x35c36f86fb0066) (w 0x1ca43c687cd09e6 0x1eb454680cd019e 0x114c3ea82bd0e86 0x2a3418a8089011e)) (q (w 0x20e09580d08067 0xcc3d68075023e 0x1eb46aa8082810f 0x310a041c11f0066) (w 0x285406882af0246 0x46c3a180750256 0x1e343e686fb022e 0x21a03ac0330f5a))) (q (q (w 0x68203ac0750106 0x20e03a876f0e52 0xdc42558adb1949 0x20c2e887c3010f) (w 0xcc03a876f0f5a 0x1d609185588067 0x10cc20d841d1581 0x13c3d640838872)) (q (w 0xce01980898f3e 0xe4c5d1865b1829 0x23e2d9841b083a 0x1e84204834f131d) (w 0x7fc1e48560819b 0x1514646825081af 0x41e2558d2281df 0x1bf42b788190e35))))) (q (q (q (q (w 0x108420f85ab06e2 0x4ae29a875a822f 0x8f42d383cd0eb2 0x7fe1b78a448343) (w 0x1b9a0afc24d02bd 0xe7c24d4195832a 0x2b543a642af872a 0x1b2c09185e285ab)) (q (w 0x1d1416a872b00ba 0x1d341e6829300ae 0xf345c4850085ab 0xd4616a874b0e9a) (w 0xe121afccbd0e99 0xd7c43584ab126a 0x145c288874f0ea2 0x15c1e6805d06a2))) (q (q (w 0x2e4425e43518e9a 0x181c2dd84ab120e 0xd4439588110a3a 0x1d2c3a680570ba6) (w 0x47c06d42d585aa 0xd7e17883a686a3 0x1d3439588e50c15 0x6521b0c2d50eae)) (q (w 0xd8402e86cb028e 0x15c16a8757080e 0x262454e4195879a 0x13f41e642d598ea) (w 0x172a1b0c86b0e9a 0x13f43a28385823e 0x1d2c3a686e7079a 0x1d3c3a683cd19e2)))) (q (q (q (w 0xe9c4b6820a874f 0x22f2105c74d06c2 0xe9c4b688af032a 0x32fa0cac74d06c2) (w 0x17942dd84ab120e 0x1d2c0ca87570a2e 0x1d341b083a70416 0x46c48f874c832b)) (q (w 0x6561e68195090a 0xdc42ce81df11a1 0x1d14435836f115e 0x12ac149880d06ca) (w 0x114c3a583cd0bd6 0x32ba0cac1950e9a 0x82e35883930a8e 0x24620f5c1eb04a1))) (q (q (w 0x1144128436180da 0x59c1c786f5064a 0x1d4c0d0877f0e06 0x41c5eb85eb0e8e) (w 0x6862558a390fbe 0x11c4240852d0a8d 0x1ac4192886304a2 0x1f7c08383db02ce)) (q (w 0x9d21b2c4ab1472 0x1d5c236853709d2 0xbbc4608c1304a2 0x47c0d0874f06ca) (w 0x1d6c2f589350dce 0x6743a685350956 0x6543ac87470ea6 0x25a415241a189d6))))))) (q (q (q (q (q (q (w 0xa4441b874d0956 0x4ac0d0872b0312 0x45a095c1950eb2 0x1fb456c8897008a) (w 0x1d1c0958751115e 0x1d6c3a684ab0ea6 0x257c0ca87590a6a 0x14d43ad874d0956)) (q (w 0x130208bc1950eb2 0x1214178812b8ab6 0x12ec1d785fe8343 0xb40d543658902) (w 0x150411a438f804e 0xe9e27e875a846b 0x2b621d5c5ab0be1 0x14d41d34297852e))) (q (q (w 0x1d6408b87450e9a 0xc4c6254117832a 0xc4e31b86ee832b 0xc540b986c30c49) (w 0x15ac4ed8c64874f 0x96443782dd179e 0x1dd411e8701062a 0x133421b43b99a42)) (q (w 0x18cc41785b50f22 0x2a411c80d10582 0xa6c60a80a10146 0x14e43d68581096e) (w 0xbdc2f989cb022a 0x19fc32986810656 0x8f43ba87a50cea 0x14f429c853b062a)))) (q (q (q (w 0x46c377811d0da6 0x11ac42f83b9022e 0x5ba050c31513b6 0x16c412f832b19a6) (w 0x46c1dc80a10b5a 0x8f43d2853910be 0x142c2a740a1862a 0x2cc3c9416f8992)) (q (w 0x13f43b142f78012 0x77410b86a48793 0x1c5440e80df01ba 0xf221e6c06d0242) (w 0x2ba1e4c715063a 0x7743528423059a 0x20403f807b1496 0x1b409087150212))) (q (q (w 0xb36078806900de 0xf9e17b84fd0f71 0x292c1f0805f0139 0x301c21184250686) (w 0x1fc085807f0e2a 0xc7433e82cb0642 0x1c5407880f9059a 0x1a4037806d0242)) (q (w 0x13404983f281e3 0x1541ef809c809b 0x894026c219009a 0x38400c8111043a) (w 0x3cc48880ff0d4a 0x3c4034806f0242 0x8641e6405580fe 0x2222049c07f00d2))))) (q (q (q (q (w 0x24c04e40f3891e 0x292c1f0807f00be 0x1bc09080f101e6 0x39c3db405580aa) (w 0x2494212876307ce 0x1a43d080550d4a 0x29ec21286a480ab 0x1edc22980d300be)) (q (w 0x1c5418e876307ce 0x77406f87a10212 0x1a4036871500aa 0x3c40798a4b0102) (w 0x1c9202ac06f0242 0xbac5e040938242 0x3d43dc8093022e 0x1a92049c7930f42))) (q (q (w 0x4241e680dd00be 0xdaa078c0690242 0x292c0ee86a508c6 0x20403f807b020a) (w 0x1a4037806d0e2a 0x4141e480f0820b 0x1e4c07a87b900da 0xb6202ac7a100aa)) (q (w 0x17e4071826f01f2 0x1ec52581dd0d4a 0x1b438a808100fe 0x44402a806900de) (w 0x132071c0550242 0xc740ee83bf043a 0x75c452404d8e2a 0x13638a831d009a)))) (q (q (q (w 0x13452580e10215 0x38c02a806f0242 0x244c352404d80da 0x1540348121009a) (w 0x109c16980ae809b 0x40c52581dd0d4a 0x134040807f00f6 0x1b4037806901c6)) (q (w 0xb0c59b404d8e2a 0x11b443187b880ab 0x3ec07e82db1142 0x134090871500fe) (w 0xf8452540e381ba 0x19f422e809b0776 0x42c38a80fb01fa 0x374026812101c6))) (q (q (w 0x1d8c04580928137 0x11745258495169e 0x1ee4040810d0946 0x374084807f1142) (w 0x48407e87150242 0x3ec04d80dd009a 0x136026812101ba 0x17ea049c4071815)) (q (w 0x12ac47f409b84c2 0x3c64ff821481c7 0x3e600480f50f35 0x42207ec3cf0981) (w 0x1962081c10d07de 0x1f4114410599a2 0x7a4140407d831a 0x1e8a084c2f304a2)))))) (q (q (q (q (q (w 0xbdc3d0410d8592 0x7a622984ec831b 0x168210ac2c312d9 0x1d8410cc50d0992) (w 0xf14080426f8ede 0x8546b0872c8597 0x24b4316876b1602 0x1a5a10ac45304de)) (q (w 0x854276426f8d82 0x14e02985a4842b 0x1d8410a82190edd 0x866151826e842b) (w 0x9be5548d011ab5 0x1434151cb890111 0xb4e2298090859b 0x2bec2c88d4709c1))) (q (q (w 0x1324286806b0576 0xb4c055811705d6 0xb3628686e1059a 0x2bea169c3c715e1) (w 0xb3616682bb0c62 0x2eba16cc3e30825 0x143415c81890b16 0x15f40b0895885ef)) (q (w 0xbdc2ce857f11ea 0x132403580ab0576 0x2e2410a82cd0a1a 0x8620b0c2150a1a) (w 0xb340b0862d17de 0x16b44864161842a 0x62415c82a4842b 0x8944a98d2c8433)))) (q (q (q (w 0x30f410c85150572 0x86628a82b90312 0x119c3af84490ec1 0x89628a85cd0ece) (w 0x3c3b742198432 0x864396876b1392 0x21ac3b081610ec6 0x13c4e4886a8573)) (q (w 0xae43af876101ea 0x1cb43b581610ec6 0x33c402742b98432 0x1d840b0876301ea) (w 0x25bc14a80da859b 0x10fc53d83471362 0x256c07b84f4852b 0x1ba4156828b0512))) (q (q (w 0x17244e4835f022e 0x1d84007876f052a 0x1cb40b0876308a6 0xb343af876b0432) (w 0x1e1c36440f78572 0xab617783da852b 0x1bba10ac21504f5 0x113a15cc6ed01ea)) (q (w 0x18ea166c93b08da 0xad615a82f78b9a 0xc8607a800f0f35 0x1f4c4a1830d066d) (w 0x58410c832101ee 0x95c175886e86d7 0x1ed419087d306d6 0x3dc15a81170e7e))))) (q (q (q (q (w 0xad63d481610432 0x1bba1b5c2bb01ed 0x45444682e9023e 0x30ec11e8143189e) (w 0x1b7a1ddc091001e 0x15c02e80db024a 0x36e229823d0356 0x272406d8b6f0df5)) (q (w 0x8641b583bb0286 0x3dc04882b502c2 0xeee09285ca81b7 0x1bc41dd80ad0da9) (w 0x3c3dc82eb028e 0x101c04880db0f42 0xad40b0821901ee 0x2bbc02680b881b7))) (q (q (w 0x2b436a81250ab2 0x242c3dc86f105d6 0x1bba026c7a101ea 0x90436980bb038e) (w 0x8f40d5805700ba 0x50c3f3808901ea 0xdac06d842b009a 0x1aca026c161056a)) (q (w 0xa5205cc735001e 0x3dc1af86e50776 0x1cdc15a80b90e86 0x36e10c8161009a) (w 0x1d0c06d8cf10e65 0x13439b87350172 0x45a026c21902c2 0x3dc1b5804d05ee)))) (q (q (q (w 0x10c420c8760809b 0x1d8c3af834f08fa 0xbac16640b982c2 0x2e40b0876308a6) (w 0x36c4358be881b7 0x1cb205cc0b9009a 0x1ba205cc0b9044a 0x7a420640db926a)) (q (w 0x2e605c876f009a 0x13405c82bb15c1 0x124424c8b9681ef 0x23441b78450828f) (w 0x71e15d863a82c3 0x18b405c85110545 0x2e2207bc04d01ee 0x13605c804d0a22))) (q (q (w 0x2e40268b510121 0x13607b82eb0bd6 0x13408b81c70171 0x96445b404d8b9a) (w 0x3d45ed804e8173 0x71e11380fa81ef 0xd0a0d0c5ed0341 0x7a606982fb00be)) (q (w 0x86623480811605 0x114c1608b690879 0x89e1608116844b 0x1e6a14ac7db022d) (w 0x119c3c842b588ce 0x13427e85150b9a 0x47402a86d0859b 0x239415a8c3b04a6)))))))) (q (q (q (q (q (q (q (w 0xb340e7879f14b6 0x73e16185150b9a 0x1122082c8c30209 0x94e0e7847d141a) (w 0x23343d084c902b5 0x1a0a0adc5fd0b02 0xb4a15ac04d1152 0x132469f80711a8e)) (q (w 0x1454466815b0f42 0x17f421582590d72 0x11f408b82eb009a 0x11f447140718f52) (w 0x1b4c15a812500e2 0x96417586b911be 0xb0c215804d022e 0x1b4a038c47d0bfa))) (q (q (w 0x94c0388bdf11be 0x5a038c1cf08fa 0x22cc13e815b808a 0x94e12c8315168a) (w 0x1ea44dd80550da5 0x296c0268055862a 0x1c404480f50586 0xa62038c1cf0856)) (q (w 0x56e12c829b02b6 0x2cd414d809b053d 0x73e6bb83308137 0x20ca15ac2eb0741) (w 0x1734035857505aa 0x1444038804d0522 0xb4e4ea8116859b 0xad217bc4230b05)))) (q (q (q (w 0xb44597435f862a 0x15dc0ee82670d26 0x2bec30384290c62 0x1c42e681650582) (w 0xe6457c850d0022 0xdae597811685a3 0xd9a1e4c4fd0099 0x164457884e305a2)) (q (w 0x543038afb02de 0x1c41608be3001a 0xa44264850d15f2 0x2bec31885cd009a) (w 0xf243d085fd0582 0x45c1af804c85a3 0x1c41e4873505a2 0x1c439a886f05a3))) (q (q (w 0xf36175804d04b2 0xa442e68be300d5 0x8a2035c071009a 0x15dc123807f139a) (w 0x2cbc4dc8af305fe 0x1ac2e3898d0e92 0x2a1409186ef00ea 0x30ec06685eb0da6)) (q (w 0xf3408b82c1124e 0x4414885cd0a22 0x1c439a82d10996 0x14e4690406b809a) (w 0x1c439a806b0f52 0x224c486406b85a2 0xf36635829a85a3 0x1e4a035c3c900d5))))) (q (q (q (q (w 0xf263d080f5001e 0x2f9408a8123039d 0x1c40268291062a 0x1e40fb88f4839f) (w 0x1e611589a50132 0x3403c887b17c9 0x14344a78a9d0096 0x1f4c39f87b50992)) (q (w 0xfc41f483e3039e 0x1c414885cd0aea 0xe54026831500d6 0xe561e487b8839f) (w 0x1ac03881cf15f2 0x1ac0388394839f 0xc546268790872b 0xf260268af90ac6))) (q (q (w 0xf2422989270a91 0x17342f0800d0032 0x73c038804d0522 0xf261ca850d0992) (w 0xf8e5d289e50a61 0x19a409b81d71929 0xf8c1608a5b0afa 0x11842ab8af10782)) (q (w 0x173425985e10112 0x13403580710522 0x2be428684c9039e 0x73e1e4842b072a) (w 0x108c0eb82710d25 0x10342fa8d310afa 0xe641cf804d0522 0x1eb2138c50d0992)))) (q (q (q (w 0x1ac4938271189a 0x5457c8563062a 0x132428685e1001a 0x1c40e7839f072a) (w 0x562e6804d0522 0x1e4198811502b9 0x153409b82d900a2 0x224359836715e2)) (q (w 0xb54006801508a6 0x1c414885cd0bc2 0xe7c026831500d6 0x143426481cf0732) (w 0x29ea006c39515f2 0x342c16682fb0b8a 0x1eb42558d4d0dbe 0x132c5f686fb0112))) (q (q (w 0x45c0a1804d04b2 0x1c43a1800d0066 0x10940aa401580d6 0x1b7c17d80d314f6) (w 0x1eb408f84ab1a9a 0x2dbc37d84cb0112 0xcc08b80150fa6 0x1c4035800d0e86)) (q (w 0x2f46bc821e802b 0x90443781ab016a 0x14659a82590286 0x1e6160830313a1) (w 0x31da09bc14304a5 0x217a0aec00d047a 0x1acc02681cf8236 0x57210fc01500e2)))))) (q (q (q (q (q (w 0x103407a879b16b6 0x21a406a4271823e 0x87c15c811f04e2 0x1acc20680f50f36) (w 0x2192138c071002a 0x4e418a81ab10f6 0x13408b82c1178e 0x14420687a9047a)) (q (w 0x1e4411e821f0572 0x1acc13887a50f52 0x1034006804d00e2 0x17241444051802a) (w 0xb6c49382c1088a 0xc541dc832b022e 0x3c39a87a9047a 0x173400a840d00a2))) (q (q (w 0x34265804d00e2 0x1acc0508d20802b 0xb0409b811680a3 0x30ec02887a914b6) (w 0x114c04486b3001a 0x134038806b002a 0x14dc26184d480a3 0x17dc2ba861700a6)) (q (w 0x228457b81dd028e 0x296c59480cf1296 0x101c6168c2b0a22 0x4414885cd07ea) (w 0x1ac2298089009a 0x11b464540a1801a 0x9c64a58af7043f 0x103c0a3884d172d)))) (q (q (q (w 0x296c42180cf04e2 0x3d40088c2d1856 0x9c603584530112 0xb6c13882a102b9) (w 0x30c3cb8b3510de 0x342c36880a1018a 0x2fb415c84ab1a9a 0x50c0268b4504b2)) (q (w 0x3d400680710d66 0x28603584530112 0x46c15c8d8100f1 0x296c190885f022a) (w 0x3d4050811710d2 0x34265804d00a2 0x5422980890d66 0x1d0a006c07100d6))) (q (q (w 0x13d45b440159a06 0x12944bf404d887a 0x1eb417e86ee80a3 0x1c62b58c4a80d7) (w 0x180203cc67114a5 0x9ea050c2f30802 0x9642eb886301da 0x204406a40ed85e2)) (q (w 0x9c60908aee82bb 0x12ea144c289022d 0x1cd2150c3d1095a 0x22c2160c7330166) (w 0x11f437e8b5114d2 0xb3625684a70bd6 0xb5647889110d3d 0x1de20f5c1eb19c1))))) (q (q (q (q (w 0x33fc48642d98166 0x19941bf42fd85d6 0xe0a190c67510f2 0x1b944978b730552) (w 0x249c5678443092a 0xa2c476889b0b76 0x114c40884791672 0x245a154c1170ba6)) (q (w 0x1b92195c2eb090a 0xcae229832b1066 0x33b21b3c4531065 0x121405882bf06f2) (w 0x2ce420b83670dca 0x1cbc02b832b0046 0x3439c83a90e76 0x121448f42bf88a6))) (q (q (w 0x110c1a387ea8657 0x1ce419586e5092a 0x1cd415f8453001a 0xd9e5a981e8857f) (w 0x1b9436484951672 0xafc08a811b023a 0x1d0c37f82a908a6 0xafe0068bd48553)) (q (w 0xaa615487330e6a 0x1cca1bcc1630075 0xbac48b42bf857e 0x9a61348116872b) (w 0xe6608a88110b5d 0x1d0c2368c21097a 0xe621cfc4a30ba6 0x137456943998ba6)))) (q (q (q (w 0x110c2dd85c90bca 0x136112804d087a 0x45c2e9881108a6 0xea615d8ac2844b) (w 0x81c6618bd104f5 0x1cbc1e4c32d0666 0x11c425e43e38e76 0x128c17583e307cf)) (q (w 0x2cea1f1c4a3183e 0x8434f83a90706 0xe4c195864f0182 0xf9c1f180a30fde) (w 0x128c39d872f089a 0xf2c2e485bb0856 0x1cd421e8417084a 0x4740f486c88043))) (q (q (w 0x109467d8021022a 0x894229843d0846 0xaa43a186ff073e 0x1b22010c735057e) (w 0x77c19982370c2a 0x1cbc1e5869119c2 0x120423886ff0e76 0x1ce465284850dca)) (q (w 0x114c17b41df801a 0xe0c0ef8cfb057f 0x1214372891d194a 0x3439c847d0e66) (w 0x1d0c01082a90e6a 0x77c175822483bf 0x1d0c23e873308da 0x339401b821883bf))))))) (q (q (q (q (q (q (w 0xbdc34f82d519f6 0x114c2a18ce90886 0x4741cc86c904e6 0x1ccc37281df022a) (w 0xaa4236847d090a 0x30840efc7430042 0x174c229815d0e86 0xa4c396415d822a)) (q (w 0x1b2434f80750576 0xde439b4219823a 0x11a46598cf1068e 0x1a4371809503e2) (w 0xabc2a1821900c6 0x84040815d0e66 0x4540ef87430e6a 0x474364811b0dca))) (q (q (w 0x43c33e809482bb 0x358c27e872c812b 0xd1c69e410f8dfe 0x1fc08781f50076) (w 0x18c03480fb012a 0x1b9407086c90dfe 0x200c057403b8e6a 0x1ec03f845f0d3e)) (q (w 0xec237810b15be 0x1b2408a86ff0e66 0x1b9467d80e1023a 0x57467d82bf0236) (w 0xaa43a1811b0dca 0x860ef83190042 0xee2b68a110b19 0x2563e680090f2d)))) (q (q (q (w 0x45a07dc151022d 0xa2c08b410b850e 0x5461468116821f 0x45a0aec28f022d) (w 0x55c08b41df857a 0x7c6158811682af 0x45a10cc2b3022d 0xa0c08b422584ca)) (q (w 0x99e133811684cb 0x45a141c2f9022d 0x58c08b415982b2 0xa1e13982c482c7) (w 0x45a0b2c27302c9 0xc0c08b4285850a 0xa3618081168517 0x45a147c8d5022d))) (q (q (w 0x165c08b42938c76 0xabe17f81168553 0x45a158c927022d 0x23b408b41f383e6) (w 0xaf649781168567 0x45a15fc885022d 0x263408b42c59316 0xbe6551811685ab)) (q (w 0x45a17fc9d1022d 0x2c7408b4301954e 0xc664de81168607 0x45a195c649022d) (w 0x141c08b4379912a 0xe7e5b581168733 0x45a1f1cbdf022d 0x20bc08b43e98e22))))) (q (q (q (q (w 0xfce4cc811687e3 0x45a1fbc997022d 0x211c08b43f9952a 0x1006697811687fb) (w 0x45a202cad1022d 0x318c08b440d9056 0x107e68c8116882f 0x45a213cbd3022d)) (q (w 0x212408b4429978e 0x10d626f81168863 0x45a21bcb3d022d 0x76c08b443f982e) (w 0x111644d811683b7 0x11a20c5c18b022d 0x9cc274444984e6 0x11462a78116889b))) (q (q (w 0x1942055c0ab022d 0xcc08b427384e6 0x115e5b481168067 0x45a22ccc9d022d) (w 0x5bc08b407380e6 0x11765af811682df 0x27a026c04d022d 0x343ca41178822)) (q (w 0x86c082445f8f3a 0x17ac29c8c59195e 0x25941c5410586aa 0x3d43d1421b8352) (w 0xa0c0a8446388be 0xf1c273428384ce 0xd742e482650882 0xab617082ac84cb)))) (q (q (q (w 0x1dda1e3c1490a5d 0x794128446983ca 0x79609d82f3034a 0x2f0a027c0f5009d) (w 0xecc047413b8276 0x151a237c4330872 0x2a1c0b34479876a 0x124611e8c9a82cf)) (q (w 0x5d453e825d06e5 0xc9c0f287cf08ee 0x9bc25b87df14e6 0x11c46848c7d0d22) (w 0x1e941288863076a 0x17ac17587350eea 0xd4c12e855c83cb 0x1c7c437828119c2))) (q (q (w 0x9d43d08c410a8a 0x14dc377811f089a 0x944367846d090a 0x1dd43d287a90c06) (w 0x1e8c5a885fd0e6a 0x9be17585eb03ca 0xc5c18884711895 0x4bc104825110c6)) (q (w 0x1962097c2eb047a 0x4bc13742759482 0x4be39a877503ca 0x796113842708b9) (w 0x111a137c7870da5 0xd0415443738a6e 0x1a0c36942a98732 0x22cc59d816b023a)))))) (q (q (q (q (q (w 0x1eac15487ab062a 0x56408742a98bfa 0x179461d847d1842 0xb0c15485b90b8e) (w 0xfe2154c7ab0a3a 0x119c3c88447824e 0x11363d5851d0586 0xaa41fcc3f90f41)) (q (w 0x1eac16185fd0c62 0x1e4418c80e688cf 0x16f42dd82c308ce 0x18c415487a1089a) (w 0x29ea18cc7ab0bfa 0x1ac3c8811f1616 0x16ec2ea8319024e 0x18c415487a1089a))) (q (q (w 0x1ae2fe87ab0586 0x1ea43c8851d117d 0x343d18b41024e 0x16ec1d842a98f56) (w 0x2a2c45f81e583ca 0x10c41fc4319984a 0x1ac15483190f22 0x2d9a035c7ab0586)) (q (w 0xc540ad42a988fa 0xfe612c827b0633 0xfe416d83730c2d 0x1e8c5cd85b70c5a) (w 0x10ac5c787a1001a 0xba1b9c7ab0586 0x237c26086d307ea 0x11fc08d839f057e)))) (q (q (q (w 0x22641b984370dde 0x1eac16187131736 0x1ac3d687ab00aa 0x15646b86d2805f) (w 0x1ea416185650816 0x343d187ad16fe 0xbc61d87910f56 0x1e42017c7ab00d6)) (q (w 0x1d843d586a3127a 0x1ea2035c2eb005e 0x308c3d0806b158a 0xdce3d5802f0ec2) (w 0x121437783bb04dd 0x1ea4438879106e6 0x1d8461187a100d6 0x1e8a035c7ab005e))) (q (q (w 0x2fbc3d4800d1336 0x1d843d5806b0f5a 0x1eac1618055005e 0x70409c827e80ab) (w 0x2e6c28e824f0f5a 0xba405d88ef0f52 0x19c6ac406b88fe 0x19c03586ef024a)) (q (w 0x1d842e780551876 0x1ae3d582c3005e 0xbc3b0811f1ab1 0x60445089108177) (w 0xd04065826d0556 0x11b423e87ad0176 0x30ec2e782c30e26 0xbc3b087ab00aa))))) (q (q (q (q (w 0x1b4c204811d0982 0x1c9c3d640bb80d6 0x1bbc47787a91736 0x1b4c08e84090176) (w 0xb0c02a8c3b00d6 0x1eac01787610b9e 0xbc3b085cf0526 0x179a017c7ab0586)) (q (w 0x18b428b8b8f184a 0x47c2bd86ee80ab 0x1cd409186d30476 0x1414113406b805e) (w 0x1b4c08f86ef0f56 0x2ee01787350246 0x32e3d580cd1875 0x341588acd0a3d))) (q (q (w 0x44c2e78760819b 0x8ec08a80cb019a 0x1eac05d806b0f5a 0xbc39a81230da6) (w 0x17411d87a118ee 0xbc39a81230da6 0x47c28286ee8197 0x48c369802f0e6a)) (q (w 0x5cc1478760819b 0x1cd40d586ab0272 0x343d1833305b6 0x15406687350476) (w 0x1cd43d5805d0196 0x48c3698115005e 0x1ae05d806b0f5a 0x2b343d08ca91875)))) (q (q (q (w 0x1cd400687a315d6 0x1eac2e782bb005e 0x2ec24887a88177 0xbc39a800d0f46) (w 0x9543b040bb8f56 0x1eac00687a30176 0x2eca05dc02f0e6a 0x11f41ca82eb085e)) (q (w 0x2ec09787ac8197 0xb6c58b40bb805e 0x44e09c810e819b 0x5ec063412f882a) (w 0x31e08d8b731552 0x2c5c3b08225025d 0x1e8414a879108fe 0x2ec1138055005e))) (q (q (w 0x1052097c7ab0c5a 0x10a417f813908da 0x2ec113806b0516 0x9be3d087ab005e) (w 0x11fc09782db05a5 0x1e841a7826f0dde 0xbc14a879100aa 0x89c3d487ad0c5a)) (q (w 0x13202ac7ab0176 0x11b423e87911876 0x1363d58227005e 0x2ec0268b8d06d5) (w 0x2fac3b0404d8f56 0x2ec0268257044a 0x1e8c017873500aa 0x1bba026c7ab001a))))))))) (q (q (q (q (q (q (q (q (w 0x15c35540558236 0x1cd40b9804d0b02 0xbc3b0800d0f46 0x89c03580d10f56) (w 0xa4a017c0bb0f56 0x89c017804d8b9e 0x227a017c7ab0176 0x2482035c20f0426)) (q (w 0x4be35b80bb84d2 0x84e0b180630b25 0x1adc03a866f0da5 0x574206813902c6) (w 0x9be05686d284af 0x8a408885790965 0xc340ee87a900fe 0x394115823d02d6))) (q (q (w 0x6ac0d38b73059e 0x15c37784250656 0x1564068812f0d6e 0x58c05686d30246) (w 0xb6c389813903ea 0x1d413740e584ae 0x218c3d641118d6e 0x76c220861308da)) (q (w 0x43c134811106c6 0xb6c07282d508ae 0x184c2af40e584ae 0x76c220840503fa) (w 0x43c132845706c6 0xafa088c15905aa 0x2df43d6822b1046 0x1b4c08f86ef0232)))) (q (q (q (w 0x44435b8b3701a2 0xc0c1cc82db0682 0x1c4c072873502b2 0x44616d825681cb) (w 0xb6c08883030e69 0x70428c87a88223 0x1b4a08cc22b047e 0xe641a0811907c6)) (q (w 0x444387411982b2 0x46608c815906f2 0x8e40d382690225 0x2c52089c0d100ae) (w 0x39468d41638222 0x3960b1802f0ba6 0x1c4c1598d710225 0x1d8405686d3044a))) (q (q (w 0x44408c873501ca 0x1cd405686d30246 0x322072c1110232 0x21b414f804704c2) (w 0x1c0c32a8173143e 0x11e2088c3150ce6 0x7142438cd10286 0x12f425481a08227)) (q (w 0x5639a80150dca 0x53a08cc4731ad1 0x35bc15f414f86ca 0x252422541638c22) (w 0x686254856706ee 0x46c39780150e85 0x3a43a184850dca 0x69e0f5832c802b))))) (q (q (q (q (w 0x1ce20b0c5eb02c1 0x1b9417c899d15ba 0xacc18e8009002a 0x20dc11286ff05b2) (w 0x5616c84fd0e5a 0x1cec43c82970641 0x11c403883650fbe 0x17ac48682eb10c6)) (q (w 0x2f5c0838a39002a 0x5820edc72f05b2 0x31f439e85b30142 0x2434238807103b6) (w 0xd9417588631472 0x24745eb85eb020e 0x5416c872f0e76 0x2865218274802b))) (q (q (w 0x2a7a0edc4a707cd 0x5439a41eb892a 0x542298740802b 0x177c28b800e83eb) (w 0x7d42e781ed0c5a 0x1d0400687390042 0x1ce20fac735002a 0xe0c48e800d10aa)) (q (w 0x7f600a874103ea 0x1cfc3168b2d0529 0x46c0fa838303fa 0x7d600a87410042) (w 0x1cd40fe82210e7d 0x840fa86e5092e 0x7b20fac0150e82 0x1ce401081f50c5a)))) (q (q (q (w 0x1cd400a8741001a 0x1ce2e78072802b 0x31c20f6c2dd1619 0x78444841f5862e) (w 0x7f61e7820a83c3 0x82e1a483ff070d 0xb02110c64d0659 0x843a04229802a)) (q (w 0x5600a86b30452 0x8644f80451001 0x71a114c5ad1789 0x71e24e83c50782) (w 0x107402180bd0d1d 0x82c21c89d306f6 0x2f620383490be2 0x3302041c01b0105))) (q (q (w 0x13a11fc33113fe 0x2b1c30d425789fa 0x337a130c5e90b52 0x8461742658042) (w 0x9d610188a484df 0x3a13fc30d0cf1 0x27cc30c400f80ce 0x1c1444f42958c2e)) (q (w 0xc5c60d42978636 0x31bc55e85891996 0xac62f588c10aca 0xf5a0b0cc1b02c1) (w 0xb061e8856f0962 0x2fca167c4170029 0xe341c380230086 0xb4e18a82088087)))))) (q (q (q (q (q (w 0x1d7a16cca930ebd 0x2cc3af42ff9202 0x71e0e381008607 0xc5e3af80b30ec1) (w 0xc8636880f50da5 0x1d82195c5d3005d 0x2c7a1a0c0e50432 0x2844537436b8246)) (q (w 0x1a441c981a7055a 0x17ac08e81d903b6 0x7060e08014834f 0x43a0acc1590029) (w 0xa84047426984d2 0x26045e7408f966a 0x34f402742a18f36 0xdce2e18288855b))) (q (q (w 0x2fda1c1c1b508bd 0x521c6c4b107a2 0x6d43b2406180c2 0x6f60de80148733) (w 0x1c7a168c14305a1 0xd3c120842d0a4a 0xf6438141298252 0xe7e1d784ee8483)) (q (w 0x7221d7c53f1575 0xc7466b40298052 0x8941bc82b30272 0x107c18441c9802a) (w 0x18c018842707e6 0x4410c811501a2 0x4419c81c88613 0x34402b811d0236)))) (q (q (q (w 0x6aa0e4c219022a 0x4bc00a8337064e 0x4be02b805f00ce 0x4bc36b8add0da5) (w 0xcc068811d0612 0x116409c811507fa 0x4411282f90802 0x2ef2097c2190392)) (q (w 0x4540978219009a 0x45605986b6809b 0x13b2097c36f0719 0x186a0e4c7610012) (w 0xd9c41a4309936a 0x13b40e4876d08a6 0x51a193c1250e0e 0x4419f4147892e))) (q (q (w 0x29040ed8a728673 0x1adc004878a83b7 0xd0c35483391442 0xe8c35484610022) (w 0xcfe008839d072e 0x118a04ac04f0129 0x49417d4367821a 0x38e071804e85f7)) (q (w 0xea20c5c18b07e1 0x149c662438d8b9e 0xe761758444872f 0x299a1d1c52910f1) (w 0x15b403843a98a4e 0xf0609280d480e3 0x342210ac2eb0429 0x4940f443d18bd6))))) (q (q (q (q (w 0x58e309816283d3 0x12160c3770581 0xb0c00a40058282 0x521bbc5e70587) (w 0x92400a43d78a3a 0x92e12580148493 0x520a9c1530029 0x146c00a40fb81f6)) (q (w 0xf8e28c801487b3 0x521f3c50f0029 0x93c00a43f38a26 0x9161228014849f) (w 0x52121c2430029 0x19400a406780ce 0x55e0ab801480cb 0x5215bc2b70029))) (q (q (w 0x6c400a41f183e2 0x6060c080148363 0x520c1c1830029 0x62400a4185830a) (w 0x6b60d680148313 0x520c3c1870029 0x6e400a41df83be 0x6de0db80148373)) (q (w 0x520dfc1bf0029 0x6740cb40158376 0x6660ce8198832f 0x5920b4c19d02d1) (w 0x6742914165833a 0xfe60ce851e8377 0x9420cec19d050d 0xbf209dc2f30276)))) (q (q (q (w 0x1892143c5370272 0x139217ec571069a 0xbac19f434d87c6 0x18f417286728803) (w 0x52401480a3090a 0x52644888590296 0x67a172c9870d6d 0x2944718405890a)) (q (w 0xcd40a482e4881b 0x22440a5840d0d36 0x131412c858f10b2 0x34120a4c33f0856) (w 0xa1c270414b9116 0xce434c83e3069a 0x1ada143c33f068a 0xd0c19c8441043e))) (q (q (w 0xb963638409043f 0x1af415b8add0d6d 0x17ac17e84010292 0x1a9419f86bf098a) (w 0x35c2504149850e 0x49410f83f5013e 0x93c033885b003e 0x1a640a483f305ca)) (q (w 0xcfc14385d30bfa 0x1e9c202401f8022 0xa042d9825d0056 0x50c437871f089e) (w 0x2d9a06bc42b067e 0x4e427385371116 0xd0c06b86a50296 0xd1419c801105d6))))))) (q (q (q (q (q (q (w 0x7e35b801f067e 0x35e11282190511 0xcfc00f86b706ae 0xcfc220846d171a) (w 0x7e19c80110686 0xbc405f8ae90085 0x23345d98145014a 0xd3c20a8a751196)) (q (w 0x1a9a021c35508fa 0x1ada00fc01f022a 0x49c03986bd04ae 0x1adc57386a6814b) (w 0x1e2c00686bf08a6 0x29435340bf803e 0xd0c19f83391442 0x2fc00f878b0022))) (q (q (w 0x1a9c67886b6814b 0xd0c19c833f1442 0x29428b86a50022 0x7e34c801f0f16) (w 0x13041e785ed0255 0x2fe1278116814b 0x4563e4800d0f75 0x12b425a803b0cb1)) (q (w 0x77201dc5eb0902 0x280208bc24b048a 0x532095c059041e 0x1904064865d0006) (w 0x340416e82e70c8a 0xa6c0bc827b04fa 0x51612c829902b6 0x1840d88b79003d)))) (q (q (q (w 0x7a0a4c2b700ca 0x4e00e80190026 0x59200cc1870549 0xd40b2401d83ee) (w 0x1d843f687648297 0xc342e38966829b 0x17440c482a50556 0x6c6030801e82f3)) (q (w 0x7de29f869108e9 0x83e24a835d0885 0x1724212838d003d 0xa1e0ab8458843f) (w 0x89c22e81e50bcd 0xa660ac83e883cb 0xec214dc15702b9 0x1ce0398459043e))) (q (q (w 0xf6414c42e587ee 0x7040cd81bc8533 0xaac13581be8337 0x92c0e0426b854a) (w 0xbf602d81a88497 0x87e10f891b07f1 0x1324285840f00a5 0xb4015882480a7)) (q (w 0xcd61718b0c805b 0x223219cc3b5072d 0x13410c8225073a 0x9ae13581bc8687) (w 0x12c0ee80fb0381 0x61452c404b8306 0xe40b2434587e6 0x12e02581b8869b))))) (q (q (q (q (w 0x1840dcc065003d 0xadc0a480d8869f 0x526136834e81b3 0x7c414680fb051d) (w 0x9b61868b0883e3 0x100a146c5d90725 0xb6c0e341e383c6 0x71e1a383c51766)) (q (w 0x91402581b90381 0x9a41f1841f0506 0x542025c15903be 0x77c07241b98b92) (w 0xd560408012851f 0x274c01280231049 0xe5c10a4023805a 0x3ec1254025866a))) (q (q (w 0x92e12281c0842b 0x104a19ac11b0a11 0x27c1f28201077a 0x101c51f409f80da) (w 0x43a100cb350046 0xd140ee835784ce 0x44264816f02b2 0x42e133810a868b)) (q (w 0x11fc31b80fd0385 0x6fa07eca05166a 0x6fe1f98245030a 0x1020e1c3c316c1) (w 0x49454f4041816a 0xb8c2f78b50848b 0xef634e801e8763 0x7740d281390505)))) (q (q (q (w 0x5420d2c16b043a 0x29f41d242839352 0x14840268330874b 0x11dc1d983968787) (w 0x9646a282a91766 0xe4430242a985d6 0x13021c8c47d1766 0x7f62ed84bd03fa)) (q (w 0x227c1d880410675 0x17f423e88db166a 0xece12c84768677 0x1ab41c8832903f9) (w 0x11f4512864107b6 0xb8c50741fd9426 0xcec10382a88723 0x11f451189eb0762))) (q (q (w 0x8b402181fc840f 0x288c2fe88db166a 0x7f2021c20708fa 0x7f623e8a23045a) (w 0x3302103c2331535 0x3404398417782ee 0xcee24680128553 0xbc449a84850149)) (q (w 0x1bc05f40a58236 0x2fe327868a80df 0x2db2178c1890549 0x28c0f343cf824a) (w 0xd5404e41e78c7a 0x4a1aac121079e 0x2db41aa83cf881e 0x221c30e4355849e)))))) (q (q (q (q (q (w 0x1b321f2c2db0652 0x18e2193c76f064e 0x56c3298439005a 0x96459a8021182a) (w 0x133c1bd402d8082 0x16d413e868d0b3e 0x2a4051866b0cda 0x22742b2820102fa)) (q (w 0x10660782590be6 0x158c02c823d0435 0x129c5448c110106 0x13ac31a84bb017a) (w 0x20e20384c90996 0x232427986210815 0x4ce0088132817b 0x116c1e982110cb1))) (q (q (w 0x9dc16e82e70716 0x10246a68723011a 0x2b4279866f00ba 0xc2202ec11d0476) (w 0x16fc1e282d70296 0x1052046c61b0202 0x8430f414b8286 0x5f659083150742)) (q (w 0xe5a108c0df0205 0x2f3a10dc47710de 0x183213bc56d045e 0x5041d4868906b6) (w 0x44c243886f0d5e 0x71412d8cd105c6 0x44e23884810bd6 0xd520a0c34f06a1)))) (q (q (q (w 0xf9c27141c58242 0x1d4138801e84fb 0xd4656487d085c7 0x16fc5a1834d09c1) (w 0x1d7a1a6c54d157e 0x2e243b143558122 0xd321bdc00d07f2 0x3521a6c62d0a2e)) (q (w 0xf4e16183c5823e 0x3442037c06700dd 0x11f43cd43e98486 0x11f43ca44018fa6) (w 0xfbc59844038f86 0x83460780f087df 0x123c00940f18636 0x29843ae420d892a))) (q (q (w 0x106c1a483a88637 0xea621984390bfe 0x22820eec01103b9 0x4415744058022) (w 0xafe00882be855f 0x2ee217cc01105f1 0x4453b440b8022 0xc76008831c881b)) (q (w 0x1852209c01112f5 0x4442744158022 0x7be00881ee882f 0x19f2096c0110259) (w 0x440af441b8022 0x7a600881e882bf 0x12a0b1c01102c5 0x4408b404b8022))))) (q (q (q (q (w 0x4600881a4822f 0x96405880b70015 0x1d4138878a8017 0x10140d781dc834b) (w 0x54c04f41af87d2 0xfa40d784050492 0xc544dd409f80d2 0x2a1c4ee83ae82a7)) (q (w 0xd7c3e141af894e 0x37c0ee42498eca 0xb5c01a844886bf 0x1a64139836309ce) (w 0x9f6264827c84e7 0x1e2c081807d06bd 0x103c0408361156a 0xfac583407d8aea))) (q (q (w 0xd3c068435f90ea 0xebe5608cb286c7 0x1a621f5c873082d 0xf7c1f08c910a86) (w 0x90c0c2809d0c12 0x1fc0918067013e 0x136c375409f882e 0x20742de85c718aa)) (q (w 0x374057800f0882 0x6940688563084a 0x1fc04f819d0c52 0x2c6437c8497082e) (w 0x26ec3e086dd0246 0xc5414884ab036a 0x1f443d587d50d76 0x2acc281409f8c66)))) (q (q (q (w 0xda41f18d7d0f82 0xfd42118441068e 0x7141df821d00d2 0xfac0eb83e91296) (w 0x93c20b806f00ce 0xa442558d4d0dba 0x1f5435d8497013e 0x1eac58c86f9023e)) (q (w 0x7340b281d4815f 0x125c20b8271001e 0x1f046b2811f01a2 0x1be4057887d033a) (w 0xa443d584ab1632 0x13f404f87d50d76 0xadc0bc409f8f56 0x6d43e084ab015f))) (q (q (w 0x34a425941658f56 0x10544f8881d08ca 0x1b741af818f00fe 0x315c08e831d0826) (w 0x12ac24b813306a2 0x6d43e085d10c66 0x63e3d587d1023e 0x19620d2c23d0785)) (q (w 0x15b40d28311111e 0x17ac461895f12fe 0x63c35d41a5880e 0x5941ee81a50faa) (w 0x1e243e886630df2 0x27c3b684ab0f92 0x52413541658f56 0x17441f981890556)))))))) (q (q (q (q (q (q (w 0xadc1184149856e 0x5243e08533061a 0x1db40b287ab0956 0x24941b1418f813e) (w 0x4f20ebc2b7023e 0x4f60ba85b30842 0x90e174811b0b0d 0x90a0c9c1931921)) (q (w 0x63c3d587c90f12 0xdb413f835e831f 0x18e03187e48487 0x1d72127c49703dd) (w 0x83203ecb6d00fa 0x934224826b893e 0x1f543ef830d00fa 0x7c034863f049e))) (q (q (w 0x59449280630326 0x1db412186dd0df2 0x63c6a68d0b013e 0x13a03ec7ab0956) (w 0x93e3d5879d127a 0x11241268b6d0635 0x1f4127424d8c7e 0x93e18f84f680fb)) (q (w 0x93213fc497082d 0x37c40e424d84d6 0x1e2c18e81dd00f6 0x9fc126806900da) (w 0x1e744928063049e 0x1f43e08371101a 0x12ac6a686dd1a16 0x5943d5809f0eda)))) (q (q (q (w 0x21ca03ec18f0df2 0x9fc031815f063e 0x47c48880ff01be 0x353436e86bb092e) (w 0x1f416d82eb0faa 0x12ac0b2818f0df2 0x18e04f876d0f56 0x218203ec40f095d)) (q (w 0x8d40fb409f80fe 0x101c25284a9199e 0x7120b2c2eb047a 0x6d4379418f80ce) (w 0x6d436b41c58dee 0x1bba0fbc6d30db6 0x2a040e2423590b6 0x936031800d046a))) (q (q (w 0x1f4a11ac2350f59 0x34255824d053a 0x1e5211ac23500c6 0x342298c2d036a) (w 0x48c6a681f6849b 0x18c006802f0956 0x2e2444680d884d7 0xd9c58c876515fa)) (q (w 0xbc031800d036a 0x302425f429d85d2 0x2c643b582bb0702 0x18c255824d053a) (w 0x340e2802f01ea 0x71408d802f00c6 0x8d4031800d005e 0x9ac01781c50236))))) (q (q (q (q (w 0x24207ac063001a 0x8bc68941c59a72 0x2a5c0a0422f8e42 0x343e182c308a6) (w 0x18c07a832b036a 0x8d608f88668283 0x172c0fb81530ec9 0x20d454b811f03d2)) (q (w 0x3d4031800d08a6 0x190c3e782a882a7 0x2f3c02d8569033e 0x8f40628c830186) (w 0x6d40a9405b966a 0x1dba0a9c0630656 0x1f0c22984f1046a 0xe143b741e9801a))) (q (q (w 0x13c07481e900b6 0x54c3e6800d0f86 0x18c19580f50282 0x47c12680d48283) (w 0xcac02780f50586 0xd9c1aa825500c6 0x13c00681410f3e 0x1b8206ac0630656)) (q (w 0x1daa0a0c00d043e 0x20d41e9814110fa 0x1f4c3cd8497185a 0x3d400680d50f7e) (w 0x356031832b009e 0x1da0a9c45307a5 0x14fc5b341e986e2 0x87e229806283ef)))) (q (q (q (w 0x7a620388b903d1 0x7a425b81f700ed 0x7a659a8371080e 0x7de07a815300c5) (w 0x16e12c805b16ad 0x101c03b853f199d 0x1d92126c9c906e2 0x3459a823502ca)) (q (w 0x333c187819482cb 0x1b5c1dd8765056a 0xf2c0b28d4d12fe 0xbdc203820f0026) (w 0x272459a800d0f5e 0x7c67486cc82cb 0x2d4c21e891b0282 0x9346a6899f08da))) (q (q (w 0x2cd4074805b06f6 0x87c40981651392 0x7dc03180d5005e 0x1daa0a0c0f50856) (w 0x1efc0fb887d046a 0x504616802f001a 0x50607a842b00c6 0x32a0b2ccf10f29)) (q (w 0x1e540b287af07b2 0x3540a08063001a 0x68433840cb805e 0x25fc24080490d0a) (w 0xdc459a81e9133e 0x2efc4c34049880e 0x12a41c980f71762 0x32cc3eb8349094a)))))) (q (q (q (q (q (w 0x204c024841908fa 0x35459a8371080e 0xf32024c0cb005e 0x1a4412c803d078e) (w 0xd4c1a5875f0d2a 0x1a8426980510122 0x504031840710e2 0x35440984c50a72)) (q (w 0xbc59a80cb0092 0xd2463380928093 0x6e683801b055a 0x248c18f819910a1) (w 0x9c403a801f0116 0x1b5c00d87650576 0x1e544c18395015a 0x5042fe80f50806))) (q (q (w 0x204c0178b3505d6 0x6e06a8063001a 0x3d4074805b06a9 0x35403188130282) (w 0x22ea02dc02f0036 0x12941d7803f008a 0x1f5c3ec8987016a 0x16c20c847d072a)) (q (w 0x6c06a8813005e 0x34624401b8092 0x50403187a90f36 0xc141a6401b8036) (w 0x18c31684971386 0x4a024c01b0a9a 0x2c64379405b8822 0x1e545c481530eca)))) (q (q (q (w 0x18c00d83d7001a 0x22e229837680eb 0x246031801b07ae 0x1dbc1e28b190df5) (w 0xf5c33d82a308a6 0x24e00d80630c5a 0x1ba205ac1fb005d 0x12ac49a80b502a6)) (q (w 0x244049802f00c6 0x6c1eb8b8900ea 0x7ec1aa409180c6 0x18c01780750122) (w 0x2466538a8080eb 0x1fb2049c5b3112d 0x301205ac02f0956 0x5d456c40cb8366))) (q (q (w 0x12ac44b84210196 0x2d4017837110fa 0x110c6728aaa816b 0x125c08f80d30ffe) (w 0x1d9458c86f30092 0x1d400d862d038a 0x126031800d08a6 0xaec04882350de5)) (q (w 0x3402482490f86 0x114c01784ab00ea 0x125c193404980c6 0x4f444b40918ede) (w 0x2445278ad9029a 0x21f41b88063001a 0x24601784ab1a9a 0x18b436f812310cd))))) (q (q (q (q (w 0x114c00d80911a72 0xbc2558d4d00c6 0x6c04980b48037 0xbc03a804906e2) (w 0x1e5443e83548037 0x18c00d8049801a 0x1da00dc02f00ea 0x49c0274063896a)) (q (w 0x3c200dc02f0036 0x2af2035c25900d6 0x12b43114075835e 0x12dc0d240778ad6) (w 0x1dc59a82eb10c6 0x4343e140778bd6 0x1bec00486ee8123 0x2d611786588127))) (q (q (w 0x2572065c5ab11e5 0x151412840d58312 0x33bc0d440f185e6 0x2f5a07ac5eb1422) (w 0x7243b7410d8a52 0x2a1c26c8690827b 0x50608d8a3b13da 0x53617381e11665)) (q (w 0xba40a08ce10659 0xc6401441538236 0x3b405c88910042 0x2e61758315168a) (w 0x261c47183ad00c5 0x6c05983710fda 0x18e0318cba82cb 0x2cc1b8891704f6)))) (q (q (q (w 0x18c68241758036 0x2cc1b88029188e 0x5940ba80a30036 0x2c941c34195966a) (w 0x19020ccc3ff0902 0x30402c864b01ea 0x1c7c12e802b033e 0x50c24382790502)) (q (w 0x3d618883388057 0xe420d2c4930675 0xed40b041138226 0x94443183d10622) (w 0x9bc44f41af8d9e 0xc5413288b28367 0xc8c49f87b2838b 0x1e920f0c62905b6))) (q (w 0xec45841e9812a 0x26cc3ef89db00e2 0x7de240848a8077 0x92107c2291775) (w 0x2c59140258212 0xc540108259166a 0x17 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150150837085366486082543937691666),(3,5839118368),(4,139102516093015),(5,47282691416093),(6,2040039),(7,9335079439119793856599),(8,57732554318747352101683241),(9,14631420108),(10,8560081975006121230376),(11,25995041347460474903633926),(12,855785096552177704),(13,983093),(14,743171462944694313),(15,9798992004),(16,34088551882759),(17,62126098391045),(18,37783064384031420385181716),(20,3099219652964123844614),(21,2535563674273263572130572544581660),(22,3394588265863916740661),(23,983126),(25,16912449588),(29,37783101304535668614447148),(30,14647106643980540108804),(32,153821920672004778103026411600383089762310),(33,4612190468318588969001),(36,1121512861286957097),(37,1085493414814187560),(38,12281348129),(39,8322211925),(40,68725584355408),(41,42540285934638844789093680070411075729),(42,10469687329),(45,1085487370991157393),(46,3911092585882192257041),(48,9195020328),(49,17614360279955430030523018204034908211),(50,9195003944),(51,9731907624),(53,508950742049398831),(55,8892253969423082332200),(56,37783101327077308130410554),(57,9187451443337139093556),(58,123325376026403963499503682),(59,55312968442352747696955425),(60,2150183033198864486649485104529412),(62,596749668373782659737821872273),(65,2743306118377968271489691981981057643264253993),(67,101167351521367),(68,16913170556),(69,1153058409375506472),(70,42041622582407463009852172295339417641),(71,2535563671553254377580437245976620),(72,126452159684710),(73,959352490859372572),(74,68177841971287),(75,4169441590052045381661),(77,32038821863774984626946052),(79,7010550965915886968977),(80,2535603289865899411811281297309728),(82,8389148701),(85,15503646772),(86,4026867729),(87,1040432125545472040),(89,8120885333),(90,168798831488408973013181688268786531401769),(92,68725248548917),(93,117108525654068),(94,7583637521),(95,2662677),(99,262470492037476332793326018589),(101,67626743799828),(102,12684025885),(106,1044962119424598056),(107,12617965620),(108,9076847541737814753320),(109,819740902477774902),(113,5839167520),(114,125906430115892),(115,1121521665836728452),(117,8389492827),(118,68723168157725),(119,68726255534125),(120,68726255165485),(121,986405429000274077),(122,33853944789828779830001708),(123,5839167508),(124,1139542655241158743),(125,95118829191208),(126,34156065519227600009166877),(129,113812205469850),(130,37783101304554911611502645),(131,8389320751),(133,846779546632224820),(134,8389484631),(135,101167016476724),(136,18611443550924110667646004311422763049),(137,37783064311968329191825449),(138,8053940326),(139,132503634845736),(140,262471398731796003369947332637),(147,8389304373),(148,9445872431976057053225),(149,2251609940123412383380589655678985),(150,70126220924321225518915721),(151,990909024399188047),(152,68727060529207),(153,77380587570814084632207517),(154,62129789444141),(155,3726629659190218891305),(157,562979093499682824),(158,100063880618038),(160,222658218704925),(162,17614360279953314336452625570325708840),(163,1139532215585316948),(164,132506654793768),(165,454914145603985449),(166,3691421741),(167,37783433291898995071270973),(168,103366039732276),(169,477417847942119453),(170,1134987380178100348),(171,90718635196456),(172,125905154768936),(173,3173222820734921252885),(174,103366442385460),(175,132503634845841),(176,170159794863455341471087009794985908617260),(177,626470506219318860588716105780),(178,2535563674878316899352583676010518),(179,8214685406528086288923702864478240),(180,1026915284114505769),(183,1085494519158644788),(186,20771337624603172039541404769156767764),(187,122105418954725473485463581),(188,8523224524996871905320),(189,24741763350557),(190,32038969437732522105651204),(191,4026925103),(192,100617059360808),(193,96218475716648),(194,127005338427432),(195,100616522227752),(196,127005875298344),(197,76473745650163271846830132),(198,139103522725988),(199,1085487367500996648),(200,6308888605),(201,8523287575395078045831),(202,1393940871747577326370186533629833894187728902),(203,1035927981531652137),(204,68724644692028),(205,574473698252265853157117050920),(206,1116994424627699753),(207,3099179116718851145732),(208,62129319895119),(209,68727060783191),(210,139103053717710),(211,563008232772616209),(214,101716034101288),(215,309518863655463436963275046956),(216,80273543823400),(217,2068969206398035638029838276771844),(218,7584145495),(219,6789194543930004275240),(220,116011094540340),(221,1117024664621449257),(222,8560118003803140194344),(223,8892371076208741384232),(224,8560118009300698333224),(225,1135039063399112893),(226,262474118076970830992528212008),(227,76170148942505988915699797),(228,139100435718198),(229,307041168527758110209454997532),(231,62126098292765),(232,7584071709),(233,8389238816),(234,1139543212379906212),(235,117110270566440),(236,68724644380689),(237,2535603289866046985763870973722656),(238,12483674284),(239,12415565864),(240,9335043355344844341309),(241,62127776178221),(242,1153058408301764660),(243,65968862002038673569294988111352217604),(244,8322490475),(245,7859236316688711655569),(246,3959857172),(247,76473450461721295787892881),(248,1139511322648936488),(249,9445872477611964604468),(250,7584071727),(251,15053106172380773466178),(252,8486321980721460846646),(253,6912925751),(254,37783064411066214436446249),(255,5839118344),(256,279805278516276676052308344838),(259,68722496970784),(260,563006032944021557),(261,5704884294),(262,121510330744989),(263,68725651185709),(264,932349589020999837),(265,8449568138800999211060),(266,72846340749789057327202344),(267,7010550965915081572487),(268,12416639028),(269,20771459333908819869865572055300554793),(272,4161118240),(274,12282388532),(275,16711622708),(280,7010591510953292709975),(284,80274080735318),(287,122105418770077888763133981),(288,33854018585813373099032620),(289,109412145152087),(290,990904630581108881),(293,72846340749790158718566440),(295,8892154898477818716296),(296,8389492796),(297,387356300889464868),(298,56628540252201),(299,5839167543),(304,9335043396577402855492),(305,68916889271831725234978973),(307,12550823988),(308,101166076813364),(310,14905829461215666413600),(313,343044507341410933280037349913472435011637),(314,999899183572959279),(315,7583686697),(318,1062976521021718568),(319,1139527815391322257),(321,66497856856305024539598900),(322,103916265316404),(323,100614239846440),(324,103366442500148),(325,139100905775156),(326,279806488733480985624857493553),(327,125899853168680),(329,135252279746612),(330,77380587633869427754631340),(331,67073900716079),(332,1121522215591247912),(333,846777893941313576),(336,1080990368633880624),(338,104465954168998),(339,609123930094064865856539369559),(343,103915527053364),(344,4612194983466309967938),(345,101167016550452),(347,12416639016),(348,139102449270812),(350,9298019301845458190388),(351,139100905914420),(352,68726389661775),(353,16711622696),(354,1022420481855488052),(355,33539064520726),(356,1139537157682937943),(357,8117522263867718369437),(358,309518863655454434163341967426),(359,1031427681042202664),(360,563009333827641385),(361,563006032943964213),(362,124806919127092),(363,69219342092158518741434525),(364,1135023666544484406),(369,101165607043217),(370,9187509991783576035380),(376,1040435979876753448),(378,68727664451613),(380,828760199649271860),(381,118757793079429),(382,26391030841349),(383,954863187030417462),(384,8412548518521824772136),(385,954863184681558070),(387,1116971880478916640),(388,76473265985273360310304932),(393,85768215904341),(395,116560447348790),(398,12819292332),(400,139102449172496),(405,2039894),(407,3911101593080641617949),(410,6107619357),(411,8389320766),(414,118759604060176),(415,80273342496892),(416,125899853185076),(417,824227458869264425),(418,74357830277400642600730664),(423,9799016488),(426,136903425425462),(427,102816686571572),(428,454917444138770437),(429,11953940565911115702276),(431,13356220576),(432,72845455256526777952116878),(434,68727664787533),(435,139103657689190),(437,122059683774609),(441,138001327259700),(444,101167352021044),(447,10847149437785720930344),(448,14497022097),(449,954829099284226132),(452,11953940565910712549380),(454,1121515066753433735),(455,37936372719621),(457,15053020595190753755202),(459,33853944789819433645621292),(460,1035927977437356086),(461,463926290983280672),(462,101167016157245),(463,37480722248666069948809260),(464,279256165937225769),(465,277332120254960645426268094510),(466,414377898183827461),(467,60480052191273),(468,20771662165439751357913012604575776788),(469,8255086669),(472,68725181472821),(473,562980193548214313),(475,1112493574183149725),(476,4169419071503414501417),(478,8523251546600273756292),(480,118759605117073),(484,2150158270771006118242927549612052),(487,1085487370991141009),(488,8389099567),(491,136905372803112),(493,1842030525603495980),(497,132506789388328),(498,77380587498691610012000289),(499,128108608659496),(502,9334710100518767632471),(503,8228180198765087563912),(504,1153060607123234868),(505,132506789404712),(507,125906363392052),(508,1080992019110461481),(509,51682885427219),(510,139100503121972),(512,1135039061720694877),(514,139100905914525),(517,9445872513898734149806),(518,9335115471767049961629),(522,999899734134202513),(523,1139531663682019473),(525,12819341489),(531,135802035404852),(532,1139511871801630772),(538,1139527816062410804),(543,1139511871331786804),(547,101163459190869),(552,8892375604550803234868),(556,12282265652),(559,116556286443604),(560,1139530566720929996),(564,55531914272813),(565,7583948862),(567,18112881605794428115308804302784790548),(580,1085497268072390852),(584,7584145449),(611,8389492795),(633,4161085457),(634,990910679572848773),(636,8389378103),(637,5704687645),(638,8389320759),(639,2619671861042086060036),(641,1071984270166769830),(718,127005942538412),(719,224307217989731),(721,596759036774116903571264618583),(750,68727060865116),(775,626473226597592426628607377565),(789,495452590168391742),(794,753743),(796,1769950938648330244),(799,986405427121201292),(802,3318039),(803,1842008532686258180),(811,3691323409),(812,262470492037476332793191841836),(815,3252517),(816,16912310325),(822,3350823),(823,2751758353),(825,1783483730447679532),(827,1819512527466643500),(835,3252549),(842,14610298737421724516418),(858,71335183677961896652873934),(864,9335137995816192155860),(866,138003474981060),(871,37783064411067312673112124),(876,68727664525357),(880,136904768684215),(897,33854018585804027250196524),(900,1040432681274720422),(901,34156065537238150966222877),(902,125358822826131),(907,1085494519158833261),(910,139103523471460),(911,454900949786730537),(912,307042076661112988414421516332),(926,68725315878991),(942,1117012568181407864),(948,454914145604182048),(953,29140279623709),(959,68727664844845),(979,391858250309730311),(997,68727060865077),(1007,8389378110),(1008,51682885672982),(1012,6308913214),(1017,1071984270166614182),(1018,67077793439806),(1020,6308683798),(1021,51682885394454),(1022,138003475005653),(1024,34088551882774),(1026,1044962112981942327),(1030,5839167558),(1033,8389484597),(1036,8188051511),(1038,104464141992078),(1040,74960190042182734035484774),(1042,30240126828564),(1048,101710597357608),(1050,1139529467276443805),(1051,101708449873960),(1053,1842001935952134150),(1068,32989040254996),(1069,8389042205),(1073,8389361724),(1076,1121512867863625780),(1077,136901613240372),(1078,3691397158),(1079,454896551270432809),(1086,56630687752233),(1094,62126433837088),(1099,5839142982),(1102,7382458423),(1106,999899184512630926),(1110,454892702644117542),(1112,8389492828),(1113,3691421734),(1114,512560070679870683213390626860),(1124,7584071697),(1135,753681),(1141,508962286787174438),(1145,55531042127892),(1149,51681207705638),(1158,68727664902197),(1160,990895282853224595),(1170,117110270566547),(1178,8389378077),(1180,954848891298889812),(1189,8892267488468502978696),(1195,33551491928950896100589612),(1198,1044962119425245271),(1201,68727060865084),(1209,1040432681274720431),(1216,1080990368634101844),(1223,43985028849681),(1233,62129655570480),(1239,1837520330114523198),(1241,8389509182),(1245,7583809553),(1249,9445872506201682968733),(1250,14831829024),(1253,6308716599),(1261,745534),(1268,47832917008403),(1270,6107168797),(1271,6107602976),(1278,16107003945),(1285,68916889244808477129572509),(1290,14905446623357140467741),(1293,37480832969660160073408558),(1304,55531578957860),(1308,770107),(1309,5167644701),(1310,12684083232),(1315,108312969494662),(1323,8187928638),(1330,828762944334258270),(1340,56631627382820),(1342,26391030702085),(1346,8389607453),(1347,1824016129577287746),(1351,6308495377),(1364,3154452512),(1365,130307430326404),(1366,56628540227631),(1387,120960977641668),(1390,828762945139564631),(1395,6912925781),(1415,549493036112338997),(1419,4026982429),(1420,3691421725),(1424,30240126918697),(1429,9335178530960543547549),(1433,4026982448),(1434,67),(1441,9335137996365948010660),(1442,3691421718),(1463,62125964075037),(1464,1117020816129425449),(1465,4161241117),(1466,62126568210473),(1479,9335174030110769184952),(1486,8523251547150365376678),(1488,972865487220940880),(1499,2292162378722577750530310229311524),(1509,12349218952),(1511,7584202800),(1515,8389509207),(1522,1076487318427582624),(1530,60480052568151),(1536,1918587497101152796676),(1544,2515298598550835422096582739853378),(1545,68727664771117),(1550,124809335447748),(1558,1121528263174127700),(1573,309519165997544756919495245870),(1574,7382687806),(1580,67077793480783),(1584,1000287592003346619396503273478),(1593,1130531065322324030),(1595,454892702644117512),(1596,9076870068535266394247),(1599,47833319546887),(1602,56630687957060),(1607,3136266277794537988117),(1608,891803995416363143),(1615,56629546901545),(1617,1842030525804879918),(1618,56631157776446),(1620,463926292661051433),(1621,7584055383),(1627,6912958551),(1632,1819512527667970077),(1635,55528357437448),(1637,901179),(1639,62129655382057),(1644,68727060545581),(1649,855771900466569351),(1664,1819512527668027438),(1669,10804756496),(1670,136353670430877),(1690,1031444175731146949),(1700,4563738641),(1702,770065),(1717,74357793388417197140197542),(1722,1139540462795194525),(1726,56631157776439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2649930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d8418682b705e1 0x1e8c59a82d30412 0x46c13687a88213 0x1bbc0a482a50282) (w 0x1d8415b818903ae 0x138a10fc7a5166a 0x14dc0688503035a 0x9442b180670486)) (q (w 0x216c5eb86cd1a16 0x35409e8d4d05d6 0x87c26483e70956 0x1f2c0d740d58036) (w 0x1d8c09e82eb01e2 0x2cd406a84ab015e 0x87c00484eb0cc2 0xa413d40d58036))) (q (q (w 0x9fc369402984f2 0x1eb4078c01b0126 0x80c1028331023a 0x1e9401482dd038a) (w 0x2c640a6886d0042 0x96421584eb1002 0x2cd410480d5062a 0x6b606a831509d6)) (q (w 0x23ec1f982010fa5 0x12ac40280c3018a 0x6b40048b4509fa 0x35400d84eb062a) (w 0x96406280288187 0x13ac27e8108818b 0xa5c06587a081ab 0x7b409c81c503aa)))) (q (q (q (w 0x843c8801704a6 0x7a418a814d100a 0x13ac1f980d50112 0x6ca00bc01b0186) (w 0x12ac4f4802303ea 0xc5400d8b3501f2 0x11ec03586588197 0xb4203846b0082)) (q (w 0x276c06587910f52 0x5345a2886d0042 0x35404481e9062a 0x13ac12c8b35002e) (w 0x1d7a00bc01b0186 0x30c00b80af024e 0x10627581090956 0x36446f81230641))) (q (q (w 0x171c2058d6b08da 0xaac0e686330b86 0x17442ce8149054a 0x22409e82b70312) (w 0x5c2e984550082 0x1f8200bc01b0186 0x203425580f7191e 0x2940eb86f28083)) (q (w 0x1ae00b8b350eca 0xfc1c480bf0181 0x83a000c0a30002 0x40ca802900c6) (w 0xdc40b2819902ea 0x32dc32c4001966a 0x28e400082c10a8a 0x13f4175806b121a))))) (q (q (q (q (w 0xbd4330810706ca 0x242158b350956 0x4f2000c5eb0036 0x4031c09103f6) (w 0x21a035c01b002e 0x24403580af856e 0x600d80170002 0xcb443184b70fbd)) (q (w 0x1bba035c31505d6 0x1d8459a80a503ae 0x5205fc00100d6 0x186459581170b2a) (w 0x4e42da85e90c1e 0x209406f84cb098a 0x2a407f834f03ce 0x47c48880030146))) (q (q (w 0x5c3d18b350192 0xc540108b4504b2 0x1eb424b88b302d6 0x191432f8001017e) (w 0xb6c16e8d010ce6 0x2d1401080930052 0x10ac18a800b029a 0x96455680bf0f4a)) (q (w 0x6c00b80010f46 0x1b4c0338bca8007 0x46c0a98773046e 0x1e9459a81d70dde) (w 0x2fc001813d056e 0x312000c01b0002 0x2cc5a280ed05d6 0x6c00083170007)))) (q (q (q (w 0x2c031801a8017 0x1043ca400b802e 0xa44000801715ba 0x2a00ac00b056e) (w 0x5400b8091015e 0x49c3c8400b8036 0x1060058001002b 0x255c54389af0c55)) (q (w 0x7b4630847b1946 0x56c0a2802d10b2 0x1e943c88b3513b6 0x1e8c12c8aad029a) (w 0x400583150042 0x343415c4017802e 0x2c3c885d309f6 0x4f415b80010112))) (q (q (w 0x600d8041002e 0x2cd408d817b02a5 0x8b40bf400b8002 0x7fc38140178002) (w 0x8e2010c7ad189a 0x2424b86d31222 0x8c01e40418036 0x15c02087ad0042)) (q (w 0xb6c16e80d10ce6 0x24c0b880291a16 0x22cc5a283150cae 0x2c8412a8b19029a) (w 0x7a42158001166a 0x4f40ce801b04b2 0x8600d80010ba6 0x20ec0fb402380d6)))))) (q (q (q (q (q (w 0x1fec44b873d008e 0x1c410d85b304ba 0x9441b2831108e2 0xcdc5eb84ab10c6) (w 0x459a81070bd6 0x1e9c0cf402985d6 0xa042d9825d06a6 0x40a1886f0e3e)) (q (w 0x8c0148760807b 0x752010c0211026 0x95412983670272 0x8e04487910002) (w 0x1ea401181370319 0x6c18b80010f22 0x225a011c0210112 0x18a43f4870307aa))) (q (q (w 0x53412a83151396 0x459080230956 0x8e00d8021062e 0x6c01083170172) (w 0x8418b80230006 0x11ec05a40038036 0x276c235802d05ba 0x53418a83b90742)) (q (w 0xc18b8001166a 0x6c01087910f4a 0x14fc0478b0e8047 0xf6c45880750b3e) (w 0x11f41d881050cee 0x2c8401183b30bd6 0x459a87a50f22 0x6c0108003062e)))) (q (q (q (w 0x5f453e88248047 0x272c1fd8005047a 0x2cc3cb8b210956 0xc5c0008b350046) (w 0xe001801b0042 0x166c36980410139 0xcfc6a480850b32 0xdc1a38d351686)) (q (w 0x35d408083090b7e 0x153400089c31656 0xc49287ad092e 0x8e41274005823e) (w 0xb6c20280ad0da6 0x72010c11f0002 0x40400286c5006e 0x249408f80211656))) (q (q (w 0x15340008003092e 0x1bba002c7910f5a 0x163d280050016 0x1b4c0788041049d) (w 0x249408f80210cde 0x24c00087ad0006 0x1e94005401d8036 0x6340a1801d0017)) (q (w 0x1eb400d8001000a 0x1bba002c7a90f22 0x14dc099401d96de 0x333c31980910047) (w 0x160400185d30922 0x101c24b801b0002 0x1e44000801d0f5a 0x2cd402e4005800a))))) (q (q (q (q (w 0x234000401d8002 0x47c2a6842b005b 0x8418e809e806f 0x8608f8305080a) (w 0x40c06e823901a5 0x2042078361063a 0x35d401b849908c2 0x7419084550042)) (q (w 0x10ac3d285d3023e 0xd9a010c54d0036 0x32a4236803783de 0x84190818d0296) (w 0x43d28003003a 0x1421582b90036 0x11b4099401d8f5a 0xd9c29b85d10106))) (q (q (w 0x2cd42038491199e 0x174c31987a90572 0x1e9400e801b0002 0xc3d680050856) (w 0x84094818c8043 0x43d685d30c66 0x13ec00e801b000a 0x1640cf4005800a)) (q (w 0x8cc09d825d14fa 0x120401283970436 0xf4443182510226 0x132c1758001166a) (w 0xaa00ec0050856 0x743d082d10a8a 0xbac3d280010856 0x560028015000a)))) (q (q (q (w 0x417580771119 0x5400287a50006 0x8440ee40058016 0x2042078361063a) (w 0x3cc0f580128017 0xc74671801e8027 0x38431f806d00d2 0x307416b4015924a)) (q (w 0x542598d35082a 0x554127800b041a 0x3534492811f0dbe 0x1400480030956) (w 0x5600d80930036 0x7600081430cdd 0x4c0aa824f0015 0xf416d8125124a))) (q (q (w 0x543dc801d0dbe 0x1400480b30006 0x243e9801b0126 0x1b7a00ac01b000a) (w 0x9ca00ec001017a 0x24423684c90326 0x12442558cab0486 0x24940aa81250b02)) (q (w 0x2400e80030002 0x257200ec01b000a 0x6ec04888eb02d6 0x174c00e84910f72) (w 0x6c00280090006 0x24c00a80010b02 0xa4401440158036 0x24330801d8006))))))) (q (q (q (q (q (q (w 0x5600a801b000a 0x191c437835b18fd 0x1a1c05b80b104b6 0xe4c34a83c90cb2) (w 0x28ec0bd8007045a 0xba408d86610ee6 0x40598b35066a 0x6c00280150012)) (q (w 0x1c08c84bc802b 0xba408d801702f6 0x12ac51c8797166a 0x1405980150002) (w 0x5401640178036 0xfb2010c54d023e 0x93c40e805f01ba 0xc14202831d00fe))) (q (q (w 0x47c001801b000a 0x2c2bc85a2804b 0x8436081470f2a 0x353419082fb004a) (w 0x12ac3cd85d308aa 0x5c15c811f0006 0x1405980150f3e 0x32dc4ab400b8036)) (q (w 0x28c401b802197ea 0x1400a8b3508da 0x9600081430006 0x22b46268ca50255) (w 0x12f4194832518ee 0xf419082e7004a 0xae400587931a9a 0xa442558a39002e)))) (q (q (q (w 0x1e7c3cb80010006 0x1405980150f36 0x8c667400b8036 0xa84655840708da) (w 0xae42e98633047a 0x2c2c08001002e 0x1405980150f3e 0x72000c0030036)) (q (w 0x1405980150f2e 0x2d0a000c0010036 0x5641f181df05aa 0x330406340038002) (w 0x8cc17e8638800b 0x29c06481110ca6 0x21b414f837504be 0x15bc0b98c9f0ae2))) (q (q (w 0x2e18a8b35074e 0x125c0d2822b00f9 0x34c02b812d0356 0x8741b540158246) (w 0x206435a81dd0946 0x17a42fa85f718e6 0xd7400a843b0c36 0x7542448139050a)) (q (w 0x24428584c902de 0xc5432b86d30016 0x15342c0813d03d2 0x2414780e50432) (w 0x15200ac0010066 0xc54319833107e2 0xa2c59540178002 0x174c00b401b8002))))) (q (q (q (q (w 0x5400487a9047a 0xa3c0728219027a 0x5600080330012 0x1fca00bc0010531) (w 0x1f042b183e7030a 0x12ac0da83150c52 0x1f443b68001057e 0xde4087815d002e)) (q (w 0x40ac81df0006 0x15dc63c8a468007 0x103408f89110b6e 0x400d84970516) (w 0x7608d89c4802f 0x11cc17682df1169 0xcb43ae81dd0906 0x186c2fa85f7097a))) (q (q (w 0x1be408d801d019a 0x754244835d002e 0x1f0428584c902de 0xc542a684ab166a) (w 0x4001887d022a 0x18b422981e4802f 0xc3411840238002 0x2ac3e0821916e6)) (q (w 0x1be416d80010956 0x5c3b683fd01ae 0x1be200bc0010046 0x18cc20383f10322) (w 0x400b84ab0fa2 0x26ec1c086d6804b 0xa618a887d0f7e 0xae000845305c9)))) (q (q (q (w 0xa401583990ed5 0x940068453044e 0xbc0008003002e 0xe0008033002a) (w 0x414581b91069 0x125c3fe801a802b 0x96000828e802f 0xf8c02584510615)) (q (w 0x13f4001402b8002 0x9d201bc025005b 0xb8400981110102 0x160400586cf05b6) (w 0x13cc6858291166a 0xc542f586d9150a 0xec1708b74807b 0x1b4c36c803d0f52))) (q (q (w 0x13cc25184ad0dde 0x1e944d987df150a 0xdc2f58b35062a 0x405d40378006) (w 0x140c00883b68083 0xfbc1be822b02be 0x5bc0098be500a6 0xda008c0010a16)) (q (w 0x4bc1d14013805a 0x9f40e184e4805b 0x56400185fd07ce 0xdfc1d140378002) (w 0x4340fb84710cda 0xd9425e8007020e 0x11e2f584ab17ae 0x32140cc802700f1)))))) (q (q (q (q (q (w 0x6840d183710716 0xdc3b58765080e 0x99c16d802b0ece 0x1164087815d05aa) (w 0x17f421584cb106e 0x2cd400081590006 0x41a04025804a 0x65a015c013004f)) (q (w 0x324445282af0022 0xd7c02f807b042e 0x84a008c001023e 0x312c66740378002) (w 0x1dac20381a30ad6 0x1b3401b801f0022 0xc341888d4d0082 0x41c19b84ab0c5e))) (q (q (w 0x9405286e917ae 0x2cd400185fd0056 0xe3c03c40118026 0x4744c781d900a2) (w 0xb8c36684090476 0x104068805703fe 0x443b3811f0856 0x9459a80a50dd2)) (q (w 0xc01584cb0026 0x11c41a1802c8023 0x21c431836508da 0x17ac5eb81070956) (w 0x406b82db0432 0x440128b350006 0xcf2008c02b0026 0xc2558d4d126a)))) (q (q (q (w 0x4008845310d6 0x77a001c0130056 0xd5c08b40118002 0xf8c0ac80610382) (w 0x1940cd40138002 0xd140098025803e 0xf8c0ac8269084e 0x772009c0110002)) (q (w 0x7cc0c182bf0216 0x403081c1037a 0x6f40c282be8057 0x7c01280650536) (w 0xae00082690056 0x129c24182df0519 0x11ac2608bcf065a 0x101c18a811b0c52))) (q (q (w 0x1e6c3af86ed1302 0x3f2016cb350f2e 0x5dc19840378236 0x1bdc08d8b170282) (w 0x3042020c3150f7e 0x11ac2b287f50756 0xdc3794051880e 0xc544ed804100a2)) (q (w 0x28ec2038c10806f 0x18d42b2811b13da 0xbfc3b286e90ed6 0x132c01687a5006e) (w 0xac1f38b350006 0x440ac80330852 0xde00080130c66 0x218c16c81310801))))) (q (q (q (q (w 0x57416d80418bfa 0x56401b80010006 0x4e00080130022 0x2a01bc4ff0135) (w 0x50450a40518f4a 0xf3c4a540538236 0xa2c0918417048a 0x1c5c45840558002)) (q (w 0xc01981c708fa 0xb2c24440598002 0x1642a686c10516 0x2c02987a30dde) (w 0x1e9432b86d30246 0x2cd400187610f22 0x2e00085810026 0xe9416680370751))) (q (q (w 0xec3cd840103fa 0x10452b86d905c2 0x132c18a85eb09f2 0x2cd401980a513fa) (w 0x11ba01bc0010006 0x82c16383a509fe 0xf9439081cb08da 0x101c13b8ccf03c6)) (q (w 0xcc4000823d0bfa 0x8f44ed8b7508d6 0x1e443d4831500a6 0x2cd426589fd006e) (w 0x2c00186330026 0x92c15f400b804e 0x2d0c01282c500c2 0x56413483e303aa)))) (q (q (q (w 0x13f406d40138002 0x12c00980330956 0x4e000800b0022 0xc5443e88050591) (w 0x22443e82c90a16 0xc18b800309fa 0xb2009c00b0026 0x13c015842907ce)) (q (w 0x77c0ac80030112 0x13f418b40258002 0x72a012c003004a 0x2ccc4e5840703c6) (w 0x23ec198816d0236 0x22404a80f9047a 0x12ac00184fd062a 0x18cc01283030002))) (q (q (w 0x4e001800b0026 0x4c3ce82570ed9 0x2e3a005c00b0006 0xcc001879b10d2) (w 0x13c01740138002 0x2c2e98013004b 0x12ac02589388027 0x89c07280030092)) (q (w 0x4c12b802b8002 0x4005822701ca 0xb45738764805b 0x3411380e50056) (w 0x4e000800b0026 0x1e6c015c257005d 0x174c00180130ed6 0x6d43c840138016)))))))) (q (q (q (q (q (q (q (w 0x4c2e9800308be 0x174c012402d8016 0x2c2e9802a804b 0x6d4017402b805a) (w 0x174c006802b0eca 0x43a005c0130016 0x414440138002 0xb600081508057)) (q (w 0x99a017c0010449 0x414540378002 0x12e00088308083 0x21aa02cc0010525) (w 0x4159405d8002 0x18e00082bc80bf 0x72a032c001057d 0x417c40698002))) (q (q (w 0x1b6000830080d7 0xfda038c00107e1 0x460040758002 0x1e600083fc80ef) (w 0x10fa03dc0010851 0x40c5407d8002 0x20600080aa80ff 0x1162019c0010065)) (q (w 0x421a40838002 0x21e0008218810b 0x58a046c001044d 0x40ac408f8002) (w 0x25600083728127 0x13204dc00102ad 0x407d404d8002 0x1ce0008072813b)))) (q (q (q (w 0x9a204fc00103c9 0x416740a38002 0x2a600080d6814f 0xd0a055c0010535) (w 0x40f840ad8002 0x2ce00082148163 0xa0a05ac001050d 0xbbc12040018002)) (q (w 0x1b3c3ef89b305c2 0x2e609c802c816f 0x7a05dc03703b9 0xadc04980750146) (w 0x106c0db401f8016 0x7c03081870032 0x2c05382b70126 0x268c09a839e8033))) (q (q (w 0x22345548ccb0b1a 0x2c11e804d0996 0x16a00fc5650032 0x9a02dc099081e) (w 0x1bb2013c00b0522 0x9c0268079065e 0x2c00180190f2e 0x8b411980f480c3)) (q (w 0xccc128832d10c6 0x21c0308089073a 0x6401780030996 0x6659a800b009a) (w 0x2c030c04d01c5 0x66013801900eb 0x1e5400c82b1003d 0x20400187970ee2))))) (q (q (q (q (w 0x9c03a80270016 0x110c27a8aaa8007 0xc24b8015002e 0x56207808e8017) (w 0x5e0a0823f16e5 0x5a00cc1b101a1 0xf200bc3150236 0x13e44d98a570946)) (q (w 0x15200fc3150bd6 0x2c24b80f3019e 0x1bbc00f80330082 0x195c369812300a6) (w 0x2e3d287a90096 0x63c037848f04c5 0x17ac52b81a70da6 0x1bbc042811f0f5a))) (q (q (w 0xc18a87a5002e 0x21400f87ac804f 0x195c36980530dde 0x1ea43d2800b004e) (w 0x2e59a87610f22 0x7e0e981670ced 0xc02084971415 0x4e04d8012804f)) (q (w 0x11a41a5801f1435 0xccc1888a7909aa 0x1e8c262832d0736 0x1343d280590ba2) (w 0x4e404387a10eea 0xc05482db0106 0x604032802a803f 0xf6058831d054a)))) (q (q (q (w 0x2a025c2b7005e 0x131c01d400b803e 0x1bba00fc53919b2 0x7c00b803300e2) (w 0xc18a87a10f4a 0x160431987610f22 0xca00fc00b166a 0xb6c44689630096)) (q (w 0xc3d0804d0152 0x2272005c00b003e 0xfc03b401f8746 0x5b453e829f0352) (w 0x10c05b8a5708de 0x11f40528c130bfe 0x14418a87a50bd6 0xfe23d87688077))) (q (q (w 0x1ec04a809d0529 0x10e00180410022 0x10403e80ab0031 0x111c04440198022) (w 0x1e84215811f0032 0x1bba00cc0030022 0x1dd400c8017802e 0x1dc47940538f4a)) (q (w 0x23ec2d4804506b2 0xc5431387e90ff2 0x3a400580530f42 0x14400f40458006) (w 0x88401f823d00d2 0x1dd419683311552 0x1e8418a89db0f4a 0x11545d0401f8006)))))) (q (q (q (q (q (w 0x114256801f0972 0x195c36981230f42 0x3a4005842b00a6 0x177401d401f8006) (w 0x7c00b403b88fa 0x1e843ba80530076 0x5e001800b0f4a 0x1bbc052803d0065)) (q (w 0x1dd4043802f0032 0x11f460980a08033 0x1200fc9ef0bd6 0x1bbc18984ad150e) (w 0xfc00f803300f2 0x1e843ba80191552 0xc02689ef0f4a 0xcac00580170ec2))) (q (q (w 0x12005c1fb000b 0xdc015401789fa 0x6fc059806503ba 0x3c183401987e6) (w 0x1be43e0811b0032 0x2c25580850012 0x3e00180050022 0x1e5418a83f31009)) (q (w 0xcc005800f000a 0x1f42007c005009e 0x14019800f01f2 0x2cc05d806a801f) (w 0x3a00cc3f3037e 0x4f2007c00509fa 0x624384401f815e 0x44017801f0122)))) (q (q (q (w 0x12c3b6401f827a 0x3c0028033003e 0x4456e8762803f 0xd94010402b8006) (w 0x13143ef831101de 0xac010c5eb0956 0x174402c402b966a 0x1b3408e8046806f)) (q (w 0x443b2801900ce 0x6402680468033 0x6240318b9c8033 0xee37486f3005e) (w 0x643df80370ed5 0x12ac49a85fd0076 0x7c59a802b0022 0x22a007c00f000a))) (q (q (w 0x1efa00cc3d70c5a 0x12ac01980191afa 0x7e002800f001a 0x12ac00f8d7d08bd) (w 0x1400780250ba6 0x6600c8032803f 0x1dac61680b500e5 0x9400f83550032)) (q (w 0x4c0734019801e 0xb0c2f285bb0b7a 0x4e229800307ae 0x4c6168631013d) (w 0x10ac00c85fd001e 0x7e00b80188027 0x12ac0fc804d0979 0xae1aa847d001a))))) (q (q (q (q (w 0x6400f8013000a 0x154c0b4400f801e 0x172400d802d0002 0x10424b80270b82) (w 0x172405c40138006 0xd1c29b844109aa 0x17a42d482610c36 0x4e08f80128033)) (q (w 0x46c18a8a3d0031 0x4c37c801d1032 0x243e887b70956 0x110a009c003000a) (w 0x88c1534019938a 0x110456b85bb00b6 0x6e1238087005e 0x1b7400d80150349))) (q (q (w 0x1edc2758a8f16e2 0xc00480a900ca 0xe401a80311042 0x20c02f806502d2) (w 0xbc043804d0152 0x243e880130eda 0x1400784ab0066 0x15c66340138006)) (q (w 0x11541b780d30e06 0x31343f4816d0896 0x724005831511f6 0x1c7451c8079023e) (w 0x4c3ce800f0112 0xc00284ab009e 0x5608d832e8017 0x1dc400a800b0571)))) (q (q (q (w 0x224007804f0f2e 0x76a005c0050026 0x17ac1b28107040e 0x1dfc0b040138956) (w 0xc943b182510042 0x28e41b28013009a 0x13f408681070fbe 0x2cd42f580050956)) (q (w 0x2e005800f0006 0xfe401486e10ed5 0x34046802308a6 0x3c00280330006) (w 0x353436640138016 0x6200ac0db0782 0x134041838d148e 0x114c3868015005e))) (q (q (w 0x12ac00b805d0006 0x4e009800b000a 0x12412b806103f1 0x3400780050956) (w 0x1db2005c0130016 0x74437c400f827a 0xcc0088009010a 0x46002800b0956)) (q (w 0x2403881cf0df1 0x18cc00280330022 0x2dd2008c00b0b02 0x2edc021813f00d2) (w 0x276c04b85a90572 0x7d42358a391032 0x2243c98797062a 0x18cc2558b350022))))))) (q (q (q (q (w 0x14027800b0b02 0x5e404840118006 0x1940da88208027 0xcc05480870012) (w 0x44007800b005e 0x29940094009800a 0x41de4013856e 0xc344c081211222)) (q (w 0xcc416d81e10572 0x4c11e888d0e16 0x1c25e86d108da 0x1e5c3b8804d1192) (w 0xbc004879d0112 0x12ac0278011001e 0x60058581000a 0x3ac0a74007802e))) (q (q (w 0x17ac2558c5912c6 0x1eba004c539166a 0x2994378806b12e6 0x1d8c0368935005e) (w 0x1c00480030956 0x3e000800b000a 0x2400180ad0ec5 0x2c002800f000e)) (q (w 0x6d400240018002 0x74437940078016 0x3400284ab000e 0xc005858100fe) (w 0x27a001c0010066 0x17f4318800108a6 0xe00585810006 0x42e980250705)))) (q (w 0x1e00180050016 0x174c00282570705 0xac00580030002 0x140008003000e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h12 h28 h32 h36 h44 h48 h52 h58 h59 h63 h64 h74 h75 h76 h79 h100 h107 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2649930 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1128,(R u36 Z2023 36),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z335 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u48 Z2343 48),Z3602⟩,⟨(R Z723 u74 74),Z1544,Z2642,Z3983⟩,⟨Z967,(R u36 Z1819 36),Z2859,Z4093⟩⟩,⟨⟨Z35,(R u85 Z1168 85),(R u57 Z2080 57),(R u63 Z3231 63)⟩,⟨Z406,Z1369,(R Z2381 u112 112),Z3746⟩,⟨(R u79 Z805 79),(R (R Z1601 u96 96) u127 127),(R Z2697 u100 100),Z4009⟩,⟨Z992,(R u101 Z1896 101),Z2908,(R Z4125 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),Z1205,(R (R Z2168 u74 74) u122 122),Z3323⟩,⟨(R Z481 u12 12),(R u76 Z1436 76),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3868⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),Z2768,Z4031⟩,⟨Z1041,(R u101 Z1936 101),(R u121 Z2940 121),Z4151⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1251 57),(R u101 Z2311 101),Z3495⟩,⟨(R u79 Z648 79),(R u32 Z1504 32),(R Z2588 u122 122),Z3941⟩,⟨Z928,Z1757,Z2804,(R Z4055 u107 107)⟩,⟨(R u21 Z1077 21),(R u101 Z1986 101),(R Z3100 u122 122),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1133 21),(R u48 (R u36 Z2029 36) 48),Z3187⟩,⟨(R Z349 u69 69),(R (R Z1337 u74 74) u122 122),Z2347,Z3639⟩,⟨(R u79 (R Z771 u75 75) 79),(R Z1548 u96 96),Z2646,Z3991⟩,⟨Z971,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4097⟩⟩,⟨⟨(R u1 Z43 1),Z1180,(R Z2112 u107 107),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z421 1),(R Z1390 u75 75),(R u48 Z2387 48),Z3773⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 Z1620 32),(R u37 (R u21 Z2716 21) 37),Z4014⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1905,(R u57 Z2923 57),(R Z4129 u107 107)⟩⟩,⟨⟨(R u1 Z104 1),Z1220,Z2188,Z3328⟩,⟨(R (R Z534 u12 12) u15 15),(R u21 Z1452 21),(R u121 Z2516 121),Z3900⟩,⟨Z901,(R u36 Z1723 36),Z2777,Z4037⟩,⟨(R u21 Z1052 21),(R u101 Z1941 101),(R u121 Z2944 121),Z4156⟩⟩,⟨⟨Z284,(R u121 Z1271 121),(R u101 Z2322 101),Z3503⟩,⟨Z671,(R u32 Z1512 32),(R Z2593 u122 122),Z3945⟩,⟨Z932,(R Z1761 u100 100),Z2813,Z4060⟩,⟨(R u21 Z1083 21),(R u101 Z1996 101),Z3105,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1143 21),Z2053,Z3200⟩,⟨Z383,Z1341,Z2365,Z3661⟩,⟨(R u79 (R Z775 u75 75) 79),(R u63 (R u32 Z1557 32) 63),Z2678,(R Z3997 u107 107)⟩,⟨Z981,(R u37 Z1879 37),Z2887,(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1191 32),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3314 u96 96) u112 112) u127 127)⟩,⟨Z465,Z1422,(R u63 Z2399 63),Z3817⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),Z4021⟩,⟨Z1025,(R u37 Z1910 37),(R u57 Z2927 57),Z4142⟩⟩,⟨⟨(R u65 Z127 65),(R Z1229 u96 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3422⟩,⟨(R u76 (R (R Z612 u74 74) u75 75) 76),(R u85 Z1482 85),Z2560,Z3907⟩,⟨Z920,(R u36 Z1727 36),Z2793,Z4043⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),(R u121 Z3040 121),Z4162⟩⟩,⟨⟨Z290,Z1282,(R u48 Z2332 48),Z3519⟩,⟨Z705,(R u32 Z1516 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3953⟩,⟨Z944,(R u36 Z1773 36),(R u63 Z2824 63),Z4081⟩,⟨(R u85 Z1104 85),(R u101 Z2000 101),(R u63 (R u57 Z3117 57) 63),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1157 85),(R u57 Z2067 57),(R Z3207 u122 122)⟩,⟨Z402,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2375,Z3668⟩,⟨(R u48 Z792 48),(R u63 Z1566 63),Z2686,Z4004⟩,⟨Z985,(R u101 Z1891 101),Z2902,Z4119⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1197 32),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3319⟩,⟨Z477,Z1429,(R u48 Z2444 48),Z3824⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),Z2764,Z4027⟩,⟨Z1037,(R u101 Z1932 101),(R u121 Z2936 121),Z4146⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1239 57),(R u37 Z2284 37),Z3428⟩,⟨(R u76 (R Z616 u75 75) 76),Z1496,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3913⟩,⟨Z924,Z1732,Z2797,Z4047⟩,⟨(R u85 Z1068 85),(R u37 Z1972 37),Z3095,(R u85 Z1068 85)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2339,Z3525⟩,⟨Z717,Z1532,Z2630,Z3958⟩,⟨Z956,Z1785,Z2842,Z4087⟩,⟨(R u85 Z1109 85),(R u36 Z2017 36),(R u121 Z3150 121),(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1129,(R u48 Z2025 48),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z343 79),Z1319,(R u48 Z2344 48),Z3613⟩,⟨(R u79 Z764 79),Z1545,Z2643,Z3984⟩,⟨Z968,(R u36 Z1822 36),Z2862,Z4094⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1169 85),(R u121 Z2096 121),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z408 1),Z1378,Z2382,Z3749⟩,⟨(R u79 (R u76 Z808 76) 79),(R u32 Z1608 32),(R Z2699 u100 100),Z4010⟩,⟨Z995,(R u101 Z1898 101),Z2909,(R Z4126 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),Z1214,(R (R Z2169 u74 74) u122 122),Z3325⟩,⟨Z528,(R u76 Z1440 76),Z2488,Z3896⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),Z2770,Z4032⟩,⟨(R u21 Z1044 21),(R u101 Z1937 101),(R u121 Z2941 121),Z4152⟩⟩,⟨⟨(R u76 Z178 76),Z1256,(R u101 Z2313 101),Z3496⟩,⟨Z651,Z1507,(R Z2589 u122 122),Z3942⟩,⟨Z929,Z1758,Z2806,Z4057⟩,⟨(R u21 Z1078 21),(R u101 Z1987 101),(R Z3101 u122 122),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1140 21),(R u36 Z2030 36),Z3188⟩,⟨Z353,(R (R Z1338 u74 74) u122 122),Z2354,Z3641⟩,⟨(R u79 (R Z772 u75 75) 79),(R Z1550 u96 96),Z2674,Z3992⟩,⟨Z972,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4098⟩⟩,⟨⟨(R u1 Z44 1),Z1182,Z2117,(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨(R u65 Z449 65),(R Z1391 u75 75),(R u63 (R u48 Z2388 48) 63),Z3774⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),Z4017⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R u57 Z2924 57),(R Z4130 u107 107)⟩⟩,⟨⟨(R u65 Z117 65),Z1221,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3412⟩,⟨(R u76 Z609 76),(R u85 Z1475 85),Z2541,Z3901⟩,⟨Z903,(R u36 Z1724 36),Z2778,Z4039⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1958,(R (R u121 Z2945 121) u122 122),Z4157⟩⟩,⟨⟨Z285,(R u121 Z1274 121),Z2325,Z3505⟩,⟨Z683,(R u32 Z1513 32),Z2594,Z3948⟩,⟨Z936,(R Z1762 u100 100),(R u63 Z2814 63),Z4061⟩,⟨(R u21 Z1085 21),(R u101 Z1997 101),(R u63 (R u57 Z3106 57) 63),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1144 21),(R (R Z2058 u100 100) u112 112),Z3204⟩,⟨Z392,Z1353,Z2372,Z3663⟩,⟨(R u79 (R Z776 u75 75) 79),(R u32 Z1558 32),Z2680,(R Z3998 u107 107)⟩,⟨Z982,(R u37 (R Z1888 u5 5) 37),Z2893,Z4116⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1193 32),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3315 u96 96) u112 112) u127 127)⟩,⟨Z466,(R u76 Z1423 76),(R (R (R Z2429 u107 107) u112 112) u127 127),Z3820⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2745 85) 101),Z4023⟩,⟨Z1027,(R u37 Z1911 37),(R u57 Z2928 57),Z4143⟩⟩,⟨⟨(R u65 Z130 65),(R Z1230 u96 96),(R u76 Z2265 76),Z3424⟩,⟨(R u76 (R (R Z613 u74 74) u75 75) 76),(R u85 Z1484 85),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3908 u107 107)⟩,⟨Z921,(R u36 Z1728 36),Z2794,Z4044⟩,⟨(R u85 Z1064 85),(R u37 Z1969 37),Z3052,Z4163⟩⟩,⟨⟨Z291,Z1288,(R u48 Z2333 48),Z3521⟩,⟨Z706,Z1518,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3954⟩,⟨Z945,(R u36 Z1774 36),Z2829,Z4082⟩,⟨(R u85 Z1106 85),Z2009,(R u63 (R u57 Z3118 57) 63),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1159 85),(R u57 Z2070 57),(R Z3209 u122 122)⟩,⟨Z403,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2376 u112 112),Z3670⟩,⟨(R u48 (R u32 Z793 32) 48),(R u63 Z1571 63),Z2688,Z4006⟩,⟨Z988,(R u101 Z1892 101),Z2903,Z4120⟩⟩,⟨⟨(R Z87 u74 74),(R u32 Z1199 32),Z2154,Z3320⟩,⟨Z478,(R u76 Z1430 76),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3825⟩,⟨Z894,(R u37 (R u1 Z1677 1) 37),Z2765,Z4028⟩,⟨Z1038,(R u101 Z1933 101),(R u121 Z2937 121),Z4148⟩⟩,⟨⟨(R u36 Z157 36),(R u57 Z1242 57),(R u37 Z2287 37),Z3430⟩,⟨(R u76 (R Z617 u74 74) 76),Z1500,Z2579,Z3914⟩,⟨Z925,Z1737,Z2798,Z4048⟩,⟨(R u85 Z1073 85),(R u37 Z1974 37),Z3096,(R u85 Z1073 85)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u48 Z2340 48),Z3547⟩,⟨(R Z718 u74 74),Z1533,Z2636,Z3959⟩,⟨Z957,Z1791,Z2851,Z4088⟩,⟨(R u85 Z1110 85),(R u48 Z2019 48),(R Z3155 u127 127),(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1130 21),(R u48 Z2026 48),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z344 79),Z1325,(R u48 Z2345 48),Z3632⟩,⟨(R u79 Z765 79),Z1546,Z2644,Z3985⟩,⟨Z969,(R u36 Z1825 36),Z2863,Z4095⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1170 85),(R u121 Z2100 121),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z415 1),(R Z1388 u75 75),(R u48 Z2383 48),Z3756⟩,⟨(R u76 Z814 76),(R u32 Z1609 32),Z2700,Z4012⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1901 101),Z2910,(R Z4127 u107 107)⟩⟩,⟨⟨(R u1 Z102 1),Z1215,Z2181,Z3326⟩,⟨Z532,(R Z1442 u96 96),(R u57 Z2490 57),Z3898⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),Z2771,Z4034⟩,⟨(R u21 Z1046 21),(R u101 Z1938 101),(R u121 Z2942 121),Z4154⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1265 121),(R u101 Z2317 101),Z3500⟩,⟨(R u79 Z657 79),Z1510,(R Z2591 u122 122),Z3943⟩,⟨Z930,(R Z1759 u100 100),(R u63 Z2811 63),Z4058⟩,⟨(R u21 Z1080 21),(R u101 Z1988 101),(R Z3102 u122 122),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1141 21),(R u48 Z2031 48),Z3192⟩,⟨(R Z378 u136 136),(R (R Z1339 u74 74) u122 122),Z2361,Z3649⟩,⟨(R u79 (R Z773 u75 75) 79),Z1553,Z2675,Z3995⟩,⟨Z979,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4099⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1187 32),Z2124,Z3301⟩,⟨(R u65 Z450 65),(R Z1392 u75 75),(R u63 (R u48 Z2390 48) 63),Z3810⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37),Z4018⟩,⟨Z1017,(R u37 Z1907 37),(R u57 Z2925 57),(R Z4131 u107 107)⟩⟩,⟨⟨(R u65 Z118 65),Z1224,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3418⟩,⟨(R u76 Z610 76),(R u85 Z1478 85),Z2547,Z3902⟩,⟨Z906,(R u36 Z1725 36),Z2790,(R Z4040 u107 107)⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),(R u121 Z3027 121),Z4158⟩⟩,⟨⟨Z287,(R u121 Z1277 121),Z2329,Z3506⟩,⟨Z684,(R u32 Z1514 32),Z2610,Z3950⟩,⟨Z941,Z1765,(R u63 Z2815 63),Z4062⟩,⟨(R Z1102 u150 150),(R u101 Z1998 101),(R u57 Z3111 57),(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1154 u151 151),(R (R Z2059 u100 100) u112 112),(R Z3205 u122 122)⟩,⟨Z400,Z1355,Z2373,Z3665⟩,⟨Z777,(R u63 (R u32 Z1560 32) 63),Z2682,Z4002⟩,⟨Z983,(R u101 Z1889 101),Z2896,Z4117⟩⟩,⟨⟨(R u65 Z67 65),Z1195,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3317⟩,⟨Z469,Z1424,(R u48 Z2437 48),Z3821⟩,⟨(R u85 (R u65 Z873 65) 85),Z1659,(R u101 (R u85 Z2746 85) 101),(R Z4024 u107 107)⟩,⟨Z1033,(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4144⟩⟩,⟨⟨(R Z139 u75 75),(R Z1232 u96 96),(R (R (R Z2270 u100 100) u107 107) u112 112),Z3425⟩,⟨(R u76 (R (R Z614 u74 74) u75 75) 76),(R u85 Z1487 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3910⟩,⟨Z922,Z1729,Z2795,Z4045⟩,⟨(R u85 Z1065 85),(R u37 Z1970 37),Z3084,Z4165⟩⟩,⟨⟨Z293,Z1296,Z2335,Z3522⟩,⟨Z707,Z1519,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3956⟩,⟨Z946,(R u36 Z1775 36),Z2838,(R Z4083 u107 107)⟩,⟨(R u85 Z1107 85),Z2011,(R u121 Z3137 121),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1166 85),(R u57 Z2074 57),(R Z3210 u122 122)⟩,⟨Z404,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2378 u112 112),Z3742⟩,⟨(R u48 (R u32 Z797 32) 48),(R u79 Z1591 79),Z2691,Z4007⟩,⟨Z989,(R u101 Z1894 101),Z2906,Z4121⟩⟩,⟨⟨Z88,(R u32 Z1200 32),(R (R Z2166 u74 74) u122 122),Z3321⟩,⟨Z479,(R u76 Z1434 76),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3854⟩,⟨Z895,(R u37 (R u1 Z1678 1) 37),Z2766,Z4029⟩,⟨Z1039,(R u101 Z1934 101),(R u121 Z2938 121),Z4149⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1245 57),(R u101 Z2304 101),Z3488⟩,⟨(R u79 Z645 79),(R u32 Z1501 32),Z2583,Z3915⟩,⟨Z926,Z1755,Z2802,Z4052⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z1983 u167 167),Z3097,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z332,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u48 Z2341 48),Z3551⟩,⟨(R Z719 u74 74),Z1536,Z2639,Z3981⟩,⟨Z959,Z1810,(R Z2856 u127 127),Z4090⟩,⟨(R u85 Z1111 85),(R u48 Z2020 48),Z3158,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1131 21),(R u48 (R u36 Z2028 36) 48),Z3186⟩,⟨(R u79 Z346 79),(R Z1336 u122 122),Z2346,Z3635⟩,⟨(R u79 Z766 79),(R Z1547 u96 96),Z2645,Z3986⟩,⟨Z970,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2869,Z4096⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1171 85),(R u121 Z2109 121),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z420 1),Z1389,(R u63 (R u48 Z2385 48) 63),Z3765⟩,⟨Z830,(R u32 Z1614 32),(R u37 (R u21 Z2710 21) 37),Z4013⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 (R Z1904 u69 69) 101),Z2911,(R Z4128 u107 107)⟩⟩,⟨⟨(R u1 Z103 1),Z1218,Z2185,Z3327⟩,⟨(R (R Z533 u12 12) u15 15),(R u21 Z1449 21),Z2511,Z3899⟩,⟨Z900,Z1712,Z2776,Z4036⟩,⟨(R u21 Z1048 21),(R u101 Z1939 101),(R u121 Z2943 121),Z4155⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1268 121),(R u101 Z2320 101),Z3501⟩,⟨(R Z669 u69 69),(R u32 Z1511 32),(R Z2592 u122 122),Z3944⟩,⟨Z931,(R Z1760 u100 100),Z2812,Z4059⟩,⟨(R u21 Z1081 21),(R u101 Z1995 101),(R Z3104 u122 122),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1142 21),Z2047,Z3199⟩,⟨(R Z379 u136 136),(R (R Z1340 u74 74) u122 122),Z2362,Z3651⟩,⟨(R u79 Z774 79),(R u32 Z1554 32),Z2677,Z3996⟩,⟨Z980,(R u37 Z1873 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4100⟩⟩,⟨⟨(R u65 Z62 65),Z1189,Z2135,(R (R (R Z3313 u96 96) u112 112) u127 127)⟩,⟨(R (R Z455 u74 74) u75 75),(R Z1393 u75 75),(R u63 Z2394 63),Z3816⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u32 Z1630 32) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),Z4020⟩,⟨Z1020,(R u37 Z1908 37),(R u57 Z2926 57),Z4141⟩⟩,⟨⟨(R u65 Z126 65),Z1227,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3420⟩,⟨(R u76 Z611 76),(R u85 Z1481 85),Z2551,Z3905⟩,⟨Z908,(R u36 Z1726 36),Z2792,Z4042⟩,⟨(R u85 Z1061 85),(R u37 Z1960 37),(R u121 Z3029 121),Z4159⟩⟩,⟨⟨Z288,(R u121 Z1280 121),(R u48 Z2330 48),Z3517⟩,⟨Z691,(R u32 Z1515 32),Z2613,(R Z3951 u107 107)⟩,⟨Z943,(R u36 Z1770 36),(R u63 Z2823 63),Z4063⟩,⟨(R u85 Z1103 85),(R u101 Z1999 101),(R u57 Z3112 57),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1156 85),Z2064,(R Z3206 u122 122)⟩,⟨Z401,Z1358,Z2374,Z3666⟩,⟨(R u32 Z791 32),(R u63 (R u32 Z1562 32) 63),Z2684,Z4003⟩,⟨Z984,(R u101 Z1890 101),Z2900,Z4118⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1196 32),(R (R Z2142 u58 58) u170 170),Z3318⟩,⟨Z476,(R u76 Z1428 76),(R u48 Z2439 48),Z3823⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1666 1) 37),Z2753,Z4026⟩,⟨Z1036,(R u37 Z1914 37),(R u121 Z2935 121),Z4145⟩⟩,⟨⟨Z141,Z1235,(R u37 Z2278 37),Z3427⟩,⟨(R u76 (R (R Z615 u74 74) u75 75) 76),(R u85 Z1488 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3911⟩,⟨Z923,Z1730,Z2796,Z4046⟩,⟨(R u85 Z1066 85),(R u37 Z1971 37),Z3088,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1305,Z2336,Z3524⟩,⟨Z713,Z1525,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3957⟩,⟨Z954,Z1782,Z2839,(R Z4084 u107 107)⟩,⟨(R u85 Z1108 85),(R u48 (R u36 Z2016 36) 48),(R u121 Z3138 121),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1167 85),(R u57 Z2076 57),(R u63 Z3227 63)⟩,⟨Z405,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2379 u112 112),Z3743⟩,⟨(R u79 (R u76 Z804 76) 79),(R u79 Z1596 79),(R Z2696 u100 100),Z4008⟩,⟨Z990,(R u101 Z1895 101),Z2907,Z4122⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1202 32),(R (R Z2167 u74 74) u122 122),Z3322⟩,⟨(R Z480 u12 12),Z1435,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3866⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),Z2767,Z4030⟩,⟨Z1040,(R u101 Z1935 101),(R u121 Z2939 121),Z4150⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1248 57),(R u101 Z2307 101),Z3491⟩,⟨(R u79 Z647 79),(R u32 Z1503 32),Z2586,Z3916⟩,⟨Z927,Z1756,Z2803,Z4054⟩,⟨Z1076,(R u101 Z1985 101),(R Z3099 u122 122),Z1076⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1313 u58 58) u154 154),(R u48 Z2342 48),Z3560⟩,⟨(R Z720 u74 74),Z1543,Z2641,Z3982⟩,⟨Z962,(R (R Z1813 u100 100) u107 107),(R Z2858 u127 127),Z4092⟩,⟨(R u85 Z1112 85),(R u48 (R u36 Z2022 36) 48),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1112 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
