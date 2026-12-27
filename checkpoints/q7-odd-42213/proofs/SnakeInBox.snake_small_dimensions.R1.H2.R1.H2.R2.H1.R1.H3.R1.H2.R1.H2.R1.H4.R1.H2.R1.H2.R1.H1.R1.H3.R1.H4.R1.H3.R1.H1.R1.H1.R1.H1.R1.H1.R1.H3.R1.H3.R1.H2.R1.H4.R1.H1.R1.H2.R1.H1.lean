import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 846776247694688404) (lf 139104127590605) (lf 141838207991812)) (node (lf 10134659219) (lf 6778626117) (lf 3293443) (lf 10134659219)) (node (lf 1351717) (lf 16040845519) (lf 138550545711156) (lf 1351717)) (node (lf 4094042157) (lf 1826911) (lf 4094042157) (lf 4094042157))) (node (node (lf 11074117765) (lf 855785096552530070) (lf 7248412720) (lf 11074117765)) (node (lf 117110136283283) (lf 6912925767) (lf 3244331) (lf 117110136283283)) (node (lf 99517413499013) (lf 14295916691) (lf 1753174) (lf 99517413499013)) (node (lf 7449468967) (lf 17181638864) (lf 7449468967) (lf 7449468967))) (node (node (lf 11208417415) (lf 12550824091) (lf 141303956185273) (lf 11208417415)) (node (lf 14429642899) (lf 4698177544) (lf 3244381) (lf 14429642899)) (node (lf 127005338443943) (lf 1761367) (lf 127005338443943) (lf 127005338443943)) (node (lf 3288703017) (lf 130307497435301) (lf 3288703017) (lf 3288703017))) (node (node (lf 13758472325) (lf 16980091061) (lf 68726725247036) (lf 13758472325)) (node (lf 12684796045) (lf 15906480325) (lf 3252619) (lf 12684796045)) (node (lf 128105521225897) (lf 136354006221012) (lf 128105521225897) (lf 128105521225897)) (node (lf 12282388627) (lf 1044962122311188646) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 9798992004) (lf 34088551858214) (lf 130307430383788) (lf 9798992004)) (node (lf 7748434236364146507923) (lf 6778560517) (lf 3277079) (lf 7748434236364146507923)) (node (lf 55528894308389) (lf 663631) (lf 125356540198966) (lf 55528894308389)) (node (lf 11879686309) (lf 14967038159) (lf 11879686309) (lf 11879686309))) (node (node (lf 13221798021) (lf 101717107974313) (lf 811091) (lf 13221798021)) (node (lf 117110136283269) (lf 56630687883271) (lf 3309875) (lf 117110136283269)) (node (lf 1026915284316102788) (lf 1744981) (lf 1867876) (lf 1026915284316102788)) (node (lf 11879702671) (lf 1876069) (lf 11879702671) (lf 11879702671))) (node (node (lf 1122313) (lf 4094124085) (lf 136904768684216) (lf 1122313)) (node (lf 14429905047) (lf 1695949) (lf 3211615) (lf 14429905047)) (node (lf 100617059360903) (lf 47834259308566) (lf 100617059360903) (lf 100617059360903)) (node (lf 97318457409704) (lf 1062975421309026468) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 1433743) (lf 4228341815) (lf 1153060609606910140) (lf 1433743)) (node (lf 12617728140) (lf 6376005711) (lf 116559507521576) (lf 12617728140)) (node (lf 8560081976655523119240) (lf 8255152219) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 33538661720085) (lf 128108608659625) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 4630585349) (lf 101717107957927) (lf 7449927727) (lf 4630585349)) (node (lf 46732801122323) (lf 117111747289221) (lf 3326245) (lf 46732801122323)) (node (lf 10773348923201055662084) (lf 1728595) (lf 1490998) (lf 10773348923201055662084)) (node (lf 11611185293) (lf 14967038159) (lf 11611185293) (lf 11611185293))) (node (node (lf 4764803079) (lf 101717040857256) (lf 2056419) (lf 4764803079)) (node (lf 5838659603) (lf 127008023044231) (lf 3342661) (lf 5838659603)) (node (lf 30239321546759) (lf 50583239688212) (lf 2064508) (lf 30239321546759)) (node (lf 16040452263) (lf 59380406698052) (lf 16040452263) (lf 16040452263))) (node (node (lf 73733) (lf 8389107765) (lf 16980598971) (lf 73733)) (node (lf 188425) (lf 5436448837) (lf 3318163) (lf 188425)) (node (lf 819750800968704134) (lf 999917878962176150) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 3557187603) (lf 60480052543558) (lf 3557187603) (lf 3557187603))) (node (node (lf 13892968591) (lf 12819292335) (lf 17249050873) (lf 13892968591)) (node (lf 12819062927) (lf 7449862223) (lf 138549740404776) (lf 12819062927)) (node (lf 483373) (lf 14698569883) (lf 483373) (lf 483373)) (node (lf 32988905898004) (lf 136355080077480) (lf 32988905898004) (lf 32988905898004)))) (node (node (node (lf 10000343173) (lf 105015642841255) (lf 7382859856) (lf 10000343173)) (node (lf 46732801122309) (lf 125358017388676) (lf 3260711) (lf 46732801122309)) (node (lf 125905692598437) (lf 6107619411) (lf 1736788) (lf 125905692598437)) (node (lf 8707709976289488437388) (lf 14899937488) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 10134560903) (lf 12685107355) (lf 1859763) (lf 10134560903)) (node (lf 47832446984211) (lf 5436399685) (lf 3260747) (lf 47832446984211)) (node (lf 10846928735012546469894) (lf 118761551708308) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1450033) (lf 125909316706469) (lf 1450033) (lf 1450033))) (node (node (lf 1155205) (lf 139100906021045) (lf 68726792364093) (lf 1155205)) (node (lf 1532059) (lf 7315497029) (lf 3309923) (lf 1532059)) (node (lf 22542538801160) (lf 14564384981) (lf 22542538801160) (lf 22542538801160)) (node (lf 12282405043) (lf 131407277777063) (lf 12282405043) (lf 12282405043))) (node (node (lf 114361021612172) (lf 499761) (lf 3195139) (lf 114361021612172)) (node (lf 122058542629014) (lf 14027448463) (lf 117659824472116) (lf 122058542629014)) (node (lf 1532079) (lf 68725718556749) (lf 1532079) (lf 1532079)) (node (lf 103915996881045) (lf 8389501005) (lf 103915996881045) (lf 103915996881045))))) (node (node (node (node (lf 1106053) (lf 846777897163456660) (lf 139104127590573) (lf 1106053)) (node (lf 14161191059) (lf 5167947781) (lf 3326211) (lf 14161191059)) (node (lf 29140078370853) (lf 16040714383) (lf 1474612) (lf 29140078370853)) (node (lf 4094009381) (lf 192420910940238) (lf 4094009381) (lf 4094009381))) (node (node (lf 13221601413) (lf 828762948696850582) (lf 1007715) (lf 13221601413)) (node (lf 12147925125) (lf 5839052807) (lf 3260715) (lf 12147925125)) (node (lf 125906229502117) (lf 14698602707) (lf 126459138850916) (lf 125906229502117)) (node (lf 7449600047) (lf 6913040483) (lf 7449600047) (lf 7449600047))) (node (node (lf 13355901063) (lf 16845856923) (lf 140754200363224) (lf 13355901063)) (node (lf 118209782145171) (lf 5369282568) (lf 3277149) (lf 118209782145171)) (node (lf 100616656707719) (lf 52232641372183) (lf 100616656707719) (lf 100616656707719)) (node (lf 401449) (lf 1062977070778040516) (lf 401449) (lf 401449))) (node (node (lf 13758734477) (lf 16980091053) (lf 139105067180221) (lf 13758734477)) (node (lf 103364428988556) (lf 13758931085) (lf 3187075) (lf 103364428988556)) (node (lf 128105521160329) (lf 1794139) (lf 128105521160329) (lf 128105521160329)) (node (lf 837769598330101906) (lf 1071984270166769830) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 1089541) (lf 34088551858198) (lf 138554371571884) (lf 1089541)) (node (lf 1220629) (lf 55531042086981) (lf 3178789) (lf 1220629)) (node (lf 55528894341157) (lf 663629) (lf 126456051843126) (lf 55528894341157)) (node (lf 12685025453) (lf 1827031) (lf 12685025453) (lf 12685025453))) (node (node (lf 7231862348606289805445) (lf 136901614297269) (lf 811059) (lf 7231862348606289805445)) (node (lf 954862087049461892) (lf 127008023109831) (lf 3277119) (lf 954862087049461892)) (node (lf 1368103) (lf 50583239802948) (lf 138553901154406) (lf 1368103)) (node (lf 16040468655) (lf 59930162520133) (lf 16040468655) (lf 16040468655))) (node (node (lf 2751537159) (lf 8389107771) (lf 8389615707) (lf 2751537159)) (node (lf 118209782145159) (lf 1794253) (lf 3244383) (lf 118209782145159)) (node (lf 127005875364007) (lf 51682885550102) (lf 127005875364007) (lf 127005875364007)) (node (lf 1466419) (lf 1062977070777794724) (lf 1466419) (lf 1466419))) (node (node (lf 1695887) (lf 4228309039) (lf 140754468946108) (lf 1695887)) (node (lf 12617678988) (lf 7449747535) (lf 117659019165736) (lf 12617678988)) (node (lf 8560118005452542083208) (lf 6376087635) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 32988906012708) (lf 136904835915945) (lf 32988906012708) (lf 32988906012708)))) (node (node (node (lf 2483200005) (lf 105015777091751) (lf 1648378493358686254) (lf 2483200005)) (node (lf 3556941829) (lf 125907840311429) (lf 3162407) (lf 3556941829)) (node (lf 10773348927599370608644) (lf 5839167571) (lf 117661971955796) (lf 10773348927599370608644)) (node (lf 15906218149) (lf 17248805081) (lf 15906218149) (lf 15906218149))) (node (node (lf 2617434119) (lf 136351858475176) (lf 2056403) (lf 2617434119)) (node (lf 3691175943) (lf 126458200178887) (lf 3162443) (lf 3691175943)) (node (lf 56628540153895) (lf 117112149942421) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040583343) (lf 59380406698020) (lf 16040583343) (lf 16040583343))) (node (node (lf 335881) (lf 8389107757) (lf 138555311210682) (lf 335881)) (node (lf 172041) (lf 6241787981) (lf 3342687) (lf 172041)) (node (lf 1035923583082487942) (lf 972895731106496662) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 3959873587) (lf 60480052543526) (lf 3959873587) (lf 3959873587))) (node (node (lf 96766553849992) (lf 105015844192430) (lf 17249042680) (lf 96766553849992)) (node (lf 14966546575) (lf 14027448519) (lf 1376296) (lf 14966546575)) (node (lf 163831125229612) (lf 16846119067) (lf 163831125229612) (lf 163831125229612)) (node (lf 103916265447589) (lf 1941613) (lf 103916265447589) (lf 103916265447589)))) (node (node (node (lf 11074084997) (lf 100617327796375) (lf 7382859824) (lf 11074084997)) (node (lf 10182981059645083369476) (lf 1630279) (lf 3309863) (lf 10182981059645083369476)) (node (lf 99517145063557) (lf 5839151123) (lf 125358687682646) (lf 99517145063557)) (node (lf 1433647) (lf 17181688024) (lf 1433647) (lf 1433647))) (node (node (lf 11208302727) (lf 16845873339) (lf 1728691) (lf 11208302727)) (node (lf 47832446984199) (lf 4765294601) (lf 3293515) (lf 47832446984199)) (node (lf 10847144907794660253702) (lf 972894631594852500) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 3288719401) (lf 130307766132933) (lf 3288719401) (lf 3288719401))) (node (node (lf 1417357) (lf 16980091067) (lf 68727664902236) (lf 1417357)) (node (lf 1794203) (lf 7315628109) (lf 3342691) (lf 1794203)) (node (lf 26391030841352) (lf 136903762043093) (lf 26391030841352) (lf 26391030841352)) (node (lf 12550840499) (lf 128108608413863) (lf 12550840499) (lf 12550840499))) (node (node (lf 114361021612168) (lf 4161241136) (lf 3227907) (lf 114361021612168)) (node (lf 122058542629006) (lf 14966972615) (lf 125356405981236) (lf 122058542629006)) (node (lf 12483674284) (lf 1567303803656110156) (lf 12483674284) (lf 12483674284)) (node (lf 846777897163571364) (lf 8389500973) (lf 846777897163571364) (lf 846777897163571364))))) (node (node (node (node (lf 1204357) (lf 1499191) (lf 130307497500845) (lf 1204357)) (node (lf 14161207443) (lf 6778691653) (lf 3350935) (lf 14161207443)) (node (lf 55528357437477) (lf 8781650092566125265038) (lf 116560447045686) (lf 55528357437477)) (node (lf 7315234853) (lf 14967070935) (lf 7315234853) (lf 7315234853))) (node (node (lf 11074183301) (lf 855785096552431766) (lf 1007699) (lf 11074183301)) (node (lf 14295408773) (lf 6912794631) (lf 3309867) (lf 14295408773)) (node (lf 125906229436549) (lf 14430134419) (lf 136354743648356) (lf 125906229436549)) (node (lf 11879702695) (lf 194620404039779) (lf 11879702695) (lf 11879702695))) (node (node (lf 13356032135) (lf 9224227824150620029082) (lf 140754200363192) (lf 13356032135)) (node (lf 12282159239) (lf 5369266184) (lf 3293533) (lf 12282159239)) (node (lf 127005875314855) (lf 51682885648454) (lf 127005875314855) (lf 127005875314855)) (node (lf 11879702697) (lf 1062977070778040484) (lf 11879702697) (lf 11879702697))) (node (node (lf 1171591) (lf 1135011022429913260) (lf 141304224653501) (lf 1171591)) (node (lf 10335977612) (lf 15906480269) (lf 3219847) (lf 10335977612)) (node (lf 6789194545579406164104) (lf 6376104027) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1482805) (lf 1071983720075411622) (lf 1482805) (lf 1482805)))) (node (node (node (lf 1409359877) (lf 30239925518358) (lf 1957999) (lf 1409359877)) (node (lf 3556941843) (lf 11953940565911115702276) (lf 3227941) (lf 3556941843)) (node (lf 55528894275589) (lf 1712335) (lf 136351656640566) (lf 55528894275589)) (node (lf 15906250925) (lf 1827023) (lf 15906250925) (lf 15906250925))) (node (node (lf 1105927) (lf 136901614297257) (lf 679987) (lf 1105927)) (node (lf 1237015) (lf 118211393151111) (lf 3350935) (lf 1237015)) (node (lf 30239724216359) (lf 50583239802900) (lf 1884262) (lf 30239724216359)) (node (lf 12819226791) (lf 55531981545509) (lf 12819226791) (lf 12819226791))) (node (node (lf 73735) (lf 68723570860085) (lf 8389615675) (lf 73735)) (node (lf 188437) (lf 1794255) (lf 3277151) (lf 188437)) (node (lf 127005338427527) (lf 119311441649815) (lf 127005338427527) (lf 127005338427527)) (node (lf 3691421747) (lf 1892455) (lf 3691421747) (lf 3691421747))) (node (node (lf 11745222791) (lf 1432179320012849198) (lf 139105000063164) (lf 11745222791)) (node (lf 10403111055) (lf 6375989319) (lf 125355600674856) (lf 10403111055)) (node (lf 8560118009301034107016) (lf 8255168603) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 32988906012692) (lf 136904835899561) (lf 32988906012692) (lf 32988906012692)))) (node (node (node (lf 4630683653) (lf 105015777091735) (lf 131407143362735) (lf 4630683653)) (node (lf 5704425477) (lf 125908377182341) (lf 3211559) (lf 5704425477)) (node (lf 99517413531813) (lf 6107603027) (lf 125358553464916) (lf 99517413531813)) (node (lf 15906349229) (lf 17248805073) (lf 15906349229) (lf 15906349229))) (node (node (lf 4764917767) (lf 136351858458792) (lf 2056371) (lf 4764917767)) (node (lf 5838659591) (lf 117661570228358) (lf 3195211) (lf 5838659591)) (node (lf 56627600613383) (lf 119311307415701) (lf 56627600613383) (lf 56627600613383)) (node (lf 16040452239) (lf 55531914428452) (lf 16040452239) (lf 16040452239))) (node (node (lf 11342520455) (lf 68723570810925) (lf 2072701) (lf 11342520455)) (node (lf 1476558856) (lf 7315529805) (lf 3162467) (lf 1476558856)) (node (lf 1384489) (lf 999917878962077846) (lf 1384489) (lf 1384489)) (node (lf 3691405331) (lf 56631426072614) (lf 3691405331) (lf 3691405331))) (node (node (lf 114358739894408) (lf 516157) (lf 3162371) (lf 114358739894408)) (node (lf 104463940632718) (lf 14966989007) (lf 100067638165556) (lf 104463940632718)) (node (lf 1433773) (lf 1126021967331868826) (lf 1433773) (lf 1433773)) (node (lf 103916265447573) (lf 8389501029) (lf 103916265447573) (lf 103916265447573)))) (node (node (node (lf 13221568645) (lf 105015642742935) (lf 60480387940400) (lf 13221568645)) (node (lf 12147925139) (lf 5839118407) (lf 3162411) (lf 12147925139)) (node (lf 125906229469349) (lf 14430150867) (lf 136353804124246) (lf 125906229469349)) (node (lf 3288719399) (lf 17181688016) (lf 3288719399) (lf 3288719399))) (node (node (lf 13355786375) (lf 12819325083) (lf 137454121795762) (lf 13355786375)) (node (lf 10256777044238822162438) (lf 5436399625) (lf 3342667) (lf 10256777044238822162438)) (node (lf 10847144912193109417990) (lf 117112082825364) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 3288719401) (lf 130307766132901) (lf 3288719401) (lf 3288719401))) (node (node (lf 1679501) (lf 12685058221) (lf 68727664902204) (lf 1679501)) (node (lf 12550627475) (lf 14027432133) (lf 3285391) (lf 12550627475)) (node (lf 26391030824968) (lf 16711885015) (lf 26391030824968) (lf 26391030824968)) (node (lf 12148170899) (lf 1071984270166999238) (lf 12148170899) (lf 12148170899))) (node (node (lf 114361021595784) (lf 1613893) (lf 3252619) (lf 114361021595784)) (node (lf 122058542596238) (lf 16040714439) (lf 126455917625396) (lf 122058542596238)) (node (lf 1417261) (lf 1567320846287716428) (lf 1417261) (lf 1417261)) (node (lf 846777897163571348) (lf 68726792429645) (lf 846777897163571348) (lf 846777897163571348))))) (node (node (node (node (lf 1204359) (lf 34638307581975) (lf 139104127393965) (lf 1204359)) (node (lf 14161240211) (lf 5704818693) (lf 3277077) (lf 14161240211)) (node (lf 29139809902597) (lf 1712209) (lf 117659958689846) (lf 29139809902597)) (node (lf 7315365933) (lf 1827035) (lf 7315365933) (lf 7315365933))) (node (node (lf 13221666949) (lf 855784546461073558) (lf 1007667) (lf 13221666949)) (node (lf 14295670933) (lf 56630687948871) (lf 3326251) (lf 14295670933)) (node (lf 810742502202318980) (lf 981902380739747986) (lf 138553766936676) (lf 810742502202318980)) (node (lf 12819243183) (lf 15504023779) (lf 12819243183) (lf 12819243183))) (node (node (lf 7305658333200028598407) (lf 1548349) (lf 140754200232120) (lf 7305658333200028598407)) (node (lf 14429642887) (lf 181425459019852) (lf 3342685) (lf 14429642887)) (node (lf 127004935774343) (lf 51682885648406) (lf 127004935774343) (lf 127004935774343)) (node (lf 11879686313) (lf 1044961022799544484) (lf 11879686313) (lf 11879686313))) (node (node (lf 13892706439) (lf 1564735) (lf 140754468946156) (lf 13892706439)) (node (lf 12617728148) (lf 5436465223) (lf 100066832859176) (lf 12617728148)) (node (lf 8560118009301034123428) (lf 6241869907) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 33538661834789) (lf 136904835916005) (lf 33538661834789) (lf 33538661834789)))) (node (node (node (lf 2483101701) (lf 34088551759894) (lf 7449927759) (lf 2483101701)) (node (lf 5704425491) (lf 125908377247941) (lf 3309861) (lf 5704425491)) (node (lf 10773132750418941878276) (lf 1712333) (lf 138550679928886) (lf 10773132750418941878276)) (node (lf 12684992677) (lf 14967070935) (lf 12684992677) (lf 12684992677))) (node (node (lf 2617319431) (lf 136901614280873) (lf 67076786634802) (lf 2617319431)) (node (lf 3691175955) (lf 127007486173319) (lf 3178821) (lf 3691175955)) (node (lf 56628003282983) (lf 46734747664404) (lf 2031736) (lf 56628003282983)) (node (lf 11745419407) (lf 59930162274341) (lf 11745419407) (lf 11745419407))) (node (node (lf 2751537157) (lf 4094074925) (lf 16980599003) (lf 2751537157)) (node (lf 1543675913) (lf 14631420108) (lf 3293535) (lf 1543675913)) (node (lf 127005875298439) (lf 999917878962176198) (lf 127005875298439) (lf 127005875298439)) (node (lf 3959857203) (lf 56631493189671) (lf 3959857203) (lf 3959857203))) (node (node (lf 13892706439) (lf 12819325111) (lf 140754468831420) (lf 13892706439)) (node (lf 14966546583) (lf 7449731143) (lf 136350717116456) (lf 14966546583)) (node (lf 385069) (lf 16846151899) (lf 385069) (lf 385069)) (node (lf 29140413874196) (lf 128108541542568) (lf 29140413874196) (lf 29140413874196)))) (node (node (node (lf 4630814725) (lf 101717107859607) (lf 16040706222) (lf 4630814725)) (node (lf 5704687637) (lf 116561924366468) (lf 3227943) (lf 5704687637)) (node (lf 95119098552453) (lf 5704933395) (lf 136353669906516) (lf 95119098552453)) (node (lf 15906218125) (lf 17248755921) (lf 15906218125) (lf 15906218125))) (node (node (lf 4765048839) (lf 12819341499) (lf 1859795) (lf 4765048839)) (node (lf 5838921751) (lf 126457663250566) (lf 3244363) (lf 5838921751)) (node (lf 56628540137479) (lf 118761551708356) (lf 56628540137479) (lf 56628540137479)) (node (lf 8781505959783715618958) (lf 59380406452260) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 11342520453) (lf 12685107381) (lf 68727731888189) (lf 11342520453)) (node (lf 1269907) (lf 6241755205) (lf 3228003) (lf 1269907)) (node (lf 26391030841380) (lf 999917328870719638) (lf 26391030841380) (lf 26391030841380)) (node (lf 11289668611578937106450) (lf 60480052314150) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 936845489046913160) (lf 516145) (lf 3187075) (lf 936845489046913160)) (node (lf 122056126677134) (lf 16040730831) (lf 116560312827956) (lf 122056126677134)) (node (lf 1532077) (lf 68725718605909) (lf 1532077) (lf 1532077)) (node (lf 101716973625493) (lf 7315693645) (lf 101716973625493) (lf 101716973625493)))) (node (node (node (lf 10000375941) (lf 855785096552530086) (lf 7382630448) (lf 10000375941)) (node (lf 14295408787) (lf 6912860231) (lf 3195179) (lf 14295408787)) (node (lf 125905424130181) (lf 14698586323) (lf 138552827412566) (lf 125905424130181)) (node (lf 4228243495) (lf 140752388292816) (lf 4228243495) (lf 4228243495))) (node (node (lf 13355835527) (lf 16845889723) (lf 2039929) (lf 13355835527)) (node (lf 12282159251) (lf 5369282628) (lf 3178845) (lf 12282159251)) (node (lf 100617059377319) (lf 118761551593620) (lf 100617059377319) (lf 100617059377319)) (node (lf 3288703017) (lf 128108474179749) (lf 3288703017) (lf 3288703017))) (node (node (lf 11610988677) (lf 139100905971885) (lf 68727664771132) (lf 11610988677)) (node (lf 12684845205) (lf 15906513101) (lf 3342703) (lf 12684845205)) (node (lf 97318121824393) (lf 16711885013) (lf 97318121824393) (lf 97318121824393)) (node (lf 12550856883) (lf 1071984270166999206) (lf 12550856883) (lf 12550856883))) (node (node (lf 3422724115) (lf 5704884293) (lf 3260675) (lf 3422724115)) (node (lf 999903581216882830) (lf 13893165199) (lf 136351522422836) (lf 999903581216882830)) (node (lf 3288703013) (lf 12839492372788973043788) (lf 3288703013) (lf 3288703013)) (node (lf 828761849185206420) (lf 68726792429613) (lf 828761849185206420) (lf 828761849185206420))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80a299c2a10689 0x486051812104ba 0x80a29ac1d90441 0xd1a29bc0a30236) (w 0x64407145398626 0x1094195453b831e 0xa141db453d88b6 0x25c0f6453f87ea)) (q (w 0xf7a2a1c1cd0a83 0x109c10545458872 0xe341c382ce8a8f 0x152e21683468a93) (w 0x9c2a6c09f0011 0xce22a7c3370672 0xcb22a8c4670866 0x137424c45538626))) (q (q (w 0x15561d183d08933 0x7ba2abc4290769 0x134425d4559839a 0x12ee0b982c7094a) (w 0x129a2adc1dd03f9 0xce2253c173090a 0x10ac1da455d863a 0x1586130846a8abf)) (q (w 0x8922b1c26103f9 0x8bc2224565827e 0x15a61f9846e8acf 0xcba2b5c313065d) (w 0x12940b9456d885a 0x158e0ec8562894b 0x102a2b7c10903d5 0xc742a7457185c2)))) (q (q (q (w 0x11ea2a7c045056a 0x4250857389c2 0xf1c0c9840a8aeb 0x97c0bd45778786) (w 0x15cc25b457984b2 0x7aa2b9c2c70002 0x108c1d9457b839a 0x15fe0ec81fe8afb)) (q (w 0x8221bac0db06e9 0x98c0bd4209839a 0x8f4139425b84b6 0x120a11ec0fd01ee) (w 0x7740444273890a 0xf1c0c685708907 0x8bc08e83c502da 0xcac21483b082db))) (q (q (w 0x9bc0c7817a890b 0x76429a81ff03fa 0x160e0ef843c8b03 0x242adc09d0ab5) (w 0x77c0bd45378a6e 0x161e05185628b0b 0x7b22c4c44f0879 0x70c0ad458b84a2)) (q (w 0x163e1fd845c8b1b 0xb0a2c8c38f06a1 0xa14195459380a6 0x11f423d80008b2b) (w 0x11f6128845e88f7 0x117a2cbc0d901f1 0x14c1604599848e 0x167614284fa8b37))))) (q (q (q (q (w 0x8822cfc2d908b5 0x7ea2d0c14b0b0a 0x5040bd45a383b2 0x169e04b85588b4b) (w 0x168a2bac57502e5 0x8ac2bf45a98246 0x16b621381ec8b57 0x11f623e8251012e)) (q (w 0xec2250c4a102e5 0x12dc16345af8846 0x97412b817a896f 0x16ce212845e8b63) (w 0x7ba2dac4350401 0x63c0fe45b78ada 0x16ee04b81ee8b73 0x14d22dec0d90489))) (q (q (w 0x100c1e245bf8456 0x11dc23a80008b83 0x11de117853688eb 0x7f229bc0b70691) (w 0x36c16745998b32 0x17160e6820c8b87 0x8322e3c08b0671 0xf1a2e4c349085a)) (q (w 0x16c423b45cb852a 0x94422e44778282 0x173e06b80e68b9b 0x1e22e8c0450569) (w 0x109c22f45d380b6 0xd6c2a745d583da 0xa5419f454f8ba2 0xc840f0843c8ba3)))) (q (q (q (w 0x27c06b80888baf 0x176e19081e10bb3 0xd422eec0db01cd 0x90421e45df863a) (w 0x8e413242418486 0x90e18985368473 0xad417d82f30739 0xd742214265808a)) (q (w 0x1462132c3db04ca 0xd741af85210486 0x3e417f85c28bc3 0x56a07cc54901fa) (w 0x17960e185e380a6 0x14822f3c12b09e6 0xce415583110a6e 0x150c04585190a9e))) (q (q (w 0x14c4128829b03da 0x14440e6826508e2 0x14442f085e7028a 0x99614d85e7028a) (w 0x178a2a7c27d067d 0x11dc27945e18256 0x4ac13285030bca 0x14c06a4265808a)) (q (w 0x7bc21583b288ef 0xd2421483d08bcb 0x17a61af84468bcf 0x1ea2f5c4390791) (w 0xe9c1f045ed80d2 0xd3a2f8c3e70bdf 0xe141a745f38712 0xc941a945f58646)))))) (q (q (q (q (q (w 0xe8c1e945f78186 0x10c02282228bf3 0x17ee17e8416808b 0xf7a2fec42907a9) (w 0xfcc23445ff874e 0xe7e1c5839e88d3 0x1172300c3850735 0xfd41db460387ea)) (q (w 0x4ac05682228c0b 0x18261f384488c0f 0xeda0dbc069036d 0x7f4080843508d2) (w 0x52c10f44698406 0x17f62fe83488c17 0x177a306c2a10695 0x9f41da45df86b2))) (q (q (w 0x6400d82028c1f 0x184e06c80e68c23 0xf8230ac2a10691 0x10e40fd4617807a) (w 0x186e21c81fe8c33 0xf22139c2730001 0x1a407e461d831a 0x188609281fe8c3f)) (q (w 0x88a311c1b1043d 0x6b60ec8535035a 0x3f22dcc5b903fd 0x6be1388225035e) (w 0xa84312c3a307a9 0x16060d685808c4f 0xf22314c041043d 0xa14293462b8862)))) (q (q (q (w 0x840c881288c5b 0x17a623885e88323 0x2240c4810001 0x11fc000447988f2) (w 0x11fe24e81728003 0x5ca24ec49f02e5 0x12a40eb41738946 0x127e25982c683af)) (q (w 0xb1a251c4b5058d 0x12f416344a98972 0x12ce26b83a4858f 0xe9225ac4db0749) (w 0x13541d244b989b2 0x124e2718492874b 0x127a23fc4e308fd 0x138c1d2449f89c6))) (q (q (w 0x11e62728478874b 0x128a24ec4e50939 0x138424644a389ca 0x125e2708496891b) (w 0x2259c4e10965 0x13740b9400189ba 0x12a626e84a882e7 0x133a25ec4d10989)) (q (w 0x134424044c589a2 0x124625684908903 0x5b2256c5a10449 0x4242f2416d87da) (w 0x134608483b6899f 0x1356084855f03d5 0x135e0e881cf0ae9 0x11aa26cc14507c1))))) (q (q (q (q (w 0x10cc26dc409032a 0x154419c833f05c2 0x13860e681ec89bb 0xc6c271c2a308f5) (w 0x14a2272c3470696 0x46c0ff455f850a 0x136e26d84668b43 0x15ba2f2c27d0679)) (q (w 0x1f2317c603084e 0xc1c03e4631832e 0x18d601281fa8c67 0x116a31bc19101d5) (w 0x15ca31cc3b30846 0x7b231dc317062a 0x4d42ba456d8ada 0x64c094463d825e))) (q (q (w 0x10d40fd81fd004a 0x11ea31fc46f08d6 0x10d42364641815e 0x191621983528c87) (w 0x2f600084890179 0x113c1c7832306e9 0xc94060808886eb 0xe3e04e80d703ba)) (q (w 0x2bc244c1d50415 0x1926216820a8c8f 0x121a325c06501f9 0x62409444878002) (w 0xb8401482988c9b 0x194605383388c9f 0x194e02982850589 0x192a32ac1310419)))) (q (q (q (w 0x16c039464b818e 0xecc294465780ca 0x190605986408cb3 0xa6232dc3f50761) (w 0x3ac19e82e30046 0x113422f465d814e 0x8040ec82328cbf 0x9c40db46618406)) (q (w 0xff41458484836f 0x197e125865e8cc7 0xff416885af08b5 0x26e243809a8ccb) (w 0x121e019803507a9 0xede16b82db076d 0x11ec261808f06fd 0x11aa1bfc4b70952))) (q (q (w 0xec2333c201086a 0x16bc22e466985b6 0x19ae01480088b5f 0x1982336c14b044d) (w 0x324113466f8c6e 0xb4416a84848ce3 0x1216129857485ab 0x15d60dd81bf0949)) (q (w 0x19ce05382610cc1 0xcaa136c4ab04d9 0x114423644ab862a 0x19de02c80788ceb) (w 0xcaa33cc27d0581 0xd6c19c45578aae 0x284004467b863a 0xf740d881508cfb))))))) (q (q (q (q (q (q (w 0x18d40fe415187c2 0x19fe19280088c6b 0x1e2340c05d01d5 0x9c4305468380d2) (w 0x29c2d881fc8d0b 0x1a2617b84168d0f 0xec2345c0a70401 0xa62346c28107fa)) (q (w 0x4dc106468f85c2 0xbac17383d08d23 0x1a5608081fe8d27 0x43a34bc13f043d) (w 0x9941ef4699830a 0x1a6e042832684cb 0x106a34ec471088d 0xfd42d7469f87ea))) (q (q (w 0x1a8e14282c08d43 0x185a352c3f30795 0x94435046178076 0x103c14f83d08d43) (w 0xa41df81288d4f 0x7fc2dc8128877f 0xf9c1d383c28253 0x188e0d986228d53)) (q (w 0x2fc355c0c50011 0xd4e18e83528d5b 0x17c2357c09d0011 0x18a42df46b1829e) (w 0x2d413945bf83b2 0xb1c27286298162 0xe8c32d46b3896e 0x1ade14283b48d6b)))) (q (q (q (w 0x16a235cc3590ab9 0x32c1a945a984ba 0x1af606282228d77 0x392357c0a30d5d) (w 0xdac19640ef81de 0xe9c21e436b86ca 0x18be128862e8d7f 0x1b0619b80270671)) (q (w 0x80c0fe81dd0cd5 0x6d407e46c3867a 0x17ae2f582008d8b 0xcf2038c07101f9) (w 0xe3403846c78782 0xa541ac833a80e3 0x11c42b0433b863a 0x1b2e1ad83508d93))) (q (q (w 0x110a366c3070731 0x10c1a846cf87ce 0xc741ad86d1869e 0x1b5618084168da7) (w 0x5361f083dd029a 0x110a36bc0c706ad 0x15462a8833f0776 0x102a36cc3210671)) (q (w 0xe9c1e346db832e 0x1b7e1c683988dbb 0xb7c19b843308cd 0x17407442dd85ba) (w 0x163e129858e8dc3 0x1122371c1950815 0x70c20f46e587d6 0x1ba612884608dcf))))) (q (q (q (q (w 0x1642375c25103d5 0x5140b545918646 0x1bb60a2822282d7 0x7f2377c4970279) (w 0x4742bf46f18452 0xac433f457f8452 0x3921a8c35506a2 0x6ac20b467f80ba)) (q (w 0xb6c1b282c68de7 0x1bde1af84428deb 0x4e237cc029024d 0x1bee1e883d50342) (w 0x7fa37ec3a709b1 0x1bfe0ec822b014e 0x19d60bd825b0ce9 0x1c0619080a10905))) (q (q (w 0x7b2381c54b0415 0x71c0b444d789ae 0xf22382c057022e 0xfa437e4405880a) (w 0x2ec32a81108dfb 0x12942508481091a 0x83401b83488cab 0xc4c30a47078176)) (q (w 0x1c2e1fa83b28e13 0x8922d0c0a90b41 0xcf2386c13f04e2 0x52c2ff460f8c1e) (w 0x1c3e21d81fe8bff 0x542388c1550465 0xa5a0a6c441029a 0x1c4e00e844185c2)))) (q (q (q (w 0xf7c38ac2fd0569 0x112238cc4d90e2f 0x91c2b4471b845a 0xb940cb84088ad3) (w 0x1c7e23886f68e3b 0x153a390c4330679 0x7142f647238116 0xbd617a83a08bdb)) (q (w 0x1c9616d82d30841 0x1b6a393c1df0b79 0x8ac2df46db85ca 0x1b2e18e86ca8b7f) (w 0xb52331c3790cc5 0xb4c33242d585a6 0x199c21986c68ccb 0x29c130846b08de))) (q (q (w 0x10cc327833c8d8f 0x9842b0866708de 0xb94204464f814e 0x1c7638e80ea8e53) (w 0x8b4222472b88de 0x158622785608e5b 0x111a397c2e108dd 0x2dc23b44478456)) (q (w 0xc6c05883488e63 0xd841cd47338542 0x1cde15083d08e6b 0x3522f2c3110bc9) (w 0xbc09c4739816e 0x128c26483828e77 0xfde1fb83b08947 0x19f239ec4290502)))))) (q (q (q (q (q (w 0x754106467d8152 0x167c195473f8172 0x54242474186f2 0x1216196832b08be) (w 0x44a3a1c2e90585 0x15f4301474582fe 0xbd41cd457d87ea 0xcc4143863a85eb)) (q (w 0x1d1e22c83f9065a 0x1d260ce81a1083d 0x1bc23a5c359066d 0x94c22f46f183b2) (w 0x15060e785408e9b 0xc3c3a7c30d059d 0x136c20184668ea3 0x1d5621b833c8ea7))) (q (q (w 0x4ea3abc3ed0e35 0x4e23acc4810936 0xf5209cc4810936 0x151411142a5854a) (w 0x5141f483de8eb7 0x1204247475d874e 0xd7434e475f8222 0x1d8621a84668d3b)) (q (w 0x1d8e0cb819501d5 0x1d9624f84bf06f5 0x7ac0f680130ebd 0x5ce0b9826c8ebf) (w 0x1612136c2290b45 0x8b41128221027e 0x15ce13f85728443 0x82a2c2c2290b41)))) (q (q (q (w 0xf922d0c1cd016e 0xf415a45a38256 0x1da6084815c8ecf 0x35236bc2b10dad) (w 0x4cc0ad476b812e 0x1dbe01382968edb 0x1be61e286f90785 0xd1a259c4b3085d)) (q (w 0x192429b47718172 0xd7415a4649816e 0x1d2e18e874a8ee7 0x12ea3bac1e90661) (w 0xa8432444bb84d6 0xaa405d85fc8eef 0x1de6053833e8bfb 0x5723bdc3130b29))) (q (q (w 0x1dfe080877d80a6 0x54a3c0c3810a65 0x137a01dc03b02be 0xae420f4153894e) (w 0xae60e1877c82bf 0x126a26fc2850ad5 0x15b22b5c6fb0902 0xe2c1cd4783812e)) (q (w 0x1e1e01f82b68f0b 0x1c2e1d181090e15 0xec23c4c285065d 0xa3234cc3b50d32) (w 0x15b23c5c2730962 0xe623c6c097050a 0x12aa3c7c38b06b2 0x572255c28506ee))))) (q (q (q (q (w 0x17623c8c105037e 0x176619081e1017e 0x11ea3c9c08f01a9 0x10823cac4a10262) (w 0x70c13d47978386 0x1e6e3bf86608f33 0x116e225836508b5 0x196a3cec0430569)) (q (w 0x3c4039479f850a 0x1e7e1d1879e8f43 0x12a625484c306f9 0x2dc018802f0b91) (w 0x1e9624e84948f47 0xc4c3a047a78276 0x174605285d08e83 0xf4a09bc1370bf9))) (q (q (w 0x10820d1c19f0346 0x2d406a4187830e 0xdc0ad45fd8096 0xbc4174841e8f53) (w 0x1eb617683488f57 0xdf23d7c369085d 0xd14314836b098e 0xcb419782d70692)) (q (w 0x12c3d447b18626 0x1ea631482730692 0x1ece1bb844b08bd 0xdfa3dac0cd0a71) (w 0x165415182d506ca 0xbb404a83130ca6 0xc4c066834906ff 0xb1a3dbc4df0f6a)))) (q (q (q (w 0xc4c3d487b98956 0x70c331808f012a 0x1edc066834905da 0x1ed626f87b50626) (w 0x1ee2337c2610cdd 0x1ede1898345053a 0x1edc1a187430f71 0x18a433784f10cc6)) (q (w 0x22c1d4843f019e 0x1d0e3da84df012a 0x1ee23dbc43f0cdd 0xffc22e47b984e6) (w 0x198c15187b88f77 0xd2417687b709e2 0xea418987430a72 0x137c04780950116))) (q (q (w 0xb543dc47438f6a 0x254176865306fe 0x9dc0ad42d5811e 0xb54098804b041e) (w 0x14e4189853709be 0x67409e42d5816e 0x127a0cec15902ba 0xdf43d884bf05da)) (q (w 0xcb419782d706d6 0x12c06a437f8626 0x56225fc62904e6 0x2d40258349006e) (w 0x44c0b881d68097 0x123c1b4819d085e 0x14c14e86b3092a 0x18a423c8481096a)))))))) (q (q (q (q (q (q (q (w 0xd1405a80b1016e 0xa84143815985ae 0x1ec6226845c83af 0x79419681d7065d) (w 0x75e29c8313068a 0x44c0ad816f0279 0xa84089c19d0e8a 0x11e42408495091e)) (q (w 0x7940eb8095019e 0x2d405880b70e86 0x4f618983450a72 0x5661a282a102b1) (w 0x18a42c982e9058d 0x70c0ae416f8686 0x5bc008c011002e 0xcb4197836b05ae))) (q (q (w 0x5be23b813d0626 0x1d1402541d7819a 0xdae24887a904e6 0x120424a848f0225) (w 0x14c15082a308f2 0xc4c04a808f0692 0x15d434a815c8227 0x120421781cb03a6)) (q (w 0x14c15082a3096a 0x814119838306da 0xbb4045843f0226 0xdac269813d0692) (w 0x5bc04a808f03ae 0x13cc18981e50e86 0xd2415d80d48227 0x9ea09ec313065e)))) (q (q (q (w 0x12942ba85e3033e 0xda421781cf03ce 0x12e425f84c706fa 0xa840ce81030902) (w 0x2c415d8479092a 0x2dc16b8345016a 0x14e4197832d02b2 0xddc35941598626)) (q (w 0xd1426f829d02b2 0xc4c196832f05ae 0x334189832f0022 0xd8436640118a72) (w 0xe041a083430b26 0x4421f8329027a 0x44c04b85028023 0x42c0f840118022))) (q (q (w 0x44279410b849e 0x56604b87888227 0x1ec20b7c2530f75 0x1bbc25041d78496) (w 0xda60a783e083cf 0x36006801302b9 0x4e081824f03e1 0x10721b5c065008d)) (q (w 0x12460de815b0342 0x12e60e081bd0941 0x12fe1bc8377096d 0x1eac1b287250951) (w 0x2e605c8488898f 0x892244c403024d 0x9ac25244d3818a 0x460aa8010894b))))) (q (q (q (q (w 0x11b417287630811 0xa6c1a4469581d6 0x7a60f484608d67 0x140c366c0970659) (w 0x1c960e687068ddf 0xaa37dc4870df5 0x1ba4287402b80b2 0x9d42a3474389ea)) (q (w 0xcac16c874108c2 0x109c0f547418626 0x1ea611481128e8b 0xeac1e784a70969) (w 0x2e439f842f04d6 0x2dc3a0407f80fe 0xd2406782c28757 0xc4c25182ed05d2))) (q (q (w 0x4742f540cf8aa6 0xfcc123877b0a12 0x22c067845b0f66 0xc4c195827d0aa6) (w 0xbb429b42e98226 0x6840af43cf8626 0x9e41078037090a 0x2dc1a4807f04ea)) (q (w 0xdb422d87b30e9a 0xba403fc3cf0946 0x197c2a983130656 0x57e189832b04fe) (w 0x14ac174c3e90db9 0x1dec293811d0542 0x13c429b832b04fa 0xc4c0af850f0022)))) (q (q (q (w 0xf441f4850a82bf 0x142417682f10796 0x7ac08083af0946 0x117c3d984270846) (w 0x13d43a1825107e6 0xcac13e801109ce 0xcaa1e7c31302be 0x197c189832d00fe)) (q (w 0xeac3a1407f879e 0x57c195807f05b2 0x25c280407f8626 0xc4c0af832d00fe) (w 0x33c145852880ff 0x154c04581130afe 0x33e03f83130656 0x1ea4067836d0b31))) (q (q (w 0x154c045807f03b2 0xcac1d4859c819f 0x33c2a980970626 0x1bf430a84fc82bf) (w 0x13ec189829b0686 0xb64066834885b3 0x1fc089809702be 0x33e06785530626)) (q (w 0x154a0afc74508bd 0x1dec293857f0116 0x4406784f100fe 0x1fc366850080ff) (w 0x4ea03fc313019e 0x1204135849b0c2a 0x72c383820b041a 0x2dc08e82610402)))))) (q (q (q (q (q (w 0x5404785110a52 0x1dec196832b0116 0x44c03f80110626 0xcb40458562819f) (w 0x1fc18980cf0f52 0x2ec151834880ff 0x33e1d183b48177 0xe72089c6150a45)) (q (w 0xb6623384db05be 0x1fe189807f0ddd 0x128a174c11d05d1 0x1fc195c36506f2) (w 0x1ca1a1c24305da 0x3ac076825b038a 0x1ca1b6c05901ca 0xd9425143ab80d2))) (q (q (w 0x2dc09e43cf80fe 0x16c06c817a87a3 0x10be12d80eb01ce 0xebc0c2848b0221) (w 0x109c00b845d08ea 0x2c43c181ed03e2 0xebe0088097016a 0x9be138826f02f5)) (q (w 0x4ac29482250b52 0x1bb429683d70aaa 0xbb41788349015a 0x1ea425183d783b2) (w 0x13cc1b283130a06 0x144403f83790022 0x12d637e852c890b 0xc4c1e783af0f59)))) (q (q (q (w 0x1214128807f06f2 0xb5c19743438686 0x158c1eb808b0952 0x13cc03f83650626) (w 0x1ea41a185310022 0x9e426343af8a22 0xd0c1bf801703e2 0xc4c04b832f00fe)) (q (w 0x11e21bfc3af0a06 0x35c2648009005a 0x3ac07380590706 0x23c04b850304c2) (w 0xbb41e8808b012a 0x14c403f83650486 0x14e203fc37f0686 0x4541364343816e))) (q (q (w 0xdfe3b1846c84db 0x14b21d7c30f059d 0x1ea40ec86ed0542 0x4427980ad0a06) (w 0xc4c1a283430a22 0x157a1e7c07f0a72 0xcbc14d82a1096a 0x14441a283cf012e)) (q (w 0x13cc03f83130686 0x184c0bd40118022 0x67c09d407f84b6 0xd0e0a184d28277) (w 0x9ca1e7c2870ae5 0xe721e8c08f012a 0x47436e43d788e6 0x1bf42fd875c890b))))) (q (q (q (q (w 0x9bc2cb817a896b 0x9bc12d837e898f 0x10c421c822704e2 0x17ec13886c486ff) (w 0x442269c4d907be 0x9bc34b41838306 0x7640fe85b90b62 0x13d605f800889e3)) (q (w 0x13ee1f5871707c1 0x112227ec5fb07bd 0x16c4136450187da 0x1ab4112827104de) (w 0x27405180090286 0x6cc2fd426d89e2 0x8941f5854509b2 0x140a278c2230872))) (q (q (w 0xfac222426d84da 0x149e08c85c08a17 0x9b4116822909fd 0x22c197426d8022) (w 0x44297452b8406 0x15ce02a86568aa7 0x3f22cbc40302f5 0x11041e24599834e)) (q (w 0xa8429b459d878e 0x5040e281668b73 0xc4c2dc852c8283 0x16e6150824282cf) (w 0x14aa0b3c1670a21 0xfac2af81410b62 0x154c136831302ce 0xf461e882c68283)))) (q (q (q (w 0x504080853f0a61 0x98423441418a52 0xc4c238832f0116 0x11a60a08553050a) (w 0x2dc238850b0225 0x50423485090626 0xf12089c55304da 0xe9c242816d0e26)) (q (w 0x15c20a0c11d07da 0x9c220416d832a 0x59a220c3c7078a 0x159c23883290282) (w 0x154c136811307da 0x76c08a817a8227 0x15ca0a0c1fd0406 0x44c2814167838e))) (q (q (w 0x1084175841a8227 0x44c117855284db 0x58c0b0807a8227 0x11a614b857685d7) (w 0x16ba089c1130a05 0x944242c3f5050a 0x17322b3c1130a57 0x25c2b8c2510b5a)) (q (w 0x13406a45738226 0x13c60a284f08b83 0xc4c2f5c62d065d 0x14a40898567012e) (w 0x173413e86a48acf 0x132a309c2510f06 0x13ea265c38308f6 0x1d8c20544fb828a))))))) (q (q (q (q (q (q (w 0x11041e383c505c2 0xf141d3852c8c5b 0xfcc0f881010c2a 0x9441f683130ae6) (w 0x15ce0568113012e 0x88232bc5430a21 0x16b4309422184de 0x25c0d784c70232)) (q (w 0xfb4116871b0726 0x15cc32b811304a2 0x11cc2b3811304a2 0x11400445678a62) (w 0x12ee13484ba8ae7 0xcba2d6c6db01d5 0xe1c1d743ad875a 0xebe1d0839b05ea))) (q (q (w 0x9c4113461386c2 0x12d60a284b50d2f 0x159c1a083290c25 0x13ee06284fa8c27) (w 0x14a2352c3ed0e59 0x1b1604b84df89be 0x159c30986a50226 0x44c12886568d9b)) (q (w 0x8b428546578d9a 0xc4c35285ea8a17 0x150c13a85a08bd7 0x195c2f5850f0d9b) (w 0x184c2b38113012e 0x17ae20082ce8acf 0x7140bd461388da 0x1b7612d872a8caf)))) (q (q (q (w 0x3aa252c2690949 0x11c42a946ef848e 0x8b427845678ace 0x12a618584a889e3) (w 0x1e2429486a50a21 0x154c2b380970626 0x159e08986cd0226 0x17c2352c6b307b9)) (q (w 0x1ace20b82b50362 0x14ea366c0b70b89 0x15a4267453b81ae 0x6442da456983e2) (w 0x16f62de817a8b6b 0x12261e18489078d 0x17fa020c04107c1 0x52c2de47078356))) (q (q (w 0x4cc36645bd844e 0x169c0c185428d9b 0x16f613785bc8307 0x11b2389c72702f5) (w 0x6a40e44717889e 0x12b20d4c07d00ea 0x11442cb472784de 0x100c13787128b2f)) (q (w 0x1004233471388da 0x1d0616f84da8e5b 0xb3c0bd84150bfd 0x113c22884010806) (w 0x1d0e12d846b08de 0x1be420683f30839 0xe9c1f381750bfe 0xc1c3b3807a883b))))) (q (q (q (q (w 0x10742f88415036a 0x1d0c0a585ff0e0e 0x14a41f384450462 0x70c18983410f12) (w 0x165c237441d812e 0x14ca2cbc25b08d6 0x9bc30f47078626 0x1b3430a8511015a)) (q (w 0x1c1c1c081750626 0x107429686c50b2e 0x1d04233441d89e6 0x1acc02180f888cf) (w 0x11ba362c4150be2 0x1b3612d817b080e 0x1b34383c14b0d2d 0x52c36285fe8d9b))) (q (q (w 0x11ac3a9825b04de 0x1aca362c3e70e5a 0x17fc1138415018a 0x1ace1f3814b04e2) (w 0xc244c2970911 0x1d0e080815c8e83 0xf7c1ee814f0569 0x11c420e4745882e)) (q (w 0x10d4359441d8a06 0x19d2359c6c50b2e 0x105a336c26f0cda 0x107429746c58dbe) (w 0x21c1b883268e9b 0x77c2c18245010f 0xee0d2803a83bf 0x156a122c1d90b09)))) (q (q (q (w 0xc347437184c2 0x10ec19e83c10d86 0x80c0fe843508da 0x193a2c1c261014e) (w 0x96c38945858d8e 0x1af60a786bc8c9f 0xdc42c381d90012 0x14421b8c41d0456)) (q (w 0xdc42c3c4f30e62 0x2b40d6859686e3 0x137c115861508e2 0xdc420e83130a5a) (w 0x48c13741ad8b0e 0x137e130863e86e3 0x11bc1ce84010e9d 0x6b22b0c2610ac2))) (q (q (w 0x51426941ad8ace 0x161e21a822689a7 0x131a2cbc2fd0f39 0x14ba30fc26f0c3e) (w 0x54c20941ad835a 0x98431b866682a7 0x10740d6808b08e2 0x8ac15c84e68827)) (q (w 0x199c21a81fd0202 0x22c23886c904c2 0x18fe186839c8c6f 0x2dc29c83810ac1) (w 0x10740d6863708e2 0x16d423644138826 0x1076130871d01d6 0x1e6a11ec5990479)))))) (q (q (q (q (q (w 0x6b4045856184c2 0x1d3420984ef0386 0x44e0d680970226 0xad20a0c5790281) (w 0xe1c1cd41ad882a 0x44e00881128737 0x1d7a209c43108d5 0x15a20b8c1710492)) (q (w 0x43426b45698212 0x1df22ccc10b03e2 0x14522dac1c30212 0x44c2da85250e3e) (w 0x13bc38f84e88c6f 0x13fc38f84f68ccf 0x18de08986670c6e 0xbd416e839b059d))) (q (q (w 0xbd61af84710742 0xfc408985b50a2a 0x13bc17a84e88737 0x13da1cdc1130736) (w 0x18dc1cd84ff05ea 0x11c4359439b8226 0x44c1a0871f0a0a 0x1a122dac39b07ce)) (q (w 0x29419e807f0876 0x18de39386ad052a 0xb3c359c30d0731 0x3ac14783350a92) (w 0x98c02d87170792 0xae408086370806 0x14340898517074e 0x16d61cd85b5046a)))) (q (q (q (w 0x16d427783e70ccd 0x1b621cdc39b0226 0x9419f45b5813e 0x1b0e14a85cb0c6f) (w 0x193a363c14b02f5 0x4ac2948223086a 0x5d40ae815b0212 0x10fc11a87270386)) (q (w 0x1b66083819c8d93 0xe6c05680d10d91 0xfc430b807281a3 0x10e4236864f031a) (w 0x53c0328223086a 0x16c07580a50012 0x1c9c0ba85db04c6 0x2b406884f70d93))) (q (q (w 0xe6c21f82350226 0x1c4e342825a81a3 0x1c5e02c80a501d5 0x1b22068c0d108ed) (w 0x1d4403a46c9887e 0x394076c0db01da 0x35402c80a50092 0x13a436480ad0d5a)) (q (w 0x10fc11a811301a2 0x3f2068c5110736 0xf22035c38d00d6 0x10821cdc401051e) (w 0x5a20bfc18502fe 0x69c0bd41858de6 0x142e238850a834f 0xf7c26c87070bf5))))) (q (q (q (q (w 0x5142358413086a 0x10c41d384668d93 0x1a0a3a6c4d3073a 0xc3c12d805d038a) (w 0x1d36364874d0a92 0xe7434482f307c9 0x1c1c1378407059e 0x11bc21a844f0b0e)) (q (w 0x1522209c46b0826 0x104c21a84510d9a 0xc3c2a4441388d6 0x1c62366c61f05d6) (w 0x29419e4719828a 0x10dc1d384db0522 0x31435687190862 0x142c28b83410e9a))) (q (q (w 0x29439544db8226 0x44c28b84130d5a 0x9c436685648827 0x15c03946cd80d2) (w 0x1a436686ad00b2 0x104c12d8263038a 0x142c0a284db07d2 0x2941bf87188827)) (q (w 0x1d121bfc1450006 0x1ac1ca84390bda 0x154137861f044e 0x176c1bf800902ce) (w 0x142c28b8341028a 0xad41f1406b8226 0xe5c16485ed082e 0xe9c23686c10812)))) (q (q (q (w 0x1c1402b8431086e 0x1ac06286ad0e32 0x142c28b81450682 0x17b412d437f8226) (w 0x15c21b86c1072e 0x1ac06286ad0e32 0x142c28b834106fe 0xe54175406b8226)) (q (w 0x59c03287270c3e 0x9bc2c3437f8012 0x1c74075846d00be 0x176c1bf805f814a) (w 0x142c1f48517028a 0x8c390437f8226 0x29438e80eb08da 0x145c1bf86ad072b))) (q (q (w 0xdfe089850b07d2 0x136e12d82630d99 0x2941b6437f86fe 0xdfc35680570d9b) (w 0x44c285851700d6 0xfac38f406b8826 0x44c035850d0a0a 0x47c2e5406b81a2)) (q (w 0xbf40c2437f874e 0x15140f784d90202 0x6160a281cb0872 0x22209c0570011) (w 0x9bc2ed850b82ce 0x89c25a805f80be 0x14360a281130a32 0x10e40c286170e31))))))))) (q (q (q (q (q (q (q (q (w 0x1c1c12d850c830b 0x195a0c2c341030a 0x94074816901b2 0x24382836d00b2) (w 0x9bc08b816a86db 0x31405f8009042a 0x3140a2836c822f 0x103420f416b817e)) (q (w 0xa6c15e81b907c6 0x10b4080834902d2 0x5ac12381ed03e2 0x61405680d50092) (w 0x37c19e416b828a 0x6d407c80f505c2 0x10ec2a2876109b2 0x96c13787070872))) (q (q (w 0x3e6364814504c6 0x35400480490d99 0x61605680c5017e 0x12d413783950a15) (w 0xaf62ed8145044e 0xe4c2a482e1066d 0x10e421d846d09a6 0xce215ec2bd086a)) (q (w 0x6d41c980f501be 0x10e421d854509a6 0x98c12d826f0cda 0x3e40a282bd08ca) (w 0x44c0b584f7030a 0x1e8407440df81a2 0x5840b1825b00b6 0x89c111870704de)))) (q (q (q (w 0x3cc03a40f5828a 0x3a406d87510732 0x1a54055805700b2 0x10d40f081ed048e) (w 0x16407640ab8396 0x96c0cd84d681db 0x16407680e9048e 0x240248051009a)) (q (w 0x2b406280bf01aa 0xd8408580ab01ea 0x1e2055c3e90a2a 0x3a419b80f1072e) (w 0x63420381970532 0x187a074c43b04de 0x58c1c983970c62 0x514074822502c2))) (q (q (w 0x10ec1f4868f066e 0x91c236846b072a 0x3d40e5843503da 0x9d42cc40e987d2) (w 0x2ac0c280e881e3 0x1ac068843f0682 0xe4c30f406b8226 0x243478167066e)) (q (w 0x176c1ca846d08d6 0x3d421a843b09b6 0x1ac27b818507d2 0x144406f80d10226) (w 0x2ae0e781ec80d7 0x734105827509c1 0x1ac28180d1816e 0x364370840880d7))))) (q (q (q (q (w 0x71c0e2817b0cea 0x3a604f85ce81bf 0x113c07ac7510739 0xb3a07cc39d08ce) (w 0xa3c1f083df05fa 0x1144227833d0b4a 0x42e1f483a70866 0x91c26a871309cd)) (q (w 0x1a1436e41618e56 0xcf413e81610a12 0x58616c8433086a 0xb3a0b1c1c30ed1) (w 0x1cb4167416b851e 0xe1c0b5833d0866 0x153c1624185871a 0x136215ec307072e))) (q (q (w 0xb0c13e829b0eaa 0x9f43aa42d9858a 0xb415187190582 0xb6418582c704e6) (w 0x1794160402d8682 0x11b414c872084e7 0xe5438e80eb00c6 0xf82163c25b00fe)) (q (w 0x151406281ad835a 0x52c34281af0872 0xcf414a800886db 0x6bc21d81e1018a) (w 0xb1a0d7c42f0d0a 0x6be0d783f106da 0x10ec0b58685058d 0xe341c38339067e)))) (q (q (q (w 0xa321b6c1af0726 0x35c00443e3895e 0x39c075805907e3 0x42408186548813) (w 0xd7c36784dc886b 0x12d6045846588e2 0xc6439e829d096d 0xe041a3834b09ca)) (q (w 0xfa429480f909a7 0xd1c18c802c81f3 0xc1c184839d0702 0x2207cc0f905b2) (w 0xbac311805503c2 0xaf40db867700f6 0x51416381c500d2 0xd8c16742c787d2))) (q (q (w 0xc2420a805d005a 0xb6415e81b700f2 0x51421781c500d2 0x6ba016c0f9058e) (w 0x58207cc341030a 0x22c07c852909a6 0x8d41b6823500d6 0x22c1a080d3005a)) (q (w 0x1444035808d0126 0x10d2016c06b019a 0xa8c13940f9839a 0x7ac07c87590e4a) (w 0x24c04580d304ea 0x73405b820d011a 0xf342d0826b04d2 0x44c28c802d00d6)))))) (q (q (q (q (q (w 0x44c28c806b096a 0x7403a402d8a06 0x34e18d877080d7 0xabc1f28303008d) (w 0x1d60328074808f 0x3e626a872303e1 0xcda0b0c299066d 0x10a43074185863e)) (q (w 0x9f426841af8622 0x9ce219833683d7 0x17220b0c6c102c1 0x4cc1508299816e) (w 0x5862198160857b 0x11bc235868f04e5 0x582163c1f50152 0x15420b0c46705ba))) (q (q (w 0xeec13942d986be 0xd7c38f846f08d6 0x15d4025848084e7 0x10b40e781d1002a) (w 0x4242b784d503e2 0xbae150859a85bb 0xa9e20782a70aa9 0x140a18dc0a70cdd)) (q (w 0xd8e08081090ce6 0xa8421486fb0695 0xec113436d8a66 0xeee11485828077) (w 0x12c221ac26f0685 0xd8c0ae44678c52 0x70c21f852900a6 0x5c3c5436389e6)))) (q (q (q (w 0x178c0ae830b026a 0x1ccc02982eb0b26 0x44c27981c30542 0x4d629683630752) (w 0x128a1b1c0c5044d 0x1854235c3190e7a 0xa9c31382070c1a 0x1594050814088df)) (q (w 0x93c04981ec8283 0x10b424a849d08f2 0x1834299836d016a 0xaa409c436d8e66) (w 0xd2a09cc5f90aaa 0x3c224ac0b50552 0x1ccc2b540f18126 0xd2224ec3a30542))) (q (q (w 0x2d4154849508d6 0xaa4078849c8553 0xe8c0d18155054e 0x22078c13508de) (w 0x9141a186ad0282 0x3c428885030452 0x3c609a826708de 0x24c0db840d0271)) (q (w 0x166409f81c5011a 0x4e60aa824704b6 0x1940b3872900e5 0x11b406f800900aa) (w 0x4e206fc39501d2 0x37c09cc25b0336 0xa9c2d085110552 0x50c02f858681bf))))) (q (q (q (q (w 0xe5407486ad0012 0xa9c06f82a90272 0x3c409a85a10a22 0x37e21a800880bf) (w 0x4e628883bb0a05 0x4d4078805f0eee 0xbc4265405f8a52 0x18342f380930632)) (q (w 0x2dc06881370a6e 0x187a068c7330542 0x1cdc05684290f02 0x5c2078c2a10bce) (w 0x98c0cc413f839e 0x46420181c700b6 0x126439d40f181e2 0xe0c18584cd0586))) (q (q (w 0x10a418c83d50946 0x506150860d0c2a 0x11ec1e480510cf1 0x100c32784a10862) (w 0x187c0ba817d0232 0x2d409f836d0702 0x10442078141015a 0x1ccc068851101e2)) (q (w 0x4d40aa83a90542 0x144160405f80be 0x128c26484790506 0xd2c18c82f10706) (w 0x2dc09b85370bce 0x4e4068c7330542 0x17e296813500be 0x3c634a84330cb9)))) (q (q (q (w 0x158209ac02d00bd 0x10fc05384f30386 0x53c1b14139826a 0x4d413080f0827f) (w 0x802078c135014e 0xf220a0c46d0782 0x5a20b8c125052a 0x5ec30b85450356)) (q (w 0x7740ed80090b4a 0x42c130814082d3 0x4d408e82e902d2 0x4e41f4837f0a4e) (w 0x29c02f80f1074e 0x58c292405f826a 0x199c37b805300be 0x14ba078c05f0226))) (q (q (w 0xfbc078810b88e2 0xbd427f40f180be 0x42c2c2805f01e2 0xb1c01640f180be) (w 0x11c41af85e908ca 0xc6c016410b81e2 0x1ada078c10b01e2 0xd641a7410b8212)) (q (w 0x17841134135863a 0x50609687948273 0xe620b1c3f30b99 0xe343594169870e) (w 0x68e1c5839c8333 0x6de1d386c707c9 0x9160ec86ad044d 0x98e1d383e707b9))))))) (q (q (q (q (q (q (w 0x1ae2141c16b066d 0x30c04442a9814e 0x1412163c32503c2 0xf1a174c5070226) (w 0x6cc3ad42f187ce 0xc6e0ba814b095a 0xf2a1a1c25104f5 0x7b4080842702c6)) (q (w 0x1e220b1c25103e2 0xd12085c10b0852 0xafa1a7c31906ca 0xf2214fc693053e) (w 0xc5c19643638802 0xdfe17982b686db 0x14f2085c0970215 0x7b213fc27f07f2))) (q (q (w 0x17c21c0c42708ae 0xf821cac3e709fa 0xc3c1d043bb8bf6 0x5860b083a08783) (w 0x178a1e5c1c30d3d 0xd743c243d58266 0x1e24214865a8863 0xa6c09a4435850a)) (q (w 0xe2c19b827d057e 0x1e3c183831d06b2 0x115e1ac8160826b 0xfcc36d86ef08b9) (w 0x11ae064861e88cb 0x120213fc37904fd 0x105a237c08f012a 0x6c61f083dd0362)))) (q (q (q (w 0x187224ac0530ed5 0xd7c19b41898312 0xc6422d83448933 0x116e1c286d0868b) (w 0xb3a24ec4250691 0xe9c155843d06e6 0x5c43718660895b 0x12d61d3857f024a)) (q (w 0xcf4219831f0c25 0xb428b81f703e6 0xc8412044cb8226 0x5ac26544cd8e02) (w 0x113c0bd81b7082a 0xef423644cb88a2 0x175c004814f07c2 0x48c09283a70996))) (q (q (w 0x8ce08e823303e6 0x53c122c26f0489 0x134609284cb8012 0x140a23cc08d08f1) (w 0x1372269c5190ef2 0x14c226ac35f05b2 0xe8c1d983f50bd2 0x8bc372852d0a52)) (q (w 0x8821d9c11d0202 0xd7c1d942218d5a 0xece29785030a32 0xd7c22483bf067d) (w 0x14bc0fc81f3031e 0x7e615e852c831f 0x36c0b587510dbd 0xcfc07580e70322))))) (q (q (q (q (w 0xecc0c7835f014e 0x63e28c852f0a06 0x13cc0c8c1010571 0xece01486368573) (w 0xbe603e82f900e5 0xd0a1dfc62f0a61 0xd7c1d744db8386 0x2404f853a875f)) (q (w 0x15ec28844dd82ce 0x14c426e82510442 0x4041af84710766 0x30406380088443) (w 0x14bc11083ae8183 0x63e28c818f0572 0xb3a110c0a70a31 0xa3c156843d06de))) (q (q (w 0xcdc36886bb0772 0x14440048359063a 0x7bc0e580250ab2 0x27c080808b0a06) (w 0xd52012c5190442 0x146204fc2fd0602 0x13ca012c0250aba 0xd6401242218efa)) (q (w 0x1040a840258a32 0xae615585f28083 0x33e29480cf0a59 0x404067838b06a1) (w 0x1ae419a802904fa 0xa40608519004a 0x502012c5190e96 0x129c37a4029849a)))) (q (q (q (w 0xa740e9845f08ba 0x1c0c324820b0a8e 0x6ec13c81bf04ee 0x17c29881010efa) (w 0x148405b818f0a32 0xa7425141bb804a 0xd1c0dfc34906ca 0x14a40d7c0a7035e)) (q (w 0x11642bd8503023a 0x17c298810105b6 0x196213bc4f3016e 0x11742818423023a) (w 0x6ba19ac1010af6 0x140c08e8529076e 0x40413b833504a2 0x13cc05b805f0a62))) (q (q (w 0xcd608e850284ef 0x40431c86e90a52 0xaec04d8738875f 0x192405c820f006e) (w 0x26e1448275016e 0x2ec13587a50275 0x10ac214820b041a 0x14a406783b5079a)) (q (w 0x151c14e84ba8173 0x16cc22f83490896 0xffc1fe80b90136 0x4040f2811d0a52) (w 0x9dc1d7865f016e 0x17c29881bb09e6 0x63c28c80250a42 0x2e60e686ea8137)))))) (q (q (q (q (q (w 0x14c405c809b0a05 0x94290851900be 0x37a04dc101031e 0x160205cc2290142) (w 0x140c05c82290d5a 0x2e628181150236 0x2ee06681bf0a95 0x2e412881f102be)) (q (w 0x17c298810109e6 0x1df205cc42d0a42 0x14ca067c25105ba 0x130c0ce837b06ca) (w 0x12c24080010936 0x6ba000c053085a 0x117c14480010162 0x10ac1da84270136))) (q (q (w 0x17c29880cf0a06 0x63c01285210a32 0x9e43be40018202 0x4041fe80b90002) (w 0x148428c805f0a62 0x26c288818f004a 0xb6c21680ba8003 0x140c12881f102be)) (q (w 0x14a40c884f3023a 0x17c29881010002 0x63c01285210a32 0x13cc13c877e8003) (w 0x91c28180a70de2 0x109c000845d0b9a 0x148428c805f0a62 0x26c288818f004a)))) (q (q (q (w 0x12e08082208003 0x46c34386ad0e19 0x76402580b98452 0x40400086eb0a06) (w 0x148428c805f0a62 0x26c288818f004a 0x2e60ec80b88097 0x144405c81c309e5)) (q (w 0x1bac281804b0136 0x17c29881010002 0x14640c780250a42 0x39411c80ea8003) (w 0x12e168828c804b 0xbc204dc3090951 0xa5401540b9874e 0xe9c13282628057))) (q (q (w 0xc6c2fd875a8177 0x3041a840cf869a 0x456238845681bf 0xb1208ec751073d) (w 0x74c0a0415f80a2 0x6760e08420831f 0xd5a06cc0d901c5 0x13423d41af8192)) (q (w 0x47c06f405180a2 0x6fe24386908377 0x7060f080c30445 0x1b4c36580810011) (w 0x88601e807483a7 0x19ea11cc06500f1 0xc741ad86c103a6 0x98e0d9841683a7))))) (q (q (q (q (w 0x8e01182e3052d 0x69a132c09308f1 0x168a0c5c2370316 0x70c373815b081a) (w 0x9de1a28764834f 0x7640fe82170905 0xa260d9822684f3 0xf82146c14b0bfe)) (q (w 0xc9400383a70e2a 0x8dc10981fc8577 0x7cc2ce423783b2 0x141d381df0a6a) (w 0x21419283210866 0x8dc15d83de810b 0x20e1d38083010a 0x89c17e80c30569))) (q (q (w 0x8fc00383e107be 0xe9c0ec8083087a 0x14d40fb8440810b 0x21413c80a10102) (w 0x10f4120823b047e 0x20e0ec83a70106 0x65410080a10881 0x52c0bd8123078a)) (q (w 0x21604181d9074e 0x2040efc263044d 0xf7c1f082fd03b2 0x802042c3a7010a) (w 0x65609183c5032a 0x6540bd80bf0519 0x7641d38083010a 0xabc14684168107)))) (q (q (q (w 0xf841ef80858086 0x241d381d9029e 0x6b42ff42378106 0x110410085790296) (w 0xe9c11b8003024a 0x9640bd41ad83b2 0xa4c0ca82010816 0x4941e383c50882)) (q (w 0xf7c2ff814f0012 0x8de04181d9074e 0xe9c09184410329 0x53c1dd419583b2) (w 0x20c0048237074e 0xf14149840a84f3 0xe9c13c8125078e 0xf820d6c195035a))) (q (q (w 0x52c20a828d0f3a 0x8dc0ec83a7035a 0x4942e58008835b 0xf7c0a782378012) (w 0x9e60d68083074e 0xf82146c1250011 0xe9c11b814f010a 0x9e40d6808303b2)) (q (w 0xe9c0418236810b 0x8de1588368835b 0x8041e282590815 0x24013866b0526) (w 0xa341e34279874e 0x52c0ca817b04f2 0x6b404181d907c2 0x9e61d38085046e)))))))) (q (q (q (q (q (q (q (w 0xc8c21e84630815 0x11041498201059e 0x2409283c7078a 0x6b404181d9032a) (w 0x9e415583a7046e 0x10042294083810a 0xf22042c2cb047e 0x7dc163419586e2)) (q (w 0x7de1918588835b 0x494167829306c5 0x9f42cd84f284f3 0xb3c1138401032a) (w 0x7dc13c80090186 0xa6c1f481d9074e 0xaac158808307b6 0x10f406e8452832b))) (q (q (w 0x30c192809d0906 0x19c206ec1d9074e 0x28c100825d04de 0x76406e8009024a) (w 0xb2c158808307b6 0x1b8c1e440dd832a 0x188431a8027055f 0xe9c0e08573024a)) (q (w 0x9e04183db03b2 0x11cc1ce8307057d 0xc8c13e843d06de 0xe9c09282cf0792) (w 0x20c14d83e703b2 0x7060ca80dd0556 0xc9425681ad0791 0xe9c0e08009052e)))) (q (q (q (w 0x37401382b103b2 0x28c0044027832a 0x1b8c3578200835b 0x76406e8027077a) (w 0x9e0ca82b10106 0x127c31483190691 0xc2c18484af0962 0x1df42c980170096)) (q (w 0x144c14d81c30b36 0x20c1f483a909d2 0x158c22940dd804e 0x2040d64195847e) (w 0xb3434d843d032a 0x87c0228223056a 0x20c1ed81d9074e 0x8c0354045804e))) (q (q (w 0x80413086e30792 0xb2400481250146 0x10c15a82f305fe 0x7cc13082ae80d7) (w 0x443be84ea8103 0xe9c05f806a832b 0x802035c02703b2 0xb2414b809d0102)) (q (w 0x1e0028007056a 0x9140c6819700e5 0x3da04ec08307b6 0x2720c6c0db070e) (w 0x28c004803f007a 0x7640138045000e 0x166c275403f874e 0x2740898452813b))))) (q (q (q (q (w 0xb2c193843d047e 0xfc1e4827d052e 0x1ac113829b0146 0x9c06e8045000e) (w 0x76404183e907b6 0x9741374007874e 0x1ac11380070402 0xdc40ec808307b6)) (q (w 0xf6c0ec806b044e 0x10c27a40078106 0x494091826f044e 0xa54040402783b2) (w 0xad416480bf0012 0x9c410f82270086 0xf6c00381d9074e 0x1a2a01fc5b10106))) (q (q (w 0x20c1ed81d9004e 0xf2201fc03f000e 0x12b41478085004e 0x240618701044e) (w 0xc7433e843d0676 0xf6c003803f0562 0x1e04181d9074e 0x9e18e828f0679)) (q (w 0xdcc0138391059d 0x1c061870106ae 0xe9c0ec831d087a 0x89c1808262804f) (w 0x32c0a7835707ca 0x10e054833a807f 0x10c00480a1004d 0x7641d3831d007e)))) (q (q (q (w 0x97c1004027800e 0x52c144403f8246 0x1c0ec817b036e 0x10c01f84528087) (w 0x76438084cd06e6 0x2fc1d385d70142 0x114c1668416808b 0x48c12e820080d7)) (q (w 0x12d4355408183b2 0x11402184530596 0xf9c1d381d9087a 0x49435540858106) (w 0x8fc1008227013b 0x10f402280850476 0x802042c3a703b2 0x53c0db823b051a))) (q (q (w 0x20c040808507b2 0x76421e8045000e 0x5ac19e4081874e 0xfc0db817b082a) (w 0x1c040844f08a2 0x2061d381d9087a 0x1b6c16f80ef0739 0xb3a042c4730dc6)) (q (w 0x7cc1e480850736 0x802042c31f02d6 0x188c20a8085013a 0xe9c0db804302f6) (w 0x1c04183e703b2 0x802040c081008a 0x1140ec84d104ae 0x163427540858102)))))) (q (q (q (q (q (w 0x3760918404813b 0x2161d3828f010a 0x10a0cbc179082d 0x53c1f28197018a) (w 0x1c04280a90012 0xa3c06e82c9008a 0x17c1eb4085874e 0x15e434541978a42)) (q (w 0x1c0ec85830466 0x20c1f380270a3a 0xc0417b819707ae 0x53c1f281b304c6) (w 0xf9c0138007074e 0x9e0ec813f0106 0x80420182590101 0x2a40928171096a))) (q (q (w 0xe9c04280270012 0x11404183e703b2 0x9041b98452804f 0x11619282c7087a) (w 0xf9411381b30b61 0x178c080812b0402 0x70c0ec8045032a 0x20c1f483a7017e)) (q (w 0x32c0ca4045800e 0x7fc31081010012 0x9740d4408183b2 0x8041e48023003a) (w 0xfcc09f8009024a 0x1034373841b060e 0x20410b821507ca 0x9c00381d9074e)))) (q (q (q (w 0x11404183e90386 0x9ec13381388103 0x70c0ec8201048e 0x4e60ef83e4810b) (w 0x24024812b008e 0x404092815d02ae 0x11e00381d9074e 0x4fe12b825d0085)) (q (w 0x11404080470109 0x4fc10040458386 0x2061f484f2808f 0x19da022c0450106) (w 0x16c400481ab036a 0xc1c1f28201018a 0x1df40d3812b0202 0x7641d380530bc6))) (q (q (w 0x9c27481c3000e 0x21605f808307d2 0x2143be8101008d 0x76402284e90386) (w 0x11604183e9004e 0x106c13d87470a61 0xf94113840d04ce 0x69c019812b0612)) (q (w 0x76402980d50bc6 0x13cc28c808b0386 0xfa40138007074e 0x13aa042c0450106) (w 0x55e27480110192 0x55a0b8c0ad08ed 0x22c04280ad08ee 0x9c04183e9008a))))) (q (q (q (q (w 0x48c21985bc808b 0x4fc06b82010112 0x48c265408583b2 0x7640428047024a) (w 0x1640778734808f 0x9c23980c90d5a 0x11e023808307ce 0x216045817109dd)) (q (w 0xb2403c82970311 0x91420b868900b6 0x1abc0a7806507ca 0x11c04287070146) (w 0xf9c0ec83a7008a 0x9c003808307d2 0x3141308408808b 0x13aa023c1710116))) (q (q (w 0x11c042c4e90226 0x9c04183e90192 0x1b141f24047808a 0x178c183812b0e0e) (w 0xd8402981c3034e 0x372044c08503b2 0x10c167825f0e5e 0xd5c22883930712)) (q (w 0x7dc19285f7087a 0x1c01380470112 0x11404183e707d2 0x4e2021c3a703b2) (w 0x7dc13c8009029e 0x1c01380470112 0x11404183e707d2 0x35e02183a703b2)))) (q (q (q (w 0x15e4236840304dd 0x7641ec8415044e 0x35c1c483570866 0x9c02280470112) (w 0xfa400383a707ce 0x6417c40dd8106 0x100c10081c9003e 0x15e4004846d024a)) (q (w 0x3741f2814b029e 0x2241c483570866 0xfa40038027008e 0x764022808307ce) (w 0x1e06b8043074e 0x6628b81130a39 0x1aa200fc43b066d 0x2ea013c2e505c6))) (q (q (w 0x4ec106404387ce 0x11c416c40458416 0x20e2388272808f 0x1352044c32308b5) (w 0x29401540bb88e2 0x35e1d383948057 0x9206ec2850aad 0xe72091c6db0ec6)) (q (w 0xd9422f4125870e 0x98407541398896 0x4fe11786e48277 0x55e027809501a9) (w 0x2435780590275 0x12c1604171871e 0xecc094404b8586 0x62615a81b08253))))))) (q (q (q (q (q (q (w 0x544164800308d1 0x11220cac3a70362 0x46401241978456 0x48c35483c50046) (w 0xc5c1e74025874e 0x466198832d062a 0x1a7a0d3c1410bc5 0x15d425085e30342)) (q (w 0x11bc23d84850496 0x25404780530f22 0x166c01b809c8353 0x6a4029828502aa) (w 0xc5404d409d886a 0x1e2419886530137 0x10720d4c09d050a 0x27428f81a90116))) (q (q (w 0xea408584f902aa 0x104409783d2813b 0xa0433282c4825f 0x6b6148833e8353) (w 0x17020cec3fb0339 0xbfc3c341b78166 0x72616b859e8383 0x146a0efc09d0a25)) (q (w 0xaf429141f38716 0x63e0ea818e8467 0xcfa0eac0a50a99 0x14620f5c45903d6) (w 0x4428c423b8ed6 0x8c4304423f8a42 0x78e0f181f68463 0x1b0a0fbc2490a81)))) (q (q (q (w 0x175c00483e7074e 0x13ec2784241874e 0x92620586f8848b 0x1d5c37e80cf0489) (w 0xf9c1d3822d028a 0x78419286be819f 0xf9c1d382370cd6 0xb24001818883c3)) (q (w 0x2e42bb8193024e 0x6261f383a70d52 0x64627981910171 0x64e238835d0c01) (w 0x114a125c293059d 0x10f437c817708e2 0x2414b832505c2 0x8442c8816b0496))) (q (q (w 0x1c11b86cf0c12 0xaac1ef80c90322 0xd741d383e707ba 0x5d42fd8644846f) (w 0xe9c1e286f903c2 0x17ea0f0c00707ce 0x11c412481b102ea 0x1b3c04f81e105c2)) (q (w 0x644064823706ba 0x144400383e7074e 0x10f404380fe813f 0x84c18083030482) (w 0x105c03586b10422 0x5d40bb85fb01ae 0xe9c2388249010f 0x1b3c00383e70c12))))) (q (q (q (q (w 0x21c37c40d785c2 0x1b3c1d3847101ae 0x21e00383e70c12 0x21c10b85970be1) (w 0x1c0c440878c12 0xc9c002846881af 0x5dc229843d0482 0xad416482cd0492)) (q (w 0xf7c1ee814f0422 0x182423880d7010e 0x1c1f383a70d9e 0x86c10c80fc810f) (w 0xc9c229843d01af 0xa5c124800502ee 0xb2416682ff05f6 0x1c1af87730312))) (q (q (w 0xf9c1ef814f07ba 0x1afa07ec087074e 0x14035832701ae 0xc0c124846902ee) (w 0x52c16482cd0602 0xf9c1d383e10362 0x922035c35f000e 0x17ec0ba86f905c2)) (q (w 0xf9c1d3818900d6 0x27c04380fd000e 0x1dbc075406b8a22 0x8c3c182470e5e) (w 0x2e206bc51304fa 0xd7c02980d70e86 0xb423884eb0386 0x140c04f808700d6)))) (q (q (q (w 0x14440678511000e 0x13641a68244800f 0x8b410f82250872 0x1ae1f5871b028a) (w 0x31405f8413022d 0x1ac11684390dda 0x17ec26c808787d6 0x1ae1f5806b0366)) (q (w 0x514035808707bd 0x3a4004406b87d6 0x1ac28840878e2e 0x133c04581ea80d7) (w 0x10204fc1090c72 0xe2415c8355086e 0x18bc27940418556 0x33e03580070a52))) (q (q (w 0xd7c37f80a70251 0x14fa06bc1d90456 0x1aba07ec5ab0202 0x76407e80ff8d7a) (w 0x35c274822b09da 0x182c133879881af 0x7640fe82470b62 0x76406b80ff0456)) (q (w 0x1c06785030456 0x15a2067c06b0a22 0x10c428940d788e2 0x140c23880d7012e) (w 0x10c428d40d7805a 0xb6016847101ae 0x2141ae81930239 0x1ac0038471005a)))))) (q (q (q (q (w 0x137a016c0cf0a62 0x1ac003802d0456 0x33c29884710a22 0x13ac2b4851a805b) (w 0x111c0458503022a 0xb41af80bb01e2 0x1c067853108e2 0x3e2003c06b0a22)) (q (w 0xe441ab402d8212 0x42c294406b8556 0x3aa05dc4f3010b 0x185c00440cf8b62) (w 0x3e604b813c81af 0xf4207ec5670a41 0x194c16083090546 0x16541bb837900a6))) (q (q (w 0x1cc408985310626 0x1c1f3855f0a52 0x3fe07e84f30a42 0x4262908243000d) (w 0x8142ca81950a51 0x44c1898329000e 0x14c419580fd0a42 0xa7414d80ff0226)) (q (w 0x2dc29c81090a42 0x162a07ec0070a42 0x6c03b40ff839a 0xb8416f80b9024e) (w 0x6d412486f9004e 0x6542fd81750356 0x14a41d383e70086 0x1c10284550216)))) (q (q (w 0x6e0aa81e50652 0x1224167800503c5 0x5e420a86f90802 0x1d02013c3a702ea) (w 0x17ec20b81510592 0xf9c0218027074e 0x3f41948007040a 0x55400d85310176)) (w 0x1b83ca 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1351764),(3,16711999542),(6,26391030702085),(8,8120885333),(9,29140078370836),(12,1139547059529613432),(13,1121523306512949289),(15,118761551593651),(17,14228693133),(18,5111783784386006031063028015112340),(20,2535452245765937192140834678652932),(21,1031441423663169669),(22,7969952762092520382505),(29,69520245214845787398389897),(31,9335083925129450070164),(32,70126220906306276850843816),(33,136905171460325),(34,88859811125191751070040070),(35,1139547610292068500),(37,11953940565910712549380),(40,26642366473),(47,139102516093015),(53,1040449725517127830),(56,113812205592726),(58,114358605643911),(63,139099899265172),(64,128108608659496),(65,1139547610292068540),(66,125350030254121),(67,14295728262),(68,120411020517511),(77,558497486789566545),(78,963825851366547497),(79,534854476883351220476549963817),(85,32989308690452),(92,1121523316177797284),(94,3173083187703512612868),(96,14429642884),(103,99517480468620),(104,6912925751),(105,51682885427219),(107,8560329705969767489668),(108,103366643581068),(110,55531511914532),(111,1040453574210543748),(116,14295728275),(118,85222285705349),(119,122605681148044),(120,1139536064345866327),(122,17181688026),(124,47834460495894),(126,136904701558869),(127,68723168157716),(137,16979255381),(138,1139547610224976085),(140,414377900196921350),(144,101167217877125),(145,138554371375252),(146,17181663440),(151,56631425884201),(154,1761493),(155,56630687752199),(156,68725852823612),(157,139100368830604),(159,1121523315305259177),(160,17531453724441157293981700),(166,5213195832101848433809075872383144),(169,4095636594410358423596),(171,46731995824133),(172,55531042127925),(175,5369266181),(176,1153060608130351317),(177,8560320682276428357652),(179,11611218055),(180,14698610896),(181,1031444175731146949),(182,138554371514557),(183,68727664844845),(184,139102650802310),(185,283758665985802284),(191,5369077797),(193,88255274563518880117227524),(194,120411020501188),(195,43984559145005),(197,12819341489),(198,14698070158),(199,2029371555881054167044),(202,623991906020796509971293847720),(203,1121523865061089461),(204,1769679),(206,68724845813801),(209,17181630672),(211,17531453742457205205123076),(212,68726255362056),(214,972894631258914949),(215,999917328870719671),(219,3691151367),(221,69823915691448472775762085),(223,463924641380319239),(224,15436669071),(228,68727664648261),(233,136904097587413),(234,14295408774),(235,8389492795),(239,963886875268530217),(243,30829748465705265861550086),(244,4612172457768235868181),(249,125359291662422),(251,5704736821),(252,126449676116009),(260,34088551882790),(272,114362565099655),(280,75264155698215794077237416),(281,8486529149602854527017),(284,114361021595783),(285,116551789494280),(286,999899184713875598),(287,14363033721),(301,16980091054),(306,216057591799814),(310,7248404528),(311,12819292332),(315,309517654249960920774779437126),(319,8389304397),(321,8449590689239293116622),(332,47833453879334),(335,56631426146372),(338,56631425810439),(339,56631627538511),(340,14430150837),(348,1040450275608510671),(362,454911396824932393),(372,1139528367697477686),(373,56630687858729),(378,16980582613),(410,125905424130100),(417,68723637919792),(423,51133398310982),(425,972895731307823254),(437,891803995751907463),(438,50583239294995),(442,16980336855),(447,126457864577158),(448,563017579627978772),(455,14429888659),(466,213861857525859),(469,96768768442504),(470,3726688205987186515988),(479,138545243529257),(480,17181638861),(485,68726859538473),(487,3320796782121629925382),(490,56628540211241),(497,14315123807345938309124),(504,10402971780),(507,55531914502212),(535,16979968148),(538,68726255427604),(544,8560320698774942154901),(562,1135037408158392442),(563,178676478173188),(565,122060220588204),(570,213856219611140),(573,218254266122244),(574,68725651447861),(575,213858904293420),(576,222652312633348),(582,3252517),(584,486432743375577096),(585,3186983),(586,46732801286166),(587,3252519),(588,136903493566660),(590,67625804152854),(591,213861052039244),(592,217707194990636),(593,52232842756172),(594,222105577119788),(597,68726255476821),(601,14647264289761727758386),(603,217709342736460),(604,217707195015209),(606,3318109),(607,1783494178157273166),(610,3318111),(611,999899734268543126),(617,118760409825332),(619,18135842856281024290144260),(621,68723637919785),(624,32989040254996),(625,1787976885586771972),(640,1121522215793655977),(661,68726255427637),(665,56631157776466),(666,855785096552554646),(673,46733271162933),(681,16643711061),(684,30240126828564),(685,103366442524819),(687,15301517381),(694,382843355748802580),(696,68726724927508),(702,68726255222820),(704,828762948898046100),(705,139102516609205),(706,140754468642997),(707,1130507972356915350),(709,68723033915412),(711,8389607469),(713,5369282601),(717,4698177577),(723,46732935602212),(724,1031425482020004013),(725,1121496924677243028),(726,138554371440788),(727,563009333827764284),(728,12685058222),(730,14497259667),(731,382843355278901268),(732,56630687998007),(733,46732801359908),(735,1121500773102297223),(737,13826097307),(738,30240126844950),(739,118761551708181),(744,125908578640005),(745,114361021866126),(746,563000534983155732),(748,14295687315),(750,14698381460),(751,122060220833942),(753,3221561382),(755,495452589698629654),(756,139104932765880),(757,1139541013222342862),(758,114360954724488),(759,1044962122512515238),(762,120411020517574),(765,16040648878),(766,47831507435527),(769,68727664844860),(770,68726255288356),(771,828762948695810071),(776,846777897163235461),(780,1022420481855627428),(781,1022418282630906004),(783,122058073014422),(786,56631627399206),(789,1130533264211607716),(790,9298203974172413690020),(791,68726255165481),(793,96766419599441),(796,563009333827960868),(797,3136320334185749331972),(798,31131979875570177766735876),(799,17181688015),(800,218256749289476),(801,139104060145843),(803,4161200147),(805,122060220645511),(806,1026918033095172228),(808,118761551708341),(809,55531042111529),(814,1026937827123232949),(816,9150431836806961201300),(817,68726255427661),(818,68726255394893),(820,454917444675936324),(827,114361021612165),(829,136903627808916),(831,13758578836),(832,13758857364),(833,114361021882508),(838,68726255534157),(842,1139548159980568724),(843,824256600089084054),(844,88255311515560969450618884),(846,139104932782264),(848,68726255288373),(849,55531042029576),(850,71939646596776401702633494),(851,6913015887),(852,1121526065091354820),(854,12282159236),(855,12147925126),(858,68726389776452),(860,14430150804),(864,118761551708293),(871,1153058409308528856),(874,16040845486),(875,1040453574143393927),(876,727939572700690847966047551493),(883,7382630441),(884,68726725247029),(889,16040706225),(900,56630687997974),(901,563006585048571945),(903,950360688592978068),(904,136351858475049),(911,139104932921557),(920,47832447131668),(922,1153057858948612308),(924,47832446959624),(927,47832447107091),(932,5369094183),(933,14430150852),(936,1786065),(938,124808865546388),(945,15906218132),(946,418884249006489676),(948,454892702644117512),(949,46732801130504),(950,463901001410486280),(954,3394583752918373408805),(958,3221561380),(961,46733808074805),(962,17181638871),(964,55531042127892),(966,55531041947701),(967,14430150864),(969,46730720731144),(971,7248412713),(972,4161241129),(975,68726389776469),(977,47832446869511),(979,30829748429675369062522886),(981,6375989296),(983,441403896880578610),(985,68725584339004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6ea013c4710885 0xe9c01284410716 0x9c298852b0a52 0x79407e832906ba) (w 0x6e00d84f307d6 0x18140eb8105034d 0xfd421a8095011e 0x960e185290abe)) (q (w 0xfcc354802300f1 0x107c20d81b5060e 0x10420686f30bf6 0x941f38043032a) (w 0x70c19482050a62 0x1c1ae813f09e6 0x8e07e801b0a06 0x14a432983070741))) (q (q (w 0x13cc01184710d9e 0x140c07e835d027e 0x7406b401b8036 0xe840a68398803b) (w 0x14c160829b0ea2 0xce421b831f0e1e 0x13cc0008007040a 0x6c28c835f027e)) (q (w 0x6c28c827d014e 0x18bc08a85308047 0xae41c2816b0a52 0x8c281835f03a6) (w 0x9600d85190666 0x55429480f1077d 0x1484020c231004f 0x1c1028155004a)))) (q (q (q (w 0x140c00d851906be 0x162c29840258046 0x9427983eb0e3e 0x73400d85190116) (w 0x9600380230a06 0x1d441cc85ed0da9 0x7405b86a50087 0x19ec290800707d6)) (q (w 0xc7c19084370622 0x14641af80250672 0x104279401d8036 0x9433d8521003a) (w 0x8141af80230a06 0x1e00d8519000e 0x146418e835b066d 0x146200ec0070036))) (q (q (w 0x8e00d80070932 0x51c1f5804307bd 0x9c00484f300aa 0xc7c19f84d3014a) (w 0x146401184370642 0x6c00080070172 0x14641af801d0a42 0x6b416740078036)) (q (w 0x7613581528037 0x8e105818f041d 0x146a012c2550051 0x170c072402983be) (w 0x127c1f1404180b2 0x1de11785028087 0x23e2b6827d02c5 0x256240848f0305))))) (q (q (q (q (w 0x10ac21483ad0b75 0xf41bf40b9812e 0x70402d85d300e6 0x1ce09c8382807b) (w 0x140a05dc2a90a05 0x77428140d7814e 0x29e05380ce81e3 0x33e0e4830b0589)) (q (w 0x140a07ec1fb0a05 0x484281410983fe 0x45629a85028217 0x140a08bc22b0a05) (w 0x80c281411d8402 0x28e05185028243 0x140a050c0a10a05 0x2a4281412783ea))) (q (q (w 0x46e08d85028153 0x140a094c2290a05 0x76c281413d83b2 0x52e12b8502827f) (w 0x140a0a6c1e50469 0x1604281414f84c2 0x58e2d8850282a3 0x140a0bac5ab0a05)) (q (w 0x186428141778c22 0x62630d850282f3 0x140a0c7c6510a05 0x19842814191871e) (w 0x65632e85028327 0x140a0d3c5bf0a05 0x161428141ab8b52 0x6c62ad8502835b)))) (q (q (q (w 0x140a0d9c5830a05 0x1abc281403f807e 0x48e0f28122836b 0x140a09dc13b0a05) (w 0x65c281417182e2 0x29e0538502832f 0x6ee04c81070ab1 0x5820e4c10303e1)) (q (w 0x26c162416186be 0x3e0078331065e 0x74e1ac831d0505 0x6520ecc1130a61) (w 0x53c06b86950866 0x56631d8158832b 0x41c215812f09ad 0x4be0f881ed0206))) (q (q (w 0x23e1288097011d 0x76e02c80a301d5 0xf1413e81010b6d 0xada0eec0970786) (w 0xb341ae85f50112 0x30c1ab4089800e 0x1dd406e40c3864a 0xb1417386a281bb)) (q (w 0x7861c6863e83bf 0x43406e866902b1 0x146206ec2850172 0x582086c5210226) (w 0x586086852f08e2 0x1e342d3829f01b9 0x7341d181bf050a 0xbc01b86a281bb)))))) (q (q (q (q (q (w 0x148402f823e806f 0x17c28c416182c2 0x52434b41138226 0x18f415240cb8196) (w 0x73c0e88107025e 0x4be0f681f10856 0x2ce05780b308e9 0x17143b5802f0089)) (q (w 0x60c24584930166 0x11619a84f2805f 0x146a059c50109e5 0x3b4071409d813a) (w 0x1020bbc05902ee 0x28c33b830d061e 0x3140d2800900d2 0x4f4138821f017e))) (q (q (w 0x24051817680d3 0x1a405f80c502c6 0x42c0d8800880d3 0x454138826f02c6) (w 0x174c32680fc817f 0x9bc0b181ab02ce 0x6343a8811504e2 0x1a405f800300ca)) (q (w 0xab41824003827a 0x6d4183840d00de 0x1d8c3cb841b059e 0xdd40e183f3080e) (w 0x5c402d822080d3 0x10cc0d783750ea2 0x1a4236406f8716 0x53c09484f300de)))) (q (q (q (w 0x652034c38b0006 0x43201fc0d7007e 0xfe09e803f00d2 0xa628c80110051) (w 0xb3c2c3840108d9 0x177403f80710292 0x3140a7810d01ae 0xa400c406984de)) (q (w 0x662798069032a 0x64c073802107e1 0x860a781b50276 0x641c580cb098d) (w 0xfc09e8021018a 0x6600181170252 0x28c235805b01c9 0xe2c0c880db0012))) (q (q (w 0x3ec10a80f68043 0x9bc03180a68053 0x1ad4296403f84e2 0x89a031c5310a52) (w 0x3bc0798079034a 0x17433f803f014e 0x4f41ce8125059e 0x6423981e101ae)) (q (w 0xa201fc003022e 0x2406d838700ca 0xfc1878041059e 0x11cc06b85d903c2) (w 0xfe00c8003022e 0x1cd401480650041 0x8608b80db070e 0xf0418781a306c1))))) (q (q (q (q (w 0x78408b8021059e 0xc08b801908e6 0x17c1744003807e 0x18ac23640198a0e) (w 0xa61af81848043 0x119200dc0a50035 0x27c016403f88aa 0x1060e384f2805b)) (q (w 0x13ca034c3ed09e5 0x714279406f845a 0x15e02b84f280e3 0x13ca02ac05509e5) (w 0x4a427940798236 0x27e0a384f280ff 0x13ca052c14509e5 0x50c27940a7823e))) (q (q (w 0x1de03b84f2817f 0xfba062c16509e5 0x5540a640cb82aa 0x39e12885d481cb) (w 0x1a0a077c6070c49 0x1d541e440f380e2 0x127413e8529007e 0x415082eb0e16)) (q (w 0xfd4016403f8652 0x2340e881ee805b 0xc401a80d481f7 0xd616984a28063) (w 0x5600b80150ab1 0xd1a055c24d0155 0x1062085c34905da 0x17ba08ac19d02a6)))) (q (q (q (w 0x61a052c0a50102 0x3c2ac411b8302 0x472007c099002a 0x6d400481cb00f2) (w 0x64405680c70416 0x2661b387ae802b 0xb3a08fc43b0239 0x8e403d805d00ce)) (q (w 0xa2c1fb40678ea2 0x12dc1fc8460824b 0x312094c4bf0f66 0x7209dc21d0316) (w 0x26c198401d84d2 0x4fc07e409b8f12 0x16c020807c827f 0x154063836a80b7))) (q (q (w 0x18ca03ec2b1013e 0x27e20d84190372 0x502048c09106d9 0x31e2f18495015e) (w 0x12542f180af0049 0x9432084b8804b 0x5e42204025892a 0xb0c17786e68287)) (q (w 0x4520a2c0530612 0xd41a341158922 0x112c3cb826d08c2 0x94c2c783fb084a) (w 0x1eac03940358386 0x13c006873880e7 0x34c13a8072801b 0x131413481c30282))))))) (q (q (q (q (q (q (w 0x13e05b8035094a 0x1cfc0ad87a30901 0x2dc01a84a5009e 0x3401181c3001a) (w 0x3605b81c3006a 0x8e02a80570011 0x1712015c0a70055 0xe4423540358c82)) (q (w 0x10042018375059e 0x15405f836a809f 0x15e04083c480ab 0xdf2039c0690889) (w 0x2243a840998132 0x2261ae838b0732 0x16c01e80c30045 0x14ba01ec46b0082))) (q (q (w 0x1c41d540898112 0x30e12a81c8814f 0x34e1c2838903a5 0x36c07b81c106ad) (w 0xa1c0af40db8646 0x50615585ea81ef 0x29c12d80d902f5 0x51e03780b281b3)) (q (w 0x15a042c0850a31 0x99407f4057874e 0x94409c83830992 0xbd42984137826e) (w 0x43429841498a5e 0x5260448149029b 0x2dc09b840f0bcd 0x2dc1a541378542)))) (q (q (q (w 0x22429041558542 0x596003852c82bf 0x57c0b28155026e 0x14a20b3c1490a5e) (w 0x1d420a3c511028e 0xa61d8827d0052 0x15600486ad00a9 0x5a41c682b30036)) (q (w 0xd7c2da80070112 0xa41cc852f0a22 0x5940a383f50746 0x524297835f02ce) (w 0x8e401d80748037 0xb3c0b5805d003e 0x136c0c682670ea2 0x664356800900ca))) (q (q (w 0x16d428880270ba2 0x59c0af800706be 0x6e297801b0292 0x55200fc1e90c71) (w 0x6c28c4027826e 0xee2dc85108053 0xa8402ec3090585 0x1d41e7878280eb)) (q (w 0x2d430f805b0092 0xe5c07c80ad0162 0x51c29480730726 0x1bc102847d06ee) (w 0xec0b282510a56 0x524297802902ca 0x103c373402982be 0xbac05883cf0612))))) (q (q (q (q (w 0x25c1bb85fd0e12 0x57c0b2851908fa 0x14bc01481490036 0x12843d380348037) (w 0x13401882c28053 0xa7418485928063 0x46c0bf81f0806b 0xe9425e80988077)) (q (w 0xb5c088848b091e 0xc5c048832f0f12 0xc405e81d101f6 0x562018c09701ee) (w 0x2e409287490612 0x93c014802f0412 0x150c00781b704ea 0xa60fb8097039a))) (q (q (w 0x5040ee402f8a22 0x1361d38081014a 0xdd4235875100b5 0xc43b580490716) (w 0xbc01480970076 0xdd402685288053 0xa1404d40318a5a 0x25c01780290062)) (q (w 0x148409a85310a32 0x2b414d83528053 0x22c13e80d50b36 0x14c1ac86b90e96) (w 0x91c13e8020805f 0x1e64197808507e6 0x6840cf83170836 0xcc06381e7017a)))) (q (q (q (w 0x146404b849503ee 0x41c08181010bc6 0x1482010c1c30efa 0x14c40148021005e) (w 0x10fc23987848043 0x14841ac84550036 0x14a4040808e8053 0xa429685190a56)) (q (w 0x171c06a40298042 0x7ca018c31d00a6 0xc405685df01a6 0x840148359005a) (w 0x6ec0128542805b 0x136a012c0970156 0x744259403182e6 0x2f425f863b0702))) (q (q (w 0x1d2401983090232 0x6f43be85e3020e 0x30c295827f0062 0x8ec01280970156) (w 0x14c010802d0a32 0x1462010c5210052 0x9604580970d72 0x6dc04a82750c8d)) (q (w 0x144400780dd09c2 0x1d443c7803d0a32 0x941e6838b06ea 0x3e01085210a62) (w 0xf406480db0ea1 0x941c580ff0a22 0x840078521079a 0x88c0278642801f)))))) (q (q (q (q (q (w 0x14440958529048e 0x1db42f18769025e 0x39405681c30026 0x1484298802501aa) (w 0x14c00d8021087e 0x9440974013801e 0x4c29080250186 0x11ea007c021001e)) (q (w 0x14c2009c4970db2 0x8600d800f0226 0x40429680570a51 0x15c40f883f307ea) (w 0x67c1a1402584a2 0x4c25084b90bc6 0x1cc42fe80d50162 0x2ac01280530186))) (q (q (w 0x1a9c25185328027 0xfe41a7842b085a 0x9442b880e703da 0x3c01080130542) (w 0x12dc27182c08027 0x4406780258086 0xa7402e40298036 0xb600881a90eca)) (q (w 0x113418583f90229 0x14c0088029004a 0x1302012c01b006a 0x112c1bd802d00a2) (w 0xfd430182810dd2 0x94400d80110d42 0xc6409c83468053 0x14a402b8025019a)))) (q (q (q (w 0x14b412881230052 0x24c04580110002 0x4c0108455011a 0x152012c01b001e) (w 0x8c0f0802b0566 0x10fc29485d908e6 0xd0411f83cd08aa 0x9e00d80270a22)) (q (w 0xa9c3468277003d 0xa8400883a307ea 0x119c025401f8036 0x7c0138053007e) (w 0x8401282a1047e 0xd04009808b0126 0x3e00d800f0022 0xb3a009c0190a1d))) (q (q (w 0x4a00cc5dd0d02 0x47c0c740138006 0x6e00780d7029e 0xe5c038806d00f5) (w 0x3a4043801b0046 0x35c0a781ad085e 0x14c40078045001e 0x7e00780028037)) (q (w 0x6ca010c02f0035 0x14c421f82050e22 0x84009800f0036 0x1dc0594013801e) (w 0x4c297401b801e 0x17a409380828027 0x1ca010c00f008e 0x14c2012c00f00ee))))) (q (q (q (q (w 0xf1a009c0130042 0x1154040805702da 0x8600780450026 0x9e07880a10211) (w 0xa600780bb0a41 0xe9c02b80210b59 0x35c022801308aa 0xa4068852d001e)) (q (w 0x9e00780268043 0x84009800d0051 0xe00780030a22 0x36007814b027d) (w 0x3c00181430241 0x3c022807700d2 0x860ec85208027 0x422015c00f01f9))) (q (q (w 0x3c08e402d801e 0xc60078120805f 0x2a2019c00f01ad 0x3c0874035801e) (w 0xf6007813c8077 0x54201fc00f029d 0x3c0b14043801e 0x12e0078174808f)) (q (w 0x642026c00f0311 0x3c0d3404f801e 0x156007869880a3 0x6ca02bc00f032d) (w 0x3c08b405b801e 0x1b600781b480bb 0x76a037c00f0145 0x3c03b4073801e)))) (q (q (q (w 0x116007804480eb 0x1fa03bc00f00f1 0x3c00a4079801e 0x561ae801a801f) (w 0xac036843b0dad 0x1d434e40318062 0x19c032823c80f7 0x1cc00780230012)) (q (w 0xe2c01f8375009e 0x19e057879280cb 0x1cc133864b0011 0x13c1c5803f00ca) (w 0xe2c06d80f480cb 0x20e053804680ff 0x1fc060800f00b2 0x38a007c04f0046))) (q (q (w 0x16407680a7008e 0x192c03f806d0012 0xe2c00782670046 0xc316400f809e) (w 0x3c1d3808100db 0x1484022806508e6 0xc2a98518801f 0x384026400f801e)) (q (w 0xe5c023806d01e6 0x43400980250036 0x3c0348075002a 0x11ea007c003008a) (w 0x14c4103812902ae 0xc4123803f04f6 0x1db409881010a5a 0x51438885e302ba)))))))) (q (q (q (q (q (w 0xe2c02980670386 0x3c00185190027 0x5411f852e802b 0xf5429640038006) (w 0x3c00181c3000e 0xb2001c01f0a22 0x752007c03500ee 0x560218223017e)) (q (w 0x5200dc05103a9 0x1b0406f4015807a 0x961ac831d0716 0x582016c0cb00ad) (w 0x122c01d40318006 0xc294403588fe 0x14c409a80308077 0x144403285308063))) (q (q (w 0x1462018c031029a 0xc401d80290f3e 0x112c33287648087 0x94c2c7817f08c2) (w 0xd61fa81d7006a 0x7c02180d10a21 0x148401285188087 0x22022c0430a5a)) (q (w 0x10c296804f00fa 0x184075404d8a42 0xdd401f806b059e 0x5f406c404f80de) (w 0xdc02c80230f4e 0x82c106826b04d2 0x72c21d804f015a 0x1dc01f806f005e)))) (q (q (q (w 0x14b4022804d000a 0xc29485210086 0x10c012852c805f 0x20c03940258a42) (w 0x14a40ef804900b2 0x7404f40378006 0x5bc02c802307ea 0x15421584230416)) (q (w 0xdc25b848d0c82 0x14005855f0956 0x9428c8663009a 0x14a4021802f0a62) (w 0xd2002c5110006 0x66c21280170216 0x11c301857d0b5e 0xfd40f08019048e))) (q (q (w 0x14a402f853108e6 0x2dc00185190066 0x14bc28880050022 0xe409d4005803e) (w 0xf4013802b0012 0x340bd400980f2 0x8c06280710082 0x148415082990256)) (q (w 0x14640008027026a 0x1d400385110a5a 0x1ec298400b800a 0x18a006c0050042) (w 0xc00384550abe 0x2e002800b0062 0x3c02580090035 0x1d428c8001002a))))) (q (q (q (w 0x6002800b007a 0x14a42af86b5001a 0x400280070a5a 0x16c29840018006) (w 0xf2a002c0010e22 0x4b40eb814502a6 0x5740ad81050266 0xfd402981c30a22)) (q (w 0x1464002803b0002 0xa428c4005803e 0x7e402b85108013 0x400380cb06be) (w 0x1400485190006 0x14840098510800b 0x4002852f0022 0xf542884009803e))) (q (q (w 0x240e180070a5a 0x1c1ae802d0002 0x27400180010012 0x2e00180050002) (w 0x2c00480070465 0x2c16a80010006 0x3ba000c0050002 0xf402e87090542)) (w 0x2401d80050a22 0x1c29680010016 0x12 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h36 h44 h52 h58 h59 h63 h64 h79 h100 h110 h112 h120 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u5 := Z3893
  have u69 := Z3894
  have u72 := (R (R (R Z3917 u8 8) u63 63) u127 127)
  have u78 := (R (R (R Z3960 u14 14) u63 63) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u56 := (R (R (R Z4164 u63 63) u120 120) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1339 u122 122),Z2796,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z434 65),(R u36 Z1724 36),Z3325,(R u65 Z434 65)⟩,⟨Z883,(R u101 Z1998 101),Z4048,Z883⟩,⟨(R u21 Z1078 21),Z2382,(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1390 u123 123),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R u65 Z67 65)⟩,⟨Z495,(R u36 Z1773 36),Z3521,Z495⟩,⟨Z926,(R u121 Z2100 121),(R (R Z4132 u63 63) u127 127),Z926⟩,⟨(R u21 Z1142 21),(R u112 (R (R Z2487 u80 80) u110 110) 112),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1490 85),Z3096,(R u65 Z128 65)⟩,⟨(R u79 Z551 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3745,(R u79 Z551 79)⟩,⟨Z969,Z2170,Z969,Z969⟩,⟨(R u56 Z1195 56),Z2586,(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩,⟨⟨(R u78 Z291 78),(R u78 Z1545 78),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u78 Z291 78)⟩,⟨(R u78 Z714 78),(R u101 Z1937 101),Z3854,(R u78 Z714 78)⟩,⟨Z1033,(R (R Z2273 u76 76) u100 100),Z1033,Z1033⟩,⟨(R u121 Z1277 121),(R Z2644 u123 123),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2802 u117 117) u120 120),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z455,(R u36 Z1728 36),Z3427,Z455⟩,⟨Z898,(R u56 (R u36 Z2017 36) 56),Z4057,Z898⟩,⟨(R u85 Z1103 85),(R u112 Z2413 112),(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1422,(R u57 Z2926 57),(R u65 Z71 65)⟩,⟨Z505,Z1785,Z3560,Z505⟩,⟨(R Z932 u81 81),Z2117,(R (R Z4147 u63 63) u127 127),(R Z932 u81 81)⟩,⟨(R u85 Z1158 85),Z2541,(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨Z141,(R u32 Z1501 32),(R (R Z3102 u122 122) u123 123),Z141⟩,⟨(R u79 Z557 79),(R u101 Z1889 101),Z3752,(R u79 Z557 79)⟩,⟨Z979,(R (R (R Z2194 u44 44) u59 59) u171 171),Z979,Z979⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2592 u122 122),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R u32 Z1554 32),(R Z3206 u122 122),(R u79 (R u72 Z334 72) 79)⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R u37 Z1960 37),Z4023,(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨Z1038,(R u37 Z2284 37),Z1038,Z1038⟩,⟨Z1305,Z2677,Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1369,(R u56 Z2813 56),(R u1 Z39 1)⟩,⟨Z469,Z1756,Z3496,Z469⟩,⟨(R Z906 u17 17),Z2064,(R (R Z4064 u63 63) u127 127),(R Z906 u17 17)⟩,⟨(R u85 Z1108 85),(R u79 Z2426 79),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1441 u76 76) u96 96),(R u121 Z2939 121),(R u1 Z92 1)⟩,⟨(R u12 Z516 12),Z1811,Z3641,(R u12 Z516 12)⟩,⟨Z944,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z4167 u63 63) u127 127),Z944⟩,⟨(R u85 Z1168 85),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u32 Z1513 32),(R u121 Z3138 121),(R u36 (R u12 Z156 12) 36)⟩,⟨(R u16 (R u12 Z570 12) 16),(R u37 Z1906 37),Z3756,(R u16 (R u12 Z570 12) 16)⟩,⟨(R Z983 u81 81),(R Z2219 u123 123),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u57 Z1245 57),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z346 79),(R u79 Z1596 79),(R u112 Z3302 112),(R u79 Z346 79)⟩,⟨(R u79 Z764 79),(R u37 Z1972 37),Z4032,(R u79 Z764 79)⟩,⟨(R u21 Z1046 21),(R u101 Z2320 101),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2699 u100 100) u120 120),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1378,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R u65 Z63 65)⟩,⟨Z479,(R (R Z1761 u97 97) u100 100),Z3503,Z479⟩,⟨Z922,(R u57 Z2076 57),(R (R Z4123 u63 63) u127 127),Z922⟩,⟨Z1128,(R u112 (R (R Z2483 u80 80) u110 110) 112),Z1128,Z1128⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1481 85),(R u121 Z2943 121),(R u65 Z116 65)⟩,⟨Z528,(R u36 Z1819 36),Z3666,Z528⟩,⟨(R Z957 u17 17),(R (R Z2166 u110 110) u122 122),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1182,Z2577,Z1182,Z1182⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z1533,Z3178,(R u78 (R u72 Z284 72) 78)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1911 37),Z3773,(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u112 Z2250 112),(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1265 121),Z2627,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R u32 (R u16 Z1620 16) 32),Z3319,(R (R u72 Z403 72) u80 80)⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1988 101),Z4040,(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1066 85),Z2346,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1331,(R u56 Z2767 56),Z1331,Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1340 u122 122),Z2797,(R u65 Z19 65)⟩,⟨(R u65 Z441 65),(R u36 Z1725 36),Z3327,(R u65 Z441 65)⟩,⟨Z894,(R u101 Z2000 101),(R (R Z4049 u63 63) u127 127),Z894⟩,⟨(R u21 Z1081 21),(R (R (R Z2406 u15 15) u48 48) u63 63),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1391 u123 123),(R u57 Z2923 57),(R u65 Z68 65)⟩,⟨(R u78 Z502 78),(R u36 Z1774 36),Z3522,(R u78 Z502 78)⟩,⟨Z927,(R u121 Z2102 121),Z4141,Z927⟩,⟨(R u21 Z1144 21),(R u57 Z2490 57),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1493 85),(R (R Z3099 u122 122) u123 123),(R u65 Z129 65)⟩,⟨Z554,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3746,Z554⟩,⟨Z970,Z2188,Z970,Z970⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z2588 u122 122),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u78 Z293 78),(R u78 Z1546 78),Z3193,(R u78 Z293 78)⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 Z1938 101),Z3866,(R (R u78 Z718 78) u80 80)⟩,⟨Z1035,Z2276,Z1035,Z1035⟩,⟨(R Z1282 u81 81),(R Z2645 u123 123),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2803 u117 117) u120 120),Z35⟩,⟨Z459,Z1729,Z3488,Z459⟩,⟨Z901,(R u56 (R u36 Z2023 36) 56),Z4058,Z901⟩,⟨(R u85 Z1104 85),(R u112 (R u79 Z2415 79) 112),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨Z87,Z1424,(R u57 Z2927 57),Z87⟩,⟨(R Z509 u76 76),Z1808,Z3610,(R Z509 u76 76)⟩,⟨Z936,(R (R (R Z2138 u44 44) u58 58) u170 170),Z4152,Z936⟩,⟨(R u85 Z1159 85),Z2547,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u32 Z1504 32),(R u57 Z3111 57),(R u12 Z149 12)⟩,⟨Z558,(R u101 Z1891 101),Z3753,Z558⟩,⟨Z980,(R (R (R Z2195 u44 44) u59 59) u171 171),Z980,Z980⟩,⟨Z1235,(R Z2593 u122 122),Z1235,Z1235⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R u32 Z1558 32),(R (R Z3207 u110 110) u122 122),(R u79 (R u72 Z335 72) 79)⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R u37 Z1961 37),Z4024,(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨Z1039,(R u37 Z2287 37),Z1039,Z1039⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2682,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1372,(R (R Z2832 u53 53) u63 63),(R u1 Z43 1)⟩,⟨(R u12 Z473 12),Z1757,Z3498,(R u12 Z473 12)⟩,⟨(R Z908 u17 17),(R u57 Z2067 57),Z4114,(R Z908 u17 17)⟩,⟨(R u85 Z1109 85),(R u112 Z2467 112),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1445 u76 76) u96 96),(R u121 Z2940 121),(R u1 Z102 1)⟩,⟨(R u12 Z520 12),(R (R Z1812 u97 97) u100 100),Z3661,(R u12 Z520 12)⟩,⟨Z945,Z2152,Z945,Z945⟩,⟨(R u85 Z1170 85),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u32 Z1515 32),(R (R Z3155 u117 117) u127 127),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u16 (R u12 Z576 12) 16),(R u37 Z1907 37),Z3757,(R u16 (R u12 Z576 12) 16)⟩,⟨(R Z985 u81 81),(R Z2220 u123 123),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u57 Z1248 57),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R Z1601 u96 96) u127 127),(R (R (R Z3312 u96 96) u120 120) u127 127),(R (R u72 Z400 72) u80 80)⟩,⟨(R u79 Z765 79),(R u101 Z1985 101),(R (R Z4033 u63 63) u127 127),(R u79 Z765 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2322 101),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1325,Z2753,Z1325,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1381,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R u65 Z64 65)⟩,⟨(R Z484 u14 14),Z1765,Z3505,(R Z484 u14 14)⟩,⟨Z923,(R u57 Z2080 57),Z4125,Z923⟩,⟨Z1129,(R u112 (R (R Z2484 u80 80) u110 110) 112),Z1129,Z1129⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1482 85),(R u121 Z2944 121),(R u65 Z117 65)⟩,⟨Z532,(R u36 Z1822 36),Z3668,Z532⟩,⟨(R Z959 u17 17),(R Z2167 u122 122),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u32 Z1187 32),Z2579,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R u78 Z1536 78),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1913 37),Z3774,(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2252,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1268 121),Z2630,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3321,(R (R u72 Z404 72) u80 80)⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1995 101),Z4042,(R (R u79 Z774 79) u80 80)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2351 u14 14) u48 48),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1336 u122 122),(R u56 Z2768 56),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1341,Z2798,(R u65 Z21 65)⟩,⟨(R u65 Z447 65),(R u36 Z1726 36),Z3328,(R u65 Z447 65)⟩,⟨Z896,Z2009,Z4054,Z896⟩,⟨(R u21 Z1083 21),(R u112 Z2409 112),(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1392 u123 123),(R u57 Z2924 57),(R u65 Z69 65)⟩,⟨(R u78 Z503 78),(R u36 Z1775 36),Z3524,(R u78 Z503 78)⟩,⟨Z929,(R u121 Z2106 121),Z4145,Z929⟩,⟨(R u85 Z1156 85),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1496,(R (R Z3100 u122 122) u123 123),(R u65 Z130 65)⟩,⟨(R u79 Z555 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3747,(R u79 Z555 79)⟩,⟨Z971,(R (R (R Z2191 u44 44) u59 59) u171 171),Z971,Z971⟩,⟨(R u72 Z1214 72),(R Z2589 u122 122),(R u72 Z1214 72),(R u72 Z1214 72)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z1548 u96 96),Z3199,(R u79 (R u72 Z331 72) 79)⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R u101 Z1941 101),Z3868,(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1036,(R u37 Z2278 37),Z1036,Z1036⟩,⟨Z1288,(R Z2646 u123 123),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2806,(R u1 Z37 1)⟩,⟨(R u12 Z462 12),(R Z1737 u33 33),Z3491,(R u12 Z462 12)⟩,⟨Z903,(R u112 (R u72 Z2046 72) 112),Z4062,Z903⟩,⟨(R u85 Z1106 85),(R u112 (R u79 Z2417 79) 112),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨Z88,Z1429,(R u57 Z2928 57),Z88⟩,⟨Z512,Z1809,Z3613,Z512⟩,⟨Z941,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z4153 u63 63) u127 127),Z941⟩,⟨(R u85 Z1166 85),Z2551,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1507,(R u57 Z3112 57),(R u36 (R u12 Z150 12) 36)⟩,⟨(R u16 (R u12 Z566 12) 16),(R u101 Z1895 101),Z3754,(R u16 (R u12 Z566 12) 16)⟩,⟨Z981,Z2205,Z981,Z981⟩,⟨(R u57 Z1239 57),Z2594,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1579 u15 15) u63 63),(R (R Z3209 u110 110) u122 122),(R u79 Z343 79)⟩,⟨(R u79 Z761 79),(R u37 Z1969 37),Z4026,(R u79 Z761 79)⟩,⟨Z1041,(R u37 Z2290 37),Z1041,Z1041⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2688,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1373,Z2851,(R u1 Z44 1)⟩,⟨(R u12 Z474 12),Z1758,Z3500,(R u12 Z474 12)⟩,⟨Z920,(R u57 Z2070 57),Z4116,Z920⟩,⟨(R u85 Z1111 85),(R u112 Z2469 112),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1446 u76 76) u96 96),(R u121 Z2941 121),(R u1 Z103 1)⟩,⟨(R u12 Z521 12),(R (R Z1813 u97 97) u100 100),Z3663,(R u12 Z521 12)⟩,⟨Z946,Z2158,Z946,Z946⟩,⟨(R u85 Z1171 85),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u72 Z173 72),Z1518,Z3158,(R u72 Z173 72)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 Z1908 37),Z3765,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z989,(R Z2221 u123 123),Z989,Z989⟩,⟨(R u57 Z1251 57),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R u32 (R u16 Z1609 16) 32),Z3317,(R (R u72 Z401 72) u80 80)⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1986 101),Z4034,(R (R u79 Z771 79) u80 80)⟩,⟨(R u85 Z1060 85),(R Z2325 u110 110),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1326,(R u56 Z2764 56),Z1326,Z1326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1384,(R (R u56 (R Z2882 u52 52) 56) u184 184),(R u65 Z65 65)⟩,⟨(R u78 Z491 78),(R u36 Z1770 36),Z3517,(R u78 Z491 78)⟩,⟨Z924,(R u121 Z2093 121),Z4130,Z924⟩,⟨(R u21 Z1130 21),(R u112 (R (R Z2485 u80 80) u110 110) 112),(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1487 85),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u65 Z118 65)⟩,⟨(R Z538 u15 15),(R u36 Z1825 36),Z3670,(R Z538 u15 15)⟩,⟨(R Z962 u17 17),(R (R Z2168 u110 110) u122 122),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u56 Z1189 56),Z2580,(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R u78 Z1543 78),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u78 Z650 78),(R u101 Z1932 101),Z3823,(R u78 Z650 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u112 Z2255 112),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1271 121),(R Z2641 u123 123),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z1712,Z3322,(R (R u72 Z405 72) u80 80)⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1996 101),Z4043,(R (R u79 Z775 79) u80 80)⟩,⟨Z1076,(R (R Z2353 u14 14) u48 48),Z1076,Z1076⟩,⟨(R Z1337 u122 122),Z2770,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1358,Z2799,(R u65 Z25 65)⟩,⟨(R u65 Z450 65),(R u36 Z1727 36),Z3417,(R u65 Z450 65)⟩,⟨Z897,Z2011,Z4055,Z897⟩,⟨(R u21 Z1085 21),(R u112 (R u79 Z2412 79) 112),(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1393 u123 123),(R u57 Z2925 57),(R u65 Z70 65)⟩,⟨(R u78 Z504 78),Z1782,Z3525,(R u78 Z504 78)⟩,⟨(R Z930 u81 81),(R Z2112 u97 97),Z4146,(R Z930 u81 81)⟩,⟨(R u85 Z1157 85),(R u121 Z2516 121),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z139,Z1500,(R (R Z3101 u122 122) u123 123),Z139⟩,⟨(R u79 Z556 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3749,(R u79 Z556 79)⟩,⟨Z972,(R (R (R Z2193 u44 44) u59 59) u171 171),Z972,Z972⟩,⟨(R u72 Z1220 72),(R Z2591 u122 122),(R u72 Z1220 72),(R u72 Z1220 72)⟩⟩,⟨⟨(R u72 Z333 72),Z1553,(R (R Z3205 u110 110) u122 122),(R u72 Z333 72)⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R u37 Z1959 37),Z4018,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1037,(R u37 Z2281 37),Z1037,Z1037⟩,⟨Z1293,Z2675,Z1293,Z1293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u56 Z2812 56),(R u1 Z38 1)⟩,⟨(R u12 Z463 12),Z1755,Z3495,(R u12 Z463 12)⟩,⟨(R Z904 u17 17),(R u112 (R u72 Z2052 72) 112),Z4063,(R Z904 u17 17)⟩,⟨(R u85 Z1107 85),(R u79 Z2421 79),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1435,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z91 1)⟩,⟨(R u12 Z515 12),Z1810,Z3632,(R u12 Z515 12)⟩,⟨Z943,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z4166 u63 63) u127 127),Z943⟩,⟨(R u85 Z1167 85),Z2560,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1511 32),(R u121 Z3137 121),(R u12 Z155 12)⟩,⟨(R u12 Z567 12),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3755,(R u12 Z567 12)⟩,⟨Z982,(R Z2217 u123 123),Z982,Z982⟩,⟨(R u57 Z1242 57),Z2610,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z344 79),(R u79 Z1591 79),(R (R Z3210 u110 110) u122 122),(R u79 Z344 79)⟩,⟨(R u79 Z763 79),(R u37 Z1970 37),Z4031,(R u79 Z763 79)⟩,⟨(R u21 Z1044 21),(R u101 Z2316 101),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2696 u100 100) u120 120),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1375,(R (R (R Z2856 u117 117) u120 120) u127 127),(R u1 Z45 1)⟩,⟨(R u12 Z475 12),(R (R Z1760 u97 97) u100 100),Z3501,(R u12 Z475 12)⟩,⟨Z921,(R u57 Z2074 57),Z4121,Z921⟩,⟨(R u85 Z1112 85),(R u112 Z2478 112),(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1475 85),(R u121 Z2942 121),(R u1 Z104 1)⟩,⟨(R u12 Z522 12),(R (R Z1814 u97 97) u100 100),Z3665,(R u12 Z522 12)⟩,⟨Z956,(R (R Z2164 u110 110) u122 122),Z956,Z956⟩,⟨Z1180,(R (R (R Z2567 u52 52) u58 58) u178 178),Z1180,Z1180⟩⟩,⟨⟨(R u72 Z179 72),(R u78 Z1532 78),Z3168,(R u72 Z179 72)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1910 37),Z3769,(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2222 u123 123),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R Z1256 u17 17),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨(R u72 Z402 72),(R u32 (R u16 Z1614 16) 32),Z3318,(R u72 Z402 72)⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1987 101),Z4039,(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1062 85),Z2335,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1328,(R u56 Z2765 56),Z1328,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1389 u123 123),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u65 Z66 65)⟩,⟨(R u78 Z492 78),(R u36 Z1771 36),Z3519,(R u78 Z492 78)⟩,⟨Z925,(R u121 Z2096 121),Z4131,Z925⟩,⟨(R u21 Z1140 21),(R u112 (R Z2486 u80 80) 112),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1488 85),Z3052,(R u65 Z127 65)⟩,⟨(R u79 Z550 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3742,(R u79 Z550 79)⟩,⟨Z967,(R (R Z2169 u110 110) u122 122),Z967,Z967⟩,⟨(R u32 Z1193 32),Z2583,(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u78 Z290 78),Z1544,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u78 Z290 78)⟩,⟨(R u78 Z703 78),(R u101 Z1934 101),Z3825,(R u78 Z703 78)⟩,⟨Z1021,(R u112 Z2261 112),Z1021,Z1021⟩,⟨(R u121 Z1274 121),(R Z2642 u123 123),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u1 Z414 1),(R u36 Z1723 36),Z3323,(R u1 Z414 1)⟩,⟨(R u79 Z776 79),(R u101 Z1997 101),Z4047,(R u79 Z776 79)⟩,⟨(R u21 Z1077 21),(R Z2354 u14 14),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1338 u122 122),Z2771,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
