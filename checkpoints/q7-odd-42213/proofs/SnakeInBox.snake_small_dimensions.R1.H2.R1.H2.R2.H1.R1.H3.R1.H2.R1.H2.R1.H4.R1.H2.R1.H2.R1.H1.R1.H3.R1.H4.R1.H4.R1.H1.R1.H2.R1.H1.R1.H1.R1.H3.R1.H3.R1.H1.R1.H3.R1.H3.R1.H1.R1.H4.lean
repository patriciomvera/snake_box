import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2506950 : Store4 := (node (node (node (node (node (lf 57349) (lf 16174686353) (lf 14832853205) (lf 3277077)) (node (lf 13758734477) (lf 5704884293) (lf 59380406698052) (lf 3260747)) (node (lf 1777813) (lf 13758931085) (lf 13503584177088541343790) (lf 15435874339)) (node (lf 22542538801160) (lf 1744981) (lf 17114816731) (lf 138552827412566))) (node (node (lf 1409359877) (lf 34638307680295) (lf 53332690001999) (lf 3211553)) (node (lf 2951695233922430500872) (lf 1630279) (lf 60480052543526) (lf 3228003)) (node (lf 104463940632718) (lf 14966989007) (lf 62129789829168) (lf 15435874344)) (node (lf 1532067) (lf 52232641470535) (lf 1153060609606975708) (lf 139653412798566))) (node (node (lf 1543577607) (lf 4501284810151336230938) (lf 17114603743) (lf 3244331)) (node (lf 3422740499) (lf 4765294601) (lf 2056427) (lf 3187075)) (node (lf 29140078370853) (lf 7583965261) (lf 811059) (lf 1597494)) (node (lf 1433647) (lf 123709622509781) (lf 9445881521099197104318) (lf 1433647))) (node (node (lf 2751537159) (lf 1564859) (lf 53332488618016) (lf 3244351)) (node (lf 1237015) (lf 1925327) (lf 139104396091597) (lf 139647641436176)) (node (lf 30239321546759) (lf 1008921229322190992) (lf 16980549845) (lf 16107724912)) (node (lf 1450033) (lf 9224371956933029675162) (lf 3227907) (lf 1450033)))) (node (node (node (lf 286727) (lf 3557187603) (lf 15101305045) (lf 3211543)) (node (lf 9731956871) (lf 5704818693) (lf 9003074085041039229124) (lf 3211601)) (node (lf 155035032051730) (lf 1695823) (lf 140203907735759) (lf 16107462768)) (node (lf 368675) (lf 51132995510293) (lf 68727732019293) (lf 15772418144))) (node (node (lf 2483200005) (lf 34088551858214) (lf 69825364418639) (lf 3178789)) (node (lf 114908697059465) (lf 6912925767) (lf 9076870068535266394310) (lf 3195245)) (node (lf 122058542596238) (lf 16040714439) (lf 132507192107217) (lf 17046683688)) (node (lf 4094042157) (lf 51682885648454) (lf 2089087) (lf 138554572243056))) (node (node (lf 4764917767) (lf 68723570860085) (lf 140202699579599) (lf 3178801)) (node (lf 1220629) (lf 4698177544) (lf 62129722662957) (lf 10939924496)) (node (lf 55528088969221) (lf 6510223377) (lf 2056437) (lf 15301640246)) (node (lf 4228243495) (lf 123159866687700) (lf 141304359002337) (lf 4228243495))) (node (node (lf 2751602697) (lf 2089151) (lf 1153045214564942040) (lf 3350935)) (node (lf 1252047976952643590) (lf 1679437) (lf 8855504637150434525356) (lf 1335348)) (node (lf 56628003266567) (lf 1728595) (lf 16577781975) (lf 123159530176596)) (node (lf 26941055115281) (lf 68725718605909) (lf 3318163) (lf 26941055115281)))) (node (node (node (lf 1335429) (lf 102266595197074) (lf 139103053717709) (lf 3326231)) (node (lf 11745222791) (lf 11953940565911115702276) (lf 9003074083391570215076) (lf 3244381)) (node (lf 1532059) (lf 6375989319) (lf 8855513644349823500462) (lf 17046986878)) (node (lf 483363) (lf 50583239688212) (lf 68727664902236) (lf 126459138850916))) (node (node (lf 13221568645) (lf 1531963) (lf 123710025195735) (lf 3326245)) (node (lf 936845489248256136) (lf 56630687883271) (lf 9076870068535266164902) (lf 3162479)) (node (lf 319523) (lf 16040714383) (lf 141303419314385) (lf 14362001460)) (node (lf 7315365933) (lf 135804653084887) (lf 69826438225983) (lf 7315365933))) (node (node (lf 11208351879) (lf 1423205656064114732) (lf 9371954918371161194702) (lf 3326257)) (node (lf 1243039678052057092) (lf 745551) (lf 68726792429645) (lf 13087408144)) (node (lf 88255274378863047984037892) (lf 132506252353743) (lf 2023651) (lf 16912449590)) (node (lf 4058562945784431820814) (lf 8255152219) (lf 141304224686305) (lf 4058562945784431820814))) (node (node (lf 1155085) (lf 2105535) (lf 1859683) (lf 3293509)) (node (lf 1761431) (lf 6241755205) (lf 62129856897103) (lf 14227767331)) (node (lf 88859811120685952352403462) (lf 6107619411) (lf 8389615675) (lf 131955623329876)) (node (lf 11215841098488869093392) (lf 68725718556749) (lf 3211529) (lf 11215841098488869093392)))) (node (node (node (lf 1335443) (lf 32988906012708) (lf 9298167940976811344076) (lf 3277083)) (node (lf 1187857) (lf 125908377182341) (lf 61029808365607) (lf 3318163)) (node (lf 14765211796) (lf 6375989263) (lf 62129856946225) (lf 14227767336)) (node (lf 1532077) (lf 9002984002601856041108) (lf 141304224719069) (lf 139653278580836))) (node (node (lf 13221666949) (lf 8254890043) (lf 140202833862871) (lf 3309863)) (node (lf 1812111379) (lf 127008023044231) (lf 16108036324) (lf 3309935)) (node (lf 1368227) (lf 7583965263) (lf 1007715) (lf 1925172)) (node (lf 11611185293) (lf 9076798002144061571222) (lf 69826371108926) (lf 11611185293))) (node (node (lf 13356032135) (lf 1432179320012849198) (lf 53332689952801) (lf 3309885)) (node (lf 1220741) (lf 1794253) (lf 13429788193594314162220) (lf 125353990062096)) (node (lf 1368103) (lf 123709085556881) (lf 2056403) (lf 15033983072)) (node (lf 12819226767) (lf 14967087323) (lf 1157564759124345056) (lf 12819226767))) (node (node (lf 11611021453) (lf 1630403) (lf 1876069) (lf 3342663)) (node (lf 1237141) (lf 14027432133) (lf 69826438291535) (lf 15033172003)) (node (lf 22542605918217) (lf 14698586323) (lf 13946306041455445753914) (lf 125358687682646)) (node (lf 132503030849681) (lf 123709890978005) (lf 3244303) (lf 132503030849681))))) (node (node (node (node (lf 155653) (lf 1466419) (lf 16980353243) (lf 3293461)) (node (lf 918828891648401540) (lf 6778626117) (lf 59380406698020) (lf 3293515)) (node (lf 1777801) (lf 15906611405) (lf 13503584176538181550126) (lf 15436374118)) (node (lf 26391030841352) (lf 51132995625029) (lf 17114816699) (lf 139652339056726))) (node (node (lf 2483101701) (lf 34638307680279) (lf 69825498701911) (lf 3244321)) (node (lf 2951695242168969052172) (lf 5839118407) (lf 56631426072614) (lf 3309923)) (node (lf 122056126677134) (lf 16040730831) (lf 508967238280806448) (lf 1925160)) (node (lf 1053944579064430754) (lf 52232641470487) (lf 1153060609606910172) (lf 16108052592))) (node (node (lf 2617319431) (lf 12819325083) (lf 140202699612375) (lf 3260715)) (node (lf 5570224147) (lf 5436399625) (lf 1941613) (lf 3219847)) (node (lf 55528357437477) (lf 5436448785) (lf 679987) (lf 14227767350)) (node (lf 3288719399) (lf 14564384981) (lf 9445881518900173848766) (lf 3288719399))) (node (node (lf 22541129293829) (lf 17114325179) (lf 123709890961617) (lf 3277119)) (node (lf 47832446984211) (lf 1794243) (lf 139104396091565) (lf 327715)) (node (lf 56628540153895) (lf 1080978823360118928) (lf 16443547861) (lf 16913031292)) (node (lf 26941189333009) (lf 1810525) (lf 3252619) (lf 26941189333009)))) (node (node (node (lf 286739) (lf 3959873587) (lf 139103322218701) (lf 3227927)) (node (lf 11745239183) (lf 6778560517) (lf 9003074085041039229092) (lf 3227987)) (node (lf 155037179535378) (lf 5436465223) (lf 140203907735727) (lf 16912449571)) (node (lf 483373) (lf 50583239802948) (lf 68727732019261) (lf 131956428636256))) (node (node (lf 4630683653) (lf 34088551858198) (lf 12913153249393756520526) (lf 3195173)) (node (lf 792713258540826760) (lf 5839052807) (lf 9076870068535266394278) (lf 3244397)) (node (lf 19327623184) (lf 13893165199) (lf 132507192107185) (lf 442420)) (node (lf 7315267629) (lf 51682885648406) (lf 69827243663455) (lf 139654083887216))) (node (node (lf 4765048839) (lf 68723570810925) (lf 14967038159) (lf 3211569)) (node (lf 46732801122323) (lf 5369282568) (lf 68727060930637) (lf 9664004112)) (node (lf 55528894341157) (lf 7583965201) (lf 2007267) (lf 15435874358)) (node (lf 7449468967) (lf 1794139) (lf 17249067261) (lf 7449468967))) (node (node (lf 9740061023700435124228) (lf 17114325179) (lf 1153045214564942032) (lf 3178821)) (node (lf 1237139) (lf 5436448837) (lf 9298240007368015970476) (lf 442403)) (node (lf 56628540137479) (lf 5839167571) (lf 2056315) (lf 125358553464916)) (node (lf 62125695672361) (lf 53332555767885) (lf 3326211) (lf 62125695672361)))) (node (node (node (lf 1597573) (lf 33538661834773) (lf 14832804045) (lf 3162395)) (node (lf 13892706439) (lf 125908377247941) (lf 9003074085041038983332) (lf 3277149)) (node (lf 1794203) (lf 7449731143) (lf 9372026984762365821102) (lf 426024)) (node (lf 1342104577880981538) (lf 9003002018649834406084) (lf 68727664902204) (lf 15772450916))) (node (node (lf 11074117765) (lf 4228358203) (lf 140202833862875) (lf 3211559)) (node (lf 936845489248239752) (lf 12027736550504854511622) (lf 9076870067985174806694) (lf 3211631)) (node (lf 417827) (lf 8781650092566125265038) (lf 8892402629997261095088) (lf 15033172020)) (node (lf 3984766962290204639244) (lf 135804653068487) (lf 69827176546398) (lf 3984766962290204639244))) (node (node (lf 13355835527) (lf 1564735) (lf 1843297) (lf 3162419)) (node (lf 1220755) (lf 181425459019852) (lf 68726792429613) (lf 116557896908816)) (node (lf 88255274414894044026257412) (lf 123709085573265) (lf 2023635) (lf 17046683702)) (node (lf 12819226791) (lf 6376087635) (lf 17249050865) (lf 12819226791))) (node (node (lf 1207006484530044932) (lf 2105521) (lf 6913040483) (lf 3211591)) (node (lf 14429642887) (lf 7315497029) (lf 62129856897071) (lf 14228414548)) (node (lf 127005338427527) (lf 5839151123) (lf 8523833435) (lf 138552693194836)) (node (lf 11216124826914795126800) (lf 12839366271999406669900) (lf 3260685) (lf 11216124826914795126800)))) (node (node (node (lf 1597587) (lf 32988906012692) (lf 1826911) (lf 3293467)) (node (lf 26940249612297) (lf 954875284410613892) (lf 56631493189671) (lf 3342687)) (node (lf 14765211788) (lf 7449731087) (lf 62129856716849) (lf 14362001448)) (node (lf 1925293) (lf 9003002017000365523092) (lf 141304224653533) (lf 15772467302))) (node (node (lf 13221798021) (lf 4228341811) (lf 15101321431) (lf 3326247)) (node (lf 3422724115) (lf 963883583311200390) (lf 1941739) (lf 3342703)) (node (lf 1466531) (lf 62128917192783) (lf 1007699) (lf 16107044916)) (node (lf 15906218149) (lf 9076770979996205891734) (lf 9445881521099734106334) (lf 15906218149))) (node (node (lf 7305658333200028598407) (lf 1432213954964701238) (lf 53332622934096) (lf 3326269)) (node (lf 1745045) (lf 1925325) (lf 13429788191944442740780) (lf 15771762704)) (node (lf 30239724216359) (lf 132505178579089) (lf 1859795) (lf 15302418532)) (node (lf 16040583343) (lf 14832853203) (lf 3162371) (lf 16040583343))) (node (node (lf 13758505101) (lf 1728707) (lf 59930162520101) (lf 3162443)) (node (lf 1777815) (lf 14832771277) (lf 69826438291503) (lf 15033720928)) (node (lf 26940786663433) (lf 14295916691) (lf 17114833147) (lf 126458199326806)) (node (lf 11879686289) (lf 139103322218715) (lf 3293455) (lf 11879686289))))) (node (node (node (node (lf 286725) (lf 3691421747) (lf 123709890928845) (lf 3326229)) (node (lf 1171471) (lf 5167947781) (lf 55531914428452) (lf 3342667)) (node (lf 118757323341960) (lf 14832738445) (lf 140203907735783) (lf 1925283)) (node (lf 26391030824968) (lf 51132995624981) (lf 9372081034554964132026) (lf 125359358771296))) (node (node (lf 4630585349) (lf 30239992635415) (lf 69825498701903) (lf 3293473)) (node (lf 79724190736521) (lf 6912860231) (lf 60480052314150) (lf 3342691)) (node (lf 122058542629014) (lf 14027448463) (lf 62129789599792) (lf 16107044904)) (node (lf 1417261) (lf 47834326425623) (lf 1139548161054703836) (lf 16913358972))) (node (node (lf 4764803079) (lf 12550824091) (lf 14967070935) (lf 3309867)) (node (lf 3025491222364862709779) (lf 5436383241) (lf 68727060930661) (lf 3309947)) (node (lf 29139809902597) (lf 62128917192781) (lf 67076786634802) (lf 14362001462)) (node (lf 4228259887) (lf 15101272279) (lf 9408965512754617893054) (lf 4228259887))) (node (node (lf 1140924421) (lf 1564847) (lf 141302345474257) (lf 3309887)) (node (lf 47832446984199) (lf 1925339) (lf 139104127590605) (lf 1335336)) (node (lf 56627600613383) (lf 1080987069898670224) (lf 17114783975) (lf 17047249022)) (node (lf 62125695688745) (lf 53332555817045) (lf 3260675) (lf 62125695688745)))) (node (node (node (lf 1161947396767268868) (lf 3691405331) (lf 15101305037) (lf 3277079)) (node (lf 13892722831) (lf 55531042086981) (lf 8707908163813707907236) (lf 3277139)) (node (lf 155037179789339) (lf 6376005711) (lf 140203773452495) (lf 16912769148)) (node (lf 385059) (lf 50583239802900) (lf 68727731888189) (lf 138553498501216))) (node (node (lf 4630814725) (lf 30239925518358) (lf 12913288357932669026382) (lf 3227941)) (node (lf 936828446616682632) (lf 6912794631) (lf 8781695141208057757862) (lf 3309933)) (node (lf 19328139297) (lf 16040845519) (lf 132507192074417) (lf 1597492)) (node (lf 4094009381) (lf 47834259308566) (lf 69827243663423) (lf 139654889193596))) (node (node (lf 10134560903) (lf 1423171021246464044) (lf 17114587351) (lf 3244337)) (node (lf 46732801122309) (lf 5369266184) (lf 68727060930605) (lf 9664102416)) (node (lf 55528894275589) (lf 62128917192721) (lf 2007251) (lf 1925174)) (node (lf 4228243471) (lf 6376104027) (lf 17249067249) (lf 4228243471))) (node (node (lf 9731907719) (lf 17114325167) (lf 1153045214564909264) (lf 3195205)) (node (lf 14429642899) (lf 6241787981) (lf 1957999) (lf 1335350)) (node (lf 88858040197222780681601030) (lf 6107603027) (lf 8523849851) (lf 126458065109076)) (node (lf 62125695672337) (lf 68725987057749) (lf 3350935) (lf 62125695672337)))) (node (node (node (lf 1335431) (lf 29140480991253) (lf 16980353237) (lf 3195163)) (node (lf 13892968591) (lf 117111747289221) (lf 1892455) (lf 3342685)) (node (lf 14832328845) (lf 5302181903) (lf 1974385) (lf 442408)) (node (lf 1433773) (lf 8117540287063797563540) (lf 68727664771132) (lf 131956697071716))) (node (node (lf 13221601413) (lf 4094124083) (lf 15101321435) (lf 3227943)) (node (lf 1204243) (lf 127008023109831) (lf 132506789404901) (lf 3244399)) (node (lf 811043) (lf 1712209) (lf 9445818464107209818288) (lf 15301640244)) (node (lf 11879686285) (lf 9076798002144061571270) (lf 69827176546366) (lf 11879686285))) (node (node (lf 11208417415) (lf 69823216705591) (lf 53332690051153) (lf 3178813)) (node (lf 14295408787) (lf 1695949) (lf 13429788193594314358860) (lf 117657408552976)) (node (lf 125905692565637) (lf 132505178595473) (lf 2023603) (lf 14228676692)) (node (lf 11745419407) (lf 8255168603) (lf 17249050849) (lf 11745419407))) (node (node (lf 9731940485) (lf 17181425840) (lf 1594330349893869602) (lf 3227975)) (node (lf 14429642899) (lf 7315628109) (lf 69826572574799) (lf 14362001443)) (node (lf 95668720124038) (lf 12470404365078758055954) (lf 8523833403) (lf 139652204838996)) (node (lf 11879702673) (lf 12839492374438441861196) (lf 3293453) (lf 11879702673)))) (node (node (node (lf 873787397950718084) (lf 29140413874196) (lf 53332690034775) (lf 3326235)) (node (lf 1771031555610981269512) (lf 1026932878448541828) (lf 61029808136231) (lf 3162467)) (node (lf 14765162636) (lf 4058707078566841466894) (lf 62129722499121) (lf 15033172008)) (node (lf 1433763) (lf 9003002018649834291348) (lf 9445872513900345131228) (lf 131956831289446))) (node (node (lf 7231862348606289805445) (lf 4228341787) (lf 140202833862863) (lf 3162411)) (node (lf 5570207763) (lf 1035941177349128326) (lf 1958123) (lf 3252619)) (node (lf 1859747) (lf 53331750412305) (lf 1007667) (lf 16912449588)) (node (lf 15906218125) (lf 9076798002144061472918) (lf 9445881521099734106302) (lf 15906218125))) (node (node (lf 1122313) (lf 1432213954964701230) (lf 53332622934048) (lf 3162431)) (node (lf 14295408773) (lf 1695939) (lf 139104396091621) (lf 131951059927056)) (node (lf 25841275035655) (lf 132506252353681) (lf 9224480056518695862450) (lf 15436636262)) (node (lf 16040452239) (lf 14832853147) (lf 3187075) (lf 16040452239))) (node (node (lf 11610988677) (lf 1859779) (lf 55531981545509) (lf 3195211)) (node (lf 1220745) (lf 15906513101) (lf 69826438094895) (lf 15301640227)) (node (lf 26940786647049) (lf 14698602707) (lf 16980599003) (lf 15772336214)) (node (lf 16174686381) (lf 15101305051) (lf 3178773) (lf 16174686381))))) (node (node (node (node (lf 155655) (lf 3959857203) (lf 139103322218709) (lf 3162391)) (node (lf 1216014783430647814) (lf 6778691653) (lf 59380406452260) (lf 3178833)) (node (lf 1269787) (lf 15906480269) (lf 132507192058063) (lf 16107044899)) (node (lf 385069) (lf 46734814781461) (lf 2072701) (lf 126458870415456))) (node (node (lf 1409392645) (lf 34638307581975) (lf 69825364451415) (lf 3326241)) (node (lf 114908697059469) (lf 5302181895) (lf 131407277777095) (lf 3178861)) (node (lf 122058542629006) (lf 14966972615) (lf 62129655382064) (lf 16912449576)) (node (lf 3288703013) (lf 52232641372183) (lf 1153060609204256988) (lf 17047576702))) (node (node (lf 2617434119) (lf 1126004372998078618) (lf 17114587355) (lf 3326251)) (node (lf 12013756563) (lf 5369282628) (lf 62129722662989) (lf 3342715)) (node (lf 55528894308389) (lf 7584096337) (lf 2023669) (lf 15033172022)) (node (lf 7449485359) (lf 15101272277) (lf 141304359002353) (lf 7449485359))) (node (node (lf 2751537157) (lf 17114325167) (lf 1013431976714764496) (lf 3326271)) (node (lf 1252030384766599174) (lf 1053962173398220994) (lf 139104127590573) (lf 426019)) (node (lf 56628540203047) (lf 1080987069898653840) (lf 17114783959) (lf 117661971955796)) (node (lf 62125695688721) (lf 68725987057755) (lf 3293443) (lf 62125695688721)))) (node (node (node (lf 1106053) (lf 92484965266054652776169490) (lf 16980386013) (lf 3293463)) (node (lf 113811198713999) (lf 55531042021381) (lf 9003056068993060733092) (lf 3178845)) (node (lf 1269907) (lf 7449747535) (lf 140203773452463) (lf 17046683683)) (node (lf 483375) (lf 46734747664404) (lf 68726792364093) (lf 139653010145376))) (node (node (lf 9463472261) (lf 34088551759894) (lf 12913288357382577635406) (lf 3309861)) (node (lf 936845489248256140) (lf 56630687948871) (lf 9076843046387410583718) (lf 3342701)) (node (lf 303139) (lf 14966972559) (lf 141303419363537) (lf 14227767348)) (node (lf 7315234853) (lf 51682885550102) (lf 69827243532351) (lf 7315234853))) (node (node (lf 13355786375) (lf 1423205656064114740) (lf 17114587343) (lf 3260721)) (node (lf 1243022085866012676) (lf 647245) (lf 62129722466349) (lf 9664118800)) (node (lf 88253503491431971867082756) (lf 101553901350691461298487312) (lf 2056439) (lf 16107044918)) (node (lf 7449600047) (lf 6241869907) (lf 17249067233) (lf 7449600047))) (node (node (lf 9731907717) (lf 1564849) (lf 1153045214430691536) (lf 3227973)) (node (lf 1237127) (lf 7315529805) (lf 69826572574823) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 5704933395) (lf 8389615707) (lf 15772319828)) (node (lf 62125695639569) (lf 68725987057741) (lf 3178761) (lf 62125695639569)))) (node (node (node (lf 1597575) (lf 33538661720085) (lf 16980353229) (lf 3244315)) (node (lf 927837190414786694) (lf 125907840311429) (lf 61029808365639) (lf 3211615)) (node (lf 10335977612) (lf 7449862223) (lf 62129856946257) (lf 1597480)) (node (lf 1417379) (lf 9003002018649834406036) (lf 68726725247036) (lf 138553766936676))) (node (node (lf 11074183301) (lf 4094124059) (lf 123710025162959) (lf 3260711)) (node (lf 1543675923) (lf 118211393151111) (lf 16108036326) (lf 3285391)) (node (lf 1351843) (lf 6510223439) (lf 9445818464106941382832) (lf 15435874356)) (node (lf 15906250925) (lf 8191327264458147414166) (lf 69827176415294) (lf 15906250925))) (node (node (lf 13355901063) (lf 69823216672815) (lf 53332690051105) (lf 3244349)) (node (lf 14295408787) (lf 1679555) (lf 13429734148748914294828) (lf 123154966773776)) (node (lf 94569074278532) (lf 132506252353741) (lf 2056419) (lf 14362894422)) (node (lf 16040452263) (lf 4501428942933745877018) (lf 17248952545) (lf 16040452263))) (node (node (lf 95117487743109) (lf 1614019) (lf 15504023779) (lf 3260743)) (node (lf 14429642887) (lf 6241755149) (lf 69826572574767) (lf 14362632278)) (node (lf 26940786663461) (lf 14430150867) (lf 8255135803) (lf 123159664394326)) (node (lf 16174686383) (lf 12839492372788973043788) (lf 3211535) (lf 16174686383)))) (node (node (node (lf 1089541) (lf 32988905898004) (lf 69825498701915) (lf 3178785)) (node (lf 2951623176328392572936) (lf 1026937276495052932) (lf 60480052543558) (lf 3195235)) (node (lf 14966546575) (lf 14027448519) (lf 62129789829200) (lf 15301640232)) (node (lf 1925295) (lf 1761367) (lf 1153060609606975724) (lf 138553901154406))) (node (node (lf 1105927) (lf 8254906427) (lf 15101321423) (lf 3195179)) (node (lf 1812127763) (lf 5436399685) (lf 1925347) (lf 3162491)) (node (lf 1351717) (lf 6510223437) (lf 811091) (lf 17046683700)) (node (lf 1062946280693858444) (lf 9076798001593970114710) (lf 9445881521099733975230) (lf 1062946280693858444))) (node (node (lf 1140924423) (lf 1432213954964668462) (lf 53332622835744) (lf 3211583)) (node (lf 14295408773) (lf 1794255) (lf 132507057823949) (lf 138548129792016)) (node (lf 56628003282983) (lf 1080987069898670284) (lf 16980549861) (lf 1925315)) (node (lf 8781505959783715618958) (lf 14967070875) (lf 3195139) (lf 8781505959783715618958))) (node (node (lf 13758472325) (lf 1613893) (lf 59930162274341) (lf 3244363)) (node (lf 14563844233) (lf 14832738501) (lf 13503521126143398363182) (lf 15302156388)) (node (lf 26391030841380) (lf 14430134419) (lf 16980598971) (lf 131955757547606)) (node (lf 132503030833297) (lf 139103053766869) (lf 3227925) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea23d7c2a90751 0x1ece15787b18842 0xeaa3dac56d0b6d 0x14ec1c547b786d6) (w 0x99c0d147b98b22 0x14ec2db426384c6 0x1eee2e7846e84cf 0x168a3dec3010105)) (q (w 0xed22d1c5a70a92 0xeba2d3c5670892 0x152c24947bf8552 0x56c114448d891a) (w 0x5440c982570927 0x17742f186290c82 0x1f0600685db0bc2 0x16d23e1c1dd012d))) (q (q (w 0x15642dd47c589de 0xe414e47c78aa6 0x16741c9839709ba 0x1f261bc85610afa) (w 0x1f2e21f843505cd 0xe523e6c5430755 0x8aa1cac39d0a9a 0xdac1c6439d840a)) (q (w 0x3c42b383b88f9f 0x1f4e2b685948fa3 0x1f5607580ef0039 0xede1db85530779) (w 0x1daa1dec6b70c6d 0x18de3b8877309ba 0x1f5e13082650345 0x16823ecc473093d)))) (q (q (q (w 0x19f23edc57b0b96 0xf1c38e47dd8d86 0x15ec2d047df8e32 0x1f8e2e784688fc3) (w 0x17243f047e58882 0x1f9e29f84848fc3 0x8723f4c56d0b65 0x10ec1dc47eb840a)) (q (w 0x1fbe29d85b28fdb 0x15b42da47f18752 0x1fd62bd859e8fe7 0x39a30ac6c30c29) (w 0x182407447f78c12 0x8c01087ea8ff3 0x1ff626185a48ff7 0x183a3ffc4dd0b45))) (q (q (w 0x1a6434145e98bd2 0x183e0c982d30c8a 0xc5618a831b0fe1 0xc6e0c985ed0c8d) (w 0x4a2323c36b071d 0x150424247f184d2 0x200e2bf81a29003 0x182a3e8c44d0fa1)) (q (w 0x2016330860b8d7a 0x1842403c0db0e5d 0x13842d146118bda 0x130c2d144e1882e) (w 0x202e21d83b69013 0xf82406c5730b6d 0x150c1c7480f8afa 0x191632281929023))))) (q (q (q (q (w 0x16e2409c44108d9 0xbfc173481589de 0x11b4237832707b2 0x1fc622087f0902f) (w 0x3c437b87570fa9 0xf7e1ef84508fab 0x13fc16987dd0d65 0x206613f82c688a3)) (q (w 0x178240dc57b0b75 0x34320881d8d7a 0x3440e867e903f 0x81410c481d85a6) (w 0x208e29c84829043 0xf82412c4230751 0x8a2413c1130806 0x17b42f54829840a))) (q (q (w 0x17b629f84808bd7 0x51c0bf482b8716 0x20be1b583a8905b 0x1572418c56d0b21) (w 0x51c24248338afa 0x1d24262874e906b 0x20e61a38460906f 0xe2a41dc5830345)) (q (w 0x1784006483d850e 0x150c1c645e18bc6 0x44409245e3843a 0x21061438734907f) (w 0x1642421c2870e91 0xd1c165484585e6 0x46e088811a908f 0xb1a40fc81f0325)))) (q (q (q (w 0x19040c94849868e 0xe3429d85908c83 0x213629c84809097 0x165233fc67f05a5) (w 0x21461c5884f8a76 0xf82429c287058d 0xf862c084470226 0x84242ac8110439)) (q (w 0x1d408e40c7818e 0x215e29e85b68423 0x3242cc3eb0715 0x4922edc5dd0bb6) (w 0x130441d45dd821e 0x216e08982e69077 0x8b242ec57b0b79 0x150c116485f840a))) (q (q (w 0x218e2a183ac90c3 0x602432c4c50b21 0x43c08c4867828e 0x21ae03c80ae90d3) (w 0x184a436c53d0b29 0xc0c1c946138d82 0x21c614c839490df 0x1ca2439c0e10251)) (q (w 0x171243ac71b0846 0x1ec1af487784d6 0x2b243cc0ab0162 0x10541cb487b80de) (w 0x21fe089811890fb 0x164a440c3770771 0x1a5a441c4cd0496 0x10bc3eec2d30fba)))))) (q (q (q (q (q (w 0x21ee03a887a910b 0x16ca2c1c58310ed 0xcac42d487789ee 0x9e43e58129024a) (w 0x221e21d846690b7 0xe62444c27f0729 0x1504241488b86ee 0x14fc24f488d843a)) (q (w 0x16ca448c3ad111f 0x10dc1da489389de 0x225e22085be912b 0x128244cc27f0921) (w 0x1b0c336489b88e6 0x227619485128cdb 0x183a44fc1b90239 0x128a450c4f909f6))) (q (q (w 0xafc1c548a38a7e 0x229e1618524914b 0x1f2e39687390f95 0x22a61b58841071d) (w 0x11b2455c43b08d9 0x11ba21bc351086e 0x22be1ab88ad881a 0x22c621883fd08d1)) (q (w 0x12ca459c4c50b25 0x22de27688b58542 0xe5245cc4c5090d 0xd2c16648bb87c6) (w 0x77a45fc069117b 0xaa425148c18116 0xeb2462c4731187 0x44412348c79146)))) (q (q (q (w 0x22061e08880848f 0xea2464c1110231 0x167a465c2a91146 0x13bc3b648cd89ba) (w 0xaa41d648cf8ee2 0x234e20d812891a3 0x12da46ac4ef0fd1 0x9fc16648d78966)) (q (w 0x236e2b484b291b3 0x3246ec2fd08dd 0x15a425745eb8bd6 0xb3246fc477096a) (w 0xd2c29348e180d2 0x1eac0f786e091c7 0x239e15484a491cb 0x128a474c4ef0a41))) (q (q (w 0x15ac2d248eb88e6 0x20ec2de48ed8986 0x23c623b84a891df 0xe62479c4ed0965) (w 0x142c41d48f58062 0x1242285c5c30b7e 0x153c2e1483b8aae 0xcc43e145c18b82)) (q (w 0x1ef601a87bc8b87 0x14422c2c4c10b09 0x9e415e4511897a 0xaee13c82ba857b) (w 0xa7214dc2770535 0x9dc14f429d84ee 0x5d609c8174853f 0x13a2289c4bd0a25))))) (q (q (q (q (w 0x12ec27544e98976 0x55e09b815689d7 0x2272063c245018d 0x4c40b64245897a) (w 0x5c6098817082db 0x83a0b7c13102dd 0x4bc0a7420f8266 0x5460978150829f)) (q (w 0x205a0a9c12f02a5 0xb8c3e447c384ee 0xc5621483148f93 0x323e0c12f0f81) (w 0x177c00645e78bce 0x362f2800c8bbf 0x64a2f2c63d0325 0x190c0c9463d8c7e))) (q (q (w 0x83e329820e8327 0xb4a31fc67b05a5 0x1a0416946438cfa 0x19ee34182d28ca7) (w 0xdd2169c68505a5 0x1a341ba467d8d16 0x1a06350847486eb 0x11d2341c6a508e9)) (q (w 0x1a8c23a46858d3e 0x11d634e84748d17 0x15e2346c6c70af1 0x1afc2bc469d8d8a) (w 0x1976360865c8af3 0x1ac2303c6c10c0d 0x1b042f2469f8d82 0x83e360820e8bcb)))) (q (q (q (w 0x11d231fc6c10c7d 0x1b042bc44758d82 0x18ae361862a8af3 0x177a350c6c30d51) (w 0x1b0c31e45df8d86 0x190e36186428c7b 0x17fa342c6c30d09 0x1af431645ff8d7a)) (q (w 0x18d635e86348c5b 0x19d2337c6bd0cdd 0x1af433e46758d7a 0x1a0635e86808cfb) (w 0x193a2f9c6b70be5 0x1adc33b464f8d6e 0x3635b800c8cef 0x194a0c9c6b70325))) (q (q (w 0x1a642fa46538d6e 0x17ee34c85fa8beb 0x186a301c6990c05 0x1a64312461b8d32) (w 0x19c634c86708c4b 0x19ea2f3c6990bcd 0x19a4333467b8d32 0x18c633486308ccf)) (q (w 0x18ea30ec6690c39 0x19a4302463b8cd2 0x196e334865a8c0b 0x1942313c6690c4d) (w 0x1d7c00e46518cd2 0xb7616e801c8cd3 0x7213dc27b0039 0x9e400e427784ee))))))) (q (q (q (q (q (q (w 0x9f613e801c84f3 0x7216bc2d70039 0x1c5c00e42e385c6 0x1a8e3ad801c8d33) (w 0x72352c7550039 0x1d9400e46a98ec6 0x1ade3b0801c8d63 0x7235ec7570039)) (q (w 0x1d7400e46bf8e82 0x1b0e3ac801c8d83 0x72362c72d0039 0x6c173401d8da2) (w 0x1b1e37782e68037 0xb9a009c01305cd 0x1c143634017802e 0x19a6382866885cf))) (q (q (w 0x9f2063c13b018d 0x4d4341427d827a 0x1a2e09a868a8d07 0x1a1223ac13508e9) (w 0x4d43404685826a 0x1a6637286988d03 0x1a92351c6ff0d45 0x1c3435446a58de6)) (q (w 0x1ac638886b08d53 0x1af235bc7090d6d 0x1bb435f46bd8dee 0x1b0638186c08d7f) (w 0x1b12361c6fb0d85 0x1b2400e46c58dd2 0x1b1e16c87c8803b 0x2232364c5410439)))) (q (q (q (w 0x130c24846d1828e 0xf8c2ad85970ddf 0x1c5e2b183950732 0x862396c147090d) (w 0x1d560a387419002 0x15841cb85590b41 0x81410d4757880e 0x1d6e15487368eb3)) (q (w 0xebc1b982ab0bc1 0x13bc39b475d8756 0x51c10c475f8e76 0x1d8e13f839a8ec3) (w 0x1d96459853d0ec1 0x15ac25984ed0b69 0x14e42c847c98aae 0xdb440e48018906))) (q (q (w 0xd1c166481786de 0x22361a28460903b 0x200a44ec8110435 0x200e2d185a1036e) (w 0x68a47bc57b0b7d 0x203247cc1fb03ea 0xd1416948fb883e 0x15cc1eb48fd8676)) (q (w 0x2fe05f810a91ff 0x1512480c1631135 0x4bc0bf49038d16 0xdf441349058262) (w 0xb4a413c57d088a 0x1ab426d490787ca 0x83411549098cf6 0x243608582409217))))) (q (q (q (q (w 0x1172487c3e50715 0x5fa488c3e5083e 0x159c47b491382e2 0x245e1f18808922b) (w 0x96e12d818f04bd 0x8aa12fc2690ea5 0x11342e249198a86 0x22361f5888c9237)) (q (w 0x172c22682691229 0x18fc34783f6922b 0x247620a85a487ef 0x170248fc1630945) (w 0x23b42d9492184d2 0x14f411448ed8a3e 0x24960b0822c9247 0x1e9c00980170d61))) (q (q (w 0x24a62e58274924f 0x9d2495c4c30a3d 0x9a447b492d84d2 0x13bc28f492f8b96) (w 0x24ce26284809263 0x93249ac56d1165 0x8e42f289378caa 0x23f249cc5970b22)) (q (w 0x18fc49b493b8ade 0x9740c98662927b 0xd1c292493f8466 0x250e0be82cc9283) (w 0xa724a2c25304e9 0xe6c4a3c301006a 0x252e10585449293 0x16524a6c44b076d)))) (q (q (q (w 0x159c2e2494f8ae2 0x13cc0af84a092a3 0x7140e385b492a7 0x7140e385b892ab) (w 0x25662e587f492af 0x256e2da84ed0a69 0x20aa4aec5cd1259 0x1a9c26c495f850e)) (q (w 0x248c4aa49618c7e 0x1922491c1c50386 0x121a324c1f30bca 0x18fc34349638056) (w 0x25960d584d88d0f 0x8ba4b3c5410945 0x8a24b4c1c50386 0x11cc2a2496b838a))) (q (q (w 0x4c4097818092db 0x25c60d4859692df 0x25ce268828d1055 0x1344175884d0b21) (w 0x25de02484a292eb 0x127a4bcc4730905 0x25da4bdc311062e 0xac2424977808e)) (q (w 0x2596177896492fb 0x9724bfc2530451 0x11cc2404981847e 0x258e0a489629307) (w 0x26163a885d30e9d 0x261e17882f5090d 0x16da4c4c5390b65 0x174c3d5498b8aea)))))) (q (q (q (q (q (w 0x17343d6498d8b96 0x12024c6c98d0f52 0x14142e0498f85ea 0x264e26984869323) (w 0x109422f830f0b65 0x134c0d48592932b 0x266612a87b4932f 0x266e2c4847b0a89)) (q (w 0xb2a426c84d0b25 0xec13b499d866e 0x26862c78486933f 0x265e2698823132d) (w 0x6024d1c3850a89 0x5c35149a58052 0x25c24d3c0130036 0xcdc22f49718356))) (q (q (w 0x26ae12985b69353 0xeda4cfc137133d 0xbbc41549ad8836 0xa844d649af85d6) (w 0x10942db49ad81c2 0x26ce2ba85b49363 0x26d617582ef0f71 0x9a428581fd04e9)) (q (w 0x1ab426b450b8b9a 0x26e60d889b78cf6 0x19fa4ddc6bb09fd 0x16524dec2b30cea) (w 0x5c35e49bf8ade 0x27063be801b0026 0x23ba4e1c36d0715 0x17340fe81f704c6)))) (q (q (q (w 0x2716100827491df 0x11cc48083130945 0x23c05849c782c6 0x27262bf859e811f) (w 0x1afa4e5c4e30b3d 0x107c33d49cd802e 0x107c33f49cf884a 0xdb448749d1884a)) (q (w 0x1e9c00d8926921f 0x274e2268774924f 0x149a4eac5030a41 0xc7c1af49d7898a) (w 0x7f40fb81a293b3 0x276e33982b283fb 0x15124eec2a1077d 0x131441549df8446))) (q (q (w 0x15bc2c849e187da 0x2796089811693c7 0x9e409d883305cd 0x75c0ba49e784fa) (w 0x5fa0ebc4af0952 0x76c28849e982c6 0x27ae1bf827a83b7 0x2aa4f6c07b0239)) (q (w 0x58c28149ef8112 0x27ce191851293e3 0x27d6163831108bd 0x27d24fbc631029d) (w 0x4cc11649f5866e 0x134424049f98262 0xca415e49fb8506 0x183407344a7894e))))) (q (q (q (q (w 0x76404b49fd801a 0x14820ecc1250246 0x3bc34c49ff898a 0x13742ce4a0181d6) (w 0xa1c262884c9407 0x159428288ee940b 0x281e02782bc91df 0x1fb61e280f10fd9)) (q (w 0x2172504c4c30919 0xd1c22f4a0b8b96 0xd361a68526941b 0xaf2507c41b08b5) (w 0x28461dd83b9064e 0x284e27882a5093d 0x116a50ac2a9058d 0x11dc2454a17868e))) (q (q (w 0x286e20a87da9433 0x16ca50ec1e10a41 0xc5418e4a1f89ea 0xc7627a82a3062b) (w 0x1212510c3770725 0x17b41c74a23850e 0x289614383908bdb 0x289e1e683d30719)) (q (w 0x28a609881330451 0xe61c98039072d 0x4a2515c2050a89 0x252a516c5c103ba) (w 0xf0c3e84a2f8472 0xcd423347d186ee 0x28ce19281289463 0x170251ac5690775)))) (q (q (q (w 0x113c2e04a378882 0x2472284c5091473 0x157c3fa491d8ac2 0xbc0824a3b89ce) (w 0xeea017c0d9023a 0xe6251ec3b9064e 0xe5251fc39705fe 0x162c2404a41880a)) (q (w 0x291607b83be9487 0x76e2dd81db0b7d 0x21f22ddc0c90435 0xf0c43ec56101b6) (w 0x157c5014a4786ee 0x237646e85a29407 0x11aa524c4ef0fe5 0xdec1cb4a4b8882))) (q (q (w 0x272626e89c8949b 0x1682407c431101d 0x157c4664a4f8baa 0x286e2b08a1a919b) (w 0x294619083230b81 0xbf41c985590b39 0x119a529c56105f2 0x1ec0594a55881a)) (q (w 0x233252cc35b14af 0x17fc32b48cd8af6 0x2976078810494b7 0x8b252fc3ed0715) (w 0xdf41dc4a6181c2 0xdf422283b894c7 0x299e06d839894cb 0x1672534c5d10ffd)))))))) (q (q (q (q (q (q (q (w 0x157c2bd84dd0b8e 0x101c2b0839294d7 0x6e60dc815694db 0x1a92537c7cd0459) (w 0x1dbc00b80130036 0xee415c89ea94e3 0x1a924f5c569076e 0x12a2539c0d301b2)) (q (w 0x15a415d4a758aca 0xb4a53bc4ab095a 0x183a53cc2f5079a 0x55a53dc25504ae) (w 0x72c0b64a7d8076 0x168a53fc49f0946 0x3342f54a818ba6 0xfb44284a838196))) (q (q (w 0xfec1be880e90a3 0xa42f58a78901f 0x8642ca821b0b26 0x2a1e0778104950b) (w 0x26ea544c0d50731 0x95c12a830f0636 0x1652545c5b70b66 0xafc22d4a8d8496)) (q (w 0x27f2548c3a9151f 0x87c1028209005a 0x167a4fec3890436 0x542549c54b0aae) (w 0x179c31680e5124a 0x165a54ac6450c82 0xcc42884a97835e 0x2a5c10c451183ba)))) (q (q (q (w 0x12c1d64a978496 0x230a54cc0e5045a 0x288a461c1350262 0x1bf454dc135025e) (w 0x2a760f789048dfb 0x1be254fc4c51001 0x1fbc1d54aa18b9e 0x2a8e0f082748fdf)) (q (w 0x159442e4aa5920a 0xbcc1634aa78a0a 0x2aae2ac83be9553 0xdac2a24aad8b8a) (w 0x16ca557c1350266 0x16fa558c56d0846 0x1740c04ab38aca 0x12b418f8a76956b))) (q (q (w 0x2ae61b68544956f 0x9d41e385150bb1 0x7842d4810503e6 0x94c12e805d00d2) (w 0x384514896f120a 0x6340c486e313f2 0x193c37585870322 0x3442fe86010cba)) (q (w 0x2c00280db043a 0x4cc37386f1025e 0x108455085be920b 0x194c15183a90836) (w 0xe2c2b286630502 0x1634387825d0e02 0x15ac2b6856f1186 0x28a41298aaf0432))))) (q (q (q (q (w 0x6440c6812f0266 0x1bac482836b0dce 0x174450186fc8e03 0x10a407387ee8dfb) (w 0x181c2bc863f09ea 0xf4417883f50d1e 0x241c6838f0fd6 0x114c0c8812f0016)) (q (w 0x15ac20786fd0e0e 0x1b9c09a81330a8a 0x15e6380870b06d6 0x1c3e18381bd09d1) (w 0x1fbe2d1811d0abe 0x15e406485d50b42 0x1c04385840f0dfa 0x4d409985450ad6))) (q (q (w 0xf24082457986d6 0x2a74095845e8dfb 0x2a942e9870711fa 0x189412e84230ae6) (w 0x195432c865b0cba 0x1bac514825304a2 0x6440c681890dc6 0x4d42a287010e16)) (q (w 0x1b9c37c812f0432 0x15e6099857906d6 0x1b9c09781330439 0x230e20a85a08e0f) (w 0x2222482c5590735 0x296c06848898192 0x624005800504a2 0x87438085790322)))) (q (q (q (w 0x1b9c09781330432 0x15e6190846e800b 0x149a380c5730a89 0x1bd254ec2f505da) (w 0xa6a550c00501e2 0x94c5514aa58076 0x237620588dc955f 0x251a55dcaaf1451)) (q (w 0xe5c08e83950ac6 0x1bac55d817e928f 0x2aee09781310dc6 0x2c00480e913f1) (w 0x181c3758abd800a 0x6440c482510caa 0x4bc09982190b0e 0x128415946078dce))) (q (q (w 0x26d422d82c70b62 0x1a8433b84d7059e 0x28a455e86090c1a 0x140c480090262) (w 0xe1c1f685911536 0x4cc2b681350a8a 0x176428a86eb0e0e 0x1be43858abb0b52)) (q (w 0x3a4402825c8263 0x2437589f91452 0x140c8818d0016 0xf1437886070262) (w 0x1600286f50786 0x262048563072d 0x1740028aa10209 0x1b8c10e80c912de)))))) (q (q (q (q (q (w 0x1609786e70266 0x28ea005c51d12c9 0x171c553412f8b96 0x4ce2e984e08263) (w 0x294a09ac20112b9 0x157c4e4418985f6 0x6462e388cc831b 0x25ca270c3ff0d8d)) (q (w 0x153c3e4451d87e2 0x19de0d389968c0f 0xd9218ec4290639 0x12c21b2c36705aa) (w 0x26ba1b3c4ad0aa2 0xbb44ba44ad85da 0xc7619c831c8963 0xe2a350c1470fd5))) (q (q (w 0x18440b8a83120e 0xb1c164833f066e 0xb4a363c005019a 0x20d2371c3e507d6) (w 0x245c39646e788e6 0x1c3c08e46eb907a 0x207a37ac5a30de3 0x71411980b712ee)) (q (w 0x8b40bf821d0432 0x140b182051052 0x5fc0d482188df3 0x1be60b182050df2) (w 0x81437c80210439 0x51c23981630302 0x1c1e34185448df3 0xaa407182230bd6)))) (q (q (q (w 0xea41d587b50556 0xa1c144870b800a 0x1c3e1b5838b06d6 0x8b23e4c14d0439) (w 0xbfc552480582c6 0x8cc11a8228903f 0xb1c1b48762919b 0x172c55949078752)) (q (w 0x1e4c4d349178af6 0xeb402384a492cb 0x17ac34582ab09de 0x14fc18e82d30cf6) (w 0x172c2d1496f800a 0x190c34b842c92e7 0xa0c263848092eb 0xdf41df49978a7e))) (q (q (w 0x83411649a78ace 0x21141c549af81c6 0x72c28149b587e2 0x176c2fe80ce9393) (w 0xc3416549f9800a 0x54a514c2a3105e 0xd2436e4a3b834e 0x208c4594a53868e)) (q (w 0x6c00e4823898a 0x2a6e36d80170026 0x116a2bcc57908d1 0x3944fc4aa187da) (w 0xa2440b4aa781c6 0x163c265838d0722 0x10342354ab3800a 0x72c2924abb86ae))))) (q (q (q (q (w 0x14ec50f4abd8386 0x225e1348896943f 0x147c29281ab1211 0xdd61e98374957f) (w 0x8ac114804701d1 0x13402783b687a7 0x13e07a89ea809b 0x2b062b984270b65)) (q (w 0x1421384290c1d 0x152c2ad839a9587 0x117c176845c958b 0x228600288a0958f) (w 0x322edc0050bb5 0x142ef400d800a 0x205e00288168bbf 0x17822f5c0050bd5))) (q (q (w 0x142f345e1800a 0x191600286448bcf 0x190218dc0050635 0x142f24641800a) (w 0x18f6002863c8bcb 0x1d720c9c0050325 0x1449c475d800a 0x183e002860e9273)) (q (w 0x24fa324c0050c91 0x14545493f800a 0x29ee0028a7a9517 0x2a124fec00513f9) (w 0x145414a85800a 0x160028a949507 0x5ba54ac3370c1d 0x1912564c5e70c72)))) (q (q (q (w 0x178435a4acb8bce 0x209418982ab09fe 0x51c38d4acd8f5e 0xd2436f4acf8ef2) (w 0x5442f3862e95a3 0x190431a816c95a7 0x4c00b86c282db 0xb4a56ac7890036)) (q (w 0xa8c1634ad78bd6 0x85c4274ad9866e 0x231256dc3ed0722 0x15042504add82c6) (w 0x130c50e4adf845a 0x59c12b8828943b 0x2b8e0a3821c95c3 0x472572c3c508dd))) (q (q (w 0x13408241bd837a 0x1a3c1f94ae781e6 0xaf41db4ae98c7e 0xa45694aeb93d6) (w 0x2aa576c2190436 0x1de03788f900ee 0x183c3f981cb1051 0x9241f883e914f6)) (q (w 0xc3428f4aef8496 0x121a578c4f50b66 0x2bce143838f042e 0xaac0b484fb0949) (w 0xb4c33f8a830d02 0xa8c1d441698c1e 0x1a0a57bc42915eb 0x2be615482ab1506))))))) (q (q (q (q (q (q (w 0x8623fbc5df0fed 0x2dc4fc4afb8296 0x2bfe19b881695fb 0x2c06210841d0cfd) (w 0x119a581c1c709fd 0x2b5a582c30305fa 0x56445a4b078502 0x2c2620785a2916b)) (q (w 0x12ec260855f0b3d 0x1224552848a9617 0x2c3621187b4954b 0x612587c4b50955) (w 0x1642544b11828e 0x12fc25e8b138956 0x291615c8a44962b 0x8a224cc4990451))) (q (q (w 0x58c0c14b1782c6 0x2c5e1028b169633 0x1d3258dc13f1131 0x58c3a649e993d2) (w 0x2a6c39180690306 0x78416d82e505c2 0x2b6c1c54b1d8402 0x12f451b4adb87da)) (q (w 0x2b0c0af88e6963f 0x2c86277856d0b66 0x8cc59083c51381 0x11b423583e30b2a) (w 0x132c26683350836 0x292447485250b66 0x2c7c3d384ef0ada 0x1e8c17282e105b6)))) (q (q (q (w 0x13bc4a04b218e46 0x1df41b587ae9647 0x16f42e085670836 0x2c8456a8b230f4e) (w 0x7843b78b0b0f4a 0xb8416d84bd0982 0x2c743d1826f05ca 0x122a590c2730f26)) (q (w 0x158c25f84bb096e 0x2c9409f89e8964b 0x2c7424a81e11642 0x183a58ec7230f26) (w 0x9243224b21899a 0x7840a389e8964b 0x27a639c8b1d0e46 0x4a258ec5650b79))) (q (q (w 0x12028c05100aa 0x132c4dd405584aa 0x1a45884b278636 0xb8416d84b512ca) (w 0x151c2454b2985ca 0x4fc0a384ab0f26 0x2cae0c1818502b2 0x2a6c25d81e100d2)) (q (w 0x27a43cd87230402 0xb6c17082e5097e 0x12f45954b2d897a 0x1222595c4bf0976) (w 0x66c53ec48b14fa 0x5d2597c4bf0976 0x1e4c2458547162a 0x5640bf882d027e))))) (q (q (q (q (w 0x12fc39184bb033e 0x149c162872c962b 0x9cc2cf87a5098a 0x12ac2a38b2f12ca) (w 0x1e8c3918b2b162a 0x12f426081e1165a 0x12ec17282e105b6 0x2c564f4879b097e)) (q (w 0x12e2595c0cb0edd 0x1512596c51508f2 0x1a0c2f38b3186e6 0x92c124831b0c8a) (w 0x2cce0bc80670432 0x1c2c11582551585 0x2cd62b68373016e 0x2cd40028a851331))) (q (q (w 0x85c3e9859305ea 0x15124ccc56d040a 0x19041b98b358d02 0x266410d82490f82) (w 0x2ccc0c28141028a 0x2c2c3d2831d0ada 0x56c0b08b2d0f26 0x1524ccc2050e46)) (q (w 0x26bc0a0814504ae 0x26640bf882d0452 0x2cd202ac2050e46 0x9543e086410186) (w 0x5040a2806104ae 0x5fc0c1822d0452 0xf144554999840a 0xb2c42383350f12)))) (q (q (q (w 0x1a0405e85449157 0x92432286410bce 0x19c3f582190496 0x56c0b088ab02f2) (w 0x2c2c3d2856d1332 0x12cc15084b908f2 0x145402a89c10ad2 0xb8416d84bd03c2)) (q (w 0x1c8c3cd84bf05ca 0x2ca454d4055840a 0x1e9c02a87a30402 0x7841398b1d0e9a) (w 0xb8416d84bd0982 0x27a43cd826f05ca 0x151202ac723162a 0xa8442348ab8b5e))) (q (q (w 0x2c5606487589537 0x1e9c3d2856d1331 0x1e4c1398b1d1616 0x5643a6817f028e) (w 0x13040f0872300aa 0x27a43cd826f097a 0x9be07183aa80ab 0x4a2139c0690305)) (q (w 0x1ce24ccc05700a6 0x1fdc1d6405580aa 0x2c2e204846a93d3 0xe4242bc8570451) (w 0xe9c1174b29842e 0xdc41d44b2d91d6 0x6b40d884829667 0x2cde2b1848a966b)))))) (q (q (q (q (q (w 0x48a59cc5eb0cf1 0xa1c3734b3b821e 0x1fe62ef87f88dcf 0x231e15880e5118d) (w 0x1d3459ec1631195 0x17042b3841b0efa 0x2cfe25e84c10b7a 0x16425a0c0d30cd1)) (q (w 0x8a25a1c56f07d2 0x4124b3c16312ce 0x1fda503c3bb140e 0xc6c35d4b458196) (w 0x2d2609f8218968f 0x164a5a5c4f30c1d 0x108c22d4b4d8ada 0x183a5a8c347169f))) (q (q (w 0xaf25a9c4c9098e 0xa1c1c7405380a6 0xa2440b838c96ab 0x22842d94b578502) (w 0x2d662b6845507ce 0x16ca5adc2070431 0x119a5aec42509f2 0x270a5afc43b0782)) (q (w 0xea25b0c28707d2 0x2d8e1548371084e 0xd3a5b2c5e50d4d 0xa3c24246878d0e) (w 0xac44754b678292 0xbc423042b182ca 0x25e2475c33f059a 0x23a444dc89b02ee)))) (q (q (q (w 0x8342a24b6989de 0x2db60e4818296d7 0x2dbe32081610bc1 0x2c7e2e78269163d) (w 0x16425b8c5cf0b81 0x164a5b9c56f079a 0x19025bac5710492 0x6a43074b7789ee)) (q (w 0x14940d5851e96f3 0x2df61f5860e96f7 0x194e329869307e9 0xfac230469385e2) (w 0x12ec2af849096ff 0x8f40864b81897e 0x2e1631e86329707 0x132c2c882ed0a3d))) (q (q (w 0xc3418882c6970f 0x2e165c2816e9713 0x60c07280230bc1 0x72c11789af02fe) (w 0x190c35984ff1606 0xdac4da4b8b8cfe 0x2e3e14485ea971b 0x2c223e2c5750f89)) (q (w 0x2e4625d8b098baa 0x32c57b8a9915ad 0xf1c3b7836b07d2 0x95458b4b93840a) (w 0x2a642f387c10d16 0x8141b580cb0a8a 0x1a025cac1470052 0xf3453d867f162e))))) (q (q (q (q (w 0xda42a2870b15ee 0x2e543b78563072e 0x8142b681470f26 0x1c8c01480c907c6) (w 0x6bc17a80291726 0x16543ac85930432 0x2e443d282050ada 0x5a2385c74d0e72)) (q (w 0x1f3c41e870f084e 0x2e342a28af715de 0x15b41e3876f06d6 0x1ce4124824b040a) (w 0x1914491818482d3 0x33408285e700ba 0x1c3e06482170196 0x1f0421480e30f6d))) (q (q (w 0x191c350802d15de 0x92412587eb0f9e 0x191e102836b1532 0x191411581c90459) (w 0x33438785e701c2 0xdac54c86470196 0x191e124824b040a 0x19a4543c06d150d)) (q (w 0x47408780350f7a 0x102406d83950232 0x191c3914b938336 0x1c2c0b48b930ede) (w 0x1d3439c8b910f4a 0xd8c0378aea82d3 0x119c57385d7020a 0x1d641f180c908d2)))) (q (q (q (w 0xb8416d87050b2a 0x58455a4647878a 0x32410b870f020a 0x2c5c12989988e17) (w 0x34c4f586690f36 0x3c41db870501b2 0x12442a683b88e1f 0x2bac15e80310ad2)) (q (w 0x1c1409f81470f26 0xedc25f84bb05c2 0x1dbc2b488808063 0x1fac0b1870b0f36) (w 0x41402e80310302 0x3c41e2870f15ce 0x92c12487230e72 0x1df421d80f10c8e))) (q (q (w 0x1e942b6874d02d2 0xc63c487391722 0xe520b4c2a912cd 0x2c7c3c446478812) (w 0x862018c0310f4e 0xf8c5a84705834e 0xa1c3aa470b8b4a 0x1e2629c84a08e1f)) (q (w 0x942440c4ef1126 0x1eda4b3c5e50caa 0x1dbc0f5817f044e 0x12ec2608141123a) (w 0x9d42ec858712ce 0xc4211845300aa 0x95c12a82530e72 0x1d722ecc5150f4e))))))))) (q (q (q (q (q (q (q (q (w 0x504002864101c6 0x1d6410c8029028e 0x95410280310846 0x1a41654ab584ae) (w 0x13fc22f82a30256 0x2cf401884231516 0x191418d86250d76 0x1e942b68ab10496)) (q (w 0x176413a87a30ba6 0x94c12a8257156a 0xc43d3842300aa 0x130438545d98e72) (w 0x116a385c0310976 0xcfc0a28793130e 0x1e8c5c58acd096a 0xd9c25985470e16))) (q (q (w 0x1e6c07182a10626 0x1e940ac815b104a 0x16e447d8b170456 0x17643da882904ce) (w 0x12fc25e874d040a 0x1ce401887a70846 0x151c25945d98e46 0x2a2e20d8b3c8e17)) (q (w 0x20f254ac3e71529 0xcfc2304ab587da 0x73c2924acd87de 0x2c7e20e82d295d7) (w 0x1782494c0551251 0x25040184b8b81ca 0xc41f680d09723 0x116c49d85949727)))) (q (q (q (w 0x176c2f585fd1726 0xc44d78a6f01ca 0x159454d84b29277 0x5640b181790f36) (w 0x1d6410c81451276 0x8142ec84bf097a 0x24ee01887390e9a 0x24fc0f281cf1721)) (q (w 0x612537c5d90b52 0x4ac0a281ef00c6 0x18f432286210bce 0x8a407280e302b6) (w 0x9241258a6f0456 0x1d3439c82051276 0x2a6e49f8a8480c7 0x128c2528539039e))) (q (q (w 0x231c4d7822d074e 0x15943cd8b1702c6 0x108422b85c5152e 0x12f426080630836) (w 0x1d3439c82050b52 0xc6a031c0310bb2 0x9241258a6f0926 0x24ec1f3833b05a6)) (q (w 0x81422e845f158e 0x124e01887390e9a 0x14e40e788831535 0x8b41d384a3094a) (w 0x2c5c0b188c7135e 0x10842e285650f36 0x1e9403184930836 0x13043d182691252))))) (q (q (q (q (w 0x1c8c10285a9097a 0x17643a680310e72 0x2c7459f879a80c7 0x12f426082690b9a) (w 0x18e03185d90e46 0x1282249c16b118d 0x2caa2ecc1c9039e 0x18408285e10786)) (q (w 0x246a494c0c900ba 0x1832260c4bd0982 0x18f248dc3d3001a 0x24ee310825504ae) (w 0x94c260812b0f4e 0x2c62260c0630efa 0x145432086491252 0x1e6c25b825504ae))) (q (q (w 0x159c2b48b2f0f4e 0x1ce439184c10a8e 0x1dba260c0630efa 0x9fc1c484910ac6) (w 0xd24034845b059a 0xc425f84bb0982 0x9545ac44c18e46 0x174c2e687a50f4e)) (q (w 0x14cc25a85350f36 0xc402a84bb097a 0xd1c3d14533866a 0x117422f8ac70a66) (w 0x5043c980310982 0x86409f8145028e 0x1ce4102875901e2 0x1c8c031877d0e9a)))) (q (q (q (w 0x1e8c25a87928983 0xa841648847050e 0x1e6c2b484b30956 0x12fc25e815902c6) (w 0x14ce031877d0062 0x1e8a494c3ed0b29 0x1e4c15084b5108e 0x5e42b484b30956)) (q (w 0x8640ac879b028e 0x12f41028829162e 0x18c3be8031097e 0x1ce439184c10e9a) (w 0xa1c36488348983 0xa241c846c9828e 0x1e9c12b85e494df 0x1e9412885cb0caa))) (q (q (w 0xe341408afe963b 0x1e941f68adb08b6 0x4fc16d829b1702 0x34c334803f028a) (w 0x8740a3879301b2 0xe0401882050192 0x6c42934adb8e72 0xd1c58e81eb15ff)) (q (w 0x8cc3d285d30f46 0x130402a825304ea 0xdb41eb47a58062 0x17343d3856d14f6) (w 0xd1c19b81070f46 0x106422d8119067e 0x1e942c383ed0496 0xb9416d825304ea)))))) (q (q (q (q (q (w 0xe04260845300aa 0x130639c803115b6 0x1b1c1c482c508b5 0x15a425987eb0542) (w 0x564299879b02f2 0x12f42608829162e 0x1d34031877d097e 0x45a25fc7390062)) (q (w 0x19a40878121014a 0x14d4036806f04e2 0xd1c1a487a30db6 0x4141f1845b066a) (w 0x12ec25e80db128e 0xf0c1bb803100aa 0x1df439184bf0ede 0x18c3be80f100c6))) (q (q (w 0x12f614387e68977 0x106225fc0d91681 0x2cc08e835f0ba6 0x19a404b807500de) (w 0xb8416d819f097e 0xc4229805505ca 0x219c5c08792833f 0x1a408e85330832)) (q (w 0x20c1db86db0202 0x266404481570536 0x4a4087819f001e 0xb6c0cd8275024a) (w 0x1df4229805505ca 0x1c8c1c0841b00c6 0x1ce401884bb0e9a 0x874065891a8063)))) (q (q (q (w 0x584299806702f2 0x81403182531052 0x1d3439c87230062 0xb8457382bc8063) (w 0xf0c1db83b90ad2 0x106c018876f06ee 0x36c25d80630efa 0x1df407880310ede)) (q (w 0x3342f0403180c6 0xc5c186852480ab 0x66e0248afc80c7 0x67e1b587b70752) (w 0xb6e01081490309 0xe2a170c0e50bd5 0x1512172c28d131e 0xc4c3f444bb87a2))) (q (q (w 0x130621483a9097f 0x14ce28285651035 0x2d52334c2d107e9 0x14e42da46c786d6) (w 0x1aec1698b0305ca 0x150417286428db7 0x15d427f82410d66 0x187418d810b1366)) (q (w 0xfa44df46db8db6 0x1b6e36d89748e47 0x1ce62f58b6105a5 0x5c23a6c28d0715) (w 0x1dbe0c081850386 0x6023bec3110c7d 0x9a448b47938096 0x16942b585b28f37))))) (q (q (q (q (w 0x1e962b885928f47 0x54c0c1818702e1 0x15123d3c76f1476 0x18bc3d3469d8d3a) (w 0x1f9e2ef85e70c66 0x60a433c28105a5 0x97248bc1811476 0x219c1c5498f839e)) (q (w 0x2b6e08881209477 0x1964126818704b9 0x2b9e2ef85e70cbe 0x183a58ec1a912cd) (w 0xb4a595c7e90626 0x109c214856d171a 0x18cc24f876e965f 0x70c307863d062e))) (q (q (w 0x2caa59fc181030a 0x2cae3f487b5039e 0x1a4e1c786930719 0x19fc31486350f4d) (w 0x89448b4b418c7e 0x18ec3d34b598a8a 0x2d8623a86830c52 0x2d842a283d11681)) (q (w 0x2d625a0c7e70182 0xb4c341862f07a2 0x2d0407185eb0bce 0xdac15182c10552) (w 0x280a5a0c04905e2 0xa245a04a038af6 0x2d061b583a90f6e 0x2d6614482a315ad)))) (q (q (q (w 0xdac1c68b41071d 0x174c3ff46c78d8e 0x7ac26d851e9683 0xabc0af860e96c3) (w 0x2e4611c85449703 0x24ae18583131255 0x2d861898b610a49 0x6124d2c0211349)) (q (w 0x16a5c9c0210052 0x147a5cac08900da 0x1fda5cbc30b0626 0x1edc1b583a90092) (w 0x2e6e0f186409733 0x245c5ac82271019 0x179c31782870502 0x1edc1b583a90092))) (q (q (w 0xea4015819a973b 0x66e1b587b70716 0x3345a24b9f8d8e 0x5040d4821e9743) (w 0x2e962b982d29747 0x2e9e2dc85b70626 0x20325d4c1ab0309 0x5043e08b5904aa)) (q (w 0x81407187eb028e 0xbc43db83a90092 0x2eae1b5838d071e 0x121c3aa81b104a1) (w 0xea40248b44975b 0x2d1606687b706d6 0xa045ac8af90e01 0x2ebe065836b050e))))))) (q (q (q (q (q (q (w 0x1f9e01582870fcd 0xdac1d482c11739 0x1cac3db80b70056 0x543624b9d8d8e) (w 0x6f408c87d7021e 0x2e4c0f08b0904ea 0xe2c1f1819f003e 0x1ccc06485d5173a)) (q (w 0x2e76018836b0d8e 0x1b4410f81b109b1 0x5145d54bb1828e 0x29a43a74bab8fd6) (w 0x8cc3204a698e92 0x151443b85b70d02 0x1d242af85a10ad6 0x51c0a08a690552))) (q (q (w 0x2e64104821d0436 0xe341f185d50752 0x224c0b8487786d6 0x70c31e8a690c66) (w 0x60429e82070352 0x9410e821f030a 0x12443b8145051e 0xf8c1c787b70752)) (q (w 0x21de5d5836b071a 0x29a616082a90edd 0x1baa5d9cb4510ed 0x8145d74bb5850e) (w 0x2ee612a898a976f 0x2eee10281410f81 0x13a436c87d71389 0x15ac2d0855f0dfe)))) (q (q (q (w 0xfd42a2806905d2 0x89c0b1880d0d06 0x6940d4818502fe 0x2eec10c82510b46) (w 0x2edc1c583e31772 0x195c5d98205176a 0x32c54185e10d2a 0x1242ea8877019a)) (q (w 0x161c3db836b0752 0x1d1a406c031173a 0x2d165a288779756 0x1bf25d9c1471775) (w 0x9440d4818500ba 0x8145dc8bb30432 0x32c2f08657168a 0x203443b80c9019a))) (q (q (w 0xe7c1c08587173a 0xdac1d4804901c2 0x1ce4341480d8f6e 0x151424b89a50bd6) (w 0xc4c39582270446 0x15b43da87e9136a 0x124363873d016e 0x20343db836b0752)) (q (w 0xfa41248b2a892f 0xea4104821b0ea2 0xdac1c6838f05e2 0x12743f482508e73) (w 0x179431a86550ede 0x81c0e18ba30c82 0x87410f8181030a 0xea40248145004a))))) (q (q (q (q (w 0x21de1b5838f0f6e 0x82410e81410e71 0x1245d088771732 0x1ce63db836b0752) (w 0x1ed412582570c81 0x1aa4044805a9657 0x46408e810f00ea 0x1a41c586df07c6)) (q (w 0x5fc02e81590582 0x2cac12881a9030a 0x195c5dc8bb30432 0x2eac06480cd0bc2) (w 0x125c39c820501c6 0xea41508049101a 0x125e1b587b701c2 0x190c1de87b30edd))) (q (q (w 0x1dba1dec6090c1a 0x6043208b810c6a 0xfac1de80e68e73 0xac014838b121e) (w 0xea4024819f0042 0xef63db80b706d6 0x19ec0f586b91605 0x2e9c18985750636)) (q (w 0x58c1f585b90b6e 0xe2c4878957044e 0xac0148b930302 0x1b1c1de819f0042) (w 0x125c1b583a90f6e 0x15d411985b6877b 0x1b8c32d82508f67 0xa8c3d9880d87da)))) (q (q (q (w 0x5045cc82090436 0xdac1c683a9028a 0x82443b8b98968b 0x1245d08b45043a) (w 0x21de3db836b0752 0x89c12881a902fd 0x13fc1f58b50968b 0x16e45d3815b0626)) (q (w 0x2cac5a28b171052 0x195c5dc8bb30432 0x33454185e10d76 0x21dc10280e31756) (w 0xdac1d48049077a 0x1d3a1dec4970f6e 0x125e3a988431406 0x7940c181cb0a45))) (q (q (w 0x141423b8a7490ef 0x5c04b4a03896a 0x4a41a8835d06ae 0x1d421aec03108d6) (w 0x190443b898d092e 0xfa42a284db040e 0x2d6415f868b07a2 0x179c16086af0552)) (q (w 0x51c0a085eb0bc2 0xbc41f1836b028a 0x177c3198a68892f 0xdac1d48049071e) (w 0xfa41284a758f6e 0x70c2f287390caa 0x940c081851746 0x87410f820714ea)))))) (q (q (q (q (q (w 0xe341c782f1092e 0x1edc1b583a90092 0x1a3c151863e892f 0x11d253ac2f107ea) (w 0x151412886550552 0x11d61b583d107d2 0xaa432ac67b0d15 0x2d162a28b2b8546)) (q (w 0x2e061788a750b1a 0x27c28f81f30305 0x4b426d850302e2 0x1ad431d8073010e) (w 0x17ec312864d0d56 0x1a2c34086830bea 0x63c15482c1057e 0xf441f484750a8a))) (q (q (w 0xbc41b58b8105a2 0x2cac33d869c88eb 0x50423a45f58546 0x82410e821b028e) (w 0xe341c784970006 0x1edc1b583a90092 0x190223ac3bd0d8e 0x19fa24bc1eb03ca)) (q (w 0x2e6a2fdc3f107d2 0x103c3c241e983d2 0x1a761248b5a8c9b 0x63c11c896d02e1) (w 0xaa416087e692db 0x19a616786688fcf 0x11d25adc09f03e5 0xdac1d480491742)))) (q (q (q (w 0x2dc3fb44758f6e 0x27c28f81f29733 0x5c25cdc17d08f6 0xa8c15482d30c76) (w 0x11d623a872a82e3 0xbc45ac868b0975 0x1fac1c6838f028e 0x12ee154836b040a)) (q (w 0x2e7641481790599 0xf445d0c2390d19 0x233424b817e9747 0x2ede0ad817e9757) (w 0x2eee06681450fd5 0x12ee5dd85e70975 0x1a34176823f1739 0x1a541c483d107ea))) (q (q (w 0x20a40e28182973b 0xb4c2bb800502b6 0x2e741c582c10502 0xa8c102836b0282) (w 0x6a416081848aef 0x8e45d182510716 0x8141b585770432 0x17ec2b78a3a8473)) (q (w 0x81457c85450472 0x8e6151865706d6 0xb322bbc8a70309 0x140c2bb817b0016) (w 0x2eb426c818f119a 0x1cb42fd89870362 0x51c143883d0e1e 0xdac15182a90472))))) (q (q (q (q (w 0x195c2f586bb0d5e 0x39425d8bbb0bc2 0x734043400b81c6 0x8e61798596839b) (w 0x151225dc565112d 0x1c3e1148577847e 0x164225dc5cf0975 0x67c36348a78a7a)) (q (w 0x1edc1b583a90016 0x292a51dc3bd08ea 0x1ccc39f8a4b8b9e 0x28ec015838b07c6) (w 0x1edc1d4800b0d8e 0xcd41b58475077a 0x28ec010802b059a 0xef41d4800b0d8e))) (q (q (w 0x2e1b584750f6e 0x86a23aca8f0715 0x2d6410485f51722 0xe3c51dc36b1656) (w 0xf941f586e31506 0x12423a82a306d6 0x2a3e1b587b70752 0xea454783ed08e9)) (q (w 0x11d600583bd06d6 0x1cd439e8a6b0e75 0x8440e8a6b8e7e 0x11d43638389033e) (w 0xef400583ed07c6 0x2a3c23a8b9e951f 0x14940f7812a88eb 0xc4c0d884d908be)))) (q (q (q (w 0x1b8c39687550616 0x2a0c35783eb0712 0x33406585e10c46 0xea43db804916aa) (w 0x2c23a883d06d6 0x2c1b58ab506d6 0x25cc39f430b88ea 0x258c261873d151f)) (q (w 0x11d41de83e3033e 0x67a1dec30b0d8e 0x11d41de838b051e 0x67e1b5830b0d8e) (w 0x2c0cf83ed0335 0x1e2a005c30b0d8e 0x28ea0cdc5c90b8e 0x104165419f8556))) (q (q (w 0xa041558b588617 0x1e4a23ac3ad077b 0x66c5da45c9808a 0x14cc3a5419b86d6) (w 0xa3458085e10562 0x106c1b585c70dd6 0xac6040811c851b 0x3340cd828d0e9d)) (q (w 0x1040c0419b8196 0xa362e483ad008e 0x14ce16989870e99 0x1d3a2e4c7ff0e91) (w 0x1d4c3a887490322 0x1d3c2e985c88d8f 0x1bae1c683e30ea2 0xa3409f8a930921)))))))) (q (q (q (q (q (q (q (w 0x157c26e82d31506 0x9fc1b585c90c9a 0x17241f1838b0502 0x1d443a7836b0ba6) (w 0x108c21384290dd6 0x1aaa2e4c36b0d8e 0xa3c1048bb10bc2 0xe341c7821d130e)) (q (w 0x66c3a8464d828e 0x51c146864d0ea6 0x66e1b5800b0b92 0x66c21384290a65) (w 0x51c146864d1506 0x66e005836b0b92 0x194a299c2f30a4d 0xcc0dc45c9953a))) (q (q (w 0x18c1e685c88373 0x23f429982d28b93 0x172c2ea878e8a67 0x1b1e2e587528c9b) (w 0x13b44ac8a1d04e9 0x157c2e5825f0b82 0x1d4420d87530e92 0x1a4a375c19b0016)) (q (w 0x108c213842906d6 0x2b0a349c6eb0016 0x60c2a281e50aea 0x1840238141042a) (w 0xef454183ad051a 0x109c1b5896f05a6 0xa0406580cd0852 0x43c03a89cc8f27)))) (q (q (q (w 0x46408e83530226 0x1d1c36785d508d6 0x194c2e482e903de 0x3243c9838b07c6) (w 0x108c20d836b0d26 0x1bac0058429084e 0x66e3a880310336 0xa3c53c82090bd5)) (q (w 0xe341c786d1043a 0xc444f445c9828e 0x172414782090d27 0x51c1b5838f043a) (w 0xf3458083f48b93 0x1a54143838b130e 0x3340658a830bc2 0x66c0a3828d0b92))) (q (q (w 0x176a0cdc00b06d6 0x29d434783ad01c6 0x312375c2f107ea 0x38c1d6479381c6) (w 0x108c58085e1033e 0xe3c51382f10dd6 0x81454c8bbb071a 0x73c280419f86d6)) (q (w 0x1a2c0b18b17094a 0xb441ea854515f2 0x140635d836b040a 0x1a0c2a2823f0d19) (w 0x1a361028829094a 0x1a0c10c8ba10a89 0xb2c346816302f2 0x10b4188830d062e))))) (q (q (q (q (w 0x123a346c69b040a 0x19342e087990abe 0x1eb45b8878c8dd7 0x233410c813f0dd6) (w 0x94c27684f304ba 0x58c58b84b7094a 0x2be4238868b092a 0xf5428085450a2a)) (q (w 0x179c541841b0d1a 0x9fc065800d0cc6 0x1292375c36b040a 0x25be0b18b170b62) (w 0x1bac213842910cd 0xdac34646eb9506 0x16bc383468d9506 0x1c1e116822b02c6))) (q (q (w 0x1a3438383a7058d 0xe2c1e683f505da 0x67c54186950dd6 0x81454c8bbb0016) (w 0xe2a346c19b06d6 0x108458086e30502 0x32c54185e10d1a 0x2a645dd800b033e)) (q (w 0x67e0cd836b040a 0x15942d0840f0f0d 0x1a362bd85bf0a8e 0x20f44c383cd07e9) (w 0x2a0c34a814706d6 0x2c04371874c87eb 0x2a0c2f083f50842 0x67c0a387eb0196)))) (q (q (q (w 0x66c1028bbb1532 0x135a0cdc00b06d6 0x2d644f4419f80c6 0x12921fac36b0412) (w 0x1a5c0af842d1142 0x19fc321860f0d02 0x12940bc82ca8dd7 0x5e40e8474d8d06)) (q (w 0xc6c12d82cb02fa 0xc5c214874d0cce 0x1514375830d0632 0x504124858d1702) (w 0xfb41fa821d0436 0xe3c513838d07e2 0x78c1a741d186d6 0x574165818303ca))) (q (q (w 0x183c15580610d12 0xc2c1d6415d8c86 0xd3e18881e3861a 0xa340a0820702ba) (w 0x2e040f1815c87eb 0x5041fa821b0492 0xfc41f681d1051a 0xdac1c78a27071a)) (q (w 0x70c39c8b3e82bb 0x6142a082070496 0x9410e821f0302 0xfc40ae8001028a) (w 0xdac1c6838f144e 0x1fdc53483ac82bb 0x85414685df0c66 0x74606580cd06d6)))))) (q (q (q (q (q (w 0xa342f086930bf5 0x78e06580cd06d6 0xdac10a81d10716 0xf542a241d182ba) (w 0x1fdc1d683bd15f2 0x8561b580cb019a 0x159423b8505161d 0x5740e8821487eb)) (q (w 0xdac1a7897483a3 0x85c3e987230472 0xdac1c481d1051a 0x856005819b02ba) (w 0x184356884709ad 0x165c179867b0556 0x85c10a8421083a 0xe240e8828d0282))) (q (q (w 0xdac005819b02ba 0xc4407383ac83a3 0x2a0c00682d30c1a 0x3606580cd06d6) (w 0x39e15580610591 0x3210ac25b1219 0xe2c1e683f101ce 0x66c005815d03a2)) (q (w 0x78c41e400d86d6 0x340a3828d0b92 0x360cd800b06d6 0xc3418b85eb0e99) (w 0x15141d686eb01c6 0x504124858d1702 0x289c10d83ed07e2 0x2eec1c6838f0fd6)))) (q (q (q (w 0x5761b582051532 0x17ea0e8c1630949 0x32c2f083891712 0xdac1028a9902ba) (w 0x85c5d541e39776 0x1514341872302c6 0x17842f383d50a02 0x2a0c5978bbb0196)) (q (w 0xdac1028a9902ba 0x7a45db86448473 0x165c09582170492 0xbac1798461152e) (w 0x1a6c10282d3085a 0x5f40cf859683d3 0xb3c10282190282 0x20a40e2817e833f))) (q (q (w 0x85c125864502b6 0x1a0c2a28571033e 0xc3418b82cb03a2 0xe2c11c81e90622) (w 0x1abc597861f03c6 0x2a0c2ed85e70bc2 0x66c005815d0196 0xdac1028a991776)) (q (w 0x714414415d801a 0x179c322815b105a 0x86406582490496 0x2a640ae81470fd6) (w 0x66c00682051776 0xb043d3400d86d6 0x240a0aec3ad11a2 0x6120cdc5ab09de))))) (q (q (q (q (w 0x11c1d6419f835e 0x18bc1558061122e 0x78e000834f0cf6 0x5720f4c00d0e55) (w 0x57605b862f0c72 0xdac3fb87e70759 0x78c33d815d0056 0x5761b5802b0502)) (q (w 0x1cdc3ad84ed03a1 0x9a42b282398b82 0x96e2ea857b112e 0xeb41158b2b1155) (w 0xb4c2f580e3041a 0xa2412d873f0852 0x289c20d873303c6 0xdac1c6838f05e2))) (q (q (w 0x140625a8488869f 0x22ac2e4c0e31215 0x1a2c5c7860d841a 0x940c0468986d6) (w 0x1a4e4d785eb005a 0x1a2634981630d11 0x1cea1a7c34f0e79 0x1cd439f873707ea)) (q (w 0x1c8e01082cc8dd7 0x5841d68045122d 0x18ae31585df01ca 0x13b42a0897f0b81) (w 0x1ce60b181d10946 0x148a3a6caa70759 0x19043758497033e 0x82c0ac815b1392)))) (q (q (q (w 0x1a0c3148545122e 0xb042f585e10bb6 0x10b41ea82ab057e 0xdac31586970d66) (w 0x1724129868c833f 0x1934015841b033e 0xdac1d388d10e7e 0x67e015836b0e9a)) (q (w 0x28a402e825b0df9 0x67c18883ad01c2 0xdac1cf83810e7e 0x14020cfc0c90836) (w 0xc413142c188ee 0x68e01881a284c7 0x1f5a280c0310f85 0xc442d45238062))) (q (q (w 0x4e01880128dd7 0x23e237ec0311005 0xc400b47a78062 0x6e018801a802f) (w 0x23ba0fec03103f9 0xc403b47c38062 0x1a2c140867a8063 0x109c1b583bd0c1a)) (q (w 0x1de1a7819f0852 0x94c2e487230c55 0x10b417686970d1a 0x1cfc326841b12ea) (w 0xd3c0cf838b079a 0x161c1b581e90016 0xd3c0cf8b89001a 0x161c0f4800b001a))))))) (q (q (q (q (q (q (w 0x199c43b825c8c57 0xbb434d820b0042 0x8bc11689f905ea 0xc441d38975085a) (w 0x58c39c89af118e 0xf8c1e68a6b0c56 0x193439f819f0716 0x7a41a7841b06d6)) (q (w 0x67e005800d0b0e 0x2a9c315c2ed0e45 0xb1a346c5870ca6 0x1a341d6472385da) (w 0x10a4213800d069e 0x7a41c5800b033e 0x27e2346c36b0b0e 0x18ae07386530c56))) (q (q (w 0xe2c0cf8429084e 0x161c0f4834f06d6 0x6ca3ebc00b001a 0x93c166817b02f2) (w 0xbd4176865b0636 0x1c1c0ad825505ee 0x2ec4d785c90ca6 0x109c006834f0fae)) (q (w 0x7a41c5819f0852 0x1a341d3836b0b0e 0x1dc3a6419f8016 0xd3c1b5819f0056) (w 0x2c2c3800d03d2 0x231c4d289f880ef 0x1dc0cfc163135e 0x7a4006800b069e)))) (q (q (q (w 0x82c38740778b0e 0x3401589f88367 0x93c0728474849f 0x1dc20e81e906d6) (w 0x1e6c39b424f8016 0x26042a244758e7e 0x2cac2bb85f48d1b 0x2ec2e483ad0502)) (q (w 0x7a41b5824f01c6 0x1dc20e84230b0e 0x2694067424f8016 0x58c23a4577935e) (w 0x18fc2fe85770beb 0xdac127838b07d6 0x10840f4841b001a 0x2c03b841d0846))) (q (q (w 0x1b8c2fa8692849f 0xe341c783eb03c6 0x106c006836b049e 0x1074211842103d2) (w 0x172203bc00b00ee 0x17ac0ad80bb0d1a 0x78c333802b0d26 0x10841698b010d02)) (q (w 0xdac140841d0846 0x340ae800d0016 0x576005841d0842 0x1cf2127c1af02a5) (w 0x341b5815d14be 0xfd4381415d80ee 0x4e437f87110e12 0x140c0f285268beb))))) (q (q (q (q (w 0xaac1d6468d8a3e 0x1c3e1b5869381ca 0x199c12e82330b29 0x25d41ea85450d06) (w 0x20c40d88a7a8e9b 0x56c3a684270fa6 0x27e405d89af0b92 0x2a9c1d683110e1e)) (q (w 0x574006800b06d6 0x1cf4015838903d2 0x1c3e1408077001a 0xf344ba83f10e79) (w 0x16d40f58b028e9b 0x82c1108b931586 0x1ae4306854513f2 0x19ec340816102b6))) (q (q (w 0xfc42fd86050aee 0x341b58b2f0ada 0x1d3439e800b079a 0x57403b800d0016) (w 0xdac0f4870f0716 0xc3438782c682bb 0x576005815d0622 0x7a2110c5711295)) (q (w 0x5760ae800d033e 0x1b120cfc3ed0f9d 0x44c08785778026 0x1fc409283590112) (w 0xeb403480e10d9a 0xc241888a2904d2 0x2c20d836b12ea 0x11ac006873f0e66)))) (q (q (q (w 0xfc4399873f0b9e 0x67c1c68a2707c6 0x2c20d800d06d6 0x1dc006873d02ba) (w 0x19ec0f1868880ef 0x109c006836b165e 0x1cac1f8800b0852 0x341b587cf071e)) (q (w 0x7a20cfc07702ba 0x1dc211819f069e 0x1de006800b02ba 0x5761d6831112e9) (w 0x1dc0cfc36b1079 0xd3e0f9891283c7 0x2d6a306c3cd12e9 0x83c039812d031e))) (q (q (w 0x266c2f9864f0c46 0x60c2fe86010bfe 0x11c02080cf051a 0xc641d680b71732) (w 0x134c3068311061a 0x198410a420f898a 0x18cc31a86150c7a 0x150423981c30ede)) (q (w 0xa416d8b67134a 0x83c00180010042 0xdac426858909a6 0xfb41f8800b079a) (w 0x78c1c4800d00ee 0xdac05b815c841f 0xfb41f8800b079a 0x1040c1415d83c6)))))) (q (q (q (q (w 0x63c5cd8047042b 0x1cc126812d075a 0xc441868319062e 0x17cc32786590c46) (w 0x180430185ff0c7e 0x57406789f90bfa 0x258c24084870286 0xf341b5820f0b1e)) (q (w 0x1dc1f683f10016 0x1ce0f18389001a 0x5fc0e581c90fe5 0x1a41a7856d12aa) (w 0x22cc269899b0ede 0x149a0aec56d109a 0xb32107c1830586 0x13fc107817d0a36))) (q (q (w 0x63c119896d0b6a 0x163c2438143049a 0xeb42a2847302ba 0x15b400380b70176) (w 0x1dba0aec67b0d72 0x840148b6708e6 0x19440ae80cf0002 0x2cbc31d86050cb6)) (q (w 0xf341b580730852 0x3403b83f10016 0x24da039c1e30712 0x1cc5aa415d8bca) (w 0x1da039c07706d6 0x29ec4ba418f850e 0x83c0a18992841f 0x17241d68311050e)))) (w 0x1cc28e836b01c6 0x2c1e683ed00ee 0x69f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16617114660564635238629881849370001412),(4,8449622214436684710036),(5,51682885673001),(6,47834460495913),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(23,120960775798917),(24,6862968007225662095493),(28,9003002018649834406021),(38,999917878961578119),(39,69823657410009289765052548),(40,122058542735495),(41,126457663250575),(42,14647097629632178044934),(49,62128782958640),(57,562997787881816105),(59,54981420556329),(71,7674777876554807648392),(95,155037179535383),(99,1466523),(115,47833319546887),(141,14765482124),(151,140204712960173),(152,1148557009375518910),(153,16980517069),(154,17114734737),(167,10773132750418941878276),(168,10773348923201055662084),(169,10773348927599370608644),(171,11544076420),(174,274751466596843564),(180,463918594536169513),(182,17531416839961858464342022),(183,10847144907794660253702),(184,222855504012169952133688647686),(186,11678310534),(196,9445872495206566863053),(198,1153060609002873019),(199,47834460626985),(200,140204713058533),(201,220455974060076),(205,1000293939306824141793743487026),(207,55531511930965),(209,102266259734690),(217,441397847418920998),(220,1351821),(222,130306893258900),(230,1216014784571498502),(232,495452588557656105),(235,9076843046387410583686),(236,8191282194922742087814),(237,633902378359595187678180262094),(241,50583374045225),(244,47834460504105),(254,132503634845858),(263,237713202851774116047855476780),(264,120956212355205),(266,216195324652478471),(272,563003834994483255),(284,5192928277476289010412361116713001),(290,1144046262788087982),(291,137451705688242),(295,10773389486384832880644),(301,631425892895669245612875218985),(303,12818825270),(305,140200551743650),(307,69825297276990),(311,423386199232012307),(313,26391030841361),(315,887298196832829572),(316,896305396087570564),(317,950348591616016516),(318,124804368744580),(326,391858250309730311),(333,116561924366468),(334,125358017388676),(335,125358554259588),(344,120960037789844),(349,117661570228358),(350,126457663250566),(352,9003096605238333579460),(361,224306412503116),(363,923326993851793540),(365,454889953395122181),(366,932334193106534532),(368,15089828495700107870212),(369,986377388634980484),(370,454917444139106381),(371,119860593524899),(389,43985162919943),(394,38387453479846891496267846),(397,224854020571180),(398,69826572378191),(422,508966138030718993),(423,4612104901027193757715),(430,5192893613644031880426393366282390),(434,131956429430928),(435,1071984270166769830),(442,14757823148216879308818),(458,990910679573102740),(462,34088551882774),(475,999917878962077846),(478,3320805793169309999122),(489,10256777048639016419346),(495,9371954918370892693659),(496,140202498285778),(506,1148550411634647206),(507,4575211414528975290444),(539,9445818456959042117839),(552,33854018585810625662386222),(570,1139532759971971124),(582,1062977070777794724),(585,56630687752199),(587,1783487578738401321),(588,4095641109555126394930),(595,131407277514886),(598,55531042119757),(600,68726255394893),(605,140204511650017),(606,55531042136100),(607,572025878461669447),(608,572025877991931983),(624,9445872508950864920789),(628,1080994217999302828),(629,1135039063399170220),(640,9445746394416664862917),(644,1153061708514320574),(645,1148553161084747938),(648,131957436235919),(649,1144046262788145326),(654,68726255427661),(657,12819202210),(665,123314603001751481291939888),(699,8043708269820587851828),(700,1153045214430691535),(705,1148553160883421371),(706,1144052860663316666),(721,140754468831452),(723,9408812373322977894598),(733,81917643235378),(736,1153061708313116862),(737,131401304367238),(740,47832917008403),(748,56631426015279),(749,213856219611140),(750,122058542596243),(751,216055242866692),(752,218254266122244),(753,414377898519330836),(754,213858904293420),(755,222652312633348),(756,3318039),(757,224851335888900),(758,486444290798026772),(762,734156016010969188),(765,1783494178157273166),(767,3252501),(771,9261305965378909757502),(773,3252503),(775,3320765255823988736044),(776,3350807),(777,3186971),(781,3318043),(782,3350811),(786,3318049),(787,3350817),(789,168796006615221845511999943814504564039698),(790,3252517),(792,3350821),(794,3252519),(795,8744711522236567945300),(797,3350823),(798,216057927548972),(799,213861052039244),(800,217707194990636),(801,216060075294796),(802,222105241501740),(803,1013428677709955220),(804,4132331908230449299472),(806,141304223744096),(807,3285297),(809,4575224926977527496780),(810,3763586205431351590988),(813,3350845),(814,3187007),(819,3350847),(820,1567320846489067599),(822,3219781),(823,3252549),(824,3318085),(826,3252551),(827,68726255132717),(829,222657145061452),(830,14647120165776485146642),(831,217709342736460),(832,218259904036963),(833,224307217989731),(834,216060880781411),(835,33853465129440271045066768),(837,222108194734179),(838,906210194089666827543739220009),(841,47834259185671),(844,80273342496808),(846,68723436593188),(847,3187055),(848,454893802491289620),(849,1026900988382969956),(850,954843394345042004),(852,1134987379439861884),(856,1143994578694602878),(859,1080944183911415920),(862,963850593599782998),(863,80273342496822),(864,1035908187637710950),(865,1008886589873487968),(866,80273342496820),(867,141304223744054),(868,454910295165706260),(872,486444288650321940),(877,5624908488673081985938627359446261627037378280062340596858898),(881,1837521980522930254),(883,463926292661051433),(885,1013422079700615318),(887,9003042556542897651821),(888,1080994217999433876),(890,9445872508401713119380),(892,463926290647785513),(894,77380587606836831451463842),(896,572011034853392434),(898,270245118056210477),(899,8275537585286510760625446454632470),(901,9039976579837755703462),(907,567041827846159126976353247292),(913,51132458647620),(918,486444289657053225),(924,77380661294669605875671081),(928,454900949786730532),(938,454900949786730537),(939,9445872500154570547348),(940,32989040254996),(941,126449676247092),(942,1787980734951243780),(943,1080990362929848372),(944,454896551270432809),(945,9003002017000365129797),(946,4612194980714644938793),(951,88859811120683203371794438),(958,1751952487889862727),(964,67627347927078),(969,26297162090371741957390355),(977,76473561164703732423573598),(978,68726724984891),(979,102266460979345),(983,56631157776466),(984,436896998114320454),(985,69825297096763),(986,69827377741886),(987,51682885672982),(988,563009333223923780),(989,1148541614803321040),(990,108313439240333),(991,56631157776406),(992,21103522817663573781386730943262277636),(993,1148550411634221218),(994,572019281995743291),(995,1153061708313116883),(996,454892702778163205),(997,123710025072692),(998,51682885394454),(1000,17114521813),(1001,69827377725500),(1002,10134519894),(1004,60480052568134),(1005,140204713083100),(1006,192970331111500),(1007,119303454752808),(1008,1148557009576796380),(1009,1148541614937571544),(1010,140202833838296),(1012,69827377872990),(1013,30240126828564),(1014,135255031472338),(1015,9445872511151297495188),(1016,140202833264782),(1017,69827377872958),(1018,1153061709319930092),(1020,387322213545590788),(1021,30240126607365),(1022,1139548161054572653),(1023,1153060609002873052),(1024,563009333827960868),(1026,463901001544704022),(1027,9999908916),(1028,140754468700269),(1029,1013428677844189334),(1030,29319882602901320837316652),(1031,1139534415481462938),(1032,46733808001044),(1033,1153061707440652496),(1034,572019281996005438),(1035,3136320334185749331972),(1036,13221101638),(1037,9445881522749001547998),(1038,62128917086216),(1039,121510263562405),(1040,32989040255012),(1041,563012082606768164),(1042,572010484829143110),(1043,16980336855),(1044,34088551882790),(1045,486444291267928132),(1046,454892702644117542),(1047,51682885673030),(1048,69827377856604),(1049,76473634987712128990462130),(1050,454917442998018089),(1051,1080989263283986486),(1052,62128917282848),(1053,9261364533069014925476),(1054,55531511914578),(1055,122058542899350),(1056,125350030385204),(1057,125350030385206),(1058,563017029805252677),(1059,62128917102600),(1060,62128917102660),(1061,563009333223923732),(1062,563009333827764284),(1063,68725651431484),(1064,563003285440069692),(1065,55531042111558),(1066,382843355278901268),(1067,572008833883758630),(1068,436895898602676292),(1070,9445881522749001547966),(1071,30240126844950),(1072,45633423851542),(1073,47833453846550),(1074,563017031214735452),(1076,14765162643),(1077,936845491127328910),(1078,68725651243059),(1079,73753219726077949579468996),(1080,8449599696438547349637),(1081,122058542530583),(1082,1144031959606616104),(1084,72543814246061062355009672),(1085,114358941237381),(1086,139102718173394),(1087,14765744276),(1088,572019281996005414),(1089,563017031214342189),(1090,4649007398023202455628),(1091,1013430876934693072),(1092,990910679572062229),(1093,9002984003701568995476),(1094,508960089911697440),(1095,60480052420678),(1096,495452589698629654),(1097,572024230469492830),(1098,74357239914028594649227462),(1099,1153061709118619873),(1100,9003074083391569952837),(1101,4058770141607484596265),(1102,382843355748802580),(1103,120957890240660),(1104,38387490413869084560539692),(1105,56630419439654),(1106,414377900465856583),(1107,68726725247027),(1108,1026868549500960788),(1110,1153045214162190541),(1111,1153054010859258061),(1112,1153045214363582679),(1113,563017031214735420),(1114,9076870067985173766183),(1115,9076838540034976899143),(1116,563012082606833700),(1117,972894630654935133),(1118,62126970511368),(1119,62126970707985),(1120,8781505959783715618961),(1121,1153060609606975701),(1122,56631627538470),(1124,14765482132),(1125,56631157776422),(1126,33539064520742),(1127,8855473099851636269140),(1128,56630687973398),(1129,104463672131679),(1130,572025879736934494),(1131,74357793415439894416244902),(1132,13221101576),(1133,8781690634858913120422),(1134,1153060607929024717),(1135,8892371100950437871782),(1136,43985028849681),(1137,62129655119889),(1138,9372026932528314458153),(1139,60480052453414),(1140,572019282331623472),(1141,53331481591816),(1142,626471412470538323193282412624),(1144,9076870068535266418886),(1145,9076838540037124833391),(1146,73752444949314401467441285),(1147,9445881522749001416894),(1149,69825498669118),(1150,1837530776884428881),(1151,4685896383670841393178),(1152,495452590638030889),(1154,9261364524271848161428),(1155,604181237950323938583386914886),(1156,37480722248671019093557292),(1159,53332421550148),(1160,572010485097603104),(1162,17114833111),(1163,88255274414892394825711620),(1164,45633893752854),(1165,25994192765705135744663556),(1166,139105000063189),(1167,463924642386993193),(1168,140754603065566),(1169,69822679752751),(1170,247725470047715335),(1171,1144034165945630846),(1172,563017030140862524),(1173,130299711840327),(1174,17181958320),(1175,140204713099486),(1176,572019282331623504),(1177,563012082607079492),(1178,572025879736918076),(1180,4612172457768168833068),(1181,1301610115526746156),(1182,27203708975711765798486060),(1183,567488191758975020),(1184,62129789739056),(1185,360325356873654309),(1186,17181311039),(1187,990910679573217428),(1188,73752887702699021316554893),(1190,972895730905170070),(1191,68725651243067),(1192,9408965508355497582782),(1193,508963389318750249),(1194,69827176046639),(1195,69825296998447),(1196,140204713083116),(1197,633898146602546530435076145214),(1198,17114734768),(1199,59380406648917),(1200,37480832969667857997201452),(1201,486444287844851717),(1202,1026940575633997924),(1203,558479892791279660),(1204,30239858483222),(1205,247725470584791078),(1207,38387195229924111663145001),(1208,68725651152941),(1209,140204713017564),(1210,4649011904371877331020),(1211,56631425687559),(1212,59380540940324),(1213,56631426277455),(1214,454917440850272261),(1215,105007051849766),(1217,59380540940356),(1218,141295566585910),(1219,55531578957860),(1220,69826371149918),(1221,69825297104955),(1222,141295700902000),(1223,1432213958185967674),(1224,9445881516150925017278),(1226,572024229395554336),(1227,62129185644621),(1228,122059146903687),(1230,53331616120840),(1231,108312969494662),(1232,4612140933121606918180),(1233,4501446957881608257557),(1234,22542538678277),(1235,9408839397120100843670),(1236,53332622827552),(1237,105011884277854),(1238,972895723387936791),(1239,47832447107091),(1240,572024229395554366),(1241,69826370846779),(1242,563017029335531597),(1243,33853944789827131569438764),(1244,33853944789827131569438781),(1245,15053047628335000698926),(1246,30830929201458765682499590),(1247,68725651497020),(1248,981902380337037398),(1249,50583642480708),(1250,140753663148177),(1251,463926292258414633),(1253,9445872513900345172141),(1255,1824027674583752780),(1256,1783495277937418316),(1257,1004420928631717972),(1258,906210194089666827543604756526),(1259,563012082606932016),(1260,1080987069898653895),(1261,14462706768234515324934),(1262,9076798001593969721415),(1263,4501446951832817950743),(1264,4612194980717128228932),(1265,68726725247067),(1266,14698053772),(1267,42041825443638678169279933591151755396),(1269,69823657410009289765077124),(1270,120960037585041),(1271,792713258406576263),(1272,906210194015744717419274641447),(1273,1144046262788169902),(1274,53331616104480),(1275,15089670863666976956420),(1276,234198726703366148),(1277,68726255534157),(1278,28110661563314022130049030),(1279,563012083211083824),(1280,10134519848),(1281,1148550411634647238),(1282,563012082606972988),(1283,609136020532996765652872249492),(1284,1044961020786016365),(1285,1148557009711120574),(1286,62128917299232),(1287,122602056810576),(1288,74357424381469331744276614),(1289,62129319985231),(1290,56630687957060),(1291,62128917299292),(1292,9003074085041173471396),(1293,17114833109),(1295,572019281391935567),(1296,9003002018649968648388),(1297,55531914567716),(1298,55531511914516),(1299,52232909922324),(1301,549493036112338997),(1302,9445881505702812704918),(1303,441397847553171511),(1304,1013431976714764369),(1305,999914030134444182),(1306,8523368657784919343254),(1307,1153061708313141438),(1308,1153061708312993982),(1310,9076770979996205965462),(1311,9002984002601856114836),(1312,8302007727800557535380),(1313,4612240016713468903485),(1314,9076838537839242788999),(1315,16980304085),(1316,572025879736934462),(1317,140202833838288),(1318,9003002018649833898131),(1319,1139548161054613724),(1320,1153061706366836926),(1321,131951059804241),(1322,1013431976446263501),(1323,936861434247258248),(1324,1085480221950484616),(1325,2597141),(1326,118761685418120),(1328,83016819294246),(1329,9076798003793396162710),(1330,1108005919353659542),(1331,1098997070630109380),(1334,9335065929974743187652),(1335,50583239294981),(1336,981901280825409620),(1337,116558232862804),(1339,71939646596776409689276550),(1340,1837528577726980174),(1341,38386715538020300621275180),(1342,9003074085041039229100),(1343,88859848212345678522023942),(1344,139104396083420),(1345,1842018980395655174),(1346,2535603286540910613948541442342918),(1347,118757189099655),(1348,9002984002601856041107),(1349,1004359347591372841),(1350,563017029805056045),(1351,1139540462861795380),(1352,3579091739247999860805),(1353,140754468831459),(1354,309514329703929954547395837996),(1355,563000534513369133),(1356,391858251249369095),(1357,1405117108963543684918484574712225697196294150),(1359,563012082607030308),(1360,563003286044188752),(1361,17181425713),(1362,73753182904656193365115084),(1363,3209981195393813356548),(1364,59928753053766),(1365,9261373532570748764310),(1366,631423777755100336306609701014),(1367,17180385329),(1368,572025879535558743),(1369,309519165997522238921022537734),(1371,71939646596776409890603142),(1372,549493036716564530),(1373,1153054010859307213),(1374,62127776063527),(1375,307043285955912527111399260236),(1376,69826371084375),(1377,38386900045993434027507756),(1378,1022438075987951764),(1379,53332622811168),(1380,30829305680793252013326340),(1381,2140029502323630850052),(1382,68725986926624),(1383,1026938368556441637),(1384,1134986279256858705),(1385,30224768984008543076139012),(1386,1008926177124515936),(1387,3320765255821304053764),(1388,53332153065540),(1389,104466155225230),(1390,463926292795285545),(1391,495452587550883862),(1392,572013781216305199),(1393,454892702778335252),(1394,1153045214430683344),(1395,311979932732338774043544043524),(1396,3542193746401240399948),(1397,508950742586228783),(1398,247606143699950350403966746630),(1399,314474552341826793549437788213),(1400,572024230469533775),(1401,3984951630218375176245),(1402,51682885648463),(1403,69824827506767),(1405,454896551270432813),(1406,234199826416320516),(1407,508950742452011053),(1408,1783478785128718412),(1410,1067476821644869837),(1411,27203967239140392348729348),(1412,16980476129),(1413,1153045214564884688),(1414,572025878663061566),(1416,454892702644117512),(1417,9076870068535266394247),(1418,81917643251765),(1419,463904850171043881),(1420,463901001410486280),(1421,9003074083391569174565),(1422,558479892791304238),(1423,15052980065543490486348),(1424,309519165997544756920166334510),(1425,572019281996030000),(1426,14905532195049400811564),(1427,2535576056092172229027221800861740),(1428,3394583752918373408805),(1429,3689794720588882346055),(1430,31133566525269388095316006),(1432,549493036447842323),(1433,51683154124870),(1434,55531914371117),(1435,8707908163813708046500),(1436,179771359150084),(1437,122055858217102),(1438,463922444504588329),(1440,139104396026076),(1441,68726725238869),(1442,302087596051928944325132083250),(1443,201764276387884),(1444,90713736257586),(1445,279808000370424894123485380652),(1446,69827377856572),(1447,572010485164728400),(1448,572019281593335895),(1449,34156176249234388490338350),(1450,55531042127892),(1451,3394583758416468148230),(1454,572024229798355023),(1455,1013430876867567824),(1456,7383104139014794921884396546482217),(1457,69825901322327),(1458,200664764760108),(1460,4685981960860659916841),(1461,549493036112338963),(1462,283753167957860360),(1463,143617668984422448746939432964),(1465,68726725271643),(1466,68726724976693),(1467,14610393325660497461292),(1468,27203708975711765798461486),(1469,62129789599789),(1470,240188478467466595579633975340),(1471,436895898468458528),(1472,16617297288917450319783150509495918642),(1473,155037179830299),(1474,30829748429675369062522886),(1475,563017031214809165),(1476,6375989316),(1477,14647106637931078631428),(1478,563017029469773901),(1481,26391030702085),(1482,891803995751981191),(1483,62129655373895),(1484,243207025671061508),(1489,15053110685878018875453),(1490,1837538475210555468),(1491,15053115172981817532478),(1492,490917101146767368),(1495,2576081446922891215255984782090246),(1497,2576009637333004807194080471728132),(1498,77380586962747861326274601),(1500,69825297080375),(1501,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506950,get4 s2506950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c1b5820f0db5 0x83e03b80730a3a 0x189404fc12d013d 0x7ca28dc6450c92) (w 0x184c327861f013e 0x146c12080bf0c32 0xc3418c83ad044e 0x26940ad820f0622)) (q (w 0x27e4010802705b6 0x13142c7854108e6 0x1214146858909a6 0xf341f6800d090e) (w 0xe3c0f1834f0016 0x1dc039836b031e 0xeb43be85fc804f 0x9c0148aa7019e))) (q (q (w 0xf341a7818f071e 0x34005836b03c6 0x9e03b80730a3a 0x2cb2039c4750e79) (w 0x24040b181b3131e 0x1b8c333807308e6 0x341b584210846 0x2c0f180270836)) (q (w 0x1cfa039c07703d2 0x2c20d873d04b6 0x9c039873303d2 0x5e44c3409f801a) (w 0x22a431589af0ca6 0x11ac19a8841059a 0x34399873d0baa 0xf8c01384790836)))) (q (q (q (w 0x1dc0f481e3079a 0x2c04f842900e6 0x4c00d86be8017 0x9e1028a98801b) (w 0x79c32240739506 0x1de31182490256 0x6c04fc0170aed 0x14ac2968488817f)) (q (w 0x17042a3855112ba 0x106c2e682690a16 0xb2a0c7c27f0dca 0x2a0c1de812b00be) (w 0x78e06585330c4e 0x17842f3807715d9 0x25c438a8205004e 0x107441c845903c6))) (q (q (w 0x32c1c5802b0842 0x1de005836b071a 0x151434581670949 0x1494290858b057e) (w 0x170413a84ed03c2 0x92432282690bce 0x9c54b85e715da 0x1c742e78715040a)) (q (w 0x32c0c7872500ee 0xe341c5802b0e26 0xdac39487270e3e 0x1de0cf841b0016) (w 0x1a620f1ca970c1d 0x147a0f4c0130036 0x1c9458088fd05e6 0x9c0c785e10bd6))))) (q (q (q (q (w 0xe2c01587130196 0x9a42e084ed071a 0x2c1b5871f0e2a 0x1dc20e841b0b96) (w 0x103c3ed418f833e 0x2c38f871d0abe 0x1ca403b819f031e 0xdac03940778016)) (q (w 0x63e4bb8a7e80e7 0x86201ec0750079 0xc6c341419f8a7a 0x83e24d816e83e7) (w 0x1c4a12dc26d1459 0x364361426d8016 0x2c38e42db81a6 0x17245c187928633))) (q (q (w 0x8741c7802d0bc2 0xdac013820500e6 0x2c38a434f8c3a 0x1e408881a288eb) (w 0x11d224dc11d0232 0x1b8c1f5867f069e 0x9b403b83cd0842 0x2a0c1c7451b8632)) (q (w 0x25d421682f10d36 0xd3c348442d879a 0xf3421686690d2a 0x542296c36b004e) (w 0x11421645338c52 0x10b65c482cd058e 0x1fac2ed824b0a65 0xe24143828913fa)))) (q (q (q (w 0xf344ba830d085a 0xc441d680e307e2 0x114c1e6800b12ea 0x11d41f8836b004e) (w 0x10b628d807704da 0x14b2107c20f0a89 0x146c2298077085a 0x1ca203bc26d08ea)) (q (w 0x2a441c5442d8016 0x1484392451b86d6 0x151c50584ed0a56 0x9d43ed84c303c2) (w 0xfb439385cb12e6 0x2c134851b07c6 0x2e8c2a2451b80ee 0x86c3e485eb08fa))) (q (q (w 0xf5a295c38f043a 0x11f45c0452d8ade 0xea42c683e90a8a 0x1fac10d838d071e) (w 0xc6628d83188a67 0x5a2bbc55f0fc1 0x6d404b811d081a 0x44c13a81a30f4e)) (q (w 0x4942e083310222 0x110413487f104b6 0x1edc07086e50b9e 0xc6403b800b0192) (w 0x11d41028532836b 0x9b428d807706d6 0x14ac569425b836a 0xe341c7802d035a)))))) (q (q (q (q (q (w 0x1edc07187eb0436 0x96c23a8205004e 0x1dc005836b036a 0x5c0f4407784da) (w 0x3600b800c836b 0x149203bc0770859 0x23240d141e989e6 0x17240e4816e84b7)) (q (w 0x95c1074319935e 0x83e115822d0b5e 0xb22216c1cb02dd 0x146e144838f0042) (w 0x5ba295c289160d 0x13dc2da45338c76 0x15b41f48b448be7 0x1a0c380460186d6))) (q (q (w 0x18160d782188c07 0x18362e8835108d5 0xa1c1de82090c01 0x180627b8520877b) (w 0x32c06685e10bf5 0x962309c38f0716 0xef230ac63d0cbe 0x15b45c6861307d2)) (q (w 0x2bea1dec36b15ee 0x29e42a2868315e6 0x7242d782550c7a 0x8b411586330c76) (w 0xdac1d382a9041e 0xb4a107c429040a 0x38c2f5852b0e46 0x2c10783ad0a36)))) (q (q (q (w 0x9b423a836b004e 0x83e03b8429084e 0x1a0c264814b090d 0x9542a284ff0c82) (w 0x2e9c2b98ac104ae 0x146e35d82050ca6 0x10b6414842d0b71 0x190405181a90e09)) (q (w 0x10b412b8255039a 0xbb417b82cd00d6 0x17bc319812d0a36 0x176c2ef85f90c46) (w 0xe3c06680730bc2 0xaa457b82050016 0x9c4178077077a 0x9b43db80e306d6))) (q (q (w 0x17ac301400b88ea 0x2c14482870a56 0x81403b8af70552 0x38c417836b004e) (w 0x2e23a826d0f6e 0xfac1f2834f0cfd 0xdac57b800b0dc6 0x83c23a826d00ee)) (q (w 0x109c214852a8017 0x32c013838b00ee 0x11d41b5800b071a 0x2ebc417407384da) (w 0x2c1c5838d00e6 0x1dc1b58027040a 0x9d2005c47504da 0xac40e402783fa))))) (q (q (q (q (w 0x6c40ae40738042 0x12ba051c1cf00ef 0x10fc30641cd88e2 0x9b629986e2841f) (w 0x68a176c2ef058d 0x139c0d142f783a6 0xdae2f08b00869f 0x12821dec9550c01)) (q (w 0x2c820b3c4f302ce 0x3ac362442d8996 0xff4206801a88eb 0x27e1fe809f095f) (w 0x13ce1fd840b017d 0x171228dc27f1411 0x8b2288c1290a22 0xfa4307453382b2))) (q (q (w 0x72449f45ef87e2 0x135a301c22d0bf3 0x9ac41f460d96ca 0x184e1ab846e84d7) (w 0xe3230ec6351601 0x5ac56546298b1a 0x18ee0d689668c57 0xd24165464f8466)) (q (w 0x194e0a28bb28ca3 0x11aa330c96f0751 0x2382333c327063e 0x4bc13146698692) (w 0x16f419688f6825f 0x1e9c13a45bd8af6 0x1a4640486d08d13 0x6d234dc4e30a45)))) (q (q (q (w 0x7f236dc1190226 0x141c4934701831a 0x138c0d147058a0a 0x1d3625a8a188e1f) (w 0x29f21a7c57f069d 0x8622cec59d0aae 0xd3c2d1477d8ca6 0x184423434f8b42)) (q (w 0x1e6e2788b4a8f27 0x8423dbc1410431 0x1840c1421181b2 0x1f5e06d8a728f9f) (w 0x225a3f0c443134d 0x157c1a747e78b9e 0xc60088030869f 0x5c218cc0070631))) (q (q (w 0x8cc57341718556 0x200e06988688fef 0x20261a0806715ad 0x16842d1857f0e1d) (w 0x15f41fd85a08e1f 0x20e60d88520905f 0x202616388090591 0x41241fc1130249)) (q (w 0x2540ba485b80de 0x21de17c829a90cf 0x119a23ac0ef08e9 0x10440da489786a6) (w 0x10542d143ff87fe 0x9d40fa86fc9153 0x5420a86a483eb 0x9d237ec0190022))))))) (q (q (q (q (q (q (w 0x25020fbc70f03ee 0x22ae13a84ed03c2 0x231e03a80df0239 0x10fc477c08d0251) (w 0xfec2058a7091ef 0x4a419080b087f7 0xa4c248440b811a 0x12ca47cc56109ca)) (q (w 0x23fa480c9f3063e 0x19fa47fc42706e2 0xeac3ae8371132e 0x242e17c829c9207) (w 0x1054454869b03ed 0x2436103821a83ef 0xeba434c0d710d1 0x12e072822d0096))) (q (q (w 0xb22461c5611185 0xc8c25949138542 0x24de1a08524924f 0xb9c00b801b04ed) (w 0x124a5c2990526 0x1610281470282 0x1e3c4b6c57b1185 0x25d61b883aa92df)) (q (w 0x17f40684977884e 0x133c5bb40d18bb6 0x125c1a085270a4a 0xa410c44cf8cfe) (w 0xdcc137498181a2 0x2e641b983aa84df 0x56c414498f81a2 0x9ca4cdc2571327)))) (q (q (q (w 0x1d74267427383de 0x2b24d3c3ab06e2 0x17543ab40ad8112 0x273606d89c9878e) (w 0x109c2d8893714f5 0x1c1c0e4831a926f 0x38c4d785c904de 0x814350865306e6)) (q (w 0x27a63f58759035a 0x27a4492c0e51249 0x179c0cd49e9840a 0x17240b083a313e7) (w 0x23344d987b30456 0x1a840a289e904aa 0x9ba4fec2050fd6 0x148c12d809511a6))) (q (q (w 0x1fc03e8ad501a2 0x4643618113003e 0x2c4fe811d10d2 0x1f610289250df6) (w 0x8ac2db83a30335 0x179c12a85751366 0x96e10289250ca6 0x9bc469c177126d)) (q (w 0x50412d89af0b92 0x1d843ac82190052 0x81438e807d1417 0x1f606d8415063a) (w 0x20e649b85b11071 0x269c1d782ab1591 0x504469493784de 0x26bc2e4826f0852))))) (q (q (q (q (w 0x8643b0802904b6 0x1f43c548d38eb2 0x24dc58e883880fb 0x95412b822d063a) (w 0x161c41cc2050456 0x1c1c1374937803e 0x504002831b06e6 0x24dc10c871d0ec2)) (q (w 0x1b0c12b8255003e 0x1f407080eb0456 0x1f63c58205092a 0x161c41c80e301a1) (w 0x2e5436b47078016 0xb2445e81590542 0x1c1c0158021134a 0x282c077803f13fa))) (q (q (w 0x1f438e8205063a 0x1ccc3c7878b0e8e 0x29b203ec495139a 0x6c173827b04ee) (w 0x13841ab80170026 0xf1c203846f0af2 0x174603e84e18ba2 0x87a383c0c90ec5)) (q (w 0x1d8e0a387551112 0x1d6241cc31b1375 0x7da444c2051302 0x174c37d81f78ac2) (w 0x29b203ec07d0ba2 0x44c53845d1853a 0x260606486f4926f 0x10fc04a80fb0251)))) (q (q (q (w 0x44c2918a710af2 0x4640de84e5069e 0x32420785a31302 0x1bcc3a1871913fa) (w 0x2c3b885d50e5e 0xd3e2618898812b 0x2543a1820511a5 0x1cbc3b487190ee2)) (q (w 0x24dc08c40958016 0x324207820f0266 0x22662af874c841f 0x1a8409f86370ed6) (w 0x83c28a85870fd6 0x1da438c80950e86 0x2c03e872f0eea 0x36c20a86f4812b))) (q (q (w 0x234e1028760841f 0xaea49bc2051009 0x4e409e84b3064e 0x1c440fb4327802a) (w 0x1c1e383872c934f 0x102c09083df0251 0xde42ae43df8116 0x102e09d813d05ce)) (q (w 0x14224ddc27f0e59 0xe42e8450984d2 0x28e201cc4070ac2 0x9dc1c945d189da) (w 0x3540c482e7002e 0x11bc417855901ba 0x15841e385a10eae 0x26043484757880e)))))) (q (q (q (q (q (w 0x26061e38578905f 0x11ba3abc4070eae 0x16842ac80390312 0x9ea01cc4070ac2) (w 0x10fc236418985ce 0x228c33049cd86a2 0x1912330c1630552 0x89c13348a384aa)) (q (w 0x21d446587bf0f5e 0x1be438e839f0e52 0x282e37281f693fb 0x9bc0688b1d1725) (w 0x2494211899b0f66 0x1d844d38a19840a 0x2c2c38a0b0d42 0x2543c349a7840a))) (q (q (w 0x7da4d3c9fd134e 0x269e50d89a70dda 0x269e4d386ff03ed 0x269e4d386e903ed) (w 0x22a24fec06d0d89 0x1df24d3c9a709ba 0x814492826f04aa 0x24944c586528efb)) (q (w 0x814137877d0432 0x7e60fc81a28efb 0x6de27481b71259 0x13a62b087070d21) (w 0x342107c9a7041d 0x8144928163135e 0x1a460b18759134a 0x1482383c26f01a1)))) (q (q (q (w 0xffc49681e10ba2 0x4bc3fa87db0986 0x158437287250e52 0x23941a686e087ff) (w 0x148c0fa85d18f56 0x1c442d184c309ce 0x1fd61a388d883eb 0x25b42b0841503e9)) (q (w 0x7d610789a707fe 0x83e449853b0f5d 0x1df43d98a1913d1 0x2c2c383ff8846) (w 0x23663a7873b0e4a 0x15ac2938aaf0b6d 0xf8c2d185a10986 0x1584211834716a2))) (q (q (w 0x262e0b1888092db 0x7d44d3896d11b1 0x130c25b859c83eb 0x16762b0849511d2) (w 0x16d246cc1f512dd 0x1e1c277859d155e 0x1684273856b00fa 0x7d43c585610b46)) (q (w 0x1e1446c85a9134e 0x130c399855909d2 0x1c7420a88a91186 0x15644a441f583ea) (w 0x36c378811d123a 0x7d42e984150ac2 0x1743fa44e988a6 0x114c2e981f48b3b))))) (q (q (q (q (w 0x19c145881c8de3 0xb8613782e08feb 0x17ac17087cd0095 0x32436842e184de) (w 0x23661b983ac8f9b 0xe7c2e588751419 0x114c0fa85d30e4a 0x16cc0e784fe91d3)) (q (w 0x252629d8267123b 0x211c16380670521 0x61c484496d868e 0x25b4154868d0a06) (w 0x18fc321866b0d66 0x26324b6c347157e 0x1cea4b7c587141a 0xd1c4d3c98507fe))) (q (q (w 0x23a4378845f12de 0x161c005845303ea 0x25be06d83948de3 0x108420e896d1319) (w 0x2c2c386f10846 0x13a423c845303ea 0x26bc36346f191d2 0xaa434686b30bbe)) (q (w 0xb1c073806702f6 0x149c17882cf11d6 0x26341a2846105ea 0x1bc42c38ac70846) (w 0xd16474845303ea 0x1a64045817303bd 0x1b94108849b0f4e 0x2820b9c1190222)))) (q (q (q (w 0x179c04381ed00ca 0x1a0434585f70c82 0x81412a85450d0a 0x5cc365871504de) (w 0x15cc47d825310d2 0xd1c18e847906e2 0xe7c43a820f0e42 0x2d441f1811d00e2)) (q (w 0x174c39285cb0e52 0x1c4c06d845303ea 0x2861ef849a810f 0x99c43e825301f6) (w 0x1ca4372839f06d2 0x9c4050417381b6 0x1b2c0b983ab01c2 0x20740f0805d0136))) (q (q (w 0xfdc17a82f10a4e 0x13b427b82ab010e 0xf8c06d88ed120e 0x1c945a8831d068e) (w 0x172c2e9872910ea 0x2c1cf85870dca 0x13a422981f50ac2 0x269c4c64087868a)) (q (w 0x2862e9800b0b0e 0x1a34033875d0d69 0x25b413f82f5103a 0xda41b883a50736) (w 0xf8c48382a90546 0x18820b9c34708b6 0x81409585450d0a 0x6120efc0990ea6)))))))) (q (q (q (q (q (q (q (w 0x1a447084c31636 0x7b647286e10ba2 0x19c10e82e11731 0x149c40e86bb02fa) (w 0x25b426182f10d1a 0x14f42b583d10b4a 0x5cc1d581ed03be 0xaac15487a108ee)) (q (w 0x36c483873f0546 0x11e42b0800b0b0e 0x5ce1a3845b07c6 0x6143b781eb14f5) (w 0x17ac033881d005a 0xb4c107837304ce 0x4aa0efc67b0c72 0x22fc03385e10c46))) (q (q (w 0xfdc17880e7103a 0x60a073c37106e6 0x177c31e806703d6 0x1884139812a83db) (w 0x9bc113825503da 0x96411d854483db 0x188430f86850cba 0x11dc25b423b8256)) (q (w 0x130c09f8491091a 0x2384293818504fe 0x215a139c1ef00d2 0x87c39542e183da) (w 0x2e64310863d0f66 0x5ec03382e10256 0x207427b81eb02fa 0xbd4178851f0a4e)))) (q (q (q (w 0xeac1d482ab07ee 0xd1c22d831d01ce 0x8ea170c5870016 0x23ec56081cf03da) (w 0xaac13982e10ae6 0x83c07383a90756 0xd1c22d8173063a 0x158400585870142)) (q (w 0x21c1a284e908f2 0x114c0fa85d30b96 0x5ec251868c8143 0xbcc2ef85270d66) (w 0x211c163806700c2 0x108c29f83730742 0x14402d40e78842 0x22c03680ef1332))) (q (q (w 0x200c24d86b104ca 0x1b8420a80db118e 0x11644c6871104e6 0x174c050841b0846) (w 0x7d42b085870b96 0x21c1a284e908a6 0x18fc30f812a80a3 0x21e2ed866a80b7)) (q (w 0xaa429f818f075d 0xa8c48140a18f5e 0x1ce03980d082e7 0xa420c7c0e31715) (w 0x7b616582c7004a 0x2c042f0818f11b1 0x124c163828b0506 0x10c430420f8552))))) (q (q (q (q (w 0x174c0fb423b8d26 0x8c012848683ef 0xbf417c848885c3 0xf462e988a8868b) (w 0x1c7439986610e8d 0x1440fa864d07ef 0x1d5c0fac0510f0e 0x2b8a0fac1f50baa)) (q (w 0xde41f044e98192 0x174648c88d087c3 0x17de44882270949 0x12a425580590575) (w 0x5ce0b983ae8c73 0x1f2326c0b701a1 0x1460fa80511436 0x106203ec28713c1))) (q (q (w 0xbec231865d87ba 0x1a2e059811d022e 0x23c235ac32b0251 0x56c5b746c78a0e) (w 0x17842fd80d08de3 0x1dbe21f88968eaf 0x215e21f8a3308cd 0x5d2179c2f309ad)) (q (w 0x218625584a900b2 0x17b642085ed0e69 0x4ee09d813d0ab9 0x1576397800b0e61) (w 0x14443ec00b0d49 0x225e00586f29123 0x260a46cc4c31611 0xca429a48e1850e)))) (q (q (q (w 0xa8427688d691cb 0x27040058a7091af 0x1dfc47186d491d3 0xc7c00b82bc91d7) (w 0x103c21d846891e3 0x16e2481c5d5078a 0xf8248cc42509ea 0x1641fa43e18802)) (q (w 0x92c3db40599406 0x1c1e383898e87eb 0xf3c34089df0755 0x13d40e7842d0c82) (w 0x1fa43da88931772 0x8aa1e7c4cd0ada 0x191410582210746 0x19ec2f98a490d02))) (q (q (w 0x10a41e68a7b0cfe 0x133417a856d079e 0x1ede1f382d2879f 0x25b613c827b0769) (w 0x263e3a2800b0e85 0x136a4d3c34b04e5 0x10b226dc31b0d5e 0x1da24efc5710ade)) (q (w 0x15724f0c00b00a2 0xb9a505c73100a2 0x4e446d4a1987fa 0x137444c48db827a) (w 0xddc2b0813a9133 0x28a61e2846c943b 0x1bfa50cc40d1431 0x1f428f82c70a36)))))) (q (q (q (q (q (w 0x119a28dc137068e 0x10241c94a2d8812 0x1c8e17887229467 0x10aa50ec57b1439) (w 0x160420547dd8fba 0x12444a582930817 0xf8c2cb4a398986 0x4dc59b4a3b872a)) (q (w 0x89c3df4a5f827a 0x9fc23f8a3a94d3 0x29ae22582e69477 0xb9a50ec5671439) (w 0x13742484a6d86fa 0x29ce09e81370abe 0x81406580cd1235 0x29d6188860e9237))) (q (q (w 0x159c19583311559 0xb9c15e87e094f3 0x29e40944a7f802a 0x2a461b783d294f3) (w 0x178202ac0cb00a9 0xb1c06580cd055a 0x116c4e782810722 0x1904322831b0dc6)) (q (w 0x2a7633486e49533 0x2a9e0b582ad0949 0x2ab6065836f0719 0x107c5538a9d0a56) (w 0x2ad61a4845b0b62 0x3243ac81ad0439 0x2a6455a83e3023a 0x95c00e80830692)))) (q (q (q (w 0x4a4388808d04aa 0x640cb844b14f2 0x94c10280150022 0xb9c222883e8107) (w 0x183a041c2530106 0x2a6629f836d0bb2 0x6b454c880d0719 0x8143ac821d0466)) (q (w 0x2a744f6801c901b 0x4400c83e30712 0x1c4254cc0c9002a 0xc1c00e8973156a) (w 0x6420b811d00f6 0x4a254ec0150022 0x7404b8349141e 0x67400a80110032))) (q (q (w 0x1c4449d812a812f 0x24ee20d844d08ba 0x1884321836d0a59 0x8b2507c45d0256) (w 0x177c0b582ad0616 0x116609584590c42 0x1adc10081030165 0x11642308335068e)) (q (w 0x4941db8107141e 0x25c04c807b1276 0x2a6454e870d152e 0x94c1028495057a) (w 0x33406580c905aa 0x1f5404182e9101a 0x5400c80110d7a 0xedc19582bc8107))))) (q (q (q (q (w 0x541e2843b0252 0x25c04186fa812f 0x6435e849504a6 0x20e00887d5002a) (w 0x20e0418b170dc9 0x1ad204bc44514d5 0x5450882bd0766 0x1242083c377092a)) (q (w 0x112c04b894b10de 0x94c08383b7088a 0x4dc2b18699162e 0x441e18377027a) (w 0x1b9204bc0150032 0x4404b86a30df2 0x20c35280150032 0x4400c86bd0faa))) (q (q (w 0x73c49f4083802a 0x1a44154866103a2 0x1c3434c8b1707ea 0x54008801903ea) (w 0x20c1c08205092a 0xaf2041c083112e 0x20c35f4097863e 0x1ba400a80110032)) (q (w 0x41e20d892e8107 0xa9424f853916b9 0xc444c441f589f2 0x13e40b181d10942) (w 0x4434c86bf0106 0x14d215ec0150032 0x29fc100835b09be 0x173403486bd003a)))) (q (q (q (w 0x14fc35b82cb0752 0x13b4278830f062e 0x129425180e10dfe 0x1ac4152822d138e) (w 0x1afc0b18205057a 0x20c18486990d8a 0x540088019092a 0x173c21c8a288107)) (q (w 0xad453689e6857b 0x5400880190966 0x1afa16ac13d0272 0xece00a80110032) (w 0x5400880191121 0x1164499870c88b3 0xeac0b9853f0516 0xb341a7868c82e7))) (q (q (w 0x1ae434c806703be 0xfbc33f867b0eba 0xebc22d82a30556 0x4dc3df83ab06e2) (w 0x1a942b18347027a 0x5400c80110016 0x1c320b9c1730dfe 0x4400c81731122)) (q (w 0x1a843624173802a 0x4400c86a30d32 0x16342a241df802a 0xe945958759040a) (w 0x11e42b189070d8a 0xf9c03987d703be 0x1a9422d83e307de 0x38c22c870d0016))))))) (q (q (q (q (q (q (w 0x4400c817301ca 0x1ce1d98347002a 0x116c1f187d7072d 0x1a941bb83470786) (w 0x6400880730d7a 0x1a942b18173802a 0x77e00a80190022 0xd3e15088190921)) (q (w 0xb5446d845989ca 0x13bc27687030ad2 0x157c3ed871111da 0x116c1f183ed0e1a) (w 0xd1c09e813703be 0x6400880730d7a 0x236c38141df802a 0x1c4447684ef09da))) (q (q (w 0x203441444a38fb6 0xb4c3608a83093a 0x6427683130966 0x4f409c80150022) (w 0x20d40f846618542 0x248c31e85390c96 0x25cc3888bb90b66 0x250426184c90136)) (q (w 0x151c36286610a3e 0x1c3415080450946 0x214c1f583e5103a 0x1cc35e828700fa) (w 0x1a8c22d83e3141a 0x54008801903be 0x29da039c3470766 0x183c38183090972)))) (q (q (q (w 0x71c2768b750f36 0x1314293851f0cee 0x1c3436283ef07ce 0x4f409c85150ac2) (w 0x4400c86a3068e 0x1cc3528173002a 0x441a381df08b6 0x2192039c0150032)) (q (w 0x1714321856b07de 0x140c13485650d66 0x106c1d9820f0e06 0x1cc18b84ed16e6) (w 0xd1c293851f038e 0x1af203ec5a9098a 0x6403e81738786 0x5ca0efc0150022))) (q (q (w 0x640ef87110846 0x5ce03980150022 0xfbc3078b750dd1 0x1a8c2628b731062) (w 0x77e00a80110032 0xa8416382831109 0x1af41bb8567076a 0x5cc0ef871100fa)) (q (w 0x147c33b8317038e 0x1a8c2628b730a4e 0xd1c00a80110032 0x1f638680730836) (w 0x440b9c7d10d79 0xaea0efc0150032 0xe7c20d80150d6a 0x130c4a5849083e3))))) (q (q (q (q (w 0x147a107c51f0a1a 0x12cc19884ed1472 0x4e409b81f10252 0x158c20d8347027a) (w 0xb7c16c840a83e3 0x4dc276820e8663 0xdaa107c563027a 0x19c030837301ce)) (q (w 0x12cc15082cb075a 0x7c40708331041e 0x6404187030d32 0x4f409c80150022) (w 0x9a403e8563068e 0x1b02073c1df00e6 0x39c2b281df8106 0x39e00a80110032))) (q (q (w 0x95412b842d0a3d 0x6436084ef0fe6 0x1c4438680150022 0x13ac1a784b283e3) (w 0x161416f82d90a26 0xddc0f885690276 0x107c21184250d7a 0x1f42b180e70e22)) (q (w 0x4400c81970a2a 0x4f409c8137002a 0xecc1a381a1033a 0xf0c1da407d80e6) (w 0x15a416a824501cf 0x158420d819d0a2a 0x1f409e813711f2 0x1c4421186bd06ee)))) (q (q (q (w 0x5400c801100e6 0x54008801903be 0x287402886f6833b 0x7c612a89b28343) (w 0x13bc0b3851f16a6 0xecc1a386c108e6 0x1a8c3888425083e 0x1cc03e81a1033a)) (q (w 0x91600a80110032 0x147c12a825716a5 0x12e425542d98b6a 0x4f409c82d909da) (w 0x109420f83b3068e 0x4ec2b5819d0d46 0x1af41bb82450ad2 0x14540d087110846))) (q (q (w 0x5400c801100e6 0x2b5a03ec07d0ac2 0x28941b789970042 0x1cc5c4890f107a) (w 0xa1c1668853008a 0x5400880190d46 0x4ee1a3807d0de6 0x19fc33a80830565)) (q (w 0xb34022813b07d6 0x2c48788531712 0x4400c86a3050e 0x1bcc0398347002a) (w 0x66c55f413b80fa 0x12cc22c82d48337 0x13bc3818569033b 0x1c442128abf09da)))))) (q (q (q (q (q (w 0x2c2af86bd0fb6 0xf341f583ed0e1a 0x54008801907c6 0xd1c09e8139026e) (w 0x11e403e86f300e6 0x4dc0ce41a18276 0x6762af813d0272 0x67436084ef085d)) (q (w 0x2afc32184ed0d2e 0x4ec23c8073068e 0x5400c80110d7a 0x20c4ed419d8e1a) (w 0x1141b780210bbe 0xa04163838b0722 0xd1c0d0800b033a 0x1c420cec07d0de6))) (q (q (w 0x1c42083c425020e 0x672122c41f122a 0x1af43868245020e 0x4403e86f30016) (w 0x41e03980150032 0x1af4083856903bd 0x5400c80110016 0x10b2083c07d0de6)) (q (w 0x1094418825504ae 0x1b043888a49083e 0x4400c85690ace 0x14ac163419d802a) (w 0x1a64150836f00c2 0x13b421684b30442 0x16d42f987030d02 0x132c33f8a7b1492)))) (q (q (q (w 0x64418856d099a 0x4f409c80150022 0x132c3dc42d588f2 0xb54442434f8502) (w 0xefa16ac34f0016 0x1714253836b8faa 0x12441dac5490a9a 0x1c4413f84c304d2)) (q (w 0x10945c4851f0a36 0x4f409b83170622 0x4ec039841b068e 0x1f4379800b0d7a) (w 0x102e00a80190022 0x9a424883b50919 0x243c38884c304fe 0x102c16a841f16e6))) (q (q (w 0x2c35e8107033a 0x4dc00a80110032 0x106c1d98347027a 0x4ec03e86f300e6) (w 0x1f444b41078342 0x20c45b988848343 0x12442a6836a85ab 0xfb40ce82d50986)) (q (w 0x4ec20d813d026e 0xa0413f81a10d7a 0xb2c18882a1059a 0x41c1d9807d0de6) (w 0xd1c00a80190022 0x236c0ef419d80e6 0x1c341228abf09da 0xa041508311033a))))) (q (q (q (q (w 0x1cc1a382cd0596 0x4ec23c807d0de6 0x440d086bd020e 0x278a039c0150032) (w 0xfb4425407d87ce 0x4ee1fc8468820f 0x16542c983cf0d7d 0x1c34388856d1166)) (q (w 0x5400c80111122 0x1ef43b782e6833b 0x44c1e383950602 0x27a4064811d0232) (w 0x1afc3728409032e 0x92400586a50e22 0x224438686c5033a 0x1bec0088019002a))) (q (q (w 0x199c15d419780e6 0x158c198820e833b 0x1c3428f84c50dfe 0x67425984ed1122) (w 0x15941cf85cf0812 0x1cc37d80830e06 0x65c00c80150022 0x2c2a0cec139027a)) (q (w 0x173c0ce83350882 0x65e03986fb032e 0x67620283f905cd 0x4f409c831f124d) (w 0x65e0cb88968343 0x14fc5aa82171171 0xa1c107c933140a 0x11a40d08a18848b)))) (q (q (q (w 0x10e42b383c5057a 0x440cb86bd0b9e 0x1cc37d80150032 0x64008801503be) (w 0x77e1bb87ec8343 0x2c1452a88770921 0x298c2a682b505ce 0x4dc3ea87ed076e)) (q (w 0x1af42b483c5027a 0x77c00a80190022 0x5435e843b0ad2 0x2bba09ec0190022) (w 0x1314502886515e2 0x77c379813d0d46 0x1c342b4856d0d7e 0x1bec04189030e06))) (q (q (w 0x65c35e86c500e6 0x6400881a10e22 0x3c44054073802a 0x11341df413d878a) (w 0x6862658590832f 0xdaa0efc3f1069d 0xb561cf827b04f2 0x8fc0d58a130c1d)) (q (w 0x224c28f81c90a72 0x8fe27788810a4a 0x7bc08f88790039 0x40c08086990232) (w 0x1cc16e851503c2 0xcc62af89a6823f 0x1aa428a86990972 0x12a416986270256))))))))) (q (q (q (q (q (q (q (q (w 0x47c29284ed09ea 0xfac1f2823f0d82 0x283422d83e307da 0xf0c56a86a5068e) (w 0xb7413c827d078a 0x106c03982d705c6 0xfac1f2823e823f 0x9dc1f183930d4a)) (q (w 0x116c1a3807304f6 0x1b0409e8ad5068e 0x9e41dd85470ad2 0xb5c17182dd04f6) (w 0x47a11fc0f100e6 0x47e20d823f0762 0x116c29c8a130dc5 0x122211fc3471126))) (q (q (w 0x109416c8965096e 0xc6c11f85af083e 0x250428f84c30356 0xd1c12a825709de) (w 0x2b5435286bf0d82 0xf141e185470ad2 0x3c408f83b7077e 0x9e413b827d0a2a)) (q (w 0xb5c17182dd04f6 0x15b4432411f80e6 0xd3e1e183b6847f 0x16d429e822b01c2) (w 0x205420d82790d7e 0x15a4360807309de 0x6b45be436b823e 0x246c3f58759071a)))) (q (q (q (w 0x15cc29d89b3073e 0x1b14414816b02ce 0x16d429c849f0622 0x1b0427788150d7e) (w 0xdac352811f0ad2 0x59c4818ad482cf 0x1b0427787f30d52 0xb5c17182dd0ad2)) (q (w 0xb520b3c11f00e6 0x23cc360416b8836 0xefc20d88150b72 0x20a4115815901c2) (w 0x9f436286bf040a 0x47c039827b04f2 0x1fbc3ed411f82ce 0x47c22686b082cf))) (q (q (w 0xefc1cf87d485ab 0x1cc13d827905aa 0x47e08f86b10ace 0x183a16ac0c91175) (w 0x71c1f783e70842 0x147c293846108be 0x92c0a5819e86d7 0x227c248419f9106)) (q (w 0x2dcc1d441bd837a 0x1f5c1ca43b186e2 0xf8c1f38ad5078e 0xed61e38a328767) (w 0xf3e1a3841d08b5 0x25942b183b515aa 0x9dc2b783b310ca 0x1aa400586a504f6))))) (q (q (q (q (w 0xb7408f89c11122 0xece03982e305ae 0x10b40f28abd02fd 0x2cac2a282350d32) (w 0x19bc09f81ed0742 0x108458085630922 0x116c4b284c30996 0x9f443285950b22)) (q (w 0x1aa400586a504ee 0xb7408f89c11122 0xecc03982e305ae 0x63c35f43b5868e) (w 0xa8c56c83af0516 0xdac320860f08ae 0x147c2938b75038e 0xe6c2b186a3098a))) (q (q (w 0xfbc36288830fae 0x9dc1a383b507c6 0x1aa400586a504f6 0xb7408f89c11122) (w 0xecc03982e305ae 0x2b541e3896e876b 0x270400586a5076a 0xb8c16b82dd023e)) (q (w 0x2b54204807304ee 0x270400586a5076a 0xb8c16b82dd023e 0x2d2424843b580e6) (w 0x130c26289650ac6 0x1a9413b827d0b2e 0x1aa41da853d0016 0xb7408f89c11122)))) (q (q (q (w 0x102e03982e305ae 0x4ac4b282730d31 0x171431089fb0a8e 0x71c134863d0c1e) (w 0x92c28f852709da 0x106c210840b0b16 0x14541a3846108b6 0x15c429c856b0766)) (q (w 0x1aa41da856d0d62 0xb7408f89c11122 0x102e03982e305ae 0x2b54217c3c70c8d) (w 0x1a9413b87d70816 0xb7408f89c10016 0x102e03982e305ae 0x149c4b881c71271))) (q (q (w 0x102c36244598a3e 0x183c22b8af48817 0x149c0a581c706d6 0xd1c1f784830a3e) (w 0xf1c2b18ad50d46 0x14e41d983950736 0xed42c485710a76 0xf8c36288910d52)) (q (w 0x270400586a50816 0xb8c16b82dd023e 0x16ec039827704f6 0x14f4205858d0d8a) (w 0x270444886a9076a 0xb8c16e82d7023e 0x1144de411f80e6 0xd1c429881d172e)))))) (q (q (q (q (q (w 0xdae14383eb07ca 0xe6e037806d0d79 0x9ba1d9c86d0ec1 0xe2a1dac3190c3a) (w 0xa8c33d440b897a 0x129e15a86c68947 0x12f605983250155 0x11b41fc840511e1)) (q (w 0x12f4009451b88d2 0x4a295c4130802 0x22522c2c4130802 0x4722c4c569056a) (w 0x101430945bb8602 0x187658f845c8c27 0x8aa323c2490de1 0x298408246038c06))) (q (q (w 0xa42325c05d02f2 0x11144a542eb85d6 0x199e20083968cc3 0x10ba33bc5391485) (w 0xbec05f442f81b6 0x2902348c3d90642 0xd4c05f46b58526 0x3b436246c786b2)) (q (w 0x100c05f40ed81e6 0x117c44689d08dff 0x3dc07a896c8e23 0x18415940f793d6) (w 0xd1c429881d0ebb 0x245c31689d08f7b 0xd441ab80be8f7f 0x2aec04f84688fdf)))) (q (q (q (w 0x13145b4409f886e 0x14e19580529017 0x142a195c0691631 0x95c0ae480d889a) (w 0xd1c28f481584aa 0x214e0f585269033 0x80439b832b0d99 0x21b637481e10f86)) (q (w 0x1cfc2b386e91019 0x129a437c00b0e62 0x100405f44a78ad2 0xf141e3855c90f3) (w 0x1b1423a8b3a911b 0x1a44054806f00da 0x1a442e5881a8153 0x2ec0cd48958646))) (q (q (w 0x17fc29880cf0e76 0x21044e889cf0912 0x20f413f82810512 0xddc397838b071a) (w 0x3c41df83690ab6 0xc2434883e3066a 0x16642cd841f063e 0x116c44a873f0b0e)) (q (w 0x2ee39983e3066a 0x1d7c27382f70965 0x1cec1c5851f1082 0x1a6c261872f0dd2) (w 0x15341b4855b0b3e 0x4a41df82430ab2 0xcd437480f10246 0xc7c191869107c6))))) (q (q (q (q (w 0xddc073419b864a 0xc7c348819b01cf 0x282c2b388948337 0x1d7c16c873485ef) (w 0x138c273853d0e76 0x94c29182290b3e 0x3c4389812902c6 0xc9418483350dd2)) (q (w 0x1cdc2a785470d22 0xb66505872b0ad2 0x148c055803113f9 0x4a4121810f022a) (w 0x1a4437480f10246 0x14940f083251416 0x174c39d83650ebe 0x114c19a856905b2))) (q (q (w 0x2ec0cd40319416 0x116c39f841f0062 0x114c1f1833505ee 0x103c39940319416) (w 0xc617d86ff0062 0x16650180590575 0x8b205dc3fd0fdd 0x66e2a1836f0de2)) (q (w 0x1cc4121c5690fd9 0xfe41ed872f0016 0x269a15dc2fb017e 0x11fc39a84770e16) (w 0x61445e852702b2 0x1c4c0f780690306 0xd4c36682d98e76 0xcd415d8323063e)))) (q (q (q (w 0x45423a81228577 0x1e9c055411580ea 0x1cfc2b28583022a 0x1ccc1f186e916a2) (w 0xd9405483250646 0x1a4417d82bb06be 0x15a407341158e76 0xb7c20c81150e62)) (q (w 0x1a4415d835f13b2 0x2ec08ac03105f6 0x34c06c82e28177 0x48c15c80a7022e) (w 0x15a437480f1077e 0xd8434883db07ba 0xc417d841905be 0xc7c07342bb8176))) (q (q (w 0x21e415d85690d22 0x142a073c2fb0576 0x116c211873f0aca 0xcd437480e70e62) (w 0x1ccc08a869107c6 0x22409140bb8176 0xe4202bc09700ae 0x1a2c32180c90502)) (q (w 0xedc39f80a7084a 0x15c31087e10246 0x1a441f1812b01e2 0xc405480990176) (w 0x100439783dd0796 0x80417d8355017e 0xf8c19a846108b6 0x1064078834e80af))))))) (q (q (q (q (q (q (w 0x15c1b082df063e 0xc417d869108a6 0x1194231809e80af 0x15e34880570e66) (w 0x149204bc7c70b4d 0x1cfc3af8a49155e 0x2fc4788323012e 0x1a4419a846507fa)) (q (w 0x1cdc02b873b05f6 0x266018873d0176 0x1cac04fc1b11029 0x1cfc3e989311492) (w 0xb7c20c83770b4e 0xcd404c835f13b2 0x15c39d82fb07c6 0xc439e80bb0e6e))) (q (q (w 0xb7c1e184188133 0x15c04c846306be 0x165202bc03105f6 0x8b44d7853d0fee) (w 0x7c3898163045e 0x1cc4395849308ea 0xc94134812901c2 0x1a441f18401017e)) (q (w 0x1cc4005872f05f6 0xc439e85a900ae 0x1cca018c0bb0e6e 0xc439f8b4f0812) (w 0x15c398800b0e5e 0x25a018c3e3066a 0x7b202bc323063e 0x11cc49940978cde)))) (q (q (q (w 0x136427e8b648133 0x13dc5a940a792c2 0x12140d780a71232 0x112c05f40a78902) (w 0x174c38040a9888a 0x39e10582408177 0x45607880a9076d 0x54c1448029071d)) (q (w 0x90614088588247 0x2a0215dc4b5094d 0x109419b845b07c6 0x130c2c3851512c2) (w 0x53c074880485ef 0x18bc304872b0566 0x17ac2f385df0cf2 0xb341638029008a))) (q (q (w 0x12b42a1836f0722 0xbdc16782e507d6 0xe7c5118481035e 0x16da0a7c90f1416) (w 0xb1c22a82e5923a 0x1acc06780070566 0x19fc32185fd0cea 0xc4c16340078c7e)) (q (w 0xbde21283370b66 0x401082b30591 0xbdc33f80070cea 0x11cc120883d16aa) (w 0x243c0a785390a7e 0x1454505839f1082 0x1b405640078e6a 0xb3402282b2815b))))) (q (q (q (q (w 0xcdc22d414f858e 0x28c3f44325884a 0x1ed43e982330b22 0xc423440a38ada) (w 0xae451a434f88da 0x4a403c85228573 0x37447a40ab8156 0x9fc54486c486c3)) (q (w 0xa842a382c906c2 0x2a408a804d0772 0x104c02e83c306ee 0x244c1dd404d81e2) (w 0xe5c1ca854704fe 0xe04026880706ee 0x136078805d0786 0x10e4054c5cf069d))) (q (q (w 0xd8606d8104822b 0x1341c088070209 0x2fa026c3c301e2 0x6b424340bf880a) (w 0xeee2ec85b486cb 0x4721edc5d70c25 0x1e9a1eec07b0826 0x16040ed44638236)) (q (w 0x11962e6899083b7 0x4aa05fc3f9017d 0x13f60c184a780d2 0x14c601a83010535) (w 0x160e1b883731011 0x9863d3826115b5 0xb943d981cf168d 0x15b42138ac10f6a)))) (q (q (q (w 0x1dcc00587808b33 0x1e0c00587748b37 0x17f608f86b68b4f 0x20ca348c0730e11) (w 0x2c3bf469b86fa 0x1bfe005871a8d6f 0xfa429647018e32 0x10140da452d86da)) (q (w 0x8cc03b470987f2 0x207c44c470b8b2a 0xb323e3c4dd0582 0x1a4a170c28b05c2) (w 0x2a5422f46938a86 0xbb222fcac708ba 0x1c8c2f38831050a 0xa1627d88a10c8a))) (q (q (w 0xe8c10584990441 0x17242e88427050a 0xbb624982a90f6a 0x9bc3d783710509) (w 0x124c17682550b62 0xa2c16342ed8552 0x19ec18e830f09ae 0x12641678b268933)) (q (w 0x174618d86af0c8a 0x19ec18782e103d9 0x179c2e888310e46 0x1ed412b86450ce2) (w 0x2c07283a3050a 0xbbc554428586e6 0x1782170c7231062 0x183c24c830f0616)))))) (q (q (q (q (q (w 0xebc1d4837106e6 0x190456186af0fd2 0x1fa2185c6450636 0x17463da8499839e) (w 0x17d2093c111024d 0x29cc348407380e6 0x14262e685088beb 0x15a1fdc40707f5)) (q (w 0xf1c1b040578892 0x1a462e9870e86c3 0x3da387c44f14f1 0xa1c20540f78ad2) (w 0x1c8e51e8a068817 0x43c3f0c0130bf9 0x19542a247ef8226 0xb4c21382e48cab))) (q (q (w 0x20823fbcba50d76 0x207e1258b4d035e 0x1a3c21683f31061 0x2ba4418468f8c7e) (w 0x15bc1e685949067 0x21e6005876a90b3 0x5fa44ac33f16fd 0x106c4f5489792d6)) (q (w 0x8d4119822a9133 0x22ee06b8a4c913f 0x236e00580510ed9 0x1dea478ca270fb9) (w 0xc4425f48db91b6 0x68617881a0897f 0xc36187830d0fd1 0x227c0d884cb1279)))) (q (q (q (w 0x1c62187c5950b22 0x1292479c72700a2 0xb2247ac1c9039e 0x20fa47cc2cb05d6) (w 0xf8c08e4447888e 0x4ee21a813a9233 0x247623482fb08d9 0x1aa211dc0410475)) (q (w 0xe42491c06f00da 0xbd440b492796ae 0x24be143839116aa 0xb4c53d861107a5) (w 0x18462a1836d06de 0x24ce1a783db0f95 0x24ee2698b351699 0x24f621183e70145))) (q (q (w 0x12424b2c4230ba1 0xd1c39d4037806e 0x241a4b5c73b0a4e 0x2a43994907900e) (w 0x3241f186f48153 0x145423c85ed1056 0x236439e85d5050e 0xbdc54745ed8e7a)) (q (w 0x2d5449783e30a76 0x1bd626182870722 0x1cdc24285690399 0x7360ac816302f2) (w 0x12142a08afd0459 0x1e6c3de48d9850e 0x19fc40b86750366 0x5f423d89410626))))) (q (q (q (q (w 0x131c26486f511b2 0x1843fa890f073e 0xd1c16382a1039a 0xa1c2f68733103a) (w 0x1cf425c8a0b0e56 0xdaa0d9c51508f2 0x1ccc0d9882b11c2 0xa1c505839f0bda)) (q (w 0x13439741b38e7a 0x6ce39e8a0b0366 0x73649a87b302b9 0x261c25881a11285) (w 0x15b4418842915d2 0x6860d984c516e6 0x1cfc1b5c3e31061 0x1ccc1e380a908ce))) (q (q (w 0xcd4262841b068e 0xafc1d444b18366 0x21942cb853b0cee 0x9fc45c42bf898a) (w 0x1ecc0ae842f0286 0x1eec39f89350c02 0x1ccc1e382bf07c6 0x149c19a84b112d6)) (q (w 0x131428a839f0aba 0x223444342bf8366 0x1cbc1f183ed0e66 0x6cc15f8731009a) (w 0x1cbc0d984c512be 0xcd415f8731009a 0xafe0d984c50a4e 0x8443d980ed1131)))) (q (q (q (w 0x24e449a83e30bde 0x45439f856d15e2 0x1cdc26286e9111a 0x1b340f581e50366) (w 0xe042ae82bf03de 0x1ccc1f6893881db 0x7940d984c501da 0x8b2076c2bf03d6)) (q (w 0x15c424b872b031e 0x2194453814902ee 0x1cc415f84c51002 0x6cc076872f009a) (w 0x5f45cb8846822b 0x14e42b884830c1e 0x1f415f81eb03ca 0x6cc08a83ef098a))) (q (q (w 0x143c0ac88c08293 0x1ba439582630452 0x1cfc21187b282fb 0x8d403c81a302fa) (w 0x57408e82310466 0x1ba440381491166 0x7ac0f281e10e6e 0x1cc415f81ef0d9a)) (q (w 0x6cc076872f009a 0x1b1a0a4c11507c6 0x5f63dd87e30866 0x5f439f81a10399) (w 0xf8c0a48733078e 0x1cbc0268731022a 0x7940f586cd01da 0x3b60d982bf03de)))))))) (q (q (q (q (q (q (w 0x211a08ac88d02f9 0x1cc415488c502f2 0x1ccc1f6872f009a 0x202c39f83e3022a) (w 0x6cc07684c512f2 0x131444d89fe822b 0x15c4141879a8293 0x260c08a88650ade)) (q (w 0x52426289790286 0x238a076c1b301da 0x131407686cd03de 0xa8c4ce40ed8366) (w 0x50e431822a822b 0x7e20a4c2950729 0x135c5a1417d83fe 0x20c20d0c6af05a6))) (q (q (w 0x1d320d9c56d0e16 0x14fc24141cd8ac6 0x7e62d4886e83d7 0x216a0ffc8070239) (w 0x9fc04c423181b2 0x116c17785908133 0x174c013426387de 0x1cfc3ff8006804f)) (q (w 0xa562e9872f03f2 0x249c56f89a515f9 0x13b439b8aa702c6 0x2ec19285350f8e) (w 0xf8c018855f09ba 0x1ba42e98295000e 0x1cbc0fc873f0e56 0x184441e40078e26)))) (q (q (q (w 0x27e41c84295936e 0xdbc166804500ce 0x90419f828105c2 0x20544d888fb052a) (w 0xfb42ca85910362 0x1454395856d0e5e 0x7e439f873d073e 0x1c4c00387330e5e)) (q (w 0x2a42003c55d0e66 0x1843df41f98a86 0x249c140828902c2 0x245a14ac72b0722) (w 0x18b42f0816100c2 0x95407342bf8e56 0xa0433440e78aea 0x188c33f812b092f))) (q (q (w 0x207403380ce8963 0x143e120828106de 0xd34144824f0309 0x4ac334806903de) (w 0x18b4287863f0c3e 0x107c21284b10bfe 0x14cc259424f81da 0x2bf44fc84ed041a)) (q (w 0x19c03082a111da 0x1cf440e82c70abe 0xfb41c4856908ee 0x262c22d873707c6) (w 0x3b439a872b049e 0x287c40b424f868e 0xfac22b806700c2 0xd361c8881d071e))))) (q (q (q (q (w 0x69442981570ddd 0x84427b84f50c1e 0x11dc39e855f11da 0x1cdc1f183ed07ca) (w 0x1cac4c58bb908b6 0xd1c38980ed0e6a 0x109422b82948963 0x1b34198873c852b)) (q (w 0xa5422d84b107da 0x93c1a6827f0502 0x3b439a855d0e5e 0x1cec39983470e26) (w 0xacc404424f800e 0x83415f80010512 0x16c42d581f90caa 0x182c33a8abf09de))) (q (q (w 0x1184388842507da 0x93c5068911112a 0x2c076872b068e 0x1ccc003873b0e5e) (w 0x189427e424f8e26 0x57412681e50cb2 0x227a14ac72b119a 0x5840ad815d15fa)) (q (w 0x21645138289052a 0x116c230872b1386 0x116a159c34707da 0x15c431e4331910a) (w 0xa5409589290c42 0x5ec1a383ed08c2 0xc440f781e50596 0x2c159833100c6)))) (q (q (q (w 0xa561a383ed08b6 0xa54159c4cd10a5 0x245439e81df068e 0x1cec2ae824f0e7e) (w 0x1c4c399872f000e 0x7b41548502800f 0x2c0433d866f0d72 0x2332127c421083a)) (q (w 0x19ec3d286b913e2 0xa8c48342958c1e 0x116c1f183e7052a 0x149c28f81c7049e) (w 0xacc39a85630702 0x21a127c72b068e 0x7b411d806704de 0x21e15181150842))) (q (q (w 0x9fc24881b903fd 0x19c3ad881d08ee 0x19fc33782bf03da 0x9bc22d83e307ce) (w 0x1c4c1a380870e6a 0x73c11741b98e56 0x10b40f2815b1282 0xe8459583a70442)) (q (w 0x1074580866f03da 0x93c26180870372 0x158c389872b0702 0x11620dcc3470e6a) (w 0xd1c0dc83ef0996 0x9a402c82388373 0x1cc4395841b0a12 0x280c3ad41ff8b9a)))))) (q (q (q (q (w 0x142402c422f8542 0xea429f891f0e6e 0x6e439d81ff045e 0x1cc439f87130e56) (w 0x25720dcc735009a 0x1cec389872b10da 0x1ccc00381b901da 0x29ea0dcc73f0e26)) (q (w 0x7fe1a384f50566 0xebc142893b010d 0x2bdc15183370a7e 0x98c0ff8b3d08a2) (w 0x2ac449e87b51772 0x15b4398842312ca 0x1ccc39581b9009a 0x21e00383810e26))) (q (q (w 0x1cf20dcc04d1415 0x1e00381b9010e 0x232a043c41f0859 0x108422d41b994d2) (w 0x23441da41ff8676 0x8be0c785eb06e6 0x8bc155823b0595 0x3c4134870e8473)) (q (w 0x93e44680068477 0x24ca142c43b0e61 0xa5600385d7049e 0xa54397800b0509) (w 0x1c2eb824f069e 0xc43f28006850b 0x1cbc20487ba852b 0xa5400387310016)))) (q (q (w 0x1cc4005872f078e 0x2a214ac73f000e 0x1c21c8453049e 0x76a054c73f052a) (w 0xb643af41db85be 0x1b1c28f86cd09da 0x10ec413846b066a 0x103c2ea8b090986)) (w 0x2a4003873d1416 0x14ac2850e76 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1764713253186938012756388855562244),(3,1835060),(4,8449622214436684710036),(5,712789),(6,119860593524790),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(19,1139543209628090530),(23,120960775798917),(24,14832771124),(27,73753182891143743201779845),(28,9445872501804441993429),(30,7231862348606625349765),(37,423386197420032007),(38,14430150708),(39,69823657410009289765052548),(40,16980287575),(41,15436669071),(42,1787975784867209222),(43,9445881502405955821775),(44,9408924972111030304974),(45,405366852517371920),(49,62128782958640),(57,89618654216292),(59,490925898380771374),(62,68726725288027),(65,1335399),(67,2576175538829759720132764454305838),(71,7674777876554807648392),(74,1144053409075953751),(75,14647165200672978731078),(76,887277853652869221),(79,4685963921720319860788),(80,10847149437785720930344),(81,572025878461775924),(83,172884047681368965150957027732914015027258),(84,1032244),(85,67101876972191477696413832),(86,114358941220999),(93,1139543212245262498),(95,1013431426489106484),(99,1466523),(104,378313914779222020),(115,571990141984759834),(118,62129185390633),(123,8523395679932774629508),(131,563009333559468052),(138,53332153065480),(141,14765482124),(143,80273342496881),(145,88255274563533723457126437),(147,122058542899342),(151,1148557008569884834),(152,1148557009375518910),(153,16980517069),(154,17114734737),(157,1153045214363582677),(158,15101255878),(161,391851654649405462),(164,8117540287063461625989),(167,12027736550504988786756),(168,10773348923201055662084),(169,10773348927599370608644),(171,11544076420),(174,274751466596843564),(179,9445881522748598747284),(180,463918594536169513),(181,74356870735914802328141919),(182,17531416839961858464342022),(183,10847144907794660253702),(184,27204041017110589860069415),(185,9408798824585843736662),(186,11678310534),(190,1085469776657268881),(196,65894242622850078675615876),(198,1153060609002873019),(199,1787976884513071108),(200,140204713058533),(201,220455974060076),(203,9408947481311798935702),(205,210474894029341685010047090692),(206,1013431426489106595),(207,563012082606710829),(208,1010196855121254340687550840876),(209,102266259734690),(217,4686035995257410584622),(218,119860593524776),(219,9445881515601571905740),(220,463922444504653879),(222,73752924623212613851259028),(230,8892393620049025999012),(232,495452588557656105),(235,9076843046387410583686),(236,8191282194922742087814),(237,77380661402831324217852123),(239,68727060734029),(241,2535529008627396288674104045092910),(244,508963388110798895),(245,59380406575140),(246,11953940565911384195142),(248,69826370822199),(249,3763586205429203845164),(250,69825901371471),(251,139104395894946),(252,10256777061285279285303),(254,132503634845858),(255,508960090381541455),(263,4612194980716322783285),(264,14765138053),(266,216195324652478471),(272,563003834994483255),(279,8296488481604386996760089563545604),(280,118757323317381),(284,8296488481604387014786033952030724),(285,17114521807),(287,572025879736918108),(288,53332018872397),(289,127008694264018),(290,563012082606972981),(291,137451705688242),(295,1777716),(301,21103786592985056144139077716493352964),(303,12818825270),(304,797226204553945230),(305,563017030140936269),(307,69825297276990),(309,140202632241302),(310,2069045968050753350854671383977990),(311,51682885427219),(313,73753330465034202685710353),(315,887298196832829572),(316,896305396087570564),(317,950348591616016516),(318,124804368744580),(322,1974324),(326,391858250309730311),(330,13288570932),(333,116561924366468),(334,125358017388676),(335,125358554259588),(344,120960037789844),(345,563012081197359145),(348,8523368657784918950023),(349,1085494519158989007),(350,140202833797328),(352,9003096605238333579460),(361,224306412503116),(362,972894630654484501),(363,923326993851793540),(365,123155302629472),(366,932334193106534532),(368,69827377602630),(369,986377388634980484),(370,110621398517234025747955790),(371,119860593524899),(373,11953940565911451246596),(374,38388006958739093010702380),(377,13429734148748914237484),(379,572024229395554372),(389,2576175537620022149189554646925356),(390,69827377635407),(391,2535603291981593446170169648250902),(394,38387453479846891496267846),(396,10847144930335655264275),(397,224854020571180),(398,69826572378191),(402,69825498677327),(403,9076870067984973611171),(405,463901001410486289),(418,9003056068993060839629),(423,1153045214564909108),(430,5192893613644031880426393366282390),(432,123709353541768),(434,486444289657118765),(435,1071984270166769830),(437,121504558719084),(442,14757823148216879308818),(458,990910679573102740),(461,963850594338021462),(462,34088551882774),(472,563009333156831302),(473,4612140932571314167849),(475,999917878962077846),(477,4686022494356817854511),(478,572024230469533743),(487,508960090381574231),(488,139104396083413),(489,10256777048639016419346),(493,1085491219751674061),(494,117111746887825),(495,5152286701149666042906178862850184),(496,17114554581),(506,562979093835259945),(507,1008876142432354391),(509,1139534415615606868),(511,314474250257954852979207479337),(517,55531511914532),(534,37783101318059662709833774),(535,15101239492),(539,9445818456959042117839),(547,140202430939286),(552,33854018585810625662386222),(559,37782510954677715259981856),(561,990889235673391244),(562,1148550411634589886),(570,10134519860),(582,1062977070777794724),(585,56630687752199),(587,436895898266837009),(588,572025878461538351),(589,990887586405974161),(593,1824007332947394631),(595,158332426133513),(598,55531042119757),(599,123709890871443),(605,140204511650017),(606,932341889620869256),(607,69827377619015),(608,572025877991931983),(615,119688342123799251673104425),(621,37480722248663321169739820),(624,139104395993301),(628,671091873372586025),(629,1135039063399170220),(633,1139534415615606836),(640,9445746394416664862917),(644,17114734799),(645,1148553161084747938),(648,631424986976148929156377723030),(649,1144046262788145326),(653,77379738971042150021243079),(654,68726255427661),(657,12819202210),(661,66801010639396920578080901),(662,563001636575420442),(664,14228693133),(686,14363033652),(699,1148557008570163420),(700,1153045214430691535),(705,279800746077583395805943111686),(706,121510330744965),(708,8523409190731657134287),(716,2576175538527269983786079416197164),(717,138552828133500),(718,108311090176097),(721,140754468831452),(723,139652339761278),(733,120960037986452),(734,9445881522749001294014),(736,1153061708313116862),(737,131401304367238),(740,47832917008403),(744,69827377741871),(748,56631426015279),(749,213856219611140),(750,122058542596243),(751,216055242866692),(752,218254266122244),(753,414377898519330836),(754,213858904293420),(755,222652312633348),(756,3318039),(757,224851335888900),(759,37782363340203724858834988),(761,572024230469156911),(762,139103590449315),(763,4058747614811174461495),(764,567488191758958631),(765,1783494178157273166),(766,131951194325124),(769,4648854256392002174998),(770,490925348289396781),(771,9261305965378909757502),(773,3252503),(774,33853944789819433645621292),(775,3320765255823988736044),(776,314462765019928638537383469100),(777,9445818456959042101453),(778,283758665985802284),(781,3318043),(782,123314012683421475182051360),(786,3318049),(787,3350817),(788,4612240007916302082068),(789,255033179546521786635035754500),(790,3252517),(792,3350821),(794,3252519),(795,8744711522236567945300),(796,74357719601440902302318798),(797,558479892791279653),(798,216057927548972),(799,213861052039244),(800,217707194990636),(801,216060075294796),(802,222105241501740),(803,2535452245765937192140834678652932),(804,4132331908230449299472),(805,65287454743161263509250057),(806,378315014492176388),(807,558480992504234021),(808,53331011706888),(809,314454301432251563378183651334),(810,302088200883787143912926838834),(813,3350845),(814,9298167940976408625307),(816,8449613206687674122437),(819,9002997515050207035540),(820,53330877685777),(822,3219781),(823,3252549),(824,3318085),(826,3252551),(829,222657145061452),(830,14647120165776485146642),(831,217709342736460),(832,218259904036963),(833,224307217989731),(834,216060880781411),(835,33853465129440271045066768),(836,1153025970695061649),(837,623987371847757954342745899144),(838,906210194089666827543739220009),(839,21104030014089462360109902238228889646),(840,9335151512112028041378),(841,47832447213575),(844,80273342496808),(845,76473634987712128990503090),(846,68723436593188),(847,3187055),(848,454893802491289620),(849,1026900988382969956),(850,954843394345042004),(852,1134987379439861884),(856,1143994578694602878),(858,8449622214436684669076),(859,131955757547605),(862,963850593599782998),(863,80273342496822),(864,1035908187637710950),(865,1008886589873487968),(866,80273342496820),(867,1013429776952729652),(868,454910295165706260),(872,486444288650321940),(877,990905181410590760),(881,1837521980522930254),(883,463926292661051433),(885,1013422079700615318),(888,17531453724441157293981700),(892,463926290647785513),(894,139103053307988),(895,14361993256),(896,14363033640),(898,8892407130847169839230),(899,3468379745205874638852),(900,1013431426489106472),(903,1148536116372553878),(907,567041827846159126976353247292),(913,74357424381469331744276628),(918,486444289657053225),(924,77380661294669605875671081),(928,454900949786730532),(934,9003096605238333579428),(938,454900949786730537),(939,37782363308647188701167620),(940,32989040254996),(942,98531217821735768159494153),(943,1080990362929848372),(944,454896551270432809),(945,66498890031566697129222185),(946,4612194980714644938793),(951,1013430876934627473),(958,38386863152496490314113065),(964,67627347927078),(969,508960088904769543),(973,34156250045217882449068076),(977,76473561164703732423573598),(979,102266460979345),(983,56631157776466),(984,436896998114320454),(986,69827377741886),(987,15053106167432971141196),(988,563009333223923780),(992,21103522817663573781386730943262277636),(993,1148550411634221218),(994,572019281995743291),(995,76473561187227784720392404),(996,454892702778163205),(997,123710025072692),(998,671095724884533289),(999,26391030841351),(1000,17114521813),(1001,69827377725500),(1002,10134519894),(1003,10000318548),(1004,60480052568134),(1005,140204713083100),(1006,3542202753600629358668),(1007,119303454752808),(1008,8855419053362740609158),(1009,1148541614937571544),(1010,140202833838296),(1011,140204511772897),(1012,69827377872990),(1013,30240126828564),(1014,135255031472338),(1015,1080977173958058118),(1016,140202833264782),(1017,69827377872958),(1019,123315119578146137243762764),(1020,387322213545590788),(1021,30240126607365),(1022,1139548161054572653),(1023,1153060609002873052),(1024,563009333827960868),(1025,1802387),(1026,463901001544704022),(1027,9999908916),(1028,279801652587444636142385905670),(1030,1148553161084690594),(1031,1139534415481462938),(1032,46733808001044),(1033,1153061707440652496),(1035,3136320334185749331972),(1036,62129789829217),(1037,9445881522749001547998),(1038,62128917086216),(1039,572025875844210733),(1040,32989040255012),(1041,563012082606768164),(1042,572010484829143110),(1043,16980336855),(1044,34088551882790),(1045,486444291267928132),(1046,454892702644117542),(1047,633901773527669423092334501929),(1048,69827377856604),(1049,314474552895278661955238871116),(1050,454917442998018089),(1051,1080989263283986486),(1052,33854018585804027250196524),(1053,9261364533069014925476),(1055,122060489080982),(1056,125350030385204),(1057,125350030385206),(1058,563017029805252677),(1059,62128917102600),(1060,62128917102660),(1061,563009333223923732),(1062,563009333827764284),(1063,68725651431484),(1064,563003285440069692),(1065,508966136889843753),(1066,382843355278901268),(1067,8302025743848468627606),(1070,9445881522749001547966),(1071,30240126844950),(1072,9076870068535266394286),(1074,563017031214735452),(1075,113810661826694),(1076,14765695123),(1077,936845491127328910),(1080,8449599696438547349637),(1081,122058542530583),(1082,1144031959606616104),(1083,116562259910788),(1084,125358553464919),(1085,114358941237381),(1086,954843394345042007),(1087,14765744276),(1088,572019281996005414),(1089,563017031214342189),(1092,3099323250600973582342),(1093,9002984003701568995476),(1095,60480052420678),(1096,1139490979067232343),(1097,572024230469492830),(1098,53332018831392),(1099,2029367053930694230052),(1102,382843355748802580),(1103,33539064520726),(1104,38387490413869084560539692),(1105,14905541203348301398060),(1106,414377900465856583),(1107,68726725247027),(1108,140754468831445),(1109,1153052908997976161),(1110,1153045214162190541),(1111,1153054010859258061),(1112,1153045214363582679),(1114,9076870067985173766183),(1115,9076838540034976899143),(1116,563012082606833700),(1117,1098999269854716051),(1118,62126970511368),(1119,62126970707985),(1121,140754468946133),(1123,120960574431365),(1124,14765482132),(1126,33539064520742),(1127,8855473099851636269140),(1128,56630687973398),(1129,454896551404675113),(1130,572025879736934494),(1131,74357793392918043961450567),(1133,139103657705574),(1134,1153060607929024717),(1135,8892371100950437871782),(1136,59380540940373),(1137,62129655119889),(1138,77380144848943670346965168),(1139,60480052453414),(1140,981902380739707084),(1141,8855401004872927723568),(1143,999912929481638033),(1144,29017724939481407440912404),(1145,68175560081448),(1146,56629546967087),(1147,1013423728363749521),(1148,11953940565910712549380),(1149,69825498669118),(1150,1837530776884428881),(1151,572007736318550042),(1152,5152341178370925285346085134778534),(1153,16980386007),(1154,9261364524271848161428),(1156,37480722248671019093557292),(1157,125358352932996),(1158,32989308690452),(1159,53332421550148),(1161,13355221000),(1162,17114833111),(1164,9933258845),(1165,25995041347460474903633926),(1166,1153045214564909261),(1167,463924642386993193),(1168,140754603065566),(1169,1134987380178100348),(1170,391843407506776071),(1171,414377900196921350),(1172,563017030140862524),(1173,130299711840327),(1174,17181958320),(1175,32946955209650384962371588),(1176,572019282331623504),(1179,463901001746030614),(1183,567488191758975020),(1184,62129789739056),(1186,17181311039),(1187,990910679573217428),(1188,110621398472192531379150926),(1189,1031444175731146949),(1190,972895730905170070),(1191,68725651243067),(1192,9408965508355497582782),(1193,508963389318750249),(1194,69827176046639),(1195,69825296998447),(1196,140204713083116),(1197,633898146602546530435076145214),(1198,17114734768),(1199,59380406648917),(1200,37480832969667857997201452),(1201,486444287844851717),(1202,572025878663061551),(1203,558479892791279660),(1204,30239858483222),(1208,68725651152941),(1210,51683154124822),(1211,69825095983126),(1213,56631426277455),(1214,454917440850272261),(1215,105007051849766),(1216,1153045214430666959),(1218,141295566585910),(1219,55531578957860),(1221,4685981958111276490793),(1222,141295700902000),(1223,14363033654),(1225,279253417023889449),(1226,572024229395554336),(1228,122059146903687),(1229,571987392802971689),(1231,108312969494662),(1232,4612140933121606918180),(1233,4501446957881608257557),(1234,22542538678277),(1235,9003092097782495125521),(1236,53332622827552),(1237,105011884277854),(1238,972895723387936791),(1239,47832447107091),(1241,69826370846779),(1242,563017029335531597),(1243,33853944789827131569438764),(1244,33853944789827131569438781),(1245,887268506998317097),(1247,68725651497020),(1248,981902380337037398),(1250,140753663148177),(1252,139103322153108),(1253,9445872513900345172141),(1254,1153054010859258063),(1255,1824027674583752780),(1256,1783495277937418316),(1257,1004420928631717972),(1258,906210194089666827543604756526),(1259,563012082606932016),(1262,9076798001593969721415),(1263,4612240023311276949550),(1264,139103254085719),(1266,14698053772),(1268,38386604767472320273260564),(1269,69823657410009289765077124),(1270,120960037585041),(1271,792713258406576263),(1273,21103786620223667493201326541576912900),(1274,53331616104480),(1275,15089670863666976956420),(1276,234198726703366148),(1277,68726255534157),(1279,563012083211083824),(1280,10134519848),(1281,1148550411634647238),(1284,1044961020786016365),(1285,16980295732),(1286,62128917299232),(1289,62129319985231),(1290,56630687957060),(1291,62128917299292),(1293,17114833109),(1295,572019281391935567),(1296,9003002018649968648388),(1298,55531511914516),(1299,52232909922324),(1301,549493036112338997),(1302,1013431976446304464),(1303,441397847553171511),(1304,1013431976714764369),(1307,1153061708313141438),(1309,534854477731978009061391564837),(1310,9076770979996205965462),(1311,9002984002601856114836),(1314,9076838537839242788999),(1315,16980304085),(1316,572025879736934462),(1317,140202833838288),(1319,1139548161054613724),(1320,1153061706366836926),(1321,131951059804241),(1323,936861434247258248),(1324,1085480221950484616),(1325,2597141),(1326,118761685418120),(1327,1062977070777933987),(1328,83016819294246),(1330,1108005919353659542),(1331,1098997070630109380),(1335,50583239294981),(1336,981901280825409620),(1338,28715308972093318854197292),(1339,71939646596776409689276550),(1341,38386715538020300621275180),(1342,9003074085041039229100),(1344,139104396083420),(1345,1842018980395655174),(1346,2535603286540910613948541442342918),(1347,118757189099655),(1349,1004359347591372841),(1350,563017029805056045),(1353,140754468831459),(1355,563000534513369133),(1357,1405117108963543684918484574712225697196294150),(1359,563012082607030308),(1360,563003286044188752),(1361,17181425713),(1362,73753182904656193365115084),(1363,60480052191239),(1365,9261373532570748764310),(1366,50583239565331),(1368,572025879535558743),(1369,309519165997522238921022537734),(1371,71939646596776409890603142),(1372,549493036716564530),(1374,62127776063527),(1375,307043285955912527111399260236),(1376,69826371084375),(1377,38386900045993434027507756),(1378,1022438075987951764),(1382,68725986926624),(1383,1026938368556441637),(1384,1134986279256858705),(1386,1008926177124515936),(1390,463926292795285545),(1391,495452587550883862),(1392,572013781216305199),(1393,454892702778335252),(1394,1153045214430683344),(1396,3542193746401240399948),(1397,508950742586228783),(1400,572024230469533775),(1403,69824827506767),(1407,508950742452011053),(1408,1783478785128718412),(1412,16980476129),(1413,1153045214564884688),(1414,572025878663061566),(1416,454892702644117512),(1417,9076870068535266394247),(1418,81917643251765),(1419,463904850171043881),(1425,572019281996030000),(1426,14905532195049400811564),(1428,3394583752918373408805),(1429,3689794720588882346055),(1432,549493036447842323),(1433,51683154124870),(1436,179771359150084),(1437,122055858217102),(1438,463922444504588329),(1440,139104396026076),(1441,68726725238869),(1446,69827377856572),(1447,572010485164728400),(1448,572019281593335895),(1450,55531042127892),(1454,572024229798355023),(1455,1013430876867567824),(1456,7383104139014794921884396546482217),(1457,69825901322327),(1461,549493036112338963),(1462,283753167957860360),(1465,68726725271643),(1466,68726724976693),(1468,27203708975711765798461486),(1469,62129789599789),(1474,30829748429675369062522886),(1475,563017031214809165),(1476,6375989316),(1481,26391030702085),(1483,62129655373895),(1492,490917101146767368),(1498,77380586962747861326274601),(1500,69825297080375),(1501,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4a15fc13d000d 0x3b6142873b01da 0x3b439a88070d69 0x2c39787cb049e) (w 0xb6615f8731000e 0x22416fc2710251 0x158c38989a70d9a 0x1cec1a7800b0e5e)) (q (w 0x412198c007050a 0x23da19dc06f01ba 0xdec1cb80bf04e2 0x1c19d86c501aa) (w 0x1b344d3871284e3 0x158c19882710677 0x1cec1a7800b0e5e 0x12ca138c007050a))) (q (q (w 0x2fc2a9833310ce 0xa641ca83990062 0x9c423a80ef01ba 0x1cbc2b182d909da) (w 0x1c15f87310016 0x2c39783c708ee 0xc615f8731000e 0xc601880ed0e69)) (q (w 0x157205fc3e90365 0x1c0d9c381027a 0x10a4266883284e3 0x1343988ac31582) (w 0x1fa413882bf8e5e 0x1fcc5c3825504ae 0x1c229872b0062 0xa542b682850e76)))) (q (q (q (w 0x114c15f40318152 0x15b45c38271800e 0x1fa43f9825704aa 0x2a4142875f0e76) (w 0x1c01881b30e56 0x3b432a4031852a 0x50c34783a30416 0x1cc4005842705c2)) (q (w 0xc4150800708a6 0x13d427b856d092a 0x1ed4142873b0e56 0x93c52e40ed8152) (w 0x324165805d0287 0x1f745a18a270a2e 0x1cec27a800708a6 0xb841cf87b5050a))) (q (q (w 0xa84054804d0e5e 0xdac23341b38062 0x3b214ac3350a2e 0x17bc05140ed8366) (w 0x2a427a84f7099a 0xa52051c2850e76 0x183c0d48527078a 0x10ec0518b4d1686)) (q (w 0x13d427b83810aba 0xb8400382850e76 0x28e01882a10152 0x1a3c0268b330e61) (w 0x114c17080a30e5e 0x13dc01882a1000e 0xa1439d80a909ea 0x1cac07685b104aa))))) (q (q (q (q (w 0x9c43f440a38152 0x3b605482850e76 0x1fcc12a8257017e 0x2a4395856d170e) (w 0x2fe05182850e76 0x50c07b854d006d 0x106c374824f0fda 0x9fc57884c30ad2)) (q (w 0xa8418682cb00ba 0x1f745c4884108ee 0x1c229800b017e 0x3b41c0855d0fd2) (w 0x2e1c3f9825504ae 0x1cec054872b0ada 0xde01880a3050a 0xc415a84f31461))) (q (q (w 0x1cf4505843b049e 0xcea051c007006e 0x28c16388410abe 0x1cec026872f0542) (w 0x1cf40188a0b050a 0x31c34d40bf806e 0x119c05f86c7101e 0xb1c420855f08ee)) (q (w 0x13cc127843b0146 0x1342b482b50e5e 0x1c01b873d1416 0x1c4a003c0310542) (w 0x1d7c01882a103a2 0xa1405480070e6e 0x56c44b40078e56 0xde25d877a8063)))) (q (q (q (w 0x1362b089051185 0x2702051c2f11089 0x16fa054c433087a 0x249205fc5650b02) (w 0x14443c40c78d26 0x12e025870681db 0x26da0a1c40110fd 0x16d418b860f0be6)) (q (w 0x287c53d41b38f6a 0xd1c550424f84ce 0x49a138c41b04cf 0x7ee3d381fb0a46) (w 0x76a142c0f30571 0x228441c41db8886 0x1ed41318a7a852b 0x253a15cc56d103e))) (q (q (w 0x102423442bf8492 0xbc61f183b285b3 0xf8c2c789bb0729 0x8b40e4862a8663) (w 0x48219dc205073a 0x2cc2197c125065e 0xf64237434d8412 0x26da173c2e708da)) (q (w 0xe341c880a306da 0x16542f181b1028e 0x183a1a7c56d1096 0x6bc10f43a396ea) (w 0x7f21d9c24b169a 0x27843bb43b59192 0x3b6076877887b3 0x29f221ec6150f69)))))) (q (q (q (q (q (w 0xa5c009444389d6 0x2fe21980be88b3 0x47a219c00b0eed 0xcc223ac8c710d2) (w 0x51c40086d10192 0x12c64c38ae88663 0xd9a178c2f10ec5 0x105c538432d865a)) (q (w 0xa8c18543678806 0x13ae32e81168977 0x522279c41d12e9 0xeba0a4c0130b0a) (w 0x3da155c0e50556 0x220c1d144fd889a 0x8a4023891a8747 0x17f2281c2050456))) (q (q (w 0x17ec49340f381e6 0x28ac34186811506 0x3c11885c28a1f 0x3e07884fd0252) (w 0x191a079c0f313d5 0x13c07942318496 0x3ce078894c809f 0x13f606580cd0461)) (q (w 0x208a299c3790ccd 0x14d6262884d1476 0x6222a9c2870e31 0x5c3f041898026) (w 0x103425783fd0abb 0x157600d855c895f 0xb4a2c0c3690b11 0x112440d43438686)))) (q (q (q (w 0x5c0c444498a1a 0x100c20b855c8313 0x92c30285928a1b 0x162658887848b0b) (w 0x6d22d5c4091175 0x27340da44318862 0x1c7a1edc13b07b6 0x107c55f40998132)) (q (w 0x178e1a3832508b6 0x17b650d89150e01 0x17ee2b386e50a15 0x80452b45ff8e4a) (w 0x17fe22685fe8c03 0x9a422680f50bb9 0x140c0f3893e81eb 0x1a2c41087eb0d96))) (q (q (w 0x1c0818101027e 0x147c0f084c3037e 0x69404083471282 0x13b40ee800f0346) (w 0xe7c37285c50a22 0x9ac2ff85150ace 0x3c441f81b50252 0x1c6411d844d04d2)) (q (w 0x3e39485ed0fa2 0x68c28181c1127d 0x124409f81550fd6 0x1c7c261869908b2) (w 0x164400389990362 0x15ac1df892910ca 0x3c2a485570ab2 0x1c6441f826b07da))))) (q (q (q (q (w 0x113411d80f101ea 0x1c9c37282690fa2 0x17fc2b3839f0bda 0xe74003400f8e52) (w 0xc3c23287248103 0x8b456f82050e42 0x6c449f81c9039e 0x1ca413485950b22)) (q (w 0x7764b48aea834b 0x2a5c0a8847d13f5 0x1fac580862f040a 0x3440c785e70e26) (w 0xe9c16382cb004a 0x9600580e501c6 0x165c2938971127d 0x2040ee81a513be))) (q (q (w 0x1c9c3928347004a 0x108420d87290bda 0x96007871b083a 0x155412381fd12b9) (w 0x106c012850b0a9e 0x9639482690dca 0xd2439281350d95 0x1ca4012845b068e)) (q (w 0x257406d83b4804b 0x20a20a8c7190dca 0x1e6c0e38b85127e 0x924125851f0a4e) (w 0xd1c00388890b1e 0x9bc15581510e4a 0xf9c1f1800f0e36 0x1c9c01283ed07de)))) (q (q (q (w 0x8e20a8c7290bda 0xac40da40018002 0x9ac04880930346 0x7c34c8a010252) (w 0x36c4018001045e 0x108422a8b0105a6 0x1c641f081510836 0xf8c1f383ed07de)) (q (w 0x3c38d8269004a 0x1ca437285ed0e4e 0x3e22788ee8003 0x1492000c0010e29) (w 0x9a42e084ed1546 0x438e84410b9e 0x4f438d401f8e52 0x1c64257800b0652))) (q (q (w 0x7c19a8b0b08d6 0x173c22082690b82 0x145439480010e3a 0xe0400087de803f) (w 0x438e85cf07b6 0x9600f87250e52 0x2c38d84390bf5 0x438e80250e32)) (q (w 0x600f87250e52 0x116a00fc47f0721 0x1a3a012c30d084a 0x7c45c3842904ae) (w 0x15b456087e90fe6 0xf9453d87148123 0x16cc27a851708b6 0x132426380010b6e))))))) (q (q (q (q (q (q (w 0x15cc2d680a68127 0x1fc34c40a78aea 0x179c01f87ef021e 0x255c30786450612) (w 0x47408c80a70a4a 0x11fc0a680c90196 0x131c28a82190436 0x15d42b9853d0992)) (q (w 0x422d83e30126 0x13dc4ab852480ff 0x15d4264807f12ce 0x1fe1a380010126) (w 0x1c9c03f8b090e39 0x175401c407f8986 0x23cc523871a8073 0x1314393807f0e32))) (q (q (w 0x24a44dc883080ff 0x107c2b683ed05c2 0x1f1c5a04093884a 0x1acc17240a78abe) (w 0x54619b84550c86 0x2820d2c00b11e5 0x28632184510c66 0x16120eec4211351)) (q (w 0x46c0be41e78a86 0x35c34c8089015e 0x1ec37289ed01be 0x35e2a4883a815f) (w 0x46e27b89550a49 0x4c442e88ab0ee1 0xf62098c5650b96 0x159413481310fce)))) (q (q (q (w 0x2c028839f0af6 0x2e4a04ac0950263 0x266c4b387070352 0x2ee400389e90efa) (w 0x161c04a84230556 0x2c02881310eea 0x69204ac587034a 0x18dc04a876d15ba)) (q (w 0x2c28a85871612 0x1a3c1a382b28263 0xd04166417d8c1e 0x3041d6422f8146) (w 0x178447a85830caa 0x2e1c4ff82c3058a 0x25542f9811b099e 0x18418e856d09ee))) (q (q (w 0x1a0c1a640c180ce 0x214c0ae831b0e5a 0x28c5c3834109de 0x2d34267817d0bc2) (w 0xc742b680c1085a 0x962060c06700c2 0x19040c9818f0cc6 0x17441d582c30566)) (q (w 0xdc421383a90f6a 0x15a060c0670182 0x1f2202bc2bd0b9e 0x6120bec28f1022) (w 0x10d44e0423983de 0x103c2ea857908d2 0xa1c56784868477 0x130c003876701da))))) (q (q (q (q (w 0x91e20785d50b46 0x1b541a987a7011d 0x23a40d1871b134e 0x16842be857f0206) (w 0x1ffc2af84e70efe 0x168c37b823b048e 0x91a047c40f0baa 0x17542d1808f09ca)) (q (w 0xef41d1408f881e 0x15b42628af11686 0x6ce51381b28207 0x1f7211dc51d0205) (w 0x15b42da87b5062e 0x1a44e286d4848f 0xa3e38d85d70596 0x1a0c3ac83851455))) (q (q (w 0x13d457881d10b1e 0x12fc147877f0206 0x207c2f7831b061a 0x94c12b8255000e) (w 0xfc42b6871b0e8a 0x91c3b3808f0b36 0x166c22983e907e2 0xd3a081c767011e)) (q (w 0xc5c003882909fa 0x1c6c3a285b50f6a 0x166c2b681030b2a 0x272147c767011e) (w 0x3e4034811700e2 0x7840938125010a 0x7f408882010daa 0x1c637b85d704ea)))) (q (q (q (w 0x103445681010231 0x10fc21a89c106ae 0x114c088812d00e2 0x175c13a81fd0e36) (w 0x9542f2861f0dee 0x1dfc147825304ae 0x165441881b10e8a 0x23c2cd856d0206)) (q (w 0x165404f883080e3 0x23c2cd856d0206 0x10411640858e8a 0x27610284fd00aa) (w 0x1fac1b780610ca5 0x15b42ca809d071a 0xc3425f82ca813b 0x85c1c68611013f))) (q (q (w 0x1fac27e818081f3 0x1904042809d01f2 0x6c43a2825704aa 0x132c38d856d0b2a) (w 0x1d9c081883100e2 0x6ca042c08f0b36 0x15b4414824909fa 0x27ca04ec7b50362)) (q (w 0x13d45c980b7102e 0x8d446681611566 0x13d404e8077113e 0x16d43da85f30a32) (w 0x1c411f84cb010a 0x15b408185951062 0x1d9c3a2808f0b36 0x92400340718e36)))))) (q (q (q (q (q (w 0x57403bc08f0b36 0x1c6c3a2815b0362 0x13f40fc838c810b 0x1d9c047859b010a) (w 0x1c6c0ad86450bd2 0x1de03b81b10e8a 0x1dc042c829000d 0x58c01b40778e8a)) (q (w 0x1644453856b0452 0x1d14047859b00ee 0xde03885a70e36 0x1a0c30481f90a89) (w 0x13f4368831b0c7a 0x89400385850492 0x166c01b858f0b1a 0x56c0b18767011e))) (q (q (w 0x1d1404087450e36 0x165201bc745010a 0x1a0c2b88221070a 0x234c0b085eb0de2) (w 0x1d6406680cb07ea 0x1c1028829162e 0x1d14047859b006e 0x268a01bc71b0ece)) (q (w 0x15c454185950d06 0x8b4378816102c6 0x33406583f511a6 0x166c00382050eb2) (w 0x1c6c3b38745011e 0x66c3148a2a80ef 0x1a843f58681028a 0x58c12584fd0c82)))) (q (q (q (w 0x23c2cd81c9000e 0x8cc38d87670e8a 0x1a03bc03700ee 0x1d1403b822d040a) (w 0x9ac34485c280ef 0xfc22087f10b82 0x20607085cf0dee 0xd7413587a711d5)) (q (w 0x20fc0e081c504ea 0x24fc1f1858f0882 0x32c0618759071a 0x166c1fa80e10dee) (w 0x23c03b82230e36 0x173c01b8253000e 0x1d9c3a280710b4e 0x2145dd87f8810b))) (q (q (w 0x94c03b80070102 0x1c6c03885a7006e 0x123201bc7670e8a 0xb2c2a5815911ae) (w 0x9fc09f84c30a4a 0x238c1a589a70306 0x7bc03488bd0472 0x22d416540718a2a)) (q (w 0x36401e40778306 0x21612a86528103 0x2dcc119895516f1 0x1fcc5a68af10a42) (w 0x23e2b68b870fd2 0xde40038b15072d 0xe43c0409d878e 0xdc1e387790a6a))))) (q (q (q (q (w 0xe63a287590192 0x12dc073849503e5 0x1d5c245899b0172 0x15142ca84c30e36) (w 0xfc2b6881f169a 0xdec2e786bd0f06 0xe5c2bc83690ab6 0x1e0438b82990812)) (q (w 0x1ad42ae83091392 0xa401c84790ac6 0x1d640648219027e 0x1d1401b83c7040a) (w 0xe205cc0070a2a 0xfe4003809d0ac6 0xe63a280370172 0x175446e85790ab9))) (q (q (w 0x2e606e8870813b 0x1d9a048cab10121 0x1fca061c76d012a 0x6ac5a640f994f6) (w 0x4060a0824b02fe 0x1f8a081c1411751 0x49e21c82bd05f6 0x4b614389a10815)) (q (w 0xb5a0cdc0f1077d 0x1dfa069c0d901a6 0x143424d40d9934e 0xbd426b41b38116) (w 0x7e64e7845e83e7 0x116c043c11b010d 0x1f4c1248831064a 0x20a20fec56d068e)))) (q (q (q (w 0x972111c1cb039e 0x1492112c1930cc6 0x7ca11ac1e50446 0x62c34e8b75028e) (w 0x8e63e1895c83e7 0x784195428f8dee 0x1dec09a895d0daa 0x1dfc3a2871b051e)) (q (w 0x7a60f281e8826b 0x6261bd83790311 0xea2147c42311a9 0x108427882af111e) (w 0xac62eb83da8557 0x15a402982df0a35 0x1fb421d80f1027a 0x26215ec3c106ee))) (q (q (w 0x2661cb83950ac6 0xb7e1a9843f1459 0x220c1ce82551709 0x1c070871510be) (w 0x22f402e805f06c2 0x15b4217827f142a 0x1c941a5811b0696 0x42b685790bae)) (q (w 0x1b2c15e871b034a 0x23a02fc40905be 0x12e4262863909da 0x151c2a585630e3e) (w 0x1c9404c83970e42 0x622047c71b034a 0x1c241ca808f0b76 0x415e82b100be)))))))) (q (q (q (q (q (q (q (w 0x17aa02fc3c701b6 0xd6c057408f808a 0x16a400040998826 0xc7415c8714815f) (w 0x69438e839f10ea 0x6e405042b18e52 0x2ee432240a188a2 0x10403287150bce)) (q (w 0xdcc1d78585022a 0x28457b82a30a86 0xd245a783e70562 0x1ed44b28ab1000e) (w 0x21d4394856d04c6 0x69402f871d073e 0xc240a181b48373 0x8dc41c414381b6))) (q (q (w 0x23fc3d78a8d0b2a 0x50c050837107ce 0x2ac400387250132 0x1ed42b6826312ca) (w 0x2660d2805f0e3a 0x2645a883e70561 0x21d43948007034a 0x1b2c02f871d073e)) (q (w 0x23ea02fc0af0372 0x26dc2f289cf0932 0x135c19286a70d5a 0x88c2da40998b1e) (w 0xb2413f888a8143 0x414150854700ba 0x6d407880f3147a 0x36c4a384130802)))) (q (q (q (w 0x17c38d83770786 0x50e20a88c680bf 0x1c743fe84ef1031 0x157c449856b149e) (w 0x10c20d2c8d50e4e 0x2b94234843706ae 0x6e638085d7078a 0x8de02f81a50e4a)) (q (w 0x262158cb410e49 0x20c413182330362 0x15b43da892907da 0xaf45a08726857b) (w 0x69439282370e3a 0x423c805f0e32 0x8de1e28468834b 0xb7e30785ef137d))) (q (q (w 0x1c9a17acaa30a4d 0xc3e2b5856d149e 0xca65a684cd05bd 0x1c9a0dcc05f0371) (w 0x6e438e82bd0562 0x145402f871908f2 0xbc02741b98002 0x13e1e2843b01e2)) (q (w 0x1c0437282670e3a 0x17c38c81b90e4a 0x1952195c1a50e42 0x16943d1856b09ea) (w 0x6a40d3882086bb 0x149c27a82230c1e 0xf941ae84c30a3e 0x1c741a3824108b6))))) (q (q (q (q (w 0x1c0400089031772 0x69e102805f0e32 0x93c3f581ad1139 0x116c1f58383070a) (w 0x69c38e836d068e 0x1c0423c80011206 0x17c38c81b90e4a 0xcac393855f034a)) (q (w 0x4a20d2c715000e 0x183c120854314c2 0x9940ea8715119a 0x15b449481b10382) (w 0x1c6400083ed1062 0x12ac430815900be 0x32436d41a788ee 0xa0439283910576))) (q (q (w 0x95c53d842d05d2 0x69c27687f303e2 0x20c449481b10e2a 0x42b6841f084a) (w 0x69420d872707da 0x69e02f87190ad2 0x2afc26182e91549 0x109439283470a3e)) (q (w 0x11e40008b41083e 0x157c2c3805f034a 0x6ac4a084d48373 0xba431f89090d4e) (w 0x1224245803b0536 0x3a20f8c4790986 0x13b40dc424f816e 0x267a0dcc1a708ee)))) (q (q (q (w 0x157c244848b1006 0x69c0dc84771626 0x8a438a432b8ad2 0x1a6c40c82030b62) (w 0x139426e81b50e4a 0x564000832b0986 0x6e425484ab056a 0x11dc0d281a70abe)) (q (w 0x21cc42f41a78ad2 0x1c540ba81d303aa 0x2c4c2558159000e 0x15a423b81a50836) (w 0x69c121871c8373 0x65422141d58a9a 0xc8c1a2852f0a26 0x16a41e2846708d2))) (q (q (w 0x69420d85870002 0x6e40d3871d08ee 0x240c393419583aa 0x6560d3871d032a) (w 0x91a0d3c2530a05 0x13345a1883107da 0x17cc0ef839f02ba 0x82c02f87190ada)) (q (w 0xc5c38a820b0652 0x15b42f981a50fe6 0x12d4392800103be 0x57602f8719032a) (w 0x18cc3428ab90c85 0x8a4115804702de 0x5bc102815c82df 0x15b43f985f3062e)))))) (q (q (q (q (q (w 0x12540d2847903be 0x1c640ca84b50e4a 0x57638a800100be 0x109455e826d124d) (w 0x6e64148503068e 0xc5c0da82e902dd 0x181c2da85f3056a 0x1c74527830f0afa)) (q (w 0x20a402381590372 0x157c3898205073a 0x69423c815d0e4e 0x12d43928495073e) (w 0x402f8719032a 0xda43f6415d8e2a 0x207c32086811456 0x1c38a89030e4e))) (q (q (w 0x95c0d285690b5e 0x438a815d04aa 0x2daa0b7c49508f2 0x19cc0a741b986de) (w 0x6ac55f863d0502 0x109440c8941085a 0x5bc38e8347083e 0x5742d8825704aa)) (q (w 0x12d439280010e2a 0x17c38c8495032a 0x5761cf81a508f2 0x8404d82ad00d5) (w 0x17c41c8881d058e 0x18f41f58281112a 0x250421681ab157e 0xd1c20f84251032)))) (q (q (q (w 0x1c84277805f0e32 0x147c0d5863c80d7 0x10ac1a086970a4a 0xf14233409b8fba) (w 0x13bc1cf809a82df 0x106c19a816e8137 0x154003416f834a 0x190432f8259154e)) (q (w 0x149428f81ab0c7a 0x289c1ea85b502de 0x1ac38e84ef0136 0x5743908479034a) (w 0x312035c05f0e32 0x89c003810d00aa 0x19040b685e10c32 0x6ac02185b50326))) (q (q (w 0x150429c853f0a3e 0x18c25282cb0512 0xc445c4897b0672 0x17c38c806b05a2) (w 0x57439084ef034a 0x1ae3e287208087 0x1ae03582550e29 0x26e08d8abd0f11)) (q (w 0x31639084ef068e 0x1c840b784ef0135 0x1ac02180c50e3a 0x95c38a404382ba) (w 0x1c9c2af869080d7 0x1c94372806b0fe6 0x1c8427d81c10086 0xcfc163406b82ba))))) (q (q (q (q (w 0x140c38a409b8502 0x43602182b0818b 0x46e0d2841b046d 0x842f38b2513f1) (w 0xcfc4da82cd06de 0x6c449389b70502 0x24a40498831055a 0x15b420f842507da)) (q (w 0x1c742eb811a82db 0x1ac086872702da 0x17c38c80430e4a 0x57439081a508f2) (w 0x25540e187888087 0x12244cf848a80d7 0x1bfc0218000821b 0x143a021c05f0e32))) (q (q (w 0x190457087210b02 0xf8c23c892700aa 0xc2402f87190086 0x11c1ce411b8ada) (w 0x3c437540479052 0x46c0238253027a 0xf1438a80070492 0x165438d88310362)) (q (w 0x6d4000856d0016 0x103c20683fd0e4e 0x10c1f1805f0e32 0x20fc12980c48237) (w 0xa0407884190722 0x106c211887505d2 0x6c412482bd0132 0x16a43e9883103fa)))) (q (q (q (w 0x1c641f184790002 0x1c742c3805f0086 0xbfc27540998236 0x26400340c58a62) (w 0x156c150819a8133 0x178c0f8809b0aa2 0x1c8425b84ef0a3e 0x1c9c2af800b0e36)) (q (w 0x26422d841f0836 0xd1c02183e308f2 0x1c7428a80af0e52 0x57602f87190236) (w 0xdbc02280cd1671 0x26c1c8881d029e 0x5be1a382810482 0x5640cac8290e29))) (q (q (w 0x178c27685b10966 0x11dc15a856902de 0xd1c22d815d092a 0x46c38e83e308f2) (w 0x17c38c800b0e36 0x6d418480af0e52 0x1c9c0218403082e 0x154493415d8132)) (q (w 0x6940238714834b 0x105c0da830913a2 0x116c04c87270806 0x17c38c804307c6) (w 0x2bc394811b0e3a 0x26c24e81948357 0xf8c22d85b10356 0x2bc394811b0e3a))))))) (q (q (q (q (q (q (w 0x57439282bb0e42 0x10c2018417036a 0x264005871b0e4e 0x1a620cac05f0e32) (w 0x6ae43d80f11676 0x27440d2808d007e 0xc2402f87190836 0xd24365833f066a)) (q (w 0xccc15b81aa807f 0xd24365844b011a 0x1c6c2768195066a 0x100c20b81b50016) (w 0x1c7404c87270086 0x65602f87190236 0x14e429d88a5093d 0x17c38c803f0b66))) (q (q (w 0xab402a89d0807f 0x14ec24f8241071a 0x44401341ab8a72 0x6d437280f1065e) (w 0x16d41298403082e 0x65401f845b0356 0x1c8408d871d07c6 0x6d40ae87250576)) (q (w 0x1c9c0218403082e 0x1c6404c800b0e36 0x1c4c057872900be 0x1b8c04782c6807f) (w 0x240c38e8347103a 0x1c10780cb0e4e 0x14fc5788b550052 0x12044af84870a72)))) (q (q (q (w 0x1c7c02f87190aa6 0x1544974043807e 0x8c03f842513a2 0x131c02f871908f6) (w 0x19fa011c03f0e3e 0x121402a853905ee 0x243c263802310aa 0xd1c163881d008a)) (q (w 0x1c6401f871f0aa6 0x2c2438e800700be 0x10c26184c50e4e 0x5f2011c03f0e3e) (w 0x8c0004043819a 0xa410b89f68003 0x102c487839105a6 0x1f4c19284d109a6))) (q (q (w 0x154c39383ed1062 0x17c38c803f0e3e 0x1fe0d883648047 0xbda04ccb290815) (w 0x121c24289610a72 0xbdc4b08480819b 0x85c1c7853b0a7e 0x1c04c83eb019a)) (q (w 0x46e487858700fe 0x19cc29c8151029d 0x258432188e10902 0x154355415d87d6) (w 0xb1c24082a709b2 0x57417b83370a72 0x39c19d415d87d6 0x42c0a780e90e2a))))) (q (q (q (q (w 0x177c30b86790c12 0xb3402280551506 0xc944b084ad0136 0x1d040a5815d1056) (w 0xe7c021889d0196 0x1c6401f871f121e 0x154c08d800700be 0x1c64000803f0e3e)) (q (w 0x1ca4011858700be 0x22bc0da4023815e 0x1c942eb88b1086e 0xf14011871d0002) (w 0x17c38080230e3a 0x8e00580368003 0x101c4c0403f8702 0x16c43d740438baa))) (q (q (w 0x247c39c853f0b4e 0x10fc000816903a2 0xfc01b80c30552 0x10e02185d51206) (w 0x116008829b0be9 0x13844818131006d 0x16842be809c80bf 0x2762ea8561078e)) (q (w 0x233c07685770ee9 0xaa400081d10df2 0x2743b380c3012a 0x240c01f83fb00be) (w 0x234201fc0070086 0x95c050404386e6 0x9cc2a3807080bf 0x19fc3438096813b)))) (q (q (q (w 0x13e42148314812f 0x4b43aa40a1861a 0xb1c010808e815f 0x207c4514021859a) (w 0x31408e408f84ae 0x31601f87448187 0x39e2af84c312b1 0x4bc074c34705e9)) (q (w 0x1ddc09a85cb0dee 0x15844ac84c3018a 0x256418185cb036e 0x4d428a85610fb6) (w 0x58c46689668217 0x14fc2b288db12a6 0xf8c286838d0b7a 0x3b40a0855f0fb6))) (q (q (w 0x1a843ac87eb04d2 0x1d9c28a85cb0b0e 0x46e3a281350216 0x1bdc09780e701d1) (w 0x4d406287770b96 0x15940d385bc81cf 0x39c3bc86f911b6 0x4d428a85cb0a1a)) (q (w 0x42c3b3811b0e8a 0x145408d80c902ce 0x1c0a073c5cb026a 0x9430840e98106) (w 0x238c2628784804b 0x2b92085c1ef00e2 0x202208dc40d06ae 0x217c19c82eb074a)))))) (q (q (q (q (q (w 0x176c11882350cd6 0x24940a28147000a 0x9241b88373040a 0x8bc25182c8825f) (w 0x34432280670056 0x92409787eb0062 0x14ec1b983711112 0x4be10283f5124a)) (q (w 0xd042a2856f0cf5 0xb3445c86830546 0x269401581630592 0xd04346413180ce) (w 0x15b42b7858b0cf6 0x21945b984b082cf 0x59c2a28683098a 0x9bc1d688d10622))) (q (q (w 0x1aec09885e1031e 0x1a7432086450636 0x24943f580311042 0x2752098c20507ea) (w 0x5dc2a2856d13be 0xc6c4d786810d76 0x51410280050c82 0xf345954167828e)) (q (w 0x1d642ca87070996 0x9242b88b750442 0x60a0b4c205124a 0x8d40ad81e50586) (w 0xfd4154816902ce 0x51c0a2812f040a 0x2dd410b89e882d3 0x1d343c784c3169a)))) (q (q (q (w 0xa8415487871406 0x5f60a38785027e 0x11942e687390f0d 0x20a412980850f1e) (w 0x176c33588f902f2 0xea41d6841b01c6 0x51c3c2856302fa 0x8144928769028a)) (q (w 0x20144d2818e832b 0xc7c29b41ab82c6 0x280c28280590f86 0xfca02cc4b50b9a) (w 0xb8418588310762 0xc6c34a800b0f1e 0x6de37d8238836b 0x1a0c0e0c4d10e59))) (q (q (w 0x1fdc1d080a30a8a 0x6d42b682a305ca 0x6ac3c381b70f1e 0x1a7418d86410d76) (w 0xfd428a87eb0062 0x1643c741ab840a 0x1e1c0bc8829010a 0x5f4335891f11f2)) (q (w 0x14fc1b985630bb6 0x5140a381950f0a 0x2c3b489250356 0x16610286fb073e) (w 0x1b241c280990ea9 0x404ccbb5050e 0x656364800082fb 0x6ae225844515a9))))) (q (q (q (q (w 0x24c202bc3c500ad 0xa432641b58996 0x263a0eac0470387 0x2aa0f8c74500a2) (w 0x1afc036808904c2 0x3c440186ed0422 0x35e06b85a48157 0x47406980fd13dd)) (q (w 0x112c006807b08c6 0x7c405588270dda 0x105c201800c8157 0xd9a07ec0ab001b) (w 0x1fc0ae41fd882a 0xa1c2058755121e 0x408f8147032a 0x80e0be86a2832b))) (q (q (w 0x1afc1cc820509d1 0x80c35285610786 0x9dc13d88910d7a 0x2d7a101c0010d46) (w 0x82e14f829d080a 0x140443b85290399 0x175c2b488df0956 0x9f42fe80e9078a)) (q (w 0x83e13b8139133e 0x3a2108c03f0d7d 0x17f41078221896a 0x242c105420f84ee) (w 0x175c237420b841e 0x17f417c82ff078e 0x14a455b80e8841f 0x9dc09c827d14be)))) (q (q (q (w 0x8842fe820f053a 0x83c13b85fd053a 0x9dc11085fc8453 0x1404196819c846f) (w 0x3a41e3846f08da 0x175c13b8139046e 0x83c14e82290bfa 0x67610586bd10fa)) (q (w 0xa7433483dd0039 0x67436183810fae 0x7614f827f0002 0x137402282ff1501) (w 0x9dc00e85fd0e1a 0x32429880c2808b 0x161c1f680c38722 0x1b0c13f86a5008a))) (q (q (w 0x2f40104045833a 0x54410982d30caa 0x20c45a683ef07ce 0x7342b682f70986) (w 0x20c074800700e6 0x9fc08f85fd08f2 0x6743618045133e 0x1d7205ec277003a)) (q (w 0xb3416389650cea 0xf9c0a8860f0cfe 0x130c4188b7507de 0x42b683b305ee) (w 0x3a40038073039a 0x47c2fe80bd0106 0x11423c899f04fe 0x674361801d04ee))))))))) (q (q (q (q (q (q (q (q (w 0x1c3426e83d0817b 0x9dc02285fd017a 0x130c3e6401d803a 0x1bf400388a9009a) (w 0x174c00e85f50d46 0x1aa400086f30bfa 0x1a8c0be8006808b 0x17f42e9801d0bea)) (q (w 0x7dc022c6a9008a 0x26aa026c6a90bfa 0x153c2b5802702d6 0x23a42fe85d31396) (w 0xb5c35482e3009a 0x1ac40cc804505ba 0x137424881570322 0x7413e85fd0abe))) (q (q (w 0x65435840bd8d52 0x1aa42fe82030b8e 0x11402686a50016 0x65a022c0bd0d46) (w 0x1b0a026c56701e2 0x11635480450422 0x6aa054c4390151 0x159c0ed40bd8876)) (q (w 0x37e06f814882a3 0x18020a4c5650891 0x1bc040416b86b6 0x49e1e281268103) (w 0x14aa0bec55f0f8d 0x71c035407580ea 0x28615780a080d7 0x1662002c1450009)))) (q (q (q (w 0xcc4178419185a2 0x2460058090832b 0x2720cbc515134d 0x114003409d8a2a) (w 0xaf44cd816c808b 0x4f40268ad50d62 0x9ec13c8045023e 0x13616e82e305ae)) (q (w 0x400386bf0d4a 0x17f425a86c108f2 0x92c0818b4c827b 0x741e18a668207) (w 0x4f40ccc56304f6 0x1afc0268006827b 0x1340cc86a4809b 0x15a40eb404d88f2))) (q (q (w 0x4f609e827904fa 0x409e804d0d81 0x12240dd8156809b 0x13ec1dd413d891e) (w 0x20840e187588333 0x88c2108a9a833b 0x2c5c1fa8539135e 0x247c0b181d1167a)) (q (w 0x6ae10284930552 0xb920ddc42f0d85 0x1b0c19281c7939e 0x191418d86bb085e) (w 0x1a7437c858f09a2 0x207c01882f1032a 0x51c0b986b10ada 0x4022801d023e))))) (q (q (q (q (w 0x1af41e186bf040a 0x134110813c82e7 0x17f40b986a30ac6 0x5ce35e827d003a) (w 0x824015828d01a1 0x1d843aa821f0a86 0x2cf20e6c381028e 0x1b0435f81ab0846)) (q (w 0x742b1813d096a 0x11400085fd04fa 0x4f600e81bb02e6 0x1afa0ddc01d085d) (w 0x409e86a30df2 0x9d40e9817483af 0x17342b287c30966 0x9f42fe86b10e0a))) (q (q (w 0x5d617182d704f2 0x2004268832508a1 0x163c0f58af683a7 0x2ac40c881d31072) (w 0xc9c49041d392ca 0x5d42e685650a0a 0x75c36081d30d62 0x1b0c0e6869d0496)) (q (w 0x17f4022811f0376 0x1a8c0a38173073e 0x47e0038001027a 0x1cc25a8a091061) (w 0x13409b808301d2 0x17f41f6800b0d7a 0x47c3528045003a 0x14a417340738d46)))) (q (q (q (w 0x175c2468a7709be 0x4e407484b50576 0x1af402683c5026e 0x1a8c03986c30016) (w 0x1a9413e801d0bfa 0xa1c057401d823e 0x1c0a386a5008a 0x289200ec11f003a)) (q (w 0xfb42058851042e 0x740004045850e 0x175c21d82d8803b 0x158c248404d8782) (w 0xe7c04a88da80e7 0xe7c01f83d88107 0x51c48c840a812b 0x1564029819a815f))) (q (q (w 0x159c22685110252 0xcc0ab40e981e2 0x151423c86808067 0xc0401a8369053a) (w 0x92408e89470c82 0x1ce5628072806b 0x7208fc4c50329 0xe52075c0ef01d6)) (q (w 0x2542077c4130526 0x247c276854112fe 0x23ba09bc16303a2 0x14c09441398896) (w 0x17dc3f94053876e 0x2a1209ec2a905da 0x2ee412a82490b92 0x15120abc2050ada)))))) (q (q (q (q (q (w 0x55c18d8683025e 0x164063878b063a 0x17c102881f07ee 0xf643c6856d0e8e) (w 0x1c23c8001073e 0xa2c24340598016 0x1e1418c85e7029a 0x18d432283f700b2)) (q (w 0x207c2b6805f0c82 0xe7c1ec878d0e8e 0x261c5618706818f 0x31c350814712c6) (w 0x207c2b6805f0b22 0xf643c680590f0a 0xb92063c747073e 0x15b426884c51586))) (q (q (w 0x20abc31b0d76 0x16442f780c7124a 0x207c02c878502ae 0xfdc2b6805f040a) (w 0x1d1c1cf83d90f1a 0x1f240a6897c818f 0x12fc29f83af031e 0x190406384c10852)) (q (w 0x81440f80590f0a 0x1e343a3856d00be 0x2a1202cc39f07b2 0x92421485c9008e) (w 0x81402c8bb904aa 0xf643c687470ada 0x252a02cc007073e 0x2024070800f0796)))) (q (q (q (w 0x12443a389af10be 0xb1416186d7027e 0x1f3c034833902fe 0x158c00084770306) (w 0x149426184c50f0a 0x1e340db878b0a42 0x1643c7839f07b2 0x7240e28253000e)) (q (w 0x17e0058769039e 0x72402f88e70f0d 0x72c416405f839e 0x1d1a063c1e513fe) (w 0x4003805f1326 0xb401587ea80bf 0x67c5ba82248057 0x24fc0ce414d898a))) (q (q (w 0x5ce097813082af 0xe7c1ec878d0386 0x5d610289250016 0x1fac3ac82490009) (w 0x17c0718175000b 0x1c1cf83d90f1a 0x1e3c0db878b0002 0x5cc3c6417580b2)) (q (w 0x676005839f07b2 0x24940ce814501a1 0x1e320cec00b040a 0x2c1cf83d902d2) (w 0xdcc1d683110262 0x1e34005819d04de 0x59a098c39f07b2 0x924137837300c6))))) (q (q (q (q (w 0x1fac3ac800502ee 0xfd40ba885f0262 0x1c02f82050002 0xe7c1ec878d092a) (w 0x1643c781b70f16 0x4c6124890c80c7 0x5d61d683110755 0x55a031c0630e8d)) (q (w 0x81458b892507ea 0x2c02f80590e8e 0x1e340318787000e 0x1d1a02cc39f07b2) (w 0x1e1c0038059126e 0x29d202cc00100c6 0x16d43ec87e90bb2 0x17e2b684731142))) (q (q (w 0x18e269814b0905 0x23920a5c91507b1 0x159c4064157863e 0xaa45458738833b) (w 0x5f60be87fe833f 0x1e840dbc945162d 0x1c1c080bb02fa 0x72601f87428377)) (q (w 0x5460a881270ab9 0x49c2ae8269017d 0x5c00e40bf80ae 0x72009c0130036) (w 0x4600c8011002a 0x11a41a883f90025 0x561e38b0b0c26 0x5e09d843f0025)))) (q (q (q (w 0x10dc458811b0025 0x5430980168033 0x15344ee4015878e 0x6e03c84bc802f) (w 0x8202cc0590eed 0x2bfa08dc0cb0712 0x3f436741278352 0x1c3c223801281fb)) (q (w 0xfb413f80c28353 0x72e04680128187 0x20720e6c26901d1 0x4a0e7c02b0ff6) (w 0x6a2007c447001e 0xd7a0e9c07b04d2 0x2cc25e81bf05fa 0x257c3a440b380f2))) (q (q (w 0x1ea20dfc3ed106e 0x14343ed41d7922a 0x76e2e581490abe 0x7ae126862d0cad) (w 0x3841508aab0b7d 0x2c5c49b873904a6 0xab43c942038ace 0x2c48a80e68413)) (q (w 0x97c074420b8002 0x4da074c98f0b52 0xee41db85590542 0x73c3fc41378ace) (w 0x2c107c9370412 0x166c3bd83ed155a 0x400580e9039a 0x73409a40e98416))))))) (q (q (q (q (q (q (w 0x10ca074c0e90016 0x542074c0e9039a 0x4da02bc0570b9e 0x3a209bc93701c2) (w 0x15e074802300ae 0x1d240a4800d105d 0x402b81db0b96 0x740aa808081d3)) (q (w 0x4a404580890346 0x97c07a80f104d6 0x6fc06180710d9e 0x15943a380110b52) (w 0x4074875100ae 0x24fc0f2817e8103 0x9c404041498bf2 0x2063a380e90ea2))) (q (q (w 0x3a628682db0935 0xce403082a70595 0x1e9c345810482a3 0x1c436f81d31246) (w 0x1d643b080c90f2e 0x3c410280010022 0x11dc45b41bf81ea 0x5e43cb8941108e)) (q (w 0x5643f586a102ee 0x73641480471236 0x6fa0e9c127127d 0x8d40e681d304d6) (w 0x16a448a80f1068e 0x41cf80570aca 0x15c449441bf8102 0x79410a41cd8492)))) (q (q (q (w 0x20a442f82250ff2 0x2ab40e681db8de2 0x16a40df83f507da 0x2045dd8205073e) (w 0xafc32040818002 0xf20dfcaad0bc2 0x7414b806f02aa 0x22c04481a305b6)) (q (w 0x91408587850dae 0x9ac09480f50352 0x52c3c6826901e2 0x15c2b280110102) (w 0x1b2201ec44d0002 0x75a040c0af0192 0x7143e740af807a 0x20a442f82250ff2))) (q (q (w 0x2eec0e68a970de2 0x16a4556874f040a 0x2bc1f6839f0002 0x2fa01ec03d0f16) (w 0xf402b80af8b9e 0x400580e7007b 0x2eec1fa81da80af 0x2ab43a281cd040a)) (q (w 0x16a402b859b07da 0x4005803d0eee 0xf435b803d0046 0x1840c04023800e) (w 0x15e0f0892c807b 0x29ba05fc0e1001d 0x8c3a1410b9726 0x70c0bc885e8297))))) (q (q (q (q (w 0x163c03b87591042 0xd1c4a0852709da 0x55403780b28353 0x3d43d381a3003a) (w 0x4a4044808b04d6 0x1c436980f104d2 0x16a44e985670022 0x2ce00080230ee2)) (q (w 0x20a41ce80b70461 0x1dac469814d15c6 0xd1c0e782350166 0x1da42d48007040a) (w 0x8c3b889150ee6 0x1db2059c14b0002 0x10e41e28137015e 0x52c00080230166))) (q (q (w 0x2e5c1d140af800e 0x20a059c0c7098a 0x52c3b985cb033e 0x2bc01187670002) (w 0x277c20e86548107 0x11dc0d481ff08b6 0x275c293876b0996 0x8d40978205124a)) (q (w 0x1207ac76d068e 0x4de102892501a2 0x26bc0e981771041 0x159407a81370b92) (w 0x73c0d582350eda 0x52c04185a9068e 0x1dc405787670ed2 0x20e00380010046)))) (q (q (q (w 0x110425780fb11dd 0x204c1a586d304d2 0x13b429283351496 0x20c2e78269146e) (w 0x15a011c0230ee2 0x8e04180230b9e 0xfb442882f30b2d 0x4d4008819c80af)) (q (w 0x20e01185150016 0x2ab45dd80410ff1 0xfd4378885f0306 0x2eec10281cd155a) (w 0x48c018404187da 0x1a9c35785e50c62 0x15c427853d0ae2 0x54a02bc3ed0b2a))) (q (q (w 0x8cc2fc817f03d6 0xc4112405780ae 0x165c29e857108fe 0x2be1f6859510a2) (w 0x7e1f6801f020d 0x2de10680b70459 0x2dc1268a5b019d 0x8cc2fc817f003e)) (q (w 0x42c0208057015e 0x4ac230401f87da 0x199431282c500d2 0x6bc0c2804184ba) (w 0x62c1f688510b2e 0x1043dc4057830e 0x15c0d681b1030a 0x7c0c3818b07da)))))) (q (q (q (q (q (w 0x164c1f8860c803f 0x2ab437840418b2a 0x15e1f68829039a 0x1d22057c20507e9) (w 0x89205bc74b0dce 0x2eec0e68057038a 0x80a067c3ed12e2 0x16a42e6800713a6)) (q (w 0x3d601180830002 0x1d0c07a819f0ecd 0x401185cd0eda 0x4411c40838106) (w 0x1f44011c0230106 0x3d657481e28107 0x41e0c589b716e9 0x26da06ec0dd0039))) (q (q (w 0x1d62085c831151a 0x2c2091c7eb0c76 0x2712058ca590396 0x114085414b8ba6) (w 0x42e20f84250ada 0x2ae3a880ab0d9d 0x1d643f581ad04a1 0x16e20a9c65b0236)) (q (w 0x55609182570446 0xa0414383870ca9 0x8145418021154e 0xe4401585de8043) (w 0x11c1e985030c12 0x5520bfcaad040a 0x55622b83ed1772 0x6163a8898502f9)))) (q (q (q (w 0xb4c1c5811b071d 0xba41528067102e 0xa6c48782c7059a 0x20c3a9418784fe) (w 0x122401d8186833b 0xf941eb403b8916 0x15d44d9823d083e 0xa2426d8909102e)) (q (w 0x12840bd82cd0502 0x130c01d84711426 0x7a44a0881916f6 0xd1c23c820909de) (w 0x1d3c2af80010e96 0xee3a8819d096e 0x15b41a3808704cd 0x20c4192874f010f))) (q (q (w 0xec0bdc3ed039a 0xee00080b7033a 0x11840b788fb00b5 0x112c47783e304a6) (w 0x3f405580f10612 0xec24a839f0d9e 0x2742c38347033a 0x1d4201dc001068e)) (q (w 0x1d3c0ce803b02f6 0x14e417b86e28077 0x1b2441a840b0236 0xd1c3a48843028e) (w 0x2ae000803b033a 0x243c3aa81b10199 0xa1c2058987090e 0x2ac3ca8045028e))))) (q (q (q (q (w 0xee01d819d0002 0x55c4ad83210335 0x153c2ac856b04a6 0x1ffc2cf8275001a) (w 0x261405d84dd0abe 0x3600885150ea2 0x5b4120853f0331 0x15b41f682bd0216)) (q (w 0x1d2c05b86e7001a 0x2643a4400d8a2a 0x14543a88185130a 0x3c400b82c08157) (w 0x1d24261841b0126 0x11441882bd0186 0x15a4055858707da 0x14540008453001a))) (q (q (w 0x35a006c19d0076 0x155c29881bd0066 0x5e2af85a5023a 0x602019c1470815) (w 0x1d5201dc06102ca 0xa1c364815d00fe 0x2422022c3e507da 0x211c4a085270626)) (q (w 0x49c466817902ee 0x8d43ac87eb0246 0x24ac371407f868e 0xe2408d80171092) (w 0xf8c3cc807f0192 0x1eb41a383eb07ca 0x13240a440ab87da 0x1a8439688d30a06)))) (q (q (q (w 0x1eac0558147050e 0x40068083073e 0x11c40b86548157 0x15d412a8995162e) (w 0x2eec102812302aa 0x266c1f583e507da 0x1abc5b086e2816f 0xfb41a3884902a6)) (q (w 0x112c09440c387d6 0x22c07889ed0aba 0x1b74066c8270936 0x95433480c30f52) (w 0x324281838904a6 0xfb41f1839f016e 0xbdc53d40c38022 0x1cb428185390992))) (q (q (w 0xa1c3508045106a 0x41cf80ab0186 0x2ae1f583e5001a 0x263404c87ff0f31) (w 0xf2061c5150f5a 0x1b8c0a085eb02c2 0xf61f583e514f6 0x4ac03080550c45)) (q (w 0xf419b89f5059a 0x32c28183890cd2 0x30c5dd8045016e 0xf8c1f680ab0a2a) (w 0x340008083073e 0x289c140807e807b 0xd1c22d80330722 0x4a447781b2808b)))))))) (q (q (q (q (q (w 0x324281825301e2 0x1b841cf87ad008a 0x106c0198799013a 0x20c3d5834708b6) (w 0x89402b40558022 0x8d402a82bf015e 0x20c5dd87ab068e 0x1eb44c681ba80ab)) (q (w 0x15a030c0110a2a 0x18405780cf003e 0xe7c3cc80550a2a 0x7e0198bbb0106) (w 0x16c455f820f02dd 0xcc55680450a06 0xd1c22d841f064a 0x20c415f8086808b))) (q (q (w 0x2332022c325008a 0x1d64091892702c2 0x16bc01082d280ab 0xc9422d841f0b62) (w 0x15e00880cc8043 0x3c402b81390a19 0x1b7424b802080af 0x140c129805714a6)) (q (w 0x2ab43d480550192 0x7c022899b064a 0x12442f4057873e 0x24c0df823100c3) (w 0x21e3e9881f057a 0x2eec1cf804500ae 0x7c4cd8033155a 0x9c0c686d8808b)))) (q (q (q (w 0x15e00885d30296 0x19a41a482810041 0x43c49180b08043 0x29405840938226) (w 0x4840928445022e 0x24e10080f10126 0x116c009841b107d 0x24c19a835506b6)) (q (w 0x8402b86df01e2 0x154064850304a6 0xc940198aad073e 0x2eec043801f1336) (w 0x7c4cd8033155a 0x401e80450a2a 0x444197400d801a 0x209c09980270026))) (q (q (w 0x193c10e401f8022 0xa4417b40218436 0x1ab40a289b70ce2 0x9240f9869d0ec2) (w 0x15b40c5820716ea 0x1982013c3e707de 0xd6400940338896 0xb4148403d86a6)) (q (w 0xf142eb8018805b 0x116008804f0033 0x4a027c8690039 0x190202ac4130802) (w 0x148a02bc2490496 0x443d340878022 0x296008827a8127 0x7da055c0110935))))) (q (q (q (q (w 0x4407b40b18022 0x30e0088462816f 0xed205dc0110175 0x440fd40cd8022) (w 0x34e00880d2819f 0x2c8a008c01101d1 0x13b403b40d783de 0x57c035818280ef)) (q (w 0x3a6129805280d7 0x23f40da40f78876 0x2aa07ec41f139e 0x1bc052410b87be) (w 0x49c4b3406d80da 0x142402a80cc814b 0x35406e40cd92ba 0x2ae20a80aa81ab))) (q (q (w 0xd8a06ec189072d 0x2bc433d410f807a 0x131432283ef07ce 0x45e2b68249047e) (w 0x16ca08dc0fd11a9 0x1dd2090c4f5084a 0x343b84125801a 0x7945b685f2824f)) (q (w 0x1a74262802c8293 0x19d432283a3029e 0x107c21183ed0cde 0x283423089d1139e) (w 0xb62b68347159a 0xafa0a5c8db0f3d 0x20820a7c13105aa 0x5d41d6860302d2)))) (q (q (w 0x8d409b812f01c6 0xd1c1598205039e 0x5561f383ce82a7 0x188434684cb0c85) (w 0x7b20abc61f0d3e 0x19b40ab82cf0546 0x3143c041578c42 0x5760e48772818b)) (q (w 0x129201fc03f0ea5 0x29ea0afc2ad02ca 0x1f041e9836d02a2 0x182c34081b90a8a) (w 0x1d643f5813100ae 0x266c102856d1106 0x5865dd824503be 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,40),(2,309511305987302251089151295506),(3,52),(4,8449622214436684710036),(5,712789),(6,968390474627457077),(7,1148530067917422737),(8,626470203692648479061800173664),(9,14631420108),(10,140753663434965),(11,9335115476717939622036),(12,16175079639),(13,932341891499958408),(14,9798992004),(15,1139543211305844886),(16,4575076286196907098132),(17,2089172),(18,21104029974474172029588672571012210732),(19,2576175538527085525350891032846377),(21,37936842579973),(22,21104030014091276007066705870251720736),(23,120960775798917),(24,247725470450524196),(25,1031446924644491461),(26,20098056283734668290741869957857235922899870007340),(27,123709421158486),(28,1013427571486539836),(29,56627600588807),(30,123709689569425),(31,139654957113470),(32,2535603291679657116643798167175212),(33,56630687481875),(34,127008694304983),(35,34088551882759),(37,28412966872745219692077060),(38,132506252402901),(39,120960574341252),(40,16980287575),(41,8486502191785355755670),(42,14832804046),(43,1783494176009527342),(44,15034138720),(45,405366852517371920),(47,314474552710833739215743172652),(48,319785813670150151),(49,563005485335617581),(53,572013780679335944),(54,116008275812489),(56,1108011409998159889),(57,71335072956957909446852756),(58,8154420244067006873733),(59,609136323132918104944250527752),(62,68726725288027),(63,20605326094568736297724862290578448404),(64,630559478873759785),(65,2089175),(66,314455812589526081664652034054),(67,1564844),(71,14905541237433698803765),(72,4686036006805437079607),(73,12483698833),(74,139094664077367),(75,2271877492634384626566694634569744),(76,9445872431976057053225),(77,53332018831430),(78,1031386442443857937),(79,69827377618952),(80,572025879065714767),(81,68727664648261),(82,4575301481022420893742),(83,1139543212379906260),(84,1148541615004549206),(85,1139527815391248529),(86,114358941220999),(87,562980193548214313),(88,16980517077),(89,2535603291981925487562397982302249),(91,1040453574210543748),(92,1031445275444158597),(93,139104396026033),(94,122609976574048),(95,1148530067917381655),(96,314474553079705566995408035849),(97,120958158512268),(98,123709420437590),(99,4612194980714175127593),(102,140203907522708),(103,122057670140046),(104,378313914779222020),(105,13758537862),(106,14295408774),(107,4685981958111477702673),(108,73753330465089728425566225),(110,73752592536779443186270356),(111,981903480318443653),(115,9408979005951112028201),(116,8486502191785355427903),(117,1237124),(118,139103523487844),(119,1031443076219510932),(121,118761685901510),(122,20771134768315858466097421907279626286),(123,8486515702584237539391),(124,314474552969038610054706028588),(126,1010281480482142292326591766623),(128,4686035973815725793318),(129,4686035973815725793288),(131,309518863434048459936100737077),(133,42207532670680598766343005982002651272),(134,73753182904656193364574342),(135,8855450585157538005196),(138,53332153065480),(139,2576175538829464572208891725987884),(141,123325376035417760293773409),(143,65289853135177458309832745),(144,572024230469443663),(145,4575053769298483200020),(146,9371914379921025933365),(147,8855405545856218964021),(150,563005484463267876),(151,309519165185860998826551582761),(152,68723436593172),(153,16980517069),(154,140202094755926),(155,2535516627412766051632631347560452),(156,968387732090044561),(157,1153045214363582677),(158,4686036001306335174700),(161,139102516289669),(164,4686022496002326732808),(165,126458199507046),(166,38085775512841533849509934),(167,7969952814323684827189),(168,62127708905479),(169,2555893129225665282809003042578473),(170,563012082338586711),(171,393387354037119481925294734447443802980393),(174,123709286219860),(175,60480052076551),(176,21104030014091275601269862546014543892),(179,11419241672601058750221562253872293520290963857445),(181,132504909652104),(184,27204041017110589860069415),(185,2535581003922767081488068093747236),(190,9445872508951670333652),(191,3394588265863916740661),(196,117112150016204),(199,1787976884513071108),(200,314474553042879636692636508204),(201,220455974060076),(202,65289853135174709530763305),(203,1099004210743418897),(208,1010196855121254340687550840876),(210,14647129172425581174790),(211,7047043592457938182165),(219,9445525655902247886889),(223,309512818251381413798393987076),(224,4612140924325513830441),(225,378322711207911430),(227,8215282099975579702837564225994828),(230,563003285439995957),(231,508960087898234885),(232,495452588557656105),(233,4649088457317393342510),(234,25389729855899471699959829),(236,8191282194922742087814),(238,53332153065504),(239,68727060734029),(243,563017029201076269),(248,16980295734),(250,69825901371471),(252,8214690364031415881901383115702304),(254,139103053660244),(260,508963389251592199),(274,567488191557648428),(279,563017031214538760),(282,4169324478868675223593),(285,4686036006804833083445),(295,1252047976952668166),(301,21103786592985056144139077716493352964),(303,12818825270),(305,563017030140936269),(311,51682885427219),(322,1040450275608510599),(327,4686036006804967399511),(330,2576143351783574328584661903982636),(341,508963389251969103),(348,314474552489441285133971152949),(349,1085494519158989007),(351,68725651234869),(364,1153045214564909269),(365,123155302629472),(367,309510702373046261654355296300),(368,69827377602630),(370,110621398517234025747955790),(377,13429734148748914237484),(397,224854020571180),(398,69826572378191),(417,1837518131426869265),(422,549493036447866899),(423,2576175538526901021878057980731412),(437,121504558719084),(442,14757823148216879308818),(461,963850594338021462),(462,34088551882774),(492,139103255052384),(494,117111746887825),(496,17114554581),(506,562979093835259945),(511,314474250257954852979207479337),(535,15101239492),(542,38388006882153158119112748),(559,37782510954677715259981856),(570,990909025741750385),(585,56630687752199),(595,158332426133513),(599,131956496638158),(605,2576175537620022162703652063920172),(607,69827377619015),(633,53332421566486),(641,3173222820734921252885),(646,139104328851662),(662,563001636575420442),(665,1098998720098902164),(708,68917036291753589344641032),(717,138552828133500),(718,108311090176097),(723,139652339761278),(725,1099002018633785491),(740,47832917008403),(749,213856219611140),(752,218254266122244),(754,213858904293420),(755,222652312633348),(757,224851335888900),(759,37782363340203724858834988),(769,4648854256392002174998),(773,3252503),(774,33853944789819433645621292),(775,3320765255823988736044),(781,3318043),(782,123314012683421475182051360),(786,3318049),(787,3350817),(798,216057927548972),(800,217707194990636),(801,216060075294796),(802,222105241501740),(804,4132331908230449299472),(805,65287454743161263509250057),(806,378315014492176388),(808,53331011706888),(810,302088200883787143912926838834),(820,53330877685777),(823,3252549),(829,222657145061452),(830,14647120165776485146642),(832,218259904036963),(833,224307217989731),(846,68723436593188),(848,454893802491289620),(883,463926292661051433),(888,17531453724441157293981700),(892,463926290647785513),(899,3468379745205874638852),(913,74357424381469331744276628),(946,4612194980714644938793),(951,1013430876934627473),(984,436896998114320454),(986,69827377741886),(987,15053106167432971141196),(1002,10134519894),(1010,140202833838296),(1012,69827377872990),(1013,30240126828564),(1017,69827377872958),(1020,387322213545590788),(1033,1153061707440652496),(1036,62129789829217),(1040,32989040255012),(1042,572010484829143110),(1043,16980336855),(1044,34088551882790),(1048,69827377856604),(1052,33854018585804027250196524),(1055,122060489080982),(1059,62128917102600),(1067,8302025743848468627606),(1071,30240126844950),(1076,14765695123),(1077,936845491127328910),(1088,572019281996005414),(1089,563017031214342189),(1092,3099323250600973582342),(1093,9002984003701568995476),(1097,572024230469492830),(1103,33539064520726),(1116,563012082606833700),(1119,62126970707985),(1129,454896551404675113),(1143,999912929481638033),(1144,29017724939481407440912404),(1149,69825498669118),(1152,5152341178370925285346085134778534),(1153,16980386007),(1161,13355221000),(1165,25995041347460474903633926),(1166,1153045214564909261),(1170,391843407506776071),(1179,463901001746030614),(1184,62129789739056),(1187,990910679573217428),(1188,110621398472192531379150926),(1189,1031444175731146949),(1202,572025878663061551),(1211,69825095983126),(1221,4685981958111276490793),(1223,14363033654),(1226,572024229395554336),(1229,571987392802971689),(1234,22542538678277),(1238,972895723387936791),(1239,47832447107091),(1255,1824027674583752780),(1266,14698053772),(1270,120960037585041),(1271,792713258406576263),(1286,62128917299232),(1291,62128917299292),(1296,9003002018649968648388),(1301,549493036112338997),(1303,441397847553171511),(1310,9076770979996205965462),(1311,9002984002601856114836),(1314,9076838537839242788999),(1315,16980304085),(1316,572025879736934462),(1320,1153061706366836926),(1330,1108005919353659542),(1341,38386715538020300621275180),(1347,118757189099655),(1350,563017029805056045),(1353,140754468831459),(1359,563012082607030308),(1366,50583239565331),(1368,572025879535558743),(1377,38386900045993434027507756),(1382,68725986926624),(1384,1134986279256858705),(1414,572025878663061566),(1419,463904850171043881),(1446,69827377856572),(1454,572024229798355023),(1457,69825901322327),(1466,68726724976693),(1481,26391030702085),(1500,69825297080375),(1501,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1fac098812f02cd 0x4be4cd831d015e 0xdcc07189770ca9 0x2084265814504b6) (w 0x5962b68205169a 0x5920b3c21702e5 0xc7409781670eca 0x524561843c825f)) (q (w 0x15b444180c1045e 0x4d609a87828183 0x1dd43c7800d0f05 0x20c3c041498046) (w 0x343b641658f5a 0x5a6006877282cf 0x3e2073c0e70f05 0x265417284ff083e))) (q (q (w 0x252207cc56d159a 0x5b633e837505a2 0x1d420b7c00d0e85 0xa0c0e3417383e2) (w 0x15b432882cd097e 0x75411541758692 0x5ee10282550d3a 0x18a0c0c4f90341)) (q (w 0x79c412406388e6 0x1a40ba41858ada 0x188435980f90256 0x1a744cd863d0c8a) (w 0x9c15f4175828e 0x45431084a6804f 0x9c22f88390c7a 0x2c4b284231562)))) (q (q (q (w 0x25940138644822b 0x1ac30741878016 0xb8404b810700d2 0x51c34e805e80d7) (w 0xb8433d818700d6 0xaa40058b630142 0x614034809680bf 0xb8402f80630206)) (q (w 0xaa40058b630142 0x18e062877680bf 0x1e3a035c15d0ed1 0x5940318083007e) (w 0x1e640418778807f 0x2c028815c812f 0x1eda031c3d900c6 0x31630e80a187de))) (q (q (w 0x220c3b280c7022d 0x130c03941038ada 0x1a745ba83e3027e 0x14f44414073857e) (w 0xcf414a411787ea 0x116c3f4852d0256 0x187c32289cf08ba 0x26b40e8413f8bca)) (q (w 0x520aec98b126e 0x240c3a840158bae 0x8640e1821a82cb 0x1b5406d80aa830f) (w 0x81407281868157 0x864014804a81cb 0xb32014c2050436 0x2222025c34900ca))))) (q (q (q (q (w 0x10e24980e50086 0x261bb80db0011 0x196277815d0001 0x43cf86f90f2d) (w 0x116c0568ad082bb 0xf8c18282fb01aa 0x1e3400983931116 0x10ec22584450066)) (q (w 0x158c12980530836 0x43cf815d162e 0xce058837701e2 0x1e7c3c680f7162d) (w 0x2b6078800102d2 0x35658b8253003d 0x401980ad01e2 0x5760b3878681ef))) (q (q (w 0xcc056890301ee 0xf140b4878c8067 0x3540b340ad8786 0x1e1a07bc0f10002) (w 0xf0c05680f701aa 0x40788033078a 0x20c4174860c8067 0x112c22280a10026)) (q (w 0x94c12a80530636 0x2bc58b86f916ba 0x3c42b680011336 0x3de334812a81ab) (w 0x1acc44580f904fe 0x191431e85470c4a 0x35406d80270e46 0x3c4000899b015e)))) (q (q (q (w 0xdaa0b4c3770702 0xba42b183930c1a 0x111405e87851296 0x954029843b0896) (w 0x2bc58b86f904a6 0xddc07880011336 0x1343c3418b82d2 0x5a628a81690316)) (q (w 0x6020c6c0d502cd 0x2f43f4876905d2 0x14c18d841b0876 0x2c5c37c825304aa) (w 0x3c4000899b015e 0x60400c87868303 0x5a628a8169031a 0x183417980f71599))) (q (q (w 0x189435380a11062 0x1be432285e50636 0x59c00681f5004e 0x3de000899b015e) (w 0x425f84f903a1 0x69410b803a831b 0x1040c685ef069e 0x1b9c58b82550c82)) (q (w 0xf0c07b87690f0e 0x266c2b68169078a 0x401980af0a2a 0x158c06d888a8067) (w 0x112c22281491296 0xee1cf80530876 0xec1e283c30291 0x1be40708253012e)))))) (q (q (q (q (q (w 0xee3d08937162e 0x4041839f0066 0x10441498a208067 0x11143c58013024e) (w 0x14c2af89030896 0x19412987950f52 0x3c40008b170df2 0x1e1c52381668083)) (q (w 0xcc020879f1206 0x3540c581808083 0x16743c3406580ca 0x36c00481051116) (w 0x408f87910ac6 0x5840d380528013 0x59c3b687870876 0x3c4032879d0012))) (q (q (w 0xcc000839f0082 0x22405a810c8013 0x157c09484c308e2 0x206425086d30ff2) (w 0x8240e7876b0836 0x3444084ef01ae 0x24dc078839f024e 0x2c5c12981630df2)) (q (w 0x22400840418002 0x4a436b88ef0116 0x22042af841b032e 0x94c020878b0f0a) (w 0x40b18b170df2 0x2b407883c3078a 0xf0c1e2815c8023 0x3dc07e88928083)))) (q (q (q (w 0x2bc18d856d011e 0x44cd8b1704aa 0x13bc0af81a480a7 0x14c3b4878b0bde) (w 0x954057818d0c82 0xf0c0208b170022 0x12dc4cd8009078a 0xe7c01d80010066)) (q (w 0x1d1a004c0010106 0x5ba008c16f0032 0x5943a88747148e 0x244c07940338012) (w 0x28fc445801304fe 0x1c8c02e85470a66 0xddc07880db020a 0x10ec0748a488077))) (q (q (w 0x5bc00887470e9e 0x20c3a980330076 0xce07880090e96 0xf141e1816f0e8d) (w 0x3ca004c0090066 0x1540274033856a 0x299451e803b81be 0xddc142856901e2)) (q (w 0x5a020c3c30012 0x234c064876b09ca 0x106c5dc80a50246 0x266c0fe802f016e) (w 0x4cc09383470002 0x3c453280330026 0x242b48083024a 0x13e020800d0ee6))))) (q (q (q (q (w 0x138c0ac8a930965 0x21c15a85071052 0x209c00f801304a6 0x15a409385d30266) (w 0x7e02080f10012 0x3fc06980c313dd 0x1394369801700f6 0x209c009800100e2)) (q (w 0x11c326405383fa 0x1a840528255113e 0x156000899b11a6 0x20a443581591201) (w 0x94c1328087019e 0x1b4c2258139011a 0x1dac23b807100a6 0x3c4004856900aa))) (q (q (w 0xd1c28a804f024a 0x343b9801f039e 0x7e00080830082 0xc33480a30521) (w 0x151407c816d0256 0x19bc34086250d66 0x1904322863d0326 0x12541cf802702ea)) (q (w 0x344cd82050012 0x49400f856d015e 0xe00080830082 0x189c31e80a1057d) (w 0x274016812b0c42 0x40c1a381210ed6 0x7c057856d0006 0x20c092800d1336)))) (q (q (q (w 0x10400484950002 0x1e3400c87a88007 0x1e2c0538784801b 0x174c04c401f9206) (w 0x240c00f878b009f 0xc02080090002 0x104001806b001a 0x7e2578044801b)) (q (w 0x2b43c680458066 0x3428a80030012 0x5c0f7858880a7 0x27b402e83070dae) (w 0x48c0648105023a 0xbc05b841b1772 0x10401f899b0a1a 0x3428a839f0002))) (q (q (w 0x4c00180531206 0x15a40788a650066 0x24c4f7402f8012 0x15fc03d80ff05b6) (w 0x13942d286d7002e 0x240c000855f00e2 0x5e28a850d0026 0x20445f807b0dad)) (q (w 0x4c00b8785050e 0x6a00bc9030002 0x2340368087019e 0xa1c3c2401b91de) (w 0x6c36b8197117e 0x112c1df854d06fe 0x44138017056a 0x10403580090ad2))))))) (q (q (q (q (q (q (w 0x14c481800d01e2 0x29ea006c02f0006 0x1a040a88a2b06da 0x95404786410bce) (w 0x643b840178196 0xc5c47840198ed2 0x6e3da87f30a06 0x174034816b0dad)) (q (w 0xb7c0a3812c805f 0xc6c017809f0342 0xe7c174801b04aa 0x1e3c4cd878b015e) (w 0x4a017c0010106 0x3c42b48a650066 0x76403c89e4807f 0x20fc522808705b6))) (q (q (w 0x15a4009837d0226 0x234a029c0bd01e2 0xaec3c28147025a 0x643c5802f00a6) (w 0x3400480410006 0x175c00f40198002 0x10ec019803f123a 0x660048019078a)) (q (w 0x1da400fc3c50089 0x5c00d402f8a2a 0x8ec5dd81df02c2 0xe7c3c7899b0ada) (w 0x2bc00c802f092a 0x240208003001a 0x145400f80830002 0x42001c0090032)))) (q (q (q (w 0xea006c003009a 0xddc5328033050a 0x242b4816f0786 0x112008c0f10006) (w 0x443a383c5001a 0xe6a001c0090006 0x14420a86d510d2 0xffc00040098006)) (q (w 0x1e04058877e801b 0x460018381001a 0x9940a187d50215 0x2ac36a80090126) (w 0x3b408c80d90222 0x114c02a80db082a 0xd1c28a85610b52 0x343c08011039e))) (q (q (w 0x2600080030702 0x243d680cd0f51 0xe94423401181b6 0x1a843418179145e) (w 0x172406885eb0fd6 0x29458b8829073a 0x73c102892503a6 0x5e0008347046a)) (q (w 0x11dc4a0856500ed 0x1e5c0bb81790296 0x234c410804310be 0x441a3801701ca) (w 0xc3c083810002 0xc0b980090f5a 0x4402880e68023 0xc0b980010012))))) (q (q (q (q (w 0x1b7c54384748013 0x10bc204827f117e 0x1ea400083c701b6 0xc0318059002a) (w 0x1014528810e8023 0x5413488130276 0x4200bc5cf0fca 0xbbc16640098012)) (q (w 0x28441884d705e6 0x2b340fc4011813e 0x1a9c00880690256 0x19142f2831b0c4a) (w 0xb2008c001004e 0xc6c312811b0256 0x5ec09840198c8a 0x4437c81748037))) (q (q (w 0x46000899b015e 0xd1c3bc809d0031 0x6c00881030242 0x2bc1c0899b0ada) (w 0x2fa008c0030002 0x66102860307ba 0x8141ce8047030d 0xa4c3ea800e803f)) (q (w 0x7c11280730532 0x158c0cb86d50032 0x1e0c06d80af0702 0x660018001026a) (w 0x180c023860b049d 0x234c350814d00ae 0xd1c11a80190ef2 0x443c1813504d2)))) (q (q (q (w 0x405782050006 0xebc25f82b88023 0x17844d2822709e6 0x6c1378641000a) (w 0x2bc4cd8b0d0846 0x660008205124a 0xac5c9804b0c91 0x180c071818f000a)) (q (w 0x2bc102824900ae 0xfbc08340278002 0x13cc1128421057e 0x9c072801f0052) (w 0x7e00c8001015e 0x4ac56681dd0189 0x71430f818300d2 0x20a40a285eb0bb6))) (q (q (w 0x7c0ad8031135e 0x7e0008205124a 0x51c4698031004d 0x6400f82050002) (w 0x40a983810022 0x461c080110032 0x2c5c070825310ad 0x251c01a8189126e)) (q (w 0x1de4077842f0812 0x543bf8039023e 0x2bc102899b0ada 0x36c0088059078e) (w 0xb6200fc0030002 0x47c3bc80ef0152 0x7c3c181350b9e 0x1641e3800101b6)))))) (q (q (q (q (q (w 0x192200fc0030022 0x2e4c04f82cd0686 0x4dc1b8802b00ce 0x1a041a68545000a) (w 0x81400d86410636 0x2bc09e856d1336 0x12ec07a40058002 0x65434e819109a2)) (q (w 0x4f4002814711a6 0xf1c05782050702 0x266c001801100b2 0x4ba00dc01f0002) (w 0x40578381027a 0x6e00f80110036 0xf1c00a80170f55 0x2400d801100b2))) (q (q (w 0x36c077401f8006 0xa64543801c804f 0x65c21785ab0dc2 0x43cc80db0ac6) (w 0x6c1e38017078e 0xf1c000801f023e 0x24001801100b2 0x2a341f381708023)) (q (w 0x17c08a81850202 0x98c4b2856d0002 0x443a280590846 0x54004856d0006) (w 0x33200ac0110e9e 0x543a9874f01b6 0x16c01640158022 0x108c147812104c6)))) (q (q (q (w 0x55408b856d12ca 0xaac32140178002 0xfbc095862102ae 0xd1c0008a17141a) (w 0x1d405c401b82aa 0x23407580cf00de 0xf840138013001e 0xf7407d800e8027)) (q (w 0x6c20d801301b6 0x1b3c00b875304be 0x43a48563032e 0x543a280090702) (w 0x3e008800300b2 0x2cc29f87b10c1d 0x1f424182830b1a 0x31c45c8a9f0d3a))) (q (q (w 0x3c0a38765098a 0x45c008874500b2 0x40018009002a 0xa4c3b780dc801f) (w 0xafc0a780c907c6 0x4e2b183c70262 0x173c409813b0079 0x1b3c00980c10ea6)) (q (w 0x47c3a48563032e 0x1d1400a800f078e 0xc1c080090022 0x6dc0a540098002) (w 0x42e980bb02fa 0x3b2007c0030b36 0x1d9c3bf800f009e 0xc2cd898f0002))))) (q (q (q (q (w 0x2c006400f8012 0x263c01185a7001e 0x3e001800900b2 0x124084809b027d) (w 0x1bc40df861b10be 0x2eec4cd8aad0c8a 0x1d9c3c183ed039a 0x16400780af0046)) (q (w 0x40018009131e 0x2c00c87748023 0x8c02c800f0022 0x3e0018009131e) (w 0x3c22980630b35 0x3a008c0030012 0x3e0018009006e 0x263c007800b0009))) (q (q (w 0xc00880230b4e 0x19c04f40058012 0x15b4000870705ca 0xa0c0e040138016) (w 0x18f435980131586 0x51c37c86a10d3a 0x2bc0078925000a 0x42d3899b0022)) (q (w 0x244c782050046 0xfac03f40058006 0x11c47d817f1236 0x164002898f0002) (w 0x2401187830ece 0x184423400f8006 0x504042864b0de2 0x29406480cb1042)))) (q (q (q (w 0xf2400782550042 0x1640028205068e 0x1e0c4cd87671776 0xc000898f0046) (w 0xd1c052400f8012 0x234c350850304aa 0x1d9c02c8005001e 0x263c01187831336)) (q (w 0x3e00080030012 0x1a0c26580251455 0x191418d88310236 0x15b41f681cd0476) (w 0x1e0c4cd800f015e 0x263c01180010ece 0xc0048059000a 0x1dd400c800c801f))) (q (q (w 0x8c02c800f0016 0x360018009131e 0x3e0018009006e 0xc22980950b35) (w 0x244277812e8023 0x169c007800b0022 0x263c002800d08a6 0xc00080090046)) (w 0xe 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h92 h94 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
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
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506950 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1228 96),(R u78 Z2362 78),Z3417⟩,⟨(R u78 Z293 78),(R u36 Z1723 36),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3666⟩,⟨(R u92 (R u76 Z607 76) 92),(R u101 Z1938 101),(R Z2830 u53 53),Z4003⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2117,(R u121 Z3143 121),Z4131⟩⟩,⟨⟨(R u1 Z37 1),Z1352,Z2387,Z3470⟩,⟨(R Z376 u136 136),Z1765,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3769⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1986 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4027 u84 84)⟩,⟨(R u85 Z1069 85),Z2181,(R Z3207 u94 94),Z4153⟩⟩,⟨⟨(R u1 Z90 1),(R Z1470 u157 157),(R u79 Z2418 79),Z3521⟩,⟨(R u1 Z420 1),(R u36 Z1822 36),(R u101 (R u85 Z2746 85) 101),Z3866⟩,⟨Z894,(R u36 Z2023 36),(R u57 Z2927 57),(R Z4052 u91 91)⟩,⟨Z1129,Z2250,Z3261,Z1129⟩⟩,⟨⟨(R u36 Z151 36),(R u96 (R u79 Z1582 79) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3609⟩,⟨Z512,(R u101 Z1896 101),Z2793,Z3917⟩,⟨Z944,(R Z2059 u100 100),(R u121 Z2978 121),Z4096⟩,⟨Z1182,Z2325,Z3321,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u57 Z1245 57),(R u78 Z2368 78),Z3424⟩,⟨(R u79 Z331 79),(R u36 Z1727 36),Z2588,Z3690⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1958,Z2840,Z4010⟩,⟨(R u21 Z1045 21),Z2135,Z3166,Z4136⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2399,Z3488⟩,⟨Z386,(R u36 Z1773 36),Z2641,Z3811⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1996 101),Z2888,(R Z4033 u84 84)⟩,⟨(R u21 Z1078 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211,Z4163⟩⟩,⟨⟨(R u1 Z103 1),Z1507,Z2425,Z3545⟩,⟨Z459,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2766,Z3899⟩,⟨Z899,(R u36 Z2029 36),(R u121 Z2931 121),(R Z4057 u91 91)⟩,⟨(R u21 Z1140 21),(R (R Z2270 u100 100) u124 124),Z3293,(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u96 (R u79 Z1589 79) 96),(R Z2484 u80 80),Z3613⟩,⟨(R (R Z534 u12 12) u15 15),Z1905,Z2802,(R Z3984 u90 90)⟩,⟨Z955,Z2064,(R u121 Z3039 121),Z4115⟩,⟨Z1194,Z2335,Z3326,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1282 u90 90) u91 91),Z2372,Z3430⟩,⟨(R u79 Z343 79),(R Z1737 u33 33),Z2592,Z3745⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1969 37),Z2855,Z4016⟩,⟨(R u21 Z1053 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4141⟩⟩,⟨⟨(R u65 Z65 65),Z1447,Z2409,Z3496⟩,⟨(R Z404 u80 80),Z1785,Z2645,Z3818⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2000 101),Z2902,(R Z4040 u90 90)⟩,⟨(R u21 Z1085 21),Z2202,Z3231,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1524 u14 14) u32 32),Z2429,Z3551⟩,⟨(R (R Z481 u12 12) u14 14),(R u37 Z1879 37),Z2770,Z3905⟩,⟨Z906,Z2045,(R u121 Z2936 121),(R Z4063 u91 91)⟩,⟨(R Z1154 u151 151),(R u37 Z2284 37),Z3304,(R Z1154 u151 151)⟩⟩,⟨⟨Z247,(R u96 (R u92 Z1639 92) 96),Z2488,Z3639⟩,⟨(R u79 (R u76 Z545 76) 79),(R u37 Z1910 37),Z2812,Z3995⟩,⟨Z962,(R u57 Z2076 57),(R u57 Z3112 57),Z4120⟩,⟨(R Z1203 u32 32),Z2346,Z3352,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2376,Z3446⟩,⟨Z353,Z1758,Z2607,Z3756⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u37 Z1973 37),Z2863,(R Z4023 u84 84)⟩,⟨(R u85 Z1062 85),Z2167,Z3196,Z4147⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1456 21),Z2414,Z3505⟩,⟨(R u1 Z411 1),Z1811,(R (R (R Z2699 u84 84) u100 100) u124 124),Z3824⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2017 36),(R u57 Z2923 57),(R Z4045 u90 90)⟩,⟨(R u85 Z1108 85),Z2219,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1574 u15 15) u32 32),Z2444,Z3603⟩,⟨(R u78 (R u76 Z496 76) 78),(R u101 Z1891 101),(R Z2777 u53 53),Z3910⟩,⟨Z936,Z2052,(R u121 Z2940 121),Z4086⟩,⟨(R u85 Z1169 85),(R u101 Z2304 101),(R Z3311 u124 124),(R u85 Z1169 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u101 (R u65 Z1698 65) 101),Z2541,Z3651⟩,⟨(R u92 (R u76 Z594 76) 92),(R u101 Z1932 101),Z2823,Z3999⟩,⟨Z992,(R u121 Z2096 121),(R Z3129 u53 53),Z4125⟩,⟨Z1218,Z2356,Z3385,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1235,(R u78 Z2365 78),Z3418⟩,⟨(R Z296 u69 69),(R u36 Z1724 36),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3668⟩,⟨(R u92 (R u76 Z611 76) 92),(R u101 Z1939 101),(R Z2832 u53 53),Z4004⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2122,(R u121 Z3144 121),Z4132⟩⟩,⟨⟨(R u1 Z38 1),Z1353,Z2388,Z3471⟩,⟨(R Z377 u136 136),(R u36 Z1770 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3773⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1987 101),(R (R Z2882 u52 52) u184 184),(R Z4029 u84 84)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2183,(R Z3208 u94 94),Z4155⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1487 85),Z2420,Z3522⟩,⟨(R u1 Z421 1),(R u36 Z1825 36),Z2753,Z3868⟩,⟨Z896,(R u36 Z2024 36),(R u57 Z2928 57),(R Z4054 u91 91)⟩,⟨(R u21 Z1130 21),(R u76 Z2253 76),Z3262,(R u21 Z1130 21)⟩⟩,⟨⟨Z153,(R u96 Z1583 96),Z2472,Z3610⟩,⟨Z528,(R u101 Z1898 101),Z2794,(R Z3981 u84 84)⟩,⟨Z945,(R Z2060 u100 100),(R u121 Z2980 121),Z4100⟩,⟨Z1188,Z2329,Z3322,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u57 Z1248 57),Z2369,Z3425⟩,⟨(R u79 Z334 79),(R u36 Z1728 36),Z2589,Z3701⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1959 37),Z2841,Z4013⟩,⟨(R u21 Z1046 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3167,Z4137⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2404 u15 15),Z3489⟩,⟨(R Z400 u80 80),(R u36 Z1774 36),Z2642,Z3813⟩,⟨(R (R (R (R Z798 u12 12) u14 14) u15 15) u32 32),(R u101 Z1997 101),Z2889,(R (R Z4034 u90 90) u91 91)⟩,⟨(R u21 Z1080 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3225,Z4164⟩⟩,⟨⟨(R u1 Z104 1),Z1518,(R u79 Z2426 79),Z3546⟩,⟨Z469,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2767,(R Z3900 u84 84)⟩,⟨Z901,(R u36 Z2030 36),(R u121 Z2932 121),(R Z4058 u91 91)⟩,⟨(R u21 Z1142 21),Z2276,(R u96 Z3294 96),(R u21 Z1142 21)⟩⟩,⟨⟨(R Z162 u12 12),(R u79 Z1595 79),(R Z2485 u80 80),Z3632⟩,⟨(R u79 (R u76 Z539 76) 79),(R u37 Z1906 37),Z2803,(R Z3985 u91 91)⟩,⟨Z956,(R u57 Z2067 57),Z3105,Z4116⟩,⟨Z1195,Z2340,Z3327,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1294,(R u78 Z2373 78),Z3441⟩,⟨(R u79 Z344 79),Z1755,Z2593,Z3746⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1970 37),Z2856,(R (R Z4017 u84 84) u90 90)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2164,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4143⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1449 21),Z2411,Z3500⟩,⟨(R Z405 u80 80),(R Z1791 u33 33),Z2646,Z3820⟩,⟨(R u21 (R u1 Z847 1) 21),Z2009,Z2908,(R Z4041 u90 90)⟩,⟨(R Z1102 u150 150),Z2213,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1102 u150 150)⟩⟩,⟨⟨(R u65 Z127 65),Z1553,Z2435,Z3553⟩,⟨(R u78 (R u76 Z486 76) 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2771,Z3907⟩,⟨Z908,Z2046,(R u121 Z2937 121),(R Z4064 u91 91)⟩,⟨(R u85 Z1166 85),(R u37 Z2287 37),(R u96 Z3305 96),(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u96 (R u92 Z1650 92) 96),(R u57 Z2490 57),Z3644⟩,⟨(R u76 Z547 76),(R u37 Z1911 37),Z2813,Z3996⟩,⟨Z981,(R u57 Z2080 57),(R u57 Z3117 57),Z4122⟩,⟨(R Z1206 u32 32),(R Z2351 u14 14),Z3376,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2382,Z3447⟩,⟨Z370,(R Z1760 u100 100),Z2610,Z3757⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u37 Z1974 37),Z2869,(R Z4024 u84 84)⟩,⟨(R u85 Z1064 85),Z2168,Z3198,Z4149⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1458 21),(R u79 Z2415 79),Z3506⟩,⟨(R u1 Z414 1),(R Z1813 u100 100),(R u101 (R u85 Z2736 85) 101),Z3825⟩,⟨(R u85 (R u65 Z873 65) 85),Z2019,(R u57 Z2924 57),(R Z4046 u90 90)⟩,⟨(R u85 Z1109 85),Z2220,Z3258,(R u85 Z1109 85)⟩⟩,⟨⟨Z139,(R (R Z1576 u15 15) u32 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3604⟩,⟨(R u78 (R u76 Z498 76) 78),(R u101 Z1892 101),(R Z2778 u53 53),Z3913⟩,⟨Z941,Z2053,(R u121 Z2942 121),Z4088⟩,⟨(R u85 Z1170 85),(R u101 Z2307 101),Z3317,(R u85 Z1170 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u101 (R u65 Z1703 65) 101),Z2548,Z3661⟩,⟨(R u92 (R u76 Z601 76) 92),(R u101 Z1933 101),Z2824,Z4000⟩,⟨Z995,(R u121 Z2100 121),(R u121 Z3132 121),Z4126⟩,⟨(R u96 Z1222 96),Z2358,Z3388,(R u96 Z1222 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z1239 57),Z2366,Z3420⟩,⟨Z300,(R u36 Z1725 36),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3670⟩,⟨(R (R u76 Z613 76) u80 80),(R u101 Z1940 101),Z2837,Z4008⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2124,Z3155,Z4133⟩⟩,⟨⟨(R u1 Z39 1),Z1355,Z2390,Z3473⟩,⟨Z380,(R u36 Z1771 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3774⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1988 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4030 u84 84)⟩,⟨Z1076,Z2185,(R Z3209 u94 94),Z4159⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1490 85),(R u79 Z2421 79),Z3524⟩,⟨(R Z429 u137 137),(R u36 Z1831 36),Z2764,Z3871⟩,⟨Z897,Z2025,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4055 u91 91)⟩,⟨(R u21 Z1131 21),(R u76 Z2256 76),Z3263,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z154 36),(R u96 (R u79 Z1587 79) 96),Z2475,Z3611⟩,⟨Z532,(R u101 Z1901 101),Z2796,(R Z3982 u84 84)⟩,⟨Z946,(R Z2062 u100 100),(R u121 Z3036 121),Z4102⟩,⟨Z1189,Z2330,Z3323,Z1189⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u57 Z1251 57),(R u78 Z2370 78),Z3427⟩,⟨(R u79 Z335 79),Z1729,Z2590,Z3703⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1960 37),Z2849,Z4014⟩,⟨(R u21 Z1049 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3168,Z4139⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2406 u15 15),Z3491⟩,⟨(R Z401 u80 80),(R u36 Z1775 36),Z2643,Z3816⟩,⟨(R (R (R (R Z800 u12 12) u14 14) u15 15) u32 32),(R u101 Z1998 101),Z2892,(R Z4037 u90 90)⟩,⟨(R u21 Z1081 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3226,Z4167⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1521 u14 14) u32 32),(R u79 Z2427 79),Z3547⟩,⟨Z479,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2768,(R Z3901 u90 90)⟩,⟨Z903,Z2031,(R u121 Z2933 121),(R Z4060 u91 91)⟩,⟨(R u21 Z1143 21),(R u37 Z2278 37),(R u96 Z3299 96),(R u21 Z1143 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u79 Z1599 79),(R Z2486 u80 80),Z3633⟩,⟨(R u76 Z542 76),(R u37 Z1907 37),Z2806,(R Z3986 u91 91)⟩,⟨Z957,(R u57 Z2070 57),(R u57 Z3106 57),Z4117⟩,⟨Z1198,Z2341,Z3328,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1296,(R u78 Z2374 78),Z3443⟩,⟨(R u79 Z346 79),Z1756,Z2594,Z3749⟩,⟨(R u78 Z706 78),(R u37 Z1971 37),Z2859,(R (R Z4018 u84 84) u91 91)⟩,⟨(R u85 Z1060 85),Z2165,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4144⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1452 21),(R u79 Z2412 79),Z3501⟩,⟨Z406,Z1808,Z2674,Z3821⟩,⟨(R u21 (R u1 Z849 1) 21),Z2011,Z2909,(R Z4042 u90 90)⟩,⟨(R u85 Z1105 85),Z2217,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1566,Z2437,Z3598⟩,⟨(R u76 Z489 76),(R u101 Z1889 101),(R Z2774 u53 53),Z3908⟩,⟨Z928,Z2047,(R u121 Z2938 121),Z4082⟩,⟨(R u85 Z1167 85),(R u37 Z2290 37),(R u96 Z3306 96),(R u85 Z1167 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R Z2511 u33 33) u53 53),Z3645⟩,⟨(R u79 Z551 79),(R u37 Z1913 37),Z2814,Z3997⟩,⟨(R (R Z983 u84 84) u91 91),(R Z2086 u33 33),(R u57 Z3118 57),Z4123⟩,⟨(R u96 Z1216 96),(R Z2353 u14 14),Z3378,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3449⟩,⟨(R Z374 u136 136),(R Z1761 u100 100),Z2613,Z3765⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R Z1983 u167 167),Z2875,(R Z4025 u84 84)⟩,⟨(R u85 Z1065 85),Z2169,Z3205,Z4150⟩⟩,⟨⟨Z87,(R u21 Z1461 21),Z2416,Z3517⟩,⟨(R u1 Z415 1),(R Z1814 u100 100),(R u101 (R u85 Z2742 85) 101),Z3854⟩,⟨(R u85 (R u65 Z875 65) 85),Z2020,(R u57 Z2925 57),(R Z4048 u90 90)⟩,⟨(R u85 Z1112 85),Z2221,Z3259,(R u85 Z1112 85)⟩⟩,⟨⟨Z141,(R (R Z1577 u15 15) u32 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3606⟩,⟨(R u76 Z500 76),(R u101 Z1894 101),Z2790,Z3914⟩,⟨Z942,Z2057,(R u121 Z2945 121),Z4090⟩,⟨(R u85 Z1171 85),(R u101 Z2311 101),Z3318,(R u85 Z1171 85)⟩⟩,⟨⟨(R u78 Z290 78),(R u101 (R u65 Z1704 65) 101),Z2551,Z3663⟩,⟨(R u92 (R u76 Z605 76) 92),(R u101 Z1934 101),Z2826,Z4001⟩,⟨Z1001,(R u121 Z2102 121),(R u121 Z3137 121),Z4128⟩,⟨(R u96 Z1223 96),(R u78 Z2359 78),Z3412,(R u96 Z1223 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1242 57),Z2367,Z3422⟩,⟨(R (R Z326 u5 5) u15 15),(R u36 Z1726 36),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3689⟩,⟨Z618,(R u101 Z1941 101),Z2838,Z4009⟩,⟨(R u21 Z1044 21),Z2126,Z3158,Z4134⟩⟩,⟨⟨(R u1 Z40 1),Z1358,Z2394,Z3475⟩,⟨Z383,(R u36 Z1772 36),Z2626,Z3810⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1995 101),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4032 u84 84)⟩,⟨(R u21 Z1077 21),Z2188,(R Z3210 u94 94),Z4161⟩⟩,⟨⟨(R u1 Z102 1),(R Z1496 u94 94),(R u79 Z2424 79),Z3525⟩,⟨(R u65 Z449 65),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2765,Z3872⟩,⟨Z898,(R u36 Z2028 36),(R u121 Z2930 121),(R Z4056 u91 91)⟩,⟨(R u21 Z1133 21),(R u76 Z2262 76),Z3292,(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1588 96),(R Z2483 u80 80),Z3612⟩,⟨(R (R Z533 u12 12) u15 15),(R u101 (R Z1904 u69 69) 101),Z2797,(R Z3983 u90 90)⟩,⟨Z954,(R Z2063 u100 100),(R u121 Z3037 121),Z4114⟩,⟨Z1192,Z2332,Z3325,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1256,(R u78 Z2371 78),Z3428⟩,⟨Z336,Z1732,Z2591,Z3742⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1961 37),Z2850,Z4015⟩,⟨(R u21 Z1050 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3178,Z4140⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2408 u15 15),Z3495⟩,⟨(R Z403 u80 80),Z1782,Z2644,Z3817⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1999 101),Z2893,(R Z4039 u90 90)⟩,⟨(R u21 Z1083 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3227,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1523 u14 14) u32 32),(R u79 Z2428 79),Z3548⟩,⟨(R (R Z480 u12 12) u14 14),(R u37 Z1873 37),Z2769,(R Z3902 u91 91)⟩,⟨Z904,Z2035,(R u121 Z2935 121),(R Z4061 u91 91)⟩,⟨(R u21 Z1144 21),(R u37 Z2281 37),(R u96 Z3300 96),(R u21 Z1144 21)⟩⟩,⟨⟨(R u76 Z178 76),(R u96 (R u92 Z1637 92) 96),(R Z2487 u80 80),Z3635⟩,⟨(R u79 (R u76 Z543 76) 79),(R u37 Z1908 37),Z2811,Z3992⟩,⟨Z959,(R u57 Z2074 57),(R u57 Z3111 57),Z4119⟩,⟨Z1201,Z2343,Z3351,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1305,(R u78 Z2375 78),Z3445⟩,⟨(R Z349 u69 69),Z1757,Z2606,Z3752⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u37 Z1972 37),Z2862,(R Z4021 u84 84)⟩,⟨(R u85 Z1061 85),Z2166,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4146⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1455 21),Z2413,Z3503⟩,⟨(R u1 Z408 1),Z1809,(R (R (R Z2698 u84 84) u100 100) u124 124),Z3823⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2016 36),Z2910,(R Z4043 u90 90)⟩,⟨(R u85 Z1106 85),Z2218,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1571,Z2439,Z3601⟩,⟨(R u78 Z492 78),(R u101 Z1890 101),(R Z2776 u53 53),Z3909⟩,⟨(R (R Z930 u84 84) u90 90),Z2051,(R u121 Z2939 121),Z4084⟩,⟨(R u85 Z1168 85),(R Z2299 u173 173),(R u96 Z3310 96),(R u85 Z1168 85)⟩⟩,⟨⟨Z285,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3647⟩,⟨(R u79 Z556 79),(R u37 Z1914 37),Z2815,Z3998⟩,⟨Z990,(R u121 Z2093 121),(R u57 Z3124 57),Z4124⟩,⟨(R u96 Z1217 96),(R Z2354 u14 14),Z3384,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2385,Z3469⟩,⟨(R Z375 u136 136),(R Z1762 u100 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3767⟩,⟨(R u79 Z765 79),(R u101 Z1985 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4026 u84 84)⟩,⟨(R u85 Z1068 85),Z2170,(R Z3206 u94 94),Z4152⟩⟩,⟨⟨Z88,(R u21 Z1462 21),(R u79 Z2417 79),Z3519⟩,⟨(R u1 Z417 1),(R u36 Z1819 36),(R u101 (R u85 Z2745 85) 101),Z3865⟩,⟨Z883,(R u36 Z2022 36),(R u57 Z2926 57),(R Z4049 u90 90)⟩,⟨(R Z1128 u94 94),Z2222,Z3260,(R Z1128 u94 94)⟩⟩,⟨⟨(R u36 Z148 36),(R (R Z1578 u15 15) u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3608⟩,⟨(R u78 Z503 78),(R u101 Z1895 101),Z2791,Z3916⟩,⟨Z943,(R Z2058 u100 100),(R u121 Z2977 121),Z4094⟩,⟨Z1180,(R u101 Z2317 101),Z3319,Z1180⟩⟩,⟨⟨(R u78 Z291 78),Z1712,Z2560,Z3665⟩,⟨(R u76 Z606 76),(R u101 Z1936 101),(R Z2829 u53 53),Z4002⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u121 Z2106 121),(R u121 Z3138 121),Z4129⟩,⟨Z1224,Z2361,Z3415,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
