import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (lf 57349) (lf 8855301943827497320616) (lf 130307497435301) (lf 3457393)) (node (lf 7674638256168252850312) (lf 1441187619047702576) (lf 9298240007368015970476) (lf 1335363)) (node (lf 846764701413228692) (lf 5436465223) (lf 141304224768237) (lf 12885778496)) (node (lf 11879653543) (lf 9076798002144061472918) (lf 3162411) (lf 11879653543))) (node (node (lf 4630683653) (lf 12819292327) (lf 9076870068535266394278) (lf 98965710602256)) (node (lf 3557007381) (lf 5704818693) (lf 1974385) (lf 16912449571)) (node (lf 123705863954577) (lf 1712209) (lf 141304224555201) (lf 16107044931)) (node (lf 4094042157) (lf 68725987057749) (lf 3506497) (lf 4094042157))) (node (node (lf 13355786375) (lf 35738222026781) (lf 132506789404901) (lf 13087506460)) (node (lf 5838725143) (lf 127008023044231) (lf 2023651) (lf 12215287860)) (node (lf 29139809902597) (lf 132505178579089) (lf 3449251) (lf 15772336214)) (node (lf 7449600047) (lf 6510338079) (lf 3342667) (lf 7449600047))) (node (node (lf 335881) (lf 139100905971869) (lf 2056427) (lf 117658348077086)) (node (lf 1269787) (lf 1679555) (lf 2023655) (lf 14228570196)) (node (lf 127005338443943) (lf 117112082825364) (lf 3244315) (lf 138553901154406)) (node (lf 62126769446957) (lf 193520556818524) (lf 3473761) (lf 62126769446957)))) (node (node (node (lf 1335429) (lf 1482805) (lf 1062975421309026468) (lf 3252619)) (node (lf 1812127763) (lf 12953559201) (lf 62129856897103) (lf 14362001443)) (node (lf 10551960982613777399830) (lf 5302181903) (lf 139105000063164) (lf 14227767363)) (node (lf 10994736881380318609442) (lf 15101272279) (lf 3326251) (lf 10994736881380318609442))) (node (node (lf 13221568645) (lf 1581239) (lf 9076870067985174806694) (lf 123154966773776)) (node (lf 5704687637) (lf 125907840311429) (lf 13577312605488510795824) (lf 105564391079976)) (node (lf 123708011454609) (lf 6510223437) (lf 1157563658807279808) (lf 117661971955796)) (node (lf 11879686309) (lf 68725987057693) (lf 3227973) (lf 11879686309))) (node (node (lf 13356032135) (lf 68723839311925) (lf 132506789404841) (lf 125354795368476)) (node (lf 118208171532435) (lf 7047094343) (lf 2056403) (lf 116560312827956)) (node (lf 55528894275589) (lf 14430150867) (lf 3383707) (lf 126458870415456)) (node (lf 12819226791) (lf 123710025195735) (lf 3359063) (lf 12819226791))) (node (node (lf 9887797121270329483268) (lf 1564735) (lf 68727060930637) (lf 10604077086)) (node (lf 102815008792731) (lf 1925327) (lf 16577781943) (lf 15436529766)) (node (lf 127005875364007) (lf 188022797295686) (lf 3522847) (lf 16913358972)) (node (lf 62126769446929) (lf 1153045214564909264) (lf 3359079) (lf 62126769446929)))) (node (node (node (lf 1597575) (lf 12148170917) (lf 1612349146718330950) (lf 3416479)) (node (lf 10403111059) (lf 581699) (lf 7449927727) (lf 15301640227)) (node (lf 7010483411371519295630) (lf 14966989007) (lf 25636487230) (lf 15033172035)) (node (lf 1925293) (lf 1558297154291458074) (lf 3391797) (lf 1925293))) (node (node (lf 13221666949) (lf 1581225) (lf 57731273498665) (lf 138548129792016)) (node (lf 117108525670533) (lf 1630279) (lf 132507057856721) (lf 117659019165736)) (node (lf 1351843) (lf 6510223377) (lf 3219847) (lf 14227955796)) (node (lf 11611185293) (lf 105181121531399715324264476) (lf 3424585) (lf 11611185293))) (node (node (lf 73735) (lf 33538661785629) (lf 15638241449) (lf 10940039198)) (node (lf 118209782210711) (lf 1477237857751449668) (lf 1728691) (lf 126455917625396)) (node (lf 6641602578041397330052) (lf 14430134419) (lf 3211543) (lf 138553498501216)) (node (lf 16040452239) (lf 123710025097375) (lf 3359067) (lf 16040452239))) (node (node (lf 87420906365063) (lf 4228341791) (lf 139104396091597) (lf 11275624488)) (node (lf 1286173) (lf 5436448837) (lf 2105561) (lf 16912924796)) (node (lf 8486285992611741450374) (lf 119311441748167) (lf 3309863) (lf 8486285992611741450374)) (node (lf 106114751783057) (lf 9445746397715736690848) (lf 3309933) (lf 106114751783057)))) (node (node (node (lf 1089541) (lf 846776247694688404) (lf 128108608413863) (lf 3473791)) (node (lf 1946329107) (lf 1859779) (lf 132507191861423) (lf 1335403)) (node (lf 8191210140077751713934) (lf 13893165199) (lf 17249050849) (lf 15435874371)) (node (lf 1532067) (lf 53332555817045) (lf 3375425) (lf 1532067))) (node (node (lf 2617434119) (lf 16845856923) (lf 7584161893) (lf 98966515908636)) (node (lf 1237015) (lf 6912794631) (lf 8892402629997261095088) (lf 11275165736)) (node (lf 1351717) (lf 123709085573265) (lf 3293443) (lf 123159664394326)) (node (lf 3288719399) (lf 53332690001999) (lf 3195211) (lf 3288719399))) (node (node (lf 2751537157) (lf 139100906021021) (lf 909419) (lf 105563719991326)) (node (lf 18790662164) (lf 1477237857751433224) (lf 1024053) (lf 138550545711156)) (node (lf 56628003282983) (lf 1531274456545656852) (lf 3424537) (lf 131956697071716)) (node (lf 62125695688745) (lf 1008928926708908190) (lf 3318163) (lf 62125695688745))) (node (node (lf 927837191354310790) (lf 864796144299327662) (lf 139104127590573) (lf 1491107)) (node (lf 88521223397525) (lf 15906513101) (lf 16980598971) (lf 117660629778496)) (node (lf 10920940888539839889416) (lf 9076798002144061571270) (lf 3424553) (lf 10920940888539839889416)) (node (lf 132503030833321) (lf 1876069) (lf 3285391) (lf 132503030833321))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550856883) (lf 1062977070778040516) (lf 3482023)) (node (lf 7674638256168252833928) (lf 175926223028284) (lf 9298226494919463764140) (lf 1597603)) (node (lf 846763051944411276) (lf 7449747535) (lf 140754468946156) (lf 15772155968)) (node (lf 11342766217) (lf 9076798001593970114710) (lf 3195179) (lf 11342766217))) (node (node (lf 4630814725) (lf 12282290327) (lf 8781695141208057757862) (lf 12214992912)) (node (lf 5704491029) (lf 6778560517) (lf 13577312605488510992464) (lf 16912769148)) (node (lf 106113677893777) (lf 6510223439) (lf 17248952545) (lf 16107724912)) (node (lf 7315267629) (lf 53332555767837) (lf 3522881) (lf 7315267629))) (node (node (lf 13355835527) (lf 68723839311931) (lf 15638257893) (lf 116558702215196)) (node (lf 5838659591) (lf 963883583311200390) (lf 2023635) (lf 105565196386356)) (node (lf 55528894308389) (lf 132506252353681) (lf 3482023) (lf 131955757547606)) (node (lf 11879702695) (lf 6376087639) (lf 3359055) (lf 11879702695))) (node (node (lf 92918464454791) (lf 139100905906333) (lf 1941613) (lf 123155906297886)) (node (lf 50029725442067) (lf 1794253) (lf 2023639) (lf 14362787926)) (node (lf 127005875314855) (lf 118761551593620) (lf 3375389) (lf 16107044971)) (node (lf 35737416572945) (lf 193520556818512) (lf 3490145) (lf 35737416572945)))) (node (node (node (lf 1597573) (lf 33538661720085) (lf 1062977070777794724) (lf 3449251)) (node (lf 10134659219) (lf 9445602264933595480224) (lf 7584211023) (lf 14362632278)) (node (lf 10551960982613777399822) (lf 7449862223) (lf 140754468831420) (lf 14228676692)) (node (lf 1433773) (lf 15101272277) (lf 3178801) (lf 1433773))) (node (node (lf 11074117765) (lf 1499305) (lf 1908841) (lf 125353990062096)) (node (lf 83418980840616371454885892) (lf 125908377182341) (lf 13577312605488242360368) (lf 11274838056)) (node (lf 864779649745649808) (lf 7583965261) (lf 3162371) (lf 123159530176596)) (node (lf 12685025453) (lf 68725718556701) (lf 3342661) (lf 12685025453))) (node (node (lf 7305658333200028598407) (lf 35738221912093) (lf 15638257833) (lf 126454307012636)) (node (lf 118209782145171) (lf 5436399625) (lf 2056371) (lf 117659824472116)) (node (lf 88255274414894044026257412) (lf 14698586323) (lf 3178765) (lf 15033262176)) (node (lf 11745419407) (lf 123710025195679) (lf 3424599) (lf 11745419407))) (node (node (lf 95118293082253) (lf 4362592315) (lf 68727060930605) (lf 131951999451166)) (node (lf 120407194837147) (lf 1794243) (lf 16577650871) (lf 1491051)) (node (lf 127005338427527) (lf 188022797295638) (lf 3178789) (lf 138554572243056)) (node (lf 91882494582086001678942224) (lf 1013431976446263456) (lf 3424615) (lf 91882494582086001678942224)))) (node (node (node (lf 1335443) (lf 12685058213) (lf 1612349146718330918) (lf 3359103)) (node (lf 12013756563) (lf 1614019) (lf 110620845065368920025317422) (lf 15302156388)) (node (lf 8191075032088930599054) (lf 16040730831) (lf 25636356158) (lf 15033983072)) (node (lf 1433763) (lf 16846151899) (lf 3506485) (lf 1433763))) (node (node (lf 13221798021) (lf 105565331554472) (lf 7584161895) (lf 86871887822876)) (node (lf 117110136348821) (lf 5839118407) (lf 132507057856689) (lf 123156577386536)) (node (lf 1368227) (lf 7583965201) (lf 3227907) (lf 15772319828)) (node (lf 15906218149) (lf 1826911) (lf 3457353) (lf 15906218149))) (node (node (lf 2751537159) (lf 68723570810909) (lf 16175145129) (lf 92369580261406)) (node (lf 118209782145159) (lf 1477224662940811272) (lf 1126035161941164210) (lf 12080472116)) (node (lf 8412526040113757855906) (lf 8043744303020015894674) (lf 3277079) (lf 126459138850916)) (node (lf 8781505959783715618958) (lf 122610245099679) (lf 3277149) (lf 8781505959783715618958))) (node (node (lf 96216999387271) (lf 106115691307167) (lf 139104396091565) (lf 12080021539)) (node (lf 51131384569877) (lf 6241787981) (lf 1908953) (lf 12885450816)) (node (lf 1384489) (lf 122610110881991) (lf 3326247) (lf 1384489)) (node (lf 132504104607919) (lf 1153045214162190496) (lf 3342701) (lf 132504104607919)))) (node (node (node (lf 1409359877) (lf 12819292339) (lf 127008828350631) (lf 3506559)) (node (lf 3556941843) (lf 1613893) (lf 131407143362735) (lf 1925283)) (node (lf 88521357631633) (lf 16040845519) (lf 17249050817) (lf 15436636262)) (node (lf 1053944579064430754) (lf 68725987057755) (lf 3408193) (lf 1053944579064430754))) (node (node (lf 4765048839) (lf 9224227824150620029082) (lf 62129454227497) (lf 12215091228)) (node (lf 2080563219) (lf 98531217821735768159698950) (lf 9445818464106941382832) (lf 15771959336)) (node (lf 29140078370853) (lf 132505178595473) (lf 3326211) (lf 125358687682646)) (node (lf 4228259887) (lf 6510338135) (lf 3244363) (lf 4228259887))) (node (node (lf 2751602697) (lf 139101174472877) (lf 1941739) (lf 10603749406)) (node (lf 153933104447496) (lf 745549) (lf 827477) (lf 12886392896)) (node (lf 56627600613383) (lf 118761551708356) (lf 3473689) (lf 138553766936676)) (node (lf 62126769446959) (lf 1843297) (lf 3375457) (lf 62126769446959))) (node (node (lf 10035389090457605750792) (lf 864796144299262110) (lf 130307497500845) (lf 12885426211)) (node (lf 103914654638235) (lf 15906480325) (lf 1135045110511911098) (lf 123158187999296)) (node (lf 10920940892388331929608) (lf 8191327264458147414166) (lf 3457321) (lf 10920940892388331929608)) (node (lf 132503030833297) (lf 59930162274341) (lf 3342703) (lf 132503030833297))))) (node (node (node (node (lf 1106053) (lf 12282388627) (lf 1062977070778040484) (lf 3506545)) (node (lf 1204243) (lf 175926223028272) (lf 1957999) (lf 14227767331)) (node (lf 846764701413179532) (lf 6375989319) (lf 1153060609606910140) (lf 131954281152576)) (node (lf 8560081976655523119240) (lf 123709622509781) (lf 3244331) (lf 8560081976655523119240))) (node (node (lf 9463472261) (lf 9076653868811560468630) (lf 9076843046387410583718) (lf 105562780467216)) (node (lf 3556941829) (lf 97926681115943859833552900) (lf 13577312605488510992432) (lf 98967321215016)) (node (lf 123705863938193) (lf 7583965263) (lf 17248952513) (lf 16912449603)) (node (lf 4094009381) (lf 68725987057741) (lf 3547567) (lf 4094009381))) (node (node (lf 11208417415) (lf 35738221977645) (lf 128108608659625) (lf 117658213859356)) (node (lf 10256777031044682629126) (lf 1035941177349128326) (lf 2023603) (lf 12080144436)) (node (lf 55528088969221) (lf 1080987069898670284) (lf 3514795) (lf 138552827412566)) (node (lf 11879702671) (lf 6376054863) (lf 3391829) (lf 11879702671))) (node (node (lf 92918464454789) (lf 7084401006900703232156) (lf 62129722662989) (lf 125354929586206)) (node (lf 10404369013426366930962) (lf 1695939) (lf 2023607) (lf 15033876576)) (node (lf 127004935774343) (lf 1761367) (lf 3391773) (lf 16108052592)) (node (lf 62126769446953) (lf 193520556802128) (lf 3514795) (lf 62126769446953)))) (node (node (node (lf 1204359) (lf 1387141674136010772) (lf 1892455) (lf 3187075)) (node (lf 10403094675) (lf 1597507) (lf 7584210991) (lf 15033172003)) (node (lf 88521357615255) (lf 100949364644900102929432590) (lf 7449862207) (lf 14362001475)) (node (lf 1417379) (lf 123159866687700) (lf 3244337) (lf 1417379))) (node (node (lf 13221601413) (lf 1581237) (lf 62129454243941) (lf 126453501706256)) (node (lf 117108525670547) (lf 954875284410613892) (lf 13577312604388730732592) (lf 13087604776)) (node (lf 303139) (lf 62128917192781) (lf 3187075) (lf 125358553464916)) (node (lf 15906250925) (lf 105181121531399715726983196) (lf 3211591) (lf 15906250925))) (node (node (lf 1122313) (lf 68723839311917) (lf 16175145189) (lf 131951865233436)) (node (lf 100615985488007) (lf 7047012361) (lf 1859795) (lf 123157382692916)) (node (lf 125905692598437) (lf 14295916691) (lf 3522833) (lf 15772418144)) (node (lf 16040452263) (lf 123710025162959) (lf 3490135) (lf 16040452263))) (node (node (lf 918828892453707908) (lf 4362592303) (lf 110016824868412175078228012) (lf 138549069316126)) (node (lf 837756402579759250) (lf 1053962173398220994) (lf 2023641) (lf 1925302)) (node (lf 127005875298439) (lf 188022327394326) (lf 3309861) (lf 127005875298439)) (node (lf 97318524493969) (lf 1153045214564909216) (lf 3506535) (lf 97318524493969)))) (node (node (node (lf 1597587) (lf 12685058197) (lf 1612345848116068390) (lf 3383707)) (node (lf 7748434236364146507923) (lf 1630403) (lf 132507192058063) (lf 15435874339)) (node (lf 8191210140627843104918) (lf 14966972615) (lf 210014103650366) (lf 15301640259)) (node (lf 1532079) (lf 14967070875) (lf 3522869) (lf 1532079))) (node (node (lf 1105927) (lf 12685107355) (lf 62129454243881) (lf 10940022812)) (node (lf 117110136283269) (lf 6912925767) (lf 9445818464107210014928) (lf 125355600674856)) (node (lf 1466531) (lf 62128917192721) (lf 3252619) (lf 131955623329876)) (node (lf 15906349229) (lf 53332690034775) (lf 3490121) (lf 15906349229))) (node (node (lf 2751537157) (lf 139101174472891) (lf 1080992019110461608) (lf 98966650126366)) (node (lf 819742003734659206) (lf 1477237857080344584) (lf 1024101) (lf 15772057652)) (node (lf 8412490009117514285188) (lf 1744981) (lf 3375385) (lf 15301697636)) (node (lf 1450033) (lf 122609976598687) (lf 3293533) (lf 1450033))) (node (node (lf 96217938927759) (lf 105015911309471) (lf 132507057627309) (lf 12080930868)) (node (lf 10478020865789331144716) (lf 6241755205) (lf 140753999036632) (lf 13087801408)) (node (lf 10920688686960707141640) (lf 119311441649815) (lf 3375401) (lf 10920688686960707141640)) (node (lf 132503030849681) (lf 15504023779) (lf 3211631) (lf 132503030849681)))) (node (node (node (lf 2483101701) (lf 12282388647) (lf 131407143297191) (lf 3539327)) (node (lf 5704425491) (lf 5704884293) (lf 1080995317913600174) (lf 16107044899)) (node (lf 106113677910173) (lf 14966972559) (lf 141304224686305) (lf 876611)) (node (lf 1417261) (lf 53332555816989) (lf 3440961) (lf 1417261))) (node (node (lf 9597689991) (lf 1548349) (lf 7047258153) (lf 105563585773596)) (node (lf 5838659603) (lf 127008023109831) (lf 9445818463007429755056) (lf 131952670539816)) (node (lf 24741763391493) (lf 132506252353741) (lf 3350935) (lf 126458199326806)) (node (lf 3288719375) (lf 53332690001951) (lf 3260747) (lf 3288719375))) (node (node (lf 139273) (lf 139101174472861) (lf 1958123) (lf 13087522846)) (node (lf 18790662152) (lf 12175328519692063703106) (lf 827445) (lf 1491011)) (node (lf 10847144907794593103878) (lf 118761551708308) (lf 3490073) (lf 15435915366)) (node (lf 35737416605737) (lf 53332690051153) (lf 3408225) (lf 35737416605737))) (node (node (lf 7674638247921714299016) (lf 1581121) (lf 139104127393965) (lf 12886237248)) (node (lf 103914386186381) (lf 13758931085) (lf 2072701) (lf 125357211287616)) (node (lf 10920940892388331913224) (lf 9076798002144061571222) (lf 3506473) (lf 10920940892388331913224)) (node (lf 132503030800529) (lf 130307766132933) (lf 3375473) (lf 132503030800529))))) (node (node (node (node (lf 1204357) (lf 6863008549520194945170) (lf 1044961022799544484) (lf 3539313)) (node (lf 1543675923) (lf 175926223011888) (lf 7584211047) (lf 14228414548)) (node (lf 1302559) (lf 7449731143) (lf 140754468946108) (lf 138551351017536)) (node (lf 385069) (lf 14564384981) (lf 3309867) (lf 385069))) (node (node (lf 11074084997) (lf 1499317) (lf 9076870068535266164902) (lf 116557896908816)) (node (lf 5704425477) (lf 125908377247941) (lf 111225344864161882050265136) (lf 12215189544)) (node (lf 123708011454621) (lf 62128917192783) (lf 17248821441) (lf 16913031292)) (node (lf 7315234853) (lf 53332555702301) (lf 3178821) (lf 7315234853))) (node (node (lf 13355901063) (lf 35738221977629) (lf 16175145191) (lf 123155772080156)) (node (lf 100615985488019) (lf 5436399685) (lf 2056419) (lf 13087703092)) (node (lf 55528894341157) (lf 1080978823360118928) (lf 3547567) (lf 125359358771296)) (node (lf 16040468655) (lf 6376054815) (lf 3539285) (lf 16040468655))) (node (node (lf 92368171745412) (lf 9298023808194401632412) (lf 62129722662957) (lf 126454441230366)) (node (lf 87421711769747) (lf 1794255) (lf 16577781975) (lf 15302312036)) (node (lf 100617059360903) (lf 52232641372183) (lf 3490079) (lf 16912449643)) (node (lf 62125695639569) (lf 123710025113761) (lf 3539297) (lf 62125695639569)))) (node (node (node (lf 1335431) (lf 12685058227) (lf 61029808136231) (lf 3219847)) (node (lf 12013707411) (lf 565315) (lf 7449927759) (lf 15033720928)) (node (lf 122606352326799) (lf 14027448519) (lf 25636487262) (lf 14362894422)) (node (lf 1532077) (lf 6241869851) (lf 3375413) (lf 1532077))) (node (node (lf 11074183301) (lf 1482921) (lf 7047274597) (lf 131951059927056)) (node (lf 117110136283283) (lf 1026932878448541828) (lf 141303419363565) (lf 116559507521576)) (node (lf 319523) (lf 7584096337) (lf 3195139) (lf 126458065109076)) (node (lf 12684992677) (lf 105181121517887267174711324) (lf 3375433) (lf 12684992677))) (node (node (lf 2751537159) (lf 68723839311901) (lf 132506789388457) (lf 138548935098396)) (node (lf 118208171532423) (lf 7047094281) (lf 1859763) (lf 125356405981236)) (node (lf 125905424130181) (lf 14698602707) (lf 3277077) (lf 131956428636256)) (node (lf 16040583343) (lf 123710025162911) (lf 3539287) (lf 16040583343))) (node (node (lf 1171471) (lf 4362592287) (lf 139104396091621) (lf 11274616867)) (node (lf 981886983952621714) (lf 1679437) (lf 2105577) (lf 16107618416)) (node (lf 6715398561535624495238) (lf 1540282755446259734) (lf 3211559) (lf 6715398561535624495238)) (node (lf 132503030849705) (lf 1153045214564843680) (lf 3539303) (lf 132503030849705)))) (node (node (node (lf 873787397950718084) (lf 12148056213) (lf 131407277777095) (lf 3441023)) (node (lf 1220629) (lf 1728707) (lf 132507192058031) (lf 15436374118)) (node (lf 8191210140627843072142) (lf 16040714439) (lf 17249050865) (lf 15302418532)) (node (lf 1925295) (lf 1126021967331868826) (lf 3350935) (lf 1925295))) (node (node (lf 1543577607) (lf 12819325083) (lf 7047274537) (lf 92369446043676)) (node (lf 810733704834072708) (lf 5839052807) (lf 9445818464107210014896) (lf 126455112319016)) (node (lf 1859747) (lf 132506252353743) (lf 3260675) (lf 138552693194836)) (node (lf 1433647) (lf 6510338139) (lf 3539273) (lf 1433647))) (node (node (lf 73733) (lf 139100906021045) (lf 893035) (lf 12215107614)) (node (lf 1543675913) (lf 1477237857751449608) (lf 1024085) (lf 131953475846196)) (node (lf 1368103) (lf 51132995510293) (lf 3408153) (lf 15772450916)) (node (lf 35737416622121) (lf 1008928926708973774) (lf 3342685) (lf 35737416622121))) (node (node (lf 113810124955783) (lf 105015642808479) (lf 139104127590605) (lf 1490979)) (node (lf 10478164998020038606868) (lf 14027432133) (lf 16980599003) (lf 116561118134336)) (node (lf 10920940892388331929636) (lf 122609976631495) (lf 3408169) (lf 10920940892388331929636)) (node (lf 97318390276241) (lf 8634112179769926238370) (lf 3244399) (lf 97318390276241)))) (node (node (node (lf 2483200005) (lf 12282388631) (lf 9076870068535266394310) (lf 92368640737296)) (node (lf 1946329093) (lf 6778691653) (lf 1076488969238724782) (lf 16107462768)) (node (lf 123705863954589) (lf 16040714383) (lf 141304224686273) (lf 1597547)) (node (lf 3288703013) (lf 53332555767885) (lf 3473729) (lf 3288703013))) (node (node (lf 10134560903) (lf 35738222026805) (lf 7584161833) (lf 10469531676)) (node (lf 2080563207) (lf 127007486173319) (lf 2056439) (lf 138549740404776)) (node (lf 55528357437477) (lf 123709085556881) (lf 3416479) (lf 14362173526)) (node (lf 7449485359) (lf 6510338127) (lf 3293515) (lf 7449485359))) (node (node (lf 2751602697) (lf 139100905971885) (lf 1925347) (lf 116558836432926)) (node (lf 18790645768) (lf 1695949) (lf 696373) (lf 1597622)) (node (lf 96218610196615) (lf 972894631594852500) (lf 3522841) (lf 131956831289446)) (node (lf 62125695672361) (lf 1585320401457348688) (lf 3440993) (lf 62125695672361))) (node (node (lf 7674638256168252850316) (lf 1441187619047702576) (lf 8855504637150434525356) (lf 548899)) (node (lf 103914654638229) (lf 1695823) (lf 68726792364093) (lf 126456722931776)) (node (lf 11342766245) (lf 9076770979996205891734) (lf 3522857) (lf 11342766245)) (node (lf 7084346957107568115856) (lf 130307766132901) (lf 3441009) (lf 7084346957107568115856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177a3b6c2b506d1 0x1dc62ac876f8c16 0x17241b7477387c2 0x1dd606e85550a92) (w 0xef41b74777877a 0x1de630a85c8877b 0x133c210477b8b5e 0x121c28844c5898a)) (q (w 0x11bc01882ae8efb 0x13dc281835b06ba 0x234076477f8696 0x1de42aa408d81f2) (w 0x1e0606e80f986d6 0x1e0e1e883cb05d9 0xd7401880ad002d 0x13241ae478586b6))) (q (q (w 0x139c16247878a06 0x184a3c4c37b06fa 0x130c1c0478b8c2a 0x3041de437b86f6) (w 0x152430985148703 0x1b6423786ce877b 0x11bc396478d8dae 0x1bea3c7c7350e6e)) (q (w 0x1c1a3c8c51b0a32 0x1e463c887510a4e 0x16623c9c4bf0a05 0x166a3cac27f077a) (w 0x18542ed47978c22 0xf8c3cdc6130f33 0x152430985128f3b 0x1e642e4479f8b32)))) (q (q (q (w 0x176a3d0c3690f33 0x17942f143bd877a 0xf8c3d2c5a10f47 0x1e5e3cb85908f4f) (w 0xdf213fc20d04fe 0x1e9c14347a9879e 0x12e0b2804a8f57 0xa123d6c6150b31)) (q (w 0x1ebe30985490b32 0x9a414247b18a22 0x1ed630a85fc8f67 0x11bc28547b78bd2) (w 0x1eee3d083e28f73 0xb742c385d90b7d 0x2bc00b47bd8312 0xc2618483688f7f))) (q (q (w 0x16223e0c23d0a0d 0xd722c4c1890a7a 0x98428347c38692 0x1f1e27c819a8f8b) (w 0x14523e4c3bb07c5 0x18442c847cb890e 0x1f3e238850a8f9b 0x14523d6c7ad0c25)) (q (w 0x1e5c14347d18f5e 0x1f4e268837e8f2f 0xe5a3eac6150bd1 0x161c0c447d789ee) (w 0x1ed63da86128b0f 0x1df23ecc4850a29 0x17241b547af8f5e 0xf8c3edc5db0a92))))) (q (q (q (q (w 0x194432e80168fbb 0x5bc0ca82068cbb 0x1f7e0998231045a 0x8323dfc0b50f7d) (w 0x1e5e0a181e50f2e 0xa1a3f0c02f06c5 0x18442bb47e383aa 0x182c2ce45778b22)) (q (w 0x1f9e14387e58af2 0x44418a839507ad 0xeec1b44395822e 0x1fae2a485c90fd3) (w 0xdf4018808b002d 0xe4c3f6c35b06ba 0xd243c247ef8692 0x12409982950586))) (q (q (w 0x172e30585ca8fe3 0x1fd61b487f38c2e 0xda23fbc26f0509 0x16c23fcc5490b92) (w 0x1ff62ef87fb8c16 0x20061f187ff85ae 0x100c20381b30901 0x201612f819a9007)) (q (w 0x2012403c60b0af1 0x8e427d480584ae 0x202615588028473 0x1012405c0eb072d) (w 0x98c0cd480d88ee 0x8dc13c480f84b2 0x14ea089c1170226 0x80c26942378a7a)))) (q (q (q (w 0x14ee2f285cc84f3 0x14f6108821d0465 0x66a2e6c4f709a5 0x13dc27c82ed08fa) (w 0x2046407850b0a0e 0xa0a409c32f07c5 0xf8240ac3e10f4a 0xcbc1f247a18f42)) (q (w 0xc3c23a82ec902f 0x11d614a84bb096e 0x206625d81ad0969 0xa1240dc38709e9) (w 0x6040b7481d83ca 0x1364365481f8386 0x12ec0c0816f044e 0x1f9c0bd48218266))) (q (q (w 0x18421f81e50492 0x89c35886f90d96 0x1d0c37181630452 0x1b2a3f3c1571042) (w 0x1014116873b0286 0x5e40f281390df2 0x16d42a2857d02f6 0x18421f832f05ae)) (q (w 0x12ec35887430902 0x1f9c0c581c302c2 0x1d0416182df061e 0x1240ab82b1052a) (w 0x106427e841b083a 0x208621f88008fcf 0x1a9c158832f00c2 0x1bba412c3bb1047)))))) (q (q (q (q (q (w 0x209e161830f0976 0x8a40b781c3104a 0x20a60248133052a 0x208c413c295104d) (w 0x124099816f0386 0xcbc3dd48238776 0xeec416c2b11057 0x1dde0608776905f)) (q (w 0x3dc1b487790ac5 0x18f405083a904a6 0x196408c80e101d2 0xc5440c819b0eee) (w 0x1841618319061e 0x1c0c35486c30e0a 0x66a070c2b1052a 0x46c074862f1032))) (q (q (w 0x158e3f184ba81ef 0x3dc31c864d0492 0xf8c1f083310752 0x134a3f1c5990bb6) (w 0x1fe43f142398472 0xba418783150232 0xe5415882950586 0x1843bb47e387b6)) (q (w 0x13643fcc6a50caa 0x20c418c87e29063 0x89c41780e10586 0x208c0b482210446) (w 0x4cc15882950776 0x10743f388290092 0x17942da40e18832 0xb5c3f3c57d0fc7)))) (q (q (q (w 0x79421f832f02f6 0x8bc26c86c09053 0x157a070c0e102c6 0x20c606f855f8a8e) (w 0x1b8411384d90d91 0x106427080e11036 0x20ce05c80dc81c3 0xa41ac0a30c71)) (q (w 0x37a29ac5350a66 0x18441447738ee6 0x1ad437e8759106f 0x20ee21e82d49073) (w 0x37241ec0e90229 0x135c070483f80b6 0x20ee030883a81c3 0x17ea420c29f0d9d))) (q (q (w 0x2e406c48438b12 0x15e63b78578908b 0xb5a2bfc5470afd 0x1843b7c32f087e) (w 0x151e2a38594908f 0x18436188290dad 0x212614d84068b2b 0xb522c2c5850311)) (q (w 0x10f43ac484b80c2 0x1843b782d5109b 0x21462dd82dc909f 0x214e19780610d79) (w 0x1784300c6030c01 0x215e3fe82d090ab 0xcbc14f843907ca 0x10e416848598d6a))))) (q (q (q (q (w 0x13e413c485b853e 0x70c0c0819b02de 0x217609984bb1032 0x18462c886110aad) (w 0x142c10981af02a1 0x14f242fc4030066 0x11dc42f453d82fe 0x11c426d883890c3)) (q (w 0x54a431c27d02ae 0x21962858213035e 0x1184176886110c6 0x9f429e84d309ee) (w 0x5fc09982b1052a 0x54c0c5816e90c3 0x5fc099822d0452 0x4cc42f886482a7))) (q (q (w 0x136c37e485f82fe 0x1c3ef415382a6 0x874108853d02a2 0x11dc17684f709a6) (w 0x217c22d81b302a6 0x124099829510c2 0x138427a837102fe 0x54e15e841b0832)) (q (w 0xa7c42d884f0d79 0x177c2a085b11072 0x15fc0bc421187c6 0x213c21e853d8b6e) (w 0x10fc29e876e8fbf 0x14f6354870500c2 0x1a922cac4df0b29 0x5fc113859509be)))) (q (q (q (w 0xb422cac2b102ae 0x20dc377485f8fc6 0x1a9c15881390a7a 0x146c28b817f0b2a) (w 0x19a0a9c15702a6 0xa7c3ef453d804e 0x1b3a2cac0611072 0x1b0a3efc4db09be)) (q (w 0x136c3c6486189be 0xb4c42486fc90c7 0x16ca424c32f10b6 0x219e2ad88658c06) (w 0x20d2424c0df1092 0x24c10348358152 0x21a626f86c08127 0x21a2435c86701bd))) (q (q (w 0x1a9a436c22f02c6 0xd62437c6db106e 0x177414d853f0b8a 0x28c42c83e5080e) (w 0xcbc41b86370746 0x8ec07486528b8b 0x11f4108819b0782 0xd3c28482ed101a)) (q (w 0xa5425082b10992 0x84223ec6bb101e 0x134c1d98501080a 0x874278847d0f12) (w 0x5a440882210446 0x12409984e1052a 0x171419784a1057a 0x20dc35d84190836))))))) (q (q (q (q (q (q (w 0xac443782b102ae 0x55c437421182ae 0x2a4424447d8562 0x171615886a900c2) (w 0x11f42e282270d85 0x54c20d84190422 0x48c08b421190da 0x37c1e088350caa)) (q (w 0x5ec0f3862107c6 0x15142ef855b0afa 0x16cc2da85410a86 0x10fc030876f0b62) (w 0x48e19781570d4a 0x11f6030805d0c3d 0x16ce030886b0edd 0x72409180a90d4e))) (q (q (w 0x8b4114816f0396 0x146c27a837306ea 0x4cc27082b10422 0x48e43684190092) (w 0x142a108c4790809 0x11d623884750356 0x13dc27c82ed0336 0x20e40a185948b6b)) (q (w 0x11d435e86d70b2b 0x13e4176819b101a 0x874269846109ee 0xa542788229044e) (w 0x1e240ab81330562 0x106402484e1052a 0x5a415e841b083a 0xbb4406859488eb)))) (q (q (q (w 0x89c3b286bd0dae 0xdc427a851b0a2e 0x17161588295069e 0x134c28084050b29) (w 0x89c10e86bd0dae 0x55c27a851b0a2e 0xdcc1ba84748b2b 0x138415885c50b2a)) (q (w 0xaf420d841902ae 0x8b4049839688eb 0x124099816f032a 0x83c283409389ee) (w 0x134c04982330b2b 0x12dc23882ed09ee 0xa541b984f10dde 0x65c15e841d09c2))) (q (q (w 0x124099816f0386 0x54c436812308ea 0x1bba049c4190836 0x24c1b9c4f50a2e) (w 0x48c23a841909c2 0xdca049c15310da 0x48c23a809306e2 0x1064270815310da)) (q (w 0x14b429580028127 0x89c26f86d88247 0x8a438341538de2 0x11d635f883706e7) (w 0x24e26b809302a5 0x15ea295c2270de1 0x180e2ad85c58c06 0x4e40a184070eb5))))) (q (q (q (q (w 0x1d9626b81528d77 0x20463b2851b0db5 0x4e40a184070df9 0x204411388609093) (w 0xbb2408c7650a36 0x182c2ac485981d6 0x1a92436c59d10c3 0x1b5c3608163106e)) (q (w 0x20ca437c1570562 0x46c0408395009a 0xf8c19083350c46 0x17242a485550bb6) (w 0xeec3f486ef0cae 0x2072026c3db0562 0x166437786a704de 0x1341c085c90a92))) (q (q (w 0x5bc0e581c90386 0xac4113863b045e 0x137c43780490266 0x24c3b285171022) (w 0x7261dd87a0809b 0x136158804d0746 0x1340e5c2270dc5 0x145c40884df10de)) (q (w 0x207a026c0930eca 0x118428143818266 0xe3427a481188b6 0x24c20c84e1009a) (w 0x1b8a026c3db06aa 0x207637c80938452 0x1be240fc0c10cad 0x21be37b83871046)))) (q (q (q (w 0x1d0a438c2950585 0x12ec439c6b1106e 0x21d6158830f057a 0x21d4438881b0dc1) (w 0x13420e804902ae 0x208a43bc41909c2 0x21bc43b882386ca 0x10740e1816102d2)) (q (w 0x106427084f5009a 0x21e60da826490ef 0x141c281880f046a 0x124c135884290f7) (w 0x210e28785130382 0x28419880f70c99 0x15542ed80df07c6 0x67442186130a92))) (q (q (w 0x46443d84f90336 0x1843bb866b022e 0x1a7436b86bd0776 0xc3c18a84bb0ec6) (w 0xb0c17482ff0632 0xd9420682b1052a 0x5bc1108223044e 0x1064024813310ee)) (q (w 0x15c06f40f7883a 0x3da43ec0a50c27 0xcbc41040f7905e 0xc3c25d87051043) (w 0x1aa403083bb0586 0xd94158829501ee 0x3de20e84190092 0x6a410884dd1071)))))) (q (q (q (q (q (w 0x199243fc2010dae 0x1fe4030877709ba 0x9fe050827e9103 0x132443d81191101) (w 0x21fc25a885d08de 0x5bc110822302ae 0x1664143487f8266 0x141c2e4823d0a92)) (q (w 0x1af442e84c90fd2 0xc64187831510fe 0xac414a82c305d2 0x106c0ea804906ca) (w 0x4cc43b816f044e 0x138420e84190092 0x46207bc82f01ee 0x1ddc264865910f6))) (q (q (w 0xc64187831510ba 0x1aa438280610586 0x88441780f70e06 0xa540b782270446) (w 0x107402481330562 0x21dc20c84e10836 0xd9441340f786ca 0x3dc0b18181105e)) (q (w 0x3de20c841d0092 0x58c0c0c04d0dc1 0x20bc1c386e2905f 0x13840b184f501ee) (w 0x16d439a482f8832 0xaf41b8883709a6 0x1ccc37b86af071a 0x55c1ed82b1052a)))) (q (q (q (w 0x87420d841d0832 0xdc6024813302de 0x1984322826f04fd 0x46411e880f0286) (w 0x11bc43d85070e76 0x1d0c42e84b50992 0xc5443a883703aa 0x1d043658319061e)) (q (w 0xe1c37c86b110e2 0x89c111822106e2 0x21dc07b882f02de 0x1240ab81330562) (w 0x13d4026841b083a 0x1b8a07bc41909c2 0x13d41c38827104a 0x8c411483810dc2))) (q (q (w 0x106402484e101ee 0x1aba07bc04d083a 0xac40c08163106e 0x1bdc28b873502ae) (w 0x60602680f70a36 0x1fb213fc3bb0dc5 0x138414a83870692 0x9fc1b8c0490266)) (q (w 0x21cc37c427f8766 0x12d60ab82b10703 0x12d415e83490f11 0x58c02482950446) (w 0x12d41c38380896b 0xecc1dd827f02c6 0x145c28d81570562 0x1ac08d810484ff))))) (q (q (q (q (w 0xcc4326862f101e 0x37c1f180970142 0x16d63f585550bb6 0x19aa3f6c4f101ed) (w 0x173a2dac7770b6a 0x20963f480a11062 0x16d40cd80e90c9a 0x1843bb866b0232)) (q (w 0xc5441686bd0dae 0xd9416182e90632 0x213a174c2b1052a 0xf8a2dac06110d6) (w 0x1af4197843910ae 0xa6c15388390b6a 0x13dc04b82ed06b6 0xddc269835d08c2))) (q (q (w 0xba425a8381062a 0x55c09982b1052a 0x145c28d841b0092 0x58c07b818104fe) (w 0x874110822302d2 0x1b9a174c4e10fda 0x12d6360837789ba 0x1a4062808901e9)) (q (w 0x14c4177854b0aa2 0x16042c182ed0a5a 0x78432b818907a6 0x174137826b04da) (w 0xa0c143801d006e 0x168410680d901be 0x15142b285910ab2 0x177c2f1853f0a82)))) (q (q (q (w 0x28419783e30bba 0x1bbc15e8371048e 0x19dc37586ed0d82 0x9fc31d82950dc6) (w 0x137437e401d8a2e 0x146c00e86da806f 0x1e141a486e2803b 0x1240998295003a)) (q (w 0x1a641586ee803b 0x9fc28b82b1003a 0x7607b82e90302 0xe1c15880690dc5) (w 0x145c13f82e9003a 0x1f0a00ec18101ee 0xa541618069870e 0x15242d7884e8113))) (q (q (w 0x1fa400b85c90556 0xd741b1834d0536 0xa5409980490f7e 0xac40ab81730702) (w 0x146c04482bd09e2 0x4cc02487bf0a2e 0x3dc0c0801d052a 0x9fe113816e81eb)) (q (w 0xaf41c083bb0f75 0xac435e8089065e 0x4cc02487bf02ae 0x7407a822f052a) (w 0x3dc28d85170302 0xb0c17384fb003b 0x101a044c049052a 0x208c1c040f58556)))))))) (q (q (q (q (q (q (q (w 0x3d424184b90a52 0x224269834d002e 0xac4116820f0426 0x107420c815709c2) (w 0x7411781330836 0x70c0ca818b07b6 0xb0c18782df02d2 0x2260248197052a)) (q (w 0xd243c2822d04cd 0x4cc14a8089070e 0x6540c5801d0092 0x1243df80688113) (w 0x21d207bc2950266 0x55c278886f1046 0xb0c026841d0832 0x5a0c0c049052a))) (q (q (w 0x13441a682190066 0x6043df835d06c6 0x8bc14a81330092 0x3dc04481690386) (w 0x21b406e4089845a 0x60603080dc81ef 0x4cc117808904fd 0x135439640898092)) (q (w 0x83e11386e0832f 0x1cda044c04d0112 0x224364801d09b2 0x29406f404d809a) (w 0x50c21e817884cf 0xba626c86f084ff 0x12443842ef803a 0xdc41c387f086e3)))) (q (q (q (w 0xdbc3cc83e286e3 0x120e43380dc8703 0x7425cc4d906e5 0xaac1b1452d85de) (w 0x9fc04b875b0a63 0x15242aa857501be 0xd343f480170b92 0x8e403082b1052a)) (q (w 0x13c4110821d0232 0xeec33687750172 0xc6418a80610eee 0x4cc27082b105ce) (w 0x13420d804902ae 0xbbc0b186bf0ed2 0x1d6a08cc01d0e8a 0x464161423989ba))) (q (q (w 0x1d6a08cc049052a 0x83413f86bb054e 0x14fc2a185910af6 0x1fbc2ab855b05da) (w 0x91c05084d301be 0xdc4030864f043a 0x46415e83870692 0x138414a87690d7e)) (q (w 0x106402481570266 0x58c026801d0836 0x46626c852d05de 0x9bc20dc3c10a25) (w 0x14fe1dd86b08a5b 0x15061a6820509a5 0x2522a1c39b0391 0x81404ac0ad01ce))))) (q (q (q (q (w 0xc00c8017069a 0xb742dd86090a66 0x7241d483a50c72 0x2e405e80c30a86) (w 0x1841dd86c10eea 0x1b1436986a50ff2 0x46436586d90ce6 0x12414a82b10266)) (q (w 0xbfc0268089003a 0xbbc36040e7857a 0x39e04480e702c6 0x193a177c22b08e9) (w 0x19b408b811b104a 0x12ec40c877703fe 0xbbc35f876b00c2 0x5a411482210446))) (q (q (w 0x1b643a286f10456 0xc6415e80e701c2 0xac40ab8315061e 0x22400e841d0832) (w 0xa5440d82c281c3 0x7fe41885e681cf 0xecc1ae83e1012e 0x88c352878900c2)) (q (w 0xb0c1c383490456 0xea43608049052a 0x46436c83710c72 0x3840738089003a) (w 0x13840248419009a 0x1363d283e4803b 0x15d2044c4dd0e59 0x145c25d40e18c2a)))) (q (q (q (w 0x8861a6835c8233 0x1b82161c4df0ded 0x137c39442ef89be 0xdc626b86e085ff) (w 0x1b2220cc1e3050d 0xc6442c447589ae 0xa543c18117022a 0x101c17d8404822b)) (q (w 0x14ce3f382d48977 0xa1a2a2c34906bd 0x9bc2894549849e 0x180c06f454b878e) (w 0x1566030843f02f6 0x5ea2b2c2bd0719 0x160e21f857b80c2 0x164615a83c706dd))) (q (q (w 0x2022dac0a30c75 0x121c28745bb80ea 0x143c3da84aa8b93 0x178e30586168bbb) (w 0x9ee0c5818f04f5 0x138422183f50849 0x1e0e1e683788d77 0x1e161a783c906f1)) (q (w 0x13ac065835106fd 0x1e6618b849c8f13 0x1efe24784910f79 0x1ede25287b70821) (w 0x10823f6c77b05a9 0x182c2ff47ef87ea 0x1fe62fe84aa8fe3 0x129240cc4870821)))))) (q (q (q (q (q (w 0x178c2f54823890e 0x209619b83f08bc7 0x209e19b83cd07e1 0x17a2415c3c907d9) (w 0x1fc42d840e181c2 0x8ee074823a8b63 0x1cba2f4c46f0a09 0x104a3f8c735090e)) (q (w 0xecc08b482d890e 0x20de17c83f2905f 0x45a11bc2370005 0x121c3ca483980ea) (w 0x213e2d882d68f2b 0x216619984870956 0x1e561e3826f0f29 0x21760f281e30c5d))) (q (q (w 0x8022d1c5a50b45 0x182c2f5486b8352 0x96c12a819a8bd7 0x18940f3870484ab) (w 0x15a62d285688c17 0x18ea437c3fd0a05 0x1022439c6f1049e 0x55243ac503098e)) (q (w 0x21de098802b0362 0x13ea103c135040d 0x117424f446188c2 0xb1614a82c4893f) (w 0xd4a1fbc29907ed 0xa4c1564353852e 0xabe14982ae855b 0x5c20b7c13302dd)))) (q (q (q (w 0x117424e41718266 0x11fe22d847e893b 0x552240c45b0901 0x4c40a841558262) (w 0x13ee271881a82a3 0x11b222ec45d0f31 0x4bc0ae446d88ae 0xa9614782a482bb)) (q (w 0x124a15dc2910575 0x4b40a5449388b2 0x164606085908297 0x1dfa08ac11f0229) (w 0xf14184477f85d6 0x1e6622c87be8613 0xa3dfc43310b1 0x14bc00145398a72))) (q (q (w 0xe29b80028a5f 0xb720c4c5810311 0x16f416e45378b72 0x16e62df82dc8b03) (w 0xc3216ec5c105b9 0x17441c8430d8b86 0xc3630a830c8723 0x15721c8c6150721)) (q (w 0x17942b3455d8bca 0x15362d2854c8acf 0x14ba0c4c60d0311 0x183c29b452f8c1e) (w 0x169630485a88a6f 0x1602001c5f90005 0x17642ea45818bf2 0x14e62ec85388b53))))) (q (q (q (q (w 0x15ca2dcc5d90b71 0xb9400b45738b2e 0xa5e14b801685cb 0x5a149c293002d) (w 0xa3400b45978e3e 0xa5614a8016851b 0x5a14cc299002d 0xbac00b42e185c2)) (q (w 0x16f6356801685d7 0x5a2dfc717002d 0x1bd400b45c18e16 0x174639380168b87) (w 0x5a2eac723002d 0x1b7c00b45d98e1e 0x17e638d80168bcb 0x5a304c713002d))) (q (q (w 0x190400b460d8d8e 0x5600a82ec802f 0xbb2307c68305d9 0x44176400b8016) (w 0xbb634d860e8023 0x165a1fbc13707ed 0x1a0414645978d32 0xa6609b8298851b)) (q (w 0x16fa2dec6710b79 0x1a1c2e045bf8d26 0x170e33e85c28b83 0x17522e8c6a30ba1) (w 0x1a2c2ec45d58d3e 0x179633c85e48bb3 0x18222fcc6970bf1 0x19d430646098d1e)))) (q (q (q (w 0x5e31a80168c1b 0x193a307c2e30efd 0x109230ac2470492 0x99231ac16309d2) (w 0x140c25e84f903f2 0x1906227846f0a16 0x1a0e23f81b50a0d 0xd741b182fb0992)) (q (w 0xad4368469b8f0e 0x1b5c24386d08d5b 0x92412786388d8f 0x1a0e34185028dbf) (w 0xdfa37ac33707d1 0x28c1ac470b8172 0x1c4e19782d88e1f 0x1f1a38bc1b308fd))) (q (q (w 0x6b62858507035a 0x1c6e23184850949 0xb7238fc3b70a25 0xdfa391c327065a) (w 0x27c06f47278992 0x12ac28683e28eff 0x206e0f282868f8f 0x216622b84590949)) (q (w 0x5de097812d02ed 0x13dc1e9834f1015 0x21ee2af86069017 0x1f1e2f386070f8d) (w 0x154e06280030aa5 0x17c62dc85f108d9 0xe6443fc3b707c1 0x220e03881169103))))))) (q (q (q (q (q (q (w 0xd72001c0030a9d 0xe7443f454f812e 0x1b617e806c90ff 0x14e2442c0b306b9) (w 0x21ec25348878132 0x4400a85c290f7 0xa7c16c48898016 0x118c251488b80c2)) (q (w 0x223e19683e4911b 0x372138c2710a25 0xe841f248918e16 0x143628682849127) (w 0x22560dd81bf0a21 0x6ee0dd81bf0a29 0x162a0dfc4930a1d 0xa3c41d41898312))) (q (q (w 0x4b40bc458b8522 0xc0554897825e 0x15405380de8007 0xc1418584108157) (w 0xc2e29a858c860b 0x5e2072c0e50215 0xc8c428410b80c2 0x27404c83ae8b1b)) (q (w 0x21442c085350ba6 0x86426585069133 0x227622c850e9137 0xb5a44fc26b0a25) (w 0xc0c28748a180c2 0xa0a451c3bf07c6 0xc8c16b48a584d6 0x22a60438002914f)))) (q (q (q (w 0x392455c0330525 0x442df40e5837a 0x5f20dec00b002a 0x22aa456c0df0c06) (w 0x34411248ab8262 0x1c0e3818888915f 0x2292444c77101b9 0x7742c348a58486)) (q (w 0x5a421048b183ae 0x442ec48b3892e 0x1d063a080150016 0x1ff61f187fd05b1) (w 0xa0a45ac0af06b9 0x1ffc1f248b78b46 0x22e63cf82828fff 0x37a44fc89f0f79))) (q (q (w 0x121428748bb90da 0x107c0e6819a917b 0x11cc26384f9084a 0x141245fc50b0a0e) (w 0x125c213450589f2 0xde402380d49183 0xd241c388b506fa 0x136c37040d589c6)) (q (w 0x89c37380d51187 0x231614d82d481ab 0x156c05a886506be 0x33c15880dd052a) (w 0x22d41be83790172 0x230c2718349070e 0x1b9c33c843d01aa 0x1b6a06ac061044e))))) (q (q (q (q (w 0x2c15748c7844e 0x1b9c26a86f09193 0xc542af88909197 0xe4c28983d90c3a) (w 0x165426948918766 0x13ec22383f71122 0x195c13788cb0a2e 0x1bb436d84e307b6)) (q (w 0x421fbc3870692 0x2d410a85e50f9e 0xf54465851706ba 0xe1c45a83f707a6) (w 0x1b9c46186ed0692 0x35603080d5044e 0xfde1df83b70b71 0xd242cac38706b5))) (q (q (w 0x1c2e158870a9123 0x22d643282b11075 0x1f3a3d2c7a507c1 0x2132465c51704c2) (w 0x180c06e484d887e 0x224443288c48c07 0xac405c80dd0ab6 0xd241c3837906fa)) (q (w 0x2336271884d041e 0x233e26d82270dcd 0x233606a8061119a 0xcbc448829b0ff9) (w 0x234411386ee91a3 0x233c030884d041e 0x35606a88cd0766 0xf82107c4db0e69)))) (q (q (q (w 0x1dc41f148cd8752 0xe8437848cf81be 0x35611680d491a3 0x5e05980b5002d) (w 0x1b9a469c4db0c91 0x235e37088d589b6 0x174200bc0af002d 0x173417648d989aa)) (q (w 0x236e14c8295026a 0x109420f81cd02dd 0x2376057835e82df 0xa5a107c20f0eb1) (w 0x1e6c28748df86a2 0x1fa470c3e10f37 0x20ca471c1f500ea 0x3540e548338abe))) (q (q (w 0x72e13787d081ab 0xde2472c3130939 0xbec15748e78562 0xc1618283e291d3) (w 0x10420c4c18903d5 0xc0e18283030602 0xb46148828f05a1 0x96040802500fd)) (q (w 0xc1620b83170589 0x140a20bc33107c5 0xad43df48eb88de 0x1f6e3ed83e091db) (w 0x1240e6841d02e1 0xdf418a82c482e3 0x138c1a8837f083b 0x12ac42a83e491df)))))) (q (q (q (q (q (w 0x107c00e842091e3 0x23ce1fa8404803b 0x23d622183f50805 0xd241bf48f788c6) (w 0x2d405785bc91f3 0x23f60b686ba91f7 0x72387c29f0e1d 0x23fe270844307ea)) (q (w 0xdac05e80c3046d 0xc24186490185ba 0xc263bc848b0566 0x121c2e487b50945) (w 0x240e02e88ec861b 0xdb23e1c3850f85 0x16bc16b49058ef2 0x1fce3f985c8920f))) (q (q (w 0x134a484c0d311f1 0x137438a490b87ea 0x243e26f8708921b 0xc61ad803106b9) (w 0xd62488c38b06b9 0x23fa1acc0a30746 0x186c2894913890a 0x245e273837e922b)) (q (w 0x142a48cc1b302a1 0x974283491b84ba 0x247e2008360923b 0xe1c490c3490061) (w 0x24962d182869247 0xfc2493c5190f89 0xc541bf49298672 0xe1c1be492b86fa)))) (q (q (q (w 0x1464283492d89c6 0x1ea61c487a8925f 0x13d2498c4e109e9 0xfa2499c4e1088e) (w 0x110c49849358a46 0x24e62d18284926f 0xdf21f8c12107e1 0xe1c49dc379008e)) (q (w 0x13d249ec4e30692 0x24fe27183890a46 0x5424a0c46f0809 0x47c1f6447b88f6) (w 0x251610984049287 0x13d24a3c3b307d1 0x1e1c1b184c307fa 0x24444a5c69b1293))) (q (q (w 0x11bc23882ae929b 0x254614887e8929f 0x2452037c06f022d 0x24ea084c1090ace) (w 0x141a2b3c4bf0992 0x20dc285491581f6 0x14162378504906f 0xa523ebc3c90fad)) (q (w 0x132428149539276 0xbdc17c895586b6 0x256608f83ea92af 0x12aa40cc42d1031) (w 0x24324adc1e90666 0x1f8c168495d889a 0xa4421984110bda 0x79425542d1890e))))) (q (q (q (q (w 0x257e3ce85148bdb 0x6224b0c2610f71 0x12da0c4c71d0cfe 0xb141bc467f8932) (w 0x258e1a7837c8e3b 0x133420389190805 0x1ece3d982249233 0xf624b2c4eb0449)) (q (w 0x6c40a8496785c6 0x14ec30d854a92d3 0x2c00a85c092d7 0x237a399c7330022) (w 0x139c1bd837d0582 0xb04038804a91bf 0x125c0f784b68097 0x9e2038c50b101e))) (q (q (w 0xe2c27a427989d2 0x25be019815092db 0x10144b8c403035e 0x11bc3dc8503098e) (w 0xe8447049738a2e 0x97428f850a92eb 0x1f5e1a787d692ef 0x5da4bcc3bb06d5)) (q (w 0xad40f2841501c2 0x110c22686950d3a 0x19ca20ac12f0856 0x1e2c2a5497b89b2) (w 0x25fe26c86a092fb 0xda24bec97d0b31 0x104a164c3e30592 0x7942c1898181c2)))) (q (q (q (w 0x18415a87769307 0x261619787fe8eef 0x42a20dc78b0835 0x1fba085c12d025e) (w 0xeec287412d82d2 0x261e11386768fdf 0x1272025c0630095 0x260444b4989863e)) (q (w 0x19bc34a8061090e 0x10ac09784510886 0x20b6097882c912f 0x25ea460c1611181) (w 0xc5c438497b930e 0x20b434a49818842 0x20b61cf888e8d2b 0x223e4c384df0ce5))) (q (q (w 0x19da1efc3bb07bd 0x1a1428c896d09ca 0x262e4bd86a1111e 0x10fc34889730d39) (w 0x19cc097810b04fe 0x42e3378061130e 0x25cc097c4dd0d21 0x1e8c1f1832f0d3a)) (q (w 0x8ac1dd810b0afa 0x1a844c386730cee 0x42e4c5868d12f6 0x9fe4c384dd0ce5) (w 0x261c3398451025d 0x1054085498b8216 0x42c13f86908217 0x42c114867a8217))))))))) (q (q (q (q (q (q (q (q (w 0x42e33b898b0cde 0xa0a13fc31107e5 0xbcc1d7441584de 0x4b6274812c9317) (w 0x25fa11dc2030475 0x26364c386730a2e 0x263427d844d025d 0x223c34289870ce6)) (q (w 0x1a42097c10b0d12 0x1a2427d84dd112e 0x19cc097869d0216 0x146c4bf488f930e) (w 0x223e4c38673111e 0x1a3419787c70509 0x1a36097869d0a32 0x137434884430d29))) (q (q (w 0x1f54085868909f6 0x261c33981770aea 0x1a34097869d03ca 0x5dc2e2857f0b3e) (w 0x1a84097869d03ca 0x10fc447867b12f6 0x19da085c12f0d3a 0x42e085866f0456)) (q (w 0x19cc08584df0d09 0xcc156410b930e 0x5de12e87ce825f 0x5da337c3491259) (w 0x138400e41778a3e 0x19ce27187a8803b 0x242233bc4e11215 0x33c025467b89d6)))) (q (q (q (w 0x1a1622488c08097 0x222a344c00d11dd 0x115c2f8468d887a 0xc261e283088be3) (w 0x109a038c44900e1 0x25ca211c4230982 0xc941844427889a 0xe641cf82dc8613)) (q (w 0x42c04f88868983 0x226c264891e8d23 0x2cc13085070a16 0xd8401988e88d2b) (w 0x1f1444d850b0992 0x12f234ec0b304c2 0x3ba350c47303f6 0x40c0828007023e))) (q (q (w 0x1f12077c87702aa 0xbec285410389ee 0xad405e836c82ab 0x3e607c80d88f53) (w 0x42c0f581890615 0x7ae15a84108313 0x142a0dec7570379 0xdaa12fc47304be)) (q (w 0xad41b6430b817a 0x9fe13f83ec86db 0x17c23e2c38506b5 0x68e25184ab0346) (w 0x143a3cec79d0b91 0xce400547cf8786 0x11e42814877867e 0x13341b048878d06))))) (q (q (q (q (w 0x223e06080dc9117 0x225e1f182f307c1 0x2306271851709e9 0x1e62421c10b1085) (w 0x42c09147998216 0x14be085852e8247 0x14d211bc10b046d 0x42c29c45358216)) (q (w 0x161e08585868a73 0x16122c4c10b0b11 0x42c2a945858216 0x227e085889e8aa7) (w 0x22c23dec10b0f79 0x42c44c48b18216 0xe08580029133 0x2402454c10b1151))) (q (q (w 0x2b42de410b8216 0x16062c085d291df 0x14d42fb45d39316 0x1fa418382b70926) (w 0x22dc30e43078eda 0x392296c26f0a5a 0x14e429a85870ac2 0x158619784aa81cb)) (q (w 0x5400580110c11 0x8dc16e45f78e9a 0x13ac065837c8e9b 0x132c28148b786a2) (w 0x242605086429203 0x30407c490b8152 0x62c0ca8264923f 0x5941608424925b)))) (q (q (q (w 0xed4428416589ce 0xa743a649738772 0x1d360ab8428853b 0x5f24bdc04110e1) (w 0x157c06d497f8286 0x24f41a4871c930f 0x11ac3de498b89c6 0x2636158842288d7)) (q (w 0x25be202896f0805 0x64622f845b0322 0x162222dc3490f89 0x1db222fc23f048a) (w 0x8ac37647c58ef2 0x64426e8756931f 0x263c37682270daa 0x1d5e24885848323))) (q (q (w 0x263e13480b90449 0x5f24c8c0c10ee9 0xecc3b6499380c2 0x12602482c4932b) (w 0x1b524cbc20b050d 0x1f540f546d589b2 0x266e197879c9333 0x1de41b6499d8776)) (q (w 0x268629c8570933f 0x20624d1c2af06b5 0x172c3b649a5856a 0x269e1dd87ef0c2e) (w 0xf7a3cec3c10f39 0x1e9414343df865e 0x119c23287bc8f4b 0x119e45d828688cb)))))) (q (q (q (q (q (w 0x22823fac7f50b91 0x17ac0f549a98b62 0x1fd615a87f48bd7 0x6460c884ef1021) (w 0x13be14387e502f9 0xa020ffc1ff102d 0x1b52140c77d0f5a 0x6443b486ed044e)) (q (w 0x10e02182c48323 0x1b561df848f0a1d 0xda2376c0211151 0x22c23b4c2b50786) (w 0x7740be47e58a72 0x31c04a413f827e 0xf9204ac34d040a 0x204619482d905ea))) (q (q (w 0xb624d5c26b0a21 0x30c11b49ad80c2 0x1e2c2e449af817a 0x26ce3d188129363) (w 0x26d6136826b0b0d 0x25e2298c0b10a61 0x125c21149b78ef2 0x6e40ae49b982d2)) (q (w 0x25820bcc17902fa 0x61c0ae41b98a3a 0x9140a3820c92c3 0x26ee0b68424828f) (w 0x26f600d801f02f9 0x26fe09d82450419 0x1b6a4e0c48d0a29 0x16124e1c63b04ba)))) (q (q (q (w 0x25a20ecc1df03b2 0x944106402b8056 0x131c20141df8276 0x25a6220840284a3) (w 0x25a24e2c47902a1 0x1b443c686d707ea 0x6440cd478d8d9e 0x20260c888088337)) (q (w 0x200a407c191101d 0x64408a48038322 0x9560c88254822b 0x2a402c1911009) (w 0x6440d6400b8322 0x460c88010835b 0x22fa00ac1910029 0x64446448bf8322))) (q (q (w 0x1c60c880709193 0x52a0c8c19110ed 0x2c30641a7834e 0x25a60f284ac90ef) (w 0x271e00580150bc9 0x17424e4c4870bd9 0x442fc49cb802a 0x21da4e6c00b002a)) (q (w 0x129243bc0150022 0x542de49cf8c02 0xbe428149d18016 0x275605486c093a7) (w 0x272e00580111395 0x275e11f82450b0d 0x7e60f781f90335 0x40403580e90335))))) (q (q (q (q (w 0x66a035c80f020a 0x142a074c27704ea 0x444e84101835e 0x6be00889c6820b) (w 0x225c4d7830105b9 0xeec05383e31102 0x22c30642758522 0xa76150829c8523)) (q (w 0xa8628e833707dd 0xc06074883d0335 0x1fb615a87ed06d1 0x23ac227846f04a1) (w 0x20f64c0842484a3 0x117421049818896 0x215642a84aa938f 0xda24e8c0c30a71))) (q (q (w 0x14ec3d1836b04ea 0x276630d85c884eb 0x172428789130da1 0x5360a682108b93) (w 0xfca489c4970841 0xa824edc51d0686 0xacc48342a187a2 0x147447549dd8612)) (q (w 0x11bc227840493bf 0x278e23c819a93c3 0x181a3f6c3b30fd9 0x203415649e58b46) (w 0x261e4c385ce901b 0x17924f3c4d70de1 0x11a42354085810a 0x11ae26b86d888d3)))) (q (q (q (w 0x1b3a4f4c9e50509 0xab440149eb89b6 0x27be43282d693db 0x27c6115822f0d81) (w 0x17ac30b49f389be 0x31c06685d08bd7 0xad4482890693eb 0x128c14d88f6920f)) (q (w 0x1740f4846691ef 0x27e613b822493ef 0xa0a4fdc33d07e5 0x20c42e348bb9176) (w 0x114c225875e8b8f 0x260627089809063 0x7de0fb81ed0335 0x1f2a4fec1e1050d))) (q (q (w 0xf1c48f49ff84de 0x80c489819a923f 0x13a40748225099e 0x280e49286069403) (w 0x1a16342880f117d 0x1a7a45fc80f0a0d 0x724f0c13113c2 0x15e40be48bd917a)) (q (w 0x1ba422186e68af3 0x111c2268752940b 0x1b9c22686ee940f 0x21c40e686ba9413) (w 0x117447e4a0b893a 0x2836300856091fb 0x283e114822d0d81 0x55c35d4a1189be))))))) (q (q (q (q (q (q (w 0x261c1b64a138562 0xa76147829c86db 0x137c4c3c8c70d85 0xc9c44c4a119422) (w 0xf8c4168881009e 0x157c05380dd0fb6 0xdac3bc85db0b9e 0x137c36847db8776)) (q (w 0xe560e88394905b 0x220620189c5080d 0x4b2022c0450849 0x271c21241c7838e) (w 0x6b60f881ac9133 0x13140cd83950849 0x8320f8c203043a 0xbb40cd43958c22))) (q (q (w 0x13e400e8497092a 0x11c423984c709ee 0x1846239819a898b 0x131c27c88b30a16) (w 0x7d42dd49c58a0e 0x280406688708b77 0x47c0b482a10846 0x70c25b42a1901e)) (q (w 0x8ee11d819a8387 0x1f7a0e1c1cd0385 0x6a420247df884e 0x125c15041a992de) (w 0x4ba150c80f04c6 0x131c201840502aa 0x113423785170bd2 0x17a622088f2825f)))) (q (q (q (w 0xfa245ec4c71179 0x133c0f848f387a2 0x16c45641f181d2 0x278e27c89e2942b) (w 0x142423c80e90475 0x285e23b85028477 0x195a50cc5b91369 0x23fc3744a1b84de)) (q (w 0x37250ec485090e 0x10d40ae4a1f809e 0x26d40d2817502fa 0xa1c29c826d0ae2) (w 0x15f406180d7050a 0x27405387db0b42 0x28440f284fd04ea 0x18446742758776))) (q (q (w 0x1a0e17c86828fb7 0x118c158884f094d 0x4b44b786bb090a 0xfd4221818b02d2) (w 0x2060928080894f 0x2433b82ad1231 0x142a427c443026a 0x278e407850713c6)) (q (w 0x1f6a341c6830a05 0x11c08a4a21865e 0x11e24d86bb1416 0x4b24fcc16913f1) (w 0x203c0748169008e 0x285c283884f110e 0x33450540478886 0x9dc09682250936))))) (q (q (q (q (w 0x213e22184e102d2 0x24098880d1101 0x221e1568880901b 0x21c2233c06108cd) (w 0x1274210841f02da 0xd4c00388869417 0x99413c8a0b05ce 0x141c23c8477125a)) (q (w 0x8421a9c3f50a06 0x66a080c4790202 0x40426584f9109e 0xfd422184e106a6) (w 0x22743da885886a7 0xc2424587f888f3 0xa6c44047b5864a 0x76e0ed89d690b3))) (q (q (w 0x282e19783bb0fb5 0x1f9c3894a238dae 0x288a00dc01b137a 0x1b5c36286d304ea) (w 0x9f41aa83528fcf 0x132c42743538cea 0xd4c023c04713c6 0x1b3c119891f0caa)) (q (w 0x9f41b2835509b6 0x1b3428c86751422 0xd4e26f86a50fce 0x744310897b0101) (w 0xc8419986bb0936 0x129c0b4812d038e 0x8cc41a806113c6 0xd4c26d86cf0886)))) (q (q (q (w 0x10fc33a827d06ca 0x146450886d703ca 0x137c35287e70d9a 0xc844d485ec8103) (w 0x240c310812107de 0x1fd41d983c70caa 0x20436386d10d5a 0x7943f386cd0a32)) (q (w 0x137c36b86a5087e 0x27e2040c7df1422 0xb4036435389d2 0x129e1c2892080db) (w 0x22ca3efc13713c1 0xe1c4c547e789d2 0x1e3627e878c909f 0x11a2262c4470989))) (q (q (w 0x115c232446988ae 0xc9619289dc88cb 0x1a12421c89d1085 0x1a5434e44498892) (w 0x8ee407823a8d0b 0x273a34ac0611159 0x89c372469d88c6 0x101426385029167)) (q (w 0x11bc097844d0426 0xd5428b822711aa 0x248650586ee923f 0x126c1f7830f083d) (w 0x142c23b81af07a2 0x98408189e3023e 0x10824bdc3f50cf2 0x55c20286010e36)))))) (q (q (q (q (q (w 0x37c2ac81390ab6 0x138422183f50d2a 0x1a560f2843f00c2 0xa7416a89990b5d) (w 0x121c1e180bd0186 0x1ba415a87f506da 0xc9426d86e70d2a 0x89c37586ef087e)) (q (w 0xa765088061123e 0xc9621f84370ebd 0xa741b6c2270d4d 0x1e6c1f1429d8102) (w 0x142c27c86108e37 0x1e6e40786118a0e 0x1b02434c22b10d1 0x17406f491f8456))) (q (q (w 0x8bc434829c9317 0x132c112429d853a 0x20e418044cb897e 0x55c3d9430181d2) (w 0x20e649c85b68f67 0x1bac35382750ddd 0x4bc46a42758dba 0x9d42da826106aa)) (q (w 0x20411386e5044e 0x22c40ba4275853a 0x13e40d980ee82eb 0x984081850b1136) (w 0x234a077c519124e 0xa7404b80ef0146 0x1ba2051c08104ea 0x129432b848712f6)))) (q (q (q (w 0x15fc3c586070a96 0x79421f817d0aea 0xffc35386ef00c2 0x142c09c822708c6) (w 0x6e4130889b097e 0x16d2077c519124e 0x284404b80ef044e 0x40e19c83ee81df)) (q (w 0x20413a80ef0539 0x12343e840818146 0x3be1d987f48147 0x27520dcc5171265) (w 0x8bc14e80810456 0xbdc15640818102 0xa761e583ec84eb 0xfbe1fa89710bd1))) (q (q (w 0x121411282690a29 0x2e42128423099e 0x1e2c3f4836b0562 0xffe1dd84e90ef2) (w 0x27122a5c4c70a0d 0x21a628b85e989d2 0xac443489b9101d 0x263c06c48698fd2)) (q (w 0xffc2cc85550506 0x203c3f38169099e 0x17a627485e9047a 0x226e352843d0d9d) (w 0xeec16682cf0f75 0x1de42f382c8859b 0xb3406f85550abe 0x1e2c42142c98776))))) (q (q (q (q (w 0x119c2aa81dd059b 0x1f6c12380df0646 0x137435a864900c2 0x171409f8842859f) (w 0xc8c2aa855b0f16 0x1b3c03087db01be 0x10342f482cf0d4a 0x145c16483bb0942)) (q (w 0x1cb426e86c88593 0x17a6274896c859f 0x17a43ddc4dd0e8d 0x17a44b686cc8bd3) (w 0xb3e2748081059e 0x197c32182a11389 0xb3a150c4e90e56 0xb2622382c90a2e))) (q (q (w 0xb2434984dd0ce9 0x161a164c27d0466 0x3e2051c9b50146 0x91405142cf817a) (w 0x1ad22f4c1db047e 0x28843ac484389ba 0x1d62469c3bb09ba 0x26d4141475989ba)) (q (w 0x15c29c85e9124f 0x36406f81470186 0x179c2d1855f0a8e 0xd9429f82cf07c6) (w 0x1af419786b90d56 0x25b20a3c8d30d6a 0x1cd43a785478a32 0x1cb42a3874691a7)))) (q (q (q (w 0x151c359497189ba 0x282c352497b8d5e 0x6f20a3c1470dae 0x47c14e827f106e) (w 0x8f412386650c92 0x1684142828704de 0x146403080df0aba 0x137439687470716)) (q (w 0x51c040875903ca 0x31c30641bd9086 0x13242658031019a 0x9bc11e86550a0e) (w 0x1684142828704d2 0x156406f81570aba 0xe2c28c806103ca 0x1b2436b86a50d9a))) (q (q (w 0xb240408147037a 0xc8c50c40c7896a 0x1f3c3ed8515112e 0x179c2aa878b0776) (w 0x26fc03080df0abe 0x18406f85570f9a 0x23fc24287210ec6 0x16cc5098558819b)) (q (w 0x109c066814783ca 0x6f615888c4819b 0x146432f80470c85 0xfd4370872b101a) (w 0x1a5446940478886 0x138404080cd084e 0x1c6a066c0c70886 0x1af419783650a7e)))))))) (q (q (q (q (q (q (q (w 0x25ec00e8427090a 0x20406684e10886 0x1b5a066c0c707ea 0x151c21386cd028e) (w 0x1b2435284e10886 0x31e0638081019a 0x33637082290ded 0x8820a3c85507c5)) (q (w 0x8a41bb4221815a 0x1b0a25ac0370593 0x1c6e36086958452 0x179c3e4480d896a) (w 0x20323e4c0df0abe 0x8a437d480d818e 0x1384066896d0dca 0x1aa242ac4fd0f22))) (q (q (w 0x1f22462c6a70452 0x110c42a8705065e 0x1f2646280610102 0x109c3e482291241) (w 0x2314406844310aa 0x3d2063c0c70102 0xa2a3e4c2ab0fc2 0xb2c3f441ad835a)) (q (w 0x1fa63ac86d68fc3 0x26d414181db0509 0x203605b835c83b7 0x27f2462c22b018d) (w 0x168c29c81db0bd2 0xf8c46785e700ae 0x52437348cf865e 0xc8c16e8641046e)))) (q (q (q (w 0x225c1f1887f0642 0x18ec37586c10dba 0x9ac02b81888293 0x262c06f81bb033e) (w 0x157c3c582870506 0x5242f385db0b46 0x1b6c46786ef02e6 0x52636e86c10dd6)) (q (w 0x12f40c4c4c50a0d 0xf8c311832103fa 0x141a0ddc44b082e 0x6ec2ed878b117a) (w 0x11bc1bb41bb8896 0x19e4106814900e2 0x1bac36d88cf0dde 0xf8a0a4c6dd0d82))) (q (q (w 0x15743d180df0fc2 0x5242c785930ef2 0x233c37781bb047a 0x1b7405e80c30776) (w 0x52636d86eb0d82 0x3640ddc9b70aa9 0x233a0a4c14903fb 0x1bbc37586dd0186)) (q (w 0xeec07c83bb059e 0x1b9436d81490a2e 0x52606388c50d82 0x156a262c97d0829) (w 0x174199858f93de 0x112c2a346419316 0x52411586e109c2 0x31c11880c70102))))) (q (q (q (q (w 0x5260f089b4818f 0x7861fa814f01e9 0x18d614c82950c69 0x161e120824b0b0d) (w 0x5261418149050d 0x76c0a4818713ad 0x18320edc539030f 0x13842a347e1815a)) (q (w 0x233e4e386ba918b 0x914106819f050d 0xb540028858833f 0xac418b8871087e) (w 0x109c35d88d30842 0x13843a383f50886 0x5843cd863a90b3 0xa4a0b1c13302c6))) (q (q (w 0xa9c1768011002a 0xa5c1b049218556 0x4400588c9002a 0x5a43cd48c985da) (w 0x29402781da92f7 0x274406e404f8136 0x16642aa804f030e 0x1922027c09b014a)) (q (w 0x4cc4bd497d89ba 0x29406181da92f7 0xadc3ba41db8136 0x50c0bc498f80a2) (w 0x1c7c13683069333 0xeec191810b0f9e 0x26a60ab857a860f 0x263a4dcc0c3143d)))) (q (q (q (w 0x8ac37249bd8186 0x25e44e3c44b118a 0x26cc2d049798ef2 0x1bbc0ed83bb1367) (w 0x1b7437586db0dca 0x231411889790456 0x204c37748c58896 0x176c4e383bb0456)) (q (w 0x39a462c0c7118a 0x222c18782af000a 0x244c238846f0232 0x112424b80e783de) (w 0x19e431d879b00e2 0x231428b822b02c6 0x31c05084e1012e 0x8ac37041638896))) (q (q (w 0x1a6a0b1c08102c6 0x231628c838b126e 0x1684489c99702f9 0x3742ad855d0b8a) (w 0x794030843f12f3 0x25c462874f132f 0x55c0a18858938f 0x1acc21f858302fa)) (q (w 0x76c2ce87fb100e 0x31c040836501ae 0x1acc0f2874b0e22 0x1d3c37d86b3138e) (w 0x58c0638097118a 0x111c213897090b3 0x58c270808110b2 0x1af44d981da90b3)))))) (q (q (q (q (q (w 0x25c61dd86ab0d52 0xa3c2f385a303b5 0xeec19787fd07c6 0x22744d9c43f01ae) (w 0xf8a4e3c3bb0f16 0x1f8c3d18811060e 0x249a183c3bb113a 0x15f40bc820b0276)) (q (w 0xeec44e83070b42 0x26c297856f0a72 0x5a411d413b814a 0x10ac42683ff117a) (w 0x1a7c326866b0276 0x28420689c70e42 0x3043c587790776 0x1bf2105c0d70186))) (q (q (w 0x5e40a188490886 0x179c14d857f1116 0x10fc2b783e30ffa 0x1bcc382852f065e) (w 0x25c20689710416 0x1e2c44e809b014a 0x26dc06b80c30776 0x37442983e28417)) (q (w 0xa9211dc5db0aaa 0x14bc2d3856f1332 0xf7c15b82f50246 0x18421f88470e26) (w 0x1bce2ed85af0aea 0x8ee10583bb0475 0x13440f884f306b9 0x46c035818b06a6)))) (q (q (q (w 0x1a7c326866b0c5e 0xf8c198832f09c2 0x176c11d80b90182 0x28404b83650416) (w 0x31c11983bb07b6 0x4ea035c85902c6 0x1841b5843d0186 0x22fc31e86370c92)) (q (w 0x254445e813302d2 0x10343bc878b07fe 0x6fa09dc3bb0142 0x14ec2fa81b70c36) (w 0x18dc1b7852f0f36 0x263c19186ab0ce2 0x29405080610596 0x37425083bb0136))) (q (q (w 0x6de1dd840d07c6 0x6fe4bd86a11401 0x19c431b861f0ca6 0x50c21e817883e3) (w 0x19940df862a82f3 0x5e20dfc6930c92 0x7c40df858b1342 0x30c06b840d082e)) (q (w 0x6dc19080b90182 0x15d42d785db07c6 0x8cc213813b0aaa 0x1ac2508517088e) (w 0x29405088590776 0x1ae0b180c70136 0x231409dc2290dc9 0x22f20dfc9b7036f))))) (q (q (q (q (w 0x270c0bc8507140a 0x179c2bf82290d4e 0x9f4206832f07c6 0x1bba0f8c3bb0a36) (w 0x15bc0f8820b8452 0x6fc06180d70a5e 0x2943bc878b12a2 0x25c05081b70136)) (q (w 0x1b7437986a6837f 0x82c20680810452 0x29404b81b7037e 0x6244bb41b78136) (w 0x215431d89c30313 0x146c0db84470452 0x284040806b04fa 0x5e2035c163018e))) (q (q (w 0x1674396856f100e 0x30c0ed80470a5e 0x28420683650182 0x1cc4384809b014a) (w 0x20435780610e6a 0x794030843f12f2 0x11e04087350d5e 0x11c02789b3136d)) (q (w 0x1cd435787310e12 0x125c4c640478102 0x25ec06083c70eea 0xd9415080610f36) (w 0x13e04086430d0e 0x5e6223877910d1 0x271424b823d0ac5 0x176c1f183210f36)))) (q (q (q (w 0x13c1dd81790b32 0x3340238517088e 0x1b8434386430d5e 0x284270808100d6) (w 0x39a023c163018e 0x1384038844902c2 0x145c3cd8497088e 0x145c12e8188809f)) (q (w 0xe2c0dc88c480d7 0xeec19787dc80e3 0x58621f89ac81cf 0x8ac45486a50042) (w 0x177c3fd80e70186 0xeec362832f07c6 0x20436480710d9a 0x90405140e7812e))) (q (q (w 0x1a540a481e50496 0x30c11586910d4a 0x179c2ed85a3136e 0x1b14369832f07c6) (w 0x1c436680e70776 0x1b0404b80810d92 0xac414d883a8147 0x1b3c2d784231116)) (q (w 0x5e40b484970fce 0x1e6c35284270466 0x1b3433a806b009e 0x111c28b809700e2) (w 0x1b2406380a30dae 0x22c2027c081008e 0x15ec073c28304d6 0xc1c0ab85a10afa))))))) (q (q (q (q (q (q (w 0x1843bc878b07fe 0x39e07382868293 0x179a0a4c1490b32 0xf844da88b11272) (w 0x524079824b0482 0x226c3c080c30d22 0x1b0c352842700c2 0x1b4c3608a0f0456)) (q (w 0x1b5c22383bb0d8a 0x18e404f80990146 0x1b2403886cd009e 0x11c06380970102) (w 0x168c2bf8912808f 0x211c1b383e2809f 0x265c02785b70bce 0x10fc030832f03ca))) (q (q (w 0xf8c43f858c8147 0xe441440c7912e 0x52615b805306de 0x6e21f80210035) (w 0x58e19781e50f55 0x5e60f281e90c3d 0x21e20c4c2770995 0x89428385030406)) (q (w 0xecc1b441b78996 0x5f42bb820c837f 0x7c61a5835a83b7 0x176a07cc0a101f1) (w 0x1f142aa42038f8a 0xfba11dc0df041b 0x20fa150c46f0882 0xade19a81e710f6)))) (q (q (q (w 0x4414b80b706c1 0x248417680150016 0x23a41ad42cb88ee 0x1a9a19ac5030062) (w 0x109c16443618452 0xdbe26e875286d3 0x37a1f7c58f01bd 0x91c0508395872a)) (q (w 0x130c276833487ff 0x120c16b4417897e 0x94427b89208883 0x13dc475425191d6) (w 0x23fc47a84951242 0x8b4463444988de 0x2c00a80b68907 0x9fc307833d1192))) (q (q (w 0x13b612e828907e6 0x223a29dc4c906b5 0x954308456380c2 0x7e433f819a84ab) (w 0x11bc26384f9029a 0x11c446441f9889e 0x268a227c60f0f0e 0xafc214456f8062)) (q (w 0x2da0b5c49b02d6 0x50c1ff45778116 0x109c26389448afb 0x113423788eb0f72) (w 0x1636264856e8b17 0x13b4285850708e2 0x163e14483f289db 0x5522fac5070d06))))) (q (q (q (q (w 0x15bc1ad89570b1e 0x13b627685f50992 0x142c28388e90a75 0x17d610a80b50b1f) (w 0xcdc14d87ed07d1 0x18461c5844f06c6 0x1f2317c33711e5 0xfa40958029063a)) (q (w 0x18bc25988e900da 0x1e1c1b1833704fe 0xfa2227c25f089e 0x2284190867f932a) (w 0x15542ad877910ca 0x184308809701be 0x105c27a8a07056a 0x163234ac6b50716))) (q (q (w 0x151a355c68312ae 0x113447586f3897e 0xe2c4a489108f03 0x13dc43781f08f57) (w 0x141c1fe853a8fbb 0xb2c4aa47ed8a16 0xbb414b48119242 0x132450b80111053)) (q (w 0x20441ad82210a62 0x1fb437948119242 0x1bfa379c38b0a0e 0x264241fc7050866) (w 0xb7c15643c7878e 0x734002849d1102 0x138435d841f02de 0xf92424c3f50886)))) (q (q (q (w 0xa12429c329074e 0x66a42ac26d03ae 0x14ec283485983ea 0x21a63fa86b68a77) (w 0x1c4a2c0c581075d 0x26ba02cc0590546 0x1543bf486f80aa 0x99e02a82668eff)) (q (w 0xa1a43cc78b1145 0x124a440c24b03ba 0x169a249c50f0382 0x121c3e745a78246) (w 0x29404d82368f9f 0x223e4ce86d69117 0x228617c82f70805 0xad442548a3868a))) (q (q (w 0x3be07783ec9097 0x7ae3ea848703d5 0x1c5e28487170431 0x20c03f803d0a79) (w 0x1a443098538807b 0x1c5c17d850880ff 0x1bfc3fa87048a13 0x1fd435e453d8776)) (q (w 0xd9435986b70a7e 0xda61b480368a7f 0x1c12309c99d0ddd 0xda43098229133a) (w 0x8a437443698f76 0x1c6c1b486ff0e2f 0x1c6e05185b286d3 0x1f1415285af05a9)))))) (q (q (q (q (q (w 0xad40a089af0b56 0x141a2d5c061086e 0x19c07e81670996 0x16ec01288e30222) (w 0x1e6c13b807503ea 0xffc32484cb8236 0xcc405c862b0b56 0x20043ba83210652)) (q (w 0x1c5434986650776 0x1843bb837709ba 0xdbc04082b5086e 0x1c6c3ac43779086) (w 0x14fc1b782b50b57 0x3840be437786ee 0x115446981e5134a 0xda41bb87ba81c3))) (q (q (w 0x145c2d5853e86ef 0xdbc1bb8369056a 0x145c27280e08a7f 0x1b940a1843100c2) (w 0x14fc3a487470d66 0x3861b4808106ee 0x26bc16e839d0f41 0x8ee11d809f813e)) (q (w 0x2e431084cb0c72 0xc8419183290662 0x145c1dd88010eea 0x10c436286750da6) (w 0x1a943bb865500c2 0x1b3435686c1111e 0x38607086d10d9e 0x210c21b84dd0d29)))) (q (q (q (w 0x105c27a43698a3a 0x382265c38b06ef 0x1464265436986d2 0xdbc070836908aa) (w 0x1de419e867e86d3 0x37c317855510ee 0x18441e380970caa 0x151c22a860f00c2)) (q (w 0x14641c58431082e 0x1b4436786a50d5a 0x18ea070c0e106d2 0x1dd436e86eb0476) (w 0xeec40083290646 0x89c03082b5086e 0xdb445980e10d0a 0x184a11dc51701c2))) (q (q (w 0x38411d88b3044e 0xda6191889e8477 0x8ec07082270dd1 0x10c613587bc8477) (w 0x105c34d844f0a8d 0x1a141c5822d0bea 0x8ec28c823b01c2 0x17c2bc83e281c3)) (q (w 0x6ee0dd80dc8477 0x1194071839d0721 0x52402c89690a6a 0x1de43fd86010b0a) (w 0x1784246824b0482 0x51c0b185db0bbe 0x1ed41dd832f07c6 0x11a02cc43d03ca))))) (q (q (q (w 0xcc411d40e38d0a 0xacc166414983c6 0x10f41f188010bb6 0xb342ed423b8776) (w 0x21542c38282859b 0x21fc0eb83688723 0x5f409f885307c6 0x16843c588070f46)) (q (w 0x4fe21e85990b3a 0x21fc2dc89b50721 0x8ec1918329059a 0xc1a11dc8810776) (w 0x4fc3bc878b028a 0xeec21e85990b42 0x6ea09fc23b00c2 0x4fc31d414580c2))) (q (w 0x18405e86e70dd6 0x103409fc1450dba 0x1a9c02382270942 0x38402382270d0a) (w 0x11c11386e50a2e 0xfec0be414581c2 0xcbc0f2871312d2 0x6ee30088650b8a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,959366236432547868),(13,4169401036213244305413),(14,1071984270166999137),(18,7674638256168252850309),(21,98967322140813),(24,118761551708293),(27,125357210992693),(30,62870636630570120693031052),(33,126457663250575),(34,74357498236005667501695111),(35,139103724535895),(36,126457663250599),(37,8523364128893101547655),(38,176478126571600),(39,1072087508490764745174706987016),(44,2292174759029923263993460151361565),(52,14430150804),(53,9335137995813775712353),(54,108313439338637),(55,8191210140627843072015),(56,1139537714418983060),(63,14943123743886230568966),(64,16979255381),(66,100064551796755),(68,125358553333813),(70,837758051981418645),(73,14362878038),(74,959367336615452819),(79,144295842370688728500380171103282193948693),(81,34155733464312479104704533),(85,153937332477957),(99,119696643127111072944242717),(102,14227767360),(106,1026920227353051177),(112,9335088454569949462615),(113,9445872503452903645271),(114,214020291254243630300654520572190951052600703864324100),(115,14906410421716555104297),(116,860288145685758111),(119,77379554463034924505817175),(122,8560320698775009263749),(123,21542125576),(124,423386197285642262),(128,9445872504003733766317),(129,9445746397715132317841),(130,981897982156013608),(132,423372451913875478),(133,6936846556150277352341345514569732),(137,549703412597448901392638066830),(138,68009604521225754697244822),(140,9335137999664684073136),(145,1751936540138848260),(150,8781695141208258961583),(151,1139543212245549244),(157,15033966688),(159,4624840046959120230143579472273449),(162,626470506071758421544082792513),(163,34156213156237184156172336),(164,31435650401704760047861777),(165,10773348927599370608644),(166,9335097462319832473769),(168,810742502202318980),(169,16912449621),(170,1153060606586691772),(174,1324114368627269638),(176,1477242805553758249),(177,4169401061503622676521),(178,8560329705974398263431),(181,9076838540037728886919),(183,609136625549358428175966994566),(184,131404995559591),(186,8194826372417464354146006098804744),(187,1139543210634780829),(188,756683909819277361),(192,18790817814),(195,14906410425567597305909),(196,9261089779952412516502),(200,1013429776952729733),(203,125358553669716),(205,102266259734690),(207,11807303351597028188180),(209,500916249433740747871160036878566971506754),(211,10773389486384832880644),(212,71335183677961894102442152),(214,633901771793504325789705044113),(215,119860593524918),(219,42540427923871566583874687742927667350),(220,139104396042456),(221,1052283189384355031163068555272),(222,1477290092405784584),(223,188031454339142),(225,9445818463007429484711),(227,8560329707621518287023),(228,53332488675398),(229,495447640419729439),(236,14610330271413866733609),(237,257509664014224383754369138696),(239,11363433064927097757716),(240,8560329707623531487365),(245,1860048775491149911),(248,120411020501188),(251,837766848812695697),(252,633901773933556344464017268898),(254,53332152598548),(255,508960090380992520),(257,194070715285591),(259,837769598330101906),(261,16107708528),(262,154488296685655),(263,131956697890928),(264,9335097462319832473764),(272,118761551274131),(283,1842008532686258180),(284,138553766936629),(296,77380587593330982787858601),(298,9445872508949119746210),(303,1153060609002479789),(307,153935184994309),(312,210013029621791),(314,116562259910788),(316,9224412492627606724791),(317,105565935476894),(319,1153045214162182304),(320,4169428067158266970160),(326,80273342496835),(328,6641507992001781465140),(329,887298196832829572),(330,896305396087570564),(331,950348591616016516),(332,124804368744580),(334,9445746396066468855967),(336,76473450461726243993059496),(338,11953940565911115702276),(342,116561924366468),(343,125358017388676),(347,279807698323500492041081765905),(349,12027736550504854511622),(353,116561117970485),(354,126457663250566),(356,15302402101),(357,626469297182805273467113865372),(359,51682885140499),(360,62129319837763),(366,15053020595190753755202),(368,923326993851793540),(370,932334193106534532),(372,16912924725),(373,986377388634980484),(374,119860593524899),(375,14228570165),(383,117661971955765),(384,4503148070054836992469201363058833),(385,13209454081026391023695),(386,131407277514886),(388,227056735150159),(389,188022797295635),(390,4169450606599632306256),(402,131956831232041),(410,77380587633862829879763154),(425,8523220018653901873302),(428,1531277205324726301),(432,12953387048),(438,12148080680),(439,126459138850869),(440,14228570237),(441,138550747037760),(443,9445872504003666575573),(445,999917878962077846),(448,3579091736498750930966),(458,270245117116448776),(478,194071185047614),(483,47833453682696),(495,1585329197751697495),(503,468418346409426952),(504,77379554490087314971418769),(507,14942340134597927993410),(511,292763115253374984),(522,175926223011871),(523,1153060609405518037),(524,1441187618913329169),(525,227055661203487),(526,609136020532996765652402487430),(529,1071984270166769830),(531,1139543212245287080),(536,2150158270771006118245676999884844),(544,468418346409443336),(548,77380587593332083373285473),(557,123709488275652),(558,131957435981998),(559,15089914069593136472110),(560,138555311210682),(563,292766964349476884),(564,309519165997544756919495245870),(565,138550545391668),(566,13429788191944442740780),(570,116560313163828),(572,508965588745044016),(573,71637304344289428509073540),(574,11275468809),(575,1080994217999302828),(576,1135039063399170220),(577,1482816),(585,115465919294318281243607103),(590,131957436039342),(591,131407076245678),(595,123709488275589),(602,15301345333),(604,138550746546229),(605,1044961022799618212),(608,123314344747336099095494722),(610,47833118375967),(630,633901773084934052332917235892),(631,31434469656952309457125384),(637,140753059373269),(642,9445872508951535780027),(644,5132068672287477086883959008542868),(646,1441212910029774896),(661,16912916604),(662,53330676514847),(663,1769950938648330244),(664,1031443076219117701),(665,1337626268631859208),(666,1787965337157812228),(667,14499618272979467206722),(668,1823994134176776196),(669,9445872495206566756540),(670,8855473088854506528832),(672,9224480046622218576019),(673,563003285842878534),(674,972895731307806868),(675,1139545961226051797),(676,1441220604597764125),(677,140754468757692),(678,3547409),(679,118761551708181),(681,25994340227052891329839108),(684,508933148923707412),(686,3514649),(687,3547417),(688,13577312605488242499632),(689,153937466695711),(690,8523404687681584226503),(691,1130525566757953671),(692,3547423),(695,1026939476592181452),(697,3350823),(699,810733704968315012),(701,1333122667527872550),(702,3726535066004918345736),(703,3547433),(704,2515281262251981731506388558430236),(705,1333127615330197542),(706,1783483730447679532),(707,14905446628856040898589),(708,1842030525603495980),(709,1153060609002873000),(710,1130528865292820684),(711,77380587534777040806314116),(712,188023401275423),(714,118211795894468),(715,80273342496875),(721,3547457),(722,3252549),(723,1463706163987136516),(724,3318109),(728,3023177),(729,508960088904769556),(730,100066027806741),(732,14942340130748496445506),(734,756685010740740136),(735,1026900988382969956),(736,954843394345042004),(737,864771401797632064),(738,3481897),(739,22884286472),(740,115460865192692907003068468),(741,3449175),(742,9335160511064878760114),(744,1134987379439861884),(745,20605184100368234344513846969725632540),(746,1080944183911415920),(748,963850593599782998),(750,4169459613798282952752),(753,3137895),(754,100065357119620),(756,122105677222671446914342965),(757,1724939137402593367),(758,111225344864159681416273961),(760,307042076661112988414421516332),(762,77380587534777040806256789),(763,1008926177124515936),(764,1035908187637710950),(768,3481969),(769,19931512840),(772,1008886589873487968),(773,8855301925678172479529),(774,810728206269186100),(775,9445872508950864920789),(778,1134992872366907445),(794,574474000446768720772995268740),(800,508963937195294737),(814,711649014467035166),(823,122060220833942),(825,1013428127752511638),(827,1126026915805282482),(829,7969961830873688367239),(833,9445872513900076630225),(834,1153060607123431581),(836,1035946675980648595),(838,1477236208819634217),(840,1823994134915096582),(845,77380587588826833606058132),(846,15680799877894595477552),(848,77380587593332631719485585),(853,77380587588826833606058193),(854,1035926876180766772),(861,127008962560166),(867,1080990366486618164),(874,210013633912911),(879,810733703222796349),(886,207994783005536658841307095046),(889,9445872502354197782716),(890,9445818456959444779215),(897,981897982156210240),(901,9076770979996204851223),(903,1531279404817883165),(905,12101573076292473487368),(907,15436619878),(909,34155733464315228689178665),(910,609136020754362200886062203014),(911,210013231210558),(913,123314603042287727034376258),(915,9261373529272213880982),(921,981901280825409620),(928,981902380337037398),(934,9076870067985174806567),(939,14610321264217631965228),(940,131956697071669),(946,2064469),(948,188023401308247),(950,188023401332823),(951,12101573072442370629640),(952,2892057),(953,436900847075622920),(954,423386198426435592),(956,3383639),(957,2810185),(958,210014305050686),(959,153934379589637),(960,9445872508951536083157),(961,74357239914028594649227462),(962,9076811514592278274246),(963,9445872506201884500116),(964,972895730301067411),(965,3383679),(966,76471790025011701868167220),(967,8744711522236567945300),(968,141295566454848),(969,140754468921580),(970,34155954825241364089143327),(971,34155880939183128199897108),(972,33551491928950896100589612),(973,9445872508947844579485),(974,508963389251911711),(975,21542715454),(977,3514721),(978,3579091739246523285552),(979,176478126587984),(980,188023401275411),(981,9445872502354197782676),(982,3137857),(983,508963387104280624),(984,60477502111792),(985,792355980832859729808786325543),(986,508963938336628784),(987,34156213174255431560249392),(988,1153060609002873020),(989,125359358738485),(990,262470492037476332793191841836),(991,4169428069906106163208),(992,140754468945981),(993,123709488275604),(994,227056064118871),(995,130568157950968302156636208),(996,8560320698775210991749),(997,1720437186975481918),(998,3416373),(999,1720437186975457367),(1000,495447640419844144),(1001,9076770979995400429718),(1002,3383655),(1003,1139534415481462938),(1004,210022760693822),(1005,436900846270488596),(1006,77380587557302186171629781),(1007,1139536611148849264),(1008,64381941429492603098791988),(1009,3514697),(1010,2150098845719447346883892655210500),(1011,8892375605650314944687),(1012,131956697628784),(1013,227055661408326),(1014,77380587557302185970278588),(1015,210014103674967),(1016,1080990368634101844),(1017,188573828309086),(1018,62129319952471),(1019,175926222913567),(1020,15200626083974682902576),(1021,3449161),(1022,3837359668177857445896),(1023,3837359667078345834504),(1024,3837359668177857462280),(1025,76171182117838041390874820),(1026,1139514621721690274),(1027,3449129),(1028,623994323909329235074650570885),(1029,1139531116677685405),(1030,65289853518020263967604868),(1031,1139514621251829917),(1032,633901773121796015282944852148),(1033,193521630584926),(1034,3579091739246523301948),(1035,193521630584924),(1036,1612350795918647366),(1037,1441214007528095785),(1038,14362001472),(1039,100066162040855),(1040,4169401061503958065160),(1041,13577312604388730921008),(1042,77380144799411771631329440),(1043,77380144799408473029337248),(1044,65894242622850078675615876),(1045,9445746396066469306528),(1046,126455917625429),(1047,7010483411371250794591),(1048,128104446951526),(1049,29059375112),(1050,98966516178965),(1051,77380587521266241387331744),(1052,180874025353264),(1053,1477236207812902953),(1054,74357498236005668575559814),(1055,1080990367291875392),(1056,1026919676791791668),(1057,125355600289832),(1058,18791718932),(1059,1477242806694625321),(1060,5132043910766645246193184837894312),(1061,12101532543345400250409),(1062,131956697014313),(1063,1035949974516048078),(1064,14610298737421724516418),(1065,193520556679197),(1066,175926222905385),(1067,1589827848435712068),(1068,8892168410377017901201),(1069,12101573074642400837702),(1070,1080943079768596521),(1071,1932101420115869764),(1072,3449113),(1073,8744567407048491966516),(1074,3481929),(1075,2695449),(1076,8486258940772507901992),(1077,8855301943827497287845),(1078,2629913),(1079,15089828501748629823497),(1080,117661570228358),(1081,1135007172125007933),(1082,9445872506202756776100),(1083,981897982156111924),(1084,227072774250575),(1085,84931208287543697500405808),(1086,18790916101),(1087,193520556793885),(1088,1441187617906696221),(1089,67102393472023290447011975),(1090,972894631594729629),(1091,5132024103121443089840328007811204),(1092,23689609224),(1093,1842008535035191302),(1094,13577871053491706593360),(1096,14430150852),(1097,1585335794821406800),(1098,25635987503),(1099,193520556818509),(1100,74357793388417197140197542),(1101,1026919682362122292),(1102,25636462686),(1104,1044961022799651021),(1105,72544109497576526230200526),(1106,175930249584699),(1107,12101532540046328512520),(1108,207993875794555024665588318212),(1109,108312969494662),(1110,3837138962656104972296),(1111,74356870862035935812698271),(1112,14905446628855839596585),(1113,15033868384),(1114,1914139249817976873),(1115,999917878961954963),(1116,51681409089596),(1117,292768064666238984),(1120,1139543212446908631),(1121,14228570213),(1125,1139543210634682525),(1126,1585335794821480477),(1127,609139043437913680625255432358),(1128,1135007168165814357),(1130,15302312021),(1131,15302557878),(1132,1134987379439861861),(1133,5132058759699407531524040141357188),(1134,7969952822025031950483),(1135,69823657410009289765077124),(1136,60479649857628),(1137,72845455265533977341075596),(1138,131957436063918),(1139,9076798002144061571143),(1140,130307430326404),(1141,1153060609606951141),(1142,4169428079251954999304),(1143,64381498707634834069553192),(1144,34156213156237184021954608),(1146,129757876101316),(1147,911193692829240380157581721669),(1148,9076770979996407218326),(1149,7859128219301800099880),(1150,72544367761002403934355591),(1151,130857387728993),(1152,140754468831411),(1153,508963388580560913),(1154,227054990180374),(1155,3837386685927330594824),(1156,954848888547090453),(1157,116558701961237),(1158,15301369909),(1159,14227628085),(1160,123709354033300),(1162,9445872513894774448283),(1163,8523368657784919343254),(1164,70126147096801536703266948),(1165,1153060608667033757),(1166,1153060609606557853),(1167,12080980020),(1168,1031444175731146949),(1169,14430150789),(1170,238048629981232),(1172,77379554490087314904318097),(1173,9076770979996205965462),(1174,864795044384989340),(1175,139104999973052),(1176,140753059504344),(1177,140753663484120),(1178,1085491220154351824),(1179,140752992379096),(1181,9076798002144061571207),(1182,122060220833927),(1183,132506722246871),(1184,9335137996365948010660),(1185,9445746397715736289437),(1187,1153045214162190431),(1189,77380587588820236334948500),(1190,77380587588825184338616468),(1191,1139543212782297220),(1192,188022998622275),(1193,4990022473165680938140083596443780),(1195,9445872495206566863053),(1196,8302034751047790223517),(1197,13577312605488242237457),(1198,132506788061237),(1199,495449291633590334),(1200,1324114368560160774),(1201,9076798003793396162710),(1202,7932955736241568268438),(1203,1008928925903593630),(1204,111225344855152482161532969),(1205,188572083167263),(1206,1153056760108163285),(1207,71335183677961894102401192),(1209,119687567288493311217205314),(1210,563010433071169621),(1213,77380587593332080285900957),(1214,125354794983452),(1215,89464348029142593159110664),(1216,8523413693228685508742),(1217,34156213156240480744579110),(1218,4169432588352093732872),(1219,12885426228),(1220,131957435777167),(1221,18790645777),(1225,1333122667527872548),(1229,62129319977054),(1230,62129319977047),(1231,227056064061462),(1233,8412688192243150454916),(1235,60480052535383),(1236,1333157305902301225),(1237,210014103412795),(1238,1477237857751433257),(1239,1842020080779714564),(1240,227056735281246),(1242,1819512527936544812),(1243,227055661408278),(1244,153937466695687),(1245,74357498236005667501957255),(1246,6308945927),(1247,11363487112520941248532),(1248,1720437186371239983),(1249,1139514621787897884),(1252,111225344837137533896237097),(1253,1135026966690889852),(1254,1035947774888738918),(1257,1153060609606688973),(1259,14905446628856040955950),(1260,235303072489566),(1261,9335137992516784357521),(1263,1139548160853319905),(1265,9445872502350774812829),(1266,3023169),(1267,16912924757),(1268,202864257908784),(1269,125356405858356),(1270,623994323909329235074583462020),(1272,1384500),(1273,1384533),(1274,9297983259302731743356),(1275,508942496047464465),(1277,9445818456959042035872),(1279,14093821435703147896863),(1281,202864257892400),(1283,132506788348004),(1284,128105319366756),(1286,15680241429891131383856),(1287,1581108),(1290,3837138962656104972305),(1291,1153060609606852813),(1293,100066161860671),(1294,1031424377810182241),(1296,508960090515382292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ea11dc04701c1 0x1b7437386eb00b2 0x166113836d027e 0x384071840d0476) (w 0x4fe459804681c7 0x382071c0e101c6 0x1344284413f827e 0x13c444283630992)) (q (w 0x11c02c80b304c2 0x38c09f80e1081a 0x120c0234059828a 0x11a02cc0e100b2) (w 0x14641c580710bea 0x1a6a02cc05901c2 0x1ecc2c140718bea 0x156c2ae85c50b42))) (q (q (w 0x542cb40e183ca 0x1d52071c0110016 0xe141bc413f89ba 0xe241f441458692) (w 0x8ee19b851d0e7e 0x12941bd88330c0d 0xfa403081e5061e 0x8ac380842b0d72)) (q (w 0xe2428c822909ea 0x1d8c275845908ae 0x8ee375873f0476 0x1d9c26c82270da5) (w 0x8ee375823b059b 0x24f4183c0310b2d 0x1cc21b4c3890692 0xe2445b836909ae)))) (q (q (q (w 0xda6375873f0ece 0x1324071c9d301c5 0x38a1c8c37d12c6 0x1102071c4c9069e) (w 0x38c1bc82b100c2 0xc8421583910172 0x8ac1f484f50d72 0x8ec1b483890a32)) (q (w 0x38e39f86eb09d6 0x1d8c26e84270ea9 0x1b4c13787d103ca 0x8ac11387010d72) (w 0x116a11dc4590452 0x8ec16643699242 0x38c1d983cf0cd2 0xc1a071c6eb0e7e))) (q (q (w 0xd241c387890cf6 0xb3626f87308477 0xb3211dc6d30476 0xf0433480d10cde) (w 0x1d8a183c6d30766 0x1ae421380611042 0xfee28b84488723 0xe46158822b0721)) (q (w 0x1b4c1c884d90ecd 0x8ec3698307027e 0x79421a87b6827f 0x1d2c113813e8477) (w 0x38e375873f01c6 0xc1e3a885230ed5 0x3b21c8c4d90d7d 0x434048823501f6))))) (q (q (q (q (w 0xd1a07dc5070123 0x43617182e70c1e 0x12c446084db0e75 0xb8c173834713be) (w 0x12a2224c4f70a06 0x434394444f93ca 0xd1c22484b11182 0x13dc28182e305ce)) (q (w 0x119627286e08893 0xd1c08684b109ea 0x112404082e305ce 0x4841f484f70a06) (w 0x34162410d87da 0x8d404880ed06f6 0x24543eb40918a0e 0x1082076c4f707da))) (q (q (w 0x3ec4b144838446 0x13dc173809109ce 0x3b43eb810d07da 0x3b61a184488123) (w 0x128c30385a30829 0x1be439e8433090e 0x11fc3a18129126e 0x118c0da80ed068e)) (q (w 0x19842838503047a 0x13dc17182e70122 0x4341f4832107da 0xa2428340ed8102) (w 0xe5c11a808c81f7 0x23627b834b06ba 0x1cbc35781e50f29 0x1cd437b893708a2)))) (q (q (q (w 0x13d425882890d06 0x8f428183ed07d2 0x197c39484650a0e 0x13dc0488507011a) (w 0x236076810d07da 0x24609a813709a5 0x3b6239825b0a15 0x43636480810d95)) (q (w 0x2032094c4dd0e75 0x6d61a48385094e 0xf340a288b712a5 0xd241c284a71022) (w 0x11dc285423589d6 0x10140d8896e8687 0xe5e04086868363 0x11263a080810e65))) (q (q (w 0xb12232c4df0c19 0x116a187c30f0022 0x4400a82ed0526 0x64619f81910e66) (w 0x23223fc3cd1251 0x12fc393448d8792 0x34c06582928963 0x77412684ee8997)) (q (w 0xfd4221841e89df 0x24841ad450989c2 0x15e61cd82dc8a7f 0xde22cbc0b30f85) (w 0x16fa2d5c295052e 0x20437045bb89ba 0x17cc23645f58dc6 0x91c29646118b12)))))) (q (q (q (q (q (w 0x18ae22184068c27 0xa02317c52d0cbd 0x89c364466183ca 0x1552334c72d09ba) (w 0x19fe05080d9133e 0x1a0e09981370849 0x233a34ac1e50b79 0x3c41e46b98886)) (q (w 0xbb2380c1370266 0x11bc20442ed869e 0x239a38ac1370262 0x136c34347278766) (w 0x1dde26a86a28e67 0x1e2635184d70d0d 0x12ee09b81310975 0x158201dc03b0aa5))) (q (q (w 0x12ec240479593d2 0x20e442344bb880a 0xfdc4da47a183ca 0xaf417688da8f67) (w 0x3c00480130852 0x1e52176c1370266 0x179411586958d2a 0x3c00480130866)) (q (w 0x4c00485f9090e 0x1e842de4795801e 0x1084214844b0562 0x4cc00780090026) (w 0x112c34a47a1826e 0x3c00480130856 0x1a5422e86828d2b 0x138c3ca87a1090a)))) (q (q (q (w 0x4c25083bb0bb2 0x1a0e0c9800f0012 0x1a5627087d90f41 0x1e2c34a87cb0bf1) (w 0x4c34183e30bb6 0x1a0e197800f0012 0x9bc2f288af0ca1 0x3c00481350026)) (q (w 0x1384328c2690266 0xa34ac6830d2e 0x21c06183b90982 0x3cc051801b135e) (w 0x37c06e881707c6 0x167c2ad85e1050e 0x16fc03081e50376 0x260421584430b7a))) (q (q (w 0x138434a868b0e02 0x3c00480130d2e 0x1a6434081370266 0x1942043c99d065e) (w 0x2404385d909c6 0x21e341800f0026 0x1792051c99d0bf1 0x2400980f38452)) (q (w 0x21c33e84c1801e 0xe5e02c8396810f 0x4dc098818d0975 0x19f64d885f88977) (w 0x5e33a80170431 0x213c04882e708c1 0x8661a4819909c6 0x22b20d1c6010345))))) (q (q (q (q (w 0x14a4498468383ca 0x8641e484608d2b 0x138c1a480910332 0x3ee07d83ec8123) (w 0x226210cc4e10d71 0x64c09b81330942 0x20e441d469989c2 0x4c2e181e5053e)) (q (w 0xfca14fc00f0012 0x2dc35cc15501fe 0x1a422d80710d56 0xbb4328829f0b82) (w 0xc1426a86a30a32 0x138426085c30562 0x16fc34c844b0b7a 0x21c34783890432))) (q (q (w 0x128409981370326 0xa7e00780090026 0x12741e681450e65 0x64c10c85bf0326) (w 0x10a400780090026 0xa7c099813709c2 0x516043868f0942 0x19d414fc2270bc9)) (q (w 0x3c004801309b2 0x1a8c4c0839685db 0x3c250821905da 0x1a2c0c981370266) (w 0x93c00b4133828a 0x3c09a823d0492 0x11a411d40178262 0x9b43da81318786)))) (q (q (q (w 0xa0415a87f504d6 0x5c048868b090e 0x11442de81e50f12 0x1ddc34984bb0856) (w 0x1a3c34084a10d46 0x17e426085c3010e 0x3c00480130266 0x99407f827e802f)) (q (w 0x1fb43ee87ab1022 0x1394113854708aa 0x1bca048c38b0a32 0x146403887ab042a) (w 0x3bc34540718716 0x114405b84fb01fe 0x4cc2fc87ab0de6 0x146400780090026))) (q (q (w 0x1a3c00b80710716 0x163a09ac4a1010e 0x1aac05b83f301fe 0x24411941378d36) (w 0x12840388137026a 0x6640048013031a 0x5c28c81330982 0x5e043868f0716)) (q (w 0x2400b84650d0d 0x4c14f800f0026 0x127200bc00f0012 0xe1409b407185be) (w 0x2460688300810f 0x4ce271838906f1 0x16f209ac4d70b81 0x142422585bf0d1a))))))) (q (q (q (q (q (q (w 0x14542fc8485003a 0x177c3c587fb13fe 0x170419783e30bb6 0xf041ec85ab070e) (w 0xa54175829907b6 0x9bc271801705ca 0x21344d441458cba 0x121440385090852)) (q (w 0x1ebc3e8859d0bf2 0xa6425081e5050a 0x18d20c6c017052a 0x8ac2de41938896) (w 0x17dc09983b3031a 0xbac32e826f028a 0xa5c17082e5052a 0x19f20a2c4e3002e))) (q (q (w 0xea0c6c0170326 0x211c2bd80dd013a 0x2ac0308a21087e 0x1fec0c685bd03ca) (w 0x176c2ef855f0afe 0x170419783e30bce 0x19cc1d983870bee 0x41c068838306fe)) (q (w 0xa54175828d028a 0x5c14b82e105ca 0xee2f284e306ca 0x41e04e80a70a71) (w 0x109420f81cd0939 0x6361c3835e828b 0x64e0a284430b75 0x16fc0ccc4db0b81)))) (q (q (q (w 0xec0798702839b 0x5c17082eb05ca 0x3ce26c85d08077 0x4d622481350ba1) (w 0xa5c11dc38b06b5 0x2362127c0170526 0x5bc22185bf00b2 0x1d0411782950532)) (q (w 0xbac17082e50076 0x28c11384e1002e 0xec3a0824f0bee 0x5c17582e105ca) (w 0xb84172803b026a 0x1194051c01705d6 0x4d412785c0826b 0x17e42708192826b))) (q (q (w 0xa5414c84a1133a 0xec3a080a30c1a 0xb8417281350bee 0x24ea01dc01705d6) (w 0xf2449d40a3879a 0x37437680de826b 0x15c44b0814a8327 0x2f409185390ad6)) (q (w 0x37c06e8039003e 0x10fc030857b02fa 0xe2c4a6412383ca 0xa364a5835c849f) (w 0x258a14fc60302f9 0x13420c42e187a6 0xc8c1c0404d8662 0xbc0c642e58772))))) (q (q (q (q (w 0xde2017c3490066 0x636273841f0636 0xbb618b831b06f5 0xe6028803901b9) (w 0x1e0a022c04502dd 0x20a182c4e7057a 0x2372041c07d021e 0xbc4152410f869a)) (q (w 0x9fc40884ec854b 0x15dc2908127091a 0xd7e1a4835d094e 0x114c2258689026d) (w 0x129c119851909f6 0xe5e29084ec8703 0x1f4112818300cd 0x6ac13d800d00f2))) (q (q (w 0x9940da892d0256 0x24041f984f901fe 0x23a41ae85030a16 0xbf417b82df094e) (w 0xdf41e7845b0ade 0xd241cb838109d6 0x60e1e4896280f3 0x18aa0d5c3371269)) (q (w 0xf4c490426587ea 0xe06030880084f7 0x1a9220cc4dd0db1 0x1dc40c04429923e) (w 0x1354367444987c6 0x11a6153836288cb 0x11ae365808108d5 0x12ee19f833910ed)))) (q (q (q (w 0x1b3c260c4db0d91 0xac43e9822489d7 0x1046209841102ae 0x104e0f2826f0f61) (w 0x1b5c2b5c5170b15 0x43402c899d0ae3 0x1b422c7c6d906ca 0x247c36c858f008e)) (q (w 0x16ae22988c08b1f 0x127a2ddc34111c5 0xf044af449f925a 0x1c3c14d878c8b83) (w 0x1b642e383a306b2 0x17e648f86a500c2 0x247c35280610b8d 0x283c189849e8b8f))) (q (q (w 0x22b40ea84b7097a 0x4bc226840b0272 0x171c1ac829b1082 0x17e4206843710c6) (w 0x18436c84a10a2e 0x20d41aa891f0d4a 0x7fc36b43598c72 0x18441a83a306b2)) (q (w 0xd6631c891f0d4a 0xde405c82b10881 0xd241c384e30cde 0x112438588008817) (w 0x10fc197840b0766 0xe1c1a480610dae 0x1b2c271891f0d4a 0x1405b449f8b1e)))))) (q (q (q (q (q (w 0x1a24162835d016f 0xe1c271837f1256 0x248c36545c78692 0x15dc1ae45f98b1e) (w 0x127c0dc85c70bf2 0xd6436483870692 0xd662c786cb0db2 0x1b5c363832f0bd9)) (q (w 0x1b222e3c6d1086e 0x17e64f5849f893e 0x10fc478848511fe 0x1b5c197891f0d4a) (w 0x247c35286d703ca 0xd5c01c81928c07 0x1844d680df0af6 0x794197843f0d8a))) (q (q (w 0x181c2bf855f0d4a 0x17b40c9c5ff0ff6 0xcbc21f835901e2 0xaea315c91f0d4a) (w 0x10fc42d871300a6 0x14341f14053865e 0x16dc43285a30bc2 0x14dc2d680528577)) (q (w 0x1b141cc839f1082 0xaec24f86cf0da6 0x18ac242848b11fe 0xcbc206858f0c06) (w 0x247c35286d703ca 0x19d424b879a80a7 0x6e41c384ea8577 0x1b642c786cb00a6)))) (q (q (q (w 0x14c28b82bb11fe 0xd62029c6d906b2 0x1b6402986c300d6 0xc4474891a80d7) (w 0x146c1c3834906b6 0xe6636184c10577 0x163c365835900a6 0x23fc1cfc6cf0db2)) (q (w 0x25bc302888c8917 0x11743b7818b0fc6 0x13ec11488490562 0x12141cf83f50886) (w 0x1b5c21f832f0916 0x1b0c28d806100d6 0x1b2c48f86a500a6 0x8ca029c6d90b1e))) (q (q (w 0x64c478406b81a2 0xcbc0f284870b8e 0x1a9436884370942 0xd64078891f0ae2) (w 0x283c36180530db2 0x13021cfc5f900a7 0x1b3c2c786cb070e 0x22d42ad448b80a6)) (q (w 0xa6c26580df0962 0xd6c0188335012e 0x27ac364834900d2 0x1a9433a80610466) (w 0x145c02986cf123e 0x163c365839f0916 0x1b3c1cc827d0db2 0x163c365835900a6))))) (q (q (q (q (w 0x32c30640538db2 0x1e4253823301a6 0x1641c586cb09da 0x14640b984db0d92) (w 0xfe436c80530d9a 0x21c0568576866b 0x14642538079049e 0x16ac26080798712)) (q (w 0x14c36686d90712 0x21e19a86a507f2 0x1b5c35589470fe9 0xe2c20b854708a6) (w 0x1a9404386cb021a 0x1b6428c83f9066a 0x240a043c0530d9a 0x1884361833583d2))) (q (q (w 0xfa41f684bb0512 0x1b5c3fa83b3011a 0x4341c587810de6 0x1b3436c85190d96) (w 0x43604386cf00a6 0x2044495835f0465 0x8d62468349046a 0x4e42ad869d10e9)) (q (w 0x12921acc8ad01be 0x52c0d381a51406 0x69e13787ae8297 0x15440a5829f018a) (w 0x274083852f0ada 0x3160f2836506b2 0x374137809d0aa5 0x1e2c430877d01be)))) (q (q (q (w 0x8f414385990b3a 0xd9406283fd0a16 0x38204ec1e50856 0xd641fe84cb1202) (w 0x27400c80ab014e 0x8cc0f2898302b6 0x10ac3628a0f0d86 0x103422686c70dae)) (q (w 0x8d436486a500c2 0x138c1c484f508a2 0x146404386cf021a 0x19d436c80530d9a) (w 0x24dc03c84ea810f 0x11c36583890372 0x1b3428c80870da2 0x12ea029c6d900a6))) (q (q (w 0x4941f683f30792 0x2762328052810f 0x1882053c4d500a5 0x256c1e7832107e2) (w 0x9bc30086550bda 0x1b7c2a482810b3e 0x1ba055c1e50c72 0x195403d806b023e)) (q (w 0x9a413783b30a9a 0x256c3d785dd0c0e 0x2ac04386210666 0x1a9403081e50d8e) (w 0x24dc27a86d108a2 0x138c02984a1013a 0x1134367406f8d86 0x1b5c02984d509ea)))))))) (q (q (q (q (q (q (q (w 0x2562037c4e300de 0x186430084ab0642 0x10d425086c70712 0x195435281e50da2) (w 0xc64024822480f7 0xdf41bd811709a2 0x47c13486c101a2 0x12403d877c8093)) (q (w 0x1954368838909c6 0x1f5406884108093 0xa042cc86c104d2 0x12431c86df0a92) (w 0xe2427180530caa 0x1b4421a84a10d8e 0x7940d386a503ca 0x1192024c6a50da2))) (q (q (w 0x1724367407b88a2 0xf7c2ed878b09aa 0x10e416c408780a6 0x42c36782a300ae) (w 0x1e2c18487fb0b92 0x1b142ed85df0ef2 0xe6c1d2832f0da6 0x1b22043c053010e)) (q (w 0xecc2f3840b1126 0x1840c084490abe 0x13d2055c053087e 0x38629280c5889a) (w 0x1192083c4d700a5 0xcbc055410d889a 0xdf41c984d28157 0xd241ae808b011e)))) (q (q (q (w 0xa4208bc3f509ce 0x60c09a835d0062 0x139c1a483050a7e 0x14429a414b870a) (w 0xe1c23a41a780ae 0xe1c1a48378846b 0x1ec352429189c6 0xb6611586a480f7)) (q (w 0xc161e0826f0a29 0xc261e983d510ed 0x9521acc2df12cd 0x124c28942558a3e) (w 0x24608d809086bf 0x20021bdc2c1122d 0xdfc1be82b10766 0x10ac507806e8727))) (q (q (w 0x2ac03d406f89f6 0x2e427d80530dae 0x9bc20d407b8cde 0x1ac0c086550aaa) (w 0x2e403d84530d4a 0x1bc36684fb0cde 0x14a03dca0f0d86 0x1782055c4fb021a)) (q (w 0xcbc03083e30376 0x112c49b86a50d9e 0x2ac36b899b0da2 0x1bc366807b0766) (w 0x283c36184fb0856 0x14a40a5846480df 0x14c27e806f141e 0x1b0c48f804880f7))))) (q (q (q (q (w 0x1bc50785290dae 0x12603d805309fa 0xf241e6853f08c9 0x283c1a485290092) (w 0x126037805309fa 0xa5203dc0b10fc1 0xa4449e866f0116 0x37c03084288117)) (q (w 0x2ae1f085e70abe 0x68405d805701c9 0x1fdc20a80d901be 0x168c2af8569114a) (w 0x144c03d861d006a 0xea41cd826f0c72 0xecc18480ab0caa 0xd6c0458097054e))) (q (q (w 0x1b1404e803100d2 0x14c1a486750da6 0x1bc02485230d9a 0xf82024ca0f0d86) (w 0x3405b406f8782 0x1261c3804880f7 0xe1c018808b00d1 0x73c24e409d8692)) (q (w 0xb417e82ac8157 0x27fc2f18818816f 0x5ec242874c81cb 0xeb20a5c1e50bda) (w 0x8920d0c3b105b6 0x13a40b4812d039e 0xa4601d85d4839f 0xa5627482c11375)))) (q (q (q (w 0x173216dc0170d3d 0x7942334309869e 0x1184173849c8733 0x201c4308122873f) (w 0x8f440d43ad8b3a 0x3de07b87f68763 0xf7e35780810d61 0x100a1f8c85d0c15)) (q (w 0x13643a2440b9242 0x1cd426b876a8823 0x102c23d8264882b 0x105e22183f51242) (w 0xf5a20dc1e30a91 0x14d2171c2df05c6 0x143a1ebc77f1372 0x1f7a0e0c5130382))) (q (q (w 0x1c5416d4017802e 0x78622281e088f7 0x1bca222c5190f55 0xd3c09a448b8a32) (w 0x93e28c824e826b 0x64200bc01703f1 0x115c30841918672 0x63615e818c83f3)) (q (w 0xc0222bc4371095 0x10cc0f543018236 0x8661fa821883d7 0x241a172c2b305c9) (w 0x78c50a44938866 0xbce17985d2893f 0x6ea07dc52101f5 0x2c14841bb887a)))))) (q (q (q (q (q (w 0xb741e1835e8977 0x13643b0435f8bf6 0x132e28e850a8983 0x1b9a268c44d127d) (w 0xcfc4e644db89aa 0x20ac23f83f309cf 0x2042274c1250712 0x276c09b44eb8fba)) (q (w 0x8cc272896d09d6 0xe2c11080b104fe 0x13a439e80810e5e 0x64209bc1250a32) (w 0x64609283f31056 0x20439e85191055 0xce427344e9824a 0xce428c83f28673))) (q (q (w 0x1cf41c4812509d2 0x57c0c244e78102 0x4dc20081f700c6 0x1f7448e850304b2) (w 0x7c4175848b13c6 0xce435580b109ee 0x1a144ed8221051a 0x1cbc28c838b07e6)) (q (w 0x4de34b812509ce 0x199c37f823d0989 0x13dc1e5891d0a0e 0xe2c13f83ed139a) (w 0x1cf4040872f0a32 0x93c07f848a83e3 0x2344e683370d56 0x14644ab81f107ce)))) (q (q (q (w 0x1cf4040872f0716 0x3fc245836e811b 0x2341f986850da2 0x204397838b0a32) (w 0x20c44b6408d8e7a 0x111426184a100b2 0xe2c046835d049e 0x1cf4040872f0a32)) (q (w 0x27344ab86b8811b 0x116c04e8069079a 0xe2428c848d0d2e 0x1e7c3fb41f1811a) (w 0x1d7c1f481e90766 0x9bc28c847105f2 0xfa4187813283d3 0x20b2099c9cd079a))) (q (q (w 0x7c60f8872f04c2 0x199a099c3890265 0x49c08f86ff03d2 0x142c2648133106e) (w 0xe2424681f1125e 0x23409b862d0a32 0xb7c2b3871c811b 0xb52099c4c9097e)) (q (w 0x1bc209bc2d7054a 0x25fa0f4c6bf0456 0x8e436c41f1887a 0x966113805283ef) (w 0x54c39b42618de2 0x1062152c38b051b 0x96216ac75b0a56 0x220a175c75b09ba))))) (q (q (q (q (w 0x1efc1d986310242 0x101a17cc2b50fea 0x25bc0a88481054e 0x1d8422182190316) (w 0x86c10e85d105f2 0x1840b984cf040a 0x14ac0f481e50942 0x1bc416a837313ea)) (q (w 0x185405084668437 0x5b410c42f98c9e 0x1fe210cc443039e 0xecc1f581eb0642) (w 0x8643b084870fea 0xbe404a811f0ba2 0x79421f84a10436 0x7a415282d506e6))) (q (q (w 0x1bc44fa852b0db2 0x86429882f88433 0xa9416a837303ca 0x14ac36c81e90de2) (w 0x86e2d381368433 0x86433680c101ed 0x1bc41b981e500c2 0xf244e5421983d2)) (q (w 0x8ec04e82a7079a 0x8643a283490d46 0x21c40a2421985aa 0x1cdc26f825885f3) (w 0x31210cc6f10432 0xb5410c876b060e 0x1bc427283db054a 0x86621a8822818b)))) (q (q (q (w 0x15542af85e710f1 0xa96438816e84b3 0x1dca16ac99d0ec1 0x21bc06f430780c2) (w 0xeec0e040d981b2 0xce615988a68383 0xdbe50781730465 0x79414287af0759)) (q (w 0x1b1411586a5014e 0xdce3608a0f0d86 0x4e435d81bd04c9 0x201c0bd899302ae) (w 0x1b220dec0610ff6 0x49401e4107820e 0xc8420281a90362 0x256c25584630c42))) (q (q (w 0x29c36781e5094a 0x1fd201ec6a5087e 0x1b1415a87b50262 0x247c352843503ca) (w 0x1b0c135826d00a6 0x12843638373141e 0xb7c08a41318da2 0x10840b6822310e2)) (q (w 0x18e401e84850a12 0x6f42ce85ff0a92 0x1b0c0f28053087e 0x110c1fa84e5141e) (w 0x195435280a70d9e 0xdbc50786c304de 0x1a94098836504d2 0x216201ec373123e))))))) (q (q (q (q (q (q (w 0x25b4083411583f6 0x139401e86d70a46 0x14c01e86d7021a 0xf648f86a506de) (w 0xf4365804908e9 0x124083403d80a6 0x1240e486ca8093 0x1b5a083c03d0d9a)) (q (w 0x23fc47a8123095e 0x179c367855f0afe 0xad416383e509aa 0x1b1427a81070d5a) (w 0x1b2c1b784e50536 0x14c0248a0f0d86 0x1192083c03d0d9a 0x48e02986ad0886))) (q (q (w 0x27c05e83d712e5 0x26e406f81811152 0xf436686c50da6 0x43436b409f80c2) (w 0x10ac09187ff065e 0x14c02486cb020e 0x41e030803d0d9a 0x1b5c3b684470da1)) (q (w 0x1de416b85b307ba 0x37c2ad88650aaa 0x1b3402486cb00c2 0x1b5a086c42b007a) (w 0x1ab416384470296 0x1394215810d0562 0x17141ad84cd06de 0x25c06f855b0c02)))) (q (q (q (w 0x1b2414d810706c6 0x124365806108d6 0x26da086ca0f0d86 0xa8c19c82dd135e) (w 0x43448c86cf1136 0x37c2aa855b10ca 0xd8c31c80970162 0xe6c1d283a906b6)) (q (w 0x1b143698061020e 0x1b240b9829b0d96 0x1b34029804908d6 0x2492083c429007a) (w 0x26b44b485b709fe 0x1a940c981e5087e 0x1b0c02983a90456 0x1b341978107141e))) (q (q (w 0x58416c410d807a 0x43440b85df0ff6 0xf4366832f020e 0x702086c6c10dae) (w 0x21e2091c8550f5a 0x4c62cc85a10f46 0x1b2a09ec13d09dd 0xf436680490fd6)) (q (w 0x143c24288ff0d5a 0x29c36783bb0f16 0x124365803d0d9a 0x1b4424a88fe8297) (w 0x18341a5801108ae 0x64110835d054e 0x25c454863906c6 0x26e406e80df119a))))) (q (q (q (q (w 0x52c2aa85af0bb6 0x1b3c1dd81070d8a 0x11ac364810d014e 0x1b34029891f0d4a) (w 0x18402486cb007a 0x24da00cc91f0d4a 0x6f42ff40a78a52 0xcbc47f84850bda)) (q (w 0x204a083c43f03ca 0xf436683bb010e 0x7c0ae8174810f 0x15cc06c8123114a) (w 0x69c16c80018002 0xb742dc88510216 0x1e8c18583e30646 0x168c2af857f0b96))) (q (q (w 0x185c30d839b074a 0x12143f788e10c3a 0x21c36b8447003a 0x1b4c36583bb0d82) (w 0xf436680530d8a 0x1242068a0f0d86 0xc8c1598800803f 0x14c1fa84648093)) (q (w 0x8d4365401f803e 0x37c0108456810f 0x1842aa85af013e 0x200419483230f8a) (w 0xeec3528061086e 0x1b04115803d0d9a 0xd94356838d06aa 0x7c368803d0032)))) (q (q (q (w 0x660298019010e 0x1ee200fc32307c5 0xc6402140218542 0x10e26e8018807b) (w 0x40a029c3851055 0x14741f4408787a2 0x36626f8018813f 0x15ba081c4df0e59)) (q (w 0xa42085c349070a 0x2043b2410d86f6 0x52e26f87348247 0x2b605880ad0521) (w 0x1caa0aec4d90519 0x1364062416d89be 0x64e26c823882eb 0x32e06980cb0521))) (q (q (w 0x6c600c88351211 0x74a0e0c4d90031 0x1fba0e4c16700e6 0x53417441d38f16) (w 0x8bc00c844307ea 0x10141538480829b 0x7ee22183f504ca 0x8d6378822f0381)) (q (w 0x102a146c2e90031 0xec08b82210596 0x8d402386e302ca 0x5fc35d8421062e) (w 0x8bc22183f509c2 0x134a0bfc1e10dde 0xd24034803b011e 0x140402386e302ca)))))) (q (q (q (q (q (w 0x7840bf840503f6 0x24dc22183f509c2 0xbbc377814d045e 0xba201dc22f0032) (w 0x6401d808f8a2e 0x7ea01dc937045e 0x279c370414d82a2 0xf44022811282cb)) (q (w 0x6bc15f816b00ee 0x8841ae85e50696 0x47c05984690a62 0x1fdc2a486570c76) (w 0x41c37281bd0b3a 0x79422183f509c2 0x1a9c21f822d0db6 0x1bc437781650076))) (q (q (w 0xd2c2054077851a 0x1014370821706ba 0x1214257849512ea 0x148c37283bb003a) (w 0xfd4371828d00ee 0x1de37889370886 0x116160804506f5 0x6bc490810f082d)) (q (w 0x1140c685e5022e 0xfd4221803b0692 0xbc07a404589c2 0x59422183f5008a) (w 0x41c372404580ee 0x146c28c86ef0db6 0xec35380450a2e 0x41c353403b926e)))) (q (q (q (w 0xf8c0e985da808b 0xcbc00e84850776 0xe1c37183fb0dde 0x1de1fa84430076) (w 0x6bc0ca82070611 0x140b7856508ba 0x17d41fa8887000e 0x12740c5896e81eb)) (q (w 0xfd407a82df08ee 0x146c118822d0042 0xfd400e83db09c2 0x8601d80770886) (w 0x1de03b80d90dc1 0x145c11780450ddd 0x11603b80210db6 0x162c36d81070ddd))) (q (q (w 0x1dc022822f0d4e 0xe242fa40218042 0xec01086e50716 0xe2c37089e70043) (w 0xa1a022c03b0dca 0x8411a4077889e 0x43e010828c81eb 0x1bc401d838706e1)) (q (w 0xeec47041138042 0xfd4022801d090a 0x44e08986e30886 0xcbc21f88f70e25) (w 0x110c1fa801d090a 0x16e400082dc822f 0xf8c06f83230006 0xa9401a822d0db6))))) (q (q (q (q (w 0xc2c08b86ef092a 0x172c3fd86010f46 0x186c2d1855f0afe 0xeec30e86170c32) (w 0xe1c37180610fde 0xea41cd83a50dc2 0x138420681130742 0x1bc401d86eb0dba)) (q (w 0x11400e84850042 0x3d4353844307ea 0x1622000c10f0412 0xd7c4df89ab10aa) (w 0xca43e6878b0b42 0x155c2aa855d04b2 0xeec03080df0fb6 0x21544eb80e68007))) (q (q (w 0x1e8c44b835e8043 0x16642d081310f16 0x26c29c82370042 0xeec4de8003014a) (w 0x137c39b83870e8a 0x1afc01ac7670e4a 0x64206822b126e 0x110c00e8485044e)) (q (w 0x1d1201dc3f50942 0x25c4558003052a 0x102c1a5835d0442 0xffc26f864f0e6e) (w 0x12142068061006a 0x1d9c39284950942 0x12bc20184050272 0x110c1fa801d0076)))) (q (q (q (w 0x8ac35f82270032 0xd611381c08007 0x79403b40038006 0xaac3578735065e) (w 0x11608386b08077 0xc13e83db014d 0x13841cf8540814f 0x5340c7818b07ea)) (q (w 0x23f414840e7844e 0xe340a6818b01ce 0x741ed82270456 0x29c001844307ea) (w 0x3d6240896e81cf 0x8140e7807113d9 0xe1c14a80cb0522 0x110c1fa801d01ce))) (q (q (w 0x1afa038c0a70006 0x105426c80e7820e 0x53c00180a7070e 0x6403882a904ca) (w 0x138416f82f9044e 0x14001844307ea 0x262400e40a780e2 0xd12087c44307ea)) (q (w 0x43c03e41138626 0x110c1fa801d0226 0x135c01d410f87b6 0x121420a80e70492) (w 0x10142318809003a 0x29c40188ab0456 0x1c001844307ea 0x89c00c8071000a))))))))) (q (q (q (q (q (q (q (q (w 0x1e3e080768007 0xee0878179065e 0x118c015802710d6 0x7424288f504ca) (w 0x8ac113888704fa 0x1c61fa84430006 0x84423182010075 0x22ac014802d080a)) (q (w 0x13c4264835100e2 0xbb418d8383110e 0x5140b4822305be 0x7424284e1084a) (w 0x89c115800304fa 0xb622183f5052a 0x170201dc80b036d 0x1c0f2865304de))) (q (q (w 0x9f4278803b065e 0xc14329400789ee 0x1e2c30084a903ca 0xcbc1f185db0bc2) (w 0x1c4b182e10766 0x221c0058309043e 0x62c4b7846308ee 0xaf40b8845d0156)) (q (w 0x7424284e1005a 0x8ac001844307ea 0x41c1ef4007844e 0x1e001822b000e) (w 0xbb2016c22701b1 0xb439a403b8446 0x112003c001000e 0x1f2414840458456)))) (q (q (q (w 0x62c4b785010a82 0xa541a4818d093a 0x89c115838709f6 0x1c627083f50886) (w 0xc02380450e85 0x740038071044e 0x4001844307ea 0x145c115858a800f)) (q (w 0xe0008003000e 0x22ac10283510ced 0x1e22183f5052a 0x8a4022c02d0ded) (w 0x1de26c870680e3 0x89c00c807107f6 0x1c600082290006 0x64053c04700ed))) (q (q (w 0x16c442340ab844e 0xac4197843f0946 0x126c4b7814508c6 0x1c1424283f50316) (w 0x11400040d98d52 0x36424e40458006 0xe1c1a4822b031a 0x138405586f9008a)) (q (w 0xfd400e8001044e 0xe03880030886 0xe00182290001 0x761c484d90ea1) (w 0x7449b81750a51 0x7611380190452 0x11628c83890919 0x1f4038c6410c51))))) (q (q (q (q (w 0x1cac45180a9087e 0x74402286b30e9e 0x9e40cd81c7025a 0x11dc00584f7069e) (w 0xac00c82db07ea 0x6cc0a88027005e 0x110c132822711ea 0x7600e82bd0562)) (q (w 0x18a4054843f093d 0x1acc3a786fb0e56 0xc7c03e803b0712 0x5a4435814511ca) (w 0x9c00e8425083e 0xac0d98151005e 0x138447a82650272 0x8a4113801907ea))) (q (q (w 0x62c07a401d8886 0xaf4005830908ba 0x138410f82230d76 0x32c113844307ea) (w 0x138406582a90906 0x9e00e844307ea 0xae18481830a51 0x1c2017c2a90015)) (q (w 0xf64054843f0106 0x1464359874f0e56 0x6a44b7818f08c2 0x237c1a882fb09a6) (w 0xa44156806704ea 0xac49080b7005e 0xa5416d8937043a 0x7411380190452)))) (q (q (q (w 0xaf41588421004e 0xfd422184e1083e 0x10fc29985828057 0x1d3c37d81e500c2) (w 0xac401583890d66 0x1384210841f02ae 0xa6c114844307ea 0xe1c0b6402b803a)) (q (w 0x1174258402f8712 0x10144b780070316 0x1e113844307ea 0xecc01dc1cb0cc5) (w 0x7942fb896305c2 0x19e359874f0df6 0x3d40a2818b08b9 0x1c17d80670a32))) (q (q (w 0x1214017893705da 0x138400e80270056 0x89c00c844307ea 0x1e00080030452) (w 0x89c28c81c10189 0x11c294401d926e 0x8a449b801d0e72 0x3143a8401d844e)) (q (w 0x40018035004f 0x1ce41c582fe8057 0x1c00e802b008e 0x400182270032) (w 0x7626c8026800f 0x89c00c80070ad6 0x411580030002 0xe1de83e08003)))))) (q (q (q (q (q (w 0x1bc4003c00109b5 0xe1c461402b8456 0x8bc023402f8dc6 0x19e1fb8186806b) (w 0xba038c00111a9 0x4373802b006a 0x8ac038402b8456 0xac118869480e3)) (q (w 0x21429c40838896 0x168c31181870096 0x179c02e805100ae 0xabc1f187fd06b2) (w 0xd6c01883b30536 0x6437586dd013a 0x43738439045e 0x12e1a486e5065e))) (q (q (w 0x1b8a028c55f1089 0xb6c04180350096 0x1b8411886db0dde 0x12e015822b00e2) (w 0x24c411785190519 0x12c115802b0896 0x12e18583d68057 0x42c22d821502a9)) (q (w 0x3543728519049e 0x1a9c02c80430dc6 0x1bc400086e70056 0xcfc1f9405d800e) (w 0x17400088d680e3 0x20e126858880bb 0x2160e0822700b9 0x250a055c4df0d5d)))) (q (q (q (w 0x16843fb8665079e 0x1841c480df0aba 0x1bf439d80a903ca 0x8a4021872d0c92) (w 0x2ac02380190a32 0x17401580010032 0x191205bc085018a 0x2da06cc6430102)) (q (w 0x1bf205bc05d044e 0x6c405584dd0732 0xda055c01901e2 0x89c00c80ab048e) (w 0x8a40158001016e 0x89c03c40ab80ba 0x16411380190252 0x404280c50156))) (q (q (w 0x1fa2042c02b00ba 0x404280ab844e 0x32c086408580ba 0x10a05bc2210062) (w 0x405540e7844e 0x17841f140ab80ba 0x1c6c0dd829f06ce 0x1d140a1832f00c2)) (q (w 0x3d626c81e50eb6 0x3d4023c0470251 0x29c40e40f58032 0x6411480ab01ea) (w 0x4426805d044e 0x6401580011086 0x172053c05d044e 0x64000810301ce))))) (q (q (q (q (w 0xa1207ac05d044e 0x13c0dd87c70b3e 0x10ec0f2832f00c2 0x42e0548088820f) (w 0x1ac1bf82b10b65 0x91c3cb86130cca 0x13844be83490032 0x64055802b0002)) (q (w 0x29c07a8387044e 0x1922035c05d0452 0x403580a1020e 0x17411380190156) (w 0xd241c380b680d7 0x40358842816f 0x2dc11380190056 0x1ae02e80a701ea))) (q (q (w 0x41e33783b31441 0x28408380310195 0xac03586a90c7a 0xe1c11380190156) (w 0x29c07a80b70692 0x1102015c05d0452 0xe4c05c84490e4e 0x29e197806b80c2)) (q (w 0x2ae1e087a70fed 0x10a05bc0d50031 0x135c0cb40cb81aa 0xac073874681ab) (w 0xae000805d010a 0x6202ec0010f75 0x1b9402e8085844e 0x10e116804280bb)))) (q (q (q (w 0x25b400084df0cd1 0x148c113801909c2 0x235c015844700ba 0x138402e852312da) (w 0x17601584470002 0xd942fa803500b1 0xbc00386f10002 0x1b9c00386f10372)) (q (w 0x8ac003c02b0002 0xd60168006805f 0xdd429683530cbd 0x133c2a58423047a) (w 0x25ec3cd87e7092e 0x1842be86430d0e 0x8e401a872d0d5e 0x24cc1c3803700ba))) (q (q (w 0x89c00c8229005e 0x40158447000e 0x640008046805f 0x7da01ac007044e) (w 0xbc11380350002 0x89c00c84d9000e 0x4175402f800e 0xac0178517000e)) (q (w 0x89c003400189b2 0xdaa000c0010032 0x13740814007876a 0xbe35583f28057) (w 0x152201ac00b1051 0x4425d404783ca 0x494038405d802a 0x20ac23f805c80e3))))))) (q (q (q (q (q (q (w 0x31202ec12500e2 0x20437c407189aa 0x4401a40f58dee 0xd44064837c806b) (w 0x41e28c89428207 0x170a086c51909e9 0x1e12087c0c9019e 0x25ac2c8411389c6)) (q (w 0x9208bc0010d6e 0xc42de4025822a 0x4b64908890824b 0x15e02b80a501b5) (w 0x6206dc0b111dd 0x2cc00c41458b2e 0x209c4fd81048167 0x53e1e681aa829b))) (q (q (w 0x6204fc33d013d 0x5a61c8816586da 0x215a0b2c4d902c9 0xf54082416b865e) (w 0x3b628f80ec820b 0x620b7c0a1033d 0x85400c40af815e 0x2d605a801882e3)) (q (w 0x8ca0bfc2570031 0x8240a841838412 0x636109801882a3 0x620c7c8050031) (w 0x232c00c4197910a 0x6a647d8018833f 0x620d7c209084d 0x1a1400c41b184be)))) (q (q (q (w 0x6ce104892c8033 0x20420dbc209072d 0x82409f41b98412 0x6ee1048576827f) (w 0x1e20dac2090369 0x82403d40798412 0x6f6000872e80f7 0x19a0e0c06103fd)) (q (w 0x90c04140678b46 0x1de4430804a8107 0x26d2025c5990b3a 0x214402582831102) (w 0xe9c1ce83bb0b72 0x14d434882ce8097 0x9ac4da85851372 0xa0c44088550efe))) (q (q (w 0xeec025813104b2 0x26604c82ce8097 0x132c253894f08b5 0x20604081528263) (w 0x142c3a2415389b2 0x10c20e3c23d0492 0x73e14188551102 0x1b8a0e8c0b9105d)) (q (w 0xd2c01a41d3903e 0x17c42564035869a 0x4161e9810483c3 0x4920fbc3c104e1) (w 0xd241bf80cf0192 0x1f2064c4e3070e 0x256c2b0861f03aa 0x121c40c87d50bfa))))) (q (q (q (q (w 0x1adc21783610d52 0x13740b840cf8002 0x33c35e85170a16 0x248417b82fb0d6a) (w 0xd741ad804105fa 0xf5408286b3058a 0xe1c1a483cf07a6 0x4064803d0562)) (q (w 0x18da01ec671013a 0x1aa406d81a90c26 0xf4329806906c2 0x16f40dd86888193) (w 0x244425380db0352 0x33e1c383490002 0x32606780c90d65 0x121c137832f12bd))) (q (q (w 0xecc00086b70d7a 0x138c1c380c91276 0x194c1b086a90692 0x28c29f40cf807a) (w 0xd2406786b3008a 0x28e06484e3070e 0x394158867b0d4d 0x1adc35e80a30d6a)) (q (w 0x194c1b086a90002 0x32449d83b3007a 0x28e1a484e3070e 0x141ed83591345) (w 0xd2427180c91276 0xe1c460844d007a 0x3fc0da403d8146 0x1acc098814d02e2)))) (q (q (q (w 0x145c307835d007a 0x341c383490146 0x262a006c1690192 0xa6c04b82d310ce) (w 0xd415a835b06ba 0xc8419e861f08fa 0x6ac1f683e90242 0x3435880010d6e)) (q (w 0x187a01ec5230716 0x1af409081791206 0x31428c803d07da 0x1aa400086b702ca) (w 0xe2c00686b106c2 0xd8408b86a8807b 0xf4329800d0d62 0x28e2b586bc807b))) (q (q (w 0x435b8059133a 0x1acc00681690d62 0x4434403d807a 0x34358803d0766) (w 0x3435880590146 0xb4357400d82d2 0x2702006c6a7001a 0x4d4162402d84da)) (q (w 0xf627183890226 0xde41f48133061d 0xb9c01e40a38992 0x137c0de403d8002) (w 0xa241a184548193 0x4271823109ea 0x8c400640cf8a42 0x141c0aa858c81b7)))))) (q (q (q (q (q (w 0x14e401040e58a76 0x9dc4b2410584ce 0x1b82089c0d302ce 0x27cc394411791a2) (w 0x2142a382fe824b 0x1cea099c6e309ca 0x1b8c099844d01ce 0x29402a83948267)) (q (w 0x5cc0d78128826b 0x5560c6812e829b 0x5cc0a6856b016d 0x32099c1330e72) (w 0x4a4099814d93e2 0x23ac00b825082cb 0x4cc006851702ca 0x4cc092800c802f))) (q (q (w 0x19c3034017802e 0x19e0f285ed028e 0x79421a832f11e1 0x121c04986f9001a) (w 0x439e80170e86 0x10d41978146824b 0x1cf4006848703ca 0x1fec0b041338002)) (q (w 0x19c2ff82f502c3 0x49409983dd0bda 0x3421a870d0e7e 0x1d0c24380930df2) (w 0x19e000873d002e 0x37c2078a0d0ab5 0x10d403085b30ab2 0x19c042412583ca)))) (q (q (q (w 0x8644f2881a80cf 0x439e848b047a 0x1be400b874303ca 0x19c39c800d0126) (w 0x4a626f87290252 0x9a40ab81bb0449 0x9fc288857b01fe 0xc40dc878b100e)) (q (w 0x16642ce873b090e 0x206c3cb84c909ee 0x71c28585031202 0xe2c04b812908c6) (w 0x10d426f8729049e 0x1d0c0f280010e7a 0x3404986f9002e 0x19c39c851909ca))) (q (q (w 0x1b8a00bc6e3010a 0x23b200bc0170456 0x1d3c3a4862903ce 0x9ac0ee858880cf) (w 0x215422f8283050e 0xa4c07386788127 0x8ac2f240e78b7e 0x11344a080f28253)) (q (w 0x39c45582990522 0x3ce04285e481cf 0x32c30440e781ce 0x11ec2df836508b6) (w 0x1642ec40cb81ce 0x3406580e708f6 0x39c23d85bf0332 0x162065c1290ba2))))) (q (q (q (q (w 0x174414881290ad6 0x32c14b859480b3 0x16602c85d901ce 0x92043c121010d) (w 0xee402440258012 0x28e25f80a28093 0x32065c4870825 0x1144006412988a6)) (q (w 0x55e115800c8267 0x320b2c1ef0019 0x194006416783da 0x18e031800c80cb) (w 0x320afc15f0019 0x5cc0a8400d830a 0x5a60b9845482a3 0x7320b9c1730305))) (q (q (w 0x1134201405980b2 0x39c14c805908de 0x3cc26c85d10522 0x39e27b891c80b3) (w 0x197a079c389029d 0x86a0a7c729079e 0x15ec0be815b0046 0xad42e588070f52)) (q (w 0x8e3fd845700c2 0x15120adc41d11f1 0x5cc09441798556 0x2404089417d9182) (w 0xbec03d83d90f36 0xd6c1ae892b055e 0x138c00280d3127a 0x183c460844d0692)))) (q (q (q (w 0x2c402c40058a2e 0x56a058c0690442 0x10447c40d38692 0xcac2f8403f807e) (w 0x121c21b82190956 0x1540a081da8083 0x7944da82808227 0x15742cd810482b7)) (q (w 0x56c4df85930f9a 0x79421a81130a72 0x4400a80588227 0xf3437a400b8016) (w 0x5601981508023 0x2a019c3370015 0xe14413805313f6 0xa741e8800a80a7))) (q (q (w 0x24007805882a3 0x19414840098026 0xcbc4e4400f80c6 0x3f42dd800a8027) (w 0x1d4048811107aa 0x344407826304ee 0x18e004880b0236 0xedc194809305b9)) (q (w 0xc8c247895e80cb 0x17bc1814091877e 0x228400540fd8bce 0x12f425b84c70932) (w 0x176c3c586d482b7 0x60e19183bf07c6 0x4a40ab84fb0dc1 0x1b820c2c4df0a2e)))))))) (q (q (q (q (q (q (w 0x66626f818d82ae 0xf8a0d4c1570ddd 0x23e20b5c32f02d6 0xf8c15885e700a2) (w 0x138c028c32f02d6 0x6a414d83b3070e 0x2744488069012e 0x5ae00481850332)) (q (w 0x55c0d484330dd1 0x5ae000818502d6 0x34a0c2c1291181 0x1a401881bb00f6) (w 0x14203dc349070e 0x13643b0876b0866 0x1a41d9829b012e 0x404e8891070e))) (q (q (w 0x5ac0ae800909c6 0x6ae26c81e880a3 0xf5413d416b82d6 0x16a445880aa835f) (w 0x2ae2c083af0646 0x2ac17982f50ff9 0x168c2af81048157 0x187405f80bb036b)) (q (w 0x2ac1c7871f0212 0x14b4137823f0122 0x2461e0843700c2 0x1f3430089bf03c1) (w 0x2ae0f2859b0b3e 0x2ac30084890bd9 0x1f6a055c4350b3e 0x27403483b3012e)))) (q (q (q (w 0x5ac0648009065e 0x281a05dc0010ebe 0x2fe28b84fb09ba 0x131c4a080150805) (w 0x281c00ac46f11d6 0x1e6c0c584dd0ea6 0x2fc0de83a30c96 0x5ac3b080bb0a2e)) (q (w 0x2ee004800109b2 0x160c04d80390209 0x181c2d1855f0afe 0x79438487310026) (w 0x25c0348735086a 0x1d6201cc0bb02d6 0x1c84048866b035e 0x27444881250ec6))) (q (q (w 0x1cd205fc00901e2 0x1ea05fc0bf024a 0x1ef2082c4e30002 0xf7401689ab03be) (w 0x2ac3c587cd064e 0xa1c3cb85990b36 0x7941d3839d048e 0x1c2439a87f10c86)) (q (w 0xe405f81050e62 0x2ec00084d902d6 0x14058402d89be 0x6bc048866c8073) (w 0x1cdc3ad809d1122 0x24600487250ece 0xe600483870071 0x8f431780d10311))))) (q (q (q (q (w 0x4bc22688eb0386 0x5cc01c872d0f1e 0xf6c04885170f36 0x2ec01680f10942) (w 0x137413e816b09b2 0x113446040918012 0x13e4080819a8157 0x113447581b3098e)) (q (w 0x145c082872d025e 0x1ec39b40b18012 0x1ee27180010162 0x136404884dd04fa) (w 0x113400a402d805a 0x137c01640158a2e 0x14c07f8130805b 0x2463a3872d0f86))) (q (q (w 0x1e6c0c5801509ba 0x1d22058c0090a2e 0x24fc395408d811a 0x145c058812909f6) (w 0x4b418a867a8163 0x13ec0b487dd02e6 0xea05dc3870002 0x1d3c0d781e5090e)) (q (w 0xee1d985190e8e 0x224403480ad0176 0x4046827d013a 0x279404940bf8012) (w 0x189c19987f10bda 0x10d41c485190322 0x2fc39887350e56 0x24e26e8001011a)))) (q (q (q (w 0x1b9203cc0790e8d 0x4cc08680bf82ae 0x4b61c3810989c6 0x4b403cc4dd00f1) (w 0x175c0588093031a 0x3c401684fd0342 0x1eea049c02d003a 0x137c04940b1802a)) (q (w 0x141c2d183b08127 0xc842f680a30c0e 0x286c330412d87d2 0x1ee26e807a82d7) (w 0xecc0a7878b13fd 0x1fc440d812d0b32 0x41b2807b0e6a 0x91c022851904fa))) (q (q (w 0x43421581050c86 0x63403dc4e30712 0x9c08281bd0e56 0x131c080418989b2) (w 0x11cc3a38503089a 0x2c628b80b109ba 0x24c01684df0311 0x147407f8052805b)) (q (w 0x2a049c7c30262 0x147404f848d0022 0x113401684b48023 0x3840c9409f9182) (w 0xb427184b90db6 0xe84383409f813e 0x13cc08c40e18df6 0x39c00583110636)))))) (q (q (q (q (w 0x2412a81f302ee 0x2241d1897c81cf 0x145c1c3801501ce 0xb0c06d80b101da) (w 0x22604f8387005a 0x45a058c0e10ded 0x2c40b683870452 0xb404f83870112)) (q (w 0x23ac237815a8113 0x3b400a82c8813f 0x27401682c301b6 0x2740ae80090112) (w 0x1e72044c0090112 0x1bfc0d78659065e 0x217c4ec40b18e0a 0xd6408788f90562))) (q (q (w 0xa6c1d9832f055e 0x2c437e842d0df6 0x437d87050dfe 0xc4448809d09c6) (w 0xc600483870692 0x246c27d83fd0575 0x224408280310a36 0x742018c089005a)) (q (w 0x189c15b830d038a 0x9cc0d684630516 0x9744f1811d0a16 0x156a058c009086a) (w 0x288406f83bf0346 0x190c48583a7073a 0x386030832f0e12 0x384058879d0cbd)))) (q (q (q (w 0x1cd43f88435065e 0x146c27e8001037a 0xc416184df07f2 0xb0c06d802d0112) (w 0xc4015802d0062 0x1da018c03102da 0x288437740b1805a 0x25c04e82290766)) (q (w 0xc4058800900d2 0x36c018801d0112 0xc40ae80310162 0x22627b809e8063) (w 0x27e1e483cd06d1 0xb406d81570db5 0x38605180fa8163 0x131c20481390729))) (q (w 0x20dc28182f7047a 0x33c030847707e6 0x2c271810d02d2 0xe2429380e1079a) (w 0x41448580450002 0x19f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231),(1,495449291633688638),(2,42041723982074872060323941731091406901),(3,1540284404982276118),(4,163),(5,14631420108),(6,8560081975006121230376),(7,1080944184649654312),(8,9335137992517187469527),(9,111225344837137535037087785),(10,9335137994712853946409),(11,16980295766),(12,1153060607123234868),(13,4169401036213244305413),(14,16912220213),(15,193520556818511),(16,14906410421716555046953),(17,8539151965799054203329766467436585),(18,72845455315073572302602373),(19,16912449632),(21,15302557749),(22,118203741642805),(23,633901773527669425848832401568),(24,123159731478581),(25,1085491219885859020),(26,117112150016204),(27,125357210992693),(28,626470505924143936558767251509),(29,2865990163647872446680054703845875443778986025),(30,15101288663),(31,9076770979996406718599),(32,500916249433723415501315233007720894660649),(33,1581157),(34,139103322202327),(35,11806479219254303727645),(36,468427693399597064),(37,2150175606465433765494006401540125),(38,3579082717203525869585),(39,1072087508490764745174706987016),(40,1080982114578898984),(41,9445818456958974992544),(43,153935184838661),(44,9798992004),(46,77380107905920325609824401),(49,626470505591985433147398660241),(50,53171270007003704591520698593307959337),(51,594280740356400289279742648328),(52,14430150804),(53,609131789255712050023773110313),(54,108313439338637),(55,193520556802079),(56,16913277029),(59,138551350526005),(60,76473413554719602720374837),(61,42041399441220155681363222382781046825),(63,14943123743886230568966),(64,8322211925),(65,15089999660526313381934),(66,1499188),(67,1153045213557809297),(68,633901773933556346114761162927),(69,8191322759755786788996),(70,1139537160098857056),(71,141303418896437),(72,5192923329040899346388852876771412),(73,9335137992516717682845),(74,959367336615452819),(76,51682885214227),(78,122060220833954),(79,1031448024693006549),(81,633901168695811224612038705367),(83,609131789255712054972045336617),(85,1139543212245582039),(86,1080981019094589574),(87,117107988783156),(88,118203741544488),(89,117108525670452),(90,117107988668468),(91,1026874047126208553),(93,42540427909025656210024456089529393193),(95,15033172008),(98,16913277052),(99,119696643127111072944242717),(100,14227914805),(101,508963387104108575),(102,14227767360),(103,626470203729582510051963609129),(105,74357424381469331945603206),(106,15302557821),(108,1139528367697264668),(109,1581096),(112,5192923325716242693542920670863553),(113,876630),(114,9445872501803837989052),(116,860288145685758111),(118,139104395731117),(119,77379554463034924505817175),(121,132506252402895),(122,1139528367697559616),(123,292760366138703880),(124,423386197285642262),(126,1945612220541706319),(129,9076798002144061153427),(130,118211795451957),(131,9335065933273478979741),(132,9335083944373385953320),(133,125358553079829),(134,1139545961226051800),(137,153825244208459952529327438605452329500678),(138,1085469776657268881),(145,712789),(146,4169428084750654185492),(148,16175145000),(150,23386847554659227422965937894778204768076923674665),(151,1139543212245549244),(152,9335137992516717682876),(153,15638241320),(154,270245117452124165),(155,812186592599971418775486529540),(157,15033966688),(158,37782769078483210838540293),(159,968374532380041269),(162,1013428127953821748),(163,34156213156237184156172336),(164,31435650401704760047861777),(165,131955623329845),(166,426024),(167,8302039252440206442526),(168,77379554494590914330362015),(169,5839167541),(170,9335137994715539218484),(171,1499176),(174,16913170485),(175,96218475716648),(176,1896077570899214377),(177,4169401061503622676521),(178,132503030849576),(179,97318524297256),(180,1080992019110461481),(181,55011954472556306771705897),(182,123159530176565),(183,11807303351597028188189),(184,12684795956),(185,105565330513961),(186,16913276981),(188,8449581681490282053765),(190,76473450394164553202450485),(191,139100906020916),(192,18790817814),(193,6913007695),(194,1139543211373158440),(195,14906410425567597305909),(198,14227767336),(199,1139514621251829812),(201,16913301557),(203,972894631594532916),(204,14227513384),(207,1139543210634485812),(211,218257487446025),(212,16107044904),(213,16911867944),(216,1153060609002414132),(218,1072088112990622086581020934150),(219,76472970819351584565633077),(220,633901773121796015282944852021),(223,188031454339142),(224,508960090381164564),(228,71938096854073946101915783),(229,495447640419729439),(231,53171269989667405922270528088012300317),(233,117659959279639),(236,14610330271413866733609),(245,227056735281239),(248,10920927384338698674184),(251,210013230948383),(252,37480722248663321169739820),(254,53332152598548),(257,194070715285591),(261,16107708528),(262,154488296685655),(263,131956697890928),(268,13577312604388663361577),(272,118761551274131),(285,123709354033348),(295,1139542662221308052),(304,16912449588),(319,1153045214162182304),(334,9445746396066468855967),(343,125358017388676),(349,9335079440223869345949),(353,116561117970485),(358,14227955765),(359,51682885140499),(360,62129319837763),(362,9298194909241214246999),(366,15053020595190753755202),(369,123160269340877),(370,53332153065494),(377,2515281262251981731508037960089628),(384,549700692145365843257385468049),(387,436900847075794964),(389,188022797295635),(402,131956831232041),(410,508963388580700177),(440,14228570237),(443,9445872504003666575573),(448,3837359668177857462313),(458,270245117116448776),(460,508942496047636500),(483,47833453682696),(491,119996218165282677155143698),(503,468418346409426952),(504,1080969473349263401),(507,14942340134597927993410),(520,138552827101237),(525,11806479192864413949969),(544,468418346409443336),(546,1139536614907355284),(548,436900846270488598),(555,1477237308465381417),(557,123709488275652),(563,292766964349476884),(566,13429788191944442740780),(572,508965588745044016),(581,1139536614907355324),(582,9445872500154771898583),(585,4169428079254102523912),(595,123709488275589),(608,138553900974133),(610,47833118375967),(616,132506520920279),(621,15302312061),(637,140753059373269),(642,9445872508951535780027),(662,53330676514847),(666,1787965337157812228),(668,1823994134176776196),(670,8855473088854506528832),(673,563003285842878534),(675,1139545961226051797),(679,118761551708181),(681,25994340227052891329839108),(684,508933148923707412),(686,3514649),(687,3547417),(689,153937466695711),(695,1026939476592181452),(700,1010196854899879905402200621122),(702,3726535066004918345736),(706,1783483730447679532),(707,14905446628856040898589),(708,1842030525603495980),(721,3547457),(722,3252549),(730,100066027806741),(732,14942340130748496445506),(738,3481897),(756,122105677222671446914342965),(757,1724939137402593367),(758,111225344864159681416273961),(762,139102583947446),(768,3481969),(775,9445872508950864920789),(820,125358554144852),(823,122060220833942),(831,463918593931976726),(833,34155991619637123955720200),(848,77380587593332631719485585),(907,15436619878),(913,123314603042287727034376258),(939,14610321264217631965228),(948,188023401308247),(954,423386198426435592),(956,3383639),(957,2810185),(963,9445872506201884500116),(965,3383679),(968,141295566454848),(969,140754468921580),(972,33551491928950896100589612),(973,9445872508947844579485),(978,3579091739246523285552),(985,262472608284849956900842233900),(986,508963938336628784),(989,125359358738485),(993,123709488275604),(998,3416373),(999,1720437186975457367),(1000,495447640419844144),(1006,77380587557302186171629781),(1010,2150098845719447346883892655210500),(1014,77380587557302185970278588),(1016,1080990368634101844),(1017,188573828309086),(1018,62129319952471),(1023,3837359667078345834504),(1024,3837359668177857462280),(1034,3579091739246523301948),(1035,193521630584924),(1037,1441214007528095785),(1042,77380144799411771631329440),(1051,77380587521266241387331744),(1055,1080990367291875392),(1064,14610298737421724516418),(1065,193520556679197),(1070,1080943079768596521),(1074,3481929),(1078,2629913),(1081,1135007172125007933),(1085,84931208287543697500405808),(1086,18790916101),(1087,193520556793885),(1092,23689609224),(1093,1842008535035191302),(1098,25635987503),(1102,25636462686),(1110,3837138962656104972296),(1116,51681409089596),(1117,292768064666238984),(1120,1139543212446908631),(1121,14228570213),(1140,130307430326404),(1141,1153060609606951141),(1144,34156213156237184021954608),(1154,227054990180374),(1157,116558701961237),(1158,15301369909),(1159,14227628085),(1182,122060220833927),(1184,9335137996365948010660),(1185,9445746397715736289437),(1192,188022998622275),(1195,9445872495206566863053),(1198,132506788061237),(1206,1153056760108163285),(1214,125354794983452),(1218,4169432588352093732872),(1219,12885426228),(1230,62129319977047),(1235,60480052535383),(1239,1842020080779714564),(1242,1819512527936544812),(1243,227055661408278),(1246,6308945927),(1249,1139514621787897884),(1265,9445872502350774812829),(1275,508942496047464465),(1277,9445818456959042035872),(1283,132506788348004),(1284,128105319366756),(1287,1581108),(1291,1153060609606852813),(1294,1031424377810182241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x33c093825d106d 0x11407083cd0016 0x5d429383890002 0xb0a067c0310162) (w 0x21ec06f40e1820a 0x1bdc28180a908c6 0x121c1c4809d0146 0x2402280010dfe)) (q (w 0x11404f82c2808b 0x1bfc21a81690666 0x138c08687050002 0x18941f8805b0712) (w 0x9c3c880e100ba 0x33c26c838907b6 0x116018802d0162 0x8a408680431411))) (q (q (w 0x10e250838909c6 0x1cb412981430729 0x36c03084d10c86 0x41402180c51216) (w 0x2c19e83f3024e 0x148c1c480f3007a 0x25f202dc031008a 0x10c062805b0756)) (q (w 0xcf41f984d1024e 0xe24079803d0016 0xdc01880450a46 0xb4018804509a2) (w 0xc62268036805b 0xa0c1f088530f65 0x1f342d085e702de 0x91c2ab855d0abe)))) (q (q (q (w 0xf9419180648087 0x15742af85a10bce 0x116030830701be 0x63a02dc88900dd) (w 0x24074405d8012 0x27600489e280df 0xc02051c0090f35 0x2404540b18012)) (q (w 0x33e00481148117 0x7e2002c0090009 0xe1c0c6400989ba 0x49406640e189be) (w 0x154a073c0010e5e 0x14d40c081d903ee 0x176c15c855f0f16 0x205c47889850bce))) (q (q (w 0x29404d832f00c2 0x1c24397832501ce 0x1cd400087f10e62 0x5ea052c4df0137) (w 0x192073c159112a 0x37c191806590da 0xd9405240e9860e 0xe241c3816d070e)) (q (w 0x1ba2052c02d01c2 0x13d2070c00102ae 0x25c03440fb8266 0xcbc271806a80d3) (w 0x40600083250692 0x40404d80a90381 0x3a4035409b86ca 0x138c37782290e0a))))) (q (q (q (q (w 0xd243b1872100c2 0x52c000832500d2 0x29401680510136 0x1e6084807880a3) (w 0x138c099810d02d9 0x29402880790056 0x1e4028801c80f3 0x34407b866280f3)) (q (w 0xec1ad409b8172 0x26c33780d30176 0x4ec37d81e50dca 0x138c00087490e9e) (w 0x22a01dc3f90692 0xd74045c4a7013e 0x29400e83490076 0xee03c806100a2))) (q (q (w 0x5a43dd810d0039 0x14405284e30076 0x33201dc00100f2 0x53a04dc27d09be) (w 0xd9409683b30396 0x137c0f285190002 0x32404d82c3090e 0xf400083250296)) (q (w 0x14403c803b02da 0xee028801d014a 0x5ca028c0db0e0d 0xe1c161407984fa) (w 0x136402880db030a 0xaec08240518076 0x113426c84dd0eb6 0xec226802b0076)))) (q (q (q (w 0x4bc12d80148137 0x137c29284fb0e6e 0x149427d802b09b2 0x14601d80510136) (w 0xda04dc4d102d9 0x230403b40a580a2 0xec1c380a5089a 0x18c09740a580a2)) (q (w 0x14405282c280c7 0xe1c0c281aa80a3 0x19406f40a58332 0x153c1918061060e) (w 0xd9407183490e4a 0x130421b806b09b2 0x23041a484e30002 0x74052844d070e))) (q (q (w 0x19622683871182 0x242c32f80630c4d 0x243c02240638152 0x8f4296804d00c6) (w 0x29413e8173025e 0x1361b2806501c6 0x1c9439b80a90089 0xd94071804d09b2)) (q (w 0x19404d8065014a 0xe1c0c28192809b 0x10a031c04d0056 0x60402d86330cb6) (w 0x34c05c80d100c2 0x5f4002813f0072 0x18c13e84e30002 0xe1c1ed802d0076)))))) (q (q (q (q (q (w 0xec026819300a2 0x112002c051005a 0x1b7416680438216 0x2434021405b805a) (w 0x18c026805b027e 0xec0288005005a 0x2342be864a800b 0x24403d40438ea6)) (q (w 0x145c27e83550e8e 0xec01c864680b7 0xe4049807a8073 0x4021805b0afa) (w 0xe1c0be84fd06aa 0x18400e827d0076 0xb401d8063009a 0xaa002c00500a2))) (q (q (w 0xb401d8005009a 0x8c2ff400580a2 0x31a015c1e50bda 0x83406f81a70406) (w 0x19fc05e80a10776 0xb744458306805b 0x173a01cc32905e6 0x2f401c8769036a)) (q (w 0xeec4de87751002 0x10dc02482b50102 0x9ac3f2403b80c2 0xad421b8800809b) (w 0x16e02f833100a3 0x192a02fc0010dd1 0x55a031c64d133a 0x91c000875f02c6)))) (q (q (q (w 0x1c843b1802c80cb 0xeec032899d00d7 0x91c1cc815680cb 0x1daa048c6fb00f7) (w 0x104400084d905aa 0x8a437f4093800a 0x44ce86e900ca 0x1d7a032c005002e)) (q (w 0x5c000806500d6 0x1400b8063000a 0x8a404840638002 0x191c3a780a10dca) (w 0x74049806380c6 0x5c208406380c6 0x50409a4065800a 0x1540a0868280d7))) (q (q (w 0x30c08985e90a72 0xeec21a81fd059e 0x24606d86da80ab 0x1ba4245828901dd) (w 0x40488173036e 0x204066838b0f22 0x18c1ed802700ca 0xfa2048c4d90dde)) (q (w 0x15541908779037e 0x18415a80df07de 0xe2c41f86ff02ae 0x2043c880cd0452) (w 0x1364049c3db0002 0x18c05080650122 0x1400b801c8123 0x255c0a8409b87b6))))) (q (q (q (q (w 0x4841c583ed07e6 0x27dc0e986230bea 0x1405082470cfe 0xf6c013805f0a32) (w 0x136403180910136 0x28403d409b8dde 0x1f7404381b880f7 0x25b41c5885d02d2)) (q (w 0x146439a815708ce 0x91c1ed80270102 0x30433584e50142 0x1d0c000875f0cfe) (w 0x26c26c807b000a 0x18ea03dc09100c6 0x55c31d40878452 0x8c2ce881a8123))) (q (q (w 0x5a43f683f9047a 0x18fc0b984e5021a 0x18f40f2838b0a32 0x4325864d086a) (w 0x9c04080d90122 0x21c002864507b6 0x18e26c807b00c6 0x1bea03dc0170e89)) (q (w 0x438b40878a7a 0x8a44ce86e48123 0x21c048800500f6 0x21e002807b0002) (w 0x21e043820b0e09 0x61c185887d0a71 0x176c2d1855f0ef2 0xeec4de83e30bce)))) (q (q (q (w 0x43ae8719065e 0x3844ce80be8123 0x2740b3800c8137 0x26c03d400d8266) (w 0x914004409b800a 0x9b4135881b0432 0x1f442cc85fd065a 0x121c1dd89b7028e)) (q (w 0x1a004c43503ca 0x2404840078ef2 0x1c8c30e87ce8013 0x15406b888b009e) (w 0xeec24381470186 0x2542027c1e5086a 0xeec23c804f0fe6 0x244004843503ca))) (q (q (w 0x21c04d800500f6 0x7c42d281368013 0x15d42d7885100ae 0x24141e1832b0aaa) (w 0x10d43fa87b50926 0x1c44027c061056a 0x20400087490e96 0x156002807b03ca)) (q (w 0x15d42fe81f10081 0xf0c058819d03d6 0x1fd43da80670766 0x1d2421a871103ca) (w 0x1b94331800100c2 0x2402a80b90182 0x26c002807b00c6 0x1060d48009810e))))))) (q (q (q (q (q (q (w 0x1d8c39080f10075 0x1ec03180010ebe 0x243a78087000a 0x122c0db40098082) (w 0xe2c04986db1386 0x3c4062824f012e 0x24031800500f6 0x39407f802e8083)) (q (w 0x1004007800c805f 0xfcc50b823b068e 0x12fc261879304fe 0x27407d80ff02be) (w 0x88428c802f0916 0x3612780ad0716 0x1f7407f827f0371 0x5a41c585190916))) (q (q (w 0x9f40b984e50a8e 0x3412780010082 0x360318009018a 0x1403d8081031a) (w 0x189c058865e801f 0xcd41e380b90766 0x1c24398804f0fea 0x62c03082b503ca)) (q (w 0x2342fa8669013a 0x1464031800107b6 0x1cd400480c5019a 0x1403d8081001a) (w 0xca43ff4009801e 0x1364004400d874a 0xc84168802a8013 0x121c3fa83b307d6)))) (q (q (q (w 0xae011859c801f 0xbe47584c71281 0x1374373808911d5 0xb431d80a302ca) (w 0x1ba436e80090252 0x19437286eb0002 0xdda016c4d90de2 0xe2c4b684bf11d6)) (q (w 0xf6c00e80090252 0xb60ab802d0dc2 0x23c016815300c9 0x52016c1570012) (w 0x2426e86e701da 0x136437886db005a 0x544412800a8083 0x13e1c589fb053a))) (q (q (w 0x10601680790081 0x437f80558452 0x1554003803880af 0x3e417281810892) (w 0x12c0224007937a 0x16201cc0a1048e 0xc4424c80250392 0x44417180eb0016)) (q (w 0x46c0fa80750162 0x50c21e81490c5a 0x5403780950ea6 0x3040c581950cce) (w 0x145c00380a30172 0x104004800509fa 0x192c1dd83db06aa 0x1c643ae80570072))))) (q (q (q (q (w 0x13040008065005a 0x47c02740078002 0x9242628667004b 0x10c2be87610c96) (w 0x148c4b6844d140e 0x18402b80070e92 0xb403280090002 0x52003c04109ca)) (q (w 0x145c285804384c6 0x52022c00908de 0x16c19086250d42 0xb421b844d0702) (w 0x2428b8065056a 0xeec02a803700aa 0x1da00ac00700ca 0x25b200ac01500aa))) (q (q (w 0x145c02a86fb0062 0x5402084e50012 0xea00ac015003a 0x1dec22b40318072) (w 0x227201bc28f12a2 0xc201cc4590bd6 0xeec01b803909b2 0xbc42dc4031886e)) (q (w 0x21942d084570042 0x110406e855b0aba 0xf0c15a843700c2 0x13445d4021878a) (w 0x284123846700d6 0x25b4323403780c2 0x1394016844d008a 0xe600485170082)))) (q (q (q (w 0x1994324838b1285 0x30c01b80390e8e 0xf1c1d98021017a 0x540188061056a) (w 0x145c032802d000e 0x9432440218012 0xdc01c87470cca 0x844de8775017a)) (q (w 0xc403082b5078e 0x1940168007002a 0x8626e80090a2e 0x7201cc3410015) (w 0x1c00a80310042 0x25b200ec065005a 0x24388852312ba 0x25b2010c04109ca))) (q (q (w 0x13743aa8523089a 0xc4010801d0e96 0x13940168009002a 0x1e00380650082) (w 0x1040ae822901e9 0x190a002c005000e 0xda00ac0090086 0x5433f80bd0186)) (q (w 0x140168009025e 0x1cc4000872f00ca 0x1c02086690e12 0x1626f800702ba) (w 0xca003c5230049 0x7c2dc4009867a 0x56429887f07ee 0x73a00ec3a50af1)))))) (q (q (q (q (q (w 0x11b200ac0150b0e 0x140a6401f8656 0x960028a0e8043 0x5e2016c00504c1) (w 0x22c3e14031816a 0x21fc42980148067 0x16842f380fd01ce 0x15742af878b0b8a)) (q (w 0x5621b85550ab6 0x1c1400a806901bd 0x1c8432687630ebe 0x65c2718061014e) (w 0xe1c05583250692 0x1b9201bc0050002 0xdc019803b810a 0x283c0028021005a))) (q (q (w 0x5c42454033800a 0x141201bc005088a 0x12f2020c00502fe 0x1443118321019e) (w 0xeec374806100b6 0x113404280410dca 0xdc000846f0a2e 0x2143774041800a)) (q (w 0x10e00283bb0fea 0x402180850dd1 0x10401d8043800a 0xdc019807b0042) (w 0xc2019c005005a 0xac20d4031800a 0x65a015c43703c6 0x37a01bc0050692)))) (q (q (q (w 0xdc31d80150a9e 0x1bac37486e500c2 0x841a486dd0002 0x21cc0b54037870e) (w 0x16408186e90dde 0x13440a2809f127a 0x401984fd006e 0xe1c018802109c6)) (q (w 0x1b6a018c6e3000a 0x140188037941e 0x22e409e89b48063 0x16e416e89af0106) (w 0x150c00687750922 0x1841dd89a70306 0x188a006c437056a 0x13c31d81210056))) (q (q (w 0x343728523000e 0x1b741aa83c70cae 0x1ba415a80610dd6 0xc401983f90002) (w 0x26bc00e40078042 0x1243ff801b0882 0x18415a8125065e 0x1b74019843503ca)) (q (w 0x1ba437580210062 0x3600386ef0002 0x158c32b811f001d 0xa6c22b85b70abe) (w 0x11c31d80b306c6 0x1b941c580230b3a 0x1bbc0f28435001a 0xfe401086e9000e))))) (q (q (q (q (w 0x1b74000803306aa 0x1401b80050062 0x360028084800f 0x5540174007800e) (w 0x113400386f10a2e 0x1c1b8400f800a 0x1ea007c6ef001e 0xd5c0b0401b8102)) (q (w 0x287400988f10bfe 0x10cc19780070dc2 0x1ba4010812503ca 0x1401b800f0002) (w 0x7600280ae8027 0x2d2011c00502e1 0x1402e402b800a 0xc6002819e805f))) (q (q (w 0x6c2019c005016d 0x1400c4037800a 0x1600289868033 0x3c01280cb0db5) (w 0x7c10c403b8042 0x162430085f30bda 0x5640d282410ab6 0x15641cc88ad01be)) (q (w 0x1bc4083863b0b6a 0x121c030843f0dd6 0x9436d84d703ca 0x8400783f90712) (w 0x195c1e780070dc2 0x17c00986e50076 0x1b8409186e2801f 0xe2003c007001e)))) (q (q (q (w 0x1a007c07d0676 0xac02c4007801a 0x1c06a4013803a 0x7e003820e803b) (w 0xae01080070065 0xac019c00d0dc9 0xe600384da8057 0x774125804b0f49)) (q (w 0x9043ab403b8776 0x1f42001c8150006 0x9043cc858503ae 0xeec1d3804b073a) (w 0x26d401d83bb0006 0xec00a807f07ae 0x18ec03089bd0132 0xeec36e86eb0dd2))) (q (q (w 0x428b8019001a 0x84015802d0086 0x3401c4003800a 0x1b82001c003002b) (w 0x741b2801b001a 0xe012802b0006 0x6e003800d0dcd 0x2a001c0030065)) (q (w 0x2e01e803101e6 0xfc03981f5001d 0xbf4009812b0f26 0x14c2b7802f11d2) (w 0x4c4253845b0f86 0x1c28e848d0692 0x344614013870a 0x9c00d800b0026)))))))) (q (q (q (w 0x2e001827d07b6 0x2c1e783890021 0x2e00183db004e 0x5c00580250009) (w 0x135400183db004e 0x5a408640058036 0x43a1838909c6 0x6c0108071000e)) (q (w 0x312000c0050006 0x3c0954005802a 0x1b41e8831d0052 0x11c42598035055e) (w 0xfa43c3835d06c6 0xdc004802307e6 0x6430780e506ee 0x1c4003838b0a46))) (q (q (w 0x2613e80030036 0x2426a85f50189 0x41b2801b0006 0x401286da8003) (w 0x8c0724001801a 0x261c58519049e 0x1400380010006 0x6000801f0006)) (q (w 0x9a002c0070dcd 0x1284004400b8072 0x2c00380030002 0x12000c00307b6) (w 0x680011186 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h16 h27 h28 h36 h44 h58 h59 h63 h64 h92 h110 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1230,Z2586,Z3829⟩,⟨Z404,(R (R Z1628 u28 28) u64 64),Z2803,Z3991⟩,⟨(R Z720 u110 110),(R u37 Z1959 37),Z3186,Z4073⟩,⟨(R u92 Z1020 92),Z2221,Z3517,(R u92 Z1020 92)⟩⟩,⟨⟨(R u1 Z44 1),(R u92 Z1372 92),Z2642,Z3901⟩,⟨(R u12 Z471 12),(R u36 Z1727 36),Z2859,Z4013⟩,⟨Z812,Z2011,Z3306,Z4095⟩,⟨(R u21 Z1078 21),Z2341,Z3618,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1503,Z2674,Z3948⟩,⟨(R u12 Z519 12),Z1811,(R u121 Z2936 121),(R Z4034 u27 27)⟩,⟨Z897,Z2053,Z3333,Z4128⟩,⟨(R u21 Z1144 21),(R u63 Z2392 63),Z3670,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1545,(R u101 (R u85 Z2746 85) 101),Z3971⟩,⟨Z618,(R u101 Z1890 101),(R u124 (R u121 Z3027 121) 124),(R Z4054 u27 27)⟩,⟨Z969,(R (R Z2168 u110 110) u122 122),Z3445,Z4152⟩,⟨Z1197,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3761,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1288,(R Z2592 u122 122),Z3854⟩,⟨(R u1 Z417 1),(R u92 Z1644 92),Z2812,Z3997⟩,⟨(R Z747 u16 16),(R u37 Z1971 37),(R (R Z3209 u110 110) u122 122),Z4081⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u124 Z2255 124),Z3525,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u124 (R u92 Z1427 92) 124),Z2646,Z3909⟩,⟨(R u12 Z475 12),Z1757,(R Z2883 u64 64),Z4019⟩,⟨Z823,(R u36 Z2022 36),(R Z3314 u127 127),Z4114⟩,⟨(R u85 Z1103 85),Z2345,Z3635,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1513,Z2680,Z3953⟩,⟨Z551,(R u36 Z1824 36),(R u121 Z2940 121),Z4039⟩,⟨Z903,(R u121 Z2093 121),Z3341,Z4134⟩,⟨(R u85 Z1166 85),Z2409,Z3716,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1553,Z2767,Z3975⟩,⟨Z647,(R u101 Z1896 101),(R u121 Z3040 121),(R Z4058 u27 27)⟩,⟨Z980,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3467,Z4159⟩,⟨Z1202,(R Z2482 u110 110),Z3784,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 Z1316 92),(R (R Z2615 u49 49) u59 59),Z3875⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1672 1) 37),(R u63 Z2824 63),Z4001⟩,⟨Z771,(R u101 Z1986 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4085⟩,⟨(R u85 Z1064 85),(R (R Z2299 u41 41) u61 61),Z3564,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u124 (R u92 Z1438 92) 124),Z2651,Z3916⟩,⟨Z503,Z1765,Z2897,Z4024⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2029 36),Z3320,Z4118⟩,⟨(R u85 Z1108 85),Z2355,Z3654,(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1517,(R u124 Z2688 124),Z3962⟩,⟨Z557,(R (R u36 Z1839 36) u44 44),(R u121 Z2944 121),Z4043⟩,⟨Z930,(R u121 Z2106 121),Z3424,Z4139⟩,⟨(R u85 Z1171 85),Z2417,Z3733,(R u85 Z1171 85)⟩⟩,⟨⟨Z331,(R u63 Z1569 63),Z2793,Z3982⟩,⟨Z671,(R u37 Z1906 37),(R u124 (R u92 Z3097 92) 124),(R Z4063 u27 27)⟩,⟨Z985,Z2198,Z3505,Z985⟩,⟨Z1216,Z2486,Z3816,Z1216⟩⟩⟩,⟨⟨⟨Z35,(R Z1339 u122 122),Z2630,Z3884⟩,⟨(R u12 Z460 12),(R u101 (R u65 Z1704 65) 101),Z2842,Z4007⟩,⟨Z776,(R u101 Z1997 101),(R u124 Z3302 124),Z4089⟩,⟨(R u85 Z1069 85),Z2330,Z3614,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1493 85),(R u36 Z2659 36),Z3944⟩,⟨Z512,(R u36 Z1775 36),Z2908,Z4028⟩,⟨Z883,Z2046,Z3325,Z4124⟩,⟨(R u21 Z1130 21),Z2387,Z3663,(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z157 36),Z1536,(R u37 (R u21 Z2716 21) 37),Z3966⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R u36 Z1844 36) u44 44),(R u58 (R u57 Z2953 57) 58),Z4048⟩,⟨Z943,(R (R Z2139 u41 41) u44 44),Z3434,Z4144⟩,⟨Z1189,(R Z2432 u127 127),Z3756,Z1189⟩⟩,⟨⟨(R Z352 u69 69),(R Z1601 u127 127),Z2797,(R Z3986 u27 27)⟩,⟨Z698,(R u101 Z1934 101),(R u121 Z3138 121),Z4069⟩,⟨(R Z1013 u28 28),Z2217,Z3510,(R Z1013 u28 28)⟩,⟨Z1221,Z2541,Z3823,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1274 121),(R Z2588 u122 122),Z3830⟩,⟨Z405,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2804,Z3992⟩,⟨(R Z722 u110 110),(R u37 Z1961 37),(R (R Z3205 u110 110) u122 122),Z4074⟩,⟨(R u92 Z1023 92),Z2222,Z3519,(R u92 Z1023 92)⟩⟩,⟨⟨(R u1 Z45 1),(R u92 Z1375 92),Z2643,(R Z3902 u27 27)⟩,⟨(R u12 Z472 12),(R u36 Z1728 36),(R Z2880 u64 64),Z4014⟩,⟨Z817,(R u36 Z2016 36),(R u124 Z3307 124),Z4096⟩,⟨(R u21 Z1080 21),Z2342,Z3619,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1504,(R u124 Z2675 124),Z3950⟩,⟨(R u12 Z521 12),(R Z1813 u100 100),(R u121 Z2937 121),Z4035⟩,⟨Z898,Z2057,Z3335,Z4129⟩,⟨(R u85 Z1156 85),(R u63 Z2394 63),Z3680,(R u85 Z1156 85)⟩⟩,⟨⟨Z173,Z1546,Z2753,Z3972⟩,⟨Z625,(R u101 Z1891 101),(R u124 (R u121 Z3028 121) 124),(R Z4055 u27 27)⟩,⟨Z971,(R (R Z2169 u110 110) u122 122),Z3451,Z4154⟩,⟨Z1199,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3762,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1305,(R Z2593 u122 122),Z3861⟩,⟨(R u65 Z434 65),Z1656,(R u63 Z2814 63),Z3998⟩,⟨(R Z748 u16 16),(R u37 Z1972 37),(R (R Z3210 u110 110) u122 122),Z4082⟩,⟨(R u85 Z1060 85),(R u124 Z2261 124),Z3545,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u124 (R u92 Z1429 92) 124),Z2647,Z3910⟩,⟨Z484,Z1758,(R Z2884 u64 64),Z4020⟩,⟨(R Z824 u76 76),(R u36 Z2023 36),Z3317,Z4115⟩,⟨(R u85 Z1104 85),Z2348,Z3641,(R u85 Z1104 85)⟩⟩,⟨⟨Z139,Z1514,(R u124 Z2682 124),Z3954⟩,⟨Z554,(R u36 Z1825 36),(R u121 Z2941 121),Z4040⟩,⟨Z908,(R u121 Z2096 121),Z3372,Z4135⟩,⟨(R u85 Z1167 85),Z2412,Z3719,(R u85 Z1167 85)⟩⟩,⟨⟨Z287,(R u63 Z1557 63),Z2768,Z3977⟩,⟨Z648,(R u101 Z1898 101),(R u121 Z3041 121),(R Z4059 u27 27)⟩,⟨Z981,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3488,Z4163⟩,⟨Z1205,(R Z2483 u110 110),Z3787,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1325 92),(R (R Z2616 u49 49) u59 59),Z3880⟩,⟨(R u65 Z449 65),(R u101 (R u65 Z1692 65) 101),Z2829,Z4002⟩,⟨Z772,(R u101 Z1987 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4086⟩,⟨(R u85 Z1065 85),(R u101 Z2316 101),Z3569,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R Z1441 u76 76) 92),(R u36 Z2653 36),Z3940⟩,⟨Z504,(R u36 Z1770 36),Z2898,Z4025⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2030 36),Z3321,Z4119⟩,⟨(R u85 Z1109 85),Z2382,Z3656,(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 Z151 36),Z1519,(R u124 Z2691 124),Z3963⟩,⟨Z558,(R (R u36 Z1840 36) u44 44),(R (R u121 Z2945 121) u122 122),Z4044⟩,⟨Z931,Z2112,Z3427,Z4141⟩,⟨Z1180,Z2421,Z3746,Z1180⟩⟩,⟨⟨Z332,Z1587,Z2794,Z3983⟩,⟨Z690,(R u37 Z1907 37),(R u124 (R u92 Z3098 92) 124),Z4065⟩,⟨Z989,Z2201,Z3506,Z989⟩,⟨Z1217,(R Z2487 u110 110),Z3817,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 Z1368 92),Z2636,Z3885⟩,⟨(R u12 Z462 12),Z1712,Z2851,Z4008⟩,⟨Z805,(R u101 Z1998 101),(R u124 Z3303 124),Z4090⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2332,Z3615,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1496,Z2660,(R Z3945 u27 27)⟩,⟨(R u12 Z513 12),Z1791,Z2910,Z4029⟩,⟨Z894,Z2047,Z3327,Z4125⟩,⟨(R u21 Z1131 21),(R u63 Z2388 63),Z3665,(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1541,(R u101 (R u85 Z2736 85) 101),Z3967⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u37 Z1875 37),(R u58 (R u57 Z2954 57) 58),(R Z4050 u27 27)⟩,⟨Z946,(R (R Z2164 u110 110) u122 122),Z3436,Z4146⟩,⟨Z1191,Z2435,Z3758,Z1191⟩⟩,⟨⟨(R Z378 u16 16),(R Z1603 u127 127),Z2798,Z3987⟩,⟨Z700,(R u101 Z1937 101),(R Z3155 u127 127),Z4070⟩,⟨(R Z1014 u28 28),Z2218,Z3512,(R Z1014 u28 28)⟩,⟨Z1224,Z2560,Z3825,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1277 121),(R Z2589 u122 122),Z3831⟩,⟨Z406,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2806,Z3995⟩,⟨(R Z723 u110 110),(R u37 Z1969 37),(R Z3206 u122 122),Z4075⟩,⟨Z1038,Z2250,Z3521,Z1038⟩⟩,⟨⟨(R u65 Z62 65),Z1393,Z2644,Z3903⟩,⟨(R u12 Z473 12),Z1737,(R Z2881 u64 64),Z4017⟩,⟨Z818,(R u36 Z2017 36),(R u124 Z3308 124),Z4099⟩,⟨(R u21 Z1081 21),Z2343,Z3620,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1511,Z2677,Z3951⟩,⟨(R Z538 u27 27),(R Z1814 u100 100),(R u121 Z2938 121),Z4036⟩,⟨Z899,(R Z2058 u100 100),Z3337,Z4131⟩,⟨(R u85 Z1158 85),(R u63 Z2399 63),Z3708,(R u85 Z1158 85)⟩⟩,⟨⟨Z179,Z1547,Z2765,Z3973⟩,⟨(R Z643 u5 5),(R u101 Z1894 101),(R u124 (R u121 Z3029 121) 124),(R Z4056 u27 27)⟩,⟨Z972,Z2170,Z3452,Z4155⟩,⟨Z1200,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3763,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1309 u25 25) u28 28),Z2594,Z3866⟩,⟨(R u65 Z437 65),Z1659,(R u63 Z2815 63),Z3999⟩,⟨Z751,Z1983,(R u63 Z3231 63),Z4083⟩,⟨(R u85 Z1061 85),(R (R Z2271 u76 76) u100 100),Z3547,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u124 (R u92 Z1433 92) 124),Z2648,Z3911⟩,⟨Z492,(R Z1760 u100 100),(R Z2885 u64 64),Z4021⟩,⟨(R u21 (R u1 Z836 1) 21),Z2025,Z3318,Z4116⟩,⟨(R u85 Z1106 85),Z2352,Z3644,(R u85 Z1106 85)⟩⟩,⟨⟨Z141,Z1515,(R u124 Z2684 124),Z3957⟩,⟨Z555,(R u36 Z1828 36),(R u121 Z2942 121),Z4041⟩,⟨Z922,(R u121 Z2100 121),Z3399,Z4136⟩,⟨(R u85 Z1168 85),Z2413,Z3722,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u63 Z1562 63),Z2778,Z3979⟩,⟨(R Z665 u69 69),(R u101 (R Z1904 u69 69) 101),(R u124 (R u92 Z3088 92) 124),(R Z4060 u27 27)⟩,⟨Z982,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3495,Z982⟩,⟨Z1214,(R Z2484 u110 110),Z3791,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z1326 92),(R (R Z2618 u49 49) u59 59),Z3881⟩,⟨Z455,(R u101 (R u65 Z1698 65) 101),Z2838,Z4003⟩,⟨Z773,(R u101 Z1995 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4087⟩,⟨(R u85 Z1066 85),(R u101 Z2317 101),Z3570,(R u85 Z1066 85)⟩⟩,⟨⟨Z88,(R u85 Z1481 85),Z2654,Z3942⟩,⟨Z505,(R u36 Z1773 36),Z2906,Z4026⟩,⟨(R u85 (R u65 Z873 65) 85),Z2031,Z3322,Z4120⟩,⟨(R u85 Z1111 85),Z2383,Z3658,(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1530,(R Z2696 u100 100),Z3964⟩,⟨(R Z559 u76 76),(R (R u36 Z1842 36) u44 44),(R u58 (R u57 Z2951 57) 58),Z4045⟩,⟨Z932,Z2117,Z3432,Z4142⟩,⟨Z1182,Z2426,Z3747,Z1182⟩⟩,⟨⟨Z334,Z1591,Z2795,Z3984⟩,⟨(R Z692 u16 16),(R u37 Z1910 37),(R u124 (R Z3099 u122 122) 124),Z4066⟩,⟨(R Z1010 u28 28),Z2205,Z3508,(R Z1010 u28 28)⟩,⟨Z1218,(R u121 Z2516 121),Z3820,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 Z1369 92),Z2639,Z3886⟩,⟨(R u12 Z463 12),(R u36 Z1723 36),(R Z2856 u127 127),Z4009⟩,⟨Z806,(R u101 Z1999 101),Z3304,Z4091⟩,⟨Z1076,Z2333,Z3616,Z1076⟩⟩,⟨⟨(R u65 Z115 65),Z1500,(R u36 Z2663 36),Z3946⟩,⟨(R u12 Z516 12),Z1808,Z2911,Z4030⟩,⟨Z895,Z2051,Z3328,Z4126⟩,⟨(R u21 Z1132 21),Z2389,Z3666,(R u21 Z1132 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1542,(R u101 (R u85 Z2742 85) 101),Z3968⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2955 57) 58),(R Z4051 u27 27)⟩,⟨(R Z962 u27 27),(R (R Z2166 u110 110) u122 122),Z3437,Z4148⟩,⟨Z1193,Z2437,Z3759,Z1193⟩⟩,⟨⟨Z402,Z1606,Z2799,Z3988⟩,⟨Z705,(R u101 Z1938 101),Z3158,Z4071⟩,⟨(R Z1015 u28 28),Z2219,Z3514,(R Z1015 u28 28)⟩,⟨Z1227,Z2579,Z3826,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1282,(R Z2591 u122 122),Z3832⟩,⟨(R u1 Z408 1),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u63 Z2811 63),Z3996⟩,⟨Z724,(R u37 Z1970 37),(R (R Z3207 u110 110) u122 122),Z4077⟩,⟨(R u21 Z1044 21),(R u124 Z2252 124),Z3524,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u124 (R u92 Z1424 92) 124),Z2645,Z3907⟩,⟨(R u12 Z474 12),Z1755,Z2882,(R Z4018 u27 27)⟩,⟨Z819,Z2019,(R u124 Z3309 124),Z4100⟩,⟨(R u21 Z1083 21),Z2344,Z3632,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1512,(R u124 Z2678 124),Z3952⟩,⟨Z550,(R u36 Z1819 36),(R u121 Z2939 121),Z4037⟩,⟨Z901,(R Z2060 u100 100),Z3339,Z4133⟩,⟨(R u85 Z1159 85),(R u63 Z2401 63),Z3715,(R u85 Z1159 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1550,Z2766,Z3974⟩,⟨Z645,(R u101 Z1895 101),(R u121 Z3039 121),(R Z4057 u27 27)⟩,⟨Z979,Z2188,Z3465,Z4158⟩,⟨Z1201,Z2470,Z3764,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1315 92),Z2613,Z3868⟩,⟨(R u65 Z440 65),(R u37 (R u1 Z1666 1) 37),(R u63 Z2823 63),Z4000⟩,⟨Z759,(R u101 Z1985 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4084⟩,⟨(R u85 Z1062 85),(R u37 Z2285 37),Z3563,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u124 (R u92 Z1435 92) 124),(R u36 Z2650 36),Z3914⟩,⟨Z495,(R Z1761 u100 100),Z2887,Z4023⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2028 36),Z3319,Z4117⟩,⟨(R u85 Z1107 85),Z2354,Z3652,(R u85 Z1107 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1516,Z2686,Z3959⟩,⟨Z556,(R u36 Z1837 36),(R u121 Z2943 121),Z4042⟩,⟨Z925,(R u121 Z2102 121),Z3417,Z4137⟩,⟨(R u85 Z1170 85),Z2415,Z3724,(R u85 Z1170 85)⟩⟩,⟨⟨Z300,(R u63 Z1563 63),Z2790,Z3981⟩,⟨(R Z670 u69 69),Z1905,(R u124 (R u92 Z3096 92) 124),(R Z4061 u27 27)⟩,⟨Z983,(R (R Z2195 u44 44) u59 59),Z3500,Z983⟩,⟨Z1215,(R Z2485 u110 110),Z3792,Z1215⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1328 92),Z2626,Z3883⟩,⟨Z459,(R u101 (R u65 Z1703 65) 101),Z2839,Z4004⟩,⟨Z775,(R u101 Z1996 101),(R u124 Z3301 124),Z4088⟩,⟨(R u85 Z1068 85),(R Z2325 u110 110),Z3613,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1487 85),(R u36 Z2657 36),Z3943⟩,⟨(R Z506 u76 76),(R u36 Z1774 36),Z2907,Z4027⟩,⟨(R u85 (R u65 Z875 65) 85),Z2045,Z3323,Z4122⟩,⟨Z1129,(R u63 Z2385 63),Z3660,Z1129⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1533,(R u37 (R u21 Z2710 21) 37),(R Z3965 u27 27)⟩,⟨(R u12 Z567 12),(R (R u36 Z1843 36) u44 44),(R u58 (R u57 Z2952 57) 58),Z4046⟩,⟨Z936,Z2135,Z3433,Z4143⟩,⟨Z1187,(R Z2429 u127 127),Z3749,Z1187⟩⟩,⟨⟨Z344,Z1596,Z2796,(R Z3985 u27 27)⟩,⟨(R Z694 u16 16),(R u101 Z1932 101),(R u121 Z3137 121),Z4068⟩,⟨(R Z1011 u28 28),Z2207,Z3509,(R Z1011 u28 28)⟩,⟨Z1220,Z2537,Z3821,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u92 Z1370 92),Z2641,Z3900⟩,⟨(R u12 Z470 12),(R u36 Z1726 36),(R Z2858 u127 127),Z4010⟩,⟨Z807,(R u101 Z2000 101),Z3305,Z4093⟩,⟨(R u21 Z1077 21),Z2340,Z3617,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1501,(R u36 Z2666 36),Z3947⟩,⟨(R u12 Z517 12),Z1810,(R u121 Z2935 121),Z4032⟩,⟨Z896,Z2052,Z3331,Z4127⟩,⟨(R u21 Z1133 21),(R u63 Z2390 63),Z3668,(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1544,(R u101 (R u85 Z2745 85) 101),Z3970⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u101 Z1889 101),(R u58 (R u57 Z2956 57) 58),(R Z4052 u27 27)⟩,⟨Z968,(R Z2167 u122 122),Z3439,Z4150⟩,⟨Z1195,(R (R Z2456 u44 44) u64 64),Z3760,Z1195⟩⟩,⟨⟨Z403,(R (R Z1627 u16 16) u28 28),Z2802,Z3989⟩,⟨Z709,Z1958,Z3178,Z4072⟩,⟨(R u92 Z1017 92),Z2220,Z3515,(R u92 Z1017 92)⟩,⟨Z1229,Z2580,Z3828,Z1229⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
