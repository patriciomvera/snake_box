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
private def s2693867 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 123158187999296) (lf 548869) (lf 548869)) (lf 15906218125) (lf 8043744303020015894674) (lf 25636487262)) (node (lf 113809185431687) (lf 1581237) (lf 53332690001951) (lf 3375413)) (node (lf 18790662152) (lf 1581121) (lf 8781695141208057757862) (lf 3506535)) (node (lf 55528357437477) (lf 1925327) (lf 131407143362735) (lf 117658348077086))) (node (node (node (lf 2483200005) (lf 15436636262) (lf 2483200005) (lf 2483200005)) (lf 8781505959783715618958) (lf 188022327394326) (lf 3187075)) (node (lf 10403094675) (lf 1548349) (lf 1008928926708908190) (lf 3440961)) (node (lf 981886983952621714) (lf 1613893) (lf 15638257893) (lf 3449251)) (node (lf 56628003282983) (lf 1695823) (lf 141303419347153) (lf 1335363))) (node (node (node (lf 10134560903) (lf 125358687682646) (lf 10134560903) (lf 10134560903)) (lf 97318524493969) (lf 15101272277) (lf 3227925)) (node (lf 5704687637) (lf 139101174472891) (lf 1153045214564909216) (lf 3244363)) (node (lf 10551960982613777399822) (lf 6912860231) (lf 1941613) (lf 116557896908816)) (node (lf 26940786647049) (lf 13893165199) (lf 1859763) (lf 16107462768))) (node (node (node (lf 139273) (lf 138553766936676) (lf 139273) (lf 139273)) (lf 1482805) (lf 53332555767837) (lf 3227943)) (node (lf 2080563207) (lf 35738356244511) (lf 1062975421309026468) (lf 3293533)) (node (lf 123705863954577) (lf 1477237857751449668) (lf 8855504637150434525356) (lf 116558702215196)) (node (lf 1433763) (lf 132506252353743) (lf 2105561) (lf 105565196386356)))) (node (node (node (node (lf 1204357) (lf 15772155968) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 5704818709) (lf 210014103650366)) (node (lf 927837190414786694) (lf 1531963) (lf 6376087583) (lf 3359031)) (node (lf 10404368998033204142098) (lf 175926223028272) (lf 1908841) (lf 3244399)) (node (lf 88255274378863047984037892) (lf 6241787981) (lf 62129856913457) (lf 10604077086))) (node (node (node (lf 11074117765) (lf 16107724912) (lf 11074117765) (lf 11074117765)) (lf 35737416622097) (lf 122610110881991) (lf 3260675)) (node (lf 12013756563) (lf 33539064504349) (lf 1585320401457348688) (lf 3547567)) (node (lf 10478020865789331144716) (lf 6778691653) (lf 15638257833) (lf 3416479)) (node (lf 6912598055) (lf 6375989319) (lf 8892402629997261095088) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 131955757547606) (lf 11208351879) (lf 11208351879)) (lf 132503030849681) (lf 6376087579) (lf 3408153)) (node (lf 117110136283283) (lf 139101174472885) (lf 15504023779) (lf 3391821)) (node (lf 122606352326811) (lf 56630687883271) (lf 68726792233005) (lf 126453501706256)) (node (lf 10920940892388331913224) (lf 8781650092566125265038) (lf 1024085) (lf 105564391079976))) (node (node (node (lf 92918464454789) (lf 138553901154406) (lf 92918464454789) (lf 92918464454789)) (lf 12148170901) (lf 68725718556701) (lf 3424553)) (node (lf 5838659591) (lf 532543) (lf 57731273252903) (lf 3375457)) (node (lf 123708011454621) (lf 1477237857751449608) (lf 7584211047) (lf 126454307012636)) (node (lf 1925307) (lf 123709085556881) (lf 16980598971) (lf 117659824472116)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 118761551708356) (lf 141304224686305)) (node (lf 6493974569610265067656) (lf 12685107355) (lf 105784551419033653416149022) (lf 3506487)) (node (lf 102815008792731) (lf 9445602264933595480224) (lf 7584161895) (lf 3375473)) (node (lf 125905424130181) (lf 100344827939109294114897932) (lf 111225344864161882050265136) (lf 11274616867))) (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (lf 35737416605713) (lf 8191327264458147414166) (lf 3416479)) (node (lf 1946329107) (lf 35738221912093) (lf 193520556802128) (lf 3375433)) (node (lf 103914654638235) (lf 117111747289221) (lf 16175145129) (lf 3473791)) (node (lf 127005338443943) (lf 6375989263) (lf 2056439) (lf 15301640227))) (node (node (node (lf 13356032135) (lf 15033262176) (lf 13356032135) (lf 13356032135)) (lf 132503030800529) (lf 16846119067) (lf 3522841)) (node (lf 117110136283269) (lf 103915996946589) (lf 13134568226422339960868) (lf 3539285)) (node (lf 8191075032088930599054) (lf 127007486173319) (lf 139104396091621) (lf 86871887822876)) (node (lf 8560081976655523119240) (lf 62128917192783) (lf 696373) (lf 117659019165736))) (node (node (node (lf 95118293082253) (lf 16913358972) (lf 95118293082253) (lf 95118293082253)) (lf 846776247694688404) (lf 105181121517887267174711324) (lf 3162411)) (node (lf 5838659591) (lf 516143) (lf 1612345848116068390) (lf 3490145)) (node (lf 303139) (lf 745539) (lf 7584210991) (lf 10603487262)) (node (lf 7315267629) (lf 1008921229322190992) (lf 1711436585126035516) (lf 12080472116)))) (node (node (node (node (lf 873787397950718084) (lf 15033983072) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745419407) (lf 118761551593620) (lf 17248952513)) (node (lf 7674638256168252850312) (lf 16845889723) (lf 123710025162911) (lf 3309885)) (node (lf 837756402579759250) (lf 1614019) (lf 62129454227497) (lf 3482023)) (node (lf 8412526040113757855906) (lf 15906480325) (lf 141303419363537) (lf 12885426211))) (node (node (node (lf 2617319431) (lf 15772319828) (lf 2617319431) (lf 2617319431)) (lf 62125695639569) (lf 9076798001593970114710) (lf 3547567)) (node (lf 3557007381) (lf 68723570810909) (lf 141302345490593) (lf 3490121)) (node (lf 846763051944411276) (lf 1026932878448541828) (lf 1941739) (lf 92368640737296)) (node (lf 1384489) (lf 16040730831) (lf 2056419) (lf 1925155))) (node (node (node (lf 2751537159) (lf 126459138850916) (lf 2751537159) (lf 2751537159)) (lf 12550840499) (lf 53332555816989) (lf 3391773)) (node (lf 1237015) (lf 7084401006900703232156) (lf 130307497435301) (lf 3490135)) (node (lf 88521357631633) (lf 1035945575395639430) (lf 139104396091565) (lf 98966515908636)) (node (lf 1433773) (lf 7584096337) (lf 2105591) (lf 11275165736))) (node (node (lf 918828892453707908) (lf 20804255766) (lf 6510338139) (lf 3309867)) (node (lf 1543675913) (lf 106115691307167) (lf 127008828350631) (lf 3539301)) (node (lf 1466531) (lf 1794253) (lf 110620845065368920025317422) (lf 105563719991326)) (node (lf 12684992677) (lf 14295916691) (lf 140754468946108) (lf 12885450816))))) (node (node (node (node (node (lf 548883) (lf 125357211287616) (lf 548883) (lf 548883)) (lf 8707709976289488437388) (lf 1744981) (lf 25636487230)) (node (lf 96217938927759) (lf 1482921) (lf 6510338127) (lf 3391797)) (node (lf 18790645768) (lf 1441187619047702576) (lf 9076843046387410583718) (lf 3539303)) (node (lf 29139809902597) (lf 1794243) (lf 1080995317913600174) (lf 123155906297886))) (node (node (node (lf 4630683653) (lf 876611) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 1540282755446259734) (lf 3195139)) (node (lf 12013707411) (lf 35738222026805) (lf 1004422578034032798) (lf 3473729)) (node (lf 1286173) (lf 5704884293) (lf 128108608659625) (lf 3187075)) (node (lf 2751782919) (lf 5436465223) (lf 141303419347121) (lf 1597603))) (node (node (node (lf 11208302727) (lf 126458199326806) (lf 11208302727) (lf 11208302727)) (lf 132503030849705) (lf 123159866687700) (lf 3277077)) (node (lf 83418980840616371454885892) (lf 103916399665309) (lf 1153045214564843680) (lf 3260747)) (node (lf 10551960982613777367054) (lf 6912925767) (lf 68727060930661) (lf 117657408552976)) (node (lf 10920940892388331929636) (lf 16040845519) (lf 1728691) (lf 16912449571))) (node (node (node (lf 2751602697) (lf 15435915366) (lf 2751602697) (lf 2751602697)) (lf 1387141674136010772) (lf 68725987057741) (lf 3309863)) (node (lf 253975) (lf 4362592315) (lf 1062977070777794724) (lf 3342685)) (node (lf 123708011454623) (lf 1477224662940811272) (lf 9298240007368015970476) (lf 117658213859356)) (node (lf 1532079) (lf 123709085573265) (lf 1908953) (lf 12080144436)))) (node (node (node (node (lf 1335429) (lf 131954281152576) (lf 1335429) (lf 1335429)) (lf 3288719375) (lf 1531274456545656852) (lf 17249050865)) (node (lf 927837191354310790) (lf 4228358203) (lf 6376054863) (lf 3408183)) (node (lf 10404369013426366930962) (lf 175926223011888) (lf 62129454243941) (lf 3285391)) (node (lf 88255274414894044026257412) (lf 5436448781) (lf 62129856716849) (lf 15771877406))) (node (node (node (lf 13221601413) (lf 16912449603) (lf 13221601413) (lf 13221601413)) (lf 62126769446959) (lf 119311441649815) (lf 3293443)) (node (lf 14161240211) (lf 35738221977645) (lf 1585320401457348688) (lf 3211591)) (node (lf 10478164998020038606868) (lf 5704818693) (lf 16175145189) (lf 3359103)) (node (lf 6912532487) (lf 7449731143) (lf 9445818464107209818288) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 138552827412566) (lf 13355835527) (lf 13355835527)) (lf 97318390276241) (lf 16846151899) (lf 3424537)) (node (lf 99516339626117) (lf 106115557073053) (lf 8634112179769926238370) (lf 3359055)) (node (lf 88521357582479) (lf 98531217821735768159698950) (lf 110016824881924623630630956) (lf 15771762704)) (node (lf 11342766245) (lf 1712209) (lf 1024053) (lf 11274838056))) (node (node (node (lf 92368171745412) (lf 16107044971) (lf 92368171745412) (lf 92368171745412)) (lf 12685058213) (lf 68725718491165) (lf 3457321)) (node (lf 712727) (lf 4362592303) (lf 61029808136231) (lf 3408225)) (node (lf 123708011454609) (lf 1477237857751433224) (lf 62129856897103) (lf 10469859356)) (node (lf 1053944579064430754) (lf 132505178579089) (lf 16846119099) (lf 123157382692916)))) (node (node (node (node (lf 1597575) (lf 14362001475) (lf 1597575) (lf 1597575)) (lf 11879702671) (lf 118761551708308) (lf 141304224686273)) (node (lf 7674566190327676371080) (lf 16845873339) (lf 123710025195735) (lf 3522871)) (node (lf 120407194837147) (lf 1597507) (lf 62129454243881) (lf 3408241)) (node (lf 125906229502117) (lf 14027432133) (lf 13577312605488242360368) (lf 11275624488))) (node (node (node (lf 7231862348606289805445) (lf 125358553464916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446957) (lf 9076798002144061571222) (lf 3449251)) (node (lf 3556941843) (lf 68723839311917) (lf 123710025179345) (lf 3408201)) (node (lf 103914654638229) (lf 125907840311429) (lf 1080992019110461608) (lf 3506559)) (node (lf 127004935774343) (lf 100949364644900102929432590) (lf 2023651) (lf 15302156388))) (node (node (node (lf 1122313) (lf 15772418144) (lf 1122313) (lf 1122313)) (lf 132504104607889) (lf 1126021967331868826) (lf 3244315)) (node (lf 810733704834072708) (lf 139100905971885) (lf 130307497681061) (lf 3359063)) (node (lf 8191210140627843104910) (lf 127008023044231) (lf 132507057823949) (lf 10469269532)) (node (lf 385069) (lf 6510223437) (lf 2023655) (lf 123156577386536))) (node (node (node (lf 112710479126669) (lf 138554572243056) (lf 112710479126669) (lf 112710479126669)) (lf 4228177943) (lf 105181121531399715324264476) (lf 3195179)) (node (lf 118208171532435) (lf 516127) (lf 13208364209916567142438) (lf 3514795)) (node (lf 319523) (lf 12175328519692063703106) (lf 7449927759) (lf 10940039198)) (node (lf 7315365933) (lf 1080978823360118928) (lf 141304224768237) (lf 15772057652)))) (node (node (node (node (lf 1089541) (lf 15301640259) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 1761367) (lf 17248821441)) (node (lf 7674638256168252833928) (lf 12550824091) (lf 123710025097375) (lf 3350935)) (node (lf 981871590655615122) (lf 1630403) (lf 7047258153) (lf 3506545)) (node (lf 8412490009117514285188) (lf 13758931085) (lf 141303419363505) (lf 12886237248))) (node (node (node (lf 4764803079) (lf 131955623329876) (lf 4764803079) (lf 4764803079)) (lf 62126769446929) (lf 123709622509781) (lf 3383707)) (node (lf 5704491029) (lf 95509714816837451367415836) (lf 123709622460577) (lf 3539273)) (node (lf 846764701413179532) (lf 1026937276495052932) (lf 1958123) (lf 98965710602256)) (node (lf 26940786663461) (lf 14027448463) (lf 2056403) (lf 1335403))) (node (node (node (lf 2751537157) (lf 15301697636) (lf 2751537157) (lf 2751537157)) (lf 12148170899) (lf 68725718605853) (lf 3522847)) (node (lf 2080563219) (lf 9298023808194401632412) (lf 1062977070778040516) (lf 3539287)) (node (lf 106113677910173) (lf 7047094341) (lf 139104127590605) (lf 105563585773596)) (node (lf 1417379) (lf 6510223377) (lf 2023657) (lf 15771959336))) (node (node (lf 9961593105864873598982) (lf 20804059158) (lf 53332690034719) (lf 3326251)) (node (lf 153933104447496) (lf 105565935583406) (lf 131407143297191) (lf 3359079)) (node (lf 1859747) (lf 1925325) (lf 132507192058063) (lf 10603749406)) (node (lf 11611185293) (lf 14698602707) (lf 139105000063164) (lf 13087801408))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126456722931776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 51132995510293) (lf 25636356158)) (node (lf 113810124972175) (lf 1581225) (lf 6510338079) (lf 3473717)) (node (lf 1269787) (lf 1441187619047702576) (lf 9076870068535266164902) (lf 3178861)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 1076488969238724782) (lf 125354929586206))) (node (node (node (lf 11074084997) (lf 1925187) (lf 11074084997) (lf 11074084997)) (lf 35737416622121) (lf 1540282755446259734) (lf 3227907)) (node (lf 10403111059) (lf 35738222026781) (lf 1843297) (lf 3506497)) (node (lf 33537050976269) (lf 6778626117) (lf 16175145191) (lf 3219847)) (node (lf 6912548903) (lf 6376005711) (lf 9445818464107210014928) (lf 14227767331))) (node (node (node (lf 13355786375) (lf 14362173526) (lf 13355786375) (lf 13355786375)) (lf 106114751783057) (lf 1794139) (lf 3293461)) (node (lf 99516339626131) (lf 139100906021045) (lf 9445746397715736690848) (lf 3293515)) (node (lf 88521357615255) (lf 5839052807) (lf 68727060930637) (lf 123154966773776)) (node (lf 10920940888539839889416) (lf 14966972559) (lf 1126035161941164210) (lf 16912769148))) (node (node (node (lf 335881) (lf 15772467302) (lf 335881) (lf 335881)) (lf 12685058227) (lf 53332555702301) (lf 3326247)) (node (lf 5838725143) (lf 4362592303) (lf 1892455) (lf 3211615)) (node (lf 106113677893777) (lf 12101532530699875680264) (lf 9298226494919463764140) (lf 123155772080156)) (node (lf 1925295) (lf 132505178595473) (lf 140753999036632) (lf 13087703092)))) (node (node (node (node (lf 1597573) (lf 138551351017536) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 119311307530437) (lf 17249050849)) (node (lf 10035389090457605750792) (lf 1414164371881811994) (lf 6376054815) (lf 3424567)) (node (lf 10404369013426501148690) (lf 12953559217) (lf 7047274597) (lf 3309935)) (node (lf 125905692598437) (lf 7315628109) (lf 13577312605488510992464) (lf 131951999451166))) (node (node (node (lf 11074183301) (lf 16913031292) (lf 11074183301) (lf 11074183301)) (lf 35737416605737) (lf 118211661586583) (lf 3326211)) (node (lf 7748434236364146507923) (lf 35738221977629) (lf 193520556818524) (lf 3227975)) (node (lf 10478164998020038557708) (lf 6778560517) (lf 132506789388457) (lf 3383707)) (node (lf 88859811084653856798556166) (lf 5302181903) (lf 9445818464106941382832) (lf 15033172003))) (node (node (node (lf 11208417415) (lf 125359358771296) (lf 11208417415) (lf 11208417415)) (lf 132503030833321) (lf 14967070875) (lf 3473689)) (node (lf 117108525670533) (lf 139101174472877) (lf 1876069) (lf 3375445)) (node (lf 122606352326799) (lf 127008023109831) (lf 110016824881924623630434348) (lf 131951059927056)) (node (lf 11879653543) (lf 6510223439) (lf 827477) (lf 13087604776))) (node (node (node (lf 86321394720901) (lf 16108052592) (lf 86321394720901) (lf 86321394720901)) (lf 12685058197) (lf 105181121531399715726983196) (lf 3506473)) (node (lf 5838659603) (lf 4362592287) (lf 1612349146718330950) (lf 3440993)) (node (lf 864779649745649808) (lf 647245) (lf 62129856897071) (lf 131951865233436)) (node (lf 3288703013) (lf 132506252353681) (lf 1135045110511911098) (lf 125356405981236)))) (node (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 972894631594852500) (lf 141304224555201)) (node (lf 7674638247921714299016) (lf 12819325107) (lf 123710025195679) (lf 3391803)) (node (lf 120407060603027) (lf 565315) (lf 7047274537) (lf 3441009)) (node (lf 125906229436549) (lf 15906513101) (lf 13577312604388730732592) (lf 12080021539))) (node (node (node (lf 1105927) (lf 126458065109076) (lf 1105927) (lf 1105927)) (lf 35737416572945) (lf 9076770979996205891734) (lf 3482023)) (node (lf 5704425491) (lf 68723839311901) (lf 123710025179297) (lf 3424585)) (node (lf 846764701413228692) (lf 125908377182341) (lf 893035) (lf 3539327)) (node (lf 127005338427527) (lf 14027448519) (lf 2023635) (lf 15435874339))) (node (node (node (lf 2751537159) (lf 131956428636256) (lf 2751537159) (lf 2751537159)) (lf 7084346957107568115856) (lf 53332555817045) (lf 3293467)) (node (lf 954848892909928580) (lf 139100905971869) (lf 130307766132933) (lf 3424599)) (node (lf 8191210140627843072142) (lf 963883583311200390) (lf 132507057823917) (lf 10940022812)) (node (lf 876589) (lf 7583965261) (lf 2023639) (lf 125355600674856))) (node (node (lf 112711552966797) (lf 170428463366166) (lf 1826911) (lf 3244331)) (node (lf 118208171532423) (lf 4228243487) (lf 131407277777095) (lf 3539297)) (node (lf 1351843) (lf 1695949) (lf 7449927727) (lf 92369580261406)) (node (lf 11879686309) (lf 14430150867) (lf 140754468946156) (lf 131953475846196)))) (node (node (node (node (lf 1409359877) (lf 15302418532) (lf 1409359877) (lf 1409359877)) (lf 16040583343) (lf 188022797295686) (lf 1157563658807279808)) (node (lf 1543675923) (lf 16845856923) (lf 122610245099679) (lf 3375425)) (node (lf 981886983952629915) (lf 1728707) (lf 7584161833) (lf 3539313)) (node (lf 1368103) (lf 15906480269) (lf 132507057856721) (lf 548899))) (node (node (node (lf 2617434119) (lf 138552693194836) (lf 2617434119) (lf 2617434119)) (lf 91882494582086001678942224) (lf 14564384981) (lf 3211535)) (node (lf 3556941829) (lf 95509714830349899516968988) (lf 1153045214564909264) (lf 3162443)) (node (lf 1302559) (lf 1630279) (lf 1925347) (lf 105562780467216)) (node (lf 26940786663433) (lf 14966972615) (lf 2056371) (lf 1925283))) (node (node (node (lf 73733) (lf 15772450916) (lf 73733) (lf 73733)) (lf 12550824083) (lf 53332555767885) (lf 3178789)) (node (lf 188435) (lf 1564735) (lf 1062977070778040484) (lf 3178845)) (node (lf 123705863954589) (lf 5436383241) (lf 139104127590573) (lf 10469531676)) (node (lf 1532077) (lf 7583965201) (lf 2023641) (lf 131952670539816))) (node (node (lf 87420906365063) (lf 170428463366166) (lf 53332690001999) (lf 3178801)) (node (lf 18790662164) (lf 105565935583390) (lf 9076870068535266394310) (lf 3424615)) (node (lf 1351717) (lf 1695939) (lf 132507192058031) (lf 13087522846)) (node (lf 15906218149) (lf 14430134419) (lf 140754468831420) (lf 116561118134336))))) (node (node (node (node (node (lf 1106053) (lf 12885778496) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 6241820693) (lf 210014103650366)) (node (lf 113811198828687) (lf 12886376616) (lf 6376087639) (lf 3522869)) (node (lf 32437673631771) (lf 175926223028284) (lf 9076870067985174806694) (lf 3309933)) (node (lf 55528088969221) (lf 1679437) (lf 1974385) (lf 126454441230366))) (node (node (node (lf 13221568645) (lf 16107044931) (lf 13221568645) (lf 13221568645)) (lf 62125695688745) (lf 119311441748167) (lf 3252619)) (node (lf 12013723795) (lf 68723839311931) (lf 53332690051153) (lf 3522881)) (node (lf 51131384569877) (lf 5167947781) (lf 132506789404841) (lf 3391869)) (node (lf 3154436103) (lf 7449747535) (lf 9445818464107210014896) (lf 14228414548))) (node (node (node (lf 10134610055) (lf 15772336214) (lf 10134610055) (lf 10134610055)) (lf 132504104607919) (lf 6376104027) (lf 3375385)) (node (lf 117108525670547) (lf 139100906021021) (lf 1153045214162190496) (lf 3342667)) (node (lf 105014166282395) (lf 6912794631) (lf 68727060930605) (lf 125353990062096)) (node (lf 10920940892388331929608) (lf 16040714383) (lf 1024101) (lf 98967321215016))) (node (node (node (lf 92918464454791) (lf 131956831289446) (lf 92918464454791) (lf 92918464454791)) (lf 12148170917) (lf 68725987057693) (lf 3375401)) (node (lf 188423) (lf 4362592287) (lf 61029942616103) (lf 3318163)) (node (lf 123705863938193) (lf 1477237857080344584) (lf 1957999) (lf 125354795368476)) (node (lf 1532067) (lf 132506252353741) (lf 16980599003) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 14227767363) (lf 1204359) (lf 1204359)) (lf 3154436111) (lf 117112149942421) (lf 17249050817)) (node (lf 114910844559503) (lf 12819341499) (lf 6375989279) (lf 3473719)) (node (lf 87421711769747) (lf 12953559201) (lf 57731273498665) (lf 3342703)) (node (lf 125906229469349) (lf 7315496973) (lf 13577312605488510992432) (lf 138549069316126))) (node (node (node (lf 13221666949) (lf 117661971955796) (lf 13221666949) (lf 13221666949)) (lf 62125695672361) (lf 9076798002144061571270) (lf 3350935)) (node (lf 1220629) (lf 68723839311925) (lf 193520556818512) (lf 3342663)) (node (lf 88521223397525) (lf 125908377247941) (lf 15638241449) (lf 3441023)) (node (lf 96218610196615) (lf 7449862223) (lf 9445818463007429755056) (lf 15033720928))) (node (node (node (lf 13355901063) (lf 126458870415456) (lf 13355901063) (lf 13355901063)) (lf 132504104607917) (lf 14698569883) (lf 3490073)) (node (lf 117110136348821) (lf 139101174472861) (lf 59930162274341) (lf 3391829)) (node (lf 122606218076311) (lf 118211393151111) (lf 110016824868412175078228012) (lf 138548129792016)) (node (lf 11342766217) (lf 7583965263) (lf 827445) (lf 116559507521576))) (node (node (node (lf 112709673787525) (lf 16912449643) (lf 112709673787525) (lf 112709673787525)) (lf 12148056213) (lf 105181121531399715726917660) (lf 3522857)) (node (lf 5838725143) (lf 516155) (lf 1612349146718330918) (lf 3473761)) (node (lf 1335331) (lf 745549) (lf 7584211023) (lf 138548935098396)) (node (lf 4094042157) (lf 1080987069898670284) (lf 2072701) (lf 126455917625396)))) (node (node (node (node (lf 1597587) (lf 15033172035) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 117112082825364) (lf 17248952545)) (node (lf 7674638256168252850316) (lf 12819325083) (lf 123710025162959) (lf 3277117)) (node (lf 102815008776339) (lf 581699) (lf 7584161893) (lf 3457393)) (node (lf 6641602578041397330052) (lf 14027432077) (lf 141303419363565) (lf 12080930868))) (node (node (node (lf 1543577607) (lf 14227955796) (lf 1543577607) (lf 1543577607)) (lf 62126769446953) (lf 9076798002144061472918) (lf 3514795)) (node (lf 1946329093) (lf 33538661785629) (lf 123710025113761) (lf 3457353)) (node (lf 846764701413228684) (lf 954875284410613892) (lf 909419) (lf 85771570872336)) (node (lf 783718705347707014) (lf 14966989007) (lf 2023603) (lf 15436374118))) (node (node (node (lf 73735) (lf 138553498501216) (lf 73735) (lf 73735)) (lf 8855301943827497320616) (lf 68725987057755) (lf 3326235)) (node (lf 954862087519248530) (lf 139100905906333) (lf 130307766132901) (lf 3473751)) (node (lf 8191210140077751713934) (lf 1035941177349128326) (lf 139104396091597) (lf 92369446043676)) (node (lf 10994736881380318609442) (lf 62128917192781) (lf 16577781975) (lf 126455112319016))) (node (node (lf 918828891648401540) (lf 20804255782) (lf 53332690034775) (lf 3260715)) (node (lf 86871553228934) (lf 106115691405471) (lf 128108608413863) (lf 3391845)) (node (lf 1368227) (lf 1679555) (lf 7449731119) (lf 98966650126366)) (node (lf 15906250925) (lf 14698586323) (lf 1153060609606910140) (lf 138550545711156)))) (node (node (node (node (lf 4630618117) (lf 15435874371) (lf 4630618117) (lf 4630618117)) (lf 16040452239) (lf 188022797295638) (lf 3162371)) (node (lf 10134659219) (lf 9224227824150620029082) (lf 122609976598687) (lf 3408193)) (node (lf 981886983818403986) (lf 1859779) (lf 132506789404901) (lf 3252619)) (node (lf 3154452519) (lf 1062963875027648652) (lf 132507057856689) (lf 1597475))) (node (node (node (lf 4765048839) (lf 123159664394326) (lf 4765048839) (lf 4765048839)) (lf 91882494649641645491191824) (lf 15101272279) (lf 3457297)) (node (lf 5704425477) (lf 106115557187741) (lf 1013431976446263456) (lf 3195211)) (node (lf 10551960982613777399830) (lf 5839118407) (lf 2056427) (lf 9664225296)) (node (lf 57727649128487) (lf 16040714439) (lf 1859795) (lf 16107044899))) (node (node (node (lf 2751602697) (lf 131956697071716) (lf 2751602697) (lf 2751602697)) (lf 837768498751226002) (lf 68725987057749) (lf 3211559)) (node (lf 5838659603) (lf 4362592315) (lf 1044961022799544484) (lf 3277149)) (node (lf 106113677910161) (lf 7046995977) (lf 139104127393965) (lf 13087506460)) (node (lf 1925293) (lf 62128917192721) (lf 2105577) (lf 138549740404776))) (node (node (lf 96216999387271) (lf 170428463366166) (lf 6510338135) (lf 3309873)) (node (lf 153933104447496) (lf 105565935485086) (lf 9076870068535266394278) (lf 3457383)) (node (lf 29140078370853) (lf 1794255) (lf 132507191861423) (lf 116558836432926)) (node (lf 15906349229) (lf 14698569875) (lf 7449862207) (lf 117660629778496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107243ac2e7060d 0x1c8437648778686 0xbcc30248798c96 0x1bde39486f690f7) (w 0x191c31d86d30845 0xe6c03b487d8202 0x21fe39686d280ef 0x1bfc27848818d62)) (q (w 0x108c441c6d70c6a 0x22161a18515034a 0x191c443c72d0d11 0x3f4445c2791113) (w 0x21ea447c0c1111b 0x1ca43934891890a 0x4e244ac6eb1127 0x16c00248978736))) (q (q (w 0x67c13b489980aa 0x6240eb889b85e2 0x1884313865d0cea 0x626002861f0c4a) (w 0x180a44ec0eb01f9 0x20404a489f8ad2 0xce2040c38500f2 0x10442098551005e)) (q (w 0x22861fb85e70bea 0x4be09780a10231 0x107c451c87f0c8d 0x184453c101114b) (w 0x18cc39786049153 0x31c00c48ab8daa 0x22b62088413005e 0x22be2fa85bb0825)))) (q (q (q (w 0xd5a458c0ef04f1 0x22ce21884330bae 0x107a45ac72d0e55 0x3bc24688b79156) (w 0x10c42da84369173 0x18ec39586068863 0x1fdc2a887ec886f 0x154441948bb8fea)) (q (w 0x200245ec83b107a 0x203245fc60f0c1a 0x230645f88570c36 0x1e3a461c5b10be9) (w 0x231642b880d02c6 0xbde17b82f903d5 0x1a7232cc7290cb1 0x1a7a463c303086e))) (q (q (w 0x1c9435f48c98e52 0x233639686e89197 0x234625788cf8e56 0x234e31d872b0c09) (w 0x1c6436b48d58d3a 0x1cbc30448d78dfe 0x1b3a304c6fd0c66 0x14bc40148d98e52)) (q (w 0x233436948db8f92 0x1ba246ec41d119b 0x1bcc3784437886e 0x10ca46fc6a50de3) (w 0x18dc39948e18932 0x18c437584b091c7 0x234430248e58d9e 0x23a6174860491cf))))) (q (q (q (q (w 0xc22475c72d0d39 0x23b6395863b0d3a 0x9dc477c8870d39 0xc22479c30911e3) (w 0x1a2413b48f585d2 0x23e6396871091ef 0x15442fe48fb8df6 0x237646e84ae91fb)) (q (w 0xdcc33c86e70d89 0x32400c48ff83ae 0xeb61d6841c9203 0x19ee0eb862f0cf5) (w 0x17e2481c3f50825 0x17a40f5490585aa 0x24262b48606920f 0x17f2485c6a111e9))) (q (q (w 0x23ac395490d8aae 0x243e476860691d7 0x1bea488c8ed0c09 0x179c22949138e5a) (w 0x19e633c81d6922b 0x180c395c8f90e55 0xffc08a845291f3 0x245e2b38606822b)) (q (w 0x15a431d86fb09d9 0x23b6476889e9233 0x1ba431d86d3083d 0x6248ec4af1237) (w 0x97a3bec7730efa 0xa1414081b703c6 0x23bc183491f82ee 0x240606889009243)))) (q (q (q (w 0x1ffa491c2e9060d 0xae4156884b0c1e 0x249e0168418924b 0xba4494c23711e5) (w 0x24b630588491257 0x7940f1844b0bd9 0x9d64778274925f 0x23da498c47511d1)) (q (w 0xba447948f78c76 0x24d617482769267 0x24e631d89378d12 0x24ee174892104ed) (w 0x1a82393c8c90e4d 0x1b6a464c6690e42 0x24f634984250c72 0x107249fc5eb0b89))) (q (q (w 0x27c00c494188fe 0x10442098433005e 0x25161fa844b1287 0xa1c48f80a30825) (w 0x78c2f6494787ea 0x22b24a4c177036e 0x5dc18d835507ea 0x1b6420e494b80a2)) (q (w 0x11fc13b86910c6e 0x1c8436a494d85d2 0x10744a7c72f0dab 0x254e176830892a3) (w 0x1bb44aac7210d69 0x12bc4acc36912af 0x1a36390868c92b7 0x181413b895d8e5e)))))) (q (q (q (q (q (w 0x258638f862492bf 0x158a4b1c0050cea 0x259626d84df03fa 0x19a24b3c2d303d5) (w 0x25a638a86698e42 0x1b024b3c2c512cd 0x25861b9800512c2 0x25ae36787290d65)) (q (w 0x114a47bc8f70d61 0x156c26e496d8226 0x9742f485c492df 0xccc0c6801903d6) (w 0x25c62ad84db09ba 0x25ce16382d703d5 0x642af802f073d 0x444050838503d6))) (q (q (w 0x25cc09d81370226 0x642f38114873f 0xe7c039806d070a 0x80a4bac159073f) (w 0x2840f58019005a 0x17ec09d81370bd2 0xfbc1ca8397011e 0x2240458973073e)) (q (w 0x1812044c1770432 0x1214473408f919e 0xbea1cbc2ed0407 0xe7e0aa8151052e) (w 0x18b24bbc8870d61 0x7e40f5462d8c5e 0x25e6180861c8c5f 0x247c2e284510bd9)))) (q (q (q (w 0x54c0aa80a5085a 0x1bc4254497b80a2 0x1bcc36c497d8e66 0xa1a4bfc6910db3) (w 0xba44af498184ce 0x26162f385c49307 0x17a41c2855f03d5 0x25cc2fe85f90bce)) (q (w 0x1214179895e8abf 0x26261ec84ae930f 0x12b44c5c8df060d 0x263e1948802931b) (w 0x17924c8c3d90961 0x56404c4993887a 0x265e11b8308932b 0x266610881cd036d))) (q (q (w 0x1ffc4cdc2af1275 0x6dc14182850fd2 0x1fa24cec19d02ee 0x13741408841030a) (w 0x71411b817d0ffe 0x1ae431b866d038e 0x19428e83d906d2 0x16b43e888490ac6)) (q (w 0x26740ec82110362 0x211c1aa8375076a 0x1440ce833d0636 0x13dc2f784f909f6) (w 0x19428e895a933b 0x9ea4cfc33d07b2 0x3ac21189a192fe 0xcf44d2c47f1347))))) (q (q (q (q (w 0x26a631c86ba934f 0x202a4d5c19d134d 0xd541da85ad129a 0x1f224d6c33d0636) (w 0x8444d6894d133e 0x6740bb833d036e 0x26724cfc47f00a2 0x1bcc35c499d9356)) (q (w 0x26be1b4866d135b 0x8dc28e83d9038e 0x1f9c4cd87fc9363 0x26ce0ce8283050a) (w 0x1d844dac2b51275 0xfc43bf815502b2 0x169c1e58395072e 0x86410b82110b5a))) (q (q (w 0x6740bb84a5036e 0x194631c8650936f 0x172c3f349b98206 0x26c44db883a9377) (w 0x13dc028819d067a 0x26cc3e7806509f6 0x1ff414089ba9367 0x264c214842b1366)) (q (w 0x174c2f2899d069a 0x364080499d89ee 0x146c4d781c49367 0x26de05d8758935f) (w 0x26ee31386250009 0x26f610b82110621 0x169c2d683950ac9 0x270603289b0937f)))) (q (q (q (w 0x270e3ea880310be 0x4024e2c51b06cd 0x17244ce49c780be 0x27261c98336933b) (w 0x27224e5c0d904f9 0x272626e85a90062 0x27124e6c3fb127d 0xca43f649cf80ca)) (q (w 0x274e06c80fc93a3 0x275619084df13a1 0x19ba4e4c9c909b5 0x18e4349466f8c72) (w 0x276617488f693af 0xda24edc1b103d5 0x1944eec3d90a3a 0x1a1e31c868693bf))) (q (q (w 0x12c24b1c96303ad 0x26c43fa49e192ae 0x137a4f1c0650fc2 0xf641b049e58642) (w 0x19d633a81d693cf 0xd9c4f4c51b10bd 0xdca4f5c06513ba 0xb0c0f546c18d82)) (q (w 0x1c6438b42c385a2 0xd8238bc6ef05a3 0x145c25889ed92ae 0x1f544f7c3d90652) (w 0x27ce2e6886093e3 0x27d6194851706c1 0x27de0bb89990b59 0xb5448285bd04e1))))))) (q (q (q (q (q (q (w 0x1a0c394864893f3 0x9ac0fc81968d07 0x27ee26d80310bfa 0x27ea4c0c1cb1301) (w 0x17344e149fd8ab6 0xc040ce855713ff 0x9ac0fc81989403 0x2804502c5fd1407)) (q (w 0x179c29f838513fa 0xc6c18089810b8a 0x27f60e58177067a 0xa040cc81d9036d) (w 0x28120ccc1cb02ee 0x27ee0e5817713f6 0x664500c5cd1005 0x65c004891e8333))) (q (q (w 0x179c2e282671302 0x7f40cc855b070a 0xc6c4fe89fb0a72 0x109c0e5805102ee) (w 0x13e427b85d30bca 0x19bc0e24199869a 0x19428e89dd0d76 0x1f1a48fc7c91016)) (q (w 0x1ac04a49fb8ba2 0x27f601883930736 0xca4502c9ad06c1 0x2540e283cb0cda) (w 0x270c01280290a36 0x1d344fe84db0336 0x1944e08933046a 0x281e19e817d123e)))) (q (q (q (w 0x24423081590ead 0x270c012802913de 0x1ce44fe84db0336 0x24cc1cb823b0eea) (w 0x84450387dd07b2 0xe140db81d90432 0xc6c2e2853f0bce 0x13dc02881770ba6)) (q (w 0x247c4c0834d09f2 0x664307860b0396 0x9619e819d02fa 0x17ea048c0bb0ed9) (w 0x6401884db1406 0xc6c01285bb07fa 0x13e427b805102ee 0x156c4ff40258396))) (q (q (w 0x17cc2e283fb070a 0x72c4c080250a72 0x6742e9833d0636 0x182c307834d09f2) (w 0x17443fa40258332 0x17342e887ec8333 0x26062e887e0872f 0x27f607182f3111d)) (q (w 0x17a42e2829b08a5 0x15642ab81eb070a 0x109c0e685a70a72 0x66430585e50852) (w 0x10ca4ffc1770636 0x12bc23a85f90bc2 0x27fa501c5c30b7a 0x13ec27c834d0362))))) (q (q (q (q (w 0x22ea4ffc5d309ee 0x24e43234a078b9a 0x27fe14189fe9413 0x200a505c46113dd) (w 0xf644fa836313ca 0x226044839e93cb 0x1934506c7190d6d 0x279608189e5141f)) (q (w 0x1d9a044c1590111 0xd8c230832109be 0x1bb41ec89f50962 0x18d435b864b0c66) (w 0x3044db4a118c9a 0x284e054825e936f 0x114c2e2829b03d5 0x13741c285f30aba))) (q (q (w 0x283c0814a1592e2 0xf644d489f4942f 0x223c13e87ed0d26 0x14e450a49a985d2) (w 0x25dc13d4a1589ba 0x26a440183d913ea 0xc6c45980d9142a 0x2243bb4a15867a)) (q (w 0xcc4d480d701c6 0x674252833d09be 0x5dc00c85870806 0xce3f9831b00a2) (w 0x5644f784610eb1 0x25404d87ed0116 0x1bc01983930666 0x1440bb8019067a)))) (q (q (q (w 0x8ec49940338636 0xe14019873b00df 0xc6c0ce85d10fe6 0xff41fd842d1302) (w 0x1440ce8177142a 0x6c41a684f909ee 0x12bc49c86e88067 0x22e4fe87788113)) (q (w 0x12741ec80890fc2 0x13744b78539070a 0x17840198475072e 0xc6c0e681cf0506) (w 0x941a684f9033a 0x27fc2e984f7050a 0x1184472840a8067 0x26dc2e889d50eb2))) (q (q (w 0xa8449d40d787b2 0x14e429f88090bee 0xcc14180d70abe 0xc6c0d8828513fe) (w 0x13e427b819d02ee 0x1ce2019c025069a 0x36411d815502b2 0x35e174888f1266)) (q (w 0x5540ac806f0e71 0x564036813a80df 0x6411d80cb0e72 0xb5403780f31266) (w 0x12143ba80d70f8e 0xcf418d89c10112 0x280c138406f87b2 0x279408080af01b2)))))) (q (q (q (q (q (w 0x62206bc33d05aa 0x9dc06e80e705de 0x3040c2818301fe 0x71c11780d713c6) (w 0x1a24376864d0cda 0x18ec31986350c6e 0x1ac435a86b70d72 0x247c28e806513ba)) (q (w 0x1e643fc88070f92 0xf642c3833d00de 0x18c4367840a80df 0x137c375832101af) (w 0x118405d89f10962 0x18c61ec89c10eae 0x1d6c03280bb13c9 0x1ba367c6310f92))) (q (q (w 0x5dc0db8219042e 0xcf40ce86cf00a2 0x239635083088d9f 0x85c044847500dd) (w 0xcf431881b70432 0x1440ce81770ba6 0x1be1ec84f909ee 0x1b3c318c475095d)) (q (w 0x1ad431986ed07b2 0xcf43e4806513ba 0x13e427b85d300de 0x552037c033004a) (w 0x12144db877702ca 0x8e439d84af0206 0x1bb4326866d038e 0x1ae431986350c6e)))) (q (q (q (w 0x1944ee86b50d6e 0xf640ce87c70a3a 0x18d650881028c67 0x1ade03280610e71) (w 0x5540af815b0c6a 0x1b3e4fe87748c6b 0x1b3c0328a1713b9 0x85c31980c10c6a)) (q (w 0x10ac14081b70432 0x1bc30785e50852 0x1440bb85d3067a 0xcc01284f909ee) (w 0x18ce43c84b080df 0x9f231ac55d09b9 0x18e437a46cf81c6 0x24d415086931406))) (q (q (w 0x222408146399276 0x1db2349c0c104ee 0x247e05780bb13f2 0x247c4d4ca090205) (w 0x1f7403282871016 0x27560c18188923f 0x66648f82810331 0x78c1408a1308a5)) (q (w 0x179c0288177036e 0xa1c13285f8923f 0xe142f385c5123e 0x17840cc85a70aae) (w 0x6742e9831b0852 0x8440f2834d09f6 0x1bc0288177036e 0x13dc27c80250066))))) (q (q (q (q (w 0x39c22a89608333 0x40425680b5017e 0x18ec32386e90206 0x2241e983cd126e) (w 0x278e4448100923f 0x27be06c89e584fa 0x19448f84751166 0x21ac3df87dd05d2)) (q (w 0x183c305880b104e 0x174c18d81990bca 0xd3427b8051033a 0x27aa0ccc03300de) (w 0x202c3ee832913b2 0x25bc307860b1386 0xfec21383850bca 0x1bc0db81e50332))) (q (q (w 0xcf418d80250066 0x1440ce81770ba6 0x961a684f909ee 0x24da019c8d90c91) (w 0x187c002406f833a 0x101425841998c42 0x1940e2810306b6 0x17443fb82830fbe)) (q (w 0xca443084df02fa 0x44c0ab461f8642 0x11d424280d90f1e 0x86410b891f0202) (w 0x1f7c0db838500ca 0x5dc4e482830aa6 0x21c44378403033a 0x1f7a459c82b0f86)))) (q (q (q (w 0x21844e7891f8506 0xc6c05d876f1166 0x247a459c051067a 0x22ce459810300ca) (w 0x22cc48fc5d10fed 0xc24111819d0c3e 0x199c34e86b10dd2 0x13dc037863b0c8e)) (q (w 0x21cc1a684f909f6 0x57c4bd461f85d2 0x22cc4fe878e9167 0x16b44df855307e2) (w 0x86410b82110b4e 0x6dc3fb81d903c6 0x179421482850502 0x1440bb84a50ba6))) (q (q (w 0xd3427c84fb09ee 0x187c406861910e2 0xbcc367421790e6 0x187e0c289d487e3) (w 0x258a459c281123d 0x37415582a30456 0x24ec499805700ba 0xa0c3fb8693111e)) (q (w 0x20344e082e90fbe 0x21bc0ce833d1166 0x9410b882b0f86 0x268421040258b92) (w 0xcf4349c0eb042f 0x22ce012884b033a 0x1934335c7190cd5 0x2274451842092c7)))))))) (q (q (q (q (q (q (q (w 0x4024d0c0eb12f7 0x226400289c381ce 0x22ca312c6270c4a 0x3ac13d46278b92) (w 0x11fc0ce89a29133 0x189c30780250ffe 0x44c1c248b3867a 0x192e390864a9393)) (q (w 0x25343f449d58d42 0x26ca4ecc19d067a 0xcf44a649b380a6 0x27e6173827c93e3) (w 0x27c6459819d13e1 0x27c4141892d0fa1 0x67445985d113b2 0x2662313c0250c4e))) (q (q (w 0x14fc2fa48b382ee 0x110c2f2492d8a72 0x13dc2e986271333 0x962528403004a) (w 0x1ffa313c9a50ffd 0x27663fe843d133e 0x21224f8c31b06a9 0x16b44ffc7d11382)) (q (w 0x280e19e83b5069a 0xf2c1c286391309 0x20ec2d685a70aae 0x10ac21387cf1382) (w 0xc6c50189f11326 0x13ec028819d067a 0x174c2f2802509f2 0x106c4cf463989ee)))) (q (q (q (w 0x6c44ec8639133f 0x9427d81e50422 0x18e627b85d30bca 0x40a504c6e91311) (w 0x5dc0db4a1180ba 0xd5250cc051142b 0x286e18d85ad076a 0x157c49d82ad0ec1)) (q (w 0x110c3f3834d0abf 0x129418d88390ffa 0x179431c819d02ee 0x13dc2e98283004a) (w 0x1d8c4ca8780943b 0x8ec15684850e86 0xf64499893b0112 0x27c43f483c1076a))) (q (q (w 0x67450e843d0ffe 0xa0c2f289ab00a2 0x13dc2e981cf039a 0x286e50d8848932b) (w 0x20e43fe855f0fcd 0x265450d834d1326 0x5dc18d8283039a 0x9427d8051033a)) (q (w 0x26ac31c84f70ba6 0x1440bb8639036e 0x18e64d38a1a8abf 0x39c177822f0c3d) (w 0x9dc0e381c501ba 0x18dc344866d04f6 0x277435886b90c76 0x1fa430fc0650a3a))))) (q (q (q (q (w 0x204c3d488450fa2 0x10f431c89a70c6f 0x26ba31cc5e5067a 0x169c1e588bd030a) (w 0x19430f883b13ee 0x203c41b87cf0fce 0xa0445986390f4a 0x174c19e855f050a)) (q (w 0x13ec27b8051033a 0xfba2afc5ef004a 0x1dfc2388975070e 0x11d423c84850dba) (w 0x19c404484b10c42 0x75c3a083d90dd2 0x8ec115863b0ec2 0x1a2415582ad0546))) (q (q (w 0x9dc49d8933069a 0x253417481b1105e 0x129419e831b050e 0x17bc028819d02ee) (w 0x20ec41c88370f4a 0x157c30787fd0c16 0x1f3a310c0250fce 0xcf431082831382)) (q (w 0x20ec30787fd033a 0x1886012855f0c16 0x262093c1270959 0x191c0ac839f1366) (w 0x8ec31d87630e86 0x6c434489250446 0x18dc13b893b1266 0x1e041e083b505d2)))) (q (q (q (w 0x1ffc1aa87e91092 0x1440ce833d0636 0x18de242847f08ea 0xc6c21e83f51285) (w 0x18e602881770ba6 0x11d4305860f0c6e 0x24964ff87fe8c6f 0x1db44a1c3d90111)) (q (w 0xf643fa49758eb6 0x18ec34e8307055a 0x25d417489370112 0x674307860b0c6e) (w 0x25d62e78802926f 0x1de424e838512e2 0x18ec344827b01c6 0xfd431c84af0dd2))) (q (q (w 0x202c3ff83d9069a 0xc6c49b88090fc2 0x1440ce81770ba6 0x18dc30584f909ee) (w 0x212231cc1b10c1e 0xfd43ff89379286 0x5dc18d8639115a 0x182c3078051033a)) (q (w 0xcf414389a30c6e 0x183c3108637033a 0x253449b46398abe 0x18e421e8627067a) (w 0x183c0ce833d0c6e 0x189e310855f0c16 0xd5431bc43d1205 0x1ac44f546398636)))))) (q (q (q (q (q (w 0x6436983350c76 0x10641fc83211282 0x5dc02889010826 0x6740dc89250636) (w 0x18e41a685e1067a 0x144480860b0c1e 0x1884313831b02ee 0x11fc46e49378abe)) (q (w 0xf641a6892511bb 0x67419e87dd0c72 0xc6c0bb80511202 0x188431389370506) (w 0x157e2af860f0c16 0x17b2310c5c70fa9 0xc6c1aa837f0abe 0xcd426f462780a2))) (q (q (w 0x18744cf8924926f 0x6449b85650b52 0x9ac31385c507f2 0x174c19e828104ca) (w 0x13e427d84f7033a 0x12942af828302ee 0xdd410881e303b2 0x79418d8355076a)) (q (w 0xa0416d426580a2 0x99421e83f5115a 0x157c02881770636 0x18da132c1e303b2) (w 0xc6c0bb80511202 0x27644cf8a028acb 0x13ec27b819d0bc2 0x14418d8355004a)))) (q (q (q (w 0x9c4018801889f7 0x104c20c85c307f2 0x5dc02884fb1202 0x99410882830636) (w 0x402108c2810aca 0x13ee185826593aa 0x6da2b2c0650201 0x1440bb82830422)) (q (w 0x8462e38832836f 0xad42d4c19d1275 0x940db883d0c4f 0x1cc4e449018abe) (w 0x1d040ac813b026a 0x2bc15082350efe 0x40c183830901c6 0x18ec323869d0202))) (q (q (w 0x20bc1a6806500de 0x67419e894d05d2 0x24043b082830f9e 0x6dc012831b1072) (w 0x1bc14087fc80df 0x20f2037c025036e 0x1f9c2af81b78b96 0x712012c02500de)) (q (w 0x9ea480c1850a36 0x21ca31dc63b0d12 0xa1430c87df0c3e 0x21bc3e1882b101a) (w 0x187e0ce833d0b96 0x251c2e289451291 0x22b43b74925850a 0x187c4cd893b055a))))) (q (q (q (q (w 0x1440ce81770636 0x942af83f5087a 0x22b64d2884a8c3f 0x27c24a1c10f0269) (w 0x172c456494780a2 0x157c0ce833d0c3e 0x251c21e894a8c3f 0x108c46684ae928f)) (q (w 0x4024a4c47f119b 0xcd420c494b941e 0x26562e7886092e3 0x266e17684850c09) (w 0x25224cfc47f0fa1 0x3ac30c87f507b2 0x25343f049498fd2 0x67430f87e91292))) (q (q (w 0x25261a6806f067a 0x25244ce819d1159 0x22b62af833d069a 0x252618d899306a9) (w 0x1fda4a6c9b90de9 0x24943f046278c4e 0x1fcc4a387590c4e 0xd541fa843d0c3e)) (q (w 0x157c27c831b02ee 0x94456894900de 0x962e9805109ee 0x20f2037c72d0d61) (w 0x173c41943558ba2 0x13e6396866689ef 0x182c2d6455f8d12 0x189e1fc84128c3f)))) (q (q (q (w 0x1ff2344c2f31171 0x174441748ad8ba2 0x251e0898134924b 0x267614e829b0b89) (w 0x232e1b988cb0dc9 0x10824d2c2350615 0x1f9a13fc27f12fe 0x1cac2c749a78b92)) (q (w 0x9d613a83089357 0x137c4d7c39909b9 0x270605d89a09367 0x10524e4c969038d) (w 0xad418549d987ea 0x1234176860493d7 0x16b41ca85a693ef 0x38c4f186ce93ff))) (q (q (w 0x258c08149e385d2 0x286e1a684429407 0x147450ec065038d 0x23e647c858e943f) (w 0x28861a1848d0845 0x1802511c0830131 0x1c843974a258ad2 0x193c4718604944f)) (q (w 0x1484264850291c7 0x25ac1b54a298ba6 0x28ae24b842e92d7 0x28b61fd8493085d) (w 0x12d621c84b50869 0x1c02369c4f90da5 0xb2c0f54a2f8de6 0x235c21042bf857e))))))) (q (q (q (q (q (q (w 0x28bc35c48d789e6 0x28be1df85828d73 0x28c62c788fb09d9 0x1c52519c88106cd) (w 0x1bf42c78a358e42 0x28e63888592946f 0x15a42a18a3709dd 0x21ee246887a946f)) (q (w 0x13ba51dc56909d9 0x289c37e46098c12 0x1bfe38c86fe944f 0x131251ec3e10989) (w 0x125c2624a3f8932 0x124c2604a4187c2 0x13e627c86fa9487 0x165435aca350d69))) (q (q (w 0x28d603183dd06d6 0x29160ce833d0a05 0x107a523c111053d 0x15442fb4a49929e) (w 0x20ec2b488349497 0x293e2b484ee949b 0x21ee2468a4910f5 0x552524c0450a05)) (q (w 0xe542634a5188ea 0x18b6316800494a7 0x132428f85d70a05 0x295e1a1827e94ab) (w 0x231a16dc1e305b5 0x1ad41b448c78ad2 0x1ad61ee85690b26 0x296639986d90849)))) (q (q (q (w 0x231e24682ed118d 0x296e11b82350e99 0x1652353c6a90d4d 0xd0c2784a5d87ba) (w 0x235e1a188d694bf 0x8e44394a618ad2 0x8e441d4a638e9e 0x1bc1b34a658e82)) (q (w 0x1c8437e406f8df6 0x1bf623a84c08df7 0x1c8616682c103d5 0xda2533c4c909f9) (w 0x8e44054a699102 0x1aa432d4a6b8e7a 0x1aa626a85f48cb7 0x29b643482b50ed1))) (q (q (w 0x17d4537c5b909c1 0x29ce194886094e3 0x7ee01481fb0335 0x7ea03bc02b00ed) (w 0x5e412f41fb82ea 0x17b629f85ec84bf 0xd5a2c2c53b0b09 0xc7c26543578636)) (q (w 0x100618e84008997 0xce219bc319066d 0xc6419d43398632 0xd6618d83588677) (w 0x15822c1c53b0b05 0x14e42b145618a72 0x66e0ba819a8ac7 0x264a0cbc175032d))))) (q (q (q (q (w 0xa6c50949938baa 0x28be29d8a2e9427 0x15322a7c5350a9d 0x14d42a5454d8a6a) (w 0x6b60b981ac8a97 0x15e21a5c3170695 0x5c40c545798a6e 0x29d62868a5e8317)) (q (w 0x28da510c0e51441 0xe0c4504a378a16 0xeb624583ac9143 0x28d24a2c3831289) (w 0x14445304a358472 0x1ad628886b494c3 0x622040c0130101 0x18ac002418982e2))) (q (q (w 0x188e31180048c57 0x75a002c6290009 0x19cc0eb46298ce2 0x75e33b81d68ce3) (w 0xdca146c6950519 0x1afc1b946738d7a 0x1a5636183728cef 0xdca35ec6c506e5)) (q (w 0x1b241c843738d8e 0x1cb436583b28723 0xa36394828c8767 0x18fa1c8c7290721) (w 0x1bcc327463f8e32 0x18a639186288c9f 0x188a339c7230ce5 0x1c9433846238e4a)))) (q (q (q (w 0x19de39286768ce3 0x1982320c71f0c81 0x1c7c35646618e3e 0x1638580048d5b) (w 0x1a520ebc70b03ad 0x1b9c32246958e16 0x195637386548c8b 0x18aa35fc6e70dc1)) (q (w 0x1b9c35e462b8dce 0x195e34d86568d7b 0x62332c69b0cc9 0xc7400c437d86fa) (w 0xc6618c8018863b 0x6234dc79f0031 0xc6c00c43138626 0xc7e18f80188637))) (q (q (w 0x621bbc3770031 0x1f3400c43838706 0x1b1640e80188d87 0x62363c8110031) (w 0x20b400c46c98ff6 0x1b8641480188d97 0x62373c8150031 0x206400c46f39042)) (q (w 0x1c663f280188e17 0xe1200cc75f0031 0x1e8c1c24017802e 0x3600683848e3f) (w 0x1c7a009c0130709 0x5ec26543858f7a 0x1c7e0bc8a128997 0xc4a0b7c16f0d35)))))) (q (q (q (q (q (w 0x5ec18f43138f42 0x1a6e3c986c2863f 0x1b1a361c7b30d89 0x1e6c36446c58f4e) (w 0x1b263e286ca8d8f 0x1b9a365c7c10dc1 0x1edc37946e18f56 0x1bce3d7870a8dcf)) (q (w 0x62385c7970e31 0xde445040198eaa 0x1c8e2d889448e33 0x202392c51d1469) (w 0xabc3b74081800e 0xb9c4584729855a 0x1d7e4eb82788e5b 0x93416c479f8e6a))) (q (q (w 0x17f42fa85af0bd2 0x17e23d1c52d0aa2 0x16ec3dec56103fe 0x22bc20984190732) (w 0x1f9617988b08f9b 0x1fee11d854314b9 0x1fba408c3430fdd 0x1d6240ac7f50ad2)) (q (w 0x17d240cc2af056a 0xf8425e47bd8f7a 0x7244b48594903b 0x208611c805f07be) (w 0x10d2414c5670c05 0x2ec205482d81b2 0x25161ec836a9143 0xce08180330815)))) (q (q (q (w 0xdaa4b4c4610176 0x7f42b049e193c2 0x17e40fb89069427 0x3744dd41f78bfa) (w 0x28d60d284ee920f 0x11e43024a5d8ad2 0xf441eb837294ef 0x29e62dd843487a3)) (q (w 0x9f22c5c58b0c0d 0x2dc08141bd837a 0x11ee23d84ac94f7 0x9ce0808273038d) (w 0x29f62c985ff095d 0x70a53fc2370615 0x25b2540c17302e2 0x2a0e2f3849d07f6))) (q (q (w 0x2b2542c6510e39 0x96c543c3fd01e6 0x9ca544c0c5021e 0x29f2139c66f0ca2) (w 0x153a53ec6f50e3a 0x18b22a7c6bd0e0e 0x40405f80b501ce 0x2d407e4a8b8206)) (q (w 0x1543164a8d81ba 0x2a345458a8f80b6 0x11742418372951b 0xf44548c4b1095e) (w 0x2a5646784ac9527 0x2a5e22a847914ee 0x18b454cc0dd04f1 0x7240e381870346))))) (q (q (q (q (w 0x12b2547ca99151e 0x2a7622a8a9b88f2 0x3f223dc45508f5 0x17e254fc0b501b6) (w 0x2a745494aa18bd2 0xaec0eb86969527 0x16002864283af 0x2a6401080c301ce)) (q (w 0x9cc08181010392 0xaee337865113ae 0x2a6a321c0af0825 0xe6c03c469788b2) (w 0x1cf40ac875a9537 0x2a9606886c69547 0x181a553c1a509e1 0xc4a554c2f3090a))) (q (q (w 0x1fe2555c0c901a2 0x19bc5474aad85d2 0x33c2094a8f93ae 0x2ac60688412955f) (w 0x1642559c0b10c55 0x5c3634a85950a 0x165255ac00d0026 0xf641b581c9099e)) (q (w 0x15042c64ab780ca 0x2aee1eb84b09573 0x38602a80e10201 0x402483c0e7120d) (w 0x38c13c41bd837a 0x38c1798278957b 0x2b0645a8646957f 0xc22561c65b027d)))) (q (q (q (w 0x8343014ac58bfe 0xc544e74ac78412 0x5c40e24ac9862e 0x140614acb82e6) (w 0x16c05f8102800b 0xea41d784ec959b 0x140328102959f 0x40404e862c95a3)) (q (w 0x7060e081870206 0x7120a0c10b0281 0xf343604ad380ca 0x40406d862295ab) (w 0x2c42384ad781c2 0x1a544dd86df016a 0x16f42fc4ad98d82 0xb8c3024adb84e2))) (q (q (w 0x2b7e1fa841695bb 0x1802570c06506d1 0x2b8e24184af074e 0x12572c2e3060d) (w 0xc418c4005813a 0xa9c1708306813b 0x506105814085c3 0x159202ac0551385)) (q (w 0x840e2420b81b2 0x5c00986c28043 0x16c0e449c3801a 0x2a943fe4ae7830e) (w 0x193433581c6954b 0x2760ba809c95d3 0x2ad2575c4750861 0xcf45754ab59012))))))))) (q (q (q (q (q (q (q (q (w 0xf9404b4aeb81b2 0xd341e44aed810a 0x127c04283e50af6 0x38454f896095df) (w 0x15e223dcacd08f6 0x34361470f8e1e 0x2a7e1538ae492c3 0x2b96112822d0cf1)) (q (w 0x5c00680130dc1 0x255c1b54af1908e 0x16fc27e4957895e 0x23240e34af38872) (w 0x67c17288c98612 0x2bde064841295eb 0x12c257cc6a7060d 0xac433c495992b2))) (q (q (w 0xc2418582e305d6 0xa9446a830695f7 0x23fc36e82e308e2 0xf456c4afd8ce6) (w 0x4040818ae7038e 0x2bec350864b0cd2 0x19cc35e86dd08e2 0x23fa339c0650a36)) (q (w 0x2a6431246dd95ba 0xc944eb86510d82 0x12c44f086f5065a 0x2a32312c0650a36) (w 0xdcc57e87350ca2 0x1b7611682250dba 0x40a56ec8b511d1 0x221c13c49d593aa)))) (q (q (q (w 0xc2457ec69d15f7 0x2c0627c81c695ff 0x2c0e3268a0d06d5 0x28d435680550695) (w 0x17fc36086511226 0x189419286f50dd2 0x146c4ac89e10962 0x17fe23c848300ca)) (q (w 0x402312c1a50389 0x256617980e31116 0x2c16129815f0621 0x252583c5670c01) (w 0xfc20a5c09b0296 0x7aa584c1011112 0x17a428184fd0436 0x17f42fc85590b72))) (q (q (w 0x2c260718b089617 0x2c3632382f315f5 0x3ea448c95d1121 0x17a42fb4b0f8c86) (w 0x2a5654a86049623 0x2a34589c8891531 0x2a3636083731376 0x3da58ac57d0a09)) (q (w 0x2bdc219842f009e 0x2c5e2ea83f5087a 0x1bb41a5895506cd 0x2b3456b847b0d56) (w 0x88c30f40e181c2 0x1a8430383090ace 0x384323864b116a 0xf341e584e50a4a))))) (q (q (q (q (w 0x386242895707a6 0x105423dc32106cd 0xc6c32680d1141a 0x36407a833d0202) (w 0x10f457b8433085e 0x1ff256bc5d507ea 0x3419c4b199402 0x2c7617482789637)) (q (w 0x4043238b1f910e 0x175421e843301b2 0x275c3814b2187ea 0x120c23c86bc9647) (w 0x1540e081c4964b 0x706328866f151e 0x1b02547c22515e9 0x257c57ac48308f2))) (q (q (w 0x27941968325120e 0x1cd43014b2785d2 0x2cae4eb82769653 0x146c1e988f706d5) (w 0x24ea47bcb2705d2 0x1be4268854d03e6 0x1c1c48381c1030e 0x23dc5928af506e6)) (q (w 0x279428d848308f2 0xba44af8b2705d2 0x26ec58981008383 0x49c568454d920e) (w 0x1bc41838a990206 0x1ccc35389d70ca2 0xf344ad41278e6a 0x29dc30386c10756)))) (q (q (q (w 0xc942a68af5024e 0x49e174851b065a 0x273c35888b50c05 0x1c3435685790696) (w 0x120c1748b2515ea 0x1bdc0dd84d0865b 0xe3435d86b30576 0xf4c2ff836b08ca)) (q (w 0x69428d8a8f065a 0x6ee0e081a3024e 0x1bc447f869703ad 0x181c0f587330512) (w 0x16b42ac85670afa 0xc240f782230b5e 0x1b743394289860e 0x22d43788a77095a))) (q (q (w 0xf4c144869d0d4a 0xaee4ab83cb079a 0x20d429281270376 0x2a3c0e081a50346) (w 0xba42e3883d0c16 0x20e441b880f0a36 0x2c843d388330f4a 0x2c5a196c58704c2)) (q (w 0x1ff428d84d195ae 0x19419688030f36 0xf4c05f8a8c865b 0x2a5c4f08033079a) (w 0x15ec1a685048bff 0x1bde49c86668ce7 0x19740c586f9838a 0x37440d87b10332)))))) (q (q (q (q (q (w 0x129c36e470781ce 0x117c22e836b079a 0x19340198a0d08aa 0x1c1c1958acd017e) (w 0xba44f288c9045a 0x206c3d8885b04c2 0x2242418a8c894f 0xba41ad832b0646)) (q (w 0x217400989608113 0x15ec1a68af286b7 0x2a0c16a890d06b6 0x2a242e488610c16) (w 0x39c04489690ece 0x2a5c4f2878501b2 0x145442c82e91612 0x216c2ea84a70a12))) (q (q (w 0x10da044c81b0f62 0xf344ad84af0756 0xc8c2a68a8d15ea 0xd6a21bca970656) (w 0x2c2c2f38a89069a 0xb544828785121a 0x117c430860b01c2 0x10dc4b485ff0ece)) (q (w 0x216c42e87b30baa 0xba4292881b0f62 0x2434339835a81c3 0x218430582d51506) (w 0x1e143b38a890b92 0x40408180e30176 0x6fc18486a10c96 0x216429282e901c2)))) (q (q (q (w 0x2240ce81a50346 0xcb450085d50b9a 0x10f4208408980ca 0x27121adc3f5065b) (w 0x193421a8a0d067a 0x70221bc10301ea 0x1e9441b84a78b8e 0x40c0578ac90c6e)) (q (w 0x161c49c86470d62 0x17fe19e882c8a9b 0x10f420980af1351 0x15362a6883307ea) (w 0x181a339c8d30d61 0x19442bc86dd8e6a 0x1ab406c87090202 0x1c1e19e834b086a))) (q (q (w 0xf343838673139d 0xc84339c51b12ae 0x17541fa843d06b6 0x245a383c4750b0e) (w 0x10a434e8505116a 0xf341e985e50512 0x20f44ab860b0796 0x171c28d81270a4a)) (q (w 0x20e441b880f106a 0x175413087070f4e 0x5cc0ce819f0346 0x11d42a681a505d2) (w 0x2bc47181028513 0x20cc1fa843d0826 0xa2617484750512 0x104c05784371549))))) (q (q (q (q (w 0xd6c19089590ef2 0x10f457b88030baa 0x19414487fd07ea 0xf4c25542898112) (w 0x101c256443788ba 0x24e432386e90206 0xf34546440788ea 0x1bc456684af086e)) (q (w 0xc2435086a50c96 0x206c42c80e1037e 0x6940d185cd10b6 0xba454b840702e6) (w 0xb5448640e188ea 0x38450041bf8c16 0x22603280890512 0x143c0d28b0109e1))) (q (q (w 0x1a4432780fa81c3 0x1f0456b878c8513 0x4043268a0d13be 0x10bc219833d01b2) (w 0x101e2ea83f5087a 0x40221bc51d13d1 0xc844ab44ab92c6 0x173441d454d86b6)) (q (w 0x10dc42f87c109a2 0x2c5c09e840689a3 0xb4455b4407886e 0x1a84351866912aa) (w 0x8dc419870791ea 0x9ce13983088e13 0x40c1b584051321 0x1a9432589550de2)))) (q (q (q (w 0x1c2447a83d90d42 0x101c21b84d1046e 0x201c3fc8a9289a3 0xf641b58a0d0dde) (w 0xdac35d86511516 0x202c3fe898f07b2 0x101c26887990ff2 0x101e044843700ca)) (q (w 0x191c33981a51271 0x2bc3658103006a 0x127c58d84130662 0xba44ac878d093a) (w 0x1754547835b0642 0x21b442f8475086e 0x20ec1fa843d15ee 0x19442f880b0b9a))) (q (q (w 0x9ca268c4070112 0x12bc37a82738d4e 0x11d42a64673846e 0xca44ab454d87b2) (w 0x19cc401854d0ffa 0x101c23a84d107b2 0x2260448065086e 0x12b2203c3b507dd)) (q (w 0x91c0f544d188ce 0x21e4257424f849e 0x140a384c1030a9b 0x222416c4390b7e) (w 0x34400c40898502 0x17343b348d3819e 0x23de4eb8abe91c7 0x256640185c71019))))))) (q (q (q (q (q (q (w 0x1b22469c0c911a5 0x26141c249618b8e 0x258e18f831b02f2 0x140c27e821b1429) (w 0x26a62e38870931f 0x239a4e2c64b11c9 0x2bfa473c42f08ea 0xba448849e185d2)) (q (w 0x27a611b89e09223 0x24d2545c1a51191 0x29743818a8d93ae 0xff418e4a5d834a) (w 0x12b446786009527 0x9240418096954b 0x2b262e38840956f 0x49c15d4ad18112))) (q (q (w 0x7040d281a31086 0x1ea43d588470376 0x212c2c388451026 0x210428d8065151e) (w 0x212c30585cd05d2 0x1ffc420826115a2 0x69425341278112 0x161c09385251086)) (q (w 0x19442288130f52 0x49e04487ff1082 0x49c42482370e0d 0x2243ff88410a36) (w 0x21042e3884a824f 0xbb448741bb8112 0x17e413684128383 0xaee2f285b10b6a)))) (q (q (q (w 0x712253c0e30f01 0xa0409347078abe 0x2b461dc8582951f 0x9e256bc6af0695) (w 0x10ba579c0e305ce 0xe6419c4aff867a 0xd8402b834a9603 0x2c5e19e83629627)) (q (w 0x12ba589cb1306d5 0xb9c0a14acf959e 0x6a413b414381c6 0x6ac13d4b2185ca) (w 0x19e433a862b120e 0xe9c1d184ec964f 0xc541b043a7959e 0x38c4fc4acf862e))) (q (q (w 0x13d41df835693f3 0x2cb61ed84ae89eb 0xbf617e81e305fd 0x17d217fc54311f1) (w 0xd0c35a48f98aa2 0x10e0218a488d6b 0x12b2524c34312b5 0x1bfc51d491b9236)) (q (w 0x10cc1de8356965f 0x17541fe84351663 0x15ac1a084ec9667 0x164c38b84b08ad7) (w 0x15540c984dc8e2f 0x13f401284fe8aab 0x2cde26484dc966b 0x2ce629084c909b5))))) (q (q (q (q (w 0xfd421a4b3b8a82 0x344064869a967b 0x2d0651384ee967f 0x2cd2450c3291141) (w 0x2d0e2e985210992 0x18b25a2c0eb083d 0xdcc20f80df01d2 0xcfc1d683b2968f)) (q (w 0x16321d6c87f0ade 0x15a451283b38e56 0x2d2619084108e57 0x240a35ac0610d69) (w 0x1ac41b449038876 0x2d3651386029697 0x246a5a7c3290815 0x10825a8c45708ee))) (q (q (w 0x18439f4b5381d6 0xf2c1f6836316ab 0x4025abc315062e 0x19540854b5596aa) (w 0x13242e2410b8cf2 0x2d662e7881a8cab 0x11441bf83570caa 0x113421782610e3e)) (q (w 0x20aa5adc5d5089e 0x203a5aec60d0b96 0x2d864158b5f8b92 0x10f45b1c5d1101d) (w 0x1944b44b5b96b6 0x10f440b880f16cb 0x2943ae8433087e 0x113c2288315022a)))) (q (q (q (w 0x130208ac5d5089a 0xbc2094b678c36 0x18342604b698822 0x25a423488171056) (w 0x2ec18a80650066 0x44c3ae8ab1101e 0x113c21980f7028a 0x45418985d5089a)) (q (w 0x2d6c3f182830f96 0x2dae2e4882a822b 0x1944b4875d120a 0x10f42f08817101e) (w 0xa0c3e58115087e 0x114418a8b5b0fc6 0x27a64f48826822b 0xa045adc5d10fc5))) (q (q (w 0x2dbe14187ca96db 0x44c3bd4b718fc6 0x44e05c872d0eba 0x44c396c2830fc5) (w 0x40407e80650f96 0x1b6c32889d701d6 0x3f2089c31716a6 0x1f8c3ae8b738172)) (q (w 0x183c2fc82c9059e 0x3ac22881130ff2 0xc5c5a986db0ca2 0x40403287ca8227) (w 0x171c40d44518506 0x1b6c328845096eb 0x2dde075831716a6 0x44c41585cb0fc6)))))) (q (q (q (q (q (w 0x2aac20941139026 0x11042094b798882 0x2df62208b6296f7 0x2dfe24688ab0849) (w 0x2e0605d84610815 0x2e0e23f82e91155 0xc5c5a9860f0ff2 0x207c55387ca970b)) (q (w 0xf6441385250a62 0xc5418b850906c2 0x1f8a5c3c6ff141a 0x4540894b898b96) (w 0x4562b38b428227 0x3bc4fb848d14b1 0xc5c5a94a59862e 0x194405d889c9717))) (q (q (w 0x1b6a5c6cb8b0db6 0x1a9c4914b8f8ebe 0x18441f684c29723 0x21e04381549727) (w 0x2e564a0847f1155 0x1fe41748b97862e 0x2b0e56186da9733 0x2dfa5cdc3351635)) (q (w 0x10925cec0ef062e 0x2e7e18b8ac39586 0x2e8600b800d0625 0xeec0aa4ba387c2) (w 0x175c21a43bb898a 0x2e9e16785fc974b 0x17e25d4c317154d 0xf9c5d14bab859e)))) (q (q (q (w 0x2eb626c84169747 0xc4a043c49b010d 0x13b25d7c0a1019a 0x2e3a5d8c569169a) (w 0xfd45b44bb381d6 0x204c5dbc43d176b 0x2ee61748313172e 0x106424d83951735)) (q (w 0x5745d784c1098e 0x17d41488121023e 0x11045b485bb0bf2 0x2e6e18988250c1a) (w 0x205a5ddc5cf0fc5 0x1f2a5cdcb9b1772 0x17443f1828316ca 0x2ef618a875d1773))) (q (q (w 0x1f2c5cb8195024d 0xb54065828304e2 0x2d6c5cbc7f905d2 0x173440d4bbd977a) (w 0xc242c584ae977f 0x1b6435386e90e66 0x250423f86db10fe 0x203c5de83128b17)) (q (w 0x2ef608987f91736 0x131c24d83950019 0x2f0e16a8b5a9783 0x13025e2c291023e) (w 0x2e3c5c54bc19782 0x2f0421f881301d6 0x17a4174812102ba 0x183441285fd0bf2))))) (q (q (q (q (w 0xa742fc4bc1978a 0x18345e28bc1023e 0x2e6c4078bbd102e 0x2e6e3fc83130226) (w 0x10ca5dec60d1209 0xac24f813b028a 0x49c2ad84df001a 0x17842ef82830f96)) (q (w 0x20945c2881304ce 0x2ef440b80cb0b82 0x17ec2db85c3120a 0x48408f85bd05aa) (w 0x44c5cd871f0536 0xac20b40cb8626 0x56c5b18baf0276 0x17e42dd85e90242))) (q (q (w 0x1f8c167860f0626 0xa6e06581130502 0x17e2189c3e30989 0x228c07e45b78c1e) (w 0xa4414e85b6970b 0x44c065829b023e 0x10cc1de84348197 0x175421e84328537)) (q (w 0x2ebe31b8b629737 0x17ec30584d31425 0x2ebc3f182710bf2 0x2ac05085d50b8a) (w 0x282c3ae40a98152 0x1284413881b021e 0x182c2ad880f102e 0x17e42fd86370c1a)))) (q (q (q (w 0x10cc1ba80a1062e 0x178405280ab0baa 0x203a054c0a90bf2 0x156c269c81b0b9a) (w 0x205c2c588269417 0xc5c2fc860d0c16 0x3ac3af458b85d2 0x2f0630685f89427)) (q (w 0x1fe4054858b1025 0x270440740a98b6e 0x203a2c5c3170882 0x162e2c58b8d0826) (w 0x1d740878b9d0ef5 0xba405080ab0b16 0x18dc50585fc8b17 0x10fc2198497002e))) (q (q (w 0x2094306858b1026 0x162e05280ab0142 0x1cd432d80e3027d 0x205c3bd84850c0a) (w 0x14ac1f585ae8b6f 0x1cfc413855b0c16 0x1f2c11a82370112 0xab411187e30506)) (q (w 0x1cd435383070612 0x11d424f8605002e 0x203a044c813104a 0x204c0448b9b1772) (w 0x1d745ca82e9062a 0x162c40b85b7021e 0x2ac082831705d2 0x2e142124089814a)))))))) (q (q (q (q (q (q (q (w 0xa043f180eb0172 0x16de23f858b862e 0x205c5be841316c5 0x16de14087e30b6e) (w 0x204a470c43f11c1 0x1d742db8a0b975e 0x1fe414087e30156 0x16de05085b10112)) (q (w 0x2ebc40980ef16fd 0x16dc087877b05e6 0x2243fc82810fc6 0x28418b80a90b62) (w 0x2a62e985e48113 0x2e02087c52116b1 0xc1c34f85b791b2 0x474470881705d2))) (q (q (w 0x2f0c2ea83150eba 0x2ac0508637101e 0x47614882a1014a 0x1f8c16a89c10eb9) (w 0x2e425b1c3170ba2 0xc5c5a986db0542 0x25ea08ec11d1026 0x282c05c80eb062e)) (q (w 0xb3c164875d0fc6 0x284044811d0ff2 0x204a044c1130196 0x1f8c555863716ee) (w 0x286044882b0b96 0x1fe4065c2811711 0x47628a8ba88227 0x2d824bdcafd060d)))) (q (q (q (w 0x2e8a044c0890142 0xc5c5d840a1904a 0x1c044d689ce9417 0x1cc447481129557) (w 0xa0c5c441138dfe 0x2d7a5bbc7cb16c3 0x1940374b7d8882 0x14942f24b7f9752)) (q (w 0x12f25c6c5d3170b 0x2df44154b918c2e 0x2e5629080a896fb 0x2dd2065c0cb1055) (w 0x2dd44154b9d8a42 0x2ebe35383089747 0x1f2a212c0eb0849 0x1cd414186a7132e))) (q (q (w 0xba42e588e90fc6 0x11d441580cb0ff2 0x2ec628e87ca932f 0x10ca212c3170849) (w 0x207a5dcc42f009e 0x1ac44898ba9173a 0xc5418b806506ce 0x2dd25cec82b0a12)) (q (w 0x20ac5ce87cb0a5e 0x47c5578bba973b 0x3c40d84cb133a 0xfd42ea8bb9089a) (w 0x47e4128089087a 0x205c24c83f10ef5 0x1c044eb89ad13be 0x1f2c5d481a50e06))))) (q (q (q (q (w 0x47c295852f104e 0x2ee42848317103e 0x22421e83f50baa 0x10441cc8560823f) (w 0x774148829d0bf6 0x148421a814f0242 0x113408f83530a4a 0x3c1fa843d1772)) (q (w 0x47e5ce85d50112 0x47c4078521177d 0xc5418b89e6829f 0x3d41a78430853b) (w 0x24d45b687f8869f 0x2ea438189d7034a 0x2efa265c5090f96 0x53c40f84cb0a5e))) (q (q (w 0x2d6a08fc11f101e 0x1444413414f8506 0xfd421e8bb88997 0x1bc08e4b5b8baa) (w 0x53c3e580650a2a 0x2d6c4078315062e 0x2e762898a0a96db 0x2ddc23a81130239)) (q (w 0x182c265411396da 0x282a5b6c5d50bca 0x209c3fc8a0b85d2 0x10f4305860f16da) (w 0x1f8c2e8880f1326 0x2dde28a8b6e96db 0x2ddc1418b7f0f95 0x20ac18a831716da)))) (q (q (q (w 0x44e08f80890226 0x13f40da83c30b05 0x145c40d4b6d8a06 0x6cc5d84b778992) (w 0x209c5bbcb770a06 0xd4c2ea860b16ff 0xd4c2ea8b769763 0x25cc486833696ef)) (q (w 0x15443ae81b509b6 0x206c4b48a550992 0x53c3e5851b00ca 0x20943d08b77104e) (w 0x203c1a98007062a 0x179421f88171326 0x53c3e54a558baa 0x29565d88a5496ef))) (q (q (w 0x2dfe1a985d516fd 0x159c3018a8d0e69 0x1fe440b82e91686 0x2d7a546c6190c2e) (w 0x146c40d8a8d1326 0x20ac0ce81b30f96 0x1792546cb7f14aa 0x2dfe2ea843f0c2e)) (q (w 0x2a345baca2916e9 0x29561a98a551056 0x1282546c43d09a5 0x13422685050786) (w 0x2a3421a8bb901ea 0x13242df83530baa 0x209c30689969763 0x10fc5bf85e51772)))))) (q (q (q (q (q (w 0x265e2ea85bf1762 0x10fc2188b7f16d9 0x17541a98503009a 0x203c3058b6a9763) (w 0x175421a83f50bca 0x2f0e2a884dc9777 0x7142e4817d1056 0x1941b386bb0cde)) (q (w 0x2eec21e880f177e 0x140c0ce8315062e 0xcdc26f4bbb8baa 0x17240be882b12de) (w 0x2efc032866f038a 0x10f4567880f0d76 0x2efc5b68430977f 0x205c5dd882707b2))) (q (q (w 0x1340d987cb1762 0x29544cb8503033a 0x47c089881f06a6 0x44e2ea8089000e) (w 0x1fe208fc04d0869 0x3bc0b48b9f05ce 0x32e30780ca932f 0x1ccc06588e90ff1)) (q (w 0xc5c4a0847f0db2 0x2e7e4408b5294ab 0x2efe0328bbb86ce 0xc5c14187cb0a3a) (w 0x172c3f18bc5862a 0x183430b882b104e 0x295652a8817178f 0x1f8c2e9810f0bc9)))) (q (q (q (w 0x5742604bc9978a 0x2f245c288269797 0x174c089881314aa 0xa04556827894ab) (w 0x1b6c4eb85d10fc6 0x204c40780eb1716 0x206c47e8826955b 0x1d742e789df059e)) (q (w 0x1fe4142858b0f96 0x172c13c882b05d2 0x194450684510fc6 0x3ac36d86d713ae) (w 0x110440b847f1282 0x11464098317155a 0x162e52a81130bc2 0x209c3fc85111415))) (q (q (w 0x2dc2505c6170c36 0x1b5c37f85d1023a 0x205c220880f1716 0x2ab65e2882694ab) (w 0x12f25b8c26b09b9 0x13542f24b8588ea 0x2f1645784190b6a 0x2f365bd8bc98f9a)) (q (w 0x2f3e2a885570671 0x11341db83e70025 0x4025e8c4c1098e 0x5845aa4bd380c2) (w 0x132e265836096ab 0x2d542638bd10796 0x1b6c36b8651141a 0x209418b80eb16a6))))) (q (q (q (q (w 0xedc2514b55862a 0x2f4626084c7089a 0x11d422689970235 0x132a08dc77b020a) (w 0x46c25e83cb16ae 0x2f445a986d7141a 0xc5418b8a0b16aa 0x207c52a8817001e)) (q (w 0x2e745b7411b9026 0x44c2c5811a889b 0x69434940898112 0x2e6418b82850f96) (w 0x162c40f81131026 0x2d8441540898112 0x1fe423f88e88227 0xc5c4a0894f0c32))) (q (q (w 0x16c42dd8bb88237 0x162e09885f88997 0xc1a349ca530bf9 0x4c050494f856a) (w 0x265e0098ba08143 0x282529c5511621 0x265a050c3e1104a 0x124c48a4997904a)) (q (w 0x124c24b899694ab 0x126c24a89969623 0x3bc49e87e496ab 0x10442dd85f48fcb) (w 0x2d861c98395127b 0x2d844cb83f71229 0x209c597868e96df 0x14a42988abd103e)))) (q (q (q (w 0x12642f2877b0a12 0xba45ae83170baa 0x2e665d98424965f 0x2e644098b2f050d) (w 0x11d4130830105d2 0x2af402f8288965f 0xbcc07182850f96 0x1cfc3bd875d0172)) (q (w 0x1fe40b5816302d2 0x2d7425e84c7165e 0x207c29289e8973b 0x1f2c34786ff1752) (w 0xa0c28480e315e6 0x175424c85e50ef6 0x11d41748b991026 0x42a4f4c2810ff2))) (q (q (w 0x4fc15a82b3041e 0x21d417089f90286 0x204c24c877b01c6 0x275c32d86d5084a) (w 0x23a439a872f0d4e 0x186c41587f905d2 0x1e7423a89e90c1a 0x42e1b880031046)) (q (w 0x1cfc0b38073026d 0xa8415a823b0eba 0x20ac04488750612 0xba430b88270c1a) (w 0x2bca09fc61b0ff2 0x1fe409f869d110e 0x57425f413f8c36 0x14842d484fe8287))))))) (q (q (q (q (q (w 0x159c40d85d30992 0x227c30185c7103e 0xad4183869d116a 0x4fc3bd81430eba) (w 0x20ac41387f905d2 0x42c30686170c36 0x207a09fcb9d0fc6 0x12f2107c525023a)) (q (w 0x2e743f1810b027e 0x4fe0758b1c8217 0x28ea170c2850ff2 0x14bc5ac43718a16) (w 0x8ec1ee8592884b 0x27a63f2877a8b53 0x27e623a8317092a 0x27e44cb849b13d1))) (q (q (w 0x2c444098475062e 0x1dea4f4c10b097a 0x2c444098a5916aa 0x113622688268ef7) (w 0x27a251dc5211745 0x1c8c5af4a59978e 0x263c1a689970f42 0xa0c5d184c91762)) (q (w 0x113440f85d31476 0x185c5ae87e305d2 0x186c3fc8a591026 0x42c4f4860d1056) (w 0xd344cb83fb08a6 0x29644098bb1131e 0x28ec1418ba30992 0x1dec226881f0ba6)))) (q (q (q (w 0x2d743fc87e305d2 0x27a430686170c36 0x2e22085c0890216 0x172440783f716f2) (w 0x1c8e1fd8bb8889b 0x204c5a9888106c5 0xc5c032844d0e46 0x113608583cb062a)) (q (w 0x4740ce8507103d 0x1ac43378913038e 0x8e403183650d76 0xed4413873f0a3a) (w 0x265c05083e30772 0xf2c18a8317089a 0x2dd440f444d8216 0x244c0e3811d033a))) (q (q (w 0xd9435d86b10cde 0x1cfc28e823900c6 0x2841f183b5104e 0xf2c18a8317132e) (w 0x16e42df84528e47 0x42c3918089089a 0x16c42da8452889b 0x42c391844d0112)) (q (w 0x141c2dc87bc889b 0x4740ce881f1452 0x1ac43378913038e 0x8e403183650d76) (w 0xee41da88270e7e 0xc5c4cb80a107c6 0x1c8e30683cb062a 0xfec4078b631025))))) (q (q (q (q (w 0x179c2298b6f0bf2 0x1794284872306fe 0x20ac306810b0112 0x23ec2c84723889a) (w 0x147411c8569023a 0x2841f188270e7e 0x17d42298541132e 0x207c30683cb0112)) (q (w 0x1c8c2d885b50ba6 0x1136085844d1056 0x204c2c8c9f9132d 0x42c2268b11076e) (w 0x1f8c21285e4889b 0x109622687cb0506 0x1f2c2128b5d0e59 0x24643584425889a))) (q (q (w 0xc5c0308365089b 0x14a440f8509062a 0x2b3a396c5e50e47 0x13b43bdc701135a) (w 0x22062b483170a22 0xf2c47dc5d3103e 0x28248cc4250216 0x22448c882708a6)) (q (w 0x10942da85b10216 0x2241db85908113 0x42c21285d51026 0x1f8c59787f88113) (w 0x134a050c283050a 0xe541c98a7116c2 0x5f440f8b391746 0x19bc48981c9023a)))) (q (q (q (w 0x8e41b286bb0d62 0x2843e5851d00c6 0xe4c1e58315062e 0x1cfc1f38827072a) (w 0x286085808907d2 0xc2c1b289550d41 0x1fe43e5823700c6 0x179418785090e46)) (q (w 0x17d42fe85b10542 0x10962608315062e 0x2e8c08e8b39103d 0x18c1b286b11226) (w 0x1cb2031c315062e 0x18a1b2c82711f6 0x10941b287cb0a3a 0xe541c983cb0142))) (q (w 0xfa439f83e7104e 0x2e8a031c10b0112 0x1834505881f1672 0x2241c9839500c6) (w 0x2265be80638216 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1703885830509216145508482672541700),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(16,89464347758918367367462917),(18,127006949040225),(25,414377899525832712),(33,9076843046387410083975),(42,18790817799),(49,15101263939),(55,1616849445528829960),(59,108313439240333),(64,38884340957047103400135936313234882695),(67,68009715161149554038136982),(68,16913276995),(69,864777995578507317),(71,23690199102),(72,1080949679992774677),(78,108312969494662),(84,140753059504344),(101,17248559171),(107,1878051627853185044),(112,3800484181232660586504),(135,128108607332405),(137,16912818243),(138,127008961847393),(141,1157557601895637059),(142,196819494133801),(143,74356907868128918665224327),(147,8412580088252323250217),(151,837758051981418645),(159,20804460609),(160,389329884951174371177439045442866040242194),(161,8302034751047790223517),(165,62870636590030026458628232),(167,11342094403),(183,80273342496803),(196,51509735019691434425207649631792578564),(197,10773348927599370608644),(203,810742502202318980),(204,14351864145614343290884),(205,1026915284316102788),(214,10847144907794660253702),(219,138552692867125),(221,9298185933376967065641),(222,11438242367683734872086),(223,1139543210634682525),(224,495447640419729439),(235,2515281252579394438835855339831324),(251,77380587561783242991714466),(253,125355601207437),(257,53331683164191),(261,18791718953),(263,1612421173386698793),(264,125358553669716),(267,47833453740054),(295,8892384591956164354210),(303,102266662445202),(306,21542125576),(313,15975348777931067695112),(314,292768063861080086),(319,391851654649266198),(324,170975534678024),(326,1878035133500973082),(333,9076770979996205965462),(334,1477242807164608579),(349,9445872504002861244597),(351,8633945525139679756445),(353,8633927506343123763357),(360,3481969),(365,9298023808193663434908),(368,170435644416067),(379,8633945526239057166495),(382,12886466718),(383,37783101322570960462135344),(393,77379554490087314904318097),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(406,118211795894468),(411,116561924366468),(412,125358017388676),(413,125358554259588),(421,12027736550504854511622),(423,8191327264457945768071),(426,138552693194805),(427,126457663250566),(428,126458200121478),(429,14430150852),(440,1612350795918647366),(441,15053020595190753755202),(443,923326993851793540),(446,932334193106534532),(449,986377388634980484),(450,119860593524899),(456,126034501605920164077404172),(459,15302295637),(463,67102467322050530428240014),(467,13209454081026391023695),(470,15237519563324868132943),(473,14130714927699797540944),(477,5192853998655858964055549866664086),(488,123314603042287727034376258),(504,20804059167),(512,981902380739747986),(515,1080987069898653895),(536,999917878962077846),(539,131956697014313),(550,1481746406792028230),(552,140752052731971),(573,1477288986652753928),(595,117658348077079),(597,19931512840),(602,74357239909522245437104278),(613,1130525566757953671),(616,1585335794821480477),(634,131407277514886),(635,125358553333813),(636,2941225),(637,292766964349321224),(677,13429788193594314358828),(678,154487894032464),(679,2515288693821595319438654726225964),(682,8892375604550803300525),(687,2548009),(688,1080994217999302828),(689,1135039063399170220),(690,18790817814),(693,1612350795985772623),(700,13503521126143398363182),(705,131957436039342),(706,131407076245678),(709,9445872513894774448283),(724,13577312605488242237457),(731,1878054376632254493),(758,138555311210682),(767,9076770979996204851223),(772,4058752127208505458726),(783,9335137999664684073136),(784,125355600879656),(785,14499438098204019703812),(786,10920940922624901677064),(787,118761551200403),(788,14352044302795457003554),(789,14942159955973048942596),(790,15089733908562725355524),(791,8633927509091902857378),(792,193529012559952),(793,154487894016080),(794,9335097462319832473764),(795,14430150804),(796,959379983683453062),(797,27716272150),(799,3481873),(800,3252501),(801,118761551708181),(802,3318037),(805,3449113),(807,3514649),(808,3547417),(810,9224480049372071608498),(811,3350811),(812,3416349),(813,3547423),(816,3252519),(818,3350823),(820,3449129),(821,3481897),(823,3547433),(824,14499618255385133416482),(825,279805884528897655135197798408),(826,14610298719827390726178),(827,14499618272979467206722),(828,14905446625006743552034),(829,15089914065743839068194),(833,2531609),(835,3547445),(836,712735),(838,3449143),(841,77380587521266241387331744),(842,14794766178158820032578),(843,193520556793885),(845,756685010740740136),(851,3547457),(852,9445872513899606876357),(854,3252551),(858,508963388580560913),(859,11275468809),(860,2941257),(862,14942340130748496445506),(863,3318109),(864,14610298737421724516418),(865,1026900988382969956),(866,954843394345042004),(867,864771401797632064),(868,1134987379439861884),(869,1080944183911415920),(871,170428463366175),(873,2810153),(874,3449175),(876,3514711),(878,237501894344766),(880,963850593599782998),(883,1035908187637710950),(888,3514721),(889,1008886589873487968),(891,19931865126),(892,3837215523849904619528),(893,3449191),(894,1153045214161797215),(895,3481959),(899,11474343210751126437896),(900,436900846270316552),(901,810728206269186100),(903,15053047628335000698926),(907,34156213156237184021954608),(908,9445872508950864920789),(911,12081062043),(912,9335106449725394895010),(914,508966136084504593),(915,3121473),(916,1134992872366907445),(917,4169450606599632306256),(943,29058646038),(957,197369317163075),(958,711649014467035166),(975,25703202838),(977,5192923329040936208371049727074460),(990,9445872513900076630220),(998,77380587588826833606058132),(1010,51682885550111),(1021,111225787599528250736910353),(1032,1035926876180766772),(1034,1080990366486618164),(1036,810733703222796349),(1038,9445818456959444779215),(1040,34156139369260885760835601),(1044,25637543998),(1046,609136625549340423124380074134),(1082,175926223011871),(1083,188023401332823),(1084,2892057),(1085,5838725142),(1086,423386198426435592),(1087,3383639),(1088,62129319837763),(1089,1544791853705510950),(1090,463922444504473622),(1091,3383607),(1092,2547993),(1093,18858098710),(1094,4160929812),(1095,46733405364246),(1096,20871651359),(1097,3416445),(1098,3121505),(1099,7564052382712138514580),(1100,20804460582),(1101,20804132905),(1102,18791194644),(1103,210014305050686),(1104,1531279404817883165),(1105,2810137),(1106,154487692648470),(1107,51682885156872),(1108,51682885156881),(1109,23019110462),(1110,116561117970485),(1111,9445872506201884500116),(1112,170430141284383),(1113,11879637126),(1114,3383679),(1115,51682885484566),(1116,5838979103),(1117,8744567407048492089396),(1118,8744711522236567945300),(1119,141304223498304),(1120,141295566454848),(1121,140754468921580),(1122,9297884160865784561694),(1123,34155954825241364089143327),(1124,31434469665959508711882760),(1125,12950091770787864870978),(1126,3579091736498750930966),(1127,3137889),(1128,210562987049040),(1129,959366236432547868),(1130,21542715454),(1131,4058752127208035500054),(1132,3416405),(1133,1049444273005002792),(1134,53332153073734),(1135,2892097),(1136,9076811512392851906710),(1137,125354795245596),(1138,230901804417072),(1139,609131789255712101700819615806),(1140,25636356161),(1141,3137857),(1142,508963387104280624),(1143,2629943),(1144,21542453286),(1145,35738289045542),(1146,21475369008),(1147,3547167),(1148,1153060609606951141),(1150,1153060609002873020),(1151,2150158270771006118241827568320546),(1152,10920927384338228887560),(1153,123709488275604),(1154,1153060609606459549),(1155,1787965338231693316),(1156,1720437186975481918),(1157,28186255408),(1158,1153060609002676412),(1159,495447640419844144),(1160,6308765744),(1161,3383655),(1162,1139532766213980314),(1163,210022760693822),(1165,436900847076171798),(1166,436900846740570134),(1167,138550545711189),(1168,170978420703292),(1169,21475369020),(1170,117661971955765),(1171,972894630655074437),(1172,508942496181854246),(1173,62126769381414),(1174,17181941995),(1175,138555311251631),(1176,25637412929),(1177,4362469414),(1178,20804280358),(1179,8560320698775009263749),(1180,27716493350),(1181,4362567718),(1182,9445872506201884500164),(1183,9076816018191502762162),(1184,188022998622278),(1185,6936696435076882399379),(1186,12101573076292473487368),(1187,8080520668986331078804),(1188,77380329298372757644959878),(1189,22078996488),(1190,23689592840),(1191,1441220604597878813),(1192,210562785665094),(1193,175926222913567),(1194,3449161),(1195,3837359668177857445896),(1196,138553767493696),(1197,3837359668177857462280),(1198,3137847),(1199,6308741158),(1200,1134987379439861861),(1201,5132058759699407531524040141357188),(1202,623994323983129723818510745796),(1203,9335106447525834768546),(1204,436895897662758920),(1205,1535784652907249672),(1206,9224371956382669463709),(1207,9335097462319832735908),(1208,1031443076219043973),(1209,9335106447525364908189),(1210,125357210992693),(1211,2695479),(1212,1157563658807279681),(1213,35738289143830),(1214,1724931989905834064),(1215,2810167),(1216,105565196558400),(1217,6308765734),(1218,9335160511064878760114),(1219,6509871135),(1220,193521630584926),(1221,194068164886588),(1222,3579091739246523301948),(1223,74357498236005667501834374),(1224,193521630584924),(1225,140753059373269),(1226,138553766936629),(1228,9445840978806006530260),(1229,210013230997535),(1230,1108009767241474203),(1231,963862685744357416),(1232,5839044628),(1233,51682885550118),(1234,1441187618913329169),(1235,116560313163828),(1236,16913358949),(1237,14130714927699797540912),(1238,3514697),(1239,8560320698774472663204),(1240,34155733387751284634075144),(1241,1044961022799618212),(1242,68723839123485),(1243,98966516178965),(1244,29058301960),(1245,14647012050793696116740),(1246,9445602263833211363488),(1247,5192920853161189796119410466226348),(1248,47834460635165),(1249,8634103167071704154212),(1250,154485746286640),(1251,153934379532305),(1252,13614165527149926465544),(1253,170434436251686),(1254,9076816018191838306482),(1255,1477236207812902953),(1256,1026919676791791668),(1257,18791718932),(1258,21542109192),(1259,3547447),(1260,972895731307806868),(1261,70730683680981960566825122),(1262,12101573072442370629640),(1263,1477242806694625321),(1264,4362469398),(1265,35736678293512),(1266,34087410778120),(1267,12101573076292473503812),(1269,1441220604597764125),(1270,1589827848435712068),(1271,83017288957960),(1272,117661570228358),(1273,138553766936661),(1274,12101573074642400837702),(1275,210012559908895),(1277,98967321485352),(1278,5704687647),(1279,9445818464106941358256),(1280,125357211164736),(1281,19931496456),(1282,1932101420115869764),(1283,8744567407048491966516),(1284,226506979418206),(1286,3481929),(1287,2695449),(1288,18790645765),(1289,29058850878),(1290,95668787273862),(1291,22078980104),(1292,109413085282471),(1293,8523404687681584226503),(1294,1333122667527872550),(1295,1333127615330197542),(1296,188023401275423),(1297,62870636662092569238446216),(1298,210014305050718),(1299,3137895),(1300,127008962560166),(1301,74357239914028594649227462),(1302,9076811514592278274246),(1303,131957435981998),(1304,34156213174255431560249392),(1305,1544791851490902024),(1306,1612349146718330921),(1307,4612194981816907989030),(1308,15200626083974682902576),(1310,77380144799411771631329440),(1311,77379554463065167451390111),(1312,77380144799408473029337248),(1313,9445746396066469306528),(1314,9076843046387409543207),(1315,75564874335441879278280861),(1316,31435871776160389450563592),(1317,9445872513900143747260),(1318,1080990368634101844),(1319,1612350795985772582),(1320,7010483411371250794591),(1321,9445872508951535780027),(1322,9335065931624144847002),(1323,463918594536030230),(1325,1080943079768596521),(1326,508963939410255913),(1327,1612345848116207654),(1328,508963388580478998),(1329,9298239956233342033961),(1330,8855391997672062066729),(1331,9076870068535266418886),(1332,1544791852162007048),(1333,8855301925678172479529),(1334,9298194926832661831741),(1335,1130533264211607716),(1336,9445872506202756776100),(1337,1135032458745126981),(1338,1612345298226176038),(1339,210013231210558),(1340,9261373529272213880982),(1341,153933574111237),(1342,130568157950968302156636208),(1343,1441214007528095785),(1344,1333122667527872547),(1345,1139531116677685405),(1346,84931208287543697500405808),(1347,7932901679850289528979),(1348,968373436358566035),(1349,31435871632027606571098120),(1350,125358889951299),(1351,1026920227353051177),(1352,1010265461440143033959067549762),(1353,968389929234120836),(1354,53332622934078),(1355,53332421550142),(1356,20804255763),(1357,887303695062114436),(1358,193520556793941),(1359,175930249584699),(1360,140754468438203),(1361,7084274891259944075280),(1362,60479649857628),(1363,1612345848116068393),(1364,210014103674911),(1365,1616847796261388329),(1366,131953542750275),(1367,972894631594729629),(1368,972894631594729605),(1369,122406174359337265258348548),(1370,981897982156210240),(1371,72845455265533977341075596),(1372,13577871053491706593360),(1373,1585329197751697485),(1374,20804255775),(1375,2539551),(1376,3137817),(1377,28412966809698671924559894),(1378,1441212910029774896),(1379,25635987503),(1380,125358687887446),(1381,1333122667058061320),(1382,153937332477957),(1383,180326886932547),(1384,131957436063918),(1385,1333122667058085924),(1386,119687567288490562035482690),(1387,15053002578593220976646),(1388,168797668150216573936684183447023231483908),(1389,9445872479811256221844),(1390,27716730945),(1391,118211795779732),(1392,1477237857751449641),(1393,210030344020047),(1394,122105418783587037975224354),(1395,10920940921525859852293),(1396,10367538570177045381128),(1397,972895723387936791),(1398,72845418376549429549342860),(1399,8892371093253319286929),(1400,981902380337037398),(1401,20804280351),(1402,14610298741271156064322),(1403,972894631594729619),(1404,238048629997628),(1405,27716468758),(1406,21542453270),(1407,9076798002144061571143),(1408,130307430326404),(1409,1265568675265019912),(1410,77380144655278989489987729),(1411,25637544030),(1412,2550390792),(1413,42540427923886377548699149858193768610),(1414,18857844758),(1415,10331149575908942331912),(1417,812187197062890234389511913540),(1418,74357830281905342680260774),(1419,1477290084553752584),(1420,125358554218560),(1421,8634103167071704154309),(1422,20804280342),(1423,27716493334),(1424,170431215050799),(1425,2941239),(1426,14942340134597927993410),(1427,51509735027119074660928942329806602244),(1428,28991930430),(1429,29058646054),(1430,193520556818449),(1432,609136020532996765652402487430),(1433,8486475169633473290374),(1434,9076870068535266394209),(1435,1062977070912282788),(1436,129757876101316),(1437,127008962543725),(1438,9076770979996407218326),(1439,7859128219301800099880),(1440,1724939137402593318),(1441,130857387728993),(1442,22952001623),(1443,56826646987983072070380302455355490308),(1444,118761551708229),(1445,1855540226450571272),(1446,24092983358),(1447,1531279404817883156),(1448,563003285842878486),(1449,22951944262),(1451,1477313184029876291),(1453,122060220833927),(1456,9445872495206566863053),(1458,436895897662857245),(1459,1013431976446140576),(1460,118761551708293),(1461,16912130115),(1462,609139043437913678975786860679),(1464,8707908163813707849909),(1465,153935184896022),(1467,5704802344),(1469,123709354033300),(1471,132506722246871),(1472,1531277205324726301),(1473,188572754436161),(1474,1153045214162190431),(1475,233661858062403),(1477,22951944259),(1478,140753663484120),(1479,23018848278),(1480,1085491220154351824),(1481,9335137992517187010705),(1482,140752992379096),(1483,626455694996267003036461441091),(1485,999917329072144534),(1487,22079529030),(1490,8523368657784919343254),(1491,1153060608667033757),(1493,1153060609606557853),(1494,8744788132365077880980),(1495,238048629997616),(1496,8560329705975069728903),(1498,118761685950597),(1499,14430150789),(1500,9076798002144061571207),(1501,468422194700517384),(1502,1139548159779184797),(1503,468422194700517417),(1504,139104999973052),(1505,9335137996365948010660),(1506,77380587539280640433873044),(1508,77380587588820236334948500),(1509,9445746397715736289437),(1510,77380587588825184338616468),(1511,1139543212782297220),(1513,18790662161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693867,get4 s2693867 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693867 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac2dc81f50c69 0x8544b38a530bee 0x154429585a50b5e 0x183441287a116ae) (w 0x2242e6881b155a 0x1b5c50685d10fc6 0x1104409880f16a6 0x18e18b8063087e)) (q (w 0x1424031829d102d 0x2e2c5474089941a 0x1f8c050c063102e 0x1b5c050410b8b9e) (w 0x1dec08e40898112 0x224290881f0143 0x18c40b83d90a12 0xf6428480a08113))) (q (q (w 0x207a050c063102e 0x2243f180a1021e 0xc5c2268ace8113 0x18c40b83d90a12) (w 0x2243e58529103e 0xc5c1ec88dc8113 0x164a050c063102e 0x1fe42b3810f846e)) (q (w 0x1f8c40f82811686 0x244c38d85d1023a 0x277c54686b1135a 0x205c1ec83170a3a) (w 0x17944078b7700c6 0x28440985d51326 0x17bc4bc40898112 0xa7603180890b0e)))) (q (q (q (w 0x22414e80cb0ff1 0xa764eb86dc8197 0x10ca1b2c2e90c05 0x2cd42df8a8d0c62) (w 0x1bbc40985d50a52 0xd942b38b43141a 0x1fe456786b1116a 0x220440f80a10c1e)) (q (w 0x224065882b07b2 0x1f2a212c063102e 0x206c43f84250216 0x22d41b285671686) (w 0x220440f8acf0d62 0x1fe4031881707b2 0x224065882b0c1e 0x42c06c82788217))) (q (q (w 0xba456786bb13ae 0x205c1ec860f0ff2 0x224065882b00c6 0x2bc1a686388217) (w 0x11d407e842f1772 0x275c32787350c0e 0xba42ea82790d22 0x181a212c3f5087a)) (q (w 0x10cc23a844d91a2 0x10f41fa842501b2 0xa0c3f185d1101e 0x1f2c40d8b430ace) (w 0x207c085851d0a2e 0x1fe417483d91102 0x205c065882b0c1e 0x204c2ea808900c6))))) (q (q (q (q (w 0x1cc04d40898142 0x275c17040a187d6 0x1792065cb8b0db6 0x47440f85d308a2) (w 0x1bfc5c380cb0f96 0x106c08d8b8b0dae 0x18c40b8089104e 0x42e16a88fc8197)) (q (w 0xcda08dc2d516d5 0x16e42de84db172e 0x20ac2a881bf1496 0x2a3c140811b0b92) (w 0x22441385d10fc6 0x264c40789690eba 0x205c18a80cb1026 0xa1a08dc06500c6))) (q (q (w 0xb8604488270c32 0xad457286450185 0x2a7c18383090206 0x208c3ce86a70ca2) (w 0x207a000c0030002 0x1cd408e8603022a 0x18643fc82e90e06 0x6e408d82e1151e)) (q (w 0x209c0658063102e 0x172400040038112 0xba417082610006 0x186430587f91056) (w 0x6e404488270236 0x1bc107400180ca 0xc5c03280010a12 0x60448827062a)))) (q (q (q (w 0x204c4c9860b0225 0x43e585310196 0x203a001c089104e 0x43e58003029e) (w 0x16bc1dc85a68003 0x18e0be84e28007 0x10ba037c57f0b4d 0xfec219408986ae)) (q (w 0x44e30888fc8197 0x227208dc3790941 0x5c362411d8182 0x53e41c8013001a) (w 0x10c421983531525 0x8542c1420f8bae 0x15f412185a685c3 0xdca212c5fd12e6))) (q (q (w 0x23fa228c38d088e 0x1792178c2ef05e2 0x17a431744d38882 0x137410d85f511fa) (w 0x1324514855109fa 0x164629286170ba6 0x7e4317c031032d 0x17d42dc84dd09b6)) (q (w 0x18c6305855111fa 0x2a9231cc2d50eb5 0x14442b5464588be 0xb3c30985fc8ad7) (w 0x1b761fd8a548daf 0x221c391c0eb04f1 0x1cfe23f841e8e5b 0x9ec3aec6910db2)))))) (q (q (q (q (q (w 0x1b645a9477b81d6 0x1a4436c841e8f3b 0x1e523fcc8b101de 0x1cd444f481b8b96) (w 0x27da412c9d71047 0x172c3e148b1916a 0x22c6458869c91bb 0x13ba47dc5c70f61)) (q (w 0x148447d44f989f2 0x1942558aca91f7 0x5cc52f49198a12 0x5c40b98ad292f3) (w 0x27a623a841e932f 0x40a4fbc47f0c01 0x5cc47949f980be 0x282e2a88b3691e7))) (q (q (w 0x28ee34786ff09dd 0x1ec252ac195066d 0x147428d87bf11fa 0x296630682830f22) (w 0x1ed43df8a0b0f61 0x9ac28a851d0a36 0x1424141879114b2 0x1be603286f89417)) (q (w 0x282e0b881731416 0x282e50582810f31 0x282e50582830f21 0x5cc3da85150df1) (w 0x1e44140879902e2 0x3419b4a598506 0x6fc2bd8a8309b6 0x2ec3df87530aa2)))) (q (q (q (w 0x193c56581030a3a 0x1ee434786910cd6 0x282c3d68b430992 0x18d23dcc0650f4a) (w 0x1ee449a4a5f8326 0x264c03289e30ee2 0x1e640b987a9151e 0x1eb414187910502)) (q (w 0x5cc3bd8a591416 0x2b4a3b8ca0b0f5a 0x3ac13d868f0cd6 0xa0c3c8817102e6) (w 0x19ca3bdc7710a12 0xf644d8891915d6 0x49c29587bf00ca 0x1ea42f182810f32))) (q (q (w 0x1e443b885090ef6 0x282c3d681730506 0x1dc60ca896e824f 0x2d0237dc6fb09dd) (w 0x5cc3bdc89f0ad2 0x1e4411b88f28f73 0x49c30587bf0506 0x183c09348f385d2)) (q (w 0x49c4798798824f 0x2dfc49587be824f 0x49c3e1817311f6 0xa043cc82830f22) (w 0xba428987b891e7 0xa0c3c886170f7e 0x24e23dcc2810f32 0x199c56948fb82e6))))) (q (q (q (q (w 0x1ee42f2850911f6 0x5cc21f88f30f6a 0xa0c3c885d502e2 0x1be23dcc2810f32) (w 0xa043cc817102e6 0x1e4428a82830f22 0x257430146f98506 0x159c0b9893505d2)) (q (w 0x6ec37c87b51686 0x1e443cc87b90f5a 0x106c09382830502 0x1be61cc83368377) (w 0x1942b484f91595 0x14bc29087910f6a 0x28923dcc50902e6 0x8dc50f48f388ea))) (q (q (w 0xa0c3c886170f7e 0x1a3c33582810f32 0x6ec3d480eb04f6 0x14544bc48fb82e6) (w 0x1e9426985d30f6a 0x1e4409387c30b92 0x9ec34786ff0506 0x5cc0dd87a901d6)) (q (w 0x14244cb412791f6 0x9ec347866b024e 0x5cc141879101d6 0x2262093c1bb0f52) (w 0x5cc527489982e6 0xa044c1879891f7 0x6ec3d4847f02e6 0x2262093c1270f5a)))) (q (q (q (w 0xcda0ddc0eb0eba 0x6c458a475d8aa6 0x24ae06c84389233 0x27c240dc1271035) (w 0x265e27f895d877e 0x1ed24d8c56713ed 0x26c45a148fb91f6 0xe7410085609363)) (q (w 0x296622e8aba9417 0x2a3609385d10f29 0x2262549c47f0951 0x2bc1318681110e) (w 0x16d42fc84130542 0x183422084d30b62 0x1e94093879502e2 0x5c640d87c3151a))) (q (q (w 0x1eb2552c5cf0f61 0x105a0b8c1710376 0x173c3ca41bb8b76 0x5cc4c14aad824e) (w 0x1c0c4eb88989307 0x1ec429087b512f2 0x5c60b88509155a 0x131a3dac2411445)) (q (w 0xe242384899876e 0x1e5430588dc92f3 0x14ac5524a23824e 0x49c3ca8a231326) (w 0x5c43d48a8d0f4a 0x173c3dc87b09447 0x1efc0b887a91326 0x1ee609387951446))))))) (q (q (q (q (q (q (w 0x1e543dc860f11b9 0x29f418447b9824e 0x1efc30687ad07b2 0x148447d47ad9446) (w 0x1ea44c985cf0f62 0x2a04333891302e2 0x1efc11b81270f2a 0x19bc35187ad1446)) (q (w 0x1efc11b8a810cd6 0x1e6440d87c31446 0x288c3df851d0f72 0x5bc23a8b5a8f5b) (w 0x18dc5b480c71306 0x5cc49d82ad0ea6 0x10f41fa81270f2a 0x5c43d482850f32))) (q (q (w 0x1e920b7c7ad0f22 0x49c3ca816f0ba2 0x16bc1dc8584824f 0xc419b416f8b4e) (w 0x155c1f385ae82e3 0x1d4e167890c82e7 0x1d4a3c8c3f51735 0x174c59a47538c26)) (q (w 0x1e662ea88e08f2b 0x11423d2c5d30ca9 0x149c48c44518a6a 0x1eb628b87fa8f53) (w 0xaea3d8c00f1665 0x14d42a742bb8c1a 0xeb624583ac8a9f 0x1412212c5270849)))) (q (q (q (w 0x28d2280c5010b66 0xfe457b45058a1e 0xaee22082ba8f73 0xeb2318c52b0c61) (w 0xe6c09b43ad879e 0x115422e8372826f 0x49c05b8ab28f7f 0x2b6c2dd8bac8f87)) (q (w 0x33c16a85f90bfa 0x105c0188b008ff7 0x241456d85fd0b76 0x4ea40dc0cf05aa) (w 0x48246ec5fd1416 0x4e409d800902ba 0x24120fdc1fb0336 0x23f450048e18bce))) (q (q (w 0x23f440d87fd0c16 0x2c6247dc2d50c16 0xe642fe490d8a56 0x34413683391233) (w 0x2a3c4008b7b0822 0x260e3ff83f5087a 0x26b425e83cb06d1 0x29d4442870108ea)) (q (w 0x1941a181a501d6 0x3ac43e47018882 0x1424380880108fe 0x24344c183431006) (w 0x1494402860b0a56 0x1c0629887c900ca 0x14042be89671615 0x174c443827b033a))))) (q (q (q (q (w 0x404402833d0c8e 0x1e6c032888510fa 0xaec400847f1012 0x1c044c987ff01d6) (w 0xaee14187c90c16 0x3fc451c8a316a5 0x3ac032890d8686 0x23ec3ad80bb1307)) (q (w 0xaec3fe82830f92 0x2d4c19e85909417 0x3fc323887f1402 0x174c2f2844300ca) (w 0x106c0758a0b100a 0x1ff405d88090f36 0x1f2447d875b0576 0x164630587010506))) (q (q (w 0x138c2dc826b1495 0x1944b4832109b6 0x2dfc4008a8f0aa2 0xa0c3e485910ffe) (w 0x23ec3ad82bb0ffa 0x108215dc60b0e02 0x3f22c8c34301be 0xa2c13b4701914a)) (q (w 0x23ee07580fe914b 0x17f24e1c85d1385 0x107a505c55905a6 0xd0c2104a2381be) (w 0x29d4591827a946b 0x62e0f6818a94eb 0x1d3253ec5c710b9 0x1d3a540c3d907b6)))) (q (q (q (w 0x107a546c73708ce 0x1302552c0ef091a 0xf9c26148999132 0x2ace21d8410955b) (w 0x16342c981f10a9d 0x23464688a249577 0x2b2e1748afd0609 0x2b3e1f483e30019)) (q (w 0x12b2569c5bf082d 0x1792575c4af0712 0x66257bc5d50c16 0x49c3114199824e) (w 0x18b6093862c8c47 0x18aa4ddc1271375 0x49c33c462b824e 0x19ee093867a8cf3))) (q (q (w 0x18a233ac1270ce9 0x49c3384629824e 0x23fe09388fe8ce3 0x75a572c12715c9) (w 0x49c56c41d7824e 0x16093800495b3 0x2c9a483c127120d 0x49c5a34afd824e)) (q (w 0x49e09382f09623 0x20ea178c0c70d35 0xdca58ac83d0c16 0x198c0d64b2395d6) (w 0x1a5436f46638c56 0x1cd24bcc979164f 0xbb44cd8af995f2 0xa409081389337)))))) (q (q (q (q (q (w 0x502014c009005a 0x18ac4dd86790ca6 0x5061ec85928243 0x1bca380c0eb0e01) (w 0x214c00b800d0026 0x2cce3168372965f 0xc1c18582df15c9 0x4e40a4813a966b)) (q (w 0x2d0605c87608293 0x7fc09d4b478182 0x5dc4ed42018402 0x83c1ab843093b7) (w 0x7640f182d896ab 0x6cc1a9850285b3 0x8342bc4b578bae 0x9e447788748af3))) (q (q (w 0xc8c59948ef85ce 0x2d76334872e96b3 0x144c0d286030386 0x14fc2fb4b5f8ad2) (w 0x5c426e4b638a72 0x14e41bd84db16d7 0x14427e437b8a7a 0x14f429d8b6f89fe)) (q (w 0x29d60d28a7496eb 0x9da5bbc5c91071 0x173c4e14b79834a 0x1b3e0d286ce96fb) (w 0x3fa5c3c8b5113d 0x194407f4b898182 0x2d6c1fa80889717 0x151c47f4b978baa)))) (q (q (q (w 0x2e660d281c68a8f 0x2e6e14085cf0fe5 0x21c25b1c60f16c5 0xa045b187f30b96) (w 0x3ac31d4b63861a 0x2e862fd8870973b 0x136a5d1c5d10fe5 0x16925d4c4dd0c5e)) (q (w 0x1e54429861707da 0x95c29e85390a76 0x2d8c0f281df04aa 0x278607589e084ab) (w 0x2eb623f8b830845 0x77c12b852504a9 0x27d20efcb6303ca 0x10fc4f84255867a))) (q (q (w 0x14a40e684fe9767 0x77c29e853b0ba6 0x2ace1fa8ab283bf 0x14fc15082af1741) (w 0xaac33d4ba18a72 0x21fc43b4bc78546 0x2f561418ba297a3 0x171412f80a30c6d)) (q (w 0x3ac42385d507ea 0x14fc3f98ba11596 0x2024111853d03d2 0x2f5441c828316c6) (w 0x211c1fa837a9597 0x2e862e7885c86f7 0xba45eac0651191 0x20241118515034a))))) (q (q (q (q (w 0x2d8c3ed81df10ca 0x292623f8a4883bf 0x23fa0efcacb03bd 0x21f2565c2a70566) (w 0x2e1c3884b6381ca 0x7225ecc14117af 0x11d443b4bdb80ca 0x47e028811e97bb)) (q (w 0x2f7e29e853909b9 0x174c27f8b751429 0x14fc2fa887096eb 0x14ec5ba4be18a72) (w 0x1fca0f2c53d03ca 0x2f8e1408b758b96 0x2dd2391c9210e45 0x2f7a490cbe10506))) (q (q (w 0x28dc5af885d02fa 0x79411b8865034a 0x202417489210fb6 0x169c4368be117c6) (w 0x248629c853b03be 0x24843078be310e1 0x1fce5d087f2946f 0x2e8623f83d911a1)) (q (w 0x3ac174879f0c0d 0x2e844324be188fe 0x21b429e853b0f2a 0x248430688530c16) (w 0xf64468886497c7 0x2e5c23a860b10da 0x1e542f08be3108e 0x14ec490860d10a6)))) (q (q (q (w 0x24a25f1c3810a7a 0xa0c3ed8929834a 0x1e54432860b10da 0x14f429d860d10a6) (w 0x28dc404892105d2 0x20e65f188391746 0x21fc51a49a99352 0x2eb4275895e9747)) (q (w 0x3ac1748be108fe 0x99c2e2837b09d7 0x176451b88090a7e 0x14ec3ca88651242) (w 0x26a442e8bdf0a7a 0xdee41c887116ea 0xba4432823716bd 0x202414181e50fb6))) (q (q (w 0x214c30b886d146e 0x2f7c0be892106f6 0x21c45ba89a910ba 0x5f413141e59072) (w 0x176619c841086f7 0x20e60d280eb14c1 0x27dc39786d510ed 0x1214468487788fe)) (q (w 0x257e1ec8a929243 0xba4075879f11d1 0xd0c4a88a249353 0x7942ef892c92a3) (w 0x29245478286925b 0x14ec2d583cb0a12 0x2e6c0ef85390bbe 0x2194295885d00ca)))))))) (q (q (q (q (q (q (q (w 0x21b429887db0a4a 0xba454549f783ca 0x214c1f6874b046a 0x1945cd880913ee) (w 0x16ac3ed886510ba 0x21b429885250a56 0x14240ef85390a76 0x26420efc1e50bbe)) (q (w 0x20945bc4539929a 0x97c05387b08a77 0x17141fa8b76814f 0x21c443b8847014e) (w 0x14f40f4853f125a 0x15a414085db0bc6 0x2174290886503be 0x235a053c1e51736))) (q (q (w 0x2e5c5bb41e981d6 0x1e2c0f488470932 0x24b4438853b05e6 0x15a40d280a710a6) (w 0x2e6c42e852110ca 0x14241c082850fb6 0x29e0ef81e50bc6 0x794141852f0fe5)) (q (w 0x7942908a7c83d3 0x287a0f2c92d10e2 0xba40d2889f16ba 0x23ac1824381846e) (w 0xe04432453b913e 0x77c0f487db03ca 0xd5a053c0a71012 0x17448341df8096)))) (q (q (q (w 0x7a6483867483cb 0x3f229ec02d032d 0x15cc300453f81ba 0x8c00245ab8906) (w 0x60411681c8800b 0x176e17186028303 0x26ea3a5c06506d5 0xf423c5c6750346)) (q (w 0x1f6e25684af08ae 0x3a606f80e90c59 0x1fce15982330609 0x20262c981f10b19) (w 0x2d12423c8b51449 0x1174258485390fe 0x3ac01c827a90bb 0x197e338865e90cb))) (q (q (w 0xe961d283a906c1 0x19e21d4c65f0359 0x2e9a32fc2eb05c6 0x3344b8486d8c2a) (w 0x21de0ce827c90e3 0x1cfa46bc3d90951 0x1b7c23748eb90fe 0x314056446f8d2a)) (q (w 0x3161648638815b 0x42a01fc03f0389 0x1634435410b8c22 0x56c0b487828c73) (w 0x7140c581c68d2b 0xcac19f8b328317 0x8600e80208dbf 0x622496c2ef0c09))))) (q (q (q (q (w 0x1b7a0c4c18502fe 0xfa36fc323068a 0xdc0e2403f8076 0xde01f8421007a) (w 0xfe0bf82b704c5 0x136a4a6c1a509e5 0x147c26d49718b72 0x3b6076827893ef)) (q (w 0x27da51bc55d032d 0x22ec3fa89f78992 0x7aa524c7ed0fde 0x29c04041eb814e) (w 0xbde05382f68103 0x25ca4dfc0a7137d 0x29c1614973814e 0x259605389648587))) (q (q (w 0x1c8215fc0a7057d 0x29c4b34721814e 0x36053800c92cf 0x4a0fbc0a703ed) (w 0x29c00b4013814e 0x29860538b0a802f 0x93a53ec0a71635 0x29c212424f814e)) (q (w 0x2a2e0538ace884b 0x1c2a053c0a713b5 0x8dc2ca49db801a 0x2a4e00b86c88b2b) (w 0x3400b80130dcd 0x57c0ad8736959f 0x58c3a8415f9546 0x276a34ac6950eca)))) (q (q (q (w 0x1a6a3a8c0170026 0x2a4a4edc00d002e 0x19e2549c00d0026 0x1d5a551c2a30556) (w 0x3043f54b0b856a 0x2d161a284209637 0x1fb25aec0c10fe9 0x1cc2b04b5f8182)) (q (w 0x2dd609d85fb00e2 0x7aa078c0f11689 0x7aa5a2c243049a 0x4ec09a80710222) (w 0x5a43bc411192e6 0x7e42fe4b7782ba 0x276e00989da9737 0xdca2b6c56d0b25))) (q (q (w 0x2a7457580e90746 0xc5c23f80bf095e 0xc5e04f870a81d3 0x2d621d1c2dd02a9) (w 0x2fc316432b8656 0xf842614b59816a 0x28cc20e4bdf8c22 0x15444b84be38686)) (q (w 0x2f9647c852d12e3 0x140a127c24f0621 0x2f9e2948997932e 0x1d925f4ca2f09fd) (w 0x3a420e4beb8176 0x3a636c86f1083e 0x182220ec7331449 0x4543f746098ad2)))))) (q (q (q (q (q (w 0x18d25f6ca250c02 0x15f427f418d831a 0x220e4418b5297df 0x2fc630883ed098d) (w 0x2fce23f8b83083d 0xcfc5a54bf581d6 0x184447c4b4b875a 0x154429684dc97ef)) (q (w 0x2fee2ae81ea97f3 0x1c725f1c47517c5 0x159c27f4bfd8d4e 0x2e2c36d4bff8c06) (w 0x137401786f89717 0x1cc444f402f89be 0xd240d5827e8df3 0x300e2e488569803))) (q (q (w 0x301637980350c55 0x151a603c5cd1099 0x10c5f345458a8a 0xcac4eb8a988a8f) (w 0x3ac51a8c010db6 0x30265fe83089803 0x2ae2605c5cd0fd9 0x30365a18b390ace)) (q (w 0x303e0758bf30fc1 0xe9619f8b9f0749 0x8ec4e2c9c50201 0x193c44e4b9f80c2) (w 0x304607582790d22 0x22da609c22b0611 0xd145194c1581d6 0xcfc5dd4a3381e2)))) (q (q (q (w 0x28ce5198b5906e6 0x302a581cb030201 0xcdc4b24c178506 0x20442b38a669833) (w 0xb441b0858d067a 0x1fd413c868f141a 0x2c0c030873b1726 0x1ddc0ae84c10bba)) (q (w 0x183429780eb1172 0xe341c48b93936e 0x11d422383a508de 0x305c2e487f70fd6) (w 0x101414180bb0002 0xba460880eb116e 0xe9614182850fc2 0x13741c98191066d))) (q (q (w 0x14bc2fa85b909b6 0x2d4c02b8a6888df 0x15045c986df0656 0x57426183cb08de) (w 0x305c00089b7016a 0x22e43bb84870916 0x100c07588b708ea 0x1fac2e487f70c1a)) (q (w 0x284c36846df8506 0xcf43ce48b98816 0x72c13c8a290d22 0x30043f784c909be) (w 0x305c29780010642 0x3ac45b84870916 0xe9436f88b90506 0xa0c14287e105d2))))) (q (q (q (q (w 0xa1407587e117e6 0x29c5f743a58506 0x122e2dc85e903d6 0xe9236fcb8f1469) (w 0x15c07f479d8ba2 0x12c446f830a9173 0x284e5a684ee91bf 0x2cea51ac19d04f5)) (q (w 0x131a534c58d0642 0x27541834b3b87ce 0x2e4e4dc86d0971f 0x219a600c2e7111d) (w 0x2f9a608c5310a52 0x8ec1844be78ba6 0x92c12081ea982f 0x306e17689088497))) (q (q (w 0xb1c4b98b4500dd 0x294c5a28002983b 0xe2968551183a 0x2982529ca2f1685) (w 0x1f0260ec7a912e6 0x6225fcc17517f2 0xb3c5e041898306 0x16044de84fe983f)) (q (w 0x67419e82169843 0x130a10bc4ff09fa 0xe7a611c3bd076a 0x30962c083c3078e) (w 0x309e292852b10b1 0xe5a4aec95d131d 0x110c2f282810a42 0x1294307841b0806)))) (q (q (q (w 0x1fbc0758884872f 0x1f1a442c47f0502 0x17444428c298502 0x107a1cbc79d072e) (w 0x6745144b8b9716 0x12345c54c2b867a 0xc541954c2d81ca 0xcae14087ea862b)) (q (w 0x7ac617c9bd17dd 0x16e42f488dd0402 0xb3c5e0816910da 0xa042f18797136e) (w 0x2372618c0af0c1e 0x14944db82cf02d2 0x183c61885e50502 0x8741884c31815e))) (q (q (w 0x7ac4de84ff042a 0x5a443685e90aba 0x1e5c4db82cf1782 0x30c429084c90502) (w 0xe8c13e49bd8c1e 0x263c0ce804d0092 0x21fc210833d1452 0x11d43238163110e)) (q (w 0x30b45c580ff0eee 0x3ac03285210992 0x26f42e682810fda 0x20e445d886c8093) (w 0xe8e2f787ef136e 0x1fba4dec5cd0502 0x26f414089839306 0x30a42e8832b0092))))))) (q (q (q (q (q (q (w 0xe5e3ce83970ba2 0x136c26e82cd0c5d 0x174c44249bd9496 0x174461485d1072e) (w 0xa0460548858f3a 0x30b614087ee9717 0xcac14083a31305 0xe5c2e98b8b099a)) (q (w 0x174461485d1110a 0x574014432b8f3a 0x17f40fe88dd0336 0x7143698b528053) (w 0x13fc27e819d067a 0x19441c88050b02 0xa426b855b156a 0x17a40be81fd03d6))) (q (q (w 0x241456d85fd0b72 0x1e6c3ce87c91002 0x31405782bb1016 0x1f8405d875b11c2) (w 0x2012014c32b0ba2 0x1ccc4018a251362 0xa423f80e90b9a 0x17443f082bb1016)) (q (w 0x45440240298656 0x1b643998a250c02 0x28a2062c47f083e 0x21fc210833d146a) (w 0x24343238805110e 0x1734401806501fe 0xcac3ce87c90052 0x314401402981d6)))) (q (q (q (w 0xaec40585cd018b 0x22fc19585d10fc2 0x202a014c0eb0052 0x17443f082bb1072) (w 0x1f2401485d3100a 0x216a014c79d0656 0xa043f840e98b9a 0xa601488070ba2)) (q (w 0x129420d84031331 0xcae01485090c1e 0xa43e485190189 0xa0c07582bb1016) (w 0x31619585d10fc2 0x1fac3e380490fdd 0x31414282810ba2 0x12428a89fa8093))) (q (q (w 0x12601482850502 0x18c2062c4cd1401 0x6e428e880b0576 0x1f2414189808657) (w 0x314401832b072f 0x1fba024c0490052 0xb2431740c58ba2 0xb2626d84dd059a)) (q (w 0xcae2e985d11859 0x1fb43fa88bb1379 0x14242f785130ba2 0xcac30785b30b62) (w 0xa144fd82850502 0x12401485cd0502 0xe8e0fc81968657 0x144c14382bb1015))))) (q (q (q (q (w 0x201401483970372 0xa6024832b0ba6 0x137a024c2bb0fc1 0x140a195c4db146e) (w 0x1cd4512404d809a 0x10865f48502872f 0x7da2d9c47f116d 0x3ac2d941f7848a)) (q (w 0x16ce51d827a848b 0x98a127c2f7049d 0x126c1dd462f8d06 0x55e06c81568777) (w 0x7aa341c5570b5d 0x1e542be857b070a 0x15642dc85e70bd2 0x15640f546d38aae))) (q (q (w 0x24160038196910b 0x136c26e891902e1 0x15443058a4b0b72 0x147c59b49818a56) (w 0x266624d84bc9307 0x17d24d8c5e917f5 0x8dc4f049bd8ab6 0x27ee032870893c3)) (q (w 0x1ef2500c00712b9 0x26c42fe47bd872a 0x17d24d8c9730bf2 0xf644fd47bd8f7a) (w 0x28d619b832a93f7 0x2e6c31a4a37800e 0x7e42704a3b8aba 0x2cde5fe830483f3)))) (q (q (q (w 0xf3c1d6856f1471 0x28e6190832a875b 0xa1a5c5c22b1545 0x10025cdc0290602) (w 0x2a6a055c0ab089e 0x10ec5da444f8056 0x5ce30881729537 0x2e5a5dac17b17f1)) (q (w 0x175c4164b97887a 0x29262f78a48905b 0x1512369c5250da5 0x38c60045458a6a) (w 0x2d2e1e78b4a97f3 0x206a5fdc5271839 0x19447d47fb8ff6 0x23ee2e687d49037))) (q (q (w 0x15444c0826b1305 0x3ac445881a9803 0x30a60148c1d85d2 0x21fc07680370629) (w 0x1c7438889d70cde 0x3b40788314806f 0x724333888710fe 0x5f401b859506ba)) (q (w 0xc8426d84df0a82 0x219a01bc2370a3a 0x23ea078c51d0a2a 0x11fc380435d8a42) (w 0x30a4618c7d3185b 0x173460087d49867 0x276a600cc290806 0x130c2ad8c3587c6)))))) (q (q (q (q (q (w 0x30de16a88e10bfa 0x191c514888710ed 0x1d5c4e0889d067a 0x11d439c8161186e) (w 0x173445b8b9f0faa 0x30cc30682e901d6 0x30043ee86890eea 0x268243bcc290052)) (q (w 0x30a443b87d70686 0x17a444248779736 0x25cc442c5f90bfa 0x3a6074879c92e7) (w 0x16ba3cec0610205 0x552237c46f0486 0x13c10e87b50966 0x2f9c51484ff0086))) (q (q (w 0x13242e981b10106 0x14bc074404f82c2 0x3ac36f40e98a12 0x275c2b38b2882ab) (w 0x174c2648279042e 0xba43f681550fde 0x3a407585d10b9a 0x21dc14188770052)) (q (w 0x16942be896681d3 0x65419b83e71232 0x147c264898309b6 0x1aea0aac5510c22) (w 0x18ec3234217975e 0x18ee0d2893a8967 0xa23dac05f1389 0x29d4427487797ea)))) (q (q (q (w 0x182c4c08b8d109a 0x1d7c35d493b8806 0xdc51983d50e96 0x301c29084c9006f) (w 0x20e45a58487109e 0x24ec42a88b70a3a 0x19416a82e901d6 0x21dc4288beb0fa6)) (q (w 0xa45cd84430002 0xf5607484030836 0x7ea3afc0bb0ea9 0x17f456d85e903fa) (w 0x18345de82d511c2 0x7ec05d88e283f7 0x2ec3ab41fb815e 0xf540fd80e89073))) (q (q (w 0x6744f241fb9736 0x263a43bc58109fe 0x21dc009801712c6 0x3ac01482e900ca) (w 0x1c1e383827c90ef 0x11d40b083e30985 0x1a2445b87490f0e 0x6944338acf173e)) (q (w 0xba403280f10e0e 0x238401480eb10ee 0x2ef42d885bb0b72 0x58461b47078c1a) (w 0x22dc39c877508ea 0x1f741748b9f0d12 0x135c4d880eb0e0e 0x5d40be81950ab6))))) (q (q (q (q (w 0x42c16a8adb0bfa 0x295a085c0290c1a 0x121c01b44d7834a 0x1db428e88b71696) (w 0x1da40aa84c90a42 0x3ac3b5806509ae 0x1d7c00084030176 0x42c41c802905d2)) (q (w 0x2e6c1ea80e9015e 0x15c4487403783f6 0x55623a89508217 0x221c32588650201) (w 0xf5634e86a103f7 0xba42ba829d1641 0x135e0608c0e853b 0x1fbc2b8c60b1719))) (q (q (w 0xe9428b850d16ba 0x1c1e01b80e90fe2 0x3a4014830109ad 0x2f4a26bc0e91636) (w 0xfb436d873b0ca2 0x15f419e861f16a6 0x25cc12185dd0f52 0x145c2868b5d0fde)) (q (w 0x1e5c4db8b5f0e0e 0x1fc41d2850901d6 0x30426b860d006e 0x22ec237470781d2) (w 0x133420185ef16ba 0x18344db87971362 0x1ddc027873a88df 0x1fbc3448b9f172a)))) (q (q (q (w 0x26c4174846f0a22 0xe9428480eb0e0e 0x106c06087f10f2e 0x135c3068029006e) (w 0xdc14180e9136e 0xde11681d68053 0x7aa074c4950981 0x17e21d2c9671542)) (q (w 0x173c426446f8b72 0x197c085867889af 0x140a085c2a30556 0x2e2c0854707945e) (w 0x1d7e2e787d48217 0x134a3d4c5cf10bd 0x20ec42a88398c1a 0x11ee19e847a90cb))) (q (q (w 0x30ba313c0c70c4d 0x21e407e487788de 0x238e2be85ac916f 0xc220fbc1f70621) (w 0x197c49dc3071716 0x1b4066813a9343 0x271606984129383 0x191a369c6d30bf1)) (q (w 0x28ce07e88eb91d6 0x295e56883b50a0d 0x20e2458c8b110e9 0x197a53ac5d30a52) (w 0x64449b4ad18466 0xfb44714b1b8992 0x238e308897304a2 0x2c8615282b10cf1))))))))) (q (q (q (q (q (q (q (q (w 0x2b461838ad10615 0x2a8a594c3930671 0x74e4d08ad103a6 0x250a5aec0c70e15) (w 0x29d43fe4943818e 0x191c4438b1d14eb 0x2d7e0758029113a 0x20025c5cbe91451)) (q (w 0x221c43f8b1d0e7e 0x3ac5af889d0c8e 0x98c0f6830a96bf 0x11fc4294b9b8556) (w 0x2d7e1428b5e90a7 0x2d844e14baf850e 0x58c07484c71132 0x11045ca85cf0f0a))) (q (q (w 0xcf45a94bbd8c1e 0x173c4198a2917d3 0x2ebc0148aa5177a 0x221c13d819d10fe) (w 0x2ef644e80eb0c8e 0x14741b380071471 0x13fc19e83bf13e2 0x14843188a2910ca)) (q (w 0x21962e9884d0992 0x173c13d819d0e7e 0x1934443887f141a 0x30c440d80650c8e) (w 0x2d7c01480eb0836 0x2d843a84a39977a 0x58c07484c71132 0x1f9c2208aa50eee)))) (q (q (q (w 0x1faa5dec60f0052 0x191c43f8bbd10a6 0x28e43e38baf1036 0x16e45ff4a3996be) (w 0x2ddc3ad4b5f8b62 0x179c53e841696ef 0x5c18c4baf8b76 0xcd419783850026)) (q (w 0x5c18e8416977b 0xe14009800d14fa 0x2fae2e7876694fb 0x21f25ffc3390375) (w 0x2b621a2c057068a 0xfdc4b64c01879a 0x3ac39f496d8bce 0xce400389488e7f))) (q (q (w 0x154430f8ad3076a 0x25261218bef0aae 0x18342208b950f99 0x6740c2886495a7) (w 0x1f4c28e8a1f0392 0x1b4e36986d690cb 0x2a8c4e089431809 0x1c8c0ac88510542)) (q (w 0x1d140ac8111040a 0x2cc05e80af173e 0x2e43b287af0002 0x1a4436c8aa50f06) (w 0xa1440082e9163a 0x2834432494381d6 0x2c7411b868f0cd6 0x1da432c7d300ca))))) (q (q (q (q (w 0x4ec10082f703ee 0xb3c3d787830d2a 0x16ec20b887b0eca 0x23041678ba70bf2) (w 0x17bc20d88651002 0x1d9407580af0052 0x215451c89430172 0x1de51c80af15a6)) (q (w 0x11fc100c8531411 0x1a545f9880a8d2b 0x402432c28501d6 0x194453487b8c8e) (w 0x3ac34a87dd114f 0x1dc432869588fe 0x2fec0d8894880ef 0x15f429285d3084a))) (q (q (w 0x2eba212c60b12e6 0x17e453085ad076a 0x18c43a982cf048e 0x25cc2be8425050e) (w 0x182c2e987650f5e 0x21962b884410a4a 0xa143cd84250eb5 0x182c16786d29287)) (q (w 0xa1c3188beb0da7 0x1dc4328bf31286 0x3ac51c80b9015e 0x13c5af87bc80ef) (w 0x11d408884c30362 0x59c552841f0efe 0x275c3a086d90e6a 0xba458e8b9f0d22)))) (q (q (q (w 0x14a41428a750152 0x20ec3d380eb0836 0x53a027c0290c1a 0x14844d8855b1842) (w 0x5a446e846f0bce 0xa1c1678c1f10da 0x2bc418860d009e 0x2e43b087a70ba6)) (q (w 0x13e03b80291472 0x15040b288210e81 0xb3c41d85fd11ba 0x110c5ca8833030a) (w 0x129441d841b0a3a 0xa414287cf0c1e 0x2bc0278bf30ffa 0xa403b876101d6))) (q (q (w 0x2f4a027ca390172 0x238c34887410c9e 0x1e9c3fe8287163a 0xb3c0b4887682cb) (w 0x1e9c418897302ca 0x129422141658ec2 0x15c4305852502ca 0xa420d8077009e)) (q (w 0x3ac51c80b90ba6 0x11042b88ad2809f 0x11fc1ec891c80ef 0x6c628e874a82cb) (w 0x1f9c03b81650fd5 0x59607580af0052 0x1e5c3698425050d 0x1fd405780770fd6)))))) (q (q (q (q (q (w 0x13c3f38a3902ca 0x1a5c60041658052 0x1ba425784ad15d6 0x2dc0758853068a) (w 0x1fc42f781650eb2 0x1dc3f5847f0fc6 0x28e405780290fce 0x1cc5ff404f809e)) (q (w 0x59609d89c116ea 0x24a1a2c7c30cbd 0x442212c02b004e 0x1a5c56a411182b2) (w 0x1ce2261caeb095e 0x1f72432c2370476 0x24a436c86514b6 0xbcc3fc407d80fa))) (q (q (w 0xe4c1dc80128127 0x1c3e33d870e8ff3 0x17f42f48559049d 0xfdc209424f8bf2) (w 0x23761fb841090ef 0x1ba2471c4b301f9 0x2f44323491d97a2 0x24e23f80929287)) (q (w 0x271a4a4c15b049d 0x27061ef8239150a 0x105a396c72d10f5 0x34009831d01a6) (w 0x156c5de8385002e 0x2da4580841090f7 0x173c3d94a098bea 0x173c04987849473)))) (q (q (q (w 0x173c42c40938c62 0x1d9c05c8a3294c3 0x93a519c0eb0b9e 0x28cc0ad82cf1472) (w 0x40a049c6310126 0x1774504424f8c5e 0xda22eec5b10b6a 0x179c5de462f9296)) (q (w 0x23e24a5c8f917ca 0x2ce42bd8bbd0bce 0x206a504c5511686 0xaea519c0eb11d6) (w 0x5c0694a398502 0x1c641f38a7d001a 0xb3c18784c71132 0x2a962dd841094eb))) (q (q (w 0x14f6270853d082d 0x7aa390c7211109 0x17a40c68b4500de 0x1be29685510b72) (w 0x29f23f2c48d0fc9 0x221638c88af0aae 0x17621acc3590791 0x1bc4a543c996d2)) (q (w 0x2b4e0d2888294fb 0x2b560d283431105 0x16040da83510a0d 0x2dd604f80d2968b) (w 0x23f431885b916e1 0x2dc6295855111f2 0x155c5cfc5bb0791 0x29d653a85fd0bf2))))) (q (q (q (q (w 0x1ef45d7c30f098d 0x2ebc48c4bd18bf2 0x16ec1e4841116c2 0x2a9253aca7517a2) (w 0x2ebe2fe85f91602 0x12f25e8c26d01a2 0x10641f0832117c6 0x26625f1c441110a)) (q (w 0xf1404a499987c2 0x113c25e816d004e 0x22644cc859f1602 0x2214457841907c2) (w 0x2f7425e48859416 0x283457083cb17bb 0x40c323864d10fe 0xd0c0328be3015e))) (q (q (w 0x11042ee85e5184e 0x2d845cf4ae18faa 0x16c441c4bef8f7a 0x300629588f917ff) (w 0x2f162208bc516f5 0x1aa62f386a911b9 0x17f42fc84d51549 0x2ef443d893c980b)) (q (w 0x24f61c2831c90f7 0x21c42dd89bd0026 0x2ef443d84110c4e 0x17e46028bfe90e3) (w 0x14443eb487b8882 0x5b25ffc0f10fba 0x2fa21e2c3c5012a 0x674323850110fe)))) (q (q (q (w 0x2fa607589e50202 0x2d8a505ca0b0749 0x145456a4b63891a 0xcac1ba8336980b) (w 0x263c10d80070b06 0x14842e98a2909fa 0xb3c4a4432b8992 0x2cd65908b349293)) (q (w 0xf4c60fc4650961 0xb9411283089843 0xb2259acb35184f 0x154447c88fd0b72) (w 0x2a9655285f88593 0x11c21ebc3d7183d 0x16c53d4b27964e 0x307e45a8ae294f7))) (q (q (w 0xac6158822d0615 0x2b4459082e51825 0x14dc31c4c138d7a 0x2a8c56846398a6a) (w 0xf5c6094ad18d7a 0x2dce0758b729853 0x2ce05e80b30c59 0xfbc1ca839309b5)) (q (w 0x7e60fc853c87df 0x2c820aac1550981 0x29f45fb453d8f86 0x29f63088587176a) (w 0x1f0e3e18a110c55 0x742508c4d904e1 0xba43914215842a 0x254440547238542))))))) (q (q (q (q (q (q (w 0x183c617c47f100a 0x1f72618c60b117e 0x1f4c3eb899f12a2 0x1f240498c338836) (w 0x2982049cc310fa6 0x1f1a049c093180a 0x24c61bc7ef180a 0x213c60287d28127)) (q (w 0x19f2049c09317ea 0x2b8211ec23d0c52 0x18443af85150b9e 0x1d7e2ee85e48cfb) (w 0x19f40494ae18882 0x14cc3068ae08cfb 0x19f653080930cfa 0x1d4443f83e717b9))) (q (q (w 0x1ddc08189990c8e 0x1945f18b63015e 0x177441c85330e32 0x204430684410a1e) (w 0x19f43f787ed0f8e 0x3ac5d640938126 0x301451c83430fa6 0x2b4c619450f8126)) (q (w 0x143e1a1850f17fe 0x19f64278bf51471 0x193c19286a51825 0x404581847d08ee) (w 0xf6440280eb0ce6 0x19433e88670502 0x207c04987fb0ed2 0x216428d884f10c6)))) (q (q (q (w 0x219a192c50f0fae 0xc94618860b13c2 0x23fa192c50f0fae 0x221441c450f85c6) (w 0xa045e885dd0f9a 0xc9404987fb0882 0x282a049c3250c1a 0x23ac08043258afa)) (q (w 0x2fa233ec0eb00ca 0x1941748325864a 0x13c5fa87af0fa6 0x204630580930a4a) (w 0x25142ca84cf0391 0x283433583d9046e 0x8043ee44cf85a2 0x204434a459588fe))) (q (q (w 0x1f4c4f088548d2b 0x1f2234ac8110d2a 0x1a5402782810cfa 0xa0402748118126) (w 0x24c34a88111002 0x1dc5e8804e8d2b 0x1a54049860d0882 0x24e5e887cc80ef)) (q (w 0x18e643583d90c71 0x1a561fa843b085d 0x2aca408c57b14cd 0x182c5044885977a) (w 0x8dc2898a3091d7 0x1e2e0cf878a93c3 0x282642b861710e5 0x12fa505c5cb0fbd))))) (q (q (q (q (w 0x14740a04a31892a 0x10d424f83569473 0x14642c74a678866 0x286427e4ad38a86) (w 0x4c408c4a1989fe 0x2960a280a50522 0x1c641f941318bf2 0x21020a2c37906fe)) (q (w 0x167457b8ae18b9a 0xde41bf83f317ee 0x20ba5b1c5e70bea 0x2d8c2ce8af7028a) (w 0x17d41bc837f07e6 0x3ac3174b638bce 0x22f441a850d0686 0x161c2b8874100c2))) (q (q (w 0xde41bf83f3028a 0x2d8c01483cb0bde 0x58425e85e70bea 0x3c1ab41458982) (w 0xa4405281190862 0x162c36e40a58bf2 0x32a08cc5e70982 0xdfc05285d70262)) (q (w 0x1b740a284c10bce 0xfb45b140a58232 0x1c7435388748233 0x210c28885690b1a) (w 0x21240b58b950ffe 0x7fc08c83f30ac2 0x17e42fa82a10a82 0xde41bf80a50f02)))) (q (q (q (w 0x12f41e584c10bce 0x17e208cc029028a 0xa440974131861e 0x179c1fb841308a6) (w 0x1f3c11b88c6825f 0x1ff45ca852f106a 0x167418787bd1076 0x17d426084bd0bca)) (q (w 0x2b0a148c5f90542 0xbcc24680ef0686 0x174c2298835020a 0x1dfc41782910b6a) (w 0x179c05285f9025e 0x29608c81450982 0x1712077c21d05f5 0x17f2082c17902f6))) (q (q (w 0x1fa208cc559059a 0x1d02097c7e70052 0x173c420414580c2 0x10ec54d89c48523) (w 0x22641c242fb87ea 0xbec16781691232 0x1eac3d3843b1566 0x17f21f6c615002a)) (q (w 0x156c2fe4453861e 0x1b7601487a68b17 0x231e5788029029d 0x175c21785bf0a0d) (w 0x2b0e2e8870a938b 0x2d8e1da801306ad 0x5c1c283191565 0xfa4545814f0026)))))) (q (q (q (q (q (w 0xc4e24b831297bb 0x29e25f1c4930149 0x3da53cc5f50b62 0x15bc3034c31800e) (w 0x7407e4c338906 0xd24441401d8202 0xba44bd4c398356 0x2a6400e862c9877)) (q (w 0x1a7435088870c96 0x137c01381d0987b 0x148427e4c3f8322 0x1042620c5d30992) (w 0x149c2454c43977a 0x149e06789028917 0x311618d831d085d 0x1b0a623c6171719))) (q (q (w 0xab44cd4c498b9e 0x313629084de9897 0x2e407e8ba30c8d 0x313e54787d09747) (w 0x31460bb817b0a05 0x1b0a629cb090eed 0x173c3854c558b8e 0x5dc5298a2898af)) (q (w 0x172c3e24a5383c2 0x316e11b869a98b3 0x260a5c5c5211715 0xfa40a14c5d8aa2) (w 0x5dc00889968287 0x232c248499782f6 0x317e1f484be9197 0x31860bd817509b9)))) (q (q (q (w 0xe12631c55b09c1 0x1544270438587f6 0x13ca632c17b02ea 0x2bfa633c1ab068e) (w 0x112c5cb4aff88ea 0x1e9a634c5ed06fe 0x171c3e24c6b8b9a 0x31be2e487c498db)) (q (w 0x31c63e285c90f4d 0x26ca276c50909d9 0x1c724d9c17b02ea 0x19411b810f04e6) (w 0x15ac5138c3284e7 0x1be617486f88ad7 0x111c56882830f2d 0x1bc44c884af071a))) (q (q (w 0x227c39a87330d4e 0x1e8437c82d10b1a 0x9cc3c982e90f76 0x9ce28883d90ad2) (w 0x9ca223cc090281 0x15a4223822b0ad6 0x158a139c51105d2 0x277a2b5c4dd1366)) (q (w 0x40a37cc237042e 0xe144b141e583ca 0x175c1c2c507069a 0x15a423f87b70dc2) (w 0x4400580150ace 0xe124b1c17b02ee 0x5dc008800b002a 0x316c223438582f6))))) (q (q (q (q (w 0x2c13986e695a3 0x1a6a139c011002a 0x141c294833d0df2 0x44005801509fe) (w 0x2b4237cc17b02ee 0x2c00a85090a52 0x28bc6284ad18022 0x1be42b38ad11813)) (q (w 0x11fc37085d504e6 0x4400580150b0e 0x245c37c427383c2 0x242437346f98ba6) (w 0x12bc37488b50df2 0x44005801504e6 0x2e1c34e427387b2 0x5ec60487948df3))) (q (q (w 0x9ca48bc5d303c2 0x2e84373427385d2 0x302619f842295a3 0x1e4a36ec0770db9) (w 0x76c2b54c51850a 0x1e5a0edc17b02ea 0x15ae139879b0502 0x76c2908a250dcd)) (q (w 0x4400580150b0e 0x28a442386e698b7 0x2c00a89df067a 0x255462881770022) (w 0xf6425486e90dda 0x1b9a423c2730f36 0x17f452985410e56 0x2c00a85870c1e)))) (q (q (q (w 0x22d462d4c738022 0x104419089450d62 0x1a6c21e83f500ca 0x76c22f852f0d8a) (w 0xf642c38c730f8a 0x80437082730f36 0x316e00880150016 0x1b1262ccc590ad5)) (q (w 0x6406984610c6e 0x1e6c62d8c59059e 0x2c10086e104e6 0x15ac1308011002a) (w 0x245c3db4201908e 0x211e2c385090a22 0x2c00a8c490402 0x2462100c56b0022))) (q (q (w 0x17b42b5c60f059e 0x18dc19c80d306f2 0x5413081e70822 0xfd4082843d0016) (w 0xde42ec49178baa 0xfd42ea81050bda 0x2c00a847f0dc2 0x316610081e70022)) (q (w 0x316421e847f0f55 0x234c1384c598402 0xdfc2f64c5b8f2e 0x79c2ea8b97020a) (w 0x1b845298c7387ea 0x542c38c5908fe 0x80423a80110016 0x294e2c38a5298b3)))))))) (q (q (q (q (q (q (q (w 0x1a6c27686b913bd 0x264c217852f067a 0x15a42ea843d0c1e 0x1b841fa8a530dce) (w 0x44005801508fe 0x80423a82730f36 0xbbc30144ed98b2 0xa0448b870a94a7)) (q (w 0x54276847f0dc2 0x9cc3cd80110016 0x173436144ed8402 0x440058015122f) (w 0x2aea62cc4ed0f4e 0x1946284c7585a2 0x3fa628c2730f36 0xdac18a8b5901ba))) (q (q (w 0x1944489895518ce 0x163438e87110e2a 0x13842a0855b12c6 0x1eec3d0817b02ea) (w 0x314427687a707b2 0x120c23c8c59108e 0x16dc00c4c778402 0xcdc4a2856b0d66)) (q (w 0x314427687a70642 0x2c42382730f36 0xdaa00cc011002a 0x1c541b989550646) (w 0x1eec3d0858d18ee 0x314427687a707b2 0x15042418479108e 0x804270855b12c6)))) (q (q (q (w 0x6426f85210dce 0x5462c817b02ea 0x1e9c63780110016 0x1874054401989da) (w 0x1b0c1408c568403 0x4400a800b04e7 0x31cc24985ec89db 0x17541fa810503ce)) (q (w 0x16dc5f183ec8b6f 0x1a6c56a86e10502 0x2e543738511050a 0x1ebc30d84030882) (w 0x4400584ed0032 0x4c426043ed802a 0x2c1408ac289db 0xfb43d380150022))) (q (q (w 0x1eee2e98b8a87db 0x5ec0bb85870841 0x273a423c5d303c2 0x1b1c11b8329042e) (w 0x85e008800b002a 0x258e48c8133098d 0x2acc0498bef01a6 0xba410b86c50c6e)) (q (w 0x171c3e2860d070a 0xfb4363833d09ea 0x211c294869b0ba6 0x1ebc21f87bb0d86) (w 0x5dc0bd81e10032 0x4400580150b0e 0x125c34a8c6a842f 0x1eec36181e10b06))))) (q (q (q (q (w 0x44005801503c2 0x5dc0bd85d30a0e 0x1dcc0ae8754870b 0xc2418582e7056a) (w 0x161c10b838485cf 0x31b210bc0190f5e 0xe1600c87af0c1a 0x3ac17386fd083d)) (q (w 0x1c7438886a710fe 0x1eac34d823715a6 0x1b0c1c28567042e 0x78400c87af0f76) (w 0x1b1c2c3817702f6 0x44005801507da 0xb9c294870685cf 0x5dc0bd81e10ba6))) (q (q (w 0x2f9c36e42e78b0e 0x161c3dd82e70f8a 0x7840bd81770022 0x245a0f0c2170f56) (w 0x11044cb87a70a42 0x5400c87af03c2 0x85c2e980110016 0x1b0c36e8c6c83c3)) (q (w 0x78427f85210a52 0x5dc2e982170f56 0x44005801502f6 0xabc15a8c5a82ef) (w 0x5d400881790542 0x121c2a289e082f7 0x254417182eb075a 0x1eac2b4853b0686)))) (q (q (q (w 0x8dc638817b0b6e 0x76c284852f0d36 0x161c3e28c6d0f66 0x1b1c00c87af0f42) (w 0x540bb86e707da 0x21ea0bdc0110016 0x18340498bc504da 0x5543d540938882)) (q (w 0x14bc06989930266 0x5dc3738bc510f6 0x1834008800b002a 0x1ebc0bd80930882) (w 0x2eba0aac5870032 0x2fbc06984c70266 0x55414341db8f9a 0x542c3809303b6))) (q (q (w 0x5ec30683ed0016 0x24e00c87af0882 0x2c0498ac30f4d 0x26aa0aac011002a) (w 0x17f444f85410ad2 0x179428486e705aa 0x10fc30682e90baa 0x24c3d380290dc2)) (q (w 0xa0c34d823702ee 0x643d7817b02aa 0x2c00a83ed0d8e 0x23c418140198022) (w 0x6406a82710542 0x1a6c17481a5046e 0x1b9c04981550506 0x541f686c702ee)))))) (q (q (q (q (q (w 0x5d4008800b02f2 0x24e61189f08033 0x76a06ac03901fd 0x10fc21740ff8876) (w 0x141c37341558baa 0x17243624177833a 0x5ee157897a82f3 0x24e4484856702ed)) (q (w 0x6418d831f121e 0xba4184869d116a 0x11d4105843882ef 0xc24350864b02ee) (w 0x6418e831b046e 0x9e20bbc2e90baa 0xa0c38541e18d1a 0x36421e86c5111e))) (q (q (w 0xc6c23a8439188a 0xba42ea8019063a 0x13f2105c1770d36 0x24242b386e70a52) (w 0x6418d831f0c0e 0xb9e06c81e0842f 0x10d421f8989165d 0x1ccc37885d505ce)) (q (w 0x1a6c10582170e5e 0xe0c2ea82e902ee 0xc741bb837d0636 0x2fc31541778032) (w 0x86c2c1420b816a 0x105210bc50309fa 0x148462442e7887a 0x175418d8303842e)))) (q (q (q (w 0x161c00c837d063e 0xe14140870a870b 0xdf41bb8177156a 0x1b121c2c0190706) (w 0xfb636183ad8b9a 0xdf40bb82811569 0x105600c838306ee 0x22d41c288f30dcd)) (q (w 0x13d62e886c4890f 0x121c6228503887a 0x105438580190baa 0x5dc1428ab4890f) (w 0x641bb838306fa 0xe5e4eb839682ef 0x9ec06c85030869 0x14ee0328b888a07))) (q (q (w 0x311406c843d0d8a 0x1a3618e831b0872 0x140c3468475072d 0x191c0bb869b034a) (w 0x175418e831b090e 0x105438583850dce 0x1e7c30241778032 0x10562e586c8870b)) (q (w 0x231c243c1790d91 0x1a3622084108a07 0x1a5600c8319063a 0x1484361807712c1) (w 0xa0c18d831f131e 0xddc1be817715e2 0x2b442e980190706 0x5dc5788695165e))))) (q (q (q (q (w 0x641c1837706fa 0xddc1be81770a06 0x2b0c281c0190706 0x1b7434a86c48dbb) (w 0x1b9c2e983028d2b 0xc6c18f85871742 0x5dc57885030e16 0xddc1be8695165e)) (q (w 0x2ee2181c0190706 0x124c5dc4503892e 0x40400281028d2b 0x1a843258564800b) (w 0x29fa362c2370616 0x1b7615a85f10e4e 0x104a37ec4411799 0x12ac0e447079792))) (q (q (w 0x1c9e23184b08393 0xd34408475587a6 0x7d40fe816e8ee7 0xc4493416f83b2) (w 0x14ac2a984da83eb 0x1e8624e80ca83fb 0x1ece23e83cd1199 0x15c0d584b30201)) (q (w 0xc401682e68357 0x127c5de402d87ea 0x12ce0ec858285cf 0x175c27e83c3085d) (w 0xefc1e18430908f 0x18960328624911f 0xf602b803d0201 0x28aa026c04d131d)))) (q (q (q (w 0x26a44fc5d7069a 0x76a04dc095029a 0x264c29885290f62 0x53654d82870c1a) (w 0x5340edc61514e9 0x233624980ca829b 0x3132478c3e11721 0x12745de48f38992)) (q (w 0x245e5bc88689213 0x249e6138b250cf1 0x12143c880f30eed 0x1c2c174844d08ea) (w 0x159c3f087e916ae 0x132458d8285009e 0x1fb43e387ef1686 0xf6428b851d0a22))) (q (q (w 0x112c5de49898a12 0x27c051829b0f4a 0x104c21e83f50ba6 0x10f45ab870b06b6) (w 0x26ae58d84c907ea 0x21e625788790ac9 0x21fc5ce8a450845 0x171c3f649e181d6)) (q (w 0xfa41f187509457 0x14165a68504948b 0x2b0e0e381a50fdd 0x1fb4568c5cd0fcd) (w 0x10c444389ca95a7 0x14124e5c33d0cce 0x163a282c56905d2 0xba45a6458f97fa))))))) (q (q (q (q (q (w 0x2d3656e869c95ab 0x9ea0bbcb6902ed 0x1f821cbc1a5072e 0x13c3f7828509d6) (w 0x2e2e3058b709713 0x1dc5d08b918fea 0x2ebe3fb841b025e 0x1fdc5d7804f0fdd)) (q (w 0x2bda5c4c7f71712 0x2da418d4baf8a62 0x1e44217877701e6 0x113423a84851772) (w 0xfd421e85d50f2e 0x2f261ec8b890fd2 0x2ebc3fa84e5102a 0x1fdc5c487e9087a))) (q (q (w 0x2f3614287e105d2 0x1cbc32881e503c1 0x319c5ac86030e6a 0x120c3df851115aa) (w 0x15a4226845d15ea 0xba43f887e307b2 0x1ba20f2cbcd0fce 0x2b561ec84b1170e)) (q (w 0x1d420f2c2e903ca 0x27fe2d689ff07ca 0x1d4403983eb156d 0xe7a039c1590afe) (w 0x1cc2c2849f010a 0xe7e128815913fe 0x1fdc305879712e5 0xa844c08c0a956f)))) (q (q (q (w 0x12c437a86a7060e 0x308e1ed87f70fce 0x1efc3288b590f39 0x2c0c24186bb01ce) (w 0xf6c030895706d6 0xc845f289d086d7 0x16bc1c9875092af 0x1fb445d800317ca)) (q (w 0x308c4ab836b0a1a 0xe7c39d8ab70486 0x1fc43f187971506 0xc045e687e709ca) (w 0x1fd4305853105d2 0x2e243f487f703ca 0x3f402b8ad88007 0x191c1e6801d0202))) (q (q (w 0x2c7c25784ad15d6 0xe7e24280e3011e 0xf6c30f80730e75 0x2e243f48a830796) (w 0x1cc4ff48bb8fee 0x1934506836280e7 0xdac4f2810109d2 0x22ec039873b00c2)) (q (w 0x1e5c4b989570486 0xc06c8a830a62 0x1fd4305839f0eee 0x1f9c54b87f703ca) (w 0x2f341748b890fd2 0x1fd21b5c7e30fe2 0x2f3417481e51846 0x2bb42c2436b86d6))))) (q (q (q (w 0x56403689ff00e6 0x1c2c1b5873b04a2 0x2a0c00180f301ea 0xe7c3bb853109ca) (w 0x1fdc0f287f50c16 0x2e243f487e7152e 0x1f8c3f88bcd05d2 0xf943d18c0a8007)) (q (w 0xfac341406d8fce 0x1cc036875080e7 0xb642c2406d84a2 0x1b41bf85fd0b4e) (w 0x1e72036c4e504a2 0x1b439d83db0c66 0x1d644db8461140e 0x1fd430585310006))) (w 0x1f9c3fb830103ca 0x3979a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,54407897440658211843088436),(2,693271811987972809492684406790),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1335409),(14,18790662149),(16,10920940888539839766533),(18,127006949040225),(20,16979255381),(22,118211795525765),(23,8560320698774942154901),(25,414377899525832712),(27,20605184031034826472979033346835554332),(30,18790801415),(31,11363433064927097757716),(33,9076843046387410083975),(36,1139543209761308724),(38,74357498236005667501834391),(39,139103724535895),(42,18790817799),(49,1062977070777794597),(55,633901773933556344464017268898),(57,77380587593332631518183569),(59,1139536064345866327),(62,62870046294216368882516103),(64,4422080338314117699579800034803847),(67,68009715161149554038136982),(68,609136020754362200886062203014),(69,864777995578507317),(71,23690199102),(72,1080949679992774677),(73,9445746393316548935814),(77,67405289081771194986889352),(78,108312969494662),(80,72845344589573134576918664),(82,9445872500154973249752),(83,1040433780048076967),(84,140753059504344),(85,117661972979867),(86,63475284052849770200481939),(89,1842008535035191302),(98,126455917625429),(101,9076798003793396162710),(106,1261029337617039367),(107,1878051627853185044),(112,3800484181232660586504),(116,9445746396066468855967),(118,170430141284371),(119,131404525985978),(120,131956831232041),(127,42540427909027167736242874597336301700),(130,137455463973027),(133,122105677222671446914342965),(135,111225344864159681416273961),(136,76470978287233507569860753),(137,1139543212245655740),(138,127008961847393),(140,1153060609002578093),(141,1008928925903593630),(142,153937467056181),(143,9076770979996205637767),(144,214020291254243630300654520572190951052600703864324100),(147,32039854985043497655459884),(151,1139528367697461300),(152,1153060609606557857),(155,7564052382712339865754),(159,20804460609),(160,13577312605488242499632),(161,68010268680581848243609745),(162,116557896908809),(164,8228094621026117386380),(165,62870636590030026458628232),(166,626466576952128181862521012374),(167,981901280825409620),(170,1013431976379171014),(171,8191210140077751648279),(175,725166955476254736),(178,5132043909859360477564570795409553),(183,9445818460808271995045),(184,116561924366501),(185,9335137996365679403184),(187,65289927318523849691152497),(188,954843394345042045),(189,562985691710398486),(192,89464348029149190027550728),(196,6287809440369762416709180925820934),(197,6004316231099598000573751083728900),(198,9335097462319832473769),(203,810742502202318980),(204,1751936540138848260),(205,1026915284316102788),(213,6912393223),(214,10847144907794660253702),(216,1477242805553758249),(219,138552692867125),(221,138003005079700),(222,11438242367683734872086),(223,1139543210634682525),(224,495447640419729439),(228,3837138962656104988680),(233,14906410425567597305909),(235,307041168527758110209454997532),(237,76472970819351584565633204),(239,126457663250575),(240,28253339670),(244,32038969451239472898433028),(245,102266259734690),(250,118761551339653),(251,633901771793504325789705044113),(252,4787215711311954991283090314657960),(253,1896242498112765959),(254,1085493419445952708),(256,76171182117839140768383168),(257,53331683164191),(261,1824004582758588422),(263,69823657410009289765077124),(264,125358553669716),(266,72241877799447149084442760),(267,74357793388417197140459718),(286,277330607474187983474303238160),(290,6510272574),(293,837766848812695697),(295,270245117116448776),(298,12101960390808498249808),(303,102266662445202),(306,21542125576),(313,1026926827711545476),(314,292768063861080086),(319,391851654649266198),(324,170975534678024),(326,1878035133500973082),(328,125358687567925),(333,9076770979996205965462),(334,56631157596207),(344,1441187617906696221),(349,1139543209762267200),(351,869298643609600157),(353,851279847053607069),(356,77380587593332633128935592),(360,3481969),(364,864795044384989340),(365,9298023808193663434908),(368,131957436039345),(371,69219231402697325274505375),(376,64381498707634834069553192),(379,869299742987010207),(381,8302003224199252115602),(382,12886466718),(383,37783101322570960462135344),(385,80273342496881),(393,77379554463065167384281233),(394,32039855016569794759639046),(395,6641507992001781465140),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(402,42540427911504256961841028229704957960),(405,626470203951006499779441492136),(406,118211795894468),(411,116561924366468),(412,125358017388676),(413,125358554259588),(418,262463238002884740209965178886),(421,12027736550504854511622),(423,8191327264457945768071),(426,138552693194805),(427,126457663250566),(428,589328980125787105439928926342),(429,14430150852),(430,1049465718045319208),(434,25636487233),(440,1612350795918647366),(441,15053020595190753755202),(443,923326993851793540),(445,1387199398966370324),(446,932334193106534532),(448,62129319714857),(449,986377388634980484),(450,6308741142),(456,126034501605920164077404172),(459,508963389050265622),(463,307041169856067806402475180063),(465,851279296895164548),(466,9445872475962495828130),(467,13209454081026391023695),(468,262474118076930293647676858374),(470,954843394345042021),(473,14130714927699797540944),(477,633893310161393813069164175510),(482,37056449636267300702109819199862964360),(484,1026939476592181452),(488,123314603042287727034376258),(490,176477454909447),(491,1585329197751574557),(502,1026937273072009348),(503,72544109497576526230200526),(504,20804059167),(512,981902380739747986),(515,1080987069898653895),(522,1134987379439861813),(526,235303072489566),(528,74357793388417197140197542),(530,7674732831760427630725),(536,999917878962077846),(539,131956697014313),(547,34156213156237182209867824),(550,495449291633590334),(551,108313439338637),(552,15053034108739421585474),(553,1153060608667033761),(567,140754468757692),(573,1477290092405784584),(579,1135023664128901252),(581,626473529050466815860102471842),(595,117658348077079),(597,19931512840),(601,131957436039341),(602,74357239909522245437104278),(609,119696643127111072944242717),(613,1130525566757953671),(615,1052283189384355031163068555272),(616,1585335794821480477),(617,1153056760108163285),(619,125359358738485),(629,56631359103041),(630,77380587633861181014999233),(634,954843394345041973),(635,125358553333813),(636,1337629569448730662),(637,292766964349321224),(640,1071984270166769830),(641,74357239914028594649227399),(642,508963389520224297),(647,2150158270771006118245676999884844),(659,1013428127954018461),(668,508960090380992520),(669,1261054628465025046),(670,262463238002875734110222065670),(671,18790645779),(674,309519165997544756919495245870),(675,609136625549358436971187585161),(677,13429788193594314358828),(678,154487894032464),(679,307042076661112988414421516332),(682,8892375604550803300525),(687,2548009),(688,1080994217999302828),(689,1135039063399170220),(690,18790817814),(693,1139523418888609949),(694,111225344837137533896097839),(696,139104396042456),(700,13503521126143398363185),(705,131957436039342),(706,131407076245678),(709,1153060608197370044),(711,11843318662559813140528),(712,188023401275411),(714,1080956276055924776),(724,13577312605488242237457),(725,210013633912911),(729,495453140527923222),(731,9298194964773397504163),(748,8412688192243150454916),(749,210014103412795),(750,1153060609405518037),(758,138555311210682),(767,9076770979996204851223),(772,4169432591650762768422),(783,9335137999664684073136),(784,125355600879656),(785,1769950938648330244),(786,1333122671218860068),(787,118761551274131),(788,1751958533056086060),(789,1823994134176776196),(790,1842008532686258180),(791,468418346409443336),(792,1139543212245287080),(794,9335097462319832473764),(795,14430150804),(796,1657456611449176161),(797,56629211398185),(799,3481873),(800,3252501),(801,118761551708181),(802,563010433071169621),(805,3449113),(807,3514649),(808,3547417),(810,9224480049372071608498),(811,3350811),(812,3416349),(813,3547423),(815,1819512527936544812),(816,3252519),(817,252559716987521837668862312452),(818,3350823),(820,3449129),(821,3481897),(823,3547433),(824,1769972931565568044),(825,279805884528897655135197798408),(826,1783483730447679532),(827,14499618272979467206722),(828,1819512527466643500),(829,1842030525603495980),(830,6510272553),(835,3547445),(836,712735),(838,123709354033348),(841,77380587521266241387331744),(842,74357239927539943622721671),(843,193520556793885),(845,756685010740740136),(851,3547457),(852,77380587557302186171629781),(854,3252551),(858,508963388580560913),(859,11275468809),(860,2941257),(862,14942340130748496445506),(863,3318109),(864,14610298737421724516418),(865,1026900988382969956),(866,508942496047636502),(867,864771401797632064),(868,1134987379439861884),(869,1080944183911415920),(871,1396172513494769695),(873,9335137995813775712353),(874,3449175),(875,1139543212715155613),(876,3514711),(878,37783101313557161721536541),(879,56630687809558),(880,963850593599782998),(883,1035908187637710950),(888,3514721),(889,1008886589873487968),(891,19931865126),(892,176479200403518),(893,1896075923242672166),(894,9445872508401511735444),(895,3481959),(896,6308945940),(899,9445872508400907755668),(900,436900846270316552),(901,810728206269186100),(903,277332120402588641210264829996),(907,34156213156237184021954608),(908,9445872508950864920789),(911,12081062043),(912,9445872508949119746210),(913,12684288065),(914,508966136084504593),(915,1585335794821365837),(916,1134992872366907445),(917,4169450606599632306256),(918,47832916738056),(927,22952026199),(933,1477237857751433257),(936,981897982156111924),(937,1139543210634780829),(938,193522435891277),(942,8892398122548000759940),(943,9445872504003666575573),(952,76473118411324069772697733),(953,74357830281905344760963279),(957,508963939410231334),(958,711649014467035166),(965,262463237744544753136515039236),(968,122060220833942),(970,1071984270166999137),(972,1013428127752511638),(974,18790645777),(975,25703202838),(976,9076784491345179041942),(978,1126026915805282482),(980,131956697071669),(982,13577366650332836798481),(984,1035946675980648595),(985,436896997912920086),(986,2398355979150169391121),(988,118761551470739),(989,8855477612803756769446),(990,9445872513900076630225),(991,123314344747336099095494722),(993,14943123743886230568966),(998,77380587588826833606058132),(1005,1010265462141191375150966882370),(1010,5839044639),(1017,11806479219254303899693),(1020,1076480171736342663),(1021,1153060607123431581),(1028,13577312605488242360365),(1032,74357830281905344760897734),(1034,1080990366486618164),(1036,810733703222796349),(1037,153937466695700),(1038,9445818456959444779215),(1040,34156139369260885760835601),(1041,237502095745086),(1042,170981642264638),(1044,25637543998),(1046,70126220933327874010955926),(1052,1139545961226051797),(1059,574474002033400409435856822470),(1065,27716755543),(1070,1585320400853270605),(1074,756683909819277361),(1078,1080956279209861169),(1080,633901773121796015282944852148),(1082,175926223011871),(1083,120411020501140),(1084,436900846270488598),(1085,9445872502354197782716),(1086,423386198426435592),(1087,3383639),(1088,62129319837763),(1089,468430991934406694),(1090,8449622215536330580174),(1091,3383607),(1092,2547993),(1093,18858098710),(1094,4160929812),(1095,1076479072627450006),(1096,20871651359),(1097,3416445),(1098,3121505),(1099,7564052382712138514580),(1100,1153045214162182304),(1101,20804132905),(1102,18791194644),(1103,8523409190731657134287),(1104,1531279404817883165),(1105,18858303558),(1106,170428396429350),(1107,51682885312534),(1108,51682885156881),(1109,23019110462),(1110,116561117970485),(1111,9445872506201884500116),(1112,47833118375967),(1113,11879637126),(1114,3383679),(1115,23689609236),(1116,153933104447495),(1118,8744711522236567945300),(1119,141304223498304),(1120,141295566454848),(1121,140754468921580),(1122,9297884160865784561694),(1123,9335034403677772824780),(1124,31434469665959508711882760),(1125,2150173131189928875084353894891550),(1126,9076811514592278274198),(1127,3137889),(1128,508963389252026448),(1129,959366236432547868),(1130,21542715454),(1131,1585329197751713884),(1132,3416405),(1133,1049444273005002792),(1134,120411020501188),(1135,3579082725450198777904),(1136,1153060607526084765),(1137,2550317076),(1138,230901804417072),(1139,609131789255712101700819615806),(1140,25636356161),(1141,9335137995816192090209),(1142,508963387104280624),(1143,35738154688534),(1144,1085491220154351823),(1145,127008962543780),(1146,21475369008),(1147,3547167),(1148,1153060609606951141),(1149,125355600551976),(1150,1153060609002873020),(1151,262470492037476332793191841836),(1152,10920927384338228887560),(1153,123709488275604),(1154,810742502202318983),(1155,218257487486980),(1156,69219231389185426411004063),(1157,28186255408),(1158,463918591851528200),(1159,495447640419844144),(1160,6308765744),(1161,3383655),(1162,1139532766213980314),(1163,11438116359258178568233),(1164,1153060606586691772),(1165,436900847076171798),(1166,194070715285591),(1167,138550545711189),(1168,508963389251911711),(1169,21475369020),(1170,117661971955765),(1171,53171270007003704406999214110458347561),(1172,508963387104280617),(1173,9076798001593970114583),(1174,25636356155),(1175,138555311251631),(1176,25637412929),(1177,4362469414),(1178,20804280358),(1179,8560320698775009263749),(1180,27716493350),(1181,122113314206249757130080309),(1182,65894242622850078675615876),(1183,9076816018191502762162),(1184,188022998622278),(1185,154488296685655),(1186,12101573076292473487368),(1187,8080520668986331078804),(1188,77380587593311188155621533),(1189,77380587593330982787858601),(1190,13208364209916567142441),(1191,1441220604597878813),(1192,62129319952471),(1193,175926222913567),(1194,3449161),(1195,633901773564346710419019702324),(1196,138553767493696),(1197,3837359668177857462280),(1198,609138741206458775317888958598),(1199,1585329197751697495),(1200,1134987379439861861),(1201,5192923324204753314573764546240661),(1202,76171182117838041390874820),(1203,1139514621721690274),(1204,436895897662758920),(1205,1535784652907249672),(1206,9335052420825128099997),(1207,9335097462319832735908),(1208,9335183037310225391812),(1209,9445872508947844579485),(1210,125357210992693),(1211,2695479),(1212,20605184100368234344513846969725632540),(1213,35738289143830),(1214,1724931989905834064),(1215,2810167),(1216,1139543212245549244),(1217,1085497268072390820),(1218,9335160511064878760114),(1219,6509871135),(1220,76472417214310757950038068),(1221,194068164886588),(1222,3579091739246523301948),(1223,74357498236005667501834374),(1224,193521630584924),(1225,140753059373269),(1226,138553766936629),(1227,1108013067185864867),(1228,9445818456959042052255),(1229,53330676514847),(1230,1108009767241474203),(1231,963862685744357416),(1232,122113314206249757130006572),(1233,51682885550118),(1234,1441187618913329169),(1235,116560313163828),(1236,6308945985),(1237,4706091025564568773228190359691316),(1238,3514697),(1239,8560320698774472663204),(1240,9445872502350774812829),(1241,127558718431395),(1242,68723839123485),(1243,98966516178965),(1244,29058301960),(1245,1787965337157812228),(1246,1153060609606852813),(1247,633901471333153050184327233708),(1248,279807698323500492041081765905),(1249,1026940575633997924),(1250,71939609662750368669941926),(1251,153934379532305),(1252,13614165527149926465544),(1253,89770933433650665040101414),(1254,9076816018191838306482),(1255,1477236207812902953),(1256,1026919676791791668),(1257,18791718932),(1258,21542109192),(1259,3547447),(1260,972895731307806868),(1261,981897982156013608),(1262,12101573072442370629640),(1263,1477242806694625321),(1264,124830667718256849698144343),(1265,35736678293512),(1266,34087410778120),(1267,12101573076292473503812),(1268,188031454339094),(1269,1441220604597764125),(1270,1589827848435712068),(1271,83017288957960),(1272,117661570228358),(1273,138553766936661),(1274,12101573074642400837702),(1275,1085497268072390852),(1276,153934379515921),(1277,508960090515382292),(1278,5704687647),(1280,609138741206458775317888958597),(1281,19931496456),(1282,1932101420115869764),(1283,8744567407048491966516),(1284,1157563651021733984),(1285,138549739823144),(1286,3481929),(1287,2695449),(1288,71637304308265030409142420),(1289,495453140528119846),(1290,95668787273862),(1291,22078980104),(1292,74357719601440902301991080),(1293,8523404687681584226503),(1294,1333122667527872550),(1295,1333127615330197542),(1296,188023401275423),(1297,188022797295635),(1298,210014305050718),(1299,3137895),(1300,127008962560166),(1301,125356406186036),(1302,9076811514592278274246),(1303,131957435981998),(1304,8302021240248908120223),(1305,53332152754196),(1306,5132024103121443089840328007811204),(1307,5132024103121443089840328007811207),(1308,13577312605487772336169),(1309,9445872504003733766317),(1310,77380144799411771631329440),(1311,77379554463065167451390111),(1312,77380144799408473029337248),(1313,9445746396066469306528),(1314,8302016732799110881332),(1315,75564874335441879278280861),(1316,76471790025011701868167220),(1317,9445872513900143747260),(1318,1080990368634101844),(1319,1612350795985772582),(1320,7010483411371250794591),(1321,25636487227),(1322,8449563661043385147557),(1323,609139043400997663483308130470),(1324,1585329197751640141),(1325,1080943079768596521),(1326,508963939410255913),(1327,9335097462319832539309),(1328,126459138850869),(1329,9298239956233342033961),(1330,8855391997672062066729),(1331,609136020532996765649718132870),(1332,911193692829240380157581721669),(1333,8855301925678172479529),(1334,9298194926832661831741),(1335,1130533264211607716),(1336,9445872506202756776100),(1337,1135032458745126981),(1338,633901773084934052332917235892),(1339,210013231210558),(1340,77380587570805837959577750),(1341,153934379589637),(1342,9335137994716412027049),(1343,1441214007528095785),(1344,131951059804241),(1345,1139531116677685405),(1346,84931208287543697500405808),(1347,7932901679850289528979),(1348,968373436358566035),(1349,1013429776952729733),(1350,9297861653862831333392),(1351,1026920227353051177),(1352,1010265461440143033959067549762),(1353,1135026966690889852),(1354,53332622934078),(1355,53332421550142),(1356,20804255763),(1357,123709488275589),(1358,193520556793941),(1359,175930249584699),(1360,140754468438203),(1361,14905446628856040955950),(1362,9445872495206566756540),(1363,1612345848116068393),(1364,210014103674911),(1365,1616847796261388329),(1366,9445818456959444689056),(1367,972894631594729629),(1368,972894631594729605),(1369,123709488275652),(1370,981897982156210240),(1372,13577871053491706593360),(1373,500916249433740747871160036878566971506754),(1374,20804255775),(1375,2539551),(1376,3137817),(1377,732930023132869233405036142600),(1378,1441212910029774896),(1379,25635987503),(1380,125358687887446),(1381,2535563670948496279326200072478766),(1382,153937332477957),(1383,1035947774888738918),(1384,116560312967220),(1385,125358554120244),(1386,508963389252010046),(1387,15053002578593220976646),(1388,20605184100368234123130393486312914948),(1389,9445872479811256221844),(1390,27716730945),(1391,118211795779732),(1392,125358687567957),(1393,210030344020047),(1394,14905446628855839596585),(1395,10920940921525859852293),(1396,10367538570177045381128),(1397,193520556818509),(1398,72845418376549429549342860),(1399,8892371093253319286929),(1400,981902380337037398),(1401,20804280351),(1402,14610298741271156064322),(1403,1139543212446908631),(1404,210560839303228),(1405,27716468758),(1406,6287809451552621418570427530362884),(1407,9076770979996205047879),(1408,130307430326404),(1409,468418346275225608),(1410,77380144655278989489987729),(1411,25637544030),(1412,2550390792),(1413,6198808639032118452264),(1414,18857844758),(1415,10331149575908942331912),(1416,6936846556150277352341345514569732),(1417,812187197062890234389511913540),(1418,1157541660789178452),(1419,1477290084553752584),(1420,125358554218560),(1421,8560329707623531487365),(1422,20804280342),(1423,27716493334),(1424,14905446628856040898589),(1425,1010265461440143036158426333250),(1426,14942340134597927993410),(1427,2515281262251981731506388558430236),(1428,125358352932996),(1429,29058646054),(1430,193520556818449),(1431,1008926177124515936),(1432,609136020532996765652402487430),(1433,262470492037476332790507159556),(1434,14906410421716554948637),(1435,1661864000788856880),(1436,129757876101316),(1437,9445818456959042035872),(1438,9076770979996407218326),(1439,7859128219301800099880),(1440,954848888547090453),(1441,130857387728993),(1442,9076838540037728886919),(1443,116558701961237),(1444,118761551708229),(1445,508963938336628744),(1446,21542715457),(1447,1531279404817883156),(1448,563003285842878486),(1449,22951944262),(1450,549710667369995814319500083332),(1451,8560329705974398263431),(1452,1842018981268070406),(1453,122060220833927),(1454,64381941429492603098791988),(1455,14094443003379419758654),(1456,9445872495206566863053),(1457,1035947775090065607),(1458,436895897662857245),(1459,1013431976446140576),(1460,118761551708293),(1461,71335183677961896250147013),(1462,609139043437913678975786860679),(1463,9076870068535266394247),(1464,1153060609002873000),(1465,153937466794013),(1466,810733704968315012),(1467,8301899612812734611484),(1468,170431215026217),(1469,123709354033300),(1470,1026940575633997877),(1471,132506722246871),(1472,1531277205324726301),(1473,188572754436161),(1474,1153045214162190431),(1475,227056735281214),(1476,810716109157883956),(1477,139104396026024),(1478,140753663484120),(1479,292768064666238984),(1480,9335083924579022667828),(1481,22884286472),(1482,140752992379096),(1483,1035949974516048078),(1484,10920940922625371480072),(1485,11807303351597028188180),(1486,27716673574),(1487,1130528865292820684),(1488,62129319977047),(1489,463918593931976726),(1490,8523368657784919343254),(1491,1153060608667033757),(1492,71335183677961894102401192),(1493,1153060609606557853),(1494,436896997308899350),(1495,1139543211373158569),(1496,8560329705975069728903),(1497,1013429226996031622),(1498,1139536611148849264),(1499,14430150789),(1500,9076798002144061571207),(1501,468422194700517384),(1502,1031444175731146949),(1503,468422194700517417),(1504,139104999973052),(1505,9335137996365948010660),(1506,9445872502354197782676),(1507,15089914069593136472110),(1508,527416862972756152937399959604),(1509,9445746397715736289437),(1511,1139543212782297220),(1512,77380587534777040806256789),(1513,18790662161),(1514,3837215535395447840806),(1515,202867479470142),(1516,34156213156240482892234800),(1517,1333122667527872548),(1518,68010121102127861117100116),(1519,9335137992517187395744),(1520,60479649800257),(1521,9445872500154771898583),(1523,8523413693228685508742),(1524,8781695141198728511496),(1525,125354794983452),(1526,115460865192692907003068468),(1527,77380587588826833606058193),(1528,9335137992516784357521),(1529,53332152950806),(1530,6510272577),(1531,1139548160853319905),(1532,46733606690847),(1533,5192923330552536308333194450845853),(1534,3023169),(1535,131956831748201),(1536,9445872508951536083157),(1537,138553498271829),(1538,6912925737),(1539,125359358738517),(1540,1540282755446333462),(1541,125356405858356),(1542,911193692829614180575921053776),(1543,864790091011907636),(1544,128104446951526),(1545,6490650879657268016648745269075997),(1546,6308945982),(1547,1441214007528112145),(1548,623994323909329235074583462020),(1549,14093821435703147896863),(1550,47833118220308),(1551,227072774250575),(1552,193520556679197),(1554,72241841050086833722220694),(1555,175926222905385),(1556,58492522465415955934092620724578033693),(1557,127008961519655),(1558,6510272532),(1559,8855473088854506528832),(1560,86871553228933),(1561,1720437186572705854),(1562,68010121075103512023670824),(1563,1035926881616715828),(1564,57181517570055),(1565,4362567702),(1566,15090882344062843797510),(1567,70126147164344535259332741),(1568,130857387729094),(1569,8449590689239293116622),(1570,609133602681357510002217107588),(1571,132506655138008),(1573,436884901539864605),(1575,8412679167448890220630),(1577,810734797835255816),(1578,1026900988382969981),(1582,1139543212379906212),(1583,8302034751047588905105),(1584,129757943210147),(1585,9335083949870273822884),(1586,1139543212245418147),(1588,9298289543114351354042),(1594,578500629091714717540809447373010123718722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693867 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe00182850fc1 0x1a7445a8b5f0be9 0xb5c1638307014e 0x1b629485fd0542) (w 0x2d0c28082550fd9 0x20a40f2c7e707b2 0x1a7435088b512aa 0x7fc1638307014e)) (q (w 0x264c174806d0542 0x1f845c487e90a52 0x1fdc00187ef050a 0x2d7c28b83b284ab) (w 0x1d442ad85f90fda 0xb5e2a085670b02 0x15821b5c46f0f29 0x28bc2c18a2906ea))) (q (q (w 0xb5e3fa87f705ae 0xdac16b8aa1014d 0xe7c3bb8a8307b2 0x1f8c3f887e7152e) (w 0x14a44c982e900da 0xa143f08b890fd2 0x9543fb80030fde 0x157460542558fea)) (q (w 0xba43f3806d04aa 0x14a44c982850fc2 0x1fa400187ef0fee 0x39c18a406d9712) (w 0x2a6407e8b811866 0x275c32888d9116a 0x264437a86eb0dd2 0x1b43ac89b708c2)))) (q (q (q (w 0x264c3f382e9152e 0xa143f085290fe2 0x2e243f480030fde 0xd7c606406d8fea) (w 0x2e0419089d104ab 0x194446c82d10206 0x264437a86eb0dde 0xc3f789b708c2)) (q (w 0x30a216bc75907b2 0x1a9c45a86ef14ee 0xd8435d86b1141a 0xd6c19088e7067a) (w 0x26241748bc90ade 0xb5c3f3843d07ea 0x1f842ea87f10fc6 0x2e243f487f7050a))) (q (q (w 0xb5e3fa875907b2 0x12c452c8c3315b1 0x193c378873501fa 0x1a444eb805700ba) (w 0x2a5c1ec827d13ca 0x296457a435f85d2 0x8ac0eb4361895e 0xc2418388a50466)) (q (w 0xd8a1b5c6a713ae 0x241c18a834b00ba 0x1cd41b08c330d5a 0x3741b586bb0dea) (w 0x1fc43f1835f01ce 0xd7e1748a9707b2 0x592036c5e100d9 0x83c0ac87e71356))))) (q (q (q (q (w 0x3643bb80af017e 0x17400e8abd0206 0x8ac15086630036 0xc1c54c803d0e76) (w 0x19441b58c170612 0x1f8c3cb86a713ae 0x48c3fa81b90fe2 0x14a45c487e905ae)) (q (w 0xa143f0806d05d2 0x5963fb80030fde 0xfd43138b5b02ed 0x3d40798c4482ef) (w 0x159c0f24361841e 0x1f9c1af8365033a 0x1cd4257847502ee 0x1b40b286bb0dea))) (q (q (w 0x1f8429482d70246 0x1fa400187ef050a 0x1b63fa83d91712 0x59657780730ea1) (w 0xf6c4ab8b1717f5 0x5de35d879700c2 0x22920b2c25102c9 0x75c05f80e70cc6)) (q (w 0x1e7408082310452 0x194418483071532 0x1840bb86a713ae 0x48c54181650e76) (w 0x6e43fb87f10fc6 0xc8452441658fde 0x5de2308b811142 0x12b45638b251641)))) (q (q (q (w 0x1bac18483071842 0x1b3446c86a7116a 0x1d6423081770da2 0x2a5c1cf877702ca) (w 0x182c4c987e705d2 0x14a43f0806d0b0e 0x1f8c00187ef050a 0x1fa42ea87f70fe2)) (q (w 0x2e4c0bb40039712 0xc3e380650fee 0x1f1c0328b9280db 0x19ac31241658006) (w 0x138c081817d0c9a 0x2e0419089d10a56 0x1b428a8a0702ca 0xc3e380650b0e))) (q (q (w 0x1fd2036c759136e 0x26dc230806d0a72 0x1d6400187c700ca 0x36419e862e80db) (w 0x10f42ea8791085e 0x17fc4ad416587ea 0xf640b2847510f2 0xfd403287f50a3a)) (q (w 0x175400187c7087a 0x34a0b2cb890fd2 0xd5c2098177800e 0x175421a829b0f62) (w 0x1fa20f2c3f5087a 0x104a114cb89176e 0x15c40f2822916ea 0x1f9c21e83f502ca)))))) (q (q (q (q (q (w 0x2e243f487f700da 0x20541ec810e80db 0x7963f785150fea 0x302c0b2c1650fcd) (w 0x147438b85671686 0x1fd41ec80030f8e 0xc3e387f5046e 0x101401e80048453)) (q (w 0x1943a58103143a 0x8dc1ec851d0fc6 0x1c7433786510f8e 0x43c002c71512aa) (w 0xf6428e806d0246 0xd2a118c0030f8e 0x14744fa894500b2 0x2b14257405987b2))) (q (q (w 0x1aec50686a70dde 0x19dc355805885af 0x1f8c22a845d13a2 0xb5c0b287ed0fe2) (w 0x8c42b3856f1686 0xf642728b890452 0xc3e387f5046e 0x1e5c2be897280b3)) (q (w 0x15c421e8ad282cb 0x1fdc5c487e900b2 0x16430581651686 0x1b202cc7f700da) (w 0x1fdc02c87e10da6 0x2da45808ba682cb 0x183c21e83f50822 0x8c63f08ad10453)))) (q (q (q (w 0x2e243f4806d00b2 0x2d0c16bc7ed0fee 0x2ea438d8ab88697 0x28bc4ee81d9135a) (w 0x14844c9832b067a 0xd2c2b382d70992 0x5943fa851d07b2 0x1643f0860f00ca)) (q (w 0x2e243f480030f8e 0x88c5cc40598fee 0x69437d41658622 0xb7416bc6030e5e) (w 0x19bc38e8a388657 0xcac18881650446 0xf64490877702b6 0x14544c087f5102a))) (q (q (w 0x1b416780590fde 0x1f1c3fb860f00ca 0x13545d341658006 0x10f41fa84111326) (w 0x1fa43fb860f02ca 0x1c5a0b2c06d1712 0x8dc2b481e5000a 0x1fbc28a858707b2)) (q (w 0x48c0018b910f8e 0x1f8402c87f700da 0xc143400582ca 0x2aac27840038602) (w 0xc11840598a2a 0x1fa403680050fda 0x314a001c7f71712 0xa1a002c28702c6))))) (q (q (q (q (w 0x17343f3844114ea 0xc3f5860d0372 0x2dd2036c4cd0fee 0x53437e80ff018e) (w 0x3fe21f860d1536 0x1fdc21f8baf15a2 0x1f1c26680030fd6 0x2e144a8414d80da)) (q (w 0x20e429887f517de 0x1fa409784410bba 0x133403687c7029a 0xc3f587f70c1a) (w 0x1f8411d86b480db 0x1304522830f0e76 0x254423a80a5097a 0x1104600887b0fea))) (q (q (w 0x1fdc30687e9025e 0x1b43f680030fd6 0x2d9c24c8c52825f 0x1f1c03281a5000a) (w 0x18342ea85e50a5e 0x1fb4097843f0fee 0x1600187eb00da 0xa1a0a6c91309dd)) (q (w 0x10fc2f2852f000a 0x1b43f6812f0baa 0x1fdc00187eb0c1a 0x2e5407f8ad2800b) (w 0x13c3f4843f0ae2 0x1fac30680050fde 0x2912001c7f70006 0x1626084c70926)))) (q (q (q (w 0xa036ca2b0005 0x14bc143412f8b8e 0x5962ea806d0bca 0x171c2f2852b0fd9) (w 0x2b0a0f2c5d50006 0x1c743f6866f172a 0x8c600185930b8e 0x8e439d816b0009)) (q (w 0x1474032861b0462 0x13140b5873a800b 0x28aa118c3cb07ba 0x1440a832b972a) (w 0x8c414287c70006 0x2c0a002c7f50c36 0xbcc3bb423187ba 0x1423a84990c12))) (q (q (w 0x144c2c3843f034a 0x1fd2002c7c70fde 0x186c142800503ca 0x30dc3f44005887e) (w 0x1612002c285000a 0x1fb20f2c5a5048e 0x22d41a5c5c717da 0xc4af835f8dd2)) (q (w 0x277c35c84f286d7 0xd7c001439f8a2a 0x271c1ef854c86bf 0x2ae055899c87bf) (w 0xc36c87330695 0x8c588434b88fe 0x115c3a5881b0696 0x2d2c32386b108c6))))))) (q (q (q (q (q (q (w 0x214c1b583d90a3a 0x1fc43f186190fea 0x1f1c032847f0006 0x30143f7832b050a) (w 0x8e14287c70006 0xd2e30c852b0bc9 0x16ba1b5c5c90005 0xd7c46b41e583ca)) (q (w 0x4bc3f6834b0fea 0xd7e01187e90baa 0x2ef419e80590fd9 0x127c07a849d086a) (w 0xfd40d289870eee 0x28a451544058642 0x2d6c20287ef06a6 0x2da4063870b023e))) (q (q (w 0x1d641fa86370822 0xc22f84670fce 0xcd447944058baa 0x269c016812f0fda) (w 0x12143bb847506c2 0x10141af87970baa 0xa143e380230fd2 0x1e443f3402d8006)) (q (w 0xc2d985c901b2 0xd2c3fa88150a26 0x1fbc0d2812f0fda 0x10141af8475005a) (w 0x1f1c01187e90baa 0x15f44df4023850a 0x1fa2016c2bf0596 0x1f1c011843d0cfa)))) (q (q (q (w 0x8e00189a7050a 0x310427f80510125 0x24e2e985210992 0x13f427f80511165) (w 0x1f9c220832a825f 0x1430d800306d6 0x1712002c0230fd6 0x27c05184330896)) (q (w 0x13242eb83f50826 0x28e2eb87728047 0x12c2165c55313ed 0x2da418b432b916e) (w 0x310c46686950826 0x10ec2eb83f5113e 0x17402b89ba862f 0x10f41fa842e86bf))) (q (q (w 0x124c5cb44058baa 0x127c3a8444b86fe 0x12142574463893a 0x46e1ba811a88df) (w 0x28a262c6130e41 0xf3425440a38a3e 0x148c5ab44e38906 0xbcc22644e98992)) (q (w 0x13ce1a98ba489e3 0x153619e847512b5 0x5922b0c4350866 0xc5c5154165800a) (w 0x17bc0b280050c3a 0x1e7c1b243178006 0x1f843c880d905d2 0xc5e18b8815000a))))) (q (q (q (q (w 0x124c24b8c431455 0x141fa861d062e 0xc5e0b280030bde 0xc6a2b7c0cd16b9) (w 0x10145ad8791013e 0x12b456e86e8813f 0x169600287e10b0b 0x16be17484851529)) (q (w 0x7bc06d805d0241 0x254c43a80fd0206 0x1a9c328865b153e 0x18142b78735006a) (w 0x119c22b82ed0eb2 0x11d423185a50eee 0x104404f80af065e 0x1f8c0368b690c6e))) (q (q (w 0xc1fa87970fe2 0x59418b86170fd6 0xce2036c0050fc2 0x45c54340db8236) (w 0x4860078176822f 0x1b20b2caf50985 0x27c31b406d887a 0x5de1fa843d16d2)) (q (w 0x160a18bc167097d 0x145c2d44457843a 0x1324291818c88c7 0xac1cd8336831b) (w 0x15be05c87628a2f 0x152e31487050a95 0x11b22d2c2811019 0x24fa1b7c47306de)))) (q (q (q (w 0x9bc01743ff87fe 0x1ff415a8760805f 0x13740ff827088db 0x31743e041ff8326) (w 0xc62239c1750032 0x1b2a26fc4df126e 0x137c0ca85dd8606 0x17fe00c87c089bf)) (q (w 0x318a302c3fb1309 0x18a60ca800d0666 0x1d32319c26514fd 0x196e3ee880b134a) (w 0x160a331c0651605 0xa8453f467783c6 0x99613289528d07 0x1aae3e780290fa1))) (q (q (w 0x71c356ca5b14d5 0x2ef426d46b180ca 0x1ae62e5884a8d6b 0x2ce235dc5c910e5) (w 0x17b21cec39d0736 0xc4a365ca2f03c6 0x35413e416b82d6 0x190448389bb0186)) (q (w 0x356075827e8187 0x17fa00cc0191769 0x148c58d427f98ca 0x45e12e81168a47) (w 0x21ea320c60d1789 0x147c40846cd8c1a 0x1a561fd86948da3 0x1ba369c60d0df9)))))) (q (q (q (q (q (w 0x184c4a440198032 0x1bee1f18bdc80df 0x211a245c5b10915 0x175c1b046fd869a) (w 0x152e29a854a86c3 0xb222ebc5370e1d 0x13243dd42c98c26 0xcfe19f87b28e0b)) (q (w 0x1ed2312c5150c49 0x3ac471470b846a 0xe261c489788e1f 0x8c2276c61509d9) (w 0x39c0d5423180c2 0x133e28d84ce8357 0x177238bc0c10fed 0x76416d471b801a))) (q (q (w 0x13c624284f085b7 0x1c861f383e11385 0x1d4642080291065 0x40c08080e716b1) (w 0x2bd41b9835f0eb3 0xf4c42e47738906 0x241c56c80fc8f2f 0xdcc3ac805d00ae)) (q (w 0x117422a845f0d82 0x18b45ac853e8f3b 0x15e3ac805d00ae 0x9e229fc5cb10d1) (w 0x29bc525428b8516 0x213a316c6130aa2 0xd443684759980a 0x174c26481fd0026)))) (q (q (q (w 0x1e7e30885fc8da3 0x1e8e1748af906c9 0x13023d9c52b16fd 0xfa456747b58932) (w 0x131c52186fa8f77 0x183452146fb82ce 0x1f060b380291086 0x131a3ddc3e30f75)) (q (w 0x59c3e087bb0c1a 0x1f060148843087e 0x1f1e1f18497097d 0x92c03381af03a1) (w 0x17d4163828709b2 0x1b344d886a91756 0x3342f388dd0706 0x189c38387bb17de))) (q (q (w 0x110426387fb17e2 0x59c3e088350c1a 0xa84458424b8f6e 0x2eac2fc8787100a) (w 0x130456785e7092a 0x20d430684411132 0x1b32163c8430052 0xf845f786d30266)) (q (w 0xb1c25b80a5159e 0x20d4220860d16c2 0x2982052c8430052 0x1fec3f781330d9a) (w 0x110430680a5098e 0x2964218029106a 0x161c03b8c1109a5 0x104c36986410b6a))))) (q (q (q (q (w 0x20d43068441014a 0x258a052c8430052 0x18dc24b8acf16c2 0x2f8c3db8ab302ee) (w 0xb1e052843f0c1a 0x8ec23a88d512a5 0x155c1ca8867097a 0x5521cac2ed0c1a)) (q (w 0x2b3c24b84bd16c6 0x20d416a80c482ab 0x10fc0aa40c5858e 0x20141ca878682ab) (w 0x554349816902ba 0x3145e085fd0b76 0x1d24306843f17c6 0x222052c0a50496))) (q (q (w 0x16ec2d883750996 0xbb446a88748113 0x212c24c878e818b 0x27a20aac13f157e) (w 0x55407586910db2 0x1044197899482ab 0x20f2125c43f07ea 0x1e3c549824b17f2)) (q (w 0x92e24c8493092e 0x298c43481a5143d 0x21843d98b9510e6 0x1e3a163c43f030a) (w 0xba436f42d58f32 0x92c3e28176872b 0xa1440682830fee 0xa0c3fb83550fbe)))) (q (q (q (w 0x8ec47a424b8fbe 0xfdc32180fc87c3 0x12fc1f483e31526 0x1ca441e81670882) (w 0xa14406897b023a 0x212c07582830fee 0xf843a787df0496 0x1a4432788870d3a)) (q (w 0x92c4258155027e 0x1f7c142880d05d2 0x1dbc5e5878e823b 0x1a4436c8ba31442) (w 0x2a44348155027e 0xa14406883d0882 0x212c07582830fee 0x14c42528a090496))) (q (q (w 0x17443ef811d10e6 0x4763ef82830fee 0xba407580650e59 0x1e2a125c11d02ab) (w 0x8dc28c8ae70302 0x36407182d48303 0xc2434e8b1f05ab 0x8dc125884b07ea)) (q (w 0x2a4a24ac2e9023a 0x2e3459d8a410896 0x1294504844110e6 0x12dc125884a896f) (w 0x12e40bb44b7892a 0x1a443278b0e8973 0x2e3443481a504fa 0xb5425c849510e6)))))))) (q (q (q (q (q (q (q (w 0xba4125884b07ea 0x19425b84410f8a 0x13461242d5823a 0x12644f78430892b) (w 0x1644f1833d0f1e 0x21a44308a73034a 0x4740328b8d0f66 0x92c42582e9087e)) (q (w 0x282443982d5107a 0x27cc41e4059894a 0x65414342d585aa 0x1dea25bc36111e6) (w 0xc8425b8869034a 0x1264218833d06ce 0x1f1406c80e30f1e 0x10fc03283010372))) (q (q (w 0x47402c851d05d2 0xb54125884b135a 0x287c2af827c8973 0x12dc23d8a288997) (w 0x132c0ce81a510d2 0x12e4132878f0932 0x16411b851d05aa 0xc040dc87c5135a)) (q (w 0x212c174843f00ca 0x23d202cc11d0496 0x10fc6238873046e 0x92c42580590d4a) (w 0x1643488917023a 0x1ed202cc11d05d2 0x1294071878f118a 0x112c1fa8c428497)))) (q (q (q (w 0xb1c430883d02d6 0x193c31289010a76 0x9ec34786910cd6 0x10fc14087f70496) (w 0x20340328c051096 0x139425280591182 0xa08ec11d034a 0xb1e2e7824b8502)) (q (w 0x23044068b9510c2 0x47443484a500b2 0x20f42e8824a823b 0x164406811d0882) (w 0x476042842480b3 0x16fc2da8521131d 0x194437a8c1e8497 0x2fd442b42d58c8e))) (q (q (w 0x247c2d2842580b2 0xdd40038c188897 0x12de2648217131e 0xe5a25cc9f1131d) (w 0x21a21cbc0eb08fe 0x2d6456b455f9742 0x190e2e4844a8b4b 0x11dc1b983d10e4d)) (q (w 0x27aa1e8c7db08fa 0x6e414346df8476 0x146074727800a 0xa9e153897a8e5b) (w 0x1dee3788c3d07a1 0xc2413a86a5034e 0x1a920d3c0eb0456 0x30a3bdc0eb0ef6))))) (q (q (q (q (w 0x1944076801d0b92 0xad41e886f513ae 0x1fcc18386750cf6 0x1f840d380eb054e) (w 0x1fc43f18003000a 0x1a840fd877a8187 0x1f8c3f880c30d3a 0xf52061c0eb0006)) (q (w 0xec06a41fb81d6 0x222c07581010072 0x25fc076403981d6 0x19844dd81ad0b22) (w 0x1a74184822b0cea 0x7415387e315f6 0x1c9c3f880391116 0x143f082b301d6))) (q (q (w 0xfdc522403b8006 0x11d42208413097e 0x26ec1058a230fce 0x19d433c86d902ce) (w 0x8ec11586910e76 0xacc01d827504fa 0x7415387e31032 0xe444580fd015e)) (q (w 0xc06187eb0fe2 0x25ec00287e101d6 0x7607580050fc2 0x23ca01cc3310831) (w 0x6740be8a2908f6 0x255433481c717b6 0xdac3f3403b80ca 0x1417487e08187)))) (q (q (q (w 0x206461d401d803a 0x11d43bb84c102ba 0x110407589a90d12 0x185c00287e10006) (w 0x16061801d0fea 0x269a00ec15d098d 0xc00287e900da 0x1603680c28007)) (q (w 0x1b61fa809f0825 0x1fa4001872d0fd5 0x119c46f4003800a 0xec38a4005856a) (w 0x2d0c2b3810f0187 0x35628e823707b2 0x12ba076c05706e5 0x2a643b94331879a))) (q (q (w 0x175c1028a1886d7 0x11ee07388b887ab 0xa7a0efc3c103bd 0x1724417429f8bd6) (w 0x1646570882e8783 0xb5a0ddc1bb1755 0x173c00142d785d2 0x1a5428180128bd7)) (q (w 0x132428f85548cc3 0x19d621d8a428a3f 0xa3238acb0d0ac9 0x1c543c7428d85de) (w 0x120624088788e2b 0x270a393c6110979 0xa396c49f093a 0x262c4c8473b8ba2)))))) (q (q (q (q (q (w 0x1e2e2e888328eef 0x17c4075838f1195 0x224c32c8c3b025a 0x1a7445a88e90d3e) (w 0xe3e17482b5060e 0x195c07582a70219 0xe3c23583731196 0x22d454c88e90892)) (q (w 0xad4183869d110e 0xa4321410d85d2 0x11262e58872871f 0x20ea235c5c710bd) (w 0x112c41e4657871e 0xa0400147999096 0x1f062e8883a8f77 0x1f6e06680c70bb9))) (q (q (w 0xb23f0c5cb0f75 0x264c3e8402d861a 0x1f8e2e887ba861b 0x20c23f3c5c90f31) (w 0x172c02c47e98ba2 0x1fb64488abe8fd7 0x1fbe3238887157d 0x20c23f8c5c90f9d)) (q (w 0x1fc43ef47f38b92 0x1fde2e589948feb 0x2d02408c5c91075 0xa40ac003136e) (w 0x119c3b048198b96 0xcbc2b1482988be 0x148426488f309ba 0x20661418818908f)))) (q (q (q (w 0x286242ec197108d 0x21ee2b181d90b06 0x23e2061c0c30281 0x16b2245c18d0916) (w 0x2ea225dc4bb025e 0x158c19b84dd032a 0x6d44f8837512ca 0x286427f84fd03b2)) (q (w 0x29a44a245638992 0x1e542b383d90a3a 0x5a2d6c5210992 0x13c49243ff87fe) (w 0x22862e5880c9123 0x2554458c2d10b59 0x1d0245bc72f0e62 0x22e63e7883b0e4a))) (q (q (w 0x22ee306843f17c5 0x1ff2199c3330019 0x183441f48c58b92 0x7742f648d5809e) (w 0x16442b41dd8f4a 0x237e014883e91af 0x20ca471c5cb11ad 0x19444e948e78b92)) (q (w 0x245e1f484c69203 0x227c21885bf0099 0x13ca48fc34d092e 0x171c401493f81ea) (w 0x254e2e387669293 0x2f2a4abc5d10f9d 0xfa44ed495b8932 0x1d84014876292bf))))) (q (q (q (q (w 0x2596027829092c7 0x1f544bcc5cd0f9d 0x21e457f862e92ff 0x1586032856101b2) (w 0x171c3ef462f87b2 0x2a3c00148798faa 0x262654785ea930b 0x1f7a072c0e50901)) (q (w 0x172410844818b92 0x8dc1ec80048423 0x1b72002c8030ece 0x171c00246dd88ce) (w 0x26962e3884c800b 0x235a4d3cc071061 0xa042f549ab8b8e 0x2ac44b8a548bd7))) (q (q (w 0x7ac16184db09ba 0x174c2aa857d0b2e 0xdd451b45558992 0x13245178583131e) (w 0x26de30680a8935b 0x26fa4e1c477083d 0x14940ec857d1686 0x274630c8b8c937f)) (q (w 0x2c42362c2b50d89 0x51c09c49d39812 0x69a03ac0750276 0x41e8867b05ca) (w 0x17c40f8830a8273 0x192432788930d4a 0x2254610413b8566 0xd7c36085490be2)))) (q (q (q (w 0x119c058813b0202 0x4e20a3c2b303aa 0x7ec3bd86f105be 0xa9a09cc0010d4a) (w 0x33418141a785be 0x1e420eac6370c4e 0x7ee06c88b51262 0x1e92153c8b506c9)) (q (w 0x13fa12ec5e904ba 0x85605381eb042a 0x24d406c819d1059 0xa0c39d42b3963a) (w 0xc0e46f883085cb 0x1b4c5ca8bd1050d 0xf462208c470c1a 0x152636f8bfd0f59))) (q (q (w 0x17c603b80291061 0xf56272856707a9 0x1e2a360c5cd1061 0x2fbc26346df8b9e) (w 0xc1643283048e77 0x26b23bdc0d90535 0x1eb629085d30b02 0x23ca416c5970c39)) (q (w 0x17343bf4865935e 0xa403b88329127 0x2ea431884b2912b 0x237e5fa88c48967) (w 0xb842c1821f012d 0x129e07584a6812f 0x9d6174886d04e9 0x24f2436c2b50f45))))))) (q (q (q (q (q (q (w 0x269446b4931801a 0x26b658587de927b 0x1db411b81390611 0x1daa09cc2b50ed6) (w 0x14d4437886b0dba 0xfdc3fc84fc8dbb 0x1fe620984190b7e 0x106c2cb8c61151d)) (q (w 0x14945c6899709fe 0xc7c2ee831b004a 0xa0c2e986f30d36 0x19428d8bba935f) (w 0x27763e9883f109a 0x313c0758bad12b1 0x1e5429285df0e0e 0xcd414083bf13ba))) (q (q (w 0xfd420c89f10642 0x26bc55880d10b7e 0x1e563dc8283067a 0x11fc20f8b8312b1) (w 0x21e4547841f81d6 0x14942ef8707127a 0x16fc125898f0502 0xa0c2e98ab101a2)) (q (w 0x14944c7424b8f2a 0x1e54125831f0bba 0x92e3dc82830ba6 0x26aa383cc2d189d) (w 0x1e5641f884d0be2 0x1dc20f493d8a42 0x267c60a441f951e 0x107c3e487d105d2)))) (q (q (q (w 0x148414183f5127a 0x1c1c49e441f8502 0x78c2c18507023e 0xdd41bc89190bda) (w 0x9a413683390b8a 0x107c2098411015e 0x149412580070506 0x203208fc5d30a42)) (q (w 0x107e3e4880b000a 0x11ae310800508d5 0x171643983d90cc5 0x2a3c075813912f5) (w 0x193403284ce8273 0x11ac07e886110e6 0x1db2235ca8f01d6 0x40028139068a))) (q (q (w 0x1db419f81468273 0x17140028b510272 0x3ac05784190642 0x21e454786dd08d6) (w 0x313a002c001083e 0xd6a002c00500ee 0xfd4202893f01b6 0xa0c140800481b7)) (q (w 0x1e5429085250a12 0xa0c1258521006a 0x47e2ef811e800b 0x14202893f0235) (w 0x104419c8413019e 0x92c003811f0b7e 0x10c03e40058a42 0x1fe42df83390736))))) (q (q (q (q (w 0x33c0ac84130832 0x159c3d1407d800e 0x1f43b282b517d2 0xba43c1870b0e8a) (w 0x17c407588d70d12 0x1f4c41f880100ca 0x174c140824b0506 0x19f4627407d800a)) (q (w 0x2fd43e4411f8506 0x313c140811f0273 0x36c03e811f8506 0x20b203ec24b000e) (w 0x9bc3d284dd0be6 0xa04054841304d2 0x2ef436840db8992 0x103c50841478af6))) (q (q (w 0x9bc479433f8b86 0xcfc2fd43458832 0x7fc0f5861d058a 0xfdc0a38345081e) (w 0x6d406d85bb0b86 0x1f42648c411452 0x4400280a90502 0x2ef41a240058496)) (q (w 0xc8408f89dc80fb 0xd4c1a883f700fa 0xa0c002833d0496 0x20fc451881a836b) (w 0x1064057811f0fa6 0xa0c1fb807d036a 0x141a98351067a 0x283c4e7407d8496)))) (q (q (q (w 0x1f4c41f884d1036 0xd4c19e8283023e 0x1044190824b000a 0x47e03e8413015e) (w 0x132429080db09fd 0x14028807d023e 0x211a002c5d30496 0xfdc0ec841304de)) (q (w 0xd440288bbd0e0a 0x17fc3dc84c909be 0x14844db8345188e 0x9a40ee884680fb) (w 0x1ffa06dc41304de 0x72208fc76310da 0x1cf4032851d0472 0x3ac13a87c91016))) (q (q (w 0x2dda040c081023e 0x129c13a87ff0d12 0x204091815d02ce 0x7fc12b884702fa) (w 0x12fc06d85c3081e 0x2d141dc8567033a 0x31045148b6d06fe 0xa0446b807d042e)) (q (w 0xcbc5d88043136e 0x132429084df068a 0xa0c25287b90ba6 0x1f60028c470bfe) (w 0x2063e48437177d 0x1cd435383050cb5 0x1ffa06dc36505d2 0x9c415080db0102)))))) (q (q (q (q (q (w 0xb840ec80950336 0x14427f84210ace 0x10c10b833d0096 0x1c14085d30bbe) (w 0x12f400e84a28097 0xdd41c9839b0096 0x170c2df83210672 0x149c209841910ee)) (q (w 0xa0c03e8c47019e 0x1cf200ec007000a 0x3ac4d4804b9152 0x2062a4874280a3) (w 0x210442487630ffe 0x11d4251816100a2 0x2522028c37906ea 0x11c04a82231222))) (q (q (w 0x24fc25a816d0082 0x11d402883f506a6 0x6743878ac8808f 0x2bc1de83c30a0e) (w 0x237420c85bf0026 0x11c19c841106b6 0x311c2e984bd098e 0xa0c1e888d700fa)) (q (w 0x1c0018005094a 0x12941e889aa808f 0x253c4a940519006 0x36e17487350d4e) (w 0x235c23a805111d2 0x2fa2028c4a507a2 0x171c3ea884100ca 0xba415a87a30ace)))) (q (q (q (w 0x6d62b38be88337 0x19421b823705fe 0x1db43ab87670ec6 0x25240eec2e90336) (w 0x11c2ef805100da 0x235c03e8c470bfe 0x1294141828107a2 0xc00e8007000a)) (q (w 0xd6c1cd8660808f 0xe6c208405187ea 0x2db424d80130b7e 0x131c25f8a310bbe) (w 0xcf43bc873d02c2 0x1ffc5dd86890e4a 0x202c21b80650a86 0x1f462387c91006))) (q (q (w 0xa0c14083d111ae 0x174c0028051094a 0x12f42ef81dc83ff 0x1a9c11b89ea83bb) (w 0x1cd43e888490ec6 0x77423a88e91352 0x174c023805103fe 0xf4446b807d188e)) (q (w 0x1425282830502 0x2dba023c003003a 0x11d42b384bd0bbe 0x252406d88e906ca) (w 0x11c19084110b7e 0xf4446b807d0ba6 0x1425282830502 0x2cca023c003003a))))) (q (q (q (q (w 0x4ac094845b003e 0x1a7c44386591532 0xad408683070d3a 0x1c2a00fc2e90002) (w 0x1d5c3b1873701d6 0xfa40b6813d003e 0x7e17484a5070e 0x210442480810ec5)) (q (w 0xf8c0ce827501d6 0x7c0098b4514ae 0x2bc5b785df0982 0x104446e84190b7e) (w 0x159c01a85d30642 0x1b41b283af0a6e 0x235c06d88e908ea 0x17fc00384a507a2))) (q (q (w 0x3ac3e8401f988e 0xf8c0ce82750d62 0x16fc0098b4514ae 0x174c19c841111ba) (w 0x232a028cc47000e 0x434095845b113a 0xe1c1f4816d027a 0x1964334864b00a2)) (q (w 0x177c34f86a10982 0xad40cd83070a12 0xebc29b82e90002 0x23a423a806d06ca) (w 0x12941e888d701b6 0x14662385ff000e 0x20640d8a0f0e95 0x1443ab8763086e)))) (q (q (q (w 0x23a423a806d0796 0x12941e888d701b6 0x7c62385ff000e 0x2ca420c80af1292) (w 0x1f4003801d008e 0xa0c14083d111ae 0x760018005094a 0x9d45bb848d0095)) (q (w 0x57409184a71592 0x67450a84c105b6 0xee427e85070bbe 0x174c54583b5076e) (w 0xc1408c470506 0x2b2200fc4a511ae 0x11e25288d70e46 0x1de439e81610239))) (q (q (w 0x1ffc2a186890e4a 0x11c3e488031016 0x9c41908931003e 0xfdc1fa84190072) (w 0x3440fa85c30b7e 0x1ee400e85dd1562 0xf4446b807d188e 0x1425282830502)) (q (w 0x26b43e440058006 0x3ac4458bd2803b 0x1c6a00fc8490e9a 0x313c41f40398026) (w 0x12e547897e808f 0x1fcc46b40518836 0x25e454786c080db 0x1f5203ec41b0006))))))))) (q (q (q (q (q (q (q (q (w 0x1f206dc84d151e 0x148420d80db000a 0x190a086c0030506 0x193208ec7cf0d56) (w 0x20ec4198101099e 0x3ac032838f0ffa 0x11c08e89a70253 0x140018283021a)) (q (w 0x844225410d8a42 0x14290811d8052 0x5f41508ada8257 0x3ac05781c909f6) (w 0x84446b860d183a 0x1ff40cdc83b046e 0xc00280650256 0x43425285210a12))) (q (q (w 0x43c1d585a48257 0x192c16883690206 0x1a8435181a312aa 0x19400083091192) (w 0x5c01c41dd846e 0x7fe0b3891683eb 0x7fc521831303e9 0x58425f41ff82ce)) (q (w 0xd9c2d281028497 0x1a840d189550c96 0x77447a88c9079e 0x8dc17480650002) (w 0x192c204810283bb 0x8dc47a81dd0d42 0x19427285cd10be 0x95e0b08c5e83bb)))) (q (q (q (w 0x23343bf8475029e 0x60406c80e3125a 0x22d43348a9904f2 0x232434e86a1110e) (w 0x19400085d311ea 0x8dc419883705d2 0x163c47a414f9076 0x18344b385f70a82)) (q (w 0x159c2c082ff11ae 0x364265819d138a 0xd3424b85bb0862 0x12942ff814f113e) (w 0x20ec11b883305d2 0xec431e807a829f 0x234311892d01c6 0x2a64573818104f2))) (q (q (w 0x221c45a86690c7e 0x1a8435181a3033e 0xf741f088c90d3a 0x20cc11b814f0e82) (w 0xba40ee88371076 0x142400080650b22 0x140958b190a42 0x1ee08685210006)) (q (w 0xa0c03d835d0f9d 0x16203dc0050006 0x280460c408d8b8e 0x1f42086c4c90ac6) (w 0x4ae35587cf0c86 0x1ffa0a7c07b0401 0x606023884901aa 0x4a43fe80d51075))))) (q (q (q (q (w 0x53c18181810052 0xc14180050256 0x1d040a187608253 0x1b1408684750efe) (w 0x8444d486890e16 0x20ec41782e901d6 0xa0c09585d30ffa 0x4a400289b70f32)) (q (w 0x1f9a095c07b0006 0x4a40958005136e 0x134218412980f6 0x65419988f28257) (w 0x283454083628287 0x1d120a7c1010c9a 0x53c3e988550e4a 0x1b2c50c414f8d6e))) (q (q (w 0x96c1fe87a5125e 0x23340a185dd16aa 0x174c141891f0bfe 0x28620cfc4c91762) (w 0x1e9436585ed03c6 0x177460c825b06f2 0x68e2e984b70992 0x50c26e837910f5)) (q (w 0x67c21681a3032a 0x187425b891f1762 0x2a414185d30992 0x14410888d6833f) (w 0x1ec094819f00a3 0x67e0018283000a 0xc20d807d01b5 0x18340948283000a)))) (q (q (q (w 0x1ec0cf80030152 0x15452c8b3280fb 0xf3422641a3959a 0x402b877306e6) (w 0x8b449341dd952e 0x1a9452986070612 0x4323864f116a 0x3740ee420185d2)) (q (w 0x77617482010aca 0xc1c6138a53006d 0x2d9435388b50612 0x1e5c19186f50dd2) (w 0x159c435883b03ba 0x1f42f78b4301aa 0xde0cf82e9000a 0x147411b803b11c9))) (q (q (w 0x183403e803710aa 0x1ec0cf82e90152 0x25406c814e806f 0xc8428b80270196) (w 0x18a4170821f0a82 0x28bc26e88f3080e 0x6543b8833d069a 0x11d43ba83610256)) (q (w 0x2d0c2b3844d09e2 0xdc3ee87d307b2 0x4a42ff85d305d2 0x67c306807d0992) (w 0xa0c002807b0152 0xfec2b040378006 0xe41ce80968257 0x223a01cc4c907de)))))) (q (q (q (q (q (w 0xd8204bc34d009a 0x25c31482170a9a 0x159c55487790256 0x19428e88b707b2) (w 0x20043e4880b1686 0x183403e84c9006e 0x1ec0548129033e 0x17fc00182830ba6)) (q (w 0x269a01bc0030502 0xc3cc804711be 0x15c4623800500a2 0xc01b82830502) (w 0x1dfc3c481dc808f 0xe1c028c7790eea 0x5d40ca833706c2 0x159c2cb8b391306))) (q (q (w 0xa0c1408b43090a 0x1d1203dc475171a 0x9c06c814b0e16 0x32c2d085a30a2e) (w 0x6540a184dd11e6 0x11d405184c906c2 0x200417487d30f5e 0x14941408c4700f6)) (q (w 0x1f65c682830ba6 0x8b432383d5054d 0x123c1328101034e 0x19403e878301c6) (w 0x1ec46b87d31002 0xa042b88c470b0e 0x132414185d30a4a 0x15c4623806c80f7)))) (q (q (q (w 0x2a34021809a80db 0x128408b81490632 0x83c06c81bc8087 0x194437884ad0086) (w 0x1cd4399823513ae 0x10e1748607121e 0x10c3fe86451019 0x19143ef40438a2e)) (q (w 0x7ac4e680430f9e 0x654137826704d6 0x165c59c898302ea 0x159c2cd857d0b32) (w 0x28c03d806d1686 0x14941408571188e 0x13245c682830ba6 0x9bc2aa40438a3e))) (q (q (w 0x159c2cb811f1306 0x2e3414088df1686 0x1e6429285d3132e 0x1400180470086) (w 0x1e643f980370ae2 0x311c2b880470086 0x160018005006e 0x1b5413e8c2b16a5)) (q (w 0xd9439a872f13ae 0x4d201bc0eb05d2 0x1a2401b812316ee 0xdc46240438782) (w 0x7ac0558043023e 0x174c4cb85670afa 0x14221802f0a3e 0xbe00184c90a42))))) (q (q (q (q (w 0x13242e984bb0125 0x23ca021c6170a42 0x1c13584dd0eba 0x235c021895d005e) (w 0x174c30b828316e2 0x110c29084c90006 0x1324432402f800a 0x1b2c25b40438a42)) (q (w 0x100402182670f4a 0x2574007810d06f2 0x174c29084c90506 0x156c13585fc808f) (w 0x179c463406d92de 0x9ac1d285f90b02 0x297c036833711e6 0x13244ae8007008e))) (q (q (w 0xa0c29085d3132e 0x7c28e88c8808f 0x1e404a806514b6 0x5742538274803f) (w 0x7e174801f02ce 0x1e63fe80290ffd 0x4bc035801f0125 0x6740368a5f0d56)) (q (w 0xed450c84ff0432 0x31042648b6f1766 0x1784023856300f2 0x148414180050886) (w 0x1d0a00fc5d30006 0x22e401488490e4a 0xc8428b8027012a 0x65426e88f30a82)))) (q (q (q (w 0x2ecc10c83b5003e 0x286427f812f0d56 0x11c2b18c4116de 0xc2e982830bc2) (w 0x1422185210992 0x10fc3f9401f805e 0x242a017c8d7000a 0xee28e82370076)) (q (w 0x1f4c0178b8b10aa 0x7c21f82831002 0x269a00fc0050006 0xbe00f8005087e) (w 0x6742df892b13c9 0x2102023c50109fa 0xbc00f85cd023a 0x84419288d680d7))) (q (q (w 0xc292861705d2 0x20c4032882f0f4e 0xc28d80650336 0x1b64188833105e) (w 0x1ff403682830f9d 0xc00f802f00d6 0x200421f87fe803f 0xde01b89a4805f)) (q (w 0x1f4c03282e9036a 0x149421e883f1002 0x1400f844110aa 0x1b6141800280d7) (w 0x2dc403b406b80d6 0x1ac46b860b0506 0x10f441f800310aa 0x1ae002801f0882))))))) (q (q (q (q (q (q (w 0xa0c3e9803b00ed 0x10f441f88010006 0x1ac002801f0882 0x19407581c88077) (w 0xda03cc2370a3a 0x287c0ce84ff0ace 0x5f413885c10956 0x178c2e982a100f2)) (q (w 0x1d94067823700ca 0x200414187d30d8a 0x10f441f80eb00d6 0x14220803b11ae) (w 0x1943198003003e 0x3ac03582830fa6 0x110421e8801107e 0xa040028003003e))) (q (q (w 0x173406d401f8006 0x191c2b28138806f 0x214c07587bb003e 0x17843fd403b803e) (w 0x1e6036803a80d7 0xfdc12c899d053d 0x15f40a382c303d6 0x132428f8b4312ba)) (q (w 0x174c21e87ab189e 0x149400f80050006 0x40c560860080f7 0x128405781590d6e) (w 0x10e409b889708ea 0x1b441618567133a 0x9644e680a30026 0x15f4001851f03d6)))) (q (q (q (w 0x110c1a9804d1686 0x174c00f84a5000a 0x14203ec4c90a4a 0x1f42dd8a47130e) (w 0x4c5148387033a 0x159c05187bb06a6 0x110c12c89cd0586 0x1294002807900f6)) (q (w 0x15f4001851f03d6 0x174c264801f1686 0xc6c4ce80ac80a3 0x1444c784270856) (w 0x7ac12c89cd0286 0x147c26485250ba6 0x1ec22180a30006 0x15f4252800500f2))) (q (q (w 0x23ca028c01f1686 0x2c0ba89b3066e 0x1e403d852500a2 0x1ec00f80030096) (w 0x294c0eb404b80f2 0x2c4c11582330b12 0xc8c353895511ea 0x1abc1b986f50dda)) (q (w 0x1e7402b89910eee 0x30cc1ec8a970002 0x39c0d6405185d2 0x23fc332828b114a) (w 0x1e5c115823306e6 0x1a9437a88f5060e 0x30cc028864f0ca2 0x2a5c0008887116a))))) (q (q (q (q (w 0x15c548405185d2 0xf6402886470dd2 0x1f643e787dd152e 0xd8a028c2e90002) (w 0x255402b805515ae 0xc8c37a86ed0ca2 0x7741b6879707a6 0x3542b3886b1076)) (q (w 0x14454780651686 0x7c001800109ca 0x159c28e80c280a3 0x125202ac01f1686) (w 0x57c39e80391436 0x2a2454180550472 0x22dc2b38aa90ef2 0x19426485211686))) (q (q (w 0x1443e4880b151e 0x174c2f7806b0886 0x48c25280050006 0x231201cc01f0f76) (w 0x1440687ff087a 0x233c1b240558f76 0x21ac41d81dd0f2e 0x2d0c06a843d0ace)) (q (w 0x140018a8f0302 0x7c02a87bb094a 0x1ee21e87f080ab 0xe402a87d10fbe) (w 0x1b403c80050096 0x1f3c2e480508097 0x110c20d8a8f0f92 0x7c25280050006)))) (q (q (q (w 0x1463dd806d0246 0x14421e8245189d 0x140018b4300f3 0x1b402582dd003e) (w 0x313c5f0895880fb 0x14028843d00d6 0x159c3dd806d003e 0x187418640518006)) (q (w 0x3ac01c8055096e 0x5440ac86b713ca 0xf1c1e1804d033a 0x115c5178421052e) (w 0x14426482fd01de 0x12942e9807d043a 0x1b402582dd003e 0x148403c40398f76))) (q (q (w 0x7c00280030072 0xe6036804b05ba 0x275c328838706d5 0x9644e68735156a) (w 0x3bc54b86450c06 0x13245a187fd0ace 0x2a3c406843d0146 0x201c3e482bb0ffe)) (q (w 0x1400180010ba6 0x1b401c82dd003e 0x7f2026c7bb0096 0xfec2214051912e) (w 0x4c498405587ee 0x1adc081407987fe 0x14409b80af02b2 0x1e9402a807903fa)))))) (q (q (q (q (q (w 0x129400285d30992 0x1b401c82fd003e 0xa3c00182590f76 0x14602582970532) (w 0x14402ac5c701b5 0x3bc1b287350ca2 0x129400185670af6 0x1eec025806d0072)) (q (w 0x152028c01f009a 0x129400180511686 0x1e92028c01f00da 0xa644e6838700f2) (w 0x159c07781dd04b2 0x28c2648b43107a 0x21bc4258a8f087a 0x1400185d30fbe))) (q (q (w 0xe43dd806d0096 0x136028801f009a 0x2bbc24f86b7008d 0x2a3c4ed8a1b0af6) (w 0x1ac5b888e10886 0x174c026860b037e 0x7c25280050006 0xe417e852505ba)) (q (w 0x9143dd804b00da 0xe600f804b05ba 0x11e23b84591235 0x2124475811f1095) (w 0x1f445a180d50ace 0x110c01d8c4f0ffe 0x7c25280050006 0x77201dc0390f76)))) (q (q (q (w 0xad423683d30ed6 0x1a9c37883070962 0x20a41b287350e66 0xc8c0ee404b85d2) (w 0x21bc41e804d92d2 0xe4032804b0ede 0x7c5a185670f76 0x21ac026876c8097)) (q (w 0xe40258b8b1076 0x159c0328005087a 0x106c54780d51686 0x12e00f80030076) (w 0x2ad40f582591399 0x202c2bd857d0596 0x283416881930b5a 0x40c190864d11e6))) (q (q (w 0x1d6c3fe80bb12d2 0x13245a1804b0f36 0xc2e98065151e 0x106c00f87bb0072) (w 0x12e002803b087a 0x2e2c2b3801d0f45 0xc01b87c91686 0xe420d87bb094a)) (q (w 0x10f402587cf003e 0x95201bc0050076 0x2d3c20580db0642 0x194446c82d10206) (w 0x264437a86eb0dde 0xc01b87dd07b2 0x7c230841b094a 0x1f3c01c87570176))))) (q (q (q (q (w 0x1401d843d0096 0x120c609400580da 0x1ba41eb84af0d2e 0x1f0a00fc0010d3a) (w 0x40f08b2101ce 0xe62e88004806f 0x9ec3c082dd02ad 0x259201dcabf04ee)) (q (w 0x12025c00504c2 0x984448404d8b9e 0x2dac59c4051800a 0x285202ac5210992) (w 0x160451481cb120a 0x1ae0028261077e 0x132400385230971 0xfdc2f3865480f3))) (q (q (w 0x1ad42ad8af080fb 0x78c049c25f00fa 0x72c5f3800f0b06 0x28ec0358079032e) (w 0x14130804f0ba6 0x97203cc5210992 0x178403c409787f2 0x110441f88eb1686)) (q (w 0x98402780510096 0x6c43e84079800a 0xc6434781b3141a 0x6744ce825d0076) (w 0xf1c2c08a2903d6 0x1eac2e983c3077e 0x23ac42483d91686 0x9840278441107e)))) (q (q (q (w 0x148431a8937000a 0x23cc20683210992 0xee028804b00f2 0x97c30782c10bf1) (w 0x12e406a800f0ffe 0x98402785d30fa2 0x26e29084c9000a 0x19dc05385470429)) (q (w 0x2bc42f3807d0136 0x1e402186350076 0x20fc5a188eb1092 0x132429080510882) (w 0x13c2e987ab0096 0x28a201dc00504c2 0x28d4214855d014e 0x10f41bc891500aa))) (q (q (w 0x170c29084c90076 0x98412f80090e3e 0x17842fa4043800a 0x16f402181f50ab6) (w 0x17441b287fc8087 0xea2025c647116a 0x7bc151803d106e 0x23d418389350ba2)) (q (w 0xd9439a86a713ae 0x81402588ad05d2 0x12cc2c181b9050a 0x10c30281f50ab6) (w 0x1413085d309ca 0x13245a18567087a 0x2dc201ec03b0a42 0x10e239860b0916)))))))) (q (q (q (q (q (w 0x10f4021803d0fd1 0xf6002803b087e 0x142c18b430fd1 0xf40f1843d087e) (w 0x1d0201ec03b0086 0x1744499883b0476 0x9c4598095115a 0x17740c888f30a2e)) (q (w 0xee4514819d07fa 0x1eb42748285078e 0x174c21f8a1b09fa 0x10f402185210992) (w 0xec01e800504c2 0x20540ac81448097 0x193c07e81010182 0x3dc13d81530d22))) (q (q (w 0x1e9421c829501b2 0x17a4025899d04ba 0xf0c1e381eb09d2 0x15740ce821b0f5a) (w 0x286c02a8a2909fa 0x11cc021803d06ea 0x9842e984c90a42 0xec21e843f000a)) (q (w 0xf40268832807b 0x142e8803b087a 0x2a429482868077 0xf601d800504c2) (w 0x1214179808f08dd 0x10e1ec85610eea 0x2ef2025c8f70e69 0xd6c37980238046)))) (q (q (q (w 0x1bf414384e90a46 0x21341fa84c90a42 0x98401e860d11aa 0x213201ec03b000a) (w 0xf43078b9503b6 0xf601d800504c2 0x1f5428483f50c5d 0x2e54054884110be)) (q (w 0x13c2e982850c1e 0xec2b8800504c2 0x7ec4464051807a 0xba400280b9003e) (w 0x364446401f87b2 0x18dc0ea80af09e6 0x217c42d801f0ece 0x21041fa803b0ae2))) (q (q (w 0xf40028261009e 0x156028880305d2 0x27c40f1800f0125 0x1e626482170b06) (w 0x7ac0d980970dc1 0x174c03c85810842 0x17fc0028261009e 0x1484264803b0ae2)) (q (w 0xd6a03cc523031a 0x1bf427485dd0046 0xa1c291807907ea 0x15426485211686) (w 0x14130803d00a2 0x1dfa011c03b0ae2 0x1134278847506c2 0xb840128c3f07b2))))) (q (q (q (q (w 0x20bc2ff85d3042e 0x13242b8883b009e 0xba40028261050e 0x159c5ca860f0ffa) (w 0x14844db88311686 0x13401188330076 0x2540a28100804b 0x1a442ee802b0c9e)) (q (w 0x36447981cf039a 0x1ac51482b307fa 0x223c1e183b9078e 0x13a4012834d0dfa) (w 0x1ff41438b43031a 0x2e544db860f1062 0x20bc41984c90a42 0x984027804d0046))) (q (q (w 0xe401d8571000a 0x96444853a8047 0x2afa015c1630f69 0x12012c0e3004a) (w 0x1201cc02311c6 0xd54002403b8b96 0x8c01d8354807b 0xec425404d800a)) (q (w 0x14742b0404f8046 0x7c40682850fbe 0xfd421e85d307b2 0x7e011803b10de) (w 0x173c3d1811510c1 0x21cc4e8880d0e52 0x13c21e803b003e 0x14091804d0072)))) (q (w 0x1fbc07e401f8046 0x13cc3c780d90073 0x2bc06386c9127e 0xfd421e80230826) (w 0x8c3b7803d176e 0x1ae4002801f0b96 0xfc0050046 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,1474612),(2,1892404),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,77380587638373577205080233),(14,9298023796647515365416),(15,1892438),(16,10920940888539839766533),(17,2072807),(18,46732801286175),(20,16979255381),(21,9445746394417134575775),(22,42540407629094653310382290514216239261),(23,977386678698819648),(25,414377899525832712),(27,8539587721598285637209706761265170),(28,2080555028),(29,1892477),(31,11363433064927097757716),(33,4990007617582793402058662791151713),(35,436899197472710678),(36,1139543209761308724),(37,3137567),(43,224868919058498),(44,16913277052),(49,1062977070777794597),(54,1384500),(55,9335137974920974426269),(57,77380587593332631518183569),(58,61964495758257750625460372),(59,1139536064345866327),(61,977399327914696744),(64,3837314624484196818964),(67,68009715161149554038136982),(68,9261301474976778084557),(69,864777995578507317),(70,16913277029),(72,1080949679992774677),(78,108312969494662),(79,8191322759755786788996),(80,72845344589573134576918664),(82,1139537164662710374),(89,1842008535035191302),(98,51681409073183),(107,1878051627853185044),(112,3800484181232660586504),(114,436896997979791391),(116,9445746396066468855967),(118,84628718488138369597014082),(120,131956831232041),(127,76473413554725100413690036),(130,137455463973027),(133,122105677222671446914342965),(135,111225344864159681416273961),(136,76470978287233507569860753),(137,1139543212245655740),(140,1153060609002578093),(141,123160269267102),(144,98966516703367),(147,32039854985043497655459884),(152,1153060609606557857),(156,864783493942140968),(157,1265580220942393389),(159,20804460609),(160,13577312605488242499632),(166,1860047126223708198),(170,5839003689),(178,119696643127111071736283165),(181,77379554463065167384551569),(183,9445818460808271995045),(184,116561924366501),(185,9335137996365679403184),(187,122060220833954),(188,954843394345042045),(189,562985691710398486),(196,6287809440369762416709180925820934),(197,6004316231099598000573751083728900),(203,810742502202318980),(204,1751936540138848260),(209,479164097896708586432722261472236378857490),(211,68723839295510),(213,843783),(219,138552692867125),(221,77380587467212049937047700),(223,1139543210634682525),(224,495447640419729439),(233,14906410425567597305909),(235,307041168527758110209454997532),(237,76472970819351584565633204),(239,15436669071),(242,633898146602654646518383493313),(244,32038969451239472898433028),(245,102266259734690),(250,131956026753228),(251,633901771793504325789705044113),(252,4787215711311954991283090314657960),(255,77380107905920325609824401),(257,53331683164191),(261,1824004582758588422),(276,9335079440223869345949),(280,508963937061093393),(286,277330607474187983474303238160),(290,6510272574),(293,8302034751047790223505),(295,270245117116448776),(299,8302034751047588896913),(313,1026926827711545476),(319,139103590449315),(324,170975534678024),(326,229252201406490),(328,125358687567925),(333,9076770979996205965462),(334,56631157596207),(344,1441187617906696221),(351,869298643609600157),(355,12953026661),(356,9335137996365947740328),(360,3481969),(362,18858385487),(363,495453140528144425),(364,864795044384989340),(370,1384533),(371,69219231402697325274505375),(376,64381498707634834069553192),(379,869299742987010207),(381,8302003224199252115602),(394,32039855016569794759639046),(395,8302034751047790207121),(396,887298196832829572),(398,950348591616016516),(399,124804368744580),(405,436899746758705172),(406,118211795894468),(408,193520556818511),(412,125358017388676),(413,125358554259588),(421,1108018014853988545),(423,8191327264457945768071),(426,138552693194805),(427,126457663250566),(428,589328980125787105439928926342),(429,14430150852),(431,218257487446025),(434,25636487233),(439,12839492374438441811996),(440,1612350795918647366),(441,15053020595190753755202),(443,923326993851793540),(445,1387199398966370324),(446,932334193106534532),(448,62129319714857),(449,986377388634980484),(450,6308741142),(452,2515281262251981731508037960089628),(455,712789),(456,126034501605920164077404172),(458,56630687834134),(459,508963389251969065),(463,34156213151733582917869606),(465,851279296895164548),(467,13209454081026391023695),(470,954843394345042021),(473,14130714927699797540944),(477,633893310161393813069164175510),(482,37056449636267300702109819199862964360),(484,1026939476592181452),(495,4169401061502011752465),(496,175929444278289),(502,1026937273072009348),(504,20804059167),(522,1134987379439861813),(526,235303072489566),(528,74357793388417197140197542),(530,138546787311681),(547,34156213156237182209867824),(548,138554572144693),(549,138546787311701),(550,495449291633590334),(551,108313439338637),(552,15053034108739421585474),(553,1153060608667033761),(561,13577312605488040910865),(573,18790645767),(576,138549740085288),(579,1135023664128901252),(609,119696643127111072944242717),(610,1139543209829318818),(616,1585335794821480477),(617,1153056760108163285),(619,125359358738485),(625,193520556802127),(629,56631359103041),(630,9335178524913833803969),(634,954843394345041973),(635,125358553333813),(636,1337629569448730662),(637,292766964349321224),(640,1071984270166769830),(641,74357239914028594649227399),(642,508963389520224297),(647,2150158270771006118245676999884844),(659,1013428127954018461),(668,508960090380992520),(670,262463238002875734110222065670),(671,138553900974133),(674,309519165997544756919495245870),(677,37480832969673354212917292),(679,307042076661112988414421516332),(687,9298194909241214246999),(688,609131789255712050023773110313),(693,1139523418888609949),(694,111225344837137533896097839),(695,963856087936049173),(700,13503521126143398363185),(706,53332622934081),(709,1153060608197370044),(712,125358688600150),(714,1080956276055924776),(724,13577312605488242237457),(725,210013633912911),(727,53332488495135),(729,495453140527923222),(731,9298194964773397504163),(747,33854018585804027250196524),(748,8412688192243150454916),(749,210014103412795),(750,131951194325124),(757,1581157),(772,4169432591650762768422),(783,9335137999664684073136),(784,125355600879656),(786,162734633459748),(787,118761551274131),(789,1823994134176776196),(790,76473450452700903064961188),(791,609131789255712054972045336617),(792,1139543212245287080),(795,14430150804),(796,1657456611449176161),(797,56629211398185),(800,1139536614907355284),(805,3449113),(807,3514649),(808,3547417),(811,131955623329879),(812,3416349),(815,1819512527936544812),(821,3481897),(823,3547433),(824,1769972931565568044),(825,279805884528897655135197798408),(826,9445746396066402181280),(828,1819512527466643500),(829,1842030525603495980),(833,1441255792191217705),(835,3547445),(836,712735),(838,123709354033348),(841,77380587521266241387331744),(842,9076811514592278274183),(843,193520556793885),(845,756685010740740136),(851,3547457),(852,77380587557302186171629781),(854,1080969473349263401),(860,138552827101237),(861,138554572144725),(862,14942340130748496445506),(863,3318109),(865,1026900988382969956),(866,4612194960922160373782),(867,864771401797632064),(868,1134987379439861884),(870,1139536614907355324),(871,1396172513494769695),(873,1139542662221308052),(875,1139543212715155613),(876,3514711),(879,15302557749),(880,963850593599782998),(883,1035908187637710950),(888,3514721),(889,1008886589873487968),(891,19931865126),(892,176479200403518),(893,77379554463065164028715092),(895,3481959),(896,6308945940),(900,436900846270316552),(901,292768063391186961),(906,1134993975837794326),(907,1135006070466060309),(908,9445872508950864920789),(912,8892357587952733921380),(915,9335137992517187469520),(917,4169450606599632306256),(918,8412719718539650654308),(925,633901773527669425848832401568),(927,22952026199),(933,1477237857751433257),(936,1139536064413335652),(937,1139543210634780829),(938,193522435891277),(940,1035951066040688681),(943,9445872504003666575573),(957,9076770979996205965335),(958,711649014467035166),(965,125358553464885),(968,122060220833942),(971,193520556744781),(972,138552828133500),(975,1139543212715417788),(976,9076784491345179041942),(977,7382507580),(980,131956697071669),(984,1035946675980648595),(985,132506520920279),(989,1581108),(990,9445872513900076630225),(991,123314344747336099095494722),(992,131955623329845),(995,8302007728900203085969),(998,77380587588826833606058132),(1005,1080981019094589574),(1008,1581181),(1009,1581141),(1010,5839044639),(1012,123159530176565),(1013,16913276981),(1014,794655),(1016,116559507857448),(1018,138552693555240),(1019,16913301557),(1021,1153060607123431581),(1028,13577312605488242360365),(1032,131955623436400),(1036,1384573),(1038,9445818456959444779215),(1040,34156139369260885760835601),(1041,237502095745086),(1042,170981642264638),(1052,1139545961226051797),(1070,5111761501162993580262940938141828),(1080,633901773121796015282944852148),(1082,175926223011871),(1083,120411020501140),(1086,423386198426435592),(1087,3383639),(1088,62129319837763),(1089,468430991934406694),(1090,8449622215536330580174),(1091,3383607),(1092,2547993),(1094,4160929812),(1097,116558836572190),(1098,1139536061325410391),(1100,1153045214162182304),(1101,20804132905),(1102,18791194644),(1104,138551350526005),(1106,170428396429350),(1107,51682885312534),(1109,23019110462),(1110,116561117970485),(1111,9445872506201884500116),(1112,1052348173833208781753979052040),(1114,3383679),(1117,139103322202327),(1118,8744711522236567945300),(1119,141304223498304),(1120,141295566454848),(1121,140754468921580),(1122,116561118470208),(1124,31434469665959508711882760),(1126,9076811514592278274198),(1128,508963389252026448),(1129,959366236432547868),(1131,16912449632),(1133,1049444273005002792),(1134,120411020501188),(1137,16912220213),(1139,125358553669732),(1142,508963387104280624),(1143,35738154688534),(1144,1085491220154351823),(1146,21475369008),(1148,1153060609606951141),(1149,125355600551976),(1150,1153060609002873020),(1151,262470492037476332793191841836),(1152,29059375124),(1153,123709488275604),(1155,218257487486980),(1156,69219231389185426411004063),(1158,463918591851528200),(1159,495447640419844144),(1161,3383655),(1164,1153060606586691772),(1166,194070715285591),(1168,508963389251911711),(1169,21475369020),(1170,117661971955765),(1172,508963387104280617),(1177,4362469414),(1178,20804280358),(1180,27716493350),(1181,122113314206249757130080309),(1184,188022998622278),(1185,154488296685655),(1186,12101573076292473487368),(1187,8080520668986331078804),(1188,125357211492416),(1189,77380587593330982787858601),(1190,13208364209916567142441),(1192,62129319952471),(1194,3449161),(1195,116559507267624),(1197,9445746394417134297245),(1198,609138741206458775317888958598),(1199,68010121075104611535298600),(1200,1134987379439861861),(1201,1139528367697264668),(1203,1139514621721690274),(1205,1535784652907249672),(1206,9335052420825128099997),(1208,9335183037310225391812),(1209,9445872508947844579485),(1210,125357210992693),(1211,2695479),(1213,35738289143830),(1214,1724931989905834064),(1216,1139543212245549244),(1218,1026874047126208553),(1219,6509871135),(1220,1026876246887940137),(1221,194068164886588),(1222,3579091739246523301948),(1224,193521630584924),(1225,140753059373269),(1226,138553766936629),(1228,9445818456959042052255),(1229,53330676514847),(1231,963862685744357416),(1232,122113314206249757130006572),(1233,51682885550118),(1235,125359359688800),(1236,6308945985),(1240,9445872502350774812829),(1242,68723839123485),(1244,29058301960),(1245,1787965337157812228),(1246,1153060609606852813),(1247,77380550699843932397101153),(1248,279807698323500492041081765905),(1249,1540284404982276118),(1251,153934379532305),(1252,13614165527149926465544),(1253,89770933433650665040101414),(1257,6936846556150277352340245331492868),(1258,21542109192),(1259,3547447),(1260,972895731307806868),(1261,981897982156013608),(1264,124830667718256849698144343),(1265,35736678293512),(1266,34087410778120),(1267,12101573076292473503812),(1270,1589827848435712068),(1276,153934379515921),(1277,508960090515382292),(1278,5704687647),(1281,19931496456),(1282,1932101420115869764),(1285,138549739823144),(1286,3481929),(1289,495453140528119846),(1291,22078980104),(1294,1333122667527872550),(1295,1333127615330197542),(1296,188023401275423),(1298,210014305050718),(1299,3137895),(1302,9076811514592278274246),(1305,53332152754196),(1308,13577312605487772336169),(1309,9445872504003733766317),(1310,77380144799411771631329440),(1311,77379554463065167451390111),(1312,77380144799408473029337248),(1317,9445872513900143747260),(1318,1080990368634101844),(1319,1612350795985772582),(1320,7010483411371250794591),(1321,25636487227),(1326,508963939410255913),(1328,126459138850869),(1330,8855391997672062066729),(1331,609136020532996765649718132870),(1334,9298194926832661831741),(1336,9445872506202756776100),(1339,210013231210558),(1340,77380587570805837959577750),(1341,153934379589637),(1342,9335137994716412027049),(1343,1441214007528095785),(1345,1139531116677685405),(1346,84931208287543697500405808),(1353,1135026966690889852),(1355,53332421550142),(1356,20804255763),(1357,123709488275589),(1358,193520556793941),(1361,14905446628856040955950),(1362,9445872495206566756540),(1363,1612345848116068393),(1364,210014103674911),(1366,9445818456959444689056),(1367,972894631594729629),(1369,123709488275652),(1373,500916249433740747871160036878566971506754),(1375,2539551),(1379,25635987503),(1381,2535563670948496279326200072478766),(1383,1035947774888738918),(1386,508963389252010046),(1391,118211795779732),(1393,210030344020047),(1394,14905446628855839596585),(1396,10367538570177045381128),(1397,193520556818509),(1398,72845418376549429549342860),(1400,981902380337037398),(1401,20804280351),(1402,14610298741271156064322),(1403,1139543212446908631),(1405,27716468758),(1406,6287809451552621418570427530362884),(1408,130307430326404),(1410,77380144655278989489987729),(1411,25637544030),(1412,2550390792),(1418,1157541660789178452),(1422,20804280342),(1424,14905446628856040898589),(1425,1010265461440143036158426333250),(1426,14942340134597927993410),(1427,2515281262251981731506388558430236),(1429,29058646054),(1430,193520556818449),(1431,1008926177124515936),(1432,609136020532996765652402487430),(1434,14906410421716554948637),(1435,1661864000788856880),(1437,9445818456959042035872),(1438,9076770979996407218326),(1439,7859128219301800099880),(1441,130857387728993),(1443,116558701961237),(1444,118761551708229),(1446,21542715457),(1453,122060220833927),(1457,1035947775090065607),(1460,118761551708293),(1464,1153060609002873000),(1465,153937466794013),(1466,810733704968315012),(1468,170431215026217),(1469,123709354033300),(1470,1026940575633997877),(1471,132506722246871),(1475,227056735281214),(1477,139104396026024),(1479,292768064666238984),(1483,1035949974516048078),(1485,11807303351597028188180),(1486,27716673574),(1487,1130528865292820684),(1488,62129319977047),(1489,463918593931976726),(1491,1153060608667033757),(1493,1153060609606557853),(1500,9076798002144061571207),(1502,1031444175731146949),(1505,9335137996365948010660),(1507,15089914069593136472110),(1509,9445746397715736289437),(1511,1139543212782297220),(1513,18790662161),(1514,3837215535395447840806),(1515,202867479470142),(1516,34156213156240482892234800),(1519,9335137992517187395744),(1521,9445872500154771898583),(1525,125354794983452),(1527,77380587588826833606058193),(1529,53332152950806),(1530,6510272577),(1531,1139548160853319905),(1534,3023169),(1535,131956831748201),(1537,138553498271829),(1538,6912925737),(1539,125359358738517),(1549,14093821435703147896863),(1552,193520556679197),(1555,175926222905385),(1559,8855473088854506528832),(1560,86871553228933),(1561,1720437186572705854),(1562,68010121075103512023670824),(1564,57181517570055),(1565,4362567702),(1569,8449590689239293116622),(1573,436884901539864605),(1578,1026900988382969981),(1588,9298289543114351354042),(1594,578500629091714717540809447373010123718722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693867 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c42e81d90841 0x257400282610046 0x132400f841b0a42 0x2834458403d8ba6) (w 0xf40ce827b0d1e 0x161c07581b900ca 0x2d0c00f841b0f32 0xf6011803b11ae)) (q (w 0x1f7c5f982851019 0x235c00f80eb007a 0xec4ca80230076 0x2a4a01ec0050046) (w 0xe1c28089470af6 0x6744e9833d005a 0x2e744e189410992 0x3ac000887f13c2))) (q (q (w 0x56c23f886f0f8a 0x1c45768a92805b 0x2c144a382f700ea 0x1d3c12989bf057e) (w 0x56c0168647138e 0x2f405c876f0e2a 0xa143ef8a33015e 0x14945f9880d0c32)) (q (w 0x174c46b87c510e6 0x7c0758023000a 0x20d2002c03b007a 0x1be443a401f8b92) (w 0x3cc219402385da 0xbcc412402d87fa 0x18345e5403b957e 0x136174817a807b)))) (q (q (q (w 0x1b1a027c60d0bc9 0x28b2028c0f301ea 0x25443e840558baa 0x1c623a849900d7) (w 0x1f7c1638b710fa9 0x1a6a03ac7e10c32 0x1c4260407996d2 0xa0400189570882)) (q (w 0x1d43ee80050fae 0x1f3a038c1630c36 0xec3eb407d8fc6 0x1dd403a87dd000a) (w 0x25f4512403b80e2 0x1f4421e807c80e3 0x1f5c01d87d31742 0x1f603a87dd000a))) (q (q (w 0x2aa2047c5eb0fa9 0x2ef41ad404b8096 0x24c24f81768127 0x17542f287930d52) (w 0x15a4025877512ae 0x23c3ee80050fae 0xc03a803b0fa6 0x1f7c03e860f0502)) (q (w 0x1d42ca407d8fc2 0x1f43e8803b0fa6 0x1d6057889c8077 0xa03ec0cd05e1) (w 0x33c001408f8a4e 0x17bc00e82af012f 0x2cec4ed409b8f92 0x125c47840a39482))))) (q (q (q (q (w 0x2a61f38726814f 0x33c3ab84670b09 0xfd45cb841308ea 0xc00283750fe2) (w 0x282c03d803b0f92 0x267c26840ab8fbe 0x1342056c6a50de2 0x4ec47f86f508fa)) (q (w 0xb7c03a80470ca2 0xc1c185820901d6 0x33c3ab8467015a 0x1f243ec87cb0136) (w 0x11e00187d10076 0x1d63e8803b0271 0xe3c3e840ab8156 0x12740628774815b))) (q (q (w 0x1e4414d847513b6 0xfd42ea803b0f92 0x2cfc02680028187 0x3644cd877501ea) (w 0xec04d87c90186 0x2ac3ef84810f9e 0x12c41c58046809b 0x26c23385cb025a)) (q (w 0xec05780ad0f9e 0x194437a86490cb2 0x172c00180cf0eae 0x1f4444e80ad0f9e) (w 0x1ec0264047815e 0x27b2023c7df008e 0x127c4ed404d87b2 0x11c31b87f480f7)))) (q (q (q (w 0x46203ac075008f 0x984069409b8c26 0x30e06480028157 0xa062c26d0005) (w 0x63c00140c781a2 0x32e13082868193 0xa067c261032d 0xb4c00140d184d6)) (q (w 0x3564b3800281a7 0xa06dcaaf0005 0x2cfc00140ef837e 0x436469800281ef) (w 0xa08ac2610c61 0x98416c40038ff6 0x46613081da822f 0x21c208ec26103f1))) (q (q (w 0x9845ba411f84c2 0x4ae13082fa8253 0x3fa096c2610745 0x98438b40ff84c2) (w 0x4861308120825f 0x14e209ac0051069 0x285c4a2413780ca 0x9ec44d81e88273)) (q (w 0x21242898a4e8277 0x6940be862d0287 0x1442182850fa2 0x210c312868f0dfe) (w 0x1eec2e78841000a 0x1a3c33582850fa2 0x15a427c81c4828b 0x5bc06741478a26)))))) (q (q (q (q (q (w 0x51c424862d0a56 0x69400d818300b6 0x210430780051086 0xa143e887bb0b9e) (w 0x14ac4b88a4a8037 0xaa40a2813a8293 0x210c0d28813108a 0x1f443dd803f000a)) (q (w 0x4ea00dc01b050a 0xb3c0a2403f914a 0x1d0c410883e828b 0x56c0c481f7010e) (w 0x1e0406c80dd01ce 0xfc413d82dd05de 0x204c3d5884504ee 0x21e16785fd0a82))) (q (q (w 0x21245788513028a 0x21040a489b10ab6 0x17f42fc85e70b9e 0x1f440d287bb0f56) (w 0x183c0028843050a 0x25dc4a24145859e 0x2ffc0328849010e 0x210441f89b1022a)) (q (w 0x179c2e78b7b15e2 0x20bc2b58bab0b76 0x1eac05780c10ade 0xa143e881a50f76) (w 0xc8430780051086 0x210c08a81428293 0x1a3c37f87d1000a 0x1eec2e78841034a)))) (q (q (q (w 0x1442182850fa2 0x8bc02d813a8287 0x1a1433581c3038a 0xa84177818904c6) (w 0x37413b8813108a 0x6940a1827b01ce 0x210408a88490a26 0x210c3dd81490b9e)) (q (w 0x52e14287d1000a 0x694131814d0d01 0xfc02d8146829b 0x21c3b1814d056e) (w 0x179c2f481eb15e2 0x15a417781890aba 0x52c48c85fd0bf2 0x211408a88490a26))) (q (q (w 0x210430788130f56 0x37413b81490b9e 0x1eec0a1827b01ce 0x210c14287d1034a) (w 0xa8400d403f800a 0x5143b1856f04c6 0x9dc1778189007e 0x39c409884501ba)) (q (w 0x6943dd814304f6 0x1442182850fa2 0x1a1433586248037 0x37407381890036) (w 0x50c13b827b05de 0x6943dd8813108a 0x1442182850fa2 0x9ea00dc7bb0d72))))) (q (q (q (q (w 0xbbc09d403f8512 0x18940c1817f04ee 0x6a4115893280b7 0x1b3415087a2810f) (w 0x1ffc2e5884b0ad2 0x20fc2e789251082 0x17419381388277 0x294c57e88ff017a)) (q (w 0x144444388b51532 0xf6422684790906 0x2f1c22841398ad2 0x1c4418389910b1a) (w 0x120c09c869d0dd2 0x21c223844d0466 0xf6417485690a22 0x4d40148842810f))) (q (q (w 0x50e0ae8aac8273 0x1e7c54d8bcf1565 0x51e014844a828b 0x2acc14d88cd1779) (w 0x51a0a4c3f50876 0xab44bd414b8b96 0x53e00d87fe829b 0x143a0a8c2e915a9)) (q (w 0x54e1838c270562 0x15b20abc0d914a1 0xf2c125415f844e 0x127403d416f8e72) (w 0x3d4079807880f7 0x175421e83f5086a 0x1ce4111809480f3 0x244c38885a90282)))) (q (q (q (w 0xec3e4856906e2 0x5d600287d70a1a 0x17f40bdc5cf0189 0x1f540ba87dd0c16) (w 0xe6c5de83930732 0xd5c2098411008a 0x127424f807b0fa6 0xcf421e83f50932)) (q (w 0x5dc002807903be 0x312c3ab40798f26 0xec3e4807d01ee 0x1ee03c87750c6e) (w 0x3dc34d81290f61 0x145bd8a9b00fa 0x1f4a03ec43d07ea 0x113203dc07d00f6))) (q (q (w 0x15a4176807d87b2 0x11d400287d70fba 0x175421e807b1772 0x1dd401d87c907ea) (w 0x140c62140f780f2 0xfd407b87d31176 0x3de03d85d5087a 0x14cc41c80430fa5)) (q (w 0x143ee8bff01ee 0xfd42ea843d00f2 0x129408d85d88087 0x175403d8bb9000e) (w 0x2bdc295807907ea 0x4aa03cc043087a 0x28c07bc0c50266 0x104c03c87d3028a))))))) (q (q (q (q (q (q (w 0xfd4021860b0e32 0x3e03d800f087a 0x125c2498c430c41 0x1f4c3ef843d07ea) (w 0x1e4c0bb800f008e 0x10e0758394801f 0xec3e480050fae 0x8a007c00f0fa2)) (q (w 0x10fc0354023803a 0x1e600787f080d7 0xc1a03dc56900f9 0x1ac0ff8757006e) (w 0x1cbc2c387d90c1a 0x1ce44eb8a990ca2 0xba430481a907c2 0x289439a86a70fa2))) (q (q (w 0x51c3ef803b0f92 0xde03c800f0f9e 0xba401b807b0fa5 0x2ffa01bc03b0f92) (w 0xde01b858709ca 0x3c3e78b8b0901 0x1f4a01bc0370fba 0x1f5a023c7b3008e)) (q (w 0x54201bc037000a 0x1f2c3ec867b0f7e 0xec3e4800f0f9e 0x7cc59b814080d7) (w 0x15a4288806b0466 0x1632035c03b0f92 0x1f24174806b17ae 0x1f5c2b485110076)))) (q (q (q (w 0xd5a035c48307b2 0x175421f80550d2a 0x1e61748b8680ab 0x1c442d482570e71) (w 0x1dd402a89db00f2 0x144423a83a1091e 0x1f2421f87d70ad2 0x1f1c4af40798076)) (q (w 0x12440b08445097e 0x1f4c20d84750eea 0x22ec61a84bc80f7 0x23fc3ef83870c1a) (w 0x1b9403d84890a8a 0x163439c81f10ce2 0x1f2c3ec85a90b26 0x1f243e9843f08ea))) (q (q (w 0xba45eb407b8076 0x1dd203ec03b0f92 0x5840b3860d0046 0x1ce41e584bf097a) (w 0x1e403e85a900f6 0x1f4c01d843f0f92 0x144401b847500d6 0x8e00287d70ad2)) (q (w 0x59c306801d060d 0xec3e484bf097a 0xf8c02a89da803b 0x16a439c801d07d2) (w 0xb4401d843f0f92 0x180c39a87310d4e 0x763eb85690a22 0x74171803b0f91))))) (q (q (q (q (w 0x1bc43cb8aba803b 0x176c398873305a2 0xec03a87c90bde 0x1f4c1ec84790906) (w 0x3c3e787cb003a 0x1f5c2b4851108ea 0xbac1158bd8803b 0x15a4288803b0f92)) (q (w 0x5bc2c9406b8fae 0x1f2403e822b0b52 0x11d43ba803b087e 0x1f4c3eb85690a22) (w 0x133400e802300d6 0x23b2035c037000a 0x1f5c01d87c90456 0x8c03582f5000a))) (q (q (w 0x133401b8005003a 0x8e5c58046803b 0x10bc25e808916c5 0x8c3ee40378b76) (w 0x3c3e780ad003a 0x141bf8054803b 0x1f3c00e88fa8047 0x24618400f801e)) (q (w 0x226418786cc8013 0x16ec098401d8c2a 0x22641ba801d0792 0x3a00ec4410c2a) (w 0x6c01dc285180a 0x3640b183ba808f 0x2de413d877f05ba 0x287c3338887157e)))) (q (q (q (w 0x17440d2883b14ca 0xa14007843f02d6 0x11c00e86150f66 0x960128784808f) (w 0x11e00e80470f15 0x11c02ac5d10269 0x2b3a00ec5cf003a 0x14245bf4047800a)) (q (w 0x141428bfe80d7 0x1d4203cc06b00eb 0x1424164407b8b9e 0x2254420407d850a) (w 0x1f4142800f0a36 0x4d203ac07900ea 0x1f60148079980a 0x16ec2f38bbd0239))) (q (q (w 0x15440898bf70b72 0x6c007807d00ee 0x1c8203ec285003a 0x745be40898b9e) (w 0x155c22984c68147 0x22ec3d980890146 0x1f630a807d087e 0x185448c84411549)) (q (w 0x110408f873a8113 0x1f400e8615061e 0x202044c08906f2 0x131c00783210796) (w 0x2bc142830f11ba 0x179c2fc86d30882 0x185400d808903ea 0x1d603e8075003a)))))) (q (q (q (q (q (w 0x10ec5f1811f0231 0x1d600e861500ea 0x1794187858b0a65 0x185400285d5050a) (w 0x22603e843f0103 0x74044802303e9 0xd5c53c408980fa 0x29c409680070012)) (q (w 0x1a4c2ad84c70726 0xa142f281f50a66 0x142ea843f1176 0x22403e801d0c2a) (w 0x185421f802a800f 0xa400d4007800e 0xa140074009800e 0x20bc01d8134803b))) (q (q (w 0x1d4003c0070012 0x11d438040098f76 0x1f345f780af097a 0x1834220875f0a62) (w 0x1b403d806d0522 0x17e448c8b9e8057 0x26641e2407b954a 0x2bc401384c7097a)) (q (w 0xe64580859f0b3a 0x1c6420c88af089e 0x14cc00180d3018a 0x11043af807b0196) (w 0x9e03b80050c1a 0x16440028c050271 0xac0078009004e 0xe60718038804f)))) (q (q (q (w 0x22606e80e70331 0x1442183811091 0x6e45c580268147 0x34e172882e815b) (w 0x2b4007802b14fa 0x6e408a82908057 0x1945018624815b 0x34606889808227)) (q (w 0x6e40568b8b1309 0x592015c02b107e 0x3f4610805d120e 0x2b632786f10206) (w 0xac07ec06d001d 0x644a541158522 0x3c305811511f2 0x34c00740198056))) (q (q (w 0x1ffa00cc0190056 0x64007801b0146 0x34e1d986028057 0x21a015c06d0055) (w 0x1ffc01588451026 0x212400288430036 0x6c015813b0032 0x6442480051086)) (q (w 0x6e064800e8033 0x144c5128a271299 0x1274597402b8ad2 0x1442140c9893e) (w 0x1ecc2db833a822b 0x17bc18c85dd000a 0x301400287b68233 0x4763708319001e))))) (q (q (q (q (w 0x2cea08fc7b30bb9 0x184403d890301ee 0xce421d81190f8a 0xc642ee811f0676) (w 0x3dc013896081ef 0x206408e41198d86 0x17742958bc30d92 0x46407b809d063e)) (q (w 0x104c0bd891881ef 0x31543e2860b0672 0x10f41fa86c30bba 0x46637083ed0632) (w 0x4640028c050dcd 0xa14275879a823b 0x3c08c80f70de6 0xc6400286e7023a))) (q (q (w 0x145440c800e81ef 0x2f0c36480050dce 0xc7c04e80f70a12 0x2f0c24341198bba) (w 0x177418f809d01ee 0x14ac5e18414823b 0x3dc04e831f0bba 0x17546348104823f)) (q (w 0x41600281e707ea 0x1b444181a5001d 0x41437083430232 0x14ac18f809d1786) (w 0xc6400286e70bba 0x14ac08e811f01ee 0x1bca04ec0f70bba 0x1b0c20d8ab31312)))) (q (q (q (w 0x1b8207bc09d04fe 0x3dc04e827f00ee 0x9fc36183ad001e 0x1b203bc6c9013a) (w 0x182c298899309ea 0x1b603b86c90bba 0x1b9c27580270de5 0x1e6c03686e1000a)) (q (w 0x1b6364809d04fe 0x1b404e827f04e5 0x2bc01c406d8d92 0x27403781bb0efa) (w 0x1b2403685dd0c26 0xc7404e841680ef 0x2ac3dd40f780da 0x1bca03bc07701ee))) (q (q (w 0x1dc363844109d6 0xddc1be8383008e 0xc7404e841100da 0xc74196404780da) (w 0x11c370809d00da 0x1de14e8aa2808f 0xd3a036c01500d9 0x126406440ab893e)) (q (w 0x3de289815e8193 0x3a01bc5b1006d 0x93400741058a62 0x476297800e8233) (w 0x3a08fc52d001d 0x90c007412b84a2 0x4c6120800e825b 0x3a034c069001d)))))))) (q (q (q (q (q (q (q (w 0x6bc007406780ce 0x3e0e8800e8277 0x14ca067c1b9019d 0x6e406541418372) (w 0x11e02383ec8197 0x11c2a8852b09b5 0x1b242ee809d063e 0x3f40a8c5cb008f)) (q (w 0x143738c0502bf 0x2b7c4da810c82c7 0x1b9c0d2809d008e 0x57c3dd86c7000a) (w 0x5e40a881630dc2 0x144314047808e 0x4362f38baa813b 0x46608c812d03d5))) (q (q (w 0x13020a8c60b11f9 0x29a0afc43f0c2e 0x12643bf40a7887e 0x144024163905e) (w 0x59e5988b3c82cb 0x11d421a833d0055 0xfd42ea8b5b01ea 0x3d619a89d88057)) (q (w 0x3f20b5cbfd08c5 0x32c082416f8702 0x334023417595ee 0x59a066c6370c4e) (w 0x11459e416787ea 0x536174814c808b 0x2de2020c0410089 0x197c13b4045910e)))) (q (q (q (w 0x15d43014179845a 0x44036417b85d6 0x5c023406d8016 0x5c2006c00d0026) (w 0x46426d8bc302e6 0x23f447c82930b72 0x47c2a885ef00da 0x5e24b881c8027)) (q (w 0x33a036c0090ff9 0x4bc08940318062 0x21a2067c869107a 0x2cec0064113980a) (w 0x46621d8a410cea 0x4be074849b0019 0xdca0b8c62b1275 0x2a640b84173978e))) (q (q (w 0x21400641718002 0x2c0088046810b 0x19740c5400b802a 0x46010808901f2) (w 0x5603380690bb9 0x262010c0f3008d 0x1a60ac80a1010a 0x28403483e50019)) (q (w 0x14dc1b240698256 0x1a9c3438b9a810b 0x1a60ac80688113 0x243c39a82071655) (w 0xba424185770c0e 0xf342b9844c8133 0x1c0c1d340a18906 0x2f1c4c540f38dea))))) (q (q (q (q (w 0xf3404c86e3095e 0xba459384710906 0xaac151823c8133 0x1bc41838309165a) (w 0x29dc39a87330d4e 0x8342eb40f988f2 0x1ba445a85aa82b3 0x5fe1e68483095e)) (q (w 0x113437484e71271 0x74a0c0c2e915d6 0x11c407986bf0d4e 0x173c45e4183964e) (w 0x342bf85a70313 0xe1c101877f1506 0x28407c80990712 0x409a883705d2))) (q (q (w 0x25cc4c98205025a 0x17bc2c3860b020a 0x4b600585d10246 0xf640c1847911a1) (w 0xba41ec80d28307 0x203c41b8183071a 0x20ec09a81230bde 0x17440968005149a)) (q (w 0x62e19787a88307 0xe43c68a8305cd 0xfd45b4818b0672 0x2bc1ad8177087a) (w 0x12ba0c5c00b0c6e 0x2cf2026c3d9009a 0x12bc19e86f51202 0x1754026c3d9009a)))) (q (q (q (w 0x62c1908475087a 0x5dc1ad8637015e 0x60e005812d0306 0x63609a85111075) (w 0x3e41c481810131 0x219c14e82e90142 0x1409185ef10d6 0x2c000817708ea)) (q (w 0x1a9c4eb81708133 0x218c37a805d05d2 0xf6428884af0e12 0x2bc01a809908ea) (w 0x5dc21e8637019a 0x140968183031a 0x1a9201ac00b0ba2 0x23ba04cc923015a))) (q (q (w 0x2d1c04c40ad81c6 0x17443b08837055a 0xab43d140cd8002 0x33601a80cc825b) (w 0x59a0b8c10515ed 0x248a090c1290242 0x482094c2ad169a 0xfd421e863716d2)) (q (w 0x142ea80cd0243 0x14440264035806a 0x2bc2e5886910e6 0x10f431b84750642) (w 0x1754002817706b6 0x172c1aa404d8016 0x13601a804d019b 0x127c24e83870019)))))) (q (q (q (q (q (w 0x2843c780f9164e 0x4a41748039053a 0x5dc31b8475015e 0x21a4437882b0806) (w 0x161c1aa800b000a 0xd601a804d0b96 0x136a026c49f1211 0x23e42dc8bc30062)) (q (w 0x1409040318aa2 0x32c01a40f98baa 0x14ac57b40358602 0x17a451d81ea8253) (w 0x14ac47c81170b72 0x182c07c88331302 0x48441e41178016 0x45e2ea8005022e))) (q (q (w 0xc6305852b0061 0x240c08c81330289 0xc42e7884d1066 0x2c305897303b2) (w 0x296052884e8243 0x4144c98b7f1061 0x32a090c60b0242 0x3fc42641678602)) (q (w 0x215408580ac8303 0x134027878310a2 0x11d421e85d5023a 0x42e2e78180815b) (w 0x2c0bb835b015a 0x29340b583e0815b 0x1d0408e88331076 0x10fc30686fb009e)))) (q (q (q (w 0x175400280ad1062 0xdbc35f812102ce 0x238c09180350bde 0xc426b40ad806a) (w 0x2b62e880ac8243 0x1c742fc86a70d05 0x12f41e5810f006e 0xf8c1f4800c821f)) (q (w 0x45e2e7811682d7 0x11d40b188b51835 0x293453f810f0d3a 0x1420d81171076) (w 0xab445d860d0602 0x13c28480f90ec2 0x4b208bc5d5087e 0x10fc08b8171149a))) (q (q (w 0x3e409a88310ec2 0x45e2e5800511ae 0x17d429585b91475 0x4842e78559109a) (w 0x174408b412d8c16 0x4d201ac0ad006a 0x2f7c00640ad8702 0x184424c815d0286)) (q (w 0x2f8c00b800c822f 0x62200bc6110152 0x161c0ba86d70452 0x2a657b852b0bde) (w 0x2a605480f90ec1 0x1d9c01287530e59 0x5c405489750bd6 0x2a657b852b006a))))) (q (q (q (q (w 0x26c27b84610241 0x2a409180f912ea 0xd40b88af70a56 0x1de402689748153) (w 0x1fda090c8010fda 0x17541ad81210696 0x4860548035036e 0x50e400845f1019)) (q (w 0xd2c4ca845f09ad 0xd405481210286 0x173c01240a98baa 0xf0c2f1861e804b) (w 0x1d4c086800d076e 0x43600584c5048e 0x13dc090c46117d5 0x182c21e8031021a))) (q (q (w 0x22b400e812d0136 0x436054843d006a 0x6da0a1c1430ff9 0x18c0674181887a) (w 0x342a981e50726 0x27f43c7849d093e 0x60422f89950a56 0x1fa430c843d000a)) (q (w 0x2a421e810d0286 0x4340a1801d006a 0x18e01a80a9087a 0xc4012800b00dd) (w 0x4b2012c01d0136 0xc427b80250242 0xd4456809b003a 0x334005806302ee)))) (q (q (q (w 0x96005806302ee 0x1343bc83d91241 0x1072031c80b100a 0x14459e833d140a) (w 0x11d41ec83390236 0x200c28588010642 0x2004405880500c6 0xd6c0bb85d5000a)) (q (w 0x2c21e83f516d2 0x264c26a822880c7 0x3e4031860f174e 0x18e012803506b6) (w 0x2704395821302ad 0x7dc2a083110e82 0x26c40ad85fd05f2 0x1be0058513059e))) (q (q (w 0x40c2418c750c99 0x2d1c232845913f6 0x1941ec880f0ec2 0x1bc490877e8137) (w 0x293428983d90136 0x17bc00281351076 0x22b42e884cd0c1e 0x7401a802500c6)) (q (w 0x1be01a8063115a 0x1b7a04dc56901a5 0x18c3f4806300de 0x1be01a88a080c7) (w 0x1344fd87ed0f19 0xac3c240a988ea 0x10f42b4804b0b9e 0x14054844914c2))))))) (q (q (q (q (q (q (w 0x1f6c057835b02ee 0x18c00580f90c6e 0x7403188e3004a 0x16a012c06300de) (w 0x332025c1a50c72 0x2212012c063004a 0x1ef202dc493092e 0x22a031c4bd006e)) (q (w 0x13c08e80630932 0x11a446b88c11176 0x129407c875b0ffa 0x18e21f85d5000a) (w 0x38c3fe83290461 0x236c3bc873d01fe 0x256c0ff8509023a 0x129446b88c1009e))) (q (q (w 0x18c405843f0baa 0x172c01a8025003a 0x1be01b84ec80c7 0x16e4270817d049d) (w 0x1a4c2fa83930542 0x204032855b098e 0x342ea804f0282 0x10fc30d806f092e)) (q (w 0x3e45a388bb000a 0x5a416786928103 0x1bc24b800d0102 0x186c21f80051176) (w 0x1be01280630fd6 0x40a040c0f91159 0x17d40608541150a 0x10fc0bb80370ffa)))) (q (q (q (w 0x22ec00288050ad2 0x16c45640378016 0x144c0a083dd006e 0x13c4058005100a) (w 0x1ab402f843f0baa 0x230404081ff0e7a 0x172c21f84a511ae 0x9401a806300de)) (q (w 0xae40c2824e806f 0x1943d987611066 0x2402c8b47003a 0xf9c263816901f2) (w 0x10fc0538023001a 0x18e01280370c2e 0x164031846917d5 0x131c3d981690012))) (q (q (w 0x29c011800d07ce 0x9401b8617087e 0x9401b87b312ea 0x18ac4d04025806a) (w 0x40c23d80dd00ba 0x1a9c1ec832b0112 0xd64c886f50ca2 0x138c10383d302e5)) (q (w 0x29dc18388f50962 0x22d435286f5126a 0x191c3278651110e 0xf4c258403785d2) (w 0x241c3528af50de2 0xba44bd8307131a 0x1be00580d480c7 0x26c2040c00b06f9))))) (q (q (q (q (w 0x2c4b940898016 0x2a600581108117 0x27a066c00b03ed 0x272451c400b8016) (w 0x27e28e8569034a 0xfd414d87a11885 0x10f400e88ac819f 0x35600e880081a7)) (q (w 0x203c41b80871075 0x174421e8005106a 0x34c21f843d0fd2 0x19bc168804a81a7) (w 0x264437a86ef13ae 0x14407883501e2 0x6844e4404b9076 0x153a07bc0f7044e))) (q (q (w 0x20242c6832308f2 0x1c4c3a584e30952 0x4361ec86b30dd6 0x71a088c5d10095) (w 0x44208dc1a1158e 0x25ac2054111887a 0x10f408887e88243 0x34e01280d3087e)) (q (w 0x203c00e80350ff9 0x2bc01a4111906e 0x219c40f83f50826 0x179201ac00510c6) (w 0xd441a412d823a 0xd600288050ba2 0x2cf419e8b4913cd 0xcac37680d912aa)))) (q (q (q (w 0x50e1fa83d91322 0x431b80870ff9 0x201c174809a82af 0x14440a1409b8a6a) (w 0x44601281110baa 0x26c08880af02ad 0x34c01a83d90a22 0x4462e8801d004a)) (q (w 0x62c3b682ad0131 0x18da0a1c86b104e 0x1f040a18157815e 0x44600e81111016) (w 0x26c44080871141 0x4b43d483d90a22 0x9401a81110c3a 0x7425280d30baa))) (q (q (w 0xb40558080806b 0x17542b0402d809a 0x1407883f507b2 0x12c06081368103) (w 0x364067404b8102 0xe40d2878d007e 0x1443380650baa 0x1ea402587c102ae)) (q (w 0x34c01280350096 0x3640678782806b 0x208c4eb8b1d15e6 0x13c45f884f05d2) (w 0x1754002811d025a 0x47407f40398216 0x2152025c5d5009e 0x1fa201cc04b0072)))))) (q (q (q (q (q (w 0x1b7c2ea811d009e 0xe606980350072 0xe601c803511c5 0x1aa401f877b0125) (w 0x175430785e5034a 0x55c002884f07ea 0xfc1c08800807f 0xfe002884f10aa)) (q (w 0x2e54d805b0015 0x238c1fa803f0826 0xe4032803501a6 0x135c02788e2807f) (w 0x34c2ea803f0282 0xfe0028039006a 0x43c23a81c102c5 0x8dc30680050836))) (q (q (w 0x1c45685690ba2 0x1407887c100aa 0xe401f87e90046 0xd447180d3006a) (w 0xd600e880c800f 0x740b8843d1159 0xd600385cb006a 0xe6002801d1009)) (q (w 0x173c430822901f1 0x1b7c003852b0b96 0xc201fc0070a56 0x264c41e8981059a) (w 0x1b7c2e585d10c32 0xd401f86191326 0xd64ba8031800e 0xd42958af71141)))) (q (q (q (w 0x22b40188007087a 0x11d403b40318062 0x1743c880630c56 0x223408180d901ba) (w 0x6ac43782e9006e 0xb45de40358b96 0x3d42d788770f1e 0xd40578adf0b96)) (q (w 0x14fc000843d0baa 0x10f40b888e3000a 0x18c02e8b8e805b 0x1744000883705d2) (w 0x2f441b8062806b 0xd600080350182 0xa844c082af06a9 0xb43f4802d006a))) (q (q (w 0xb618080cb0f66 0x10f4003830102e9 0x1c01687f70062 0x1b7a01ac031004a) (w 0x940038035005a 0x247426140078062 0x11fc4a1810306be 0x965d180df0172)) (q (w 0x1bd405989c31645 0x194416a834910fe 0xb6080887d0c8e 0xc63b68ba10ed1) (w 0x1d343a48ba10e89 0x3ac5d140358e86 0x209c4358024806f 0x172c2af8872804b))))) (q (q (q (q (w 0xfe00386b9000a 0x12bc37a865116e5 0x1c00c847f07b2 0x12c01288668097) (w 0xc40038019000a 0x9600280070032 0x640028037109d 0xec4004031800e)) (q (w 0x9401887648097 0x94471803f004b 0x1c00c86b8804b 0xfe2e5876e8063) (w 0x1400e80371009 0x1d406540378062 0xc40a3806d006e 0x172c01284a511ae))) (q (q (w 0x1c00c88e2806f 0x3ac0a64055894a 0xde012803700aa 0x258a02ac3810271) (w 0xfe003803f00ea 0x143b480430ec5 0x9401f875b000e 0x644254025806e)) (q (w 0xfe6178800806f 0x1c01b8005003a 0xb74066803480b7 0x56c075838507be) (w 0x183c072878708fe 0x213c43483d9059e 0x1c01b8025000a 0x301401b403580b6)))) (q (q (q (w 0xfc01a805b000e 0xd60038037000a 0xd4433803b1015 0xd60038037000a) (w 0x10c0028bf5109d 0x224098800e8077 0xec01a403f823a 0x32a01ac007006e)) (q (w 0x4cc39d403b8012 0x5401f405b80f6 0x26f434683f309b2 0x16d44618899098e) (w 0x4b4099813b0b62 0x183402d86cd0112 0x1b4c3ed84410c4e 0xd402c80250076))) (q (q (w 0x294021806c802b 0x1640128005094a 0xdc0a38015006a 0x216200ac5cb000e) (w 0x3ac48640258702 0xee00e873c806b 0x674343837b001d 0x11fc4a089a30db6)) (q (w 0x18401d812b01aa 0x54082803500a6 0x3e01880390686 0x1cf423f80610059) (w 0x740188801100e 0xb601880eb0002 0x1ccc16e8b070441 0x1b644558083033a))))))))) (q (q (q (q (q (q (q (w 0x11fc4a080a91346 0x74400880d0eb6 0x5409580310686 0xd400e8778806b) (w 0xc41a187e5005a 0xe400780b9015e 0x182c30c880c801f 0x173c0a88802805b)) (q (w 0x3c150801d101a 0x23e44ba400f802a 0x1b4269801d0b62 0x414016800f00b2) (w 0x3e2e885cb002a 0x19c2bf83e506b1 0x22c034800d0106 0x235c095807312da))) (q (q (w 0x1d943c1874508ea 0x28845e984230b96 0x41400383431746 0x213c32780eb002a) (w 0x1a4436c873f000a 0x20c40078031027e 0x4fc34886d90e7e 0x2f0a00ec031001e)) (q (w 0x134a016c8f90b72 0x9c2a880131186 0x238c00a8105000e 0xc2003c01d094a) (w 0x1092003c0070296 0x54003860b0b96 0x229a003c031001e 0xc423f800701d6)))) (q (q (q (w 0x4e2e58112801f 0x14427807d1009 0x1c0188c05002a 0x4bc51e800c802b) (w 0x762208b3b01d2 0xc400380150025 0x1c0b3800f000a 0x3e0ae801c800f)) (q (w 0x3a009c3eb0019 0x243ff400f8c2e 0x76036883c802b 0x45a00ac0151095) (w 0x10ec00b40319506 0x2c9419886bc802f 0x1da201acc210d2e 0x20c201cc869014a))) (q (q (w 0x2c840a9403b803a 0x1c07e403f806a 0x1e44026835a8087 0x278c4f2878f01b2) (w 0x21a402181a500ca 0x13640682e9000a 0x134029c0070f75 0x16e06380f4809b)) (q (w 0xfa005c00b1205 0x3cc08d86971842 0x22d433586a50dea 0x191c326864f0ca2) (w 0x55c081403f8a2a 0x21ac433880b007e 0x19431788270eda 0x3c41fa80db0baa))))) (q (q (q (q (w 0x1c002843d0252 0x213c52e8854807f 0x3c401f800b1002 0x134002843d0252) (w 0x2e00387bb0086 0x6c308811f0059 0x14089401b800e 0xfe00580370086)) (q (w 0x1c32080c50d99 0x1eec0aa8048809b 0x1eec617405d800e 0x19400280f10ce6) (w 0x3014433800707b2 0x1743ac800508fe 0x2c01b80050086 0x18ea005c03f009a))) (q (q (w 0x5ac18b403f856a 0x16e003805a809b 0x29dc18387551595 0x22d435286f502f6) (w 0x5fc323864f0ca2 0x18605b806280bb 0x279408186f70021 0x40d2851500ba)) (q (w 0x17600382e900ca 0x1bc43aa8af509a1 0x29ec00889070cda 0x69403280010206) (w 0x8fa031c0070a2a 0xd40f683db0cfe 0x46c31281c70962 0x194445a866b0dea)))) (q (q (q (w 0x19400086470c9a 0x402033c515034a 0x119c032806700c6 0xac0108a6680c7) (w 0x1c1fa80da8043 0x17429b82d68057 0x119c030405d8a2a 0xac3b48a6d0132)) (q (w 0x1862f7805d013a 0x213c01f802b0ec9 0x400284cd00c2 0x186005843d0086) (w 0xad453689290ed9 0x3642f782e91876 0x1843d9808f0292 0x10c2ea80050016))) (q (q (w 0x16d406d4061800e 0x17441f86170bca 0x1334295803f0ec6 0x1c00288430016) (w 0x19e03080430146 0x20fc02ec05d0085 0x18442180670882 0x186002800b099a)) (q (w 0x2014031802b0eb5 0x1ecc1a58801100e 0x2c266843d0baa 0x1840218587000a) (w 0x1a63dd87fe80cf 0x19e003806100ce 0x1e32015c43d0055 0x18c3b6406d8c5e)))))) (q (q (q (q (q (w 0xac036802110d6 0x17541fa84cd130e 0x10f402d800501e2 0x1e0a015c1a50016) (w 0x15a450982f30042 0xfd40d2802b10aa 0x3c421e805b0baa 0x18bc4274021800a)) (q (w 0x17541fa802110ce 0x8621e800501e2 0x15a43bc82f31425 0x5944058051034a) (w 0x175401087bb0292 0x14078843d00b6 0x1840218067000e 0x86003806100d2))) (q (q (w 0x213c344800f0f0d 0x10c1228005180a 0x562007c2e90042 0xe140d383af045a) (w 0x29b403287a309f6 0x17bc075800f180a 0x2c02180050042 0x132007c58705d2)) (q (w 0x1da43a4809710ee 0x26a4362870b08ea 0x146028867109e 0xba4005824501d6) (w 0x11043ac400b800e 0xba400782450016 0x2e0218021000a 0x82007c7bb1009)))) (q (q (q (w 0x140078043180a 0x2cd2005c0070016 0xc8c06b400f806a 0x2cd400786bd0dd6) (w 0x861748a9708c2 0x49419183d30721 0xa9435e854b0dd6 0xac40078c270042)) (q (w 0x2a5c2308923166a 0x2b8c2bc400f85d2 0x2b940bc8a53034a 0x8dc386808511ea) (w 0x2a74076402191ea 0x22d435280208057 0x2c94323864f110e 0x12b427187970056))) (q (q (w 0xd6068802c8043 0x2c2958b15107a 0x22240bc404d800e 0x11743df86bd00ae) (w 0x1bd4337801080a3 0xc5402880210066 0x27945ea80dd01ce 0x21bc0d285150142)) (q (w 0xba454b806510d2 0x182c01a4011800e 0x14ac00284cd0022 0x10c02680070016) (w 0x44024880c8023 0x4600080070f76 0x2c266805d0269 0x14c46240338b92))))) (q (q (q (q (w 0x4600880330016 0x192c37887970055 0x2292015c6a10d4a 0xc1c37a81d713ae) (w 0x1440158021001e 0x2a5c0508225045a 0x69403282e91192 0x133402180f1000e)) (q (w 0x20ec002886710d6 0x1eec405400f8016 0x2042007c007001e 0x4008800f0016) (w 0x3f400580ac801f 0x1c0b74011800e 0x2a6461981a28043 0x221c45a864b0de2))) (q (q (w 0x2a5c34e86a10d4a 0x27411b82e911ea 0x1c07e80110042 0x1ff2008c001001e) (w 0x86003800b0f76 0x115422e81271425 0xc5406e85b28057 0x42414640338242)) (q (w 0x1a6433c8653057a 0x2fc05a820b1376 0x43403884790066 0xd041a3822f0056) (w 0xe7c49080f7013e 0x69440383d900ca 0x13343dd80070ad2 0x161c00280f10246)))) (q (q (q (w 0x842e480070042 0xac02988048057 0x118409b402b800a 0xac3dd875b0176) (w 0x402180070042 0x30a007c011001e 0x1c0624011800e 0xae00380c68043)) (q (w 0x3ba019c00700dd 0x1c4c24035800e 0xe0038002809b 0x23a024c0070091) (w 0x1c0684051800e 0x15e002884e800f 0x2c30580070059 0x3c4188c030a56))) (q (q (w 0x1e00788550016 0x20f2016c9e30f05 0x1a00dc00b0036 0x114323405b8f66) (w 0xa403c801a808b 0x6e00587990032 0x2c2e48c05105d 0x1762e481348053)) (q (w 0x6c00580430052 0x40a00dc00700b6 0x1aea014c091008a 0x126421f8029007a) (w 0x69403289e30f1a 0x6c41d80070086 0x219a003c2e90016 0x1e00d8007000a))))))) (q (q (q (q (q (q (w 0x6c00380531015 0x21240058656800f 0x15a003c01b000e 0x3c02180070702) (w 0xa602988008037 0x23d200dc00f0036 0xe405d806513aa 0x2c11b8381106a)) (q (w 0xe60218007001e 0x2ec27789b90e05 0x10fc24c803d0eb6 0xf60048065034a) (w 0x19401e8b090ef1 0x20140d285690a26 0xe401d88d70012 0x10c003800f0016))) (q (q (w 0x41c146400f8036 0x3e002800e8073 0x10c005838100b9 0x1ff201ec007001e) (w 0x1724007404580a6 0x3e005803d008a 0xf608a8381029d 0x1e640a380550039)) (q (w 0x3c021803d000a 0x6e00580070036 0xf400d8c05003d 0x1c0058043000a) (w 0x2ba44fc4007801e 0xf94009400b80be 0xac023400f812a 0x1c4a440118022)))) (q (q (q (w 0x6e0038c068027 0x7602180070099 0x17f200fc04d0085 0x32420985570042) (w 0x182c1fa843d0f22 0x279406c801b1062 0x171c42b8065005a 0x215442682e9034a)) (q (w 0x744008005109e 0x6e02980070086 0x6c015c5050085 0x1400e884f109a) (w 0x6e00e8029000e 0x1c00d801f107d 0x7602181550037 0x7440580491019))) (q (q (w 0x7e5fa801a803b 0x4e029801d0026 0x10c00f83971009 0x14c00280130036) (w 0x6a429e889c8027 0x220c4bd8c390c8e 0x3ac1a1850d15f6 0x214440b884d05d2)) (q (w 0xc3b28005109e 0x4c42b801b0c16 0x213c42a804b000e 0xe009801b000a) (w 0x14427802b1099 0xa400380130006 0x4c42685c70026 0x1c00989a7000e))))) (q (q (q (q (w 0x1c01887668007 0x240c01081448027 0x1d1c11a800a8037 0x4c51f81610176) (w 0x6c41989e30f0a 0x694390850900ca 0x10c45d843f16fe 0x200c420885f0c22)) (q (w 0x2e00380030012 0x1c005800510b1 0x10a005c00710c2 0x4e0028859180a) (w 0x239a005c0070016 0x200c01f876700a2 0x1402988590086 0x1c420800b0006))) (q (q (w 0x2c00380128017 0x4e02988028017 0x8c01a80a70019 0x6e4e580e0801b) (w 0x10403f8249001d 0xe6c008816d1186 0x4641e480331602 0x51454d8ab31206)) (q (w 0x1c3088be307ea 0x14f401c8ae4801f 0x8941a380b10c56 0x287455380fb030e) (w 0x19ac37f864f0c4a 0x194345868f0d22 0x20dc3b086cf034a 0x38c1748001026a)))) (q (q (q (w 0x3e21d800e8003 0x4f400785cd0001 0x235c021800d0012 0x224a000c003094a) (w 0x3e25288d7001e 0x1d0411a801b1439 0x57c0d2806502c2 0x173424c8135087e)) (q (w 0x40078499002e 0x2c1748043001a 0xc25288d70012 0x129446b80090092) (w 0x235c00c806b0006 0x2c2e38003094a 0x260a0804e8003 0x14424843f0baa))) (q (q (w 0x2c021808d000e 0x9a000c0010006 0xc2e38059000e 0x6000841b0016) (w 0x1834369802100f5 0x2974000400b8882 0x10a006c5cd026a 0x42c380590012)) (q (w 0xc21f85d5000a 0x940004009800e 0x10c2e38007001f 0x260048011800a) (w 0x2442085c7006e 0x5042f24009800e 0x14c002802f0baa 0x161c25288d7117e)))))) (q (q (w 0x240008043002a 0x4a00ac0070006 0x5400485c7000e 0x1c002800e8013) (w 0x3e00888d6800b 0xc00085870015 0x1294007800b800e 0x1464006400f8006)) (q (w 0x40078043000a 0x235c005803a8003 0x2400184a5028e 0x44a440038002) (w 0x2980070006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u91 := (R u27 Z1341 27)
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
  have good : Claims4 f s2693867 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4070,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1112 85),Z2112,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z333,(R u124 (R u92 Z1433 92) 124),Z2389,Z3563⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1606,Z2643,Z3791⟩,⟨Z896,(R u101 Z1896 101),Z2851,Z3971⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1180,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3318⟩,⟨(R u65 Z437 65),Z1500,(R Z2432 u127 127),Z3616⟩,⟨(R Z670 u69 69),Z1712,(R u124 Z2675 124),Z3861⟩,⟨Z943,Z1958,Z2899,Z3991⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4125,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1214,(R u124 Z2261 124),Z3415⟩,⟨(R u12 Z475 12),Z1530,(R Z2484 u110 110),Z3665⟩,⟨(R Z748 u16 16),(R u36 Z1771 36),Z2753,Z3907⟩,⟨Z1001,(R u101 Z1997 101),(R u121 Z2943 121),Z4010⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4146,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1288,Z2342,Z3501⟩,⟨(R u12 Z517 12),Z1556,(R Z2592 u122 122),Z3747⟩,⟨Z812,(R (R u36 Z1839 36) u44 44),Z2802,Z3950⟩,⟨(R u85 Z1065 85),Z2045,(R u124 (R u92 Z3097 92) 124),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4074,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),(R u58 Z2137 58),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R Z349 u69 69),Z1447,(R u63 Z2398 63),Z3572⟩,⟨(R Z640 u5 5),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2647,Z3821⟩,⟨Z906,(R u37 Z1907 37),Z2866,Z3975⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4096,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1190,Z2201,Z3323⟩,⟨(R u65 Z449 65),Z1506,(R (R Z2456 u44 44) u64 64),Z3620⟩,⟨(R Z692 u16 16),(R u36 Z1726 36),(R u124 Z2682 124),Z3875⟩,⟨(R u27 Z954 27),(R u37 Z1969 37),Z2908,Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4129,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1218,(R u37 Z2291 37),Z3433⟩,⟨Z495,Z1539,(R u121 Z2516 121),Z3672⟩,⟨Z754,Z1785,Z2773,Z3911⟩,⟨(R Z1015 u28 28),Z2009,(R u58 (R u57 Z2952 57) 58),Z4019⟩⟩,⟨⟨⟨Z179,Z4152,Z179,Z179⟩,(R u92 Z1317 92),Z2348,Z3510⟩,⟨(R u12 Z521 12),(R u63 (R u27 Z1560 27) 63),Z2604,Z3758⟩,⟨Z819,(R (R u36 Z1843 36) u44 44),(R u63 Z2811 63),Z3954⟩,⟨(R u85 Z1073 85),Z2052,(R u121 Z3138 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),(R (R Z2164 u110 110) u122 122),Z3304⟩,⟨Z400,(R u85 Z1481 85),Z2404,Z3578⟩,⟨Z647,Z1656,(R u36 Z2653 36),Z3826⟩,⟨Z925,Z1931,Z2882,Z3981⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4115,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1196,Z2218,Z3331⟩,⟨(R u12 Z460 12),Z1514,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3652⟩,⟨Z700,Z1756,(R u124 Z2691 124),Z3884⟩,⟨Z969,(R u37 Z1973 37),(R u121 Z2935 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4135,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1227,(R u101 Z2322 101),Z3439⟩,⟨Z505,Z1543,(R Z2564 u49 49),Z3715⟩,⟨Z772,Z1810,Z2790,Z3940⟩,⟨Z1038,Z2019,(R u58 (R u57 Z2956 57) 58),Z4024⟩⟩,⟨⟨⟨Z287,Z4159,Z287,Z287⟩,(R Z1339 u122 122),Z2354,Z3517⟩,⟨(R u27 Z532 27),(R u63 (R u27 Z1571 27) 63),(R (R Z2618 u49 49) u59 59),Z3762⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1882 37),(R u63 Z2815 63),Z3961⟩,⟨(R u21 Z1080 21),(R Z2059 u100 100),(R (R Z3182 u61 61) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4086,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1167 85),(R (R Z2169 u110 110) u122 122),(R u124 Z3308 124)⟩,⟨Z404,(R u85 Z1488 85),Z2415,Z3603⟩,⟨(R Z665 u69 69),(R u101 (R u65 Z1692 65) 101),Z2660,Z3830⟩,⟨Z931,(R u101 Z1937 101),Z2893,Z3987⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4119,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1201,Z2222,Z3339⟩,⟨(R u12 Z471 12),Z1519,Z2471,Z3658⟩,⟨(R Z722 u110 110),(R Z1761 u100 100),(R u101 (R u85 Z2736 85) 101),Z3900⟩,⟨Z989,(R u101 Z1987 101),(R u121 Z2939 121),Z4006⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4141,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u121 Z1268 121),Z2333,Z3452⟩,⟨Z512,Z1547,Z2586,Z3722⟩,⟨Z805,(R Z1815 u100 100),Z2794,Z3944⟩,⟨(R u85 Z1060 85),(R u36 Z2028 36),(R u124 (R u92 Z3085 92) 124),Z4028⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R u63 Z2385 63),Z3524⟩,⟨(R u12 Z567 12),Z1587,Z2636,Z3783⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),Z2829,Z3966⟩,⟨(R u85 Z1107 85),(R u121 Z2100 121),(R (R Z3207 u110 110) u122 122),Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4071,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1128,Z2117,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z334,(R u124 (R u92 Z1435 92) 124),(R u63 Z2390 63),Z3564⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z1627 u16 16) u28 28),Z2644,Z3792⟩,⟨Z897,(R u101 Z1898 101),(R Z2856 u127 127),Z3972⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4091,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,(R (R Z2195 u44 44) u59 59),Z3319⟩,⟨(R u65 Z440 65),Z1501,(R Z2434 u127 127),Z3617⟩,⟨Z671,(R u36 Z1723 36),Z2677,Z3866⟩,⟨(R u27 Z944 27),(R u37 Z1959 37),Z2900,Z3992⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4126,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1215,(R (R Z2271 u76 76) u100 100),Z3417⟩,⟨Z484,Z1532,(R Z2485 u110 110),Z3666⟩,⟨(R Z749 u16 16),(R u36 Z1773 36),Z2764,Z3908⟩,⟨(R Z1011 u28 28),(R u101 Z1998 101),(R u121 Z2944 121),Z4013⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4148,(R u36 Z160 36),(R u36 Z160 36)⟩,(R (R Z1309 u25 25) u28 28),Z2343,Z3505⟩,⟨(R u27 (R u12 Z518 12) 27),(R u63 Z1557 63),(R Z2593 u122 122),Z3749⟩,⟨Z813,(R (R u36 Z1840 36) u44 44),Z2803,Z3951⟩,⟨(R u85 Z1066 85),Z2046,(R u124 (R u92 Z3098 92) 124),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4075,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1132 21),(R (R Z2139 u41 41) u44 44),(R u124 Z3301 124)⟩,⟨(R Z352 u69 69),(R u21 Z1449 21),(R u63 Z2399 63),Z3574⟩,⟨(R Z643 u5 5),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2648,Z3823⟩,⟨Z908,(R u37 Z1909 37),Z2869,Z3976⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4099,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1191,Z2205,Z3325⟩,⟨(R u65 Z450 65),Z1511,(R (R Z2457 u16 16) u44 44),Z3644⟩,⟨(R Z694 u16 16),(R u36 Z1727 36),(R u124 Z2684 124),Z3880⟩,⟨(R u27 Z956 27),(R u37 Z1970 37),Z2909,Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1220,(R u101 Z2316 101),Z3434⟩,⟨Z502,Z1540,Z2537,Z3680⟩,⟨Z755,Z1791,Z2775,Z3913⟩,⟨(R u92 Z1017 92),Z2011,(R u58 (R u57 Z2953 57) 58),Z4020⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4154,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u92 Z1325 92),Z2349,Z3512⟩,⟨(R u27 (R u12 Z522 12) 27),(R u63 Z1562 63),Z2613,Z3759⟩,⟨Z823,(R (R u36 Z1844 36) u44 44),Z2812,Z3955⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2053,(R u121 Z3150 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4083,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1158 85),(R (R Z2166 u110 110) u122 122),Z3305⟩,⟨Z401,(R u85 Z1482 85),Z2409,Z3579⟩,⟨Z648,Z1659,Z2654,Z3827⟩,⟨Z927,(R u101 Z1932 101),(R Z2884 u64 64),Z3982⟩⟩,⟨⟨⟨Z87,Z4116,Z87,Z87⟩,Z1197,Z2219,Z3333⟩,⟨(R u12 Z462 12),Z1515,Z2466,Z3653⟩,⟨Z709,Z1757,(R Z2696 u100 100),Z3885⟩,⟨Z972,Z1983,(R u121 Z2936 121),Z4002⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,Z1228,(R Z2325 u110 110),Z3445⟩,⟨(R Z506 u76 76),Z1544,Z2574,Z3716⟩,⟨Z774,Z1811,Z2791,Z3941⟩,⟨(R u21 Z1044 21),(R u36 Z2022 36),(R u124 (R u121 Z3027 121) 124),Z4025⟩⟩,⟨⟨⟨Z288,Z4163,Z288,Z288⟩,(R u27 Z1358 27),Z2355,Z3519⟩,⟨Z551,(R u63 (R u27 Z1572 27) 63),(R Z2619 u59 59),Z3763⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R u63 Z2823 63),Z3962⟩,⟨(R u21 Z1085 21),(R Z2060 u100 100),Z3186,Z4045⟩⟩⟩,⟨⟨⟨⟨Z35,Z4087,Z35,Z35⟩,(R u85 Z1168 85),Z2170,(R u124 Z3309 124)⟩,⟨Z405,(R u85 Z1490 85),Z2417,Z3613⟩,⟨(R Z666 u69 69),(R u101 (R u65 Z1698 65) 101),(R u36 Z2663 36),Z3831⟩,⟨Z932,(R u101 Z1938 101),Z2894,Z3988⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4120,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1202,Z2250,Z3341⟩,⟨(R u12 Z472 12),Z1525,Z2479,Z3660⟩,⟨(R Z723 u110 110),(R Z1762 u100 100),(R u101 (R u85 Z2742 85) 101),Z3901⟩,⟨Z990,(R u101 Z1988 101),(R u121 Z2940 121),Z4007⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4142,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u121 Z1271 121),Z2339,Z3467⟩,⟨(R u12 Z513 12),Z1550,(R Z2588 u122 122),Z3724⟩,⟨Z806,(R u36 Z1830 36),Z2796,Z3946⟩,⟨(R u85 Z1061 85),(R u36 Z2029 36),(R u124 (R u92 Z3087 92) 124),Z4029⟩⟩,⟨⟨(R Z326 u5 5),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2386,Z3525⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z1601 u91 91) u127 127),Z2639,Z3784⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),Z2838,Z3967⟩,⟨(R u85 Z1108 85),(R u121 Z2102 121),(R (R Z3209 u110 110) u122 122),Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4072,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,Z2135,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z335,(R u124 (R u92 Z1438 92) 124),(R u63 Z2392 63),Z3568⟩,⟨Z618,(R (R Z1628 u28 28) u64 64),Z2645,Z3810⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),(R Z2858 u127 127),Z3973⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1187,(R (R Z2196 u41 41) u59 59),Z3321⟩,⟨(R u65 Z443 65),Z1503,Z2435,Z3618⟩,⟨Z688,(R u36 Z1724 36),(R u124 Z2678 124),Z3868⟩,⟨(R u27 Z945 27),(R u37 Z1960 37),Z2906,Z3995⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4127,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1216,Z2276,Z3418⟩,⟨Z491,Z1533,Z2486,Z3668⟩,⟨Z751,(R u36 Z1774 36),Z2767,Z3909⟩,⟨(R Z1013 u28 28),(R u101 Z1999 101),(R (R u121 Z2945 121) u122 122),Z4014⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4149,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u92 Z1315 92),Z2344,Z3506⟩,⟨(R u12 Z519 12),(R u27 Z1558 27),Z2594,Z3752⟩,⟨Z817,(R u36 Z1841 36),Z2804,Z3952⟩,⟨(R u85 Z1068 85),Z2047,(R u124 (R Z3099 u122 122) 124),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4077,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),Z2145,(R u124 Z3302 124)⟩,⟨(R Z378 u16 16),(R (R Z1470 u25 25) u61 61),(R u63 Z2401 63),Z3575⟩,⟨(R Z644 u5 5),(R u92 Z1643 92),(R u36 Z2650 36),Z3824⟩,⟨Z922,(R u37 Z1913 37),(R Z2880 u64 64),Z3977⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1193,Z2211,Z3327⟩,⟨Z455,Z1512,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3645⟩,⟨(R Z697 u16 16),(R u36 Z1728 36),Z2686,Z3881⟩,⟨Z959,(R u37 Z1971 37),Z2910,Z3999⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4133,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1221,(R u101 Z2317 101),Z3436⟩,⟨Z503,Z1541,Z2541,Z3707⟩,⟨Z759,Z1808,Z2777,Z3914⟩,⟨(R u92 Z1020 92),(R u36 Z2016 36),(R u58 (R u57 Z2954 57) 58),Z4021⟩⟩,⟨⟨⟨Z284,Z4155,Z284,Z284⟩,(R u92 Z1326 92),Z2352,Z3514⟩,⟨(R u27 Z528 27),(R u63 Z1563 63),(R (R Z2615 u49 49) u59 59),Z3760⟩,⟨(R Z824 u76 76),(R u37 Z1873 37),Z2813,Z3957⟩,⟨(R u21 Z1077 21),Z2057,(R Z3155 u127 127),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1159 85),(R Z2167 u122 122),Z3306⟩,⟨Z402,(R u85 Z1484 85),Z2412,Z3591⟩,⟨Z651,(R u37 (R u1 Z1666 1) 37),(R u36 Z2657 36),Z3828⟩,⟨Z929,(R u101 Z1934 101),(R Z2885 u64 64),Z3983⟩⟩,⟨⟨⟨Z88,Z4117,Z88,Z88⟩,Z1199,Z2220,Z3335⟩,⟨(R u12 Z463 12),Z1516,Z2468,Z3654⟩,⟨(R Z720 u110 110),Z1758,(R u37 (R u21 Z2710 21) 37),Z3886⟩,⟨Z981,(R u101 Z1985 101),(R u121 Z2937 121),Z4003⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4137,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1229,Z2330,Z3447⟩,⟨(R Z507 u76 76),Z1545,Z2579,Z3719⟩,⟨Z775,(R Z1813 u100 100),Z2792,Z3942⟩,⟨(R u21 Z1048 21),(R u36 Z2023 36),(R u124 (R u121 Z3028 121) 124),Z4026⟩⟩,⟨⟨Z293,(R (R u27 (R Z1362 u25 25) 27) u28 28),Z2382,Z3521⟩,⟨Z556,(R u63 Z1573 63),Z2626,Z3764⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R u63 Z2824 63),Z3963⟩,⟨(R u85 Z1103 85),(R u121 Z2093 121),(R (R Z3205 u110 110) u122 122),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4088,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1170 85),(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3314 u127 127)⟩,⟨(R u1 Z408 1),(R u85 Z1493 85),Z2421,Z3614⟩,⟨(R Z668 u69 69),(R u101 (R u65 Z1703 65) 101),(R u36 Z2666 36),Z3832⟩,⟨Z936,(R u101 Z1941 101),Z2897,Z3989⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4122,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1205,(R u124 Z2252 124),Z3384⟩,⟨(R u12 Z473 12),Z1526,(R Z2482 u110 110),Z3661⟩,⟨Z724,Z1765,(R u101 (R u85 Z2745 85) 101),Z3903⟩,⟨Z995,(R u101 Z1995 101),(R u121 Z2941 121),Z4008⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4143,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u121 Z1280 121),Z2340,Z3488⟩,⟨(R u27 (R u12 Z515 12) 27),Z1553,(R Z2589 u122 122),Z3742⟩,⟨Z807,(R u36 Z1831 36),Z2797,Z3947⟩,⟨(R u85 Z1062 85),(R u36 Z2030 36),(R u124 (R u92 Z3088 92) 124),Z4030⟩⟩,⟨⟨Z331,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2387,Z3545⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z1602 u91 91) u127 127),Z2641,Z3787⟩,⟨Z883,(R u101 Z1894 101),Z2839,Z3968⟩,⟨(R u85 Z1109 85),(R u121 Z2106 121),(R (R Z3210 u110 110) u122 122),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4073,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R u58 Z2136 58),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z346,(R u92 (R (R Z1441 u76 76) u91 91) 92),(R u63 Z2394 63),Z3570⟩,⟨Z621,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2646,Z3816⟩,⟨Z899,Z1905,Z2859,Z3974⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4095,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1189,Z2198,Z3322⟩,⟨(R u65 Z446 65),Z1504,Z2437,Z3619⟩,⟨Z690,(R u36 Z1725 36),Z2680,Z3874⟩,⟨(R u27 Z953 27),(R u37 Z1961 37),Z2907,Z3996⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4128,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1217,(R u37 Z2278 37),Z3432⟩,⟨Z492,Z1536,(R Z2487 u110 110),Z3670⟩,⟨Z753,(R u36 Z1775 36),Z2768,Z3910⟩,⟨(R Z1014 u28 28),(R u101 Z2000 101),(R u58 (R u57 Z2951 57) 58),Z4017⟩⟩,⟨⟨⟨Z173,Z4150,Z173,Z173⟩,(R u92 Z1316 92),Z2345,Z3508⟩,⟨(R u27 (R u12 Z520 12) 27),(R u27 Z1559 27),Z2601,Z3756⟩,⟨Z818,(R (R u36 Z1842 36) u44 44),Z2806,Z3953⟩,⟨(R u85 Z1069 85),Z2051,(R u121 Z3137 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1141 21),Z2152,(R u124 Z3303 124)⟩,⟨Z389,(R u85 Z1475 85),(R u63 Z2402 63),Z3577⟩,⟨Z645,(R u92 Z1644 92),Z2651,Z3825⟩,⟨Z924,(R u37 Z1915 37),(R Z2881 u64 64),Z3979⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1195,Z2217,Z3328⟩,⟨Z459,Z1513,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3651⟩,⟨Z698,Z1755,(R u124 Z2688 124),Z3883⟩,⟨Z968,(R u37 Z1972 37),Z2911,Z4000⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1223,(R u101 Z2320 101),Z3437⟩,⟨Z504,Z1542,Z2560,Z3708⟩,⟨Z763,Z1809,Z2778,Z3916⟩,⟨(R u92 Z1023 92),(R u36 Z2017 36),(R u58 (R u57 Z2955 57) 58),Z4023⟩⟩,⟨⟨⟨Z286,Z4158,Z286,Z286⟩,(R u92 Z1328 92),Z2353,Z3515⟩,⟨(R u27 Z531 27),(R u63 (R u27 Z1566 27) 63),(R (R Z2616 u49 49) u59 59),Z3761⟩,⟨Z830,(R u37 Z1875 37),(R u63 Z2814 63),Z3959⟩,⟨(R u21 Z1078 21),(R Z2058 u100 100),Z3158,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4085,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1166 85),(R (R Z2168 u110 110) u122 122),(R u124 Z3307 124)⟩,⟨Z403,(R u85 Z1487 85),Z2413,Z3602⟩,⟨Z656,(R u37 (R u1 Z1672 1) 37),(R u36 Z2659 36),Z3829⟩,⟨Z930,(R u101 Z1935 101),Z2887,Z3984⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4118,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1200,Z2221,Z3337⟩,⟨(R u12 Z470 12),Z1517,Z2470,Z3656⟩,⟨(R Z721 u110 110),(R Z1760 u100 100),(R u37 (R u21 Z2716 21) 37),Z3896⟩,⟨(R Z983 u91 91),(R u101 Z1986 101),(R u121 Z2938 121),Z4004⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4139,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1230,Z2332,Z3449⟩,⟨(R Z508 u76 76),Z1546,Z2580,Z3721⟩,⟨Z776,(R Z1814 u100 100),Z2793,Z3943⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2025,(R u121 Z3039 121),Z4027⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2383,Z3522⟩,⟨(R (R Z559 u76 76) u91 91),Z1582,Z2630,Z3776⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R u63 Z2826 63),Z3964⟩,⟨(R u85 Z1106 85),(R u121 Z2096 121),(R Z3206 u122 122),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4089,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1171 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3317⟩,⟨(R u65 Z434 65),Z1496,Z2426,Z3615⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1704 65) 101),Z2674,Z3854⟩,⟨(R u27 Z941 27),(R Z1957 u110 110),Z2898,Z3990⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1206,(R u124 Z2255 124),Z3395⟩,⟨(R u12 Z474 12),Z1529,(R Z2483 u110 110),Z3663⟩,⟨(R Z747 u16 16),(R u36 Z1770 36),(R u101 (R u85 Z2746 85) 101),Z3904⟩,⟨Z996,(R u101 Z1996 101),(R u121 Z2942 121),Z4009⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4144,(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1282 u91 91),Z2341,Z3500⟩,⟨(R u12 Z516 12),(R u27 Z1554 27),(R Z2591 u122 122),Z3746⟩,⟨Z811,(R u36 Z1834 36),Z2799,Z3948⟩,⟨(R u85 Z1064 85),Z2031,(R u124 (R u92 Z3096 92) 124),Z4032⟩⟩,⟨⟨Z332,(R (R u27 (R Z1367 u25 25) 27) u59 59),(R u63 Z2388 63),Z3550⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R Z1604 u91 91) u127 127),Z2642,Z3789⟩,⟨Z894,(R u101 Z1895 101),Z2842,Z3970⟩,⟨(R u85 Z1111 85),(R u121 Z2109 121),(R u63 Z3231 63),Z4069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
