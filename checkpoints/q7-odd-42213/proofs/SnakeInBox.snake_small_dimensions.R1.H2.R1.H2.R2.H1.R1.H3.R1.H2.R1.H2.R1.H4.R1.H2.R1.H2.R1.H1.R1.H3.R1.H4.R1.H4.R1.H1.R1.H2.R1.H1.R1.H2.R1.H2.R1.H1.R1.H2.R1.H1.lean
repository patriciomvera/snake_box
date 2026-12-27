import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2743592 : Store4 := (node (node (node (node (node (lf 57349) (lf 16174686377) (lf 8117540287063797563540) (lf 563017031416119388)) (node (lf 114361021612172) (lf 16845856923) (lf 139652943790286) (lf 3309885)) (node (lf 120958896783500) (lf 125907571875973) (lf 132507057823917) (lf 139652339056726)) (node (lf 6789194545579406164104) (lf 14027432077) (lf 2023669) (lf 6789194545579406164104))) (node (node (lf 11074084997) (lf 33538661720085) (lf 8191327264458147414166) (lf 572024230804963390)) (node (lf 5704425491) (lf 1548461) (lf 8707908163813707907236) (lf 3211601)) (node (lf 55528894275589) (lf 12027736546106405347334) (lf 69826438291535) (lf 55528894275589)) (node (lf 7315267629) (lf 16040730831) (lf 1024117) (lf 7315267629))) (node (node (lf 11208302727) (lf 1499191) (lf 16846135515) (lf 141304291885296)) (node (lf 3691175955) (lf 17114325179) (lf 9076843046387410583718) (lf 3342703)) (node (lf 1368103) (lf 43985364631560) (lf 1144046262788145326) (lf 1368103)) (node (lf 4228259887) (lf 14027432137) (lf 1040503) (lf 4228259887))) (node (node (lf 11342520455) (lf 9076653868811560468630) (lf 139103053717709) (lf 3309861)) (node (lf 100065692762246) (lf 46734412161093) (lf 1080992019110232232) (lf 139650191573046)) (node (lf 100617059360903) (lf 181425459019852) (lf 9445818464106941382832) (lf 100617059360903)) (node (lf 16040452239) (lf 14698569875) (lf 2056315) (lf 16040452239)))) (node (node (node (lf 1204357) (lf 3959857203) (lf 9003002018649834291348) (lf 563013732344234044)) (node (lf 1543675923) (lf 68723570810925) (lf 15504023779) (lf 3293509)) (node (lf 778267) (lf 125908377182341) (lf 139104127590605) (lf 2064508)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 2007219) (lf 8560118009301034123400))) (node (node (lf 11074183301) (lf 522446697188851732) (lf 9076798001593970114710) (lf 141304358756543)) (node (lf 5704687637) (lf 139100905971885) (lf 1892455) (lf 3178845)) (node (lf 95119098552453) (lf 127008023060679) (lf 140203907735783) (lf 95119098552453)) (node (lf 3984766962290204639244) (lf 13893165199) (lf 8389566565) (lf 3984766962290204639244))) (node (node (lf 13355835527) (lf 531454995955236886) (lf 14967070875) (lf 3227907)) (node (lf 712727) (lf 140200551866551) (lf 128108608659657) (lf 1376296)) (node (lf 56628540153895) (lf 119311039013063) (lf 62129856946225) (lf 56628540153895)) (node (lf 7449468967) (lf 1728595) (lf 8523800679) (lf 7449468967))) (node (node (lf 13490004101) (lf 12416622761) (lf 1135028616763703500) (lf 3227943)) (node (lf 188425) (lf 55530236715013) (lf 62129722662989) (lf 125357748158536)) (node (lf 819750800968704134) (lf 14631420108) (lf 958547) (lf 819750800968704134)) (node (lf 62125695672361) (lf 51132995624981) (lf 8523833435) (lf 62125695672361)))) (node (node (node (lf 1409359877) (lf 12282405043) (lf 423386199232135190) (lf 9445872513900345000124)) (node (lf 14161191059) (lf 12685107381) (lf 55531981545509) (lf 3293511)) (node (lf 423372451578298382) (lf 47834058006599) (lf 1135039063399170220) (lf 138553901154406)) (node (lf 163831125229612) (lf 5436465223) (lf 2023603) (lf 163831125229612))) (node (node (lf 1105927) (lf 103916265447589) (lf 14564360392) (lf 9445881521099733975230)) (node (lf 14295408787) (lf 4228341815) (lf 531485236082262054) (lf 3318163)) (node (lf 125905424130181) (lf 127008023044231) (lf 140203907735727) (lf 125905424130181)) (node (lf 12684992677) (lf 1712209) (lf 7852564533) (lf 12684992677))) (node (node (lf 1122313) (lf 101717107859607) (lf 68725718605909) (lf 3326211)) (node (lf 5838659603) (lf 17248493745) (lf 128108608430249) (lf 139650057355316)) (node (lf 10846928735012546469894) (lf 119310502109321) (lf 62129789829168) (lf 10846928735012546469894)) (node (lf 11879702695) (lf 6107619411) (lf 7986798647) (lf 11879702695))) (node (node (lf 1417357) (lf 4094124083) (lf 8523604059) (lf 3244331)) (node (lf 12550627475) (lf 11953868503918762827780) (lf 62129722466349) (lf 117661971955796)) (node (lf 26391030841380) (lf 7315529805) (lf 974899) (lf 26391030841380)) (node (lf 132503030849705) (lf 522464291522641940) (lf 16980598971) (lf 132503030849705)))) (node (node (node (lf 4630683653) (lf 12282388627) (lf 122610110881943) (lf 2089087)) (node (lf 14161240211) (lf 16980091067) (lf 522476937181429796) (lf 3244363)) (node (lf 29139809902597) (lf 56629748359175) (lf 62129856897103) (lf 139654889193596)) (node (lf 12483674284) (lf 7449731143) (lf 1859795) (lf 12483674284))) (node (node (lf 4764917767) (lf 9002857885867424759956) (lf 8255152219) (lf 141304359002353)) (node (lf 14295670933) (lf 69823216672815) (lf 131407143297191) (lf 3342701)) (node (lf 125906229436549) (lf 1646665) (lf 131407143362735) (lf 125906229436549)) (node (lf 15906218125) (lf 1513271052884099148) (lf 16980549813) (lf 15906218125))) (node (node (lf 2751537157) (lf 9076653869361651925158) (lf 12839492372788973043788) (lf 3277077)) (node (lf 5838921751) (lf 140750240579760) (lf 132506789159081) (lf 1490998)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 9445818464107210014928) (lf 127005338443943)) (node (lf 12819226791) (lf 14698586323) (lf 17114783927) (lf 12819226791))) (node (node (lf 13892968591) (lf 16845873339) (lf 8523604047) (lf 3178801)) (node (lf 14832328853) (lf 125907840344261) (lf 13429788193594314162220) (lf 139652204838996)) (node (lf 97318121824393) (lf 7315628109) (lf 811091) (lf 97318121824393)) (node (lf 132503030833321) (lf 121510599237781) (lf 1144052860663316666) (lf 132503030833321))))) (node (node (node (node (lf 155655) (lf 1974449) (lf 9003002018649834406036) (lf 563017031416119356)) (node (lf 114361021612168) (lf 9224227824150620029082) (lf 1859683) (lf 3350935)) (node (lf 120958896734348) (lf 125908377247941) (lf 139104396091597) (lf 1867876)) (node (lf 8560118009301034123428) (lf 14832738501) (lf 2056437) (lf 8560118009301034123428))) (node (node (lf 13221568645) (lf 270245118056103956) (lf 9076798002144061571222) (lf 572024230268092478)) (node (lf 46732801122323) (lf 16980091053) (lf 9003056068993060733092) (lf 3293521)) (node (lf 10773348923201055662084) (lf 118211393167559) (lf 69826438291503) (lf 10773348923201055662084)) (node (lf 4094009381) (lf 14027448463) (lf 958565) (lf 4094009381))) (node (node (lf 13355786375) (lf 279253416822489110) (lf 14832853147) (lf 3162371)) (node (lf 5838659603) (lf 12819292335) (lf 9076870068535266164902) (lf 3252619)) (node (lf 30239724216359) (lf 43985364615176) (lf 1144045712428351662) (lf 30239724216359)) (node (lf 7449485359) (lf 16174948557) (lf 974951) (lf 7449485359))) (node (node (lf 13490004103) (lf 12416639157) (lf 14832804045) (lf 3326245)) (node (lf 117657878806662) (lf 55530505183301) (lf 1080992018976014504) (lf 116561655005256)) (node (lf 127005875364007) (lf 1695949) (lf 9445818463007429755056) (lf 127005875364007)) (node (lf 8781505959783715618958) (lf 981902380739747986) (lf 8523849851) (lf 8781505959783715618958)))) (node (node (node (lf 1204359) (lf 3557187603) (lf 1761367) (lf 139105067180221)) (node (lf 3025491222364862709779) (lf 1423171021246464044) (lf 15436906723) (lf 3342661)) (node (lf 516119) (lf 954875284611965060) (lf 139104127590573) (lf 2080894)) (node (lf 8560118009301034107016) (lf 15906480269) (lf 2056439) (lf 8560118009301034107016))) (node (node (lf 13221666949) (lf 522450545680875540) (lf 119311441764553) (lf 140204578824383)) (node (lf 46732801122309) (lf 16980091061) (lf 56631493189671) (lf 3277149)) (node (lf 125905692598437) (lf 118210990497927) (lf 132507192058063) (lf 125905692598437)) (node (lf 11879686309) (lf 16040845519) (lf 8389566549) (lf 11879686309))) (node (node (lf 11208417415) (lf 531458844581478422) (lf 14698569883) (lf 3252619)) (node (lf 3691175943) (lf 140200551833775) (lf 128108608659625) (lf 116560312827956)) (node (lf 56627600613383) (lf 119310502125705) (lf 62129856716849) (lf 56627600613383)) (node (lf 4228243471) (lf 5839167571) (lf 8523800663) (lf 4228243471))) (node (node (lf 110512261111941) (lf 101717040857256) (lf 1826911) (lf 3309863)) (node (lf 172041) (lf 55531042086981) (lf 62129722662957) (lf 126457259802696)) (node (lf 1035923583082487942) (lf 1679437) (lf 958515) (lf 1035923583082487942)) (node (lf 1369121227842879528) (lf 51132995510293) (lf 8523833403) (lf 1369121227842879528)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 531476438915366934) (lf 9445872513899808129212)) (node (lf 10403111059) (lf 1548475) (lf 522476937181675588) (lf 3342663)) (node (lf 1351717) (lf 56630151028807) (lf 1135037413527748780) (lf 139653412798566)) (node (lf 1433773) (lf 6376005711) (lf 2056419) (lf 1433773))) (node (node (lf 2617319431) (lf 101716973625493) (lf 1794139) (lf 9445881521099197104318)) (node (lf 117110136283283) (lf 69823216705591) (lf 531481387455791142) (lf 3228003)) (node (lf 99517413499013) (lf 963883583378350214) (lf 132507191861423) (lf 99517413499013)) (node (lf 11611185293) (lf 62127843434569) (lf 7852433461) (lf 11611185293))) (node (node (lf 2751537159) (lf 100617327796375) (lf 68725718556749) (lf 3350935)) (node (lf 47832446984211) (lf 104466222612656) (lf 132506789388489) (lf 109963377180726)) (node (lf 10847144907794660253702) (lf 128107668971721) (lf 62129789599792) (lf 10847144907794660253702)) (node (lf 12819243183) (lf 5839151123) (lf 7986667575) (lf 12819243183))) (node (node (lf 1679501) (lf 8254890043) (lf 69825364418639) (lf 3260715)) (node (lf 14698111123) (lf 11953940561512800755716) (lf 68726792429645) (lf 1736788)) (node (lf 22542538801160) (lf 6241755205) (lf 1007715) (lf 22542538801160)) (node (lf 1450159) (lf 522468140014665748) (lf 17114816731) (lf 1450159)))) (node (node (node (lf 4630814725) (lf 837769598330101906) (lf 122609976631447) (lf 69826438225983)) (node (lf 7748434236364146507923) (lf 12685058221) (lf 130307497435301) (lf 3260747)) (node (lf 55528894308389) (lf 56630687948871) (lf 62129856897071) (lf 55528894308389)) (node (lf 1417261) (lf 7449862223) (lf 1859763) (lf 1417261))) (node (node (lf 4765048839) (lf 9002839869819446395028) (lf 6376087635) (lf 17249067261)) (node (lf 117110136283269) (lf 8523341879) (lf 9076870068535266394310) (lf 3211631)) (node (lf 810742502202318980) (lf 40136939708425) (lf 1144046262788341966) (lf 810742502202318980)) (node (lf 8707709976289488437388) (lf 132505178595529) (lf 16443547861) (lf 8707709976289488437388))) (node (node (lf 4899020805) (lf 9076653869361651925142) (lf 139103053766869) (lf 3178789)) (node (lf 47832446984199) (lf 140750240546992) (lf 1080992019110461640) (lf 125356540198966)) (node (lf 100616656707719) (lf 8560262138234951729288) (lf 9445818464107210014896) (lf 100616656707719)) (node (lf 11745419407) (lf 14295916691) (lf 16577781975) (lf 11745419407))) (node (node (lf 113261375774854) (lf 12819325083) (lf 140202699612375) (lf 3211569)) (node (lf 103364428988556) (lf 112713432342661) (lf 13429788191944442740780) (lf 1753174)) (node (lf 101716705222821) (lf 14027432133) (lf 811059) (lf 101716705222821)) (node (lf 1450157) (lf 121510330671253) (lf 2072701) (lf 1450157))))) (node (node (node (node (lf 141838207991812) (lf 1466419) (lf 9002984002601856041108) (lf 563017031415988284)) (node (lf 114361021595784) (lf 1548349) (lf 6913040483) (lf 3178821)) (node (lf 221207) (lf 117111747289221) (lf 139104396091565) (lf 1884262)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 2007267) (lf 8560081976655523119240))) (node (node (lf 11074117765) (lf 522450545680990244) (lf 9076770979996205891734) (lf 572022031244836926)) (node (lf 3556941829) (lf 2072765) (lf 9003074083391570215076) (lf 3342673)) (node (lf 10773348927599370608644) (lf 127007486189767) (lf 13503521126143398363182) (lf 10773348927599370608644)) (node (lf 7315234853) (lf 14966972615) (lf 958549) (lf 7315234853))) (node (node (lf 10134610055) (lf 531458844581576742) (lf 14967070931) (lf 3187075)) (node (lf 188423) (lf 17114325175) (lf 9076870067985174806694) (lf 3187075)) (node (lf 56628003282983) (lf 114912455614661) (lf 1974385) (lf 56628003282983)) (node (lf 4228243495) (lf 16174948553) (lf 974935) (lf 4228243495))) (node (node (lf 110512261111943) (lf 101717107974313) (lf 16980353237) (lf 3162407)) (node (lf 188437) (lf 55531042054213) (lf 1941613) (lf 117661166649416)) (node (lf 127005338427527) (lf 1794253) (lf 1007733) (lf 127005338427527)) (node (lf 1450033) (lf 1744981) (lf 8389615707) (lf 1450033)))) (node (node (node (lf 9798992004) (lf 3959873587) (lf 52232641372183) (lf 9445872513900345131228)) (node (lf 10134659219) (lf 1423205656064114740) (lf 1876069) (lf 3211591)) (node (lf 778263) (lf 1026932878649892996) (lf 1135039063399366828) (lf 138553766936676)) (node (lf 385069) (lf 8707854109071898083468) (lf 2023651) (lf 385069))) (node (node (lf 13221798021) (lf 101716973740181) (lf 14564376788) (lf 9445881521099734106334)) (node (lf 10182981059645083369476) (lf 16980091053) (lf 61029808136231) (lf 3293533)) (node (lf 99517145063557) (lf 127007083520135) (lf 132507192058031) (lf 99517145063557)) (node (lf 12685025453) (lf 14966972559) (lf 8389566517) (lf 12685025453))) (node (node (lf 13355901063) (lf 105015777091751) (lf 9224371956933029675162) (lf 3260675)) (node (lf 5838659591) (lf 17248542897) (lf 132506789404873) (lf 1474612)) (node (lf 56628540203047) (lf 119311039013061) (lf 62129722499121) (lf 56628540203047)) (node (lf 7449600047) (lf 6107603027) (lf 8523800631) (lf 7449600047))) (node (node (lf 13490266249) (lf 1531963) (lf 69825364451415) (lf 3162411)) (node (lf 1476558856) (lf 46734412128261) (lf 68727060930637) (lf 138551887888456)) (node (lf 1384489) (lf 5436448837) (lf 1007735) (lf 1384489)) (node (lf 1369155862660497452) (lf 522468140014780484) (lf 17114833147) (lf 1369155862660497452)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 531472590289027094) (lf 9335178535360133824700)) (node (lf 12013723795) (lf 16980091067) (lf 522476937181675556) (lf 3162443)) (node (lf 29140078370853) (lf 56630687899719) (lf 1957999) (lf 138554572243056)) (node (lf 1532077) (lf 7449747535) (lf 2056403) (lf 1532077))) (node (node (lf 4764803079) (lf 6936804533563976614036) (lf 6376104027) (lf 9445881518900173848766)) (node (lf 12147925125) (lf 8523341883) (lf 531485236082032678) (lf 3342691)) (node (lf 125906229502117) (lf 1035941177416278150) (lf 140203773452495) (lf 125906229502117)) (node (lf 15906218149) (lf 62127843418185) (lf 16980549861) (lf 15906218149))) (node (node (lf 4899020807) (lf 105015642742935) (lf 1567303803656110156) (lf 3178761)) (node (lf 3691175943) (lf 1153025970829459632) (lf 132506789388457) (lf 116560447045686)) (node (lf 10847144912193109417990) (lf 8560262142083443769540) (lf 62129655382064) (lf 10847144912193109417990)) (node (lf 11879702671) (lf 12470404365078758055954) (lf 17114783975) (lf 11879702671))) (node (node (lf 1171471) (lf 12819341499) (lf 6376054863) (lf 3309867)) (node (lf 14698373275) (lf 11953940565911115702276) (lf 68726792429613) (lf 126458065109076)) (node (lf 26391030841352) (lf 7315497029) (lf 1007699) (lf 26391030841352)) (node (lf 16174686383) (lf 119311307530389) (lf 17114816699) (lf 16174686383)))) (node (node (node (lf 9463472261) (lf 1482805) (lf 122609976533143) (lf 572024230805094494)) (node (lf 1220629) (lf 1548469) (lf 9003074085041039229124) (lf 3293515)) (node (lf 55528088969221) (lf 56630687883271) (lf 69826572574799) (lf 55528088969221)) (node (lf 3288703013) (lf 14027448519) (lf 1728691) (lf 3288703013))) (node (node (lf 9597689991) (lf 9002857884217955877012) (lf 4501428942933745877018) (lf 17249067249)) (node (lf 1237015) (lf 8523341871) (lf 9076870068535266394278) (lf 3244399)) (node (lf 1026915284316102788) (lf 43985364631620) (lf 1144046262788341934) (lf 1026915284316102788)) (node (lf 1433647) (lf 14027448521) (lf 16443547829) (lf 1433647))) (node (node (lf 4899282953) (lf 9076626847213796245654) (lf 14832853205) (lf 3227941)) (node (lf 118209782145171) (lf 140750106329264) (lf 1080992019110461608) (lf 126456051843126)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 8892402629997261095088) (lf 127005875314855)) (node (lf 16040452263) (lf 14698602707) (lf 16577781943) (lf 16040452263))) (node (node (lf 96766553849992) (lf 16845889723) (lf 140202699579599) (lf 3178813)) (node (lf 120956615032972) (lf 125908377215173) (lf 139104396091621) (lf 126458199326806)) (node (lf 101716168319113) (lf 14832771277) (lf 679987) (lf 101716168319113)) (node (lf 16174686381) (lf 134704470204565) (lf 68727731888189) (lf 16174686381))))) (node (node (node (node (lf 1106053) (lf 3691421747) (lf 9003002017000365523092) (lf 563017030879117372)) (node (lf 1204243) (lf 68723570860085) (lf 194620404039779) (lf 3227973)) (node (lf 516123) (lf 125907840311429) (lf 132507057627309) (lf 1966192)) (node (lf 8560118005452542083208) (lf 13758931085) (lf 2007251) (lf 8560118005452542083208))) (node (node (lf 13221601413) (lf 522450545680990228) (lf 9076798002144061472918) (lf 141304358887647)) (node (lf 5704425477) (lf 12685058221) (lf 9003074085041038983332) (lf 3277139)) (node (lf 99517413531813) (lf 113812943986823) (lf 13503584177088541343790) (lf 99517413531813)) (node (lf 7315365933) (lf 16040714439) (lf 958517) (lf 7315365933))) (node (node (lf 11208351879) (lf 531458844581576726) (lf 16846151899) (lf 3195139)) (node (lf 450583) (lf 17114325167) (lf 132506789404901) (lf 3219847)) (node (lf 30239321546759) (lf 119310502125765) (lf 62129856946257) (lf 30239321546759)) (node (lf 3154436111) (lf 1080978823360118984) (lf 974903) (lf 3154436111))) (node (node (lf 11342520453) (lf 12416639145) (lf 16980353229) (lf 3211559)) (node (lf 1543675913) (lf 46734143692805) (lf 68727060930661) (lf 1638472)) (node (lf 127005875298439) (lf 1794255) (lf 958563) (lf 127005875298439)) (node (lf 62125695688745) (lf 51132995625029) (lf 8389615675) (lf 62125695688745)))) (node (node (node (lf 1089541) (lf 3691405331) (lf 531476438915366982) (lf 9445872513900345131196)) (node (lf 12013707411) (lf 1423205656064114732) (lf 59930162520133) (lf 3227975)) (node (lf 778303) (lf 1630279) (lf 1080994217999302828) (lf 139653278580836)) (node (lf 483375) (lf 1695823) (lf 2023635) (lf 483375))) (node (node (lf 7231862348606289805445) (lf 99517816152213) (lf 14564376776) (lf 9445881521099734106302)) (node (lf 12147925139) (lf 1564735) (lf 531485236082262086) (lf 3342685)) (node (lf 125906229469349) (lf 127008023109831) (lf 140203907735759) (lf 125906229469349)) (node (lf 15906250925) (lf 16040714383) (lf 7852564565) (lf 15906250925))) (node (node (lf 13356032135) (lf 105015777091735) (lf 1810525) (lf 3293443)) (node (lf 5838921751) (lf 17248526521) (lf 132506789404841) (lf 125356405981236)) (node (lf 56628540137479) (lf 128107668906181) (lf 62129789829200) (lf 56628540137479)) (node (lf 4058562945784431820814) (lf 5704933395) (lf 7986798679) (lf 4058562945784431820814))) (node (node (lf 1155205) (lf 4228358203) (lf 6376087639) (lf 3195179)) (node (lf 1269787) (lf 55531042021381) (lf 68727060930605) (lf 139651399532616)) (node (lf 22542605918217) (lf 6241787981) (lf 974931) (lf 22542605918217)) (node (lf 11879702697) (lf 522468140014780436) (lf 16980599003) (lf 11879702697)))) (node (node (node (lf 2483200005) (lf 12550856883) (lf 531476438915268630) (lf 9445872510601273245884)) (node (lf 14161207443) (lf 139100906021045) (lf 522473088689405988) (lf 3195211)) (node (lf 55528357437477) (lf 47833655336967) (lf 69826572574823) (lf 139654083887216)) (node (lf 1532079) (lf 6375989319) (lf 2056371) (lf 1532079))) (node (node (lf 2617434119) (lf 9002857885867424759972) (lf 6241869907) (lf 9408965512754617893054)) (node (lf 14295408773) (lf 4228309039) (lf 128108608413863) (lf 3309933)) (node (lf 125905692565637) (lf 1035945575865442438) (lf 140203773452463) (lf 125905692565637)) (node (lf 15906349229) (lf 1513254010252525640) (lf 16980549845) (lf 15906349229))) (node (node (lf 40134925950983) (lf 7010591510958326464662) (lf 1567320846287716428) (lf 3227913)) (node (lf 5838659591) (lf 140750240579768) (lf 128108474212521) (lf 117659958689846)) (node (lf 100617059377319) (lf 7969930299079227113608) (lf 132507192107185) (lf 100617059377319)) (node (lf 16040468655) (lf 14430150867) (lf 17114783959) (lf 16040468655))) (node (node (lf 13892706439) (lf 12685107355) (lf 8523604055) (lf 3326251)) (node (lf 119859250946194) (lf 117111747322053) (lf 13429734148748914294828) (lf 138552693194836)) (node (lf 26391030824968) (lf 5167947789) (lf 1007667) (lf 26391030824968)) (node (lf 11879686313) (lf 117112149942421) (lf 16846119099) (lf 11879686313)))) (node (node (node (lf 10000343173) (lf 33538661834789) (lf 9076798002144061571270) (lf 572024230805094462)) (node (lf 3556941843) (lf 16980091061) (lf 9003074085041039229092) (lf 3342667)) (node (lf 55528894341157) (lf 12027664488512367419398) (lf 69826572574767) (lf 55528894341157)) (node (lf 4094042157) (lf 14966989007) (lf 9224480056518695862450) (lf 4094042157))) (node (node (lf 10134560903) (lf 9002857885867424645268) (lf 14967087323) (lf 17249050865)) (node (lf 188435) (lf 12819325111) (lf 8781695141208057757862) (lf 3285391)) (node (lf 1026919682631049348) (lf 40136872591368) (lf 1080995317645164718) (lf 1026919682631049348)) (node (lf 3288719399) (lf 132505178579145) (lf 16443416757) (lf 3288719399))) (node (node (lf 9740205152082650513412) (lf 9076653869361651826838) (lf 16980353243) (lf 3260709)) (node (lf 118209782145159) (lf 1613893) (lf 1049465172316979368) (lf 138550679928886)) (node (lf 127004935774343) (lf 8560262142083443753096) (lf 9445818464107209818288) (lf 127004935774343)) (node (lf 16040583343) (lf 14430134419) (lf 16577650871) (lf 16040583343))) (node (node (lf 114358739894408) (lf 12550824091) (lf 122610177982670) (lf 3277117)) (node (lf 120958896783508) (lf 117111478853765) (lf 132507057823949) (lf 138552827412566)) (node (lf 128105521160357) (lf 15906513101) (lf 4501537042519412064306) (lf 128105521160357)) (node (lf 1450153) (lf 9003002018649834406084) (lf 68726792364093) (lf 1450153))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x97a38dc315081d 0x11fa12bc2570b22 0x167422282610836 0x8d42c4823e84bf) (w 0x2d409982a7046b 0x8fe108825a8267 0xaec20dc5e30c41 0xf2c20944458b9a)) (q (w 0x18042ba83ec8e3b 0xb0416381988e3f 0x15bc2ba86208e43 0x105c2b784108e47) (w 0x185c2c186128823 0x184e0548226882f 0x107a30bc2070b66 0x922392c5d708fa))) (q (q (w 0x1042393c4b30af6 0x16142534729862a 0x50c12244a18942 0x19c409181910572) (w 0x1924322864b0cb6 0xae62e680050c86 0x129e2c8859b0979 0x1cae2c785950c59)) (q (w 0x3f4081827701ed 0x1cb62bb824684ef 0x15f4209472f8c42 0x161c20047318ae2) (w 0x81c12344018812 0x1832399c0d90813 0xfba39ac5b70bda 0x175c21147378796)))) (q (q (q (w 0x1cee2f186048e73 0x1cf62e980d90829 0x163c213473f8796 0xbfc20244218842) (w 0x1d0624284ae884f 0x1d0e2f6863b0c21 0x125a3a2c29f0b72 0xca426047478af2)) (q (w 0x1d2e19484248e93 0x8a23a6c5e30c39 0x15d430e474f840e 0xfce2d283f28ea3) (w 0x183a3a9c2f707fd 0x170430f47558bda 0x1d660fb81988eaf 0x9123adc5a70e9d))) (q (q (w 0x10020e3c1cb038e 0x80416e41cb85ee 0x8ac2b582228ebb 0x16242cb860e8447) (w 0x19d4358869c8457 0x8e23afc19106c2 0x1d8e0598761842a 0x323b2c20105a9)) (q (w 0x194c33b47678656 0x176412d46778322 0x1dae10c825a8ed3 0x18423b6c57b092d) (w 0x100a3b7c2ab0b72 0x6623b8c4650b6e 0x140c20b47738356 0x2c4200477588ce))))) (q (q (q (q (w 0x130a3bbc2f708c6 0x95a3bcc15d0bba 0xb240cc477b82ae 0x1df627284168593) (w 0xfc23bfc5e90c41 0x19d40c847818afa 0x1e0e28b86248ceb 0x11361f080f30899)) (q (w 0x1e160fb81270315 0x9723c3c7230825 0x8040c447898bbe 0x11042cf478b89b2) (w 0x72e23181ca8f1b 0xb4a3c7c06f00f9 0x128a3c8c1d903a2 0x17dc2cf479385fa))) (q (q (w 0x1e5e2be82268f2b 0x18b23ccc11302e1 0x1b0c324479b8bda 0x1e7e00286710f3b) (w 0x127425181b50a21 0x1e8e15481988f43 0x1e8a3d2c44f080d 0x1e7434c47a3852e)) (q (w 0x1e823cec361000a 0x81c11247a78612 0x1eae36186988f53 0x9123d6c5730929) (w 0xab40cc47af840e 0x46c24b42998532 0x194632986508f63 0x124a329c2150135)))) (q (q (q (w 0x1ed61f687b38af2 0x1d823dbc2170b3d 0x46c0b84761815e 0x1eee10b81988f73) (w 0xfc23dec5e30c01 0x17bc2cf47bf8af2 0x1cce2e987328f83 0xfb23e1c5f50331)) (q (w 0x15d41f747c585ca 0x192c32480048f8f 0x192e2d586048c93 0x1f26114857d07dd) (w 0x156c2b0837f0a25 0x1e561ee87948a27 0x18023e5c05d067d 0x1eec12d47cd86ea))) (q (q (w 0x84411b47cf82c6 0x5660ac81988fa3 0x6423a7c0a90e9d 0x16ac113479f8f3e) (w 0x19c633881908fa7 0x18da3eac57b0489 0x15d430047d7855e 0x15cc24947d987de)) (q (w 0x1a6634c83608fb7 0x1f7615382910331 0xfb43efc5750c09 0x1f8e2cb823c8fc3) (w 0x16cc3f2c7810451 0x6c60d882388fcf 0x1fa62d980a90451 0x127a3f5c2050479)))))) (q (q (q (q (q (w 0x31c12547ed8a16 0x15dc31047ef8b9a 0x191432180048fe3 0x191615d87ee8c87) (w 0x18ba3f7c2170505 0x15c412147f38bda 0x92e15782438496 0x9223fac2070491)) (q (w 0x128a3fbc4150afa 0x139c30047f98612 0x5ca3fec5a90ff7 0x1c404047ff8236) (w 0x200e2bb86049003 0x101a402c3090801 0x1ffa403c227013a 0xe041e3480980ba))) (q (q (w 0x167a1e3c08300fa 0x180a13fc28104fe 0xfc2405c4ef0512 0xb7c200480d8aea) (w 0x20461eb8404901f 0x8a4409c57b0929 0x15841bf855a902b 0x76e0ed807a902f)) (q (w 0x104240cc05d02e9 0x12ba40dc31508ee 0x1f7240ec4150af2 0x207e16d82d703e6) (w 0xb5c16e81fb0e41 0x208e28b861c9043 0x1092412c5370331 0x209e2ef80dd07be)))) (q (q (q (w 0x16bc172874707e1 0xa4c15081989053 0x20ae2d783f08527 0x654109813d046d) (w 0x134027825c905b 0x20c60898234905f 0x1d7a419c3a70a81 0x12f241ac5210a46)) (q (w 0x7d416d48378912 0xb7416182929073 0x139c301483b85b6 0x20fe18784c4907b) (w 0x139c24c48418a2a 0x1bfc23b87189087 0x211e05e825c908b 0x8e2424c44f0801))) (q (q (w 0x113c04e86110b2e 0x662425c3ed07e2 0xb7415f82c303fa 0x58c12c484d85ae) (w 0x121418a84b2909f 0x214e28a84ae90a3 0x66239dc5a10e75 0x170420d4855857e)) (q (w 0x96242cc47710af 0x8d242dc5d9058a 0x20c242ec01f0042 0x12c0b4485f813a) (w 0x9560ec825510c3 0x1e0a431c4fd0c1d 0xc5420a47838b82 0x1dce0e9877290cb))))) (q (q (q (q (w 0x1c72433c0430981 0x145c3a648698b8a 0x21b623b886890d7 0x175426285930c5d) (w 0x16142cd823690df 0x21ce16f834290e3 0x21d62c2859b0475 0x1302328c6510009)) (q (w 0x21de24484c70bb6 0x216243cc1f50fb9 0x59c12e487b855e 0xb6c16187dc90fb) (w 0xb2c164487f85ba 0x16f409c823a8593 0x220e0ee82589103 0x84411f81d904b9))) (q (q (w 0x213e2ee884e910b 0xd72443c5dd047d 0x6c411d4889865a 0x222e28b85508363) (w 0x40a418c2851061 0x1214259488d804a 0x21462e78850911f 0x8fe16285d9047d)) (q (w 0x1f2448c7c30c5d 0x1272449c041008e 0x18ba44ac4ff05f2 0x122425d48978b2e) (w 0x18c429887c29133 0x1eac343489b8c6a 0x21323d5c2f306c2 0xb7243cc87f10f2)))) (q (q (q (w 0x18d243fc29b03fa 0x4f2319c6330b16 0x76a31ac0250366 0x98c11f41db808e) (w 0x1e161348784847f 0x1e4a3a7c5b30e9d 0x16d43f647938b76 0x1fe62dd87f88fdb)) (q (w 0x1ec244ec5cf0e35 0x32440d47b18b62 0x97e2c7825e9037 0x1e9a3e7c5dd0f9d) (w 0x16ac30047a78b76 0x212e2dc884a913f 0x12432c5cf10c9 0x191c002464f8c9e))) (q (q (w 0x1632680048c8f 0x642326c66d0321 0x19cc0c8466d8cde 0x19be34a83608323) (w 0xd82339c69706c1 0x1a741b046958d36 0xd8634f83608d2f 0x121a1eac6a707a9)) (q (w 0x1ad4243469b8d66 0x19963628664890f 0x19ba326c6c50c99 0x1b1c323466f8d8a) (w 0x19b6363866c8c8f 0x195a339c6c70ce5 0x1b0c32e46578d86 0x19a636186688cbb))))))) (q (q (q (q (q (q (w 0x1a3a343c6c30d0d 0x1b0c34d468f8d86 0x197e35f865e8d37 0x642002c6bf0009) (w 0x1afc34a41918d7e 0x1a2635886888d2b 0x1a8a348c6b10d21 0x1ac4356469d8d62)) (q (w 0x193e358864e8d3f 0x198a34bc6b10d2d 0x1f3c12b46638d06 0x1a8e2bd82288d07) (w 0x1262353c11b1029 0x1db411246ad8236 0x8243cf46b18236 0x89c08c86b38416))) (q (q (w 0x16c435846b58446 0x1afe2d6883c8d63 0x1302361c5a91079 0x1b1e0ae86c58bba) (w 0x1f3e28781b70c21 0x89a40ac2bb0e65 0xb243b4483d840e 0x133c294855a9143)) (q (w 0xf4c18b86489147 0x1832452c4130822 0x168c38647cf8f9e 0x169c367470d8b42) (w 0xe143e746cf8b46 0x16c411248a787fe 0x7ec42a48a98236 0x215616e82d703e6)))) (q (q (q (w 0x101a455c2c305b5 0x15dc45448ad85be 0x224c12e46bf8d7e 0x91a457c5df01be) (w 0xec404248b1840a 0x22d601482369167 0xbc2416c82d0426 0x15cc30048b78d0a)) (q (w 0x1e7245cc5a9092a 0x125a45dc3cf079a 0x2742bc82350226 0x22f62d783f307da) (w 0x22fe1c481b50a1d 0x1f4a460c781044d 0x1e7a325c64b0aee 0x18c23e9c1450296))) (q (q (w 0x31c45848c38bda 0x84c41682389163 0x7ec0f98198905b 0x231e0608648918b) (w 0x91a464c2af05a5 0x2bc00648cb818e 0x1cbe063872e919b 0x233e34b86b709f5)) (q (w 0x304468c20f048d 0x23562eb88c291a7 0x91a46bc2630fa1 0x1432c48d98afa) (w 0x236e0a484b28cb3 0x1c9246ec3890c21 0x11843a948df8646 0x17417283428ea7))))) (q (q (q (q (w 0x238e0a3824891c3 0x239603780690109 0x96a473c63b1185 0xad431048e984c6) (w 0x23b61f3857e91d7 0x1e92463c0cb118d 0x139c24947a5813a 0x23c62f186c291df)) (q (w 0xa2e326867d0515 0xb14320427384e6 0x1802479c2dd05a6 0x15fa139c60904e6) (w 0x179c30248f5841a 0x23e62eb863691ef 0x23ee28d81450961 0x23f60e081c30c3d))) (q (q (w 0x1a8247fc63b0ea9 0x193433c46a18ce6 0x1262481c1ed1203 0xca420f49058032) (w 0x194434549078bb6 0x8e2484c01905e2 0x108a485c21104c6 0x1e6a486c3d70856)) (q (w 0x44c3f5490f8c72 0x244631c88d48fd7 0xb1416a829b1135 0x1822489c63d04c6) (w 0xbac3da4915833e 0x1f6c300491789e6 0x2b248cc4f306da 0xe425940ad8cb2)))) (q (q (q (w 0x246e24284948cb3 0xbac45d491d8b46 0x12ba48fc3ef07e6 0xa7c48549218736) (w 0xdc32c49238b72 0x249615782448cb3 0x2412493c5290ac1 0xa7c3aa4905823a)) (q (w 0xa7c3e849298b72 0x12623e8c2630b72 0x1162495c37306f2 0x1a5432486ab0142) (w 0x165c30844598d32 0x18fc38b492d847a 0x18f438c47178c76 0x8d238bc7170e2a))) (q (q (w 0x124a497c263053a 0x16e4496493186f2 0x24ce2948632925b 0x196249ac3290975) (w 0x24e62e18937890a 0xd6249dc3d7080d 0x170c447493d878a 0x24fe02e8340911f)) (q (w 0x250627a819f0c05 0x23a24a1c7db0c05 0xb400648e98422 0x13d43d68940928b) (w 0x251e00b81729283 0x1d2a48ac1a11229 0x9223a5c3d70856 0x177c474494982de)))))) (q (q (q (q (q (w 0xf5c05c84069297 0xdb41b887b4929b 0x254635e8524929f 0x9224a9c5eb0c3d) (w 0x14143aa4955818e 0x1c7a154c5b90552 0x10a24abc36d06e2 0x181212ac63704aa)) (q (w 0x58c25e49598bca 0x7f444d495b8a5a 0x18f42ec82c51226 0x25762c986369227) (w 0x177c19580df0849 0x257e1e683ec8657 0x188e312856d0c45 0x189631e87211135))) (q (q (w 0x7f40fa87211121 0xba419f48918c7a 0xa7405c890a92c3 0x5240b949638b7e) (w 0x10ac1eb890692cb 0x25a62f8860e92cf 0x236a4b5c3df0851 0x7d40cc48db8ba2)) (q (w 0xaa4390496d83fa 0x25be2cb823a8553 0x25c605e830f0851 0x1f8645e82850fc1) (w 0x124a4b9c32306d1 0x2cc006497586da 0xd74011835492ef 0xd7605984048047)))) (q (q (q (w 0x14fa45ac8b50471 0x23543cd897983be 0xbec1e0835692f7 0xf7c00642fb80d2) (w 0x25fe039810292fb 0x1cd24c0c5310c5d 0x8f24c1c50308c2 0xc4c490498587f6)) (q (w 0xb8c2798492930f 0x1a2435b49898b52 0x245a27bc4f705e6 0x53c12446b78b52) (w 0x19c432788c7122f 0xe44257498b8cea 0x1aec293498d872a 0x1f862d487e0931f))) (q (q (w 0x76041801d0101 0x107a4c8c15704b1 0x29c1f9499388f6 0x17444c5499585de) (w 0x21ae2e4886a9317 0x1fca4cbc4e70aa1 0x11ac20749998bb2 0x267627e860c9337)) (q (w 0xa5414c896d1155 0xb943f0484d909a 0x21f62ee887c8fc3 0x139c4a1c5a91285) (w 0x14a4448499f85ca 0xb9419f49a18baa 0x219a4d2c3151347 0x13fc2b148678082))))) (q (q (q (q (w 0xb542ab88fe934f 0x155e3f985310532 0x21324d4c63b0fe5 0xc4c257484d8c7e) (w 0x1c8416b49ab8a32 0x128a4d7c87f135b 0xec41ac487590ea 0x190c34282f29363)) (q (w 0x8ec0d8813c9367 0x140409a849e936b 0x26e61d88082936f 0x127a4ddc5af0f89) (w 0x172c20d49bd8912 0x220e0ef8882937f 0x1c724e0c3d70849 0xaa42ab49c38b9e))) (q (q (w 0x14dc44b885a8aaf 0x11943a1489782c6 0x147430e49c5854a 0x27260d782d4938f) (w 0x23ba411c5c91045 0x197434c48ef8b52 0x27361eb83fe9397 0x23324e7c0b51101)) (q (w 0x178c3ab48cd816a 0x10d421d83ee8eaf 0x1d76134875c93a3 0x274e10385c7048d) (w 0x100a4eac4890b3d 0x25124ebc3ff0056 0x101c11a8239042a 0x15fa4ecc0b9053a)))) (q (q (q (w 0x14c431949db840e 0x2dc17f840093bb 0x278619284ba93bf 0x18b24f1c5d50a6a) (w 0x24d24f2c5d50a52 0x6d409d49e78bb6 0x27ae152841693d3 0x8d24f6c2a50c21)) (q (w 0x101a4f7c12f04d2 0xbf4202449b8936 0x16dc232861493e3 0x17b4151860e93e7) (w 0xabc12349f58b6a 0x142c4fa49f7818e 0x27e610388ca93eb 0x101620183830809))) (q (q (w 0x18c24fdc32f0e49 0x27e213dc28104f6 0x3da140c5cd0576 0x108a13dc27b07ba) (w 0x127a4fec41f009a 0x25e431849ff89fa 0x16b411349798c5a 0x16ec4f84a01840e)) (q (w 0x10ac2db875293e3 0x171c396475387ae 0x280e1dd835e8e5b 0x1d5a4cec5b51339) (w 0xa744f74a058a2e 0x281e100856293df 0x25a2504c3db0805 0x74c2af496989fa)))))))) (q (q (q (q (q (q (q (w 0x282e0dc851083a7 0x2712431c5b510c5 0xe8431949c58b6e 0xca4261439f873e) (w 0x6dc2884a0d8bb6 0x28461ee89fc941f 0x284e1e180730109 0x3ea2adc3a10ab5)) (q (w 0x44c2504a1580de 0x137e0b684de942f 0x108a4e6c2fd1399 0x27a424e4a1987ba) (w 0x27a62c385990946 0x149a50dc5df04c1 0x27243aa4a1d8392 0x287e22786149393))) (q (q (w 0x288610885bd0475 0x26a511c1b30275 0x922512c3e101e6 0xcc44be4a278e62) (w 0x25f62ed84210846 0x150207ec07301f9 0x84c11b4a2983ae 0x7bc3ac4a2b825e)) (q (w 0x28b62ee82588eb3 0xd82517c5d50975 0x1d2a518c379086a 0x17743db474b8bb6) (w 0x12cc0e481508f6f 0x12243634a33895e 0xa9431f8416946b 0x28c0558650946f)))) (q (q (q (w 0x266616489989473 0x28ee2e98731048d 0x18340db82750331 0x8b410d4a3d8c22) (w 0x1acc113422d811e 0x27362dd89cc8d67 0x264e2eb83dd1325 0x104a51fc2890c09)) (q (w 0xf2c2e28a418192 0x28d62658a349487 0x14fa522c1a50c11 0x8920f0c1e1075e) (w 0x1052522c289148a 0x291e06d82490076 0x22e24c8c2c31321 0x58c41b4a4989ce))) (q (q (w 0x1cde2d28736906f 0x27c23a8c7510825 0x1fca525c3d70856 0x24d2526c5290baa) (w 0xdd419e49358912 0x14542358632949f 0x294e1c2830a94a3 0x295631b85950851)) (q (w 0x28aa4d8c0511361 0x28ae13485bd0522 0x21fc3ee87211071 0xe9c1994839935e) (w 0xbf4203487f897a 0x21fc36349af8b76 0x295e10b825890ff 0x143a52cc2850ef9))))) (q (q (q (q (w 0x101a52dc38b0372 0x2744074a5d8b2a 0x297e2988298901f 0x26a241bc5dd106d) (w 0x143a530c5d9058a 0x171c1244a63835e 0xe1e1c3830c94cb 0x282a533c09d0eb5)) (q (w 0x18ec4fa438b8716 0x282e31c8a4c93eb 0x25324e6c42b1399 0x16d44b4494d8b7e) (w 0x1ab62d886ac92d3 0x21e235bc4530d6d 0x16cc460487984c6 0x1ed62d787b49183))) (q (q (w 0x1f7a4a7c5af129d 0x175c4bd47df8ad2 0x20e631e883892f7 0x9ea154c63d0551) (w 0x177444b427b8b1e 0x20762e7881c912f 0x291a4ecc5bf13b1 0x16c43534a478ba6)) (q (w 0x24662d489188d4f 0x25024abc5ab12ad 0x175c12a4941833a 0x289e2e98a2684ab) (w 0x155a3a8c5cb0ea1 0x163426145578c7a 0x169c41e44bf897e 0x20f61b7894e8987)))) (q (q (q (w 0x225a13dc09904f5 0xdbc48c48978596 0x253e22989569233 0x155a4a0c5a91281) (w 0x46c3ad45578b72 0x293609387d092af 0x126a534c4850f61 0x184420b892d0b2a)) (q (w 0x126e05c82ab08ca 0xd342b0853306d1 0x143c186817f02f6 0x6640168385027a) (w 0x6d420184070472 0x16542cb85f10bde 0xaac3b7892d082e 0xb62db84650172))) (q (q (w 0x105c0bdca5b0205 0xaae2d3822682ff 0x9bc04486590f3d 0x5c411482250382) (w 0x174410387af0492 0x67c112450f8292 0x524103850f02e2 0x143c00882288a1f)) (q (w 0x8a2287c173040e 0x14c0b945338242 0x524124492d8296 0x17bc22f876e94b7) (w 0xf4c06184148edf 0x912535c5cf062a 0x12c2536c26f04e2 0x7060e181c10faa)))))) (q (q (q (q (q (w 0x12143eac315095d 0x29c606780ec94df 0x29ce2bc856707dd 0x104a351c5670d45) (w 0xc6c3ce4a758186 0x270e4e1840f0186 0x15a417184e90925 0xf7421442e38af2)) (q (w 0x83c12445698bae 0x1f341f64a7781a6 0x6740924a7988a6 0x289e0678a2694f7) (w 0x29f62e085c70dc1 0x29fe2e285c70dad 0x1e1a540c4e71235 0x1e1e06c84770576))) (q (q (w 0x13123d6c7ad0d85 0x154a541c5d5104a 0x271a542c1bf0392 0x216a4e3c5750ade) (w 0x1a9a543c26702ba 0x10ec1ea4a898152 0xdd4275875e87ab 0x1d4221dc497092a)) (q (w 0x104a545c0c908ee 0x187a546c0c908de 0x1a4c1904a8f8e5a 0x29c17683f09523) (w 0xc8434686730c8e 0x43c12188d30076 0xf2c434846f0e7a 0x1d7a176c0c90b4a)))) (q (q (q (w 0x184a239c46d08e6 0x166420346138412 0x15c43f848698b0a 0x193c33581528fe3) (w 0x24d626489349527 0x1af254ac3190965 0x104a54bc5250c92 0x6ac2ae4a9981ae)) (q (w 0x190c32a41ab836a 0x19a40a8465580be 0x15ec25841518ce2 0x37421146698492) (w 0x8a254dc3df0bbe 0x297c4d44a9d8236 0x19bc354845494bf 0x2a8609b84a0953f))) (q (q (w 0x147430e83930a9d 0x2a9606286489547 0x1e72553c2c90c6d 0x2ec2034aa985c2) (w 0x50441f4aab8b7e 0x290623b8a40907f 0x5042624aad8b96 0x2ac626384bc955f)) (q (w 0x12ea559c11b02ed 0xc8255ac4bd009e 0x22d2347c6990d1e 0x91255bc5810b22) (w 0x5240ba42458292 0x170c10382449573 0x5240638242848b 0x2af623888349577))))) (q (q (q (q (w 0x2a2a55fc0a901d9 0x1a841db4ac18a2e 0x2b16277875e9587 0x90a563c149144d) (w 0xac4399461b8c36 0x1e1e2e287869593 0x2a42565c05d10e5 0x5044aa4a918ca2)) (q (w 0x2b3e06380ec959b 0x15fa568c0cf0fed 0x17544d44ad387a6 0x33c46c873c9353) (w 0x2b5605488c091b3 0x125256bc22107e5 0x96256cc1a3034e 0x82c3e94adb8b12))) (q (q (w 0x148c3384add8412 0x2b8632e867095bf 0x2b8e2f284510c01 0x2b962c08591046d) (w 0x5aa573c05d02ed 0x1d7a0bcc04102f2 0x46c48d4ae98a36 0x180a575c5ad09ce)) (q (w 0x44c5404aed8bc6 0x28cc327866a9503 0x13ac274875e8cd7 0x2bbe1da855489d7) (w 0x2aea578c0490669 0x27c4c54af3855e 0x27c3ce4af5814a 0xb9c45d83ee95ef)))) (q (q (q (w 0x8241124af985c2 0x2a417288c095f7 0xb94228895e95fb 0x1a8635083b892bf) (w 0x2bfe06180a101d9 0x2c0608e82ef092d 0x52e0a5831d111d 0xd0a581c10f0c39)) (q (w 0x7140ba4b0580ba 0x5dc0198170960f 0x19c40a386489613 0x179421a86009617) (w 0x30c0668650961b 0x179c1438602961f 0x2c4e28f86709623 0x2c5624282e511dd))) (q (q (w 0x2c5e1b783790a9d 0x2c6634c865700bd 0x33c01a80330fed 0x2c7633686669637) (w 0x13b4300836f0a9d 0x2c7658e8152963f 0x2012590c58904b5 0x15cc2584805816e)) (q (w 0x7140e684b09647 0x2c9e20e84c4964b 0x46c17286a30f61 0x46c242850e8d47) (w 0x1d1e17287468a1f 0x19223d8c13f0309 0x44c3ad4b298156 0x14c06680ec9657))))))) (q (q (q (q (q (q (w 0xd401d8174965b 0x154a598c321165f 0x1052599c39b0726 0x2cd65878651063a) (w 0x2cde175893107d9 0x248221cc4390afd 0x192434c89c30636 0x1aac22b49218796)) (q (w 0x1abc22b46958d2a 0x10542078b0f13a2 0xf2c1f783f106e6 0x269602e89a48d57) (w 0x2c3c3288b2f0829 0x169422889589387 0x20f421a845892b3 0xf2c47089bb062e))) (q (q (w 0xd8222cc397014e 0x257c1904b2f951a 0x257e328869306c2 0x1a3c0a48a770f39) (w 0xdcc17282ef1636 0xfbc1f88a7113a2 0xf2c39e83970b4a 0x1a3e2e280cf0e3a)) (q (w 0x238422c883d12bd 0x28405383971522 0x1e7618b82ec88b3 0x5cc0bb81bf02a9) (w 0xd6c48984dc82ab 0xf9421686e70e16 0x102c43686d905be 0x1054028830f08d6)))) (q (q (q (w 0x274449080c315fe 0x290c24685c507e2 0x2c044d2814b0952 0x16941e58485166e) (w 0x284546892086b7 0x52c5808b3706b6 0xf2c2e285a5090a 0x1aa41cb866e8297)) (q (w 0xdcc4e884570d56 0xd6e1e583ef07e2 0x2c3c328805301d9 0x10540018320885b) (w 0x19cc587842d0d1a 0x27442e2847506c2 0x16941f783f106e6 0xfc417782e50796))) (q (q (w 0x5ca001c5a50796 0x14c20a84578076 0x39c0aa44dd819a 0x116432384150cce) (w 0x28405383cb09ba 0x44c49786d88d1b 0x1714001868d013a 0xe521814b0b4a)) (q (w 0x121459a8b37165d 0xf2c39e83970b4a 0x29c2e280cf0e3a 0x11620a5c68f0142) (w 0x1a3c2d2814b0f3a 0x1c741e5873d072e 0x1b2400185c5019e 0xbbc58d8b188007))))) (q (q (q (q (w 0x29c44e8837305ca 0xe5c2d283ef07e2 0x33c38e83cb0e7a 0xe4c1b0414b8b8a) (w 0x30c58789b3127e 0x1643d540c3881a 0x1054076839700ba 0xfc44e883730192)) (q (w 0xf2c2e285a507de 0x1372206ca430006 0x198c4e1865114f6 0x137453d8b3088b3) (w 0x19fc321865f063a 0x197e22c86930cfa 0x198e52387eb09b9 0x19f636f87450dc1))) (q (q (w 0x44c29381e902e1 0x15ec33a823d0962 0x92415b82b1040a 0xbb432781491576) (w 0x16f4485867d0cc6 0xd84229829d0e06 0x2a3410e84590d82 0x198e22783cb0b8a)) (q (w 0x2c14324836f0d31 0x2741f58663062e 0x2a3420a80a1014e 0x1b62331c3cb0b8a) (w 0xa7438185bd1216 0x79c48a82728cfb 0x16f411e468d8aaa 0xa340d487030226)))) (q (q (q (w 0x149c34681e9053a 0x8142bd86750962 0x193c12482b70562 0xbb418e81491576) (w 0xdb41ba83770cfa 0x1a2c20a82f30cbe 0x171410e84590d82 0x6a62d283cb07da)) (q (w 0xfb40d482e106c1 0x27423b8a8d0cc6 0x169422c8415072e 0xf2c10e80a70142) (w 0x290c20680c90b8a 0xcec3d540038006 0x10540768397002a 0xfc41b9871d13a2))) (q (q (w 0x1b220d4c3cb07de 0x17fc11140038006 0xcee544811b051b 0x64614781910cfd) (w 0xdcc4e88b2d0185 0x6a41e583ef07e2 0x13e40f38b328187 0x193c33a86b906c2)) (q (w 0x82c1048ad9085a 0x46c24787e90446 0x274459686cd1512 0xf2c1f783f106e6) (w 0xdde2d285c50186 0x30c1bb833b0d99 0xf2c2e285a507de 0x1b32061ca430006)))))) (q (q (q (q (q (w 0xc061833b8152 0x16408680ec8007 0xe5218003014e 0x1b2202fc03500bd) (w 0x83433a40038006 0xdde0b384c08187 0x103615f82c30331 0x444a3442d84b6)) (q (w 0x4400b817688b3 0x55633381548023 0x123e1c883990a9d 0x5da27cc5eb11d5) (w 0x45415c465f8342 0x188215cc11b040e 0x28ba331c5eb04de 0x19f626385290912))) (q (q (w 0x19c233fc5d904c1 0x1a62346c1e903ce 0x2bea347c45308a2 0x71c0e74693850e) (w 0xfc41b989b2838f 0x4643ad41cf87de 0x1d1438446a98156 0x1802355c70b0d9a)) (q (w 0xd422b46e18aee 0x960128a2288af 0x1c762ec82c511cd 0x2ac23cec63b0e15) (w 0x1fae2ea84890a52 0x20f62ec82c50c61 0x23ae18b8057067d 0x127248ac1490969)))) (q (q (q (w 0x131c24e49218b26 0x34e06988d0928f 0x492468c489128d 0x5b40014947834a) (w 0x23d62f388f492bf 0x244e36c89130e0d 0x18224d2c1e505a5 0x20c627388b91062)) (q (w 0x244e36689130e15 0x26ce0e481c50ead 0x180a4e1c2b10ebd 0x2cd41b049d18aee) (w 0xfbc1f680a105d6 0x17142d283cb132a 0x288e2c9862c932b 0x1c1a523c211150d))) (q (q (w 0x26543824a778c7a 0x29ee00186d9148e 0xf2c4dd899505d9 0x11bc23a8a7b0b8a) (w 0xcec39b42ed8e16 0xa6c39042ed85da 0x265616d82dd08df 0x7bc0fb87dd1359)) (q (w 0x16f443a4995932a 0x1c0a43ac12f09aa 0xc04e89ad93de 0x1cdc19d873705da) (w 0x1764162889a85db 0xb5c15f87588e6f 0x1d6445542d785ba 0xb5e16b82950532))))) (q (q (q (q (w 0xa44dc5770449 0x226c302400384ca 0x36c18b84149157 0x105c22f83689377) (w 0x14bc14c85050eea 0xb2c31d87070592 0x29c0a581a893df 0x34c121803b0c92)) (q (w 0x17142d2873f021e 0x1a6436c80d912be 0xbb421a845308ea 0x113c3a2473f8e12) (w 0xbbc1f84a7b85da 0x1cfe53d873e950f 0x2344978a811359 0x216c382815b01c6))) (q (q (w 0x904489823f148e 0x11ac2d2840b0422 0x257c364873f0006 0x1b34176844f0d56) (w 0xb94177805e8007 0x3240d4841501da 0xf2c1f8868f0cae 0x52c06781a880bf)) (q (w 0xd6a0a5c5c50b4a 0x3240d4805f150e 0x17142d283cb0152 0x11d400182ed12be) (w 0x121451940038e16 0x6a613382d680bf 0x18b202fc66700bd 0xb5e19b83a5074e)))) (q (q (q (w 0x1c0a176c5e50879 0x290a19bc705146a 0x146c2a940038006 0x54e0e2815286b7) (w 0x1c22001c4770005 0x21b21e5c6d91246 0xc521443d81b2 0x195e1738aa88007)) (q (w 0xd0a39fc51f0c3d 0x694112486d86de 0x24be28f85509227 0x135427e85b51241) (w 0x68c0914921933a 0x26b61b7833c92bf 0x12f251ac96d05b1 0xdcc34a4a439066))) (q (q (w 0x21ee43d8258948f 0x12f23f6c12b0fd9 0x142c0cc4a7b8a5a 0x1f6e3ed87fa9503) (w 0x294a3fdc8fd125d 0x294e251849f0056 0x12c2543c5770c3d 0x2b12544c51b029a)) (q (w 0x15cc21d4aa989da 0x15541ca85509563 0x2bee153823c958b 0x2bfe27f82f90941) (w 0xa4c15085310a25 0x2c6602a80ec8a27 0x2302597c5350665 0x163425148c18036))))))))) (q (q (q (q (q (q (q (q (w 0x20bc0064b318b02 0x114c228875e9667 0x124624883f0966f 0x2ce63ac82cd14ad) (w 0xd6259dc3bf0ac5 0x48a59ec051061e 0x291c1f74b3f95c2 0x68c0c84a4787e2)) (q (w 0x141420682d49683 0x1c6a5a1c2670402 0xc7440e471b8b96 0x46415c4b45819a) (w 0x27d64fa87208573 0xeac4614b478c62 0x1a32461c5ed0c5e 0x77412b4b498c92))) (q (q (w 0x88c52c86a69697 0x1f562e787d494b3 0x2ac24edc5b313b5 0x188c310851f0a3a) (w 0x4e42514ab189f2 0xeec2b14b4d8602 0x17bc4b682f906d2 0x16d44ff4b4f893a)) (q (w 0x25a42c98b4e93ff 0x2d3e27e85b510c6 0x60a4d4c5371351 0x4bc3f6875902b2) (w 0x14fa0acc4891456 0x290c260475983ae 0x29342068a2c8fdb 0x28ae134821102ba)))) (q (q (q (w 0xa6415187211351 0x290e2698b4e9353 0x185a526c20b039d 0x25b24afc74f12be) (w 0x14140cc496992d2 0x278629589e0969f 0xa6415685311331 0x26f626389bc96a3)) (q (w 0x2a025a9c53f0fe5 0xa6430884170be2 0x2d4e4618b529503 0x2ba25aac537106d) (w 0x4541124ae98a32 0x2d6622480f696af 0xa0c04c844b07c5 0x5d204cc2170f6e))) (q (q (w 0x7440bc405780ae 0xf8e23d856882f3 0x2bfa225c5db1269 0x16f424d456989a6) (w 0x24d62e0874c8937 0x34a3dec5a10f79 0x16f45a640d38ba6 0x256e2ee895a95ff)) (q (w 0x28fa4f0c4cd13c1 0xf445464a3f8b5a 0x14ce2d88532951b 0x184a537c5cf14dd) (w 0x176455346138b66 0x24562e88914954f 0x202a580c5af1601 0x16a4421480b8b5a))))) (q (q (q (q (w 0x265613489949087 0x2a224ddc5d31375 0x18e45a84a898ba2 0x2a062da8a80969b) (w 0x29e2522c5ad1489 0x16cc3e44a798b56 0x23662e988d88f93 0x2d0a59cc2d11671)) (q (w 0x132c0ac4b438c7e 0x2d462d0860482b3 0x2c6a0a6c14d0381 0x16bc48f41c18ba6) (w 0x2a3e2e08a8e923f 0x144a58dc5cf1669 0x168c41845138c7a 0xb624d802c9063))) (q (q (w 0x5320acc26902b1 0xa94289414d8ba2 0x144e172882a8937 0x184420b85f1169d) (w 0xc9c1ac482b8532 0x183c53182dc966b 0x162c2cb826094c7 0x147428b8a90969f)) (q (w 0x2d760d3855096b7 0x8a23aac8dd0ea9 0xdec18548dd8232 0x46c52c4345868a) (w 0x2966105822886f7 0x2d7e05883db0ee1 0x27aa5b0c2c51185 0x26a43a149eb88ca)))) (q (q (q (w 0x20ac0fa82d896c7 0x58c0cc4b65854a 0x1bc05b810296cf 0x10541cb8a9096d3) (w 0x2a462be820b0e62 0x1e4a5b5c0030de5 0x1c0c5b6c4890992 0x1b9c11481130236)) (q (w 0x3b402e80591522 0x169c0648b2d0952 0x2dac2e286c90d9a 0x2dbe51481849523) (w 0x21fe0ae85dd10fd 0x1b1c08983a716dd 0x8142cd84a70452 0xdd423944a782ba))) (q (q (w 0x1fc439f8497092a 0x1b1e2bb857b043e 0x219c43f806b0019 0x17742cd8219094e) (w 0x8a410486c6894f 0x47c35946c78446 0xba43b6487f8446 0x1a623b6c1210a66)) (q (w 0x104c45283d105c6 0x1c1c363879c85c7 0x1034187819b066e 0x15f41698415055e) (w 0x44c1118229050a 0x1440d48b390302 0x3242e2826701da 0x1b340ae85dd0952)))))) (q (q (q (q (q (w 0xcde26586cf099e 0x144253884701d9 0x18fc31d8b390312 0x5742ee85a70352) (w 0xcdc20586cd04ce 0x98219bc6d91522 0x82411344a7842e 0x13142cd8a2c8d8f)) (q (w 0x1c8c1878515055e 0x177420984110ea2 0xcda423c4770d9f 0x9bc58e4a918f0e) (w 0x130c0e281c10346 0x1d6c399824914e2 0x70606785d3040e 0x1b2c54889c50da1))) (q (q (w 0x12a4001816d0382 0x25240e046cb866e 0x33c2e982070eb6 0x18ec4d488209293) (w 0x29c44a487870da2 0x90425486cb04d6 0x16c454e4337866e 0x1b4618183688d97)) (q (w 0x1d44452839912a1 0x211a4a4c5cb0822 0x172c0ae82670192 0x2b2a4a8c6d9108f) (w 0xf4434c8407076a 0x2a4620988a50792 0x18442ca842f0ee1 0x16dc20582a508ca)))) (q (q (q (w 0xb7c3568702953b 0x13942ca8407135e 0xa9423289eb0c22 0x254454e85b70d92) (w 0x5524a8c337013a 0x254437941558c8e 0x1ffc38149518006 0x2d6c17e80530076)) (q (w 0xf2454884070dce 0x2a2c20984110a3a 0x211c36480c908ee 0x1b6438385b708ca) (w 0x29404e80030de6 0x254431f8337013e 0x1a1417a43378b96 0x211e1b6833e8d0b))) (q (q (w 0x1c8a19bc3370d99 0x25243a88413039a 0x51c05649498b96 0xcde3c3833692a3) (w 0x1bcc19b89c50e15 0x11341b443378006 0x1dd65a687749523 0x2a7623683d10825)) (q (w 0x15542a984f11625 0x13c634c868d076a 0x35e32480d71149 0x1c8c3118841081d) (w 0x36e06d88e28e47 0x139408d88131151 0x204e4ce860d0e06 0xdec358809d1159))))) (q (q (q (q (w 0x203c11148418b6e 0x26f2407c11b0d62 0x81c45448ad8b6a 0x2b2e2ec8b6091c7) (w 0x2426111820b1211 0x1714589c14912a9 0x81c52d4b39840e 0x163c2ce8258969b)) (q (w 0x2d8604e837a96b7 0x8da1a6c34d0ac1 0x12925b7c269024e 0x13641a64985930a) (w 0xd362038403085e 0x297e151872114bd 0x167c203808f0435 0x2dc60df8902811f))) (q (q (w 0x27b62db846513d9 0x267449085ef0da1 0x21042ca88129243 0xb7c35648138b6e) (w 0x165427284070d5b 0x204c1428611082e 0x204e2db837b013a 0x157a420c4fd13d5)) (q (w 0xba424b49eb8756 0xbfc3d8411d823a 0x10bc1a8834f03ba 0x64c2018407069a) (w 0xaac10386d885d3 0xba42ca89ec869b 0x16dc41582010816 0xa144cc834c85d3)))) (q (q (q (w 0x20ac0c987430a62 0x2d0c3c386d8869b 0xd3438582a5146e 0x16dc36682e9013a) (w 0xba414f875c85d3 0x116c230836885d3 0x2b421a7c921069b 0x157a3a1c149062a)) (q (w 0x274076475d8a86 0x1d0e2e987428f63 0x1b32287c1490a1d 0x11944094921805a) (w 0x248438185a30d92 0x248617f8aaa9027 0x1c6a409c8411025 0x184238dc8230aea))) (q (q (w 0x16dc38585ed08ca 0x186c5134841854a 0x1c1423b88228c37 0x16dc30885e1066e) (w 0x210415288130e0e 0x21063c383ca9027 0xb6232802d1025 0x5ec31a87e313e5)) (q (w 0x35a31ac0b90206 0x1ac2068c8a501a2 0x35e08d88a91212 0x5ee232817b13e5) (w 0x1d02358c1e90ebd 0x18d218dc5190636 0x18d615284650b6e 0x149630e81cd0a49))))))) (q (q (q (q (q (q (w 0x92a3f1c4c90939 0x8bc4d7424b8282 0xc44171422f8b3e 0x204e31f8a0685c7) (w 0x214433981c9131d 0x5417a485194de 0x1312452c341067a 0x27c32849098b26)) (q (w 0xbf41ac498f814a 0x135c3c9499989ae 0x27ce31f802c93db 0x1a2a503c3150f95) (w 0x2b043ce4a37961e 0x1c144f98707005a 0x27cc23282e893e7 0x2b0438542e98c7e))) (q (q (w 0xba4537c707138a 0xeec1df836885d3 0x258602d89609557 0x19aa53ac3d314e9) (w 0xd3a335c31514d6 0x18fc10088130ab6 0xba453784d509fa 0xcda174c70513e6)) (q (w 0xba4016863f0c6a 0x156e15f87ee869f 0x1e1c385879d1329 0xd3c19b8a2b0db2) (w 0xb8c208434f85d2 0x18d619b82e885c7 0x18d43ce85fb1081 0xb631a80b9005a)))) (q (q (q (w 0xd3c1748159066d 0x1dfc558402d805a 0xba61d3853e82b3 0x2d3c21481dd0972) (w 0x176431886330b2a 0x18ce05d8880869f 0xfba31ac52b1131 0x50c585477f8f2e)) (q (w 0xe4c2bc840e8f2f 0x231c12447ef931a 0x81c04f80a50f2e 0x12ec02781689027) (w 0x99c3bd4841897a 0x141415184168ef7 0x231e2c08ada9133 0x1743ff81bf02ed))) (q (q (w 0x2c8c30f47ff8236 0x12245b384c4932b 0x28ae15e873e93e7 0x176c20f85990989) (w 0x81c2e88a5a94df 0x29961038a6494b7 0x1b82558c00701c1 0x1594304456b8ad6)) (q (w 0x17b423446078c0e 0xcbc51744698be6 0x37400646098a6a 0x13c3f546e181be) (w 0xa245ab47eb8cfa 0x86406e809a945f 0xc36a409b87be 0x1ae427d46d58dae))))) (q (q (q (q (w 0x179455444fb8cee 0x11b444e46b98bce 0xb4379489d87a2 0x6840b84ac18006) (w 0x22b2568c1171236 0xdcc4d648ad89fa 0xde61bc8a9e935b 0xcf64c683130679)) (q (w 0x218a56dc5090949 0x2952585c5ed0c72 0xebe2eb83a9075e 0xfba52ac0a31651) (w 0xcd42144b0f879e 0x2d0e1ce83349653 0x27407588731275 0x240648081ea90e7))) (q (q (w 0x10a239cc0e10e71 0x2a43514b5781c2 0xb84276871e8d47 0x15dc2fe82aa8e3f) (w 0x1f662d087d896cf 0x193c1e8846d1531 0x294054809f08aa 0x884421446d8d3e)) (q (w 0x23bc4cf85790a26 0x1df4249469f85ca 0x21aa249c579089e 0x1c7a3beca05021e) (w 0x43c49a471f88a6 0x1ff62f187fc9533 0x20625b9c05d157d 0x2744244b7583ca)))) (q (q (q (w 0x2dde27386a69093 0x202c144811f1135 0x15dc155489b8b62 0x15d420a4b798d86) (w 0xf041ac4b7b8ada 0x2dfe010835896fb 0x15962ba85650f89 0x98c11f804b10b5)) (q (w 0x27c32347c58422 0x34c39980ac8c8f 0x200e40188a881a7 0xfb62d7874707d9) (w 0x16c02a85cf0cd5 0x18d619786348cd7 0xe8e04283a300f9 0xa4a3a3c4ff0939))) (q (q (w 0x15dc36141f383e6 0x2e0e34382f09703 0x10b25c2c09f1525 0x1744b247bb8f76) (w 0x9240e2898a92cb 0x11741b44b878812 0x2c40064b8988c6 0xd762df835c9717)) (q (w 0x3ea5c6c4890d89 0x3da5c7c08d0126 0x2e4608180f78886 0xe5c4558a310c05) (w 0x1cc405284151636 0x88c2bb857d0416 0x10562d085c5044a 0x10421aec3db06b9)))))) (q (q (q (q (q (w 0x2e4e01d8a31821e 0xdb417a4b959526 0x100e22e840285eb 0x88a5cbc29f141d) (w 0x2cea5ccc19f033a 0x288c2624b3b8a0e 0x2e6e2f488229447 0x191221dc1170875)) (q (w 0x43442b4b9d8292 0x18bc3ac82d4973f 0x2e8610687968eb3 0x21522b2c565113d) (w 0x18c20f9c83b03e6 0xefc4d3483b8b2a 0x7d414c8968913f 0x18d62ed863492d3))) (q (q (w 0xcd24d3c4ff11a1 0x19225d1c9931422 0x27b25d2c05b00aa 0x1fac19949ed8262) (w 0x1e5c1244ba78cfa 0x27925d4c57d079e 0x231403e49e58c7a 0x2eb628088d09757)) (q (w 0x23ba452c6871149 0x17043974baf890a 0x196448b472f8576 0x18fc14c8a42922f) (w 0x25a631f89689763 0x27d62eb89f51185 0x2d1e31d85d7168d 0x10a24fac63b13e9)))) (q (q (q (w 0x922129c59d04a6 0xc3c2574bb38196 0x13240ee84c0976b 0x15042ed83290912) (w 0x175c48741dd8a76 0x243e10182d88a77 0x14ee297847d0a75 0x494173801707e1)) (q (w 0x18d62638634824b 0x150a292c5250c41 0x150e2ae85630c7a 0x9720f1c1e30f85) (w 0x158e2ef821901ba 0x266603283271331 0x12625dacbb50841 0x168457644998346))) (q (q (w 0x25e62f9897895db 0x2ede2dd83091275 0x260a499c63d1265 0x77c3cd49838c72) (w 0x28f62f68631147a 0x15025dcc5b70c72 0x1b843a5454183be 0x1ecc2894bbb85fe)) (q (w 0x191a3d9c2e509ce 0x165c12c4647814a 0x1fba5dec5d90c6e 0x5417843918722) (w 0x2a9605f8aa48fdf 0x1bde37b80030dfd 0xcb62ee832d06ed 0x12f23c6c3e10f19))))) (q (q (q (q (w 0x8e412682c90a82 0x2efe10885dd0132 0x84411c82510ca5 0x20dc0ef826084a3) (w 0x2efa41bc5dd02c6 0x9d41b48333112a 0x17743628261074e 0x2c2de82110912)) (q (w 0xf7c1ed8595032a 0x2efe1f080970122 0x84413a824d0471 0x14444f08368849b) (w 0x127c1c2830b04eb 0x221c14b82310946 0x16f424485dd0132 0xf6c2ca81950012))) (q (q (w 0x25e1f0809707be 0x25c1268bbf0979 0x16f424485dd0122 0xda444a8332812f) (w 0x9841d3883301ba 0x17dc00586c5097a 0x25c2cf87c304fa 0x16f42ee84890422)) (q (w 0x9d204cc195032e 0x294c251849f070a 0x2cc04688870466 0x17dc13e809904a2) (w 0x167c13f85f104f2 0x12242ee8195012e 0x235a04bc5bd0422 0x66409a849f036e)))) (q (q (q (w 0x25c2de848902c6 0x127c28085408133 0x167c0cc82330c56 0x24441b826104ba) (w 0x25c2de8211011a 0x26425e86c5074e 0x8f2048c5dd0912 0x16f409a849f036e)) (q (w 0x6641318882836f 0x26425e8091036e 0x84424485dd012e 0x2bfc52988808123) (w 0x3204bc5bd0272 0x25c59984c102ce 0x24410884890bba 0x26600186f8812f))) (q (q (w 0x3204bc263012d 0x128c0158a53065a 0x8442448135036e 0x26da118c0910b7a) (w 0x1d1c1b442338b7a 0x9f42cf83d90da2 0x12e4199804d04c2 0x8cc0cc85bd0422)) (q (w 0x177404b848912b6 0x4e4006424d8a56 0x3213ac16704a3 0x59c13a82798ff2) (w 0x24412684c104eb 0x9362ee80970912 0x9e6006813904f1 0x24424482750979)))))))) (q (q (q (q (q (q (q (w 0x128a13ac5dd012e 0x167c09a81b707ee 0x984419862b0592 0x59c362804d106e) (w 0x16f4108848904f2 0x9d42ee80970122 0xcb457f800c812f 0x122413a8097049a)) (q (w 0x24413c40978122 0xcc41bb41b78912 0x14ac288424d8bba 0x8f424f8369052e) (w 0x340158945060e 0x128a13ac5bd0912 0x6643ca827504a2 0x130425d81630462))) (q (q (w 0x2442de82110bba 0x122404b824d036e 0x29ec305851084a3 0xf740cc859f02c6) (w 0xc1c11e83690f2a 0x4e4251849f14a6 0x8442ee8231001a 0x9340db80910b7a)) (q (w 0x94419783290912 0x98c2b14091812e 0xf743e04097801a 0xda41838ada836f) (w 0x6dc04b85bd0272 0x16f410884890bba 0xcbc1988091096e 0xb2409a8afa812f)))) (q (q (q (w 0x286c2cf80f10bf2 0x3741ef80af0ca6 0x16f410884890bba 0x12941c48276815f) (w 0x3409c8307016a 0x16f42448073015e 0xd941988091096e 0x283c25240af812e)) (q (w 0x4e444088b50056 0x12242ee85631666 0x12dc26385bd0422 0x25c05782630122) (w 0x20bc071825c8057 0x25e10885dd04c6 0x974206808d0361 0x17741318097145a))) (q (q (w 0x24425b85bd0422 0x220c4f9402b8056 0x6c414887dd0123 0x8442ee82631216) (w 0x2a0a04bc02b0b7a 0x4d446b40af8bea 0x38e2de840d0fba 0x17740b384c503be)) (q (w 0x9620d8c02b0912 0x59c10881b104c6 0x221407141b18bba 0x6de13185dd110e) (w 0xa443ee829b0121 0x6dc046800d116a 0x177413180970362 0xae01585bd0422))))) (q (q (q (q (w 0xe32048c0df10f9 0xb943da4025804a 0xf3422882ec812f 0x6de10b87728363) (w 0x77e2dd82fd1759 0x4e411c82150019 0x26ea118c2350b7a 0x28743a042518afa)) (q (w 0x275213ac5c3111e 0x54c12442798b76 0x99c4c84153848e 0x15cc429863684fb) (w 0xdc452742918bc2 0x1d32176c9ad0f7a 0x2b2a183c9bf039a 0x16fc3b1430b8c76))) (q (q (w 0xdde161877a86e3 0x2c421f0c29b16dd 0xeb41d743f78b5a 0xebe269889e875b) (w 0x2b8a071c2c301c5 0x18fc52144b78b56 0x150631f882a8a57 0xc6a06dc5d301b5)) (q (w 0x16b4517431b8b9e 0x2be2c980ae8ba7 0x22aa1c8c5cf0721 0xb941f645cf8b5a) (w 0x17e62de898487db 0x19a2305c09f14b1 0x18fc5b2462b8ba2 0x16c62d8876c8ca7)))) (q (q (q (w 0x245a334c5a91005 0x16f411746c58ba2 0x19ae02e866a845f 0x11b2367c5cb0d9d) (w 0x75403d446d8b96 0x15a203dc08500fe 0x156a012c4ff004a 0x3d62fb829301ea)) (q (w 0x21020eac2f9134d 0x7462ae84bd03a2 0x295a2adc2191449 0x145454547478592) (w 0x2bb40d287a88ec7 0x1c123b6c5a10512 0x18123b9c70314d2 0x2a9a21ac5e5086a))) (q (q (w 0x1dee0ca81970a7e 0x177c00580dd1651 0x98c20682588017 0x132418084a28f6b) (w 0x9c413782468f83 0x1224264874884e3 0x2c450447498bb6 0x4bc1a281d09007)) (q (w 0x12242ed84bb0272 0x16f426388d1137a 0x16405380ec83a3 0xc01686f4868b) (w 0xe6449a46f58dfa 0xe4c49a4397872e 0x37c50d4393872a 0x7140e684b4872b)))))) (q (q (q (q (q (w 0xd0417a833e896b 0x144e054851285eb 0x1c9a415c593155d 0x1ea2417c5c30292) (w 0x4c40c548378b4e 0x214e17c8b7c9083 0x26ba43ec63d124d 0x160c4b7488188ba)) (q (w 0x225657c83f2910f 0x25323c4c2110f11 0xaec465489f88ca 0xa8e15189c89157) (w 0x235e22884530d41 0x242e27a8ad915d9 0x19cc5d288470681 0x149e29386bb0d7a))) (q (q (w 0x210a339c66f116d 0x32420846bb85be 0x1af618284008823 0x16644f480210f25) (w 0x14fc3e18636908f 0x22de54c87568a7f 0x18da48bc1e7166d 0x266c31b4927969e)) (q (w 0x1eda4a2c5950792 0x18da3dbc1990f86 0x249a25cc4290972 0x12bc25985150282) (w 0x32443249278bb2 0x25be31f8a3492b7 0x12ca420c06b1081 0xf242bc824912e2)))) (q (q (q (w 0x294431549858afa 0x21f24c8ca2715e6 0x2c624cdc201099e 0xd9c4bc49a78196) (w 0x154c0d0890092f3 0x33c30d41a18a9e 0xea61d48af08c37 0x16e44b4882d12d9)) (q (w 0x1b32416c201053e 0xa7c36649018fba 0x1f361b987cc936f 0x1b7a4ddc0e702e5) (w 0xa7411c49bd92c6 0x27da4dfc0b90b7e 0x26f42e389bf040a 0x26fe32484f0937b))) (q (q (w 0x8e410988c505a5 0x16fc4de829d0172 0x116622c80ac937b 0x8ca00cc0190ce5) (w 0x18aa119c489098e 0x94406d46738292 0x9461078ba081b7 0xb7614f882d05b9)) (q (w 0x2e2a416c47b12f1 0x2dc2134979816e 0xae44dd875a884f 0x296c15980c10196) (w 0xae60a485c70f5e 0x1d9a4ddc11314cd 0x11362f9847b089a 0x272614385e716a1))))) (q (q (q (q (w 0x91c13881c51681 0x113c33449d58492 0xdd61ba84f693e7 0x113c2ff86ad0801) (w 0x1ab6484863689ef 0x242610385c7170d 0x27de2eb847b1431 0xa0a1aac32706a9)) (q (w 0x28260cc87210f86 0x23fc3a288bf0469 0x864006429f853e 0x283e13186cc917f) (w 0x1e2250cc20b15a5 0x2a43e44a1d84c6 0x285e16f8a168f93 0x1d5a43cc8790d99))) (q (q (w 0x141c3ae4a258a2a 0xafc20682c312da 0x2e4407d475d86c6 0x1d7a150c2a1145f) (w 0x258c3664a3587ee 0x1d9613387649487 0x88a527c5bb1275 0xa245768a51834a)) (q (w 0x29661a5842894af 0x299e15a82bd0ebd 0x2daa4dec9bd0ded 0x80c1694a698b7e) (w 0x2a66131840d053a 0x23437d8a690471 0x236108826301ba 0x37c025887b0df5)))) (q (q (q (w 0x4cc1088263001a 0x98c54c829b011a 0xc4b186f2811b 0x26ba43dc5df0df6) (w 0x1cee4da873b089e 0x236366887b0119 0x113c49089770e75 0x5840018b510de6)) (q (w 0x163c2ef82570df6 0x10b420683770b02 0x98c142829b0fba 0x108a0b0c5e30422) (w 0x1bec42b846b14b2 0xf843c2858714d2 0x844131842d09b2 0x25aa1bbc8e9055e))) (q (q (w 0x11c0ed800d0646 0x11dc37d83c51002 0xabc0fe885708d6 0x21ec474825d085a) (w 0x279a023c21104c6 0xabc0b584cd144a 0x97444283770df6 0x2adc2c28a6911d2)) (q (w 0x5840238007116a 0x1b9c3838709011a 0x1e366821104c6 0x1c2a023cb6b0df5) (w 0x1c38382631072 0x13343ae40078d9a 0x23616283bf1676 0x98c003863f05b9))))))) (q (q (q (q (q (q (w 0x27aa003c7070d9a 0x10a20b0c4810776 0x2b0437d426392e6 0x2134127826305bb) (w 0x162c2ca85ef02c2 0xafc4b6808d0c1e 0x23631f840d0a0a 0x1c0c379811b0f91)) (q (w 0x1b9c1618bb10d92 0x16dc003844f0e0e 0x141420b86e7011a 0x6a4383863f081a) (w 0xb0c14c87070c7e 0x16dc2328540811b 0x1f24227837a82c3 0x46c0b086f30676))) (q (q (w 0x18fc10e86c90e06 0x18fc0468765000e 0x58638386e70a56 0x1c1c0b0819712dd) (w 0x2bda046c2a5011a 0xc37d4161814a 0x93e27385648353 0x22e4353809d09ed)) (q (w 0x27cc40742998236 0xc8e161884e857f 0x1eb2151c2c50545 0x3ea1bbc4e70b52) (w 0xcdc37240f781ee 0x253c3af437b8dda 0x854059823c877f 0x139c2d487da87c3)))) (q (q (q (w 0xda45c486bc8903 0x14164058a3489ef 0x94612382510485 0x207a295c8bd0d99) (w 0x100a237c82108de 0x219c444440387b2 0x210c142885e8a83 0xb942d7899f0f66)) (q (w 0x14d423e879a8acb 0x944277856a8b03 0x1474554456b848e 0x117c23383688b17) (w 0x119e1a68b6288bf 0x2ea22d4c99306d1 0x19bc34245ef8ade 0xa2448986028c1f))) (q (q (w 0xfac303466f8b5a 0x1a162d68943044e 0x2ba235ec48f0e81 0xdbe2a8855506de) (w 0x1a162738b810d09 0x8da372c29d0d99 0x231214dc1350536 0xe9c3cd473b8bea)) (q (w 0x1c962eb847d0e4a 0x243421589df0dc1 0x1d7645a86cc8e83 0x1d9602d80a501d9) (w 0xb6416d829d04d5 0xa762c18a5c84d7 0x1d7a3c2c5010a85 0x12443f447ad8362))))) (q (q (q (q (w 0x1246054857b0af2 0x200403e80431685 0x2da23d9c3a900e2 0x2e436647db88c6) (w 0x14c40e9862e8173 0xd9c23d8ba283a7 0x85610a86cc8fbb 0x200628f88fd0aa5)) (q (w 0x222a407c63f1131 0xed41a141a5834a 0xa9c366481f8f9a 0x49e09386cc854f) (w 0x1b3210dc21d0435 0x8ec3664237846e 0x4ce09986cc8477 0x1b3211cc2390d99))) (q (q (w 0x8d4366423d847a 0x2d605a86cc846b 0x1b32059c0b30d99 0x16e436640bb8176) (w 0x16fe2df86cc8b73 0x1b322dec5bd0d99 0x4b4366426984d2 0x99613286cc825b)) (q (w 0x1b32108c2110d99 0xa5c36642138426 0x4be09786cc852f 0x1b3209ac1350d99) (w 0x87409d41398272 0x4fe10e813e8277 0x1b3211fc23f0d99 0x212c366482190ba)))) (q (q (q (w 0x1e8e3d186cc9097 0x1b3242ec8710d99 0x252c366485f91d2 0x21ee49186cc90e3) (w 0x1b323e8c7d10d99 0x1d143664885929a 0x155e2ab86cc8e8b 0x1b3241cc8390d99)) (q (w 0x273c36642a98552 0x222e4ec86cc9113 0x1b3244cc21d13d1 0x1dbc36648b59442) (w 0x1f863f086cc8edf 0x1b3245ecae50d99 0x20c436648cd919a 0xf2e1e586cc9063))) (q (q (w 0x1b3219dc21d0675 0x1d84366487590ea 0x23a657f86cc8ec3 0x23a19bc21d066d) (w 0x17e4366408f843a 0x8be11786cc8bf3 0x1b32489cb970d99 0xdc4366435d86ba)) (q (w 0x1f163e286cc86e3 0x92071c0e30d99 0x8c43664025843a 0x18ce31986cc8463) (w 0x1b32015c02b0d99 0x74436647b58f6a 0x1e263c486cc83a3 0x1b32443c8870d99)))))) (q (q (q (q (q (w 0x874423489f913e 0x24864de86cc908f 0x1b321f0c3e10d99 0x8741bd49239252) (w 0x8ce11986cc843b 0x1b3214fc29f0d99 0x11bc366437b943a 0x15962b286cc88df)) (q (w 0x14ca14dc29b0d99 0x1f92299c2ef0f02 0x1f0200ac0150026 0x11c453346cd8912) (w 0xe5c1a0478188f2 0x230411147c18726 0x43420d48c18156 0x24a60858b9e8837))) (q (q (w 0x20fe0ba883f0681 0x12fa46ec0a511b9 0x1de42c9859904aa 0xcbc23e86090a6a) (w 0x1de6142837684ab 0x2cdc3af82eb0901 0x2c8a175c4e7096e 0x15c32744818ada)) (q (w 0x2b844a340578f2e 0x237a4a3c4e709de 0x18aa4a5c3d70856 0x18b230dc1490c36) (w 0x18b62eb85f308f6 0x253642b8abd0ead 0x112a4a7c28516d1 0x1704515496383ba)))) (q (q (q (w 0xa860ca82a092d7 0x1dfa151c63b0545 0x41c123477f8b66 0x51c5d9496f820a) (w 0x197e08a865e92ef 0xbe427f84d30939 0x18f40fa82d4933f 0x134c555835e936b)) (q (w 0x7240e687ae86bf 0x139c59f41cd8b8e 0x2d4452286070bce 0x1ebe1098a828bcf) (w 0xba289c8bb0a25 0xbe09b84a50372 0x4642bd88fb0d65 0x4de1118227022a))) (q (q (w 0x27c20dcc1e706b5 0xbf4035801f108e 0x1945018368803f 0xf6444c800d133e) (w 0xffc40288030b32 0xd6e26982fd0b76 0x226400683bb1331 0x134c17e83db06d2)) (q (w 0xda41dd83549007 0x200c5c589f086ab 0xd6c231845d06aa 0xd7a1ddc2fd09a6) (w 0xd6c22e83bb003e 0x3200fc4d305fa 0x100c2cc835511d2 0x16ec05c81cb13e2))))) (q (q (q (q (w 0xbf400f835d09a6 0xd5605c8880803f 0x1b621adc3d906d1 0x44c006875b02b6) (w 0x8043c5818b1082 0x274440435d89a6 0x117405889ae86bf 0x61459586d88777)) (q (w 0xd641ae804f04ce 0x26bc05b800d00ca 0x8041e2845d0776 0xd5417e84d306be) (w 0x2e41348874809f 0x19459a435585fa 0x134c1e2897906bb 0x18f42b043bb85fa))) (q (q (w 0x1c2c3c5c52f0402 0xeec4d7844f0f7a 0x15a4250836909ca 0x1c241e284d305fa) (w 0x7c027842b05ba 0xf14269878a8777 0x13943b1855c8f17 0x2c44d7844f0f7a)) (q (w 0x1c2437d870b0402 0x3400f842b05ba 0xbf426983c506ba 0xd763c583bb0262) (w 0xebe100863d075d 0x33c3b684730ea1 0x9f43ab86d90566 0x150c3858515037a)))) (q (q (q (w 0x166c10083af0aba 0x267c0ea84ff0b1a 0xd541ae836906d6 0xf1426985bb009e) (w 0x10ac16e87090df6 0x200c097404f803e 0xf643c9899f13da 0x134c2dd804f0b32)) (q (w 0x103c23b870a809f 0x1c1459c86d9154e 0x278418783a5074e 0x267c1b4802f06b2) (w 0xf641fa8899108e 0x163c2ca83c90b32 0xf1426982fd0b76 0x1b2421586fb0b8a))) (q (q (w 0x1b62017c01f009e 0x1c2c59c863d0e6e 0xe9419287bd0e0a 0x844d78359089e) (w 0x1394280813b0052 0x1b241e284d305fa 0xb74384802f009e 0x9f600f842b0df6)) (q (w 0x15640a082d104b1 0xc3c1d384b30aba 0x2a84010840d06b2 0x1274241859b0b1a) (w 0xace2dd84d305fa 0x14542978a8b0e15 0x1b64159813b0356 0x9f446887051672)))))))))) (q (q (q (q (q (q (w 0xf1426982fd0b76 0x1bec2e2804f0d92 0x920d5c01f0856 0x13c1e282fd08c6) (w 0x64c0fe8784804b 0x11744d780b70276 0xbc02783c509a6 0x9f60d5802506d2)) (q (w 0x11043de89e50e15 0xa44d7844f087e 0x23440ef84e50276 0x6ac012836904fa) (w 0xb7438482fd0b76 0xbc00f804f0856 0x1c2c2358624804b 0x15f40648a410e62))) (q (q (w 0x2cc437d85c50452 0x134c17e84a10a02 0xb7438485a1004a 0x7c017835f0856) (w 0xd6402482d68053 0x14431e82030106 0x12637d80c901da 0x1f4c3248adf0961)) (q (w 0x1c2c2f183f71432 0xa408a81190092 0x17141e2835f165a 0x120c2c98b31005e) (w 0xbf425084e50f26 0x2db438286fb09a6 0x168402786c9004a 0x7c21582dd0e12)))) (q (q (q (w 0x10401f82608053 0x2c4006832706b2 0x113c4d7840d016e 0x2cc401783c50f7a) (w 0x140427287930b36 0x1b6426982fd0942 0x2db438286fb1672 0xb74384804f0d92)) (q (w 0x7c01483690856 0x18ba017c0250ad2 0x1c2c29782c90c7a 0x1b640148369005e) (w 0x1c142c985011672 0x2db42b487930942 0x134c17e80251662 0x13c364842b0df6))) (q (q (w 0x267c1b44025803e 0x1a014c5930be6 0xbe01285450672 0xc3c192882f0e09) (w 0x2aec0878ac68083 0x10433e87050093 0x1b64067804f0d92 0x7c21586fb005e)) (q (w 0x11ac3eb82428083 0x5243158a270a2a 0x6ae06786c90e0a 0xd6c00682150b3d) (w 0x12240ea87eb11d2 0x1b6402080290356 0x1bec26985bb005e 0x94027801f0856))))) (q (q (q (q (w 0x140409a84a08083 0x20bc59e8172826b 0x1b6438280cf0292 0x2cc42ec85d50226) (w 0x10ac37d83c50082 0x134c00f804f0d92 0x2e44d7404185fa 0x127427287bd089e)) (q (w 0xbf42dd858d0b1e 0x104385802509a6 0x7c21582dd0e12 0x1b2430d87048357) (w 0x59453d41df819e 0x2cc0b2c199001a 0x113c11789af0bee 0x13941b4835b0f7a))) (q (q (w 0x75446889e111d2 0x1b640ef848916da 0x10438581ab005e 0x1c240278025026a) (w 0xbf42dd86fb05ba 0x7e00f842b09a6 0x1802012c58d12b9 0x18f44c0402f8b42)) (q (w 0x13e37088708083 0x48a09ac0b30019 0x2b7411441ab9396 0x118c4bf416f82de) (w 0x11941528b6883bf 0x8be01d81508407 0x1f2213ec3b30a9d 0x1f92146c0a9051a)))) (q (q (q (w 0x127424f82df0226 0x2a1424042b38152 0xb5e28b85c91002 0x172447e81bf0901) (w 0xf7c06e8428837f 0xb844e543258bbe 0xfcc00d8123079a 0xb8605487c907de)) (q (w 0x1262055c0ab0a65 0x2b5c1f64327834e 0x1d6c4ea82aa86ab 0x22aa1acc207018e) (w 0x24558435b8b9a 0xd5449885128013 0x48617284910242 0xd562e380a906b1))) (q (q (w 0x19d21acc50906d1 0x124c425405780ae 0x4821aec2e50a56 0xb9457e874f067a) (w 0x48610384850d8a 0xb9634c86a11149 0x46409b87d31529 0x15c42bd82090416)) (q (w 0x190a09bc2270446 0x54a060c0c10196 0x3043fa8abf0066 0x171c4af865b0cca) (w 0x12f459784c08183 0x30610380c08197 0x54e2dc8557053d 0x8d20c5c18b0d91)))))) (q (q (q (q (q (w 0x26dc11c429f8dca 0x38c027433d8b72 0x1d141c488fe86bf 0x8e21b5c5b9136e) (w 0x1b221d7c5850b36 0x84c141412f825e 0xeee272838c8507 0xf662c185970471)) (q (w 0xfb622786bb080d 0x1f7c35c84750825 0xfd62d086050c0e 0x1b22207c8a70c19) (w 0xe742b04187830e 0x19f42948ba71342 0x27921cec4c70c7a 0xda423e86090b26))) (q (q (w 0x266c267837f087f 0x18f431689a11146 0x2184262437f8a52 0xb1c16285930852) (w 0xcbc49989e50e56 0x18f42ea852908fa 0x141c1e1855e8883 0x26842ea86250787)) (q (w 0x18b41bf844106d2 0x2402239c5290c7a 0x11d650782d50646 0x1edc0b18b270cfd) (w 0x164c2ca85970786 0x1754317826b0b06 0xdfc22083691342 0x11cc294863d0c5a)))) (q (q (q (w 0x9ac1e1872084d7 0xdfc316844106d2 0x9ae4d0863d0a52 0xc3c4f2882b0485) (w 0x14a451d88d908d6 0x1bec06c82af0baa 0x36616286d904d6 0x131c1ce89e30051)) (q (w 0x18bc2c9858304d6 0x18f429485d501b2 0x21f41cf83688053 0x18bc2f989a1102e) (w 0x18f429485d501b2 0x1b64404847486ff 0xe944378141144e 0x165c499846b1342))) (q (q (w 0x14a42ea80d90c5e 0x133437387030c7a 0x1b2413586fb06fe 0x17cc499847f0052) (w 0x14a42ea80d90c5e 0xdfc267826b0c7a 0xc3c0a087f68053 0x36606784bb097a)) (q (w 0x2b62137c26f12a5 0x2d040c882290af6 0x11e423884ea86ff 0x15ec10f861d092a) (w 0x77c186439f8aee 0x16dc23282031276 0x123419c86a30de6 0x1dc2186c28505ba))))) (q (q (q (q (w 0xda21d2c3d70856 0xe8c042844306fa 0xb3c168810301f6 0x8403f42cf80de) (w 0x1c45c78a2e8787 0x1d520cac195054e 0xb436a44418bda 0x11f41b444438dae)) (q (w 0x1364364447388f6 0xf862df83e088eb 0x94a23fc63b1245 0x175c41642538b22) (w 0x126605b84f68927 0x160225dc5ad0d25 0x175c3ee44cd8baa 0xa6e2de829a89b3))) (q (q (w 0x102275c2c71369 0x17b45a34041858e 0xc1e2e5830689ef 0x2a27fc2110f69) (w 0x168c485400b87be 0x141e2e887268a03 0x1d02055c5b30155 0x159c24845098bbe)) (q (w 0x6fe0e181be8923 0x32a289c51f0b15 0x16ac38f40cb8baa 0xa462b682908a57) (w 0x251225cc5d50971 0x16dc207452f8b1e 0x560538014881f 0xafa053c56f1309)))) (q (q (w 0x7dc36442998532 0x7e60fc86c883ef 0x1b22094c1290d91 0x7bc3644127824e) (w 0x7fe0ff86c883df 0x1b22100c2010d91 0x132c36444d589aa 0x135e26b86c88997)) (q (w 0x1b22267c4cf0d91 0x99c36444d189a2 0x9a613486c884cf 0x1b220f8c1f10d91) (w 0x19c364406d80da 0x18603086c880cf 0x32c0650d91 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(2,220453289377796),(3,100612830724148),(4,12215050373),(5,69521425950597087592112275),(8,26391030702085),(10,522464289576001541),(12,27203930345656096844718101),(14,114361021612165),(15,132506520821961),(17,8560262142083443769477),(18,1148548762098712766),(20,17114734823),(21,127008962437172),(22,16980287575),(23,68727664902236),(32,1148555360443703471),(35,1753300),(36,56630687752233),(39,968378385771298868),(43,1480759518735630159382039777918980),(47,970580657911900948314630455302),(48,9195020328),(50,110510113611816),(51,9195003944),(54,13490004008),(61,936861981587079302),(70,1144053405854859336),(71,340323245631276408314010312469946798882869),(72,8523364137141049639047),(75,486444291267928137),(76,139652204838999),(77,968374535534575763),(83,74357129228998971589320742),(85,55531041890309),(86,3099287203109908037636),(87,9408970008105223291046),(89,117107988783156),(90,10000310324),(92,14295408692),(93,117107988668468),(96,30831298131823994318684164),(97,1819484489450373164),(101,631419546256495281921452195974),(104,14647246270964299276292),(105,26297235908875982630600708),(107,250089278182088114108220383238),(108,609138438975003871654152167479),(109,391853303446970375),(113,125906900672564),(122,120409074098350),(123,8154307659574082158732),(126,120960037634196),(142,4280099542543949438981),(144,292188911920602758602935427125),(146,5922750836581683778209939072581669),(147,95118829191208),(148,95118829854760),(150,92919806599220),(151,125905154768936),(153,101166680678452),(154,959348643239854132),(155,2353039319605005615076588847964180),(156,125905155432500),(157,774711505958502453),(159,1026915284114505781),(165,391859900516728852),(166,56628540219439),(168,17531416839961858464342022),(169,77078356160944771928588340),(170,252556090025577527100190015492),(172,314472437570318808775186169892),(176,3320765255823652986886),(178,4990069519723467428909853051076740),(183,2353014545691577165555859915350020),(188,126455716831369),(189,76473782543651419266187412),(191,77380587588826833874288788),(195,8560118003803140194344),(197,8560118009300698333224),(200,558479892791279660),(202,95117890453556),(208,4169459600601727221800),(210,4685981958108189401125),(212,1753173),(213,247615211566051757398566412292),(216,563001636575420442),(219,860288146155643045),(220,508963388110790697),(223,69825900978223),(224,3763527634444456624148),(227,292187097019033137788999819302),(229,972894631259349140),(230,61026586763311),(231,2353007127724150102341988797956100),(232,4888650045273899197649841059971124),(233,633902378359595188228338614447),(234,9003096602489420095689),(237,13825794191),(238,76775645059170552631640265),(239,117111747215508),(240,131957436235919),(241,631425288912230717962780459150),(247,11879702568),(248,132503030849576),(249,17181376695),(251,11879686184),(252,132503030833192),(255,1450024),(256,16174686248),(257,16980287621),(264,12282388532),(265,12550823988),(266,12013690932),(269,837769598262722613),(270,8523359642333554999349),(273,32988905898004),(277,1153060608666992819),(278,837771247731761301),(279,21460573363691889757585447),(280,8449455563653923258420),(281,1085494519158644788),(282,846777896022474804),(283,9002857885867223318580),(284,9002857885867223187508),(285,9002839868169239298100),(286,9002857882567748780084),(287,140200014692404),(289,34088551759894),(290,463904850171043881),(293,105014568083478),(294,8560329705974398378119),(295,4612194980716792684617),(296,35665599322618872151064580),(297,8191322751510859112615),(298,9408884439713444389047),(299,855785096552431766),(303,8228198229658285039782),(305,609133602755144512689227243670),(306,101717107875892),(307,12416639016),(308,12415565864),(309,140203907670231),(311,572022031244566587),(312,531458295094239254),(313,37783211994021603106471980),(314,110621361578704934185582662),(315,990911774722244748),(316,75566940564456010818404530),(317,9445881505704490721435),(318,508967238280798281),(319,9076897086833086128283),(320,8523276341),(321,9224227824150619832372),(325,274751466596843564),(326,563009882509713444),(328,77078097798420454123036742),(329,1548462),(331,139100906020916),(332,65289853135174709530763305),(333,1031425481684394036),(334,1130524467044843668),(335,101166076821556),(336,95117689110668),(337,9408979022450364178605),(339,12684992564),(340,1148557009375191092),(341,32988906012692),(345,604186074354943536040579342389),(348,572013781216305193),(351,65289853135170858488602665),(356,140200551833772),(359,1157526818993012869),(363,572019281995890735),(366,2072790),(368,2353007129839880994182769282482216),(369,292188005152419547238335954948),(370,277328795266207825829244248134),(372,1080995317645107374),(373,309519165702374333741468598316),(374,572025877320769606),(378,97926681115942210632744964),(381,972890232944377989),(387,572025878461734959),(389,140204712779959),(390,76470018781774811960352809),(397,508963389520404559),(401,1040432681274720431),(402,999917328065290387),(403,522473086676082733),(405,7969961829224622252167),(406,8560329705973458854023),(411,139103723774005),(413,5704687637),(414,1139511872741081140),(418,46731995824133),(422,139103053717710),(423,633902377990552206066352316566),(426,68175425626165),(428,1139541013222342862),(429,8523276338),(430,5192923313021008477129379429294132),(431,1031442524449833012),(432,224306412503116),(437,140204712763444),(439,279807093676073700546348187692),(440,959370087072161844),(442,33853944789817235360546820),(443,563012082606768164),(444,490943492714561614),(445,968374536339898420),(447,307044192318060186777042665492),(451,1026930679424852100),(453,138554573168781),(456,56630687965263),(457,69827377635407),(458,7932955736241568268423),(459,69827377619015),(462,9408924972111030304968),(463,172883050861813888670178453306144035594286),(465,113811265781896),(466,1139528917520556180),(468,126457260597391),(470,9408807865323961368719),(471,1022420481855356980),(477,8117504253867792105581),(479,309512213788597724866498904108),(481,936839441732960389),(483,8855365006866798198920),(485,81372182396980),(490,14757823148216879308818),(492,1130506872912248884),(496,959370085729984564),(497,1148538315932745878),(502,4949435369221809484466168647098404),(505,50583239688212),(506,309520677302402239942294355990),(507,68726724976693),(512,990910679573102740),(513,1098998720098902164),(514,9002984002601856114836),(516,531458844581601302),(518,12819292332),(519,5192923331761425220960975106777298),(520,6308945990),(522,37782732284082502364332054),(523,1153060608667254972),(525,572025880072142871),(528,999917878962077846),(531,9002984002601856082053),(534,9076626847213796294806),(538,563013731471810620),(540,35667591764660558150385714),(541,19276098101260002734855728285442482217),(542,69824827531319),(543,77077913376038259665854668),(544,9445881522748867059900),(545,139102583701558),(546,69827377741879),(549,1071983720276877513),(550,77077138554231571474866308),(555,39035414544391),(556,25389360857959355314749446),(559,16980353230),(563,9408979022453518541006),(564,1148555908521558220),(566,122408425127858525367083029),(567,140754602623028),(569,140202699579596),(570,132506789158952),(575,140204713017396),(576,67627347927078),(579,224307217989731),(583,62129655373895),(584,55531981676597),(585,9445881515601102069975),(588,981903480318443653),(589,9408924972660718805168),(592,1062977070777794724),(595,9076653871010919268502),(602,531481385576685615),(603,68726725238869),(604,5172633488774476053746941877870742),(605,68723436593188),(607,1071984270166769830),(609,32989040254996),(613,128108608659496),(614,9445881522747994726607),(615,132506789404712),(616,128108608430120),(618,132506789388328),(619,128108474212392),(620,9408875425917187055816),(622,4353823459645763911687),(623,1049465172316979241),(629,1148550408748597423),(632,980486898678163469707078221865),(635,1148557008570138839),(636,69826907979835),(637,37480722248663321169739820),(639,1107986125191168052),(640,572025878931587117),(642,2535603291982183741980529763196974),(643,463909248217432086),(644,8191345278856858247351),(647,4280108551391263760425),(649,38388006967750691788636218),(658,906210496653208166023113195598),(659,2555860942179922658159066190561298),(661,563012081533165641),(663,77077802600975678533460038),(669,1148557009375387855),(671,5172623587974540044265836049186988),(672,609136625549358438073316745351),(685,986388933775622291),(689,968375087236694163),(690,55615199897253658359308340),(693,2535593388461279037014535565393924),(724,9408812373322709434566),(728,454903698095767557),(732,16980549684),(734,16443547700),(735,16443416628),(743,563000534983155748),(745,562979093835259945),(755,20771479574223626224264158461368246276),(759,210474894029341685010047090692),(764,4787215711312250152694669764755508),(771,68726725247036),(773,63775231475731),(775,30226466282644251840389124),(777,46733271195701),(779,46733271162933),(785,69826371108926),(790,1153061708313092311),(793,8449568153646620778548),(794,1085494519158989007),(801,213856219611140),(802,8523276326),(803,216057591799814),(804,218254266122244),(805,4612100396326377136148),(806,213858904293420),(807,222652312633348),(808,224851335888900),(809,1139544862318362814),(810,2656511300495478931460),(811,27203967239142594794635270),(812,531481387455406087),(814,3252517),(815,490921499461754888),(817,572022030170824763),(820,4612140932571314167849),(821,3800470679781305139209),(822,216057927548972),(823,563017027187785773),(824,217707194990636),(825,495452587550908438),(826,222105241501740),(827,224854020571180),(831,9408695262138332397718),(833,8523251547150365327510),(834,4612194980716322717749),(835,3252549),(836,3318085),(838,1783487578738401321),(839,1783494178157273166),(840,3318087),(842,558497487125069900),(843,222657145061452),(844,217709342736460),(845,218259904036963),(846,3318097),(847,4612194980716322824245),(848,504452641725202508),(849,454910296507981865),(851,486444288650321940),(852,382836208453361669),(853,120954735788084),(854,631423777755140872551546732710),(856,279801652587471652243129090089),(857,287220224957064504800886964228),(858,287220224957064504802296365062),(859,68726255427661),(862,35667481138247558564192335),(863,4612194980714644938793),(865,563017031214735420),(867,522450546083667988),(869,454892702778335252),(870,9003051565391755378821),(871,571983915489803958286568579094),(872,1031444175731146949),(874,117661972742198),(880,118209782145156),(882,1548340),(890,139103657705574),(891,138552828133500),(902,16913301621),(907,141295700902000),(909,4685981958111276752969),(910,140204712902839),(912,17114325164),(913,4990044759106894469259077324824638),(914,77380661434343326463181007),(916,463922444504735766),(917,1153061708313116883),(918,67624126308374),(919,8523595831),(920,51682885394454),(921,47832917008437),(922,9445881522748330311893),(924,631416523388494381341096427654),(925,17114816689),(926,47834259308599),(927,4686022498755535159343),(929,463918595274367017),(930,140204712886324),(931,77078097640791172657283238),(932,1040457422434017446),(933,1040449725718405270),(934,572025880072536158),(937,1139528917520589001),(939,69827377872958),(940,42540468498610616544949466179185377464),(941,30240126828564),(942,9002857885867223064628),(943,3320765255823988736044),(944,1098981675520647220),(946,40135731363845),(947,968384434159108228),(948,9408695262688423854230),(949,9076653869361651695763),(951,140754468692020),(952,1139529467276443796),(953,1035953263184617513),(954,9445881522748665733303),(955,972894631259349139),(956,851249056633888804),(957,631424986754742959876469121207),(958,69827377897575),(959,414377898989232148),(960,572009384579162156),(961,572019281996005438),(963,8523538487),(964,7932928714642998607924),(966,74357940935342691024519315),(967,96766553817221),(968,103366442475687),(970,74357940935341591244529842),(971,17531453724441157293981700),(972,90712930852902),(973,9445881522749001547998),(974,17249050750),(975,2140029502323630850052),(976,623995533130310267332200071364),(977,139100905914420),(978,9002970490152766119957),(979,623994323909329235074650570885),(980,522450545815232548),(981,30226466255621554296102916),(982,2535533958876396155676916703395866),(983,631419243840446817494164095028),(984,9999400968),(985,1035937878814097581),(987,631423173033954123608812273836),(988,454892702644117542),(989,9076626847213527859350),(990,69827377856604),(991,522471988305362964),(992,572025877454987272),(993,140204578291884),(994,140200014569524),(995,554006532015693844),(996,50583239565348),(997,40136872591401),(998,563017031415865413),(999,633901773896676373164203933900),(1000,139100503179316),(1001,31131979875570177766735876),(1002,495452590436966473),(1004,563009333223923732),(1005,117111747215493),(1008,55615199843205515028537396),(1009,73753182900152593737654468),(1011,382843355278901268),(1012,46732801359908),(1014,628947897750361596845895303334),(1015,11953868503918762827785),(1016,69825297104947),(1017,9445881522749001547966),(1020,8560320698775009263749),(1021,4686022498755535536175),(1022,572025879736918108),(1023,454903698095988777),(1027,4949452701291341560523349159223346),(1028,454903698095939622),(1029,563017031214342189),(1030,554006531545792532),(1031,139104395952301),(1032,9002984003701568995476),(1033,982960056644340609500383092757),(1034,69824827285557),(1035,9445818464106941358256),(1036,40135395975206),(1037,69825901289545),(1038,495452589698629654),(1039,37783433390990831190089736),(1040,846777894210412596),(1041,572024230469492830),(1042,1148549312122667180),(1043,972895730301067411),(1044,454910296507842580),(1048,55616048501530842670792756),(1049,1144046262788087982),(1050,38387490413869084560539692),(1051,32989040255012),(1052,140203907285044),(1053,9445881518899100016830),(1054,1153061709118423223),(1055,4990062091780815136696132941717512),(1057,563012082606833700),(1058,1144052858179518559),(1060,972894630654484501),(1062,139104395657399),(1063,8523251547150365376687),(1064,2555860939762476901350322098241609),(1065,8560320687229332144264),(1066,140750106329271),(1067,69827377741886),(1068,69827377684542),(1069,1148519072331612326),(1070,1022420481855488052),(1071,1107989974219931700),(1073,9445872513900143747260),(1074,463918595878494230),(1075,9076843046387410083975),(1076,1022438075987951764),(1077,572025879736934494),(1078,418877101442629640),(1081,73752592532275835102109717),(1083,8892371100950437871782),(1084,140753663090740),(1085,139100503048244),(1087,287232616705001498078764646404),(1089,9076874545743393079471),(1090,990910129817288756),(1091,1130504672546816052),(1092,1031425481684066356),(1093,8117526774613902671924),(1094,990895283188695173),(1095,56631627399206),(1096,1148553161084879025),(1097,96768231571591),(1098,35062243352582662803062790),(1099,9445881510650212442287),(1101,563012082606710829),(1102,572013783632502857),(1103,1139528917520515124),(1104,9408668240540568223894),(1108,454896551270432809),(1110,1139543212379906212),(1111,64986552030362043411431559),(1112,98414210039863),(1113,96766419599441),(1114,8449437548706731819060),(1115,8523849838),(1116,563009333827960868),(1118,1112492474402897972),(1119,100617327526020),(1120,46733271146501),(1121,9445881522749001294014),(1122,1523889),(1123,1103486374659940518),(1124,103366442483775),(1125,64875347238962),(1126,10000318516),(1127,37480722248671019093557292),(1128,9003096605238333579460),(1129,64875347238931),(1130,9445881522747390746814),(1131,4612190472718649008206),(1133,463924642386993193),(1134,522446697188892677),(1135,9408812373322977894601),(1136,454910296977907753),(1137,454896551404675113),(1138,114362699612293),(1139,1148557009710989502),(1140,8560320698774203703348),(1141,391853304319385607),(1142,302093037177397447633133936690),(1143,563012082607079492),(1144,572025879736918076),(1145,9298239980426625474736),(1146,37783285817029995511898167),(1147,563013731270230075),(1148,9408965508355497582782),(1149,4353940564784772931625),(1150,572024230804594735),(1152,12685000756),(1153,504435047391412268),(1154,4280131069388460826629),(1155,8523395679932775022793),(1156,255033179546553311831286497284),(1158,9076798001594171465878),(1159,140753663148220),(1160,9408979020803647135934),(1161,1080994216388567092),(1162,495452588557656105),(1163,2535581003015998902780852609318953),(1164,68726255394893),(1165,522476937315917860),(1166,59380540940324),(1167,30528771529027799841030148),(1168,1135024766190583860),(1170,860252403705200678),(1171,5172564151739347282579289988153414),(1172,8523849751),(1173,522473088353935396),(1174,56627600588807),(1175,572019282331172911),(1178,69827377872990),(1179,531481387656732679),(1180,56631627014151),(1181,9003002018100078477460),(1182,8892375589155761586312),(1183,43985364631593),(1184,68726255132717),(1185,563009333827764284),(1187,309519165997400627436425879556),(1188,314470623664994976676645617668),(1189,1148536116775346377),(1190,38388006922695450907066412),(1191,120960574332989),(1192,207990551248609640026606813188),(1193,572022031244574779),(1194,64874877435942),(1195,454893802491289620),(1196,68725584339004),(1197,56630687973449),(1200,55530236723205),(1201,76775645023141755612676297),(1202,463910897484898340),(1203,1040453574143418569),(1204,139104396026033),(1205,69827176570927),(1206,16174760113),(1207,64874877435931),(1208,9076798001593969074199),(1209,981902929958609095),(1210,4280131069392286523469),(1211,531454995955261447),(1212,14295408774),(1213,633902378470248625024578281678),(1214,8523395679932774531204),(1217,1148557009375371469),(1219,4353895526039519092809),(1220,563005485335814217),(1221,255033179546539802133392408580),(1222,531481387455881295),(1223,224853684822022),(1224,633902372935536255949309526038),(1225,1148538315999994054),(1226,4686004479958308077606),(1227,563012083211083824),(1230,9445872513900143747292),(1233,454910296508121096),(1234,104466222612529),(1235,40135865565191),(1236,140204712976573),(1237,4353940564784773193801),(1238,51132458672198),(1240,8560194582591138570249),(1241,69827377356839),(1243,16980090932),(1244,96766553817169),(1245,90719708962869),(1247,21103786568223535939442643953273323524),(1248,9076770979996407218326),(1249,27203708975712865108738092),(1250,17114833109),(1251,572019281391935567),(1252,68725651234869),(1254,1031445275377049801),(1256,563013732343971891),(1257,34088551882774),(1258,37481054114404717065183254),(1259,9003002018649834406021),(1261,36876591371247083512586293),(1262,9445881516150320775343),(1263,990910679573143685),(1264,9076883578784056991945),(1271,9408979019702054871152),(1274,1148557008570081487),(1275,1148538315999994006),(1276,64875347238965),(1277,9408879927867479834831),(1278,9076798002144061571207),(1279,9335137996365948010660),(1280,562982942461566996),(1282,572025879736934462),(1283,463918595274473513),(1284,9408686252190030200986),(1285,1148557009375518910),(1286,8781695141207319584934),(1287,12416639028),(1288,9076798003793396162695),(1289,132504909906056),(1290,103364428988549),(1291,1062977070776754213),(1293,7932955736241568268438),(1295,9335178535360133562461),(1297,633902378211985201343145492646),(1299,51682885427238),(1300,1144046262788145329),(1301,572024230805119023),(1302,8523251547150365376678),(1304,47833453944854),(1305,727944410211952903635519995910),(1307,178676478173188),(1308,1842018980395655174),(1310,77380661434359821083853020),(1311,563017029805056045),(1313,14295687220),(1314,563000534513369133),(1315,37480980458049306242957332),(1316,563012082607030308),(1317,1031442526463664276),(1318,19275834390316237638534209163440996356),(1319,8449599695888791928980),(1320,490925348289355796),(1321,604184865318429938479321612437),(1322,1787975784867209222),(1323,572025875709927444),(1325,463901001746030614),(1327,1148557009711145149),(1328,140204713033911),(1329,5192923331761572848961157552636088),(1330,30240126844950),(1333,56630687899667),(1334,531458295094239270),(1335,71939609662750368669941926),(1336,47832446959624),(1337,54432000286740),(1338,64877494984723),(1339,17249067120),(1340,563017029335531597),(1342,17047142519),(1343,14362787959),(1344,1153060608197492910),(1345,77077544414117043620905126),(1347,572022031244574771),(1348,508963389318815791),(1349,8523726935),(1350,7919591511),(1351,572017629976780822),(1352,9224371956932157210771),(1353,30829305680793252013326340),(1355,277332120254906584634660798468),(1357,999917878961954963),(1358,572022029969711126),(1359,418884249006489676),(1361,4686022498755535536207),(1362,26642407428),(1363,9408965508355497320620),(1364,37783101318059662709833774),(1366,8523538514),(1369,454892702644117512),(1370,9076870068535266394247),(1372,463901001410486280),(1373,56629010030633),(1375,46732801130504),(1376,2072663),(1377,405368501919383624),(1378,62129655373872),(1380,47832715681845),(1382,91817140215858),(1383,3691151368),(1384,4280108551390592573478),(1386,46733808074805),(1388,522473088689348653),(1390,31131795439656287464644612),(1395,40135395975204),(1396,34156250045217882449068076),(1397,4612194981816908029993),(1398,69827377856572),(1399,508966136688746544),(1402,255033179546553315131432206357),(1408,454917444138770437),(1409,572024230805094463),(1410,43985364615209),(1411,283753167957860360),(1412,26391030824967),(1413,1148557009375502524),(1414,563013732344258651),(1415,522468140014272531),(1417,531481384569946153),(1418,4612194981816908292169),(1419,62129789706317),(1421,15089900570890291265540),(1422,30829748429675369062522886),(1423,4612235521361185718349),(1424,9076901570639759335574),(1426,531481387455733807),(1430,47831507435527),(1435,37782363340203724858834988),(1436,463918594066391081),(1439,30225285519868054475153412),(1442,60480052453383),(1444,34154294447124747430969348),(1445,8818399452329718177942),(1446,4353895502397200211990),(1447,1130507972356915350),(1448,68727664771132),(1449,633902378470275652120437309614),(1450,9408884439714383716527),(1451,609133602644441523650286469254),(1452,122608030015634),(1453,950363987329343654),(1454,508967235126427693),(1455,139102718173331),(1456,77380587498711402630520873),(1459,563017579627978772),(1461,1736791),(1462,1040457422299799716),(1464,504435047391395879),(1465,382846104058011670),(1466,97311678341158),(1467,4612194980714175078420),(1468,4612194980714644938772),(1469,67625804152854),(1471,70125372288515545213739141),(1473,14647093138680357363716),(1474,252555787978608090124245843972),(1476,14832804046),(1478,8560329707622524969126),(1479,103364227653772),(1481,391847804814934023),(1482,2069021200181584978961069907263492),(1484,29140346839060),(1485,572019281996005467),(1486,69825901027369),(1493,102264111988872),(1495,563012082741321796),(1498,549710667369743588548426915938),(1499,8449599695888791535749),(1500,77078356160951921304895701),(1501,8523364153085176357047),(1502,77077802650515278864507046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743592,get4 s2743592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b22096c12d0d91 0x55c364426584ca 0x57e0af86c882af 0x1b220aec15d0d91) (w 0x4c4364412b8256 0x1ae03586c88263 0x1b220bec17d0d91 0x60c364415b82b6)) (q (w 0x6060c086c88307 0x1b220c4c1890d91 0x5b40b44185830a 0x5ae0b6816a82d3) (w 0x4ea09ec16d0279 0x5b4271413b82da 0x5b60b684e089c7 0x2bb21aec5af06b9))) (q (q (w 0x240a270c2890cbe 0x25940ce8955041a 0x128a0a6c175029a 0x4ea0cec5bd025e) (w 0x4ee251849d036a 0x1302299c2010311 0x26ec25144c182ba 0x11d4036893c8a87)) (q (w 0x173c3d282228aaf 0x113c2bb88068ab3 0x129427286070c06 0x15662dd85590226) (w 0x2c4a260c5dd0981 0xa34353455d840e 0x25045b8455f8236 0xa4a2b3c17702e6)))) (q (q (q (w 0x99c16d456982ae 0x12962dd84a485b7 0x89406b857d09b9 0xf4458d86c081af) (w 0x29ac18a885104ea 0x137644e86a084eb 0x46008895102e9 0x2c3a2b6c2691241)) (q (w 0x1d94549456f8b4a 0x8a22b8c03b062a 0x4e05280ed0026 0x840be85630019) (w 0x14ce133853282fb 0xbca2c0c57d1499 0x4a4206458b86e6 0x16361338187145a))) (q (q (w 0x163e49c8033157d 0x17a43118479148d 0x16fc11e45918aea 0x10a41a384228b57) (w 0x7e40f88198868f 0x7e631c877483e3 0x16be0ae826710b5 0x1a0a12cc26704b1)) (q (w 0x10341338333009a 0x146413e43338982 0x91c46288c884fb 0x2022e4c2050426) (w 0xa7a01ec085007a 0x12ac532429f8172 0x172e2bc80cf0e7a 0x11540f584ed15dd))))) (q (q (q (q (w 0x19dc32686af0cf2 0xed41d9869888ab 0xb7c47583430c92 0x3b404e809f0802) (w 0x12921a1c76500ba 0x3c400645cf90d2 0x3c60b181670332 0x3444a489c709e1)) (q (w 0x2a7423b8aad09f2 0x32423b86ce82c7 0x1bfc38d87108bef 0x181638a86ed108a) (w 0x3fc184807101e1 0x27420384c50206 0x177407685bb0912 0x1b4c37580350dd2))) (q (q (w 0x23bc142844f0dc6 0x2bb430080d10c92 0x2aa418780130f9a 0x1cc41e485790ebe) (w 0x2ab4546841114ea 0x205400185a70192 0x1d3428e851510d6 0x178c40583070ce2)) (q (w 0x3462e0847709f2 0xc1e20583370de9 0x58c133815d0bed 0xc1c37686df0c0a) (w 0x2a2c39885170026 0x11dc40a80d10192 0x15142e086190b4e 0x166c39140d18816)))) (q (q (q (w 0x2f412b825d055e 0x58e2ee815d0d9e 0x60a00bc0170245 0x139c14c45f78262) (w 0x11ac2b98bb48c0b 0x274c3c1861f017a 0x182628b85c10576 0x186e0ad80df04ad)) (q (w 0xf5c2db846513ad 0x11ac2ef84228c4b 0x1c1430488230db2 0x32304c3d70e96) (w 0x7741d085410046 0x176c22584c90912 0xa0436c40238652 0x182431286e083bb))) (q (q (w 0xe9404e86cb0aee 0x1c1c36c86050e12 0x2c242a4839e8a83 0x2b6451586750c9e) (w 0x88c2bb820b0412 0x1fa424880ab0d4e 0x168c383811b0152 0x10ac2a0439f8b82)) (q (w 0x5521cfc39f0de6 0x3b41058add006e 0x17408d86cb0b62 0xec49f420b9012) (w 0x2b7424a81550a9a 0x202402e85a30af6 0x7a410580a5013e 0x215a0aac11b15ce)))))) (q (q (q (q (q (w 0x2a8c28282af161a 0x178c273881f05b2 0xa1418687090c82 0x82c04e81551152) (w 0x1ffc57381e503d2 0x17042d1861900ba 0x19d20aac11b0e0e 0x2ddc3fd892b08da)) (q (w 0x226c3fe88f1050e 0xb7438485e309ce 0x554373839f0df6 0x1c1c08d85a30b82) (w 0x10ac23283fe82ab 0x82e16e85b707ae 0x105c31f81550f39 0x82c37987c9089e))) (q (q (w 0x46c24b82df09ca 0x3b2105c7030b46 0xb6a01ac0350072 0xff404d4039858a) (w 0x25cc22384490b3e 0x344e0848b0432 0xbdc3708bbb068e 0xf5c19585df05fe)) (q (w 0xb6e5c489de8137 0x2e40e5840306d1 0x117422642ff8b7e 0xc364a582db1326) (w 0x117c0eb8a8102fd 0xa943f988c305b2 0xd1e089877882ff 0x14542bd892511f1)))) (q (q (q (w 0x5242e8891511b6 0xff619486e6873f 0x132c24481310ff1 0x13e162804e87ff) (w 0x232a201c6bf0e05 0x1632223c2bb150e 0x7bc09f8199042e 0x5740c4818703ee)) (q (w 0x7640b5413f89a2 0x86406e856304b6 0x1126560870883b3 0x95c12e81b70311) (w 0x95c0ab8198836f 0x97645082c9042e 0x22d2164c36d0d41 0x7243dc444d825e))) (q (q (w 0x1b1a236c1e7132e 0x26b40174505850e 0x1d1a017c9c309da 0x132c5c645418bb2) (w 0x6dc0c3454982ba 0x13d408f8494836f 0x9ac382454d8b5a 0x11ec1b4426b8e16)) (q (w 0x16d427b84410b1b 0x1dba2d6c9a9099a 0xabc36c85c70812 0xf8c46a883d017a) (w 0x16c616e85ed08f6 0x16bc2e8c6a30de5 0xdac22085890b6e 0x133438e847b06d2))))) (q (q (q (q (w 0xb742d687031352 0x117c5b081fe8c13 0x102415782d902fe 0x26a426685d7018e) (w 0x171c16e85ad0e06 0x117e30486d902ff 0x19cc13488b1046d 0x1b640da8515018e)) (q (w 0xc2c15787210f36 0x26dc1b488c308fa 0x175c23f836b0b72 0xb62304c5c305ba) (w 0x29845a981d7054a 0x75e16e85d7058a 0x2cda312c5d714bd 0x12cc25881bd0732))) (q (q (w 0x99c0a08293022a 0x8142bd876904c2 0x184c113877f0446 0xe6616282850152) (w 0x1ad437381c31031 0x12c43818035003e 0x50408d81150966 0x15ec3b4826104ce)) (q (w 0x1c141138223040a 0x137a0e1c2c50052 0x101449d842b0606 0x55c1b4881708c6) (w 0x160c2f98b4f08fa 0x7d4020853113ba 0xf5c0e1809d0526 0xa438283990de6)))) (q (q (q (w 0x70e16282850bae 0x1bcc55f80511425 0x11f420c83690932 0x7d402089dd0be6) (w 0x37406f800d0526 0x170c2d081c3017a 0xb142eb80290e0a 0x47c38141c390f2)) (q (w 0x296c15884d51316 0xda406389f9102e 0x14c44ee85f308fa 0x6f40fa82c70082) (w 0x1ea404f80a50526 0x1b643728a01040e 0x1c242d082850386 0x175c01487050b86))) (q (q (w 0xabc10082d88083 0x31c2e1840914b6 0x20e208fc0290e0a 0x224416c41c384d2) (w 0x19cc1218515055e 0x47c0e180c70292 0x47e2eb80290e0a 0x15043dd804b02d5)) (q (w 0x13ac100896d03fa 0x243a0fac2c505aa 0x47c36c81fd858a 0x55c27f40418082) (w 0x74a0abc2a71202 0x110430687a306fa 0x74e2dc85ed0a06 0x11ec31689ef11a9))))))) (q (q (q (q (q (q (w 0x14ec2a281f906d2 0x7d613381f483f3 0x9864fb834907c5 0xa9e16282670c35) (w 0xd3423d83590e69 0x103a163c9f509ee 0xa8c12e834d0832 0x16dc2f6830b0e3a)) (q (w 0x97613382c707ae 0x18441c28295011d 0x17b43a287cf0e6a 0x1334233408f8b6e) (w 0x4bc25042958b6e 0xe4413a430389aa 0x19ac4c489610682 0x1dfa13ac485062a))) (q (q (w 0x6ea1a4c285089e 0x6ee095807103ee 0x6be0d781b50315 0x9940ad80df0f11) (w 0x62409784da82b7 0x74c1b441b58302 0x18e42eb853b09b2 0xd6621b8438869b)) (q (w 0x15ec40589ab0355 0x256411382230aee 0x29ca0d5c52b1182 0x170c4d5827d0bfe) (w 0x1cc03b836884fb 0x2d5a03bc03d0106 0x17cc1ee83351522 0xdf62eb836706ca)))) (q (q (q (w 0x5421ccc27d1129 0x53c28341518392 0x1d6206ac31901aa 0x18ec2f6830b054a) (w 0x18ec0eb414f858a 0xc2e36c870903af 0xd54384863b0c11 0x10c4185870509b2)) (q (w 0xdbc0f288f28617 0x9f417084510bfe 0x14140d582850512 0x17ec383833b162a) (w 0x170c2d286d904ce 0x233411a41ab8dce 0x175c0ab804f025a 0x1c12170c2a704ce))) (q (q (w 0xc2c36c82e10356 0xadc08787ac8357 0x14144b7828904fa 0xcec295861713f2) (w 0x81c2d285c70e0e 0x172411b42e18dce 0x1c0c09785bd0dca 0x171c3838b15018e)) (q (w 0x1c1417086e704d2 0x1b620d5c30b0356 0x2c2c0fa87030242 0x170c0208625069a) (w 0x18f421887050dce 0x1bcc2d285d70356 0x276a090c6f30352 0x142c0dd41ab879e))))) (q (q (q (q (w 0x11442ff836e8377 0x2b141df855483eb 0x220c48042e1896e 0x4cc4438235154e) (w 0x1442099c211119a 0x127c17c8351035e 0x16f409784d7033a 0x1f0c03c83688617)) (q (w 0x7fc0c240798be6 0x135c2e189550282 0x1d6c08982070242 0x2b3a1a6c6d90676) (w 0xcec36c834d00a2 0x11041b4434d8e0a 0x18ec4fa85b50926 0xd5606389d486a3))) (q (q (w 0x139c17585190d79 0x2b645448355050e 0x1c0c261875b0922 0x169438387050676) (w 0xd3436c82070b8e 0xd360ff82d285d7 0xdbe1a685690311 0xefe13381ff00da)) (q (w 0x48417584d7058a 0x87c5b388ec879f 0x23bc48e87d90d0a 0x1c0c2e1848509ce) (w 0x53c382833b0e12 0xf3c13385d90b4a 0xd420a7c2eb0e0e 0x237c2d442eb936e)))) (q (q (q (w 0xc2c2ce82f90ece 0x1d8411b819d11d2 0x135c13486e510ba 0x62a0cec5bd025e) (w 0x1b72185c1ff00da 0x6721a8c5c30b8e 0x6760a7812105d6 0xdac4db85b914c5)) (q (w 0xd321e7c63b0bda 0x22a202c1270e42 0xf9c32a820f12de 0x233407687d90062) (w 0x1b9411a80c7013a 0xbbc24a811304d2 0x1c0c24288ef09ce 0xf3c38286d90e12))) (q (q (w 0x48419c8707033a 0xd440a782690b4a 0x4b405a82348063 0x9a40188157009e) (w 0x181a018c5d7029e 0xc40d441218346 0xa2459f40318de6 0x169c261875b0a0a)) (q (w 0xd6458b8a9e829f 0xa1431e811e833b 0x47e01886d90c2e 0x47c37d814b0da9) (w 0x18f410080390152 0xc40e186f30062 0xe606380128063 0xcec11382850699)))))) (q (q (q (q (q (w 0xb1413385af040a 0x47e2d280310db2 0x117a0a5c63b0b59 0xe406041c38c76) (w 0x1b9c0e187090d3e 0x12a408f82070e0e 0x130201cc5a50062 0x1d22060c5af0b36)) (q (w 0x81c1aa411f959a 0x81c2e3811e86ab 0x134419480c10db2 0x2d9c1f389da823f) (w 0x139c24887d911de 0x1d6c1aa811f0e06 0x1b6419d85c70c2e 0x134419487070182))) (q (q (w 0x1eda01cc0310072 0x231c5ad859b0546 0x99c0ae85af112e 0x6a2060c63b058a) (w 0x18b421f40398072 0xe208fc5290c7a 0x3201cc0310052 0x1b62151c06500d6)) (q (w 0x366244802b01b2 0x294c1c289130469 0x4bc2de849f0946 0xd5613484890996) (w 0x47a185c4050615 0x18f429484cf102e 0x26dc1ae411f8402 0x1c0c2b287090c76)))) (q (q (q (w 0x1c1c13486e706aa 0x47e0188039023e 0x134437282690615 0x6a40188039023e) (w 0x1340db40318de6 0x132c5c680cb0086 0xe60ae85d50912 0x27c53281c51729)) (q (w 0x1ccc0e080cf014a 0x153c0f288b2809b 0x2d2c55340cb8aa2 0x94a08fc1930596) (w 0x95c3b488f905d2 0x285c1f9411f823e 0xd2c04141b78452 0x94e4fb826107c6))) (q (q (w 0x94c37080690f1d 0x1dec31b88c503c2 0x94e16285d70be6 0x7840ed82d11779) (w 0x986162807f010a 0x34192834b1535 0xd3a165c06900c6 0xf0403d826101be)) (q (w 0xb14129836900e6 0x1c4168842c80f7 0x98c03f80830b3a 0xb142eb834f075a) (w 0x94e1de836706c6 0x7ec0f08079154d 0x1b8403788e500fe 0x1ec1b183bd04a6))))) (q (q (q (q (w 0x129c46240798596 0x1ee03f808503b6 0x19fc0ed81790101 0x1a4031800d0432) (w 0x1ee16285d700f6 0x1b8420e841905f5 0x165c08f407b80f6 0x216051856e8103)) (q (w 0x4dc13e891703e9 0x16942828b671016 0x28c1cc864a8147 0x28e2d28b73018a) (w 0xda403983c100f5 0x1b9c03c847d08f6 0x75c384833b0146 0xc438287070352))) (q (q (w 0x1e42ae86d880f3 0x1e601887050b86 0x1ee2c484b90cfd 0x5fa051ca550d65) (w 0x23d208fc6190f3a 0x28e41f48671090e 0x171c2d284c30146 0x1a6c0d586488147)) (q (w 0x28c14385fd0ce2 0xadc0e340a38b8e 0x171c0a181cd03ce 0x27243384137840e) (w 0x210a042c0850c92 0x28c4ab811b07d6 0x171c4bb8137010a 0x1c2410385d30d52)))) (q (q (q (w 0x3d45d54085823e 0x214c006836900de 0x1a9a051c2cb064a 0x1b9c38184910416) (w 0x1e40e189a90296 0x1a3a07ac33b0062 0x2a9449f83ef0766 0x108c007830f0792)) (q (w 0x2dcc05e897d0842 0x3e19d84310dce 0x14dc0b381db0145 0x112c3a484c90a6a) (w 0x3e2ea800f0652 0x24fc3e583b30cad 0x2064552868c8147 0x97c1f8814105ce))) (q (q (w 0x28c18784250792 0x2fc06281050362 0x10c43738b73017a 0x11ac2d2833b0a0a) (w 0x5d44d885528147 0x2fc0f282d8817f 0x14dc31381410526 0x1d2426482f90a2a)) (q (w 0xda405183290896 0xb14007847d08f6 0x169436c80790baa 0x3d43848b770e06) (w 0x212007c0310676 0x1e4018800f0952 0x1822007c1a90e0e 0x1864382879d0926)))))))) (q (q (q (q (q (q (q (w 0x1a41674079801e 0x92410781ce80d3 0x16402980e901d6 0x170c2d28ab91032) (w 0x1e438440858292 0x25c1fe85b080f3 0x1334272870306d2 0x113c1b5847f0296)) (q (w 0x3c30c86ab0f3a 0x1f8a03cc70900f2 0x1e4204bc4890b7a 0x1f1442d816b0dca) (w 0x28e36c8211141e 0x2d605a888d0479 0x16940f48ad10109 0x29e457440858292))) (q (q (w 0x41c2bb86730362 0x2554063810f0562 0x2140a485c31576 0x28c0a480a7010b) (w 0xc42eb800f0e0a 0x1e6409940a380f2 0x50448088f303ca 0x1f14027885b0646)) (q (w 0x175c0078211141e 0x28c03c85fb0062 0x5040ca8a82814f 0x167410989550852) (w 0x2fe2eb82050b36 0x94415882b70ce1 0xcc42188738818b 0x172411680bf0652)))) (q (q (q (w 0x31c2ce8213042a 0x8416740e98dca 0x25f42c38239047a 0x1e32010c6e50846) (w 0x1c0c1b484890b7a 0x24c4d1807301fe 0x27ec006830f171e 0x3d62eb89fd083e)) (q (w 0x20c1b4838100f9 0x11401f853505a2 0xf7c00688f90472 0x3d42ca858707ba) (w 0x8400481950e42 0x2852010c6e50bae 0x175c211897d04f6 0x3d4390883a820b))) (q (q (w 0x840828009032a 0x10c4373805d0f62 0x3c37280310bae 0xf041dd80ca8043) (w 0x145429a836900e6 0x23e412584c48197 0x3d62cc85950bae 0x18c22782df0195)) (q (w 0x27446683ef07e2 0x1a401e800c8197 0xf04065823905a2 0x3d429a836900e6) (w 0xf8c2c383c907be 0xca437285d70852 0x153c0f289b880d3 0x20a07ac4e7132e))))) (q (q (q (q (w 0x12fc0128353059a 0x1c0c07a8515098a 0x114025803f0e92 0x20e19485d7119a) (w 0x145416889b90a9d 0x4f447c84e7046a 0xfc3a480af0e06 0x41619480450096)) (q (w 0x2824234853711f1 0x2e3c049807301fe 0x6543908105001a 0x32a082c6e50062) (w 0x28444838a6f0792 0x41446680830096 0xca42eb80690012 0x31c00780e90042))) (q (q (w 0x169436c85c700f2 0x1c82034c0a3014e 0x18c406580fb00e2 0x16541e4827b0e56) (w 0x175c2d2842907c6 0x288a041c3290dca 0x1d2438180f50a2a 0x2334022804b007e)) (q (w 0xb62065c3290bae 0x65439086310e76 0x8403480830196 0x3c06386e501d2) (w 0x29c36c85c70bae 0x3ea010c0790146 0x2d6403786e5119a 0x216c0ec816b032e)))) (q (q (q (w 0x84450787c5009e 0x15f404240698bae 0x1b640a480c70492 0x1a638285c300d2) (w 0x20e109821516b1 0x10642b282fb0dcd 0x8fc0278703083a 0x1a4239802b141e)) (q (w 0xc400780790042 0x15c4a381208057 0x93c092405795ce 0x1e5c2f7865d02e6) (w 0xadc02b81e90d1a 0x284227856b0562 0x1743d880ed0206 0x31c1a285c70b4a))) (q (q (w 0xb84193894280af 0xe3427382b705be 0x3e4381850d0222 0x17d4141874901de) (w 0x1d40ed872104da 0x1fc0f281fb118a 0x16944668063007a 0xf0403986e50bf6)) (q (w 0x292408b8272807b 0x25c381406389ce 0xe242b582b700c6 0xf4081844f0706) (w 0x1b9403980570dce 0x1b642e380c7068a 0x11f423980690056 0x169403c802108d6)))))) (q (q (q (q (q (w 0x8c2007c031001e 0x84c3ca4021919a 0x3e00787068057 0x8201ec1490299) (w 0x3c37d40218dca 0x204a007c6f30006 0x27e406280ed0562 0x282c3824057818e)) (q (w 0x7e438440638e12 0x1bec30c87170db2 0x1a6001800f0a8a 0x18f400180410df5) (w 0x1a600780690bf6 0x244429d81d30b19 0x92203ac5d70c72 0x2c2a03cc20f0112))) (q (q (w 0x143c2eb870314be 0x1c2403186fb00ea 0x1694018800f0006 0x10631e804080c7) (w 0xb1436f40758df6 0x21612282a880ff 0x1802044c2070ba5 0x23da04bcb51034e)) (q (w 0xabc04240a1850e 0x3c38280630e12 0x1d2018c03100d2 0x3c00180310bf6) (w 0x1864135800e8063 0xc37d80310952 0x18e08d80d68063 0x2212018c0310de5)))) (q (q (q (w 0x19c006406985be 0x116c1b4406780c2 0x175c4c1853b1772 0x21631d897a80eb) (w 0x7dc0f787210a7d 0x55c3ae804e8147 0x10c1e3404f8422 0xf1a021c3a9066a)) (q (w 0x3f2053c045007e 0x3841b480b10126 0x10a45c480a706fa 0xc41eb80a30086) (w 0x25410d40438bae 0xb041d3859f0852 0x18ec473879b0916 0x175c2f689f50b6e))) (q (q (w 0xc4021870907ae 0x2560f188f88127 0x10a41d683a70f66 0x1c404a40a78bae) (w 0xfc03b807d0742 0x67201fc367008a 0x15cc1488045895a 0x21c4848a450cde)) (q (w 0x7fc053803f01c2 0x1d9415782b10282 0x1c1406389f912aa 0x169c1eb83e50bae) (w 0x1b64103838f06a2 0x1c1c04980430062 0x19c1b7403f8dce 0x2e2405b8bb709b6))))) (q (q (q (q (w 0x2c051800d04ce 0xa9c16280310bae 0x1bc1d1400b807e 0x96a021c1ff00ce) (w 0x2a03bc5d70102 0x1dc06e86e10086 0x2e01f82c504ce 0x28f40a983f90e49)) (q (w 0x175c175863b010a 0x9a438485bf07ae 0x23e201fc0310016 0xddc38140438e42) (w 0x8ec1428113025e 0x16fc059821506e2 0x10a402580e080fb 0x6d40a08507061e))) (q (q (w 0x31c0ff807d00ce 0x175c01f87050db2 0xc4005826907ae 0x9a42eb804e807f) (w 0x12c01f87068097 0x2e00580310b7e 0xc34070877706d1 0x2434018894b0856)) (q (w 0xf5c2eb842b13fa 0x1b8201fc00b0062 0x175c486803f05b6 0xc4005842b1296) (w 0x135c098818a8017 0x18ec14a403f80d6 0x1b442a18a4e8097 0x504356404f8996)))) (q (q (q (w 0x2f44e98a65055e 0x175c29a832f0852 0x1d7a035c03107ae 0x269a03eca9f148a) (w 0x2060ef8b1d013a 0x10cc2f283691016 0xa4c1d983b500fa 0x18dc28a85370342)) (q (w 0xadc1588955055e 0x12a401883e513f2 0x175c10385c70e0e 0x12c38489670dce) (w 0x1f6005806b0062 0x27e415b808112a9 0xa14040c2070b8e 0x1c0c27386c307ee))) (q (q (w 0x17cc027880b06d2 0x1f42c185930bc2 0x1b64384806b1712 0x259c25487070dce) (w 0x13e018800b0096 0x10a433f8331117d 0x1ae0ae85d70dc2 0x7dc09480670301)) (q (w 0x231c2cd85370f6e 0x16bc0358563177a 0x5741eb82c504ce 0x13e018804f0016) (w 0xebc0af83310f5d 0x2e2444581270472 0xf5c14f86e50172 0x10a035c2690b7e))))))) (q (q (q (q (q (q (w 0x1ac09383d90a6a 0xc414f86e50172 0x2e02782690016 0xc343b3877712e5) (w 0x10e4a5842b05b6 0x2c027c0750081 0x2dc5db400b8062 0x1d62e1892680d7)) (q (w 0x175c5a68971073d 0x1c2436c87050bda 0x2c1a8803107ae 0x22446e805680fb) (w 0x1b6402bc05d040e 0x2c2d3807d0dce 0x10c20f407d86a2 0x175c03e80858856))) (q (q (w 0x1c2203ec03107ae 0x21e018807d0096 0x1b9c36c85c700ad 0xc403e8967010e) (w 0x1c2202bc00b0b4e 0x1ea03ec0570e3a 0x3da03dc93b053a 0x15643db8285032e)) (q (w 0x16ec2448bb70612 0x7409d408787ae 0x1d41d882df0906 0xea4168893f0f96) (w 0x10a41a78077061e 0x2c0b683d70bae 0x7616280310b76 0x12840f083a10785)))) (q (q (q (w 0xa843d38511004a 0xc240378b8908c6 0x3b4184809d149e 0x7405e86e101ba) (w 0x1c145758703058a 0x1c1c03e85fb02da 0x15c00586e700ba 0x2e2403d401d8062)) (q (w 0x10a4197833112f2 0x1f2c16f85d707ae 0xf5c2eb8429061e 0x15c162800b0062) (w 0x253a012c01d0dce 0x1c0c12a86bf1712 0x1bc150808709c6 0x1b8406e80ed013a))) (q (q (w 0x17400e8025017a 0x15c03e85a70dce 0x7600587070062 0x744a58b890a11) (w 0xc4027803100ae 0xf5c2eb8084803b 0x35403c8458804b 0x2e24034404f8292)) (q (w 0x15e187832f0f96 0x4f40a080af04f1 0x6542d5811302e6 0x15c21480bf0012) (w 0x31c076804f0e0a 0x1b9402e83d707ca 0x2c36c85c70172 0x7401286e70bae))))) (q (q (q (q (w 0x290c01840098062 0x23a004c01d0012 0x18ec02582c70916 0xf5c2eb898308c2) (w 0x11ec1b480310e12 0x972005c00908fa 0xda401889830c76 0x76004847d08f6)) (q (w 0x1c22012c6d1149d 0x136a005c00b003a 0x123404081850952 0x18414282890226) (w 0x25e4261875b029e 0xadc3b28339013a 0x25540a088cb0562 0x171c06381ff040e))) (q (q (w 0x179c2f28454803b 0xa1444d86c306ee 0x7401281df0e06 0x2e243b282b70562) (w 0x81c38380c71196 0xc41f286d90b8e 0x2423e847b06d2 0x2c2fd80410016)) (q (w 0x24ec20c8b208017 0x1dac006401d8802 0x25e400e404b8dc2 0xb1402583051712) (w 0x175c0188267054e 0x2423e847b06d2 0x1b941a6400b8016 0x2c134846f0c52)))) (q (q (q (w 0x1b940ef400b8012 0x2dd4449401d8172 0xa14080404b8282 0x81410b822716b2) (w 0x1b64162804b072a 0x25e405880ed018e 0x1cc231805d013a 0x12e23e847b06d2)) (q (w 0x77c01282850805 0x1c2402087070096 0xc42d389c508c6 0x2c23e847b06d2) (w 0xda4018801d0012 0x2e004847d08f6 0x1b41e0804306ad 0x10e23189cc803b))) (q (q (w 0x1c0c30280410e0d 0x1d4c384842b0086 0xda4018800b0dce 0x106004847d08f6) (w 0x10417b842b0039 0x11f423d83690062 0xbfc004800b0dce 0x11f400586e70856)) (q (w 0x642004c0310012 0xab40dd400b84de 0xc4c18c8160803b 0x3451485f68083) (w 0x9342b184bd065e 0x177c244815d0982 0xa2433840438996 0x240c0ba404b850e)))))) (q (q (q (q (q (w 0x15f446e8374809f 0x16cc1f783f30c02 0x2a42d987c70152 0x5140df817480af) (w 0x1a62e8870280c3 0x12f40c985390665 0x132c2ee815d0fda 0xfc45f406d8912)) (q (w 0x1fb416181ef109e 0x5742688489065a 0x115c190403f8bba 0x1ce59686b480df) (w 0x174076822115cd 0xe6133803880eb 0x99c03bc2a3027d 0x12f203cc5af0432))) (q (q (w 0x1ee244815d0996 0x5ea03ec12b0f6d 0x40c1ff8027053a 0x2064128636804f) (w 0x181a042c55b0019 0x1c3a043c8b90442 0x12ca044c6ef003e 0xa04385408f8392)) (q (w 0x101c1c381028127 0x9e23283d7004e 0xb7201dc03b05e9 0x2d72013c5b7004e) (w 0x177403d4095833e 0x16dc232887280f7 0x1b413380428147 0xc6402a83408087)))) (q (q (q (w 0x2a401386f280db 0x9e1528339013a 0x8a40068205115d 0x1034089812900e2) (w 0x7fc033834d0302 0xb742b182a5004e 0x9e133815d0b4e 0x99c013864103e5)) (q (w 0x1b6438283390086 0x19c0c440278126 0x120426d83250282 0x187c00e87b308d6) (w 0xd34157840d0f06 0x1c2416e82a503fe 0x170419c82670efa 0x9c38385170952))) (q (q (w 0x7604986d90e16 0x17a446e8aa509e1 0x18843f884f90a3a 0x169c085810d0c46) (w 0x2d6421440278b82 0x1f2c50d830f0432 0xb7c13f80f1081a 0x40c49d80ff00e2)) (q (w 0x122401380ed013a 0x1b640aa86e10e06 0x11941eb82030502 0xb742ed805d0b6e) (w 0x19e15287070e0a 0x1bcc049c02716e5 0x1c243838067014f 0x2e6a033c70b003a))))) (q (q (q (q (w 0xb7c3e5804108e2 0x274051893b076a 0x174232802701da 0x55438185b505ba) (w 0x1c2c38480670572 0x74053801d0e0e 0x2bb2020c70b0e0e 0x24d42a3854b00ea)) (q (w 0x1f2c187842908d6 0xf5c49d887305be 0x19e02e80ed013a 0x1a24327803b02e5) (w 0x2845a886750442 0x1b84033403b8b4e 0x27c01d844f00d6 0x9c4b5876501da))) (q (q (w 0x202c02e83e50b76 0x1c1436c85dd0bc6 0x1c1c14081550e06 0x79c583873e804f) (w 0x9c06886fa80cf 0x1c1c19c80930de6 0x1c1c38580410efa 0x1bd4388401d803a)) (q (w 0x141442480a0804f 0x271437f40418b4e 0x7142b88a3080eb 0x33c399809f14ca) (w 0xa4c4d240938382 0x2ef428a85370aa2 0x139c3b282e308d6 0xb1412b8703017a)))) (q (q (q (w 0x171419c82670072 0x2416e87090df6 0x1c1c04986d902ba 0x1c1400e80090df6) (w 0xc441d9893e8073 0x20fc18b8b488127 0x1942051c05d127e 0xed41b0860f11d6)) (q (w 0x27c05085350146 0x1d94076844f1712 0x169c54680c90686 0x1c0c244805d07ca) (w 0x1c142ea85c50c0a 0xce421782dd0e12 0x1bec01c8093001e 0xe6383801d0012))) (q (q (w 0x26ac1e8880b005d 0x172c39e8b7b164a 0xc542e280cf0e66 0x28e2be895a805f) (w 0x2dec1a085470c05 0x89c07280eb103a 0x99c47982850146 0x1b6418a85a703fe)) (q (w 0x1bec16e8709005e 0x7401c87070012 0x21941e8860e805f 0x24fc1da80c90eca) (w 0xbc50386050126 0xb743848039062a 0x3c1f287070df6 0xce400e8009085e))))))))) (q (q (q (q (q (q (q (q (w 0x2e640d28222803b 0x12bc11784b0805f 0x89c2bd82090073 0x28e2e185a70016) (w 0x29e34b8681051d 0xbe28b8095005d 0x89a04aca3705e9 0x252057c5a713a2)) (q (w 0x24a4076409581ce 0x2ce2c8861e8163 0x1bec05bc0090e15 0x24205fc1dd017b) (w 0x60c0be824d0b36 0x133c10082670a66 0x74382809182ba 0x1bf205fc6fb017e))) (q (q (w 0x1bfa062c7130012 0x1c22065c7190012 0x2fe05f80d1860e 0x1f2c0a0830f10ed) (w 0x234408982df02e6 0x1742da84fd115a 0x9c40cf879e81ab 0x51c30580a501ca)) (q (w 0x255c3ff88e31566 0x1c0c36c88090236 0x2fc2e0805d0b4e 0x194c407840c81af) (w 0x35c03485b708ca 0x1c1405f801d01aa 0x2dc034c70905ba 0x1a603480cb05ba)))) (q (q (q (w 0x1a205fc7651291 0x13d4576406981a2 0x24437d40d18512 0x35e00e81dd0e0a) (w 0x170447e89b302e9 0x1b8404240e18bc6 0x113c1268025176e 0xec31a8489098e)) (q (w 0x1bcc04e85e30e06 0x46c25d85668077 0x2a4052809f0076 0x38438286fb0162) (w 0x35c02e84e103ba 0xee034801d0a8a 0x2fa034c10b0835 0x282042c0c908ee))) (q (q (w 0x2fe2d383f706f2 0x742a280850075 0x21601487048077 0xee01d801d0e16) (w 0x1c2436c82671099 0x35e05e801d0502 0x2532070c20715e9 0xb4c2428989055e)) (q (w 0x1974142860b0246 0x19d433886b30c9e 0x15452b85a70a0a 0x1d5a072c0b100b6) (w 0x394073c523057a 0xbb41c983b881cb 0x1a74327831900da 0x2fa036c0e70cea))))) (q (q (q (q (w 0xa1c27c843508f2 0x1ac37040bf8b4e 0x814381844f04b6 0x19bc0688a3f081a) (w 0x1bcc05f806d0336 0x39405480a5013e 0x1bec36c85df04ce 0xec2e185450502)) (q (w 0x7410080d70bc6 0xc6417a406b817a 0x1b7a036c6890c9e 0x15417a40bf8886) (w 0x196c33086430d12 0x219401b815080ab 0x15ec2be87d50966 0x170c2d381230452))) (q (q (w 0x68c4844037862a 0x33c3ad8a010eca 0x3462d3850514d6 0x15ec3ea81510965) (w 0x6c11182290512 0x170c000805b067e 0x62d38505062a 0x6e1448a51015d)) (q (w 0x9d40008055006e 0xc542d3850501a2 0x15142248a6b0006 0x261c29340019036) (w 0x1ca440e84b507a2 0x33c39985cb0e7a 0xde53583150b86 0xf441cd808f0a4d)))) (q (q (q (w 0x1ca4432881d0af2 0x15653583150b86 0x33404a864700bd 0x4052803700aa) (w 0xc542e185451036 0xec00e806b0006 0xde5cc81908003 0x16e08a8b9915cd)) (q (w 0x170c0c8810d0cc5 0xaac2bd865880bf 0x17c2e185a70d6a 0x174076805b00c2) (w 0xec05e805d0162 0x1f4c027405b8002 0x18741ea857e809f 0x7b40ba84ad0956))) (q (q (w 0xc6432380050cf6 0x82405485c30b4e 0x27c030804f0bd6 0x1b2002c05d014a) (w 0x1743e986751012 0x13e04f80a50152 0x11e449f82c90f95 0x170c27c800508e2)) (q (w 0x174030804f0a8a 0x13e581861e800b 0x1a2c2bb82f5095a 0x246c0cf898f044a) (w 0x197c573892d02e6 0x170c2d38005022a 0x2f402e80a50152 0x401d801d00b6)))))) (q (q (q (q (q (w 0xdb42a284dc800b 0xc5449f8391140e 0x16c064805480b7 0xec00080050a8a) (w 0x68c3ad4001803a 0x86421640058986 0x153200ec5df01ba 0x26cc3dc403b890a)) (q (w 0x1562f185c111fa 0x5e41b80170985 0x1b7436b844b0db5 0x64400b405b8da6) (w 0x1c1200bc6710cba 0x16e02d870300f6 0x19ec27d81eb0aa1 0xfc021405f8cda))) (q (q (w 0x1b6413387030e0a 0x5e00b86190a8a 0x16c28a82b512a5 0x5e2e080170502) (w 0x20cc36c85490e05 0x6f4140805b0a7a 0x5e30c8545002e 0x1b9c37d84d11419)) (q (w 0x1c1428a86d902ba 0x13a021c0010502 0x169c00582270aee 0x1dc4384404f8b82) (w 0x1b9c37983d70856 0x10c027809d0152 0x153a021c0010df6 0x13e2d384e912ea)))) (q (q (q (w 0x169c1138479014d 0x1bcc4b3870480b7 0x13c02d80a90dce 0x15cc2f4862308d6) (w 0x28ac15e86fb0aee 0x5c021818f0a3e 0x1be200bc0010b82 0x10e38086ef074a)) (q (w 0x1b5a00bc0170179 0x23436e404f811a 0x24436c405b8e22 0x186437d828100b6) (w 0x2f400b80010e0e 0x4fc2b182a2802f 0x8e413802280b7 0x2fc133884502c5))) (q (q (w 0x9c30c85c50f0e 0x13400b406b8816 0x2d5403e8b6c809b 0x1e45ad88c70912) (w 0x2fc03f815d04ce 0x1c6426886f7009a 0x102c013821d00d6 0x5e00b83070002)) (q (w 0x10a026c0010dcd 0x1404e80a90502 0x5c004840b0002 0x1b620682588087) (w 0x1f60ae84c10b36 0x13442ed819b0db2 0x5c02687050652 0xa0406540438086))))) (q (q (q (q (w 0x1f436f407f8816 0x1bb4268832900fe 0x438285db0086 0x1c02021c0170336) (w 0x2a4378828100ea 0x9c19b8017000a 0x86403b40058086 0x99c0368545007e)) (q (w 0x1b5c2ee815d009e 0xcdc0cd80010c32 0xfc0608700807f 0x5c19b80050dae) (w 0x10c0138001043a 0x27c5ca8a64800b 0x7040678733014a 0x66201fc6ff031a))) (q (q (w 0x99c03c854116aa 0x2fc027c15d09a2 0x1bfc0358719007e 0x10c013821d000a) (w 0x1600080170336 0x1b3200bc281016d 0xc94006830116fe 0x258c19683a10756)) (q (w 0x12242da844b0992 0x2342a281550e06 0x436c83290012 0x5c0028705009a) (w 0x23436d4005816e 0x160028708802f 0x1401383370df5 0x9c22486fe804f)))) (q (q (q (w 0xbc0514005800a 0xa1450f40278a2e 0x164c05482ab036e 0xfe2da85a70566) (w 0x109c1958b5f0019 0x1b642db83d70856 0x682021c6e70502 0x145c017805f06da)) (q (w 0xdb4467404d8152 0x24bc2b985e9131a 0x1340df8a2b05ae 0xbe054802f0b86) (w 0x164c43183491339 0x11d42da84fd0566 0x169c38380170c7e 0x2032026c0a90dce))) (q (q (w 0x9c0c78a2b005e 0x2a42e185a7009a 0x163c447402f8c32 0x21fa026c0a9006a) (w 0xf142b0405f8b4e 0xdfc28a826d03e2 0x11d402f8ad90016 0x169c01387070c7e)) (q (w 0x2e24286e70b86 0x2c29182bd0165 0xa0401780ab009a 0x1bcc05485c30b4e) (w 0x2732005c2dd0086 0x554381802788ca 0xae436c808d0a8a 0xda017c6190dce))))))) (q (q (q (q (q (q (w 0x230403081770412 0x169c02c811911ba 0x1a242c540378152 0x64433a877f15aa) (w 0x16043f440438152 0x13605485a7125a 0x148c0a282bd1329 0x13f401f405f8b86)) (q (w 0x145c383801709a6 0x8242f582b50c3e 0x1b9c02681150086 0xdc2e1805f0c32) (w 0xb7401786f30572 0x8241bf40178016 0x5c08d86cb0446 0xb7401786f30152))) (q (q (w 0x2f400585a700be 0xc7a005c2dd0816 0x1a4401c8a330a42 0x5e33686670cea) (w 0xd40768033111d 0x14000800a805f 0x4ac5b640058e12 0x1be2005c04f00f2)) (q (w 0x1cc400940338062 0x2c01840358b4e 0x1c14373870b0db2 0x99c5c6805a8017) (w 0x1b64268832902ba 0xa0438286e70df6 0x1e0441140378002 0x145c5028b1f1016)))) (q (q (q (w 0x25ca01cc5e30b4e 0x72c200855708ba 0x5c49b802f013a 0x1c0c02084850076) (w 0x1bcc00f842b0136 0x1b6407386fb0dce 0xbca00bc5c10502 0x1f243f3891d08a6)) (q (w 0x540c58113051a 0x5605485a700a2 0x1a2c00a806901d9 0x2a400d85050cee) (w 0xa0436c8267002e 0x1b9c07384750402 0xe438385c10b4e 0x2f40028001006e))) (q (q (w 0x1b6403d8702802b 0x1f3429288ef0e0a 0x1b04327875f063a 0x19bc33b8675072e) (w 0xaf420880350a2a 0x15f42bc83d3056a 0x216423b87871516 0x3242d385e3155a)) (q (w 0xefa00bc5c5151a 0xdcc00c402f89ae 0xc6c2738baf010e 0x1714546802f0e06) (w 0x1c0a00cc6e70006 0xd3426b828516f2 0xb141338019077e 0x2c373870b0db2))))) (q (q (q (q (w 0x3245c9400b802e 0xbe5c281c08033 0x29c40878a750ca9 0x123c02240378b8a) (w 0x202c2778a4516f6 0xc01b809f1212 0xadc00c802f0b96 0x1ccc56489550026)) (q (w 0x3242d3800b040e 0x7c24d400b8b8a 0xb1453b826705aa 0x1c2c36c82010062) (w 0xee38386e708ea 0x38400f854d0e05 0x172c05480330dce 0xadc00c802f006e))) (q (q (w 0x1ccc56489550026 0x2c383803b040e 0x542e280c9002e 0x2e00280010b4e) (w 0x173a009c3290045 0xfdc227811309ca 0x562d380a10976 0x2c42bd87ef092d)) (q (w 0x5e08d85a70d96 0x16145c489e10ee5 0x294408840105e2 0x13cc3438017013a) (w 0x15415f82990096 0xf9400f87030136 0xa0436c85df0856 0x1c0c0098704802f)))) (q (q (q (w 0x5c38381550072 0x186437d86d90856 0x2a42af40138502 0x20d42258704802f) (w 0x114422988b70a2a 0x1eac23c89c68033 0x15c2768119079a 0x1ef43e483ef07e6)) (q (w 0x6c28287030032 0x1bec37980a9002e 0x2c00080130b4e 0x4e00086e7000a) (w 0x144c037822115d9 0x1b0418e8b2d0a4a 0x19dc1cb86910c9e 0xaf420885d30cea))) (q (q (w 0xd439883d3056a 0x216423b8a8d1516 0x178c2e080c9155a 0x4c00580050002) (w 0x2941b98b828027 0x2ddc421804b010e 0x1afc08d846d09ce 0x174c2bb880a802f)) (q (w 0x6e00980bc8033 0x2bc08984e50949 0x24ac03140238446 0x46c2d385c50cd2) (w 0x1b6414281fc805f 0x214381850f005e 0x1c1c3858a77003e 0xf9400980050002)))))) (q (q (q (q (q (w 0xbe00585a70036 0x1b9a01ac0310131 0x6c01a8001005e 0x169c039402f8026) (w 0xf6c04e8276806f 0x8c1c5838906ca 0x122424e87a10ab2 0xbf42fd85a70992)) (q (w 0x15ec47d40238b76 0x169c2e28227006e 0xe4458f83b6806f 0x23ec0dc851b0ae6) (w 0x101c28a852e8073 0x1924227831d168a 0x5d40f3868d07ea 0x27c00a87d301d6))) (q (q (w 0x4641628037013a 0x1c1459c84150db2 0xbf400c85450046 0xf9400b87030b76) (w 0x4ea00ac5c50192 0x132424487a10fb6 0x5c2011c5bb05fa 0xde2d3860b1692)) (q (w 0x192435280390095 0xe62e285a70ca2 0xf4c53a81090115 0x5bc01b821f0072) (w 0x6459680ed00b2 0xa1c2d380c90b8a 0x88449680388033 0x1c1400c80a5013e)))) (q (q (q (w 0x1c0c00a82850046 0x17ec00080170e16 0x6c01a83e5000a 0x2c01785450026) (w 0xac000c0010dce 0x111a005c199000b 0x2e452540138a2e 0xfec2d540158002)) (q (w 0x166c4db80010c2a 0xc0c26a89ff0b26 0x42de812f09fa 0x660f78198802f) (w 0x171c009c0130e09 0x219c0c3401b8e0e 0x3400d84cb02be 0x217445e82350176))) (q (q (w 0x4bc4db826907c2 0x2f438480170002 0x4d200bc709005a 0x9940ad844d0c66) (w 0x5c36c80010422 0x5c16e8708802f 0x1c2401386e6802f 0x8e05d835e8037)) (q (w 0x8ac20b85930bf1 0x44c31f89b710c6 0x9e00084fd12ca 0x26dc50780e305a9) (w 0x9c36c863f12d2 0x5c00d80d50e0a 0x42013c0010e12 0x111c07688d30a96))))) (q (q (q (q (w 0xb7c58280c70576 0x1741f2889f0e0e 0x6c38480010b82 0x1b6200bc027002e) (w 0xf2a00dc0011486 0x5c00086d90046 0x1bec384802d017a 0x127a00bc709005a)) (q (w 0x4e43fc402390ba 0x50c06140278002 0x19da015c243048e 0x1a5c01582b1056e) (w 0x9a414f402b86c2 0x4097802f8002 0x12b417682e4806b 0x111c322847908e2))) (q (q (w 0x36201bc5c7088a 0x131c38585d50a52 0x7c37340398002 0xdc382403b8e0e) (w 0xec00b83e5091a 0xdc01e80c4806f 0xde01d805d0b8e 0x3fc00280f302c9)) (q (w 0x2e43728b89004a 0x131c01382330b7a 0x42ed86350912 0x9638380370df6) (w 0x5637d80150dcd 0x4410684710d61 0x232c22280b111a6 0x171c2f180670576)))) (q (q (q (w 0x207c3e083e50002 0x5c02e85a10bc6 0x2f401a8025002a 0x2a7c3e6886c8023) (w 0x963c38010802b 0x18f437581491321 0x1c1c00f8089073a 0x7e067840b091a)) (q (w 0x1c142e380390e0d 0x4401a801f0e86 0xe24081401f804a 0x132424e87a10716) (w 0x5c2fd85bd05fa 0x9600080b90912 0x524513810f0485 0x1b9c3728024804f))) (q (q (w 0x12438280010a8a 0x9601a801f0022 0x207c00a80970055 0x104a00ac5c70b42) (w 0x171c2ba872d021e 0x24c1f28a8d002a 0x171c067801700ba 0xd4008801f004a)) (q (w 0x452140118db2 0x1d0c38240118022 0x6b40d78022802b 0x4097818b0b7a) (w 0x14b40058368802f 0x32005c44b03aa 0x437287611042 0x62c00b8018803f)))))))) (q (q (q (q (q (q (w 0x8411b80650426 0x135c09785bd0dca 0x294a00bc00104d2 0x21740c5801f00ca) (w 0x1b941008269046a 0x135409780110b7a 0x411d40198002 0x860008238803f)) (q (w 0x8d2011c001141d 0x405c40258002 0xd600085b88057 0x16f201bc0010b7d) (w 0x410840398002 0xf600082128077 0x26da01fc001052d 0x442f40418002))) (q (q (w 0x116000887a8087 0x2b2025c0010fa1 0x441c404d8002 0x146000875c809f) (w 0x1f8202ac0011111 0x446640578002 0x16e000883080b3 0x9ca02fc0010515)) (q (w 0x41b840618002 0x19600087c480c7 0x742033c00101c5 0x400340698002) (w 0x1ae0008232800f 0xa6a036c00106f5 0x4372406f8002 0x1d6000826880e7)))) (q (q (q (w 0x4b203bc0010679 0x409340798002 0x1f6000856c80f7 0x56a03fc0010b55) (w 0x40ab40858002 0x2260008354810f 0x20a045c0010169 0x14b40cc40018002)) (q (w 0x20e008806b00d2 0xc43858b9d0031 0xda2046c7070022 0x17c400286150706) (w 0x176c4688083007e 0x1c2437d84fd0c6a 0x4437980390006 0xe400540058912))) (q (q (w 0x176c31a806b0912 0x29b40d1805e8017 0x5a45768173037a 0x2ad425e84e50282) (w 0x440188a7d00d2 0xe62ed84c70912 0x17401c8515088d 0x29f400c800b0dce)) (q (w 0x44018870b000a 0x16383808d0e0a 0x1c2c002843d0df5 0x1600886f30062) (w 0x51c0a18479152d 0x1cbc1a28a8f11a6 0x2e7406382bb0c8a 0x1600286d88017))))) (q (q (q (q (w 0x4a00cc0730041 0x142a280170112 0x1c12009c0110b9a 0x19140a081490e92) (w 0x8344df40178026 0xd1446981470736 0x1cbc465844708e2 0x173406382bb0c8a)) (q (w 0x5c37380110de6 0x440238013000a 0x4c007870a8027 0x1b6400880050a8a) (w 0x37c02a800c800b 0x1bc00e85df0086 0xec37d80670046 0x443794005800a))) (q (q (w 0x32002c0050006 0x3e01b806300a2 0xec2ef8085010e 0x74006401180ea) (w 0x21403a807b00f2 0x4e04e8076801b 0x5e01b802b0031 0x1b6403a835b040a)) (q (w 0x3b2008c6f30022 0x1b9c02e811d009a 0x11ac0a3870512ce 0x19144698abb0af6) (w 0x31c15d835b0e5e 0x1c0c2e085a30de6 0x1bcc00d8011000a 0x1adc280875e8023)))) (q (q (q (w 0x11e4465820d0af6 0x2a3c0e4872f08e2 0x170432282bb018e 0x1c240098a468033) (w 0x15f423c84710032 0xaec465872f040a 0x142e087030b4a 0x92009c0750022)) (q (w 0x214043800d00b2 0x1d400986d90bbe 0x2e2e0800a801b 0x11c42bd820d0875) (w 0x944396873f0a3a 0x111c39788cb068a 0x17042d280c70576 0x2c02005c7030016))) (q (q (w 0x32009c2ef0f7e 0x2e00280110016 0x15c47087c111ad 0x66011800700ba) (w 0x23c4320828510a9 0x186438480190a8a 0x6600280230e06 0x14c48f892b0d29)) (q (w 0x5640b9847908e2 0x10c03682af0282 0x4c41480070dc2 0x1140288113013a) (w 0x17ec01a80410096 0xec2ef80230032 0x34381800b0db2 0x142e080110b4a)))))) (w 0x6c3c3800b8df6 0x5c00b16d6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966743195),(1,712789),(2,229),(3,12281839688),(4,2089175),(5,127),(7,959370087072415878),(10,1035875747950420009),(11,14295695538),(15,1098979476094877844),(17,1515703),(19,463918594066292758),(20,17114734823),(21,1745045),(22,16980287575),(23,14295531560),(24,2089172),(25,14228111444),(27,2007253),(29,1499315),(30,1532083),(36,56630687752233),(39,17114734776),(45,6789068420597026693212),(48,4612208495363965173804),(50,17114259591),(57,189),(58,1515560),(62,138552827412520),(63,959370086669648020),(64,631424986976108392359537361068),(69,1098999267975381125),(94,1032278),(105,26297235908875982630600708),(109,391853303446970375),(158,1026915284114505769),(314,311998672964313385240023867446),(369,292188005152419547238335954948),(419,851271047671849061),(502,4949435369221809484466168647098404),(548,1015895),(902,16913301621),(912,17114325164),(1154,4280131069388460826629),(1164,68726255394893),(1212,14295408774),(1250,17114833109),(1336,47832446959624),(1343,14362787959),(1350,7919591511),(1377,405368501919383624),(1378,62129655373872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x22c03f81b30279 0x1401580370206 0x46005870a801b 0x16a009c075009d) (w 0xac2ce811307da 0x1d401b8017005e 0x440098706802f 0x1f400b87028027)) (q (w 0x140088009138a 0x4e00580130066 0x4400983e50061 0xa401387048027) (w 0x1b6400486fb019e 0x1c38380110026 0x1b640148014800f 0x1c00486fb0026))) (q (q (w 0x9d438240158022 0xb438180290e12 0x2c12080090df6 0x1c0088015000a) (w 0x1e383800b0066 0x1124004c00b0179 0x5e0028702802b 0x2b142aa89191585)) (q (w 0x1c84040401989ce 0x1c42cb803d0002 0x113c07f8103001a 0x640f481e700c2) (w 0x1cc38285d5151a 0x1c3401980490056 0x242058a7f0bf6 0x1c008801709ce)))) (q (q (w 0x2c0028013002a 0xd1c00f40018db2 0x1940118979001e 0xdc003870b0e06) (w 0x3601d80150066 0x600580050002 0x2414171810f01a5 0x139c06780db14e2)) (q (w 0x1c3400a87030db2 0x1740198007005a 0x4004840b14fe 0x3400280130016) (w 0x22000c00b000a 0x10006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h44 h52 h53 h60 h64 h76 h112 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u14 := (R u16 (R u15 (R u12 Z778 12) 15) 16)
  have u8 := (R u16 (R u15 (R u12 Z782 12) 15) 16)
  have u32 := (R u16 (R u15 (R u12 Z783 12) 15) 16)
  have u48 := (R u16 (R u15 (R u12 Z784 12) 15) 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u72 := (R (R (R Z3909 u8 8) u48 48) u112 112)
  have u78 := (R (R (R Z3952 u14 14) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4070 u32 32) u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743592 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1226 96),Z2165,(R (R Z3179 u64 64) u190 190)⟩,⟨(R (R u72 Z403 72) u80 80),(R u85 Z1493 85),(R (R Z2432 u79 79) u112 112),Z3603⟩,⟨(R (R u78 Z721 78) u80 80),Z1754,Z2792,Z4132⟩,⟨Z1036,(R u101 Z1935 101),(R u121 Z2930 121),Z1036⟩⟩,⟨⟨(R u65 Z64 65),Z1305,Z2218,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u12 Z463 12),(R u96 (R u78 Z1540 78) 96),Z2590,Z3690⟩,⟨Z903,(R Z1788 u33 33),Z2823,Z903⟩,⟨(R u21 Z1080 21),(R u101 Z1987 101),(R u60 (R u57 Z2947 57) 60),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1341,(R u101 Z2310 101),(R (R Z3311 u112 112) u124 124)⟩,⟨(R u12 Z515 12),(R u96 Z1583 96),Z2644,Z3825⟩,⟨Z936,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2856 u117 117),Z936⟩,⟨(R u21 Z1131 21),(R u72 Z2050 72),(R u60 (R u57 Z3000 57) 60),(R u21 Z1131 21)⟩⟩,⟨⟨(R u72 Z173 72),Z1393,Z2372,Z3495⟩,⟨(R (R Z559 u76 76) u79 79),Z1723,(R Z2698 u124 124),Z4064⟩,⟨Z979,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2910,Z979⟩,⟨(R u85 Z1171 85),(R u121 Z2109 121),Z3105,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1242 57),Z2169,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u1 Z408 1),Z1518,(R u121 Z2516 121),Z3639⟩,⟨(R u16 (R u15 Z728 15) 16),Z1758,Z2796,(R (R Z4139 u48 48) u112 112)⟩,⟨Z1040,(R u101 Z1939 101),(R u121 Z2934 121),Z1040⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1312 u28 28) u154 154),Z2222,Z3247⟩,⟨(R u12 Z475 12),Z1544,Z2594,Z3742⟩,⟨Z921,Z1799,Z2837,Z921⟩,⟨(R Z1102 u150 150),(R u101 Z1997 101),(R u57 Z2951 57),(R Z1102 u150 150)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1365 u28 28) u155 155),(R u101 Z2317 101),Z3321⟩,⟨(R u15 (R u12 Z519 12) 15),Z1592,Z2676,(R (R Z4025 u48 48) u112 112)⟩,⟨Z945,Z1849,Z2863,Z945⟩,⟨(R u21 Z1142 21),Z2064,(R u57 Z3010 57),(R u21 Z1142 21)⟩⟩,⟨⟨(R u72 Z180 72),(R u96 Z1431 96),(R Z2376 u112 112),Z3501⟩,⟨(R u16 (R u12 Z570 12) 16),Z1728,Z2765,Z4106⟩,⟨(R Z983 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2917 57),(R Z983 u81 81)⟩,⟨Z1195,Z2124,(R u57 Z3117 57),Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1265 121),(R (R Z2192 u44 44) u171 171),Z3207⟩,⟨(R u65 Z441 65),(R u96 Z1527 96),Z2551,Z3649⟩,⟨(R (R u15 Z750 15) u143 143),Z1770,(R Z2803 u117 117),Z4152⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1959 37),(R u121 Z2938 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z88,Z1325,(R (R (R Z2275 u76 76) u112 112) u124 124),Z3260⟩,⟨(R u78 Z492 78),(R u15 Z1565 15),(R (R Z2616 u52 52) u179 179),Z3756⟩,⟨Z925,Z1811,Z2841,Z925⟩,⟨(R u85 Z1107 85),Z2011,(R u57 Z2955 57),(R u85 Z1107 85)⟩⟩,⟨⟨Z141,Z1375,Z2335,Z3327⟩,⟨(R u15 Z525 15),(R u96 Z1650 96),Z2683,Z4049⟩,⟨(R Z957 u17 17),Z1859,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z957 u17 17)⟩,⟨(R u85 Z1156 85),(R u57 Z2076 57),(R u57 Z3014 57),(R u85 Z1156 85)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R u21 Z1452 21),(R u15 Z2398 15),Z3521⟩,⟨(R u78 Z650 78),(R Z1734 u33 33),Z2769,Z4114⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R u57 Z2922 57),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1215,(R (R Z2141 u44 44) u170 170),(R u121 Z3138 121),Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1277 121),Z2203,Z3211⟩,⟨(R u65 Z450 65),(R u78 Z1536 78),(R (R Z2567 u52 52) u178 178),Z3665⟩,⟨Z897,Z1775,Z2812,Z4167⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1970 37),(R u121 Z2942 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z103 1),Z1337,(R u37 Z2284 37),Z3292⟩,⟨(R u78 Z504 78),Z1571,Z2639,Z3817⟩,⟨Z929,Z1818,Z2851,Z929⟩,⟨(R u85 Z1112 85),(R (R Z2035 u8 8) u48 48),(R u121 Z2979 121),(R u85 Z1112 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1389,(R Z2354 u14 14),Z3417⟩,⟨(R u15 Z531 15),(R u96 (R Z1656 u80 80) 96),Z2692,(R (R Z4056 u48 48) u112 112)⟩,⟨Z969,Z1867,Z2906,Z969⟩,⟨(R u85 Z1166 85),(R u121 Z2096 121),(R u121 Z3038 121),(R u85 Z1166 85)⟩⟩,⟨⟨(R u72 Z336 72),(R u85 Z1482 85),(R u15 Z2402 15),Z3545⟩,⟨(R u78 Z704 78),Z1750,(R Z2777 u53 53),Z4123⟩,⟨Z1021,(R u37 Z1913 37),(R u57 Z2926 57),Z1021⟩,⟨Z1221,Z2156,(R Z3155 u117 117),Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u96 (R u72 Z1228 72) 96),Z2166,(R (R Z3180 u64 64) u190 190)⟩,⟨(R (R u72 Z404 72) u80 80),Z1496,Z2488,Z3613⟩,⟨(R (R u78 Z723 78) u80 80),Z1755,Z2793,(R (R Z4133 u48 48) u112 112)⟩,⟨Z1037,(R u101 Z1936 101),(R u121 Z2931 121),Z1037⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1309 u28 28) u154 154),Z2219,(R (R Z3235 u64 64) u191 191)⟩,⟨Z469,(R u96 Z1541 96),Z2591,Z3694⟩,⟨(R Z906 u17 17),Z1796,Z2824,(R Z906 u17 17)⟩,⟨(R u21 Z1081 21),(R u101 Z1988 101),(R u60 (R u57 Z2948 57) 60),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1362 u28 28) u155 155),(R u101 Z2311 101),Z3317⟩,⟨(R u12 Z516 12),(R u96 Z1584 96),Z2645,Z3854⟩,⟨Z941,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2858 u117 117),Z941⟩,⟨(R u21 Z1133 21),(R u72 Z2053 72),(R u60 (R u57 Z3001 57) 60),(R u21 Z1133 21)⟩⟩,⟨⟨(R u72 Z174 72),(R u96 Z1421 96),(R u78 Z2373 78),Z3496⟩,⟨(R (R Z560 u76 76) u79 79),Z1724,(R Z2699 u124 124),Z4103⟩,⟨Z980,(R u101 Z1889 101),Z2911,Z980⟩,⟨Z1180,(R Z2112 u97 97),(R u57 Z3106 57),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1245 57),Z2170,Z3193⟩,⟨(R Z429 u137 137),(R (R Z1521 u14 14) u32 32),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3641⟩,⟨(R u16 (R u15 Z730 15) 16),(R Z1760 u97 97),Z2797,(R (R Z4140 u48 48) u112 112)⟩,⟨Z1041,(R u101 Z1941 101),(R u121 Z2935 121),Z1041⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1314 u28 28) u154 154),Z2251,Z3252⟩,⟨Z479,(R u78 Z1545 78),Z2610,Z3746⟩,⟨Z922,Z1800,Z2838,Z922⟩,⟨(R u85 Z1103 85),(R u101 Z1998 101),(R u57 Z2952 57),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1366 u28 28) u155 155),(R u101 Z2320 101),Z3322⟩,⟨(R u12 Z520 12),Z1597,Z2677,Z4039⟩,⟨Z946,Z1853,Z2869,Z946⟩,⟨(R u21 Z1143 21),(R u57 Z2067 57),(R u57 Z3011 57),(R u21 Z1143 21)⟩⟩,⟨⟨Z183,(R (R Z1444 u76 76) u124 124),Z2382,Z3505⟩,⟨(R u16 (R u12 Z576 12) 16),Z1729,Z2766,Z4107⟩,⟨(R Z985 u81 81),Z1905,(R u57 Z2918 57),(R Z985 u81 81)⟩,⟨(R (R Z1203 u8 8) u32 32),Z2135,(R u57 Z3118 57),(R (R Z1203 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),(R (R Z2193 u44 44) u171 171),Z3208⟩,⟨(R u65 Z443 65),(R u96 (R u78 Z1529 78) 96),(R (R Z2562 u52 52) u178 178),Z3651⟩,⟨Z883,Z1771,(R Z2804 u117 117),Z4153⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),(R u121 Z2939 121),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1328,Z2276,Z3261⟩,⟨Z495,Z1566,(R (R Z2618 u52 52) u179 179),Z3769⟩,⟨Z926,(R Z1813 u97 97),Z2842,Z926⟩,⟨(R u85 Z1108 85),Z2017,(R u57 Z2956 57),(R u85 Z1108 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1381,Z2346,Z3328⟩,⟨Z528,(R u96 (R Z1653 u80 80) 96),Z2685,Z4053⟩,⟨(R Z959 u17 17),Z1861,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z959 u17 17)⟩,⟨(R u85 Z1157 85),(R u57 Z2080 57),(R u57 Z3015 57),(R u85 Z1157 85)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R u21 Z1456 21),Z2399,Z3522⟩,⟨(R u78 Z651 78),(R Z1735 u33 33),Z2770,(R (R Z4115 u48 48) u112 112)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1910 37),(R u57 Z2923 57),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u96 (R u72 Z1216 72) 96),(R (R Z2143 u44 44) u170 170),(R u121 Z3143 121),(R u96 (R u72 Z1216 72) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1282 u81 81),Z2209,Z3231⟩,⟨Z455,(R u96 Z1537 96),Z2586,Z3666⟩,⟨Z898,Z1782,Z2813,Z898⟩,⟨Z1076,(R u37 Z1972 37),(R u121 Z2943 121),Z1076⟩⟩,⟨⟨(R u1 Z104 1),Z1338,(R u37 Z2287 37),(R u96 Z3294 96)⟩,⟨Z505,(R u15 Z1572 15),Z2641,Z3820⟩,⟨(R Z930 u81 81),Z1822,(R Z2853 u117 117),(R Z930 u81 81)⟩,⟨Z1128,Z2043,(R u121 Z2980 121),Z1128⟩⟩,⟨⟨(R u12 Z156 12),Z1390,Z2361,Z3488⟩,⟨Z532,(R u96 (R Z1657 u80 80) 96),(R Z2694 u124 124),Z4057⟩,⟨Z970,Z1868,Z2907,Z970⟩,⟨(R u85 Z1167 85),(R u121 Z2100 121),(R u121 Z3039 121),(R u85 Z1167 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u85 Z1487 85),Z2420,Z3546⟩,⟨(R (R u78 Z718 78) u80 80),Z1751,(R Z2778 u53 53),(R (R Z4124 u48 48) u112 112)⟩,⟨Z1026,(R u101 Z1932 101),(R u57 Z2927 57),Z1026⟩,⟨(R u96 (R u72 Z1222 72) 96),Z2161,Z3158,(R u96 (R u72 Z1222 72) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1235,Z2167,(R (R Z3181 u64 64) u190 190)⟩,⟨(R (R u72 Z405 72) u80 80),Z1500,(R u57 Z2490 57),Z3632⟩,⟨(R u16 (R u15 Z725 15) 16),Z1756,Z2794,(R (R Z4134 u48 48) u112 112)⟩,⟨Z1038,(R u101 Z1937 101),(R u121 Z2932 121),Z1038⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1310 u28 28) u154 154),Z2220,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u12 Z473 12),(R u96 (R u78 Z1542 78) 96),Z2592,Z3696⟩,⟨(R Z908 u17 17),Z1797,(R Z2829 u53 53),(R Z908 u17 17)⟩,⟨(R u21 Z1083 21),(R u101 Z1995 101),(R u60 (R u57 Z2949 57) 60),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1363 u28 28) u155 155),(R u101 Z2313 101),Z3318⟩,⟨(R u15 (R u12 Z517 12) 15),(R u96 Z1586 96),Z2646,Z3866⟩,⟨Z943,Z1845,Z2859,Z943⟩,⟨(R u21 Z1140 21),(R u72 Z2056 72),(R u60 (R u57 Z3002 57) 60),(R u21 Z1140 21)⟩⟩,⟨⟨Z177,Z1422,(R u78 Z2374 78),Z3498⟩,⟨(R u16 (R u12 Z566 12) 16),Z1726,Z2753,Z4104⟩,⟨Z981,(R u101 Z1891 101),(R u57 Z2915 57),Z981⟩,⟨Z1182,Z2117,(R u57 Z3111 57),Z1182⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1248 57),Z2188,Z3205⟩,⟨(R u65 Z434 65),(R (R Z1523 u14 14) u32 32),Z2541,Z3644⟩,⟨(R u16 (R u15 Z731 15) 16),(R Z1761 u97 97),(R Z2801 u117 117),Z4146⟩,⟨(R u21 Z1044 21),Z1957,(R u121 Z2936 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1317,(R (R (R Z2272 u76 76) u112 112) u124 124),Z3258⟩,⟨(R Z484 u14 14),(R u78 Z1546 78),Z2613,Z3747⟩,⟨Z923,Z1801,Z2839,Z923⟩,⟨(R u85 Z1104 85),(R u101 Z1999 101),(R u57 Z2953 57),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1372,Z2325,Z3323⟩,⟨(R u12 Z521 12),(R u96 Z1641 96),Z2679,(R (R Z4041 u48 48) u112 112)⟩,⟨Z954,Z1855,Z2875,Z954⟩,⟨(R u21 Z1144 21),(R u57 Z2070 57),(R u57 Z3012 57),(R u21 Z1144 21)⟩⟩,⟨⟨(R u72 Z186 72),Z1447,Z2394,Z3517⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1730,Z2767,Z4112⟩,⟨Z989,(R u37 Z1906 37),(R u57 Z2919 57),Z989⟩,⟨(R (R Z1206 u8 8) u32 32),(R (R Z2138 u44 44) u170 170),(R u121 Z3132 121),(R (R Z1206 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),(R (R Z2194 u44 44) u171 171),Z3209⟩,⟨(R u65 Z446 65),(R u96 Z1530 96),(R (R Z2563 u52 52) u178 178),Z3661⟩,⟨Z894,Z1773,Z2806,Z4163⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),(R u121 Z2940 121),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1335,(R u37 Z2278 37),Z3262⟩,⟨(R u78 Z502 78),(R u15 Z1569 15),(R (R Z2619 u52 52) u179 179),Z3774⟩,⟨Z927,(R Z1814 u97 97),Z2849,Z927⟩,⟨(R u85 Z1109 85),Z2023,(R u121 Z2977 121),(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z150 12),Z1384,(R (R Z2351 u14 14) u48 48),Z3351⟩,⟨(R u15 Z529 15),(R u96 Z1654 96),Z2686,Z4054⟩,⟨(R Z962 u17 17),Z1865,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z962 u17 17)⟩,⟨(R u85 Z1158 85),(R Z2086 u33 33),(R u121 Z3036 121),(R u85 Z1158 85)⟩⟩,⟨⟨Z300,(R u85 Z1475 85),(R u15 Z2400 15),Z3524⟩,⟨(R u78 Z654 78),(R Z1737 u33 33),Z2771,Z4117⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R u57 Z2924 57),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1217 96),Z2147,(R u121 Z3144 121),(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1288,Z2214,(R (R Z3232 u64 64) u191 191)⟩,⟨Z459,(R u96 (R u78 Z1538 78) 96),Z2588,Z3668⟩,⟨Z899,Z1785,Z2814,Z899⟩,⟨(R u21 Z1077 21),(R u101 Z1985 101),(R u121 Z2944 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1339,(R Z2299 u173 173),(R u96 Z3299 96)⟩,⟨Z512,(R u15 Z1573 15),Z2642,Z3821⟩,⟨(R Z932 u81 81),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2854 u117 117),(R Z932 u81 81)⟩,⟨Z1129,(R u72 Z2044 72),(R u121 Z2981 121),Z1129⟩⟩,⟨⟨(R u12 Z161 12),Z1391,(R u78 Z2362 78),Z3491⟩,⟨Z554,(R u96 (R Z1658 u80 80) 96),(R Z2695 u124 124),Z4058⟩,⟨Z971,Z1869,Z2908,Z971⟩,⟨(R u85 Z1168 85),(R u121 Z2102 121),(R u121 Z3040 121),(R u85 Z1168 85)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R u85 Z1488 85),Z2425,Z3598⟩,⟨(R (R u78 Z719 78) u80 80),Z1752,Z2790,Z4126⟩,⟨Z1029,(R u101 Z1933 101),(R u57 Z2928 57),Z1029⟩,⟨(R u96 Z1223 96),Z2163,Z3168,(R u96 Z1223 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1239 57),Z2168,(R (R Z3182 u64 64) u190 190)⟩,⟨Z406,Z1507,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3635⟩,⟨(R u16 (R u15 Z727 15) 16),Z1757,Z2795,(R (R Z4137 u48 48) u112 112)⟩,⟨Z1039,(R u101 Z1938 101),(R u121 Z2933 121),Z1039⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1311 u28 28) u154 154),Z2221,Z3245⟩,⟨(R u12 Z474 12),(R u78 Z1543 78),Z2593,Z3703⟩,⟨Z920,Z1798,(R Z2830 u53 53),Z920⟩,⟨(R u21 Z1085 21),(R u101 Z1996 101),(R u60 (R u57 Z2950 57) 60),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1364 u28 28) u155 155),(R u101 Z2316 101),Z3319⟩,⟨(R u15 (R u12 Z518 12) 15),(R u96 Z1588 96),Z2674,Z3868⟩,⟨Z944,Z1846,Z2862,Z944⟩,⟨(R u21 Z1141 21),(R Z2058 u112 112),(R u60 (R u57 Z3003 57) 60),(R u21 Z1141 21)⟩⟩,⟨⟨(R u72 Z179 72),(R u96 Z1425 96),(R u78 Z2375 78),Z3500⟩,⟨(R u12 Z567 12),Z1727,Z2764,(R (R Z4105 u48 48) u112 112)⟩,⟨Z982,(R u101 Z1895 101),(R u57 Z2916 57),Z982⟩,⟨Z1189,Z2122,(R u57 Z3112 57),Z1189⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1251 57),(R (R Z2191 u44 44) u171 171),Z3206⟩,⟨(R u65 Z440 65),(R (R Z1524 u14 14) u32 32),Z2547,Z3645⟩,⟨(R u16 (R u15 Z734 15) 16),Z1765,(R Z2802 u117 117),Z4147⟩,⟨(R u21 Z1050 21),Z1958,(R u121 Z2937 121),(R u21 Z1050 21)⟩⟩,⟨⟨Z87,Z1322,(R (R (R Z2274 u76 76) u112 112) u124 124),Z3259⟩,⟨(R u78 Z491 78),Z1553,(R (R Z2615 u52 52) u179 179),Z3749⟩,⟨Z924,Z1808,Z2840,Z924⟩,⟨(R u85 Z1106 85),(R u101 Z2000 101),(R u57 Z2954 57),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1373,Z2329,Z3325⟩,⟨(R u12 Z522 12),(R u96 Z1645 96),Z2680,Z4042⟩,⟨Z956,Z1858,(R (R (R Z2880 u52 52) u64 64) u184 184),Z956⟩,⟨(R Z1154 u151 151),(R u57 Z2074 57),(R u57 Z3013 57),(R Z1154 u151 151)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R u21 Z1449 21),(R u15 Z2395 15),Z3519⟩,⟨Z618,Z1732,Z2768,Z4113⟩,⟨Z992,(R u37 Z1907 37),(R u57 Z2921 57),Z992⟩,⟨(R u96 Z1213 96),(R (R Z2140 u44 44) u170 170),(R u121 Z3137 121),(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1274 121),(R (R Z2195 u44 44) u171 171),Z3210⟩,⟨(R u65 Z447 65),Z1533,(R (R Z2565 u52 52) u178 178),Z3663⟩,⟨Z896,Z1774,Z2811,Z4164⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),(R u121 Z2941 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1336,(R u37 Z2281 37),Z3263⟩,⟨(R u78 Z503 78),(R u15 Z1570 15),Z2630,Z3816⟩,⟨Z928,(R Z1817 u97 97),Z2850,Z928⟩,⟨(R u85 Z1111 85),(R (R Z2033 u8 8) u48 48),(R u121 Z2978 121),(R u85 Z1111 85)⟩⟩,⟨⟨Z151,Z1388,(R (R Z2353 u14 14) u48 48),Z3353⟩,⟨(R u15 Z530 15),(R u96 (R Z1655 u80 80) 96),Z2689,Z4055⟩,⟨Z967,Z1866,Z2889,Z967⟩,⟨(R u85 Z1159 85),(R u121 Z2093 121),(R u121 Z3037 121),(R u85 Z1159 85)⟩⟩,⟨⟨(R u72 Z333 72),(R u85 Z1481 85),(R u15 Z2401 15),Z3525⟩,⟨(R (R Z670 u69 69) u79 79),Z1749,(R Z2776 u53 53),Z4122⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1912 37),(R u57 Z2925 57),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1219 96),Z2152,(R u121 Z3150 121),(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1293,Z2217,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u12 Z462 12),(R u96 Z1539 96),Z2589,Z3670⟩,⟨Z901,(R Z1787 u33 33),Z2815,Z901⟩,⟨(R u21 Z1078 21),(R u101 Z1986 101),(R u121 Z2945 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1340,(R u101 Z2304 101),(R u96 Z3305 96)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u96 Z1580 96),Z2643,Z3823⟩,⟨(R Z934 u81 81),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2855 u117 117),(R Z934 u81 81)⟩,⟨(R u21 Z1130 21),Z2049,(R u121 Z2982 121),(R u21 Z1130 21)⟩⟩,⟨⟨(R Z164 u8 8),Z1392,(R u78 Z2365 78),Z3493⟩,⟨Z558,Z1712,(R Z2697 u124 124),Z4063⟩,⟨Z972,Z1870,Z2909,Z972⟩,⟨(R u85 Z1170 85),(R u121 Z2106 121),(R u121 Z3041 121),(R u85 Z1170 85)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R u85 Z1490 85),(R (R Z2430 u79 79) u112 112),Z3602⟩,⟨(R (R u78 Z720 78) u80 80),Z1753,Z2791,Z4131⟩,⟨Z1030,(R u101 Z1934 101),(R (R u57 Z2929 57) u185 185),Z1030⟩,⟨(R u96 (R u72 Z1225 72) 96),Z2164,Z3178,(R u96 (R u72 Z1225 72) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
