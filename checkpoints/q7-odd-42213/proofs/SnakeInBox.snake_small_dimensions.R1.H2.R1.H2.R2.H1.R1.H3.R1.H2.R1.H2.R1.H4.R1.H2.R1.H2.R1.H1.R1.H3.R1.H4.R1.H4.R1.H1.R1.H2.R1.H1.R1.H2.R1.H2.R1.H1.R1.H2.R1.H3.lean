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
private def s2755658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1179683) (lf 57349) (lf 57349)) (lf 483373) (lf 8560262142083443769540) (lf 62129722662989)) (node (node (lf 110510650499205) (lf 116559507521576) (lf 110510650499205) (lf 110510650499205)) (lf 106114751766673) (lf 114912858284177) (lf 1007667)) (node (node (lf 450583) (lf 139652204838996) (lf 450583) (lf 450583)) (lf 101717040857256) (lf 9076798001593970114710) (lf 17114816731)) (node (lf 88255274378863047984037892) (lf 55531042054213) (lf 1777873) (lf 3162407))) (node (node (node (lf 1409359877) (lf 1335452) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 1925339) (lf 9298240007368015970476)) (node (node (lf 1171471) (lf 15772057652) (lf 1171471) (lf 1171471)) (lf 12550856883) (lf 5704933395) (lf 2056371)) (node (node (lf 188437) (lf 16108052592) (lf 188437) (lf 188437)) (lf 1548349) (lf 16846151899) (lf 139105067180253)) (node (lf 8412526040113556504708) (lf 125908377247941) (lf 125909316706469) (lf 3244349))) (node (node (node (lf 7231862348606289805445) (lf 11275624488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 15906611405) (lf 140203773452463)) (node (node (lf 10134659219) (lf 13423345736) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 522468140014780436) (lf 16980549861)) (node (lf 990878240020267148) (lf 139100905971885) (lf 121510733455517) (lf 140204578824383)) (node (lf 96218610196615) (lf 12027736550504854519879) (lf 531481387455791142) (lf 3244363))) (node (node (node (lf 13355901063) (lf 15302156388) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 16040730831) (lf 62129655382064)) (node (node (lf 46732801122309) (lf 16913031292) (lf 46732801122309) (lf 46732801122309)) (lf 105015777091751) (lf 52232641470487) (lf 7986667575)) (node (lf 319523) (lf 1144019871287689390) (lf 6376054863) (lf 3227907)) (node (lf 22542538801160) (lf 8486466157489704943750) (lf 132506789404841) (lf 3195235)))) (node (node (node (node (lf 1161947396767268868) (lf 12214992950) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1433773) (lf 8560262142083443769480) (lf 62129722466349)) (node (node (lf 900812293645844612) (lf 15771959336) (lf 900812293645844612) (lf 900812293645844612)) (lf 132504104607889) (lf 132505178579145) (lf 4501537042519412064306)) (node (node (lf 5838921751) (lf 131955757547606) (lf 5838921751) (lf 5838921751)) (lf 4228358203) (lf 14564368585) (lf 2072701)) (node (lf 125905692598437) (lf 46734412128261) (lf 1594330349893869602) (lf 3326247))) (node (node (node (lf 4630683653) (lf 1573020) (lf 4630683653) (lf 4630683653)) (lf 3984766962290204639244) (lf 6241787981) (lf 62129856897071)) (node (node (lf 113261375783055) (lf 12886392886) (lf 113261375783055) (lf 113261375783055)) (lf 33538661834789) (lf 14430150867) (lf 9224480056518695862450)) (node (node (lf 1476558856) (lf 139654083887216) (lf 1476558856) (lf 1476558856)) (lf 1423205656064114740) (lf 9224371956933029675162) (lf 69827243663455)) (node (lf 56628003282983) (lf 7822338331541218279556) (lf 9003074085041039229124) (lf 3178821))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 3154436111) (lf 1695823) (lf 9372026984762366017710)) (node (node (lf 10403111059) (lf 15436611686) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424759956) (lf 121510599237781) (lf 16443547829)) (node (lf 990895282651824268) (lf 4228341815) (lf 14832738461) (lf 17114833089)) (node (lf 127004935774343) (lf 118211393167559) (lf 128108608413863) (lf 3178833))) (node (node (node (lf 2751537159) (lf 1925283) (lf 2751537159) (lf 2751537159)) (lf 1450033) (lf 13893165199) (lf 16175177905)) (node (node (lf 117110136283283) (lf 125357748158536) (lf 117110136283283) (lf 117110136283283)) (lf 135802505322647) (lf 531476438915366934) (lf 16577781975)) (node (lf 1368227) (lf 12953575601) (lf 14967070935) (lf 3326211)) (node (lf 92919941079177) (lf 44535120453641) (lf 128108474212521) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 14228258900) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 1695949) (lf 13429788193594314162220)) (node (node (lf 95117487743109) (lf 100067638165556) (lf 95117487743109) (lf 95117487743109)) (lf 3959857203) (lf 132505178579089) (lf 2007251)) (node (node (lf 3691175943) (lf 15772450916) (lf 3691175943) (lf 3691175943)) (lf 4501284810151336230938) (lf 6241869907) (lf 68727329366077)) (node (lf 99517413499013) (lf 11953940561512800755716) (lf 59930162520133) (lf 3260715))) (node (node (node (lf 11074084997) (lf 14362574934) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 5167947789) (lf 69826438291503)) (node (node (lf 7674638247921714299016) (lf 117659958689846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 270245118056103956) (lf 14430134419) (lf 958549)) (node (lf 120409073885339) (lf 103916399665309) (lf 1567303803656110156) (lf 572024230805094494)) (node (lf 30239724199943) (lf 56630151028807) (lf 9003074083391570215076) (lf 3342661))) (node (node (node (lf 9597689991) (lf 1597603) (lf 9597689991) (lf 9597689991)) (lf 4058562945784431820814) (lf 6375989319) (lf 62129856946257)) (node (node (lf 7748434236364146507923) (lf 17047224446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 9003002018649834406084) (lf 974951)) (node (lf 516119) (lf 69823216672815) (lf 139103053717661) (lf 2072817)) (node (lf 127005875298439) (lf 118210990497927) (lf 8781695141208057757862) (lf 3277139))) (node (node (node (lf 4899020805) (lf 16912769148) (lf 4899020805) (lf 4899020805)) (lf 1369155862660497452) (lf 8781650092566125265038) (lf 958563)) (node (node (lf 117110136283269) (lf 138551887888456) (lf 117110136283269) (lf 117110136283269)) (lf 9076653869361651925142) (lf 118211661586583) (lf 8523849851)) (node (lf 29140078370853) (lf 869299194305118384) (lf 17114587343) (lf 3326217)) (node (lf 6789194545579406164104) (lf 43985364631560) (lf 1080992019110232232) (lf 3244399)))) (node (node (node (node (lf 1335443) (lf 16107307120) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 1695939) (lf 139104127590605)) (node (node (lf 112711552835717) (lf 116560312827956) (lf 112711552835717) (lf 112711552835717)) (lf 92484965266054652776169490) (lf 16174948497) (lf 2023635)) (node (node (lf 118209782145171) (lf 15772467302) (lf 118209782145171) (lf 118209782145171)) (lf 16845889723) (lf 4501428942933745877018) (lf 563017031415988284)) (node (lf 6641602578041397330052) (lf 112713432342661) (lf 522476937181675556) (lf 3211569))) (node (node (node (lf 13221601413) (lf 16107405424) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 14027432077) (lf 140203907735783)) (node (node (lf 1204243) (lf 131953610063926) (lf 1204243) (lf 1204243)) (lf 522450545680875540) (lf 51132995624981) (lf 8389566517)) (node (lf 119859250946194) (lf 139101174472885) (lf 1567320846287667276) (lf 572022031244836926)) (node (lf 88859811120685952419553314) (lf 56629748359175) (lf 56631493189671) (lf 3293511))) (node (node (node (lf 10134610055) (lf 14228414548) (lf 10134610055) (lf 10134610055)) (lf 16040468655) (lf 7449731087) (lf 62129789829200)) (node (node (lf 46732801122323) (lf 15302418532) (lf 46732801122323) (lf 46732801122323)) (lf 531458844581576742) (lf 9003002017000365523092) (lf 8523800663)) (node (lf 778303) (lf 106115691372719) (lf 69825364451415) (lf 139654890127552)) (node (lf 26940786663461) (lf 127007486173319) (lf 132506789404901) (lf 3293533))) (node (node (node (lf 92918464454791) (lf 100066832859176) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783057) (lf 1513254010252525640) (lf 974931)) (node (node (lf 188435) (lf 126458065109076) (lf 188435) (lf 188435)) (lf 106115288719541) (lf 8191327264458147414166) (lf 8523833403)) (node (lf 55528088969221) (lf 1859779) (lf 1827037) (lf 3227941)) (node (lf 8560118009301034123400) (lf 128106595147973) (lf 1925347) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 1335440) (lf 286725) (lf 286725)) (lf 385059) (lf 7969930299079227113608) (lf 62129722662957)) (node (node (lf 110512261111941) (lf 117659019165736) (lf 110512261111941) (lf 110512261111941)) (lf 106114751733905) (lf 16174948559) (lf 811091)) (node (node (lf 712727) (lf 125358687682646) (lf 712727) (lf 712727)) (lf 105565532897448) (lf 14564384981) (lf 17114816699)) (node (lf 88255274414894044026257412) (lf 46734143692805) (lf 122060556402896) (lf 3211559))) (node (node (node (lf 2483101701) (lf 11275567144) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 96216999387271) (lf 131953475846196) (lf 96216999387271) (lf 96216999387271)) (lf 12282388627) (lf 6107619411) (lf 1859795)) (node (node (lf 1543675913) (lf 16913358972) (lf 1543675913) (lf 1543675913)) (lf 68723570860085) (lf 14967070875) (lf 139105067180221)) (node (lf 1368103) (lf 117111747289221) (lf 130307766132901) (lf 3277117))) (node (node (node (lf 1105927) (lf 12080021539) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 14832738445) (lf 131407143362735)) (node (node (lf 10403094675) (lf 14228652116) (lf 10403094675) (lf 10403094675)) (lf 134702322458773) (lf 522464291522641940) (lf 16980549845)) (node (lf 990895282651873428) (lf 139100905971869) (lf 14832804045) (lf 9408965512754617893054)) (node (lf 127005338443943) (lf 12027664488512367419398) (lf 531485236082032678) (lf 3260747))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 14027448463) (lf 16175194349)) (node (node (lf 10182981059645083369476) (lf 17047249022) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 105015777091735) (lf 52232641372183) (lf 17114783975)) (node (lf 417827) (lf 1144019321196298414) (lf 8523604055) (lf 3252619)) (node (lf 26391030841352) (lf 1646665) (lf 128108608430249) (lf 3228003)))) (node (node (node (node (lf 1106053) (lf 1573008) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 8560262142083443753096) (lf 68726792429645)) (node (node (lf 900812294115631238) (lf 131952670539816) (lf 900812294115631238) (lf 900812294115631238)) (lf 8855301943827497320616) (lf 114912724066449) (lf 2023669)) (node (node (lf 3691175955) (lf 138552827412566) (lf 3691175955) (lf 3691175955)) (lf 4094124083) (lf 119311374647496) (lf 68727732019293)) (node (lf 99517145063557) (lf 55530505150469) (lf 15504023779) (lf 3162411))) (node (node (node (lf 4630814725) (lf 1597596) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 7315529805) (lf 69826572574799)) (node (node (lf 113261375774854) (lf 13087719478) (lf 113261375774854) (lf 113261375774854)) (lf 33538661834773) (lf 14698586323) (lf 2007157)) (node (node (lf 1269787) (lf 139654889193596) (lf 1269787) (lf 1269787)) (lf 1423205656064114732) (lf 1810525) (lf 69827243663423)) (node (lf 30239321546759) (lf 8412634141899923931268) (lf 9003074085041039229092) (lf 3195205))) (node (node (node (lf 4764917767) (lf 1572899) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 5436465223) (lf 8855513644349823500462)) (node (node (lf 12013723795) (lf 1925312) (lf 12013723795) (lf 12013723795)) (lf 9002839869819446395028) (lf 119311307415701) (lf 16443416757)) (node (lf 221207) (lf 69823216705591) (lf 16980353181) (lf 2089201)) (node (lf 100617059360903) (lf 127007486189767) (lf 131407143297191) (lf 3211601))) (node (node (node (lf 4899020807) (lf 16107044899) (lf 4899020807) (lf 4899020807)) (lf 62125695688745) (lf 16040845519) (lf 16175145137)) (node (node (lf 99516339626117) (lf 126457259802696) (lf 99516339626117) (lf 99516339626117)) (lf 135801968320663) (lf 531472590289027094) (lf 16577781943)) (node (lf 1466531) (lf 12953559225) (lf 17114587355) (lf 3350935)) (node (lf 128104984289447) (lf 44535120437257) (lf 132506789159081) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 14362476630) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 1679555) (lf 139104396091621)) (node (node (lf 95118293082253) (lf 12886376500) (lf 95118293082253) (lf 95118293082253)) (lf 3557187603) (lf 16174948553) (lf 2007219)) (node (node (lf 5838659591) (lf 131956697071716) (lf 5838659591) (lf 5838659591)) (lf 12819341499) (lf 8255152219) (lf 68726792364093)) (node (lf 125906229502117) (lf 11953940565911115702276) (lf 55531981545509) (lf 3309867))) (node (node (node (lf 13221568645) (lf 15302099044) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 7315628109) (lf 13503521126143398363182)) (node (node (lf 936845489248256140) (lf 125356540198966) (lf 936845489248256140) (lf 936845489248256140)) (lf 522450545680990244) (lf 14698569875) (lf 958517)) (node (lf 102265051635858) (lf 139100906021045) (lf 1567320846287716436) (lf 572024230805094462)) (node (lf 56628540203047) (lf 43435608825863) (lf 9003074085041038983332) (lf 3162439))) (node (node (node (lf 10134560903) (lf 13422362659) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 7449731143) (lf 62129856946225)) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (lf 34638307680279) (lf 8117540287063797563540) (lf 974935)) (node (lf 778263) (lf 8523341879) (lf 139103053652125) (lf 16980517057)) (node (lf 6715398561535624495238) (lf 127007083520135) (lf 9076843046387410583718) (lf 3178845))) (node (node (node (lf 40134925950981) (lf 17046683683) (lf 40134925950981) (lf 40134925950981)) (lf 106114751783081) (lf 1712209) (lf 958547)) (node (node (lf 810733704834072708) (lf 139651399532616) (lf 810733704834072708) (lf 810733704834072708)) (lf 9076626847213796245654) (lf 122609976533143) (lf 8389615707)) (node (lf 55528357437477) (lf 1614019) (lf 140202699612375) (lf 3277077)) (node (lf 8560118009301034123428) (lf 43985364615176) (lf 1080992018976014504) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 16912613500) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 1794255) (lf 139104127590573)) (node (node (lf 112711552966797) (lf 117659824472116) (lf 112711552966797) (lf 112711552966797)) (lf 12282405043) (lf 1728595) (lf 2023603)) (node (node (lf 118209782145159) (lf 131956831289446) (lf 118209782145159) (lf 118209782145159)) (lf 12550824091) (lf 14967087323) (lf 563017030879117372)) (node (lf 8412526040113757855906) (lf 125908377215173) (lf 522473088689405988) (lf 3162419))) (node (node (node (lf 11074183301) (lf 16912711804) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 14832738501) (lf 132507192058063)) (node (node (lf 1543675923) (lf 138550679928886) (lf 1543675923) (lf 1543675923)) (lf 103916265447589) (lf 46734814781461) (lf 7852564565)) (node (lf 86322065875085) (lf 106115557073053) (lf 14832853205) (lf 17114816703)) (node (lf 88859811084653856798556166) (lf 56630687948871) (lf 61029808136231) (lf 3342663))) (node (node (node (lf 11208351879) (lf 14362001443) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 4058707078566841466894) (lf 62129789829168)) (node (node (lf 3556941829) (lf 15436636262) (lf 3556941829) (lf 3556941829)) (lf 531458844581576726) (lf 9003002018649834291348) (lf 8523800631)) (node (lf 423372451578298382) (lf 140200686117047) (lf 6376087639) (lf 3162371)) (node (lf 22542605918217) (lf 127008023044231) (lf 128108608659657) (lf 3342685))) (node (node (node (lf 110510650499207) (lf 12886278184) (lf 110510650499207) (lf 110510650499207)) (lf 106114751766697) (lf 1513271052884099148) (lf 974899)) (node (node (lf 3691175955) (lf 15772319828) (lf 3691175955) (lf 3691175955)) (lf 101717107974313) (lf 9076798002144061571222) (lf 17114833147)) (node (lf 55528894341157) (lf 1613893) (lf 1827033) (lf 3260709)) (node (lf 8560118009301034107016) (lf 128107668906183) (lf 2056427) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 11275468840) (lf 155655) (lf 155655)) (lf 483375) (lf 8560226109437932765320) (lf 68727060930637)) (node (node (lf 110512261177481) (lf 125355600674856) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607913) (lf 14027448465) (lf 811059)) (node (node (lf 3691175943) (lf 126458199326806) (lf 3691175943) (lf 3691175943)) (lf 105565532881064) (lf 119311441764553) (lf 16846119099)) (node (lf 99517413531813) (lf 55530236715013) (lf 1859683) (lf 3227943))) (node (node (node (lf 4630585349) (lf 12080873524) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 1679437) (lf 69826572574823)) (node (node (lf 113809185431687) (lf 138550545711156) (lf 113809185431687) (lf 113809185431687)) (lf 12550824083) (lf 5839151123) (lf 1859763)) (node (node (lf 188425) (lf 17047576702) (lf 188425) (lf 188425)) (lf 68723570810925) (lf 14698569883) (lf 9335178535360133824700)) (node (lf 30239724216359) (lf 125907840311429) (lf 128108474179749) (lf 3309885))) (node (node (node (lf 2617319431) (lf 12080930868) (lf 2617319431) (lf 2617319431)) (lf 7449485359) (lf 15906480269) (lf 140203773255855)) (node (node (lf 12013707411) (lf 14362869846) (lf 12013707411) (lf 12013707411)) (lf 6936804533563976614036) (lf 522468140014665748) (lf 16980549813)) (node (lf 990895282651873420) (lf 9298023808194401632412) (lf 16980353237) (lf 17114833137)) (node (lf 100616656707719) (lf 12027736546106405347334) (lf 131407277777095) (lf 3293515))) (node (node (node (lf 7305658333200028598407) (lf 15436374118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 14966972615) (lf 132507192107217)) (node (node (lf 99516339626131) (lf 116561655005256) (lf 99516339626131) (lf 99516339626131)) (lf 101717107859607) (lf 531476438915366982) (lf 17114783959)) (node (lf 811043) (lf 106115691421873) (lf 8523604047) (lf 3260675)) (node (lf 26391030824968) (lf 44535120453701) (lf 132506789388489) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 1597584) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 745549) (lf 68726792429613)) (node (node (lf 900812294115631236) (lf 138549740404776) (lf 900812294115631236) (lf 900812294115631236)) (lf 1466419) (lf 16174948557) (lf 2056437)) (node (node (lf 5838659603) (lf 139652339056726) (lf 5838659603) (lf 5838659603)) (lf 8254890043) (lf 1794139) (lf 68727732019261)) (node (lf 125906229469349) (lf 55531042021381) (lf 8634112179769926238370) (lf 3195179))) (node (node (node (lf 9463472261) (lf 13423050824) (lf 9463472261) (lf 9463472261)) (lf 12685025453) (lf 6241755205) (lf 69826572574767)) (node (node (lf 792713258540826760) (lf 109963377180726) (lf 792713258540826760) (lf 792713258540826760)) (lf 29140480991253) (lf 14295916691) (lf 1024117)) (node (lf 102814874558611) (lf 106115557187765) (lf 68725718605909) (lf 69826975227999)) (node (lf 56628540153895) (lf 1630279) (lf 8707908163813707907236) (lf 3227973))) (node (node (node (lf 4765048839) (lf 1573027) (lf 4765048839) (lf 4765048839)) (lf 4228243471) (lf 6376005711) (lf 9372026984762365821102)) (node (node (lf 14161207443) (lf 16107700336) (lf 14161207443) (lf 14161207443)) (lf 9002857884217955877012) (lf 134705007206597) (lf 2023543)) (node (lf 516123) (lf 8523341883) (lf 139103053717709) (lf 17114734785)) (node (lf 127005875364007) (lf 113812943986823) (lf 9076870068535266394310) (lf 3293521))) (node (node (node (lf 40134925950983) (lf 16107462768) (lf 40134925950983) (lf 40134925950983)) (lf 62125695672361) (lf 14966972559) (lf 8892402629997261095088)) (node (node (lf 117108525670533) (lf 15772221512) (lf 117108525670533) (lf 117108525670533)) (lf 7010591510958326464662) (lf 531476438915268630) (lf 16577650871)) (node (lf 1859747) (lf 12953559217) (lf 14967038159) (lf 3178761)) (node (lf 128104984289445) (lf 43985364631620) (lf 1080992019110461640) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 15436218470) (lf 1335431) (lf 1335431)) (lf 1532067) (lf 1794253) (lf 132507057823949)) (node (node (lf 112710479126669) (lf 13087703092) (lf 112710479126669) (lf 112710479126669)) (lf 3959873587) (lf 14027399313) (lf 2056439)) (node (node (lf 5838921751) (lf 138553766936676) (lf 5838921751) (lf 5838921751)) (lf 12685107355) (lf 6376087635) (lf 563017031416119388)) (node (lf 125905692565637) (lf 117111747322053) (lf 59930162274341) (lf 3326251))) (node (node (node (lf 10000375941) (lf 15436316774) (lf 10000375941) (lf 10000375941)) (lf 15906218149) (lf 14027432133) (lf 13503584177088541343790)) (node (node (lf 936845489248256136) (lf 126456051843126) (lf 936845489248256136) (lf 936845489248256136)) (lf 522450545680990228) (lf 8043744303020015894674) (lf 8389566565)) (node (lf 119857237680274) (lf 106115557138605) (lf 1567320846287716428) (lf 572024230804963390)) (node (lf 56628540137479) (lf 56630687899719) (lf 1892455) (lf 3211591))) (node (node (node (lf 11208302727) (lf 13423108168) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 5302181903) (lf 62129856716849)) (node (node (lf 3556941843) (lf 14228676692) (lf 3556941843) (lf 3556941843)) (lf 34638307581975) (lf 9003002018649834406036) (lf 974903)) (node (lf 516111) (lf 8523341871) (lf 9298154428528259072156) (lf 2072769)) (node (lf 8486285992611741450374) (lf 127008023109831) (lf 9076870068535266164902) (lf 3244381))) (node (node (node (lf 4899282953) (lf 17046986878) (lf 4899282953) (lf 4899282953)) (lf 97318524493969) (lf 62127843434569) (lf 958515)) (node (node (lf 954862087049461892) (lf 117661971955796) (lf 954862087049461892) (lf 954862087049461892)) (lf 9076653869361651826838) (lf 135804653068439) (lf 8389615675)) (node (lf 29139809902597) (lf 1630403) (lf 140202699579599) (lf 3178789)) (node (lf 8560081976655523119240) (lf 114912455614661) (lf 1941739) (lf 3309935)))) (node (node (node (node (lf 873787397950718084) (lf 17046831230) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 1925327) (lf 130307497500845)) (node (node (lf 918828891648401540) (lf 125356405981236) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 5839167571) (lf 2056419)) (node (node (lf 100065692762246) (lf 138553901154406) (lf 100065692762246) (lf 100065692762246)) (lf 16845856923) (lf 16846135515) (lf 4612235521360850026556)) (node (lf 8412490009117514285188) (lf 117111478853765) (lf 4280131069392286416932) (lf 3227955))) (node (node (node (lf 13221666949) (lf 17046929534) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 15906480325) (lf 132507192058031)) (node (node (lf 3422724115) (lf 139650191573046) (lf 3422724115) (lf 3422724115)) (lf 103916265447573) (lf 51132995510293) (lf 7852564533)) (node (lf 103914386137229) (lf 139101174472861) (lf 14832853149) (lf 17114718399)) (node (lf 88859811120685952352403462) (lf 56630151012359) (lf 531485236082262086) (lf 3162443))) (node (node (node (lf 13355835527) (lf 14362632278) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 14027448519) (lf 508967238280806448)) (node (node (lf 5704425477) (lf 1925315) (lf 5704425477) (lf 5704425477)) (lf 531454995955236886) (lf 1761367) (lf 7986798679)) (node (lf 1335331) (lf 140200551866551) (lf 8523604059) (lf 3187075)) (node (lf 26940786647049) (lf 7896134315035445444742) (lf 128108608659625) (lf 3211615))) (node (node (node (lf 110512261111943) (lf 13087604776) (lf 110512261111943) (lf 110512261111943)) (lf 97318390276241) (lf 14027448521) (lf 1007715)) (node (node (lf 5838659603) (lf 131955623329876) (lf 5838659603) (lf 5838659603)) (lf 106115288719529) (lf 9076770979996205891734) (lf 16980599003)) (node (lf 55528894275589) (lf 46734412161093) (lf 14832836817) (lf 3309861)) (node (lf 385069) (lf 128107668906181) (lf 1941613) (lf 3219847))))) (node (node (node (node (node (lf 286727) (lf 12080775220) (lf 286727) (lf 286727)) (lf 1342104577880981538) (lf 8560262138234951729288) (lf 68727060930605)) (node (node (lf 756683911430455428) (lf 126455112319016) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030800529) (lf 14027432137) (lf 679987)) (node (node (lf 5838659591) (lf 15772336214) (lf 5838659591) (lf 5838659591)) (lf 1531963) (lf 14564384969) (lf 9372081034554964132026)) (node (lf 95119098552453) (lf 55531042086981) (lf 6913040483) (lf 3309863))) (node (node (node (lf 2483200005) (lf 12215091254) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 5436448837) (lf 62129856897103)) (node (node (lf 113811198713999) (lf 139650057355316) (lf 113811198713999) (lf 113811198713999)) (lf 1482805) (lf 12470404365078758055954) (lf 1728691)) (node (node (lf 172041) (lf 138554572243056) (lf 172041) (lf 172041)) (lf 1423171021246464044) (lf 16846119067) (lf 2089087)) (node (lf 25841275035655) (lf 125908377182341) (lf 130307497435301) (lf 3350935))) (node (node (node (lf 4764803079) (lf 12214255651) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 8707854109071898083468) (lf 9372026984762366017742)) (node (node (lf 14161191059) (lf 15302393956) (lf 14161191059) (lf 14161191059)) (lf 9002857885867424759972) (lf 117112149942421) (lf 16443547861)) (node (lf 8117414155484147122316) (lf 1564735) (lf 14832803997) (lf 2089213)) (node (lf 127005875314855) (lf 12027736550504854511622) (lf 131407277777063) (lf 3342667))) (node (node (node (lf 1122313) (lf 1925155) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 16040714439) (lf 132507192107185)) (node (node (lf 117108525670547) (lf 117661166649416) (lf 117108525670547) (lf 117108525670547)) (lf 105015642742935) (lf 423386199232135190) (lf 17114783927)) (node (lf 1351843) (lf 12953575613) (lf 12913288357382577635406) (lf 3293443)) (node (lf 97318121824421) (lf 40136939708425) (lf 132506789388457) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 13422952520) (lf 1335429) (lf 1335429)) (lf 1433763) (lf 181425459019852) (lf 13429734148748914294828)) (node (node (lf 86321394720901) (lf 139649252048936) (lf 86321394720901) (lf 86321394720901)) (lf 3691421747) (lf 14027432081) (lf 2007267)) (node (node (lf 47832446984211) (lf 126459138850916) (lf 47832446984211) (lf 47832446984211)) (lf 4228341811) (lf 6376104027) (lf 68727731888189)) (node (lf 125905424130181) (lf 11953868503918762827780) (lf 1876069) (lf 3244331))) (node (node (node (lf 10000343173) (lf 14228357204) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 7315497029) (lf 69826438291535)) (node (node (lf 936828446616682632) (lf 116560447045686) (lf 936828446616682632) (lf 936828446616682632)) (lf 33538661720085) (lf 14698602707) (lf 958565)) (node (lf 120407060603027) (lf 106115557187741) (lf 68725718556749) (lf 69826438225983)) (node (lf 56627600613383) (lf 47834058006599) (lf 9003056068993060733092) (lf 3293509))) (node (node (node (lf 2582715319200744800263) (lf 1597475) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 7449600047) (lf 7449747535) (lf 1974385)) (node (node (lf 14161240211) (lf 16913006716) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424645268) (lf 121510330671253) (lf 1040503)) (node (lf 778267) (lf 4228309039) (lf 121510330736797) (lf 2089153)) (node (lf 127005338427527) (lf 127008023060679) (lf 9076870068535266394278) (lf 3342673))) (node (node (node (lf 2751537157) (lf 16912449571) (lf 2751537157) (lf 2751537157)) (lf 1369121227842879528) (lf 16040714383) (lf 1007733)) (node (node (lf 117110136348821) (lf 131954818023496) (lf 117110136348821) (lf 117110136348821)) (lf 9076653869361651925158) (lf 119311441649815) (lf 2056315)) (node (lf 1351717) (lf 12953526449) (lf 17114587351) (lf 3227913)) (node (lf 101716168319113) (lf 40136872591368) (lf 1080992019110461608) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 1925264) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 1925325) (lf 132507057823917)) (node (node (lf 112710479093893) (lf 109963242962996) (lf 112710479093893) (lf 112710479093893)) (lf 3691405331) (lf 132505178546321) (lf 2023651)) (node (node (lf 47832446984199) (lf 139653278580836) (lf 47832446984199) (lf 47832446984199)) (lf 16845873339) (lf 8255168603) (lf 563017031416119356)) (node (lf 125906229436549) (lf 125907840344261) (lf 522476937181675588) (lf 3178801))) (node (node (node (lf 11074117765) (lf 1925276) (lf 11074117765) (lf 11074117765)) (lf 12684992653) (lf 15906513101) (lf 13503584176538181550126)) (node (node (lf 936845489248239752) (lf 15772074038) (lf 936845489248239752) (lf 936845489248239752)) (lf 522446697188851732) (lf 1744981) (lf 8389566549)) (node (lf 119859250954395) (lf 106115557138589) (lf 12839492372788973043788) (lf 572024230268092478)) (node (lf 88858040197222780681601030) (lf 47833655336967) (lf 61029808365639) (lf 3227975))) (node (node (node (lf 13355786375) (lf 14227767331) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 7449862223) (lf 62129722499121)) (node (node (lf 5704425491) (lf 14362894422) (lf 5704425491) (lf 5704425491)) (lf 279253416822489110) (lf 9002984002601856041108) (lf 8523800679)) (node (lf 778255) (lf 106115691405495) (lf 1826911) (lf 1974465)) (node (lf 1384489) (lf 118211393151111) (lf 9076870067985174806694) (lf 3277149))) (node (node (node (lf 9740205152082650513412) (lf 98967321215016) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 132503030849705) (lf 62127843418185) (lf 1007735)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (lf 9076653868811560468630) (lf 9076798002144061571270) (lf 8523833435)) (node (lf 55528894308389) (lf 1728707) (lf 14967087313) (lf 3195173)) (node (lf 8560118005452542083208) (lf 119310502125765) (lf 1958123) (lf 3342703)))) (node (node (node (node (lf 1089541) (lf 1277987) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 1794243) (lf 8855504637150434525356)) (node (node (lf 918828892453707908) (lf 126455917625396) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148170899) (lf 6107603027) (lf 2056403)) (node (node (lf 117657878806662) (lf 139653412798566) (lf 117657878806662) (lf 117657878806662)) (lf 9224227824150620029082) (lf 14832853147) (lf 563013732344234044)) (node (lf 8412526037914533249156) (lf 125907571875973) (lf 522476937181429796) (lf 3178813))) (node (node (node (lf 13221798021) (lf 11274616867) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 13758931085) (lf 140203773452495)) (node (node (lf 3025491222364862709779) (lf 1597632) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 101716973625493) (lf 522468140014780484) (lf 7852433461)) (node (lf 846763051944411276) (lf 103915996946589) (lf 139103053766869) (lf 140204578824415)) (node (lf 100617059377319) (lf 56630687883271) (lf 531485236082262054) (lf 3195211))) (node (node (node (lf 11208417415) (lf 15301640227) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 14966989007) (lf 62129789599792)) (node (node (lf 5704687637) (lf 16107724912) (lf 5704687637) (lf 5704687637)) (lf 531458844581478422) (lf 52232641470535) (lf 7986798647)) (node (lf 303139) (lf 140200551833775) (lf 69825364418639) (lf 3195139)) (node (lf 26391030841380) (lf 8486430125394151096454) (lf 132506789404873) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 109962437656616) (lf 92918464454789) (lf 92918464454789)) (lf 132503030833321) (lf 132505178595529) (lf 1007699)) (node (node (lf 188423) (lf 138552693194836) (lf 188423) (lf 188423)) (lf 106115288703145) (lf 9076798002144061472918) (lf 16980598971)) (node (lf 88253503491431971867082756) (lf 55530505183301) (lf 1810649) (lf 3326245)) (node (lf 368675) (lf 119310502109321) (lf 68727060930661) (lf 1278096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbd2496c3b509c9 0xb3a176c2ed0d36 0xcfc162c2c50d26 0xbc20c8c0eb0322) (w 0x62c16242cf8536 0x1bc439a42f581d6 0x24c636d8353125f 0x4fa499c49d09d1)) (q (w 0x12fa49ac2310466 0x1cd249bc7150cfe 0x139a49cc6790cfe 0x272273c4ed0cf2) (w 0x37c15a409d887e 0x24ee14786bf09db 0x24f6372857509ed 0x24fe2e0868505b9))) (q (q (w 0x16ca4a0c3b509cd 0xb622d6c5ad0d1e 0x6041038351034a 0x1d743b187750f1e) (w 0x1b6c004875b0ec2 0x1a6c35285ce8b67 0x251631287329287 0xb340c681850c3d)) (q (w 0x251e35384c7087a 0x5040a483150271 0x252e34082da9293 0x1a1c274494d8e6a) (w 0x1a44269494f8cf6 0xa3c16d44d389b6 0x13024a8c11509b7 0x1b9427d4953893a)))) (q (q (q (w 0x255e378871892ab 0x256616681ef0591 0x256e370811509d5 0x1a6427f495d893a) (w 0x15b41e484f989f2 0x3c41ce84d689ff 0x25862c385bc92bf 0x231a4b1c7fd0f7d)) (q (w 0x259643d88c10bd2 0xf3c37481c70ba5 0x25a61e784fc92cf 0xada4b5c6f10e61) (w 0x19fc398496d851e 0x13124b8c4e512df 0xe5426844c58d62 0x15bc1e884f892e7))) (q (q (w 0x25de367873292eb 0x8624bcc1850431 0x1acc4b6497b84f6 0x93412482d892fb) (w 0x9361ca84d28493 0xac24bfc5fd0e49 0x1cd2158c2b90cea 0x1f7c3e242b98d9e)) (q (w 0x2606103840f0f26 0xb224c1c1c505e5 0x261e0748985853e 0x115622a845912e1) (w 0x1e5222cc34705e1 0x13523cac2070ed6 0x1b9c17849898952 0x263624e84c29317))))) (q (q (q (q (w 0x166a4c7c2a305e1 0x1b0c26a49918d0a 0x10224cac5511327 0x8624cbc407086a) (w 0x1bac2ea49998456 0xd0c164499b838e 0x267e0df82ec933b 0x166a1aec35d0431)) (q (w 0x5a40fb49a18b0e 0x1ac44c649a382ce 0x269637b8734931b 0x269e34c86a705e5) (w 0x130a4d4c6fd0a51 0x1e4c10349ab8d0e 0x26b631287388f27 0x26be2f181c903f1))) (q (q (w 0x4be259812f0a51 0x26c62c386250b79 0xbca4d9c93909d1 0x5ac42489b58dda) (w 0x1b144ce49b782d2 0x14ac38c499d8536 0x26ee1cd85ae9373 0xad24dec7050d51)) (q (w 0x258c3f749bf8d0e 0x1d824b1c633081e 0x243c789c18ff2 0x16bc11a86209387) (w 0x8d40fd49c58b52 0x8624e3c621045e 0x1f024e4c3330682 0x270620780091382)))) (q (q (q (w 0xaca4bcc9790595 0x1fe43e049cb851e 0x273e33e8598939b 0x16aa4e8c6190b51) (w 0xa3c16c49d38c32 0x275e04a80ae93ab 0x1da24ecc1770b35 0xa7c06847698ed6)) (q (w 0x276e34185968ed7 0xa8435449dd897e 0x2786257870513bf 0x26724c2c0e51309) (w 0x5dc0ef49e381ca 0x279e150821893cb 0x1c524f4c0eb1339 0x1a0c26149eb8de2))) (q (q (w 0x27be37e86a893db 0x27c646383811181 0x27ce45985ff1171 0x8624a8c6e112a1) (w 0xe0425f49f58e06 0x27e62fe871493ef 0x1d863b187610011 0x13023b1c6b70e31)) (q (w 0x23ba4fdc2b70d0e 0x26f24fec8e90bfe 0x1d41f749bd895e 0x225c1c0889c93ff) (w 0x22cc1c088ac9403 0x281621787149407 0x5a40e689e705e1 0x281e06984c493cf)))))) (q (q (q (q (q (w 0x862504c29b058d 0x17fc44541c38386 0x28361a387329417 0xdc24b6c0df12d9) (w 0x270c1034a0f8506 0x28460c98a089387 0xad2509c6810569 0x1e3c1034a158d6e)) (q (w 0x285e34282d88f1f 0x2866260867f0e29 0x286e43f81c71159 0x103a50ec67d0b2d) (w 0xcb410c47c18f82 0xcfc1988218943f 0x288e46588291443 0x17ec350831712f1))) (q (q (w 0x289633f871892f3 0xe041f64a27897e 0x28ae35082cc9453 0x1afc516c9ab056d) (w 0x28c611882c8945f 0x28ce35f80df056d 0xb3251ac0df1049 0x1d44024a37851a)) (q (w 0x28ee30d85aa9473 0xb7a51ec37b0985 0x1cd251fc6db0202 0x1d6c0044a418d02) (w 0xd4c51f475b8eba 0x28fe07b84e68ebb 0x28ca4fac5fb13e9 0x231a521c15f02c6)))) (q (q (q (w 0x29160b781770b5e 0xb5e16f867b05ad 0xb7216fc28f05b9 0x16ba523c4eb0d0e) (w 0xc5c1a24a49874e 0x17fc38a4a4b8472 0x782527c6b5149b 0x24c0594a5182ee)) (q (w 0x2956340871894a7 0x294252bc3a709a5 0xa8c3544a5980ea 0x71c43d4a5b895a) (w 0x12a427d4a5d9152 0xc7418d86a894bf 0x181c19287168637 0x298607b84ea863b))) (q (q (w 0x16aa50fc335143d 0x134a531c5af087a 0x12a426b4a6586f6 0xadc342859894cf) (w 0x29ae12e80aa94d3 0x47a536c07503c5 0x139a537c019002a 0x16f2538c3b50ac6)) (q (w 0x1cc2539c4eb0d06 0x124c2f74a758c4a 0x29de2838403080e 0x29e6006800b023d) (w 0xd1253dc6410431 0x15b427b4a7d8626 0x12bc2b484f694ff 0x2a0e25884fc9503))))) (q (q (q (q (w 0x203a542c6ed0232 0x248c50f4a8780ea 0xcec10c4a898672 0xdec2d84a8b865e) (w 0x2a3e35d84c2951b 0x16fa548c8c713e2 0x1ff43d54a938b0e 0x18403182f28f57)) (q (w 0x2a5e0b782c4952b 0x260254cc4670c99 0x173a54dc62f0c62 0x18945494a9d8b16) (w 0x2a8631285be953f 0x16f2551c5631261 0x17fc38b4aa58cfa 0x2aa61d685d6954f))) (q (q (w 0x17fc2cf4aab8c46 0x242c2b1892a955b 0x2ac60e682ee955f 0x161c559c3b50b81) (w 0x255e3568956956b 0x170255bc6230e61 0x1b3c4974ab9875a 0xbba55ec5631577)) (q (w 0x297a55fc6e706b6 0xc41624a5f8a06 0x34c54b4ac1805e 0x1ab435888fe9587) (w 0xb9c02f81d2958b 0x1b3c4d64ac784b6 0x24241da88ee935b 0x2b2e1da84ea9593)))) (q (q (q (w 0x174a4ccc2551331 0xeb41f84acd80ae 0x2b463698932959f 0x25aa569c5571575) (w 0xcc2d74ad58c4a 0xd8e1b1837095af 0xb1a56cc56315a1 0xfca56dc68f0d4a)) (q (w 0x1ba42eb4add86f6 0x2b86222809e95bf 0x173a3b4c7690011 0x15a427c4ae38dc6) (w 0x2b9e2b784f895cb 0x162c2ec86e90ba5 0x2bae11785b095d3 0xbca576c3471579))) (q (q (w 0xd7c1ae4aef83a2 0x1b240cb82ca86bb 0x2bce12f82ee95e3 0xa6c167825b05e5) (w 0x1a5437f821915eb 0x2ac63758ab095ef 0x102257cc6eb059d 0xd1c55d4afb87a6)) (q (w 0xb2a57fc55715fb 0x15bc4aa4a319462 0x68c1a382ec92ab 0x2c0e312865a9603) (w 0x1aa254bc321152d 0xd741674b05862e 0x2c2624c80b6960f 0x1702585c0370291))))))) (q (q (q (q (q (q (w 0x1b9c5834b0d8b0e 0x2ad636e8ab4960f 0x2c3e1ad86e7059d 0xb2c26b839b0339) (w 0x15402d80ac9623 0x2c562a284d49627 0x2c5e30a83970b51 0x16aa58cc58b0b99)) (q (w 0xeb42014b1b845e 0x103c4e687ac963b 0x17fc30289cd8722 0x23c41c08914963f) (w 0xdc119819c9643 0x27601c809c9647 0x2b1a02dc05b14d5 0x59c5914a6b82d2))) (q (q (w 0x1c1e2fd8706958f 0xf82323c5f70c8d 0x17dc32543e186ea 0x19262fb86488c97) (w 0x16321efc37507bd 0xdd41ee458d86f2 0x12d61bb84b487bb 0xeaa1d4c3730751)) (q (w 0x141c27f43ab86e6 0x74e0b481d289ff 0x19320eac16903a9 0x17d430f464d8bee) (w 0x18862fa86208c3f 0x6620cec1670339 0x59c0cf419982ce 0x6860b381a0833f)))) (q (q (q (w 0x292a0cdc1670335 0xbe45874a4b8e46 0x26660b38998961f 0x6da54cc5f71531) (w 0x5840de41b782c2 0x6e60b081b8837b 0xa620ddc1610375 0x57c0bf429982c6)) (q (w 0x6060af818082ff 0x25d20c1c15f0305 0x1f44d749758a0e 0x25b635f896c935f) (w 0x288a4e9c6c113a5 0x1b1c4dd4a23909a 0x28ee3608a3a9377 0x24b2524c6c71491))) (q (q (w 0x1b5c4a24b238dba 0x276635e89d8964b 0x279a538c10314e1 0x1a344bc49e78dd6) (w 0x271e2fa89c692f3 0x11524a3c5f5128d 0x1b7456544558abe 0x16ce0af85b29597)) (q (w 0x223b3c7670011 0x1d94004475f8ebe 0x1d963c582068013 0x81a3c5c78d040d) (w 0x1e7414c42078f22 0xa663cd82988f1b 0x103a3c8c7bd081d 0x1f0c207479b8f7e))))) (q (q (q (q (w 0x1ef63e2840e8f3b 0x129a207c7c7081d 0x1f8c2c444a78fa2 0x1f0e3f385888f7f) (w 0x16223e2c7e10b11 0x1fec3c045898fca 0x1ece3fd87b28f03 0xa623b2c7fb0ec9)) (q (w 0x1fec3c842998ff6 0x1dde3fe87768f23 0x1e2a3afc7fd0ebd 0x1ff43cd478b8ffa) (w 0x1f163fe87c48f37 0x1de23b7c7f90edd 0x1fe43c247798ff2 0x1eb63fc87ac8f0b))) (q (q (w 0x1e323dbc7f90f6d 0x1fe43df478d8ff2 0x1dee3f9877a8f7f 0x81a004c7f30011) (w 0x1fcc3ce42078fe6 0x1ebe3ef87ae8f3b 0x1f323dcc7df0f71 0x1f7c3ec47c78fbe)) (q (w 0x1d9e3ef87668f9b 0x1dfa3dec7df0f79 0x1e9c3c4477f8f4e 0x1dc63d387708f13) (w 0x723d3c8dd0039 0xddc00e44198832 0xdce1b9801c86ef 0x723e8c84f0039)))) (q (q (q (w 0xde400e437586ea 0x104e209801c86f3 0x7220fc41f0039 0x236400e47d990fa) (w 0x1f86469801c8fbf 0x723f1c8d50039 0x238400e47e5917e 0x1fce471801c8fcf)) (q (w 0x723fcc8df0039 0x22ac00e47fb91ae 0x213e46d801c8ffb 0x7243ec8950039) (w 0x20ac00e480d901a 0x6e00d8422803b 0x108a415c8510845 0x5c21140118022))) (q (q (w 0x108e434882a802f 0x16323d3c8690f4d 0x5743e8458d82da 0xde60b683788fa3) (w 0x16223e1c1650f85 0x5943e2458982ca 0x1efe0b287be8f8b 0x1f7a3ecc8410fb1)) (q (w 0x21543f047df90c2 0x1f8e42c87e28fc3 0x1f9a3f2c84d0fc9 0x21d43f947e790e2) (w 0x1fe643687f88fe7 0x1ff23fdc85d0ff5 0x219442747fd9092 0x2126422887c9057)))))) (q (q (q (q (q (w 0x72401c8031019 0x279c176401d9042 0x213e36b8a9e901b 0x1152428c691128d) (w 0x5dc53444558db2 0x22562fe85b090fb 0xaca455c1770b3d 0xdda45fc1771322)) (q (w 0x135426984ad073a 0x270a469c6c30a8a 0x5d446ac2930522 0x102a46bc2b1056a) (w 0x236624985e50736 0x102a45fc6bd117d 0x236e2f28493073e 0x2a9a46ec6b9154d))) (q (q (w 0x1bac2e948df8d6a 0x682471c1c711c3 0x178c4d781f70456 0xd4c4a849478392) (w 0x28c41a282c8935f 0xad24f3c6a10e06 0xa7c1654a69851e 0xd744c54a9f831a)) (q (w 0x124c2f584089317 0x12941db8760954f 0x1ef2593c4e909ce 0x227a594c5610ab6) (w 0x23ca595c8a30c4a 0xb2a596c9170702 0x1b1414d8b2f8316 0x279e34689e69663)))) (q (q (q (w 0x2cce4d381c506ed 0x2cd635686af1229 0x2cde35786b31139 0xaca59cc1c70b9d) (w 0x1a0459dc1770d7a 0x2c4c17948dd91ba 0x2da589c6ed0236 0xec1634b3d88e6)) (q (w 0x2d063d4838e967f 0xb145a1cac70291 0x166433e8714968b 0x127c4e04b478d6a) (w 0x5bc2cd4b498942 0x12fc0698683058a 0xad25a5c6bb098a 0x1a0450a49ab9356))) (q (q (w 0x6bc4e147638ec6 0x68c0ef49c38352 0x9e410c4a1582de 0x3ec3b042798502) (w 0x2d3e08082da969b 0x161c31281ad0b7d 0x2d4e07287e296a3 0x25325aac1ad1525)) (q (w 0x2d5e1a9894d8202 0x2d660b0815f03bd 0xb6a5adc49f0981 0x2d7e07d8b5d852e) (w 0x13125b0c5910d11 0xbe45044b638056 0x2d9e34382da96cb 0x1dca5b4c6d10b79))))) (q (q (q (q (w 0x6b42e047738012 0x2d425b6c58716d7 0x3bc26a4b518db6 0x24f61e4893c96df) (w 0x1f925b8c54d12e5 0x2dce00880170036 0x2dd603a838107e5 0x1fca5bbc1ab05b9)) (q (w 0x2de64928011002e 0x2dee0478081016d 0x1cd25bec2f905e1 0x166442f4b7f869a) (w 0x2d325c0c15f02ca 0x46c3f94b4d820a 0x2e162ff85969707 0x23dc5c3c6f111bd))) (q (q (w 0x1e7c1934b8991fe 0xc3618687651717 0x1c525c6c7911715 0xeaa186c71f061a) (w 0x13645c7c43f0072 0x2e4636580ef0292 0x1a225c9c50509a9 0x1bd438c4b95852a)) (q (w 0x2e663728742972f 0x257a5cdc0d309ad 0x6a42df495f8d96 0x9143994b9d8c52) (w 0x1e6c3e54b9f8486 0xb3414d83029743 0x1d943cb4ba3858a 0xa42cf4ba584e2)))) (q (q (q (w 0x2ea61a582d8974f 0x2eae37483cf09ed 0x1ec25d4c2951751 0x2eb6014838f0ed2) (w 0x2ebe14d82f90591 0x1f9a51bc16f146d 0xb5a5d8c11b0232 0x1c7a5d9c2430482)) (q (w 0xe1c4ee4bb5843e 0x287438a4bb78c16 0x38a5dcc60b084e 0x12c2e040e38ee6) (w 0x9141208a928ee7 0x2ef62c385989777 0x115c2de4bbf8d5e 0xce419b883a9783))) (q (q (w 0x1b1419c8bae9787 0x1dce0248772978b 0x165a5e3c427071d 0x1d40f04bc98b0e) (w 0x2e9e0bc8ba69797 0xbe436283391411 0x2f3e3cc8270979b 0x2f4621684330b3d)) (q (w 0x1d843eb80d70a6d 0x2e4a29bc7c10f3a 0x1d244664b938952 0x1d4c4944bd38e8a) (w 0x2eb23a9cbd311a2 0x1d344954bd3897a 0x1d4e3a98927119e 0x2f5617c8bc30589)))))))) (q (q (q (q (q (q (q (w 0x17325ebc4330b2d 0x12a426c4bd9879e 0x2c363688b0c97b7 0x1c5a5eec07507e1) (w 0x1c5a5efc60d043e 0xa6c5be4be1943a 0x2f8e01f837296fb 0x2f7e30689cf17bd)) (q (w 0x1f7a5f2c1cd05ed 0x2f9e008801b002e 0x7925dac2211769 0x25a25f4c17900de) (w 0x2a4a5f5c4a90a0a 0x76c16e4bed8da2 0x2fc63768b7c97df 0x78a5f9c0f10fcd))) (q (q (w 0x5bc0f24bf58346 0xce44388a8897ef 0x12a407784d89513 0x2d0e5a18ba297f3) (w 0x2f8a5fdc3470e69 0x155c27c4be382ce 0x232c5b94bfd81ee 0x109c21589dc96e7)) (q (w 0x30063f8863297ff 0x300e40e82891251 0xb72602c6f90e65 0x6c1ba4c078202) (w 0x109c21589369813 0x1ef43f5860e9817 0x303e3fb8632981b 0x30463a18a6b0a01)))) (q (q (q (w 0x173a609c6f30e31 0x2d5260ac63d039a 0x5c3fd4b558daa 0x305e483801b0022) (w 0x2c4260cc69d0e85 0x1b2c14f80e91462 0x46c27e4b1192be 0x100a60dc6ed07a2)) (q (w 0x68c0f04c1d872a 0x308624f84be983f 0x1cde39c86770e6d 0x2eba39cc38507dd) (w 0x308e365833701de 0x2eaa612c1ad03c1 0xf0a613c5050952 0xf3c2044c298f76))) (q (q (w 0xeaa616c5df1857 0x30be26a84d70876 0x472618c00d01d2 0x30ce27d84f700c2) (w 0xeaa61ac01717c5 0x6c5bc4c378022 0x1b7c5b54b79924a 0x5ac0b382c696d7)) (q (w 0x30ee35082ca9873 0x140261ec7b5078d 0x174a61fc0f7075a 0x1a22620c5010d46) (w 0xc8451342d385a6 0x3c400e4c439696 0xf446044c4581de 0x5c3fc4c098792))))) (q (q (q (q (w 0x165a623c9210036 0x3a41ba4c49884e 0x3136254895e9897 0x1022627c3990815) (w 0x3a46224c518902 0x173412f81d2988b 0x17e42c64c538ba6 0x102401984008b1b)) (q (w 0x315e07484d698ab 0xb2262cc3210e3d 0x6b40ef4b3f967e 0x3176029840298b7) (w 0x317e27c80f705ad 0x100a630c0eb0599 0x318e04083990916 0x13e2632c51d0e0d))) (q (q (w 0xdda633c3d10236 0x28841644c698962 0x1a9c1664c6b81de 0xeb42044c6d958e) (w 0x31c63dd83c698df 0x4040b0816305b9 0x31d61d88bc098e7 0x1ad41bf860b0b2d)) (q (w 0x31e63bc817e98ef 0xfcc1f6806b078d 0x31f602683c298f7 0xb725dbc6b5176d) (w 0x1e3c3b38b4d036a 0x112c2de4c7f8f26 0x1fc3f24c81889e 0x1fbc31a4c8380f2)))) (q (q (q (w 0x310e35a8c42990b 0xb605a802d0165 0x13da643c1bf05dd 0x8940bf4c898ae6) (w 0xe3406e84c49917 0x31fe36f8c7e991b 0x18423284f307b9 0x323e064813889e7)) (q (w 0x1cee39d83190e0d 0x672648c0cd0969 0x3dc1764c938736 0x2b5636b8ad4992b) (w 0x196a64bc0590155 0x15142694c998bfe 0x310e1c08c429937 0x2f82577c6eb15dd))) (q (q (w 0xe042ff8be18d6a 0x26e619089b8993b 0xf7a64fc38107dd 0x13ec27e856d00ae) (w 0x2b3602a8acc9943 0x328e27d846507bd 0x329631383b10b79 0x329e01f85a50339)) (q (w 0xe42649c39d1925 0x672654c75b0f52 0x1362655c2cb1462 0x1be439a4cad8956) (w 0x185c0c985aa995f 0x32ce1c08b4a9963 0x27da65ac4730169 0x162c2d549f78d76)))))) (q (q (q (q (q (w 0x32e636c892e996f 0x13f2579c26315e5 0x3943ec4cbb8952 0x32fe36e8932997b) (w 0x752649cc9309a5 0x37c2604cc180be 0x331631587309987 0x2c9c07e81070ed1)) (q (w 0x116a663c7c1081e 0x18ac1d7845588aa 0x29d636b8a7488b7 0x1f02664c6b51709) (w 0x16408f4ccb8ef2 0x333e25484d0999b 0x1342668c16f168d 0x324a669c5090736))) (q (q (w 0x140c4c44c938a12 0x28241ab89989313 0x284619f8a1099ab 0x32ea66bc0eb15e1) (w 0x276c2614cd98236 0x32f60758cbc99b7 0x160a4bbc6f112ed 0x130266ec56d08fa)) (q (w 0x1a2266fc50f0a2a 0xf426a4ce18de2 0xa7c5f14ce389a2 0x339626c82c50592) (w 0x134a673c28f0d11 0x1352674c0ed073a 0x173a675c4fb0d16 0xf2c2e64ced8dd2)))) (q (q (q (w 0x33be371863f0797 0x2522678c4730b05 0x1ba45ec4cf3812e 0x33de0f385ce99eb) (w 0x13f254fc6c9153d 0x8d40cc4cf98dd2 0x25a6374896899f7 0x33f60c682ff0589)) (q (w 0x314a67fc39b09ad 0x15443924d018bb6 0xd1c16d4d038d86 0x1b0c58a4d058202) (w 0x13ec23284fc9a0f 0x34261478b4e88cb 0x342e26a843b09ad 0x343636d83531a11))) (q (q (w 0x343e27b806109f5 0x13e2688c43d0c3d 0x1c342cb4d1387ae 0x34561d485ae8e1b) (w 0xad268bc39b0b51 0x33fa68cc28f0d72 0x1b0c5b84cff8d8e 0x252a5b8c4a90a0a)) (q (w 0x68c16b494b8daa 0x347623f840a9a37 0x160a68fc0951291 0x121c2c14d21891a) (w 0x349631289769a47 0xcdc0a14d2786a6 0x34ae069898c9a53 0x1352696c39b09a5))))) (q (q (q (q (w 0x8ec3104d2f895a 0x34ce2568cfe9a63 0x14a269ac58b0b5d 0x7922b5c56b0e02) (w 0x8e43104d378306 0x34ee2578d0e9a73 0x124469ec095016d 0x17941cd84008923)) (q (w 0x16b269fc3c908fe 0xf7c27b4d4182de 0x333e1cd8cce9a87 0x13ea6a2c34705ed) (w 0x33ec2d44d47895e 0x33ee34886a30b5e 0xbda6a4c4930815 0x92c31a4d4b8dda))) (q (q (w 0x151436184d09a9b 0x35460e382f29a9f 0xb2a6a9c52b0e49 0x6f26aac29b0d92) (w 0x8cc0cc4d578f0a 0xbec0c68d549ab3 0x35764a782dc9ab7 0x13e427d83db18d1)) (q (w 0x2540a04d5f8dd2 0x9643264d618a92 0x25ee139897a9ac7 0x13aa6b2c6eb05dd) (w 0x15c1f04d67893a 0x35a6200840b08ce 0x103a6b5c6e30b99 0x2faa6b6c4330a1e)))) (q (q (q (w 0x1bac4ef4beb8dd2 0xd2c1a8898093bf 0x35c601f81989adf 0x6da6b9c3431051) (w 0x35d62de85c10496 0x1da26bbc58b11c5 0x1daa6bcc0d901c2 0x5a6bdc4ad01d2)) (q (w 0xb6a6bec47d090e 0x35fe08486e1129e 0x311e4908011188d 0x1c5c01387691ad9) (w 0x36061598719056a 0x333a46ac8d50569 0x12bc6444ccf8d8e 0x40c2744c898dca))) (q (q (w 0x361624e86d31b07 0x35da6c3c61d0b61 0x150c4b94d778bba 0x45c5bb818092e7) (w 0x1e4c3c787670ef2 0x362e112871e9b13 0x3636132846f0c95 0x362e1928d8b0565)) (q (w 0x45c16e804d09d5 0xb2406087d09b1f 0x364e1ac8c869b23 0x5940b086dd1565) (w 0x217c2ff8b809567 0x21ac55088629b2b 0x5842f285db1b2f 0x5845e54d9982ca))))))) (q (q (q (q (q (q (w 0x2a844354d9b82be 0x17742f38d969543 0x36644298d9b107e 0x365e367816502c2) (w 0xeb4033837b14ed 0x20fc43185c103c2 0x214c43585eb0bbe 0x2e042cd83810bfe)) (q (w 0x127442d8d9710be 0x57c0b181610d12 0x1bc436786ad02ca 0x1e4425183c294ef) (w 0x218c2df85c10c5e 0x21ac3d485df0f66 0x166c30585ff071e 0x365c344885f1702))) (q (q (w 0x1c001816302c2 0x1b3c356816502be 0x1e53b83e30de2 0x1ece36580f1165d) (w 0x3a457a89790591 0xbec365829b0232 0x46c4c149798dda 0x1ecc4bc87d11307)) (q (w 0x2acc42d86ed0d52 0xbec2f088630b1a 0x126c2ff883f10d6 0x1a2442f8d9b1702) (w 0x1b2c00388531b2e 0x1b3c3788a7710ae 0xa6c0b2815d02c6 0xbe442540078d5a)))) (q (q (q (w 0x25e62828c4c8f67 0x1f4253bcd9b10a5 0x1d3c4254b2f838a 0x3642003c00710e6) (w 0xcdc40f4c4d967e 0x21ba6cbc84b1b23 0x212c0038d998eaa 0x3676072881e800f)) (q (w 0x367e3e880eb103d 0xa6c17981c51b3a 0xbc0fb4d9d85f6 0x33544254da18316) (w 0x7dc0fc82c30582 0xb9c6d087d100a6 0x30417d800710ce 0xbbc02f8d9e8587))) (q (q (w 0xa6c6ce80c10586 0xa1455042c385f6 0x1f4402981f91096 0x58406082eb1b42) (w 0x1b3417d800702ca 0x1bac43186e710e6 0x125c40042eb8586 0x189443582850cda)) (q (w 0x16fc2fe88530c46 0x5940b08b811566 0x634550c85f0d5e 0x1b9c43986cd000e) (w 0x1bac43186ed10b6 0xd644cf4d9d8586 0x5746ce82c7143e 0x1a2c17d829b10ce))))) (q (q (q (q (w 0x4a2161c2eb0586 0xb0c42542eb8206 0x21bc24e8ce08587 0x58c36586c510ae) (w 0x62c0f94ce182ca 0xbbc08c82550fa2 0x260c00381bf15ea 0x367614d86ed05f6)) (q (w 0xb3c17780c9165d 0x61410c8357063e 0xb14345868d0316 0x219c0ae8a1f0592) (w 0x212c16182fb0536 0x218c5508872859f 0x359455f885b0d9a 0xd640df8d9d05de))) (q (q (w 0xb0c6ad884b059e 0xb0e003829b05f6 0xa6c3458d910591 0x158c4d942cf9096) (w 0x1b4c1a3835f10e6 0x2cbe2ab84e89543 0x19b26c8c6d30e86 0x17f42ff886b0926)) (q (w 0x7341298863177e 0x2f141ac886f05de 0x2bcc003815f1096 0x4643e88af110be) (w 0xb3c57a885b0236 0xb0c41f8a770536 0x2a760e68a9c94ef 0x1ab44378bc51095)))) (q (q (q (w 0xa6c6cb82c89b3b 0x21cc24e8d909b2f 0x1a343658ce110ae 0xa6c579825b1b2e) (w 0xb3c57a8d9d01ee 0xbba12dca770da6 0x3dc14d825b1542 0x96e53b82cf15ea)) (q (w 0xbbc167c3591095 0xa6c37581cd14ef 0x3040e58d9e9543 0xa6c53b8af504b6) (w 0x188c666826694ef 0x3045ac85bf04d2 0x96c0b2816105d2 0x20fc55088630da2))) (q (q (w 0xba653b86ed0586 0xb3e17482cf05d9 0x2004202849710d5 0x214c1bd83ad0c4a) (w 0x130c2e085bf00ce 0x1ac424e81e11b36 0x1b440b2815f02c2 0x3c407487d085d3)) (q (w 0xb3c0e582e910ae 0x1b9c376887310b6 0x34c550886314ee 0xb0c41f800704b6) (w 0x1ac44a9425b8f66 0x215c635881e859f 0x1bc46708689093a 0xa6c0b281630d5a)))))) (q (q (q (q (q (w 0x96c43382f90da6 0x1d3c4398d9902ba 0x125e4b784e885d3 0x3132174c2e91095) (w 0x8641ab8b7d0236 0xbe450f8b650326 0x219c0ae86c91096 0x576376825b0536)) (q (w 0xdec24a85070815 0x57442f86af0b36 0x214c40082e910b6 0x5840f080671b36) (w 0x20fc003816502be 0x45416e40078586 0x5c00d87d082bb 0x1b54639425b8022))) (q (q (w 0x28ea003c007108e 0x141467f42c38326 0xc8439242e98952 0x1f462c58bd88f67) (w 0x7ca400c42f07d9 0x10f41d44953830a 0x2a862ab8a7494ef 0x2c425ecc6ad1b29)) (q (w 0x2f644354b11895a 0x31ce24f8688989b 0x166c2cc860b071d 0x1ae40b2815f0006) (w 0xf72001c0071086 0x33fa666c5cf08ce 0xc42f8ce18a12 0x1a2424d88570f56)))) (q (q (q (w 0x58c15b80d302ca 0x210c35c885302be 0x126c67047ab800e 0x153c2a0825a9b23) (w 0x1424269425b90ce 0x1ea43c8844904b6 0x166c305800306f6 0x128c6c8885f1702)) (q (w 0x207c06981650d12 0x57c0b186b9056e 0x215c42980071086 0x1b1c1cd84d88007) (w 0x7e41b482ec84b7 0xfbc1ee806700c2 0x173c1d6837b08ce 0x1b1c2c58d7709b2))) (q (q (w 0x238a433c1c707c6 0x1a3c5668b81999a 0xdec14284d903f2 0x217c5ec859b10d6) (w 0x1ae40b2815f10ce 0x71c1f180071086 0x17842ee8c4c90bf 0x219c2a3885e90cf)) (q (w 0x366c559883f10c6 0x1a2424d84dd0006 0x207c069884b02ca 0x58c35c8857056e) (w 0x217e003884302be 0x1bac4318ab30005 0x151c12d400390be 0x1eac5e7425b8936))))) (q (q (q (q (w 0x80c0ff825b17b2 0x2d646cd8853103e 0x1ae434482b701a6 0x58c0b280071086) (w 0xbf441f815f10ae 0x211a001c84b0006 0x58c0b0800302ba 0x1bc43a788728007)) (q (w 0x16a2001c0031096 0xa84177415d886e 0x210c521800282c3 0x290c4214003800e) (w 0x8ec30f4165800e 0x1ed41e241ff888a 0x57c0b182b68407 0x58e0698a6482bf))) (q (q (w 0x2a72001c0031b31 0xc425425b8dd6 0x162c4b340038da6 0x20fe36a82dc8f57) (w 0x1c42186b302bd 0x211e521885682bf 0x214e00388430aa2 0x12a436185031629)) (q (w 0x134c3638b8e90bf 0x211a431c4d50292 0x210c001885b0a06 0x1b1c26a4007800e) (w 0x1d5c4358bd90a8e 0x215c254800710de 0x207c001885b02ca 0x264a421c15f01a6)))) (q (q (q (w 0x34c40f884310a6 0x59442b84a902be 0x212c003800310b6 0x1e24a8b7a8007) (w 0x333a0afc4451a61 0x142446c41658a0a 0x210e17d8b30903f 0x2842423c6cb17f1)) (q (w 0x1b1c669484b8d92 0x215e2838cdc90a7 0x260a42dc6ed19b1 0x141469f48678dda) (w 0x1eae2ee87aa90d7 0x22aa437c50911a5 0x1bec4f348738d7a 0x234e3658c309157))) (q (q (w 0x2eda46cc0191621 0x2c4a349678a5e 0x260e35f89aa928f 0x27724c9c6b7144d) (w 0x1aec5ff49ab8d76 0x279e3658c6a93bb 0x3392508c6731449 0x1b745394a258d96)) (q (w 0x290e3698d66944f 0x21f2532c6e11b1d 0x1ad45dc487d8d7a 0x2a7635b8c0a94e7) (w 0x3042559c21d17bd 0x157c22d4b118dca 0x2c563708d5c88b7 0x23224bc6d9092d))))))))) (q (q (q (q (q (q (q (q (w 0x1752045c08b0016 0x26c2046c5d10d2e 0x12b446945d18dae 0x234e03e89468bab) (w 0x27724a3c6b314d1 0x10a453949b18852 0x29a62978a9c93bb 0x116a539c6b51565)) (q (w 0x304541445b88ea 0x2a760bb897c9507 0x1bb427e89b71665 0x161c4ec4ab3950a) (w 0x2cc600d8c3493b3 0xad20ffc1ff0291 0x5f415b4b338d66 0x6bc03481e096b3))) (q (q (w 0x2ede0018ca8971f 0x20a25dcc1ad05b9 0x16343544bcf8a96 0x129407e84ea97b3) (w 0x2fe636e83b517bf 0x31fa5ffc6bd056d 0xb7416d81b30612 0xb62605c0030dbe)) (q (w 0x16fa608c3090616 0x9141218a17942e 0xfc2d283aa9863 0xed42de4c359a16) (w 0x4a2635c587189b 0x1d5459a4ca98212 0x2f9e4888be6999f 0x334e37d86e70d51)))) (q (q (q (w 0x336634186710981 0x13a266ec045036d 0xeec4e04ce581fa 0xc65f84e501fa) (w 0xdfc30085969383 0x312a339c6830ce6 0xfdc26a4c4b81e2 0x14021fbcc4b09b2)) (q (w 0x12fa65fc6e5095e 0x1da45db840f0a5a 0xa5c16e4d318006 0x281425f4d3f821e) (w 0x92c31b4d5d8a5e 0x363e10e81829acf 0x22f26c8c1091629 0x13a26cac6cf0daa))) (q (q (w 0x19040464d978d06 0x1b4c36a88b09b33 0x36762ff8bbc9b37 0x4542b183531365) (w 0x273e4e788de9b3f 0x17fc2ce4da18bfe 0x18941a987368b3b 0x175c2fb8a7a9b47)) (q (w 0x6c4014a7b8dc6 0x369640b80170022 0x130426283831691 0x369e00187130c0a) (w 0x14026d4c54b0e49 0x197a6d5c6e50ade 0x33126d6c2410496 0x353a662c67f0cf2))))) (q (q (q (q (w 0x71c55f4d4f8a06 0x37c43e4daf85fa 0x21f425e88729b63 0x36ce0bb85ff168e) (w 0x13e2253c515094d 0x13e228ac05f00c6 0x26026dac05300ae 0x166c2cc842f0c06)) (q (w 0xf3c5404db78006 0x15643984db98dd2 0x158c24b4dbb8dee 0x156c2744dbd8206) (w 0x252c3994dbf8206 0x370e3dd83c49b83 0x1d7c06e83890985 0x1341e287b50f36))) (q (q (w 0x256c0ac82d716be 0x1ac424e8ad10ab6 0x26021c4c0030206 0x371600185590abe) (w 0x42276c29109d9 0x2a6a6e3c48f090a 0xc46b4a9b8006 0x270e00189c291af)) (q (w 0x223adc0030eb5 0xc3af40098006 0x2d260018b488ebf 0x1d823b4c0030ed1) (w 0xc3b347618006 0x1e4e00187928ecf 0x1e3a3cac0030f29 0xc3b2478f8006)))) (q (q (q (w 0x1e2e001878a8ecb 0x2c9a103c003040d 0xc1864b278006 0x26060018980861b) (w 0x2f4a5d2c0031749 0xc29b4bd38006 0x38e00180e28a6f 0x2d325d6c0031759)) (q (w 0xc63f4b4d8006 0x331e0018cc698ff 0x23526b7c0031add 0xc6c048d58006) (w 0x35e60018d789b03 0x1f62001c0031b11 0x19ec5204d8981ce 0x26041bf85969483))) (q (q (w 0x18ac317891a9b93 0x1d9c3c381ba9b97 0x1f462ed87d09b9b 0x17026e7c7670f25) (w 0x1d843f84dd18772 0x44c2744dd38c66 0x71c2ee85ce9bab 0x8ac3364dd78b16)) (q (w 0x1d6c3b6466d846a 0x1d9c3be476d80ee 0x6da6edc1811bb3 0x103a0dbc78f0f0a) (w 0x1a142df4ddd8ed2 0x46427d4ddf85ba 0xada6f0c4b10dda 0xc40f94de382ee)))))) (q (q (q (q (q (w 0x1b4448f4de583f2 0x37c4174de78d9e 0x70e0b481c29bd3 0x37ae3c887d30a61) (w 0xacc15a80271bb5 0x37b60ca85ac9bb7 0x26044bb824b13a9 0xc8c297852d1ade)) (q (w 0x113432c4def864a 0x167a6f8c62b0e62 0xe042618df3855e 0x3fc3b04df58d66) (w 0x37e617d8a089bef 0x1ba40e483db0ba5 0x172430e8dec9bf7 0x37f61d282f31316))) (q (q (w 0x37726ffc35d0e85 0x1bac6a84e0186fa 0x134c01784029aa3 0x3c426c4e03873a) (w 0x68c5544e058d96 0x360e2b18d829553 0x71c2eb4e078db2 0x382e1418da49c13)) (q (w 0x375a706c35b1249 0x176c68b4e0f8dd6 0x345e2fc85f50d8e 0x384640b82891241) (w 0xf72709c547106d 0x1d943d44e1580ae 0x9425e8bc70496 0x21f42cf86610cb6)))) (q (q (q (w 0xc8c5a389e503ca 0x1acc2ff88dd064a 0x1bac59c4e1782ee 0x108420e8e0a9673) (w 0xa246d24e19882e 0x3696210841d082e 0x79270dc5d90b9d 0x7b467b4e1d82ee)) (q (w 0x17320f6c5f90bee 0x329c67bc5cf00c6 0xa7c26b8be303da 0xb14164869b0d4e) (w 0x1b2c2fc85f7041a 0x17e42fb8cf683db 0x388603a8ca89c3f 0xb2435480c70f4d))) (q (q (w 0x388e2fc85fb167e 0x38963e087b70789 0x389e345869b167d 0x2f9a714c1ad03c5) (w 0x40416b4e2b82ee 0x1bc44a24e2d835a 0x38be14d86a8928b 0x17d41cd86c70b51)) (q (w 0x157454d4e318bf2 0x38d60b78a8c9c67 0x17e42fa81e507e6 0x316e62d88b69c6f) (w 0x4a271cca850f4d 0x38f607b8e3b81be 0x68c0d682ef116d 0x1f2c66f879a9c7f))))) (q (q (q (q (w 0x1a0c698847901b2 0x1814226804707d2 0x197c2e185bf0e62 0x24943128b030de2) (w 0x1b4449189210e9e 0x23ec0ef81e302ea 0x1b1c3608e3f1142 0x1a2c34986ab0d92)) (q (w 0x3694444836904d2 0x30a2355c36f1222 0x16fc2e087690c4e 0x1a426186830942) (w 0x30a636886b1131a 0x34c06f82c51141 0xf8c1cd88fb1852 0x248444485b50be2))) (q (q (w 0x8c2d585b106f6 0x17d40ef81e302de 0x38e2614c8890bf2 0x37c4c68c170236) (w 0xfe41fe839f11f6 0x2d9445085f10736 0x107420b820d194e 0x23ea653c37b0842)) (q (w 0x23b44838e31131a 0x34c71f80750dda 0x16ac6b88baf0536 0x17d4106837b194e) (w 0x22dc17685b50bf2 0x329e0d18889035a 0x241c71cc6251b79 0x38fc55f86ed124a)))) (q (q (q (w 0x22dc10681990536 0x39060d18889035a 0x20da721cba108f1 0xec01b8c8f027e) (w 0xbb421082171c82 0x68c44481ad116e 0x17e42fa8ca70b62 0x16d42f84ca79242)) (q (w 0xe6c71d88fa9c83 0x16c45b288a11c82 0x329c0f2816f0b56 0x6b445b82ed01ee) (w 0x9a43558c290346 0x36941b485f90bea 0xdbc1b688891222 0x30a630389808d57))) (q (q (w 0xb5a653c1ad1b21 0x36960d68d9186a6 0x17bc20483ad0ba1 0x23b414484951242) (w 0x16d40338075102e 0x2494355858f1112 0xa6c71f4e418e9e 0x38a445b4e3f8dda)) (q (w 0x78c0bb88a11c7e 0x141c7204e3f83ca 0x3906444807511da 0x22241b482691c7e) (w 0x105c20e8421182e 0xbe44504e3f8d56 0x38a40f288b702ee 0x1aac44482691c82))))))) (q (q (q (q (q (q (w 0x105c20e8421182e 0x17fc7084e3f9c7e 0x20da708c6ab177e 0x5bc1638e41866e) (w 0x2df466082ee9c8b 0xa6c7224cc18536 0x2f34713819c9c8b 0x391470889231512)) (q (w 0x84c1068cc10d16 0x1aac2c785b506d2 0x2d5439782d69513 0x22dc0d68ca70212) (w 0x1d3c49288891512 0x2eb2544c6ab1c7e 0x13a41da82b7094a 0x158c56884e7129e))) (q (q (w 0x68c0d782ed01ee 0x27645df842f03be 0x249436b836904d2 0x5dc35e8e3f0e9e) (w 0x2a2445088890d56 0x2a24450817718b6 0xdbc44486ab04d2 0x2a261a489508d57)) (q (w 0x23ec47685e91c61 0x1aaa568cad11282 0x108420e84171c16 0x2eb63698d9e8d57) (w 0x222262dc3ad0119 0x173c0d181c714da 0x33062fc85f70dd6 0xe06a834b0005)))) (q (q (q (w 0x370a56ec07515b9 0x1d471b4d9f8ed2 0xbdc1d68a3e9b87 0x228251fc6eb0bae) (w 0x38d41f74e0b93ca 0x23b42f9807503ca 0x384644485f90bea 0x5dc47d8b9b056d)) (q (w 0xfe44838be71486 0x38441e785db07f6 0x22843598e191112 0x1a4c353829b01ee) (w 0x359417683ad051a 0x17e42fb82690bae 0x10841b4866b06de 0x24643758417083a))) (q (q (w 0x3ac41b43f98d56 0xb145be80c10f4e 0x176c5f389e51142 0x77c536816f11da) (w 0x68c0f581d11112 0xdb413486eb07f2 0xda4355891906de 0x7ae20b841d0842)) (q (w 0x28641fcc52d1c85 0x198432d8b9b889e 0x38d649185ff12ce 0x38de36586c511f6) (w 0x38d25cdc9b11735 0x10845f38ccf0eaa 0x301a71ac41d082e 0x1e9c1e985d70346))))) (q (q (q (q (w 0x31471a88fb01e2 0x38dc163869b051a 0x5dc45082c501a6 0x1b542fc85f702de) (w 0x105c2108be707c6 0x175a667cccf083a 0x6741e982c70d36 0x83407480f10f4e)) (q (w 0x38fe36585f90bee 0x7b434d83fb0bad 0x17dc3658e3f0592 0x20da0f6c5db0bf2) (w 0x228470b89231a06 0x17d42fd826903da 0x176c5f383e31112 0x7b620e84170842))) (q (q (w 0xf3c25d895b120d 0x14ac2eb8b4b075a 0x20dc0ce8b451c4e 0x228471a80d3058a) (w 0x68c0f688fb12da 0x176c5f38ccf03be 0x17e42fb826907c6 0x2464490836f06da)) (q (w 0x105c20e84210d56 0x83444481eb116e 0xf41d441ed8cd6 0x105c36482c50b62) (w 0x4a21fdc5f90bea 0x228406f8b4b8202 0xdbc1b688fb07f6 0x7ac45b866b0be6)))) (q (q (q (w 0x23b403a81e502de 0xfee444826903da 0xa3c0b881750005 0x241c45089511952) (w 0x1a6c3748925058e 0x38441d685d714f6 0x7940b783fb0d8e 0x1d42c781a3034a)) (q (w 0x7b447685f314da 0x17dc10682691112 0xdb42fc821710d2 0x1aac48c866b06de) (w 0x38640f588b70daa 0x16ac71588a08007 0x173c4a1868b058e 0x78c0f281a302de))) (q (q (w 0x9a470c888900ea 0xdb42fc85f50bee 0x105c20e842106de 0x7ae00186ab1232) (w 0x1cbc4918c991241 0x1a1c16d87550eae 0x38c45f384e709d6 0x24940848a4311f6)) (q (w 0x1bac37183ad116e 0x1b4c13485cf011a 0x7ac4768cf5120e 0x24642fb85f90006) (w 0x105c20e84210d56 0x6741638e0a83db 0x1084106826917ce 0xdbc1b68417083a)))))) (q (q (q (q (q (w 0x2c34d868b0346 0x1aac48c86eb03a6 0xfee44481ed0426 0x6641bd8d2b0591) (w 0x345c2d585a911f6 0x1bac0e9800b07f6 0x84c106868b0d36 0x241c1b7836d0bea)) (q (w 0xc0f588ed19ea 0x1aac48c85f70bf2 0x5bc2d543fb83da 0x228414686931466) (w 0x290c07b8b7d05e2 0x241c2fa8d1711f6 0x17dc2e683ad19ea 0x34c71b466b8bf2))) (q (q (w 0xa2450482c51242 0x5bc0bb88171142 0x19ac5f386af03be 0x68c1fd8e1f03a6) (w 0x84c134888903da 0x23b41b4836f06da 0x1aac48c800303d6 0x7b620b841d0842)) (q (w 0x22dc1b6c109148d 0x17340d181c7075a 0x33d448386d30b9e 0x24921fdc5f70bf2) (w 0x1bac45b86e3175a 0x33d448381ed07f6 0x17e400181eb11da 0xe35589190bee)))) (q (q (q (w 0x24c20f5c7d111d9 0xf8c2f941ed8aae 0x12fa1fdc58f1c2e 0x30c1ba44179692) (w 0x17dc59c466b807a 0x2d9c4ad46ab8bf2 0x12a46a74b398212 0x1b0c2548ce2999f)) (q (w 0xc4654d038a8a 0x34ae4d384fa8007 0x17e42fb86eb1c11 0x382629584be9a9f) (w 0x1d0a705c0df1305 0x38662fb85fb0ade 0x166270fc29b05dd 0xbba715c223044e))) (q (q (w 0xa4c4e14e318d26 0x1b1c2d54e358522 0xd1c07b82f69c6f 0x39163bc878e9c7f) (w 0x391e379852d0e29 0x3926345869b058d 0x3252725c07503c9 0x1e543fb4c95868e)) (q (w 0x393e2848aa69c9b 0x2602728c06307bd 0x5dc5de4e538c52 0x1c5a72ac6b90bfe) (w 0x1d9c3c34e578de2 0x260272dcd751cb3 0x323c0a34e5d8612 0x180c30089809cbf))))) (q (q (q (q (w 0x398e23b86609cc3 0x2b3a732c03b0331 0x1bac44485cd00ea 0x2b3e2fc85f70d56) (w 0x322e2cd8c8b0b2d 0xe0c733cb490981 0xa441594e6986fa 0x2ea65d48ba49cd7)) (q (w 0x232a736c0db071d 0x260a490c9210eae 0x373a737c0df0702 0x15646ee4e7194e6) (w 0x39d63be817e9ce7 0xe0473bc52d1841 0x128c2ac84e49cf3 0x39f63b287e89cf7))) (q (q (w 0x4a25d0cba108f5 0x3a0607e8e7f81ae 0x3a0e0bc838d0b35 0x3a160d783bf1619) (w 0x22da5c9c6c31725 0x228417c8e879262 0x3a2646589211b66 0xfec70b8cc10601)) (q (w 0x2484444864f054e 0x22846118e8687f7 0xdc474488fb07f6 0xc840018abb068e) (w 0x248c37888df106e 0x248444488cb0eaa 0x1d40938b9a87f7 0x33b42854b9b8d5a)))) (q (q (q (w 0x68c1fc83e30be6 0x37ac25b8b9b03c6 0xfec2ab850f0b06 0x196c330847313ba) (w 0x163c32785f90bee 0x17fc38a852b1be2 0x1d5449186ad0de2 0x222449086cf1196)) (q (w 0xf8c2f98ace87f7 0x22dc5e88029071e 0x36cc0bb887310fa 0x1ebc3cf83271262) (w 0xc2432a87930eca 0x163c3278abb0e62 0x1bc42ff871511be 0x232c3aa89230d5a))) (q (q (w 0xfec136826b0d9e 0x160a1c7c9211112 0x12544838acf8a0e 0x37ac5ba88ed157a) (w 0x22da5cdc8170a56 0x1a1445082d91846 0x23ec664887303b2 0x2e6c297842d17a2)) (q (w 0x20dc6f886590e5e 0x17fc38a850f0aae 0x1d5449186ad0de2 0x2e6e49086cf1196) (w 0x19544c0830912ed 0xe3c2878b9b13ba 0x237c1fd826b04da 0x1bc42ff87151be2)))))))) (q (q (q (q (q (q (q (w 0x232c3aa89230d5a 0xe3e44489210d9e 0xfee5f681d91779 0xe3c48c86251606) (w 0x1d5449186ad0bfe 0xe3e44489211196 0x2e6e296834d1301 0x1b1c5f6cdc311d9)) (q (w 0x2e6c38c4cc19a2e 0x18ac31686f10d5a 0x53428c4b9b9242 0xc243898981093e) (w 0x181466088fb1736 0x18b455d86610c0e 0x1b3c37887310c56 0x1d41fc4b9b9242))) (q (q (w 0x14b44c0822303ca 0x24c40de43f98852 0x1e2c7088783009a 0x7940b782230b56) (w 0x1b1c4768a6d00ea 0xc241fc88fb1a2e 0x2e6c32887150e2e 0x2aec398862d0c56)) (q (w 0x1ab432785f90bea 0x232c3aa89230de2 0x244444489210d9e 0x7925cdc919071e) (w 0xdec0b7898d024e 0x33d42d485ab120e 0x17e42fa85f70bb6 0x330447d8bed131b)))) (q (q (q (w 0x260419184ec97db 0x1b2445080df19be 0x18b431588fb17da 0x197c66086070c0a) (w 0x2fb635689210cc2 0x1944660c15912ed 0x248c37886ad0e2e 0x33b649088cb0eaa)) (q (w 0xa409380df1a6d 0x1d946108cdf0eea 0x49c73340299302 0x91c0f1806f00d2) (w 0x196c30387130052 0x1ab4490872f0612 0x23b403a81288053 0x12e4364898d02a6))) (q (q (w 0xc8c2c486891142 0x143c1fc87bd0616 0x25dc31686510e2a 0x1ab45348ced0052) (w 0x24645f6844d0de2 0x232c3aa89231222 0x1a22014c9210d9e 0x1da42c483f9852e)) (q (w 0x137c01387bd081e 0x22dc4838ca90ab2 0x1342eb86eb0dd2 0x5bc2d58e11075a) (w 0x1d423b81a303ca 0x345c36388ed14da 0x2fb4226802911f6 0x17d42fb89191736))))) (q (q (q (q (w 0x1bc4356864f0bf2 0x1b3c46587551246 0xe3c48888891242 0x29d40ac89448053) (w 0x248c3788029131b 0x248436788cb0eaa 0x14b42978e5c8053 0x18ac32987150e2e)) (q (w 0x1ab43678abb0e62 0xd344bb4b9b8de2 0x1c5c28786531302 0x2e6c37886ad12ae) (w 0x22dc3748e2e97db 0x2d3c24d86c9120e 0xc8c34488a1157a 0x1ef44c085890616))) (q (q (w 0x25dc32987150a1e 0x17e42fd8bed02b2 0x246448886f10d5a 0x248c135826d1736) (w 0x248436788cb0eaa 0x2f7437481ea97db 0x17dc2af8451120e 0x33b6297871483d7)) (q (w 0x2e6c0f58bed0c0a 0x1d5449186f10d5a 0x9b413589111196 0x13620f5c9191242) (w 0x241c65480d31c26 0x1a6437586e9116e 0x5bc0f081a30bae 0xfcc1d6837b0b62)))) (q (q (q (w 0x1b1c476807517ba 0x24640f588fb1a2e 0x24442fc85f50bee 0x1d5449186f1131a) (w 0xa41c786cf1196 0x1cc20f5c9211112 0x17d64bb838f82b2 0x1bc401481eb0caa)) (q (w 0x1b3c46587551246 0x37c19340299242 0x26043b28cdf0f3e 0x222603a83f283d7) (w 0x78a4c6c4950b05 0x6ac3b04b9b848e 0x260268bc78f17db 0x2fda69bc6f70df2))) (q (q (w 0x1d3c4654bf780ea 0x38463728e189b87 0xa46e1cdc31249 0x1bcc28787148053) (w 0x385e4a782b69c27 0x38be07e81070ed1 0x397645086cb0d51 0x782733c06f0ec1)) (q (w 0xc8c38b4e8782ea 0x1d544654e898dea 0x18b43c749239246 0x3a3610f89809d17) (w 0x178c176806107b9 0x107435581c71a9e 0x1aae3a78924883b 0xbf420e891915aa)))))) (q (q (q (q (q (w 0x137449089230052 0x19cc476441d9196 0x17742f1879b1222 0x24640dd808d0f06) (w 0x24842fb8a75198a 0x19fc0d1802903ae 0x87c0158c0a91db 0x237c66485990cb6)) (q (w 0x2b442dd89110bfe 0x23b44928a7b1232 0x19fc34184a3094a 0x68c123804d075a) (w 0x2c5427384e9129e 0xd1c20e88b70212 0x17e410b8869041a 0x248449186ad0052))) (q (q (w 0x2aec706420d8da6 0x8344658923083a 0x10746bf88b6883b 0xbf41b8420d841a) (w 0x244446f83211196 0x17dc53a89191bae 0x1bc449080290006 0x1bb41a38e19124a)) (q (w 0x1076491820d120e 0x21a64918abb1b85 0x181c6b7441d883a 0x255c38b852f0a5a) (w 0x103a476c6f10d5a 0x1c543ca849f0c0a 0x37c6f783250982 0xc841b882ff1142)))) (q (q (q (w 0xd1c014800311da 0x1bc436a86ad1242 0x248a476c34b06a2 0x249420e88b71262) (w 0x83448383471c22 0x10761c08cc8841b 0xb6c146828f1cb9 0x17ec2548a5f01ee)) (q (w 0x10722fcc6d50bf2 0x834434441d8b0e 0x10a42198658841b 0x21a61db87608bf7) (w 0x1da568c5631249 0x1e9a58ac7c10ede 0x1e9e3768de11a1e 0x4240238045148d))) (q (q (w 0x302e3c58782948f 0x2b426bfc4290cc1 0x232c483820d0e9e 0x1c542148658920f) (w 0x13bc3d34ad18c0a 0xbd46a78d510d22 0x189419b89191c46 0x24940ac8977106e)) (q (w 0xa6c376874f10ce 0x248c10685571242 0xd8a492c02905fe 0xc10b82131c82) (w 0xe393802905fe 0x2462109c1590419 0x84c4a285f90dd2 0x2494001436391f6))))) (q (q (q (q (w 0x232c35589071196 0xc9419181ea8007 0x375c488896711be 0x2514316862b1232) (w 0xa42fb82130e66 0x1bc400188a1041a 0x248449186ad0d9e 0x5020f5c9070dda)) (q (w 0x20dc2a3808f01da 0x297c3d38c8f102e 0x7ac47d85030952 0x155c21082170dda) (w 0x6020f5c907041a 0x1dd42ff871316c6 0xd4447687651be2 0x1b3c490802903ae))) (q (q (w 0x6ea109c9230de2 0x12431682179816 0x2754399894505b6 0x37c19283230426) (w 0xa40eb893b12da 0x248449186cf0de2 0x7ac45b8363051e 0x241c10685571196)) (q (w 0x248c36780031142 0x1e5c13740039242 0xe0018dc28053 0x295a0f5c6f91649) (w 0x19f42df420d81da 0xd8e3128a750427 0x1086123824f0b7d 0x1d822fbc2270cc1)))) (q (q (q (w 0x5bc4be45f981c2 0x1a408381288d57 0x11c02681e28f4f 0x197a41bc3c5102f) (w 0x1f7a450c457089a 0x79245bc0eb01ca 0xefc27548cb8056 0x3082476ce2f0ed2)) (q (w 0x2f5c25f48fb8a1e 0x144c3444907870e 0x27041dd8bc08a27 0x244624e87610f82) (w 0x24663ce87d70a69 0x38bc66f87db0a69 0x130c21684eb09ca 0x13aa490c49d0982))) (q (q (w 0x205e7178769102e 0x248e358852d1825 0xedc4d8850f0a6d 0x37424e8b7513ee) (w 0x36fc207453788a2 0x103c73c83c4924b 0x37724a2c7690f76 0x291c71281ad1a7e)) (q (w 0x337c2168381071a 0x1ac426084c31952 0x24cc24e895b08a2 0x25124e0c6d30212) (w 0x367c5ba85371362 0x14de06b80dd08a2 0x101252bc3b70711 0xce46b94b258bde))))))) (q (q (q (q (q (q (w 0x79412081bc96c7 0x15245b94bc183c2 0x1d2c4684bd78a7a 0x101456c85ef1817) (w 0xdec548880b092a 0x3086358849d0986 0x2c9624a87571649 0x2c3c6a7cb2d103a)) (q (w 0x2afc6a74d7386f6 0xdec6b9811f00be 0x1d3c45e4d4f85f2 0x2fc1468d4f1ae7) (w 0x127426e8ad9029e 0x19c1d68c210172 0x244407e8e8109d6 0x163c36984c319be))) (q (q (w 0x3a0c74285b51b0a 0x1ac424e8587120e 0x35c6df891095b3 0x3a14741890715b2) (w 0x127436986b10b0e 0x1f4c228879095b3 0x10b466f85351242 0x248624e84c10986)) (q (w 0x1da4610c0690251 0x141e24d4f9c5e 0x38bc6a787b509d6 0x15846e1c40f0f36) (w 0x130c2168cdf0da6 0xe0424e86b10982 0x1ac424e84c3071a 0x383602681e09bdf)))) (q (q (q (w 0x3846083806909d6 0x13ac3c181231781 0x127470885370ebe 0x2e8a70cc0d701ba) (w 0x2e2a711c6c516c6 0x1c74344830b0532 0x145c25f85950b26 0x18dc32c42998a1e)) (q (w 0x1d2c466826b0bfe 0xedc2b188d108f2 0x1da43e487ef09d6 0x1e443cd8e2f102e) (w 0xa644b380dd081e 0x37bc06b8e1902e6 0x1ac4369849d054e 0x34c71188cf0ac2))) (q (q (w 0x2b646f78e1902de 0xa6635886d31b0a 0x20f228bcbd51175 0xb1419b871d8e9e) (w 0x5bc6b98bd585f2 0x37bc70c80d30ac6 0x2b6414c86b10da6 0x241c49242999b0a)) (q (w 0x1ac456cc58711da 0x24cc24e895b08a2 0x35c06e86d30212 0x295c29b4def9382) (w 0x11444e086b11bde 0x424499849d12b6 0x2c5214cc2990da6 0x3f474084eb08a2))))) (q (q (q (q (w 0x2d1465e80431222 0xbe42c786d3066e 0x14ac66f887b10f2 0xe341c084c1085a) (w 0x3614358849d0986 0x13aa29bc5870532 0x40c3cd80430406 0x14dc5a28561197a)) (q (w 0x10b41c08823066e 0x13042618cdf0a56 0x163c24e86d30d62 0xa6443d887905f2) (w 0x282c5a342039b0a 0x5bc5a2852b0eae 0x22342c78337058a 0x80c0698bc51046))) (q (q (w 0xa6443d887905f2 0xe345238b148407 0x32a466f842d0702 0x114435884c10986) (w 0x424499849d12b6 0x114456c45378da6 0x424499849d12b6 0x114452b89449223)) (q (w 0x1d54446849d12b6 0x1ac406e80d71222 0x1b4c08489330a6e 0x80c3aa888d12ce) (w 0x36ea101c29910f6 0x113420742998da6 0x3f47178bb717ba 0x1bc4e640fd89c6)))) (q (q (q (w 0x13ac094845100ea 0x130c66f842d0206 0x127436986b10982 0x3842488cd850406) (w 0x1dfc40b87691b1e 0x25163a388d0902f 0x103c29789c1919e 0xa9c06e80d7102e)) (q (w 0x143c2b186d3093a 0x40c6c284eb08a2 0x1b4c24e82031222 0x88c10f81e49417) (w 0x357438f86f5064e 0x38446c7883695b3 0x1e8c3ad877b077e 0x1dee40b87bb0f3e))) (q (q (w 0x127425f842f15b1 0x87c330479f8d62 0x179437a8327119a 0x12542028d5d0e3e) (w 0x27043cf80671016 0x109c21788c10ef6 0xeb4463840f06fa 0xdec153881709d6)) (q (w 0x1b4c6df86b1097e 0x80c5058563093a 0x114448880d701ba 0x1274369810309d6) (w 0x1d5448a44059b0a 0x299451b8e108f3f 0x22ec3a488bc906f 0x18d413681de9383)))))) (q (q (q (q (q (w 0x1e4c16685bf02de 0xd3c1a4828d0d0a 0x1d9c0d68e2d05ba 0x2ebc4e088370712) (w 0x14bc5e1879f0d92 0xa9c40b87f7081e 0x20de24e86d31b7e 0x22243b084290f81)) (q (w 0x34c25e8837076e 0x36fc27580d701ba 0x270241bc49d0da6 0x2f0c3cf86c9175e) (w 0x282e3a789169383 0x28de0f08d8f03c5 0x19841358bb50619 0x20f43a6883895b3))) (q (q (w 0xcdc5d78d728e9b 0x282c3648ad90e9a 0x1d3635882a71382 0x1e7c0b786c90599) (w 0x9b45e183290452 0x1e4c2df863515b2 0xd3c1a4828d0d0a 0x6b4716876705ba)) (q (w 0x10c43a68389077e 0xe443bd8427085e 0x205c3fb87b109d6 0x127425f86d3054e) (w 0xdf420742298d62 0x36fc41b84bf0452 0x13ac22880d30ac6 0x37406b86b1102e)))) (q (q (q (w 0x1014369849d054e 0x80c6c289110206 0x941f389cc8453 0x337c275812908a2) (w 0x1304261842d1266 0xf9e0818329893a 0x101610186d30d62 0x223c2c586e31a01)) (q (w 0x10c1df8559110e 0x221443f8bb7139a 0x21ea217c451075a 0x1da449244318452) (w 0x35c06e842f076e 0x24cc24e84eb08a2 0xcdc5d786d30206 0x80c44286c901a6))) (q (q (w 0x8a420288230862 0x1da44768a56885f 0x10bc25f850f081e 0x114406b80dd0d62) (w 0x40c499849d09d6 0xcdc5d788790da6 0x1b2420280d31046 0x8a42188203110a)) (q (w 0xb6c3408d5c885f 0x127436986b102b2 0x40c4998755111a 0xcdc5d788790da6) (w 0x80c44286c901a6 0x8a420288230862 0x1c4c1584203885e 0x10166d881770453))))) (q (q (q (q (w 0xbcc37586e7123d 0xcac10387a2885f 0x1ac43698920840f 0x337c3d380fc8863) (w 0x127426084c3085a 0x101444940fd8652 0x10c424e86b10982 0x2292218c2031b0a)) (q (w 0x9ac450474d8eaa 0x1e4c3f6840f0c22 0xa447158d4f0ece 0x164451982b10526) (w 0x1e9c3a68db102ee 0x1304261842d19be 0x1ac436980fd093a 0x201c2da8b248b23))) (q (q (w 0xeb422880671b86 0x280408184eb0252 0xe042188591080a 0xdec21680fd0b1e) (w 0x1ac426084c319be 0x3614101849d0da6 0x10163a788a681fb 0x361406f88930ac6)) (q (w 0x4a207ec20301fa 0x374037843182a6 0x21ec07ecd8501fa 0x1de02380768b23) (w 0x1dc471784eb0252 0x10b4369855f081e 0xe041c68cdf0982 0x1ac424e80df0986)))) (q (q (q (w 0x1dc63a7888e8c23 0x3f410188770c22 0x1b4c1f385911b0a 0x1ac407e887701be) (w 0x124c20040fd8406 0x1e4a1f3c5df0407 0x355c3c74591852a 0x1dee01288ca8c23)) (q (w 0xd8e1b18b011359 0x174a3d1c00315ed 0x5a410c481783a2 0xbc4179835706b2) (w 0x9c0f248378006 0x2e841f940218042 0x24463c18bc09197 0x1962492c6c9175d))) (q (q (w 0x2dfa499c44b08a6 0x8840f249c18df2 0x295e1a58cae9417 0x5dc14781710b65) (w 0x1be418487348b67 0x78c125865c95b3 0x1ef42c4465d84d6 0x2c062c4868895ef)) (q (w 0xd7258ac6e705ed 0x2c96001835b109a 0x2dfe136826b0f1d 0x2ed6297852d0f81) (w 0xc125e2cb251629 0xc8c7354caf86b6 0x103c3c481bc9a03 0x9426a7c3af076a)))))))))) (q (q (q (q (w 0x10b45db42498492 0x25f2128c4c10986 0x1c526abc0e102ea 0x11c7064d8f8d02) (w 0x24642198d7e9b63 0x356601b8d589aff 0x143c6bf4dbb8b62 0x1d544684d7f9142)) (q (w 0x18e470d4dc38e8e 0xfba6f7c6e30b16 0x2c02706c3b700da 0x2d72394c7290c4a) (w 0x186c0cc410f821e 0x86600182189603 0x2882406c0031019 0xc4e24a218006))) (q (q (w 0x287e0018a1e938b 0x2662545c0031515 0xc1ae49998006 0x272600189c886bb) (w 0x262a583c003160d 0xc008498b8006 0x9e600182788023 0x6a00bc003002d)) (q (w 0xc61b401b8006 0x279e00189e696bb 0x3352604c0031811 0xc4bd4c378006) (w 0x33560018d7c92f7 0x2cc26bec0031b8d 0xc6ff4b318006 0x70e00181c29b8f)))) (q (w 0x60a001c0031bf9 0x75c07e4dfd844a 0x21b46f788649bff 0x37be0b4886110ea) (w 0x70cc2270c1d 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2843679889047808211698101058758707972486119557),(3,905320292661993605),(4,220453289377796),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(16,26391030702085),(20,1747423596542001192),(22,936845489248256133),(45,13825794191),(59,9740205169127161143300),(69,109962438246537),(70,1071984270166769830),(78,108313439240333),(113,3099287203109908037636),(126,11275001941),(135,531472588946726931),(151,9224371956933029240979),(174,73753035317191154398240964),(175,138554573168781),(176,9076653871010986516646),(177,990910679572062229),(178,1031445275377049801),(191,10773132750418941878276),(192,10773348923201055662084),(193,10773348927599370608644),(200,828761848849604741),(204,810742502202318980),(205,1026919682631073957),(206,1026915284316102788),(207,1026919682362613892),(208,1026919682631049348),(219,17531416839961858464342022),(220,10847144912193109426215),(221,10847144907794660253702),(222,10847144912193109417990),(225,1040433780048076967),(233,819750800968704134),(234,1035923583082487942),(245,572019281995743291),(246,122604070346807),(255,72544293960510362747117716),(257,8892375597402300137668),(259,558479892791279660),(262,8449599696438547423365),(265,554007632735428646),(267,30829748429675369062522886),(268,102266259734690),(276,4612176961917619044372),(292,292187097019033137788999819302),(294,8117540287063462060180),(296,2353007127724150102341988797956100),(301,8781695141208258961583),(316,869296994543485073),(332,69826371084375),(344,32988905898004),(348,69827176415294),(353,9335097462319832539309),(354,846777897163456660),(359,50583374045204),(361,302093037177397441584343474199),(363,34088551759894),(367,531454996156563478),(372,1031442526463664276),(373,5838635016),(374,855785096552431766),(378,6936804533563372576901),(390,37783211994021603106471980),(397,9076897086833086128283),(398,4612235521361185251373),(404,35667591773664458467098644),(430,1148522920622260386),(433,455617248347862554591932244062),(438,531472589483597862),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(452,35667075206282499462856759),(455,572024230805094463),(468,954875284611965060),(469,1026932878649892996),(485,74357719601440902302261449),(494,963883583378350214),(495,1035941177416278150),(496,1035945575865442438),(499,8892371093802672767172),(507,4949452701291341583086985149694086),(508,36876591452319023630835731),(509,35062907538965853551075369),(514,106114952708148),(519,224306412503116),(521,923326993851793540),(523,287229897544357175335179042820),(524,932334193106534532),(526,4612194981816908292169),(527,986377388634980484),(528,531481387455733807),(529,119860593524899),(535,55617340012335922936791142),(536,6375505928),(554,38387453479846891496267846),(556,9076626847213796114495),(557,572019280922140745),(562,9076770979996205965462),(584,8892253978219175354504),(587,572017632124526614),(595,14757823148216879308818),(602,981902380739747986),(610,50583239688212),(617,990910679573102740),(621,531458844581601302),(627,51682885550102),(630,522464290046173237),(633,122608969900183),(636,999917878962077846),(639,118211393167510),(649,35667591764660558150385714),(650,999917878961823879),(651,76169447894175792334078006),(667,3726634162789846155284),(693,1148538865957093530),(708,222108194734179),(710,15436906723),(712,1819484489450373164),(718,37783212016544552132837412),(726,1062977070777794724),(729,2576009637333004807194080471728132),(744,572019281996062790),(746,8412688192242479177875),(762,572025880341037166),(763,508950742452011053),(764,14647097629632178044934),(765,62129789706317),(776,30829748465705265861550086),(783,1080994217999302828),(784,1135039063399170220),(803,1144046262788341966),(804,1144046262788341934),(805,1080995317645164718),(806,1144046262788145326),(814,4169450593401734242312),(821,7342691439533838475398),(822,8892402627796626940069),(825,508962288800735305),(853,90713400713236),(899,1144052860663316666),(902,37783470284472382948671549),(910,12953288830),(916,67128589945346827633368782166284714034),(923,69826371108926),(924,454903699236519941),(925,138555311210687),(934,106114952691764),(937,8456732784),(941,213856219611140),(942,8523276326),(943,216055242866692),(944,218254266122244),(945,4612100396326377136148),(946,213858904293420),(947,222652312633348),(948,224851335888900),(949,7748447747163028619411),(950,2656511300495478931460),(951,3252489),(952,106114147401768),(953,531481387455406087),(955,3219749),(956,3252517),(957,37936372719621),(959,3350821),(960,3186983),(962,3252519),(964,3350823),(965,216057927548972),(966,14646976032994075500562),(967,217707194990636),(968,213861052039244),(969,222105241501740),(970,224854020571180),(973,216060075294796),(974,220458121805900),(975,125357278593124),(977,626473526762809314453939830934),(979,47831507435527),(981,8523427204579471057065),(982,3252549),(983,3318085),(985,9335178535360133824573),(987,3252551),(988,3318087),(990,222657145061452),(991,218259904036963),(992,217709342736460),(993,224307217989731),(994,216060880781411),(995,3318097),(998,3318109),(1000,9076870067985376272585),(1004,756685010740740136),(1007,1026900988382969956),(1008,900800198816596040),(1009,954843394345042004),(1010,105562915258500),(1011,1134987379439861884),(1017,1143994578694602878),(1020,1080944183911415920),(1021,963850593599782998),(1022,819735405523927094),(1024,490936345016475718),(1025,80274013601924),(1030,8523251547150365327510),(1035,74357498236005667501957255),(1039,1085493418573504648),(1045,1035908187637710950),(1051,74356059178275094828253334),(1055,30239925518358),(1057,9334876759545986842757),(1059,8117535783463230546077),(1060,810728206269186100),(1061,8449437548707872874653),(1063,572019281996062758),(1064,594282855571058041966338416809),(1065,1031445275242807497),(1067,120960709157065),(1069,7969961830873688367239),(1071,139102651064468),(1073,544758907139085352216846114964),(1075,7932928714643804070023),(1076,14647106647829904506884),(1077,8892362086054467592393),(1079,9335011878529454473350),(1081,486444289657053225),(1086,486444288650321940),(1092,43985364615209),(1098,9003042556542897651821),(1104,62128782958640),(1109,77078282130749907755303060),(1115,8412530535465772695652),(1119,454900949786730537),(1125,33853243714465441887322120),(1129,69823878703367138647023751),(1130,287220224957064504800886964228),(1131,287220224957064504802296365062),(1132,65289853477490068022427795),(1133,8892362086603417518213),(1134,4612194980714644938793),(1135,563017031214735420),(1136,8560329705973257527462),(1137,8560329705973257527465),(1142,123617018951115824445931524),(1149,522469789684899908),(1155,4280099542544755081293),(1160,118478493701241618152095750),(1164,558497487125069900),(1168,307044797334525454635313037316),(1169,68725584339004),(1170,8449478083853432561812),(1174,4353895523839958990921),(1175,572025880072405054),(1176,69827377741879),(1177,62129655373895),(1178,779213455781740692),(1179,4612208495363965493316),(1180,69825297276990),(1181,46733271162933),(1182,9408812373322977894601),(1183,4353895510643671613462),(1184,463922444504735766),(1185,1071984270166614182),(1186,16980115582),(1187,32989040254996),(1188,8117549263472565567628),(1189,67624126308374),(1190,572022030170832951),(1191,51682885394454),(1192,47832917008437),(1193,70124486754715918436475046),(1194,1148536666665402518),(1195,69827377725500),(1196,73751411787513494880026761),(1197,47834259308599),(1198,47834460635191),(1199,7969952822025367494789),(1200,531485236082286662),(1201,33854018585810625662386222),(1202,1049444273005068328),(1203,68726255427661),(1204,8523368657784919367830),(1205,572025880072536158),(1206,46732935602212),(1207,572022031244836947),(1208,4686004479957704302662),(1209,9002984002601856114889),(1210,1148536115969572999),(1211,69827377872958),(1212,968391031363379333),(1213,869296994543542434),(1214,30240126828564),(1215,9335178535359059820653),(1216,3320765255823988736044),(1217,382843355748802580),(1218,9002857885867424587923),(1219,9002970478057333629075),(1220,1098999269787607188),(1221,77075810226508334890238102),(1222,999920078052466833),(1223,9076653869361651695763),(1224,522473086676000804),(1225,563000536661000252),(1226,9335025395928627650708),(1227,8560262140434176327816),(1228,105015844151461),(1229,8781695141206178586793),(1230,9334881264245931221140),(1231,7010591510958125162646),(1232,522474188402360356),(1233,1044936279962443912),(1234,572022030171070526),(1235,950360688727212182),(1236,9335052421375286984858),(1237,486444291267928132),(1238,572019281996005438),(1239,69824827285557),(1240,55531042119757),(1241,4686004471161141313558),(1242,7932928714643804045462),(1243,968375085894385718),(1244,995399429887311988),(1245,8560320698775009566884),(1246,74357940935341591244529842),(1247,522463190534496276),(1248,69826907979835),(1249,31131979875570177766735876),(1250,623995533130310267332200071364),(1251,623994324093810174514053849224),(1252,1139514621721690274),(1253,522450545815232548),(1254,30226466255621554296102916),(1255,37783212016548400624795684),(1256,76473561146694288360972484),(1257,9335097462319832735908),(1258,531458844581601318),(1259,7674768858908179153032),(1260,463926291520200745),(1261,522476937181552708),(1262,68726255394893),(1263,75566866777478066511241399),(1264,74357940935341591244529847),(1265,9334881264245931221139),(1266,454892702644117542),(1267,64382089111547529435299997),(1268,9334881264245931221125),(1269,572025879938302044),(1270,522471988305362964),(1271,76473634987712128990462130),(1272,1026930679088848965),(1273,8855464076159572877366),(1274,1148555905367113890),(1275,454914145604223049),(1276,1067421839351775324),(1277,4280059002999135305748),(1278,8855464086055177527368),(1279,40136872591401),(1280,8412616116498780954676),(1281,8412616117598292582454),(1282,4612235521359776161861),(1283,81919790981188),(1284,9002857885867559002276),(1285,490917101146767368),(1286,860257356004376686),(1287,7121298999747529744529),(1288,68725651431484),(1289,554006529867948052),(1290,91820294275113),(1291,4353927053983474966566),(1292,4612208495363965493268),(1293,8523296573793340145704),(1294,554006533089566788),(1295,869298644079460514),(1296,851279847053607069),(1297,105565801324718),(1298,544758000333941088814342766726),(1299,495452589698629654),(1300,454910296977907782),(1301,9261364506677514371220),(1302,4280027468455894876180),(1303,382843355278901268),(1304,9002839869819446468756),(1305,46732801359908),(1306,98966516178965),(1307,88255274414892394825711620),(1308,92368641007625),(1309,9335097462319832473764),(1310,887272903971323924),(1311,4827785482278566801817606686490711),(1312,69825297104947),(1313,47834460635158),(1314,604184865207614355043260899365),(1315,531472588476588039),(1316,8560320698775009263749),(1317,1130533811484336284),(1318,4612235521361185644636),(1319,563017031214735452),(1320,454892702174330888),(1321,7674638263315883761806),(1322,563013731270230067),(1323,572022030170808375),(1324,454903698095939622),(1325,75566940623001156706558099),(1326,1040437078246473768),(1327,1108007568553975958),(1328,680108420758126662),(1329,9003056068993060806820),(1330,391858251249369095),(1331,9002984003701568995476),(1332,68725181653069),(1333,105014636109975),(1334,40135395975206),(1335,14362632343),(1336,69825901289545),(1337,68726255132717),(1338,572024230469492830),(1339,1067469673342738564),(1340,14362534021),(1341,631419243840446821342454792354),(1342,9298023809294114586780),(1343,9076770979996205965510),(1344,1108005919353659590),(1345,9076770979995400183955),(1346,972895730301067411),(1347,109960826789897),(1348,47832715681845),(1349,869298643609600157),(1350,9003074083391569952837),(1351,454910297112084500),(1352,8412616123095850827796),(1353,531485236082286630),(1354,9076694401758298259591),(1355,828761847171096613),(1356,1144046262788087982),(1357,38387490413869084560539692),(1358,454893802491289620),(1359,8449437547607555735699),(1360,1004372544080191591),(1361,69827377684535),(1362,554007632735428678),(1363,8892303531561723437192),(1364,9076870067985173766183),(1365,9076838540034976899143),(1366,4612208498113348403236),(1367,1144052858179518559),(1368,8523251547150365376687),(1369,4381532848454270822085732772905014),(1370,463926292795432998),(1371,1076430138118160478),(1372,896281203945783334),(1373,69827377741886),(1374,69827377684542),(1375,9408708773487305965734),(1376,846777897163235461),(1377,846777897162416149),(1378,16913170549),(1379,125355601207437),(1380,8855401035659521876039),(1381,463918595878494230),(1382,9076843046387410083975),(1383,999920077985415369),(1384,4612235521361185718349),(1385,122604070346814),(1386,572025879736934494),(1387,73753035317191151377784965),(1388,572022030170824763),(1389,1022420481855627428),(1390,108307264643113),(1391,8781690634858913120422),(1392,1067447680156934276),(1393,9408911461862038323366),(1394,986407080079966358),(1395,1148536666665304214),(1396,8892371100950437871782),(1397,73752924623199418436657316),(1398,105011884302423),(1399,8523224525002509566087),(1400,8449437547608159715461),(1401,9076874545743393079471),(1402,9076626847213997645974),(1403,3763586205431351590988),(1404,8523251547150365401238),(1405,70126220906302428157116551),(1406,105011884302430),(1407,122608365330557),(1408,76473302878739515617616004),(1409,572019282331623472),(1410,74357940935336641697374386),(1411,77075810226509984157679766),(1412,1085464276951466120),(1413,8117414159882394960005),(1414,56631627399206),(1415,1148524020133961878),(1416,5172633490890096238072543470485671),(1417,532369834232725859626782916743),(1418,9408695262138332397718),(1419,73753367372096930460573897),(1420,9076870068535266418886),(1421,73753035317191152250495140),(1422,7969930299079092404295),(1423,309519165997544756919897989124),(1424,9298185943824139460677),(1425,463922444504809545),(1426,140200551833772),(1427,119990241451739539671531524),(1428,222657480679500),(1429,8855473082259450224692),(1430,9371972920119111884869),(1431,1004367593928802326),(1432,981897982156251301),(1433,32988906012692),(1434,16913301621),(1435,15302295669),(1436,531472589483655223),(1437,454896551270432809),(1438,792713258406576209),(1439,9002857885867424759941),(1440,14315051745353585434628),(1441,4949472510446926192153639414636692),(1442,564567155771016743521914953876),(1443,563009333827960868),(1444,3136320334185749331972),(1445,3691151368),(1446,218256749289476),(1447,64875347238962),(1448,4685981958111746252841),(1449,64079746868077093224218708),(1450,495452590638030889),(1451,69826907979831),(1452,4280099517803394138117),(1453,522468140417458196),(1454,8412697195593711812805),(1455,64875347238931),(1456,302093037177446991626880196658),(1457,16980091061),(1458,9002880406064719110308),(1459,531470389923471382),(1460,60480052543558),(1461,463924642386993193),(1462,4353895527687108616233),(1463,73752592536779443454517405),(1464,1139528917520589001),(1465,119860593524928),(1466,454910296977907753),(1467,4353679326865501896711),(1468,1144034165945630846),(1469,7674750854955835465861),(1470,9076667383459068944534),(1471,1783487578738401321),(1472,40878466961410820634091620507504132230),(1473,76774722469722402436710526),(1474,4612208498113348649028),(1475,572025879736918076),(1476,76170739305852197136924732),(1477,1747430194417139756),(1478,27203708975711765798486060),(1479,56627600588807),(1480,564567156693471051244407005341),(1481,9335043411426850447508),(1482,36876591452319023630868535),(1483,563013731270230075),(1484,9408965508355497582782),(1485,283753167957860360),(1486,4353940564784772931625),(1487,572024230804594735),(1488,504452641725202508),(1489,73751559392992931148497044),(1490,504435047391412268),(1491,4280131069388460826629),(1492,314472437422483618816598573094),(1493,8523395679932775022793),(1494,8523538487),(1495,9002880406064719110292),(1496,9298127387684947132540),(1497,30239858483222),(1498,1783494178157273166),(1499,30225949719762040749342724),(1500,4353895502396998885398),(1501,531481387656945711),(1502,522476937315917860),(1503,59380540940324),(1504,88859811120683203371794438),(1505,106115557138556),(1506,9408663734191759081622),(1507,11953868506667541897220),(1508,522476937315917892),(1509,40134926188580),(1510,1139516820879220900),(1511,16980353216),(1512,522473088353935396),(1513,28110329535436439895031814),(1514,7121267470700505104510),(1515,121509860868253),(1516,75566940623003356736667826),(1517,9003002018100078477460),(1518,43985364631593),(1519,64877025083411),(1520,563009333827764284),(1521,108312969494662),(1522,74357461157846294518423702),(1523,1026940575633997924),(1524,55528558764037),(1525,1040449725718405270),(1526,14646962515047495122948),(1527,35665341045682192544612361),(1528,7932969250889076744342),(1529,76170185763930494244798588),(1530,91812442480648),(1531,90714608631849),(1532,56630687899667),(1533,860257356004376670),(1534,972895730300346391),(1535,454892702778294292),(1536,14610325770565971460142),(1537,1144020420103487600),(1538,572022031244574779),(1539,64874877435942),(1540,65894390187793823386845316),(1541,16174809214),(1542,33853944789827131569438764),(1543,15053047628335000698926),(1544,531458295094239270),(1545,563013731270484028),(1546,74357830281905344559374511),(1547,981902380337037398),(1548,9408947493957323702462),(1549,7969961829224622252167),(1550,65289853509026811628535944),(1551,91811972677640),(1552,22541464928263),(1553,959372835784401053),(1554,463901000940683272),(1555,1040453574143418569),(1556,309519165997544756920166334510),(1557,70126220906306276918108296),(1558,72846304000439192561197192),(1559,604183655912936430039030988932),(1560,4353895502396931825702),(1561,74357129233564152391712914),(1562,4949484888639168088682494141178004),(1563,604173076889564994062798725297),(1564,1098981675520925859),(1565,9261364504478491115668),(1566,14462706768234515324934),(1567,9076798001593969074199),(1568,609136625549340423124380074134),(1569,55617265986633109827395657),(1570,117110136283270),(1571,1080983771162443888),(1572,4280131069392286523469),(1573,7859209291242790887558),(1574,4353927053985891147849),(1575,70125667467949770584162437),(1576,70125667463443971732283528),(1577,609136625549358428175966994566),(1578,8560262142083443769477),(1579,73752444949314404689027219),(1580,851249056835272796),(1581,1071984270166507591),(1582,65289669010057028514799751),(1583,67103352950434537419497510),(1584,73751411787513494544556165),(1585,7969916788280344584325),(1586,1144052860663341242),(1587,8191327264457543311495),(1588,968389929234120836),(1589,4353927053986092474441),(1590,604183655728356383366185123981),(1591,8560262142083443261511),(1592,15053002578593220976646),(1593,36876591452319024235061298),(1594,4353895526039519092809),(1595,563005485335814217),(1596,14646949005897947717636),(1597,98531217821736868141146180),(1598,12027664488512367419431),(1599,255033179546539802133392408580),(1600,531481387455881295),(1601,864784046986764425),(1602,14462814868921438027822),(1603,74355948497810652570968233),(1604,1148538315999994054),(1605,722992045518114597826852093956),(1606,55531511914501),(1607,119859250946199),(1608,981902380739747991),(1609,66498779297098099254927508),(1610,828762947890700311),(1611,113261375840399),(1612,563012083211083824),(1613,1139529467276329108),(1614,4612194980716322824252),(1615,454910296508121096),(1616,609136020532996765652469596297),(1617,4990042280206309504225034221305990),(1618,4353940564784773193801),(1619,463922444504588329),(1620,47832446959624),(1621,604183654732200676539210301572),(1622,9003002020299101733012),(1623,9408699766837807055016),(1624,73753367372096930460377261),(1625,56826302738913760392159305),(1626,792713258540793937),(1627,9003074085041173471396),(1628,572025878461734974),(1629,9076770979996407218326),(1630,6678478045741919027240),(1631,9408839397120100843670),(1632,69827377872991),(1633,522468140014780469),(1634,572019281391935567),(1635,292182262348916477983153790980),(1636,563012082607079492),(1637,161084493905996),(1638,4990047236500344315685013342699654),(1639,139102651064516),(1640,743162665241452636),(1641,77078356151936474907336882),(1642,119860794826887),(1643,8449437547608159789189),(1644,54432000286740),(1645,4280131069391414001684),(1646,10846928735012546469897),(1647,522469789684899860),(1648,1031441426750709908),(1649,9003002018649834406021),(1650,531476438915366931),(1651,36876591452319023630835765),(1652,8117540287063193264261),(1653,549711876332749477534313398420),(1654,4612235521360849969229),(1655,9408884439714182586569),(1656,122060556402769),(1657,66498963782544987180384389),(1658,8781695141208057897161),(1659,9076870068535266394247),(1660,8523368657784919343254),(1661,70126147096801536703266948),(1662,8449478083853298245780),(1663,8449581680390569533588),(1664,563013729055580196),(1665,1139529467410686085),(1666,105011279749170),(1667,1139529467276443796),(1668,64875347238965),(1669,9002984002601856114836),(1670,8523276341),(1671,9076798002144061571207),(1672,1080994217999245484),(1673,8191327264457945694343),(1674,4949482416688578056024804088381572),(1675,143617668984422448746939432964),(1676,562982942461566996),(1677,91813382119446),(1678,72846340893922941463986312),(1679,66498963782544987180384401),(1680,1085489570752692429),(1681,999920078052499657),(1682,572025879736934462),(1683,572025879736934455),(1684,8117436686676624883860),(1685,609133602681357522099328303254),(1686,8449599696438547783828),(1687,9003002018649833898131),(1688,170160459294859547969547302448268228739076),(1689,8449581680389965119635),(1690,9003056070092773687460),(1691,4686026980362446815276),(1692,1135039063399170237),(1693,9076798003793396162695),(1694,7674768869354344947848),(1695,531472588476825619),(1696,1062977070777794597),(1697,4990042282019735149658621567631494),(1698,9076622340864584368191),(1699,9076798003793396162710),(1700,8892375597402300121224),(1701,7932955736241568268438),(1702,13503584177088541343783),(1703,1825632288867770111421064421892102),(1704,8523224525002509721750),(1705,9335178535360133562461),(1706,8449437548707872800916),(1707,382836208453361669),(1708,98967322140813),(1709,1031424932129874068),(1710,4612235521359306440781),(1711,69823657410009289765077124),(1712,923324245609709713),(1713,1144046262788145329),(1714,8523251547150365376678),(1715,13503584176538181550119),(1716,591805464962424588981524570308),(1717,9408911461862038323398),(1718,1837528577726980174),(1719,38386715538020300621275180),(1720,887308094182588581),(1721,106115086925878),(1722,727944410211952903635519995910),(1723,1040457421293019305),(1724,1842018980395655174),(1725,959366236768223379),(1726,119860794368133),(1727,558508482577014832),(1728,20771662175341759998300098717779378182),(1729,69826907922514),(1730,6308946005),(1731,73752924623204367514050724),(1732,64381498707634834069553192),(1733,4612208486565254938669),(1734,131957436235919),(1735,563013732344234035),(1736,69822679662614),(1737,74356059178275094828277929),(1738,17047142519),(1739,531479188164239382),(1740,9408884439712303276198),(1741,14362787959),(1742,4612208498113482891300),(1743,30830486416546749686530052),(1744,4612208498113348337700),(1745,572019281996005431),(1746,572013781216206870),(1747,20771540473460729351269417408069271558),(1748,9335178535360133562525),(1749,1148536116573946006),(1750,62127776063527),(1751,9408879915220948369577),(1752,39035414544391),(1753,4612194980716322660393),(1754,999917878961578119),(1755,2353039319001465177594693394219044),(1756,1040451924943102153),(1757,604186074244249544311061151885),(1758,8523726935),(1759,64877293658194),(1760,4686004479955556556822),(1761,2072702),(1762,38386900045993434027507756),(1763,631424986976139917556459077794),(1764,19275996689211984476503616796328575020),(1765,1080990362929848399),(1766,30829305680793252013326340),(1767,2140029502323630850052),(1768,4353895526038042361863),(1769,277332120254906584634660798468),(1770,531476438915366919),(1771,9076870067985376010409),(1772,161079661477892),(1773,2353007120167293719528285115924486),(1774,3320765255821304053764),(1775,4353927053983005065238),(1776,999917878961954963),(1777,4280099517803394310164),(1778,8560118009301034123397),(1779,17047535735),(1780,116558701961237),(1781,418884249006489676),(1782,8707908163811694452869),(1783,734156016010969188),(1784,4686022498755535536207),(1785,35062833720445117183467541),(1786,32644723754748930249170997),(1787,218254601764868),(1788,9002857885317668872356),(1789,8560329705974398263431),(1790,10773389486384832880644),(1791,5839167529),(1792,222854899623056136557652131844),(1793,66498890031625530464845957),(1794,8117526774614708363397),(1795,8523538514),(1796,995359295028215876),(1797,46733808074805),(1798,391853304319385607),(1799,1071983720276615337),(1800,4353823459645763911687),(1801,563013732344258651),(1802,963883583378350217),(1803,35062317148552410517651476),(1804,13429734148748914294845),(1806,454892702644117512),(1807,9076653869361651949734),(1808,391853303446970388),(1810,30830929165428868883472390),(1811,1112492474403037317),(1812,463901001410486280),(1813,522473088689348653),(1814,56629010030633),(1815,224855966539780),(1816,9076901570639759335590),(1817,38387490413871833339609132),(1818,31131795439656287464644612),(1819,8707908163813708046500),(1820,69826572509271),(1821,46732801130504),(1822,83018832584712),(1823,9076622340864583655447),(1825,405368501919383624),(1826,161082346160172),(1827,563013732344225877),(1828,1112492474403037348),(1829,40135395975204),(1830,201764276387884),(1831,8892290020762841325704),(1832,1035941177416278183),(1833,279808000370424894123485380652),(1834,4612194981816908029993),(1835,572025879938302012),(1836,162179173105668),(1837,2393579378500255266307510307438596),(1839,544759510679549845812915896460),(1840,34156176249234388490338350),(1841,508966136688746544),(1842,810742502202318997),(1843,1787951593262489606),(1844,287229897544357173685978824710),(1846,97926090784102505085575189),(1847,454910296508039221),(1848,309515537338333352333466976260),(1849,314465485176787228646323568644),(1850,14905203422929881440260),(1851,563013731203326020),(1852,4612208491515607687241),(1853,572022029969711174),(1854,200664764760108),(1855,46730720731144),(1857,4280099542544754745349),(1859,238713322789208069),(1860,563013732343963701),(1861,14610393325660497461292),(1862,27203708975711765798461486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755658,get4 s2755658 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755658 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eba5cac6f51729 0x386e45e883d066e 0x2122711c26906e1 0x2a5c38f4e418022) (w 0x25da54bc5ff168e 0x2d8272ec24b048e 0x1d945c5470b8e16 0x2e2e1a4898096c3)) (q (w 0x1f9a735c6810e2d 0x5c4154e818036 0x103a742c0110036 0x12fc06b838711da) (w 0x1ac424e8c8d0982 0x21420143878da6 0x27dc1c38388991b 0x23321c3c6d3093a))) (q (q (w 0x88c73a43898e96 0x259c5a3871f1652 0xe242ff82cf01ba 0x37fc358874f119e) (w 0x1d5c4944e75854e 0x2d1c0b78bd49d1f 0x3a3c2ff82cf01a6 0x24ac4688387117a)) (q (w 0xe1e2b0855b1cea 0x156e3588cc31125 0x1d3c3588cc3114d 0x12741c3855b17ab) (w 0x29961478a64870f 0x33f4661c3371079 0x1d3c67ec0d3122e 0x39d616780fd070e)))) (q (q (q (w 0x390600d80171c81 0x2f5624e8e7517a9 0x25942ee8acb1191 0xb324b2c8c710f6) (w 0x16b435285fd18b2 0x12fc1bd89650b5e 0x34c6ad88a90212 0x21ec0c688cf0d62)) (q (w 0x12742ad86c91bfe 0xb3c1c38bd5118e 0x4400d87d8859f 0xb3e6e182ce870f) (w 0xaca020c08f0081 0xbec07e455b8d02 0x2f562ee8d3492cb 0x316600880171d01))) (q (q (w 0x198269ac55b0e31 0xedc2754e7588f2 0x3a3e06f88a29d03 0xbba740c1171d01) (w 0x187c1ae8413038a 0x1c9461c8185031a 0x278c4f487451bf2 0x1bec373829b0686)) (q (w 0x1d3c45447458d8a 0x37429b832893c7 0x43c16b804d0ec2 0x1b4c358895d02b2) (w 0x278c08ac1151bfe 0x143c29785610f82 0x1d3c4674537859e 0x130a29bc53713d3))))) (q (q (q (q (w 0x370c29b4e91871a 0x3a4e0b78aac8a6f 0x3a56364818d17a9 0x321a74bc16f1341) (w 0xa6c19f8a2306ba 0xbca643c84d0dce 0x1f92537c16914de 0xd7406482ef038a)) (q (w 0x50c1628233160e 0xbd4373829b0292 0x38942db8598960f 0xe341c0865b02fe) (w 0x7c446382690bfe 0x2c9410d81851096 0x71417982ef00a6 0x39426187e50086))) (q (q (w 0x1df42758b0701a6 0x321c4668b2905ea 0x1b4c358849d0206 0x25943738a6f1bfe) (w 0x1d3c414874b0536 0x14bc29b856101fa 0x1374167852b0a1e 0x1d163a289e88b6f)) (q (w 0x25943a287471075 0x14ac29b85b701fa 0x4545da40fd859e 0x4564ae8451059e) (w 0x3f429bc74f1125 0xe041c6807681fb 0x40c19484eb0252 0x12742618bb50ede)))) (q (q (q (w 0x24822dbc56100ef 0x40c19480771d22 0x1b4c358849d01be 0x158407e82cf1bfe) (w 0x3f66bb88c880ef 0x12f467e8e930589 0xca641e833701a6 0x14c177836903e1)) (q (w 0x86c3f98837038a 0x5bc0bf80b91c92 0x1c2c1c68bbd11da 0xcdc17a829b093a) (w 0x1c2e453883d111e 0x1d16364818d1bf1 0x5fc34082230e2d 0x24a42ff8bbd0e16))) (q (q (w 0x1d1448b838d0eae 0x223c453883d066e 0x3043478e1a8e17 0x178c021811f11c6) (w 0x1c2c48f8e251aa2 0xca42618b2d0702 0x137408184eb075a 0x24a44b2829b093a)) (q (w 0x2ca43be8561081e 0x143c3ab86d30d62 0xcdc3a289170a5e 0x22f445382cf107a) (w 0xca603b8dff111e 0x234224ec5871ae9 0x16da194c0770652 0xb3c36986b101be)))))) (q (q (q (q (q (w 0x45608a8dff0652 0x454167cdc31255 0x1e0c24e407780ee 0x6c00b801c822b) (w 0x1bcc28c43298022 0x16de0158250893b 0x316203bc0771b09 0xe1a385c485091e)) (q (w 0xd5c10c4387802e 0x212e6fa8be08edf 0x238a490c29b1aa1 0x6ea4aecd510d4a) (w 0x34fc0878965848e 0x1de2b1807694df 0x3612583c1c71ac9 0xc7c10c407780ee))) (q (q (w 0x321e03381f098b3 0x38023b7c3590edd 0x3743b44cfd8706 0x18b43994d3f81ae) (w 0x272412a81f09aa3 0x361621483f29aeb 0x1bac6bb8a991bad 0x37d611282b29baf)) (q (w 0x1d5c6fcc751119d 0x3806316865a9bff 0x386e06c80e11b9d 0x6024aec5e112b9) (w 0x10a41f64e258446 0x333666685d29d23 0xd72749ca990b9d 0x1b9c17781f1045a)))) (q (q (q (w 0x121c1cc84029d33 0x3a761138b609d37 0x10b448c4e9f849e 0x35d61608d749d43) (w 0x28ea751c76f133d 0x18f42e74a3b8312 0x3a9e09682189d4b 0x3aa613b81c103f1)) (q (w 0xea2552c6251549 0x16405a4eab8876 0x287650e8a4c9d5b 0x3802526c6230b9d) (w 0x18b46e64e01973e 0x29da757c73300e2 0x29de2d785ab007a 0x862758c6810e65))) (q (q (w 0xb24162829d030a 0x18a40d985be9d67 0x30a63028c289d6b 0x3ade29e85490035) (w 0x224a25fc6b7097d 0x390a19ec825067a 0x3ae6330865b089e 0x3aee330844f0cb5)) (q (w 0x3af609480250985 0x16b275fc33f0599 0x4a2760c615072e 0x18fc1ee4ec380d6) (w 0x63c1cf85ac9d8b 0x2c6c0fa4ec78bd2 0xac4c14b1b8312 0x1a2c34b85ae9d93))))) (q (q (q (q (w 0x3b3654a83749d97 0x3b3e297852d1301 0x183a2c9c5930985 0xda40b04e7d9cfa) (w 0x5a40f9436992f6 0xeec6ee4ed182ce 0x2a644714ddd877e 0x3b5633e87349da7)) (q (w 0x383c6eb826305d9 0x9d410c4ed7838e 0x39140c04ed984fa 0x130c75084c09db7) (w 0x260c2db82b09d43 0x88c10345b78d7e 0x24b276fc3091dbb 0x5d42d9492d8db2))) (q (q (w 0x13a407b83628b67 0x1e145bf43638db2 0x28ca770cbc103ca 0x2b1c5154ee38526) (w 0x313636e8c4c9457 0x1f92673c6bf19cd 0x2c042d74ee5831e 0x16ba580c6c10b52)) (q (w 0x3592773c39f032e 0x25ec0fc4ee98542 0x19042e749a39346 0x3a4e74985d29dd7) (w 0x1f82776c29304a1 0x3bbe00d8011002e 0x25b64b68e251275 0x1b8c10c81c31dd5)))) (q (q (q (w 0x27461cb89d09c4b 0x8640e186430b9d 0x1a5437e86ff16e6 0x4c42944eeb909a) (w 0xf2a778c6910d1a 0x305410c43cb8c76 0x32da779c69d0dfe 0x95c1454cb78bb2)) (q (w 0x6f277ac0b7015e 0xdec7064e599cb2 0x3bde11885b09c1b 0x394a77cc64104b5) (w 0x2542234e538c4e 0x18641cb85530916 0x3bf60b882b29df7 0x12d277fc5230271))) (q (q (w 0xc7c292c0cf0a4a 0x78a780c2a113be 0x141c6dc4f0380da 0x32fe2b98cbe9b73) (w 0x340a3e8c6e90fa1 0xbec4904d038a06 0x3b062f28ec09243 0x25aa5e9c42d17a5)) (q (w 0x1ab44f54f058d9e 0x43e370810e93d7 0x3052773c6c91dcd 0x177c1e54c158dd6) (w 0xd961b28c368797 0x2d6261bc4a31b7d 0x1b746354b598d7a 0x13b635f84ec98d7))))))) (q (q (q (q (q (q (w 0x31026dfc6e71b8d 0x1bb46954c418dd2 0x371e35d8e829a57 0x39e218ec6b90639) (w 0x1ad45564e798d76 0x3a063708e80955b 0x3aca741c6df1d69 0x1ae46c54eb39872)) (q (w 0xfde36583f69b17 0x3572559c2d11565 0x1afc4fd4d5d8d6e 0x2ce63708b3893f7) (w 0x1c621b4c36f06d1 0x6cc6184eb58d5a 0x166e35d859a9863 0x241a523c6e1148d))) (q (q (w 0xaf46ba49078d76 0x160028a6e9aeb 0x3702537c69d1dd5 0xedc6a74dc18d9e) (w 0x1ca639687289a9f 0xa396c6dd11d9 0x1abc54b4003801e 0x1c463888da691db)) (q (w 0x360254bcb491a61 0x3aa430f4d318d72 0x10f41d583ff07fa 0x30e414e821909aa) (w 0x28940058235033a 0x1c9435384d90b4e 0x1b142a882c90d42 0xff61a180ef058a)))) (q (q (q (w 0x30c21b2c2f906c9 0x1b8400243ff8dbe 0xe3718002800b 0x2a3a2d3c6b7152d) (w 0xeb4200461f8702 0x1a8417b4a2586f6 0x19c6374a8f8d2a 0x30c6113865a952f)) (q (w 0x31be243847d0021 0xada31bce4d0c6d 0x1bdc4c04d8182ea 0x5245158da89b4f) (w 0xd0c2a586c503fe 0x39842cb41ff8ea2 0x27604e81489457 0xfd61fa84350751))) (q (q (w 0x5b443a863915c5 0xa847124ae382d2 0x98c6eb4da98d4a 0x3aa603a88769c9b) (w 0x326a775c293056d 0x26ec2848b010076 0x2c062c585db0736 0x326e07384ad1329)) (q (w 0x2924783c03b09a5 0x5a41794f09874e 0x21f44194f0b82d6 0x3c3e0e682189e1b) (w 0x230a788c1751781 0x155c70b4f1380ee 0x1254463858302ee 0x202c2a285091602))))) (q (q (q (q (w 0x3b40a44b019182 0x2c047894e17811e 0x40c09480750d66 0x26ea580c87b1126) (w 0x16c2789c58b0bb6 0x3c5636186190742 0x862580c7551601 0x1bac5c0425584aa)) (q (w 0x63c5244b81838e 0x152c4174f178b16 0x3b4c2e74f198a8a 0xde41ba88e29da7) (w 0x5b41078ed29e37 0x383a769c1c70dd6 0x316c2734e4d9c9a 0x23446de85630c46))) (q (q (w 0x2c040e381030e8e 0x321e64381289e3b 0x13a40388673198d 0x40c61b85630252) (w 0x23343a388d108b6 0x231c2f188c10bc2 0xe144c84f1f8bba 0x1f021c2c17d16b2)) (q (w 0x13a459384a30ce6 0x2d6621a83aa9323 0x1b4c5808f1f1e39 0x2c063aa88a90eaa) (w 0x3c761ae82a105ed 0x359278fc2910569 0x188c1a385d70d4a 0x139c24b8939075a)))) (q (q (q (w 0x158c790c6eb09d2 0x43c7578ca89e47 0x1b8459c83b705ae 0x2ce2757c1091296) (w 0x4246e0862318b6 0x85a62dc1091a36 0x91c52382230612 0x254416e8ca9128e)) (q (w 0x424370828f12fa 0x346e0738848948f 0x291a792c749114d 0x1b84147897d17de) (w 0x2eb47924bef8212 0x16d46548bef1126 0x1af46f14b019602 0x378e1d683ee97df))) (q (q (w 0x28fa696c5091a59 0x1a7435086ef156e 0x1bbc36c8bfb0db2 0xeb43118970947f) (w 0x25c636c8d771c1e 0x108c00b801b06e5 0x300255bc3a70742 0x139c24b8b2708a6)) (q (w 0x1a8c4714bfb8db2 0x178c437899507a6 0x2644463486f8a12 0x2304081845b12e2) (w 0x238e36c80db119a 0x238c2f18ed310dd 0x1c9c06988290ac6 0x29b2437cb011152)))))) (q (q (q (q (q (w 0x3c8459381a316fe 0x233446081031382 0x1b6406d856310f6 0x367c53089a691c7) (w 0x126c2da804303a2 0x341c25687e492e3 0x25c24cac0d30a12 0x12ac4ca80170892)) (q (w 0x134c6838395073a 0x34c47183e30a12 0x2c0478c80d501b6 0x22a436c830500ee) (w 0x1d4403b88c310de 0x238e0818f2290df 0x1f0426c847715b9 0x13a4593849b0946))) (q (q (w 0x24463af891092e3 0x21ba4cac563147d 0x1ea41c9486f8eaa 0x298621383ee947f) (w 0x21be3aa886f1125 0x125c274824f1271 0x38a24bc6d917f6 0x2eb44374add8356)) (q (w 0x26ce36c89b290df 0x21be3aa886f1289 0xbda097c12f0035 0xcc0574945823e) (w 0x2fee1d58b018072 0x30062ac84a309d1 0x198432f86091d15 0x18263e08b7f08ee)))) (q (q (q (w 0x44e3b08113164d 0x3a2e1a881a513a9 0x24e439b8aab09c9 0x10d423080169273) (w 0x45e08b8b769557 0xac2394c7670e51 0x58e0bb88bf02c6 0x2a325bbc795181d)) (q (w 0x1b0465b4a8d8bfa 0x14fc25584d0981f 0x6b4603453f8d86 0xbba769c28f0da6) (w 0xc7a78cc6990d4e 0x128c2074135826a 0x3c9625586a89e47 0x21ca793c2411749))) (q (q (w 0x399426c487386f6 0xdec4ff4e658b62 0xce417f82c69e53 0xdb2795c16702d6) (w 0x175a1b6c1ad076a 0x3cb632181cf07b2 0x2012797c0c101e5 0x108c1bb4f318162)) (q (w 0x3cd606981289e67 0xfea1b6c6e106d9 0xfee58186250d5e 0xd8a19ecb630679) (w 0x24b21b1ca750cfe 0x16a2496ca750cfe 0x7446b24f378bfa 0x30e661c88449e73))))) (q (q (q (q (w 0x77c3bc80230305 0x18a40d68e290f1e 0x2c9c08681129e77 0x2e446368148821b) (w 0x224c0778b428227 0x20a42a886c3067a 0x31b61b780b49687 0x26026ccc1cd1b31)) (q (w 0xeec4b04f3d84da 0x1b4c61b4f3f8c4e 0x1cc412786329e83 0x3d0e0e8808c8c67) (w 0x7c27a2c01706ed 0x3d264018f478506 0x26427a5c3550e6d 0x3f44544991875e))) (q (q (w 0x3d361fe882881fb 0x2ad43cd824b1909 0x941c94ab598d6 0x1da2642c3f107da) (w 0x16f27a7c0db01aa 0x26ea7a8c68309be 0x21443544f538bd2 0x1b8c7128333053a)) (q (w 0xd5c77448518df6 0x6344374ee99346 0xed44ff4f559e26 0x399677b8e649eaf) (w 0x21ea77bce2f0f61 0x38e46e14f598eaa 0x3d6e3a88755119a 0x3d7620580570801)))) (q (q (q (w 0x3d6c7afc7551191 0x3d865b38aca9eb7 0x139a39cc0710e71 0x33927b1c107077e) (w 0x2fe472d4ce5894a 0xb542e14e5b876a 0x1a8c7a942d5944e 0x2eb46e14f5390a6)) (q (w 0x3d9e3aa88cc9ecb 0x2ce4513872f09cd 0x6347a94b398212 0xfba7a9c8931182) (w 0x18c1ee4f6980e2 0x139a7b5c5cd0b9e 0x21bc7ad49919322 0x1d541818f4c9edb))) (q (q (w 0x2d0a7a6c2d11eda 0x2d0e7b682a70eaa 0x3dbe07787551051 0x238a0dec24b0379) (w 0x75c4548a5d05f6 0x3d6c36987551eca 0x238e6e18b431eda 0x387a5a1cf2b1099)) (q (w 0x387e0e382fb0dd6 0x16c2428c6c310a1 0x47704f2b874e 0x40c2b189c112e2) (w 0xb340b7807508b6 0x22a4466829b16c6 0x1d543a88dc310f6 0x15142da86d30d86)))))))) (q (q (q (q (q (q (q (w 0x25c67a68f5b1eda 0x25c25b1c07505d5 0x23024b8cf6d1ede 0x25c64b88dc38eaa) (w 0x7d2795c1971e55 0x2b344a18f4d84b2 0xa743f281c30432 0x22a27b2c69b053e)) (q (w 0x3dbe3aa8d5b175a 0x1bac45483531d5d 0x3dbc06984c70d52 0x29bc42888d11eca) (w 0x75c2da8b43119a 0x3a5451d8f170ea2 0x6342d58f150eaa 0x3db42ee86c30b16))) (q (q (w 0x3d4c7ad88e312e2 0x25c47b682a70eaa 0x1002428c8e30a8a 0x3a41bb8cd507a6) (w 0x142464988530a7e 0x186c7b681970a8a 0x176c0b385a91eaa 0x162c4288f130736)) (q (w 0x14fe3618f5b11c6 0x13da428c7650f2d 0x7ca471c56f0a0e 0x3a64162497185f6) (w 0xa6c0e3818b05f6 0xf3c2f185d294df 0x166e1c0859a9687 0x13da649c0f115e1)))) (q (q (q (w 0x2c6274cc4a90a06 0x1a4427b4eaf8c76 0x3d5624d85009ea7 0x345a4dfc9bf0981) (w 0x1a0c2724d17834a 0xb727adcc81089a 0x35406d8d17169a 0x8540994f65851e)) (q (w 0x3dbe34584fa9edb 0x3dc6461853f1189 0x22724cfc2fd133d 0x16da66dca0119b6) (w 0x1aa22dbc6870526 0x3db27b9c16b02da 0x18c17b4f6d8032 0x1dbc5f282189eeb))) (q (q (w 0x226403b889a97cb 0x38c63458e309eef 0x14fc7bcc0770fc5 0x3df61e484f69ef7) (w 0x1d4528824103c9 0xe045e44a5182ee 0x5a40b38c869eff 0x321c1418802990f)) (q (w 0x84c3994c8781ee 0x3e0e367890c9f03 0x3df27c2c0771061 0xdda7bec56d0a0e) (w 0x3df46338de118aa 0x1bb4283847d0792 0x5a47874f878ada 0x21fa787c58b0bae))))) (q (q (q (q (w 0x354251cca39150e 0x1d44164a8786aa 0x30241f34f898252 0x446238e8506e6) (w 0x3a1628380170036 0x1ba427b86a30bad 0x3e3635184f69f17 0x2ee614786df1771)) (q (w 0x3d4a41fc28f107d 0xd4c26d4f538d16 0x3e4637288e29f1f 0x3e4e35886b31131) (w 0x1c7a33ac6751b1d 0x35aa38dc71b0cde 0xdca38fc63f07aa 0x7d26b5c11b0232))) (q (q (w 0x363e0c785af0066 0x3e5655b854309a1 0x3bf27cbc6c71dde 0x1a9c6854efd864a) (w 0x17f438d4f998d26 0x1efc16984e89f37 0x93c614878f0a22 0x24bc53a8a570c56)) (q (w 0x1bc435686cf1e0a 0x138416d42d38c0e 0x1efc3c98295172a 0x1f043de8d511a4a) (w 0xb4c2af850f1ade 0x10cc35686f10d9e 0x88c4c042d38c0e 0x138633081df0852)))) (q (q (q (w 0x1386270826d16c1 0x262636580ef1311 0x12c4151811901a1 0x1a6c35384f694af) (w 0xdd41bb84f69adf 0x22c403b88ae9f3b 0x3e8603b88c49f3f 0x61c0f84fa39ee2)) (q (w 0x3e9e060811e9f4b 0x2c8e25185591645 0x3aca7d4c033138d 0x21da7d5c2ff143e) (w 0x226450088971112 0x5a40b685d29f5b 0x217437483cf1f5f 0x3b461428ed09f63))) (q (q (w 0x8741e187b70f1d 0x3ece5de8b031266 0x5cc5de822103bd 0x5b40b48ade8443) (w 0x303e3098c0e95bf 0x5b40b480151999 0x3a462168e90999b 0x2b7a7dac4331bd5)) (q (w 0x2a8c4384adf879e 0x14ac38d4fb79ef6 0x1dc42c4fb989a6 0x5b40b38e369f77) (w 0xdec2ca8fb89c6f 0x32041d883ec9f73 0x3efe30c85b09f7b 0x2602691c5491a45)))))) (q (q (q (q (q (w 0x3642fc4fc188a2 0x3f0e25084c08bf3 0x5b40b385e51375 0x3f1e1ef8e989f8b) (w 0x18946928c95144d 0x3f2650884c0992b 0x298e0b6816714c5 0x1402428c85104dd)) (q (w 0x181449b4fcb823a 0x1d43ec493786fa 0x16fc63e85bc9f9b 0x3c4c7dd8fb098fb) (w 0x2cca7ddc1670bb6 0x28627e7c6810e1e 0x151c2694a198d5a 0x3f4e2b78a5e9fa3))) (q (q (w 0x2b7c1e788e30c99 0x1a443458f7d041e 0x3f5e17c8abe9fab 0x1b3c36a88750ffa) (w 0x54007816b0032 0x15a47e34fd982d2 0x3c00e4fc78836 0x3f227edc0150032)) (q (w 0x11d45a44fc98d62 0x160c0f688749fbb 0x1ff47e4852b0e9e 0x641668b6501a6) (w 0x59c00a800f02d6 0x1bc443a4fc98a0e 0x1b243ef88df0e9e 0x6400784951f92)))) (q (q (q (w 0x3f267ed8337002a 0x1f645a5c0751695 0x2d9417f80d30ffa 0x21843648c39059a) (w 0xa9c0b3816b193a 0x3f243f08fdb066e 0x540078859109a 0x6400788030032)) (q (w 0xffc5b04fc9802a 0x3cec6ef4fdf84da 0x38a40ef81250446 0xa9c0d68c111fbe) (w 0x3eec5a587e09e77 0x1ff43ec8f3b10ca 0x163c7ec8b6505fe 0x59c0b582cd01a6))) (q (q (w 0x3f2419086c91872 0x5400c800f054e 0x5400c800f0fca 0x19d425e8cc89e77) (w 0x173a33ac5ff0d0a 0x5b40b48fd50be6 0x3c3f24fd58d16 0x3f527efc0150032)) (q (w 0x188c43280671e92 0x3dc39986250252 0x38c47858875068e 0x59c0b5864f157e) (w 0x640078fd902d2 0x59c7a34f0b802a 0x2d4443a4f4782d2 0x141c4b4874f1056))))) (q (q (q (q (w 0x3d1c3ec807510aa 0x40409480671006 0x5400787fd023a 0x28643878f0b0032) (w 0xb14724869101a6 0xc8415381671872 0x6400787df0bfe 0x31b261ccfdf002a)) (q (w 0x215442b84950156 0x4a4401806700ea 0x83c50c852b0202 0x5400c800f0bfe) (w 0xd4c3a7887498db 0x1ff46368675169e 0x30e417f82f90fb2 0x643ef8fdf1fb2))) (q (q (w 0x3f2479d8015001e 0x1d543f2467590b2 0x64007867510e2 0x1ba45a14675802a) (w 0x30e62a389889687 0x38a33acfdb0cea 0x126c25284d91c1a 0xb3419b87e498db)) (q (w 0x1dc3f186cb01de 0x19d442e816702d6 0x3f6c00a800f0032 0x128c2ac8dd48ceb) (w 0x37c06a85310ece 0x353a2acc7cd01b6 0xfbc4bb8299048e 0x1d432b865103c6)))) (q (q (q (w 0x193c6eb87d91112 0x1f841bd8605041e 0x59c36385b10736 0x1dc3f185fd02da) (w 0x3dec43888750ffa 0x353e00a8019001e 0x17c41da82fd1929 0xb4c3fe8d4f1056)) (q (w 0x38dc2d8839b0fc2 0x1c5c43085fd0d8e 0x59c32788df0e32 0x2124359816d02d2) (w 0x21d43788fdf0cea 0x3dec03b87e310e2 0x5b600a8019001e 0x5ac57686eb1289))) (q (q (w 0x21c443a84dd02d2 0x5400c800f1ef6 0x6400a8fb685a7 0x21d416987fd001e) (w 0x21940078019002a 0x160c284885485a7 0x197c2e18473076a 0x155c6e28b9f048e)) (q (w 0x18946928ad515a2 0xc8c410854705a6 0x1dc3f1816d064a 0x212435988750de2) (w 0x3dec43886d30cea 0x1d3c00a8019001e 0xabc556416d9fbe 0x332464e86830c3e))))))) (q (q (q (q (q (q (w 0x3f7a430c38105a7 0x343443a49458e9e 0x3c33a8849128a 0xfb26a7c0150032) (w 0x1f841bd8cf199e2 0x3a6442984d1075a 0x3dcc38385690a76 0x6428184a90d8e)) (q (w 0x85610a8015001e 0x1f6455d80750861 0x26dc17b82fd068e 0x5ac0b487fd0dda) (w 0x5ae0078019002a 0x1d442082fd1e8d 0x5ac07b812900ce 0x1fec4a288751006))) (q (q (w 0x1ff43aa887102da 0x19d442480df1a9e 0x10c600a8019001e 0x34944dbc15915a9) (w 0x21547dd882b1bab 0x21d410a88590862 0x1d5443886ed128a 0x5b43fd8d4f0ffa)) (q (w 0x8560078019002a 0x2a4c1aa804d1f65 0x20ac3128d250ba2 0xf8c42b864d15be) (w 0x14ac2ff8e89041e 0x1b3c10a87df149e 0x1bc40b687fb0d66 0x2124327894510ea)))) (q (q (q (w 0x3c3aa88710cea 0x321a107c019002a 0x21f4420816b05fa 0x140c254886301a6) (w 0x83c3f084310fc6 0x293c190852b1042 0x8543ef85ff11be 0x1ff43aa88710de2)) (q (w 0x1fec33a88491a9e 0x3c4a2887502da 0x3c3f280150032 0x20aa0b5c0150032) (w 0x1c520b6cd250dd2 0x1254646420f8c0a 0x26b45fe8dc0842b 0x14bc49b44318c4a))) (q (q (w 0x19d61a987fc8ba3 0x3743b348218dda 0x1d543f3493781ae 0x140c36384d6928b) (w 0xca419b89249527 0x2a4c3f180df1092 0x544094492581a6 0x1d41a987fd124a)) (q (w 0x176c2ee87e10fb2 0x10645b9837706e6 0x24960b58413083e 0x174c2e6825f0c99) (w 0x2dfc0348e669527 0x27940f082930522 0x1f8a4f2c17717de 0x13842968329108e))))) (q (q (q (q (w 0x293c46f8df10a56 0x1d543f386f10bfe 0xdcc424834d06aa 0x68c209841f16e6) (w 0x1f7c33a81c70fb2 0x1c9c4108a93124a 0xde40b583750832 0x100a270c6cf0c9e)) (q (w 0x141461384d30aee 0x34c06f80670fc6 0x13840bb89e503c2 0x24943ef83730be6) (w 0x106439388211526 0x193c1bc816b06ea 0x19d40e387d90346 0x564782894489c3))) (q (q (w 0x104c20f857796e6 0xdd427085d70c46 0x5ac20c83791042 0x19d60ac8f0489c3) (w 0x104c20f84190aed 0x1384415862502d6 0x15de3788a4e89c3 0x2f9a410c0751c75)) (q (w 0xcdc00e4847912a 0x104c20f841916e6 0x1b2c268489582d6 0x155c0b684f6924b) (w 0x5ac1bb83751576 0x29b20b6c7e709c2 0x71c1b887d904d2 0x1f8408e82f905ce)))) (q (q (q (w 0x175c28081a30a0e 0x3494311882b0dd2 0x5b455d85570e66 0xdd41bc87e70de2) (w 0x107c20c8b7306ee 0x1b3c270816b0826 0x1d545b9416d912a 0x5ac209841f0832)) (q (w 0x25dc4a2416d82da 0x2dcc374882b0c4a 0x5ac209841f0832 0x3f34094489589c2) (w 0x3dc0e380df0fc2 0x13dc28085d70a0e 0x34942ab86231056 0x1d543f38abb12ee))) (q (q (w 0xdd41bc8d090ffa 0x107c20c8b7306ee 0x2254270816b0826 0x5b6367816d1092) (w 0x155c55d8ccf0fcd 0x13840b687e306e6 0x5b43f18e9902d6 0x5b60b58375112a)) (q (w 0x1064270c74f16e5 0x1fcc0b58413083e 0x3cc67f416d82da 0x1f8c42985470a12) (w 0x5b460b837700ee 0x5ac20f84130832 0x34c2848fd0912b 0xdcc6d9887d0fc6)))))) (q (q (q (q (q (w 0x22543ef83290bfe 0x106420f8413054e 0x3dec3f3489582d6 0x10640b68c17112a) (w 0x22560b5841f0826 0x3bba4f2c5ff10f9 0x104c20c841f112a 0x5ec2ad489582d6)) (q (w 0x156e35e831d064a 0x106420f85091ddd 0x200a56fc16b0826 0x5ac1b98375042a) (w 0x106444a87d91dde 0x2b7c0b5841f0826 0x200e2a3801c842b 0x5b410a8f79182d))) (q (q (w 0x5ac20c8413083e 0xdcc62284d6842b 0x2b7c03b87e306ee 0x1dc3f182151092) (w 0x104c20c816d182e 0x3de244ac16b083e 0x5b460b88950d96 0x5ac20f84130832)) (q (w 0x212a10ac2151092 0x8ac575484b8702 0x1c5c0b78846912b 0x3132423c2b111be) (w 0xd641b84adf8c4a 0x1bac2eb83690c9a 0x291c3fe82fd038e 0xdd41bc864f1056)))) (q (q (q (w 0x5b460b874f0fb2 0x5ac20f84130832 0x2b441238dc495d7 0x189453a85c31a4a) (w 0xc841918aeb076a 0x1fcc378831d108e 0x13640698b730e9e 0xddc1b983791006)) (q (w 0x1f9c03b87e30d5a 0x5b460b86d31ef6 0x5ac20f84130832 0xbec1764803842a) (w 0x3dc0d183470ffa 0x2b2c2e18d251672 0xed43128a751ea2 0x1f9c37882150da6))) (q (q (w 0x10640b68c171ef6 0x211e0b5841f0826 0x293c2958c4509b1 0x211c4158e950fbe) (w 0x1f8c1bb83730de2 0x305c7bd87e700ee 0x107c209841902da 0x13843f9484782d6)) (q (w 0x1f644018849108e 0x5ac20f84130832 0x136406982ea89c3 0x1f8c1bb83730a8e) (w 0x10640b68c1700ee 0x1d40b5841f0826 0xbae270801d042a 0x11dc23a8f2314c9))))) (q (q (q (q (w 0x188c0eb86590376 0x20ac2e985d70be6 0xf8c1ba83790c9e 0x17fc36588490d16) (w 0x1dc3f186c70fbe 0x305c7bd87e7042a 0x107c209841902da 0x31fa270c1a302d6)) (q (w 0x13841da8bf90e72 0x91c3c787950f0a 0x424147895105ba 0x1f7c2ff8e890ab6) (w 0x1b2c42486d30d8e 0x85403b87e305d6 0x305c7bd87e70d5a 0x107c209841902da))) (q (q (w 0x384c7b144e182d6 0x1ce41bf8e5b1ca6 0x39545e48c6b0b0e 0x200e2ff8e89076a) (w 0x175c2e681c70be5 0x71c52c87d8908f 0x384c2724a658346 0x36bc5b944e58946)) (q (w 0x2144327823f0c9a 0x29942e985f303ae 0x20ac42386230cb6 0x3a2427087fd1006) (w 0x21243ef85ff0ab6 0x1a2c34986cb0d8e 0xdd41bc864f05d6 0x1dc3f186ad07c6)))) (q (q (q (w 0x305c3698f7b0fce 0x107c209841902da 0x343a10ac21502d6 0x15a468742eb8ada) (w 0x19dc33f84ea89c3 0x1aa4293801a8fbf 0x34e2401c58b07aa 0xbe45d185af0bb2)) (q (w 0x2bc41d381971e56 0x29962c58d5b0536 0xaec525ca4b0b61 0x35ec256831a95d7) (w 0x2f9e3808f249747 0x27125fec6cb1959 0x18ac782415d82ba 0x17c55f4c6b9142))) (q (q (w 0x321e14d82f9161e 0x38a646c0d50ebd 0x2cea071c10f12a2 0x123c5bc410f94aa) (w 0x1b7472d4a55890a 0x3aba59dc07100d6 0x30d426b4cad87aa 0x353e01f8f06986b)) (q (w 0x2b26adc39b19f5 0x16a2231c0b708c6 0x356c67f4daf8c2a 0x36ce06a8dcc9ab7) (w 0x24ac4948da1122d 0x3836077883c9b43 0xf5c42d4e679202 0x153c2a087f316f2))))))))) (q (q (q (q (q (q (q (q (w 0x1326264883d01ce 0xf5c354852116f1 0x343c42d85a10742 0x1bb436384a909a2) (w 0x22f426487f30a06 0xadc146803b12fa 0x5bc06988a70d66 0x1326073883c87af)) (q (w 0xf5e4808e6707ae 0x1ba42e6846b09ed 0x16862a3883c8a43 0xf5c25486c709aa) (w 0x1d461243d79202 0xb741238c7e984b 0x4645c14e6789b6 0x240428183d69707))) (q (q (w 0x153c2a0801087af 0x1ba41ea8a7e9d5f 0x150c29d801094ff 0x34c7c44f079a9e) (w 0x150c4b98d0b1312 0x1b2c28180f70952 0x14ec1d589249313 0x67c4c48b791b72)) (q (w 0x12a42818a7f1e0e 0xdec4d04989911e 0x140c48b84a9124a 0x1abc0b7819f0b42) (w 0x26264c4891f122e 0x140c4c485a11a9d 0x353e4d0891e9313 0x3c1c26b856d1edd)))) (q (q (q (w 0x3c2e28184a90076 0x2de43f9856d1a25 0x135c2a1853b01d2 0x3c2c0cf86cb124a) (w 0x67a689c5030952 0x2624689803f1c1a 0x2cc2785c90107ae 0x30bc29d8f2389fe)) (q (w 0x1b2c78584d51a16 0x140c689803f033e 0xf5c48084a91312 0x15a429d8cea833f) (w 0x52409b49898952 0x353a675c7f301a2 0x8c41198ceb07b6 0x133427e81a10416))) (q (q (w 0x5bc34586930d96 0xfc1bd89170d5e 0x30ba675c9890952 0x26246758d0b1e46) (w 0x20f24c4c03f0952 0x82c1188ceb9cbe 0x133420a843f0342 0xfc61783ab0d96)) (q (w 0x51e0a3883c8757 0x3242918d0f0fe5 0x8c41198ceb028e 0x1b2c26681a10416) (w 0x51e254803f0d16 0x1abc28d8c271a9d 0x5bc6a744cd922e 0x232291c9170d5e))))) (q (q (q (q (w 0x117c235840903d2 0x2cc42918c270bc6 0x51c26a84cd1812 0x21d44c483ab072a) (w 0xfc1bd84a902de 0xeae3578d4e828f 0x1fca0a3c503028d 0x1ba427e83db0992)) (q (w 0x51c265803f0952 0xdec48b816f0756 0x117e48083d7033e 0x229a1d5c3ab122d) (w 0x22f435584c99c1a 0x51c069845f1ad6 0xf5c4808875007e 0x1b2c62b4147833e))) (q (q (w 0x1abc6ce892a88bf 0x219c3f944cb9252 0x20f446880e705fa 0x25f415b88bd051a) (w 0x5bc01d84c901a6 0x245c3578901033e 0x1684269419f87ae 0x140c4808147033e)) (q (w 0x308c41e41479202 0x23821ebc901033f 0xa8458344c98b16 0x133617e81c71346) (w 0x18458380cb0fe5 0x62417e8d770ede 0x32409f40cb90ea 0x118c64b45238182)))) (q (q (q (w 0x8241158233015a 0x66417e8a0e8d57 0x29e440e86ab0ede 0x3dc43a812900ce) (w 0x151c04e84d88d57 0xa0c0f383690d32 0x1b1c17e876f06e2 0x21d40d08199013b)) (q (w 0x147c09c41e7907a 0x24d4291851f8292 0x20f40f3820b0466 0x79e53c86ab01a6) (w 0x34d41df8e5b17a5 0xbf4583891f0756 0x7c16881d7031e 0xa4c342828d0562))) (q (q (w 0x1ab40b786d30566 0x34d46b687168757 0x223c70887690d57 0x253c27584510756) (w 0xacc34086870526 0x24ac35686d302de 0x229c07b890d0a7e 0x79c118876f0642)) (q (w 0x7c43a890107ae 0x114435543ab828e 0x253c06d84eb0e5a 0xac434086870526) (w 0x1aae35686d30566 0x6840cc80cb123e 0x79c19082310756 0x5bc07b83d7114e)))))) (q (q (q (q (q (w 0x51c486853f1256 0x2740d040cb9202 0xde0a480370466 0x1dbc0c484cb122d) (w 0xa340e282ed085e 0xec07382b70fe6 0x1d5c2a3803701a6 0x229c41e86ad10ea)) (q (w 0x5bc486853f1256 0x3a8c545403785fa 0x21d417e80370462 0x48c3554037907a) (w 0x2f940d1891f03c2 0x1b1c26c869905ee 0x35c4295828d01a6 0xacc158876f0336))) (q (q (w 0xc84118832f1a6a 0x229c41e86ad10ea 0x223c0b7853f1256 0x66e2a38148813b) (w 0xee6ac81990076 0x23ca0cdc19b1079 0x19c03a80b7092a 0x34c40e81030252)) (q (w 0x27401d822b0336 0x20f401b888f1ab2 0x2404065819f121a 0x9cc7594037828e) (w 0x1b2c41e837101de 0xb2201dc90105fe 0x1b4c16d828d1c1a 0xec1a386cb0212)))) (q (q (q (w 0xdc45e8147121a 0xee66182ff1202 0x139a04ec4ad08bd 0x66e02680cb82b2) (w 0xc8c63f819f9b9a 0x91c06a80db064a 0x254416e897d1396 0x75c01d88a7051e)) (q (w 0x24ac35686d302de 0x243408489010a7e 0xee01b88bd028e 0x36c0f3c3231a2d) (w 0x25f44e58efd01aa 0x229c14786ad05ba 0x14fc49586d302de 0x2ff2115c88f0212))) (q (q (w 0x252c56842318a76 0xc1c3c981591652 0x3cb42eb82190c46 0x13a427587f3075a) (w 0x136434c849b095a 0x24ac35686d310ea 0x8c45bc86cb0a7e 0x20f21d5c1090b42)) (q (w 0x2a4c2d18447012a 0x1a6424d84eb075a 0xeac208854309b2 0x24a4365823114aa) (w 0x65c0c981090da6 0x384c27442318b16 0x11dc1868deb0946 0x22241f7844b0cae))))) (q (q (q (q (w 0x2074153823106f6 0x24ac356836d123e 0x4245d986d30a7e 0x1d5c4948e4b04da) (w 0x7840d18e2101a6 0x5bc447822b00ea 0x243401b88bd0076 0x44a118c901028e)) (q (w 0xc845a3883d0a56 0x8c448b8da10bfe 0x5bc4798e2101a6 0x1b2c447892b0d5a) (w 0xec3ab89290456 0x243429f8037117a 0x2b1a089c901028e 0x3bc19b81491a5a))) (q (q (w 0x44c115883d0a8e 0x240401b88bd0076 0x34b201bc147121a 0x14242c1403b8a8e) (w 0xde01b88d08227 0x351a0a3c4270725 0xf3c1f3422b8ad2 0xdb62a084d48463)) (q (w 0x44a1d5c67d0e19 0x121c4e341138a8e 0xf5e1cf8ec70816 0x1b2c25680e909a9) (w 0xce619c8d3888bf 0x132e10f821d0561 0x168660483c90021 0x1a6624784851c81)))) (q (q (q (w 0x1aae20a854919e5 0x3b3a386c2650155 0x5cc6db48678c56 0x24d600580f290eb) (w 0xfea4c4cc551091 0x158c4b549a38bfe 0x170c0d18c94938f 0x30a42988714941f)) (q (w 0x1e743eb8355069a 0x6b43ae479d8de2 0x29560a98aba8faf 0x16ac2d7843d1f51) (w 0xf6c42d4ac7831e 0x2ca614a8d16960f 0x2d82598c6f3198d 0x27fa5bcc34b06a2))) (q (q (w 0xeb41e788971402 0x2f4e13686609767 0x3902152c2a501a1 0x32b25f2c6c71f2a) (w 0x34ec1ef4bfd8dd2 0x11bc3864c099912 0x1c4035876088df 0x11f46dc8e408e1b)) (q (w 0xd4c595897698af 0x32261a9897698ff 0x3322642c7ad1909 0x1b3c4a64c978b0e) (w 0x198c392494d86a6 0x330e08282dc995b 0x1a0c27b83ad0b79 0x97c2e94cc78936))))))) (q (q (q (q (q (q (w 0x1ba41e7858b0bb6 0x224a323c6470c9a 0x25c2234ceb8eaa 0x68c58640978732) (w 0x2ff62ec8bfc8733 0xfba319c6330e69 0x3a7c7824cf3878e 0x2aec4ab83090e2a)) (q (w 0x17746fd4d0b8de2 0x2a8c4484d138b16 0x105e06e84169a6b 0xbca67cc3db19f1) (w 0x34ee37682a30232 0xe6c25680e709b1 0x24c44534d4f8d8e 0x13f427c86e50aae))) (q (q (w 0x22441e88ceb114a 0x35c625485051836 0x2cac7278e2d10ed 0x229c44f835312ee) (w 0x33ac45286e50dd2 0x141460d889107a2 0x35c66b880530952 0x224467589311149)) (q (w 0x35c468785571836 0x367625488970a0a 0x35c46ce88e3114d 0x238e254889707a2) (w 0x1a2c1bd8de309f9 0x35c625484d509a6 0x390268dc0ed1a35 0x146e28d856d0a86)))) (q (q (q (w 0x35c472881c71d51 0x22446b584fd1a96 0x225c55d834706a6 0x15b472083a3072a) (w 0x134c2ab88450ad2 0x1b0c45286930d16 0x146e254851b09aa 0x2092361c2230b3d)) (q (w 0x32420f4d718a8e 0x12a42d0839d0a52 0x367467888969b3b 0xdec27d8d0f075a) (w 0x134c345868d1ea6 0x12a44228d7109aa 0x10d42c14cf18a36 0x150c678851b09a6))) (q (q (w 0x3484595443599e2 0x146e55d89770aae 0x293c652850f0f39 0x146c3ab88a315aa) (w 0x150c21284b71126 0x227467c889f0b0e 0x2cdc67588a50de2 0x1054254841117ca)) (q (w 0x209468d88e30d9e 0x1a644eb451b886a 0x346c0298059100e 0x10d428d8825082a) (w 0x1a6600989348a37 0x19ae268866b0a51 0x1e762b4856d1c81 0x10c249ac5470b05))))) (q (q (q (q (w 0x201c24c88a306a6 0x24d423983ed075a 0x134444f889106f6 0x343c34586e90dda) (w 0x20942a38d1b11c6 0x12a421a851b0f3a 0x10d60e381f48863 0x10c228dca8b06e1)) (q (w 0x1ab472b44318a06 0x238e21884048f3b 0x275e36383a717b5 0x193259bc70d0f81) (w 0x177451d4bdb84c6 0x10fc1d44a3b8b16 0x17fc66d4be58072 0x276c30f4cdb913a))) (q (q (w 0x32324edc3810bfe 0x14c3f14c8d81b6 0x3d6a678c0c1005e 0x8b412a4d218896) (w 0x12c408e42558626 0x23427982f69ae3 0x1bac2f081c71286 0x175c2c585f289e7)) (q (w 0xeb40f181a3011a 0xf8c44483ef0caa 0x29324a1c07503ae 0x78c32d8a4d8346) (w 0x36866dd84469b3b 0x3e0a51cca390251 0x13946f54dbb8da6 0x1ab436989eb1bc7)))) (q (q (q (w 0x37de07c8df69bf7 0x383647f80771215 0x2ffe261868717fd 0x14ce29c840d0a65) (w 0x14e637583d3102d 0xb841ae8bdb0b9d 0xa6c3758f010592 0xb24172876a9c23)) (q (w 0x98c17b4e418536 0x1bac0e6825b1c9f 0xf7458b8e109ca3 0xbdc23383130036) (w 0xa6c2c586eb11c2 0x82c00c80130d92 0x31c25884ad0d3e 0xb22708c4b3019a))) (q (q (w 0xc4e14d831305c2 0x395e31083cb0035 0x16bc2d5843d0752 0x3c0457c83330576) (w 0x34364858b0dd6 0x12c4256869f0416 0x173a259c4b3019a 0x31c25983131c22)) (q (w 0xc4e364858b0dd6 0x46400d8b1707b9 0x173c17b84671532 0xc64382801311c2) (w 0xa6c18986a913ea 0x6436486eb0b16 0x395a259c20b0422 0x29dc2d785ab087a)))))) (q (q (q (q (q (w 0x3a40608af9057e 0x1c1418c84b31c82 0x1aa418d86ff062e 0x162c375820b0626) (w 0x1c1a189c6c90536 0x1d62259c41b19de 0x12cc00d87058e02 0x3a40638a770d52)) (q (w 0x8e430b82cd16ca 0xb0c2d785ab087a 0x1bac0e682190326 0x64364829b0b16) (w 0x185c5ed44b38626 0x86415f87410b56 0x394417b82f30d52 0x1b2414d80c1018e))) (q (q (w 0x238423383130032 0x1bac2c584b30b9e 0x16ac11c82cc962f 0x6a708c6c90326) (w 0x1aa43ac89d10dfa 0xbe408c80cd07ba 0x3be47528af31ca2 0x119c58b8e110432)) (q (w 0xc4c25988e10b9e 0x162c37580130032 0x2c12066c6c90536 0x106c1668219096a) (w 0x16ac1ee8a770c2e 0x1b2400581971dce 0x32b475585a88627 0x19344e486131de6)))) (q (q (q (w 0x173c03083d91ca2 0x1bac29c81d111c2 0x162c16186c90536 0x1f8c03b87fa87b3) (w 0xb321ecc0cd07b2 0x29e453b8e511392 0x162c1ec81971dce 0x21b21ecc6c90536)) (q (w 0x12ce0b3816b181e 0x1dc48043d987b2 0x12ce25988708fc7 0xb3431083330431) (w 0x16ac53b83a51c22 0x65c77383130b5e 0x96c0b481d106ea 0x162c37585cf0b9a))) (q (q (w 0xc4e06686c90536 0xd7429289c918b1 0xf6466986fb0c82 0x1b2414d858b0586) (w 0x14e41d442c38626 0x27142d5819717c6 0x1aa425a84150c42 0xa6c2c586eb13ea)) (q (w 0x18e416180cd0d92 0x14e41b943d98626 0x38442d7803d14ee 0x1b2414d858b0326) (w 0x198c2d44525819a 0x1aa425a84150752 0x18454c82f70632 0x1bac29c81d111c2))))) (q (q (q (q (w 0x334364829b0b16 0x1b644e346fb8626 0x1bec3fd87f30fce 0xb0c1898623019a) (w 0xf6629283d90432 0x16ac1d286630c41 0x162c1ec81970b5e 0x149416183130d92)) (q (w 0xdd477383dc8587 0x190c72888e100c2 0xa6c2c582c3039a 0x290a161c313019a) (w 0x12cc1d689771c7e 0x37bc42e88591f5e 0x188c161816902d6 0x1bac2da858f0626))) (q (q (w 0x3f1466642c38536 0x32c2189c16b10da 0x36bc00b43d98d92 0xc6435484ab156e) (w 0x172c1ee806105ee 0xf6410c86c90536 0xb0c189858b182a 0x1f621ecc63b0dd6)) (q (w 0x65c3f084b39796 0x198e0e881a302de 0x1bee2d78a4906e5 0x74437d8d770cc5) (w 0x1b2406683d90ba6 0x1bac16183130b16 0xdd40cb86fa87b3 0x162c2e785cd03a2)))) (q (q (q (w 0xb0c18980cd0d92 0x8543fc46638dd6 0x1b2437d819710b3 0x384426385ae938f) (w 0x1d041ae86a90326 0x18472882f71532 0x162c4e381d111c2 0xc4c06686c90536)) (q (w 0x131e33186eb0586 0x16a433285090801 0x14e4773839b06ea 0xc4c33184c707b2) (w 0x1b242c586eb0586 0xf9c4e342c3819a 0xf3c1cd8fb10a0a 0x1374066858b0a72))) (q (q (w 0x68c5e543138586 0x1f641ba87e115d2 0x271c0b7818d032e 0x162c16180cd0df6) (w 0x1f621ecc3130d92 0xeb41bd89ff12e2 0x21542d785cf0cce 0x5ac4368e371f5e)) (q (w 0xf64007816702d2 0x1b24375858b019a 0xf6c40b43138626 0x18ec31043d98dd6) (w 0xb342d580110666 0xdcc01e8be3074a 0x1f821f3c6c90b16 0x104c20c84b31d0a)))))))) (q (q (q (q (q (q (w 0x16bc0b7819702da 0x149410c89bd07ce 0x17347d781a3039a 0x1bac2da85d31aee) (w 0xc4c06686c90536 0xf9e2c582c307b2 0x73475287230c41 0x26f425782190d52)) (q (w 0x29dc1d282cd0022 0xdd40cb85af0b56 0x1b2414d86eb0a4a 0x162c1ec8313019a) (w 0xb0c1f383d5079e 0x59c5318d14819b 0xf9c1e780cd001e 0x162c16183d90626))) (q (q (w 0x5ac43640cd8d92 0x18641ae870682cf 0x5ae20a83190c3a 0xdd469d82f91199) (w 0x17641ed85c902ce 0x3f5c46642c3819a 0x3342e485d90536 0xc8463088388627)) (q (w 0xdec2d885fd0f3a 0x249c189892913fe 0xeb4364829b0b16 0x222c0cb85db11de) (w 0xc4e06685dd0bb2 0x3efa1f3c4af13dd 0xf9c259c011074a 0x1bac16181970626)))) (q (q (q (w 0xf54364829b0b16 0x1b240cb84b28587 0xae447d87c08627 0x11d44ff888f0e1a) (w 0x230435883ef07da 0x202a15cc0b906f6 0x2f742398447012a 0x131e24780b48967)) (q (w 0x131c40784b31009 0x1dac13081370aa6 0x64c15f89990432 0x1bbc18c82b90b62) (w 0x109430c8089068e 0xbe46a586a919a6 0x34ec08c84b10036 0x1bac1f3831302da))) (q (q (w 0x176c364829b0b16 0xeb42ec81670bba 0xf541ed80cd0b92 0x335c76642b98586) (w 0x202a259c29b1a76 0x59c2e484b305f2 0x12ce37580cd0bb2 0x1c1c1ae81931d7d)) (q (w 0x1dac6a586a9025a 0x1bac08c84b101ca 0x59c364829b0b16 0x2522292c0cd0bb2) (w 0xe9407585b10882 0x2542928375032e 0x59c364858b0966 0xf6c06685c90bb2))))) (q (q (q (q (w 0x3bd451c44b3882a 0x10dc16680d3005e 0x16c4575815f0c3a 0xdd43548197074a) (w 0xbe407b811909e2 0x162c37582ef05ee 0x17742ed86c90536 0x3342e485d902ce)) (q (w 0x149615c84b307b6 0x154e0178ef51015 0xddc2a98a7d0599 0x10dc0b586a90962) (w 0x1bac2d1815f0c3a 0x1774364829b0b16 0xf6c06685d902ce 0x57e29282b90966))) (q (q (w 0x1b240cb83a50b61 0x12c439d86a882d7 0x1bac0af816b02da 0xf6c364829b0b16) (w 0x149416182b9082a 0x187404c823c82bf 0x34ec7668a1f0326 0xbe41ac876f06ca)) (q (w 0x57c04cc6c90536 0x17640b386eb0a4a 0x16c20afc0cd0b92 0x2cfc01e816b9a72) (w 0x34ec766819715e2 0x1b2414d858b0dd6 0x3342e485d902ce 0x2c6058880a8587)))) (q (q (q (w 0x6c1b2c7050d51 0xd92259c29b0962 0x12cc1ba8011095e 0x1bac0af82c305f2) (w 0x59c364829b0b16 0xf541ed80cd0bb2 0xbe4461415f8572 0x26416142b99a76)) (q (w 0x230c17c8bcd1aca 0x57c15c8375032e 0x59c14d86eb07b6 0x26606685c90bb2) (w 0xbe454a811f05e5 0x28c208fc29b0dd6 0x3594179876f0182 0x1bac46182f9023e))) (q (q (w 0x17640b386c90536 0x57e04c80cd0b92 0xd74383899d1f09 0xc640b3829b1462) (w 0x2cfc01e8a4a8573 0x47c1ba819701d6 0x324435482b90182 0x2a5417983dd0836)) (q (w 0x1b2414d858b1aca 0x17640b385c90bb6 0xae604c86eb019a 0x1b2415d834302d5) (w 0xbe404c8fa082d7 0x242204cc15f0572 0xae647e815f80ee 0x261c6b28359143d)))))) (q (q (q (q (q (w 0x47e14d82f9023e 0x59c2e48099119a 0xb0e36480cd0bb2 0x2f0204fc09f1de9) (w 0x1ea41c980010056 0xc663cd87910f06 0x2f7423b8475186e 0x231403a86d313fe)) (q (w 0x47c161887b1182 0x1b242da858f05a2 0x17241d685dd0bb6 0x12dc06685d902ce) (w 0x1104008411f8132 0x1b244eb8f2b0a3a 0x13642a781368587 0x2e8c40185270742))) (q (q (w 0xb0c1ba81191af6 0xf542548c4b0d52 0x1bac04c811f07b6 0x59c364829b0b16) (w 0x2a1204cc0cd0bb2 0x1fe208fc0990a06 0x110469c416d82da 0x65c79582cd0e42)) (q (w 0x2f6a161c6c913ae 0x175c6a5846b0e7e 0x1bac08d81d10a02 0xb0e07882c286cb) (w 0xd94161811f02d9 0x162c37584a90d52 0x3342ec86c90536 0xd04166411f8132)))) (q (q (q (w 0x393a0b6c6c90326 0x1bac10c8f0f039a 0x3342ec81670536 0xcfc09b42c38132) (w 0x149c1618193059a 0x3a414d8d7b1746 0x162c37586c914b6 0xd965798f0e826f)) (q (w 0x2ebc518832d143e 0x1b2414d86eb05f2 0x26406685d902ce 0xc5c1b282188727) (w 0x59c14d89871462 0x3a404c80cd0bb2 0x162c37586c914b6 0x23146de88d08883))) (q (q (w 0x188c0b38a7b08d7 0xe4c04c82e50bae 0x176408f813701d2 0x1b2452d8317019a) (w 0x12ce220858b0dd6 0x12cc11682370159 0x175c237800d0112 0x162c375844105ca)) (q (w 0xe4c40580130132 0x176c2ee813701d2 0x15f404f4137819a 0x30d426c85430a8e) (w 0x4dc16685a50326 0x1764364829b1016 0x4c2ee8089095a 0xe4c00680cd0bb6))))) (q (q (q (q (w 0x1c0c53d409f81d2 0x64c51182cc826f 0x8de364829b0412 0x8dc78785c7026d) (w 0x59c2c586eb0e06 0x8de04c80cd0bb2 0x3c3c0b783170599 0x1bac0d185c703c2)) (q (w 0x26406686c90536 0xe9c6328e04862f 0x74418b87e50416 0x1d411b88d1132a) (w 0x176c462887b1182 0x27c08f80cd0bba 0x1bac2c5829b0d52 0x153426c42378d92))) (q (q (w 0x8643218ab7182e 0x1bfc0b6853f1e1e 0x17640b382370dfa 0x1aa408f8099019a) (w 0x1b24375858b0536 0x323c6b0880a82db 0x3d1211bc3451a72 0x16c411b83131e2a)) (q (w 0x2adc0b386c90576 0x36f446242378956 0x190c11b82cd006e 0x864311864115e6) (w 0x162c3758f0f0586 0x17640b386c90536 0x47c25b8099019a 0x347a11bc16d013e)))) (q (q (q (w 0x27c405882917ae 0x5b6208816d0956 0xaee36481931b0d 0x4d20b6c39302d9) (w 0x1c0c1ae82ef057a 0xa6c37582110c9a 0x2c215ec1d102ce 0xafc2d88437088a)) (q (w 0x14c02c8af305f2 0x29ec16182191ac6 0x104c0e885d7057a 0x1bac0b680f101de) (w 0x17640b386c90536 0x104404f8099019a 0x162c1d082bb082a 0x287c0c98b648163))) (q (w 0x2dca0b6c6c90ede 0x234431f87411e4a 0x188c7d188cf12ee 0xa6c131816d068e) (w 0x2c42ec81670d92 0x162c37581d10bae 0x98e066811f0132 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,42373828169301139768269101795583901829),(2,10847144930335655264275),(3,905320292661993605),(4,220453289377796),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(16,26391030702085),(20,1747423596542001192),(22,936845489248256133),(27,139649050722388),(29,1031441426146369684),(32,59243416400319521383055493),(45,13825794191),(59,712789),(69,109962438246537),(70,1071984270166769830),(75,71334740861516989435453573),(76,1040457421360128181),(78,972894630655205523),(79,8523427203478751453331),(88,8523427203480227864757),(101,47833453944854),(102,1044962122512392373),(113,26297235908875982630600708),(126,8449500604049652498486),(134,14647246270964299276292),(135,37783211962496406251806761),(137,999916229224898717),(138,970580657911900948314630455302),(139,4353823444802960957447),(143,8523427204580276363445),(151,75566055071188231870718099),(154,619035913110468662295442718866),(155,631425288654138442612059979938),(163,11953940565911451246596),(174,623995533130310267332200112324),(175,131955757547605),(176,9076653871010986516646),(177,66498890031566697129222185),(178,1031445275377049801),(179,1966243),(181,4868345349726229568531309205561501),(182,69218124476438118428688546),(191,10773132750418941878276),(192,10773348923201055662084),(193,10773348927599370608644),(200,828761848849604741),(204,810742502202318980),(205,391847804814934023),(206,1026915284316102788),(207,2069021200181584978961069907263492),(208,1026919682631049348),(219,17531416839961858464342022),(220,10847144912193109426215),(221,10847144907794660253702),(222,10847185470978571689990),(225,1040433780048076967),(233,819750800968704134),(234,1035923583082487942),(243,2535452245765937192140834678652932),(245,572019281995743291),(246,122604070346807),(255,9335079421529151479956),(257,8892375597402300137668),(259,558479892791279660),(262,8449599696438547423365),(263,4612235521361185570893),(265,554007632735428646),(266,80273342496881),(267,30829748429675369062522886),(268,102266259734690),(272,4280108551390592573478),(276,4612176961917619044372),(277,1108005919353659542),(280,8892371093803612315844),(283,4685803659363912854071175019856020),(292,292187097019033137788999819302),(294,8117540287063462060180),(296,2353007127724150102341988797956100),(298,105016045478050),(301,8781695141208258961583),(305,69823915650902330086695047),(316,869296994543485073),(332,69826371084375),(338,7748474768760792842387),(344,32988905898004),(348,131955758366832),(353,69823915529300741966889110),(354,846777897163456660),(359,17046683772),(361,37783101282028116576337973),(362,35667370426246371828293687),(363,34088551759894),(367,531454996156563478),(372,1031442526463664276),(373,9076770979996205965447),(374,855785096552431766),(378,6936804533563372576901),(390,37783211994021603106471980),(393,76473007717344430653874309),(396,16949685410072639938180678445359767560),(397,9076897086833086128283),(398,563017031214342189),(404,119860593524892),(412,8855504620655411175605),(414,16980090932),(430,1148522920622260386),(433,55617339782623201728381015),(434,40878446674040993311452647335264641196),(436,74356059173768196061970594),(438,73752555643291296035217556),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(450,4280099528798711742469),(451,981897982156013608),(452,17114333296),(455,572024230805094463),(457,8523427192483635175572),(460,91816133959750),(468,954875284611965060),(469,4612240024960007438397),(485,9076883578784056991945),(491,41875550220003123598859819346625101957),(492,8560329705974398378119),(494,963883583378350214),(495,1035941177416278150),(496,1035945575865442438),(499,76473634987712128990503090),(506,954878033323925636),(507,544758000333999643855835906182),(508,36876591452319023630835731),(509,4685981960860659916841),(510,1139527816062607517),(511,56628540219439),(514,106114952708148),(519,224306412503116),(521,923326993851793540),(523,287229897544357175335179165702),(524,932334193106534532),(526,4612194981816908292169),(527,986377388634980484),(528,531481387455733807),(529,119860593524899),(535,55617340012335922936791142),(536,968391029953650740),(538,70126220757666046120591496),(554,38387453479846891496267846),(556,9076626847213796114495),(557,572019280922140745),(559,990910679572979859),(561,932341889620869256),(562,9076770979996205965462),(565,139652339597422),(567,16040190086),(584,8892253978219175354504),(587,314470623664994976676645617668),(590,4612109407376003186714),(595,14757823148216879308818),(602,981902380739747986),(607,563000536661114948),(610,50583239688212),(611,923334690366144648),(612,8560329707622524969126),(613,29140346839060),(614,70126220802709739915255944),(617,990910679573102740),(621,531458844581601302),(624,9076784491345179459719),(626,37783285817035493674246214),(627,51682885550102),(630,46733271195701),(633,596759038545220537671904321705),(636,999917878962077846),(639,118211393167510),(649,35667591764660558150385714),(650,999917878961823879),(651,76169447894175792334078006),(653,58337681387912967446872221),(655,56826376417833354746019980),(656,574474002033400409435856822470),(657,846763051743076492),(665,191323345494100),(667,17114234932),(668,8560329705973458854023),(671,16980287575),(684,1002769819569781271139243696149),(685,563012082606710829),(693,1148538865957093530),(699,572025879736918108),(708,222108194734179),(710,15436906723),(712,1819484489450373164),(713,35062575457030233252995092),(717,454917444139032612),(718,37783212016544552132837412),(720,8043748802220925706402),(723,2535548814156867580247910194921476),(726,1062977070777794724),(729,314454301432251563378183651334),(731,247613700187344257582085865478),(744,4612208498112274735177),(746,8412688192242479177875),(762,572025880341037166),(763,508950742452011053),(764,1787975784867209222),(765,62129789706317),(772,980486898678163469707078221865),(776,30829748465705265861550086),(783,454910297112125460),(784,1135039063399170220),(793,906210496653208166023113195598),(795,38085258954455229361668140),(803,76775645059170552631640265),(804,1144046262788341934),(805,1080995317645164718),(814,4169450593401734242312),(821,2787925302296982284059550938786404027631575174),(822,8892402627796626940069),(825,508962288800735305),(826,69827377872959),(844,98966516703367),(853,923324245207040133),(865,4280131069390273093677),(899,1144052860663316666),(901,1135026966891733116),(902,218257957208073),(904,2535581007851702181247616450461702),(909,68726725247036),(910,12953288830),(911,9408884439714182652111),(916,172882718493962758847562259167171942858756),(918,15089900570890291265540),(923,69826371108926),(924,55530236723205),(930,1031427681043259561),(934,106114952691764),(937,8456732784),(941,213856219611140),(942,8523276326),(943,216055242866692),(944,218254266122244),(945,4612100396326377136148),(946,213858904293420),(947,222652312633348),(948,224851335888900),(950,2656511300495478931460),(951,869299743725289634),(952,106114147401768),(953,531481387455406087),(955,3219749),(956,3252517),(957,37936372719621),(959,3350821),(960,3186983),(962,3252519),(964,3350823),(965,216057927548972),(966,14646976032994075500562),(967,217707194990636),(968,213861052039244),(969,222105241501740),(970,224854020571180),(973,216060075294796),(974,69827377856572),(975,125357278593124),(977,626473526762809314453939830934),(979,47831507435527),(981,8523427204579471057065),(982,3252549),(983,3318085),(985,9335178535360133824573),(987,3252551),(988,3318087),(990,222657145061452),(991,218259904036963),(992,217709342736460),(993,224307217989731),(994,216060880781411),(995,3318097),(998,3318109),(1000,1071983720276877513),(1003,69825901027369),(1004,756685010740740136),(1007,67625804152854),(1008,900800198816596040),(1009,139652204838999),(1010,105562915258500),(1011,1134987379439861884),(1017,1143994578694602878),(1021,963850593599782998),(1022,819735405523927094),(1024,490936345016475718),(1030,8523251547150365327510),(1039,1085493418573504648),(1040,382846104058011670),(1045,1035908187637710950),(1051,74356059178275094828253334),(1055,30240126844950),(1057,9334876759545986842757),(1059,4990067045656777596600438381658295),(1060,810728206269186100),(1061,37782916814587380084842549),(1063,572019281996062758),(1064,261235719509737512),(1065,1031445275242807497),(1067,120960709157065),(1068,131951194325124),(1069,7969961830873688367239),(1071,139102651064468),(1072,4612194980716322824245),(1073,544758907139085352216846114964),(1075,2576175538829833489089161882615852),(1076,14647106647829904506884),(1077,8892362086054467592393),(1079,139103724535895),(1081,887268506998317097),(1082,19276098101260002734855728285442482217),(1086,486444288650321940),(1092,43985364615209),(1098,9003042556542897758381),(1104,62128782958640),(1109,77078282130749907755303060),(1115,8412530535465772695652),(1119,454900949786730537),(1125,33853243714465441887322120),(1129,69823878703367138647023751),(1130,287220224957064504800886964228),(1131,287220224957064504802296365062),(1132,65289853477490068022427795),(1133,8892362086603417518213),(1134,4612194980714644938793),(1135,563017031214735420),(1136,8560329705973257527462),(1137,968391030826500148),(1142,55617266090229096805867612),(1155,454917444139106381),(1160,252556090025577527100190015492),(1164,558497487125069900),(1168,1040432131384615062),(1169,68725584339004),(1170,8117540287063797563573),(1174,4685981958111276752969),(1175,572025880072405054),(1176,69827377741879),(1177,62129655373895),(1178,999917878827942045),(1179,222656809050118),(1180,4990044759106894469259077324824638),(1181,46733271162933),(1182,9408812373322977894601),(1183,4353895510643671613462),(1184,463922444504735766),(1185,4990067045656777078623250791563305),(1186,869275001425002620),(1187,32989040254996),(1188,8117549263472565567628),(1189,67624126308374),(1190,8523595831),(1191,51682885394454),(1192,47832917008437),(1193,70124486754715918436475046),(1194,1148536666665402518),(1195,69827377725500),(1196,73751411787513494880026761),(1197,47834259308599),(1198,72846303919357355160314006),(1199,7969952822025367494789),(1200,531485236082286662),(1201,33854018585810625662386222),(1202,10847144917140509089798),(1203,68726255427661),(1204,8523368657784919367830),(1205,572025880072536158),(1206,88255274563518880117227524),(1207,572022031244836947),(1209,9002984002601856114889),(1210,1148536115969572999),(1211,69827377872958),(1212,968391031363379333),(1213,869296994543542434),(1214,30240126828564),(1215,9335178535359059820653),(1216,3320765255823988736044),(1217,382843355748802580),(1218,9002857885867424587923),(1219,9002970478057333629075),(1220,4706053881015717925524559109341236),(1221,77075810226508334890238102),(1222,999920078052466833),(1223,9076653869361651695763),(1224,292188005152419547238335954948),(1225,563000536661000252),(1227,8560262140434176327816),(1229,8781695141206178586793),(1231,7121298996998146695318),(1232,522474188402360356),(1233,4686036006804967432233),(1234,572022030171070526),(1235,950360688727212182),(1236,9335052421375286984858),(1237,486444291267928132),(1238,572019281996005438),(1239,69824827285557),(1240,55531042119757),(1241,572008835561537558),(1242,7932928714643804045462),(1243,572025879736934463),(1244,995399429887311988),(1245,8560320698775009566884),(1247,4280059002999605207060),(1248,69826907979835),(1249,31131979875570177766735876),(1250,623995533130310267332200071364),(1251,4868352778273971378819967776604294),(1252,1139514621721690274),(1253,522450545815232548),(1254,30226466255621554296102916),(1255,37783212016548400624795684),(1257,9335097462319832735908),(1258,531458844581601318),(1260,463926291520200745),(1261,37783212016544551260463124),(1262,68726255394893),(1263,75566866777478066511241399),(1264,74357940935341591244529847),(1265,17114251318),(1266,4612194980714175078420),(1267,64382089111547529435299997),(1268,17114824828),(1269,69827377856604),(1270,522471988305362964),(1272,1026930679088848965),(1273,8855464076159572877366),(1274,1148555905367113890),(1275,454914145604223049),(1276,1067421839351775324),(1277,414377898519330836),(1278,8855464086055177527368),(1279,40136872591401),(1280,8412616116498780954676),(1281,8412616117598292582454),(1282,4612235521359776161861),(1283,81919790981188),(1284,9002857885867559002276),(1285,490917101146767368),(1286,860257356004376686),(1287,30575955898485086596765260352919887942),(1288,68725651431484),(1289,554006529867948052),(1290,91820294275113),(1291,4353927053983474966566),(1292,563009333223923732),(1293,8523296573793340145704),(1294,37783212016548400625057860),(1295,869298644079460514),(1296,851279847053607069),(1297,105565801324718),(1298,8560262142083442729029),(1299,495452589698629654),(1300,454910296977907782),(1301,2353039319001465177594694065405998),(1302,4280027468455894876180),(1303,382843355278901268),(1304,9002839869819446468756),(1305,46732801359908),(1306,98966516178965),(1307,88255274414892394825711620),(1309,1139537714687090857),(1310,887272903971323924),(1311,14315123807345938309124),(1312,69825297104947),(1314,604184865207614355043260899365),(1315,3763527634444456624148),(1316,8560320698775009263749),(1318,9076843046387409870887),(1319,563017031214735452),(1320,454903698095988777),(1321,7674638263315883761806),(1322,69827377479703),(1323,968374535534575763),(1324,454903698095939622),(1325,75566940623001156706558099),(1326,1040437078246473768),(1327,1108007568553975958),(1328,364833905914200072),(1330,41875631347165658016303800393506390149),(1331,9002984003701568995476),(1332,68725181653069),(1333,105014636109975),(1334,40135395975206),(1335,5172586432544360533714927474507909),(1336,69825901289545),(1337,68726255132717),(1338,572024230469492830),(1339,604184865318429938479321612437),(1340,14362534021),(1341,631419243840446821342454792354),(1343,1040450275608510671),(1344,1108005919353659590),(1345,9076770979995400183955),(1346,972895730301067411),(1347,572024230805119023),(1348,47832715681845),(1349,869298643609600157),(1350,9003042556540749717573),(1351,1130507972356915350),(1352,8412616123095850827796),(1353,628947897750361596845895565510),(1354,9076694401758298259591),(1355,8560262142083442728969),(1356,1144046262788087982),(1357,38387490413869084560539692),(1358,454893802491289620),(1359,8449437547607555735699),(1360,1004372544080191591),(1361,69827377684535),(1362,4686027002355162865734),(1363,8892303531561723437192),(1364,9076870067985173766183),(1365,1076480171736342663),(1366,563012082606833700),(1367,1144052858179518559),(1368,8523251547150365376687),(1369,534855084039827981211637301380),(1370,2555860939762476901350322098241609),(1371,1031444175731146949),(1372,896281203945783334),(1373,69827377741886),(1374,69827377684542),(1375,9408708773487305965734),(1376,846777897163235461),(1377,846777897162416149),(1378,16913170549),(1379,5111771407403501709985381642215557),(1380,8855401035659521876039),(1381,463918595878494230),(1382,9076843046387410083975),(1383,999920077985415369),(1384,4612235521361185718349),(1385,122604070346814),(1386,572025879736934494),(1387,73753035317191151377784965),(1388,572022030170824763),(1389,1022420481855627428),(1390,207990551248609640026606813188),(1391,4685981958111545188425),(1392,1067447680156934276),(1393,1085495069048594558),(1394,986407080079966358),(1395,1148536666665304214),(1398,105011884302423),(1399,8523224525002509566087),(1400,8449437547608159715461),(1401,9076874545743393079471),(1402,9076626847213997645974),(1403,3763586205431351590988),(1404,8523251547150365401238),(1405,70126220906302428157116551),(1406,105011884302430),(1407,122608365330557),(1408,936857034120347781),(1409,572019282331623472),(1411,8523368657785120546951),(1412,1085464276951466120),(1413,8117414159882394960005),(1414,56631627399206),(1415,1148524020133961878),(1416,5172633490890096238072543470485671),(1417,532369834232725859626782916743),(1418,9408695262138332397718),(1420,9076870068535266418886),(1421,604184865318429917036764512392),(1422,7969930299079092404295),(1423,309519165997544756919897989124),(1424,9298185943824139460677),(1425,572013783632502857),(1426,140200551833772),(1427,119990241451739539671531524),(1428,16624611785777595736539140),(1429,8855473082259450224692),(1430,9371972920119111884869),(1431,1004367593928802326),(1432,2535605769372903064914503280435204),(1433,32988906012692),(1434,16913301621),(1435,3320765255824995139593),(1436,572013783363928119),(1437,31133455808768451700654089),(1438,792713258406576209),(1439,9002857885867424759941),(1440,14315051745353585434628),(1441,8523413693780588830886),(1442,564567155771016743521914953876),(1443,563009333827960868),(1444,3136320334185749331972),(1445,40135865737236),(1446,218256749289476),(1447,64875347238962),(1448,4685981958111746252841),(1449,64079746868077093224218708),(1450,495452590638030889),(1451,69826907979831),(1452,1026935627428962436),(1453,522468140417458196),(1454,8412697195593711812805),(1455,64875347238931),(1456,274751466596843564),(1457,47833655091220),(1459,531470389923471382),(1460,60480052543558),(1461,463924642386993193),(1462,4353895527687108616233),(1463,73752592536779443454517405),(1464,1139528917520589001),(1465,119860593524928),(1466,454910296977907753),(1467,33854018585804027250196524),(1468,4685756755037546512428),(1469,7674750854955835465861),(1470,9076667383459068944534),(1471,1783487578738401321),(1472,574474002033391393988452622470),(1473,9371914363979785339006),(1474,4612208498113348649028),(1475,572025879736918076),(1476,76170739305852197136924732),(1477,27203708975712865108738092),(1478,27203708975711765798486060),(1479,56627600588807),(1480,564567156693471051244407005341),(1481,9335043411426850447508),(1482,37783285817029995511898167),(1483,563013731270230075),(1484,9408965508355497582782),(1485,283753167957860360),(1486,4353940564784772931625),(1487,572024230804594735),(1488,504452641725202508),(1490,504435047391412268),(1491,4280131069388460826629),(1492,314472437422483618816598573094),(1493,8523395679932775022793),(1494,8523538487),(1495,9002880406064719110292),(1496,9298127387684947132540),(1497,571997214854559987849058746409),(1498,1783494178157273166),(1499,30225949719762040749342724),(1500,463901001746030614),(1501,531481387656945711),(1502,522476937315917860),(1503,59380540940324),(1505,106115557138556),(1506,9408663734191759081622),(1507,11953868506667541897220),(1508,522476937315917892),(1511,16980353216),(1512,522473088353935396),(1513,508966136889843753),(1514,9003051565391419875492),(1515,121509860868253),(1516,75566940623003356736667826),(1517,1144046262788145343),(1518,43985364631593),(1519,64877025083411),(1520,563009333827764284),(1521,108312969494662),(1522,116561655931021),(1523,77078097897519443577839794),(1524,55528558764037),(1525,1040449725718405270),(1526,14646962515047495122948),(1527,454892702778335252),(1528,7932969250889076744342),(1529,76170185763930494244798588),(1530,91812442480648),(1531,90714608631849),(1532,56630687899667),(1533,68916446482412814499717262),(1534,1085494519158989007),(1535,35062575393970490674806804),(1536,572022029969711126),(1537,1144020420103487600),(1538,572022031244574779),(1539,64874877435942),(1540,5172623584951930333818784113606856),(1541,16174809214),(1542,33853944789827131569438764),(1543,1139543212379906212),(1544,531458295094239270),(1545,563013731270484028),(1546,8892375605650314944687),(1548,9408947493957323702462),(1549,7969961829224622252167),(1550,65289853509026811628535944),(1551,91811972677640),(1552,22541464928263),(1553,959372835784401053),(1554,463910897484898340),(1555,1040453574143418569),(1556,37783101318059662709833774),(1557,70126220906306276918108296),(1558,72846304000439192561197192),(1559,604183655912936430039030988932),(1560,508967235126427693),(1561,74357129233564152391712914),(1563,7919591511),(1564,118211795656861),(1565,9261364504478491115668),(1566,14462706768234515324934),(1567,9076798001593969074199),(1568,70126220933327874010955926),(1569,55617265986633109827395657),(1570,117110136283270),(1571,1080983771162443888),(1572,4280131069392286523469),(1573,7859209291242790887558),(1574,495452590436966473),(1575,70125667467949770584162437),(1576,70125667463443971732283528),(1577,609136625549358428175966994566),(1578,8560262142083443769477),(1579,69823399124061015743299636),(1581,8560329651539981877303),(1582,65289669010057028514799751),(1583,67103352950434537419497510),(1585,7969916788280344584325),(1587,8191327264457543311495),(1588,968389929234120836),(1589,572025879736737840),(1590,2720990398097323848936888302560629876664213508),(1591,119860794826885),(1592,15053002578593220976646),(1593,36876591452319024235061298),(1594,4353895526039519092809),(1595,563005485335814217),(1596,14646949005897947717636),(1597,98531217821736868141146180),(1598,807172572984494191654445105224),(1599,72544035489869417180225588),(1600,531481387455881295),(1601,864784046986764425),(1602,119989577323913041765015622),(1603,1148524020133961863),(1604,69827377872951),(1605,722992045518114597826852093956),(1606,216057591799814),(1609,8449568153646822473861),(1610,3732416503301393357200823033716806),(1611,563012082741321796),(1612,563012083211083824),(1613,1139529467276009619),(1614,4612194980716322824252),(1615,454910296508121096),(1616,609136020532996765652469596297),(1617,4990042280206309504225034221305990),(1618,4353940564784773193801),(1619,463922444504588329),(1620,47832446959624),(1621,604183654732200676539210301572),(1623,9408699766837807055016),(1625,56826302738913760392159305),(1626,792713258540793937),(1627,9003096605238333579428),(1628,572025878461734974),(1629,9076770979996407218326),(1630,6678478045741919027240),(1631,1148538315932745878),(1632,69827377872991),(1633,531454995955236871),(1634,572019281391935567),(1635,609133602681357485810545123411),(1636,563012082607079492),(1637,161084493905996),(1639,139102651064516),(1640,743162665241452636),(1641,77078356151936474907336882),(1642,119860794826887),(1643,8449437547608159789189),(1644,54432000286740),(1645,4624884620054569099926358079209492),(1646,10846928735012546469897),(1647,522469789684899860),(1648,1031441426750709908),(1649,9003002018649834406021),(1650,64877494984723),(1651,36876591371247083512586293),(1652,8117540287063193264261),(1653,16980017204),(1654,4612235521360849969229),(1655,9408884439714182586569),(1656,954846144130785364),(1657,807167736395659413863899660294),(1658,8781695141208057897161),(1659,9076870068535266394247),(1660,8523368657784918950023),(1661,70126147096801536703266948),(1662,27203967239142594794635270),(1663,8449581680390569533588),(1664,563013729055580196),(1665,139102651064453),(1666,105011279749170),(1667,1139529467276443796),(1668,64875347238965),(1669,4686036008453630820404),(1670,8523276341),(1671,9076798002144061571207),(1672,1080994217999245484),(1673,1040457422433755271),(1675,17531453724441157293981700),(1676,562982942461566996),(1677,7859123709654858776628),(1678,72846340893922941463986312),(1680,531481386717683791),(1681,999917878291013789),(1682,572025879736934462),(1683,572025879736934455),(1684,8117436686676624883860),(1685,67103352950426848959185046),(1686,1031445275242733716),(1687,9003002018649833898131),(1688,2535603286540910613948541442342918),(1689,8449581680389965119635),(1690,6715425560590581162036),(1691,4686026980362446815276),(1692,1135039063399170237),(1693,968375087236694163),(1694,7674768869354344947848),(1695,224855832305670),(1696,1062977070777794597),(1697,4990042282019735149658621567631494),(1698,9076622340864584368191),(1699,9076798003793396162710),(1700,8892375597402300121224),(1701,7932955736241568268438),(1702,13503584177088541343783),(1703,8449599694788474675347),(1704,4686022498755535159343),(1705,9335178535360133562461),(1706,8449437548707872800916),(1707,382836208453361669),(1708,98967322140813),(1709,4706086069875033720009534223843460),(1710,563017029335531597),(1711,69823657410009289765077124),(1712,923324245609709713),(1713,1144046262788145329),(1714,8523251547150365376678),(1715,13503584176538181550119),(1716,591805464962424588981524570308),(1717,7932987261437885997188),(1718,1837528577726980174),(1719,999917878962077875),(1720,968389930576437382),(1721,106115086925878),(1722,5131922579947303091869184766943368),(1723,1040457421293019305),(1724,1842018980395655174),(1726,119860794368133),(1727,558508482577014832),(1728,4279883343371408932869),(1729,69826907922514),(1730,418877101442629640),(1732,64381498707634834069553192),(1733,563000534513369133),(1734,131957436235919),(1735,604184865318429918686031954053),(1736,69822679662614),(1737,74356059178275094828277929),(1738,17047142519),(1739,531479188164239382),(1740,9408884439712303341743),(1741,14362787959),(1742,4990047236500343860770863308939272),(1743,30830486416546749686530052),(1744,40546241087151246336802813209816236200),(1745,572019281996005431),(1746,572013781216206870),(1747,38387933023129165116063788),(1748,631419546256301607894142754978),(1749,1148536116573946006),(1750,62127776063527),(1752,39035414544391),(1753,252555787978608090124245843972),(1754,999917878961578119),(1755,2353039319001465177594693394219044),(1756,127008291610825),(1757,17047404663),(1758,8523726935),(1759,77078245444448234050519202),(1760,572017629976780822),(1761,16980181064),(1762,38386900045993434027507756),(1763,454917444138770437),(1764,19275996689211984476503616796328575020),(1765,1080990362929848399),(1766,30829305680793252013326340),(1767,2140029502323630850052),(1768,4353895526038042361863),(1769,277332120254906584634660798468),(1770,69827377897575),(1771,76775645023141753464930473),(1772,161079661477892),(1773,2353007120167293719528285115924486),(1774,31133160660864922755940356),(1775,4353927053983005065238),(1776,999917878961954963),(1777,20771581045707274954056086919127334982),(1778,8560118009301034123397),(1779,17047535735),(1780,116558701961237),(1781,418884249006489676),(1782,8707908163811694452869),(1784,4686022498755535536207),(1785,35062833720445117183467541),(1786,4280135550448905371693),(1787,26642407428),(1788,16174809212),(1789,314474552895238126259654983750),(1790,10773389486384832880644),(1791,1974396),(1792,4686022498755535536175),(1793,66498890031625530464845957),(1795,8523538514),(1796,995359295028215876),(1797,46733808074805),(1798,138552828133500),(1799,1071983720276615337),(1801,563013732344258651),(1802,963883583378350217),(1803,8117526762517462917253),(1804,13429734148748914294845),(1805,25691813727839492241530886),(1806,454892702644117512),(1807,1040435979809628329),(1808,391853303446970388),(1809,869299194305118257),(1810,631419546256495266526410383522),(1811,1112492474403037317),(1812,463901001410486280),(1813,522473088689348653),(1814,56629010030633),(1815,224855966539780),(1816,1103486374659940518),(1817,38387490413871833339609132),(1818,31131795439656287464644612),(1820,69826572509271),(1821,46732801130504),(1822,83018832584712),(1825,405368501919383624),(1826,161082346160172),(1827,563013732344225877),(1828,1112492474403037348),(1829,40135395975204),(1830,76775645023141754001875113),(1832,70126220964835477874401430),(1833,34156250045217882449068076),(1834,4612194981816908029993),(1836,30829600855720029130375172),(1838,69827377356839),(1840,34156176249234388490338350),(1841,508966136688746544),(1842,332154806985943009991273135773550443397288),(1843,19608202169634354490088709730781511684),(1844,287229897544357173685978824710),(1845,563013732343971891),(1846,97926090784102505085575189),(1847,454910296508039221),(1848,309515537338333352333466976260),(1849,314465485176787228646323568644),(1850,101553938298221154844344368),(1851,563013731203326020),(1852,563005484866117705),(1853,572022029969711174),(1854,33853944789819433645621292),(1855,46730720731144),(1856,391858252457369607),(1857,508963389318815791),(1858,539806844492207489378268610662),(1859,238713322789208069),(1860,563013732343963701),(1861,4686004449718382747689),(1862,27203708975711765798461486),(1863,1080962874132307989),(1864,51132458672198),(1865,628947897750361596845895303334),(1866,1040457421158785193),(1867,743157717103583300),(1868,1108007568553976006),(1869,7969916788280344510597),(1870,490925898380771374),(1872,37480980458049306242957332),(1875,6420241645857810899091),(1878,7674638251220450476167),(1879,995412629462950021),(1880,572022031244574771),(1882,68727664771132),(1883,121509860581523),(1884,4169450598901238792240),(1885,62129655373872),(1886,4280027476150395764741),(1888,1085493418036633764),(1889,40133650972679),(1890,77077839584549018143350918),(1892,3136216737647807332357),(1893,1112516666678870180),(1894,609126650177158998776142250116),(1895,37782363340203724858834988),(1896,8892375584756775329955),(1897,463918594066391081),(1898,572022030506639422),(1899,628946084029577244935070228630),(1900,837766848812695697),(1901,30225285519868054475153412),(1902,558479892791279653),(1903,558480992504234021),(1904,279805278626961644643747430406),(1905,46732801245203),(1906,8449473569807236481158),(1907,8560320698774204096645),(1908,574474000815771167788012716168),(1909,522446696249196563),(1910,19275834390316237638534209163440996356),(1911,981897982156275784),(1912,9039904516195933970589),(1913,5132071149981424160061995609325730),(1915,178676478173188),(1916,9408884439714383716527),(1917,9335083938325132976273),(1918,4612208465124576829481),(1919,122608030015634),(1921,328789163828887559),(1922,69827377872990),(1923,972894631326163077),(1924,70126147164368727669645445),(1926,8412417918530610339860),(1928,727939572700690847966047551493),(1929,1040457422299799716),(1931,8560329707623531487365),(1932,950363987329343654),(1933,574474000446768720772995268740),(1934,631423775873356776761120276630),(1935,522450546083667988),(1936,4685692235692474026296764409765910),(1939,504435047391395879),(1940,108306794856489),(1941,73753182891143744342892677),(1943,810733704968315012),(1944,62870636630557474967060520),(1945,65894242622850078675615876),(1946,9999400968),(1947,9003056068993060733037),(1948,8523251547150365376647),(1950,279801652587471652243129090089),(1951,4353940564784974585935),(1952,745559),(1953,8781695141206178586759),(1957,69826371108911),(1958,72241877799447149084442760),(1959,224853684822022),(1961,1103503968993730758),(1962,9076798001593164415059),(1963,463918595274473513),(1964,16979918888),(1966,8560262142083443753095),(1967,16980426854),(1968,35667112099764048738312214),(1969,56631157776391),(1970,982960056644340609500383092757),(1971,16980508784),(1972,40136872591365),(1973,609138438975003871660595593416),(1974,10940022939),(1976,139102583783508),(1978,74356280566225577106915463),(1979,117661972725812),(1982,1108003719927685321),(1983,4280131070491999510601),(1984,4686004479958308077606),(1987,8560257637934060462242),(1989,71939609662750368669941926),(1990,9076820523440800456902),(1991,572022027553513494),(1992,1148536116573970630),(1993,14228553845),(1995,567042432419825985219523575880),(1996,972894631259168916),(1997,130300517253180),(1998,609133602681357510002217107588),(1999,117661972742198),(2000,14362869845),(2001,16980295872),(2002,55617081735402543207481477),(2003,117657878831238),(2005,73751596254952032952402068),(2006,68916594038340008603680820),(2010,490943492714561614),(2012,534854477731978009061391564837),(2014,4353895526038445301828),(2016,28715308972093318854197292),(2017,522468140014272531),(2018,1085493418573504675),(2019,74357424394980130828124294),(2021,609133602644441523650286469254),(2023,563017579627978772),(2025,1148553159339843734),(2030,279800141614687102589108011012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755658 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162c2eb862308d5 0xbbc17c811f0132 0x1bac0e8829b04c6 0x18fc5f38016823f) (w 0x2640e885d7023e 0x162c14d86c90162 0xccc11b411f8dd6 0x29941c982cd0c36)) (q (w 0x216407881971e56 0xa6c2c580b1023e 0x27c06685d90d92 0x3ce4579816c813f) (w 0x17640b3829b05f2 0x1bac0e885d7019a 0x5b2058c0990b16 0x59c3758af915ea))) (q (q (w 0x47e17c80cd0bb2 0xcb450f833506c9 0x47c0608859167e 0x1bac17c83930162) (w 0x17640b386c90536 0x16c2058c099019a 0x46c577411f8472 0x3342ec88cc846f)) (q (w 0x36ac38342638162 0x295c354831b0a4e 0xcfc16142bb8962 0x46415d42bd8662) (w 0x1b2414d858b0dd6 0xcc05642bb8132 0x175c12c826502d6 0xb94511808f0d56)))) (q (q (q (w 0x202c57882cd1052 0x1d40cb812901a6 0x3dc08c811b10b2 0x1b2414d858b0dd6) (w 0x177443d80990bb2 0x1dc46285db1182 0x2c4066809f1186 0x10c1838ee082d7)) (q (w 0x65c0c988590586 0x17642da82d102de 0xaf44144265819a 0x99416642bd8162) (w 0x2314364829b0576 0x1d404f88c300ee 0x21ec2ed88c1057a 0x98c0b580cd0bba))) (q (q (w 0x1cf446842638162 0xbdc311834712ee 0x99614d86eb0bae 0xaee07280eb10b1) (w 0x98c13281d11052 0x233c04c85d90b16 0x98e0b580b1019a 0x2204132c0771105)) (q (w 0xafe2bd8500857b 0x5ac7d184b1150a 0x1bac13180990162 0x175c5ed82f685cb) (w 0xc4c42c81d1062f 0x2c40b58fa307ce 0x98c06685d90132 0x1bac2c5829b0d92))))) (q (q (q (q (w 0x3a84461431385ca 0x1b3c399866f0dee 0x15fc392431b91a2 0xb34069831a865b) (w 0x27241a3832d0b46 0x188c2e3864305ee 0x112438481670536 0x1bac280849b0d3e)) (q (w 0x3e8c189856d09f2 0x27c058826302d6 0x33404c86c90bb2 0xb0c15d8134813f) (w 0x2cfc30d82cd05c2 0x272442c832d032e 0x27c2eb81cd03a2 0x15b428084f90d3e))) (q (q (w 0x5ac7d183e702ce 0x3342ec80990162 0x162c14d86c904c6 0x1d1c18982e50dd6) (w 0x1604223409984c6 0x2adc2a185b11ab2 0x26408d850b0d8e 0x174c2ed8d77002e)) (q (w 0x27e0e8858b0dd6 0x123c04580a900c9 0x174c2ed8543088e 0x74437585d70c82) (w 0x1b1c2c585b11ab2 0xbda032cd770132 0x192045c6a90e82 0x216404f8017156e)))) (q (q (q (w 0x1a9c6d5850a80cb 0x36aa054c35b05ee 0x2a42858305134e 0x35dc04c809f00ca) (w 0x162c37585d30bb6 0xc12032c85903a2 0xd7415082ef0e9e 0x1904032861d0432)) (q (w 0x162c3758d770bae 0x216400b81d10132 0x3c7410c406582ce 0x17745ea8ef90312) (w 0x26c0a2409f8dd6 0x4e430e86991cca 0x269c150835d09b2 0x27c1828a9505da))) (q (q (w 0x142c3638ab70a86 0x1d3c04c858b0dd6 0x5c1ed83d300c2 0x2164032816703a2) (w 0x26e7d088c280cb 0x131a054c85907b6 0x10e46d040b184f2 0x3362218445087e)) (q (w 0x4d6320836f04cd 0x20c40b5c0771021 0x3d41ed836b0292 0x162c04c8693019a) (w 0x7441ad82f705da 0x33642c80610dd6 0x16a42e285790e85 0x1874066858b0876)))))) (q (q (q (q (q (w 0xa8405881350432 0x2a3c17b82ed0d26 0x59c37580a906b6 0x18402b801703a2) (w 0x1a62054c85900ba 0x1a9c7cc84d10a9e 0xbdc6578ecc8163 0x2a43638ab70162)) (q (w 0x7440b380990dd6 0x21640308065002e 0x1b1c55b809e80cb 0x16ac0c48e248153) (w 0x27c045843d0542 0x383c2ee858b0dd6 0x27e39e82f68117 0x2a425a808b0d26))) (q (q (w 0xf6c03080651c1e 0x5c0e881670dd6 0x844383406590b2 0xe044d5408b9532) (w 0x127c296849c8153 0xbb414d83048163 0x150c1c340cd85ee 0x122420540f58a76)) (q (w 0x98e1848e9c826b 0x22744518cc91149 0xb2414f82148587 0xb8616286c9032e) (w 0x2582172c6871d01 0xc4e3688b0d1a9a 0xb7218dc6e51fa5 0x187a196c2db12ca)))) (q (q (q (w 0x1df43ad89370942 0xcce03580710eea 0x130a1a2c2fd1b25 0x1eec3cd8d3f093e) (w 0x105c26243658f6a 0x27ac215880086df 0x93c4b543939d22 0x2b8c0b343a19972)) (q (w 0x10de7e28166882f 0x59a21cc5dd1e2d 0x1b2c4c3443b9da2 0x110e0778d1a8883) (w 0x25ca222c359133d 0x1ae4744446b8a12 0x12ce25784e0893b 0x5b2118c5070461))) (q (q (w 0x1adc723416d86b2 0x45e3708116896b 0x3dfa263c6dd1e7d 0x1ae477e44e18d76) (w 0x147600686aa8a17 0xeaa290c3d50a41 0x121c62b43ab8cde 0x4de34e81368a4b)) (q (w 0x3a12293c6951de5 0x3c537454d8846 0x15e636e8d208aa7 0x377a2bdc0d51dd5) (w 0x1af41c2457d8dbe 0xb5636f82d4870b 0x43a2d8c6eb108d 0x19e4663410f8d6a))))) (q (q (q (q (w 0x171e36f8f608b8b 0x2cea1ebc08307ad 0x1b64790464d80ea 0x156636c85588cc7) (w 0x932332c4b718d9 0x95c055466781ce 0x254a337c0b7015e 0x387c1ab876f12f6)) (q (w 0x58221dc43b038e 0x2eb445d416186ba 0x120e24184708d53 0x1a22355c01110b1) (w 0x14c44f546bd95ee 0x1b763c887d31852 0x2ff46dc83970a99 0x1bee32785b50462))) (q (q (w 0x1bf6379850f0e31 0x82c108864b1b7d 0x152c1a181488dff 0xbe43b782ee8e0b) (w 0x3400980888e0f 0xc2c18482da8e43 0x1cee04981448e47 0x1cfe372856f1a1d)) (q (w 0x1d0629d85431ddd 0x4a23b5c0e71a5d 0x23e23e9c06f01ba 0x22d23fcc0770a7e) (w 0x15b42c148018dda 0x1fe44824803890a 0x11442298f048ff3 0x83e216820e88a3)))) (q (q (q (w 0x1136227844d1e09 0x1c8c11386051719 0x220240bc7190e2a 0x170a423c88d0a7e) (w 0xfba42ac247049e 0x1da20a3c3f1028e 0xd941e3486d8fa6 0x23ee2a38ce886cb)) (q (w 0x254e36881ad127d 0x214a4b2cd230b41 0x272a4b8c4ab0a76 0x393426649738d66) (w 0x23402e8266899b 0x30ea02ec5d9039e 0x39a426242678d1a 0x265614d89b4930f))) (q (q (w 0x2f224ccc3cd0811 0xd4c5a7499d8d5e 0x187c2198b48933f 0x276a4d5c381098a) (w 0x14bc5d049b58d76 0x34fc63849bd8a5a 0x272e0e38ee89393 0xd5c3b7897b1f49)) (q (w 0x1834715879c93a3 0x1c3453083f093af 0x18d43f787f10f36 0x1fbe1ef8a808c6b) (w 0x188c59583d31e85 0x27be3a688928fe3 0x1bcc1d587911681 0x2d1c527871b02f2))))))) (q (q (q (q (q (q (w 0x2fd404641798bfe 0x2b3a1d5c3ad07d2 0x3ddc295856f0a4a 0xf8c23c4a39896e) (w 0x198422787910f92 0x17fc25a89671932 0x155c4e04a4393de 0x2e1c292858316c2)) (q (w 0x28e428388a70d9e 0x9ac136830d0a56 0x227c2ff86b51486 0x28e64f784b71eee) (w 0x24c424825f1d4d 0x173462988e1011e 0x16140a481430086 0xc8429588071392))) (q (q (w 0x165c23a80d3146a 0x336c64e80a913fe 0x225c2f98a011f5a 0x193c0eb88451472) (w 0x1ba403b85ff0d6a 0x3ddc2c789ef1766 0x5e2054c89f096e 0x5e63698a4f1662)) (q (w 0x1d9c0f187870379 0x13a402581250212 0x5e46f5851109ca 0x326433089dd089e) (w 0x33942ff86b517d2 0x238c44d86d313de 0x5e644980a91132 0x229c5c38ad916c1)))) (q (q (q (w 0x5e4135826d0e9e 0x2264471889b0da6 0x5e64f788930152 0x225c0dec4950225) (w 0x277410781dd07e6 0x157c4128deb17a2 0x155c44c86f113d6 0x27bc2ff86b51c26)) (q (w 0x238c44d8405100e 0x5e444980a91132 0x359c1d58dfa841f 0x163c1f18a6d0be6) (w 0x3264311864f03ae 0x11e42ff866113ba 0x1ef43c887f50f92 0x83c33088a113ba))) (q (q (w 0x238c44d81791c26 0x17fc35a80a91132 0x2a64f78893113e 0x2f1a0bcc52b13d5) (w 0x1e4c4c087af096a 0x268c202420f884e 0xeae44989ef0152 0x10161bf89dd07e5)) (q (w 0x134a227c10309cd 0x20c62744e58746 0x33ec01889ba8f0f 0x183c25a47c98d46) (w 0x21223fac7ed081e 0x98c38c4807958e 0x228637886ad13d6 0x228a470c6c7196d))))) (q (q (q (q (w 0x2e02471c8930eae 0x162c2ee84cd159a 0x2bb41b844cd8dd6 0x227446f832106d2) (w 0x1bac42282fd099a 0x193c45386f109ba 0x22941f18893038e 0x1e321b4c8e310de)) (q (w 0x1af4094830f017a 0x2b4426f84e30f82 0x188c78282990e66 0x1b3c2da83ad0bae) (w 0x21bc45286f10d5a 0xc6205ec89d0b16 0x1b3c4ff83931cf6 0x376451b429980ea))) (q (q (w 0x25ac31189430056 0x16d4054864f19ca 0x21bc452807503c2 0x2f40d185630d9e) (w 0x1d40548299076e 0xb4422d836910ee 0x21bc45286eb0b6a 0x2f645388e300ee)) (q (w 0x10442358f0719f5 0x3c4c1cd85db138a 0x2a444e86c70b16 0x142432785b510ee) (w 0x22c52d88488533 0x10e46bb89710a72 0x1bac363858b1c1e 0x1fc46de408b8bc6)))) (q (q (q (w 0x2f444b82990bc6 0x238c32780771132 0x365a18cc8a710de 0xdec16181030ac6) (w 0x151c18c844309a6 0x142414c808b104a 0x238c32780bd112e 0x1b3c43780771132)) (q (w 0xd34107408b914e 0x275c399865906aa 0x17fc1618df1071a 0x22742c286f10c46) (w 0x178c5a188a51336 0xf8c67583cf0f56 0x10c47c988990d9e 0x2f645181c71136))) (q (q (w 0x37c45da822318f1 0x15dc46f8aad01ba 0x1b3c37889db0bfe 0xa664f7820f8702) (w 0x1d547188d3b100d 0x3934689889305fa 0xa6444e858b0bba 0x228c0e381d71f26)) (q (w 0x10c444c80bd112e 0x2f6453808b1136 0x212408d83db12b9 0xbf41428d3b1bca) (w 0x2f444985e1038e 0x25da05ec08b1136 0x9ac76742998cea 0x188c14c89ee8587)))))) (q (q (q (q (q (w 0xc2c3c64319914e 0x12f425d86890e32 0x1f04094858901ae 0x16d42ae81530f7a) (w 0xb447c985d10de2 0x226414c862b0d9e 0x21dc03a88a70862 0xc643e88897017a)) (q (w 0xda6045889b113a 0x54409484bd1a15 0x3e4c03a8369125e 0x228c43b82991286) (w 0x1f4444b86eb0d9e 0x10c444c889d0632 0x2f4453808b1136 0x1fd214cc8930e9a))) (q (q (w 0x60c452877f089a 0x8741be8383181e 0x78c5ee83ef02de 0x17340d183ad03c2) (w 0xa6432785d90b9e 0xc643e8889700ea 0x2264375889d0b16 0x229c045889b0862)) (q (w 0x2e820c1c0bd10ee 0x2dd473c89ff0896 0x262214cc9670702 0x141c2928a8518ce) (w 0x149454289888633 0x188c04681d10a0e 0x177c18c855712d6 0xeac4518299112e)))) (q (q (q (w 0x10c444c86cf1766 0x60c4f7858f1136 0x229c04580bd10ee 0x1eec22583c68117) (w 0x48c69f83ef07e6 0x22e3a7808a817b 0x60e10c89f513bd 0x1d0a045c08b1125)) (q (w 0x170a18cc5010b96 0x325a1b4c241048a 0x40c565438d86f6 0x110e3ab88928757) (w 0x229a25dc1591a49 0x1d54452874f1baa 0x1336451889f1126 0x1702045c08b0886))) (q (q (w 0x126c34182dd187e 0x1b451b44df8d0e 0x22443bc87610356 0x181c5e944e38116) (w 0x187c1d68f548a4b 0x8ec57045899452 0x172e7c68cf48477 0x3b0a33ac07107e5)) (q (w 0x1eae4c3878d820a 0x1fc638b821f0cb5 0xc9a29bc537114d 0x138c75a87a10e46) (w 0x222409480d7097a 0x2a403a87d30a4a 0x228c04588910daa 0x141c4b240a98886))))) (q (q (q (q (w 0x1774107889c89c7 0x14dc22188a303ae 0x194c25a47f58d5a 0x21dc4a18a6d19fa) (w 0x17342eb81a30fea 0x41407d85010d46 0x1ba4315862301ee 0x110c451808b1122)) (q (w 0x14dc218889913de 0x194425e89ea900f 0x1d44a180a90252 0x1ba431185b50de2) (w 0x10c444c84431146 0x2c6444e40a98a6e 0x2a443b820f0fea 0x1ab422188a3100e))) (q (q (w 0x2264374862313de 0x13e2054c5370862 0x3e2c27b85151ae2 0x22c05488970a0e) (w 0x22440f686e90c46 0x2a64f785370116 0x14dc4f7808b1a69 0x14da054c0a91136)) (q (w 0x224405489ef1912 0x22c4488c7f0116 0x2a629b89ef0886 0x83e29b8abd1135) (w 0x11cc32881790b05 0x205c25e812882f3 0x2d7c386810107de 0x225c1c9855d0f82)))) (q (q (q (w 0x83c21883cf1132 0x1bc405483ad1576 0x22c44886d50c56 0x1ab422188a30a6e) (w 0x14dc045889106a6 0x14dc04588911912 0x110c26688930e9a 0x2a621185a08117)) (q (w 0x22c2107ca1f0115 0x10b450244319a1a 0x1336077883a8887 0x2fca29bc12303c1) (w 0x308c41d474d81d2 0x2f0c16447f59176 0x3412266c4cd0d96 0x1fd436a84cd051a))) (q (q (w 0x12cc1758016899b 0x1fd63b0860885d7 0x21c41b882791035 0x20ec07782c9053a) (w 0x133636584cd1786 0x45a2bec1ad0af9 0x141c2e5411785ca 0x3032172c6e9079e)) (q (w 0x1ccc22b89811aa2 0x149c5ed45cb925e 0x46452d8cd31a96 0x344c2548f1b0546) (w 0x1bac4268a3b1ee2 0x1b1c70785dd0b16 0xbda293c8c30872 0x344c78d82a30232)))))))) (q (q (q (q (q (q (q (w 0x2312403c5dd0dd6 0x1ccc1a388070ac6 0x213437886cf0e62 0x233c46184390c46) (w 0x149e70784670a4e 0x18458d8da91789 0x20962ee858b00ae 0x1c040c48ab717a9)) (q (w 0x3c6c2568a5b0306 0x162c3758ef9104a 0x1b1c70784670bba 0x12dc29344398872) (w 0x10e6426843911a2 0x119e0458099118d 0x29d2293ccf910b1 0x150c2724825954a))) (q (q (w 0x2126455808a908b 0x1f9243bc2971651 0x2246365845f19c6 0x224e07680e710b1) (w 0x25f244bc3251535 0x3ec08285b30a6e 0x1b544ea8bb90696 0x34344944537835a)) (q (w 0x14fc03b88fc9133 0xc8c37a8eb49137 0x227e3a78898913b 0x134a087c52b021d) (w 0x21ce295871310e6 0x228e14786d51ccd 0x229637285731a8d 0x226c4938aa31251)))) (q (q (q (w 0x9362a1824c914f 0xb344ad80311639 0x24a43788eb50642 0x311c3a7852b08fa) (w 0x1a9c24d84ab09a6 0x3c44af839d108a 0x23f4365889b124e 0x151c41c48ab80ee)) (q (w 0x22ac42c845f11bf 0x227c045807711fa 0x30e441c48ab91de 0x12fc1a98b6691c7) (w 0x24a43aa80f7124e 0x16846238f9109fe 0x12fe25886d502ce 0x12fc4a1c53d1071))) (q (q (w 0x256444544bf8a56 0x15546c88337035a 0x246c345875501ee 0x3df427f89290806) (w 0x311c7c8847d14fe 0x12fc1bd89430b42 0x23f4258829f02ce 0x125440c44bf91c6)) (q (w 0x215c62385690b06 0x348c41c44bf897e 0xd4c37887350aae 0x249c36a874f1252) (w 0x12fc15d88388aab 0x389a25fc7550aaa 0x254c19b888b05fe 0x2b9448d83ad1072))))) (q (q (q (q (w 0x13fc0088db90456 0x216408e81010aaa 0x22ac4848755097e 0x23bc44f808b05a2) (w 0x34fc75e8768897f 0x15942ae8d5d081e 0x2d7c16d89310d0e 0x1d3c49483530de2)) (q (w 0x1ab436a8c3911fa 0x20e40808755124e 0x229a2aac0430116 0x12fc2aa89090e9e) (w 0xf3420044bf913e 0x141c28482b8879b 0x216215cc8ef097e 0xbe404544bf8546))) (q (q (w 0x229e47d88388aab 0x22ae03b88fd0a12 0x3d8c4ec838b0ec1 0x2ddc3c78a9b1226) (w 0x126c228850b10a6 0x13a4273894f0742 0x30dc6de89c119ca 0x1d3c49481030ac6)) (q (w 0x249c04588390a8e 0x1dc47e86d30eaa 0x23f461188388717 0x15420148e380ee) (w 0x238c1c5406380c6 0xe64489438b9172 0x150c1a381651a96 0x1684494891b1576)))) (q (q (q (w 0x25a41158557075a 0x4646f08a850636 0x141c49381670546 0x229a1ccc4a90dda) (w 0x306c1cc88590a0e 0xe6628387550952 0x1e7424e84b5112d 0x25c2ab85fd12d6)) (q (w 0x109441c8d230a92 0x20e204bc6d1090e 0x225e17c829b19ae 0x141c3a780971251) (w 0x249c48d88970116 0x315204bc8fd0eaa 0x121c04b83cf0bb6 0x20440c40978a0e))) (q (q (w 0x311c2d0847d0806 0x229e1cf850702ce 0x206424a808f0cdd 0x22c71d80671072) (w 0x106c11580f7112e 0x1bb42838097114e 0x102a04bc00b11fa 0x1254040866f0072)) (q (w 0x3e1c00585071032 0xbe44ca489782ce 0x75c2f7889685f3 0x382204bc399012e) (w 0xdec7be88570936 0x2046318403188e 0x36e41e78819092a 0x1d5449386ad012e)))))) (q (q (q (q (q (w 0xe6447e86ed0a0e 0x46c08c8858812f 0x142c76784c0912f 0x17046e586850d06) (w 0x68c0458e8f12d6 0xd341aa8d4b16fa 0x379c48d8abb068e 0x25a42ab83ad1252)) (q (w 0x12c46f08a8512aa 0x1d5449386ad0546 0x28f2453c6ed0a0e 0x352c5be80631d1e) (w 0x1b3c3788735068e 0x1a9c24d89290aae 0x216460d897518ce 0x8ac6238487114e))) (q (q (w 0x23f404b889709fe 0x242428386ed0732 0x1d5449386ad0716 0x2bfc17840979172) (w 0xf4442c82a31bc2 0x1bb444b89291566 0x1d54493874f0a0e 0x2af4494438b85fa)) (q (w 0xe66493834706b6 0x12b406880e71071 0x30c46f84d481a3 0x12b4178868b01a2) (w 0xbb40e288590546 0x1dc47e850905fa 0x1d541c589090732 0x2a2c0df8e3081a3)))) (q (q (q (w 0xbf42a381430ed6 0x59c06080c91072 0xe6403b88fd0a12 0x3443aa838b1212) (w 0x5f46ee48a79116 0x30dc67284e70c16 0x158c48d899d1342 0x24a448988d306f6)) (q (w 0x1d3c045885309a2 0x249c3568c230a8e 0x1dc47e85090da6 0x3c6471880d101ee) (w 0xe2c4848399038a 0x216441c82fd0eaa 0x23f2068c88b114e 0x7c40b78f071466))) (q (q (w 0xa6c150808b12f6 0x68c4e882ef051a 0x59c1d683c9161a 0x1bb4283808305fa) (w 0x3eac74784c282fb 0xdec01e834511fa 0x35bc74c8f530936 0x11f42b68f7d0806)) (q (w 0x59c5408e9b188e 0x20c3aa89270d5a 0xf5a1a2c6ed0a0e 0x5f41a2438b8bd2) (w 0x141c1c589131236 0x272a0bec75505fa 0x24221a2c2fd0bc6 0x20c1a2817d1156))))) (q (q (q (q (w 0x22e404b888b01a2 0x315204bc8ef0572 0x11c2068c5df079e 0x208a0bec3c90ada) (w 0x38ec48042b99e1a 0x1b4c36889048717 0x20c403b882e8733 0x11c606f89fa87af)) (q (w 0x204a453c7e31219 0xdec6a0416b82d6 0xbb2469c5fd1157 0x25da46fc05500a6) (w 0xdd420048e38c46 0x250e08d81191ad6 0x464542822b0b41 0x5a4a9c6ed0a0e))) (q (q (w 0x141c08d84b309fe 0x142412649598dda 0x241403b88f8849b 0xa2614480b492bb) (w 0x4fa4bac757012d 0x12744c0413f8a3e 0x25ee611808a8a3f 0x1e744c4c2250561)) (q (w 0xd544c049a3864a 0x311426a49bb869a 0x1b2c25485051836 0x13362668e0c9397) (w 0x130220cc02f0831 0x376a4b7c6cf12de 0x424e8c2b501aa 0x34c43943a5874a)))) (q (q (q (w 0x21ce0bb8b4710fa 0x2766674876b0429 0x2ac2087c10f02c5 0x225c293416386b2) (w 0x277e35185388a4f 0x149c10a81d1134d 0x17fc35a89ce93df 0x23c443788e6939f)) (q (w 0x28067578ce293f7 0x18ee31d83d50119 0x2d4a229c45316ed 0x25a2502c82f01d6) (w 0x29a44c04a1f9286 0xa7c07482cc946b 0x17fc35a8a1c9473 0x28065008c2e943b))) (q (q (w 0x13960088eaf09c9 0x101c0468aab0811 0x147e18e851e880f 0x70c10c8f4d0b9d) (w 0x276c25c884a8387 0xb5a425c5ff143a 0x386a43bc2db10ee 0x38ac6e44a3b8356)) (q (w 0x142c6808a3a947b 0xa3c74589d517de 0x79a51dc1770d72 0x290e15981e7864a) (w 0x292e06c80e103cd 0x273a1b6c4ab06d9 0x295e2ff8be11f72 0x29ea530cacd15f5))))))) (q (q (q (q (q (q (w 0xe0444041cf839e 0x31bc62a4a6390fe 0x29a65eb882894cb 0x29be243847d16e5) (w 0x101a53ec0111e65 0x73a02fc05300be 0x54510833f0662 0x101e00b86aa839f)) (q (w 0x101a355c4751391 0x27262a48eb70a7a 0x160a203c01b080d 0x1aac0944a95891e) (w 0xc8456146ab87e6 0x1aec64e89db155a 0x5c53e4aa58702 0x2aae3158c2894fb))) (q (q (w 0x1676481859d1211 0x338c29480c306e5 0x121c2034ab389a2 0x2b1e21386609587) (w 0x1ae41478a4305b9 0x1e3c7b28e209487 0x42437082dd034a 0x1e4451f46e1851e)) (q (w 0xc946fa8716947f 0x142c3704ae18d72 0x10a472946e1851e 0x1daa214c65b0cc2) (w 0x33544cc4ae38a8e 0x1ad45e44999880e 0x2ba645a88b313e6 0x22a575c22f1bd9)))) (q (q (q (w 0x2adc2684aed866e 0xb1a57bc0f515eb 0x25b257cc193066a 0x221257dc7670efa) (w 0x964016438d871a 0x153c282866684b3 0xcdc49d808a8ccf 0x2cfc04543378642)) (q (w 0x1c406d812895ff 0x2c5e03b8880960b 0x2c6632783e312e9 0x14ac66488531109) (w 0x126c34189eb0886 0x27042748c290dba 0x40c61b862d0c56 0x222c3678dbd0ac6))) (q (q (w 0x1bc435684b71632 0x199c4a94b298ee2 0x306c41188fb0fb2 0x210459488830952) (w 0x34340454b2b8a12 0x17fc4f5852b08be 0x2cc63b8888b110a 0x2b8c04e8f2f09fd)) (q (w 0x1b1c1cd82e915ee 0x2c643ec8b3112e2 0x12a459588790a12 0x2bdc47d882295ef) (w 0x34944434af78a12 0x3072598c88b0ee2 0x2fac66a838700a6 0xd4c5988db914fe))))) (q (q (q (q (w 0x142458c877107a2 0x2bdc2548b2b10f2 0x2bdc594888295ef 0x2ca63aa888c95ef) (w 0x36e45324af795ee 0x1a0c2c98a329657 0x36222c9c0df0d0a 0x30e40454b3b81da)) (q (w 0x3be077808a967f 0x15ce20d85731811 0x21ea14fc29f0115 0x2d0e3938b418ee2) (w 0xe4c2738bdf1ce5 0x2e7c32f4b538d9e 0x2e1c4e84b658c5a 0xc7435983230522))) (q (q (w 0x158c59349d18de2 0xfa45b289d10f1e 0x1ac378831d16a6 0x2ce21f4c6d308b6) (w 0x89458149d1876a 0x110c23b83f2844b 0x31c0608954964f 0xcfe19f808a818f)) (q (w 0x22a0c2c1850115 0xb2c04542c7858e 0x6460c8808a8597 0x22a164c2c90115) (w 0xb340454335866a 0xb16162808a859b 0x3ca17ac2f50115 0x3ac04540f3854e)))) (q (q (q (w 0x396072808a81d7 0x22a074c0e90115 0x1b1404540f181e2 0x1b2e365808a8d8b) (w 0x22a364c6c90115 0x62c04542ff85fe 0xbee17d808a8317 0x22a14dc29b0115)) (q (w 0xcc4045429d853a 0x6360c6808a8663 0x22a0c9c1930115 0xa9c1824197832e) (w 0xc061538300860b 0x6820ccc2a70331 0xb0404541a1854e 0xd0e1a1808a8583))) (q (q (w 0x22a1a0c3410115 0x288c0454a099412 0x2886510808a9447 0x22a587cb0f0115) (w 0x28c40454ac19582 0x2bc6578808a9463 0x22a56dcadb0115 0x2a7c04548439086)) (q (w 0x2ce65be808a953f 0x22a5a9cbf10115 0x2ebc0454b679722 0x17562ea808a96fb) (w 0x22a46cc8d90115 0x279c045495f92be 0x2e36622808a93cf 0x22a5a2cb450115)))))) (q (q (q (q (q (w 0x34a40454b91997a 0x2ebe66b808a9747 0x22a5d9c2a719f5 0x3554045497992f2) (w 0xfde1fb808a9783 0x22a5e1cc430115 0x39240454bc79896 0x1e8e3d1808a9793)) (q (w 0x22a28bc5170115 0x23b404548b7916e 0x2486490808a91db 0x22a5e5ce950115) (w 0x1d140454bcd9aea 0x26164c2808a8e8b 0x22a1fec3fd0115 0x3b9c04541ff83fe))) (q (q (w 0x21be153886e97a7 0x22a5eace1f0115 0xa9c79745538aa6 0x117e22f808a97b7) (w 0x22a492c9250115 0x32ac04543398672 0x27604e808a97bf 0x22a220c4410115)) (q (w 0x5b40454be7990e 0x271e4e3808a82db 0x368221dc43b0115 0xaec0454bf1854e) (w 0x1a6615386988577 0x22a170c2e10115 0x2640454bf39926 0x1c1e383808a8133)))) (q (q (q (w 0x22a382c7050115 0x99c0454995932a 0x1f2615387c884cf 0x22a448c8910115) (w 0x272c04544cd899a 0x28e651c808a9397 0x22a3a6c74d0115 0xa9c6ad4a05940a)) (q (w 0xa9e15389fa97eb 0x22a17cc2f90115 0x73c04549fb9966 0x2a96552808a839f) (w 0x22a5b7cb6f0115 0x8c516408b95f2 0x5d40f34025804a 0x27544a3897d0216))) (q (q (w 0x414610410b89b6 0x10ee2f1843a95f3 0x30262c3862518f9 0x37c425a8e010a3d) (w 0x2422607c6f10bfe 0x259c6078c178eae 0x36ec3aa8e0d11ea 0x15744dd4c1d914e)) (q (w 0x2bb41eb49bb8aca 0x308e66f85ca9843 0x229a61ac967181d 0x10c62188c398e9e) (w 0x4a454f84bd0b39 0x10c02287fb0576 0x1e0c38b82230376 0x1e6c61488171302))))) (q (q (q (q (w 0xbd44848d250aba 0x35741eb83370eae 0x115c3428687052a 0x24bc16d82d70496) (w 0x1ac46cd88b10e66 0x1bc417f81d711ea 0x3834218874f114e 0x229c45883530eaa)) (q (w 0xbd645881010e9e 0x1af2218c3531161 0x28ec085859d8972 0x14bc29686f1051e) (w 0x42e358892f0aca 0x5bc1368e4b1ce9 0xa541668ecf1852 0x240c35e86c9051a))) (q (q (w 0x14bc3cd87cb0d62 0x12e40698aed0a5a 0x165c3428b4e8d7b 0x1ac425e86bd0bfe) (w 0x2be443646bd9106 0x42c35e8b5f0202 0x220c4588d511a4a 0x103c37883d705ea)) (q (w 0x366c218892f0aca 0x383447a852d0a5e 0xfc2085cc170eaa 0x4a235ec44d08a2) (w 0x292c61147fb969a 0x89c37889d50646 0x2d243944817925e 0x2ee31580210176)))) (q (q (q (w 0x337c388877b163d 0x30440d580bb098a 0x205c74e87230616 0x24bc6a886530c56) (w 0x15dc30284310e66 0x42c38c89eb182e 0x22c43aa8e0d0de2 0x220c47a86b11b36)) (q (w 0xac205dcc3905ea 0x24ba070c0e11d92 0x54452a410b82a6 0x38343a788a705eb) (w 0xe5c22344318eaa 0xbd44104711812a 0x1ca63aa8e0d11ea 0x3b5c6bb80611701))) (q (q (w 0x24123bdc5dd0b16 0xbf43bd88179baa 0x193c05d87291106 0x37c4ed890307c6) (w 0x23d435887551c1a 0xfc2394cc390e4e 0x147a3bdc1e31552 0x21b637884b51be2)) (q (w 0x1b245768bf7058d 0x2ec2aa829b07ae 0x9a461083709477 0x2a94481816d1476) (w 0x23d442e87290aaa 0x28ee05d87551c1a 0x2a944818c210e89 0xbf43aa8e0d11ea))))))))) (q (q (q (q (q (q (q (q (w 0x1ca405d8a3b1106 0x7e40338e3a8e53 0x307407b89030bd2 0x1d3c1398445037e) (w 0xac2222c8f50176 0x10c471d4a3b82e2 0x1ac415a85b700d2 0x3ae2525c8f501be)) (q (w 0x2956296852f0e26 0x12845db867f0885 0x1d8254fc4c1098a 0x29545bf81dd1dc6) (w 0x38ec3e98069153e 0x279452583230862 0x1ca43aa8e0d0d62 0x205a218c8f501be))) (q (q (w 0x229c60e89031bae 0x220c17e874f088a 0x239c32780bb0862 0x10c63aa8e0d0e52) (w 0x26468584bb1209 0x111635885771206 0xb1c44182691429 0x1b243a2837105da)) (q (w 0x155414d885d02da 0x2bbc15d8b448977 0x1edc60489051242 0x240c2ff8df1176a) (w 0x2bb4222852b0976 0x155414d864f07ae 0x383445386f10e52 0x10c45878dbb0eaa)))) (q (q (q (w 0x2d1225dc8f50176 0xa6c5ea8f391f4e 0xa040298eac902f 0x2d140b582bb092a) (w 0x241440b876f0876 0x14ac5da87b71812 0x217437885771be2 0x163c2aa88e70c9e)) (q (w 0x1d5470685ff1842 0x1ca421884bb07ae 0xa0661c88f50176 0xa06140874f1b75) (w 0x35b40d486070f29 0xc1c2228b0315aa 0x9e44538c6b03be 0x5ac3a7826902de))) (q (q (w 0x1d141b882c71106 0x1b2448283d715da 0xa04481816d0132 0x2174218829b0aaa) (w 0x2ec3aa8e0d11ea 0x153c20340bb982e 0xd2c2d9416b8a82 0xa0606d8d8084f3)) (q (w 0x384c1848b9f1d19 0x25dc3ce8df10cb6 0x1ab43678ad112d6 0xd5436e43078de2) (w 0x2b442ae8565069a 0x1a8c588808c87af 0x1c7c31f899b0d3a 0x2b0a218c3d50aea))))) (q (q (q (q (w 0x14ac668443b88fa 0x273a222cb45058a 0x141c61544bb8642 0xa7419882cc8a83) (w 0x94c12e80b48a9f 0x1b1c57a45b39442 0x33fa38fc5030952 0x15c5e389c70d46)) (q (w 0x15e04e84010816 0x1d0a109c6770425 0x18fc2f18f8b14d6 0x1a8c34f84f919de) (w 0x102e1e786e909ee 0x19de68b8f030ecd 0x17fc3038e451bf9 0x12a4282893c8e53))) (q (q (w 0x205e2498ace8a0b 0x104e67480e70825 0x93460d884d1052 0xc1a42ec4a90a0e) (w 0x25d4312893d8bfe 0x20ec4198835107a 0xf8c3338a83079e 0x9345b886ed02ca)) (q (w 0x20d2333c74f0a0e 0xae418383450c4a 0x134c2ff80d3005e 0x85447d839d1066) (w 0x20ec38e83e312ea 0x272c4ba821511f6 0x12a460d816507c6 0x10ea10ac7550a0e)))) (q (q (q (w 0xae62838e031502 0x85400c866712a5 0x6442e8952842b 0x85442e4345842a) (w 0x124c37f87588ccf 0x15a429481330b06 0x338c68180110d1a 0x3df4283800f11f6)) (q (w 0xd1410a84a90dda 0x12a460d87e50cce 0x8561a282150a0e 0xd162a6864f080d) (w 0x199c10a85b51b72 0x85625486ed1efa 0x247a2a6c4930b05 0x23241a986678e9e))) (q (q (w 0x351c1fb80f709b6 0x12a428382eb1502 0x22d42b488650daa 0x39821fbc2151b72) (w 0x29046a885970aca 0xb6c3408685052a 0x1b5448786af1236 0x13e407b854d06a6)) (q (w 0x247c1bd8ab307a2 0x1a5437284d109aa 0x22d443283f70d16 0x141c2868db90ad2) (w 0xfde10a81650952 0x232426dc7551239 0xd4c31189770dff 0x304415805902fa)))))) (q (q (q (q (q (w 0x380c45a868b09aa 0x29fc7be83c9123e 0x141c28284ff08fa 0x3e3a23ec2150952) (w 0x7b452f485d8daa 0x85445a885d01ee 0xe544928b71123a 0x12a4235868b0a0e)) (q (w 0x1cfc209883490bb 0x141c126885d123e 0xd1242ec8650952 0x21741a2c47d07ee) (w 0x100c029885887ef 0x2fac1e782b90182 0x11ac34583f70462 0xd142438395049a))) (q (q (w 0x32ea118c4a90a0e 0x47215cc3d118ba 0x93410a83458182 0x12a4235868b0572) (w 0xfde2838487072a 0x11f636888251079 0x24a445c8931124d 0x13f42ab83ad08fa)) (q (w 0x104c1fb831b14be 0x2dc4118821502ce 0x11ac34582b9049a 0x141c24383950952) (w 0x209c686883c8637 0x1fcc0f687e687ef 0x85467480e70ffa 0x1a2c15c824d16e2)))) (q (q (q (w 0x121c1ca84a908d6 0x104e18d874b0a0e 0x1d2c492821507ed 0x141c1ca84a90636) (w 0x104c08e8a5e8637 0xae410a831b01ce 0xe54254846b0d16 0xae61268507090e)) (q (w 0x6a18dc34514bd 0x13fc27c80190cd6 0x1a546718bdb01e6 0xae425485070d16) (w 0x141c2ab854c868b 0x1e6c3da8c08872b 0x1574209c99d0c02 0x325c495446b8aca))) (q (q (w 0x2452243c46b08fb 0x25c24389171a4e 0x121e1f184dd0eaa 0x15942ae84131199) (w 0x137424388c7107a 0x2ba445d441387c6 0x22cc23588b8890f 0xbac3668413117a)) (q (w 0xdec1ca88590e7e 0x13744bc892508be 0x594254850707c6 0xe5615c8231042a) (w 0xe5434c83450635 0x13f218dc2150aae 0xbac08e822b0152 0x14a2054c5071efa))))) (q (q (q (q (w 0x13fc7b684230ad2 0x2a434a811d06e6 0x13fc5728016872b 0x11f2209c3d10a0e) (w 0x24c448a44239b46 0x16d42438423122e 0x1d641bd83e3012e 0x82c18a8d110e4a)) (q (w 0x215c20341338266 0x13d440b81330a52 0x338c26883950826 0x2a434586950dca) (w 0x8540b284a90a0e 0x4ce18d82b90462 0x6c2b483451a8d 0x4c22f80c109fe))) (q (q (w 0x4ce09982b90a0e 0x22ec18ac7551151 0x22cc45c8c970637 0x11f44bf899c868b) (w 0x343419089171252 0x1a540698345128e 0x12a434584d106f6 0x8c40998b3f0dca)) (q (w 0x15342838165042a 0xae4283841309ea 0x21643ab87e482cb 0x141c67481650463) (w 0x39c054813301ce 0xae410a84a90266 0x4bc2b4801a8267 0x59410a80a882cb)))) (q (q (q (w 0x1354345868d1efa 0x141c09982b90952 0x134c1ce801c8153 0x4cc26a868b05d6) (w 0x2a428382b90952 0x351c0648528803b 0x3df400e801b0ad2 0x4cc26a868b0d1a)) (q (w 0x7625485070572 0x202a054cd0d1255 0x2a9c099c0850eae 0x6429d85070b42) (w 0xc0a0b2c01d0a86 0x59446c82158eae 0x644a9850507ee 0x14ec00d85070a8e))) (q (q (w 0x28e20b2c01d0a86 0x246a15cc37b1d2e 0x247448f890f0aee 0x287444f882885d7) (w 0x1c64190837b0572 0x349c48942b98de2 0x11ac4d642b98572 0x24541a2c92706a6)) (q (w 0xae659a837b0572 0xe5648b847d1251 0x22ea15cc37b0572 0xfde45988b9192e) (w 0x594175837b0572 0x3d4c36682e909ae 0x15b453f8f7d0182 0x6c2d0850509fe))))))) (q (q (q (q (q (q (w 0xf8c26e801912a6 0x151429584a90a0e 0x742a385430a76 0x100c6da841882cb) (w 0x12a41cd8cff0573 0xae626782b885d3 0x2332209cc891229 0x26742ff8097812e)) (q (w 0xfdc1ca8413068a 0xba428283e309ba 0x3d4c26b837b02ce 0x5f431182eb0952) (w 0x135c1ce885900b2 0x1b3437682e90572 0x15b453f8f7d1ea6 0x10ec2d0850509fe))) (q (q (w 0x12a42838167080e 0x150c29d85450a56 0x238a174c165003a 0x20ac02c817d06a6) (w 0x219415c84d7073a 0x151448e891f116a 0xba42498165003a 0x3d4c53f84ff0a0a)) (q (w 0x1bb428383c90ada 0x22320bec4a91efa 0x209c2098c8916aa 0x2ee410a8bde85d7) (w 0x2a9c17588bd111e 0x5400580530572 0x742a38545023a 0x21ac282849302ca)))) (q (q (q (w 0x3d4c27f80f705d2 0x1a6c28383c90ada 0x5f42548f7d0dda 0x120c02c811c82fb) (w 0x13fc0b2817d0c46 0x1bb417483c90ada 0x151c19484a91efa 0x7600e853b0a86)) (q (w 0x3b04765822b0021 0x141c46d839f0062 0x1d9c39c860e82cb 0x1d943c98e130fd2) (w 0x6d414a83931536 0x18c416b82db0b76 0x1ab44978b5f12ee 0x2eb447a417d8db6))) (q (q (w 0xb643428b6a842b 0x2aec71989768573 0x1a4c3d98b3285d3 0x2ada175c28d0d42) (w 0x140c66784650456 0x318c40543298952 0x2a140e88377068b 0x1bb41158b7309fa)) (q (w 0x215a1cac4ff109a 0x2043378759179e 0x29bc414880b011e 0x4643f287271b72) (w 0x124c068439d8236 0x46c08c87e5073a 0x202c04a8828873b 0x231c4f88b848793))))) (q (q (q (q (w 0x295c1908e1687ef 0x20a4405854701da 0x10e468188c7119e 0x3a6428181c7112e) (w 0xe243a586e914be 0x1066006811c8827 0x1b1c4058a9516b9 0x32457184d30ad6)) (q (w 0x151c20c8f9d018e 0x29fc42684131052 0x297c28184a91a1e 0x22a2063c01d0dd2) (w 0x104e06388d11a1a 0x20a449a84990eb1 0x37843f28d031016 0x12a468780c70826))) (q (q (w 0x2522063c6e90a06 0x34c27984138e42 0x3c1409483470c46 0x19bc6ff80671576) (w 0x1234414880b012a 0x2aea20cc55716e6 0x1344467869308b2 0x1d41f7837b199e)) (q (w 0x74460887b060a 0x150c2b788d10aae 0x22a453f856916e6 0x3dc27e83ad0202) (w 0x108e37484a90a06 0x233c3498d451575 0x155c3748ccf09a2 0x2dcc2a1856f11a2)))) (q (q (q (w 0x12a42818a7f0ad2 0x19c337880a88b3 0xe8c5ac843f07de 0x71c21c845906f6) (w 0x33e445483ad0846 0x1ba407b810109fa 0x15a45b9801d1182 0xe8e254850314fe)) (q (w 0x19bc3ac8c9b1905 0x20a458380950832 0x202c2478d0d1152 0x150c2b788d1003a) (w 0x140c53f856916e6 0x19ba20cc3a30952 0xf240698b070826 0x343409488a91052))) (q (q (w 0x202c43d848f00ea 0x15bc46883a30832 0x23042b48b730a86 0x12a42818a7f003a) (w 0xe8c59f88288747 0x150c29d8b728747 0x10662398bdc8827 0x31c43d84238b06)) (q (w 0x343c1d684131122 0x29fc46083a31d32 0x1ba42548503003a 0x4740c48434818f) (w 0x3bc40978e251db2 0x17745b989c50e02 0x231c1bd848f0b16 0x28a41f6880b1052)))))) (q (q (q (q (q (w 0x1d1c094847300ce 0x108c43d874b0b06 0x31c46180df109a 0x13ec07b84f7075a) (w 0x3b942d7411d8dd2 0x1d644d486c10192 0x12642c585dd16e6 0x202c1bd89f1091e)) (q (w 0x21ec2c1847307da 0x31c461811d0846 0x13ec27b83ad07c6 0x13cc454411d8dd2) (w 0x11bc05582611a1a 0x12440598079010a 0x202c1e482871052 0x15b42b48b73091a))) (q (q (w 0x22a2130c56f11a2 0xe8e1a3835317aa 0x9841d18ad31bfd 0x1f42130c56f11a2) (w 0x383c46343c98c8e 0xd4c1d188a9181e 0x1b3c7828abb0c46 0x127c6628e608827)) (q (w 0x231c4f88a910b2e 0x2a1403e8f1a8847 0x141c53789970f0e 0x2dcc42683cf0bc6) (w 0x108a21ac56d0ad2 0x108e06f88c70b26 0x1774403818f13a5 0x297421a84230b16)))) (q (q (q (w 0xd541a983a31152 0x27040eb884d068e 0x104c46786cf0d62 0x2dcc2128261119a) (w 0x15bc468856d0ad2 0xe8e06388c30aae 0x383c46389f11455 0x22a2209c6b1086a)) (q (w 0x18b4315841316ae 0x1cdc33e86f70c46 0x23344e083a30e6a 0x155c06388c304c2) (w 0x9862b788d10d9e 0x1f921d1c94d11a1 0x3445428a1f13be 0x21341e785df0a0e))) (q (q (w 0x188c7828df881a3 0x3fc48844138b9a 0x18542d6882102de 0x231c1bd83830132) (w 0x104c1d68c9f07de 0x16d41ec87e50172 0x230403a88d10dd2 0xe8c454848d01a2)) (q (w 0x15bc2b6856916e6 0x21ec06388c30aae 0xa646ff442384c2 0x193c2c58299918e) (w 0x3e448844359182 0x16b4410816f01fe 0x231c1bd80990c2a 0xeb400f8c9f07de))))) (q (q (q (q (w 0x1ba42da84130846 0x34421a88c100ea 0x2dcc1d188a9091a 0x98443d85570ad2) (w 0x230c2b6856f11a2 0x176414c4413818e 0x123406888c10826 0x21ec1d188a90c9e)) (q (w 0x15b42ab856916e6 0x31c461856f04c2 0x18b43158da681a3 0x3b8439b873502e2) (w 0x26441080ff02a2 0x16d41f180750be6 0x1a8c18b42999382 0xe744b483950d4e))) (q (q (w 0x234437483cf0a0e 0x5444d28cfc862f 0x26441080ff01f2 0xfbc5ee88c708ea) (w 0xe5603a86cf193e 0xd94209c04d14d9 0x2dd42cb84750cae 0x16142c588c713e2)) (q (w 0xa641ca83ad1526 0x34446683171182 0x98443d83a31152 0x23445b986cf084a) (w 0x155c2b785690ada 0x1ac437485b509ba 0x29b2068c0c71186 0xd942cb804d0cae)))) (q (q (q (w 0x2a4c4d884750b0a 0x27c42f98b75193e 0xf8c35885b5118e 0x98643d8075119a) (w 0x35f45f886190eb1 0x130c3f28b7306f6 0x12c4257823714d2 0x140434886a70936)) (q (w 0xc14410880b01ee 0x9842c5809901be 0x34435886e909ba 0x21ec06388c30e4e) (w 0x20840a9839484c3 0xeb464f88c70132 0x230c43d807504c2 0x38f2130c8cd018e))) (q (q (w 0x1a4c0e18e5100ce 0x8241088d8f031e 0x39346eb8d63100e 0x162c2ee80991c1e) (w 0x14d20e1c1c70dd2 0x3dc71d870d0faa 0xbdc3288a0c8423 0x17f417582110b12)) (q (w 0x128424f86730a56 0x13142cb88cf0cfe 0x37c2c9884b1522 0x231c36786b10dd2) (w 0x2bfa108c3e313e2 0x233c0f886c504aa 0x225c5528c830316 0x2f5449082fb0232)))))))) (q (q (q (q (q (q (w 0x231c40582110536 0x213413081c70386 0x31c461872701a2 0x2f3457f41c3919a) (w 0x2f5417d8c831086 0x1b1414d884d038e 0x20a406981fe84c3 0x98443d80750252)) (q (w 0x1c9c3ac41ff8132 0xd9402581fe8533 0x21ec5ba89ff1362 0x16d426e800d04c2) (w 0x2644f888c70d62 0x7fe06388c307c6 0x1a8c25883d906ed 0x225c49085010be6))) (q (q (w 0x264405829903fe 0xf8c06886e9109a 0x7fe0e183d50892 0x2a445778d770609) (w 0x1a9c24d84b106ee 0x1ba442688970a02 0x18b41368d3684c3 0xd1c39b8a6d0e6a)) (q (w 0x269c17881530346 0x10b443d83051042 0x2a4426084c31aee 0x1ba428086a70936) (w 0x37c36783e30d62 0x297407e82108533 0xa6407b882110f6 0x70c22483d503fe)))) (q (q (q (w 0x34406388c30b6a 0x13e20e1c8cd05a2 0x23041e78507073a 0x225a0e1c0d10386) (w 0x102c5738b73068a 0x23041e785071b72 0x7fe0e188d101a2 0x36645eb8a230291)) (q (w 0x23c04c85f30862 0x202c4148e3b1e6a 0x31c46181d700ea 0x225c07b81ff07c6) (w 0x2a02108c1c311a2 0x23c3378d7d0b02 0x464641811b1052 0xfda14cc6e91016))) (q (q (w 0x1d1c2eb88cf0b0a 0x297407e82990c7e 0x1ba42da821110f6 0xf8c06388c30d62) (w 0xb4444b88cd03fe 0x154a07ec1c311a2 0x29a4548811d01a6 0x1ac4d884751692)) (q (w 0x230c4638c9f1452 0x7c1f180d1018e 0x4744e48828803f 0x202c641801f0132) (w 0x46c46681ff01a2 0x70c46888970232 0x13c427783d5075a 0x119a00fc87b01fa))))) (q (q (q (q (w 0x7c03a8821193e 0x230c07b80fd075a 0x2dca00fc1ff018e 0x10c25883770a3a) (w 0x1aac4148dab197e 0x4a464f80d3075a 0x230c2da84dd109a 0x3f62188075018e)) (q (w 0x3f402580bd13b5 0x17cc3a388cf13fe 0x16d426e88c713e2 0x234406388c30d62) (w 0x23340ff83e30386 0x16a205ec1d7003e 0x2dcc1d2898b0c3a 0x98434886a701fb))) (q (q (w 0x3444268dab197e 0x7fc1f181c311a2 0x230c06f858b003e 0x2f404c8305018e) (w 0x2914519411d83ae 0xe94001828d0d26 0x264182858b16e6 0x3ca4522400383ae)) (q (w 0x84614686931466 0x2bac115858114a5 0x27fc414880b06f6 0x31c46186e90006) (w 0x24c20c866e8007 0xc04488291016 0x844179898b00b6 0x2344374884d023a)))) (q (q (q (w 0x7c0ff83e30386 0x26418280c71186 0x2f42c583d903ae 0x12c407e83768007) (w 0x36ac65f86910d4e 0x21341ec8003075a 0x162c00f81c311a2 0x75c05e8099060a)) (q (w 0x51401e811e8007 0x2442bf88291292 0x82c0ca880b0272 0x12c411b898b0fca) (w 0x36ac65f86910d4e 0x70c468884d15ce 0x264182858b003e 0x294a01ec1d7017a))) (q (q (w 0x20a4405837b112a 0xd7c05589ff0b02 0x3346958693164a 0xf6c1ea85c9085e) (w 0x1ba42da803d075a 0x7fc0e188d101a2 0x264182858b003e 0xa01ec1d7017a)) (q (w 0x70c468803d0862 0x62456b8b1a8007 0x1a4c1518da906ea 0x11d459b403d8b16) (w 0xfb429684a10123 0x2f626284c307de 0x2134707803d013d 0x127c3398090807b)))))) (q (q (q (q (w 0x2a442c48c9f0942 0xeb41ed803d118e 0xf8c06886e91882 0x31c461892101be) (w 0x2463a388ce807b 0xf42ee88c713b6 0x21ec52e892101be 0x23440ff801f0006)) (q (w 0x230c35882d10386 0x3f72001c8cd018e 0x2a4439c8a290ce6 0x3da200fc8c1118e) (w 0x11d423b8b4919fa 0x2f2a01ec49f0942 0xfb41bd838315f6 0xf62c784a1007a))) (q (q (w 0x1e043ad80fb0659 0x2f2c147896d0eea 0xf4261837b0706 0x1e3435885b510f6) (w 0x7c5a5858f0daa 0x233a00fc8c10f1a 0xc8419e8cfd1826 0xc0c5ee82e108ea)) (q (w 0x27c425e8bcb10f6 0x1ac41ed83ad06f6 0x34c1e788c1119a 0x1c1201ec0d701be) (w 0x14344678b73012a 0x11dc1b7840f176a 0xf41f6880b08ea 0x1ac41ea8d3f0ec2)))) (w 0x37406f80d31182 0x233400f882901ae 0x230c45483ad079e 0x3d818e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1080990918591905975),(2,10847144930335655264275),(3,905320292661993605),(4,220453289377796),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,14430150857),(15,571988751524885096258433638420),(16,26391030702085),(18,4280027460207342854149),(20,1747423596542001192),(22,936845489248256133),(27,139649050722388),(29,1031441426146369684),(30,72544072541023138473230342),(32,59243416400319521383055493),(43,39881545959617351220865758086777028660),(45,13825794191),(46,596759038545247553771170816135),(47,574474001738252496559116836999),(49,7969930299079092658311),(50,42374010715946587046437488984683856004),(59,712789),(69,73752924474574033730773044),(70,1071984270166769830),(72,17114333308),(75,16107044936),(76,127008962437172),(77,14363033792),(78,972894630654926900),(84,1144052852139155509),(88,563001636575420442),(93,117661972832342),(94,2535588436700863704136696369545236),(99,127008023158976),(101,47833453944854),(104,127008560046272),(112,46733271146501),(113,26297235908875982630600708),(114,86321663205428),(116,117107988783156),(117,86321663090740),(119,117108525670452),(120,117107988668468),(121,702643465285042229),(122,995412629463040040),(133,572025880072142871),(134,14647246270964299276292),(135,65289853135170858488602665),(137,999916229224898717),(138,970580657911900948314630455302),(139,391853303446970375),(151,75566055071188231870718099),(153,132504641413257),(154,72846340893921841952358536),(155,77078282306397989200248994),(159,6936813527567078408332),(163,97926681115942210632744964),(174,623995533130310267332200112324),(175,131955757547605),(176,631423775873361286408464285858),(177,8523265057949247488175),(178,596757225082668113935557902469),(179,1966243),(181,1080985420899664029),(182,8449478085502699847732),(188,67103352554077641459490897),(190,2576175538527306796195688103641110),(191,10773132750418941878276),(192,10773348923201055662084),(193,5172618633494152180603390147264674),(194,95119098552372),(197,92919806599220),(198,125905424130100),(200,828757449729155124),(201,125905692565556),(203,125905155432500),(204,774711505958502453),(205,391847804814934023),(206,1026915284316102788),(207,2069021200181584978961069907263492),(208,1026915284114505781),(219,17531416839961858464342022),(220,10847144912193109426215),(221,10847144907794660253702),(222,999916228754776209),(231,631419243840446822990715346996),(233,819750800968704134),(234,1035923583082487942),(243,309503447969474753250602401796),(245,572019281995743291),(246,122604070346807),(257,8892375597402300137668),(259,558479892791279660),(262,8449599696438547423365),(263,869298643609600052),(265,67627347927078),(266,963886877013344311),(267,30829748429675369062522886),(268,102266259734690),(272,4280108551390592573478),(274,4685981958108189401125),(276,4612176961917619044372),(277,1108005919353659542),(280,9798992004),(283,8523364137141049639047),(285,130302598029444),(292,292187097019033137788999819302),(294,117111747322004),(296,2353007127724150102341988797956100),(298,105016045478050),(300,8818480512172658114693),(301,8781695141208258961583),(305,490926998093725742),(306,117659019157544),(307,1130504672546816052),(316,314455812589526081664652034054),(320,522446697188892677),(324,8892267498363100971144),(333,12282388532),(334,12550823988),(335,12013690932),(338,7748474768760792842387),(339,8523359642333554999349),(344,32988905898004),(348,35667112023196807289184294),(349,1080950232232017972),(350,117661972627496),(351,9076775483595833262230),(352,103914923008052),(353,2535581003015998902780852609318953),(354,846777896022474804),(355,9002857885867223318580),(356,9002857885867223187508),(357,9002839868169239298100),(358,9002857882567748780084),(359,17046683772),(361,37783101282028116576337973),(362,4058747614811174461495),(363,34088551759894),(367,531454996156563478),(368,69217939977452939333476404),(370,8781695141207789461705),(372,38388006922695450907066412),(374,855785096552431766),(378,8523849751),(380,7932969247039644942388),(381,101717107875892),(383,106115288604724),(384,101717040758837),(387,572025879736991852),(390,37783211994021603106471980),(393,110621361578704934185582662),(394,16980033590),(396,42374213577181429352227435052864430230),(397,12214829110),(398,563017031214342189),(404,9335160512713877790870),(406,727944410174865749708068012038),(408,103916399468596),(409,1319610221861609481),(410,106115557072948),(411,869298642468118583),(412,8855504620655411175476),(414,16980090932),(415,103915459944500),(416,139100905906228),(417,139100905775156),(430,1148522920622260386),(433,55617339782623201728381015),(436,531481385576570927),(438,9002997515050206601364),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(450,454903698095767557),(451,981897982156013608),(452,17114333296),(453,9371900821838244265992),(454,68916040491872368980713512),(455,572024230805094463),(457,572025877320769606),(460,15436791927),(464,4686036009553142407215),(468,954875284611965060),(469,56630687973449),(484,76775645023141755612676297),(485,9076883578784056991945),(486,70125667467950870096281735),(491,2576175541550101140748553547317311),(492,8560329705974398378119),(494,963883583378350214),(495,1035941177416278150),(496,1035945575865442438),(499,76473634987712128990503090),(500,21104030014086741649686838333667352580),(506,954878033323925636),(508,36876591452319023630835731),(509,4685981960860659916841),(510,1139527816062410804),(511,56628540219439),(514,563005483926495240),(515,131956026753228),(517,77077544396112542662516937),(519,224306412503116),(521,328801808682393607),(523,127558852305022),(526,4612194981816908292169),(527,986377388634980484),(528,531481387455733807),(532,279807093676073700546348187692),(539,125908377215139),(541,131956026777801),(544,959370087072161844),(545,563017031415865413),(546,37886811428488304026186199505822326836),(550,69827377635407),(551,6308945990),(552,69827377619015),(553,33854018585800178959499308),(554,38387453479846891496267846),(557,572019280922140745),(559,990910679572701236),(561,932341889620869256),(567,16040190086),(568,50583239565348),(584,8892253978219175354504),(587,314470623664994976676645617668),(590,68726724976693),(595,14757823148216879308818),(601,1108005919353659527),(602,68726725238869),(605,851249056633888804),(607,1080964527896445060),(610,50583239688212),(611,508963389520404559),(612,8560329707622524969126),(613,29140346839060),(614,9298122889585092427828),(617,990910679573102740),(621,126456790220902),(623,609133602644027140251121541158),(624,486445391383535689),(625,67103426737412490719936669),(626,65894427121817113412665477),(627,51682885550102),(630,46733271195701),(636,999917878962077846),(639,118211393167510),(645,562979093835259945),(649,35667591764660558150385714),(650,999917878961823879),(651,76169447817605800964571188),(653,58337681387912967446872221),(654,112710479151237),(655,2535603291982183741980529763196974),(656,70126220951342823417462991),(657,846763051743076492),(658,563012081197359145),(659,594281042293027106009832898692),(665,191323345494100),(667,572013781216305193),(668,8560329705973458854023),(671,16980287575),(672,8560329699926614810760),(679,9002853371271070253108),(682,106115288719412),(684,122408425127858525367083029),(685,563012082606710829),(697,77078097834465200302645448),(699,572025879736918108),(700,56630687965263),(701,63775231475731),(702,495452587550908438),(710,15436906723),(712,1819484489450373164),(713,522473088756654133),(717,454917444139032612),(718,1360506089663429686865404858113580070393495573),(720,8043748802220925706402),(723,2535548814156867580247910194921476),(726,1062977070777794724),(728,594283158466672309414565298359),(729,515040184249637175666559483956),(731,247613700187344257582085865478),(738,74357129233564145680179283),(739,3800421132488084480022),(741,172884214058017037191601902706234969505836),(744,4612208498112274735177),(746,8412688192242478899252),(762,572025880341037166),(763,508950742452011053),(764,1787975784867209222),(765,62129789706317),(772,980486898678163469707078221865),(776,30829748465705265861550086),(783,454910297112125460),(784,1135039063399170220),(793,906210496653208166023113195598),(794,2555860942179922658159066190561298),(795,38085258954455229361668140),(797,8892375605649576943782),(803,76775645059170552631640265),(804,1144046262788341934),(805,1080995317645164718),(806,3800470679781305139209),(814,4169450593401734242312),(817,571983915489803958286568579094),(818,332152148205239727653391809335481335980036),(819,126456790237286),(822,8892402627796626940069),(826,43985364615173),(827,8214556646256115929675977248096260),(844,85771907293237),(852,1135007170179334231),(862,572025877454987272),(865,4280131069390273093677),(866,16980549684),(868,16443547700),(869,16443416628),(878,2576175538829058685301822352474158),(880,37782141925220649498222633),(893,1085494519158989001),(894,563013731471810620),(895,15436054630),(899,609124836751513567388557918260),(901,1135026966891733116),(902,218257957208073),(904,584376917663376681140766351505),(909,68726725247036),(910,12953288830),(911,8449599697538193727694),(913,531458295094239254),(916,309519165997400627436425879556),(918,15089900570890291265540),(923,69826371108926),(924,55530236723205),(925,8117414164280441520273),(927,1148536666665402503),(928,995412629463302216),(930,1031427681043161140),(934,9298118361792853803060),(937,8456732784),(941,213856219611140),(942,8523276326),(943,216055242866692),(944,218254266122244),(945,4612100396326377136148),(946,213858904293420),(947,222652312633348),(948,224851335888900),(949,9003002018649833971859),(950,2656511300495478931460),(951,869299743725289634),(952,106114147401768),(953,531481387455406087),(955,3219749),(956,3252517),(957,4990062091780815136696132941717512),(959,3350821),(960,3186983),(962,3252519),(964,3350823),(965,216057927548972),(966,40135865565191),(967,217707194990636),(968,213861052039244),(969,222105241501740),(970,224854020571180),(973,216060075294796),(974,69827377856572),(975,125357278593124),(977,626473526762809309505466318900),(979,47831507435527),(981,35062243352582662803349524),(982,3252549),(983,3318085),(987,3252551),(988,3318087),(990,222657145061452),(991,218259904036963),(992,217709342736460),(993,224307217989731),(994,216060880781411),(995,3318097),(996,4706086068968265568331063597539381),(998,3318109),(1000,1071983720276877513),(1001,46731995824133),(1003,69825901027369),(1004,756685010740740136),(1007,67625804152854),(1008,900800198816596040),(1009,139652204838999),(1010,105562915258500),(1015,609136020643681736443536408710),(1016,37783433390990833404969005),(1017,1143994578694602878),(1018,21103786568223535939442643953273323524),(1020,139103657705574),(1021,1787959289978093572),(1024,1112515566226948150),(1025,990910679707410577),(1030,8523251547150365327510),(1039,1085493418573504648),(1040,382846104058011670),(1042,4686004481607575781446),(1051,74356059178275094828253334),(1055,30240126844950),(1058,972894631258914949),(1059,756672912958324776),(1060,77078282130749906077515828),(1063,572019281996062758),(1064,261235719509737512),(1065,1031445275242807497),(1066,531481385576685615),(1068,131951194325124),(1069,7969961830873688367239),(1071,139102651064468),(1072,4612194980716322824245),(1073,544758907139085352216846114964),(1075,2576175538829833489089161882615852),(1076,14647106647829904506884),(1078,2576175540341064618137738807779374),(1079,139103723774005),(1081,534854476883351220476549963817),(1082,19276098101260002734855728285442482217),(1083,35665599322618872151064580),(1086,486444288650321940),(1092,43985364615209),(1097,1080981019094589574),(1099,1080982120351064196),(1100,1144046254264082485),(1101,139104327958615),(1102,68725651234869),(1104,4686035995257410584622),(1105,255033179546553311831286497284),(1106,1148538315999994006),(1107,139652339761278),(1109,1062977070776754213),(1115,8412422444675662381108),(1119,454900949786730537),(1125,33853243714465441887322120),(1129,1044961014946766885),(1130,287220224957064504800886964228),(1131,287220224957064504802296365062),(1134,4612194980714644938793),(1135,855785096552194183),(1136,8892393620049025999012),(1142,55616048501530842670792756),(1149,972894630990553221),(1155,454917444139106381),(1164,558497487125069900),(1169,68725584339004),(1174,4685981958111276752969),(1176,69827377741879),(1177,62129655373895),(1178,999917878827942045),(1179,222656809050118),(1180,4990044759106894469259077324824638),(1181,46733271162933),(1182,572025879736991845),(1183,4353895510643671613462),(1184,463922444504735766),(1185,4706053883131596377779641322233988),(1186,869275001425002620),(1187,32989040254996),(1188,8117549263472565567628),(1189,67624126308374),(1190,8523595831),(1191,51682885394454),(1192,47832917008437),(1193,7933018796532291616915),(1194,1148536666665402518),(1195,69827377725500),(1196,968386083561070727),(1197,47834259308599),(1198,126458200227942),(1199,7969952822025367101492),(1200,531485236082286662),(1201,33854018585810625662386222),(1202,549711271869839663621918179485),(1203,68726255427661),(1204,8523368657784919367830),(1205,572025880072536158),(1206,88255274563518880117227524),(1207,38387674912837219144867860),(1208,125908779966665),(1209,32989040255012),(1210,12952928328),(1211,69827377872958),(1213,959372835784204340),(1214,30240126828564),(1216,3320765255823988736044),(1217,382843355748802580),(1218,9002857885865813893172),(1219,35062243352582662803062790),(1220,490925348289355796),(1222,999920078052466833),(1223,9076653869361651695763),(1224,292188005152419547238335954948),(1225,563000536661000252),(1226,7932928714642998607924),(1228,594281344598273486264265146503),(1230,59380540940356),(1231,69826907660338),(1232,522474188402360356),(1233,572025875709927444),(1237,269901457077455982749745725444),(1238,572019281996005438),(1239,69824827285557),(1241,572008835561537558),(1242,4612194980716322824212),(1243,572025879736934463),(1244,995399429887311988),(1245,572009384579162156),(1246,4612190472718649008206),(1247,4280059002999605207060),(1248,69826907979835),(1249,31131979875570177766735876),(1251,4868352778273971378809521342300212),(1252,131956228079773),(1254,30226466255621554296102916),(1256,572013783363952695),(1258,531458844581601318),(1259,4686036008454100631597),(1260,604181238061297195829993455729),(1262,68726255394893),(1264,74357940935341591244529847),(1265,17114251318),(1267,64382089098034530724585524),(1268,17114824828),(1269,69827377856604),(1270,522471988305362964),(1271,39881525645021003246296769028114382961),(1272,1026930679088848965),(1273,8855464076159572877366),(1274,1148555905367113890),(1275,454914145604223049),(1276,1067421839351775324),(1277,56826302378620841930334260),(1278,8855464086055177527368),(1279,40136872591401),(1280,4949472509238775234883043886080148),(1281,8412616117598292582454),(1282,954845043612090420),(1283,81919790981188),(1284,9002857885867558862900),(1285,490917101146767368),(1287,30575955898485086596765260352919887942),(1288,68725651431484),(1289,554006529867948052),(1291,4353927053983474966566),(1292,563009333223923732),(1293,8523296573793340145704),(1295,38552297649236088332736271831444766852),(1296,851275997957562420),(1297,105565801267252),(1298,8560262142083442729029),(1299,495452589698629654),(1302,4280027468455894876180),(1303,382843355278901268),(1304,9002839868169843277876),(1305,46732801359908),(1306,309512213788597724866498904108),(1307,88255274414892394825711620),(1308,9002970478055991173172),(1309,270245117720600596),(1310,19275996689211984476503616796529999918),(1311,30226466282644251840389124),(1312,69825297104947),(1313,2535593370930415711978624376782852),(1315,3763527634444456624148),(1316,8560320698775009263749),(1318,9076843046387409870887),(1319,563017031214735452),(1320,454903698095988777),(1321,7674638263315883761806),(1323,65289853238766847614820412),(1324,454903698095939622),(1325,75566940623001156706558099),(1326,1040437078246473768),(1327,1108007568553975958),(1328,609136625549358438073316745351),(1329,7822320299544079278120),(1330,8560271153680745021573),(1331,9002984003701568995476),(1334,40135395975206),(1336,69825901289545),(1337,68726255132717),(1338,572024230469492830),(1339,604184865318429938479321612437),(1340,14362534021),(1341,631419243840446821342454792354),(1342,981900731069595794),(1343,1040450275608510671),(1344,1108005919353659590),(1345,9076770979995400183955),(1346,972895730301067411),(1347,572024230805119023),(1348,47832715681845),(1349,869298643609600157),(1350,9003042556540749717573),(1351,1130507972356915350),(1353,628947897750361596845895565510),(1355,8560262142083442728969),(1356,1144046262788087982),(1357,38387490413869084560539692),(1358,454893802491289620),(1360,1004372544080191591),(1361,69827377684535),(1362,55615199897253658359308340),(1365,314474553079813667132507897902),(1366,563012082606833700),(1367,1144052858179518559),(1368,8523251547150365376687),(1370,2555860939762476901350322098241609),(1371,1031444175731146949),(1372,896281203945783334),(1373,69827377741886),(1374,69827377684542),(1375,9408708773487305965734),(1376,846777894210412596),(1378,16913170549),(1379,508966136688713776),(1380,8855401035659521876039),(1381,463918595878494230),(1382,9076843046387410083975),(1384,4612235521361185718349),(1386,572025879736934494),(1388,572022030170824763),(1389,1022420481855488052),(1390,207990551248609640026606813188),(1391,4685981958111545188425),(1392,563017027187785773),(1393,1098997070629675155),(1395,1148536666665304214),(1398,106115556941876),(1400,8449437545956878884916),(1401,9076874545743393079471),(1403,959377234501894184),(1406,105011884302430),(1407,9002857885867223064628),(1408,936857034120347781),(1410,40135731363845),(1411,8523368657785120546951),(1412,1085464276951466120),(1413,8117414159882394960005),(1414,56631627399206),(1415,1148524020133707828),(1417,532369834232725859626782916743),(1418,9408695262138332397718),(1419,116559507546152),(1420,16174883009),(1422,7969930299079092404295),(1424,9298185943824139460677),(1425,572013783632502857),(1426,140200551833772),(1427,37783433390990831190089736),(1428,106114147385384),(1429,70126220906306276448321669),(1430,9371972920119111884869),(1431,1004367593928802326),(1432,72544035548438752324468776),(1433,32988906012692),(1434,16913301621),(1436,9076667383459068690484),(1437,7859069666459330330664),(1438,792713258406576209),(1439,118211795460148),(1440,11275321384),(1441,17114136616),(1443,563009333827960868),(1444,3136320334185749331972),(1446,218256749289476),(1447,64875347238962),(1448,4685981958111746252841),(1449,7932969250889076490292),(1451,69826907979831),(1453,522468140417458196),(1455,64875347238931),(1456,274751466596843564),(1457,47833655091220),(1458,4686022498755535306799),(1459,564567156693471051244406808628),(1460,60480052543558),(1462,4353895527687108616233),(1463,73752592536779443454320692),(1466,454910296977907753),(1467,33854018585804027250196524),(1468,4685756755037546512428),(1469,7674750854955835465861),(1470,9002880406064718839860),(1471,1783487578738401321),(1473,9371914363979785339006),(1475,572025879736918076),(1476,76170739305852197136924732),(1477,27203708975712865108738092),(1478,117107988676660),(1479,56627600588807),(1480,6198813155830515793960),(1481,9335043411426850447508),(1482,37783285817029995511898167),(1483,563013731270230075),(1484,9408965508355497582782),(1485,283753167957860360),(1486,4353940564784772931625),(1487,572024230804594735),(1488,504452641725202508),(1489,8117436673482283974708),(1490,504435047391412268),(1491,4280131069388460826629),(1492,314472437422483618816598573094),(1493,8523395679932775022793),(1494,8523538487),(1495,8449437545957482864692),(1496,9298127387684947132540),(1497,70126147096801535897665589),(1498,1783494178157273166),(1501,531481387656945711),(1502,522476937315917860),(1503,59380540940324),(1504,8449437548706731819060),(1505,55615199843205515028537396),(1506,9408663734191759081622),(1508,1112492474402897972),(1509,1040457421158686772),(1512,522473088353935396),(1513,8560320698774203703348),(1515,121509860868253),(1516,75566940623003356736667826),(1518,43985364631593),(1520,563009333827764284),(1521,108312969494662),(1522,116561655931021),(1523,1148524020133584948),(1524,55528558764037),(1526,14646962515047495122948),(1527,454892702778335252),(1529,8449568153646620778548),(1530,4706086069875033720002935811768373),(1531,90714608631849),(1532,56630687899667),(1533,68916446482412814499717262),(1534,1085494519158989007),(1535,35062575393970490674806804),(1536,572022029969711126),(1537,1144020420103487600),(1538,572022031244574779),(1539,64874877435942),(1541,16174809214),(1542,33853944789827131569438764),(1543,314474553264290110670476247093),(1546,8892375605650314944687),(1547,117660697100374),(1548,9408947493957323702462),(1551,91811972677640),(1554,463910897484898340),(1555,1040453574143418569),(1556,37783101318059662709833774),(1558,72846304000439192561197192),(1559,604183655912936430039030988932),(1560,508967235126427693),(1561,74357129233564152391712914),(1562,38388006990269788900204597),(1563,7919591511),(1566,14462706768234515324934),(1572,4280131069392286523469),(1574,495452590436966473),(1576,70125667463443971732283528),(1577,609136625549358428175966994566),(1578,8560262142083443769477),(1581,8560329651539981877303),(1583,67103352950434537419497510),(1587,8191327264457543311495),(1588,968389929234120836),(1589,572025879736737840),(1593,36876591452319024235061298),(1594,4353895526039519092809),(1595,563005485335814217),(1597,98531217821736868141146180),(1600,531481387455881295),(1602,119989577323913041765015622),(1605,722992045518114597826852093956),(1606,216057591799814),(1610,3732416503301393357200823033716806),(1611,563012082741321796),(1614,4612194980716322824252),(1615,454910296508121096),(1616,609136020532996765652469596297),(1617,4990042280206309504225034221305990),(1618,4353940564784773193801),(1619,463922444504588329),(1620,47832446959624),(1626,792713258540793937),(1629,9076770979996407218326),(1632,69827377872991),(1633,531454995955236871),(1634,572019281391935567),(1636,563012082607079492),(1637,161084493905996),(1639,139102651064516),(1644,54432000286740),(1646,10846928735012546469897),(1648,1031441426750709908),(1649,9003002018649834406021),(1650,64877494984723),(1651,36876591371247083512586293),(1654,4612235521360849969229),(1655,9408884439714182586569),(1656,954846144130785364),(1657,807167736395659413863899660294),(1659,9076870068535266394247),(1662,27203967239142594794635270),(1663,8449581680390569533588),(1664,563013729055580196),(1665,139102651064453),(1667,1139529467276443796),(1668,64875347238965),(1670,8523276341),(1671,9076798002144061571207),(1675,17531453724441157293981700),(1676,562982942461566996),(1678,72846340893922941463986312),(1681,999917878291013789),(1682,572025879736934462),(1686,1031445275242733716),(1688,2535603286540910613948541442342918),(1689,8449581680389965119635),(1692,1135039063399170237),(1693,968375087236694163),(1694,7674768869354344947848),(1697,4990042282019735149658621567631494),(1700,8892375597402300121224),(1703,8449599694788474675347),(1704,4686022498755535159343),(1705,9335178535360133562461),(1707,382836208453361669),(1710,563017029335531597),(1711,69823657410009289765077124),(1712,923324245609709713),(1713,1144046262788145329),(1714,8523251547150365376678),(1716,591805464962424588981524570308),(1717,7932987261437885997188),(1720,968389930576437382),(1721,106115086925878),(1724,1842018980395655174),(1726,119860794368133),(1727,558508482577014832),(1729,69826907922514),(1730,418877101442629640),(1733,563000534513369133),(1734,131957436235919),(1736,69822679662614),(1738,17047142519),(1740,9408884439712303341743),(1741,14362787959),(1742,4990047236500343860770863308939272),(1743,30830486416546749686530052),(1746,572013781216206870),(1749,1148536116573946006),(1750,62127776063527),(1752,39035414544391),(1753,252555787978608090124245843972),(1754,999917878961578119),(1755,2353039319001465177594693394219044),(1756,127008291610825),(1757,17047404663),(1758,8523726935),(1759,77078245444448234050519202),(1760,572017629976780822),(1761,16980181064),(1762,38386900045993434027507756),(1763,454917444138770437),(1766,30829305680793252013326340),(1767,2140029502323630850052),(1768,4353895526038042361863),(1769,277332120254906584634660798468),(1770,69827377897575),(1776,999917878961954963),(1777,20771581045707274954056086919127334982),(1779,17047535735),(1780,116558701961237),(1781,418884249006489676),(1784,4686022498755535536207),(1785,35062833720445117183467541),(1787,26642407428),(1788,16174809212),(1791,1974396),(1792,4686022498755535536175),(1795,8523538514),(1797,46733808074805),(1798,138552828133500),(1801,563013732344258651),(1802,963883583378350217),(1803,8117526762517462917253),(1804,13429734148748914294845),(1806,454892702644117512),(1808,391853303446970388),(1809,869299194305118257),(1812,463901001410486280),(1813,522473088689348653),(1814,56629010030633),(1815,224855966539780),(1816,1103486374659940518),(1818,31131795439656287464644612),(1820,69826572509271),(1821,46732801130504),(1825,405368501919383624),(1826,161082346160172),(1829,40135395975204),(1833,34156250045217882449068076),(1834,4612194981816908029993),(1836,30829600855720029130375172),(1838,69827377356839),(1840,34156176249234388490338350),(1841,508966136688746544),(1845,563013732343971891),(1846,97926090784102505085575189),(1847,454910296508039221),(1848,309515537338333352333466976260),(1851,563013731203326020),(1852,563005484866117705),(1854,33853944789819433645621292),(1855,46730720731144),(1857,508963389318815791),(1859,238713322789208069),(1864,51132458672198),(1865,628947897750361596845895303334),(1868,1108007568553976006),(1869,7969916788280344510597),(1872,37480980458049306242957332),(1880,572022031244574771),(1882,68727664771132),(1885,62129655373872),(1890,77077839584549018143350918),(1893,1112516666678870180),(1895,37782363340203724858834988),(1897,463918594066391081),(1898,572022030506639422),(1901,30225285519868054475153412),(1902,558479892791279653),(1903,558480992504234021),(1910,19275834390316237638534209163440996356),(1915,178676478173188),(1916,9408884439714383716527),(1917,9335083938325132976273),(1919,122608030015634),(1922,69827377872990),(1924,70126147164368727669645445),(1928,727939572700690847966047551493),(1929,1040457422299799716),(1932,950363987329343654),(1935,522450546083667988),(1939,504435047391395879),(1944,62870636630557474967060520),(1946,9999400968),(1947,9003056068993060733037),(1950,279801652587471652243129090089),(1952,745559),(1957,69826371108911),(1959,224853684822022),(1963,463918595274473513),(1964,16979918888),(1966,8560262142083443753095),(1967,16980426854),(1969,56631157776391),(1970,982960056644340609500383092757),(1971,16980508784),(1973,609138438975003871660595593416),(1978,74356280566225577106915463),(1982,1108003719927685321),(1984,4686004479958308077606),(1987,8560257637934060462242),(1992,1148536116573970630),(1995,567042432419825985219523575880),(1997,130300517253180),(1999,117661972742198),(2010,490943492714561614),(2014,4353895526038445301828),(2016,28715308972093318854197292),(2017,522468140014272531),(2019,74357424394980130828124294),(2021,609133602644441523650286469254),(2023,563017579627978772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755658 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c187826d1c89 0xb5c16e81e3146e 0xdec5e5887b0356 0x1ac64f83ef118e) (w 0x37c06e803d020a 0x1b5406388c3003e 0x230446683ad1152 0x16ec62f401f879e)) (q (w 0x1b3c6a8403d875a 0x1e6c3ee8566813f 0x3f63678a86819b 0x4760d686df0571) (w 0x26fa08fc2bf09f9 0x6ac66141398d7e 0x70e0b88a0a832b 0xe5c30a85e50b51))) (q (q (w 0x846219860e83ff 0xb2a121c4b70175 0x5bc1654261851a 0x92c12789d48533) (w 0x5dc10842b98daa 0x8461008d01093a 0x22ea15fcc171189 0x1acc4a382b51cd6)) (q (w 0x1a145ce88d485d7 0xac415a817102ea 0x17941cd8202860b 0x8d40998198861f) (w 0x1a5c76585a90062 0x207c2f2839b0d8e 0xc400d83748267 0x10dc2c58f130796)))) (q (q (q (w 0xbcc4be8826862f 0x19b40cc81ef03d2 0x21440541e982de 0x21c33480b2868b) (w 0x7a42d6823b068a 0x34cc06080c501a6 0x124c6b4843706ea 0x11a43ab839b0bca)) (q (w 0x150c099831707c2 0x306187881f12e2 0x20c01787c919fd 0x179440f80c10736) (w 0x1f440f40c1803a 0x304005869917ea 0x3c24079400b8bca 0x134426986a3095a))) (q (q (w 0x17941cd86c70016 0x1f468e80168017 0x12ac5d9837703fe 0x1344106876b0d46) (w 0x17941cd86c7086e 0x11fc1e640c18016 0x151c06040c5802e 0xdd4101400b8016)) (q (w 0x2c04e85e5086e 0x12247ae40c18736 0x1a8c4af40c5818a 0x31406040f397a6) (w 0x179400580f30736 0x12ac53e400b92e2 0x1847ba40c1895a 0x38b40ac8ca681e7))))) (q (q (q (q (w 0x2e284800a8267 0x16b20f4c6971831 0x1ab438a41ff9f36 0x5b42aa82ec8407) (w 0xc3e44b8b528477 0xada18bcccb0301 0x211a0edc1db1c6a 0x1d5c43d434580ee)) (q (w 0x1f64076882286cb 0x208a1b7c85b150a 0x209444383db1676 0x2d5c43c836f075a) (w 0x1b3c1b2888b0a06 0x343c3748b3086df 0x208c3aa8b3b111a 0xdbc2ab815910f6))) (q (q (w 0x2d041b285030952 0xc84431882286df 0x2234363888514ae 0x3d41b78d0709aa) (w 0x222c00e85030952 0x1b1c1c6436f86ca 0x2b521c6c4d509a6 0x26dc598439587ae)) (q (w 0x21ec443888b0ee2 0x12a42818a7f06ca 0x200c402439d86de 0xdbc1ce888d0a8a) (w 0xfa45bb436f8a06 0x268c58289c10742 0x21fc2b18a711b7a 0x4a457b877101de)))) (q (q (q (w 0xd14081887b1046 0x11241cec0d30da6 0x2fea1d1c36f1106 0x126c57b84d50d8e) (w 0x11b44478d8310f6 0x151c49a84d30ae2 0x220c24284110da6 0x20141d1882306de)) (q (w 0xe9657b887a8747 0x17fc7b58623060d 0x1a3c36388850be6 0xe3426a88870d16) (w 0xe3644183451116 0x295c19081491045 0x30455b843f110a 0x3d4269838d0956))) (q (q (w 0xd141b2888b0746 0x1dc41d2836f1106 0x1dc422d839c8183 0x21fc1b788831116) (w 0x21ec1b280c1074a 0xc945828dce8183 0x113c1db882312f6 0x21e41aa834d094a)) (q (w 0x2af40818d830ac6 0x304284887f1546 0xdbc44183450da6 0x258a07ac87b0ee2) (w 0xd3422783af0dba 0x29c46de856306aa 0x10cc3698abd186e 0x1bc407a879d0e32)))))) (q (q (q (q (q (w 0x142443f887b0ee2 0x220c1a286ad0182 0xb32060c4b706de 0x1340db40f58326) (w 0xdbe7ac888c868b 0x1d5c445438d95aa 0xe3643d838d073b 0x3ad21d1c49b0985)) (q (w 0xe964c08ecf0de6 0xe921c6c38d1681 0x2d6c55543b789da 0x21b41db8ad90e26) (w 0x17444d1862d0c56 0x37c36786b112d6 0x304440809906de 0x87c76743b7910e))) (q (q (w 0x2ca21e5c9eb0cc2 0x181c1d243cd8de2 0x2d5c43c43d78f3a 0x2d0c44786cf076e) (w 0xede1c6887f1116 0xf8604780eb0291 0xede43d8757076d 0x254a15ec0c10579)) (q (w 0x10043ec8c53072e 0x1bec21d8a6514c2 0x162c4208db90a0e 0xfa61e786e90bb6) (w 0xe3444383b7057a 0x14040218c68857b 0x16d426e83ad078e 0x1d745a0438d8dd2)))) (q (q (q (w 0x21b21dbc1a310f2 0x1b3c1c983070c5a 0x8644f08386878f 0x162c420861b0c32) (w 0x11d432c43f78dd2 0xf1c06684570823 0xfdc44684b50ba2 0x222c1db809904b6)) (q (w 0x21fc35884dd057a 0x173c060888107d2 0x162c2e683d5075a 0x862066c5fd0dd2) (w 0x1ba42c5825b13c2 0xd4c4b1897684b7 0x21e40e9823f0aca 0x27ac286852f04b6))) (q (q (w 0x1854446888f070e 0x193c309874b0c2e 0xaf442085fd019a 0x33dc06088810b6a) (w 0x162c2e785cd07aa 0x19c79840cd8dd2 0x74c129825d07de 0xeb42e78cf710fe)) (q (w 0x37c51641d38b9a 0xfc1fa81d30132 0x16ac1bd8be502de 0xfa435880cd0b52) (w 0x162c2e680c11102 0x8a4238403f8dd2 0x234c05e40cd81be 0x2d0c44783c7019a))))) (q (q (q (q (w 0x21fc358888b0ba2 0xd94060888101be 0x1ba42c585cd075a 0x1b241f486c1111a) (w 0xd4c43c403f807e 0x188c66082bc817b 0x28b201fc88d007e 0x16a42d5837b02de)) (q (w 0x3d6401f41d381be 0x3840c0403f9682 0x30a43be83231a02 0x159407e851f0f7a) (w 0x1744378831d0aba 0x1ac42c78755111a 0x220443f85d91116 0xaf443d80990182))) (q (q (w 0x8a65a083e9007e 0x30a43ce81790795 0x13bc59480c11102 0x188c14a81a30bae) (w 0x370416d82d701fa 0x15742b283531296 0x1ba42c582bd0aae 0x1b3c01f85d91116)) (q (w 0x3dc11488791682 0x12f41f7417990f6 0x4041c6812904b7 0x20143da870d07c2) (w 0x12d44f5879b0f82 0x17444208b610c0e 0x2204378809f0d62 0x2bb414a82970182)))) (q (q (q (w 0xf5c43d81790aae 0x115c1148879052a 0x1bc404f82bd12ee 0x222c5a086b10ba2) (w 0xfa443f803f0bb2 0x5e641180c11102 0x1e0c3e28c730f35 0xb6416d80490376)) (q (w 0xe341478178871b 0x1bc44bb809f08ae 0x16d415e858f0ba2 0xfc2ec888b0d62) (w 0x30444083e910fe 0x8a443c8b410d9e 0x12841fc403f86de 0x2d041a9803e813f))) (q (q (w 0x31ea01fc22910f2 0x30a41b741798f6a 0x8a4183836e8453 0x221c15e855d0c4a) (w 0x8a615e8565007e 0x7ae1a681eb110d 0x1b5c5b28dad0425 0xf3443d42bd8c4a)) (q (w 0x221c31286d70e66 0xfc0f5822906aa 0xfc1b2888a807f 0x15742b2840e807f) (w 0x8a658c887a83d7 0x1b5c5cf82410425 0x99401f8b408427 0x2c5a01fc0c11102))))))) (q (q (q (q (q (q (w 0x10c4c343658182 0x30444080d31722 0xfc29586c916fa 0x127c1be8cca86df) (w 0x1304262802b0302 0x2d821c6c0df08e2 0x41439182d70362 0xc9c1858b4e8363)) (q (w 0x1eac0d889370f4a 0xe341b7887916f2 0x3ad411383210b1e 0xfc29589eb0de2) (w 0x220435b87710d9e 0xe1c224887b0182 0x152c2a4853d111a 0x6c643f803f1046))) (q (q (w 0x17121b7ca070599 0xe1e312867f1542 0x21ea1dbc2290361 0x18944bb80bd0aaa) (w 0x220c1f488871116 0x2f61db81b106ca 0x2f4446854b1045 0x1f6205ecb41007e)) (q (w 0x15245d7895912a6 0x220c0d8803f1082 0x2f4411829b06ca 0x2cc41a888a0817b) (w 0x223443d8b190ee2 0x2f443c88230a96 0x220c1f4803f0a56 0x25ba05ec1b106ca)))) (q (q (q (w 0x2cc4445862502b2 0x221c2958b190ee2 0x2f406f86bf07d2 0x152c44680c11102) (w 0xd9444181b1007e 0x223201fc82310f6 0x2214295854b0aee 0x3ac22240bd807e)) (q (w 0x21e41a38555061e 0x160c2ab89311576 0x18944438db90876 0x2e1c60783070642) (w 0x1d5444685ff12ce 0x30444086cf017a 0x8a4445803f110a 0x21ec2838b43111e))) (q (q (w 0x5e63cd8178817b 0x167c111879d1651 0x220453186bb0c06 0x6c601f88850182) (w 0x21e4026804b05b9 0xccc2aa8937193e 0x2bb40bf82c50efa 0x304440803f110a)) (q (w 0x37c01380d302de 0x167c34286830c3e 0x220453186bb0b2e 0xfc442887f0182) (w 0x2f443d81b10d9e 0x2f42ff8b28817b 0x2d0401f888510f6 0x2f611386c2807f))))) (q (q (q (q (w 0x6c61f9844b193d 0x131201fc03f0739 0xfc43d42298e26 0x208c060888104ca) (w 0x30603b80ba807f 0x20c2132c6db133d 0x19dc3c943658a7e 0x1140268c9e873b)) (q (w 0x1f045d08c84876f 0x18bc2af8454878f 0x259427c43cb889a 0xf5e283898c879b) (w 0x37421f4c745007d 0xa4c0ba83051386 0xac433d86850522 0x4143ad4293856a))) (q (q (w 0x114196430581f6 0x1e0418282df1c76 0x11636a896d0eea 0x174a16fc9eb1179) (w 0x22ea182c5cf1d8a 0xf3c7c842df85be 0x1161478044865b 0x23fc45789311201)) (q (w 0xfd602683ee87e7 0xfde0a382710825 0xfa1fcc7551189 0x2bb416241fb83f6) (w 0x10660b6830e8827 0x108e34786a50591 0x20f20c6c18d007d 0x2d4a212c8271262)))) (q (q (q (w 0x1a9c163442f8ede 0xa7418f44318d22 0x18941da8a0e863f 0x7de0fb803e886b) (w 0x38aa21bc3091809 0x3b7410382b70d0a 0x10fe28488fa8873 0xcfc0498523027d)) (q (w 0x1424571413f8416 0x16042378258888b 0x288438085730e86 0x15bc1f083d71292) (w 0x267212cc08f01d6 0x1126356860b0886 0x24a448b8c97123d 0x342445e444b9256))) (q (q (w 0x14fc7cf44559b2a 0x1d5c42644599162 0x13821b9c37310b2 0x25143f2445b9356) (w 0x119e2f5803e88cb 0x28e221dc4930875 0x2e3450244698d96 0x11b607684e488d7)) (q (w 0x3402144c4990511 0x1b2c5b744718d72 0x11fe372857288fb 0x102a045c6c90115) (w 0x1adc73b440b8aea 0x121e00e8fc68907 0x1c1a1d0c6d90741 0x18f402e44898536)))))) (q (q (q (q (q (w 0x12360b389c680bb 0x24fa256c6af13ad 0x19c42c944cf8dbe 0x84e122821289a3) (w 0x2aaa0b2c5e502c9 0x5a42d944d78c5a 0xc16371830482d3 0xc62272c6b70ba1)) (q (w 0x225c4f743198dc6 0xeee1dd83ca89db 0x921e5c6bb17fd 0x19e426f402581ba) (w 0x43e439810e89bf 0xfa13dc27b007d 0x9fc01f427d84fa 0x61e0c3803e84ff))) (q (q (w 0xfa0c2c185007d 0xa0c01f427384e6 0xa16142803e8507 0xfa277c5e7007d) (w 0x17a401f44f18bba 0x13d62f0803e89e7 0xfa27dc5e3007d 0xbfc01f42fd85fa)) (q (w 0xa1e143803e85ff 0xfa13bc277007d 0x21401f427584ea 0x1fe03f803e810b) (w 0xfa03cc079007d 0x62c01f407d80fa 0xbee17d803e8317 0xfa0dfc1bf007d)))) (q (q (q (w 0x72401f41c18382 0x71e0e3803e8393 0xfa0c4c189007d 0x20c01f418f831e) (w 0x7be0f7803e8107 0xfa0e2c1c5007d 0x7c401f41f383e6 0x7e60fc803e83e3)) (q (w 0x75201fc1f5007d 0x75c0ce41d583ae 0x6660eb8198833b 0xa2a0fac1d70605) (w 0x75c2f9428b83ae 0x13f60eb85f08607 0x21a282c1d70bdd 0x75c044408783ae))) (q (q (w 0x75e0eb83008113 0x2ce2180c0d30cc9 0x70c3ce451f82da 0xa545d24523864a) (w 0xffc612821d180e 0x6b403a83ff83c6 0x141c21d84008a53 0x1b240c685ae8803)) (q (w 0x16a411a81988a6b 0x1bc42fa41998b5e 0x150e14281f88a77 0x10022a2c1c70ba5) (w 0x21641b987e108ce 0x146a1b9c41f06ea 0x1bac2a244018ede 0x5dc066887c883f))))) (q (q (q (q (w 0x105c1ba85cc8a37 0x1fcc1bc88590c72 0x13841148e6e86eb 0x382a1bcc0df0702) (w 0x37c06685950452 0x11c40248e708453 0x5dc52c8a511c3a 0x1c4c2cc441780ea)) (q (w 0x1ae415b82b10d0a 0x7845398f2689c3 0x6fc545454583ca 0x216427a83748a97) (w 0x1fda1bac7f30dc6 0x2ad418984a30e5a 0x2e82189cbf9076a 0x2b740f1454d9646))) (q (q (w 0xbfc26640218042 0x159e3588fc28aa7 0x15ae04782871611 0x1341da8b051b99) (w 0x4a401182b68ae3 0x13d401f402381b6 0x56a2b9c287038e 0x40c467874f155e)) (q (w 0x62401f415b9216 0x7bc69d82308aeb 0xbf42a140318062 0x150e3438eec83df) (w 0x1dba1c8c42d0721 0xbf40fb8d65030e 0x10b61d8845a830f 0x1bdc39b85651d41)))) (q (q (q (w 0x2a1c316845b8cfe 0x71c0f8457f8d9e 0x5bc71d891d00ce 0x10dc51981530c4a) (w 0x15fc103829115b2 0x1dbc10d834701be 0x249c1ad892b0d9e 0xdc435988710eae)) (q (w 0x233c17e83210506 0x17b4583815a8aff 0x2b40c485810142 0x6f40fc81f1016e) (w 0x119477f81c500f2 0x5240a280e70256 0x15fc47f85471c2e 0x1dbc0498357068e))) (q (q (w 0xc8414183710eae 0x21c446782fd1076 0x2c4c15d82c48143 0x2842a9829b030a) (w 0xdc43b780930eae 0x20ec19088710506 0x28640d88cf05fa 0x1d9a073c6cb0599)) (q (w 0x8620a2c9371f86 0x2afa0adc27f04ee 0xbba13bc1c705fa 0x184406427f85fa) (w 0x107c3b782fd07ba 0xf76313841086af 0x14605b80510165 0x20fa059c0ef0825)))))))) (q (q (q (q (q (q (q (w 0x1a0c084895b0b72 0x104e03b82148823 0x14c413786051cc5 0x1e543b287db0f2e) (w 0x154e23a87c088cb 0x2dc0df80930801 0x8c205bc28303e2 0x7340e88219025a)) (q (w 0x125c6628608839b 0x158c70389c1021a 0x158c33141d19802 0x24b448e44018206) (w 0x249c4788aaf1216 0xe9c04981cc8aff 0x175c40781490286 0x1b1c2c580d309b2))) (q (q (w 0x11c47486eb0252 0x239445688eb105a 0x1d8466483210a56 0x110c3ce8715021a) (w 0x260461483ad0046 0x33944a7849b0d06 0x40c7038c37089e 0x193c03b81670d66)) (q (w 0x18ac3118ad5135e 0xc741d0878f12d6 0x1b3c2b189c10de2 0x137443787f8839b) (w 0xbf40e384008b13 0x23c445d857f03a2 0x18940118589119e 0x7340818dbd129e)))) (q (q (q (w 0x1c9c3598563135e 0x73626e864f0d9e 0xbcc1a386a51271 0x71c33180f705da) (w 0x1cc78841d18dd6 0x4363c2810d0002 0xad4176c0270301 0x1e2c191829108e2)) (q (w 0x63c0f944018eee 0x43e2ff810e8aff 0x1bc431283951a49 0x164e06388c8872b) (w 0x11845308c550461 0x1f442ed858b0c8e 0x4a22ccc3cf0dd2 0xa92023c0470096))) (q (q (w 0x5bc25d404b825a 0xf4c0e4808c825b 0xf4e6518cba854b 0x13c42c5818f1491) (w 0xe9e1d38a668977 0x1b2c26a89b90591 0xd4c7588b4e8b3f 0x86415081868b53)) (q (w 0x7dc13d82730342 0x61e27d81c703f2 0x4d61cb85e50269 0x2e821e9c4a907a5) (w 0x6345e045b3884e 0x17261918f1e8b8b 0x173629286370cb1 0x80e3028e910405))))) (q (q (q (q (w 0x1b9c0b045d19716 0x71c27884c882c3 0xbbc12a81f28993 0x17865fc870c8bbb) (w 0x25844b584211f81 0x1b5c2c38a9b0e66 0x6fc24445e38de2 0x7ea19ac335041e)) (q (w 0x70402a8219030a 0x7060d68a1680ab 0x4400b801b0461 0x5e3aa88c28023) (w 0xd4c08e803d0381 0x15bc39f8d428037 0x15e4189403d8dca 0x193463b873907e2))) (q (q (w 0x7ca08ec587076a 0x54118405580aa 0x1fba007c019001e 0x185c47040158966) (w 0x8d40fd40198312 0x61450441c1845e 0x71403c81f0846b 0x71408d89948627)) (q (w 0xd0411a45e785f6 0x118a11ac6c505f6 0x17b401f43418126 0x87c2fb44638b1e) (w 0x144628885128bd3 0x3dc261849b1b55 0x17ae73789148a27 0x1a1418e8ca5062d)))) (q (q (q (w 0x248c15a82b10d02 0x336218bc4e501c2 0x1b4465283dd0e26 0xf944f685be87bb) (w 0x10a432c824106d2 0x14b43898ecf1ca6 0xc5c19283dd071a 0x233c20e84e50b92)) (q (w 0x233436880df0e8e 0x90646086b11192 0x4f405180790159 0x4f60b38a210576) (w 0x2d404a80a5080d 0x1214203409580a2 0x86218bc095091e 0x14405a80930146))) (q (q (w 0xc5c20d80150b02 0x28e372816700f2 0x12bc1ef812f1f95 0x1b9420d84150e02) (w 0x324067811e825f 0xf7c28e8d610462 0x4c418f40cf8022 0x4f405183170e06)) (q (w 0x2ba08fc2bb00f2 0x4ec6c6864b08c2 0x8644fa831f1732 0x47c13e82751442) (w 0xaec2b7816700f2 0xe9423a865e823f 0x4f627289231ca6 0x17121b4c4b50851)))))) (q (q (q (q (q (w 0xe962f382fb0576 0xa63b280290279 0x2e640978645019d 0x9d4377852b0146) (w 0x181c10c87170e36 0x47c2a780290436 0x59c1a4834f1016 0x1b240c686e50ade)) (q (w 0x231c41483a51152 0x1ac43a388cf083a 0x28e1a388cd1192 0x6cc38b86070051) (w 0x2d3c16b894b052a 0x28c36886b10202 0x231c41483a51152 0x23343a388cf083a))) (q (q (w 0x1a845cc40299192 0x47c32d82cd0c46 0x2d841318829043e 0x6342b7834f1016) (w 0x231c1f488a90d92 0x23243a388cf083a 0xc241a38321119a 0xf744c340a38052)) (q (w 0x17a41f584c2819f 0xb345b080d31e6a 0xb5c14686870366 0x1ac40808b4f0e46) (w 0x22a405183210da2 0x231c0c686c907d2 0xc843a388cf083a 0x26c46488cd0052)))) (q (q (q (w 0xa646188c10482 0xa2051c24b036d 0x6d426740298e96 0xe32088c3b90222) (w 0x1d3c014411f9d9e 0x2fe25080be8053 0x2f5c260849b1ef9 0x2634405412f8a56)) (q (w 0x4bc09ec56f0a0e 0x1acc06f86e51052 0x339a0b3c8c30052 0x59c04d41b38942) (w 0x1061cf804082cf 0x2634204853d09c5 0x141c0078495010a 0x14b43898428836f))) (q (q (w 0x3aec51a86608483 0x1a941b74263896a 0x1b242d685ab06f6 0x36fc5798a2084eb) (w 0xaec0c88267058a 0x17f413a42678536 0x62c13388288613 0x179c17d8de106e6)) (q (w 0x15bc37283e31152 0x99e3278507001e 0xdbe27981b71015 0xc3209ec52b0279) (w 0x3a0c09e871b0446 0x231c2ff8587177e 0x2324133882906de 0x1ac40b38747119e))))) (q (q (q (q (w 0x26c1c480290ade 0x264c1bd81fe8053 0xb9c12a81f0827b 0xa601488c282cf) (w 0x7e20ffc28306e1 0xa0c04281ff0a96 0xc8418441f985fa 0xa63a7802884cf)) (q (w 0x3b6a173c2230e35 0x251c4be85c9064a 0x17ec6f543098d66 0xf6c237436f8a22) (w 0x16e02d85cf0ba6 0x11401585130045 0x163c00f80df1466 0x22a414786b10b6a))) (q (q (w 0x231c169809086e7 0x2304466837313e2 0xa4001809b0052 0x17c1bb42d38136) (w 0xcb45738a650962 0x17e2838db9079e 0x3c16984fb0136 0x17a169c74b0052)) (q (w 0x1d3c169405f89f6 0xcb614e82c685a7 0xdce03e808306e9 0x29dc21e83390589) (w 0x63436485ab0b5e 0xce617f858b09e2 0x1dd419981b10f21 0x22a2013c02702fe)))) (q (q (q (w 0xcce014817f8006 0xb741a380f70631 0x1a8435381a305b2 0xcc166803f051a) (w 0x188411782390752 0x16ac2d78a77087a 0x162c278818d0d92 0x9a019c6d50052)) (q (w 0x39e44da8aad017a 0x231c4f884e5193a 0x230402f86b10712 0x244199803300be) (w 0x3c2b7805f0e8e 0x1d2c04d82d30052 0x9f41a040278e9e 0x1e1400287608053))) (q (q (w 0xce3a78002800b 0x9c02fc74f1185 0x20fc123819e804f 0x291c08480db01aa) (w 0x9a459e423992a2 0x34e2169c65b0cb2 0x22ac26242d9887a 0x3642b34319856e)) (q (w 0xf74161824081b3 0x17247e7831d0526 0x33c3b142c38d62 0x1ac441080ff0586) (w 0x2c5412f81d4819f 0x2632079c0f30e86 0x202c4608507025e 0x37c41486b1019e))))))) (q (q (q (q (q (q (w 0x9c2b786e50122 0x1d3c46640918e9e 0x2322048c091019f 0x246048812f8e9e) (w 0x97e03b80c11189 0x17e446a40918122 0x1b41d983f08587 0x1f0c5ca406d88ea)) (q (w 0xb0c6bc84b90f1e 0xb0e36a86b1128e 0x1e3c3df81b30ec1 0x1b5416183230e1e) (w 0x9ac1a782488367 0xa3c36a81a50572 0x1d8444e878e8493 0x12f455640d981b2))) (q (q (w 0x3640d98a9d02ee 0x355c36a81950492 0x33f20d9c28f0a16 0x9265ee89ff08ea) (w 0x208453680fb03cd 0xae63a389e883cf 0x244019c03313c5 0x2442da82b90366)) (q (w 0x2d345bf4091804e 0x33a0f3c82103ce 0x942048c25f0122 0x49409382dd052e) (w 0x38a4536806f00d2 0x4960d686d10d62 0x9462418a8d0969 0xae60758b0b0599)))) (q (q (q (w 0x1ac413682210249 0x35747294125835a 0x534340857d0162 0x301c08081590692) (w 0x4940d686d11c5a 0x29ea092c1ad09be 0x301c28081a3027e 0xa3435286a7053a)) (q (w 0xd3c3c742218dca 0x32d2161c8770692 0x1ca4173433384d2 0xa2a173ce4b073a) (w 0x33f41d1425784ae 0x9241d683b11b56 0x52c0a980f90162 0x34c15d8f350086))) (q (q (w 0x3d207cc0750d62 0x22207ac6c9067e 0x72c12e802d805a 0x153c166821902d2) (w 0x29b40f0826902de 0x3d45e281a30b02 0x231c364880b01f2 0x230420e829b00ea)) (q (w 0x141c4f488c91152 0x3c0488747004e 0x14ac4c940898e9e 0x16b412c832106f6) (w 0x1b2431082e3059a 0x14745d78197027e 0x46c40588c701d6 0x107414d8119112e))))) (q (q (q (q (w 0x1b9446488a91182 0x9c28389e909fa 0x22400780910e8e 0x3d41ae40898e9e) (w 0x27fc07980f913e2 0x3c46488a91182 0x15bc3728091004e 0x1a7c353874f075a)) (q (w 0x2242b7895509f2 0x2c02079c74713d2 0x153c2d68219014e 0x4fc36486210022) (w 0x3ac28e81971afa 0x107444b880b118e 0x13f446488a91182 0x11fc4f480f30e9e))) (q (q (w 0x1d1c0138091001e 0x22941e640a78112 0x95c05740f38ade 0x4fc040808f000e) (w 0x225c15d880b092a 0x1d3c07988a918ce 0x2440078089014e 0x1e019856f004e)) (q (w 0x348c6dc840b080d 0x1d3c41440338a0e 0x4944644007800e 0x15bc372874f119e) (w 0x2263a38027000e 0x36aa053c2bb05c1 0x3cd41ed80f70862 0x111a057c2c50576)))) (q (q (q (w 0x44164813b091e 0xa7418f81311392 0x18fc39e85a30b4a 0x175c2e98a7b026e) (w 0x5bc0c981e10346 0x162c03a86e5015e 0xa640f040af8d92 0x29ec15d81a30442)) (q (w 0x162c198833f039e 0x231c40580af0d92 0x230400f8075154a 0xb442b781f5119e) (w 0x1d1c01380070daa 0x1d3c00780910112 0x20a4044856f0066 0x20402040078e9e))) (q (q (w 0x1c067401f832e 0x9e0d683fe800f 0x97a019caed014d 0x11d42924007800e) (w 0x17e003805e8083 0xb0c09483491ec9 0x1732044c1011a12 0x5c47f40918cba)) (q (w 0x1c5c2978e7c814f 0x1d2c02f40af8e32 0x22ec1ad88ce81e7 0x3e6147850a81eb) (w 0x49675a82270e29 0x1e3a098c323172d 0x1fc42c41378ff6 0x24d4414407f80f2)))))) (q (q (q (q (q (w 0xf474c845d0a06 0x1b9407985030952 0x4ee2dd836e807b 0x3ca01ec74f0079) (w 0x7ea01ec03d003a 0x4fe04184f3031e 0x5a66f58d8b1301 0xf43a780c701e5)) (q (w 0x63e5a6883e807b 0x22607c82810111 0x8c207cc6c7074d 0xf20c9c897131e) (w 0x388c32f403d8ade 0x7ea0e5c3470e5e 0x10dc10341cf8312 0x2a6c7a589808443))) (q (q (w 0xad476f82b6844f 0x168462884068493 0x13c42d54257801e 0xa2e1928a3a84b3) (w 0x1cea061c0c30291 0x3bfc0a042998676 0x3470b808f065e 0x15b438f400d81da)) (q (w 0x358c2bf408f8ad2 0x34ec2e783d50462 0x162c0e3841f07b2 0x71c65040ed8dda) (w 0xe0c33a41419a76 0x3b627880ec85c3 0x38c2171c62d10cd 0x3c17e81c70ede)))) (q (q (q (w 0xc8c192878e863f 0xcfe5d281e2865f 0x1c5424f837d1819 0x5021a0c4c1098a) (w 0x140c254807f0232 0x8ac00841418dda 0x8621adc50709fe 0x3c1074219801e)) (q (w 0xd760078a8a841f 0x357a1b7c00f13cd 0x3c3d14375801e 0xdf6007876e86ef) (w 0x35aa1c6c00f1f0d 0x3c0b6439d801e 0x956007825482db 0x60a1cfc00f0911))) (q (q (w 0x3c4a14183801e 0xe960078a1e8747 0x8ea02bc00f00ad 0x3c217423b801e) (w 0xea6007851e874f 0x10621abc00f06ad 0x3c0fc43b1801e 0x2de00780b683f3)) (q (w 0x61a0b3c00f02cd 0x3c0ad4187801e 0x156007805482b7 0x177219ac00f0669) (w 0x3c0b043b3801e 0x7ec5f18d48801f 0x58623382310106 0x2321e6c3cf1655))))) (q (q (q (q (w 0x73a046c3cf038e 0xa0c0f841cf89e6 0x6a410981e287ab 0x41608283c287b7) (w 0xd5a1e1c6830981 0x3a4c2e782090c86 0x162c27886eb038e 0x4362b1810c8413)) (q (w 0x9cc558813f097d 0x162c29c8e9306b2 0x4fe37581c709f6 0x11921abcdb10789) (w 0xf1632c8661048a 0xdce17e8373030d 0x9de39382770546 0xf7e2738a970251))) (q (q (w 0x9662c586c704b1 0x162c0e384f10b9d 0xfae0c4818287cb 0x21421ffc6150e21) (w 0x165432c86610c5a 0x9ec10c417b82f6 0x294c02880aa8817 0x9ec31040518126)) (q (w 0x42055c1fb0b56 0x1f411844158902 0x7e440e40838106 0xabc38d4419917a) (w 0x92c2e0441b968e 0x10a60268146883b 0x63e3c78217031d 0xf9210bc21f1861)))) (q (q (q (w 0x824481442f8dd6 0x10c646289051162 0x3b610482fd01d9 0x8261dc806b07e1) (w 0x1bdc1408df70c11 0x1cd452089c10c56 0x1acc0a881530e6e 0x111e41084378d9e)) (q (w 0x1ebc3b3842903c1 0x4c475a8793055e 0x2e6c6a844298d66 0x224c26a445d84d6) (w 0x11be3fc891c88c3 0x23121b2c3651075 0x1206485847f8e92 0x20fc12385710195))) (q (q (w 0x32e084895101aa 0x11d45ee4247948e 0xc742e84483875e 0x1f7c2108ca50946) (w 0x4244a8841112b6 0x28fa210c3b50da6 0x12165828acb0946 0x2002244c7550151)) (q (w 0x12242c9448f8dd2 0x280419d831e893f 0x20ec2a3889310c6 0x22ec53f8b0701da) (w 0x140c1f18755123a 0x127e2c9849f0952 0x2a43aa8d0d11a1 0x5fe0bf88c88153))))))))) (q (q (q (q (q (q (q (q (w 0x23fc07680a10bd5 0x5fc3aa891d1176 0x2a624f83e30152 0x2a424fc3f91215) (w 0x12863aa85928153 0x5e00b81011041 0x128400b875502fd 0x32ea00bc0a907f2)) (q (w 0xeb454043f9875a 0x1286239870b17ba 0xd9c006836b0325 0x151c449893510c6) (w 0x122445d8b071076 0x206c28184a90942 0xf8c48e890b0dd2 0x3422388fe801b))) (q (q (w 0x5c054892b119e 0x1e7418f89f2801b 0x1354190833b0d8e 0x38c200bc54710c6) (w 0x13541ae8367037e 0x20d417e854710c6 0x2a62548503116a 0x445e8850d02d1)) (q (w 0xc8c15582af1be2 0x2e1c2ff8577108a 0x2c1c69d88330462 0x209c0e382fd01da) (w 0x1bc436784b70d66 0x140c2548a7f01a6 0x1e34192818e8327 0xdec1fa418f9a32)))) (q (q (q (w 0x35409384d31b9a 0xd242a3818f01a6 0x301c41e8b05069e 0x1b5468681011a12) (w 0x12cc18b418f851e 0xbf444982830282 0x22d441a80a9102a 0x1382054c48f0a06)) (q (w 0x20cc0f8857702de 0xbf407682830282 0xaae41387ff038e 0x1e62598079062d) (w 0xc8436389f305d5 0x1e4449886309aa 0x140c38488090506 0x38c2175c5470952))) (q (q (w 0x218c26a831786ce 0x71c17e8b071126 0x140c155854705d6 0x5c0c942ab8952) (w 0x1bc407e82ab01a6 0x7c200bc4a90a06 0x71c17e82830282 0x5c01b88bd103a)) (q (w 0x164c0c7848f0152 0x5e28184b707c6 0x7fc054c55d15f9 0xc8c700881308ca) (w 0x2e1c2ff85770642 0xf8c462843105fa 0x1bc418e8dbb096e 0x5c4868d0d1162))))) (q (q (q (q (w 0x9bc635811e802f 0x21842e484010f32 0x1bc418e86b301be 0x11940548370823f) (w 0x2e242bb83210646 0xbf4076828311ee 0x47c47c88af1022 0x1c241f1817f01fa)) (q (w 0x1bc418e80171a1a 0x40458240a9801a 0x234407688bd008a 0x247c4808861122e) (w 0x3400b83e30152 0x2a605d88c4808b 0x5e0068017008a 0xdec34583f913fd))) (q (q (w 0x11625484d309aa 0x2ee35985c9026d 0xb6c52181ab04f1 0x2ec06a8121107e) (w 0x1b3c359828f0502 0xeb42908a928177 0x1b1c4ff8303121e 0x134c26a837b0d1e)) (q (w 0x34c06a84290a56 0x1d41f18b050252 0x123c21b84a9096e 0x1bc422e831d0176) (w 0x140c08780750d9e 0x22205dc00d002e 0x226359828f0daa 0x2c1c41e854708c1)))) (q (q (q (w 0x245c3638089117a 0x12a408780bb123e 0x3400b80750a06 0x78415685108113) (w 0x1f340a3804d0a62 0x1e4c3d687bf0ec2 0x35403a86b30f1e 0xd340a783108177)) (q (w 0x1b3c19182911382 0x2ec214411f8de2 0x1d43598b27063a 0x19545ee40bb81aa) (w 0x296470e8121809a 0x103c2ae8f050176 0x1e3c3ca876100da 0x2c1409480d5023e))) (q (q (w 0xc745938447086e 0x1acc36786f108ba 0x79c49d406d80ea 0x1acc06f85c91aae) (w 0x18447438df6826f 0x154a0a7c0ff0f1e 0x29b40ba8dad1bee 0x2c40a7826b1c96)) (q (w 0x172409b81530296 0xe2c06f84e50516 0x1acc044806d1202 0x1b600b8075001a) (w 0x38743b08121060d 0x1e3c06a8a590bfe 0x47c58281290176 0xc7422e8447086e)))))) (q (q (q (q (q (w 0x1b46dd890d0de2 0x36006801700ea 0x5e26582250561 0x1b62de83450b7d) (w 0x88415a86850522 0xcaa044c6d10d66 0x2ccc05dc7bd0f4a 0x11d423b86810dee)) (q (w 0x22410282bd01fa 0xbba08fcd0d0c4a 0xd9c3498121837e 0x151c43184d506ba) (w 0x20ec46786ed05fa 0x140c254885f1176 0x5e10b8016826f 0x29a08fc625023e))) (q (q (w 0x47c06980df026e 0x341f18d0d093e 0xc4c1e9411f859e 0x1bb448080370a06) (w 0xdec363844a826f 0x12a42a384d309aa 0x37c480883d0a06 0x118c184418f81a6)) (q (w 0x5bc1a781a300ce 0x34246038b050252 0xf8c147810112fa 0x17b20c9c6d10b6a) (w 0x5040fd8897041a 0xdc09b85030a8e 0x90426241379202 0x3340c0838301c2)))) (q (q (q (w 0x1de43cc826f04c6 0x1acc2e4878f0f16 0x30c14c414190c2 0x2864169852b00fe) (w 0x24c0c4823d0bfa 0x18a41ae81ff06fa 0x30e17e8283047e 0x5041928a130639)) (q (w 0x4dc43089170186 0xa0c0c988bd05fa 0x63c468881d107a 0x47c3848dd5121a) (w 0x342da83e30d66 0xee40d785c28187 0x1acc11088d6823f 0x5e3128016826f))) (q (q (w 0x50624f885f014d 0x11400a846d1761 0x206c37685471006 0x140c42f88bb1076) (w 0x208409480a701a6 0x16d429b8437093e 0x34167807507c6 0x151c04740158186)) (q (w 0x9ac120418994be 0xf7405889871302 0x1bb40c4890109ca 0x54c0a580ff08aa) (w 0xa4c07b883d02a2 0x63c14585c90252 0x39546ea890d122e 0x30c03a80150e12))))) (q (q (q (q (w 0x3600685b50d66 0x3401e874f1189 0x1e147888760801b 0x16240e6892a802b) (w 0x24aa058c00d07c6 0x29c426e88a70a7e 0x102a058c00d0162 0xbf41ea40c384e6)) (q (w 0x234440e8067038e 0x4a401b891f117a 0x1dc1f18103039a 0x193207fcb63148e) (w 0x40c56581290d06 0x2c407f814b8842 0x21a41f740ff801a 0x2c9c0c4ca3f0f82))) (q (q (w 0x7320c9c0770d66 0x11d41f841e787c6 0x1dc2028deb075e 0x7c4141881c842f) (w 0x106c7a0821700ce 0x3b417e89170bfe 0xf8c12388bd038e 0x79c48f8077006e)) (q (w 0x11dc3028090844b 0x1dc0c981890dea 0x30dc048c48300ea 0x8f606a80db0da6) (w 0x3fc05881e7044a 0x143c4c84263801a 0xc8c5a3898104f3 0x156c145c417080a)))) (q (q (q (w 0x23740bb85ff14a2 0x89403a848304c6 0x2c406a80db0da6 0x79c46880ff001a) (w 0x19340c941e7801a 0x2b2c3ef85610d06 0x30dc1da8103089e 0x106a0c9c4210da6)) (q (w 0x17fc2638c771bc6 0x1dc36986b30b0e 0x3bdc0a34225876a 0x79c112819284c7) (w 0x3fc06d80d50162 0x14fc4f440b1801a 0x3fe00680b100be 0x15d20c9c74f0161))) (q (q (w 0x194255818304fa 0x3be431f8e150026 0x13c41f284c9060a 0x1b8c2c586c70976) (w 0x39ac15a4013838e 0x32458a40658d66 0x224c11881430546 0x86404982d28307)) (q (w 0x1d0c15086230c82 0x79e3718a8f05ee 0xa4e32c83330cb5 0xa4c31181e90b61) (w 0x60c0f3806100b2 0x91433040599c2e 0x14416984730c6e 0xd7c13e80930052))))))) (q (q (q (q (q (q (w 0x155c2b08059164a 0x40c094899100ce 0x156c1c280650642 0x71c00988c70bfe) (w 0x151c40588c91152 0x172452381931052 0x1b4c26e83e30d66 0x2c402f8727001a)) (q (w 0x1d3c405402981fe 0x1d3c12388a880b3 0x1f0423b83c480c3 0x85c4c8870d0ac2) (w 0x127420d8c370206 0x1b4c46385ff0ab6 0x4c06a80db00ee 0x4bc1f184dd00be))) (q (q (w 0xa43a7805900c2 0x4e07f800d0162 0x13a43448e2f0f85 0x24437984a30dfa) (w 0x392c70e82af055a 0x36c03a86d30d66 0x8f45b1402981aa 0x5dc2ff828a80b3)) (q (w 0x9b4135805911ba 0x2d8c06d80d50052 0x1b4c00980750906 0x3fc00680b10e4e) (w 0x189c1018dea8027 0x289c3ef86fd1422 0x1dc35989411596 0x48c1314029876a)))) (q (q (q (w 0x80c191816880b3 0x1a1c25186270c52 0x2b2c51387df0052 0x162014c3b500ee) (w 0xa40a580db044a 0x3fc00683b500ee 0x3d9c493400d8026 0xc5c4314013801a)) (q (w 0x2c1c293889319c6 0x34ec28184a90a8e 0x134411485968053 0x244c01488fd0702) (w 0x22e417e81c701da 0x20e4359803d07c6 0xf4494891b1a1a 0x4e0068013119a))) (q (q (w 0x24a402fc2f50251 0x249c030c075007a 0x22fc48940918eaa 0x218c1bd86c70642) (w 0x12a42a384d309aa 0x37c47e88390a06 0x23341f1809101a6 0x742009c00d0026)) (q (w 0x1d3c17e89290ac6 0x246c52380919172 0x246c04880cb0da6 0x4c48488cd0da6) (w 0x1fb41084091801a 0x45c3708f4f0262 0x34c2058c6b31c42 0x78c15782ad034e))))) (q (q (q (q (w 0xe845cf855f1c96 0x1bc406a80750da6 0x10cc2ac87ea8197 0x3fe359849d0422) (w 0x10a407f810d0f1d 0x36c05880750da6 0x2c606586f101aa 0x10142388dc5092d)) (q (w 0x148c0588177082e 0x35406d80750196 0x2c43a789288163 0x226c493807716c6) (w 0x4c4848091119a 0xf444c4013801a 0xf4c23688968123 0x151c03c8803090e))) (q (q (w 0x172a03cc6ed0a06 0x248c3ce852f06aa 0x1bc43598763015e 0x15942978340815f) (w 0x7fc1a38abb05d2 0x23f41bc80af0642 0x2064141883900f2 0x268c04888b905fa)) (q (w 0x16d41f186b30b92 0x1d5449386f10da2 0x37aa03cc03d1252 0x26847de82ad0a22) (w 0x1e7448984330b0e 0xdec19086c712ae 0x151c269886309aa 0x23f441c85030952)))) (q (q (q (w 0x249c03c80d301be 0x1b441f186b30eaa 0x2424466803d1252 0x25da03cc013001a) (w 0x268c54d898110aa 0x1b441dd8b230726 0x24635985c9076a 0x1a1c0988d8b0bc5)) (q (w 0x17843968deb0312 0x2443e0840f01b6 0x1acc1dd8b230726 0x24a2048cbf9076a) (w 0x249c04880af819e 0x3403c889b00ee 0x347b340798026 0x18408189088163))) (q (q (w 0x18649380750252 0x1a2c01c84871291 0x22e444b811b0232 0x14dc02284d309aa) (w 0xf40c785030952 0x20e42a380d30b6a 0xe603080df11fa 0x15e421380590909)) (q (w 0x3d5c0488bdd023a 0xe44848ac91da6 0xf8c03080df01b6 0x4c03c80b1124e) (w 0x116c399400d801a 0x340c1ce83288027 0x260201cc6ed199e 0x3c1431582e316b6)))))) (q (q (q (q (q (w 0x1acc2e4879503d6 0x18601e82ce808b 0xf445e4079893e 0x1a9411b40919162) (w 0x7bc0f9803107b2 0x71c27a828505fa 0x247c01e89048063 0x32e2b480108163)) (q (w 0x33e495803d1215 0x125a07fcdff0019 0x193c3a9410d960a 0xc94306879c8247) (w 0x2e7c72e81e28297 0x15120b4c6f10d9e 0xafa0c1c17708e2 0x63e00681898c9e))) (q (q (w 0x34340c9c7571151 0x162c0d041a7801a 0x15cc05a809300b6 0x1264143856b1612) (w 0x18ec37680671016 0x68627a82d114ba 0x38ec085c1510215 0x164c46188290342)) (q (w 0x340c787571192 0x6860d386cf01fe 0x520f3c7570b25 0x1e3c3d8879907ee) (w 0x5603a87950f16 0xc8c148834d0621 0xd740a1812b002a 0x14ac2c585d9182a)))) (q (q (q (w 0x1bc4327842911ee 0x34c16881690a46 0x23e446180d501b6 0x60c03a805f01be) (w 0x63c02f81e71bd2 0x1d407f800d0c9e 0x43200ac1a70342 0x4c2086c1030ac6)) (q (w 0x4ae359849d1f6a 0x34327810d0029 0x234401e88c4802b 0x2342098c757021b) (w 0x5a63a581438eae 0x25da00ac015001a 0x11ea0c1c63106aa 0xee41048393089a))) (q (q (w 0x60c3c987c70ece 0x1bf42b2812a831f 0x4ae35983231382 0x178a0d0c7570019) (w 0x161c63b80110a1a 0x2d41188181014a 0x15ac05c857b0922 0x1c3441482870932)) (q (w 0x19c038880b0ef2 0x268c0c1805f0f1e 0x63a008c6b30b92 0x1b1c09588c70296) (w 0x140c254854709aa 0x36c06a88c31052 0x231400880d301be 0x1b44006864f0342))))) (q (q (q (q (w 0x3409880ff002a 0x1d9c1dc81468023 0x116445d40a58f5e 0x1ebc0358146816b) (w 0x3fe3ba877d0eb6 0x170456580490145 0xadc3428687189a 0xed436886b30302)) (q (w 0x2c1411188a28093 0x2fe4084897d1a32 0x17020a5c6b30b92 0xc943428c4d0146) (w 0xfbc01582b1056e 0xed4368800100e2 0x192051c6b30b92 0x124032c3251312))) (q (q (w 0x52c08e80a301fe 0x1dc1da86b30b92 0x29c4327812317f2 0x128c63a86348093) (w 0x256c4a08a2710aa 0x1b4408489510822 0x18d2051cbf9076a 0x1a0c2518457083a)) (q (w 0x1b444a08acb144e 0x45207fcbf9076a 0x3fc0838059191a 0x29c402480db0146) (w 0x1dc1da86d10c9e 0x4600a800d0022 0x392a024c4cb040d 0x2b6202cc1710996)))) (q (q (q (w 0x28e368820702a6 0x235c59986850ee5 0x28c083c6d10d66 0x1d4094805907b6) (w 0x34098807500be 0xcfa02cc011002a 0x129c34440a39386 0x78c2dd85b90e62)) (q (w 0x3234004879904e2 0x37c36886b30772 0xf6c05186f90522 0x2603a80db01aa) (w 0x270c3c98a590149 0x35406d80df00ea 0x2f742d989fe8147 0x2704004855d0aca))) (q (q (w 0xf6c051864f0da2 0xe3c399400980ea 0x1a040a385bb0147 0x87c7a782b30f62) (w 0x392c5c781e1177a 0x1acc00481710386 0x1d406d80df0da2 0x5400680590262)) (q (w 0x193c2a640098022 0x2f742bc8f57084e 0x40c07f4059876a 0x44004864f00b2) (w 0x25f2004c00d002a 0x8c2006c9470446 0xa8c41b401187b2 0x251a00ac6ed0232)))))))) (q (q (q (q (q (q (w 0x22ca02cc97305da 0x22b445a88b10fa2 0x1de41038058814b 0x10bc37f40598f1e) (w 0x22ea052c0a50f3e 0x4fc07640ff8eaa 0x3fc17e879f0dfe 0x16602c87270c9e)) (q (w 0x188c08ac34d1809 0x1b3c02c8d0d014a 0x3fc264879e80b3 0x343405286491532) (w 0x1c9c3278059047e 0x165c213817a80b3 0x157435989811cc2 0xad415886851482))) (q (q (w 0x29631586b3040e 0xad407f87550141 0x28605282910d66 0x26047308ac70b2d) (w 0x5ec26140a58d66 0x103428c84790a66 0xac40a6826f014a 0x81c3e787db0f32)) (q (w 0x1a1c14887950f16 0x1cbc39582490d0a 0x28631586b30142 0x9bc0ab8ed50149) (w 0x1b3c6fb8127009e 0x36c3c987670f1e 0x2963c5879901aa 0x29437b855d0e69)))) (q (q (q (w 0x55402740a58d9e 0x6e46fb80a5024e 0x1eec3b387830782 0x1e543c9878b0f1e) (w 0x18ac05080d501b6 0x29600480591a1a 0xb9207fc14111e1 0x155c07f811d89f6)) (q (w 0x34c06f80a51382 0x1b3c31186ff0142 0x127c00480591a1a 0xad434080a28143) (w 0x28e36786b30442 0x37c07f801d014d 0x127c05080a301a6 0x312432c40a18012))) (q (q (w 0x2ea051c6b30c02 0x29635982b50aca 0x3fc0538c270dfd 0x28c05280d301be) (w 0x19f437b87370aae 0x2a1c1aa849f0d02 0x16405082050c5a 0x2e4a02cc0090d9e)) (q (w 0x20f447989010aa2 0x1d5406740a1921a 0x12c4041405980b2 0x10ec06884f70812) (w 0x13ec37485071b72 0x231446080a3879e 0x16600480591192 0x13ec6dc843b0a81))))) (q (q (q (q (w 0x245c01e8902814b 0x12ec6a782308177 0x230401888ac81a3 0x3fe4ba88c48063) (w 0x1640048dff012d 0x242401e892880b3 0x23bc00e88fc8247 0x23dc26488ae824f)) (q (w 0x52e5428598828f 0x3462c5853901a1 0x2d417e8aaf03a1 0x1c9c36988cf175a) (w 0x1620abc4dd08de 0xfac789417b8472 0x3c64718858b1df2 0x3d40e382fd04ee))) (q (q (w 0x3834467817b016a 0xa9c0ab892b09f6 0x162400484dd08de 0x33bc0b5405980b2) (w 0x13ec005858b01a2 0x3d60048dc281a3 0x34c06f8d0d0141 0xf426e8009001a)) (q (w 0xdf413f400d80b2 0x107c35280a30143 0x1ba410d8315038e 0x3d437f83cf09f6) (w 0x33a006c00d00b2 0x233a07ac4dd1a1a 0x71c20f86a50142 0x13ec1e780f51176)))) (q (q (q (w 0x1bfc374800d11e2 0x3602c821b0012 0x21bc68684811219 0x61a0b5c00d08de) (w 0x193c09f82a30106 0x231407f82fd0142 0x1c9c45886eb038e 0x286437821b0012)) (q (w 0x5ac050847f1219 0x24153805910de 0x20fa050c00d08de 0x254406d80d5033e) (w 0x242c0fe8a470212 0x3c77c821881b7 0x71c27d82fd04ee 0x24ac06d80b5119e))) (q (q (w 0xa9c050890b02ae 0x16410d800d08de 0x3434030400d8012 0x1662458414801f) (w 0xc543aa87510005 0x231a001c00f1ebe 0x1a472c400f92ea 0x7940ef857b00de)) (q (w 0x5c40fe86b304da 0x19c0a7812880c3 0x1a041488403150e 0x5dc1e58bef06f6) (w 0x10ec3278599122a 0x141c6dc8975150a 0x33c36783cf007a 0x23fc06f80f51176)))))) (q (q (q (q (q (w 0x23c448e84dd003a 0xc467800d0012 0x28403089748143 0x3400480f5119e) (w 0x21bc24f40038006 0x367a030c00308de 0x33944a7862b0502 0x2abc0818dbd089e)) (q (w 0x1c9c36986b30f4e 0xc485800d12ea 0x28603088cf0012 0x93c31586831b6d) (w 0x381c4e081771366 0x245461b81031b7a 0xd942a38d2d155e 0x233c4ba80a101a6))) (q (q (w 0x11bc153800d0d66 0x242c3698e0d0012 0xe393800300c2 0xc006c9e91255) (w 0x5c044400380c2 0xc846a940618c4a 0x1a7406f8b330632 0x22636086b303a6)) (q (w 0x370a050c0f3114d 0x1d4404b40b5803a 0xd5400940cf80c2 0x1acc68680cf0c62) (w 0x2d405380df0da2 0x1dc29f80a68027 0x4e00980cf893e 0xf6c0f282910091)))) (q (q (q (w 0x1bc0ba828101c2 0xe42024c0df0d66 0x1e4c09c8e0b0f5e 0x28ca06dc0df040e) (w 0x37c3598b8f0a86 0x6a41aa8f8081eb 0x22207fc6d10c62 0x25c00785e50c26)) (q (w 0x1be41a687330c4a 0x3d40b880db0522 0x12436880ff1b86 0x4c06780b5014e) (w 0xac41488438801f 0x37c007817717de 0x3fc06780b5014e 0x137403c80130d66))) (q (q (w 0x74480400f819e 0x3a009c03d11e6 0x25a007c0030012 0x242c46787571c72) (w 0x4da024c8f1003a 0x22631286d1002e 0x24001804911fd 0x35fc39b4049801e)) (q (w 0x184260821306aa 0x1bb44ba8625070e 0x1acc4678d0d1176 0x12dc706850701be) (w 0x41c094406191e2 0x5c044822100d2 0x1b4446789750c4a 0x12403080ff01be))))) (q (q (q (w 0x3400780090006 0x1ec04a4003801e 0x23ca006cb7b0462 0x20c2007c8e7007a) (w 0x34f200bc83d007a 0x126141808500b2 0x8a030c0f31201 0x30d2044c6b3129e)) (q (w 0xc447540958d9e 0xbf409f403191ce 0x230205ac8b11206 0x25d446040db8eae) (w 0x23043a788f281eb 0xb8c01488e481ff 0xc1c1928323105a 0xbf44fe89eb0f3a))) (w 0x230450d88ad01da 0x193c39388e711d6 0x53 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1015861),(2,119989651124386389173518340),(3,140203840405589),(4,598069),(5,132506520821961),(6,594277112988902384197436588177),(7,109959619199048),(8,70126220951342271513641092),(9,118205956390984),(10,7932969247590541787283),(11,10470015062),(12,8892371100950303449128),(13,549710667369640005756527239209),(14,14430150857),(15,69218419471201666581176372),(16,207990551248641166323510034440),(17,522446697188737029),(18,522464289576001541),(19,35667444213214969078292488),(20,33233276070161726324011339997633749032),(22,515043509127605939783022460969),(24,72845159788825337420759080),(25,594280436981427430575810945076),(27,139649050722388),(28,1139536614236266679),(29,1031441426146369684),(30,2089175),(31,8560081975006121230376),(32,4612194968620889382953),(34,2576175538828874181818542329266196),(35,4764893191),(36,65894021239397149448478760),(37,7748474770410060284051),(40,62871743471248288959930513),(42,574460400068223070638363279400),(43,4868352778273602443953339610202164),(44,119860794826897),(45,74357498236005668642996367),(46,72846304058972241673969799),(47,69827377135624),(48,14228111444),(49,7969930299079092658311),(50,68723033874452),(54,2393596711172995571839870068686888),(59,712789),(60,8456732758),(62,110510113611816),(63,1080944184649654312),(65,110510717607976),(66,110510650499112),(67,648593671881523241),(68,423386197285584901),(69,8449478081654073696308),(70,71939646596770362039918632),(71,1031446924980052181),(72,100064014549046),(74,4686036006804833083445),(75,16107044936),(76,127008962437172),(77,14363033792),(78,972894630654926900),(79,36876591452319023832162323),(80,14363033726),(81,1040449724913025064),(82,1040449724912566312),(83,14228095060),(84,14363033686),(85,2810226050486519311394213959276384946062688296),(87,16107159664),(88,126452293746774),(89,7859182271294428389428),(90,42207857216468938463253058509127204904),(91,4219219098032051554247719345258536),(93,125352782102614),(94,522473086676082733),(95,3136171686807120019475),(96,117661972832341),(97,106115355779112),(98,72846340902935088521052295),(99,127008023158976),(101,122609976590540),(102,563009882509713444),(103,16980295804),(104,631419243951194848026197991464),(108,309512818251381413798393987076),(109,16174874696),(112,46733271146501),(113,26297235908875982630600708),(114,86321663205428),(115,7859159749997756579892),(116,117107988783156),(117,86321663090740),(119,117108525670452),(120,117107988668468),(121,2089172),(122,13422690376),(124,8449581681490282053765),(126,69827176570927),(127,13422805064),(130,98530627489893313900109847),(133,69827377938455),(134,12885934166),(135,65289853135177458309832745),(136,56629748228103),(137,999916229224898717),(138,69826908110907),(139,391853303446970375),(142,8781690632659889889320),(143,4353927053984213049351),(144,74355948497810652570968104),(145,131949851967574),(146,563017031415988269),(147,1080982115585785928),(149,4686036009552471089205),(150,851271047671849061),(151,17114644582),(152,16174268502),(153,56630687752233),(154,8892362086603686486152),(156,414377898989232148),(157,160632553284789166517715519454216450359335),(158,70126146885093315647807548),(159,5152326320370296867074787543277608),(160,1139492077907394644),(161,17047625854),(162,14942385167844750966788),(163,69823288393999795127500840),(165,5152326320370296934640877722714295),(173,132503634845736),(174,623995533130310267332200112324),(175,131955757547605),(176,596752388346232359206310166568),(177,8523265057949247488175),(178,72846230208954349823115397),(179,472950223541218124266982146088),(180,1974398),(182,1031430430359216180),(188,252566972018359216770139103300),(190,2576175538527306796195688103641110),(191,1080982120954642486),(192,10773348923201055662084),(193,69827377815599),(194,95118829191208),(196,16174989398),(197,90718635196456),(198,125905154768936),(200,828757449729155124),(201,16174727222),(202,531454995955261447),(203,125905155432500),(204,604184865318429929678664278057),(205,391847804814934023),(206,1026915284114505769),(216,3726625152293264719880),(217,37783101286531714995626025),(219,70125888860401650514403368),(221,10847144907794660253702),(222,999916228754776209),(223,100617059360808),(224,8744801627218558124072),(226,100616522227752),(227,127005875298344),(228,127004801294376),(229,477901681466652512088847155263),(230,900789752046477365),(231,69218419592814251562041384),(232,571983915489628312953298804776),(234,1035923583015108649),(235,101717039816745),(237,2353014545691577165555859915350020),(245,224308895670348),(246,122604070346807),(248,6789194543930004275240),(249,8560118009300832780328),(250,105565532897321),(251,8560118003803140194344),(252,574464933872151079666161164328),(253,8560118009300698333224),(257,4612235519709502054470),(262,8449599696438547423365),(263,106115557081140),(266,963886877013344311),(267,309519165702410369137503707144),(268,12483674284),(275,314467903286734919235539517484),(277,1108005919353659542),(280,9798992004),(282,1139511322648936488),(283,8523364137141049639047),(285,8449478081103512387636),(288,2535581006038608631249452161957932),(289,117660696887381),(294,117111747322004),(296,73752924623181822760280149),(298,12819341489),(299,4868352774949056449018109610827912),(300,8707903660213207859240),(301,3431477243815175299080),(303,14363033685),(304,9002839860471583375411),(306,8523276338),(307,574473395282612384192801513524),(313,106114751782952),(314,584377824689692690899568074804),(316,2393604138208584055510399237406724),(317,106114751766568),(320,522446697188892677),(321,106114751537192),(322,132504104607784),(324,1085473622800318600),(333,12282388532),(334,12550823988),(335,12013690932),(338,8781695141206379520040),(348,73752592410659408877494324),(349,1080950232232017972),(351,14362214486),(352,103914923008052),(353,119688009821171855262924804),(354,846777896022474804),(355,9002857885867223318580),(356,9002857885867223187508),(357,9002839868169239298100),(358,9002857882567748780084),(362,4058747614811174461495),(363,34088551759894),(364,1135039063399112893),(367,9372080996613356224566),(368,46734613487621),(371,1393950397825614921576736153499205874800017412),(380,7932969247039644942388),(381,101717106917416),(382,106115288719400),(383,106115287646248),(384,40545916528941491425696306624047783940),(385,1080992018976014377),(387,572025879736991852),(390,37783211994021603106471980),(391,72543482146128639558713396),(393,55617340003327623834951720),(394,16980033590),(397,12214829110),(398,563017031214342189),(399,9039945033746757287976),(406,9002857887516893413428),(407,1783494176009527342),(408,103916399468596),(410,9076667382909312073768),(411,869298642468118583),(412,594281042772628935630511308840),(414,16980090932),(417,139100905775156),(427,98531217785703672605646884),(429,1108003719524982934),(433,55617339782623201728381015),(434,117662039638140),(436,2535581007550134876691203979870252),(438,9002997515050206601364),(439,7859141735599918260276),(441,4685801179857093704423741577404456),(442,8523395679932774531204),(443,76473819184913245789143092),(446,106115691372716),(452,17114333296),(453,9371900821838244265992),(454,1044953324943122615),(457,572025877320769606),(458,4686036008454905978964),(460,15436791927),(463,9076667379610039926836),(464,572025878461734959),(465,574469468155712448459428782212),(466,4706091021635264689054720682549380),(467,7932969247040047595572),(468,9076829514694921470004),(469,56630687973449),(472,72543998754043544495751220),(473,4990047223805073543605530114949160),(475,454910296507867143),(477,572025879065714767),(481,522471988775264276),(483,277328795266207825829244248134),(484,76775645023141755612676297),(486,8560329700476840386693),(491,999920077985357969),(493,572013780679335944),(495,574469467897426447399787872276),(496,8117414155483543019572),(499,76473634987712128990503090),(500,1031427681042202664),(505,9372081013110996713556),(509,4685981960860659916841),(510,1139527816062410804),(511,596756318056230483889757593745),(515,131956026753228),(519,224306412503116),(520,463925193283657781),(521,963886877013368887),(524,5152306504261396438747972255531048),(529,1022420481855356980),(530,1144014371380240478),(534,255046176606008900353307754500),(535,1071983720276615208),(538,3732416491514292797456696350531657),(541,14631444681),(543,117111478526085),(544,959370087072161844),(545,563017031415865413),(546,1098995420556927123),(548,563017030543646797),(549,76776087785532471915823172),(550,69827377635407),(551,6308945990),(552,69827377619015),(553,33854018585800178959499308),(558,38387896309805343018655752),(559,990910679572701236),(563,132506789158952),(564,959370085729984564),(565,81922609545268),(574,8117540287063797243956),(577,508954591950872617),(582,594281345004146896826260308020),(583,135804115271734),(591,14362312790),(598,572025878931587117),(601,1108005919353659527),(602,68726725238869),(605,1040457422299242536),(614,9298122889585092427828),(617,990910679573102740),(619,38388006967750691788636218),(621,126456790220902),(626,563012081533165641),(630,4868350298464477935338960794452081),(631,132506789388328),(632,128108608659496),(633,128108474212392),(637,128108608430120),(638,1080992019110232105),(639,118211393167510),(642,1080992019110461481),(645,562979093835259945),(650,999917878961823879),(651,76169447817605800964571188),(653,4612140928722553610260),(660,4353936061183467905065),(666,8560320698773867495464),(669,69827377938542),(671,16980287575),(672,8560329699926614810760),(682,106115288719412),(699,572025879736918108),(702,495452587550908438),(710,15436906723),(712,1819484489450373164),(713,118211795746918),(716,628946084029577262529404018834),(717,454917444139032612),(718,1360506089663429686865404858113580070393495573),(719,35893476559428740029472571504878059572),(723,2535548814156867580247910194921476),(724,69826908110903),(731,247613700187344257582085865478),(738,8449437548705657290792),(739,3800421132488084480022),(740,563013729055580180),(746,8412688192242478899252),(753,314474552710833739215743172652),(755,968374534258720808),(784,1135039063399170220),(793,906210496653208166023113195598),(819,126456790237286),(852,1135007170179334231),(862,572025877454987272),(866,16980549684),(868,16443547700),(869,16443416628),(878,2576175538829058685301822352474158),(893,1085494519158989001),(895,15436054630),(902,218257957208073),(910,12953288830),(913,531458295094239254),(916,309519165997400627436425879556),(928,995412629463302216),(934,9298118361792853803060),(942,8523276326),(943,216055242866692),(944,218254266122244),(946,213858904293420),(947,222652312633348),(948,224851335888900),(950,2656511300495478931460),(956,3252517),(957,4990062091780815136696132941717512),(959,3350821),(962,3252519),(964,3350823),(965,216057927548972),(967,217707194990636),(969,222105241501740),(970,224854020571180),(973,216060075294796),(974,69827377856572),(975,125357278593124),(979,47831507435527),(987,3252551),(988,3318087),(990,222657145061452),(991,218259904036963),(992,217709342736460),(1001,46731995824133),(1003,69825901027369),(1007,67625804152854),(1009,139652204838999),(1016,37783433390990833404969005),(1018,21103786568223535939442643953273323524),(1060,77078282130749906077515828),(1063,572019281996062758),(1065,1031445275242807497),(1066,531481385576685615),(1069,7969961830873688367239),(1082,19276098101260002734855728285442482217),(1083,35665599322618872151064580),(1086,486444288650321940),(1092,43985364615209),(1099,1080982120351064196),(1104,4686035995257410584622),(1105,255033179546553311831286497284),(1107,139652339761278),(1115,8412422444675662381108),(1125,33853243714465441887322120),(1131,287220224957064504802296365062),(1135,855785096552194183),(1142,55616048501530842670792756),(1155,454917444139106381),(1164,558497487125069900),(1169,68725584339004),(1176,69827377741879),(1177,62129655373895),(1178,999917878827942045),(1179,222656809050118),(1182,572025879736991845),(1184,463922444504735766),(1189,67624126308374),(1190,8523595831),(1191,51682885394454),(1192,47832917008437),(1198,126458200227942),(1201,33854018585810625662386222),(1203,68726255427661),(1204,8523368657784919367830),(1208,125908779966665),(1210,12952928328),(1211,69827377872958),(1213,959372835784204340),(1216,3320765255823988736044),(1217,382843355748802580),(1218,9002857885865813893172),(1224,292188005152419547238335954948),(1226,7932928714642998607924),(1228,594281344598273486264265146503),(1230,59380540940356),(1238,572019281996005438),(1245,572009384579162156),(1246,4612190472718649008206),(1248,69826907979835),(1254,30226466255621554296102916),(1256,572013783363952695),(1260,604181238061297195829993455729),(1262,68726255394893),(1265,17114251318),(1269,69827377856604),(1272,1026930679088848965),(1275,454914145604223049),(1276,1067421839351775324),(1277,56826302378620841930334260),(1279,40136872591401),(1281,8412616117598292582454),(1284,9002857885867558862900),(1292,563009333223923732),(1297,105565801267252),(1298,8560262142083442729029),(1303,382843355278901268),(1304,9002839868169843277876),(1307,88255274414892394825711620),(1310,19275996689211984476503616796529999918),(1315,3763527634444456624148),(1318,9076843046387409870887),(1319,563017031214735452),(1323,65289853238766847614820412),(1325,75566940623001156706558099),(1330,8560271153680745021573),(1337,68726255132717),(1338,572024230469492830),(1339,604184865318429938479321612437),(1340,14362534021),(1343,1040450275608510671),(1345,9076770979995400183955),(1346,972895730301067411),(1348,47832715681845),(1353,628947897750361596845895565510),(1362,55615199897253658359308340),(1366,563012082606833700),(1372,896281203945783334),(1373,69827377741886),(1374,69827377684542),(1376,846777894210412596),(1378,16913170549),(1381,463918595878494230),(1382,9076843046387410083975),(1384,4612235521361185718349),(1386,572025879736934494),(1389,1022420481855488052),(1391,4685981958111545188425),(1392,563017027187785773),(1393,1098997070629675155),(1398,106115556941876),(1400,8449437545956878884916),(1407,9002857885867223064628),(1414,56631627399206),(1415,1148524020133707828),(1422,7969930299079092404295),(1424,9298185943824139460677),(1426,140200551833772),(1427,37783433390990831190089736),(1430,9371972920119111884869),(1431,1004367593928802326),(1434,16913301621),(1436,9076667383459068690484),(1439,118211795460148),(1444,3136320334185749331972),(1446,218256749289476),(1447,64875347238962),(1448,4685981958111746252841),(1455,64875347238931),(1456,274751466596843564),(1458,4686022498755535306799),(1459,564567156693471051244406808628),(1460,60480052543558),(1462,4353895527687108616233),(1466,454910296977907753),(1467,33854018585804027250196524),(1468,4685756755037546512428),(1469,7674750854955835465861),(1473,9371914363979785339006),(1475,572025879736918076),(1477,27203708975712865108738092),(1479,56627600588807),(1486,4353940564784772931625),(1488,504452641725202508),(1489,8117436673482283974708),(1491,4280131069388460826629),(1492,314472437422483618816598573094),(1493,8523395679932775022793),(1494,8523538487),(1495,8449437545957482864692),(1498,1783494178157273166),(1501,531481387656945711),(1502,522476937315917860),(1503,59380540940324),(1505,55615199843205515028537396),(1508,1112492474402897972),(1512,522473088353935396),(1516,75566940623003356736667826),(1518,43985364631593),(1520,563009333827764284),(1523,1148524020133584948),(1524,55528558764037),(1526,14646962515047495122948),(1529,8449568153646620778548),(1531,90714608631849),(1534,1085494519158989007),(1536,572022029969711126),(1537,1144020420103487600),(1539,64874877435942),(1541,16174809214),(1542,33853944789827131569438764),(1547,117660697100374),(1551,91811972677640),(1554,463910897484898340),(1556,37783101318059662709833774),(1558,72846304000439192561197192),(1559,604183655912936430039030988932),(1561,74357129233564152391712914),(1563,7919591511),(1566,14462706768234515324934),(1581,8560329651539981877303),(1600,531481387455881295),(1605,722992045518114597826852093956),(1610,3732416503301393357200823033716806),(1620,47832446959624),(1636,563012082607079492),(1646,10846928735012546469897),(1648,1031441426750709908),(1650,64877494984723),(1654,4612235521360849969229),(1656,954846144130785364),(1657,807167736395659413863899660294),(1662,27203967239142594794635270),(1670,8523276341),(1671,9076798002144061571207),(1675,17531453724441157293981700),(1682,572025879736934462),(1686,1031445275242733716),(1692,1135039063399170237),(1693,968375087236694163),(1700,8892375597402300121224),(1704,4686022498755535159343),(1710,563017029335531597),(1714,8523251547150365376678),(1720,968389930576437382),(1721,106115086925878),(1730,418877101442629640),(1733,563000534513369133),(1736,69822679662614),(1738,17047142519),(1740,9408884439712303341743),(1741,14362787959),(1742,4990047236500343860770863308939272),(1746,572013781216206870),(1753,252555787978608090124245843972),(1754,999917878961578119),(1755,2353039319001465177594693394219044),(1756,127008291610825),(1758,8523726935),(1760,572017629976780822),(1761,16980181064),(1763,454917444138770437),(1766,30829305680793252013326340),(1769,277332120254906584634660798468),(1770,69827377897575),(1779,17047535735),(1781,418884249006489676),(1784,4686022498755535536207),(1785,35062833720445117183467541),(1787,26642407428),(1788,16174809212),(1791,1974396),(1792,4686022498755535536175),(1795,8523538514),(1801,563013732344258651),(1804,13429734148748914294845),(1808,391853303446970388),(1812,463901001410486280),(1814,56629010030633),(1821,46732801130504),(1825,405368501919383624),(1829,40135395975204),(1833,34156250045217882449068076),(1840,34156176249234388490338350),(1846,97926090784102505085575189),(1852,563005484866117705),(1855,46730720731144),(1865,628947897750361596845895303334),(1869,7969916788280344510597),(1885,62129655373872),(1893,1112516666678870180),(1895,37782363340203724858834988),(1917,9335083938325132976273),(1947,9003056068993060733037),(1950,279801652587471652243129090089),(1963,463918595274473513),(1969,56631157776391),(1982,1108003719927685321),(1995,567042432419825985219523575880),(1999,117661972742198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755658 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51a05ac0b51209 0x3b600e88f9079e 0x3b607680b51189 0x1bac2e7868f13b1) (w 0x22c427d82a5038e 0x142400e89051062 0x22bc27d808c820f 0x14ac08388f911ea)) (q (w 0x17fc18389eb0c46 0x236327872701da 0x36e4042804904ad 0x22d4413880909f6) (w 0x73c1be40498a0e 0xa0c04281f901db 0x20d4487881509e6 0x2a14276410785fa))) (q (q (w 0x13ec6dc83cf14ca 0x141c02482fd020e 0x2312024c64f016a 0x23404a804902fe) (w 0xc3278d0d0052 0x2312014c0090e4e 0x22ba024c8c90146 0x122046c8b1003a)) (q (w 0x25c68680310eae 0x29d2014c0090052 0x3494568831d1376 0xc637886b30c4a) (w 0x230a04ac10b0251 0x28e4ba88c5003a 0xeb45178b0d0301 0x33746a4840906f6)))) (q (q (q (w 0x119c3598067004a 0x1e1404a80df0926 0x141c2e4878f0ef2 0x37c03282bf0306) (w 0x25c07a8d0d0146 0x1acc36780290062 0x2432012c0030012 0x2400980298e9e)) (q (w 0x20740428540812b 0x3cc0608db90876 0x3c27d8095096e 0x1db205ac10d0012) (w 0x6d40a68023017e 0x301c5a780df1c76 0x241478101012a 0x1b205fc6d10d66))) (q (q (w 0x12d41b48e531776 0x161c2ff89671432 0x214076406d8da2 0x13cc40e84190506) (w 0x172400b806d0176 0x12dc06f800700ca 0x2fc04882fd012a 0x3c00186b30c9e)) (q (w 0x2d405889750012 0x1e0048025021a 0x967cf8ce11165 0x1b617e81d1020d) (w 0x1b4464842f118d 0x34c66481cd004a 0xefc02384430c66 0x11443fb87671302))))) (q (q (q (q (w 0x188c57087950f26 0xd341aa844f0112 0x1a1c24d8683094a 0x2af42b18bad1b7a) (w 0x137435986f11c0e 0x963698c370206 0x7cc222827b063d 0x4fc41e803706e6)) (q (w 0x18427d81c70e9e 0x1b66b9866705fa 0x134c52b837b1be5 0x2562ff86b301a6) (w 0x12540de855707bd 0x151c46380951016 0x22a441484fb01a2 0x142403688c911a2))) (q (q (w 0x193c07f807700c2 0x34b404a891680db 0x34c284883d0a8e 0x125405b40b58e9e) (w 0x1d3c40e883d006e 0x2d417e812900ce 0x231a05ac0611ae6 0x142406980951a5a)) (q (w 0x2247b1876c812b 0x202c0de855719ca 0x20a42a380950252 0x40c36980ff016a) (w 0x40c036807700c2 0x40c0cd406d804a 0x2d66d98a46812b 0x32a40ac8ce50ed9)))) (q (q (q (w 0x24cc09d40b78da6 0xc743038d8b0fbe 0x1dc05b80d51146 0xd3c04a80b50822) (w 0x25445448c070046 0x40c359806d051e 0x25d460540238da6 0x94011806d812e)) (q (w 0x1e0018009000e 0x1b1c2c585db0331 0xc448189050736 0x1d5c21f8097021e) (w 0x7428488c51062 0x8e00380030012 0xc8469281cb15a9 0x1bb446b88eb03ae))) (q (q (w 0x10c6878b650dd2 0xc7411880d308e6 0x23c57184d50b06 0x43c47486c7041a) (w 0x20b406d8547012e 0x239c28184a91182 0x1c00486b30046 0x8e00186f10d9e)) (q (w 0x21f2012c3cf0295 0x1ea45568bd11cda 0x1d940bb85ff0aee 0xc7409580fd11ee) (w 0x193c01888f9004a 0x1c9c35980a3011a 0x2a428386f10d9e 0x18bc2e140319a1a)))))) (q (q (q (q (q (w 0x76c06c8ecf08a2 0x1a461688c90306 0x141c02f806700de 0x37c2e480650d9e) (w 0x25c3ab84930d66 0x1a42978144811b 0x17c3c9804500de 0x1724046804581fa)) (q (w 0x2a401880df00ca 0x1bc400380090d66 0x3d2018c0230006 0x37c03285c9008a) (w 0x1acc011803111ca 0xc37880070012 0xc606f851a8047 0x135c1ab82af0f39))) (q (q (w 0x1fdc1df87a70c66 0x1e5422887b90ece 0xd54227850b0f26 0x2244a784a5069a) (w 0x2af42b18c371b7a 0x1bc436781031c0e 0x8c00380030012 0x8c4ba810c8047)) (q (w 0x7401440458012 0x16dc1de8b6880df 0x14bc4e68e530d0a 0x3844c18923056a) (w 0x1acc2e480650272 0x77412080d88113 0xcbc6fb838b00d2 0x2c404485c900ca)))) (q (q (q (w 0x37c15b82810062 0x43403780f31202 0x8c004800f0006 0x2363598007008a) (w 0x9ac5ce82410785 0x320432c408f8d66 0x3342968ecf1ca6 0x1a1c15484c11aba)) (q (w 0x23c04686810d0a 0xc40588de70112 0x240406f85c900ca 0x3c086806f01e6) (w 0x1c02280230012 0x242032c6b30006 0x1942da80250366 0x229c01885070176))) (q (q (w 0x43403780f31202 0x1c00180450c9e 0x960048023001e 0xc6004802300d9) (w 0x11648b874f118d 0x44a032c71d1051 0x214c24d84e90aae 0x25c421d80650a8e)) (q (w 0x14240878103008a 0xc03b80610da6 0xc40118025000e 0xe011800901fe) (w 0x32003c0f30fc5 0x15b4065400980b2 0x119c04281b7026a 0x12c47be400d8a0e))))) (q (q (q (q (w 0x141c37483c90b32 0x114422683ec8047 0xc61258962804b 0x12c17881bf06c1) (w 0x1bb415184b11a76 0x176c0ae80568097 0x162c364839b0a12 0x18942d440598006)) (q (w 0x8c2037c6cf00db 0x34e40558441159a 0x96425d8535087a 0x1b24374858b09e2) (w 0x21600182ff031a 0xc4858b3f1075 0x13342aa86a88113 0x24aa046c00309ba))) (q (q (w 0x233c044808d0e9e 0x23613982188113 0x1d542c9806d1199 0x1e404487510daa) (w 0x8c2047c0890a7e 0x179c2e28bf301d2 0x256001829b05f6 0x28e044808f062a)) (q (w 0x28e05180cf0111 0xe6c2798ecb0765 0xfa417d829b031a 0xff441340ab8006) (w 0x2cfa05ac00303ea 0x2ee41480b78006 0x23c3aa80390169 0x14fc24f80890146)))) (q (q (q (w 0x3c407c40398112 0x23e56d85aa8113 0x25c4284843b00ad 0x15e001839b09e6) (w 0x13c412c82d90b5d 0x63401c87090d92 0x9cc10740a38006 0x36d428a8bc903e2)) (q (w 0x164205ac0031a1e 0x2fe16b82db034a 0x2fc1a4834f0f29 0xb2a05fc40f0f7a) (w 0x2ca060c29f01d2 0x20d446480b385fe 0xc05940cb8006 0xb7406982608167))) (q (q (w 0x7cc03381a31952 0x1b24277828503f6 0xbfc08486d5031a 0x49c48440678006) (w 0x34600580da819b 0xf1a066c4b7019a 0x15942ae85bb0726 0x1b5449885a90eba)) (q (w 0x43415f859301ab 0xe406684b70b1e 0x226001808881b3 0x24a404280d51235) (w 0x36460b803d0eae 0x1c2425b858f019a 0x19c46040d58072 0x15c477400b8016))))))) (q (q (q (q (q (q (w 0x17410c400b8016 0x3bc414405d82b6 0x8c402e829d01ce 0xd1c3ce832108d2) (w 0x12ec00c8c5b0bfa 0xe44e888c904b2 0x302c00184ef031a 0x20e2005c00b00ce)) (q (w 0x35400588cd0166 0x2312005c003031a 0x660018b3f0166 0xe435684b70729) (w 0x20d4042883080bb 0x19e01c87091052 0x19a042c5931189 0x63400c864f00ba))) (q (q (w 0x63400c80170006 0x2cc41640198006 0x37ac092405d9182 0x215425186271716) (w 0x2b2c16a87df0406 0x1b5435683b50b8e 0x1fc17f880a80cf 0x8bc0e4803f00aa)) (q (w 0x11a4310848d0416 0x9640518535087a 0xe4384858b09e2 0xfe001864f031a) (w 0xfc25b80670195 0x15c00c810900ba 0x63401c800b0c9e 0xc060400b8006)))) (q (q (q (w 0xfe59f88348033 0xc4168b3f11cd 0x15e6d288ea80ab 0x38a41ed821d1751) (w 0x1d436a81ad184a 0x17401f890480bb 0x2c201fc003019a 0x1d436a803f004e)) (q (w 0x1d5c0634027819a 0x20e2013c0270312 0x9c4848003167e 0x40400e8056804f) (w 0xb743da8104807f 0x181c22886850f16 0xd4418385c30b7e 0x6b469286250696))) (q (q (w 0x9c01f86d5120a 0x12dc009403f8072 0xa601f810d0052 0x3e5c22f84b30461) (w 0x140c53f80890e82 0xa4254801d0dd2 0x164473403f8006 0xe4013864f0e12)) (q (w 0x2c01f800b0052 0xa542ae8f3c8053 0x24c402f8b5f0042 0x1bc422e8353169e) (w 0x12dc010c0030daa 0xfe3788b270d7a 0x8635e8b270041 0xe403a86ad007d))))) (q (q (q (q (w 0x9e00580270052 0xc0138b3f002d 0x24343a7810c8053 0x3612013c029004e) (w 0x2284014cdeb0886 0x10ac2218888807f 0x1ab44f58125181a 0x2eb401340578de2)) (q (w 0x1fc0b480ae80ff 0x28e097891e8113 0x4cc051805901fd 0x9c32780390e12) (w 0x166005808900fe 0x2c9c0148125017d 0x13a203fc6d50d5a 0x1b5433f894b02b2))) (q (q (w 0x12dc61b807f0147 0x42401c80750906 0x9c04480590daa 0x126c597400b8016) (w 0xc077803a804f 0x22c459f88268077 0x22a202cc00b0006 0x209c001818d0166)) (q (w 0xa402b407f8016 0x22637880750d5a 0x117455e8c37007d 0x120c03a84b70de2) (w 0x22b403f81931172 0x1ab402c86d30076 0xfe001800b0072 0x2c01f89e31179)))) (q (q (q (w 0xc1c2c28f36807f 0x189456f84fd06f6 0xf8c36485b51eae 0xfc41340598006) (w 0x95446f400b8016 0x71417d81f303ee 0x3bc418403f8006 0xc17d80950b8a)) (q (w 0xc4c12a82ee80ff 0x10d441e87ff0dce 0x71417d829b106a 0x20b403f88390006) (w 0x71405585c501de 0xe404c80950732 0x64118803f09de 0xa6c17d8bf30d92))) (q (q (w 0xfe001818d07d2 0xc4bd8b3f1189 0x46c118407f8016 0x22c1d3801517e6) (w 0xa6c41888290aaa 0x1fe005807f0006 0x2c4bd803b1181 0x2c7464a403b8006)) (q (w 0x2f9c03188df107a 0x27421d8bf30462 0x14244b8816d0aaa 0x20b441a88290736) (w 0xc14d80990072 0x2c01d80d1012e 0x126c1d5403b80fe 0x3d5c2a3837b09b2)))))) (q (q (q (q (q (w 0x1b244bd80ef1192 0x20e2031c0030132 0x25603188290eae 0x20d441480590e39) (w 0x254001864f0132 0xe403f803b00c6 0x11f2005c00b007e 0x27aa01cc0030a8e)) (q (w 0xee001813d04ce 0x1b2411681c1011d 0xfe001818d03f6 0x2bb44c28ac10461) (w 0xfc04640598006 0xb1c03e829d03f6 0x6343648aed0066 0xce00182ff09e6))) (q (q (w 0xc35b89f904e9 0x16403e8a76807f 0xbfc1628adb03f6 0x2c3648aed050a) (w 0x16600184ef031a 0x18e38a8e190e31 0x1f600183310659 0x8c200fc003003d)) (q (w 0xb1a03dc07b0102 0xc165407f8006 0x23600181908103 0x1552047c0030591) (w 0xc16640958006 0x2ae00182c4813b 0x3a2057c00301dd 0xc07840c18006)))) (q (q (q (w 0x32e0018326818f 0x1b2a066c0030d89 0xc36440d18006 0x366001829a81ab) (w 0x65a06dc0030661 0xc16040df8006 0x3a6001834281c3 0x288a076c0031411)) (q (w 0xc10740ef8006 0x3e60018b0e81e3 0x28c207fc0031581 0xc57841058006) (w 0x42e0018ada820f 0x2ce2087c0031091 0xc5b341138006 0x4ae00185d4824f))) (q (q (w 0x2bfa097c00306dd 0xc5d141338006 0x4e60018bae826f 0x2f2209dc0031785) (w 0xc1bb413d8006 0x5160018a36827f 0x145a0a3c0030679 0xc45b414b8006)) (q (w 0x53e00188ec829b 0xc320abc00316c1 0xc5bc415d8006 0x5ae001830082d3) (w 0x2f9a0b8c0030881 0xc0b641758006 0x5de0018c8a82db 0xe7a04cc0030131))))) (q (q (q (q (w 0xc4ca417b8006 0x61e00188a08303 0x1d320c4c0030999 0xc235418f8006) (w 0x65e00182f88323 0x3920ccc00312f5 0xc4fd40e58006 0x22e001808a8337)) (q (w 0xaea0cfc00315d9 0xc55241a18006 0x3ae00180ea834f 0x8ea0d4c00307c1) (w 0xc39441b38006 0x6de001830e836b 0xbfa0c6c0030319 0xc1d441b98006))) (q (q (w 0x7060018422837b 0xbea0c5c0030315 0xc0c241c38006 0x72600183e8830b) (w 0xec20e5c0030b89 0xc11a41cd8006 0x746001859e839f 0x179a073c00301cd)) (q (w 0xc19a41d38006 0x76e001833883af 0xb9a0eec0030571 0x7b400d40038006) (w 0x5bc04e401b8dbe 0x79e075823083bf 0x1d5c414800d1015 0x230c02c882e801b)))) (q (q (q (w 0x16441d41e98016 0x26f41f641ed919e 0x5f467e85bb024a 0x4042ae875d0222) (w 0x2d7c37887351182 0x7a43ab89770c5e 0xc8401f411186a6 0x7b201fc52d1246)) (q (w 0x2b140798d950222 0x363a8800b001a 0x25dc22b80310eb9 0x341a986f10e6a) (w 0x1bc401f803b0a5e 0x7b40f484ef031a 0x1d4400580f31b2a 0x43402c8016801b))) (q (q (w 0x2472006c4dd001a 0x1e46fc87550fae 0x6a018c6fb09ba 0x1d5c464401b8a0e) (w 0xc409886fb0036 0x374a00dc00d09ba 0x2d7c0d581a50aca 0x1d744a687d31b82)) (q (w 0x1f5c018c10106a6 0x3426e80a700f2 0xee00580f31b2a 0x22201fc7d70019) (w 0x1d435e894d0aba 0x6c006858f11ca 0xfc018803b0016 0x3400580f31b2a)))))))) (q (q (q (q (q (q (q (w 0xfe294800e8077 0xa2424c8acd0059 0x1ba402d881d1806 0x247c2c585d917fa) (w 0x6c01d810d007e 0x137400580f31b2a 0x104c054400d801a 0x3400580f3114e)) (q (w 0x1fc1468264801b 0x63441c81b9033e 0x174018401b81aa 0x1b6c46680970036) (w 0x48c005800d11fa 0x23f40af800d09ba 0x15a006c00b001a 0x22e200dc40d0a5e))) (q (q (w 0x512006c00d0326 0xb63bf8769035e 0x1fb4207852d00c5 0x37406b802c8063) (w 0xee0cf808e805b 0x6ac22b82950fe9 0x16a42ae87d316be 0xd4c3ae894d169e)) (q (w 0x3201fc6db0202 0x67c03f405780de 0x1b6c5a78835051a 0xc8408540598372) (w 0x16e06a892304a2 0x15c464835300b1 0x1fc202bc18d01aa 0x16635b8ecf1852)))) (q (q (q (w 0x1b6c2d48a4d0eb9 0x15c2c584f10dd2 0x15c3eb86fe80af 0x18e6e188f080bb) (w 0x252c16b809f17d9 0x1be35887bf169a 0x226136826b0f25 0x15a047c0fb1cfd)) (q (w 0x18c00580a7007e 0x193c393805d0046 0x1f4c2d3405d801a 0x1a1c14b8d5d007e) (w 0x4046c882db0356 0x24c4692856511f2 0x1bc4005858f06a6 0x15c36d805d001a))) (q (q (w 0x6ac6ae85a6813f 0x2d7c2b287d30d0e 0x24c40808b4f0eba 0x37637886db06a6) (w 0x15c02e800b11ca 0x1c9c04f80230b1e 0x8207dc00d0c9e 0x1ab4010c6f100ea)) (q (w 0x3ec006805700ba 0x1cc1c18cf28217 0x1f043db806f0002 0xd4c49885650aba) (w 0x3ec08584e50db6 0x13742c7809f0b6a 0x6006805d00ae 0x1e4c5da86070e29))))) (q (q (q (q (w 0x15e35b87670ec2 0x12f402340418082 0x1c544448bdd19fa 0x18ac3298655096a) (w 0x852023c6b70de2 0x4005825f0016 0x1814100815c8003 0x1d842d38057176a)) (q (w 0x3cc48640578d6e 0xd1c061837080bb 0x1f403f828d169e 0x1840c680d5066e) (w 0x234400b800b0372 0x400580f31b2a 0x2c000806100ee 0x2e3c0d081de80df))) (q (q (w 0x5c02b819f0086 0xa3434082970c4e 0x23442be87d3069e 0x163c0808e2d180e) (w 0x3654006864f01aa 0x2c000806101e6 0x8c058806f035a 0x4079800f00f2)) (q (w 0x1374005800d0c9e 0x6ac0d28040801f 0xb5c4a58877052a 0x1f4c03a808f169e) (w 0x9b468b40418202 0x15e03a8e4b03c2 0x1d840018ebb1769 0xa34603819503b2)))) (q (q (q (w 0x15c0b781b5013a 0x67c020834f0692 0x234403c801701a6 0x23c08087d30252) (w 0x3540798d9500ea 0x2c26e800100c2 0x284037800f001a 0x209a000c0010016)) (q (w 0x4006864f0066 0x61a001c0011152 0x3f41a6856500b2 0x1bc46928ad500b6) (w 0x2c45787551176 0x3431280011152 0x22a40dc81db116a 0x2c006864f031a))) (q (q (w 0x404880030002 0x4048400389ba 0x418d400f89ba 0x8c45a80339baa) (w 0x34327800f0e4e 0xcc006400f8002 0x8e00084dd0122 0x1672019c0010629)) (q (w 0x94404e82df051a 0x7943bd816f0ca2 0x3542c78623008e 0x3cc6ca858b091e) (w 0x22a4413819f0d62 0x34c27286bd0de2 0xcc45d805f01ae 0x3400788ad00ea)))))) (q (q (q (q (q (w 0x8c45a84dd0122 0x2c00088af0006 0x365401988bb0a76 0x2c26e809101e6) (w 0x2c0008f9f0002 0x4e407282308003 0x40e181cb01b2 0x1bb40e981d71052)) (q (w 0x6ca001c0010392 0x9cc0df81f119e2 0x63400588c301e2 0x40e181cb0392) (w 0x1dc12188c4801b 0x272001c00d0006 0x1a006c0df01d6 0x35400640078016))) (q (q (w 0x20ba006c00101b2 0x44c08d82310272 0x25404580150dda 0x2c46188f502da) (w 0x41a007c00101b2 0x46c094823101a6 0x25d40de807501ee 0x36404a808b002a)) (q (w 0x21a011c0030002 0xe5c09a83ff018a 0x124c1ad822b0a92 0x1bb400185e50a0e) (w 0xb402f40338002 0x1d435e801b0062 0x1bc400186b10b1e 0xe340b280328037)))) (q (q (q (w 0x202a016c0010bca 0xb41d180eb003e 0x124c28385e50002 0x233c00d80f51052) (w 0x8c46488cd0ea2 0x6e00086ed0132 0x1bb41ad8efb1015 0x193c074800d112e)) (q (w 0x54c4d6400d8002 0x7e03a812902a2 0x24dc04e808917ed 0x230408f801f01a6) (w 0x36406a80e9001a 0xc4648625022a 0x1c9c00080991bce 0x3600d88cf1052))) (q (q (w 0x1d540e681391075 0x406c800d012a 0x2322006c01b0c9e 0x7e00080991baa) (w 0x94c12e80ad0ffd 0x41c01a802f03aa 0x734177811b0272 0x7c0b68095037a)) (q (w 0x1bb400d864f001a 0x26406c800b0152 0xe00780030002 0x40c1b1894112e9) (w 0x25404c895d0ac6 0x26c00584dd0002 0xe005800309ba 0x46c1188139002d))))) (q (q (q (q (w 0x2540458015037a 0x36402e810d0dda 0x1c00580030002 0x4cc11840018006) (w 0x8c2001c0d102e2 0x202003c0c1018e 0x2e06880c70316 0x6e413d818503e1)) (q (w 0x3e0c580aa801b 0x31c007401b8462 0x68400d400f8462 0x6e0b8801a803f) (w 0x6140c580150461 0xea00ac1d30372 0x3a011c0d1015e 0x3940f3400f82e2))) (q (q (w 0x259c2568980805b 0x15945a782950d0a 0x3704125894d0aba 0x1b3c3ae83530202) (w 0x1a1414a8874805f 0x252c6a8862b0aba 0x25345a787d310ee 0x1ac408083530b52)) (q (w 0x16146ce40318d9e 0x2dd435e89bc8067 0x2544ba80750276 0xee29f88ce806b) (w 0x55a020c1050339 0x11e36e8443017a 0x15e000879f118d 0x44898757118d)))) (q (q (q (w 0x16e2ab894c80b3 0x2f62037c4491301 0x46469d813f038e 0x73c09982310962) (w 0x36437681c303a6 0x2aa039c001019a 0x8c40ad818b01b6 0x12a03ec02d02c2)) (q (w 0x12e016807d0232 0xe9454286a30021 0x141c2ef83cd079e 0x241c48c40118926) (w 0x1a1c2b2855d13ee 0x1f6132894d0d0a 0xa54256806f16ed 0x15942ae824b0d0a))) (q (q (w 0x16a4498875d04ca 0x1be37886cf00b2 0x230a043c0bb1185 0x1bc6ff4085810a) (w 0x2463ab80868117 0x233c454814700e5 0x70c393804a80e7 0x12e414850703a6)) (q (w 0xb840bc858702ed 0x945da8779137a 0x3d44f88e790276 0x37fc4b381c30096) (w 0x22a404880590d5e 0x160a025c0010116 0x14b42f189c10aae 0x161c25689670a56))))))) (q (q (q (q (q (q (w 0x6bc55c40998d9e 0x155c24d8b4909ee 0x25dc55d86890c5e 0x1c640c381570616) (w 0x259c37881830132 0x1abc2c38dc7095a 0x141c45486ed0d9e 0x22a424980111192)) (q (w 0x2dd40128ba08023 0x4407a89f11cf2 0x37fc4b3808b0096 0x1d5c000809100b2) (w 0x25a008c757118a 0x249a012c01107c6 0x44466875500de 0x2ac01688388097))) (q (q (w 0x1bb400a81d303ae 0x140c0e8406f812a 0x17c47e80d30952 0x2540378075006a) (w 0x1bc402588b901b2 0x23bc4668755124e 0x1abc0088909004a 0x36d46b8401180b2)) (q (w 0x30f2012cbab06ea 0x2fa40f1875f035a 0x12e3058cec806b 0x30bc11880e10169) (w 0x344619869b0016 0x1be000812b0952 0x29c06781890075 0x89a045c07709ba)))) (q (q (q (w 0x1b642b18c371382 0x11241dd84ad0022 0x4402c86f10b0e 0x27041d084528123) (w 0x1b642b18dbd089e 0x1a0c25640998022 0x440488e070132 0x1ad4025405980b2)) (q (w 0x24635381268097 0x33c01d80950d51 0x1dc26e808b014e 0x672008c0110133) (w 0x774073809b8466 0x405780d10292 0x4602c8010813f 0x16609386a7013d))) (q (q (w 0x10600080410101 0x67c2a380910045 0x15447240238002 0xc6c036801080ab) (w 0x21403e806280db 0x6a024c0570092 0x74281806f031e 0x474590401b8372)) (q (w 0x3734021801b014e 0x36dc73085970056 0x1a1414a85570aba 0x2d7c311862d0c56) (w 0x16a4132875d129a 0x15c357801106a6 0x1240008755123a 0x1b3c18d806d093e))))) (q (q (q (q (w 0x5ec07f800c8037 0x60444b807303ae 0x1bb416880110c9e 0x213c008400d8386) (w 0xac26d817e8057 0xb4400681a3038e 0x15c008864f0036 0x2d4418d400d893e)) (q (w 0x6e02b8011001a 0x4400d80310109 0x20ea00dc00d00ae 0xc424f80a7016e) (w 0x44006801b0eaa 0x1a00dc31b00ae 0x29c0a0850310b6 0x1ec4054031893e))) (q (q (w 0x141c21d8409150a 0x34c0a3809c8087 0x18c2cd842d02de 0xf9c0188dc70086) (w 0x1bb406c88cf019a 0x14142c68587093e 0xeb4008864f0b6a 0x402b802b035e)) (q (w 0x225c046883a8063 0x1d540cb809502f6 0x2da401581a30062 0x1bb432786250b0e) (w 0x44006849f0036 0x3df4203402b80ae 0x4cc07f86911d36 0x36e41e78a8509da)))) (q (q (q (w 0x364008864f0a0e 0x26c0a440318dda 0x20ec01681a90296 0x66c40d852b0002) (w 0xc053803100c6 0x24740b1823701e2 0xac0bf8755012a 0x15c008800d0c9e)) (q (w 0x127c00d80d905a2 0x18942d488b2801b 0x24f400086cf0022 0x6e00680110c4a) (w 0x231c454802f010d 0x20ca015c001001a 0x92021c001016e 0x13ec05283cd00b6))) (q (q (w 0x12600088b30a0e 0x6ec02f804d04b5 0x30a43c4870d13d6 0x7ac5af82950f82) (w 0x253407e855d0aca 0x1bc41a982650eba 0x23dc00884e50d9e 0x23a4000800d0086)) (q (w 0x6c459890f0092 0xbc47c40438002 0x7045494049803a 0x20c0128a830ada) (w 0x13ec1e780a5079a 0x4432787270dd2 0x12445a40258a0e 0x23e2012c1b9004a)))))) (q (q (q (q (q (w 0x23ac41a81a7016e 0x1a1451e40498022 0x404132855d0e46 0x13605b872707e6) (w 0x4ac61985570849 0x13441784a90a06 0x37c4384872700aa 0x12437486f11c02)) (q (w 0x17fc3ce8321004a 0x10c00886ad0d9e 0x3400d802b0372 0x34021802f0002) (w 0x69c05b88ae809b 0x9402688ad104e 0x10c2ff879d0642 0x4400d802b0372))) (q (q (w 0x37447b401b801a 0x400683e3003a 0x4401088e8804b 0xfc000800d0d5a) (w 0x44459802511d2 0xfca010c0010036 0x36e421d85830aae 0x74283872711f2)) (q (w 0xae017800c804b 0x5a40b9826d03c9 0x1d40148e131576 0x1c24015802500aa) (w 0x37c41fd8b870d5a 0x15dc29586f10bfe 0x34367801b0042 0x22433040258022)))) (q (q (q (w 0x160c2ab89c108f2 0xf8c2838db90876 0x1954019402b8022 0x280c03a8b750b2e) (w 0x1f2c0158303115a 0x12c25a879b0f7a 0x22d441380b7115e 0x193c1838025091e)) (q (w 0x17fc6f883fb0d5a 0x1b3c2bb852b0de2 0x6c0108011001a 0x534419401b8002) (w 0x74c0eb80150156 0x8600080950dda 0x7040b78c1f1d25 0x1d402f80d30156))) (q (q (w 0x3c4018830311d2 0x846ea890f02c6 0x193c39388c7012a 0x6c37680d90022) (w 0x5fa010c001001a 0x20b2012c0110c9e 0xb40d388350062 0x9400a80ab0322)) (q (w 0xc8416881d30386 0x5600885ff0f3a 0x23e2012c2d10049 0x6da00ec01d0062) (w 0x20bc0d48abb068e 0xa400188111c26 0x1540248075046e 0x364378864f003a))))) (q (q (q (q (w 0x5401280950c56 0x1e7419083070c4a 0x842ff89eb0a56 0x6c00686ad0022) (w 0x155c4e08088803b 0x205423c83d70cc2 0x672014c0110062 0x2ac0a481a90126)) (q (w 0x20b411b802d101e 0x1e6c3e580290092 0x12c25a81a70f7a 0x540128095003a) (w 0x14ac190862b0c4a 0x17fc4f5879d060e 0x3437886cf0042 0x400d80d90022))) (q (q (w 0x8c27d82a4802b 0x49a00dc1b9001e 0x1a9c01c801d8a12 0x20c400d8021813e) (w 0xc843118625120a 0x27ac3ce83070a56 0x240c2ff88c50152 0x40068011002a)) (q (w 0x22ca00ac099001b 0x8e000800d175a 0x37c43568077008d 0x542ff86f11c02) (w 0x96008800d0db2 0x1e740848c010e46 0x5436c80110bfe 0x6c45a4029801a)))) (q (q (q (w 0xa44548f9f104e 0xc8418386230c4a 0x4401185ff0f3a 0x6e00a800d09ba) (w 0x1352014c0290045 0x2bc04f86a7003a 0xa47cf80d1104e 0x2e1c2bb83210a56)) (q (w 0x1374008801b0046 0x6e0008015001a 0x23dc00ec1991065 0x6c0068077118e) (w 0x2704012401b8002 0x6c5c38563186e 0x3400a86d90022 0x67c2a38020801b))) (q (q (w 0x75c00740118002 0x8c40878a5a801f 0x3641af8120802b 0x5200dc6e70386) (w 0x5637380d1000e 0x2c940c2816701d9 0x71417982ef00a6 0x344005812f002a)) (q (w 0x6c37381c301b2 0x20c4cc89d8802b 0x11142a3836d049a 0x6e28480d1015e) (w 0x1fc118805302cd 0x70c06c80d10032 0xdc059883c8033 0x8600688d100c2))))))))) (q (q (q (q (q (q (w 0x10ea011c00d0285 0x5bc201813d0966 0x2c42258bbd06f6 0x20c00f80a507a2) (w 0x24a42ff86af0372 0x141c3aa892b122e 0x3400088d1033e 0x3244b4891e803f)) (q (w 0x14ac0b78137177e 0x12c4072814f0156 0x17fc0dc819f003e 0x1d5449589171252) (w 0x4006850711a2 0x96006883c803f 0x940d3801f11e5 0x1dc05080231252))) (q (q (w 0x1d544958021096e 0x3446881b9122e 0x861c4801f8002 0x86010874f003d) (w 0x13ec1bd899d1191 0x2bc2a3801b09a6 0x428488c70c9e 0xec46085ff1052)) (q (w 0x8403088c5118e 0x34000801f007a 0x8e045849e8037 0x6e00f874f0035) (w 0x9e01c80271269 0x2f8405e87230195 0x15843d087c106fe 0x1c40358991000a)))) (q (q (q (w 0x30dc08485ff0d5e 0x85c0518a4e800b 0x231c0338c37000a 0x401e88c50212) (w 0xa613c8216800b 0x231445480050075 0x7c01e8d9b00c2 0x1d3c00680210036)) (q (w 0x61400c4005803e 0x71c6b282f3164a 0x70c06c800b0dce 0x540ba800e8017) (w 0x70c373800b0b1a 0x400f8061000a 0x12dc0794005801a 0x102002c01f000a))) (q (q (w 0x402c400b8d4e 0x1c020400f800a 0x25407c817514f2 0x34008883c802b) (w 0x240400cc8d1000a 0x20e200dc74b001a 0x6c47e88cd0022 0x1414512401b800a)) (q (w 0x193c2da899d16da 0x390a00fc001000a 0x17fc75d866113ba 0x400e88c68043) (w 0xc0968080803b 0x66441e8175000e 0x3406c80d1012a 0x26440ac80e28007))))) (q (q (q (q (w 0x441b24007974e 0x18403c84dd0076 0x5a015c00d000a 0x14030810d0022) (w 0x3400c4017801a 0x10fc00580388033 0x7d44148509015e 0x2e00280d11182)) (q (w 0x184005801100c9 0x20ca005c005001a 0x400288c70022 0x2e9c014814e805b) (w 0x20a40848e21015e 0x1b4c35688a903ea 0x17fc0058075002e 0xac00d8061005a))) (q (q (w 0x3882014c00d000a 0x209c0848117000e 0xb42ff80290022 0x1ab400d800b00c2) (w 0x3400b86d30056 0x25401d4007800a 0x2e00680790046 0x34408680151219)) (q (w 0x4c00380d900c2 0x9a008c00d000a 0x2bc1b6843b0206 0x2304414850901a2) (w 0x3400886d300c2 0x6c001801c8023 0x4c00580110007 0x46006800700c2)))) (q (q (q (w 0x3662009c103002d 0x13ac07788c9075a 0x2e9c0b5800f1596 0x20a42a380130252) (w 0x7400c80030bfe 0xf8c181807501a2 0x1b4c00d80110c9e 0x2cd400384dd0016)) (q (w 0x1403080170a7e 0x12dc001c00d0002 0xe040d888ca800f 0x34468400b8006) (w 0x112007c00701e6 0x3a008c00d0002 0x125440e40138eae 0x17428386d5003e))) (q (q (w 0x4403b80790bfe 0x341f18013012e 0x13a00ac003000e 0x5543b08d1700d2) (w 0x21dc05c89330692 0x9b400480bf0586 0x1f4c40e802104d2 0x1b5425a89670202)) (q (w 0x1e400885ff004a 0x17400a891f1b72 0xf8c009809700ee 0x1c0068003000a) (w 0xd2004c00701e6 0x1dc4ff81e3076e 0x4459681b1011e 0xc00488f300ea)))))) (q (q (q (w 0x4e000800d000a 0x29cc0028101017d 0x259c73c81b10026 0x2cb449580750daa) (w 0x44004875511e6 0x400680050006 0x600380f3001e 0xd645c184ff00a1)) (q (w 0x9a41b88b7b06fa 0x67c40e8021092a 0x25d42ff8025096a 0x22f403c809507c6) (w 0xc007800d00ee 0x39e400540098002 0x244798075034e 0x1dc02e807912ce))) (q (w 0xc00888bd012a 0x1c007800d000a 0x380f30002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h15 h16 h28 h33 h44 h52 h53 h60 h64 h76 h112 h128 h188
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3898 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),Z1865,Z2765⟩,⟨⟨Z180,Z4023,Z180,Z180⟩,Z1222,Z2044,(R u57 Z2925 57)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4123,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,(R (R Z1444 u76 76) u124 124),Z2222,(R u121 Z3143 121)⟩,⟨Z906,Z1726,(R u128 (R u112 Z2478 112) 128),Z3498⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3942 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),(R u101 Z1901 101),Z2803⟩,⟨⟨Z300,Z4045,Z300,Z300⟩,(R u121 Z1274 121),(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4155,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,Z1500,(R u101 Z2316 101),Z3192⟩,⟨Z934,Z1755,Z2577,Z3601⟩⟩,⟨⟨⟨Z87,Z3982,Z87,Z87⟩,(R u21 Z1130 21),(R u101 Z1939 101),Z2850⟩,⟨⟨(R u65 Z434 65),(R Z4067 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1331,(R (R Z2140 u44 44) u170 170),(R u121 Z2977 121)⟩,⟨(R Z719 u80 80),Z1544,Z2362,Z3252⟩,⟨Z968,(R Z1786 u33 33),(R (R Z2618 u52 52) u179 179),Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),(R u101 Z1987 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z479,Z4100,Z479,Z479⟩,Z1372,Z2183,(R u57 Z3015 57)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1603 u79 79),(R u15 Z2400 15),Z3321⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1817,Z2680,Z3767⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3902 u8 8),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1060 85),Z1869,Z2769⟩,⟨⟨(R Z191 u76 76),Z4029,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1228,Z2049,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R u12 Z522 12),Z4129,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u21 Z1449 21),(R u112 Z2260 112),Z3158⟩,⟨Z922,Z1730,(R (R Z2511 u33 33) u53 53),Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3946 u14 14) u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1102 u150 150),(R u37 Z1907 37),Z2813⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z4050 u32 32),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1293,(R u121 Z2093 121),(R u121 Z2945 121)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4164,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,(R (R Z1523 u14 14) u32 32),Z2325,Z3225⟩,⟨Z943,Z1760,Z2588,Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1141 21),Z1958,Z2854⟩,⟨⟨(R u65 Z443 65),(R Z4072 u32 32),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1337,Z2156,(R u121 Z2981 121)⟩,⟨(R Z723 u80 80),(R u15 Z1565 15),(R u112 Z2370 112),(R u128 Z3294 128)⟩,⟨Z972,Z1796,Z2630,Z3689⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4008,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1182,(R u101 Z1997 101),(R u128 Z2900 128)⟩,⟨⟨Z495,Z4106,Z495,Z495⟩,Z1386,(R (R Z2193 u44 44) u171 171),(R u121 Z3039 121)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u128 Z1641 128),(R u112 Z2409 112),Z3327⟩,⟨Z1018,Z1825,Z2689,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3907 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),(R u101 Z1889 101),(R Z2777 u53 53)⟩,⟨⟨Z285,Z4034,Z285,Z285⟩,(R u57 Z1242 57),Z2053,(R u121 Z2933 121)⟩,⟨⟨(R u15 Z529 15),Z4143,(R u15 Z529 15),(R u15 Z529 15)⟩,(R Z1470 u157 157),(R u37 Z2281 37),Z3176⟩,⟨Z926,(R Z1735 u33 33),Z2547,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3951 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),(R u37 Z1912 37),Z2824⟩,⟨⟨Z402,Z4055,Z402,Z402⟩,(R (R Z1309 u28 28) u154 154),(R u121 Z2106 121),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z654,Z1532,(R (R Z2351 u14 14) u48 48),(R (R Z3232 u64 64) u191 191)⟩,⟨Z953,Z1771,Z2592,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1154 u151 151),(R u37 Z1969 37),Z2862⟩,⟨⟨Z455,(R Z4078 u32 32),Z455,Z455⟩,Z1341,Z2164,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u16 (R u15 Z730 15) 16),Z1571,Z2374,(R u128 (R u112 Z3304 112) 128)⟩,⟨Z982,Z1800,Z2643,Z3703⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4014,(R u12 Z156 12),(R u12 Z156 12)⟩,(R (R Z1206 u8 8) u32 32),Z2009,(R u57 Z2916 57)⟩,⟨⟨Z505,Z4112,Z505,Z505⟩,Z1390,Z2211,(R u57 Z3106 57)⟩,⟨Z894,(R Z1653 u80 80),(R u112 Z2416 112),Z3359⟩,⟨Z1036,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2698 u124 124),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3914 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1894 101),Z2796⟩,⟨⟨Z292,Z4039,Z292,Z292⟩,Z1256,(R u112 Z2057 112),(R u121 Z2937 121)⟩,⟨⟨Z554,Z4149,Z554,Z554⟩,(R u85 Z1488 85),(R Z2299 u173 173),(R (R Z3181 u64 64) u190 190)⟩,⟨Z930,Z1751,(R (R Z2563 u52 52) u178 178),Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3957 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),(R u101 Z1935 101),Z2837⟩,⟨⟨Z406,Z4061,Z406,Z406⟩,(R (R Z1314 u28 28) u154 154),Z2124,(R u57 Z2953 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1539,(R (R Z2355 u14 14) u48 48),(R (R Z3236 u64 64) u191 191)⟩,⟨Z958,Z1775,Z2610,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3996,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1159 85),(R u37 Z1974 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z469,Z4088,Z469,Z469⟩,(R (R Z1363 u28 28) u155 155),Z2168,(R u57 Z3011 57)⟩,⟨(R u16 (R u15 Z734 15) 16),Z1584,Z2394,(R u128 (R Z3312 u124 124) 128)⟩,⟨Z990,Z1810,Z2674,Z3747⟩⟩,⟨⟨⟨Z173,Z4018,Z173,Z173⟩,Z1216,(R (R Z2033 u8 8) u48 48),(R u57 Z2921 57)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4117,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,Z1421,Z2218,(R u57 Z3118 57)⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),(R u128 (R u112 Z2464 112) 128),Z3491⟩,⟨Z1040,Z1847,(R u101 (R u85 Z2745 85) 101),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3899 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1049 21),Z1866,Z2766⟩,⟨⟨Z183,Z4024,Z183,Z183⟩,Z1225,(R u112 Z2045 112),(R u57 Z2926 57)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4125,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R (R Z1445 u76 76) u124 124),(R u112 Z2250 112),(R u121 Z3144 121)⟩,⟨Z908,Z1727,(R u112 (R Z2483 u80 80) 112),Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3943 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨Z332,Z4046,Z332,Z332⟩,(R u121 Z1277 121),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨⟨(R u12 Z567 12),Z4159,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1507,(R u101 Z2317 101),Z3193⟩,⟨Z936,Z1756,Z2580,Z3602⟩⟩,⟨⟨⟨Z88,Z3983,Z88,Z88⟩,(R u21 Z1131 21),(R u101 Z1940 101),Z2851⟩,⟨⟨(R u65 Z437 65),(R Z4068 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1334,(R (R Z2141 u44 44) u170 170),(R u121 Z2978 121)⟩,⟨(R Z720 u80 80),Z1545,(R u112 Z2366 112),Z3263⟩,⟨Z969,(R Z1787 u33 33),(R (R Z2619 u52 52) u179 179),Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4003,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R u101 Z1988 101),(R u128 Z2887 128)⟩,⟨⟨(R Z484 u14 14),Z4102,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1373,Z2188,(R u121 Z3036 121)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1605 u79 79),(R u15 Z2401 15),Z3322⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1818,Z2683,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3903 u8 8) u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),Z1870,Z2770⟩,⟨⟨(R Z192 u76 76),Z4030,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1230,Z2050,(R u121 Z2930 121)⟩,⟨⟨(R u15 Z524 15),Z4131,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u21 Z1452 21),(R (R Z2273 u76 76) u124 124),Z3166⟩,⟨Z923,Z1731,(R u121 Z2516 121),Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3948 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),(R u37 Z1908 37),Z2814⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4052,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1294,(R u121 Z2096 121),Z2946⟩,⟨⟨Z618,Z4167,Z618,Z618⟩,(R (R Z1524 u14 14) u32 32),Z2329,Z3226⟩,⟨Z944,Z1761,Z2589,Z3633⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3987 u32 32),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),(R u37 Z1959 37),Z2855⟩,⟨⟨(R u65 Z446 65),(R Z4074 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1338,Z2158,(R u121 Z2982 121)⟩,⟨(R u16 (R u15 Z725 15) 16),Z1566,(R u112 Z2371 112),(R u128 (R u112 Z3298 112) 128)⟩,⟨Z979,Z1797,Z2639,Z3690⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4009,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1189,(R u101 Z1998 101),(R u128 Z2903 128)⟩,⟨⟨Z502,Z4107,Z502,Z502⟩,Z1387,(R (R Z2194 u44 44) u171 171),(R u121 Z3040 121)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u128 Z1645 128),(R u112 Z2411 112),Z3328⟩,⟨Z1022,Z1831,Z2692,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3908 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),(R u101 Z1890 101),Z2790⟩,⟨⟨Z287,(R Z4035 u32 32),Z287,Z287⟩,(R u57 Z1245 57),(R u112 Z2054 112),(R u121 Z2934 121)⟩,⟨⟨(R u15 Z530 15),Z4144,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u85 Z1475 85),(R u37 Z2284 37),Z3178⟩,⟨Z927,(R Z1737 u33 33),Z2551,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3953 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R u37 Z1913 37),(R Z2829 u53 53)⟩,⟨⟨(R Z403 u80 80),Z4057,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1310 u28 28) u154 154),(R u121 Z2109 121),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R (R Z665 u69 69) u79 79),Z1533,(R (R Z2352 u14 14) u48 48),(R (R Z3233 u64 64) u191 191)⟩,⟨Z954,Z1772,Z2593,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3993,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R u37 Z1970 37),Z2863⟩,⟨⟨Z459,Z4080,Z459,Z459⟩,Z1353,Z2165,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u16 (R u15 Z731 15) 16),(R u15 Z1572 15),Z2375,(R u128 Z3305 128)⟩,⟨Z983,Z1801,Z2644,Z3742⟩⟩,⟨⟨⟨Z157,Z4015,Z157,Z157⟩,Z1213,Z2011,(R u57 Z2917 57)⟩,⟨⟨(R Z506 u76 76),Z4113,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1391,Z2214,(R u57 Z3111 57)⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),Z2420,Z3417⟩,⟨Z1037,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2699 u124 124),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3916 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R u101 Z1895 101),Z2797⟩,⟨⟨Z293,Z4040,Z293,Z293⟩,(R u121 Z1265 121),Z2064,(R u121 Z2938 121)⟩,⟨⟨Z558,Z4150,Z558,Z558⟩,(R u85 Z1490 85),(R u101 Z2304 101),(R (R Z3182 u64 64) u190 190)⟩,⟨Z931,Z1752,(R (R Z2565 u52 52) u178 178),Z3553⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3959 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),(R u101 Z1936 101),Z2838⟩,⟨⟨(R u1 Z408 1),Z4063,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1325,Z2126,(R u57 Z2954 57)⟩,⟨Z702,Z1540,(R u112 Z2356 112),(R u128 Z3241 128)⟩,⟨Z959,Z1782,Z2613,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3997,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),(R Z1983 u167 167),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 Z473 12),Z4090,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R Z1364 u28 28) u155 155),Z2169,(R u57 Z3012 57)⟩,⟨(R (R u15 Z750 15) u143 143),Z1586,(R u15 Z2395 15),Z3317⟩,⟨Z992,Z1811,Z2676,Z3749⟩⟩,⟨⟨⟨Z174,(R Z4019 u32 32),Z174,Z174⟩,Z1219,(R (R Z2035 u8 8) u48 48),(R u57 Z2922 57)⟩,⟨⟨(R u12 Z515 12),Z4119,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1422,Z2219,(R u121 Z3132 121)⟩,⟨Z901,Z1712,(R u128 (R u112 Z2467 112) 128),Z3493⟩,⟨Z1041,Z1852,(R u101 (R u85 Z2746 85) 101),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3900 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1050 21),Z1867,Z2767⟩,⟨⟨Z186,Z4026,Z186,Z186⟩,Z1226,(R u112 Z2046 112),(R u57 Z2927 57)⟩,⟨⟨(R u12 Z520 12),Z4126,(R u12 Z520 12),(R u12 Z520 12)⟩,(R (R Z1446 u76 76) u124 124),Z2251,(R u121 Z3150 121)⟩,⟨Z920,Z1728,Z2488,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3944 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),Z1905,Z2811⟩,⟨⟨Z333,Z4048,Z333,Z333⟩,(R u121 Z1280 121),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4161,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,Z1518,(R u101 Z2320 101),Z3209⟩,⟨Z941,Z1757,Z2583,Z3603⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1133 21),(R u101 Z1941 101),Z2852⟩,⟨⟨(R u65 Z440 65),(R Z4069 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1335,(R (R Z2143 u44 44) u170 170),(R u121 Z2979 121)⟩,⟨(R Z721 u80 80),Z1550,(R u112 Z2367 112),(R u128 Z3292 128)⟩,⟨Z970,(R Z1788 u33 33),Z2626,Z3668⟩⟩,⟨⟨⟨Z139,Z4004,Z139,Z139⟩,(R u85 Z1171 85),(R u101 Z1995 101),Z2888⟩,⟨⟨Z491,Z4103,Z491,Z491⟩,Z1375,(R (R Z2191 u44 44) u171 171),(R u121 Z3037 121)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1634,(R u15 Z2402 15),Z3323⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1819,Z2685,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3905 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),(R u37 Z1875 37),Z2771⟩,⟨⟨(R Z193 u76 76),Z4032,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1235,(R u112 Z2051 112),(R u121 Z2931 121)⟩,⟨⟨(R u15 Z525 15),Z4132,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u21 Z1456 21),Z2276,Z3167⟩,⟨Z924,Z1732,Z2537,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3949 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1104 85),(R u37 Z1910 37),Z2815⟩,⟨⟨(R Z400 u80 80),Z4053,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1296,(R u121 Z2100 121),(R u60 (R u57 Z2947 57) 60)⟩,⟨Z650,Z1527,Z2335,Z3228⟩,⟨Z945,Z1765,Z2590,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3988 u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1143 21),(R u37 Z1960 37),Z2856⟩,⟨⟨(R u65 Z447 65),(R Z4075 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1339,Z2160,Z2999⟩,⟨(R u16 (R u15 Z727 15) 16),(R u15 Z1569 15),Z2372,(R u128 Z3299 128)⟩,⟨Z980,Z1798,Z2641,Z3694⟩⟩,⟨⟨⟨Z151,Z4010,Z151,Z151⟩,Z1195,(R u101 Z1999 101),Z2908⟩,⟨⟨Z503,Z4109,Z503,Z503⟩,Z1388,(R (R Z2195 u44 44) u171 171),(R u121 Z3041 121)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u128 Z1647 128),(R u112 Z2413 112),Z3351⟩,⟨Z1028,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2694 u124 124),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3911 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1069 85),(R u101 Z1891 101),Z2791⟩,⟨⟨Z288,Z4037,Z288,Z288⟩,(R u57 Z1248 57),(R u112 Z2055 112),(R u121 Z2935 121)⟩,⟨⟨(R u15 Z531 15),Z4146,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u85 Z1481 85),(R u37 Z2287 37),(R (R Z3179 u64 64) u190 190)⟩,⟨Z928,Z1749,Z2560,Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3954 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1109 85),(R u101 Z1932 101),(R Z2830 u53 53)⟩,⟨⟨(R Z404 u80 80),Z4058,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1311 u28 28) u154 154),Z2112,(R u57 Z2951 57)⟩,⟨(R (R Z666 u69 69) u79 79),Z1537,(R (R Z2353 u14 14) u48 48),(R (R Z3234 u64 64) u191 191)⟩,⟨Z956,Z1773,Z2594,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3994,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R u37 Z1971 37),Z2869⟩,⟨⟨(R u12 Z462 12),Z4082,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1358,Z2166,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u16 (R u15 Z732 15) 16),(R u15 Z1573 15),Z2380,(R u128 (R u112 Z3306 112) 128)⟩,⟨Z985,Z1808,Z2645,Z3745⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4016,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1214,Z2017,(R u57 Z2918 57)⟩,⟨⟨(R Z509 u76 76),Z4114,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1392,Z2215,(R u57 Z3112 57)⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),Z2425,Z3488⟩,⟨Z1038,Z1845,(R u101 (R u85 Z2736 85) 101),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3917 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),(R u101 Z1896 101),Z2798⟩,⟨⟨(R Z296 u69 69),Z4042,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4152,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R u85 Z1493 85),(R u101 Z2310 101),(R Z3183 u190 190)⟩,⟨Z932,Z1753,(R Z2566 u178 178),Z3557⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3960 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,(R u101 Z1937 101),Z2839⟩,⟨⟨(R u1 Z414 1),Z4064,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1326,Z2135,(R u57 Z2955 57)⟩,⟨Z714,Z1542,(R u112 Z2359 112),(R u128 Z3246 128)⟩,⟨Z962,Z1784,(R (R Z2615 u52 52) u179 179),Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),(R u101 Z1985 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u12 Z474 12),Z4094,(R u12 Z474 12),(R u12 Z474 12)⟩,(R (R Z1365 u28 28) u155 155),Z2170,(R u57 Z3013 57)⟩,⟨Z830,Z1592,(R u15 Z2398 15),Z3318⟩,⟨Z1001,Z1813,Z2677,Z3752⟩⟩,⟨⟨⟨Z177,Z4021,Z177,Z177⟩,Z1220,(R u112 Z2042 112),(R u57 Z2923 57)⟩,⟨⟨(R u12 Z516 12),Z4120,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1425,Z2220,(R u121 Z3137 121)⟩,⟨Z903,Z1723,(R u112 Z2472 112),Z3495⟩,⟨(R u21 Z1044 21),Z1858,Z2753,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3901 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R u21 (R Z1059 u5 5) 21) u53 53),Z1868,Z2768⟩,⟨⟨(R Z188 u76 76),Z4027,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1227,(R u112 Z2048 112),(R u57 Z2928 57)⟩,⟨⟨(R u12 Z521 12),Z4128,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1447,(R u112 Z2254 112),Z3155⟩,⟨Z921,Z1729,(R u57 Z2490 57),Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3945 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),(R u37 Z1906 37),Z2812⟩,⟨⟨Z336,Z4049,Z336,Z336⟩,Z1288,(R Z2086 u33 33),(R u121 Z2944 121)⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4163,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,(R (R Z1521 u14 14) u32 32),(R u101 Z2322 101),Z3211⟩,⟨Z942,Z1758,Z2586,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3985,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),Z1957,Z2853⟩,⟨⟨(R u65 Z441 65),(R Z4071 u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1336,Z2152,(R u121 Z2980 121)⟩,⟨Z722,Z1553,(R u112 Z2368 112),(R u128 (R u112 Z3293 112) 128)⟩,⟨Z971,(R Z1791 u33 33),Z2627,Z3670⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,Z1180,(R u101 Z1996 101),Z2889⟩,⟨⟨Z492,Z4104,Z492,Z492⟩,Z1384,(R (R Z2192 u44 44) u171 171),(R u121 Z3038 121)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u128 Z1636 128),(R Z2403 u48 48),Z3325⟩,⟨Z1016,Z1822,Z2686,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3906 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1065 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2776 u53 53)⟩,⟨⟨Z284,Z4033,Z284,Z284⟩,(R u57 Z1239 57),(R u112 Z2052 112),(R u121 Z2932 121)⟩,⟨⟨Z528,Z4141,Z528,Z528⟩,(R u21 Z1458 21),(R u37 Z2278 37),Z3168⟩,⟨Z925,(R Z1734 u33 33),Z2541,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3950 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),(R u37 Z1911 37),Z2823⟩,⟨⟨(R Z401 u80 80),Z4054,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1305,(R u121 Z2102 121),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z651,Z1529,Z2346,Z3231⟩,⟨Z946,Z1770,Z2591,Z3639⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3990,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1144 21),(R u37 Z1961 37),Z2859⟩,⟨⟨(R u65 Z450 65),(R Z4077 u32 32),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1340,Z2161,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u16 (R u15 Z728 15) 16),(R u15 Z1570 15),Z2373,(R u128 (R u112 Z3300 112) 128)⟩,⟨Z981,Z1799,Z2642,Z3696⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4013,(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1203 u8 8) u32 32),(R u101 Z2000 101),(R u57 Z2915 57)⟩,⟨⟨Z504,Z4110,Z504,Z504⟩,Z1389,Z2205,Z3105⟩,⟨Z883,(R u128 Z1650 128),(R u112 Z2414 112),Z3353⟩,⟨Z1029,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2695 u124 124),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3913 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),(R u101 Z1892 101),Z2792⟩,⟨⟨Z291,Z4038,Z291,Z291⟩,(R u57 Z1251 57),Z2056,(R u121 Z2936 121)⟩,⟨⟨Z532,Z4147,Z532,Z532⟩,(R u85 Z1482 85),(R u37 Z2290 37),(R (R Z3180 u64 64) u190 190)⟩,⟨Z929,Z1750,(R (R Z2562 u52 52) u178 178),Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3956 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1110 85),(R u101 Z1934 101),(R Z2832 u53 53)⟩,⟨⟨(R Z405 u80 80),Z4060,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1312 u28 28) u154 154),Z2117,(R u57 Z2952 57)⟩,⟨(R (R Z668 u69 69) u79 79),Z1538,(R Z2354 u14 14),(R (R Z3235 u64 64) u191 191)⟩,⟨Z957,Z1774,Z2606,Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1158 85),(R u37 Z1972 37),Z2875⟩,⟨⟨(R u12 Z463 12),Z4084,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R Z1362 u28 28) u155 155),Z2167,(R u57 Z3010 57)⟩,⟨(R u16 (R u15 Z733 15) 16),Z1580,Z2382,(R u128 (R u112 Z3310 112) 128)⟩,⟨Z989,Z1809,Z2646,Z3746⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4017,(R Z164 u8 8),(R Z164 u8 8)⟩,Z1215,Z2023,(R u57 Z2919 57)⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,Z1393,Z2217,(R u57 Z3117 57)⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),(R u112 Z2463 112),Z3489⟩,⟨Z1039,Z1846,(R u101 (R u85 Z2742 85) 101),Z3825⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3941 u14 14),Z35,Z35⟩,(R u21 Z1078 21),(R u101 Z1898 101),Z2802⟩,⟨⟨(R Z298 u69 69),Z4043,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1271 121),(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4153,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1496,(R u101 Z2311 101),(R (R Z3184 u64 64) u190 190)⟩,⟨Z933,Z1754,(R (R Z2567 u52 52) u178 178),Z3598⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3981,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,(R u101 Z1938 101),Z2849⟩,⟨⟨(R Z429 u137 137),(R Z4066 u32 32),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1328,(R (R Z2138 u44 44) u170 170),(R u57 Z2956 57)⟩,⟨(R Z718 u80 80),Z1543,Z2361,Z3251⟩,⟨Z967,Z1785,(R (R Z2616 u52 52) u179 179),Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4001,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R u101 Z1986 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 Z475 12),Z4096,(R u12 Z475 12),(R u12 Z475 12)⟩,(R (R Z1366 u28 28) u155 155),Z2181,(R u57 Z3014 57)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1597,Z2399,Z3319⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1814,Z2679,Z3756⟩⟩,⟨⟨⟨Z179,Z4022,Z179,Z179⟩,Z1221,Z2043,(R u57 Z2924 57)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4122,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,Z1431,Z2221,(R u121 Z3138 121)⟩,⟨Z904,Z1724,(R u128 (R u112 Z2473 112) 128),Z3496⟩,⟨(R u21 Z1045 21),Z1859,Z2764,(R (R Z3896 u8 8) u14 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
