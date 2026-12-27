import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 97318121824421) (lf 8560262142083443769480) (lf 974931)) (node (lf 147335631970308) (lf 8855301943827497320592) (lf 522464291522641940) (lf 140204578824383)) (node (lf 5838659603) (lf 16845889723) (lf 53332555735073) (lf 98965710602256)) (node (lf 123705863938193) (lf 869299194036617376) (lf 57731139051561) (lf 116561118134336))) (node (node (lf 11074084997) (lf 1532079) (lf 14966972615) (lf 958565)) (node (lf 6493974569610265067656) (lf 270245118056103956) (lf 531476438915268630) (lf 3350935)) (node (lf 1476558856) (lf 106115557138605) (lf 1876069) (lf 105563585773596)) (node (lf 99517145063557) (lf 125908377182341) (lf 1080992019110461640) (lf 138551887888456))) (node (node (lf 10134560903) (lf 16040468655) (lf 132506252353743) (lf 7986798647)) (node (lf 12013756563) (lf 279253416822489110) (lf 123159866687700) (lf 3326257)) (node (lf 103914386186389) (lf 69823350956087) (lf 1062977070777794724) (lf 117659019165736)) (node (lf 1324087979945549830) (lf 127008023060679) (lf 1135037413527748780) (lf 139652339056726))) (node (node (lf 4899086345) (lf 97318524493969) (lf 1728595) (lf 2072701)) (node (lf 83418980840616371454885892) (lf 9076653869361651826838) (lf 69825498701911) (lf 3260743)) (node (lf 4362346525) (lf 35738356162593) (lf 9076843046387410583718) (lf 1474612)) (node (lf 1035927981531652230) (lf 468414498119122952) (lf 7584153648) (lf 1966192)))) (node (node (node (lf 1204357) (lf 101716705222821) (lf 1794255) (lf 2056439)) (node (lf 112710479093893) (lf 3691405331) (lf 118761551708356) (lf 1148555360443547838)) (node (lf 3691175943) (lf 1548349) (lf 123710025179345) (lf 116557896908816)) (node (lf 123156108116112) (lf 55531042021381) (lf 7047028777) (lf 126456722931776))) (node (node (lf 11074183301) (lf 11879686285) (lf 8781650092566125265038) (lf 8389566549)) (node (lf 7674638256168252850312) (lf 522450545680875540) (lf 118211661586583) (lf 3277077)) (node (lf 120407060603027) (lf 139101174472877) (lf 522474738158174244) (lf 123155772080156)) (node (lf 125906229502117) (lf 1026937276964839556) (lf 139104396091621) (lf 125358553464916))) (node (node (lf 11208351879) (lf 12819226767) (lf 132505178579145) (lf 17114783927)) (node (lf 1946329107) (lf 531458844581478422) (lf 14967070931) (lf 3178813)) (node (lf 846764701413228692) (lf 106115691405495) (lf 64878166204454) (lf 1376296)) (node (lf 96218610196615) (lf 127007486173319) (lf 140203907735759) (lf 131956428636256))) (node (node (lf 92918464454791) (lf 132503030849681) (lf 1522263958689046546) (lf 68727262117948)) (node (lf 99516339626117) (lf 106115288719529) (lf 123710025195735) (lf 3342673)) (node (lf 794657) (lf 35738289045536) (lf 62129454243941) (lf 105565330604086)) (node (lf 57727112241189) (lf 119310502125765) (lf 132507192107217) (lf 139654083887216)))) (node (node (node (lf 1409359877) (lf 6789194545579406164104) (lf 14027432077) (lf 2056419)) (node (lf 148435143614470) (lf 12148170899) (lf 118761551593620) (lf 3162371)) (node (lf 5838921751) (lf 68723570810909) (lf 123709958062288) (lf 126453501706256)) (node (lf 55528088969221) (lf 117111747322053) (lf 128108608659625) (lf 139650862661696))) (node (node (lf 1105927) (lf 15906218149) (lf 62127843385361) (lf 1040503)) (node (lf 3422724115) (lf 101716973625493) (lf 9076798002144061571222) (lf 3309861)) (node (lf 119859250946194) (lf 139100905971869) (lf 130307766132933) (lf 131951865233436)) (node (lf 1026915284316102788) (lf 56629748359175) (lf 139104396091565) (lf 138552693194836))) (node (node (lf 13356032135) (lf 1450033) (lf 132506252353737) (lf 1144050110474928310)) (node (lf 1946329093) (lf 101717107859607) (lf 16846119067) (lf 3277119)) (node (lf 4228128791) (lf 140200686117039) (lf 131407277777095) (lf 100067638165556)) (node (lf 127004935774343) (lf 1035945575462789254) (lf 140203773452463) (lf 1867876))) (node (node (lf 110510650499205) (lf 106114751766673) (lf 14698602707) (lf 16980590780)) (node (lf 810733704834072708) (lf 105565532897448) (lf 140202833862863) (lf 3318163)) (node (lf 2214830097) (lf 106115691389105) (lf 7584161895) (lf 123157516910646)) (node (lf 26940786647049) (lf 128106595147913) (lf 1085498367919587536) (lf 26940786647049)))) (node (node (node (lf 4630683653) (lf 8560118009301034123400) (lf 1062963875027648652) (lf 1859763)) (node (lf 113261375783055) (lf 837769598330101906) (lf 531476438915366982) (lf 3252619)) (node (lf 100065692762246) (lf 139101174472891) (lf 1013431976446263456) (lf 139647641436176)) (node (lf 1315106070263537668) (lf 117111478853765) (lf 132506789388489) (lf 125357748158536))) (node (node (lf 2617434119) (lf 8707709976289488437388) (lf 1513271053890756624) (lf 8523800679)) (node (lf 14161191059) (lf 828761849185206420) (lf 123709622509781) (lf 3260711)) (node (lf 51131384569877) (lf 9298023808194401632412) (lf 1062977070778040516) (lf 100066832859176)) (node (lf 30239321546759) (lf 1468229559387742214) (lf 130307497500845) (lf 126458199326806))) (node (node (lf 4899020807) (lf 62126769446929) (lf 8265082710607389065360) (lf 17114816731)) (node (lf 5704425477) (lf 7010591510958326464662) (lf 68725987057693) (lf 3227973)) (node (lf 423372451980984334) (lf 1144019871287689390) (lf 131407143297191) (lf 117659824472116)) (node (lf 127005875298439) (lf 40136939708425) (lf 1144046262788145326) (lf 1884262))) (node (node (lf 900799099506311300) (lf 132504104607913) (lf 1744981) (lf 8523792478)) (node (lf 954862087519248516) (lf 12685107355) (lf 1144036915530088654) (lf 3187075)) (node (lf 4362346513) (lf 7121298999747529801888) (lf 7584161893) (lf 131953610063926)) (node (lf 468400752277372964) (lf 8560262142083443769540) (lf 1085498367650955440) (lf 468400752277372964))))) (node (node (node (node (lf 155655) (lf 101716168335525) (lf 8560262142083443753096) (lf 974899)) (node (lf 86321394720901) (lf 1466419) (lf 522468140014665748) (lf 140203773386943)) (node (lf 188423) (lf 12550824091) (lf 53332622934048) (lf 100065222246416)) (node (lf 123708011454621) (lf 869298094524989600) (lf 7584161865) (lf 117660629778496))) (node (node (lf 13221568645) (lf 12483674284) (lf 16040714439) (lf 958549)) (node (lf 7674566190327676371080) (lf 522450545680990244) (lf 119311441748119) (lf 3178761)) (node (lf 2147663880) (lf 106115557138589) (lf 57731139018789) (lf 109961632350236)) (node (lf 125906229469349) (lf 954875284611965060) (lf 1080992019110461608) (lf 139651399532616))) (node (node (lf 11208302727) (lf 12819226791) (lf 123709085573265) (lf 7986667575)) (node (lf 14161240211) (lf 531458844581576742) (lf 119311374647496) (lf 3195187)) (node (lf 103914386186381) (lf 8523358271) (lf 1892455) (lf 123156577386536)) (node (lf 1324114368224616454) (lf 118210990497927) (lf 140203907735783) (lf 125359358771296))) (node (node (lf 40134926016521) (lf 132503030849705) (lf 5839167571) (lf 8389558364)) (node (lf 99516339626131) (lf 9076653868811560468630) (lf 6510338135) (lf 3342663)) (node (lf 6509830173) (lf 35738221944865) (lf 9076870068535266164902) (lf 131953475846196)) (node (lf 1384489) (lf 468418346611163144) (lf 62129386946608) (lf 2064508)))) (node (node (node (lf 1204359) (lf 97318121808009) (lf 14631420108) (lf 2023651)) (node (lf 112711552966797) (lf 1378131176279400466) (lf 118761551708308) (lf 1148555359906676926)) (node (lf 5838659591) (lf 35738221977629) (lf 123710025179297) (lf 117657408552976)) (node (lf 123158188531868) (lf 1459212463588810756) (lf 108807456308923179341512744) (lf 1572928))) (node (node (lf 13221666949) (lf 15906250925) (lf 1712209) (lf 8389566517)) (node (lf 7674638256168252833928) (lf 101716973740181) (lf 122609976533143) (lf 3277083)) (node (lf 102265051635858) (lf 139101174472861) (lf 522474738158174244) (lf 125354795368476)) (node (lf 125906229436549) (lf 1630279) (lf 132507057823949) (lf 126458065109076))) (node (node (lf 13355835527) (lf 16040583343) (lf 132506252353741) (lf 16577781975)) (node (lf 3556941843) (lf 101717107957927) (lf 16846151899) (lf 3195197)) (node (lf 846764701413228684) (lf 140200686117051) (lf 57181517430822) (lf 131952670539816)) (node (lf 127005338443943) (lf 127008023044231) (lf 140203907735727) (lf 138553498501216))) (node (node (lf 110510650499207) (lf 106114751766697) (lf 14430150867) (lf 139105067180221)) (node (lf 117108525670533) (lf 106115288703145) (lf 140202833862875) (lf 3195219)) (node (lf 4362346513) (lf 35738154827808) (lf 7047274597) (lf 109963377180726)) (node (lf 26940786663433) (lf 110514274869385) (lf 132507192107185) (lf 139654889193596)))) (node (node (node (lf 2483101701) (lf 8560118009301034123428) (lf 15906480325) (lf 2056403)) (node (lf 96216999387271) (lf 12550856883) (lf 1761367) (lf 3187075)) (node (lf 47832446984199) (lf 1423205656064065564) (lf 1013431976446263456) (lf 1179664)) (node (lf 55528894275589) (lf 125907840344261) (lf 132506789404873) (lf 116561655005256))) (node (node (lf 1543577607) (lf 12684992653) (lf 62128917192721) (lf 974951)) (node (lf 10134659219) (lf 103915996881045) (lf 9076770979996205891734) (lf 3326245)) (node (lf 1286173) (lf 139100905906333) (lf 130307766132901) (lf 138548935098396)) (node (lf 1026919682362613892) (lf 56630687883271) (lf 132507057627309) (lf 139652204838996))) (node (node (lf 7305658333200028598407) (lf 35737416572945) (lf 123709085524113) (lf 17114833147)) (node (lf 3557007381) (lf 135802102669479) (lf 1126021967331868826) (lf 3350935)) (node (lf 6375612439) (lf 140200551866551) (lf 131407277777063) (lf 105565196386356)) (node (lf 100617059360903) (lf 1035945575865442438) (lf 131407143362735) (lf 131956697071716))) (node (node (lf 110512261111941) (lf 132504104607917) (lf 14430134419) (lf 139105000063164)) (node (lf 954848892909928580) (lf 105565532881064) (lf 140202699612375) (lf 3211625)) (node (lf 4362346525) (lf 106115691389089) (lf 7047274569) (lf 125356540198966)) (node (lf 57727649128485) (lf 119311039013061) (lf 1085498367919587504) (lf 57727649128485)))) (node (node (node (lf 4630814725) (lf 8560118009301034107016) (lf 14027448519) (lf 1728691)) (node (lf 113261375774854) (lf 1482805) (lf 423386199232135190) (lf 3260675)) (node (lf 117657878806662) (lf 103916399665309) (lf 123709555343520) (lf 92369446043676)) (node (lf 99517413531813) (lf 125907571875973) (lf 132506789388457) (lf 126457259802696))) (node (node (lf 4764917767) (lf 11879702695) (lf 123709085573321) (lf 8523800663)) (node (lf 10403111059) (lf 846776247694688404) (lf 119311441764553) (lf 3309863)) (node (lf 3394471143134332092428) (lf 9298010295745849426076) (lf 1062977070778040484) (lf 105564391079976)) (node (lf 56628540153895) (lf 118211393167559) (lf 139104127393965) (lf 1753174))) (node (node (lf 2751537157) (lf 1369155862660448272) (lf 8855378520966094717072) (lf 17114816699)) (node (lf 5704687637) (lf 9076653869361651925158) (lf 68725718556701) (lf 3342661)) (node (lf 423372451980951566) (lf 1581121) (lf 9076870068535266394310) (lf 123157382692916)) (node (lf 819750800968704134) (lf 44535120453641) (lf 1144045712428351662) (lf 131956831289446))) (node (node (lf 900812293645844612) (lf 132503030800529) (lf 51132995510293) (lf 8523792446)) (node (lf 1237015) (lf 16845873339) (lf 1843297) (lf 3219847)) (node (lf 6509830161) (lf 869299194305118384) (lf 62129454227529) (lf 138550679928886)) (node (lf 468396903785332744) (lf 7969930299079227113608) (lf 1085497268139327664) (lf 468396903785332744))))) (node (node (node (node (lf 141838207991812) (lf 101716705222823) (lf 1695949) (lf 679987)) (node (lf 95118293082253) (lf 3691421747) (lf 119311307530389) (lf 1148555360443678942)) (node (lf 450583) (lf 16845856923) (lf 53332622835744) (lf 105562780467216)) (node (lf 123708011454609) (lf 1613893) (lf 7584161833) (lf 123158187999296))) (node (node (lf 11074117765) (lf 11879686309) (lf 16040845519) (lf 958517)) (node (lf 7674638247921714299016) (lf 522450545680990228) (lf 122610110881943) (lf 3195149)) (node (lf 2147647496) (lf 139101174472885) (lf 63778654560324) (lf 116558702215196)) (node (lf 125905424130181) (lf 1026932878649892996) (lf 1049465172316979368) (lf 117661971955796))) (node (node (lf 13355786375) (lf 11745419407) (lf 132505178595473) (lf 17114783975)) (node (lf 7748434236364146507923) (lf 531458844581576726) (lf 123159866687688) (lf 3277107)) (node (lf 103914654638229) (lf 8523341879) (lf 57731273252903) (lf 125355600674856)) (node (lf 1324114369164140550) (lf 127007083520135) (lf 132507192058063) (lf 126458870415456))) (node (node (lf 4899282953) (lf 106114751783057) (lf 5704933395) (lf 8389558332)) (node (lf 117108525670547) (lf 106115288719541) (lf 8523620447) (lf 3211601)) (node (lf 270353) (lf 35738289143856) (lf 9076870067985174806694) (lf 138550545711156)) (node (lf 26940786663461) (lf 468418346611146760) (lf 62129386946608) (lf 2080894)))) (node (node (node (lf 9798992004) (lf 101716168319113) (lf 14027432133) (lf 2023635)) (node (lf 918828891648401540) (lf 12282405043) (lf 972894631594852500) (lf 1148553160883421374)) (node (lf 5838921751) (lf 68723839311925) (lf 123710025113761) (lf 123154966773776)) (node (lf 1351717) (lf 1459221259681832964) (lf 132506789404901) (lf 131954281152576))) (node (node (lf 13221798021) (lf 12684992677) (lf 62128917192777) (lf 7852564533)) (node (lf 1204243) (lf 103916265447589) (lf 9076798002144061571270) (lf 3178789)) (node (lf 119857237680274) (lf 103915996946589) (lf 130307497681093) (lf 126454307012636)) (node (lf 810742502202318980) (lf 56630687899719) (lf 132507057823917) (lf 1736788))) (node (node (lf 11208417415) (lf 16040452239) (lf 123709085556881) (lf 16577781943)) (node (lf 5704425491) (lf 105015777091751) (lf 14967070875) (lf 3277117)) (node (lf 846763051944411276) (lf 106115691372719) (lf 531481937547149350) (lf 138549740404776)) (node (lf 100616656707719) (lf 963883583378350214) (lf 132507191861423) (lf 139653010145376))) (node (node (lf 110512261111943) (lf 97318390276241) (lf 14698586323) (lf 16980590828)) (node (lf 117110136348821) (lf 105565532897460) (lf 123710025162959) (lf 3277139)) (node (lf 6509830161) (lf 106115691421881) (lf 57731273498697) (lf 116560447045686)) (node (lf 57727649128487) (lf 128107132035271) (lf 132507057856721) (lf 57727649128487)))) (node (node (node (lf 4630585349) (lf 8560081976655523119240) (lf 13758931085) (lf 2056371)) (node (lf 113809185431687) (lf 12282388627) (lf 65427317907527) (lf 3195139)) (node (lf 118209782145171) (lf 106115557187765) (lf 123709958062240) (lf 131951059927056)) (node (lf 1315079681179164676) (lf 112713432342661) (lf 132506789404841) (lf 117661166649416))) (node (node (lf 2617319431) (lf 15906349229) (lf 1513262256791027728) (lf 974935)) (node (lf 10403094675) (lf 846777897163571364) (lf 9076798002144061472918) (lf 3162407)) (node (lf 51129505521685) (lf 7084401006900703232156) (lf 128108474179749) (lf 139648446742556)) (node (lf 1026919682631049348) (lf 1468220762355195910) (lf 139104127590605) (lf 123159664394326))) (node (node (lf 1122313) (lf 62126769446953) (lf 132505178546321) (lf 16980599003)) (node (lf 5704491029) (lf 105015642841239) (lf 68725987057749) (lf 3178821)) (node (lf 6375858209) (lf 140200551833775) (lf 128108608413863) (lf 109963242962996)) (node (lf 127005875364007) (lf 1646665) (lf 140203773255855) (lf 138553766936676))) (node (node (lf 110512261177481) (lf 132503030833297) (lf 14698569875) (lf 16980476092)) (node (lf 954862087519248530) (lf 12819341499) (lf 140202699579599) (lf 3285391)) (node (lf 6509830173) (lf 106115557105825) (lf 7047274537) (lf 126456051843126)) (node (lf 57727112224777) (lf 128107668906181) (lf 8892402629997261095088) (lf 57727112224777)))) (node (node (node (lf 9463472261) (lf 1433773) (lf 14966989007) (lf 1126035161941164210)) (node (lf 1187857) (lf 33538661834773) (lf 531476438915366934) (lf 3293443)) (node (lf 1543675913) (lf 139100906021045) (lf 15504023779) (lf 98966515908636)) (node (lf 95119098552453) (lf 125908377247941) (lf 128108474212521) (lf 1638472))) (node (node (lf 4765048839) (lf 12819243183) (lf 132505178595529) (lf 8523800631)) (node (lf 12013723795) (lf 846777897163456660) (lf 123709622509769) (lf 3326247)) (node (lf 88521223397525) (lf 1564735) (lf 1044961022799544484) (lf 109962437656616)) (node (lf 56627600613383) (lf 127007486189767) (lf 1080994217999302828) (lf 131955757547606))) (node (node (lf 4899020805) (lf 1369155863667154960) (lf 8855446076609906933904) (lf 16846119099)) (node (lf 46732801187861) (lf 9076653869361651925142) (lf 1567305453124878364) (lf 3211591)) (node (lf 1318945) (lf 35738356260913) (lf 9076870068535266394278) (lf 125356405981236)) (node (lf 1035923583082487942) (lf 57729259986953) (lf 1974385) (lf 138553901154406))) (node (node (lf 900812294115631238) (lf 132504104607889) (lf 522468140014780484) (lf 69826907979838)) (node (lf 188435) (lf 12819325107) (lf 53332690051153) (lf 85771570872336)) (node (lf 6510092321) (lf 869299194305118368) (lf 7047258185) (lf 139650191573046)) (node (lf 468400752277372936) (lf 8560226109437932765320) (lf 958547) (lf 468400752277372936))))) (node (node (node (node (lf 1106053) (lf 101716168335497) (lf 1794253) (lf 64878971338802)) (node (lf 112710479126669) (lf 3557187603) (lf 117112149942421) (lf 1148555360443678910)) (node (lf 712727) (lf 9224227824150620029082) (lf 53332488618016) (lf 109960827043856)) (node (lf 105563922071696) (lf 55531042054213) (lf 62129453998121) (lf 125357211287616))) (node (node (lf 13221601413) (lf 12685025453) (lf 16040714383) (lf 8389566565)) (node (lf 7674638256168252850316) (lf 522446697188851732) (lf 119311441649815) (lf 3211535)) (node (lf 155033018785810) (lf 106115557073053) (lf 63778654560292) (lf 117658213859356)) (node (lf 99517413499013) (lf 1026937276696404100) (lf 1080992019110232232) (lf 123159530176596))) (node (node (lf 10134610055) (lf 16040452263) (lf 123709085556937) (lf 17114783959)) (node (lf 1220629) (lf 531454995955236886) (lf 123159866671304) (lf 3309875)) (node (lf 720662262378037388) (lf 1432213955031851062) (lf 64878166204486) (lf 126455112319016)) (node (lf 100617059377319) (lf 127008023109831) (lf 132507192058031) (lf 1835104))) (node (node (lf 79791760605864921497911300) (lf 132504104607919) (lf 5839151123) (lf 68727262117948)) (node (lf 117110136283283) (lf 101717107974313) (lf 8523604055) (lf 3244369)) (node (lf 532513) (lf 35738289143840) (lf 1908841) (lf 139650057355316)) (node (lf 22542605918217) (lf 114912455614661) (lf 132507192107241) (lf 138554572243056)))) (node (node (node (lf 1089541) (lf 128105521160357) (lf 15906513101) (lf 2023603)) (node (lf 918828892453707908) (lf 12550840499) (lf 117112082825364) (lf 9408965512754617893054)) (node (lf 47832446984211) (lf 68723839311901) (lf 123709622460577) (lf 125353990062096)) (node (lf 55528894308389) (lf 1459221260487139332) (lf 128108608659657) (lf 138551351017536))) (node (node (lf 7231862348606289805445) (lf 11611185293) (lf 53331750363153) (lf 7852433461)) (node (lf 1543675923) (lf 103916265447573) (lf 8191327264458147414166) (lf 3260709)) (node (lf 119859250954395) (lf 139100905971885) (lf 130307497681061) (lf 1277980)) (node (lf 1026919682631073957) (lf 47833655336967) (lf 139104396091597) (lf 131955623329876))) (node (node (lf 13355901063) (lf 8781505959783715618958) (lf 132505178579089) (lf 16577650871)) (node (lf 46732801122323) (lf 105015777091735) (lf 14698569883) (lf 3211583)) (node (lf 846764701413179532) (lf 140200686117047) (lf 64878098825254) (lf 139649252048936)) (node (lf 127005875314855) (lf 1035941177416278150) (lf 140203773452495) (lf 126459138850916))) (node (node (lf 92918464454789) (lf 132503030833321) (lf 14295916691) (lf 139105000063164)) (node (lf 117110136283269) (lf 101717040857256) (lf 140202833862871) (lf 3342685)) (node (lf 6510092321) (lf 106115691421873) (lf 57731273498665) (lf 117659958689846)) (node (lf 57727112241161) (lf 119310502125705) (lf 132507057660081) (lf 57727112241161)))) (node (node (node (lf 2483200005) (lf 8560118005452542083208) (lf 15906480269) (lf 1859795)) (node (lf 95667176464518) (lf 12550824083) (lf 52232641372183) (lf 3227907)) (node (lf 118209782145159) (lf 106115557187741) (lf 123709957996704) (lf 138548129792016)) (node (lf 1315106069458231300) (lf 125908377215173) (lf 128108608430249) (lf 123158724870216))) (node (node (lf 4764803079) (lf 15906218125) (lf 1513271052884049936) (lf 974903)) (node (lf 12013707411) (lf 846777897163571348) (lf 9076798001593970114710) (lf 3211559)) (node (lf 51131384602653) (lf 9298023808194401697964) (lf 130307497435301) (lf 98967321215016)) (node (lf 1368103) (lf 1468229558448218118) (lf 139104127590573) (lf 125358687682646))) (node (node (lf 2751537159) (lf 62125695639569) (lf 132506252353681) (lf 16980598971)) (node (lf 3556941829) (lf 105015642742935) (lf 53332555767837) (lf 3195205)) (node (lf 6375858199) (lf 864796144299327662) (lf 131407143526599) (lf 116560312827956)) (node (lf 127005338427527) (lf 44535120453701) (lf 1080995317645164718) (lf 139653278580836))) (node (node (lf 756683911430455428) (lf 106114751733905) (lf 981902380739747986) (lf 2089087)) (node (lf 954862087049461892) (lf 12685107379) (lf 1008928926708973774) (lf 3252619)) (node (lf 53330676293661) (lf 106115288670369) (lf 57731273269289) (lf 1490998)) (node (lf 57727649128457) (lf 119310502109321) (lf 1085498367919390896) (lf 57727649128457)))) (node (node (node (lf 10000343173) (lf 1532077) (lf 16040730831) (lf 1024117)) (node (lf 44531361898505) (lf 33538661720085) (lf 531472590289027094) (lf 3326211)) (node (lf 2147663892) (lf 139100906021021) (lf 15436906723) (lf 100066027552796)) (node (lf 125905692598437) (lf 125907840311429) (lf 132506789159081) (lf 131954818023496))) (node (node (lf 9597689991) (lf 11879702671) (lf 114912858284177) (lf 7986798679)) (node (lf 14161207443) (lf 1499191) (lf 123709622493385) (lf 3244337)) (node (lf 103914654638235) (lf 4362592311) (lf 1062975421309026468) (lf 116559507521576)) (node (lf 56628540137479) (lf 113812943986823) (lf 1135039063399170220) (lf 138552827412566))) (node (node (lf 2751602697) (lf 106114751783081) (lf 8855446076609772716176) (lf 1144052860663316666)) (node (lf 46732801122309) (lf 9076626847213796245654) (lf 1826911) (lf 3227975)) (node (lf 270365) (lf 35738356260897) (lf 8781695141208057757862) (lf 126455917625396)) (node (lf 1035927981128999046) (lf 468418346611163204) (lf 7584153680) (lf 139653412798566))) (node (node (lf 900812294115631236) (lf 8855234388183685070992) (lf 522468140014780436) (lf 140204578824415)) (node (lf 3691175955) (lf 12819325083) (lf 53332690051105) (lf 92368640737296)) (node (lf 106113677893777) (lf 869299194305052832) (lf 7047258153) (lf 109964048269376)) (node (lf 468400752277356552) (lf 8560262138234951729288) (lf 958515) (lf 468400752277356552))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fb60b0833f06cd 0x1de23f7c3ad0931 0xb823f8c7750ae2 0x102a16cc2d90c1e) (w 0x36c08f42e189e6 0x1fd614682dc8fe7 0x1fde07481a10579 0x18f43fcc3450cf9)) (q (w 0x1ff6231849c8ff7 0xd2e1a583510445 0xff23ffc6010cf9 0x180424d48018b2e) (w 0x1054046449b8942 0x1806271849a8943 0xa1431780db0549 0x191c27a84ac9007))) (q (q (w 0x201e1d6849a900b 0x1572404c4e50ff5 0x47a405c60f0c32 0x66c2de480d821a) (w 0x121c20982bb0346 0x254052480f8c36 0x1a1204ac40b011e 0xe92408c60d0c26)) (q (w 0x122424585a90056 0x204e23686550cda 0x205609e80b50255 0x51c0a782f90261) (w 0x180c302849c902f 0x19b4309848a9033 0x207614282c49037 0x194c336481f8222)))) (q (q (q (w 0x208e231847e9043 0x127a412c6470961 0x118c413c6430222 0x12bc30684b49053) (w 0x12d627683bb095f 0x20ae07783990919 0x1802416c0d30549 0xb340f04601820e)) (q (w 0x1bd435c482f8486 0x1d942d4875c8d73 0x16a43d448318ec6 0x19c2419c7af0f62) (w 0x16a441048358ca6 0x1e443c68787106f 0x20dc3a248398f1e 0x20ee3a5874f0e9a))) (q (q (w 0x19c241ec3251069 0x158241fc653065e 0x21061e0864b039e 0x12ca421c3c10ac1) (w 0xa1415348458782 0x120e3118482908f 0x19ba424c3910911 0xf0c257484b8ca6)) (q (w 0x213e1a0867c909b 0x1f0a426c4ef1099 0x18c433d48518ad6 0x215630782b690a7) (w 0x211a42bc26b0445 0x4c00888598c4a 0x21761c8849090b7 0xda242fc2790705))))) (q (q (q (q (w 0x17fc1504861867a 0x16a433a42a18552 0x218e318867c8553 0xada432c1cd05bd) (w 0xdea433c0e70522 0xf0c006486984f2 0x21b62e585f290d7 0x19c2437c33d05b9)) (q (w 0x11ac2454871864a 0x21d632482dc90e7 0xdea43bc4630901 0x21e6192819b0696) (w 0x88a43dc3310ce1 0xd4c1aa887d8b62 0x220632b822290ff 0x1242441c5af0ce9))) (q (q (w 0x32442c39101ca 0xcc415b4887852a 0x222e0e382d89113 0x123a1a9c3530445) (w 0x21da446c2bb0c36 0x186c16f488f8c46 0x195426948918c1a 0x22562d485f29127)) (q (w 0x86244bc6050901 0xb7a44cc59703a2 0x73c32683c5110e 0x11d409484d2910f) (w 0x16c413785fa8253 0x227632782de9137 0x862444c28d1111 0x199a44fc59f04f2)))) (q (q (q (w 0xa82450c4d90622 0x9641b548a3831e 0x229e1cb853c914b 0xda2454c65d0c39) (w 0x22b60b788ab8686 0x16fa457c6530d09 0x22c629c853d0462 0x16fc11582310435)) (q (w 0xc7419782229167 0x22de1878666916b 0x126245cc2850545 0x14e245dc63b09c2) (w 0x16d429d48bd8b6a 0xa5c32b861c917f 0x230e14282c29183 0x231618f83330445))) (q (q (w 0x31234fc6a10d3d 0xa4c30e40c58522 0x231e0c781f88d43 0x1872464c2930445) (w 0x37423f48cb8caa 0x14a2466c62f09ae 0xdf2467c18f0b02 0xe1c3bf48d18692)) (q (w 0xc241bf48d38f0e 0x106c2d9840a91ab 0x17c246bc5f90be6 0x207a46cc5f90456) (w 0x23642e0481f8c86 0x196c11148db8be2 0x237e186836a91bb 0x48a470c10d0935)))))) (q (q (q (q (q (w 0x35438e48e381f6 0x1a6434b800491cb 0x1a6631486668d2f 0x239e121823b06f5) (w 0x17cc2fc840f0b81 0x23ae2c083e091d3 0x22a2476c05f0245 0x19447548ef88e2)) (q (w 0x23c6186869891d7 0x1daa479c0fb023d 0xad247ac773070e 0x72c11148f7851a) (w 0x23ee19e867a91f3 0x23da423c0db108d 0x1941f048fd8352 0x240618a822291ff))) (q (q (w 0x240e196831b0445 0x16e429d49058e42 0x242644b82a6920f 0x1cc2485c0d50e45) (w 0x8b415b490d81aa 0x18bc06d82a6921f 0x244e08287f29223 0xa62472c0db11c9)) (q (w 0x21411c49158182 0x246614182ba922f 0x246e03280610dfd 0x120248ec5b70a75) (w 0x5d4390491f870a 0x1a44002492182fa 0x135c23f46918d26 0x248e0ba85028d27)))) (q (q (q (w 0x11f2492c0fb0935 0x4240914927870a 0x24ae14983069253 0xb22496c0c7023d) (w 0x1a1a497c643067e 0x4343bc49318ca6 0xb2430182c09267 0xb2614282c68583)) (q (w 0xb1a49ac0c70915 0x14f249bc49f0c0a 0x9543cf49398742 0xce249dc36b00ca) (w 0x198a49ec23505f6 0x35c092493f8c4e 0x63c2c081fa9283 0x251604280a69287))) (q (q (w 0x12424a3c28305b9 0x1944a149498742 0x1d04270874e9287 0x11bc14a861c9297) (w 0x18bc26b8822929b 0x18f4427494f81ba 0xc4406e82a4909f 0x11ac25849518c56)) (q (w 0xc14181861c92a7 0x255617c8336860b 0x1c824abc25306d5 0xc8448049598622) (w 0x256e11683389203 0xc3c4aec17306d5 0x139c1a1867c92bf 0x1a6626d869892c3))))) (q (q (q (q (w 0x103c2f949638622 0x91404d49658bf2 0x25a603281fc92cf 0x25ae1d684e70935) (w 0xe041be82651201 0x25be06a871e92db 0xdf41c182710695 0x25ce26d847e92e3)) (q (w 0x25d610e821f06b1 0x46a4bbc51d0ac1 0x53a4bcc009000e 0x1744111497b810a) (w 0x904113827e92fb 0x12b24bfc38106fa 0x13a4256498189da 0x11cc259498388e2))) (q (q (w 0x1a224c2c64f022a 0x261e327834f09de 0x262625b850b0965 0x262e032805f0e0d) (w 0x263618b83270445 0x1b9436bc6fb0dad 0xa3c0d882b4931f 0x14416f4991843e)) (q (w 0x63415e4993809e 0x265e21185d8932b 0x15224ccc51d0ab9 0x139c3fd499b836e) (w 0x267e1338380933b 0xe041c1834d1319 0x88c4c688d09343 0x23464d0827304ce)))) (q (q (q (w 0x14624d1c4470a35 0x15924d2c44109da 0x3ec16f49a78756 0xbd44ad49a9836e) (w 0xf924adc2b9056e 0x8ec1c049ab8862 0x26be30a82b6935b 0xd241a682730445)) (q (w 0xb6a4d8c37d0706 0x118424f49b383aa 0x26de1d6854c936b 0x218a4dcc3490445) (w 0xd3c16d49bb89ce 0x12e44a949bd8c92 0x7c01082bc92a7 0x118c30f847e937f))) (q (q (w 0x15d43cd49c189b6 0x1340ed49c38b12 0x271e12182d7138b 0x1e7a4e4c5a90cdd) (w 0x127a4e5c7bd075a 0x1142b049cd875a 0x274631a87fc939f 0x184434349d389ce)) (q (w 0xad24eac6450aca 0x186415c49d78c32 0x166422885f893b3 0x1a7e34f800493b7) (w 0x15824eec4ef095d 0x277e28e858d0c96 0x24024f0c22b0a7d 0x10c42f249e384ce))))))) (q (q (q (q (q (q (w 0xd344d682da93cb 0x16142bf87d2935b 0x26ee19e89ba93cf 0x24024f4c1d905bd) (w 0xe0c1c089eb869a 0x1fa412b871893db 0x258631d896093df 0xd4a1acc2f506b1)) (q (w 0x6ac15c435386aa 0x27ce12382da93e3 0x192432983550d0e 0x1fd412182de93eb) (w 0x195c11189f7851a 0x19344d949f98c12 0x27ee32687f49367 0xd624fec3ab0931))) (q (q (w 0x218a1acc7f513ee 0x243c15c49ff867a 0x20962778824921f 0x1c524cac3091329) (w 0x1872500c25504a6 0xc3c34c4a0385f6 0x281e1a987f4940b 0xada504c025029d)) (q (w 0x281a1acc28d06b2 0x18fc4db4a078c92 0x282e1188674936f 0x28361a786490fe9) (w 0x22d2507c3ad07c1 0x1a1a4fac28d13ea 0xe5c0d84a1191ba 0x285615c848d1427)))) (q (q (q (w 0x285e3cf82570e0d 0x2866005800701e5 0x14e250dc04d05b5 0x88a50ec5ab0726) (w 0x25ca50fc3290632 0xcea06ec62f01ba 0x24c219dc21d0442 0x1a1a510ca1f0482)) (q (w 0x14742ad4a238c2a 0x289e1d583fa944b 0x1a3434485cb11b9 0x16242c2879e9453) (w 0x27b44f189b09457 0xc84139838293c7 0x19b4308853e93db 0x1a2c304868c945b))) (q (q (w 0x9411781b08d17 0x128601384a08d1b 0x12d24b3c04912cd 0xc0c48a44b5897a) (w 0x2456335893c8607 0x213249ec2e51419 0x1b444c484d897a 0x211e31788469133)) (q (w 0x1fba506c56d136d 0x18b446747ef8c7e 0x28be083896a919f 0x2732497c111125d) (w 0x1a7400249cd8c7e 0x1a5634a80048d3b 0xa2a002c69b0009 0x1b0c145469b8d8a))))) (q (q (q (q (w 0xa2e363828a8d87 0x11a2362c6ed08d1 0x1be435a44698dd6 0x1a9637d86a48d6b) (w 0x1a52363c6fb0d95 0x1bec36146958df6 0x11a637d84688d87 0x1b7a365c6f70db1)) (q (w 0x1bd435746d98dee 0x1b7e37a86e08d5f 0x1a72002c6f50009 0x1b4c359469d8de2) (w 0x1af636986bc8d67 0x204a360c6d30d81 0xdbc51046d3880e 0x1b86175887886df))) (q (q (w 0x149a04ac0070129 0x172420546eb831e 0xcfc40f46ed9022 0x1bd6278840a8de3) (w 0x206c23685af0dda 0xe6400646ed8916 0x1bde245849108de 0x1be6185830d0e65)) (q (w 0x1bee2c4857f0f31 0x11442cc83970805 0x21e631586649027 0x288619f81110589) (w 0x1582518c6270cc9 0x28d60e78a338c9a 0x28de2d5844b0be1 0x19c237ac4eb0de9)))) (q (q (q (w 0x28ee2de8a39846a 0x122c24884130c26 0x8f41404a3d9036 0x28fe1a2881e8503) (w 0x196c4878339056d 0xa141524a418c2a 0x68c14882b89487 0x291e1a98874948b)) (q (w 0x1ea2524c34306cd 0x1d7a525c6230c42 0x17ca526c755075a 0x29462ca8a4f8b86) (w 0x22bc344824b06ad 0xcfc3be43578ca6 0x9641b44a538686 0x295e0d082b894ab))) (q (q (w 0x15e43ae4a59851a 0x15e43f44a5b8ec6 0x15e43bc4a5d8fae 0x15f43eb4a5f8ee6) (w 0x160c3cc4a618f46 0x15f43b54a638af2 0x15f43c94a658ee6 0x15e43f34a678f52)) (q (w 0x15e43ed4a698faa 0x28ec3364a6b8ad6 0x187c31087d49477 0x29be220851094db) (w 0xcfc3b54a7189e2 0x1884312875c94e7 0x12242098a3a94eb 0x1d7253bc8210ca6)))))) (q (q (q (q (q (w 0x1fb253cc7550afa 0x160c4f24a7b861e 0x170c0e7855c93cb 0x19242cd851d14fb) (w 0x63c31682a294ff 0xdbc1a883809503 0x9c44dc436f943e 0x26e61c1837d04ca)) (q (w 0x994541c34d0701 0x123a542c9b9143e 0xdbc1be4a87870a 0x2a2607d84b286df) (w 0xa3c545c0290569 0x1a340a749919322 0x189c2934a8d857a 0x120e06a8482951f))) (q (q (w 0x14a2548c0d50249 0x8c42de4a93831a 0x2a5e3048670952b 0x220244bc8970549) (w 0x220633a86710456 0x178254cc6530d11 0x8c40d84a9b84aa 0x185415a82b70052)) (q (w 0x7e254ec6750ce2 0x23dc16d818d036e 0x264415b4a9f851a 0x9941114991851e) (w 0x154055427184e2 0x78c0c6868d03fe 0x2a8e08282c49543 0x1522552c105023d)))) (q (q (q (w 0x38c0064aa78376 0x16f430a86729553 0x1a3404280870576 0x3440924aab829e) (w 0x22b612a88ac81a3 0x1c7a556c25506d5 0x2a7a557c70302fe 0x1a7a54fc64f05ca)) (q (w 0x48c06c80cd0212 0x33408f4ab1824a 0x15c34f4ab381fe 0x2ac65598ab100b6) (w 0x3fc55ac2890589 0x2ae607e811e956f 0x5744794abb819a 0x7e44d4811e957b))) (q (q (w 0x2afe3238a989353 0x1782560c2e511ed 0x18141624ac38b0a 0x2b1e3198546958b) (w 0x31c564c18d0575 0x2b3632b86709597 0x32354c0050d51 0x48a567c3c301ce)) (q (w 0x6441c54ad1820a 0x2b4e31085250a4e 0xadc0c680c71351 0x193c14682e511ee) (w 0x2b5619f83689353 0xaec56bc02d0749 0x123c30a84bb0826 0x3b433886750916))))) (q (q (q (q (w 0x137c33e4ad988d6 0x2b76077800c95b7 0x2b7e07f80c9023d 0x1532570c41315ad) (w 0x2a2408f4ae38376 0x2b961df83fa9513 0x122a573c63d154d 0xeec4024ae981da)) (q (w 0x2bae077848a900b 0x194576c38707c9 0x2bc60dc82c695df 0x2bce04180710155) (w 0x19e257ac2e505b9 0x48a57bc63109ca 0xb7257cc0570206 0x31c08f80fb11f6))) (q (q (w 0x193c14682e5056e 0x1f5a57dc6310eee 0x47c07d893d0a4e 0x23dc15b818d018e) (w 0x2bec3bb828d05ca 0x292c2c282550f16 0x4140f8812295f7 0x16143e8852715fb)) (q (w 0x5a45258ac315f6 0xc943c54a4b8f76 0x2b0c12a8a4b15f7 0x2bfe03281229497) (w 0x123a580c2550f15 0xf940928385018e 0x1cb2581c065085a 0x2a22582c7230782)))) (q (q (q (w 0x1f7c24583c1018e 0x20d43d18aa70976 0x2a9c3ef4a8988d6 0x2a2654486470c96) (w 0x6341c286210a55 0xb9425d82b50912 0x1f5c3be87a3051a 0x11ac5818b01106a)) (q (w 0x2a22583caf70b0a 0x2c0c57b8b070c6e 0x5a43dd858508d6 0x2c02525ca4b1586) (w 0x292e5618a4b064a 0x141a544c4d50cc5 0x19943f14ac389aa 0x1f8a583c3091603))) (q (q (w 0x1eb45368b099512 0x2b1c3ee4b0b9496 0x1f72586c3ab0782 0x192c3f5877b15ce) (w 0x47a573c6470c9e 0x12cc07d8b0f926a 0x1e8425d8ae7161a 0x11ac2c281691606)) (q (w 0x2c3619e837e95cf 0x123c20a80270749 0x285a588c0ed029e 0x122c25d8b1102fe) (w 0x1cbc184846b01da 0x2c4e53685dd1602 0x3b458ac4bb0915 0x11ac390877f162f)))))))) (q (q (q (q (q (q (q (w 0x198c26c8b131633 0x5a45818a6d15ce 0x292c12a858508d6 0x2b9e2c285e11616) (w 0xfcc1fb80930151 0x122c2478223001a 0x186c14782911622 0x1a3404180850576)) (q (w 0x3b4191817f029e 0x135426c87a50e4e 0x95438587830cc6 0x17840f1825104ae) (w 0x16145368ae70f7e 0x1b0412e4a4b9496 0xd6c12ec4370dd2 0x2b9e17288888d83))) (q (q (w 0x16c4581c34b157d 0x4143bb4b0b9096 0x49409180c715ce 0x492360c6c100be) (w 0x7c415d8ae7818e 0x1ddc293828d031a 0x1e2a589c6e91562 0x2c6e589843704a6)) (q (w 0xaf415d828d05e1 0x48c01c81fa963b 0x1b0458d4b1f80ae 0x5a428383d50662) (w 0x2c4a360ca4b0c42 0x2c2c39a4b13864a 0x49406a873109ca 0xc94589843700be)))) (q (q (q (w 0x35409d4b1389be 0x1b94352872f0102 0x3543904081886e 0x4ee02f8253024a) (w 0x4ec58d83090101 0x141c28186c11626 0x14941c483d502d2 0x2063f186211496)) (q (w 0x4ee29283870f39 0x7ea040c0810c42 0xf0425646a5831a 0xf5412e46c18c96) (w 0xeec205425d86b6 0x2c562358b149627 0x1a7c36d4b1b8eda 0x2c8e00c838b1643))) (q (q (w 0x2c9614682e5056d 0x31c59281051635 0x97402f81250246 0x2b4a12ec507064a) (w 0x2c6e21b86e50dae 0x2c9e23584bb0961 0x2c9a594c3d51635 0x1e043c880fb0c8e)) (q (w 0x2ca402f82530246 0x204525825d09ca 0x5a428184df0a0e 0x1df4585877884bb) (w 0x4940328b1a9653 0x137c5948b25018e 0x63448c4b29864a 0x2c6c0328ad09657))))) (q (q (q (q (w 0x1e8a594cb291637 0x2742178a171616 0x141c19284e51652 0x22d204ec50309be) (w 0x10bc3bf4b0b83aa 0x170c28f4b2984a6 0x191c457828d0c3a 0x1dac596c46b0ca6)) (q (w 0x2cbe3cf87930f46 0x1e343b48b2d0f21 0x6342934b2d8f02 0xd9c1848b1d1663) (w 0x2c2c3ef4b3382ae 0x2cd612388b49617 0x48c0638b331659 0x78c5978065024a))) (q (q (w 0x139426f86211496 0x170c5538788965f 0x1e343c88647115e 0x2ca458d8b2e966f) (w 0x204525825d013a 0x2060b485070a06 0xd3c1bd83211451 0x454006409d85ca)) (q (w 0x1f8a58dc11704bb 0x263c21b40818102 0x38635480e0931f 0x20631086630101) (w 0x140a354c18d1639 0xec2a64b2982d2 0x2cbe2e187dc8077 0x2ce602d80d90249)))) (q (q (q (w 0x1e3a59dc6210a4d 0xc8c3994b2d965a 0xc945924b3d864a 0xee01c803a967f) (w 0x17e235fc6970d7d 0x22d415d4b418b86 0x3f607e86949687 0x2d16172832511ed)) (q (w 0x2d1e5a2893d0fd5 0x1da45a4c83d0ef9 0xd3c1bd4b4b8ef6 0x2d3e23d8524969b) (w 0x19c2569c62115a6 0xc945a8c2bb0c2a 0x2d56318867896a7 0x1f8c3c5883d0fc9))) (q (q (w 0x40e08180e096af 0xaf258ccb190f01 0x1a2a5acc2e5167a 0x2c543d84b5b8b86) (w 0x2bdc5ab4b5d8f42 0xd6c0f18b3296bf 0x2cce0918125018e 0x164c5b0c3c10ab5)) (q (w 0x18845994b638b86 0x2cce5af817d03e2 0x10dc37286d715a5 0x2d96235848e95a7) (w 0xb8c5858b351261 0x2d441848367067a 0x191c1eb854b051a 0x1f8c3f287770a4a)))))) (q (q (q (q (q (w 0x634129862115a6 0x49406380fb03ca 0x14140be81f10246 0x2bdc0408a4b1666) (w 0x15322a5cb5f02fa 0xc241b34ad38c66 0x19c4599c33d1617 0x152e2a58b3a966b)) (q (w 0x5f42a58afd1675 0x1941f1454b96be 0x2c5e2358b1695fb 0x40a57ac28d15e9) (w 0x5a40918125015e 0x7c426a84d90536 0x2bc07041038322 0x2d9e016800c96bf))) (q (q (w 0x1daa5b4c0650249 0x2cea58ac76d162a 0x1f44040854b0206 0x20ac567848a8103) (w 0x2b2c09241038966 0x24a22a5c057163e 0x5c0fd4acb80ae 0x64402d81fe959f)) (q (w 0x31c5b4879c963f 0xe142448b1d0976 0x149c292846b031a 0x15225b5c1e30f5a) (w 0x18845b54b6d8c66 0x2dae1b5830906b6 0x1a425b7c1e7058d 0x1b2423d854b1572)))) (q (q (q (w 0x1ddc1898525051a 0x2c7c18486210536 0x2dac1b584d709aa 0x1b34189454b8102) (w 0x152c5598acb000a 0x2c7c5b584d509ae 0x152e040829b06d6 0x48c092803916bd)) (q (w 0x3b458a46c983fa 0xae2366c71f0eda 0x7e40638ab3831a 0xb6c07d81b7023e) (w 0x7e6172828d15ea 0x1cd43d98b170f45 0x2dae27288629573 0x7e419e834f1572))) (q (q (w 0x19458c86cd0c9e 0xa6c26c8b1f0d92 0x1b3459e8a9e83f3 0x2c7c36446cd9632) (w 0xcf436680650536 0x193c08146cd83f2 0x1da43bf846b0976 0x193c57a41038f02)) (q (w 0x16c432a8094953f 0x212433a8671001a 0x12ec19280ef01ce 0x2c5413e845508d6) (w 0x1c0c3b6877b0ed6 0x40e0818a9f0ef2 0x1e043bf839916c9 0x45c08a8b3f001a))))) (q (q (q (q (w 0x3ec4968b1516ba 0x154032805f0206 0xb8c0db81fc8207 0x2ae632788e3051a) (w 0x1b3409981030eee 0x26a2366c1f9067a 0x7fa58acb19167a 0x3b458e8b5d831a)) (q (w 0x1e3c3c087210662 0x2b9c5924b7183c6 0x1945b88b3d16e7 0x2cf456c4b15962a) (w 0x1da438f876d0ef6 0x24044d44ad9962a 0x2dca081c103069a 0x40c55c834d1202))) (q (q (w 0x2d2a081c1f90f16 0x2b64099810316d6 0x20452581f90d9a 0x5fc58841038a96) (w 0x11ac24584bb0e0e 0x170c2b141f98646 0x10541d446cd8c8e 0xf040a78af307fa)) (q (w 0x5fc22a827d0b26 0x1ebc3c987090f56 0xa2416381bb03f2 0xa6c08f80c701c2) (w 0x7e608283231596 0x122c55cc0c71549 0x1c8c39284bb08d6 0x2c6402f805503f2)))) (q (q (q (w 0x18dc58f86c900ca 0x3256cc4d90536 0x16c432a80e7012a 0x19c441588490916) (w 0x115413e846b0cea 0x1bf439287330976 0x2cf40fc87310e46 0x154032805f1632)) (q (w 0x7e658f829b0d92 0x11ac24584bb0f39 0x1eb40328ab90d93 0xe141dc83e0962b) (w 0x31c0dd8b650d92 0x1eb458a812503fa 0x7e456f86950dba 0x18dc5658b1f15b2))) (q (q (w 0x152c0408a4b0206 0x7fc06386a88207 0x92411141f9824a 0x195c2d880a906fe) (w 0x21ec33a845504fa 0x1c7c3b58703155e 0x26a459e87790ef6 0x2cf402a806500be)) (q (w 0x2d645a8877a8773 0x4940638b5d167a 0x204525878b0772 0x40c26b84d50a96) (w 0x88c049800c8773 0xaea354c28f0522 0x2ac04286a91572 0x9f45798aa10152))))))) (q (q (q (q (q (q (w 0x1ccc38b817f08aa 0x17c02a8b3d0fce 0x53400481308d53 0x1954346c68d0362) (w 0x21ec5a985b10cae 0x5fc55549a98cea 0x78c55c89a90e2a 0x1943ce86a900be)) (q (w 0x1e2c568872f167a 0x40c26a84d70772 0x40e0408a4b0a96 0xee623580ed091d) (w 0x47a081c1690205 0x14425b44d782ae 0x48c0ab85028a97 0x7e2354c06506d2))) (q (q (w 0x1b1c18941f983c6 0x10dc3c586e506d6 0xcc43c7431380be 0x7e4184836b0e42) (w 0x10da189c29b0626 0x1a5e02f86970dce 0x11fc092846500ae 0x141c49f831301aa)) (q (w 0xc4e3108a4b1672 0x2d2a232c6630fc5 0xd6c07d8105127a 0xe1c31085248d8f) (w 0x1c6413e87e88dcb 0x188408186629353 0xe2e4c7838a9543 0x31c1c58a931639)))) (q (q (q (w 0x55c0fc811f00be 0x78c1b583690612 0x2cda0abcb1f0c42 0x55c3c78b2d0c6e) (w 0x141c0408a4b09ca 0x2a84081850309be 0x55c354878a82af 0xb1a0abc0810206)) (q (w 0xe2c29241f9820a 0x2d2a1c5c62100be 0x3ec082818d168e 0x13941c5812303fe) (w 0x141c2818b1f127e 0x2d1c3bb438b86b6 0x63433184e5020a 0x19409181ff01f6))) (q (q (w 0x292c28181570716 0x55e08186210102 0x48a1c5c5c9115d 0x2b9c59f46a98d8e) (w 0xc4a354c6a90fd6 0x16c442543138dca 0x20418946c7865e 0x1a5a040c1570206)) (q (w 0x2d2c3548af91576 0x2b42189c35b1672 0x2ac4374843700be 0x1a5c27283128d2f) (w 0x1b9428385030cc6 0x55c08186211496 0x2063e881690102 0x1f42081c61f0cc5))))) (q (q (q (q (w 0x135428141578afe 0x2060ab80808627 0x55e2e381d50ab9 0x2a9a040c0810f75) (w 0x9cc51446978c6e 0x276324834f013a 0x1aa6172834d06f5 0x285249fc6110d1d)) (q (w 0x20ac14880e7121e 0xf0c08b84b2931f 0xd4c3444a158c9e 0x2a8632986c71497) (w 0x19ca555c46b096d 0xd2c5144ab18cae 0x99c1a58a1095b3 0x3b45924a1184e6))) (q (q (w 0x6ec0fd4adf8646 0x164c2e1896495e7 0x1b0257cc5c31422 0x19ba360c4bb08d6) (w 0xf042004b158bd6 0x39c2454b198b26 0x2cb62e38562963f 0x12c4256804f0231)) (q (w 0x22de26c88b6966f 0xb7a59ec64115c5 0x99c1114b47836e 0x10bc2824b4b84e6) (w 0x2dae363834a96bb 0x12da5b8c6150571 0x2dd607d8b738756 0x2dde25b86170ac1)))) (q (q (q (w 0x2b725bcc46b1055 0x8c1fc4add81ce 0x39c2464b7b8802 0x2a2e54582b696fb) (w 0x12ba5bfc24b0bad 0x236a5c0c3c3022e 0x21c0a74b838b92 0x2e1e2e58686970b)) (q (w 0xada5c4c5af1041 0x1c9a5c5c0ed1206 0xeac2004b8d81aa 0x2e4620f85d8971f) (w 0xb125c9c3db0245 0xe925cac105067e 0xf41da4b978826 0x2e6e02a82149733))) (q (q (w 0x181a5cec1e10429 0x71c16d4b9f8506 0xf040e786cc9743 0x13cc25646cd8b3e) (w 0x2d8e3238b629747 0xf3a53ec59514f9 0x12ac1e64ba58846 0x4c25d3c04f0842)) (q (w 0x2fc23b4ba98176 0x2d760bd8b5c9757 0x29c054801d011d 0x23e1a08366803b) (w 0x14625d6c0fb05b1 0x18e433c4baf8876 0x2ece21083d29763 0x19b25dac6491261)))))) (q (q (q (q (q (w 0x19241b74bb78b52 0x2d2c541436f869e 0x26c64d88319143e 0x28424f4c64d13d1) (w 0xf3a508c6450b86 0x10c4e74bb9808a 0x2eee2d585fa939f 0x1d2a5dec4e30939)) (q (w 0x212a5dfc7450af2 0x172c50f837b0bd6 0x15640ee4bc19262 0x14125e1c051048e) (w 0x22442594bc5885a 0x2f2621985e4978f 0x27b45e5c34b06f9 0x2f3e27189d0979b))) (q (q (w 0x1d1a5e8c11113a1 0x6c25e9c73d0ae6 0x284a5eac02d0a6a 0x18d424e4a138732) (w 0x1a4436a838c97af 0xae448781b08dab 0x2f6e2b885e097b3 0x14ea5eec46d091d)) (q (w 0x1d2a5efc5ad0352 0x147429d4be18b06 0x2f96230849c97c7 0x12424f9c24b13e5) (w 0x2dac5e04a139426 0x120e1c3848297cf 0x7542e88a231379 0x2fa602681dc9447)))) (q (q (q (w 0x325f5c32b1069 0xb7416d80b3009a 0x2fbe115837a97db 0x2fc60bf82710705) (w 0x23725f9c46b0911 0xd4c345868913e6 0x2fde1cb848897eb 0x12fc5094bf9897e)) (q (w 0x21ce25c88729427 0xae24d5c0611355 0x41c4e94bfb9426 0x2ffe11d81dc97fb) (w 0x2a12600c4510bf5 0xcb447e4a85830a 0x120e26d84829807 0x149a602c0e913e1))) (q (q (w 0x3a45544c078ad2 0x12f422885189553 0x217e175885e9813 0x302e14286370589) (w 0x21e2606c51d0c39 0xac2454c0f861a 0xa445b34c118912 0x47a609c2bd056e)) (q (w 0x305e0ba8c1581a6 0x123a60cc17d023d 0x3b41918c139826 0x307614286069837) (w 0x1442491c4e31245 0x30862288c1f897a 0x308e07583990921 0x145a612c1a30575))))) (q (q (q (q (w 0xef42ad4c2788ae 0x30ae32285cf1853 0x30b632285c30d09 0x205a617c30d0fd9) (w 0x13b45d74c318112 0x30ce3258b60975f 0x172461ac4f10d15 0x30e62c483e0986f)) (q (w 0x19d261dc2310359 0x192c4224c3d8656 0x30fe1958670908b 0x31060d182eb0579) (w 0x1232621c537091d 0xca43374c45872e 0xcf41624c478ca6 0x16dc6234c49820a))) (q (q (w 0x2e561428b94988f 0x12ca625c65310f5 0x2a8a626c4b10842 0x18f41a28aa3850a) (w 0x313e0c185168c7b 0x3146256804f0961 0x314e19f816f06d1 0x14ea62ac30d1005)) (q (w 0xe8c29e4c578b52 0x316e030812298b3 0x2dfe3428b7f0d11 0x48a62ec27b0bf1) (w 0x12ec4244c5f821a 0x10f42014c6188d6 0x3196043881698c7 0x319e304861318a1)))) (q (q (q (w 0x47a634c17306cd 0x111c2894c6b82be 0x31be1a2885298db 0x31c60c183230291) (w 0xcfc639c16706cd 0x17ea63bc30918eb 0x68c15c4c7984f2 0x288631b8a2098f7)) (q (w 0x17c263ec0c7111d 0x17c0924c7f8482 0x1242641c0d51903 0x11bc2454c85872e) (w 0x32262d48ab0990f 0x14f2645c2370b7d 0x13a44494c8d8a3a 0x323e1a083649127))) (q (q (w 0x134a648c6371729 0x1a2a649c4eb0cb2 0x324a64ac41d083e 0x184c3364c9788da) (w 0x103420784891933 0x32761a082c49937 0x314264fc2350b7d 0x9542f14ca188e2)) (q (w 0x328e04380aa8bc7 0x17e2652c3310551 0x18944164ca7887a 0x17ca654c285105b) (w 0x78c2d24cab8b9a 0x32be2e485f8995b 0x85a658c3cf0959 0x5bc1b34cb383a2))))))))) (q (q (q (q (q (q (q (q (w 0x2fce1cb8bf2996b 0x14e265bc4710961 0x30ee30b853d1876 0x126265cc4510805) (w 0x73c10b4cbb89c6 0x257612a895c997b 0xb6265fc64f05c5 0x186c16e4cc1869e)) (q (w 0x33160e782de9987 0x212a663c2830549 0xa3415c4bef97de 0xe2e278838a9993) (w 0x153a665c22f0359 0x15cc2a34ccd836e 0x334617382b6999f 0x334e17381a31991))) (q (q (w 0x2e0e20284411705 0x51a66ac819058d 0x9042ec4cd7810e 0x68c14782b499b3) (w 0x215e12f885699b7 0x33760e582630431 0x127a66fc64d05b5 0x19142ad4ce188c6)) (q (w 0x1a8632686a099c7 0x33962e186450ac5 0x1c82673c02d0359 0x147451a4ce98662) (w 0x88c4628ab099d7 0x33b626a86669563 0x33be23780e70189 0x102a449c4711125)))) (q (q (q (w 0x1f6a678c43b088e 0x2ed2679c5730b06 0x20641624bb586a6 0x33de0868cf58c86) (w 0x19b411a82f50445 0xaac14c4cf98ce2 0x57c60a42ab816e 0x191c2388ba299f7)) (q (w 0x33f6083849c9747 0x25da67fc4630c6a 0x279c2ba87db0782 0x14fa4bbc5671456) (w 0x16446754d018b72 0x340e30a89ac99d7 0xcde10e8221066d 0x44c163803d093d))) (q (q (w 0x295e0778a569a0b 0x47a432c11710c9 0x12ec5bc416182c2 0x341e1848a4896f3) (w 0x84a684c05f03f5 0x41c0904d0b847a 0x343e06a89c09a1b 0xc1c0e680bb0235)) (q (w 0x137c24e4d1185b6 0x26660ea89989a27 0x47a68ac1671491 0x188c4114d1782ce) (w 0x346e0b4811e9a33 0xae268ec51d16c5 0x4441634d1f8c36 0x348e0ae8aa49a43))))) (q (q (q (q (w 0x3112692c1a91239 0x24c2693c46b0976 0x34ae2e18d298c8a 0x2f22696c3090ce5) (w 0x14745b04d2f84b2 0x34c60cd821296c3 0xe92699c2411015 0x104c1d14d35800e)) (q (w 0x34e630984b69a6f 0x208a69dc4e10cf1 0x19143444d3d89aa 0x35062ba85489a7f) (w 0x263a596c1cb1659 0xc5466d498f88de 0x5c40924cdb85d6 0x24041a5899e9a87))) (q (q (w 0xf324cfcbcd13da 0x123a5e6c55d0846 0x2f3451a4d45872e 0x329e2e48ca6979b) (w 0x7446a3c3c50ac1 0x352e0ce821a9a93 0xb6a6a6c40f0a71 0x8dc2de4d4f8526)) (q (w 0x184c2474d51882e 0x35562e58a1e9aa7 0x146a6abc41d0a35 0x26626acc451097e) (w 0xeac30049998c9a 0x2b4e2b58ad29ab7 0xb1a420c51d1081 0xb41d14d5d8c6e)))) (q (q (q (w 0x16bc22585fa9abf 0x358e06388589ac3 0x2fca645c4171915 0x12fc4094bf38976) (w 0x29661738a589027 0x29f25b6c56b16d9 0x12f45d74a7d8c8a 0x21963278864975f)) (q (w 0x335a66ec59519b9 0x16545964cd78302 0x21062c88840965b 0x151a37bc4bf0ded) (w 0x194c52045698ad2 0x2cee2b58b3a9483 0x22824bbc58512ed 0xb944f148a18c56))) (q (q (w 0x225e317889693c7 0x2a82577c58115dd 0x191457c4aa18c92 0x17f62fe866695f3) (w 0x151a511c64d1445 0x18d46704d658c7e 0x34163218d0499c3 0x2fd26b3c62d0dd5)) (q (w 0x190c66a4bf58c92 0x35a631d867899ab 0x1fa5fdc90f17f5 0x117203ec07d000e) (w 0x3e203fc45f080a 0x158a07ac0f50012 0x1a5a07cc55f0c16 0x18e42b4445d8ade)))))) (q (q (q (q (q (w 0x157e2378b1e88bf 0x290a2b1c63b1a75 0xd5451145698c4a 0x15d42bf87ce9447) (w 0x1c3c2b587109487 0x35ae0cd8b44963f 0x19d45a886131885 0x3b41988d6d8ce2)) (q (w 0x17e42e6840a9adf 0xe94107820907e6 0xb420981b10b7a 0x122c24782b70446) (w 0x185432b86550462 0x21ec5a886750c26 0x2f4a104c0ed0662 0x35440a7420f9386))) (q (q (w 0x18941524bd38cea 0x35c60dd82c69aa3 0x19d26b9c65510f5 0x114c28d4d758826) (w 0x119c080849e9aef 0x130a6bcc63f075a 0x35ee28a851708a2 0x151a6bec6bf04b5)) (q (w 0x4340904d7f875a 0x194c324861c9b03 0x16c419786749b07 0x8d467c8a289b0b) (w 0x102c27588af0b96 0xe2c41a866d0b5e 0x12fc2884d878ca6 0xd40e04d8988a2)))) (q (q (q (w 0x3636080849c9b17 0x114425f81830a35 0x36462bf874e9b1f 0x123c6c9c3e90915) (w 0x11c425b4d9595ba 0xa241634d978c8e 0x43466a4d99821e 0x36761d2848e9b37)) (q (w 0x367e27284e30f81 0x298c3e9857d0f3d 0x18d431b876e94c7 0x58c0b686fc9b43) (w 0x19144be856482db 0x355e6ab851492fb 0x368e32384ef096d 0x12226d2c44b0a2d))) (q (q (w 0x73c4de4da78972 0xa346684da985d2 0x13402884ae99a3 0x192c1e089829b57) (w 0x36b62738d689307 0x102a6d7c6e3076d 0x19b26d8c44d0886 0x123a6d9ca3b0b6e)) (q (w 0x59c0914db58c2e 0x19f26dcc1071b6f 0x1aec0e146038c06 0x15ac3ba4dbb8d3a) (w 0xd0c65a4dbd8ee6 0x2d862c78b609b7f 0x370634e86bb0381 0x14740e785910ab9))))) (q (q (q (q (w 0xb7c0e382229b87 0x371630486150cae 0x946e3c1310299 0x1a8a6e4c0090052) (w 0x1ac2033c0670d22 0x1ac60cb86a38d3a 0x11cc32781150961 0x11442d485fa9b97)) (q (w 0x35566aa89309b9b 0x373e10c80210425 0x1c926e8c6150cd9 0x8d40a74dd381a6) (w 0x23e407c4dd5846e 0xa9400b86b09baf 0xa7c2954dd98546 0x3776083811e9bb7))) (q (q (w 0x88419a4ddf82ce 0xb9c47b4de1843a 0x37961e585609bc7 0xb6452381c71191) (w 0x37a61a9868e9bcf 0xfea662c64d1989 0x37ae1cc8491003e 0x269a52bc2e714ad)) (q (w 0x139c67e49a7836e 0x37be0db85649bdb 0xf326f8c64d1b85 0x16342ae4df3808a) (w 0x37de0328d809beb 0x2f42506c1bb1419 0x6ec1614df989be 0x4926fdc633050a)))) (q (q (q (w 0x37fe0308dfd82ca 0x38060dd81050581 0x48a701c1651549 0x36c0904e0582ca) (w 0x38260dd8d9a9c0f 0x2fa616d8be905b9 0x1a1a705c1850a35 0x1a7c6d74e0d8c8a)) (q (w 0xb8c1d589249b5f 0x482492c64d0aca 0x43449b4e0f820a 0x14ec67385389c23) (w 0x385623386069c27 0xd9270bc10f0939 0x13844274e198686 0xac05a800c9c37))) (q (q (w 0x22ae0b388aa9c3b 0x36e270fc38711d5 0x180c1614e2180ca 0x2b1656288268c07) (w 0x11ac6d34e23821a 0x38962358c109b4f 0x12c2713c16706d1 0x5e41b44e299122)) (q (w 0x38b625e83ce9c57 0xb02717c28d05b5 0xcf47134e31892e 0x38d61a188529c67) (w 0xb8a571c63915c5 0x153271bc33d01f6 0x4444034e398766 0x38f626f8cfe9c77))))))) (q (q (q (q (q (q (w 0x7fa71fc60f0569 0xcf45d64e4180ca 0x2b8c7188602975b 0x180e0dd83410c72) (w 0x23c231cc051079d 0x63c60348f189aa 0x38c634e86ba95c7 0x1522721c18d0541)) (q (w 0x1841f14e4583ca 0x392619e881e9c8f 0xe3a725c0290359 0x225a726c69f0db6) (w 0x3452727c0db070e 0x3340904e51861a 0xe242944e538202 0xecc56941918322))) (q (q (w 0x16435f4529837a 0x22aa12dc25b00ba 0x1941f246bf84aa 0x2b4e22985129157) (w 0xa9a72ac10d0ff9 0x18dc5514e579032 0x404085869e9cb3 0x1fd617387f49cb7)) (q (w 0x24da72ec385111d 0x397e0868037006a 0x145c28a84530985 0x398e19e83669cc3) (w 0x2522732c0c71bb9 0x136c23e494981d6 0x39a6013814e9ccf 0x21da735c4570bed)))) (q (q (q (w 0x20645104877870a 0x2f3a510c4e30222 0x6fc71c4bcf8222 0x12ae25585649c73) (w 0xfea467c387119d 0x6d410a4e6d8856 0x2ef607d8bbc9cdf 0x39c602b810b0241)) (q (w 0x39ce01b803d03f9 0xcc6704e75876e 0x6f60de83b303fa 0x39de34e828b0c0d) (w 0x36423186350c46 0x1f7a0dec1bd019a 0x39e639687dd1896 0x2cea34dc69b0c0d))) (q (q (w 0x39da722c6351c8a 0x79c2a44e7b88c6 0x6f46ef4e7d8a4e 0x1f8273fce450536) (w 0x39cc24f4e8184aa 0x127a739ce5b0d3e 0x39d424f4e83876e 0x1adc0e24e7588c6)) (q (w 0x47408581fd0d2a 0x18d473986e31cea 0x39ce06680d908c6 0x39cc73ac3870a49) (w 0x41c7414e738c46 0x118c31a869f0dc6 0x36e2741c0cd01b2 0x39da741ce8300ae))))) (q (q (q (q (w 0x1ba421c4e778216 0xe1c47583af0d3e 0x33406c8e8315de 0x10e673982530bba) (w 0x118c31a86231ced 0x10e47408e7295df 0x6f221ccddf1cfe 0x1946d741bd9c8a)) (q (w 0x2bbc24f812300ae 0x6f40be84630c6a 0x33406c829b0872 0x25843a741bd9bbe) (w 0x36e2577c8350873 0x6f43a44e45806e 0x36640f38526837b 0xe2472f845d1b5e))) (q (q (w 0x188c2408d81070e 0xe2631a8463104e 0x33406c8e751b5d 0xb041b081fc9b33) (w 0x366456581b900ae 0x209c311838908ba 0x6f43a4810d08c6 0x6f61928ce88373)) (q (w 0x3ca0e2c1c503f5 0xd8659f8b450052 0x18d473d8e7d1ca5 0x188c0c885290536) (w 0x1ddc0c68b448323 0x14a6311878b0a4e 0x1f94674c33d10a5 0x340ec89bd19be)))) (q (q (q (w 0xc8c15e80e901c6 0xa3417289c10e5e 0x1ddc3f187d9031a 0x14a43c586230a4e) (w 0x127c01e81fa8a53 0x712729c10b00ae 0x1a5424f86b7023a 0x3642318e531b32)) (q (w 0x6e43c54d99819a 0xaec30a887a9ce7 0x39de59f81bd0e3e 0x198a5accb590ef5) (w 0x63473b8b59169e 0x14a406a8d99018e 0x64473986230c6a 0xc8c48c41918372))) (q (q (w 0x1e2c3978607031a 0xe2406380d50a4e 0x118c31a86230322 0xc9454e41918372) (w 0x60c6bd8bd28373 0x6460c887488713 0x14a63eb8ca50fd1 0x16645a7c5df0fc1)) (q (w 0x114c37383fd086a 0x1e743e387130d96 0x17c27f838d0fa2 0xeac02a806500b6) (w 0x41c24f8121023e 0x188c23f8481070a 0x33fc0c884630c6a 0x1b2e0cc8e52886b)))))) (q (q (q (q (q (w 0x12359c6b30d3e 0x1b2e34d86af0d96 0x2edc19886530e69 0x188c3654b598552) (w 0x118c14d80d9019a 0x38046d74ca58c6a 0x36e419f8acb00ca 0x127c652878b02ce)) (q (w 0x10d406c80cd020e 0x329631a84630322 0x14a63f585290e69 0x2cae6828b2b1ca5) (w 0xc8c5958aa71b5d 0x1b2e14d872f0d96 0x127a595cb490ef5 0x118c31a86230d96))) (q (q (w 0x57428987c68d97 0x130c0918b498856 0x1b2c1ea80651156 0x31c249847908f6) (w 0x1b2e06680d901aa 0xe326bdc19903f5 0x18d414d86b30db6 0x1ace311846308fa)) (q (w 0x48c0ae85150f8d 0x1acc1ea80650986 0x137c24984790d96 0x329427180d9019a) (w 0x64467f8435020e 0x541ec86d48323 0x6460c88748886b 0xb7c32686490fbd)))) (q (q (q (w 0x1b2e18582a08d67 0x181a652cddf0ea5 0x48421a8d99850e 0x2d240924e53893e) (w 0xf540328afd0986 0x124c08084970daa 0x1d847298e7109be 0x118c2408e7108f2)) (q (w 0x2d246b387609693 0x33fc0c886350c46 0xa2e34e828a9693 0x102a1c4c32b0711) (w 0x16d432a84c30876 0xcac33885170a2a 0x1d82729c183187a 0x6445a48e7381b6))) (q (q (w 0x2d260a981208323 0x64406c805b1672 0x138c67f419199fe 0x377c39d41918322) (w 0x6460c887489cef 0x39ee2c9845107f1 0x39f62d485990bf5 0x158273fc3250705)) (q (w 0xd341114e8183b2 0x3a1616e8e838692 0x2b3a549ca9316a1 0x164c6724acf8022) (w 0x3a2629287d09d0f 0x15920e2c6b70389 0x14746714e8b8b8e 0xb8a746c58d0b86))))) (q (q (q (q (w 0xcac3b44e8f8c92 0x16642a04e918e3e 0xd3c1794e938b52 0x1d6c41e87ca9d2b) (w 0x2d5c3b04e978f9a 0x1d9441b876296af 0x1df274cc7670eba 0x3a6e3f58767167e)) (q (w 0x16dc32483531531 0x194c5db866d0ef2 0xc247218a2c9d3b 0x102a74fc5a90552) (w 0x367c3e64ea18caa 0x960128cca9d47 0xd3c54c4ccb8a7e 0x170c7064ea58c92))) (q (q (w 0x14742e18df49d4f 0xd3c3444df58c8a 0x2a843f24ea98c92 0x1d4a755c7770fc2) (w 0x3ab63b387511d4a 0x1f82757c6110a71 0x17444574eb19bea 0x3ad645a8eb38c8a)) (q (w 0x2ad275bc58d0a71 0x3ad43c4410f821e 0x1f6255ac83d106a 0x3ac63e887e51d62) (w 0xd9a75ac5b70359 0x37d275cc139026a 0x147475b4ebb836e 0x3af60f181909d6f)))) (q (q (q (w 0x19241a789ad17d1 0x135468c49ad851a 0x3afe12883789a33 0x19a654789950cd1) (w 0x1de24cace970f09 0xfe274bc703184e 0x60c42f4ec18b2e 0xa146824ec38646)) (q (w 0x3b16190834a9a0b 0x2f2a763c3810706 0x3b1c12f826b1202 0xe0c135834a9d8f) (w 0x16b429d4ec986fa 0x1502765c59b033e 0x3b362cd819f0b5a 0x28a2767c4931b3d))) (q (q (w 0x215a768c64906a6 0xaf415b86e1051e 0x2dac43446e1864a 0xd2c42b838090d3) (w 0x21a6192886896d7 0x39fc769c25f1101 0xd2442b4e7f864a 0x2a0a76ac38306fa)) (q (w 0x3b5418c8a1f10ae 0x27d64fa8cd09507 0x3b5e307828f06ad 0x3442525c6491495) (w 0x19246f382230526 0x64617381909a23 0x1d6a646c5911919 0x16a42a04ed981b6)))))))) (q (q (q (q (q (q (q (w 0xebc24f4edb8b36 0x3b7e06d87629dbb 0x3b72770c0db0eb9 0x167c6004edd8226) (w 0x3b960c18ec69dc7 0x4346354ee785d6 0x9ec2cf82189dd3 0x3bb60d18c8c9dd7)) (q (w 0x3382777c0c71bbd 0xd4c5d04ef181f6 0xc5c1938b6a9743 0x231441a43179d92) (w 0x3b26174831696d7 0x88a779c15d1bb9 0x33ea77ac26304de 0x41c6354ef7820e))) (q (q (w 0x3bee649840a9df3 0x1d3439c8ea50e75 0x37660678dd89dfb 0x3b5277fc1a31bc5) (w 0x3c0617481830656 0x377a781cef90e69 0x9ac6884f0581b6 0x34461a7837b04be)) (q (w 0x49428280551cd9 0x24c421284f69cdb 0xd4c6f34f079532 0x3c262e585f69bcf) (w 0x100c027859707a5 0x1436278850d07f6 0x2182785c5b50815 0x167c2fc4f0d84a2)))) (q (q (q (w 0x9441084f0f88a2 0x194c5db87c89e23 0x3c567598b6a9e27 0x3c5e1a7826b0701) (w 0x20d42b081cb1189 0x3c6632285910a3a 0x16542e1826f0be5 0x3c76226840a9e37)) (q (w 0x1cd278fcd0f0e69 0x3c8606380d51112 0x28d2791c28d1989 0x3c966628a358c32) (w 0x73c66f4f278b2e 0x274e08889d29e53 0x26be19289af10e1 0x842795c3070445))) (q (q (w 0x215c10d4f2d80aa 0x3cbe0d18cdb0b3a 0x84410c859b0369 0x33406c869e9e63) (w 0x1f54444872a9e67 0x3cde48182ba9e6b 0x3ce645a823d0421 0x193467589971b85)) (q (w 0x3cee2f480f89b87 0x3c9279ec4410a2d 0x16a47574f258b2a 0x84a757cbb70b36) (w 0x3c9a79fcdcf036a 0x3c943c44887910e 0x394c1c44f278f1a 0x394e75f85e08713))))) (q (q (q (q (w 0xecc3e88ceb0fb1 0x3afe24f85270756 0x1f627a0c4e70cf1 0x6dc0e78f438a92) (w 0x33ac73a87d09e8b 0x18d43118d7f0fb2 0xeda7a3cebd0e92 0x1ae436f81c10a92)) (q (w 0x1a6c0588dde8d73 0x127c1d58f470d72 0x26f416f878b01f6 0x188c23186071e8a) (w 0x192475e87490c6a 0x6441468dad0fca 0x3afa058c7610eee 0x1abc16f819501f6))) (q (q (w 0xc000869b1e8a 0x18d431184630162 0x1f943248ebd0e92 0x1ddc0c8828d1b5a) (w 0x3d1416f40018ec2 0x1d2431a89d101f6 0x3bb43e840039d7a 0x18d46bf87d9070e)) (q (w 0x2c61c28ebd0e92 0x12043e880c718f5 0x2cc436a41918a4a 0x377c06380190572) (w 0x64405880010512 0x3af43a486070506 0x1d8431a862308c6 0x127c01e892e8163)))) (q (q (q (w 0x118c00080b10226 0x3b943e340018c6a 0x198c26d84d50e5e 0x188c000878b16ae) (w 0x1f943b08ebd0e92 0x30943e840019b5a 0x377c063847b0a4a 0x1e2c33286630612)) (q (w 0x3af43a4876105d6 0x18d400086070506 0x1f42058c62308c6 0x6460c681a30a4e) (w 0x35415d83310e5d 0x2c43f18ddf018e 0x181c14182eb0f16 0x40c884630c6a))) (q (q (w 0x188c75e87490ec2 0x1f8419e8e528003 0x60c3f288d10cf6 0x13543c587c7137a) (w 0x198c3978309061a 0x2058c0dd0cca 0x3be4397448181b6 0x377c3c5869b9e02)) (q (w 0x1f8c24084e30f8e 0x3af43a48f450162 0x181c14182850eee 0x118c31186350002) (w 0xc32487e48163 0x1ddc14180b10cf2 0x118c31a8607050a 0x1e2a001c0010c46)))))) (q (q (q (q (q (w 0xc17480b19e0a 0x118c30382850eee 0x3af43a486350c46 0x97c4c640018002) (w 0xff2001ced51342 0x322c0174481870a 0x8441138352805f 0x1cd2357c64905b6)) (q (w 0x135439446b981aa 0x35439446df89b6 0x111c1ca83fa93a3 0x30967188d8a9663) (w 0xd4a63dc2b31e71 0x37cc10c4e318336 0x3af61e983fc9ca7 0x3baa48ec19f1239))) (q (q (w 0x171c2ae4ebf80ea 0x209c5c985069dab 0x862283c10d02fa 0x145a5c9c2630392) (w 0x17342fb4ee5881e 0x1ff627087fc9dd7 0x3ce62d4859b0a75 0x32ca7a3c5b70445)) (q (w 0x101c27c4cb38b2e 0x3d2e0bf83789e93 0x14f47a6cd370a75 0xc7419283569e9f) (w 0xd5e15c860f057a 0x34da7a8c03d1b5d 0x34de29e853b0056 0x3d4e305860f0572)))) (q (q (q (w 0x2cb2659c06d1965 0x88a1f7ccdd07de 0xadc15e828f0336 0x3d5e1d588269eab) (w 0x6d2522ca450019 0xd46dd4f59800e 0x3d760d283a29eb7 0xa7afc17918b5)) (q (w 0x98c4ed40038306 0xe4c2a04f618b96 0x275c69b4f638b56 0x172c4744c419882) (w 0x1c027b2c98d064e 0x145c613842b1c8e 0x3d9e02a8db89c8f 0x202c2118ef51ca5))) (q (q (w 0x73c6628f250526 0x117e1d6845e998b 0x16740d2839b0a81 0x6941cd802f1ca7) (w 0x3c9600d8896805f 0xb1a7b4c60b0a79 0x3dae231849f1ea2 0xb1a7b6c9930019)) (q (w 0xba46604f6f836e 0x3dc6225851a9983 0xa7b9c4490bf5 0x59c3f9400385d2) (w 0x3dde2d685fa9eeb 0xb6218bc183062d 0x73c6f88dc30496 0x3dee0cb82a69ef3))))) (q (q (q (q (w 0x98613682610445 0xf7a136c3ab1cd9 0x165c65e43df8856 0x2edc3088f38997b) (w 0x3df6225840a9cdb 0x4c1504f7f8882 0x235619e88d49f03 0x9e42d88e8306f5)) (q (w 0x194c6884f8385d2 0xe146464d1185d2 0xecc6b24f85831a 0x3e2646286709f0f) (w 0x22027c5c65710ad 0x311c1a54f8d847a 0x2a627c8c6891f1f 0x3e4e3298687084a))) (q (q (w 0x346a476c17b11d9 0x5ec6404f95820e 0x3e6618482a09f2f 0x175a31fc63f1afd) (w 0x18bc60e4f9b848e 0x3e762e280f8983b 0xd2a1d4c3a907f9 0x21fc6954f9f8b62)) (q (w 0x3e860ae880c90ff 0x207c184833d06fa 0x36c3178285054a 0x3e9611681ac9f47) (w 0x3e9e6958f9f1095 0x339c1d183291ae9 0x163429c853b005a 0x14f2016c51d0b52)))) (q (q (q (w 0x17ca673c5391d6a 0x28442e18d2b1f3e 0xe6c0d5853c9d6b 0x3ea66ba83a29f3f) (w 0x10f42fd4fab8356 0x19545a583930816 0xb437d4fad8a72 0x171c44a4faf8e7a)) (q (w 0x1c6c2bf8a1f0e56 0x1f0a44ac32b0ace 0x16a47d8c7430afe 0x159c2fc85f308a2) (w 0x279e4f38bbe9f67 0x1cc25dfca2b0e79 0x14f27dac71b0b0a 0x337a7dbc3851c86))) (q (q (w 0x215c10c4fb98526 0x32243088fac9f77 0x1f5a7d6c5a91392 0x3eb475a8d919b22) (w 0x1fa27d7c5671f5e 0x20d47dec74f0b0a 0x1f5a7d7cfaf1f7f 0x171c2bf85f30b52)) (q (w 0x2d2c75a8a1f0e9e 0x34a27e0c3190ace 0x3e3c50f8d298ba2 0x3ebc7e089e71f7a) (w 0x1f242bc87c29f5f 0x3f0e2e8855c9f83 0xc6450f8b4b10d9 0x16143ed85a91392))))))) (q (q (q (q (q (q (w 0x21b632985671486 0x3f163b185850e6d 0x247442b88f90425 0x3f1e28e8cdb0346) (w 0x1d3c7d6857f0fad 0x3f262b38eb50f46 0x21b63ef886d0e8d 0x3eaa7e5cbcf0ef9)) (q (w 0xb429d8539064a 0x1d2c3a2851d0b52 0x14e2016c567041e 0x3ce42d481a51f52) (w 0x3ad45308fa98a3a 0x16143ed4fab8ace 0x6946464fcd8e8e 0x3eb43a24fcf8736))) (q (q (w 0x1d0a7e8c73d0e96 0x373639e87451b9a 0x337a7e9c5931d69 0xa340e78d6b1d06) (w 0xd2c6944fd585d6 0x3eb27ebca1f0652 0x35ac7414fad8b32 0x39f62288e7c9fb3)) (q (w 0x2af65418abd1115 0x1dac3bc8fad0ee5 0x19147c78a989fb7 0x21b47e487e90fa6) (w 0x78c67f84df17fa 0x42ba85850afe 0x1cb45a588949fbb 0x225619583190e62)))) (q (q (q (w 0x3ece5a585c71f65 0x3be27d7cfaf10d9 0x2254195832511ca 0x16142ba8fdd0002) (w 0x1e244ac00103c6 0x3b4c1bf4fdd8082 0xbac06389ae9da7 0x3f860ae811e9fbf)) (q (w 0x3f447e4856b10d9 0x3ad43b3486d8ace 0x3f4c3ba4fc98ebe 0x1e8a7e9c77d0ed6) (w 0x2c327f1c7d71f5a 0x65c4234b0d82ba 0x3f9e41a877c9fcb 0x159c52e8fc70fbd))) (q (q (w 0x148c4474fc785d6 0x1d82291c00110b2 0x18d42318c1d983a 0x3a941778fa29fd3) (w 0x19843a787371dfa 0x2ff467f84df112a 0x3f4c174837a9dfb 0x344452f4fa384f2)) (q (w 0x30047514feb8fd2 0x3f4c6888f830f46 0x15e47f48feb04f2 0x159c24985210ad6) (w 0x3bf45fe8cff0002 0x63443b8c8c9d47 0x1d9c52e87df108e 0x21de41a86230002))))) (q (q (q (q (w 0x1f7c1bd825f1b85 0x3f9c68882e914ba 0x3f8c3f44fa39f46 0x1f5a7edcfdb1a22) (w 0x34441a687df1b86 0x17742b88fe71f46 0x124c7518fe91fb6 0x3a8e77e8bfd0002)) (q (w 0x15e4290886d13cd 0x88c32b887090db 0x1144787889b0b8e 0x1e8c3ef8ecf0f9a) (w 0x3b3e175827910d2 0x159c767883d0fd1 0x15ac2bc886d0002 0x34fc7e6486d8002))) (q (q (w 0x194c2ee85711f1e 0x159c3a78fd10e8a 0xbac4348fe29d9f 0x1fa42b88fc69dfb) (w 0x21b47678efd107a 0x2ff475184df0002 0x3eca436c89519fe 0x1c6c4f38747119a)) (q (w 0x15ac290873d0e6e 0x3a8e2e38f0e99ff 0x3b3e3aa875f0eb6 0x29943b88ea30ee9) (w 0xba40e38f3e9d47 0x2f447ca8ea29dfb 0x159c2908efd0ad6 0x395452f4f3f8002)))) (q (q (q (w 0x148477e86351e7e 0x3b3a72ac0010ace 0x15ac2908ea30a46 0x297a767c4e10002) (w 0x395476787630a46 0x15e467f88571dfa 0x42b384630a42 0x2d2c6e64cff91ca)) (q (w 0x223c28e8fb69b9b 0x37343a585710e8e 0x1cdc3a2871b119a 0x2336000856708c6) (w 0x3aba6e6cefd0ee5 0x239472ac88f070a 0x42b38bd11b9a 0x3cfe401875c9d9f))) (q (q (w 0x3232767c4e71d9d 0x1fc444783851c86 0x3a0c55e4fa38002 0x3e8c3a84abd85d2) (w 0x159c5e88dcd157a 0x215c76784e70002 0xc2450f8cff119a 0xcac47283190652)) (q (w 0x296a466c895064a 0x15ac29085671f92 0x200c7e98a5e99ff 0x3ebc42b8efd19fe) (w 0x159c23c85210ad6 0x3d843b14cff8002 0x1a4c3af875b0ae2 0x1d543b3871d1fae)))))) (q (q (q (q (q (w 0x118c79f88030e6e 0x287c67f86230002 0xc64192832b11ca 0x1d2a767c3090652) (w 0x1ce42b88bb50b96 0x1f3279fc74f1f5e 0x1e8c39a8e7d0d26 0x188c2d485f30b96)) (q (w 0x3f5c3f8469391ca 0x37343498abd0efa 0x33fc7678f3f10ae 0x159c2318479143e) (w 0xca418488950002 0xc9419588e50632 0x1f82349c86d119a 0x15c43e7486d8b0a))) (q (q (w 0x171c50f48958fa6 0x9e4466cfa90be6 0x29e43b1875f1062 0x2332418c5670cc2) (w 0x9e43b987750b52 0x331472a87ce919b 0x2a0c0ae811f01f6 0x124c23c88cd05d2)) (q (w 0x2af2662c0010ace 0x1de428e8dc3123a 0x19dc6628cf314c6 0x159c2c4802d0ae6) (w 0xf5400085830afa 0x20c406d8fe908f2 0x160c2be8573005a 0xf5423c80010b12)))) (q (q (q (w 0x68c6204cc58d26 0x3f7c4064c4185d6 0x217c7ea815d0ee6 0xb462087d30f9e) (w 0x162419283d508f2 0x15cc2b3857d0b06 0x33163498cc50002 0x21dc7d588350fbd)) (q (w 0xb42b9883101b6 0x42c1857d0b12 0x11e434983d5198a 0x233468887de90ef) (w 0x1fa267fc5671f56 0x21dc67f8fe71a22 0x15f401685730926 0xf542c18589198a))) (q (q (w 0x21de23c80010d26 0x200c55e88cd0ef1 0x21dc1848329143e 0x15cc2b3883101b6) (w 0x160c2c4857d005a 0x11e4000869307aa 0x1f5c43487d29063 0x20c419282eb1882)) (q (w 0x160c2be8567005a 0xf5466280010b12 0x102a016c4790d26 0x3e1442c46938b8a) (w 0x36c2914831911e 0x21de1de8f9c8a47 0x3c6a016c02d0f15 0x23e47e148cd8b62))))) (q (q (q (q (w 0x22f255ec6450446 0x310620588bd8726 0x88c47c85d30ab9 0x182432a86570816) (w 0x184448e8dc4998b 0x344677882e299ff 0x195c0ab887d0ce9 0x30a26e6c6710c22)) (q (w 0x8ec2f94c298b8a 0x3b3e2e58bb49cab 0x149a778c8c50666 0x91c72a4f1b8ade) (w 0x3cfe0b987289cab 0x3e1670982250a75 0x88a7cec6550ce5 0x3e8e308865702ae))) (q (q (w 0x2ed25f1c58d17c5 0x175c4984fa98ba2 0x3d1e32b8f469f57 0x384a7d7c5b50cd9) (w 0x48a7d9c66d0c22 0x103c51d405780ae 0x19c47a386749f6f 0x3e4c7d54f47918a)) (q (w 0x3f0e17a83349f57 0x36ce32988351b66 0x14fa7dbcfb70cd9 0x17444cc4fc7845a) (w 0x3f4626681309f93 0x30e06184cf08ed 0x133e14986a1060e 0x365a4c1c4bd1305)))) (q (q (q (w 0xa3452b4d9789e6 0x2d863258b6094af 0x3c8a712c4b91c49 0x16647b14f2385ce) (w 0x21de2c988769ec7 0x2a6a087c643021d 0x60c7644fd38b0a 0x1b8617586e09d93)) (q (w 0x55a434c2eb10d1 0x164c61441578c9a 0x37a63248de89853 0x38a25bbc64b16ed) (w 0xbac7974e298c9e 0x14ae313852a9e5f 0x39fa313c2eb1d8d 0x60c4684e7f85d6))) (q (q (w 0x3b1e1748f1691a3 0xba76ec6431db9 0xba4541402f80e6 0x388e3218e229507) (w 0x3b5a71cc6431c71 0xb944d64ed7851a 0x27d617389f4935b 0x231a78bc1051ee9)) (q (w 0x190c72f456f8ade 0x31ee1578c7a918f 0x19a2662c6111989 0x2e4c2de46698c42) (w 0x104c1d283f707ea 0x6c414782230916 0x14dc60980070462 0x1854339861b091e)))))))))) (q (q (q (q (q (q (w 0xcc407682bd056e 0x8266b782089727 0x10d2609c56d0c7d 0x18ec3fe4435806e) (w 0x1ff61958f648c77 0x3daa334c5790cd1 0x114c2004d6f8c86 0x1a8e35181949cbf)) (q (w 0x19c433a865710f9 0x17e27b2c8c510fb 0x3a827b5c43d0b9a 0x4927bac6711106) (w 0xb8a7edc17900c2 0x19ca7efc6090c2a 0x1545c74fe38c22 0x88c3088d24971f))) (q (q (w 0x90445a8c891392 0x3ea445a4c898be2 0x39f27f4c835107e 0x43431d4c899912) (w 0x3fae02a83fc8c77 0xc744c84fed8246 0x15945d38de89323 0x7542e8858f05c6)) (q (w 0x147426782231f92 0x37d27f7c3530c92 0x8c43464ff18486 0x35cc33a8b510cae) (w 0x33e411e85f88d1b 0xcc4346887a9fe7 0x209c7a882c08d1b 0x43c23180d9021a)))) (q (q (q (w 0x3fd6275840a9ea3 0x2432790cf210ef9 0x243606387791112 0x8627fbc0d50e59) (w 0xc7445a8ef5038e 0x22d47aa4ff999a2 0x3ff61498fee9ff7 0xab47ffcf9d0815)) (q (w 0x14745f18c29117a 0x1f7c3eb864d0b52 0x1d3c3d185750afe 0xbcc17880010ace) (w 0x1cf2800c02d06b6 0x258401650038df6 0x1d142b58746a00b 0x15d43e250079486))) (q (q (w 0x5f413650098e86 0x19ca136c4e11176 0x2f8c69282ad1f46 0x402e2d4864d0a3a) (w 0xd4c6958837200d 0x4014800500d8d8e 0xbcc1788001201a 0x1d2a800c02d06b6)) (q (w 0x3fba806c5710aea 0x3ef43298fc9116a 0x3f3428e8d25051a 0x3fbe2b389e7201a) (w 0x403e3a185850f91 0x124c8008fef1a76 0xbcc000863508f2 0x4006016835b05e2))))) (q (q (q (q (w 0x83c3a2900b0e95 0xf542c1857d0b12 0xbcc00085672002 0x4006016835b05e2) (w 0x404636383531a55 0x17e41d5823d1a21 0x159c0ea85c701f2 0x1d12688c64d0002)) (q (w 0x404e37d90030afa 0x373445a8d1108a2 0xa342b390070c9a 0x15d43ef4d118002) (w 0x11446444dcd8e9e 0x34442d4900b041e 0xbc417980010ace 0x3226800802d06b6))) (q (q (w 0x2efe5158be1177d 0xbc464489611fdd 0xd6c23c849305e6 0x1d125f0c001005a) (w 0x3ffa644c57d0b12 0x16243d18c29117a 0x159c709822d0e9e 0x16a45f1851d0002)) (q (w 0x14746148c409a23 0x4006614840a9883 0x402e1f3840d0745 0x3ffa7fecffd0445) (w 0x194c4628ffd0b6e 0x36cc54c4ffd9f92 0x253c807840b09d6 0x124c6158ffd1f6a)))) (q (q (q (w 0x22f4016835b08f2 0x279c2b38bbf0a3a 0x3f148068fcd0c9a 0x27f4671494f8002) (w 0x21b43a449fd89be 0x1ce42c2877890db 0x15840db892e9b67 0x42b38ce10756)) (q (w 0x3ef4497c6450222 0x279c8068fcd0a3a 0x33e27fecdb3005a 0x12641d58e870486) (w 0x3224801863508c6 0x194c61684df1a56 0x3642644c001200e 0xb40008c8912c2))) (q (q (w 0x3e145278d109913 0x14742d480010ace 0x3e8c4e44a4f9912 0x55c3268d25116a) (w 0x18244e44d118a3a 0x2f8c7098a4f045a 0x159c64485a90a3a 0x182476a4a4f8002)) (q (w 0x22d472a8bb71fff 0x400e2d4851d0552 0x293a807c5890f2d 0x322400085672006) (w 0x293c41b8dcc949f 0x403a527cc890002 0x182432a87431882 0x2f8c11689c90ac6)))))) (q (q (q (q (q (w 0x42b38c890b52 0x21546205015949e 0x3ae439483311f3a 0x2f842b187710682) (w 0x223c063862308fa 0x34445278539070a 0x16a428e90151c26 0x42b3802d1912)) (q (w 0x403c3a1485588c6 0x293c00088550ac6 0x182c30c82dc90ab 0x215469d900897c3) (w 0x215631a8a4f0002 0x14745f1822d1c25 0x39f41288e18845b 0x16a42b3822d041e))) (q (q (w 0x31fc73e4c418612 0x400c45a820f08a2 0x215452782a91882 0xb42b38c890b52) (w 0x1bc46d948558002 0x40168fc5129e 0x25847de494f90aa 0x2154000802d129e)) (q (w 0x253c7f78ffc929f 0x442a849308f2 0xd4a42ac02d12c2 0x2af2466cd2b119a) (w 0x30b24a7cef511ae 0x1f9432985c313fa 0x18d4000856708c6 0xeac5968cf893fb)))) (q (q (q (w 0x34ac61684df0932 0x27f430586110fca 0x126631a885508c6 0x1f7a4fec3ab19c1) (w 0x1d7a527c7d70ad6 0x1f62620c75d0ad6 0x32260008c7f8ad6 0x1f0c688c4e319f9)) (q (w 0x126431a84631912 0x214642887c49913 0x42b585230ee9 0x28a426f8cfc8a47) (w 0x33f6228889b06a6 0x118c2be856b0f36 0x215400085670c6a 0x33f43cc4e198c92))) (q (q (w 0x192470c87cf0ae6 0x21542b3863508c6 0x1dca67ec001149e 0x310467e85230de2) (w 0x322401680010932 0x18644ff82e28933 0x12741d580fb0ac2 0x148e270864d1176)) (q (w 0x3f2a24cd0050931 0x20dc3f249ff906e 0x1cb224cd0050932 0x102a67ec7df1de2) (w 0x2e245da84250992 0x293c6c186c71542 0x231c6d74aa18a3e 0x5f408688270246))))) (q (q (w 0x386623180cd01b2 0xdc70c856b0da9 0x43441385070246 0x6400080cd02fa) (w 0x188c231847f08fa 0x18d423185228a0f 0x21540e780010ace 0x1b560bc811e8a47)) (w 0x15f43cb8ebf0e1a 0x322400085230f86 0x3ec0e782e7005a 0x148e24c88551e46)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,1013416031312748701),(2,220453289377796),(14,515044718053547161499015979150),(18,98967322140813),(22,139094060081216),(23,76171182104311845520310405),(29,531481937546764295),(43,22542136033287),(51,21762140573662811898560516),(62,109962438246537),(63,1080987069898621072),(64,1026920227353051177),(71,571992890830938144),(74,4422080338314117699579800034803847),(78,9408924967160811806901),(88,105558955434037),(97,117661972979867),(98,7748447747163028619411),(104,17594132267013),(110,562996688168853533),(112,25389360799403214108672004),(122,116560313417877),(124,1071984270166769830),(126,216055578411012),(129,1024092),(135,47832917008403),(148,1126021967331434643),(157,900783704128659541),(171,8892375605650314944687),(176,35736074240020),(182,85771571437601),(200,815244452360519784),(220,9335079428127295185064),(222,1139514621720789020),(226,970576426634427123838486642694),(252,64874877435942),(260,139102516584605),(263,126457260343401),(278,596758434119240263244606505128),(301,33852616394542751668109321),(302,968374535333134468),(304,102266461036689),(310,4381498185526604605451665626636308),(312,106115355779217),(320,8855301951524280041616),(325,1992482575180009357316),(336,32988905898004),(340,139104396026044),(341,837771247731761301),(352,34088551759894),(356,531454996156563478),(364,855785096552431766),(368,1148540514956067020),(385,100067639189659),(386,1108009767241474203),(393,563003286044188704),(395,9408852893623251181725),(411,1135012671898681519),(413,1135011022027219100),(421,140200686117036),(425,140200551833772),(427,631425892784817696620036784276),(428,628947895979257966596365402260),(432,76472380379407893694480530),(439,9408978994412817670304),(452,626465670147073997598518124692),(453,9408979023553701355727),(468,4706083592785844875715963922743428),(476,968391031027835037),(495,941309501624598596),(503,609139345632412030344365465769),(538,450399000030494729),(540,1144006670167842856),(558,56631627276329),(559,4685981958111746515017),(562,16912384092),(564,1769961938194423826),(576,8560226109437932273733),(577,563005484463366173),(588,1139543208956190805),(589,51682885550102),(592,108313439240333),(597,609138438938087863865838977175),(599,999917878962077846),(602,1013428127551529110),(615,5071174397523272421231499501068471),(619,52231030439956),(643,3579082729299831693367),(646,347125403320250879887809131271706008281224),(657,5132046386646686977500530032156692),(660,76773467834405365738143772),(661,563007134804508708),(677,74357129229057801099329671),(687,118761551470739),(689,8523620439),(692,32989040254996),(695,3800484171886811750438),(753,508963937866752041),(766,68725651431484),(768,6510272582),(769,38387232159450402621153321),(787,1148524019999645856),(796,1035941177416278183),(797,572010484829167671),(798,8523276341),(799,57181517570121),(820,55617266090229096805867612),(837,140203706269886),(838,9335079421529151479956),(840,213856219611140),(841,1085498917339742412),(842,216055242866692),(843,57181517307945),(844,68725181480989),(845,76472859994753809336950804),(846,222652312633348),(847,224851335888900),(848,9224412492627606724791),(849,1918641547993061310468),(850,743151115872550920),(852,7121289989799294664879),(855,5172482445883365844188034225176712),(856,3689528979069178265604),(857,55617340012335922936791142),(858,3186983),(860,1144000075715485717),(862,3350823),(863,69826572197929),(864,1040453574143418569),(865,1769944343860633618),(866,1801487135586017298),(867,1148557009375109293),(868,118211795386440),(869,292763115253374996),(870,77077913371525862804349097),(873,9335137989218249908424),(874,35735604461585),(875,3219781),(876,3252551),(879,1008892086827327573),(880,9408978994412616229012),(882,57181383336009),(885,522474738158051369),(886,77078356138425126672310420),(888,47833118335029),(890,140202833862860),(891,1013427027636813958),(892,1134992872366907445),(893,125357748199465),(1014,35738154885149),(1015,463922444504809545),(1016,1080990366620786742),(1017,46732801212438),(1018,9076653868811761819798),(1019,6936804533563372576901),(1020,69826907979831),(1021,8523595831),(1022,631422266376491898638158921885),(1023,69825297276990),(1024,69823140833611887920095368),(1025,46733271162933),(1026,9408812373322977894601),(1027,463922444504735766),(1028,8523620407),(1029,1071984270166614182),(1030,47832447057940),(1031,594282855571058041966338416809),(1032,140203706269907),(1033,8892362091552025682056),(1034,102265387180181),(1035,8043501078399339872396),(1036,51682885394454),(1037,1139540462594072724),(1038,531458844581601302),(1039,47832917008437),(1040,17114833132),(1041,522468140149022740),(1042,9408852906269715611798),(1043,47834259308599),(1044,47834460635191),(1045,7969952822025367494789),(1046,32988906012701),(1047,1035932930072174726),(1048,571997515388409981337992601620),(1049,8744711522236567945300),(1050,17114833084),(1051,140204713058533),(1052,7084117246034754437184),(1053,6198673530496695959592),(1054,140204712665269),(1055,140204712566957),(1056,8523427204579471057065),(1057,74357498236005668642955430),(1058,8523368657784919367830),(1059,46732935602212),(1060,972894631594926281),(1061,140204713017532),(1062,9408852905719019782279),(1063,69825297129527),(1064,1035953273654026336),(1065,1040446),(1066,139099495915605),(1067,106115355779241),(1068,30240126828564),(1069,30240126607365),(1070,972894631259349140),(1071,8892199941622327484576),(1072,105007722922016),(1073,8523595838),(1074,7932928714643804070023),(1075,959370087072440467),(1076,9408979020801700700329),(1077,968384434159108228),(1078,16107503721),(1079,9076626847213796114495),(1080,139104999710901),(1081,123709488275604),(1082,9408695262688423854230),(1083,1085494517682479270),(1084,8389099573),(1085,139104999612573),(1086,139104395690158),(1087,9408979020804653899959),(1088,139100838830254),(1089,139104395829436),(1090,7969952819276588228755),(1091,69822882502625414171771012),(1092,9334881264245931221140),(1093,7010591510958125162646),(1094,7859195784293474664596),(1095,47834460618772),(1096,950360688727212182),(1097,1139534415481462938),(1098,1080990369707794532),(1099,382843355748802580),(1100,8523301086745796616327),(1101,9335137996364538290345),(1102,7932928714643804045462),(1103,72845197092194933510815880),(1104,68725986730013),(1105,454896551270359060),(1106,508942496047562769),(1107,8560320698775009566884),(1108,9076816018191502762162),(1109,468418346611146793),(1110,572019281593114665),(1111,1148557009711120606),(1112,76171182117838041390874820),(1113,623994324093810174514053849224),(1114,139100905971886),(1115,563013731605815325),(1116,522450545815232548),(1117,572010484829143110),(1118,9335097462319832735945),(1119,9335097462319832735908),(1120,9335160511064274591891),(1121,531458844581601318),(1122,139100905914525),(1123,47832446869511),(1124,100617327853740),(1125,9335160511064878760114),(1126,9408979020804250853545),(1127,454910296507981865),(1128,8892344059559383851165),(1129,8412616123095850721344),(1130,869291495843684413),(1131,72846562326915467196104877),(1132,1085498367650955437),(1133,76171219038349435975893196),(1134,140204578291884),(1135,562985691106377760),(1136,51682885550135),(1137,10133700616),(1138,98966516178965),(1139,869298094524981415),(1140,76171219038349435975631020),(1141,454903699237011497),(1142,53329065590801),(1143,9076816018191838306482),(1144,563003285440045109),(1145,10133700628),(1146,8412616117598292582454),(1147,846777897297813668),(1148,1040433780048076967),(1149,12818833526),(1150,8449455563656272453805),(1151,468414498119122985),(1152,106115557138606),(1153,103915996954781),(1154,7084401004151520624668),(1155,8560320698774472466596),(1156,4280027468455894876180),(1157,900805693085909013),(1158,626470202216796329085464133653),(1159,828761849185280148),(1160,46732801359908),(1161,46732935602208),(1162,1130533811484336284),(1163,71333560125763489279221905),(1164,846776246755033139),(1165,92368641007625),(1166,9335097462319832473769),(1167,887272903971323924),(1168,105563586043937),(1169,53332488675357),(1170,4827785482278566801817606686490711),(1171,887272904441110610),(1172,30238717313031),(1173,9224227824150620070042),(1174,9999482902),(1175,77077544414056013946691639),(1176,1148557009711120574),(1177,1080963973643952151),(1178,118761551708181),(1179,4353823453049633685526),(1180,8560320698775009263749),(1181,72542928167274198182658057),(1182,1148524020133961878),(1183,9408947493957323702462),(1184,29139205685253),(1185,454903698095939622),(1186,62870636653085369849487502),(1187,9076653869361651695667),(1188,1031443076219117701),(1189,9371909852130196578344),(1190,9224480046622218576019),(1191,42374031015688258422173376107834196137),(1192,562996686222671901),(1193,9076811516241478590614),(1194,9298023808193998979227),(1195,292766963879641105),(1196,7084252354570109820981),(1197,623979815286658158755778363540),(1198,508942496047636509),(1199,68723839205405),(1200,8523538497),(1201,68725181423645),(1202,1085498367650930864),(1203,13825794191),(1204,468414496642506790),(1205,572013783363952662),(1206,7121298997548305088657),(1207,819740899793092629),(1208,9408708775686396182673),(1209,4612208482718910226452),(1210,139650863194285),(1211,9076879066384309231657),(1212,14362534021),(1213,6936754982421794029713),(1214,77077544414117043620905126),(1215,594283459296003503592200994960),(1216,74357239914028594649227462),(1217,1040455223679312073),(1218,972895730301067411),(1219,9408965501208202059959),(1220,74357239909522245437104278),(1221,109960826789897),(1222,106115557081245),(1223,65289853477490068022427795),(1224,9335079424828760301736),(1225,9076694401758298259591),(1226,8264708866751091703860),(1227,1144046262788087982),(1228,8781695141208258961583),(1229,91817140617319),(1230,8523538487),(1231,9408924951217289207968),(1232,7121271975400449507485),(1233,1013428677173125280),(1234,8892344072205848141984),(1235,9076870067985173766183),(1236,9371815281487770419216),(1237,508963937397014545),(1238,77077507372001861825790112),(1239,1139516820946329748),(1240,9335137974922451017888),(1241,8523251547150365376687),(1242,950324398400258070),(1243,468430991934431270),(1244,7121289990349184565393),(1245,12818833495),(1246,9408708773487305965734),(1247,846777897163235461),(1248,562997787881611284),(1249,126457259827241),(1250,819750800968704151),(1251,105014636109975),(1252,1139548160853319868),(1253,8855401035659521876039),(1254,463918595878494230),(1255,9076843046387410083975),(1256,1008892084881104917),(1257,69824827531319),(1258,9408911461310067622054),(1259,1022420481855627428),(1260,1022418282630906004),(1261,8892402626148500578480),(1262,9408852906269715513494),(1263,8892371100950437871782),(1264,8449626707038779580580),(1265,1085473625350774944),(1266,62127306309649),(1267,131956697530473),(1268,8523224525002509566087),(1269,869299744128032949),(1270,8892199939423304261792),(1271,9372026932528314458153),(1272,8449437547608159715461),(1273,9076874545743393079471),(1274,9408978988915058090132),(1275,9076626847213997645974),(1276,76473819184913246393303190),(1277,8523251547150365401238),(1278,109407246131222),(1279,626470506108462710673631797333),(1280,1080943079768596521),(1281,9076816013242291151026),(1282,68725181521949),(1283,9408668240540769550486),(1284,6936718953624775065733),(1285,139100838797477),(1286,3800484190580187258921),(1287,3837386685926861209608),(1288,1148550411634352305),(1289,68009936571616385723310228),(1290,7969961829224622252167),(1291,8855337954475728314409),(1292,116558702747783),(1293,74355948497810652570771591),(1294,8892375604550803497161),(1295,139101174472878),(1296,53332152950839),(1297,9408879915221015519407),(1298,9076870068535266418886),(1299,7969930299079092404295),(1300,9408947495606255337644),(1301,131954817966121),(1302,1139540463466348708),(1303,69825901289545),(1304,8389435452),(1305,8560329705973257527462),(1306,8560329690579088072873),(1307,8892402627798036652237),(1308,139105000071341),(1309,1139548160786202828),(1310,9335133490566424862868),(1311,69824827285557),(1312,77078282130749907755303060),(1313,126459138875433),(1314,69217792390001096586739844),(1315,9408668240540568223894),(1316,69823350931488),(1317,1148555358832615596),(1318,8486403092793753395252),(1319,1144040764491153513),(1320,9408924974859943280809),(1321,139650191073343),(1322,508942496181780497),(1323,959367338091946117),(1324,824258248953725061),(1325,1080989266974941236),(1326,1144046262049292393),(1327,1080989267109158966),(1328,1144039663100477545),(1329,131956697792617),(1330,1026930678417924150),(1331,1026937276695650388),(1332,1135039062794535017),(1333,131956831232101),(1334,16913301621),(1335,1085491220154351823),(1336,1148550411231887567),(1337,900819985864597567),(1338,15302295669),(1339,77078356133923176312381650),(1340,1026930678283706420),(1341,68723839262749),(1342,9408924972110828724393),(1343,9408924972111030050985),(1344,454896551270432809),(1345,1139516820879122592),(1346,9335065917328413089937),(1347,117112082432069),(1348,68727262158933),(1349,846777897163571333),(1350,564557484216872355952596328596),(1351,68726456885284),(1352,46731391901704),(1353,626454486070312257876531126340),(1354,1080994217999302821),(1355,16980566204),(1356,1148557009710989502),(1357,62129386823721),(1358,9335079425378516115624),(1359,7932969250889076744342),(1360,5132046386344455337948194611904617),(1361,64875347238965),(1362,3691249684),(1363,531481937547026473),(1364,99516339626118),(1365,9076798001594171441302),(1366,508942496047636512),(1367,7121262956098378498064),(1368,1139540459775164573),(1369,828761849185075237),(1370,9408979010355534282816),(1371,64875347238931),(1372,9999671328),(1373,5704515603),(1374,77077581330138582339649705),(1375,1148557008100319422),(1376,869298094457921700),(1377,563003285440167968),(1378,4353823453050103586838),(1379,6980165702),(1380,846776247694557221),(1381,30239321489415),(1382,16980082875),(1383,468396903785209861),(1384,3691249672),(1385,8302034751047320469649),(1386,35737819283488),(1387,1026932878649893029),(1388,9408947495606255362220),(1389,122604070289470),(1390,117110136283270),(1391,959372835784401053),(1392,1067478469435760805),(1393,4280153588490136100905),(1394,65289669037080275546341511),(1395,9999482888),(1396,972894631594729629),(1397,972894631594729605),(1398,3837377677628564643848),(1399,9334899270391794507816),(1400,4353679326865501896711),(1401,3837386668332527419400),(1402,9076667383459068944534),(1403,1040481),(1404,9408924972109419585729),(1405,139100905971776),(1406,468418346611163177),(1407,40134926139414),(1408,16912384060),(1409,9408979010357816729772),(1410,7932996253789706584092),(1411,16912982132),(1412,138546250522709),(1413,103908211408928),(1414,869298093987192865),(1415,972894631593508886),(1416,564565040962561218607280554141),(1417,981902929958609095),(1418,9335178533711067447473),(1419,968391031363379357),(1420,72846304000439192561197192),(1421,118209782145156),(1422,7084396500551491420308),(1423,1035953268285317136),(1424,178671847522308),(1425,3099377301490935939078),(1426,869298094457921684),(1427,9076798001594171465878),(1428,6510329948),(1429,7121262967098327400502),(1430,9076883578782177681577),(1431,9408974517205159870566),(1432,68010047270111171421732997),(1433,105016044560416),(1434,1139548157496533024),(1435,74357129233564152391712914),(1436,46731995906053),(1437,6913040420),(1438,468430990793433129),(1439,1139516820879220884),(1440,9408924972660920287408),(1441,9334867750697800335508),(1442,1139516820879220900),(1443,9076626847213796114471),(1444,52229017075720),(1445,132504104681649),(1446,9408708775686396371120),(1447,16106979408),(1448,1139514071965794452),(1449,1139516820744863892),(1450,1040478),(1451,69277554573364),(1452,9335137994713458524188),(1453,1148550411634589886),(1454,53332622778385),(1455,25389360799404313821626372),(1456,1071983720276877513),(1457,9408924972110828986569),(1458,118211795779732),(1459,108312969494662),(1460,40134926139412),(1461,140204712509597),(1462,6913040422),(1463,35665341045682192544612361),(1464,1130504673687797908),(1465,9076798001593969721415),(1466,9076798001593969074199),(1467,70126220933327874010955926),(1468,968391031363379333),(1469,8560262142083443769477),(1470,7969952822025031950483),(1471,77078245480486929828659406),(1472,8191327264457543311495),(1473,77078319244940828349309135),(1474,7564011834922329342097),(1475,9408965512754818957487),(1476,140204713058509),(1477,7859141737249454276765),(1478,963856087936311317),(1479,8560262142083442728969),(1480,1144046262788169902),(1481,1139527816062607517),(1482,64875548565557),(1483,1067478469435760772),(1484,1468220762355195943),(1485,8560081976655523119113),(1486,4706088535477877643381044008779910),(1487,98414210482258),(1488,631423775762676315618001911977),(1489,1148538315999994054),(1490,1076486768202145926),(1491,122608969900183),(1492,119859250946199),(1493,981902380739747991),(1494,828762947890700311),(1495,1013428127551529120),(1496,8523669598),(1497,1035950524204638342),(1498,1148557009173799084),(1499,139105000104165),(1500,1035941177416278153),(1501,8892375604549595537584),(1502,680108421429256274),(1503,131954818482281),(1504,77078356160951919358492856),(1505,131404995559591),(1506,508960090515644448),(1507,609131789255658050814481842326),(1508,508963939007463441),(1509,9408708775686396280992),(1510,40878466961410820634091620507504132230),(1511,53332153114679),(1512,51682885673015),(1513,76473413554704755757129876),(1514,1049447026616762533),(1515,51682885648406),(1516,68915560935102388437680260),(1517,7584145456),(1518,120410819035284),(1519,8892375604550803300525),(1520,1022421581367271574),(1521,1085497268072390820),(1522,950324398870159382),(1523,77078356160951919358443701),(1524,609136019573626447386241253544),(1525,140204712665245),(1526,74355948497810652570755204),(1527,77078355922233101225754797),(1528,7121289991448763277457),(1529,125908511531209),(1530,9408839377876499710124),(1531,1031443076219551945),(1532,1031448024021876937),(1533,557137400394735482188583993492),(1534,8523538517),(1535,1035925232349929606),(1536,8892393620598513279152),(1537,8449437548707872874653),(1538,8449437547608159789189),(1539,522479686094987300),(1540,8892344075504382976160),(1541,34088551882774),(1542,9224480049372071608498),(1543,8389140533),(1544,118761551708293),(1545,56631627538505),(1546,29139205857302),(1547,53329870954518),(1548,53330676203540),(1549,64383048396285856865034374),(1550,810712809817653303),(1551,1013431976379154633),(1552,1085491220154343625),(1553,972894630990553221),(1554,16321974479973672298790916),(1555,1085491220153893009),(1556,9076883578784056991945),(1557,9408884439714182586569),(1558,1148555360108077278),(1559,562985691240636445),(1560,65894021054729772913016965),(1561,8781695141208057897161),(1562,1148548761964372158),(1563,1148550411231813822),(1564,328801260268757000),(1565,70126147096801536703266948),(1566,139104060186781),(1567,139104999710877),(1568,1035953270701236276),(1569,8744788132365077880980),(1570,8449581680390569533588),(1571,1148557008569901229),(1572,105011279749170),(1573,140204712566941),(1574,9076770979996205965462),(1575,1013431975909269661),(1576,9076798002144061571207),(1577,53330676473904),(1578,562996687028019253),(1579,9335137996365948010660),(1580,574473397570472581674774593668),(1581,40134322077713),(1582,8892402627796626907281),(1583,47832447057928),(1584,118211795853513),(1585,72846340893922941463986312),(1586,65894021054729772913016977),(1587,1130525566757953671),(1588,35738289143837),(1589,1946337300),(1590,8302034751047589240992),(1591,1040439),(1592,8301904127413720400020),(1593,4362584124),(1594,4362567735),(1595,12684107831),(1596,8892393620597372362921),(1597,626455393059973521956687487112),(1598,81919455436868),(1599,15435898981),(1600,22542136016913),(1601,382828510462582801),(1602,1031443076219478164),(1603,118761551200403),(1604,76473450448212692103258197),(1605,138554573168781),(1606,1040457421158686884),(1607,571992890830938160),(1608,4362526773),(1609,1148541614736162970),(1610,140201759989950),(1611,1148541614736187546),(1612,16980476115),(1613,1139529467276435661),(1614,4686004455216075128854),(1615,1135039063399170237),(1616,9076798003793396162695),(1617,62871706577752443885592712),(1618,864790090340532244),(1619,9408924972659309617328),(1620,32989040255005),(1621,8892393620597305114799),(1622,1049465172316979241),(1623,9408924972659376775344),(1624,4990042282019735149658621567631494),(1625,8523301086745326813319),(1626,53330676531260),(1627,9076798003793396162710),(1628,72846340934460285912645768),(1629,531478088182808646),(1630,69822882502625414171885704),(1631,7932955736241568268438),(1632,9408708772936610529430),(1633,9076748448252428738710),(1634,76473819401112418329657513),(1635,806208109000695828),(1636,828762948898160788),(1637,71335072983970160288530573),(1638,91817140609094),(1639,64878098849862),(1640,846777347407683732),(1641,1031424932129874068),(1642,423386197419933718),(1643,8301958157414907936913),(1644,1144046262788145329),(1645,1031430430090764457),(1646,8892371076208741654664),(1647,8523251547150365376678),(1648,47834460635158),(1649,9408911461862038323398),(1650,9408924972660920205478),(1651,626467786025566774630070681732),(1652,1564799),(1653,1040457421293019305),(1654,563013731605979196),(1655,959366236768223379),(1656,123709689569481),(1657,131956831232073),(1658,423386197889835030),(1659,51682885484599),(1660,139104999694510),(1661,3557007382),(1662,626470506145387755356470165532),(1663,626473528533903912762921525398),(1664,8449626711987856973988),(1665,75869171848198141246824608),(1666,391858251249393671),(1667,103912372183072),(1668,468396903785332753),(1669,70124745022643199228035236),(1670,5838635016),(1671,68725315903517),(1672,64877696311378),(1673,1004367593928802326),(1674,8523358268),(1675,4362256404),(1676,563003285574426644),(1677,6509740052),(1678,9408924972111030313161),(1679,950360688592978068),(1680,531472588476923942),(1681,10804977684),(1682,9335097462319832539309),(1683,1031442526463664276),(1684,1148557008704094383),(1685,1148557009375518910),(1686,139105000063037),(1687,508963939007602705),(1688,70124486754715918436475046),(1689,8560329680133324923046),(1690,1026932878649892999),(1691,70126147164364328548991125),(1692,9261373532570748764310),(1693,69826908004439),(1694,4612208489316315996180),(1695,1148555359436914878),(1696,64878098587686),(1697,15944260919304),(1698,1031441426750709908),(1699,74357498236005667703144583),(1700,74357498236005667703169159),(1701,70124486732196270763475077),(1702,8560320698774741164228),(1703,9076653871010986516646),(1704,32988906012692),(1705,138003005079700),(1706,77078356160951919358492861),(1707,123709555335328),(1708,1085491219550249120),(1709,13355458647),(1710,30239925518358),(1711,954875284611965093),(1712,9335137996365679403184),(1713,81917307691044),(1714,57181517570118),(1715,57181383073833),(1716,8523595863),(1717,9334921796642577686697),(1718,9335083942722307268756),(1719,2069021206831636285093404989341700),(1720,4353895502396998885398),(1721,139102919237789),(1722,139101979844796),(1723,1013428676904353937),(1724,56630687899667),(1725,722988418703555085364703068164),(1726,33851730910282722201092100),(1727,531481937547288649),(1728,47832446959624),(1729,9408979012556504359090),(1730,139104395632813),(1731,1148557009711145185),(1732,1085491220154327241),(1733,1324087979945549833),(1734,531476438915366931),(1735,8892344070555641061533),(1736,1144039660952993897),(1737,7859258841836291661972),(1738,7859258841836291530886),(1739,1148538315932745878),(1740,531488533207490579),(1741,51682885427238),(1742,68916630976877348584063108),(1743,139652338819167),(1744,14362787959),(1745,9408852905719624155286),(1746,1085491220154261664),(1747,123709488275652),(1748,9408879915220948369577),(1749,999917878961823879),(1750,1040471),(1751,3763460089243790000132),(1752,123709689569425),(1753,1080963977402196022),(1754,124808865546388),(1755,4362256392),(1756,5839003656),(1757,3763315956463528099844),(1758,1035953270835454006),(1759,69825498456124),(1760,1992428525387411144708),(1761,76775645023141753464930473),(1762,76473819184913245789298838),(1763,65893393982524857099894924),(1764,8043627195132965789829),(1765,999917878961954963),(1766,1144040760464621673),(1767,8560118009301034123397),(1768,16980476083),(1769,954848888547090453),(1770,1067448230181314708),(1771,71939646596761015184359593),(1772,2353007127723338360050846808580102),(1773,35062686146492527507054613),(1774,5838733332),(1775,5839003668),(1776,864795044384989340),(1777,846777347407683748),(1778,74357498236005668642668679),(1779,9408668240540165546134),(1780,9408965508355497320620),(1781,7969952820925856006277),(1782,69826907922514),(1783,9076870067985174806567),(1784,1071983720276615337),(1785,963883583378350217),(1786,1148550411634647206),(1787,391853303446970388),(1788,122601385664567),(1789,463904850171043881),(1790,1342316552),(1791,4899110929),(1792,56629010030633),(1793,3691151377),(1794,1476534280),(1795,46732801130504),(1796,463922444504588329),(1797,1013428677374386321),(1798,1148555359906750654),(1799,3691151368),(1800,531472589483597862),(1801,71335183677961894102401192),(1802,531488533543010323),(1803,4353854987594686193683),(1805,572010484829003831),(1806,108312298430598),(1807,454910296508121129),(1808,47833655287849),(1809,47833453936695),(1810,123709488275589),(1811,4362584112),(1812,67103352950426848959185046),(1813,35738289045521),(1814,69521536640073677309272198),(1815,9076653869361651949734),(1816,9408699765738161119397),(1817,12818325552),(1818,1040449),(1819,9076622340864583655447),(1820,468430991934283783),(1821,463922444504735799),(1822,14965989461),(1823,1112492474403037348),(1824,468414496642506788),(1825,90713736257556),(1826,47833521070087),(1827,4888617854599755530406566684049460),(1828,105009199374389),(1829,810742502202318997),(1830,3689727155044968611844),(1831,454910296508039221),(1832,69827377504309),(1833,1062975419631083653),(1834,1085497268139057319),(1835,35062317148552410517651476),(1836,4161200181),(1837,224855966539780),(1838,108307734503444),(1839,70125999545369695150547080),(1840,8302034749948547039377),(1841,105007723020320),(1842,9999933472),(1843,4612208482718910545949),(1844,7268863929742976516229),(1845,8892402629996791070865),(1846,1139543212245196964),(1847,4706083583113257583045430704406660),(1848,47831507435527),(1849,12080291861),(1850,522474738158313545),(1851,864783493270667284),(1852,8486317494716502687772),(1853,72846304040972138493558980),(1855,1139516820744904864),(1856,74357498236005667501957255),(1857,106115691372716),(1858,74356059178275094828253334),(1859,9408924972109151125670),(1860,125352111046724),(1861,74357830277398994273820838),(1862,1148550411634647238),(1863,9408695262138332397718),(1864,9334903781686459678748),(1865,9335137994714801275044),(1866,9408699766837807055016),(1867,68010268527434718746427408),(1868,6641395388265725198388),(1869,76773910655343426886090804),(1870,9408979014206576525366),(1871,9335137994714464559124),(1872,139105066926284),(1873,40047618213073596745146903277781909558),(1874,1148557008100139191),(1875,1148555360108077246),(1876,1148555358832697527),(1877,9335052399928568315958),(1878,76472749255711228795732020),(1879,1139543212245418153),(1880,747666814893080676),(1881,1148557008704356527),(1882,9408979020804318355649),(1883,1085497268072390852),(1885,1148550411634647079),(1886,4706088545150464936051577227116678),(1887,8892235968219517862033),(1888,69823436013043914066395305),(1889,8892344059559182409885),(1890,1148524020670898357),(1891,9408708772936878989472),(1892,9408852893623184072861),(1893,1085493419445690537),(1894,1085493417432424617),(1895,9408979020801029562540),(1896,1148550411030290604),(1897,9334921800491338113184),(1898,74357830281905344559308966),(1899,9408979010356273127603),(1900,1008905279020638229),(1901,9335137994714465509540),(1902,391858252457369607),(1903,1080962874132307989),(1904,1026919677798555669),(1905,8892393616748611764393),(1906,1067476821644779680),(1907,9408852893623049855133),(1908,47832447033364),(1909,8892393607403165581487),(1910,1040457421158785193),(1911,9999933505),(1912,9408979020801432281245),(1913,10805239828),(1914,132503634845865),(1915,5838905373),(1916,5838708756),(1917,9408852902970576699546),(1918,4706083587042524787242653369860265),(1919,1031427681043259561),(1920,9335065917328345866397),(1921,1144000075715502100),(1922,47834460594229),(1923,77078356160942575187574974),(1924,9408924974858399776943),(1925,1139541013222342862),(1926,105015239254048),(1927,8892402623947866505385),(1928,6789163018732612681777),(1929,9408979014206710743136),(1930,1148557008704356509),(1931,46733606707253),(1932,77078356093391328213541021),(1933,522474188402139172),(1934,1013429776953229457),(1935,9371648620263943888981),(1936,628950011304280844876661571605),(1937,1040432131384615062),(1938,3136216737647807332357),(1939,4016392526115456301761844665434176),(1940,8523251547150365376681),(1941,75564874335436931207626906),(1942,6789194545579406163977),(1943,8449514115399096279176),(1944,4888516330822665503396764843049092),(1945,224855832305670),(1946,564556275254159242178469855260),(1947,6678523091085048389780),(1948,9335137994716478775460),(1949,72846525433434467273851046),(1950,1085491220154278048),(1951,1008892084880941089),(1952,8523792471),(1953,126451756892198),(1954,824251651749494888),(1955,139103590269085),(1956,1144036915261587661),(1957,58337681405931764137042065),(1958,574473397570472579475550011524),(1959,70126147164364328548991108),(1960,30830818516487424323280917),(1961,611612505554079163135789801636),(1962,6936804533563708219540),(1963,109407246106679),(1964,1026919682631049351),(1965,3763315956463528124420),(1966,69218825511269061470003365),(1967,40136536670225),(1968,77077913362524161107681449),(1969,1085493418036633764),(1970,139104395575453),(1971,9194627137),(1972,1112516666678870180),(1973,8892375592454497632431),(1974,74356280539203979342659716),(1975,752166012648308758),(1976,1085491219751608480),(1977,8892393620597171101872),(1978,139104395837628),(1979,8892375604549595300013),(1980,628946084029577244935070228630),(1981,722992045481018437799791198212),(1982,1085491219885859022),(1983,132506252427473),(1984,270245116042616837),(1985,76473450488728050480898217),(1986,71335183677961894102442152),(1987,57181517570055),(1988,139104999555229),(1989,1139548707387482281),(1990,139101040246961),(1991,1148557008569901247),(1992,77078356178969069063225537),(1993,1148557009710866622),(1994,6510272532),(1995,53329065574417),(1996,103907405889556),(1997,1080995317645164711),(1999,8560320698774204096645),(2000,88516524957716),(2001,626473529050466816413817823404),(2002,851279296895164548),(2003,9408979020804250935484),(2004,9408979015303471423660),(2005,77078356160951372085706926),(2006,9335137994714801250492),(2007,139105000005837),(2008,1026943871617933408),(2009,76473265998789105920868520),(2010,1080956280015495196),(2011,1139548160786202833),(2012,8523251548799699968166),(2013,70124818818631641123307656),(2014,1144046258022760553),(2015,9335133468572970369129),(2016,1080989269927731296),(2017,7084410015749225414812),(2018,1080962877890568244),(2019,8707894651363545030829),(2020,9408884439714383716527),(2022,1080990365681262694),(2023,1040457421494231173),(2024,122608030015634),(2025,7583834153),(2026,9335092938926110187689),(2027,1148557008704118973),(2028,9334921801040758481065),(2029,40136536653841),(2030,900802948266795140),(2031,1130507972356915350),(2032,10804707348),(2033,139104060465340),(2034,88255274563518880117227524),(2035,1139514072032591926),(2036,1148557008704037045),(2037,8560226109437932765193),(2038,70125372288515545212649494),(2040,9408924972111030116527),(2041,76473782548160517726929087),(2042,1148541615004565708),(2043,1035913683047981077),(2044,5132046386947294934277022154915976),(2045,9334881263145949929620),(2047,75868987556423631027691686),(2048,74357830277398995616235721),(2051,126459139391593),(2053,954878033323925636),(2054,131952670482535),(2056,9408979020804250853557),(2057,125357748715625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c7fd89fd1659 0x3c8c32680fb0a46 0x148e24c885505ce 0x386c1c2826d11e9) (w 0x11e424984c1111e 0xb464487c708c6 0xd047a8426d8a46 0x158c3e187710afa)) (q (w 0x42a1852304da 0x1caa136c02d1912 0x158c42844c18ad6 0x15ac79a45238002) (w 0x22240638ff701aa 0x148c6444e19818e 0x2cc4fb426d84da 0xcc445a802b01e6))) (q (q (w 0x148e1738eff19a6 0xcc444789ff13a1 0x11e430585231392 0x3ce43088edb070a) (w 0x215413684990346 0x25bc31d89d093ff 0x272419889ff111e 0x182c30883850a46)) (q (w 0x9b40d18f391db6 0x9b624c885508f2 0x3ec75f86d50e31 0x233479181cf14c2) (w 0x2154173802d0002 0xa3455045238932 0xb9c79085228c77 0x126415f863b119a)))) (q (q (q (w 0x337a291c8550002 0xb9c0e7828d1376 0x148e29188550932 0x18ee45a8acd0445) (w 0x115c124887b0039 0x3ec58f82d91b8a 0x494090815d02f2 0x98c6b0821900aa)) (q (w 0xb9c2b3863b038e 0x19842918e191b0a 0x1264173826d0002 0x1e6a00ec02d10aa) (w 0x1f3a291c57d0ad6 0x148e29187990ae6 0x171c6eb8f571d45 0x150c2b3822104c6))) (q (q (w 0x13ec42a80010c76 0x12642318d85003a 0x2e2437a426d84da 0x39e236ac653185a) (w 0x5cc40649bb8982 0x293c329887b1376 0x36f401684990cc2 0x2746000826d003a)) (q (w 0x27444ffc34110a5 0x9b400e8dbd005a 0x312c4dd401d8002 0x3544b08661149e) (w 0xb4000826d003a 0x37cc6eb401d8932 0x9b611085c719ba 0x126400e81a31cd9))))) (q (q (q (q (w 0x15e479a401d90aa 0x225224cc2e7121a 0x377c016489594d6 0x26ee3088670921b) (w 0x31c33082bf0931 0x126606d8a5b01aa 0xd0452e86451531 0x2f4426f8f51067a)) (q (w 0xb4486849914be 0x150c53183d510aa 0x1266000801d112a 0x274639585790e61) (w 0x337c30c82931579 0x370a550c1cf06a6 0x15c43f04acd8496 0x32ea625c7d9163f))) (q (q (w 0x15c43af4c898756 0x1bc43f84cbb8ec6 0x41c6704cdd9976 0x21546e2cceb0756) (w 0x36c4864dd78932 0x740008dd71976 0x215441887769baf 0x20c606d84991bae)) (q (w 0x1d444e9892f0ecd 0x375c24c851d1062 0x740008cdd005a 0x3bb2418c02d1bae) (w 0x215424c88311cba 0x71c68582da925f 0xa340d18f690c76 0x274e77f832f05ce)))) (q (q (q (w 0x1f6266ec01d0fc1 0x23e46a34d0b8ae2 0x183c1478291001a 0xcc43b582bb1f9e) (w 0x68c3bc896f0b06 0x334c2b3851d123a 0xa0c64e4d47818e 0xcc478c82bb0a52)) (q (w 0x35441387310756 0x18d42318661021a 0x31c01681a30a42 0x7424c88311a8e) (w 0x3d42294c00110aa 0x746a38543067e 0x20c401685290b06 0x449788550932))) (q (q (w 0xcc448c8d6e805b 0x3fdc066810d01b2 0x33cc0d18cdd0ae2 0x24340638cd30fe2) (w 0x442a84991062 0x1e6a00ec01d005a 0x1412016c79f0ae2 0xa4248449987b6)) (q (w 0x229c25f8ce70a53 0x20c628e858f072e 0x16342d4822d0551 0x24361c8840a90ab) (w 0x20d248cc34f1f25 0x171c2fc492f9fae 0xe842948938993b 0xdfc13288808a53)))))) (q (q (q (q (q (w 0x194c51c882099bb 0x3d94133837e9473 0xcf44a34ce78656 0x1f5a4a3c367054a) (w 0x7541114d479ace 0x375e2bf8d669adf 0x386600e8ddf0f01 0x395a6bbc4bf1aed)) (q (w 0x1e1c289818f09be 0x1c1425f883108a6 0x53a70dc7850efe 0x127a72bc08301d6) (w 0x397630282871b5e 0x189470c8ddf1c35 0x1946ee815d1f2a 0x3294083812100be))) (q (q (w 0x17844194e199cee 0x1ea428e858f0a76 0x6340c781f503e2 0x16c72e8793054e) (w 0x39c4083812100ca 0x19843ab873f0c4a 0x7c600e85430c6a 0x7d628e858f114d)) (q (w 0x20ce2da839d0a7d 0x1f0a70dc0f10915 0xa9c0c6818f03ea 0x19402d8e5d0f2e) (w 0x41c73885430242 0x18d43a1875b0c4a 0x1c3a736cf9503e2 0x3a0a418c98b1062)))) (q (q (q (w 0x35dc66e87990b6e 0x63c18486751062 0x16c72e82a7054a 0x41c090806500be) (w 0x39c431a85430c4a 0x1d546bb87009063 0x41c090806500be 0xcf466e48319062)) (q (w 0x1c6c24e832b0ffe 0x5940af84e70dfe 0x24bc3a78107023e 0x39b477986351062) (w 0xe0a0f8ce1903e2 0x1dda37fc37d1f1a 0x8c40da41f183e2 0x88a3ffc2131b9e))) (q (q (w 0x19345e64831847a 0x38dc1b34bcd839e 0x2e6a70cc17302c2 0x390c1b5812504a2) (w 0xc2c6638e189c6f 0x14740d28938998f 0x3976039800c9c87 0x3272566cacd1be1)) (q (w 0x39b67b2827b08ae 0x39c65b58a391f51 0x39c473bcdad0f21 0x377c3a98ef70e42) (w 0x47c0ae8a829cf3 0x5a45e24e7d820e 0x7c473e8e789d47 0x16bc64c884883e3))))) (q (q (q (q (w 0x7c60f887769933 0x39e61a9829305c5 0x47c2b4835f0f15 0x4343218285058a) (w 0x7c2652c1f1194a 0x38546dd4e7d933a 0xb1c6c08013118e 0x190c14288590c4a)) (q (w 0x30fc0784eb9821a 0x2fe4248861308de 0x3275fc397097e 0x24bc3b34edb81ca) (w 0x78c6528eb91cfa 0x3ae2652c1f10a86 0x190c142885916de 0x3f5c4b84b6f821a))) (q (q (w 0x377c3a9899d0ece 0x2dbc39b805f0e02 0xbbc6c0811f02ba 0x43415f8543194a) (w 0x24bc3a741f183e2 0xb1c01e849a96df 0x116a652c6430226 0x39f6206841b1b62)) (q (w 0x17a410a8df301f1 0x165428b8f3d0bde 0x102c77a8d609e33 0x195c32a855d0b8a) (w 0x3c862ca86090c22 0x23e4205841f0ac9 0x145c199840d1cfa 0x3d641e64e7d97a6)))) (q (q (q (w 0x145c79d8f3d1e32 0x39f42474f198b2a 0xc7c30886130caa 0x39f628b8bd31f6e) (w 0x102a79ac5830bbd 0xe742b0855d0846 0x195c32a848f11f2 0x164428e86090c26)) (q (w 0x321625f8c849e73 0x13e421284210ac9 0x3cee30486110caa 0x3cec51d84051e91) (w 0x2f4c199831f11f2 0x11b4621431f8a16 0x9044e7840b042a 0x37c46e18bcd0846))) (q (q (w 0x164428e864d19d6 0x122c23684f89b87 0x21de25f8d8910ee 0x309a79dc9610f09) (w 0xe742054f498302 0x3d5e01b8dae9ea3 0x19c45e985b71e71 0x1bfa7accc3d0306)) (q (w 0x1a540e24f8d8306 0x3e560ae8122838b 0x156c614858f17a5 0x355c21084250986) (w 0x53c26684170816 0x30f41c489bb0292 0x526392832b0306 0x37542508e8319b9))))))) (q (q (q (q (q (q (w 0x15a1c4c32b029e 0xe246a940578216 0xcac0c18c3d0ce2 0x12861958f588713) (w 0x3c825e9c32b1f19 0xcac7b286710396 0x3c8613485f89aa7 0x124c73e8e71063d)) (q (w 0xc7e51e864d07aa 0x2ccc41a4e7d8b22 0x60428587191532 0x164451e8e7d1667) (w 0x39c46e14e7d8c9a 0x247479c8faf0cda 0xc7a6e1c1cf0a3a 0x39f46e18a3d1666))) (q (q (w 0x19341ea849300c2 0xc7c738874e863f 0x3d4218fc12300ca 0x122c2488a3d08da) (w 0x131451c83531f26 0xf54249831f0f9a 0xf6c2ef431f8c9a 0x59c18f872e9667)) (q (w 0x7c40698dad018e 0x370e0b38e62863f 0x2dac18485d11c1a 0x1c7c3be8653106a) (w 0x7c40698dad063e 0x1c847388790863f 0x34c6d6831f0ed2 0x24bc39a431f83e2)))) (q (q (q (w 0x1f341c4877c9cc7 0xc7a73ece6317d6 0x36b40638e7d020e 0x383218fc1f101a6) (w 0x194c5b585d11c92 0x34c6d6872f0fca 0xbbc5e94b6b83e2 0x2fac3e684a11e73)) (q (w 0x2dac18f44a19cc6 0x146c2758f1c863f 0x1c240c08f151aae 0x5243c08db900c2) (w 0x1c943d384c30c8a 0x124c1ea831f0f66 0x34c6d680c7003a 0x321451e414983e2))) (q (q (w 0x1ca4391831f897e 0x3c766d687e496d7 0x3c7418f8e710ed5 0x102a7acc1f1018e) (w 0x3d643e34f8d8252 0x31c069814916d6 0x29cc40f4f5983e2 0xc7e15f831f0efe)) (q (w 0x3d6418f86f10f09 0x5260f880c70292 0x52473e82bf0941 0x7c40698dad018e) (w 0x1ca20a4c01d0f5a 0x39b218fc7350daa 0x1843a787190b2a 0x36e43c844a180ca))))) (q (q (q (q (w 0x354c79c4e6d8942 0xc7c0638e6d0712 0x36b40f880d30292 0x1e121c4c1490daa) (w 0x2fac3b88b95972a 0x354e3e686351ce2 0x1bdc7b281d710ed 0x354c1c486d50f46)) (q (w 0x34c0638493063e 0xc7e6d6814903e2 0x102c3b68ef11105 0xcf426f84eb19ee) (w 0x19146958c2d0716 0x1ecc39287a70ca6 0x36b400e8149063e 0x177a0a4c1f101a6))) (q (q (w 0x18d4688431f885a 0xf54262848b08c2 0x52406384fb0926 0x173c7a8438983e2) (w 0x21de1d589b48dab 0x5a43008f570245 0x150c08380cb01ae 0x1eb40f881490712)) (q (w 0x101c27b4149803a 0x5243b041f1880a 0x26d62338e168713 0x1df2688c6050545) (w 0x24c0504d53903e 0x385e20f840a8127 0x44c5784e6d881a 0x2bc61d284888227)))) (q (q (q (w 0x28ea48cc6491231 0x39c63298ea503e2 0x3e9a73ec46d0911 0x41c60b4f399fae) (w 0x1cb27abcbeb0e5e 0x15ac3e84f599dee 0x35c61428d709f3b 0x47c0638be50915)) (q (w 0x1c7a7d3c1690c6a 0xe142924fa99dee 0x138c0838fa69f97 0x194c67c8f069f4f) (w 0x10841e64fcf8c92 0x16a42c6822c9fdf 0x3ff60838c14845b 0x400e306861b05b5))) (q (q (w 0x222a5a3cb4716d9 0x11142fb500591e6 0x5d440650098e32 0x40560868d70a01f) (w 0x31c5408d450f0d 0x127408f881908c2 0x1cec262810702d2 0x138c31a84fb0926)) (q (w 0xbdc6c14a818612 0x20dc51c851f066a 0x3bc46f08fcf08da 0x1e241d688e10ed2) (w 0x1da2470c29b0926 0x34ac466833d103e 0xfcc5ee48e191c2 0x172c7b585f90816)))))) (q (q (q (q (q (w 0x1c840638f6504c6 0x41c0b48ffd023e 0x2a04470877f0b3e 0x138c3c68b8909f6) (w 0x17e2470c6530ce2 0x167c2478a8187e6 0x382408f8737018e 0x1d440888e3b0eaa)) (q (w 0x35542e5860d0c92 0x2d2c11184e302c6 0xc6438e875f0696 0x3ce45f583250652) (w 0x2f7609683068e3b 0x20d26f0c18d1675 0x31047e5471d8e3a 0x20dc74c848914ea))) (q (q (w 0xca41a58d550c1a 0x3a6679c8661064a 0x20d27e7c1691259 0xdea38ec71d1d32) (w 0x3a2a74cc27905d6 0x36144dd863b0c12 0x33da745c32510e2 0x1d3c74c8cf7867a)) (q (w 0x3a2a80bc3251c12 0x335424d81b70756 0x44480b87df0ece 0x24b42474cd58ece) (w 0x17e4587877f07e6 0x38ec306877f0b3e 0x98c2e581111262 0x2c3e45a8e090e76)))) (q (q (q (w 0x2c3c704c33d19e9 0x824390816309c6 0x2c3e3c687530222 0x2c3c3c48e091a55) (w 0x20d408884e30f1a 0xbac0cd82b4961f 0x13142cf8a809c13 0x252540c48f0916)) (q (w 0x11404a4e3b80d2 0xca41a58d54812b 0x405e236861c9aab 0x187280ccb97091d) (w 0x28e428f833505ee 0x34ac783846d106e 0x245cb42f78ca6 0xaae1558299091e))) (q (q (w 0x406e2d882270bed 0x172c3388f8905ed 0x406a17bc6531262 0x2dc14c441d883a) (w 0x22ea80dc61d091e 0x19547a8501d8c0a 0x1582757cbb71d5e 0x104c2484f6f9ede)) (q (w 0x407e32988211476 0x60c7b2834d19cd 0x339e1778ef70e36 0x1d7a810cd670fa1) (w 0x408e3aa875d1826 0x1222812c8b90ee1 0x3bdc38d50278c26 0x1caa5e9cbd32053))))) (q (q (q (q (w 0x40ae1958dd71dee 0x3a0c6eb881f0ee5 0x195c5a5837b067a 0x40ac33a86710b62) (w 0x3bdc3944bd397a6 0x1d6c2d48c3d2057 0x123c0638e9ea05b 0x3cf421285f69d3f)) (q (w 0x392c247502f8882 0x173450f4e4b8a7e 0xc645a584410bee 0x287c5a58eeaa063) (w 0x40c47a84eeb8632 0xbda819ce4b2063 0x409481ac64906a6 0x1d6c0c784931472))) (q (q (w 0x2ed420e88aea04b 0x1ce220ec5c90c92 0xbe419a8ef10de2 0x11b43a7873b1926) (w 0x1dcc80a87cea06f 0x361c32486452073 0x18d481b8d670fae 0x40de2758c2c9b0f)) (q (w 0x19ac6c38d91200e 0x16947f94d878b62 0x172425f86450d16 0x1104538838b09e2) (w 0x36446b3874e9fe7 0x102c7f98d918fae 0x361e33585af1b0e 0x361e6c388211b21)))) (q (q (q (w 0x3a7c6c8c38511fd 0x1f7c3d1903b875a 0x83c41b87670e9e 0x2edc3098bf910aa) (w 0xfd4790870c90ab 0x48c26283f300be 0x47c063848b091e 0x1ca42498173021a)) (q (w 0x172c5da87710412 0x137c67b43f38d8e 0xfcc30688111262 0x22d42e58bb50ee2) (w 0x20f43c288350d8e 0x2a2c0d843f38e86 0xc941468b4505ca 0x3c860af8e6499ef))) (q (q (w 0xc94154503d967e 0x41064ce8738a07f 0x122c821c15d1259 0x123a822c4bf1ab2) (w 0x21c43098b5317aa 0xc945438a9297ab 0x1c7a543c8710c26 0x2a1c063899d1df2)) (q (w 0x410410486210afe 0x4062549cd8519ee 0x3624095800901ce 0x406623684eb1926) (w 0x102a767cecf0c75 0x2e244108ff32032 0x4066104874f0ca6 0x13ac2478ae106ad)))))))) (q (q (q (q (q (q (q (w 0x1bb425f840b08da 0x20845c486531fe6 0x4ac64b840a86af 0x2e2432982091fe6) (w 0xbc44c8835701ce 0x2fec30d904486af 0x31c09180650f46 0x1e4439a8173023e)) (q (w 0xbc44c8901906ae 0x1bb610482bf021a 0xd5c4c8cd851d9d 0x12fc71087a286af) (w 0x36243d14ae18916 0x48c24e806509be 0x2b8264bc461020e 0x1cd40b98c971dde))) (q (q (w 0x8241ab87910e9e 0x3f2c24743578c6a 0x325e2308dec95c3 0x16bc5fd8ad70571) (w 0x122c40d84910c36 0x163450787de9037 0x3d4422085cd0be2 0x2fe43d1848f070a)) (q (w 0x16240328ae70c26 0x20ec3d1863b02e6 0x17743308b591072 0x16a441b85211b0a) (w 0x2fe415483250caa 0x21f2507cbb70c26 0xe64737487d943e 0x13141fb83f5048e)))) (q (q (q (w 0x874245848f1502 0x3544142877087eb 0x184c61f902a9503 0x21f413c849307ea) (w 0x2ed454043f58eb6 0x87441a85cb0612 0x57c8024a8190fa 0x3ba43b882e91d06)) (q (w 0x1dc256bc87d043a 0x30f47c18ae7933a 0x1f3456b87290656 0x1d6c1fa80c71502) (w 0x111471d800c87eb 0x16bc07380ef0816 0x19d44d786550312 0xc94175887110be))) (q (q (w 0x21f410e83f50412 0x2c3408f43f584f2 0x88a222c10d103e 0x195c48e8ef51956) (w 0x217e2cd85a90c22 0x19c439a83091059 0x3bdc39a482d987e 0x2b5e1a88c349503)) (q (w 0x2c05b86f70555 0x18742f382990ffe 0xa6632a846d0cda 0xa62155c17118b5) (w 0x3a447ba42998ca2 0x3cc2328c35b1dee 0x222c2cf89791fba 0x2a147418efd038e))))) (q (q (q (q (w 0x1ffe10e827905d2 0x88c2e58e490d15 0x11b42758c9305f2 0x391a5dac40b161b) (w 0xbe45268335027e 0x11b42758c93185a 0x2ed453c87550816 0x194c5c488351472)) (q (w 0x2ed60308db894f3 0x4fc748876b1d2e 0xbe419a81331de2 0x177423684eb1926) (w 0x2e242058a39106a 0x12841d687de8267 0x41c6dc87350936 0x1c62250c4df1dee))) (q (q (w 0xbe419a8f49176a 0x19c42d884a109a6 0x1e4432a846d0cda 0x304c3ef4bb58ece) (w 0x3bd45fdcd610b2a 0x102c2d7866d0cae 0x4cc3eb87a3176a 0x2ed65c48ff48267)) (q (w 0x32ae2368e650915 0x4ac00480e71b39 0x2e24205846d1926 0x361431d82210412) (w 0x47c0638ae09b3b 0x4926f6c621021a 0x123c06382b31e5a 0x295c17381c7074a)))) (q (q (q (w 0x11b43388ded0efa 0x298413184070caa 0x2fec2054e3b8fae 0x1e8c39a81731c76) (w 0x8246ce87d70f22 0x2fee6c2863b04c6 0x1e442368eef0915 0x3c3c6b085cb0816)) (q (w 0x98c5fd84bf0b3e 0x2cb25fdcd850c76 0x1e241d58f650c9a 0x3bdc517849b0e42) (w 0x1e226cec4df020e 0x71c09f8f19145e 0x134c17c8223066a 0x16c451f87691b3a))) (q (q (w 0x1954236866d0ce2 0x28fe3bf87530926 0x16546cecc130f11 0x195c77a8e3b9ac2) (w 0x28fc20585af0cda 0x102a2d7c7870efe 0x35640ae8cab1932 0x16be2d78a3f897e)) (q (w 0x114020896b1e4d 0x39c159800d0422 0xb9c0e383a5091e 0x41c4ce876914ae) (w 0x309c38243a58efe 0x19c24b5c15d02e2 0x101c32a846d074a 0x361431d82630bba)))))) (q (q (q (q (q (w 0xe9471d840a874b 0x18ec13187870efe 0x388a1d2c5af1b0a 0x1da43c4833d075a) (w 0x107427886450d16 0x1dfc41a838b0b92 0x34d424745af8f22 0x3f0c214814507a2)) (q (w 0x1a2c79e8cf90492 0x28e4278860d0c8a 0x194c41a838b0b92 0x1c620a2c441080a) (w 0x36e439a80611e92 0x1e8c3b384a11dee 0x51624985af028a 0x924214809507a1))) (q (q (w 0x13c43458f3d030e 0x17342208409080a 0x16543f28d850c76 0x18ec13185cd0bf2) (w 0x8246c284410926 0x23140c34095828a 0x3c3c131827b1102 0x2546ac8d89084a)) (q (w 0x5166088af0812b 0x1f6a250c85f1d5d 0x1f4c497818f1676 0x34c38d45af8e96) (w 0x217e31a8569202a 0x22068148ae30fa1 0x3bdc571ce630e59 0x2fac33b85af1102)))) (q (q (q (w 0x20f43b0883d14ea 0x217c0698ae28b5f 0xc2433b8fa90ad2 0x217e7528beb106a) (w 0x1d7c52681bb1c21 0x217c39b8ead125e 0x13ac1ad86770c6a 0x2084785846d17f2)) (q (w 0xeb4708485f907a 0x3a8451d48818376 0x17562ea8ad695c7 0x1d8a56bc835143e) (w 0x1592578c7311dee 0x32ae2e981d70792 0x168428680410235 0x3bf46f3894d0a16))) (q (q (w 0x11844e6450d8c92 0x123c5b58e630e5a 0x4342b480c701a6 0x19dc1ad866116ae) (w 0x104c41a830917d6 0x34d641086531476 0x2a0c174850d1d49 0x28ec209883d1472)) (q (w 0x215c50f88210ca6 0x24bc28f88350632 0x2fac2498fa90a1b 0x34d428687511a6a) (w 0xf82286c83d0926 0xeb442b81b71736 0xb1c1c285310a6e 0x123c5b58e630e5a))))) (q (q (q (q (w 0xa146a880c701a6 0x359229bc10d0c6a 0x24bc3af8a4d949a 0x20f45f586770a6e) (w 0x24bc31f87748a6f 0x14de75285370ed6 0x24bc016ccf30059 0x11b42758bf90a6e)) (q (w 0xc2418c850d1e16 0x1cd229bc821106a 0xc241958d5101a6 0x39fc82189ae9507) (w 0x2a025b5c76705d6 0x32540c77d0006 0x27e40738a971436 0xa347ec8d6b14ae))) (q (q (w 0x3a6c19282eb10e2 0x2a5e33087670efa 0x21c40d186150569 0x1cd25cdc32505d6) (w 0x111476980d30306 0x11846898a98888b 0xcf4063848f0c1a 0x43431a881f0ad2)) (q (w 0x137c75987da9a27 0x209c24e84bf1396 0x37b40638461147a 0x1f4c3988173023e) (w 0x43431a84930f1a 0x273426f8ab49397 0x12fc230877f093a 0x28ec2098a3d091e)))) (q (q (q (w 0x1c8479088210ca6 0x22d255ac2090c6a 0x35443a949cb9396 0x2064230848f018e) (w 0x292c08384df093a 0x28e432986350ed2 0x10ee21d85109a6b 0x2cc0784d51897e)) (q (w 0x38242de86749bdb 0x384651d8615064a 0x38ee25f84470a21 0x4092723c1c7143d) (w 0x19c4184875b0c5a 0x176c2fb4e498ca6 0x19c429890269cc7 0x13c478545318cea))) (q (q (w 0x19243b64e6f9042 0x2d361748b4c9d23 0x2d3274bc0c70241 0x3a6e32482791aaa) (w 0x18ea440c6431101 0x23641a94ead9b0a 0x3ace1f9875a9d5f 0x1d3a587c5dd161d)) (q (w 0x3ba639e8ed3945e 0x359a785cc130f89 0x335278cc7431f62 0x33da66ac4931b3e) (w 0x1d9c66a877d1b0a 0x57c0914cd58f22 0x18d469d87e49e43 0x335438e87529e4f))))))) (q (q (q (q (q (q (w 0x3cb63a485dd1bae 0x2c3c38ec5dd0e39 0x3b3c3b44b0f8536 0x3354363871d161e) (w 0x1f442b18f2d0536 0x1d0c6b38eb28d8f 0x1f0a587cfb10f86 0x2b9a66ac6c71e32)) (q (w 0x1d6c1048729207a 0x1e1458787cd19aa 0xe1468946c78d8e 0xbdc1aa8cf895cf) (w 0x1924329835b0926 0x28846eb874f0e72 0x3c1a587c6c70536 0x40d43a84cd5a02e))) (q (q (w 0x19241468cd49d67 0x34ac28f87770ca6 0x124c0b78367067a 0x28e433883091d66) (w 0x1f94329835b0926 0x2c3e3638b0f1442 0x188478d81e516d9 0x1f442b18b0e99ab)) (q (w 0xd6c1f98e48961f 0x1b1c58787c30e86 0x1f344b086c687e7 0xf7a1f9cb0f07e6) (w 0x1cf41efceeb075a 0xe141cb8f510ace 0x8b47258fb30e8e 0x184c32a8329064a)))) (q (q (q (w 0x16a45db82a90c22 0x3d441ef87a28d8f 0x1f7c6e68385072e 0xca4192822d1c96) (w 0xaa430886130caa 0x198441c8837176e 0xf7e2d485210bba 0x1cd241ccf5711c1)) (q (w 0x158c1ef416382c6 0xca41928e1287bf 0x16a45db82a90c22 0xf7e1ef83f291c3) (w 0x1ce407d81b71fbd 0x213c40389b7067a 0x252c3a3873d10c6 0x201e10784931076))) (q (q (w 0x26dc3f781e71a21 0x1e8c1d683e11b3e 0x36fc31284930fbe 0xe141cb820f100e) (w 0x198414d822d1d3e 0x184c41b85210bba 0x79e1548309176e 0x8b651682b3091d)) (q (w 0xdac12882532011 0x5dc1168f510b9a 0x20ec3b38ead16b2 0x16a429085dd0cc2) (w 0x2edc32a8613106e 0x79c4b082a90612 0x40b20bbc3f307be 0x79e0bb83f3207e))))) (q (q (q (q (w 0x5dc1f985dd1e25 0x9a6134822284a7 0x94c3e681e71e75 0x1bac3e8417782ee) (w 0x1782129c9e703cf 0x1d9c497875f19aa 0x94c3b1875d0ea6 0x34ec53a89e70e92)) (q (w 0x33545ed42538c6a 0x5dc57d825287bf 0x252c6b4874e84a7 0x1df21f9c493106a) (w 0x1cd406382e5201e 0x1d9c1048a87153a 0x20d43eb86211ace 0x1e421f9c9e707e6))) (q (q (w 0x94c2b183f3106a 0x375c3b1425382ee 0xdac3a482550fa6 0x62c7b380aa87e7) (w 0x194c4108a3b082e 0x1d2412a8a010fd2 0x9441ad85050856 0xc241f9820906d6)) (q (w 0x5bc271817704a6 0x1fa21f9c56304a6 0x1d247e987d3906a 0x5dc12983f30ac6) (w 0xfce0638d4484a7 0x1fbe77b866116ad 0x1fbc3c5832b0e5d 0x201e41a874e8fdf)))) (q (q (q (w 0x123a41dc7ef1069 0xe5c33886131cca 0x252e2718bc50f46 0x1fa44f78bc90e31) (w 0x252e4a587e8936f 0x337419e8e831aa5 0x57433a85b7136e 0x1d9c1048162936f)) (q (w 0x3ef43c8894b136e 0x5dc3f788071076 0x1f820b1cdad04a6 0x76466f425382ee) (w 0x20ee81386708fdf 0x1d224a5ccab0815 0x94c1848163155a 0x1f4a129c16302de))) (q (q (w 0x58c0bb825312c2 0x58c54d88068fa7 0x5dc7df87d304a6 0x252c56e425384a6) (w 0x35b431d86090caa 0x1d22403c51d0ce2 0x58c3e98253115a 0x139c5d841638f8e)) (q (w 0x1f4e0638df684a7 0x21d2456cdad0e9d 0x396a43ac28301f6 0x19e43f249b780b6) (w 0x34602d80d093df 0x58a02dc05b1281 0x36b43eb4a0189f6 0x2a6e7e987e0945b)))))) (q (q (q (q (q (w 0x3fb257dc63513dd 0x102a587c3ab092e 0x286c4fc4b5788da 0x1f624fcc28d0c12) (w 0x1daa50dc7e51a56 0x304c3ec4b5999a6 0xeac24b8f6e9793 0x20e641c8fa6892f)) (q (w 0x3bdc3c58beb0e5d 0x35c065869e9a23 0x1e2c37087609aa7 0x5a4086811f018e) (w 0x3c9c5108a011a22 0x34460788d449443 0x2e7e0db8b9f1d1d 0x36fe2ce839707f9))) (q (q (w 0xb9c1978ba11169 0x2e4a5d0c649051a 0x35c0334dcd85ce 0x2f5c08f812308ce) (w 0x384e083849b0766 0x141441c8bc50866 0x1d5241cca0103c6 0x2f144bc82951a22)) (q (w 0x39c444589f308da 0x24c47d58f070ec6 0xba45f5834f1d36 0x20e43a887530c92) (w 0x288450084fb0926 0xe243ec8afb0712 0x344651087769073 0xc2465a833d05ed)))) (q (q (q (w 0xd6c27d8493106a 0x1b472e42f78c92 0x344417b87e09c93 0x34bc70942f79072) (w 0x78c31a8d7f05ee 0x2bec3b088391402 0x1dda17bc3890fb2 0xbda41cc78b1d4a)) (q (w 0x21a43bc42f789c6 0x2e843384d7f8ed2 0x35fe3298d7f1c27 0xa3416d8e3111ed) (w 0x3d145d0864905ce 0x288450086350eee 0x3f6474c42f785ee 0xbdc57d4a21864a))) (q (q (w 0x6341c2888c85ef 0x22363108b3b0a4a 0xbda718c59d114d 0x1c7217bc16909c6) (w 0x2bea38ec6771eae 0x160c3b54afb89c2 0x275c7184e5d8ef2 0x3a7e0d1832505d6)) (q (w 0x15c444a802d0f1a 0x3a7c0164eb38a86 0x3a7e7598789112a 0x1872759c5790fa1) (w 0x2af418e828f101e 0x1e1a407c6530c8a 0x1dfa767c7890ad6 0x1cc2775c7870afa))))) (q (q (q (q (w 0x1cc2783c72d0ae2 0x1dfa789c7230b06 0x293a78cc7890ae6 0xbdc767871d15f6) (w 0x1b4c64d8e168e3b 0x16a413c8c790be6 0x2bee2b384c51e32 0x3a0c16d8e471f59)) (q (w 0x182c30c878b05d2 0x2bec1cb8ecd0a72 0x13ec249871d0b52 0x344417b85671402) (w 0x3ab41318c9c8e3b 0x28842b1879095f7 0x344438e88cd0712 0x329c5ab471d9402))) (q (q (w 0x2e2416582051b06 0x31e60698cc68597 0x19dc77884c119f9 0x194c17b8d110ce2) (w 0xb2c07d89468983 0x34c1858c79023e 0x159c50086490982 0x5f428f85231a22)) (q (w 0x1c7417b8a751882 0xb2c69d8a4e8597 0x384a165c2f70c6a 0x258452744c18ca6) (w 0xbdc50082cb0982 0x1e8a165c71d1a22 0x1d52260c7df0ae6 0x102a4a3c75f0ae6)))) (q (q (q (w 0x212c5c486d3083a 0x158c260441d8b52 0x13ec24984c5083a 0x10761658d1105ee) (w 0x25843b380d30d95 0x31c71b46cb831a 0x19cc6da81c70612 0x1d9c39a817d1562)) (q (w 0x31c7cc484b8c22 0x2ac63088db50ce6 0x20dc36589611095 0xe5c7668e930a72) (w 0x344417b8567083a 0x280416585a90e3a 0x3bd40e38212883b 0x68c77f831d116a))) (q (q (w 0x2804165841d05ce 0xb2e68882f70ace 0x3e8c58a441d8712 0x3e410c8ff918f6) (w 0x34027804112ea 0x337c79188cd0c9a 0x1b2e0e782e7051a 0x212e52b84c50abe)) (q (w 0xfbc59683eb0919 0x11bc0738ff91ff6 0x295c173864d0d96 0x13ec249841d1096) (w 0x1c741ad82f70ace 0xb2e5008d110596 0xfae3c685710f11 0x57478380fb1829))))))))) (q (q (q (q (q (q (q (q (w 0xdbc5f58c471bce 0xb41cb89d31976 0xdbe1748567112a 0xdea05ac0b501e1) (w 0xb647188a1f0402 0x47c07d8be11116 0x3a0c174817501a6 0x4f46a243ef8b6e)) (q (w 0xde474283070c1a 0x38c411182010526 0x2f8444582d919fe 0x4f61958e8305d2) (w 0x35142308d9f0939 0x3ec7e780fb0926 0x16dc1f78f07027a 0x274c65d863506de))) (q (q (w 0x159c44a802d072e 0x280417b8d110596 0x15040c68ab0827b 0x274c65d832b8a72) (w 0x159c44a802d072e 0xb2c17b8d11027a 0x42c358413d9402 0xa9408f82a1050e)) (q (w 0xdbe312830b01a6 0xdbc78380eb1b69 0x78c00781a51c62 0xe5c4e98cbb14d6) (w 0x159c6888895005a 0xb2c09e83eb02fa 0x4921f7ca0105ee 0xc2c069836f1f02)))) (q (q (q (w 0x186c1f982a68617 0x11845de436f8506 0x19241a9861d1d1e 0x2cd4171441d8ca6) (w 0x3512246c60d0c26 0xdbc0be848d1dde 0xb8c7868214891b 0x3407d8055039a)) (q (w 0x31c072811f024a 0x182c30c852f1b6a 0x3d1c0e3848c8d63 0x3c1c3588e31031a) (w 0xfbc0f18a6b0616 0x189409e83eb02fa 0x34441cb89d31976 0xbdc44a802d0ace))) (q (q (w 0x367a246ca010596 0x3424e81cd083a 0x31c6a2846108de 0xdbc24680fb023e) (w 0x16dc3588e31031a 0x3c1c1f786250c6a 0x4f41f5817d0616 0xb41cb89d31976)) (q (w 0x124c2b38d11112a 0xb2c50081e314d6 0x274c65d832b05ee 0x280444a802d072e) (w 0xb2c68882f70ace 0x3eec1a48fb8827b 0x1e342bc87868617 0x28041c48fd50657))))) (q (q (q (q (w 0xb2c17b813d1a22 0x84c11e88b486df 0x297211ec2e71bc6 0x8f40cd8aa112c2) (w 0xe24173828d19be 0xb2c17b856706de 0x2804688813d039e 0x7d40d18388847b)) (q (w 0x13c79183888597 0x33ac21182cb079a 0x344409e823d1be2 0x408a09ec4931402) (w 0x8f6177817717a6 0x1cec3c38d670ea5 0x3a8211ed007047a 0x51428785f90b9a))) (q (q (w 0xbde1338d610c26 0x17e41b7c4410815 0x358417b837f0496 0xc9443882670caa) (w 0x1e24440877e87df 0xfbc20ec73b0ed2 0x8f60bb823d1d5a 0x1d7c3ae8a0d0ea9)) (q (w 0x1e621f7c7370ea2 0x1d1a246c73d1ace 0x40e2358d0070c7e 0xfbc24686b11ace) (w 0x388a1f7d0070c6a 0x1ce439e83ad0682 0x31a4396448d8e8e 0x12343bb86030682)))) (q (q (q (w 0xbc454e830906ae 0x401c0b1820906b6 0x411211ec23d07de 0x18d46c484df17ca) (w 0x5dc246c10707df 0x19547b584f882ef 0x180e438883d04ce 0xfba11ec1770479)) (q (w 0x2a4c59543ef821a 0x1ac633087730ed2 0x5de11e81770b49 0x215211ec6c70e75) (w 0x1b1e0b18177133a 0x1da4365c3292065 0x195430886750d8e 0x5dc2d4866d0c26))) (q (q (w 0xc9420e46c782c6 0x184c5fc86750d8e 0x58c0bb85a90cda 0x40bc7be8516883b) (w 0x323c427825109be 0xc241a0836702ba 0x16a433686550cea 0x1dac81d87508d8f)) (q (w 0x215436387390eea 0x19b43098bf9041e 0x10740b181770b52 0x9440ae902e8d8f) (w 0x1c761a08c8f06ce 0x1dac425c3ad11fd 0x3d4438e87390eea 0x1b1c507822d070a)))))) (q (q (q (q (q (w 0x19545fc820f083a 0x19d433683090c26 0x5de0bb85a902c6 0x1cdc67388d12051) (w 0x4084811441d8e76 0x5dc0b1820f083a 0xaa42d486ca8d8f 0x2edc32a86130c22)) (q (w 0x1dfc81d87528d97 0x1b1c5db86130d96 0x83c0b18177083a 0x1e1c609877e883b) (w 0x10746c28cf70e3b 0xeb46c848ff82ee 0xc94309877f045a 0x16a41548bb7047a))) (q (q (w 0x8b6107841d11fe 0x8b43c486cb0d8d 0xc94354423d82c6 0x1e2443e8267047a) (w 0x361a116c177045a 0x1cdc1ad83091a2a 0x8f60b1822d15de 0x8f48108e210ea9)) (q (w 0x1f3a11ec20f045a 0x392a20ec75f1ace 0x258442a46a99f8e 0x8f61168163047a) (w 0x8f44c884390459 0x42c590417782ee 0x5cc0688123071e 0x35e44258bc90e56)))) (q (q (q (w 0x1f6400e879d00ca 0x8f4104822d02ee 0x25845074177841e 0x58c116823d02ee) (w 0x32620bbc163091a 0x117c3a7422d897e 0x8f63a587450b5e 0x1cdc7698beb2051)) (q (w 0xe3e3a3873d0e76 0x1b1e3c386eb0ea5 0x16bc5178d470ecd 0x2efc3ce8a750d8e) (w 0xe3c0bb8bbf083a 0x107656b885e871f 0x18fc3bf46c79e3a 0x1f645df86c70d97))) (q (q (w 0xe3e0b18177071e 0x1dca11ec23d0e79 0x8f4553877907be 0xc9431a8a9d05ca) (w 0x1bfa11ec177177e 0xe140ae853d0562 0xc944dd884b16d2 0x61466e43df818e)) (q (w 0x2f6c33d8a17067a 0x1f8477483df0f46 0x169c31a823d1ada 0x58c1c78325107a) (w 0x1dd211ec177177e 0xb943108a870fa6 0x2efc1928a9d0f9e 0xf7e3cd874702ee))))) (q (q (q (q (w 0x1dd407d8e8315e9 0x16dc0638df70242 0x1e6c03283df1ada 0x19d4304823d0e8e) (w 0x8f61c7832510e2 0x20fc52584eb1cdd 0x28bc3c843df8ca6 0x1e1c440876907be)) (q (w 0x1cec3c4877f1826 0x58e1c78163047a 0x8f60bb8bbf0c7d 0x1cf43cf825517b5) (w 0x8f60b18177047a 0x20d4184816706d5 0x25843ef438f84aa 0x8f43a387db071e))) (q (q (w 0x22b20b1c17702c6 0x22b211ec73b0b5e 0x1d0c39d823d083a 0x121c1fc423d827a) (w 0x29dc80f8fb70756 0x10e425f86531aca 0x403409e87430b46 0xe3e0bb8163047a)) (q (w 0x8f41c78eef1909 0x5dc0b1813d0e86 0xe3e09e87c6847b 0x1d9a1efc5af0f15) (w 0x824781441d9b5a 0x359c1ef841d1b5a 0x28f4063900d047a 0x5dc1c78163097e)))) (q (q (q (w 0x1e1c2d78a2c87bf 0xfe21efc17707be 0xf7a20ec403008a 0x8f611e81771536) (w 0x10ac28884df13dd 0x102a1efc6350bbe 0xe5c73e8e6f1aa2 0x184c33685b5097e)) (q (w 0x40343f083df17f2 0x58c1c7823d097e 0x3be4396423d82ee 0x31c6b3875f0412) (w 0x58c25f8747147a 0x1f140bb8fcd0f9e 0x1d7a0bbc13d047a 0x184c4388c3f1eb2))) (q (q (w 0x8f43e2817717f2 0x1e221efc163027a 0x321406383df1bbe 0x58c11e87c502ee) (w 0xe4441d4163827a 0x1e120bbce11064a 0x8f609e816307ea 0x20d41848ae70a49)) (q (w 0x2a0c22243df8c4a 0xa1440f833d07be 0x21f42ea865087bf 0x9e41ef8a811d36) (w 0x1116517876a87eb 0xa6c249887d0ffe 0x18fc3cc45a3933a 0x29321fac5a307ea))))))) (q (q (q (q (q (q (w 0x4344ce8b6b10d2 0x168e291816307ea 0x17746bf8e9b0ea1 0x1d9c510877c8b4f) (w 0x19463ff87508b5f 0x16bc3288a210889 0x21f424985a30b4e 0x8f40b1852307ea)) (q (w 0x91c14c84f887eb 0x21f45da82211dfa 0x58c13c851f0926 0x180c7564299884a) (w 0x3624787889b0532 0x9e41fa859f08a2 0x1c7411e81630926 0x1e5a11ec23d091a))) (q (q (w 0x20b214cc13d0c7e 0x36b414283df1f16 0x1dac22f877887bf 0x34c22f872287eb) (w 0xfd4780869b15e2 0xf7e1ef829b1502 0x11163aa845f0ec5 0x111473f9043150d)) (q (w 0x1434310810d16d6 0x27e4006445f827a 0x295c6b5887101ce 0x11141728b3f1fb2) (w 0xf7c22f8a9707ea 0xf7e09e82990a1a 0x14341ef82530fad 0x40aa14cc13d0532)))) (q (q (q (w 0x1f321efc13d17d6 0x4f41ef83f59b5a 0x1b84821862687bf 0x4341ef875b07ea) (w 0x39c41fa43df827a 0x58c24983df0ee2 0x2b8a1efc23d027a 0x3c0a1fac9a31aae)) (q (w 0x5da222c13d0a1a 0x36b42224177897e 0x28f406383f50306 0x58c1ef8299097e) (w 0x34d214cc23d112a 0x20d4184829b1a26 0x1da40868ab487bf 0x104c1ef87531742))) (q (q (w 0x194c41088351476 0x39dc222c13d0f0a 0x8f60b1823d0532 0x1a8a14cc09517f5) (w 0x117e60385250036 0xa6c5e48a790f45 0xe3c1f7835b012a 0x2932246c23d02c6)) (q (w 0xd6c1f7848d0532 0x123611e8163071e 0x25414d8a3f0265 0x1d9c5da8d888a1b) (w 0x123428682990266 0x8f41c7835b012a 0x2c34286413382c6 0x20d451c875d0816))))) (q (q (q (q (w 0x4cc3eb82991712 0x8f41c7835b012a 0x641f0413382c6 0x8f44b081328033) (w 0x293c04a8bb48267 0x21442918d8912c2 0xd6c0b1813d0266 0xecc6e04095847a)) (q (w 0x126a099c5490a8e 0x3632085c10b0766 0x3b444643e188ce 0x1d8c41a89cb0662) (w 0xcfc11e44678fd2 0x4cc0658dde891b 0x58c0f18c070326 0x225411e86350c42))) (q (q (w 0x2543f0848d012a 0x1d844fa87768267 0x149a286cddf018e 0x18846ef80c71566) (w 0x1df43b382e7051a 0x58c24681330a1a 0x4ce11e8095112a 0x123641a830918e5)) (q (w 0x377c1b3829f0a4d 0x25444a862102ce 0x119a286c133047a 0x38e4310835b08be) (w 0x2b4a22fc635156e 0x3bbc66844678302 0x1cd40b983670612 0x12343be87671b9a)))) (q (q (q (w 0xe3c099850d08be 0x225411e816303c6 0x8f44b087d1012a 0x4ce2508bb6812b) (w 0x38c211ecad70a6d 0x203222fcbf90c2e 0xd7e40f856906be 0x8f41ef83970efd)) (q (w 0x117a1efc133027a 0x1e8c246cebf034a 0x36b414d83df0f22 0x1d9a1efc38f0c7e) (w 0x4cc09e823d1736 0x68c22f86ca827b 0xf7c1c7813d0ea6 0x4f61298163012a))) (q (q (w 0xfac0168e9f0919 0x2541c78133027a 0x16d437a413d82c6 0x8f63f488211d3a) (w 0xd7c0638c8514e5 0x19a1afc2bf103e 0x32c06b82591f0e 0x59c6ef8db906d6)) (q (w 0x8f40f188350612 0x4cc09e863f06be 0x1f9404a8163071e 0x1e8a11ec13d12c2) (w 0xc240638835190a 0xe3c31f8c751bbe 0x32145ac875484b3 0xe3c31f82591dde)))))) (q (q (q (q (q (w 0x58c04a823d12c2 0x33c4201413d827a 0x2fe473e846f1c92 0x159c01684bf072e) (w 0x2541c78133027a 0x3c8204ac7d902c6 0x58e032813d820e 0xf3211ec3491255)) (q (w 0x9662ad855d00a2 0x35221afc3890129 0xf7e30b860d0b2e 0x117e3398a950575) (w 0x123637b894b1169 0x3ad43eb8621150d 0xe3c1af80950dda 0x48c26f896a8943))) (q (q (w 0x1dfc39080651ad2 0xbdc1bf450d8e76 0x1434192887104ce 0x8242508853067a) (w 0xd7c1c7810d1d5a 0x2f54286835685ef 0x3614104810d05ee 0x2b8217bc35f071e)) (q (w 0x1e1c1ab8c970c42 0x18d417b86b119ee 0xbde1af838f1b0a 0xd6c4b08357071d) (w 0x1ac217bc35f05ee 0x33dc5b787a31bee 0x361404a83571e72 0x37dc3bf44a1871e)))) (q (q (q (w 0x2674250450d8e76 0x33dc77c87208943 0x361410484a10d62 0x5cc5b444a186be) (w 0x31c6ef84a08a6f 0x35d424742f785ee 0x19d411886130b7a 0x12861928b5310e2)) (q (w 0x168e17b835f0f16 0x31c5b78df70f45 0xd7c04a883d133a 0x14362d180c70a1a) (w 0x1c7a2d3ca0b0c75 0xb9439c876b02c6 0x58c39041b98372 0x3b40dc873b0efe))) (q (q (w 0x6e61af850d0b46 0x14360c682551c81 0xaf43f487a30e9e 0x168e63a8309106a) (w 0xd7c15f82f113fe 0x16be0dc835b05ee 0x194639c8fe90e9d 0xc246dc81671275)) (q (w 0x1fa428687a28d37 0xbdc34d883516a2 0xd7c2d786510372 0x22d42d342f7812a) (w 0x1c8c4ae879e8a1b 0x6e44b082f68b4f 0x41120dcc1b91dde 0xbde1ab8c97020e))))) (q (q (q (q (w 0x36141f786b119ee 0xe3c1af81b90c6a 0x31c77983f486af 0xfbe1c784bf147a) (w 0x11b41c8848d08bd 0x1834309861b0c2e 0xfd625f848b0922 0xd5e0dc835707dd)) (q (w 0xbc45a881571169 0x122c40d8a130c2e 0xfbe6c28593097e 0x6e41af863505ed) (w 0xbde1ab835b071e 0x25417b8eef07e9 0xd5c1c781b906be 0xbde1108eac8373))) (q (q (w 0xd7c1d2844115f5 0xe3c04a81b90b2a 0xbac6f98fba86af 0x2bec14c8e8b0882) (w 0xbdc47c85950926 0xd7c6c280950372 0x11403c4299871e 0x3eec74581851b9e)) (q (w 0xd5c1758e7f04f2 0x361417b88f90532 0xd7c1c780950b2a 0x11143c842998372) (w 0x39921abc2990372 0xd5c73f84a102ba 0xa6614c81b906be 0xa621abc42b1e69)))) (q (q (q (w 0x114457d42999b5a 0x10ac2ef43a58b2e 0x341e2806d0802 0xfd43c680e701de) (w 0x165c25f83a502ee 0xd7c1c780950532 0xab410a42998372 0x110407c826d1be6)) (q (w 0x3ab457d8ef50b8e 0x361417b88f90b2a 0x26ec304855c84db 0x3ab413685c70ce2) (w 0x9b66c282f711f2 0xa6463b88350fc9 0x38ba17bc29913fe 0x1df21fac2e70c9a))) (q (q (w 0x23e445a83f51a52 0xc246e1832f063a 0x20d4668877c888b 0x25417b8961088a) (w 0x6e614c81b906be 0x6e217bc1cf07e9 0x1bda0dcc2991dde 0xa6625f848b07be)) (q (w 0x298c809826d0711 0x159c1c780950926 0xf1456e426d8372 0xfbc2fc823b01f2) (w 0x114475686030b8e 0xf7e2b389e71b12 0x124c0dc835f074a 0xe9604a838f04da)))))))) (q (q (q (q (q (q (w 0xcac0b980c71019 0x3b41d289d102ee 0x124c0dc83df0532 0x2541c7835f04da) (w 0x66c72f828087df 0x32cc44c83c500da 0x297c17382f7001a 0x3bc1d2817707de)) (q (w 0xd7c1ef829901ce 0x6e42b3826d097e 0x5de04a8493071e 0x185430d8c430ce5) (w 0x9b60af8b688373 0x35b419281630e75 0xada140c17706be 0x35b20dccb1d0372))) (q (q (w 0x5dc1af8281037a 0xa066fb873a837b 0x19d42da85b7100d 0x6f40638281064a) (w 0xa0604a817706be 0x143214cc3a10a7d 0x2d141728bed069a 0x1cec39c864d051a)) (q (w 0xf7e0328d0c874b 0x6f407780c7074a 0x6f6140809506be 0x342058cab0c75) (w 0x39c07785b50b6e 0x35b433a86090caa 0x6f43bf832510e2 0x2540bb851d06be)))) (q (q (q (w 0x2efc04785a2837b 0x16a472a8ffe811f 0xa0628e8bb70b1a 0x2e4c38d8173011d) (w 0xd6c1af82bf05e2 0xa040de8a9b037a 0x5dc04a8309116a 0xafc17881b906be)) (q (w 0x5dc0de835b06be 0x6e60d58298811f 0x388404a89610ca1 0x3bbc0de835f011e) (w 0xa042d3408f837a 0xcc439e8309116a 0xa664b087a28503 0xd7c0478281106a))) (q (q (w 0x23e0bb8095037a 0x273c40582410429 0xa3c00688f90446 0x1da20dec60f0522) (w 0x2e6c6698241933a 0x187432682408503 0x1e440de8281090e 0x390c0998cc5101e)) (q (w 0x20cc5cd8eed123a 0x164428e81a30a76 0x2540bb808f06be 0x1ddc4ff87e48483) (w 0x203c1208cd30503 0x68c77681330a76 0x23c2c8891d06be 0xe9604a81770a3a))))) (q (q (q (q (w 0x19ac140864d0c39 0x24740d181bd0a76 0x1cd2140c51d0b22 0x31c08689ff02c2) (w 0x121c1408eff0eee 0x4cc40783a501da 0x14ec776891d1c86 0xd7c2c8851d0346)) (q (w 0x90404a8177011e 0x33c41e283f8811f 0x284c73e80e7001a 0xd7c0d5838f097e) (w 0x163c29c82cb0b6e 0x147404781f5072e 0x1eea047c09502ee 0x1f643f0879d0d9a))) (q (q (w 0x2563a487770fca 0x5de27784bd0959 0x55c2ad88d70445 0x383430886590cb6) (w 0x9061a785c31422 0x15e43ce88410fa1 0xa063f0886d0b06 0xb2e32785670482)) (q (w 0x1f1a1afca351b51 0xfe43b084bd0102 0x14942938385031e 0x5da1c7c7bb0a42) (w 0xe9632789870c26 0x119426a8bf30f59 0x1f1c49783ef8fc6 0x1d241c787d1074a)))) (q (q (q (w 0x2d3c21583c106be 0x1ddc3dd87e50596 0x3a94583837e86bf 0x1f1c38984ef030a) (w 0xe3e1a7842d0862 0x63c1fac0810ec1 0x1f1c3a487d10a4e 0xd7c1d285970b1e)) (q (w 0x9441c7879d0782 0xb2c3f085e1169e 0x1ddc3dd87e50fb2 0x20475d81fa8597) (w 0x2c743ce818d00ca 0xbdc58b80ed0e92 0x13543b0872f0f5a 0x11946078309061e))) (q (q (w 0x1eec50d87e31602 0xd7e3c587d90fca 0x1f8c60788fd0ec1 0xd4c6fa8837059a) (w 0xcf40b783670612 0x1d242c4879c871f 0xa042e18a7f16c2 0xe1c1dc87ac888b)) (q (w 0x300a22fc525070a 0x117c3e88eb1059a 0xc3c3ce87610e5e 0x2c041a98b63181e) (w 0x22bc34586110fc6 0x193c2ee85c3185a 0x12363f284ef0fb2 0x6460c882e70425)))))) (q (q (q (q (w 0x1f8c48e8353157d 0x16440c88761181e 0x6460e784ef0a3a 0xdea250c48d1535) (w 0xb945088a231202 0x1f943ec834f0596 0x38943d645278eee 0x1a7402c86c88b47)) (q (w 0x31c06d80cb0f5a 0x169e0b3811f0246 0x73c0d082e70421 0x2a6c2f0874904a2) (w 0x48c24680550fc2 0x1abc15e45af8fb2 0xa340e781a105ce 0xd7c1c780808c07))) (q (q (w 0x1d2425087c71536 0x1f6449e8f230f16 0x79a328c7bb0fca 0x1f1c54d835f071e) (w 0x1f943ec878b0942 0x16340f3435f8f76 0x193c1af82cb0482 0x1ddc3dd87e50fb2)) (q (w 0x1f842168b4e83cf 0x2ddc34180f886bf 0x128631187ac871f 0x1a6e06380fb1a35) (w 0x6a43f1832f11ed 0x1a6c3288a470c3e 0x1eec3f287d9088a 0x5f45b4469d851a)))) (q (q (w 0xb94173878b0e92 0x1f8a34ec0c70d3a 0x3ec80886510c3e 0x5f403281231536) (w 0x1f943ec82e50f16 0x281c3f7825c8d47 0x1a8c48789f106a6 0x111434e8cd30e92)) (w 0xa343dd87e50fb2 0xd3b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,1013416031312748701),(2,220453289377796),(12,3837251568588701106181),(14,16979255381),(18,98967322140813),(22,131956832010345),(23,76171182104311845520310405),(29,531481937546764295),(43,47831507533831),(45,29139809861637),(51,21762140573662811898560516),(62,109962438246537),(63,1080987069898621072),(64,1026920227353051177),(71,16980287575),(73,53199193144125146398785671),(74,38085295847947775766872104),(78,9408924967160811806901),(88,105558955434037),(90,810733705236750468),(97,117661972979867),(98,7748447747163028619411),(104,22542136090629),(110,562996688168853533),(112,25389360799403214108672004),(122,116560313417877),(124,1071984270166769830),(126,216055578411012),(129,1024092),(133,56631157776391),(135,47832917008403),(137,4353823444802960957447),(148,1126021967331434643),(153,1139543212245557417),(157,900783704128659541),(158,5838708744),(162,8412688192243150454984),(164,1139537711398051893),(171,8892375605650314944687),(176,35736074240020),(177,47833655091229),(182,85771571437601),(187,77078097811945002739769542),(200,347126400362964459418898250560641092616257),(220,8707894651364685815941),(222,4706091024656324719862899564380292),(226,2109623154869799301617614323761156),(243,311995952586066835296848617513),(248,123160269340877),(250,1040457422299799716),(252,64874877435942),(260,139102516584605),(263,126457260343401),(278,9335137992516583399625),(286,9224241334949502181530),(288,77078097884011944035754167),(297,8523669591),(300,609138438975003871660595593416),(301,33852616394542751668109321),(302,968374535333134468),(304,102266461036689),(308,1085469776657350801),(310,40134926114836),(312,106115355779217),(320,1080990918591832169),(325,1992482575180009357316),(332,1144024262353944641),(336,32988905898004),(340,139104396026044),(341,40134120751121),(352,34088551759894),(356,531454996156563478),(357,72542670187607533938196534),(364,855785096552431766),(368,1148540514956067020),(379,1040435979809628329),(385,100067639189659),(386,1108009767241474203),(389,574474000815771167788012716168),(393,563003286044188704),(395,9408852893623251181725),(399,62129387085897),(405,1080989267780247616),(411,1135012671898681519),(413,1135011022027219100),(421,140200686117036),(425,140200551833772),(427,14026678345),(428,628947895979257966596365402260),(431,131948375449673),(432,76472380379407893694480530),(439,1085491219885859020),(452,139103724535895),(453,9408979023553701355727),(455,631419546256445733528854118550),(466,77077323003650213278130359),(468,4706083592785844875715963922743428),(476,968391031027835037),(495,47833655091220),(496,64877494984723),(501,1080990367291875392),(503,9298190455675271676001),(505,1031441426750709781),(506,1026874047126208553),(526,8560262142083443753095),(538,450399000030494729),(540,1144006670167842856),(541,1013431976446255305),(546,9408879935014305194089),(558,56631627276329),(559,64986441232769921149870153),(562,16912384092),(563,8302034751047320445073),(564,1769961938194423826),(576,8560226109437932273733),(577,563005484463366173),(582,4888617852484245873429619705430081),(587,40878466961410817091843827611260608562),(588,3579091728801565245449),(589,51682885550102),(592,1736821),(597,609138438938087863865838977175),(599,999917878962077846),(602,1013428127551529110),(608,1144040762612105321),(615,5071174397523272421231499501068471),(619,52231030439956),(643,3579082729299831693367),(646,139100369043621),(657,126459139653737),(659,58337349085277872106160182),(660,8560320698775210991749),(661,563007134804508708),(664,9335101965918789083324),(667,328798509677649940),(677,74357129229057801099329671),(687,118761551470739),(689,8523620439),(692,32989040254996),(695,3800484171886811750438),(721,123709487620180),(723,14942831009362306318340),(727,2509126508080008959549694246198722429968449558),(746,1148541613930717359),(753,508963937866752041),(766,68725651431484),(768,6510272582),(769,631419242253950260462308360325),(787,1148524019999645856),(796,1035941177416278183),(797,139100369043628),(798,8523276341),(799,57181517570121),(808,453140763806377482027803656278),(820,55617266090229096805867612),(837,140203706269886),(838,9335079421529151479956),(840,213856219611140),(841,1085498917339742412),(842,216055242866692),(843,57181517307945),(844,68725181480989),(845,10134659169),(846,567031853027240399506051350601),(847,224851335888900),(848,9224412492627606724791),(850,743151115872550920),(852,4787215711311954991283090314657960),(857,55617340012335922936791142),(858,3186983),(860,1144000075715485717),(862,3350823),(863,69826572197929),(864,1040453574143418569),(865,1769944343860633618),(866,1801487135586017298),(873,9335137989218249908424),(874,77077839584557265688633541),(875,3219781),(876,3252551),(879,1008892086827327573),(882,57181383336009),(885,522474738158051369),(888,47833118335029),(890,140202833862860),(892,1134992872366907445),(893,125357748199465),(895,1139516821214789792),(1014,35738154885149),(1015,8523251547150365376647),(1016,1080990366620786742),(1017,46732801212438),(1018,9076653868811761819798),(1019,6936804533563372576901),(1020,69826907979831),(1021,8523595831),(1022,631422266376491898638158921885),(1024,69823140833611887920095368),(1025,46733271162933),(1026,9408812373322977894601),(1028,8523620407),(1029,1071984270166614182),(1030,47832447057940),(1032,140203706269907),(1033,8892362091552025682056),(1034,102265387180181),(1035,8043501078399339872396),(1036,51682885394454),(1038,531458844581601302),(1039,47832917008437),(1040,17114833132),(1041,522468140149022740),(1042,9408852906269715611798),(1043,47834259308599),(1044,47834460635191),(1045,7969952822025367494789),(1047,1035932930072174726),(1048,105015844151468),(1049,9335083949870810767524),(1050,17114833084),(1051,140204713058533),(1052,1148557008099082294),(1053,1139529467276329148),(1054,140204712665269),(1056,8523427204579471057065),(1057,74357498236005668642955430),(1058,8523368657784919367830),(1059,46732935602212),(1060,972894631594926281),(1061,3837386685926861209641),(1062,9408852905719019782279),(1063,69825297129527),(1064,1035953273654026336),(1065,1040446),(1067,106115355779241),(1068,30240126828564),(1069,30240126607365),(1070,972894631259349140),(1072,105007722922016),(1073,8523595838),(1074,7932928714643804070023),(1075,959370087072440467),(1077,968384434159108228),(1078,16107503721),(1079,9076626847213796114495),(1080,139104999710901),(1081,123709488275604),(1082,9408695262688422813719),(1083,950368930701697046),(1084,8389099573),(1085,139104999612573),(1086,139104395731118),(1087,9408979020804653899959),(1088,463918595274367017),(1089,139104395829436),(1090,7969952819276588228755),(1091,69822882502625414171771012),(1092,9334881264245931221140),(1093,7010591510958125162646),(1095,47834460618772),(1096,950360688727212182),(1097,1139534415481462938),(1098,131956832239721),(1099,382843355748802580),(1100,8523301086745796616327),(1102,7932928714643804045462),(1103,72845197092194933510815880),(1104,68725986730013),(1105,454896551270359060),(1106,508942496047562769),(1107,8560320698775009566884),(1108,9076816018191502762162),(1109,468418346611146793),(1111,1148557009711120606),(1112,76171182117838041390874820),(1113,623994324093810174514053849224),(1114,139100905971886),(1115,563013731605815325),(1116,522450545815232548),(1117,572010484829143110),(1118,9335097462319832735945),(1119,9335097462319832735908),(1120,9335160511064274591891),(1121,531458844581601318),(1122,139100905914525),(1123,47832446869511),(1124,100617327853740),(1125,9335160511064878760114),(1126,9408979020804250853545),(1127,454910296507981865),(1128,8892344059559383851165),(1129,8412616123095850721344),(1130,869291495843684413),(1132,1085498367650955437),(1133,76171219038349435975893196),(1134,140204578291884),(1135,562985691106377760),(1136,9335137996365947740328),(1137,10133700616),(1138,98966516178965),(1139,869298094524981415),(1140,76171219038349435975631020),(1141,454903699237011497),(1142,53329065590801),(1143,9076816018191838306482),(1144,563003285440045109),(1145,10133700628),(1146,8412616117598292582454),(1147,846777897297813668),(1149,12818833526),(1152,106115557138606),(1153,103915996954781),(1154,7084401004151520624668),(1155,8560320698774472466596),(1156,4280027468455894876180),(1157,900805693085909013),(1158,981901830581199045),(1159,828761849185280148),(1160,46732801359908),(1161,46732935602208),(1162,1130533811484336284),(1163,71333560125763489279221905),(1164,1148557007093506231),(1165,92368641007625),(1167,887272903971323924),(1168,105563586043937),(1169,53332488675357),(1170,4827785482278566801817606686490711),(1171,887272904441110610),(1172,30238717313031),(1174,9999482902),(1175,140204712976577),(1176,1148557009711120574),(1177,1080963973643952151),(1178,118761551708181),(1179,4353823453049633685526),(1180,8560320698775009263749),(1182,1148524020133961878),(1183,9408947493957323702462),(1184,29139205685253),(1185,454903698095939622),(1186,62870636653085369849487502),(1187,1035937877538447412),(1188,1031443076219117701),(1190,9224480046622218576019),(1191,42374031015688258422173376107834196137),(1192,562996686222671901),(1193,9076811516241478590614),(1194,9298023808193998979227),(1195,292766963879641105),(1196,7084252354570109820981),(1197,623979815286658158755778363540),(1199,68723839205405),(1200,8523538497),(1201,68725181423645),(1202,1085498367650930864),(1203,13825794191),(1204,468414496642506790),(1206,7121298997548305088657),(1207,819740899793092629),(1208,9408708775686396182673),(1209,4612208482718910226452),(1211,9076879066384309231657),(1212,14362534021),(1213,6936754982421794029713),(1214,77077544414117043620905126),(1215,594283459296003503592200994960),(1216,74357239914028594649227462),(1217,1040455223679312073),(1218,972895730301067411),(1219,9408965501208202059959),(1220,74357239909522245437104278),(1221,109960826789897),(1222,106115557081245),(1223,65289853477490068022427795),(1224,1148557009375125685),(1225,9076694401758298259591),(1226,8264708866751091703860),(1227,1144046262788087982),(1228,8781695141208258961583),(1229,91817140617319),(1230,8523538487),(1231,9408924951217289207968),(1232,7121271975400449507485),(1233,1013428677173125280),(1234,8892344072205848141984),(1235,9076870067985173766183),(1236,9371815281487770419216),(1237,508963937397014545),(1238,77077507372001861825790112),(1239,1139516820946329748),(1240,9335137974922451017888),(1241,8523251547150365376687),(1242,531476438915145747),(1243,1842020079101992969),(1244,7121289990349184565393),(1245,16980402364),(1246,9408708773487305965734),(1247,846777897163235461),(1248,562997787881611284),(1249,126457259827241),(1250,819750800968704151),(1251,105014636109975),(1252,1139548160853319868),(1254,463918595878494230),(1256,1080989265364328476),(1258,9408911461310067622054),(1259,1022420481855627428),(1260,1022418282630906004),(1261,8892402626148500578480),(1262,9408852906269715513494),(1263,8892371100950437871782),(1264,8449626707038779580580),(1265,1085473625350774944),(1266,62127306309649),(1267,131956697530473),(1268,8523224525002509566087),(1269,869299744128032949),(1270,8892199939423304261792),(1271,17046618206),(1272,8449437547608159715461),(1273,9076874545743393079471),(1275,9076626847213997645974),(1277,8523251547150365401238),(1278,109407246131222),(1279,8523358263),(1281,9076816013242291151026),(1282,68725181521949),(1283,9408668240540769550486),(1284,6936718953624775065733),(1286,3800484190580187258921),(1288,1148550411634352305),(1290,7969961829224622252167),(1291,8855337954475728314409),(1292,116558702747783),(1294,8892375604550803497161),(1296,9335137974922383892649),(1297,9408879915221015519407),(1298,9076870068535266418886),(1299,7969930299079092404295),(1300,9408947495606255337644),(1301,131954817966121),(1304,8389435452),(1305,8560329705973257527462),(1307,8892402627798036652237),(1309,1139548160786202828),(1312,77078282130749907755303060),(1313,126459138875433),(1314,69217792390001096586739844),(1315,9408668240540568223894),(1316,69823350931488),(1317,1148555358832615596),(1320,9408924974859943280809),(1321,139650191073343),(1322,508942496181780497),(1324,824258248953725061),(1325,1080989266974941236),(1326,1144046262049292393),(1327,1080989267109158966),(1328,1144039663100477545),(1329,131956697792617),(1330,1026930678417924150),(1331,1026937276695650388),(1332,1135039062794535017),(1334,16913301621),(1335,1085491220154351823),(1336,1148550411231887567),(1337,900819985864597567),(1341,68723839262749),(1342,9408924972110828724393),(1346,9335065917328413089937),(1348,68727262158933),(1349,846777897163571333),(1350,564557484216872355952596328596),(1351,68726456885284),(1352,46731391901704),(1356,1148557009710989502),(1357,16106659881),(1358,9335079425378516115624),(1359,7932969250889076744342),(1361,64875347238965),(1362,3691249684),(1363,531481937547026473),(1364,99516339626118),(1365,9076798001594171441302),(1366,508942496047636512),(1367,7121262956098378498064),(1368,76473265976262312763760676),(1371,64875347238931),(1372,9999671328),(1373,5704515603),(1374,77077581330138582339649705),(1375,1148557008100319422),(1376,869298094457921700),(1377,563003285440167968),(1378,4353823453050103586838),(1379,6980165702),(1380,846776247694557221),(1381,30239321489415),(1382,76775645023141754001875113),(1383,468396903785209861),(1384,3691249672),(1386,35737819283488),(1388,9408947495606255362220),(1389,122604070289470),(1390,117110136283270),(1391,959372835784401053),(1394,65289669037080275546341511),(1396,972894631594729629),(1397,972894631594729605),(1398,3837377677628564643848),(1401,3837386668332527419400),(1402,9076667383459068944534),(1403,1040481),(1404,9408924972109419585729),(1406,468418346611163177),(1407,40134926139414),(1408,16912384060),(1409,9408979010357816729772),(1410,7932996253789706584092),(1411,16912982132),(1412,138546250522709),(1413,103908211408928),(1415,574467049787510283661124100128),(1416,564565040962561218607280554141),(1417,981902929958609095),(1420,72846304000439192561197192),(1421,118209782145156),(1422,7084396500551491420308),(1423,16106987623),(1425,3099377301490935939078),(1426,869298094457921684),(1427,9076798001594171465878),(1428,6510329948),(1431,9408974517205159870566),(1432,68010047270111171421732997),(1433,508963937397039113),(1435,74357129233564152391712914),(1436,46731995906053),(1437,6913040420),(1438,468430990793433129),(1440,9408924972660920287408),(1441,9334867750697800335508),(1442,1139516820879220900),(1443,74355727132375417770270821),(1444,52229017075720),(1445,132504104681649),(1446,9408708775686329204905),(1447,16106979408),(1449,1139516820744863892),(1450,1040478),(1451,117112150016204),(1453,1148550411634589886),(1454,53332622778385),(1455,25389360799404313821626372),(1458,118211795779732),(1459,108312969494662),(1460,40134926139412),(1462,6913040422),(1464,1130504673687797908),(1465,9076798001593969721415),(1466,9076798001593969074199),(1468,968391031363379333),(1469,8560262142083443769477),(1470,7969952822025031950483),(1471,77078245480486929828659406),(1472,8191327264457543311495),(1473,77078319244940828349309135),(1474,7564011834922329342097),(1475,9408965512754818957487),(1476,140204713058509),(1477,7859141737249454276765),(1478,963856087936311317),(1479,8560262142083442728969),(1480,1144046262788169902),(1481,1139527816062607517),(1482,8265006101027963199541),(1483,1067478469435760772),(1484,1468220762355195943),(1486,4706088535477877643381044008779910),(1487,631406850764159570885124702247),(1489,1148538315999994054),(1490,1076486768202145926),(1491,122608969900183),(1492,119859250946199),(1493,981902380739747991),(1494,828762947890700311),(1495,1013428127551529120),(1496,8523669598),(1497,1035950524204638342),(1499,139105000104165),(1500,1035941177416278153),(1501,8892375604549595537584),(1503,131954818482281),(1504,77078356160951919358492856),(1505,131404995559591),(1506,508960090515644448),(1507,609131789255658050814481842326),(1509,9408708775686396280992),(1510,574474002033391393988452622470),(1511,53332153114679),(1512,51682885673015),(1515,51682885648406),(1516,68915560935102388437680260),(1518,619035913110468662295442718866),(1519,8892375604550803300525),(1520,1022421581367271574),(1521,1085497268072390820),(1523,77078356160951919358443701),(1524,609136019573626447386241253544),(1525,140204712665245),(1527,77078355922233101225754797),(1528,7121289991448763277457),(1529,125908511531209),(1530,9408839377876499710124),(1531,1031443076219551945),(1532,1031448024021876937),(1534,8523538517),(1535,1035925232349929606),(1536,8892393620598513279152),(1537,8449437548707872874653),(1538,8449437547608159789189),(1539,522479686094987300),(1540,8892344075504382976160),(1541,34088551882774),(1542,9224480049372071608498),(1543,8389140533),(1544,118761551708293),(1546,29139205857302),(1547,53329870954518),(1548,53330676203540),(1549,64383048396285856865034374),(1550,810712809817653303),(1551,1013431976379154633),(1552,1085491220154343625),(1553,972894630990553221),(1554,16321974479973672298790916),(1555,1085491220153893009),(1556,9076883578784056991945),(1557,9408884439714182586569),(1558,1148555360108077278),(1559,562985691240636445),(1560,65894021054729772913016965),(1561,8781695141208057897161),(1562,1148548761964372158),(1563,1148550411231813822),(1564,328801260268757000),(1565,70126147096801536703266948),(1566,139104060186781),(1567,139104999710877),(1570,8449581680390569533588),(1572,105011279749170),(1573,16108011625),(1574,9076770979996205965462),(1575,1013431975909269661),(1576,9076798002144061571207),(1577,53330676473904),(1578,562996687028019253),(1579,9335137996365948010660),(1580,574473397570472581674774593668),(1581,40134322077713),(1582,8892402627796626907281),(1583,47832447057928),(1584,118211795853513),(1585,72846340893922941463986312),(1586,65894021054729772913016977),(1587,1130525566757953671),(1589,1946337300),(1590,8302034751047589240992),(1591,1040439),(1592,8301904127413720400020),(1594,4362567735),(1596,74355690162291986120744989),(1597,626455393059973521956687487112),(1598,81919455436868),(1599,15435898981),(1600,22542136016913),(1601,382828510462582801),(1602,1031448024021803156),(1603,118761551200403),(1604,896281203543040082),(1605,138554573168781),(1606,1040457421158686884),(1608,4362526773),(1609,1148541614736162970),(1610,140201759989950),(1613,1139529467276435661),(1614,8892375605649106927791),(1615,1135039063399170237),(1616,9076798003793396162695),(1617,62871706577752443885592712),(1618,423386197420032007),(1619,9408924972659309617328),(1620,32989040255005),(1622,1049465172316979241),(1623,9408924972659376775344),(1624,4990042282019735149658621567631494),(1626,53330676531260),(1627,9076798003793396162710),(1628,72846340934460285912645768),(1629,1080990366486569012),(1630,69822882502625414171885704),(1631,7932955736241568268438),(1632,9408708772936610529430),(1633,9076748448252428738710),(1636,828762948898160788),(1637,71335072983970160288530573),(1638,91817140609094),(1639,64878098849862),(1641,1031424932129874068),(1642,56631627227177),(1643,8301958157414907936913),(1644,1144046262788145329),(1645,1031430430090764457),(1646,9334921800491338039441),(1647,8523251547150365376678),(1648,47834460635158),(1649,9408911461862038323398),(1650,9408924972660920205478),(1652,1564799),(1653,1040457421293019305),(1654,563013731605979196),(1655,959366236768223379),(1656,123709689569481),(1657,131956831232073),(1658,423386197889835030),(1660,139104999694510),(1661,3557007382),(1664,8449626711987856973988),(1665,75869171848198141246824608),(1666,391858251249393671),(1667,103912372183072),(1668,468396903785332753),(1669,15435964521),(1671,68725315903517),(1674,8523358268),(1675,4362256404),(1676,563003285574426644),(1677,6509740052),(1678,9408924972111030313161),(1679,950360688592978068),(1680,531472588476923942),(1681,10804977684),(1682,9335097462319832539309),(1683,1031442526463664276),(1685,1148557009375518910),(1686,139105000063037),(1687,508963939007602705),(1688,70124486754715918436475046),(1689,8560329680133324923046),(1691,70126147164364328548991125),(1692,9261373532570748764310),(1693,69826908004439),(1694,4612208489316315996180),(1695,1148555359436914878),(1696,64878098587686),(1697,15944260919304),(1698,1031441426750709908),(1701,70124486732196270763475077),(1702,8560320698774741164228),(1703,9076653871010986516646),(1705,224853684822022),(1706,9408979023553701093565),(1707,123709555335328),(1708,1085491219550249120),(1709,13355458647),(1710,30239925518358),(1711,954875284611965093),(1712,9335137996365679403184),(1713,81917307691044),(1714,57181517570118),(1719,1040433780786299047),(1720,4353895502397200211990),(1721,139102919237789),(1722,139101979844796),(1723,1013427027636912273),(1725,722988418703555085364703068164),(1726,33851730910282722201092100),(1728,47832446959624),(1729,9408979012556504359090),(1732,1085491220154327241),(1733,1324087979945549833),(1735,8892344070555641061533),(1737,7859258841836291661972),(1738,7859258841836291530886),(1739,1148538315932745878),(1740,531488533207490579),(1741,51682885427238),(1742,8486367020566025150528),(1743,139652338819167),(1744,14362787959),(1745,9408852905719624155286),(1746,1085491220154261664),(1747,123709488275652),(1749,999917878961823879),(1750,1040471),(1751,3763460089243790000132),(1752,123709689569425),(1753,1080963977402196022),(1754,124808865546388),(1755,4362256392),(1756,5839003656),(1757,3763315956463528099844),(1758,1035953270835454006),(1759,69218862422772157221511304),(1762,8523427186985136742485),(1763,65893393982524857099894924),(1764,8043627195132965789829),(1765,999917878961954963),(1767,8560118009301034123397),(1768,16980476083),(1769,954848888547090453),(1770,1067448230181314708),(1771,6778429481),(1772,2353007127723338360050846808580102),(1773,35062686146492527507054613),(1774,5838733332),(1775,5839003668),(1776,11073806437),(1778,74357498236005668642668679),(1779,9408668240540165546134),(1780,9408965508355497320620),(1781,7969952820925856006277),(1782,810733704968315012),(1783,9076870067985174806567),(1784,1071983720276615337),(1786,1148550411634647206),(1787,391853303446970388),(1788,122601385664567),(1789,463904850171043881),(1790,1342316552),(1791,4899110929),(1792,56629010030633),(1793,3691151377),(1794,1476534280),(1795,46732801130504),(1796,7121289988699581685929),(1797,1013428677374386321),(1798,1148555359906750654),(1799,3691151368),(1802,531488533543010323),(1804,609121814252442988052010475540),(1805,65289853518020263967604868),(1806,108312298430598),(1807,454910296508121129),(1808,47833655287849),(1809,47833453936695),(1810,123709488275589),(1811,4362584112),(1812,67103352950426848959185046),(1813,35738289045521),(1814,69521536640073677309272198),(1816,8449626716386238996644),(1817,12818325552),(1818,1040449),(1821,1013431976244912329),(1822,14965989461),(1823,1112492474403037348),(1824,468414496642506788),(1826,47833521070087),(1830,3689727155044968611844),(1831,454910296508039221),(1832,69827377504309),(1833,1062975419631083653),(1835,7859159740101682143365),(1836,4161200181),(1837,224855966539780),(1838,1080973873946370102),(1840,8302034749948547039377),(1841,628946386445504106124769886382),(1842,9999933472),(1843,4612208482718910545949),(1844,7268863929742976516229),(1845,8892402629996791070865),(1846,131406270963909),(1849,12080291861),(1850,522474738158313545),(1851,139650862342208),(1852,77078097640790622163222678),(1853,72846304040972138493558980),(1854,120411020501188),(1855,1139516820744904864),(1856,74357498236005667501957255),(1857,106115691372716),(1858,74356059178275094828253334),(1859,9408924972109151125670),(1860,125352111046724),(1862,1148550411634647238),(1863,9408695262138332397718),(1864,1148553708893274166),(1865,9335137994714801275044),(1866,9408699766837807055016),(1867,9999400968),(1868,8892199942722308972713),(1872,139105066926284),(1873,62128917299273),(1874,1148557008100139191),(1875,1148555360108077246),(1876,1148555358832697527),(1877,9335052399928568315958),(1878,139104395632814),(1879,77077913403060406514606263),(1880,747666814893080676),(1881,15301746793),(1882,9408979020804318355649),(1883,1085497268072390852),(1884,3763527634444456624148),(1886,4706088545150464936051577227116678),(1888,69823436013043914066395305),(1889,8892344059559182409885),(1890,1148524020670898357),(1891,9408708772936878989472),(1892,9408852893623184072861),(1893,1085493419445690537),(1894,1085493417432424617),(1895,1035953271506542656),(1896,1148550411030290604),(1898,74357830281905344559308966),(1899,9408979010356273127603),(1900,1008905279020638229),(1901,959353042293014660),(1902,391858252457369607),(1903,1080962874132307989),(1904,1026919677798555669),(1905,8892393616748611764393),(1906,1067476821644779680),(1907,9408852893623049855133),(1909,1026930679089012800),(1910,1040457421158785193),(1914,132503634845865),(1915,5838905373),(1916,5838708756),(1917,9408852902970576699546),(1919,1031427681043259561),(1922,47834460594229),(1923,1080990364875956252),(1924,9408924974858399776943),(1925,8486511135754705100873),(1926,105015239254048),(1927,8892402623947866505385),(1928,6789163018732612681777),(1929,1080973872201539612),(1930,1148557008704356509),(1931,46733606707253),(1932,1035937878343753792),(1934,2080855),(1935,9371648620263943888981),(1936,1946337288),(1937,1040432131384615062),(1938,3136216737647807332357),(1940,8523251547150365376681),(1941,75564874335436931207626906),(1943,8449514115399096279176),(1945,224855832305670),(1946,7583957065),(1947,6678523091085048389780),(1950,1085491220154278048),(1951,1008892084880941089),(1952,8523792471),(1953,126451756892198),(1954,824251651749494888),(1956,1085491220153868433),(1957,58337681405931764137042065),(1958,574473397570472579475550011524),(1959,70126147164364328548991108),(1960,1031444175731146949),(1961,611612505554079163135789801636),(1962,6936804533563708219540),(1965,3763315956463528124420),(1966,69218825511269061470003365),(1967,40136536670225),(1968,77077913362524161107681449),(1969,1085493418036633764),(1972,1112516666678870180),(1974,74356280539203979342659716),(1976,1085491219751608480),(1977,8892393620597171101872),(1979,8892375604549595300013),(1980,628946084029577244935070228630),(1981,722992045481018437799791198212),(1982,1085491219885859022),(1983,132506252427473),(1986,71335183677961894102442152),(1988,139104999555229),(1990,9224371949235441213587),(1991,1148557008569901247),(1992,77078356178969069063225537),(1993,1148557009710866622),(1994,10804707336),(1995,53329065574417),(1997,1080995317645164711),(1998,15301681255),(1999,8560320698774204096645),(2000,88516524957716),(2001,626473529050466816413817823404),(2002,851279296895164548),(2007,139105000005837),(2010,1080956280015495196),(2011,1139548160786202833),(2013,70124818818631641123307656),(2014,1144046258022760553),(2016,1080989269927731296),(2018,1080962877890568244),(2020,9408884439714383716527),(2022,1080990365681262694),(2024,122608030015634),(2025,7583834153),(2027,1148557008704118973),(2029,40136536653841),(2031,1130507972356915350),(2032,10804707348),(2033,139104060465340),(2034,88255274563518880117227524),(2035,1139514072032591926),(2037,8560226109437932765193),(2039,1004420378071195782),(2040,9408924972111030116527),(2042,1148541615004565708),(2043,1035913683047981077),(2046,47832312840221),(2048,74357830277398995616235721),(2049,950363987329343654),(2051,126459139391593),(2053,954878033323925636),(2054,131952670482535),(2057,125357748715625),(2059,9224480046622621474994),(2061,5071211535724414080147698201575604),(2062,572010484829044787),(2064,125351305322537),(2072,42041724011789362381044231840839770301),(2075,9408965510005369086171)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a40638c6b0e5d 0x45408b800d13e2 0x1282351c28d01f6 0x13bc327865112a6) (w 0x3ac2250c7bb0fca 0xb443c587491fa6 0x128435182e505ce 0x1f943ec87d1088a)) (q (w 0x3f4c3c544a18f76 0x7640068115127a 0x1f843a48f9f0ac2 0xf0468e88410b1e) (w 0x12843e3869d0f3a 0x1f643e8851d0c9e 0x1f1a250c7bb0fca 0x178421682510322))) (q (q (w 0xb2c3ce878b0bbe 0x73c53e88411d62 0x1d8431281e70e92 0x1f4428e84450942) (w 0x1ddc3dd87e50fb2 0xf0425e8ec08323 0x369c3d683870f3a 0x1f642468b4f0856)) (q (w 0x9021c3c525070a 0x1f9432782cb0b2a 0x64431087770f76 0x18841c342cb8fb2) (w 0xf0403a8800870f 0x10b4219879d0e26 0x23343f08b4f0856 0xe1c3e38c0f0fc6)))) (q (q (q (w 0x14941c282cb0f16 0x1eec3f281e70e92 0x1f640c886210eee 0x15fc2be809483cf) (w 0x1d2204ac1910af2 0x1f1c02a80810c06 0x47c2d78123018e 0x45408b800d02ce)) (q (w 0x149c328878b01f6 0x188404a81e70ec2 0x1eec3bb81910a42 0x2b1a04ac7d90fca) (w 0x9bc1a941918aea 0xb6c3a48dcf0fc2 0x6dc0f785670ae2 0x18cc091854f0a8e))) (q (q (w 0x3ec34482d503cf 0xeac4c3878b02ce 0x193c628800d095a 0x7be41284ef1b96) (w 0xb2e30a816703cd 0x175c039859f1a95 0x2fd44f98bc304d6 0xb561a789bd0d16)) (q (w 0x185416a82cb0f15 0x3ec2a183bb03de 0x314400684ad0756 0x20942778dcb0c9e) (w 0x7bc667879c83df 0x18cc32784ad0756 0x333471441ef89de 0x13bc31983ab0952))))) (q (q (q (q (w 0x36c01b828a8597 0x181c55d811f0246 0x45c006800f03ce 0x59c16589dd01f6) (w 0x261c3d6878b0c46 0x184c30d846108d6 0x1ddc3278dcb03de 0x22420f3c4ef0c66)) (q (w 0x19461241ef8946 0x47c09180d90597 0x2aec0f784b701f6 0xeac1d881b702ce) (w 0x1ddc32785470a92 0x1d820f7c5730c66 0x57460a82d59202 0x215c763872f169a))) (q (q (w 0x87407d8be9062e 0x185432d8bf505ba 0x7bc3c5834f130e 0x12e425e87ad0f3a) (w 0x1ddc32784ef03ce 0x32c16541e78a86 0x152408f81230762 0x1e743b085730a8e)) (q (w 0x1eb439784bb1836 0x187c23284d509b2 0x18cc3c588390fc6 0x5a425284a301f6) (w 0x3400781e70f8e 0x7be3bb8115022e 0x362c25d80650f39 0x169c06d86bb0f5a)))) (q (q (q (w 0xb2e0b48123023e 0x1d241b481a71e21 0xb6c040833d06a6 0xb2c3b0828d0d46) (w 0x3c3278549036e 0x15408a8117001a 0x5a407d86330246 0x7bc0f387c70eee)) (q (w 0x7be3dd87e5012a 0x1f443ce883707dd 0x15c42b585730fc2 0x2540f387c703de) (w 0x27c20f7c7bb0fca 0x1f44146838781de 0x189431087ad0ec2 0x45c00681ef0c46))) (q (q (w 0x7be3dd8777022a 0x6a430e832f13ad 0x194c235828d140e 0x1f8c3d687610fa2) (w 0x187c31186250c42 0xcbc3f144458c9e 0x6a439788f7116e 0x24f4503878b1806)) (q (w 0x15cc4cd82d8891b 0xfbc3c5879d069e 0x111431987e3181e 0xb645e08f9a8943) (w 0x1e2c1a789311232 0x20dc3f044a38fca 0x231433744a58ae2 0xd4c1aa872f0b6e)))))) (q (q (q (q (q (w 0x15240db82d918f2 0x128432984a3094a 0x150c327848d0ec2 0x128e3f284450c66) (w 0x1e2c35b80fd0595 0x3d1401e8cc10382 0x63c3a4854716da 0x18cc3bb8b3b0326)) (q (w 0x3f62b581e70f8e 0x1d840c9c28d168d 0x7bc25187d101fa 0x79c3e387770c9e) (w 0x3f63dd87e5012a 0x151c7a283ab178d 0x1d8459d818f0e92 0x18cc327856b0326))) (q (q (w 0xeac0db8bc68327 0x128425285470a92 0x64c3e8848d0ec2 0x18cc3f2864f088a) (w 0x1cbc4a487ac8327 0x5a408f8cfb01b6 0x7bc351876083df 0x45408b800d01f6)) (q (w 0x1a6c52c874883df 0x45408b800d0102 0xf6459140818f76 0x48c2928547006e) (w 0x1d8408f80db0196 0x1f44310856b0102 0x64c07d816903de 0x18cc0f387c701fa)))) (q (q (q (w 0x2543f287bb0eee 0x3f617487488103 0x1d84607818f0f16 0x2cec29283850772) (w 0x2da20c9c61f0ad6 0xdfa0f3c29f02d2 0x1b1430341ef82ba 0x2504065829d000a)) (q (w 0x7fc12881ef024a 0xba43a4806503ce 0xc24607878b069e 0x15cc2a383b10cca) (w 0x64c3e883ef0f3a 0x13543d684d90e5e 0x18cc3f1861f08ca 0x1eec04087770fca))) (q (q (w 0x3ec65f41e7812a 0x1940be83530246 0xaec3a4878b0352 0xa3417382e501da) (w 0x15240db81e70ec2 0x1f441f7879d0ae6 0xc243d6872f0326 0x119433284d509b2)) (q (w 0x20431987e30c3e 0x2543bb87bb0fca 0x64c18488348327 0x35544e441e78fca) (w 0x2f1437587e10fa2 0xba426f87610e92 0x1ddc3c5883905ca 0x3a220f7c7e50ca6))))) (q (q (q (q (w 0x137c28283d7176e 0xd9c19e835f157e 0x15cc2a381e703de 0x18cc0c986530c9e) (w 0x2543bb87bb0fca 0x1b0c30341e78102 0x3ccc34a846901ae 0x7be4768f97015e)) (q (w 0x137c7528eab05e5 0x78c0f784370a0a 0x1b6435e86e70382 0xf41da86dd0dc6) (w 0x18cc0c985470a92 0x20404a87770fca 0x20dc3e841ef83ce 0x64c2ee81ef0ad6))) (q (q (w 0x2e7a0f7c0950fca 0x3ccc07d80af08d2 0x1e2c0928123069e 0x1af40e08a9b03d6) (w 0xf41da86dd0dc6 0x15c42f085470a92 0x18cc0f381ef0fc2 0x2be04a87770fca)) (q (w 0x2a6a0e0c4f505c1 0xb943a4878b106e 0x18843b087d105ce 0x1ddc04080af0c4a) (w 0x2be3f2819302d2 0x12e40328e070f59 0x368c256879d01f6 0x15d42a383ab02ee)))) (q (q (q (w 0x1d843a486130c66 0x193c17282e9130e 0x194c67c419389de 0x1d220f3c4ef157e) (w 0x1d8414582e71672 0x33e43f141eb8eee 0x59c55d81eb181e 0x1184747860706aa)) (q (w 0x6dc6d186130c36 0x151c2a483ab0762 0x1e7431986230ae6 0x1eb40c9878b097a) (w 0x13bc3bb864f12a6 0xd540f341eb8f8e 0x1d220f3c4ef157e 0x1d820c8c2e70322))) (q (q (w 0x1f8c0c8c191181e 0x7ac4ee83ab03ce 0x1ddc3e381930f16 0x1e2c1d5819083cf) (w 0x12e425641918326 0x184c34441eb88d6 0x13bc0c882cf095a 0x1d220f7c7770c9e)) (q (w 0x1d8409182e700ca 0x12f43ce811f01b6 0x6440f587ad03de 0x59c07d84ef0c9e) (w 0x6463bb81930f16 0xb3c0c88abf0fc5 0x2bc3e384ef03ce 0x1f943dd87770102))))))) (q (q (q (q (q (q (w 0x303c3c54081812a 0x2be66184b0812b 0x6463c583430cf5 0x18c40c9c4df0cf1) (w 0x99c4f985f683cf 0x2e5c43e8c9b1ba2 0x12e47128da7028a 0x148437287ad08d6)) (q (w 0x14c20a2c79d0c9e 0x12e46d386d32062 0x2a443d641ef8b52 0x159c0a287d103de) (w 0x234439789b102ba 0x1e74542871300c2 0x1eb409988e083df 0x15f40a2428b9522))) (q (q (w 0x1840f7828b0fa2 0x2344389815d0e5e 0x5163ce8a851362 0x31c06d88730f59) (w 0x30f40af872e83df 0x4946eb87d10b52 0x1d843a4806503de 0x1e740a282e505d2)) (q (w 0xa2e2208c1e828b 0xa2c31881450321 0x5163bb87bb0102 0x1e72145c3570a2d) (w 0x1d82145c28b175e 0x60c1b0872f182a 0x18c433d83430f16 0x372c07d81eb02ba)))) (q (q (q (w 0x193c25e84b50776 0x10c479a429d8516 0x1e2c0c2829f8e26 0xa2c14e879d1c6a) (w 0x1eec04081450fc2 0x2d245b441458eee 0x1d243d680db00ca 0xb9417484b90ec2)) (q (w 0x1c4c0c283790a26 0xcf4215843104a2 0x19ec79a85e10612 0x187c318866516aa) (w 0x60c397428b8fc6 0x119426d8baf053b 0x1e741dd81eb0f5a 0x1f8c30f864f0516))) (q (q (w 0x19ec1ae85e08517 0x18c4145878b0cca 0x1f62145c7e30c3e 0x177414585710502) (w 0x372c5bd800c8503 0xa2e25e8b810776 0x14741e385c50ac9 0x1d243ec87d1039e)) (q (w 0x1e742c485730afa 0x110432785670516 0xb2e2e28a248517 0x1cbc62783430f15) (w 0x151c3ec42cf89b6 0x1eb40f583ab078e 0x193c232867b059e 0x11043f1861f0c62))))) (q (q (q (q (w 0x51414087e10516 0x5163bb87bb0102 0x14f403285890d49 0x73c2aa879d0e92) (w 0x6dc2a787d90782 0x12c41d5861b05c6 0x53a140c64f095e 0x1e2c08f8183018e)) (q (w 0x341a181550112 0x32044c0fb022e 0xb8c1408dab073e 0x224258861b0c2e) (w 0xcf46e586310c9e 0x47c1728e728503 0x3ec1a181550f16 0x1e7470f87488517))) (q (q (w 0x153c3ec83c1039e 0xb8c14081b70fa2 0x32dc1d5861b0816 0x1cbc14584af0962) (w 0x11945aa830909b6 0x193c429833d0cca 0xa063f1861f0c62 0x19424883990f39)) (q (w 0xb3e08f8123018e 0x1d2416781550cf1 0x18c41a1878b05d2 0x314407d800d10a6) (w 0xa043d6846b12a6 0x1242140cdcb0c9e 0x1cbc07581831cd2 0xc2457587610622)))) (q (q (q (w 0x1fdc6028a8c859f 0x36c0c18761051a 0x136c08f872f018e 0xd0c3c582cf0f5a) (w 0x45c254800d02aa 0xcf4057830901f6 0x19942328b550cf6 0x1f8c30f86310c9e)) (q (w 0x1cba057c2811b96 0x2d5418484db0112 0x102c429866508ca 0x12b425787ad08e2) (w 0x187c32780af03d6 0x7f2044cdcb0fc6 0x6dc032858906ba 0x2bd417187490f16))) (q (q (w 0x2be19e828d0fea 0x36c140c15509ad 0x1f44809845e859f 0xa2c0068c050fee) (w 0xa340578115022e 0x136c39782cf0ec2 0x19942328b550612 0x1ddc3dd864f10a6)) (q (w 0x1e743f1861f0102 0x22425c84bd0f5a 0x5143bb87bb0102 0x3c8c71684b68113) (w 0x193c08a84731b96 0x2be173828d10ca 0x7c0e38c7b05b5 0x345458a59116a)))))) (q (q (q (q (q (w 0x193c1738865015e 0x7dc7a140af851a 0x4941b581b703aa 0x1e2c06a81731c32) (w 0xcc445a83250e5e 0x2a6a0fbc28d0612 0xb8c3c581d51d5a 0x193c33d833d15ea)) (q (w 0x642145c28d0c62 0x4540068a8b05ca 0x32fa0c8c28d0c62 0x1f646a081b711f6) (w 0xa2e14686310516 0x64400681f70b45 0x45c08a86310c9e 0x2be05787490516))) (q (q (w 0x7bc33d828113dd 0x19dc31880af0ec2 0x2243bb87bb0102 0x22604081e7028a) (w 0x2040448af70f8d 0x156c02881da8103 0x4fc09540af8aba 0x19c40a2c0bb05f2)) (q (w 0x1024369845a8323 0x2fe47db41e7880e 0x11b432a81e708a2 0x7be552876e83cf) (w 0x1d420fbc01d0f75 0xc240c682a1154a 0xfb43388fb70a7a 0x2394305864f07ce)))) (q (q (q (w 0x64443884b1095e 0x114428a815d030e 0x19c2145c51108a6 0x224c14582cf827e) (w 0x145432a81f708e2 0x12bc00583ce8517 0x19c417c81450256 0xd5e06d812485c3)) (q (w 0x1c2c3ca875900c2 0x1454167889286bb 0x741ae42cf8caa 0x5740c3887b059e) (w 0x115c32a828b0a2a 0xb442ae435d8a22 0x17bc2f685e906f6 0x4ac4dd86750692))) (q (q (w 0x314405d81450232 0x224c170864b196e 0x144432a840908e2 0x2bb20a2c5150306) (w 0x1edc3ca80610afa 0x115c1ae81450e16 0x14442158655176e 0x32da0a2c28b003a)) (q (w 0x646170864b0322 0x116c0c081f71126 0x101c204828b028a 0x51628a85110caa) (w 0x145432a84090321 0x316a0c8c2cf1126 0x1c243d28793020e 0x23c3c1428b83ce))))) (q (q (q (q (w 0xc7440a42cf8f02 0x11b4245875909a6 0x2a62170c655011e 0x1ecc19e833f1d22) (w 0x1e941aec96106ce 0x1954338830905c2 0x5741458185059e 0x5140c885150a22)) (q (w 0x1e947fe872485c3 0x304405a84d286c3 0xa6c1b0846d0916 0x1954145818105c2) (w 0x51428a815d0a22 0x22943c040b58322 0xa2e384815d0323 0x15a43d28dcb0ed9))) (q (q (w 0x21c43ab80d31dee 0x4fc392812b0516 0x1ebc28a84d305f2 0x11440a2845303ce) (w 0x19c41848511016a 0x3bdc3ab428b8caa 0x61e392818710e2 0x5740c381830321)) (q (w 0x11c43d283090e12 0x145432a86710516 0x114422981e70f5e 0x2d60a28511016a) (w 0x5160918b7507c5 0x1c2c13080930019 0x15403087410742 0x14941f288ab0f6e)))) (q (q (q (w 0x1f0478a87b90ae6 0x123c21583851492 0x5040a181670a2e 0x189418482f9027e) (w 0x19c426982cf1f12 0x12e461f87950eb2 0x1eb404784bf08da 0x2d432a812910f6)) (q (w 0x4fe174888a8127 0x4941a680650e82 0x4ac0af80bb03de 0x8d411187950e4e) (w 0xcd433882f90cda 0x19b426982f9046a 0x12fc23680d30ce2 0x19543d287270eb2))) (q (q (w 0x1c220a0c093016a 0x50e0ae81711cc2 0x23c3ab8ef70e49 0xd720a0c0930282) (w 0x23c3928143011e 0xc2443882cf0126 0x50e32a81410ce2 0xd0c3b78d830f81)) (q (w 0x2e5c2968367067e 0x2407380c1091e 0x11b40b984d30256 0x50c3d28727097e) (w 0x19c43368309063a 0x19540a08871059e 0x1eb2049c093016a 0x24e05a80930972)))))))) (q (q (q (q (q (q (q (w 0x3063c180d502c1 0x4ae0b381650e09 0x4920a0c05105c5 0x320439e41439236) (w 0x19d20a1c1430e0e 0x13ac75441878652 0x1c2403087928323 0x22615f808883cf)) (q (w 0x2240f7c08f0f59 0xa2e276843a84c3 0x226130801d0111 0x1592130c6310f81) (w 0x1cf2170c51d1ade 0x381219ac91b1316 0x2ebc205435d80be 0x185c2b243b19346))) (q (q (w 0x12b21dac64b095a 0x191c45743b98c2e 0xf5e1428d5c8777 0x5da1f1c4e90169) (w 0xa2c20541778c8e 0x198a145c4bd07c6 0xf1c67143e58bfe 0xc4465443ed8b9e)) (q (w 0x3a347f7868a87df 0x48c008811e8877 0x11162f087e08023 0x116e32384ef1531) (w 0x69429e80230429 0x11a60c280a888bf 0x123674680511be9 0x122a250cf510911)))) (q (q (q (w 0x276449c44a38c36 0x3b443944a58356 0x183c30d84ac8953 0x149e19f8cb489af) (w 0xb3c296c0010f05 0x60c4c6837c859f 0x153e059811a8a63 0x1e9a2d1c17912ad)) (q (w 0xd922d3c01d011e 0x16a45f14365861a 0x175e27783ba8b5f 0x11fa2f6c6531391) (w 0x160c000447f8bfa 0x15245cc85468bdf 0x17fe26a81028bfb 0x1452301c4ef12a5))) (q (q (w 0x188c23f463189d2 0x19460328e0e88ff 0x3bfa336c0fb1a2d 0x91c2ec466f8612) (w 0x1fca33cc5610ab6 0x278234dc0fb02d2 0x13b4628469d844a 0x1a962748c508d47)) (q (w 0x196432d894f19c5 0x30b42e185950c22 0x1874268840a8d5f 0x327a358c51d078e) (w 0xb9458e853d0b1a 0x27c41d081ab0372 0x1aee28e8cd3051a 0xab435ec9150a7d))))) (q (q (q (q (w 0x33bc23783048d87 0x1b1e32c90168d8b 0xbd410e83510671 0x1b2e6a688b08d93) (w 0x40434886ad0331 0x4940918039002e 0x161c032896903fe 0x115c705401784aa)) (q (w 0x40608288ec8073 0xb9449e804d1379 0x32c34a4199851a 0x43c40f80e083ff) (w 0xadc6998f54821f 0xb2e1e382ca8b0f 0x2632366c5ab0a71 0x9541b2426584ca))) (q (q (w 0x1b4e0658dba86cb 0x216236cc8c91d09 0x19457946e181a6 0x1bae03281448dcf) (w 0x1bb632583c71301 0x2a3a37bc31110f1 0x164494471d831a 0x1ce619e881c8e6f)) (q (w 0x73c7dd82931e51 0x11bc5be474385d2 0x1d4e0aa849a8e8b 0x1d6e463803d0246) (w 0x39023e9c1670249 0x12fc28947f58b12 0x51c4aa814e8a27 0x16bc7ae8eb68fef)))) (q (q (q (w 0x201e2748cb68fff 0x32407c325193d 0x3dca05bc029016e 0x166c2fd48158b66) (w 0x101c618481b8b56 0x936126809a905b 0x88a41cc97f0d0d 0x1c078483f8496)) (q (w 0x17e411a883e9083 0x218a41fc2f50bf6 0x99c2ed415382a6 0x26341bf48558be2) (w 0x215642a85fa90bf 0x9964d082651371 0xb2a431c4491775 0x16ac75b42cb8c96))) (q (q (w 0x2e8c65083ce90cb 0x936213824c879f 0x109e3aa85830ec5 0x1d5e3ac80010ead) (w 0xf323b1c1a51c61 0x70a434ce8d091a 0x3e4a43cc2c70d6e 0x3e4243dc6471f1e)) (q (w 0x1394594487d8c8e 0x11542cf8c5c89cb 0x226e1a08b0a911b 0xeee2e484f50775) (w 0x2b62165c58d0595 0x45416f48a58c8e 0x36fa456c64f052a 0x123a462c06d077e)))))) (q (q (q (q (q (w 0x23261cb846f01ca 0x3b6a466c27d1cd5 0x2c42048d781d6 0x122470e84d29083) (w 0x238630f866489a7 0x2d92476c65916fd 0x92c45743a18742 0x23e6329868919f2)) (q (w 0x176247dc2ff1061 0x10541d148fd8496 0x35c0ff48ff804e 0x7c020800c83ff) (w 0x196c77a49158166 0x20c248cc5f90d0a 0x462418c2f5044e 0x13bc25689dd08e6))) (q (q (w 0xfc45dc491d8c8e 0x25021f8cc4d0966 0x2e9c171485b90b6 0x16540e7880b01f2) (w 0x332c20c480b8c9a 0xcd619a81209253 0x1c9a130c63504c1 0x24ee3ac892b81a6)) (q (w 0x34c3aa82ab0e01 0x25060c08d768e03 0x252e32683c51d01 0x1f9c3c78fd30e99) (w 0x8d42d68ac11dfe 0x163c28e81a90a76 0x22a623a88a8929f 0xb341a988fd0ab9)))) (q (q (q (w 0xa3432684cf056e 0xadc16880c492ab 0x253c7a740c5851a 0xb8a4a7c51d0352) (w 0x7544cc89578496 0x28744aa495d8c9a 0x108c17a840b079a 0x14743268a3305c6)) (q (w 0x184c10f800b051a 0x2fc05c847308de 0xb3415b495588ea 0x16fa166c28d05ea) (w 0x104c1d18969a002 0xc74156853d0a76 0x147432684cf13f6 0x11bc309821f0012))) (q (q (w 0x11d623a80bf08e6 0x11d416689550ab9 0xb3628e864d0172 0x4542058a1d0799) (w 0x15741718423132e 0xc0432e800b1466 0xa34166861d11ba 0x87c110864d0a3a)) (q (w 0x14ec209896888eb 0x27ec1588d370a7a 0x11d406280e70166 0x195c17d865d0602) (w 0x87c166861d060a 0x316146851d0c9a 0xb362048c2b0cbd 0x1b7c3c0830f0e49))))) (q (q (q (q (w 0x144430f86650cc6 0x196433c83e907ce 0x1874166840b0996 0x39c05c8d37129e) (w 0x16b415d8ac101c6 0x14f429d8413046a 0x75411181a91a4a 0x24146851d0c9a)) (q (w 0x16b447e42cd818a 0x88c15886810a76 0x257417182df0c3a 0x31414680b30172) (w 0xb342ae8a330846 0xaea05cc64d0a3a 0xc160d4853b046a 0x1f021f3c8bd1d41))) (q (q (w 0x11d66cf8b550936 0x1f343c289610f69 0xfa4288847588ea 0x132c6ca88b12016) (w 0x18741f3865f080e 0x3ec08a80bf079a 0x3b544f9895d05ca 0x2e418282231f92)) (q (w 0x28cc2ae83ab0846 0x2400580c5059a 0x2e6146851d0c9a 0x6ac7cf8d3713e1) (w 0x15840ec800c817f 0x147432680bf1eda 0x280a05fc0b9051a 0x102415d822308ee)))) (q (q (q (w 0x14ec1e68d370b5a 0x31600381ab1f3e 0x176445a8fa30ce1 0x157402783c912ba) (w 0xa3432681d91466 0x2e4006851d1a4a 0x34dc4ae8b42859b 0xb340d58f9f12f2)) (q (w 0x1e8a166c28d0a3a 0x1eea1e4c74f0b12 0x281439143e7820e 0x281438d43e98efe) (w 0x41f485890e76 0xf9e1f3847487d3 0x1e0c23ace350f81 0xfa61f487b2899f))) (q (q (w 0x1e043c2812b0625 0xfa61f4896109ce 0x1fac32ec9610f1d 0x17ac2f480a507d2) (w 0xaec26785bf1206 0xe7c0118027060a 0x3e7c29e853b1a6e 0x764126800d0356)) (q (w 0x1584675855b03aa 0x147432683e70756 0x9e16680b9051a 0x9e01382e5017d) (w 0xaec2df831d0445 0x14ec69b839f060a 0x6ac7cf80c50a7a 0x156c4cc81d9001a))))))) (q (q (q (q (q (q (w 0xa3428e864d0aba 0x22d479540bf8172 0x194c2e883530186 0x147469282cd1b06) (w 0xe8a061c0bf051a 0x14ec0d58b671296 0x11dc20385bf1162 0x147432688dd0c3a)) (q (w 0x170c06180b9051a 0x252c00640c5817e 0xc1429e802b1a6e 0x2e4146851d0352) (w 0x14e42f48510859b 0x11dc26484070746 0x130c01383010c3a 0x28cc027899705c6))) (q (q (w 0x1474326894b03b2 0x3405f80b9051a 0xb3406282230172 0x102c264851087cf) (w 0xbec2e285e90c3a 0xaec01384c30b7e 0x14f429d8d37073e 0x3141f381ab1f3e)) (q (w 0xa3428e864d0446 0x9e16680c3017e 0x13c0068f9f0799 0x7542e9895d1466) (w 0x2e4146851d004e 0x1b342054027817e 0xc0430e846d1ea2 0x15641e6804f05c6)))) (q (q (q (w 0x55c5ef8223051a 0x171432680270a3a 0x30e0d5800c817f 0x24e400640c583b2) (w 0x3160ec80c502af 0x147405c80bf0ac2 0x55a05fc64d004e 0x15720abc00d0356)) (q (w 0x9c05c851d018a 0x121c29e40c58c9a 0xd4c30e81a9060a 0x257417189970d02) (w 0x55c0ec8a33009e 0x9c05c828d0a3a 0x32013c0c50c9a 0x9c05f894b1f3e))) (q (q (w 0x9e05c851d018a 0x2fe28e80b902ad 0x3a02062c0651871 0x16fa182c64d0796) (w 0x14ec205831d0b8a 0xac5b3839f0576 0x14f21f3c51d001a 0x88c47783e70186)) (q (w 0x15842ad81d5059a 0x2fc05c828d0c9a 0xf9e28e8027060a 0x75476a866b0b7d) (w 0x23bc23882230c3a 0x34dc1cf82bb0816 0x340d5853d0a76 0x2e4146864d059a))))) (q (q (q (q (w 0xf0428e8305017e 0x9e01383e7078e 0x14fa05cc4711195 0x2ab43bf40bf993e) (w 0xb36091891b0e7a 0xafc1cfc4930101 0x264c08d82de87cf 0xfa6146864d05ca)) (q (w 0x222400e80c10e4d 0x243c74183530cbe 0x1af2060c301051a 0x6ac0748a8b0056) (w 0x30405983e9001a 0x3ec2048bab0c3a 0x337c4c982df079a 0x15542c7828d0a3a))) (q (q (w 0xae1f3864d004e 0x1e0c3ca85370e4d 0x45c680010e82 0xc06027811a8183) (w 0x2fe1568331017d 0x43a08e410f29 0x43a0878304aa 0x121e2c8858f0ace)) (q (w 0x63415d80bf0d85 0x2405983a3090e 0x10245d5861d0602 0x147402783cd080a) (w 0x9c2c6858f051a 0xac17283e70c9a 0x1943e940bf8f5a 0x1e0c1e6c7950603)))) (q (q (q (w 0xb9406380010e82 0x16441f387ad0056 0x132601385670b1e 0x1d043c186bf0f81) (w 0xaec19683530002 0x163c2b380c10992 0xac17283e70b22 0x155405f82e30f5a)) (q (w 0x2fe146864d004e 0xb9405f818d090d 0xf9c01387ad0056 0x1ebc00087bc8057) (w 0x16342b383e70056 0x38843a5402b804e 0x163c2c6879f0b22 0x27ac66f40bf804e))) (q (q (w 0xa3417283e910ce 0x1ef405f878c8183 0x16342aa802b0182 0x9543a440bf804e) (w 0x111405f80270b22 0x1e2c013858d0ace 0xac01385550182 0x3061ce848e817f)) (q (w 0x3408a8cef0d62 0xf2c2358add0742 0xa34326802b017e 0x2fe23580c08057) (w 0x4bc19985b70ce9 0x109427a82e10cbe 0x12dc26880bf0816 0xac08a8cef0d8a)))))) (q (q (q (q (q (w 0x1474146846b0c3a 0x19fc47e40bf8c9a 0x12dc2b28cbf084a 0x306326811703b2) (w 0x2fa199c0ef0741 0x304199800d01ce 0x1474326846b0c3a 0xac013858d051a)) (q (w 0x6a419782ba817f 0xb840ea89568183 0xac146864d0446 0x1e342d18714865f) (w 0xcb409743338e96 0x134419781a90576 0x39c1468cef0d8a 0x4be28e864d129a))) (q (q (w 0xb3609582cd0665 0x2404199c9f305c1 0xb94592890f062a 0xe86015828d0c9a) (w 0xfa617d83330445 0xac1468867121e 0x1474326894d01ce 0x178c455879e8993)) (q (w 0x13140c085170856 0x132c247855f070a 0x39c23783390cbe 0x20cc205433985f6) (w 0x10e43a044cf8caa 0x1e0a19cc3390873 0x133c19c84d19cee 0x1594111897d0ba6)))) (q (q (q (w 0xe84166802b05a2 0x2fc09780fb01ce 0x159c2c7858d0b22 0x19344a682fb004e) (w 0xab626482ad0a3a 0x2e4420f8efb0315 0x1b0c05280a1073a 0x87419682270466)) (q (w 0x2ec4a6846f055a 0x1594126800900f6 0x147432684c905a2 0xe84166800b0056) (w 0x164409780fb01ce 0x4be013858f0b1a 0x62e15d8535091d 0x9c237828d025e))) (q (q (w 0xc240c5412f81ce 0x9c237828d025e 0x196c4be412f81ce 0xaec09e8904855b) (w 0x1e0c146821d0352 0x163c3bf8065017e 0xb3601385910e76 0xb3417085530559)) (q (w 0x9c28e864d0cb6 0x2fc3c18e770056 0x193428e828d0c3a 0x197c20485d8859b) (w 0xb4432c86d485a3 0x6e400681d90aca 0xaec19682350d86 0x193410e821f0352))))) (q (q (q (q (w 0x9c2c6828d0a3a 0x1e52168c12f0056 0x19421c42998532 0xcbc07d8db70532) (w 0xb3405f85910b1e 0xbec0c54299804e 0xac01382ad0532 0x193428e828d0c3a)) (q (w 0xbec06182ba8317 0x62c2a981d905c2 0x4bc015802705a2 0x193428e828d0c3a) (w 0x174c7a8848e8187 0x195c06082e10446 0x187401580c30caa 0x306326851d051a))) (q (q (w 0x30448783e9056d 0xa3428e864d0c3a 0x36b43c140c18056 0x88c2e887e51c6a) (w 0x2fc015864d05c2 0x1d2c710879e8187 0x2ccc24f418b8f7a 0x1d0431a8db9020e)) (q (w 0x159c0c58a9b0e7a 0x9c2c685910b1e 0x62e0608461017e 0x4ac0af8c650e41) (w 0x41c032812302ba 0x62c3c1873b0efe 0x2fc01385910b1e 0x306060846d025e)))) (q (q (q (w 0x3020c5c1a91a01 0xabc5ee40c18742 0x176432d835305b6 0x764146864d0442) (w 0xb36095811e8533 0x14fc2078417014a 0x11c4f982e50562 0x88c66c80fb0082)) (q (w 0x159414c897d065e 0x3bc076800d03b2 0xa3432680c1018e 0x4bc01580270b1a) (w 0xe740c58407080a 0x6a456040c18a3a 0x102a14cce831202 0x1e442e78681202e))) (q (q (w 0x23f2158c33d10a6 0x1f32168c40b0d8e 0x5c216815d0a2e 0x1d3c3f487a30bc6) (w 0x98433d80178f82 0x10942e7841f05c3 0x92c14c82b105a2 0xa3414d8521067a)) (q (w 0x3042c685910ace 0x147432681d90aca 0x9c2c780bf0056 0x5c1a182e08497) (w 0xa6c2ec8b91084a 0x87411080c2802f 0x16342b38521002e 0xac28e85650b22))))))))) (q (q (q (q (q (q (q (q (w 0xb94013858f017e 0x19340ec824b05b6 0xb9405f84d1051a 0x764146824b05b6) (w 0x1b1c20540178c9a 0x7642b280170b9e 0x147414680c10056 0xc7406140178c9a)) (q (w 0x1aec1d082bb0b6e 0x3407781ab0372 0xa3428e80c1002e 0x27cc14c4017825e) (w 0x159414682e50fde 0xac28e864d03b2 0x27ec4fb8298817f 0xcca060c2e50c9a))) (q (q (w 0x2a2c18a89010642 0x2fc06080b3001a 0xa3432682e50742 0x31c18040bf8056) (w 0x30e08b89e88183 0x4be013858d0fc1 0xcba0dcc0651b6d 0x92e15d831b065a)) (q (w 0xa344878a4706b1 0x32fc2a986868563 0x193419783530cb6 0x202168c027051a) (w 0x159c15f82e18002 0x6e43c94301804e 0x164400b873f0b1e 0x92a0dcc0fb004e)))) (q (q (q (w 0x257c7208725031a 0x1e4c3d882550372 0x159c14683010e7e 0x164409780170b1e) (w 0xc3c23f41b9804e 0x38cc171424b89b6 0x38c074800d03b2 0x3043d0895f0e46)) (q (w 0x30612a828d0c9a 0x18740c58461123d 0xb442e786810816 0xcf4429874f1b2e) (w 0x2aa40ec856505c6 0x43a0824b0e36 0x30439f874d0c46 0x159c146851d0c9a))) (q (q (w 0x4bc00b802b0b1e 0x6e406380270b22 0xae0dc80c70cda 0x1e2a060c6990e41) (w 0x2b22015c02b017e 0x1c9c12a87f50662 0x7406a87bd0f2a 0x38843d2412f818e)) (q (w 0x743a041b98f26 0x4bc1e6424b8e7e 0xb3c14681b9003a 0x2fc01583e70496) (w 0x159c2c7858d002e 0x208200bc0270b22 0x1c8a013c40b0b6a 0xb3438081231236))))) (q (q (q (q (w 0x123c3098ea90256 0x14245d4814b1bda 0x106410f844d0a1e 0x14fc7d28025035a) (w 0x45c26184c51ea2 0x33ac205801701f6 0x147432685610b1e 0x264029402b83b2)) (q (w 0x14e20c844d00fa 0x1064420817f00fd 0xb64179837f16ca 0x131423584b70d06) (w 0x17442b0858f00a6 0x940ec864d0aca 0x33ac00b851d0a7e 0x1be44ac878e80a7))) (q (q (w 0xb8a03ec6250546 0x1c3203fc61d0d02 0x1a74029409982d6 0x3d4429f8fa5035a) (w 0x1474675840b002e 0x131a029c00d0056 0xb8c30d84c31b46 0x22446d140bf869e)) (q (w 0x4be26184c705e6 0x1d043df83650f05 0x2fc09741b98f7a 0x33ac00b802b00a6) (w 0x147432685610b1e 0x24ea015c00d03b2 0x205c051833517ae 0x121452584df0a16)))) (q (q (q (w 0x10402384c508ee 0xb8c23080fb022e 0xd4c15682930d42 0x322c2dc840f0446) (w 0x15942c785d10056 0x1474326856119d6 0x9c20581d9002e 0x3d4429c402b801a)) (q (w 0x88c26180538b72 0x1a1c14985510ba2 0x19341a78fdf05c6 0x39e411140bf8a3a) (w 0x16446468fc9033e 0x143c20c412f8c9a 0x2104354808b0296 0xd4c24781310b72))) (q (q (w 0x264c16c88910526 0x130c7a8812f05e6 0x2fc00b851d0c9a 0x102c1e583c5009e) (w 0x254439340bf83b2 0x92e3d287590f7e 0x1e4c3d089510e45 0x3405f802a8547)) (q (w 0xac1e283cb098a 0xd943d8402b801a 0x2fe39f87af0f02 0x2fe05f80010371) (w 0x1d5a012c0250831 0x1ef20dccbbf017e 0xe240c687a5090e 0x16e40dc85390a7e)))))) (q (q (q (q (q (w 0x147416c833d06a6 0xf141e581d9002e 0x6e600b82f3009e 0x2fa156c01705e5) (w 0xcf45df87571ba2 0x104c156899305b2 0x102c0ec864d0372 0x3402783c50796)) (q (w 0x104449440bf802e 0x1a1a0dcc417082a 0x154470642ad8ba2 0x92a167c51d1f0a) (w 0x371c3ab83610002 0x14ec7d2837f02ba 0x3dc28e8e0d0aa2 0xf145df82930506))) (q (q (w 0x5c7ef82cf0796 0x7641a782e3125e 0x6e4006804f0c9a 0x88c2dc851d002e) (w 0xb8c1498fdf055a 0x13c32681d9069e 0x2fe20580bf001a 0x3db20dcc61b0911)) (q (w 0x3d440dc82e31d2a 0x76400b864d017e 0xae006804f0056 0x2af205fcf51025d) (w 0x104c149853b033e 0x1474326812f00fe 0x2fc23b8df10b22 0x7641e5804f0056)))) (q (q (q (w 0x100a015c00d0816 0x350a03fc3910892 0x16ec0c340bf81a6 0x61e3028edc825f) (w 0xb04008803d021d 0x43e0868e23101a 0x43471185450581 0x76632386028373)) (q (w 0x76a0e1c1c3058d 0x10a43268049048a 0x3f32125c55b01f2 0x13ac05a42ada01a) (w 0x4fe1a6813e816b 0x26d2167c3211c11 0x3bc25242d18c86 0xc0625f884885e7))) (q (q (w 0x333a0c8c6590321 0x11c4352431b8c66 0xcbe2cc8862863b 0x44a14cc34d0531) (w 0x192412041138c86 0xcce004882c8483 0x20fa19ac5771095 0x18cc6a043399062)) (q (w 0xd662d487fe8687 0x10ea1b0c5770dcd 0x1847024365891a 0xf3624a84968743) (w 0x2ac051823f0135 0x1e842b987dc8147 0x1f742b587d4847f 0x105626d810287d3))))) (q (q (q (q (w 0xd2474188571a61 0x2d0217bc1cf05ee 0x15cc3ba442d88a2 0x16143f344398ed6) (w 0x1204447443b8e9a 0x31c07983171722 0x1b4000856708f2 0x97c18a8587001a)) (q (w 0x74444c8fbb01f2 0x1b47978895078a 0xbac0008567001a 0x27440c1837881e7) (w 0x29a41608d0f067a 0x8040868001003a 0x6dc0e58901057a 0xbac44a82f714be))) (q (q (w 0x25ca1bcc0010ace 0x11de77389d101aa 0x297c23b899d14b9 0x2914534889505ee) (w 0x159c2318623003a 0x3cc00582eb0002 0x29a468789d085ef 0x1f7223bc001003a)) (q (w 0x36043f8447f8ae2 0x154109813f0396 0x3cbc16788570446 0x38c23b81a319b6) (w 0xa4417b80c70166 0xbac000856701e6 0x11dc554837881e7 0x68403982171e5e)))) (q (q (q (w 0x159c17580f3000e 0xc52f40f38002 0x225452d85431d72 0xff2167c0c703c6) (w 0x1b6c2238e5b13fa 0x1cc729838d1166 0x42b3801d001e 0x3e290838507aa)) (q (w 0x223c090843519c1 0x3dc056810705ef 0x1484063888f001e 0x3cc23c80f5059e) (w 0x30743bb400f8002 0xba42318635015b 0x2b2007c0f3001e 0x3d6231863501e6))) (q (q (w 0x337a167c0db0ec9 0x2b344a5800d017a 0xde628e8f79039e 0xbc1bc80db1975) (w 0x3b7c76485791dc2 0x10d6174856711ca 0x18d40838d9905ed 0x32ec290862308c6)) (q (w 0x2f44de44778002 0x73c1bc894b001a 0x11dc174851d110e 0x3c07a84350ace) (w 0x2f6000801d01e6 0x29a44e0800313a1 0x3c07a8435017a 0x2f6000801d01e6))))))) (q (q (q (q (q (q (w 0x32f43a1819d1d05 0x2f4039802f112a 0x159c00e80f505d2 0x3ae2007c00f0002) (w 0xa14163885903d2 0x434000863501b6 0x4007886c805f 0x1e342c2873a801f)) (q (w 0xadc06382f6817b 0xf3448182830512 0x3ef467186450ba2 0x2f4441389ff0756) (w 0x5c1788db3021a 0x343c7da8c0f1f8a 0x7421d856708c6 0x279c156851d0a42))) (q (q (w 0x2f60078001017a 0x1f8a079c47f0fcd 0x3c05840f5803a 0x4347918a5e8163) (w 0x1c4a0f4c89501f6 0x1540bc880108a6 0x223c1c28121023e 0x33841d588950656)) (q (w 0x2f40588a5b03d2 0x36ba156c00f0002 0xab406c80cd1c8a 0x296c2a181e919c2) (w 0xf54000832b112a 0x3e058800f017a 0x323415d838518f9 0x68c18482830fb2)))) (q (q (q (w 0x1d8458086070ae2 0x2f4058800f0fc2 0x188c00e80010c6a 0x2c1c15d400f88c6) (w 0x188c00e888f018e 0x1fac7b089028163 0x6f405840bd8e66 0x14747cf800f17be)) (q (w 0x3bb41c280010ace 0x211c3bb40b18346 0xba410941bd8ec2 0x6c1c641e984f2) (w 0x1d8406d81bd111e 0x78c2c586f30dae 0x4290800f0bba 0x3714058854307aa))) (q (q (w 0x16ac0128f628037 0x2c61398f76804b 0x27ba0dec39310c9 0x37e43be42ad89ce) (w 0x102c1de8c2b0496 0x114400085670d26 0x36b400d851d001e 0x157411d80ae8497)) (q (w 0x37439a40af8bea 0x6f412542f78ece 0xe4c012424b801e 0x5c3268c290816) (w 0x147400784510496 0x196481b401b8036 0x36b400d87e50497 0x294c0dc401b801e))))) (q (q (q (q (w 0x11446fc8c4e86f3 0x1ae44b9438d801e 0xde43c8838d0e6a 0x1fac23186230002) (w 0x2ff43ef877d003a 0xcfc0dc43798036 0x6c0dcc7d90002 0x1e2c627872e871b)) (q (w 0x3c2288d0f071a 0x88a1c6c37909d6 0xaec30c828f17be 0x35416780bd0346) (w 0x3e8428b40bd818e 0x15d43a68f61017a 0x159c00e838d0fba 0x19dc00d84510002))) (q (q (w 0x1ddc1bc84eb001e 0xda40ae8516817b 0x1e242ba873a859f 0x3004128826f059e) (w 0x1a2419e83530b5a 0x19240c8865909d6 0x42b380bd1e3a 0x2f600d800f08a2)) (q (w 0x1dea167c3531a9d 0x303c3b44369933a 0xeac414875106f3 0x159c13c820b07fa) (w 0x3d8c0d183930002 0x1f94653840a8417 0x42b3832f017a 0x2184345438d801e)))) (q (q (q (w 0x1c0c2e484f102f2 0x1f943c581b90816 0x6e600780bd0036 0x6e21e6c33d1c55) (w 0x94413c827b0416 0x3d40078451071a 0x1f620dccdad0e92 0x40dc820b8aea)) (q (w 0x2c43c441b98036 0x3d8c20540b19da2 0x23640d485c9071b 0x2c4607875f1da2) (w 0x42b387df1c7a 0x2f400d800f08a2 0xe3200dc1b901ea 0x236460085c9044a))) (q (q (w 0x159c76884510b5a 0xdac33787668163 0x1c643c88179181e 0x3c3c446825104f2) (w 0x3c7a1c6c0f5001e 0x303c3b38eff1206 0x336c00182f6886b 0x118c11184350f22)) (q (w 0xcbc20542f781ea 0x300221ac2630b9a 0xe3221dc5ad04de 0x1d3c21d82f7086a) (w 0x6e405e800f0ace 0x6e000801b0aea 0x3c00d8e3d0161 0x3d0400081b9017a)))))) (q (q (q (q (q (w 0x2f446de401b8c6a 0x1cb4627800309be 0x741f484511a1e 0x6c0009007001e) (w 0x7468783e88163 0xb1205ec0010036 0x434142880311aa 0xc7618dbd0eba)) (q (w 0x15ac05e872b0306 0x3c31a82790162 0x2c600d8001200e 0x223c09083851fd5) (w 0x33841d580010ace 0xdc7ce8dae817b 0x36406681670246 0x11441ea8ce1017a))) (q (q (w 0x6c0588ecf001e 0x2d0200dc1070002 0x8ec2ae40379422 0x2c6322861111ba) (w 0x2d040588e3d1859 0x114400085670b86 0x36b43f2801b001e 0x3c742e188d8817b)) (q (w 0x3c228801b017a 0x2362007c0010ace 0x159c2e1824b1efe 0x20bc16986888037) (w 0x13ac10a821b03c2 0x1c20580230cb2 0x17ec220844b0746 0x9bc2d68ecd033e)))) (q (q (q (w 0x87400d820f0a46 0x3bfc4a3401b8ace 0x5ac1b58309061a 0x9e413d87890e22) (w 0x102c225881b04a2 0x2f610785230fba 0x170c40583652025 0xc3477f8754819b)) (q (w 0x1c1c0b5836b0612 0x94413c827b0efe 0x1e84205844b1036 0x83c29180bd0ae6) (w 0xd4c27884eb019a 0x6c00e84931da2 0x2f623c8001001e 0x3c0008bd10871))) (q (q (w 0x21a45e88a64819b 0x124c26f84f1019a 0x33605e8001001e 0x1a2c8098ff111b9) (w 0x5ae2e186af185a 0x31620dcc4410851 0x17c42fc85ab0402 0x8042258efa8403)) (q (w 0xbfc342860b0372 0x237400380510092 0x11e412181e10446 0x251a024c68b1022) (w 0x6e60c681a3108e 0xe8c32c86851ed2 0x159c220844b0816 0x5ac21c8523041e))))) (q (q (q (q (w 0x3c00d80cd017a 0x80600384790002 0x182c1d181b90a79 0x8042f889190b56) (w 0x148c1078567000e 0x33405e816b0872 0x11e4000800f0036 0x92413d80968373)) (q (w 0x25e22084290bf2 0x3e34142801d00f9 0x68c0d28947001a 0x10e4291820f031a) (w 0x324a03ec001001e 0x14f41d1845f11f6 0x1964342860b00fa 0xf4451b80970816))) (q (q (w 0x20441a580490372 0x83c2b384930d16 0x6c066816b0a46 0x400780bd08f2) (w 0x1c8c2b9872c8093 0x1bc406e878e812f 0x118c00e8001012e 0x14f447f814c81bb)) (q (w 0xbfc64986171a6e 0x185c64941b985ea 0x3744a382bb1a6e 0x10e429185670372) (w 0x5ac2e4840b017a 0xbd417f834b019a 0x1242e5822305fa 0x400784790036)))) (q (q (q (w 0x23407b814c8373 0x251c00580dd1e92 0x6e40d181a500fa 0x83c1a582ff05ea) (w 0x88c05e84390a46 0x1242e485cb11ba 0x11e400d80cd02d6 0x144203ec001001e)) (q (w 0x11e406ec4930986 0xe8c29c85e9001e 0x148c1078567034a 0x28a4305816b0092) (w 0x33423c801b00fa 0x2e720dcc001001e 0xe8c01185eb000e 0x182c0dc8f690a76))) (q (q (w 0x2f42b3807d1452 0x3340b58523041e 0x3c00084790036 0x372024c0490b96) (w 0x11e406680490896 0x1c0154049801e 0x14746758bcd0016 0x1f9a015c407080a)) (q (w 0x109a03ec7a10b06 0x39742a18eed005e 0x2efc531802d0056 0x3c02484930ace) (w 0x29cc52a402f8002 0x2f60ae81810e0e 0x109c1428d051bb1 0xc2417c8abd065a)))))))) (q (q (q (q (q (w 0x1dfc05e8147029e 0x11f426d8f13189e 0x188c3cf888f018e 0x28ac5df856708c6) (w 0xb4531851d0a42 0x12472e801d00fa 0x376205ec001001e 0x2af41968427050a)) (q (w 0x51c0a7830905f2 0x14845158bbf0ace 0x39740168a630a3a 0x24cc62d40cd818e) (w 0x3340ae81810e2a 0x118c311888f1dba 0x160c00780491cba 0x3c4a05ec001017a))) (q (q (w 0x23fc20680bd1cce 0x188c23c802f070a 0xac00e807d08c6 0x1245df8a63005a) (w 0x124c0008567001e 0x109c4938eec805f 0xb45318bbf12c6 0x37e401740bd89b6)) (q (w 0x159c249802b1cba 0x1240168a63177e 0x22c2015c001001e 0x14745e680070746) (w 0x39741d58828805f 0x298c016802b005e 0x11e400e8567177e 0x400780490926)))) (q (q (q (w 0x68c5548f36819b 0x2efc1418285084e 0x7440e58d2114c6 0x39740668561036e) (w 0xac05e8f13005e 0xb428e864500fa 0x124c0248bbf14c6 0x188c00e84790c6a)) (q (w 0x3c000856708c6 0x3bb40d18f4c8057 0x37143bb402f8a3a 0x1f60f18eb88093) (w 0x1a5435b81110385 0xa1403e80df019e 0xc42a186350092 0x3d043b3403183c6))) (q (q (w 0x11e431a802f0062 0x3c01580010ace 0x36b41e4402f800e 0xac0078001005e) (w 0xc67a08a60805f 0x3c0008635005e 0xac018402f8056 0xc631a800f0002)) (q (w 0x3c01582ad0f45 0x2f343bb40498c6a 0x14742b384930e92 0x145203ec0010b12) (w 0xf7426f812302ba 0x1f4413810d17a2 0xc4017800108c6 0x124c00784790986))))) (q (q (q (q (w 0x3d04260402f8092 0x4007802b005e 0x9e4809402b8c6a 0x743d4402f94c6) (w 0xb6a024c7b70063 0x1ea03ec2e51d06 0x1e0a05ec0090016 0x14f2066c7810056)) (q (w 0x210a067c58f0736 0x376325851d0b1e 0x51e32384ef18a1 0x2ba0b5c0e5190d) (w 0x156c0d581a32016 0x3adc5f1851d0c96 0x23c3d540af8b1a 0x88a0dcc7b9003a))) (q (q (w 0xa4c5f0888b1d96 0x1384189420185ba 0x8ee16880e0841f 0x37ba156c5d111b9) (w 0x11b45fc42c58c22 0xb4e2718d9a85a3 0x86a17bc0731a95 0xcec47342f9834a)) (q (w 0xc4e6448e8c85fb 0x89c41c8d0304fd 0x9fe1a7838106fa 0x75c07c804b049d) (w 0x33c45bd41d78b1a 0xd96146889c8677 0x14921bec3bf0801 0x2fba1c6c6210ad6)))) (q (w 0x73c18543298652 0x47c4db81248617 0x8dc20b85c08737 0x2ac01f824c846f) (w 0x3c9814e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,1013416031312748701),(2,220453289377796),(7,123708547719253),(8,2147663877),(11,127008962437301),(12,3837251568588701106181),(13,77077913344502615705493609),(14,16979255381),(18,596756317613495113122487632040),(19,1148557008570106062),(21,15100207189),(22,131956832010345),(23,1026930679156711529),(24,1139536064278200407),(27,9408924972660920287425),(28,1085491219751510161),(29,531481937546764295),(36,1139536064413335652),(41,574473397570499608220744130733),(43,47831507533831),(45,29139809861637),(51,21762140573662811898560516),(62,74356059173770395689255078),(63,72846340893926240267346056),(64,704566),(68,16980385975),(71,16980287575),(73,1139534415682822228),(74,12885925941),(75,1035937875927834652),(76,1008885487811174433),(78,9408924967160811806901),(81,62871743399174749788635270),(86,819754096147472466),(87,4888650045273899197649841059971253),(88,77078282337941882249027756),(90,1148557008301678808),(91,98417364869254),(92,9335160511064878801074),(94,109962438271113),(95,29139004432392),(96,7084252354571519131708),(97,8523364137141049639047),(98,40136872591401),(102,1013427578131185728),(103,8523427210626784854149),(104,22542136090629),(110,1040457422434017446),(112,25389360799403214108672004),(121,1135039062928752745),(122,8322211925),(124,1071984270166769830),(126,106115288719400),(128,53330005270545),(129,1024092),(133,56631157776391),(135,3210111805282712813596),(137,391843407506776071),(148,1126021967331434643),(149,12886081569),(151,139101979812013),(153,1139543212245557417),(157,900783704128659541),(158,5838708744),(159,869295345141883030),(160,74356280566225577106915463),(161,900812294114770964),(162,4990022472863264538348701790502920),(163,9408852906269715611783),(164,1139537711398051893),(169,69823149383703),(171,70126147164364877029589126),(176,35736074240020),(177,47833655091229),(181,118761551274131),(182,85771571437601),(187,9408852905719624179910),(195,391853303447052295),(197,8449626711987857039533),(200,1148541614736023735),(201,14966317174),(204,1148524020133961863),(220,139103657705574),(222,1085494519158907081),(224,140202699579596),(225,727944410174865749708068012038),(226,2109623154869799301617614323761156),(235,596759038545247553771170816135),(236,1148541614467752086),(243,954873081829687305),(244,72846340790326953747202212),(245,9076811516241478590662),(247,16979255380),(248,123160269340877),(250,1040457422299799716),(251,16980295765),(252,64874877435942),(255,216057591799814),(256,609139345558503447513672261782),(260,139102516584605),(261,15435898921),(263,4686035998007800537120),(278,9335137992516583399625),(283,138554371768461),(285,1906761929699564263976769983397892),(286,9224241334949502181530),(287,1135033563357347945),(288,9408924972660920164535),(293,1148550411634614491),(294,16040190086),(297,8523669591),(300,609138438975003871660595593416),(301,33852616394542751668109321),(302,968374535333134468),(304,17047404663),(306,7121271975399375741073),(308,1085469776657350801),(310,40134926114836),(312,106115355779217),(319,5172623587973174814054949842059408),(320,6375858196),(325,1139534415212937417),(332,1031430430359216309),(334,123708011454492),(335,9664602185),(336,32988905898004),(337,76170148956014583069712434),(340,139104396026044),(341,40134120751121),(342,1148555909729673388),(344,74356022284786947610296468),(352,34088551759894),(354,9261373541367915528231),(356,531454996156563478),(357,1085494519158989007),(358,105562780123156),(359,77078097640791172657283238),(360,1031448024424554697),(361,53332152868902),(362,106115557081140),(364,855785096552431766),(368,6980018230),(377,8560320691626237665413),(379,70125113957525223443341445),(380,70126146975193350909526149),(382,76169447907695389121503388),(384,1013427028241260745),(385,100067639189659),(386,8560329705974398378119),(389,70126220802706441380372616),(393,631422266339602872852506402898),(395,9408852893623251181725),(397,6912811078),(398,9076811514592278274183),(399,62129387085897),(404,9408978994413220331693),(405,1080989267780247616),(407,1085493418036633776),(409,923325895078477957),(410,463918595274473513),(411,1135012671898681519),(412,1085495067505320125),(413,70125999554385140944257157),(417,6912548902),(421,140200686117036),(425,140200551833772),(427,46732801212424),(428,626470506182461403437137985705),(430,2751643665),(431,131948375449673),(432,463910897484898340),(434,7932928714644005372054),(436,1135007170179334231),(439,1085491219885859020),(444,864791192402313269),(446,70125667467950870095790215),(451,8449568153646822473861),(452,139103724535895),(453,9408979023553701355727),(454,6913040452),(455,631419546256445733528854118550),(461,1842020079102066708),(463,1761334),(464,4899127313),(466,77077323003650213278130359),(468,4706083592785844875715963922743428),(472,8302016736649750847648),(474,71939609662750368669941926),(476,9076820523440800456902),(477,1148557009375387855),(484,8818480512723420586124),(486,105007722922001),(487,5172623584951930333818784113606856),(491,30240126844950),(495,47833655091220),(496,64877494984723),(497,1139534415481471191),(498,8389361715),(499,1761463),(500,1135033565236396137),(501,1080990367291875392),(502,9408884439714182652111),(503,68723168157725),(504,609136927743874817037295599753),(505,1031441426750709781),(506,1026874047126208553),(522,8389304349),(526,8560262142083443753095),(534,77077913376038260135502000),(540,1035937877672665142),(546,16106979376),(557,1148557008301646014),(558,56631627276329),(562,16912384092),(563,8302034751047320445073),(564,68009752068149049088393352),(570,139652338729025),(577,563005484463366173),(582,1148550411634647175),(588,3579091728801565245449),(589,51682885550102),(592,8449590689239293116622),(593,118761551454356),(596,1013428127954018461),(597,609138438938087863865838977175),(599,999917878962077846),(602,1013428127551529110),(617,619037123106325548285136380038),(619,999917878962077875),(626,8523620444),(643,3579082729299831693367),(646,139100369043621),(649,8302034749398523125920),(657,126459139653737),(659,53330676514871),(660,8560320698775210991749),(661,563007134804508708),(662,963875880353570880),(664,8301904132363334828189),(677,74357129229057801099329671),(679,117657878831238),(687,118761551470739),(689,8523620439),(692,32989040254996),(695,3800484171886811750438),(723,139103254085719),(727,1139543212379906212),(746,1148541613930717359),(747,1148557009174143191),(758,1148557009375502524),(759,62128246136905),(766,12027808617996174934088),(767,8389402709),(768,6510272582),(787,1148524019999645856),(792,1013430327178879136),(796,1035941177416278183),(797,139100369043628),(798,8523276341),(799,57181517570121),(808,40135865737236),(814,1135012667737473111),(820,55617266090229096805867612),(837,140203706269886),(838,9335079421529151479956),(840,213856219611140),(842,216055242866692),(843,57181517307945),(844,68725181480989),(845,83019638153269),(847,224851335888900),(848,9224412492627606724791),(849,74357239914028594649227399),(855,1148550411634589865),(857,55617340012335922936791142),(858,3186983),(860,1144000075715485717),(864,1040453574143418569),(868,9408974489714014150812),(869,76171182117838041390915780),(873,30829563935210284148375556),(876,74356059178275094559817878),(880,30240126828573),(882,57181383336009),(885,4990022472863264538348701790576672),(886,8523409190731657134287),(890,140202833862860),(891,8389042205),(892,1134992872366907445),(893,125357748199465),(895,1139516821214789792),(910,90718098751589),(923,40135865663495),(924,860252403705225238),(930,972894630655205523),(937,391851654716334102),(941,3210017225841173512199),(945,8449626716386238996613),(1014,35738154885149),(1016,1080990366620786742),(1017,46732801212438),(1018,40135395975204),(1019,623979814880775734392358338700),(1020,69826907979831),(1021,8523595831),(1022,631422266376491898638158921885),(1025,46733271162933),(1026,9408812373322977894601),(1027,9076811514592278274198),(1028,8523620407),(1030,47832447057940),(1031,8855504620655411175605),(1032,140203706269907),(1033,8892362091552025682056),(1034,8892375591354986004653),(1035,8043501078399339872396),(1036,51682885394454),(1038,531458844581601302),(1039,47832917008437),(1040,17114833132),(1041,522468140149022740),(1042,9408852906269715611798),(1043,47834259308599),(1044,47834460635191),(1045,7969952822025367494789),(1048,12819341489),(1050,17114833084),(1051,140204713058533),(1053,1139529467276329148),(1054,140204712665269),(1056,98966516703367),(1058,8523368657784919367830),(1062,9408852905719019782279),(1063,69825297129527),(1064,1035953273654026336),(1065,1040446),(1066,628946386445513125418786996417),(1068,30240126828564),(1069,30240126795781),(1070,972894631259349140),(1071,7121298993149788815517),(1075,959370087072440467),(1076,77077913371533560258347208),(1077,968384434159108228),(1079,9076626847213796114495),(1080,139104999710901),(1081,123709488275604),(1082,9408695262688422813719),(1083,950368930701697046),(1084,970580657874800283588296359942),(1085,9408979014206107541697),(1086,77078356178959722744570049),(1087,9408979020804653899959),(1088,463918595274367017),(1089,139104395829436),(1090,7969952819276588228755),(1091,69822882502625414171771012),(1097,1139534415481462938),(1098,131956832239721),(1099,382843355748802580),(1101,851250152923914272),(1103,72845197092194933510815880),(1104,68725986730013),(1105,454896551270359060),(1106,9408924967162288283820),(1107,8560320698775009566884),(1108,9076816018189959184531),(1110,968375087236694163),(1111,1148557009711120606),(1114,139100905971886),(1115,563013731605815325),(1116,522450545815232548),(1117,572010484829143110),(1118,9335097462319832735945),(1119,9335097462319832735908),(1120,9335160511064274591891),(1121,531458844581601318),(1122,69218862422775455957721223),(1123,47832446869511),(1124,1031441426146369683),(1126,8892402629996791210129),(1127,454910296507981865),(1128,8892344059559383851165),(1129,8412616123095850721344),(1131,117108525670534),(1132,1085498367650955437),(1133,76171219038349435975893196),(1134,140204578291884),(1135,562985691106377760),(1136,1024060),(1137,10133700616),(1138,98966516178965),(1140,76171219038349435975631020),(1141,454903699237011497),(1142,77078097879507244292989134),(1143,9076816018191838306482),(1144,563003285440045109),(1145,10133700628),(1146,8412616117598292582454),(1147,846777897297813668),(1148,140204713099486),(1151,116561655931021),(1152,106115557138606),(1153,103915996954781),(1155,8560320698774472466596),(1156,4280027468455894876180),(1157,900805693085909013),(1158,981901830581199045),(1159,828761849185280148),(1160,46732801359908),(1161,46732935602208),(1162,10134659209),(1163,71333560125763489279221905),(1166,77077323008161509486805126),(1168,105563586043937),(1169,53332488675357),(1170,4827785482278566801817606686490711),(1173,963856087936049173),(1174,9999482902),(1175,140204712976577),(1176,1148557009711120574),(1178,118761551708181),(1179,4353823453049633685526),(1180,8560320698775009263749),(1182,1148524020133961878),(1183,9408947493957323702462),(1184,1013427027636887697),(1185,454903698095939622),(1186,62870636653085369849487502),(1188,1031443076219117701),(1189,8560329705973458854023),(1190,9224480046622218576019),(1193,9076811516241478590614),(1197,623979815286658158755778363540),(1200,8523538497),(1201,68725181423645),(1202,1085498367650930864),(1203,13825794191),(1206,7121298997548305088657),(1207,819740899793092629),(1208,9408708775686396182673),(1211,9076879066384309231657),(1212,14362534021),(1213,6936754982421794029713),(1217,1040455223679312073),(1218,972895730301067411),(1219,9408965501208202059959),(1220,74357239909522245437104278),(1221,109960826789897),(1222,106115557081245),(1223,65289853477490068022427795),(1224,1148557009375125685),(1226,8264708866751091703860),(1230,8523538487),(1231,9408924951217289207968),(1233,1013428677173125280),(1234,8892344072205848141984),(1235,9076870067985173766183),(1236,9371815281487770419216),(1237,508963937397014545),(1238,77077507372001861825790112),(1239,1139516820946329748),(1241,8523251547150365376687),(1244,7121289990349184565393),(1245,16980402364),(1246,9408708773487305965734),(1247,846777897163235461),(1249,126457259827241),(1250,819750800968704151),(1251,105014636109975),(1254,463918595878494230),(1258,9408911461310067622054),(1259,1022420481855627428),(1260,1022418282630906004),(1261,8892402626148500578480),(1262,9408852906269715513494),(1263,8892371100950437871782),(1265,1085473625350774944),(1266,62127306309649),(1270,8892199939423304261792),(1273,9076874545743393079471),(1275,9076626847213997645974),(1278,109407246131222),(1279,8523358263),(1282,68725181521949),(1284,6936718953624775065733),(1286,3800484190580187258921),(1288,1148550411634352305),(1290,7969961829224622252167),(1291,8855337954475728314409),(1292,116558702747783),(1296,9335137974922383892649),(1297,9408879915221015519407),(1299,7969930299079092404295),(1300,9408947495606255337644),(1301,131954817966121),(1304,8389435452),(1307,8892402627798036652237),(1309,1139548160786202828),(1312,77078282130749907755303060),(1313,126459138875433),(1320,9408924974859943280809),(1327,1080989267109158966),(1329,131956697792617),(1330,1026930678417924150),(1331,1026937276695650388),(1334,16913301621),(1335,1085491220154351823),(1336,1148550411231887567),(1341,68723839262749),(1348,68727262158933),(1349,846777897163571333),(1351,68726456885284),(1357,16106659881),(1358,9335079425378516115624),(1359,7932969250889076744342),(1361,64875347238965),(1362,3691249684),(1363,531481937547026473),(1364,99516339626118),(1365,9076798001594171441302),(1367,7121262956098378498064),(1368,76473265976262312763760676),(1371,64875347238931),(1372,9999671328),(1375,1148557008100319422),(1376,869298094457921700),(1377,563003285440167968),(1378,4353823453050103586838),(1379,6980165702),(1381,30239321489415),(1383,468396903785209861),(1384,3691249672),(1386,35737819283488),(1388,9408947495606255362220),(1389,122604070289470),(1390,117110136283270),(1391,959372835784401053),(1394,65289669037080275546341511),(1396,972894631594729629),(1403,1040481),(1404,9408924972109419585729),(1406,468418346611163177),(1407,40134926139414),(1408,16912384060),(1409,9408979010357816729772),(1410,7932996253789706584092),(1411,16912982132),(1412,138546250522709),(1415,574467049787510283661124100128),(1416,564565040962561218607280554141),(1417,981902929958609095),(1420,72846304000439192561197192),(1421,118209782145156),(1423,16106987623),(1425,3099377301490935939078),(1427,9076798001594171465878),(1431,9408974517205159870566),(1432,68010047270111171421732997),(1435,74357129233564152391712914),(1438,468430990793433129),(1440,9408924972660920287408),(1442,1139516820879220900),(1445,132504104681649),(1447,16106979408),(1449,1139516820744863892),(1451,117112150016204),(1453,1148550411634589886),(1454,53332622778385),(1455,25389360799404313821626372),(1458,118211795779732),(1460,40134926139412),(1464,1130504673687797908),(1465,9076798001593969721415),(1466,9076798001593969074199),(1468,968391031363379333),(1471,77078245480486929828659406),(1473,77078319244940828349309135),(1474,7564011834922329342097),(1475,9408965512754818957487),(1476,140204713058509),(1477,7859141737249454276765),(1479,8560262142083442728969),(1481,1139527816062607517),(1482,8265006101027963199541),(1489,1148538315999994054),(1490,1076486768202145926),(1492,119859250946199),(1494,828762947890700311),(1495,1013428127551529120),(1496,8523669598),(1497,1035950524204638342),(1499,139105000104165),(1503,131954818482281),(1506,508960090515644448),(1509,9408708775686396280992),(1511,53332153114679),(1516,68915560935102388437680260),(1519,8892375604550803300525),(1520,1022421581367271574),(1521,1085497268072390820),(1523,77078356160951919358443701),(1524,609136019573626447386241253544),(1525,140204712665245),(1528,7121289991448763277457),(1529,125908511531209),(1530,9408839377876499710124),(1531,1031443076219551945),(1532,1031448024021876937),(1535,1035925232349929606),(1536,8892393620598513279152),(1538,8449437547608159789189),(1539,522479686094987300),(1540,8892344075504382976160),(1541,34088551882774),(1542,9224480049372071608498),(1543,8389140533),(1544,118761551708293),(1547,53329870954518),(1548,53330676203540),(1552,1085491220154343625),(1553,972894630990553221),(1555,1085491220153893009),(1556,9076883578784056991945),(1557,9408884439714182586569),(1558,1148555360108077278),(1559,562985691240636445),(1561,8781695141208057897161),(1562,1148548761964372158),(1563,1148550411231813822),(1565,70126147096801536703266948),(1566,139104060186781),(1570,8449581680390569533588),(1572,105011279749170),(1573,16108011625),(1575,1013431975909269661),(1576,9076798002144061571207),(1577,53330676473904),(1578,562996687028019253),(1579,9335137996365948010660),(1583,47832447057928),(1584,118211795853513),(1585,72846340893922941463986312),(1587,1130525566757953671),(1590,8302034751047589240992),(1591,1040439),(1592,8301904127413720400020),(1594,4362567735),(1599,15435898981),(1600,22542136016913),(1601,382828510462582801),(1602,1031448024021803156),(1608,4362526773),(1610,140201759989950),(1614,8892375605649106927791),(1615,1135039063399170237),(1616,9076798003793396162695),(1617,62871706577752443885592712),(1618,423386197420032007),(1619,9408924972659309617328),(1622,1049465172316979241),(1623,9408924972659376775344),(1624,4990042282019735149658621567631494),(1626,53330676531260),(1627,9076798003793396162710),(1628,72846340934460285912645768),(1631,7932955736241568268438),(1636,828762948898160788),(1642,56631627227177),(1643,8301958157414907936913),(1646,9334921800491338039441),(1647,8523251547150365376678),(1650,9408924972660920205478),(1652,1564799),(1654,563013731605979196),(1656,123709689569481),(1657,131956831232073),(1658,423386197889835030),(1661,3557007382),(1667,103912372183072),(1668,468396903785332753),(1669,15435964521),(1674,8523358268),(1676,563003285574426644),(1677,6509740052),(1678,9408924972111030313161),(1679,950360688592978068),(1681,10804977684),(1683,1031442526463664276),(1685,1148557009375518910),(1686,139105000063037),(1687,508963939007602705),(1691,70126147164364328548991125),(1692,9261373532570748764310),(1693,69826908004439),(1694,4612208489316315996180),(1695,1148555359436914878),(1698,1031441426750709908),(1705,224853684822022),(1706,9408979023553701093565),(1707,123709555335328),(1708,1085491219550249120),(1709,13355458647),(1711,954875284611965093),(1712,9335137996365679403184),(1713,81917307691044),(1714,57181517570118),(1720,4353895502397200211990),(1721,139102919237789),(1722,139101979844796),(1725,722988418703555085364703068164),(1726,33851730910282722201092100),(1728,47832446959624),(1732,1085491220154327241),(1735,8892344070555641061533),(1737,7859258841836291661972),(1738,7859258841836291530886),(1739,1148538315932745878),(1741,51682885427238),(1742,8486367020566025150528),(1743,139652338819167),(1744,14362787959),(1745,9408852905719624155286),(1746,1085491220154261664),(1747,123709488275652),(1750,1040471),(1752,123709689569425),(1754,124808865546388),(1755,4362256392),(1756,5839003656),(1757,3763315956463528099844),(1758,1035953270835454006),(1759,69218862422772157221511304),(1764,8043627195132965789829),(1769,954848888547090453),(1770,1067448230181314708),(1771,6778429481),(1773,35062686146492527507054613),(1774,5838733332),(1775,5839003668),(1776,11073806437),(1778,74357498236005668642668679),(1779,9408668240540165546134),(1780,9408965508355497320620),(1781,7969952820925856006277),(1782,810733704968315012),(1786,1148550411634647206),(1787,391853303446970388),(1789,463904850171043881),(1790,1342316552),(1791,4899110929),(1792,56629010030633),(1793,3691151377),(1795,46732801130504),(1799,3691151368),(1802,531488533543010323),(1805,65289853518020263967604868),(1808,47833655287849),(1809,47833453936695),(1810,123709488275589),(1811,4362584112),(1821,1013431976244912329),(1823,1112492474403037348),(1830,3689727155044968611844),(1831,454910296508039221),(1832,69827377504309),(1835,7859159740101682143365),(1836,4161200181),(1838,1080973873946370102),(1841,628946386445504106124769886382),(1842,9999933472),(1846,131406270963909),(1850,522474738158313545),(1853,72846304040972138493558980),(1854,120411020501188),(1855,1139516820744904864),(1857,106115691372716),(1859,9408924972109151125670),(1860,125352111046724),(1862,1148550411634647238),(1863,9408695262138332397718),(1865,9335137994714801275044),(1867,9999400968),(1868,8892199942722308972713),(1873,62128917299273),(1875,1148555360108077246),(1879,77077913403060406514606263),(1880,747666814893080676),(1881,15301746793),(1882,9408979020804318355649),(1883,1085497268072390852),(1884,3763527634444456624148),(1886,4706088545150464936051577227116678),(1890,1148524020670898357),(1896,1148550411030290604),(1898,74357830281905344559308966),(1899,9408979010356273127603),(1900,1008905279020638229),(1905,8892393616748611764393),(1906,1067476821644779680),(1909,1026930679089012800),(1915,5838905373),(1916,5838708756),(1919,1031427681043259561),(1922,47834460594229),(1923,1080990364875956252),(1924,9408924974858399776943),(1925,8486511135754705100873),(1926,105015239254048),(1927,8892402623947866505385),(1929,1080973872201539612),(1931,46733606707253),(1932,1035937878343753792),(1934,2080855),(1936,1946337288),(1938,3136216737647807332357),(1945,224855832305670),(1950,1085491220154278048),(1951,1008892084880941089),(1956,1085491220153868433),(1957,58337681405931764137042065),(1960,1031444175731146949),(1961,611612505554079163135789801636),(1965,3763315956463528124420),(1967,40136536670225),(1969,1085493418036633764),(1972,1112516666678870180),(1976,1085491219751608480),(1981,722992045481018437799791198212),(1982,1085491219885859022),(1983,132506252427473),(1990,9224371949235441213587),(1994,10804707336),(1999,8560320698774204096645),(2007,139105000005837),(2016,1080989269927731296),(2020,9408884439714383716527),(2024,122608030015634),(2025,7583834153),(2027,1148557008704118973),(2029,40136536653841),(2032,10804707348),(2033,139104060465340),(2034,88255274563518880117227524),(2035,1139514072032591926),(2042,1148541615004565708),(2043,1035913683047981077),(2046,47832312840221),(2049,950363987329343654),(2061,5071211535724414080147698201575604),(2062,572010484829044787),(2064,125351305322537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14aa1e8c3ad0c01 0x41c24d4417870a 0x10a63218ac4884f 0x9a221ac9f317d1) (w 0x162457e426984ea 0xe3e1e0838e84eb 0x10ee11188dd0d41 0x117e25b85590d1d)) (q (w 0x273223bc4d90cc5 0x1d46df447d820e 0x1cc17c447f88aa 0x120612887f485f3) (w 0x99618b826504fd 0x2d0213fc1bb05a5 0x30ca169c2790b2a 0x10c0f043178772))) (q (q (w 0xe461c88ff48773 0x23b2243c4df0ff1 0xaa454e44958812 0x127e6cf867c892f) (w 0x1ee2252c4f11e79 0x164c01b44c19a56 0x13ac049403788a2 0x130e19287608127)) (q (w 0x2b42264c08f0fc5 0x133e3d0806502d2 0x102a268c15f15a1 0x2f7a270c31d0d46) (w 0x18c2273c51d0b1a 0x196434445098972 0x61c089450f8c8a 0xf0425e83168227)))) (q (q (q (w 0x23c01841878c96 0xc5e17d82228063 0x243229aca410ec1 0x14de245849108da) (w 0x34f229fc4f30929 0x7822a8c62f01b6 0x6346b145538486 0x13cc094886a8aab)) (q (w 0x138c65245598cb2 0x3ae406580d71b76 0x18dc142810d058e 0x161e0828d1a8aef) (w 0xfe22c5c1830a29 0x237418343bf877e 0x1d82183c2230696 0xa1c70a45a385ca))) (q (q (w 0x14402183fa8b73 0xba42cb830a80a3 0x16ee2778ed08617 0x2a7c16c82fd0db1) (w 0x10d217ece830c9e 0x13bc4c3868b0c2a 0x374a21ac64f069e 0x20522e2c76111ca)) (q (w 0x940d745d384e6 0xe5414d84510ba6 0x1ea418888a2835f 0x171401587250e7e) (w 0x258c39345c58536 0x6bc7b145d98f4a 0x6be2ec85c50b32 0x178e39f8dd70f51))))) (q (q (q (q (w 0x3c3a08dd70f6d 0xba4012800f8bc6 0xa6c1f3839508a2 0x1cc1858ebc804b) (w 0xe5420280070b3e 0x9446881ae8617 0xf9c3f184510616 0xd7438440258112)) (q (w 0x6be01581070e7e 0x1d043938c830e15 0xe560c281af0f4a 0xb944f188d102ba) (w 0x114418580250ec2 0x2be41e9402587ce 0x12fc71d8deb09f2 0x11442028407004a))) (q (q (w 0x102a012c3e7000e 0xc2e1a78191186e 0xf4c00f85931971 0x1c2288deb0922) (w 0x39ea2f1c399097e 0x2ecc6c443bd877a 0xe642f183bd000e 0x114425f8deb097e)) (q (w 0x5740c183948733 0x23344ed8236872b 0x1c405580a9049a 0x1c228818504fa) (w 0x1f0401587b28153 0x17c1ab8760877b 0x1e941ca874113c6 0xbe42e0435782ca)))) (q (q (q (w 0x9e42cf8ee305ee 0x1c2a17bc08905d2 0x2240548dad06ae 0xc2c1cc82f7077a) (w 0x963f083e7004a 0x2a6393802b0e49 0x2a46d684150f49 0xbde04487e3077a)) (q (w 0x145a17cc5991801 0xef413084510326 0x64e18582f70306 0x2f6217bc9e30ec1) (w 0x1c6a1abc2e5051a 0xe6637e810706ba 0x31c1ab876101a6 0x5742cf85991bba))) (q (q (w 0x10c02082d88bc7 0x3474188130bd7 0xa344c7890f06ae 0x1d821abc4bf05ca) (w 0xe6473283571ffa 0xd5e6c7818502ba 0x9e478784251b11 0x64c6ac840b06ae)) (q (w 0x176c0e781e886af 0x3b8c2e0821d0462 0x22413c859f1e1e 0x2c5608e1a83d3) (w 0x3203bc40100ee 0x1dc1e28557129a 0x363c2e08231046a 0x19346c484cb08da)))))) (q (q (q (q (q (w 0xb440f4808911b6 0x114425f80390812 0xdd411e8b4a80ef 0x146c18580771802) (w 0x13342658451097e 0x8742e040779b12 0x236c03b85db10aa 0x102418584510112)) (q (w 0x146c01c85e305a2 0x363c25f845106ae 0xafc04040398326 0x943f0803900ef) (w 0xddc2fb403987ce 0x1442ed84130a36 0x114465f82dd03a6 0x45c426864f080a))) (q (q (w 0x14625e8a150c36 0xd345a585b31cc5 0x1440c9c3491d06 0x10142288117109a) (w 0x64e202819280a3 0xcbc32f851f0c39 0x2240ee8bff0442 0x20940c98cbf080e)) (q (w 0x4542288473097a 0x150c028800d052a 0x64c16e82e90c9e 0xa5408a8473104a) (w 0x11442a18051001a 0xbf20f4c64f097a 0x167c00185d31636 0x176a001c08905d2)))) (q (q (q (w 0x16cc2c985f7086a 0xbf410e8273102a 0x1014228808911a2 0x11a468487108443) (w 0x6dc0ee8bff048a 0x20941f88193197e 0x63c006829508e6 0x164c3e780510e8e)) (q (w 0x12f422885670b32 0x88417287610c9e 0x60c58241938006 0x344c286f70a36) (w 0x114404480510fba 0x8841728761097a 0x10c65f40038006 0x2c644c2861b001a))) (q (q (w 0x3a0c00183c1108a 0x12f422881930ba6 0x2172001c1e91636 0xac3d54051897e) (w 0xe546d241938f72 0x13e40cc811a83d3 0x38ec02880b31bda 0x88620384051b1e)) (q (w 0x1c2a11ec09d0ec1 0x6be0d7874106ba 0x227a16ec27d08d1 0xb740d782fd85d2) (w 0x114402680470082 0x17142ec404781f6 0x335c4f1832f0ec2 0x1f8c0d7818504fa))))) (q (q (q (q (w 0xc2447042dd8112 0x167c2e98e8306f6 0x2cc16e82e904f2 0x3ec023800d0176) (w 0x11e04482210fc6 0x3c3c2e98de70bb5 0x9e42cf8887027e 0x1d8205dc40505d2)) (q (w 0x3e197893d001e 0x101c20284f903d1 0x1edc0db856e827f 0x41c7b18e8f0e82) (w 0x2d2c0d781ad0526 0x3c128827d04e6 0x24f43b0834f0326 0x2be402380bb027e))) (q (q (w 0x3e02380bb027e 0x24f4078846f0601 0x363c71d805109f2 0x101c0018047001e) (w 0x1f840128039080a 0x3e4c581228007 0x102a001c0030f39 0x12e44d28f710a12)) (q (w 0xe656f8760804b 0xb945108325092d 0x1cbc56f87ac808f 0x1d8427284d509b2) (w 0x2ee00187c70fc6 0xdec74c8a1117fd 0x7c4038825c827f 0x166411b85c1014a)))) (q (q (q (w 0x62422a85f90bee 0xdd42e5824500e3 0x4fc19183211202 0x27449e8199137a) (w 0xb943e6834f133e 0x1c449e40a5851a 0xc8c172899f013a 0x74c18a8b4b0642)) (q (w 0x1f944808247048a 0x193c49187c080e3 0x1fac39a807d09b2 0xc8c1908071137a) (w 0x1c6052828d05ca 0xd3c0cc813f1379 0x1f8405d80710fca 0xa34172879d0006))) (q (q (w 0x1f843b080470ec2 0x1c622a8188808f 0x1eda04ec5a70f69 0x22a420540318062) (w 0x2ee7e4843a814b 0x237432c80530815 0x4fe275850e80a7 0x1d8431688f50a49)) (q (w 0x63c54741af8ee6 0x308c0b5800c83a7 0x7c60c1826483d3 0x1e1c3c088cf0efd) (w 0x9161a689b28443 0x53a12ec34f0651 0x34643f142659206 0x4141d042dd803a))))))) (q (q (q (q (q (q (w 0xa4407382ba85cb 0x3e4736840085d3 0x15ec73a430b87fe 0xc962e78c34862b) (w 0xca64b88ec512d9 0xc2a197c46d0915 0x1c9a185c041009a 0x36da1a6c783061e)) (q (w 0x743c14357820a 0x5a448943758f02 0x79e0f3812286ef 0x2921cacba30815) (w 0x6dc67240a5852e 0xfc622685168733 0x2dfc342841f0a21 0x102c678837c8803))) (q (q (w 0x101e323849486fb 0x109632a84d30915 0xad221ac3230ec1 0x1a2222ac1a90642) (w 0xcf455144958e72 0x5fc13e8ca2892f 0x132e545876084fb 0x17602e80d70241)) (q (w 0xdfc1c0832305dd 0x133608383a08647 0x1d82216c5930859 0x33c428844a98952) (w 0x1d8218ec31d09cb 0x112c28844f981da 0x102427983ce8a13 0xa461488760879f)))) (q (q (q (w 0x1f8a076c0ed04c9 0x20f41c441ef83de 0x3592132c99d0f66 0x4921c4c3ad0ae6) (w 0xcb43b044098026 0x69e0d38760865b 0x1d820cdc19b0ec1 0xae43b042b5856a)) (q (w 0xade15b87608573 0x1d82190c3210ec1 0xaf43b042bb8576 0x3c614d80f0857b) (w 0x1d8207bc29b01ed 0x38c3b040e981d2 0x39e073876081c7 0x1d82157c2af0ec1))) (q (q (w 0xbac3b040ef81de 0x6860d0876085d7 0x1d82173c2e70ec1 0xa3c3b0428d851a) (w 0x68e0d18760851f 0x1d820d4c1a90ec1 0xa6c17741ab8356 0xbb614d82ec85df)) (q (w 0x6ca0d6c29b0359 0xa6c0da41b38536 0xace1598760836b 0x1d82198c3310ec1) (w 0x240c3b0451b91ee 0xc0e14d83028aaf 0x1d822b7c9ed0ec1 0x26fc3b0457b927a))))) (q (q (q (q (w 0x171648787608b83 0x1d822ecc95b0ec1 0x27dc3b045db916a 0x17d64eb87608bc7) (w 0x1d82301c9d90ec1 0x2d143b0462d953e 0x18c656087608c5f 0x1d82321cb110ec1)) (q (w 0x20ac3b0455f8abe 0x19b641e87608cbf 0x1d82337cb530ec1 0x2b743b046799716) (w 0x19fe5f387608cfb 0x1d82341c99f0ec1 0x21c43b0469398e2 0x1a8660287608d3b))) (q (q (w 0x30ea19bc29b066d 0x2de43b046a38536 0x1aa666487608d4b 0x1d82358cd950ec1) (w 0x8243b046b79ae6 0x1aee71f87608413 0x3b62334c6690ec1 0x3b5c3b046bd8536)) (q (w 0x1b0e4d687608d7f 0x1d82362c29b11c9 0x189c3b046c79dfe 0x1b3673f87608c4f) (w 0x1d8236ac9af0ec1 0x2e4c3b046d79ea6 0x1a3634687608db7 0x1d8236fcf9f0ec1)))) (q (q (q (w 0xa6c0a446e79322 0x1bc614d901a8293 0x1d8231dc63b0ec1 0xbcc3b0450d8a1a) (w 0x1bce14d8dec85e7 0x1d82380c29b0fed 0x1d143b0471b901e 0x1cee43387608e73)) (q (w 0x1d820ccc1990ec1 0xac43b042998532 0x55e0ab87608563 0x2b20c5c18b0ec1) (w 0x2f7c3b040ad8536 0x1cfe55487608e7b 0x1d823a0c29b1081 0x5c3b04387870e))) (q (q (w 0x1f603e8760802f 0x1d82057c0af0ec1 0x2dc43b0436586ca 0x1d1668f87608e87) (w 0x1d82174c2e90ec1 0xa6c0d744e789ce 0xa6e1948760835f 0x1d82194cae90ec1)) (q (w 0x3b43b0445588aa 0x54009890881db 0x33e28e80ce802b 0xa823a3c1050edd) (w 0x54a06fc0df1e4a 0x95c4f2415182a2 0x95e03080be82a7 0x16ac2fd840d0a81)))))) (q (q (q (q (q (w 0x1d364b2840a8e97 0x1872295c18d0a55 0x28c23a7c65b051e 0x260c20347518612) (w 0x13bc28c8c0919e2 0x12e423584a0880f 0x55c30b8c448eab 0xfe420180450cfa)) (q (w 0x180c29e40458e72 0x180e3238aaa8807 0x165c1da89c70d1d 0x184c2578c2b0b9e) (w 0xf0432584ad0c2e 0x11ac25d8804876b 0x1d5e4c187d88d1f 0x1bb43ef8c6f0ee9))) (q (q (w 0xf9c23584bd0d1e 0x1bb43ab840a8ddb 0x462376c46b0602 0x11ac18047578166) (w 0x1d5e3ab89528603 0x1bcc25a84d30815 0x11ac25e86091822 0x31bc3eb44d38602)) (q (w 0x34b41b34759871a 0x1d7e1c687728ebb 0xe1400681470eb2 0x12f435284890abe) (w 0x1bb41f38bf308d6 0x1d0426987568eb3 0x1d5e1f384df0eb2 0x4644038b130965)))) (q (q (q (w 0x1f92259c4bd09c2 0x11ac25986471762 0x1d5c18086ed07ce 0x13a42698cb68eaf) (w 0x157c05984b50816 0x1d5c18084bd0016 0x18f41c687d68167 0x11ac24483850ebe)) (q (w 0x1bb405984a90c8e 0x12cc25e8bf307ce 0xf9c23580b301ca 0x11ac25e848b0602) (w 0xc0663780808167 0x1eaa259c99d0f49 0x1a12132c7a504ca 0x12d6323865909e6))) (q (q (w 0x129c1e385090815 0x1a2c4e386110aca 0x170c12586af185a 0x2408c44a789de) (w 0x183e30782b889a7 0xe4c2d585990a71 0x99e133837a8d5f 0x17ca376c2830571)) (q (w 0x102a3abc9311062 0xc2445c47598cb2 0x1efc45087268ebf 0x10fe21f8ae48ec3) (w 0x2fe39480bf0e19 0x1dea3b2c8a10e3d 0x14a4078476790b2 0x1224248861708de))))) (q (q (q (q (w 0x102a078c599072e 0x34357806d18c6 0x5ac30b846d0d46 0x16641cb84891292) (w 0x10f446240f181e2 0x11bc20586a3001a 0xefa294c599072e 0x321dfc40b087a)) (q (w 0x1a8e1cb80f10e72 0xefe1df84490839 0x197e36f86170cbd 0x197c1cb83bf0d45) (w 0x2fda078c59901e2 0x1d1a078c0f108da 0x5b438643bf820e 0x37743dd465f82ca))) (q (q (w 0x5a42368d45018e 0x112420580f10976 0x3c425f87c7087a 0x3c425f87c6887b) (w 0x10c02082e28893 0x1abc20546a387fa 0x5023a3c6110cb2 0xa4430e404f809e)) (q (w 0x16b40d485408283 0x1ea640484488c3b 0xf9441384ff161d 0x4346cd82c70c0a) (w 0x1f640dd874887cb 0xe5c3f1863707ca 0x23c224843d0b32 0x37d40db83e489ff)))) (q (q (q (w 0xe5c27f87e30fca 0x18dc224843d0b32 0x24fa1f2c08f0f52 0xf943dd44ff8c16) (w 0x1eea1f2c0f10976 0x36d23d4c0f10976 0x4440b4811f018e 0x1ea622487a9072e)) (q (w 0x2162236c46d0a51 0x68c236818d07e6 0xf943b18599114e 0xf963bb87a90d5e) (w 0x13fa1f9c08f0f75 0x17ea294cbb30b92 0xe5c2d68541044a 0x1a8a112c43d0b32))) (q (q (w 0x12c1fe404f809e 0x98c0e3806d049e 0x229c11181ad0b96 0xe5c02786190526) (w 0xd4c324843d0b32 0xb8a025c3e5044a 0x6b41008203016e 0xf9411283530c92)) (q (w 0x3c425d804b0a9e 0x80629483d2816f 0xff41038b8703b9 0x18645f082e30402) (w 0x153c05b88a70c22 0x12ec2cc83970096 0xd4c324843d01e2 0xff2025c3e5044a)))))))) (q (q (q (q (q (q (q (w 0xa400f88a70402 0x16641cb804b000e 0xd4c21e80f10976 0x2ea025c3e5044a) (w 0x1664112804b0a3a 0x12e078848507ca 0x2de312901d054d 0x49205dc7610756)) (q (w 0xff423f805502da 0x31c21e80e50176 0x16a40c680f10976 0x6b4224804b0fca) (w 0xa41cb85390b5a 0xa40068599114e 0x1e0a05dc599114e 0x2dc3df8c0f05fa))) (q (q (w 0x73403683fd0756 0x16a42d681ad0176 0x14e40c680290fca 0x10f42cc8397114e) (w 0x12c06383e50892 0x127a05bc0f10976 0x394006804f067a 0xf9421e85990ec2)) (q (w 0x2ac401486190c16 0x12c13084490fca 0xe5c0c680f10976 0x98469d80b70a5e) (w 0x12c3f280f10976 0x158c39a40298892 0x1d843f180bb9142 0x127c3c840eb81d6)))) (q (q (q (w 0x1d820b6c33d1d06 0x13c00680e50176 0x3ac3f18c0f02da 0xa474985410b5a) (w 0x98405b860b0c32 0x12ec2cc83970096 0xf94224843d01e2 0x1f9445d87ba8053)) (q (w 0xeac5d984231bd2 0x30a4003802107fa 0x11845ab846d0b5a 0x14e4357860d0c26) (w 0xa46da8d45114e 0x3c425d8599072e 0xa61f28449087a 0xcf41a988530fc9))) (q (q (w 0x1834237800d009e 0x10f46da8d450dbe 0xa341cb85990c3a 0x13a025c3e50052) (w 0x25843f5864906a6 0x12ec3df867d0f1e 0x166430e843d01e2 0xf542ee8047072e)) (q (w 0x12c1f28029051a 0x14e41598fe2809f 0x16641cb85a91d26 0x1cba05bc04b0052) (w 0x13e405dc10309b2 0x13c01484490096 0xd4c3434029816e 0x13e035843e8097))))) (q (q (q (q (w 0x1ae14c85a305b1 0x3205bcb1b0c59 0x349c35280e581ce 0xe6c02b8d5281d7) (w 0x5b625f846681e3 0x69e19681a70575 0x302a100c1a90575 0x191c47c4203867a)) (q (w 0x1392112c4ef040f 0x2d625e84ef016a 0x924205844308d1 0x18ec32a85b506e2) (w 0x1bfc34e867519ba 0x1c1a124c4c3030a 0xec20a1c14302e2 0x47a127c4bd07c6))) (q (q (w 0x93c0ae81830d72 0x2cc05a87b3020a 0x7dc0f787ba849f 0x1fec127c661049e) (w 0x111c25e851109be 0x26743dd42618516 0x3f82127c261049e 0x47a130c2bf077e)) (q (w 0xafc276828b877e 0x12ba159cd5702ba 0x106c1308e250de6 0x355c0c182b30a22) (w 0x23c4954261818e 0x122c23583bf1fc2 0xafc6ab818304c2 0x98425c83f284c3)))) (q (q (q (w 0x18f43d942618f5a 0x57422185168567 0x13b41728aa50e26 0x1e7413081f701b6) (w 0x6c5314261849e 0x13bc55f887d0696 0x11e431e87a30ca6 0x6e127801d0f2a)) (q (w 0x358217ec3090ad1 0x12842058a63005e 0xbe23584b907c6 0xdc62b3808f0f2a) (w 0x93c1b8801b0f25 0xc0c05c401b84c2 0x1b8478943039126 0x16d445f8c3d031a))) (q (q (w 0x147432583030816 0x93c15f8a63005a 0x19c2181c56704c2 0x3584205865505fa) (w 0x6c2c4874904f2 0xc0c06d82610ace 0x1eac6b0835886e3 0xc0c1b8827914ce)) (q (w 0x1d242b98567049e 0x992181c01b0b12 0x6c2b9830303ee 0xc409987bc8607) (w 0x1d24181802f011e 0x93c2c4857d0b06 0x6e00d856704c2 0xaca017c4ef1605)))))) (q (q (q (q (q (w 0x1f42049c40b0126 0x35d2099c79d0dca 0xf8c063840b05fa 0x369c23584b90916) (w 0xbf604787bb04c2 0x98420586550ce1 0x1f5a181c8030612 0x19d401785b50c7a)) (q (w 0x200c1848303025e 0xd6677286748607 0x93c18186250275 0xbc159401b8036) (w 0x98400d8093025e 0xbe0fb801b85fa 0x1e943c9838904c9 0x93c17e801b005e))) (q (q (w 0x4c405e82488037 0x1a3435b8dd50cae 0x1c2434e86750d26 0x130c0af835d0e4a) (w 0x484063812302ba 0xbe3c9874900ca 0x1b340ae818503cd 0x414127801b005e)) (q (w 0x1b54063828a805f 0xafc36682eb02ba 0xefc79040938036 0xafc3ca872700ca) (w 0x23c00d8209049e 0x24e01780930e92 0x35d42af84e10019 0x24c6d38e250972)))) (q (q (q (w 0xbc34e86090c26 0x2b42017c01b0986 0xe8437e40939316 0x2ae436a40bd820a) (w 0x6c36682eb02ba 0x242c0a18722825f 0x4bc32887488263 0x5740c280928277)) (q (w 0x1ae424383590127 0x16d409d80c70d1a 0x19d4336824f0816 0x6c34e86550986) (w 0x18dc0978749005e 0x16941e389888287 0x2400385f90232 0x3cf42208b4b0b9a))) (q (q (w 0x13b420285bd0362 0x93c04940098462 0x3fda049c12f0e92 0x2342ad8361029e) (w 0x145c221841f0836 0x240d585330126 0x19bc0c6850d0462 0x19d412782bf018e)) (q (w 0x184c30484c31376 0xbc00d869d0cae 0x13b4202812f0e92 0x4c2004c13b0286) (w 0x37f2046c183030a 0x4c4383868d018e 0x2b6a098c7491316 0x36c466e8517067a))))) (q (q (q (q (w 0x1954261808d0262 0x23633687a30d3a 0x10ac2218a170bc9 0x1f8404984ed0a2e) (w 0x16a42da840b177e 0x19d432a8009011a 0x4bc3a486370d3a 0xbc00d84c3049e)) (q (w 0x1e92004c02f03ee 0x6e310857d1cea 0x12400d801d03dd 0x61a00dc66107e6) (w 0xc34518402f8b26 0x23636387488093 0x1a42049c56d0dc9 0x70a084c0ff0212))) (q (q (w 0x4241648e07006a 0x18dc7f286ad0d6a 0x1db4015876e806b 0xf040bb412f8ee2) (w 0xd614280348263 0x4ee00480890edd 0x20dc1548d070f81 0x36243ca414382ba)) (q (w 0x20dc5c4801b0dea 0x4ec44d878282ef 0xe3461481b8830f 0x182432a83850816) (w 0x61c4dd86711076 0x356425f822d02ba 0x1f043db801b0f2a 0x309a0c3c76f02ee)))) (q (q (q (w 0x5e4385884f09be 0xaa4184814306ce 0x5dc3e08341030e 0x50e09d87830ede) (w 0x4ec3c1883708e9 0x5e610d874882ef 0xc1a0c3c4350579 0x68c3a4412d825a)) (q (w 0x6ae30a82b68347 0x1e9a0e1c417091d 0x161400041e789c6 0x82631386c283ef) (w 0x210dc5750001 0x85c3a4422d8ae2 0x92644f8748842f 0x21a4508841b0bf1))) (q (q (w 0x93e2c68e8d0b86 0x986165858d0e99 0x13d41f686111859 0x165420782658816) (w 0x12d45088a5105a6 0x27142b2428b8b86 0xd441a78611096e 0xf1c5ad8c2d1022)) (q (w 0xace32285c309ea 0x17dc22782e50e19 0xb261a785b30ee2 0x28443228b5b15b2) (w 0xacc2058af90f2e 0xb4e2e184b50516 0x5740af83230e51 0x1dc403281050246))))))) (q (q (q (q (q (q (w 0x91416a42fd8e92 0x2fa122c5a306f6 0x37240c440bf864e 0x2fc1bf82390366) (w 0x1044227870d00c6 0x18e3a485b30bee 0x10ec0ea84ab1d1d 0x185432d824500c6)) (q (w 0x1a1c17e86110c26 0x1e5c50882610c8a 0xa2c159840b15f2 0x18e16985c3096a) (w 0x1e5c03182c90695 0x12d4159840b15f2 0x18e50885c30516 0xeac61682c50581))) (q (q (w 0x170c67a8e2309be 0x44419e80bf8c8a 0xd3c3b880630f6a 0x93c61587468223) (w 0x1a1c30880630b1a 0x6ce2e186450222 0x25945a08c950815 0x44434386591422)) (q (w 0x912130c5c30c8a 0x6dc6cd87711286 0x137c508842113aa 0x444343861516b6) (w 0x1e5c3e185c30c8a 0x18c3da82610b26 0x2d6c27b81b30e92 0x191408886870cb2)))) (q (q (q (w 0x9842ca80630b86 0xeac0db893680c7 0x446086855b0aba 0xb040d9c3ab0731) (w 0x44427f833d1c46 0x91632285c3021a 0x9863438f0d12c9 0x11ac63084251625)) (q (w 0x9cc11c428b8786 0xb1625f8c228567 0x5aa164c32d12f5 0x1cfc0a7416b897e) (w 0xbf60b78f3e85a7 0x3204cc16f0131 0x167c3a440a5814a 0x7be07a81ee8607))) (q (q (w 0x3d2183c6470a7d 0x83c07a43238aa2 0xd6625f89a2841f 0x9f21b0c647079d) (w 0x13d41da427d889e 0xe6625e840686e3 0x21f2133c35104cd 0xa3403e439b8ca6)) (q (w 0x75e2e381d680fb 0x2b52025c6490095 0x19042a643b182ce 0xf3e322845e876b) (w 0xc5218ec4bd0639 0x36400a43158c56 0x171418b81aa802b 0x9ac3a440d98c2a))))) (q (q (q (q (w 0x9ae13787488357 0x1d220cec19d0e91 0x97c3a4419b8336 0x9be13b874884bf) (w 0x1d2213bc2790e91 0x16443a442798b36 0xf962ce8748862f 0x1d221f9c5950e91)) (q (w 0xbac3a444058b2e 0x9ee13d874885d7 0x1d22131c2630e91 0x1d43a44205840a) (w 0x1be037874880eb 0x1d22034c0690e91 0x6843a4406d80da 0xb9e17387488343))) (q (q (w 0x1d220e3c1c70e91 0x72c3a441c98392 0x7460e887488397 0x1d220e7c1cf0e91) (w 0x6943a4419f833e 0x1ce0398748834b 0x1d22106c20d0e91 0x84c3a441cd839a)) (q (w 0x84610887488427 0x1d2210cc2190e91 0x78c0ef4215842a 0x76e0f181da83bf) (w 0x6c20eec1e303b9 0x78c0d641b183c6 0xbc60f182f0835b 0xbba03dc1e300f5)))) (q (q (q (w 0x198c07a41e383c6 0x101e0d1853c85df 0x14f429c82310359 0x103e13b8218835b) (w 0x76a208c1cf0ac1 0x9e420342438486 0x10463268410882f 0x36ea20dc0fd0701)) (q (w 0xf601e83ad00ba 0x35c0908013054d 0x834456800c8027 0x3f420740218042) (w 0x26604c812481af 0x85c66f819d1d05 0x76c1f9419d81fa 0x170c308855b0aca))) (q (q (w 0x3a40d341db985a 0xbac1bd41a78c2a 0x9ac1318222841b 0x73c07e89bc84c7) (w 0x16ac1ce8540854f 0x9dc13c85fa875b 0x29a207c44b0b56 0x1a2201fc0ab007e)) (q (w 0x61a055c68b055a 0xac259418789f2 0x124c0a481b8855b 0x73408b82d88293) (w 0x106e1a7841a883f 0x109661185591745 0x1f0a21ec0630f09 0xe74248443f9462)))))) (q (q (q (q (q (w 0x1f2474687c2873b 0x3e2221c5850afe 0x24e207cc3c503a2 0xf1618b851d034a) (w 0x1f0a05bc34f016d 0xd1433d444797e6 0x88c149819c868b 0x85c0d5825f036a)) (q (w 0x67620281cf0432 0x5e20dac5a70f95 0x68c354444984d6 0x117e12f8222889f) (w 0x84a167c649059d 0x1e5a234c2db1062 0x15c42b987c90052 0x3552236c7c510a2))) (q (q (w 0x1340ee44758c8e 0x2d2c13982cf0db2 0xd3c1bd826704ee 0xb540e3807c88ff) (w 0x172c25a407d8642 0xeec5c485db0816 0x121e3ab8674890b 0x2e2420584f311f1)) (q (w 0x102a24fc3bb0c8e 0x3f423f44a19712 0x12ae1bb878088ff 0x12ce1dd84f30941) (w 0xea2270c19b0695 0x365c45280410b5a 0x1c435840b09e6 0xea62f485e70016)))) (q (q (q (w 0x107e1a780fd083d 0x3e618185c301f1 0x10c111819b02f1 0x133c3bd40438392) (w 0x13de25a840a899f 0xfa61f48029047d 0xbac10684e10579 0xfcc0e58ed489ff)) (q (w 0xe6c27980268a1b 0xc64378402790f6 0x28ec41086710826 0x357a18cc6530cda) (w 0x98c29c8c571ac2 0xaa45db82fb0c22 0x29ba17dc2790b52 0x2243b5439b89da))) (q (q (w 0x2243b645178012 0x98a294c7810012 0x14be2f885f7195a 0x9e42d6826b0bf5) (w 0x13bc0a38cb08a67 0x3c5c3bd45398c8e 0x163451b453f8b76 0x1940ae8ad08a9b)) (q (w 0x2c646c80b08ab3 0x1e22adc5c31682 0x39d43ea4569803e 0x1dea2b6ca6d0f62) (w 0x11522c8c7dd1c02 0x61414d445585d6 0x88c0cf89068537 0x1a2c32d840b0ba2))))) (q (q (q (q (w 0x143e28e86890a1e 0x88c16a81ab06f5 0x1a24345865b0ba2 0x364342459585d6) (w 0x51c211867d0baa 0x11ac25c81eb0a72 0x122a06cc4ef0c8e 0x4fc205448b8cfa)) (q (w 0x142c251413f864a 0x6ac08d83810e82 0xa4c1118689130e 0x7c416c8615052a) (w 0x3f40e782a71446 0x1dca149c34f0c8a 0x165e3b687750126 0x1c9439680930e55))) (q (q (w 0x16660c18da48127 0x23fc44b83090565 0x67c2d68541070a 0x1db406d859704f2) (w 0x30dc3ac86888a83 0x1cb22cbc64709de 0x368a1f7c7dd07de 0x60c42f459b9022)) (q (w 0x1e6c1d087108b3b 0x1e60e480788b3f 0xdba021c0430425 0xfcc13b8b4112ca) (w 0x368a1b7c5c30496 0x19140ed8565009a 0x30b430885c31022 0x16cc2fb41db89de)))) (q (q (q (w 0xf1c20585658896 0x78c15741db83b6 0x1224285838106fe 0x112c2fb8413091e) (w 0x184c32d840b1696 0x92c5ad8ea7064a 0x14ba157c36f0b86 0x9e411a82330792)) (q (w 0xe0419c83491d06 0x1c5c0c284571372 0x3f4468873304ae 0x66c741433984ee) (w 0x9dc03e820d0c62 0x67c2d68be28693 0x1bd425f85148793 0xdcc109435986b2))) (q (q (w 0x8c41d4859703c2 0xdc27788a50ba6 0x17e42e58ca71802 0xde181845104ee) (w 0x1db44b78c810e05 0x191c277831c86e7 0x16dc0cf853a863b 0x8ac11881788753)) (q (w 0x142e43783668463 0xd9228ac35f0f39 0x45e17381cd022e 0x14521b2c52d0f01) (w 0xc34293452d805a 0x8640d185a08a5f 0x2e9425642198422 0x1a24345861318ce))))))))) (q (q (q (q (q (q (q (q (w 0x14b43e345a58c8e 0x16d604a87e28b4f 0x16de2d388370265 0xd861dd83610941) (w 0x16dc2ddc5ff0fc5 0x16f62b987948b6f 0xd842e3c5ff047d 0x16f40dc45cd898e)) (q (w 0x16dc2e685c7003a 0x16de3e387ad0b4e 0x194c47c8faf0de9 0x191c3bd81af0b7b) (w 0x171e0158080835f 0x59c55245cd8b6e 0xc6c1ed83568bab 0xb40158081169e))) (q (q (w 0x1e743c585b70fb2 0xec70345e58f5a 0x65c356869100b2 0x393c15282a1050e) (w 0x37c311863301b6 0xbec11f403b8fb2 0x37e2db85e50a46 0x37c01d88f90f41)) (q (w 0xee2db84ef0c8e 0x1f8c0bb8e4f0061 0xac2f2803b0f2a 0x16c433a40318b6e) (w 0x88c17f88928077 0x220c01d85cb0816 0xee22d85d70776 0x67c38b826b122d)))) (q (q (q (w 0x15b47ed853f0b5a 0xec37c80db01be 0x16dc2f280310612 0x17942db803b0f42) (w 0x6a018c0310612 0x1e543f180df82ee 0x16dc01585e50062 0x8943f14031981e)) (q (w 0x22c11c41778b6e 0x66c32c840b0b66 0x13bc61b8a290d12 0x110465741978c8e) (w 0x9e40d1874b0816 0x8e663a85cc844b 0xd5c172825b0761 0x177419e823f956e))) (q (q (w 0x9ac0cb42878c6e 0x191c27782871452 0x8e4184830f0e5e 0x173401885b70bca) (w 0xac3dd879d02ee 0xc63c587ad0b6e 0x4b20bbc1ab1795 0xaf40bc873f0356)) (q (w 0x6842e081c70b42 0x2dc4de808d022a 0x191c146807d0af6 0x1f8a08ac41f01fa) (w 0x169c26385ff06c2 0x3f40f8412d8f8e 0x8e60d5834a832f 0x60c21a81770705))))) (q (q (q (q (w 0xc1c08a417785d6 0xa1e00487e2822b 0xdfc32d81ab08bd 0x348c150c4970d12) (w 0x18dc40180db0612 0xd5e26d866285f7 0x5dc14d84150179 0xe7c14382fb05d6)) (q (w 0xc409684ef0c8e 0x1e844b18722817b 0x7c604480fd03e2 0xa8c18481830541) (w 0x1dac00482851006 0x380c38341f183e2 0x45414d890b0ed6 0x18cc0f882eb02ee))) (q (q (w 0xc432380bd0f36 0x1dea05ec12d09de 0x11d401d41158672 0x167420780928077) (w 0x258c2a0834f0b2e 0x229410e8277022a 0x4b405e803b09de 0x13bc32382fb0062)) (q (w 0x842049c031025a 0x13fc50c85530ad2 0xc840cd829b06f6 0x9dc175823d02ee) (w 0x31242ce41158062 0x1dac4b182850e46 0x1e6c00187a10c66 0x87401d81150126)))) (q (q (q (w 0x2f42ee8277114a 0x1eb4018812d09de 0x24e03e847e8077 0xb405ec0010f75) (w 0x15cc3cb41158076 0x406d82dd0f8a 0x1e9a096c03b0f76 0x1e4c3d587a507a2)) (q (w 0x1e4a096c03b025a 0x64c3dd802b0712 0x10e2096c03b025a 0xd240ae805518be) (w 0x68c34181790dae 0x1eec00085670a46 0xbac01d811504ee 0xc63d68031025a))) (q (q (w 0x1f6201dc1710245 0x3fc34f86e30bfa 0x216c092811f0066 0x124c1ea817d01b6) (w 0x31fc7bd40338c6e 0x216c3f981090d5a 0x1894019817d01b6 0x6dc1084033850a)) (q (w 0xc401984aa822b 0xce1cf8637172a 0xb32096cc91073d 0x2ebc205880701f6) (w 0x12f4636864708ce 0xeac56341f189de 0x57408f80fb13ba 0x1e3c4b1872103e2)))))) (q (q (q (q (q (w 0x36c25e83eb016a 0xc40968c210f12 0xce3d6803309de 0x18943dd8a8901e9) (w 0x27460787ca816b 0xcc05ac0b5025b 0x8f601587ba83e3 0x1eb43c5803303e2)) (q (w 0x13cc35f80b88067 0x20dc5c4851f0816 0x112205cc6470776 0x3ccc2ea41f18336) (w 0x15242fe81bf0dc6 0xc41ea86370002 0x1192143c7d905c2 0xa1c3c542a189aa))) (q (q (w 0xa8e2778c20850f 0x2a6054834d0d31 0x23423481c70aad 0xb9c14683e50346) (w 0xfdc11885be859b 0xf94203853b0726 0x342c14342dd8346 0xd262ff87c68673)) (q (w 0x1f8405c834d8fc6 0x312a05cc0330672 0xc427782871842 0x15c43de40b98172) (w 0x141a19cc01d0372 0x2c7c3e287b909aa 0x192416643618fe2 0x3c1a166c89506c2)))) (q (q (q (w 0xce43f182cd140a 0x2e414380330062 0x20dc2b587b68067 0xcc1a6801d0372) (w 0x8f43c580b9050e 0x20c4108401d8172 0x743d6403385ae 0x1ddc1bb87c6803b)) (q (w 0x3cc2a887b88173 0x1ed2079c5710672 0x2092143c7c5045a 0x1b14200861311e6) (w 0x12f41cc815d0306 0xac3dd864709de 0x2e600e80310172 0x2e2166c26f1e95))) (q (q (w 0x3cc05e80b987ce 0x8f405c87e1050e 0x1d40bc40b98172 0x18dc3ba40bd84de) (w 0xd2c16640f38c66 0x19b41a642d78336 0x1f7205cc01d0172 0xc1c27243398a8e)) (q (w 0xc405c84ef097a 0x192403e808c869b 0xd3411e80b886c3 0xa9443a811e8173) (w 0x97c298434d8c4a 0x1eb21c9c1830702 0x31c2c340b98172 0x84c03681e087a3))))) (q (q (q (q (w 0x9dc181826702f2 0x1f1c24f85ba83c3 0x118c05642678172 0x2b607982670f76) (w 0xc240ae80db0699 0xd3c07e847f0702 0x2e413b80ad0c92 0xdc1cc40ad803a)) (q (w 0xf54056823d0006 0x7405c85dd0062 0x13840f040378f5a 0x11c1758277041a) (w 0x1c2056c3d50bba 0x172c47485f913b6 0x10d4261868305aa 0xbac05680718642))) (q (q (w 0x2e401b830304ee 0x93200ec031003a 0x259c2ae85610796 0xde08280128063) (w 0x298c09940ad850a 0x2b401a85210173 0x1ddc00e85430c46 0x78607a87ba815b)) (q (w 0x160c1b2426791e2 0x2b21a6c77f0f1a 0x17bc3e440ad87ce 0xd3413387970f6a) (w 0x303c0d740ad815a 0x216c1b185e084cf 0x148413380351006 0x99c78b8e5c84cf)))) (q (q (q (w 0x3c5c3bc42678a86 0x1240d7426784ce 0x99c5318f170ee6 0x6be3c580ad003a) (w 0x19142de8c0f0fc5 0x6bc05680cd003a 0x6c02487e284cf 0x3343ca82670f6e)) (q (w 0x6e056802b035e 0x2b400d802b00ed 0x340d280ce8037 0x102c11184711182) (w 0x147420288bd0752 0x12606e81cb03a2 0x1d9c01a817d0811 0x303c06d877b0f96))) (q (q (w 0x148428e8c2b0092 0x2b620286450a86 0x26602a80750131 0x2640bc82510889) (w 0x10143bb8859031a 0x15e43f0409981b6 0x5f40928015006a 0x36c04c8a5f1f82)) (q (w 0x188c2a180ad05da 0x19141c782e2802b 0x18640b380db11e6 0x101400a81cf0822) (w 0x7400d878b0782 0x1e3a04cc0b5002b 0x2643c283750bfe 0xc2c0064015802a))))))) (q (q (q (q (q (q (w 0x4c44ee833b08e6 0x26625e89830782 0x7400d8405047a 0x21fc2434015802a) (w 0xe7a00dc5c30c8a 0x32d2056c78b1e2e 0x34ac19e88350612 0x7407a87e30f6a)) (q (w 0x2d4478812c816b 0x1e0a05ac0ad002a 0x2b405a87850646 0x156c1f68f7c815b) (w 0x92c2778c2d0c22 0x1bd41358564816b 0x157430886850096 0xfcc2e18645039e))) (q (q (w 0x37c62a87e28097 0x37605a802b0f2a 0x9ec34383cd0e15 0x1144216855b04a2) (w 0x1dbc2e1864501ba 0x2b405a802b0096 0x33400e801507e6 0x541f980ad016a)) (q (w 0x1a6c16c4015803a 0x1ddc1a780fd039e 0x1f2a025c015003a 0x5400e804b125e) (w 0xa9418482cc815b 0x3ec08f81650e1a 0xb6414187290d7a 0x3f40e782a712c6)))) (q (q (q (w 0x2b40258771069e 0x12e00a8623003a 0xdc01a40ad86ee 0x1e5c49787cb062a) (w 0x12c14280ad0f92 0x54311801d0a86 0xa9c30c8410806b 0x10141e08777006f)) (q (w 0xddc00e8015006a 0x97421d40358f8e 0xa9c51190030c32 0x12e1a780fd039e) (w 0x1ed402583770edd 0x5400e80f50fc6 0x27f4208404b806a 0xb6430c856701f6))) (q (q (w 0x3f40e782a70002 0x17fc3b887b5069e 0x12c01a8015003a 0x1af475c87b4815b) (w 0xd402580ad0bfe 0x99201ac01d0a86 0x2c22025c5c3096a 0xd41f980631d6a)) (q (w 0xd600a8623003a 0x2b61538615130d 0x37633b8fd71fcd 0x1bc32c812901ed) (w 0x214050840b029e 0x37fc38140a1889a 0xc9c01880a101bf 0x143c627834b0356))))) (q (q (q (q (w 0x1dcc28e831707da 0xe6472e876b0dca 0x1dec4b1871f0306 0xdbc32280db01ba) (w 0xd411e80ad09de 0x262018c01d002a 0xbec01840a1880a 0xd411e864509de)) (q (w 0x12200ac01d002a 0x1014322851d1856 0xd650287308063 0x1261dd8b8909ed) (w 0x34dc111828f0571 0x147427381a30a1a 0x159c09940ad87e6 0x134c65b40dd862e))) (q (q (w 0x102c1d184f31942 0x68c29e83ed117e 0xafc05c86450a3a 0x541cf84c701ba) (w 0x3206ec7e3003a 0xff2039c06d00e6 0x1c4c215838500ea 0x34bc3e88b4f0a4a)) (q (w 0x37401883c1080a 0xc47598623003a 0x1e2c3f0801d01ba 0x1f1c2ff87e30f8e) (w 0x170c02487e28063 0x12431182a080eb 0x7401880750b86 0x1f1c2ff81e10f8e)))) (q (q (q (w 0x30ac05282228063 0x68c0de80cf0a1a 0xfcc322851d09ce 0x4443b8404981f2) (w 0xa9a03ac51d002e 0x24bc3f140a5851a 0xaf2067c031003a 0x14f469b84130e36)) (q (w 0x147418b81a30a76 0xb5c05e40dd85d6 0x4a633687e281ef 0xb7461584130729) (w 0x14740d1853b0a7a 0x33a096c3c1080a 0x259402541a58bfe 0x6be13b85c307e6))) (q (q (w 0x3742c186e50f85 0x6bc0d287c90f2e 0x6f600e80150062 0x3de21a82eb01ed) (w 0x31c23d852b0579 0x3dc3868165154a 0xbac26d8729086a 0x4b43e18fc10206)) (q (w 0x6f420280cf0cc2 0xbac0d781a50ee2 0x7400a8031014a 0x8c41488072819f) (w 0x14f420985bf08aa 0xbac28e81a30a76 0x47e080dd080a 0x740d287b5013a)))))) (q (q (q (q (q (w 0x33e0678031002a 0x5743f1842b1585 0x18c341867f1682 0xbac067827707e6) (w 0x5400e86450062 0x13bc32288f88063 0x3de2e38030819f 0xb1c19e80fb079d)) (q (w 0x185430d81b70586 0x8c15d82150506 0x16fc11582350746 0x14ec29e8d370826) (w 0x7428e83170346 0x28405c40238c6e 0x28406780f70046 0xc400a801d09de))) (q (q (w 0x8c11e80308047 0x2e61c584a08047 0x89402482050159 0x12612586451bea) (w 0x9840ae814b0151 0xbfc17a802b019a 0x17c41318ea7046e 0x102c22589650ab6)) (q (w 0x2e43f180491706 0x170c1f9824b016a 0x5400e86450046 0xb943d040238062) (w 0x1dca024c77b0e2e 0x2a943b5871f0906 0xe0c063815d0092 0xd2c0d5832109fe)))) (q (q (q (w 0x284067859501ba 0x8f41b7829b09de 0x8c17580a502ee 0x7432280150062) (w 0x32c7ad40158f5a 0x4140fc80110246 0xa1431b81690b0e 0x8e2098c9e803b)) (q (w 0x237a018c1391461 0x52024c25502ce 0x34e434440a19536 0x2cf419e80fb0756) (w 0x2963238dfb1ae2 0x2a625783ab1679 0x2a2056c1bb0685 0x32054cd7101f6))) (q (q (w 0x102c7c68d970796 0x244205cc40b0cb2 0xa142f081f903ca 0x542c2839f0c6e) (w 0x7dc3dd40dd8fc2 0x1f8406e80f7802a 0x4b63a7822281bb 0x28406e866d0f15)) (q (w 0x9541d840a18fc6 0x2862ff80a08297 0xaea0bbc5850d2d 0x3f42074c0e91412) (w 0x28a0d2c28f0522 0x2843e3407b80f6 0x20c00382d28143 0x20e1968200800f))))) (q (q (q (q (w 0xd2c0c6848106fd 0x20e21a80830576 0x13bc2e783c70b35 0x2ae1a580aa8147) (w 0x102a0d5ce970591 0x12f4636898306e2 0x1e8406a826c837b 0x1a5c3ee40d58e66)) (q (w 0x161434b87d883c3 0x2e20f2c015073e 0x28e27780a307e2 0x2e600a814b073d) (w 0x1e2a0a5c28f11dd 0x3ec0d540b98172 0x54c38980070146 0x2ac3ce843500ca))) (q (q (w 0x5427786470172 0x6f406e80a103ca 0x1e0f280a109de 0x188c06a83570e5d) (w 0x2840f280cf002a 0x1e0508399000e 0x1c1cf85590f39 0x2cc40d840a3802a)) (q (w 0x31c02a87450b8a 0x102c07d811f0246 0xdc425784d70b1e 0xf0404c81311306) (w 0xe7c15f82f103ca 0x574277801501ba 0x28405184bd000e 0x2ae18e891c8133)))) (q (q (q (w 0x26f45fa821d03b9 0xdcc30a8c670b46 0x13bc00a86470802 0xe9405540b9897a) (w 0x3fda055c4bd0782 0x2ac05c8aa50d2e 0x28c04c8183030a 0x1614050800702ba)) (q (w 0x3dc3f080dd002a 0x35ea003c7ad0fc2 0x2b3c084811d0d5a 0x28626087e28133) (w 0x1c4e18d2b0f41 0x1f52051c0150b12 0x15fc0038a431a56 0x34743e140ab802a))) (q (q (w 0x34743b940b98f2e 0x1f0a067c76b0eea 0x15d42bf87c5002e 0x1f8c2598abe81ab) (w 0x1c07a87bb01bb 0x1eea07bc5ff067a 0x20a43da4109979e 0x1f0c2218d1d0756)) (q (w 0x16242bf87c50f2e 0x47600380150aea 0x171c07bc0f70f8d 0x10b42c980b08263) (w 0x2c622885c31d4e 0xe9a0a9c8ff0565 0x8843908419034e 0x32b42fd82730452)))))))) (q (q (q (q (q (q (q (w 0x16cc22584db1842 0x5405687dc834f 0x2940d482b48357 0xafc3c4878705e2) (w 0x62c0d48152814b 0x1f3a0a9c5b3195a 0x78c0a980ad0d5e 0x29413985fb06f6)) (q (w 0x18dc15f86650612 0x18543088623002a 0x16cc225868b0b86 0x30dc34486590816) (w 0x1eec27786471452 0xdfa052c0070056 0x9cc1848ff71a46 0x69c3c486670b32))) (q (q (w 0x188c00a852108ba 0x102c34585c31452 0x13bc32386890cb2 0x1c61b802b0f76) (w 0x170c0d580a5814a 0x1eec22d84ef0d16 0x3dc0158131067e 0x270a098c33d000e)) (q (w 0x2d43448a430e8e 0x30dc00a864709de 0x1e520a9c567000e 0x16240a981930162) (w 0x2c600380150aea 0xcf407b802b0262 0x1a2a098ce2701ef 0x54e55f8aa7165e)))) (q (q (q (w 0x3761a480dd000d 0x62e6fa848d0485 0xafc1fa88370b21 0xfd20d3c007002a) (w 0x541bb81a70316 0x2a2415f8001000e 0x188c17080dd01ee 0x37600087bb0f8e)) (q (w 0x1eec27780a502a5 0x1c00a86370002 0x23ac4d381fc814b 0x1dfc469878700ca) (w 0xbc15f818b0c8e 0x1f6461686110b86 0x5431b8aa7014a 0x4c43dd84ef05c2))) (q (q (w 0xbe00380dd0002 0xd2c508835103b5 0x1f642e1824b005e 0xafc31b8aa7014a) (w 0x37409887bb05c2 0xbe00380150002 0x1c0518d1d0155 0x347441b87a08147)) (q (w 0x29400d87d4814b 0x15fc2c48567000e 0xc8c02340a5802a 0x15d43e287750f12) (w 0xe7c3dd80150b12 0x1d62055c0070bba 0x2be47468ea70842 0x1da43b5877316b6))))) (q (q (q (q (w 0x1e1426a82ee82a7 0x3d42b381530482 0x69e0c5877282a7 0x9043c283130f0d) (w 0x159c3118153034e 0x18d400a857f0b12 0x1c1cf87bb08c6 0x2ae01781310156)) (q (w 0x4c600a820b005d 0x19dc46181b71d61 0x15fc2ba80f70bba 0x2ac31b8015005e) (w 0x16ac02540f7800e 0x124c1fa85c3015e 0x12e00a8567000e 0x47409880f70212))) (q (q (w 0x2ae01780ab057e 0x69c3ca8cf11d5d 0x4c42e180b50496 0x542bf85890ace) (w 0xbc01580b1000e 0x62c3db40af8156 0xafc09880b501ef 0x2ac01580b1015e)) (q (w 0x5401785670afe 0x82c170402f800e 0x12142f640ab802a 0x1f4466a87d8815f) (w 0x42600a802f0163 0x1c00a883703c1 0x5401780b10156 0x1d7c05740ab8692)))) (q (q (q (w 0x3d43ee87b90bda 0x2ac1058014815f 0x1c05280ce8157 0x542bf85890a86) (w 0x1dbc00d87e2814b 0x6e2b38007014a 0x2862a180f70141 0x28c19e88c30095)) (q (w 0x6c15f86370142 0x15fc055800701ea 0x5401780dd03da 0x35200dc6231512) (w 0x1dc43c287b51e0a 0x6c08e80630172 0x2ac06e85890afe 0x171c00dc007002a))) (q (q (w 0x1c41b81088097 0x163409940638fc6 0x94403180b5085a 0x18e003801b005e) (w 0x7cc05a80af0f9d 0x18c2b385750afe 0x12c00d8623000e 0xac3dd802f002a)) (q (w 0x92c0ed40638036 0xbe2050c21d0b86 0x2b43ec40a38b5a 0x6c2052c0150096) (w 0xc2417882b50996 0x163430a8c0f0cca 0x29405a8c2d0142 0x18c00382510c46)))))) (q (q (q (q (q (w 0x13bc017801506b6 0x8f402582bf0036 0x1a5c2cf40638036 0x3d2400a804b020a) (w 0x1c3dd83d509de 0x52052c01b0056 0x383a055c637154e 0x29403280ab1fee)) (q (w 0x1e6a052c04b002a 0x12c31b8015154e 0x1c3dd82a3014a 0x2292025c01b0056) (w 0x170c345834f0142 0x2dcc06240a189de 0x20443238015094e 0x234c3bf84ef0b86))) (q (q (w 0xbc128842d0142 0xac3dd80b50b1a 0x28603180070036 0x270c3c480a31149) (w 0x28402585751486 0xac03187bb09de 0x5401782510036 0x102a00ac7ad000e)) (q (w 0x6e2e1824b0a9a 0xbe6cd89a70935 0x169425880fb0405 0x12e00a846b0c8e) (w 0xeac1ed88e30c05 0x286030825a80c7 0x1be034806f0019 0x31840e0828b0959)))) (q (q (q (w 0x28e25d846b0c8e 0xc1c052cc610815 0x2ae00a85a70d1e 0x16d2056cc2f0e51) (w 0x13425b40af840e 0x18c00c40b18c72 0x48c092814516be 0x54235864708f2)) (q (w 0x1e7419f823e8033 0x3cc2ee839f0173 0x2da06ac0ab019f 0x2de146807d0996) (w 0x7ac21188af0b69 0x5425c846b0a72 0x21ca06ec6470156 0x12e40a380dd0cfa))) (q (q (w 0x37600a846b0156 0x1c7a07bc7650ee1 0x3ec025858b19f6 0x542d381d90972) (w 0x4a4025c3e701ba 0x68c21f410981ba 0xa4439d82b90612 0x13408c411d81ce)) (q (w 0x6dc1da83ab096e 0x9bc08e806f0432 0x1f143b882e50e1a 0x11ac32381090a5a) (w 0x12c17580d9005a 0x2da016c01501ba 0xb4026c2eb0c8e 0xb63ce80dd0096))))) (q (q (q (q (w 0x109408c88850815 0x12e00a868f0976 0x12c07d8c170e5d 0x2c9c23584bb18a2) (w 0x2de01680150c8e 0x1ca41888a31088d 0x28c02580b70f96 0x191c25d8c51164e)) (q (w 0xb400a80b308d6 0x2de60b87328097 0x502025c3e70095 0x3ac43586590a3e) (w 0x12b402586a5014a 0xb425d868f18a2 0xb600a846b0c8e 0x1452025c0f30671))) (q (q (w 0x1f1c00a802d0d82 0x14ec1158212814b 0x303414b8223033e 0x174434082ed001a) (w 0x6dc25b855d0796 0x191c60588c301f6 0x541e2863708d6 0xe7a06cc33d0a3a)) (q (w 0xb406ec543003a 0x103428841098f8e 0x302c19e813f0912 0xb423584b9073e) (w 0x5408481d901f6 0x12e40a3848a8213 0x7446f2411988d6 0x3034148800d023b)))) (q (q (q (w 0xfb429e8f510cb2 0x298c1e281a30a3a 0x42408c80a50ace 0x11ac323802d0d82) (w 0x3543c5402d802a 0x21ac4428b12814b 0x35625d8c23084a 0x1e3c39986f90fd9)) (q (w 0x14bc38f41098ef6 0x1e1208cc8a10e42 0x42408c8771015a 0x29425d84ad01aa) (w 0x54103846b0c8e 0x42618d801c815b 0x15540a641198756 0x2ea42d9808b0566))) (q (q (w 0x1a2c32c85c90816 0x3ec605833d0d12 0xe7c3ce8119096e 0x87c00a846b064e) (w 0x22e016864715b2 0x4663bd8105016d 0x22c08c88a10e5d 0x207407b408b840e)) (q (w 0x1964344833d0096 0x3ec58983ab01aa 0x12ec5938815095a 0x2b643e3808b0606) (w 0x191c07980ad04ee 0x54016820708d6 0x12c06e87c68097 0x314435884ac8097))))))) (q (q (q (q (w 0x22e23586470976 0x29600a804b014a 0x1a42e480b10421 0x3bc30a800d0d0a) (w 0x13fc0c382b50312 0xc840cd856f0e76 0x29413b8ad905d6 0xb4045846b0c8e)) (q (w 0x1e2a025c0150096 0x17741cf86370172 0xb402586c1035e 0x263448b404b802a) (w 0x172422c88a1012e 0x67c29985f3075a 0xfa42b385230b5a 0x9dc00a846d040e))) (q (q (w 0xb43238ad9043a 0x2c4c32c849480d3 0x174c2568dbd01f6 0x1a425d8029164e) (w 0x11ac32380af15b2 0xb400a80f30ace 0x17d439e40698096 0x3c6456c82eb0642)) (q (w 0x22c29181a3019e 0xb42b3864700d2 0x1e3a034c0150096 0x6bc103877b1922) (w 0x31d41cf4097805a 0x25e0348097061a 0x3640e580531a7d 0x1e1c6fa851d0596)))) (q (w 0x25c3b4877f0afa 0xb40d7804b0ace 0x14e00a80690d82 0x147427381cb0259) (w 0x979bea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,1013416031312281672),(2,220453289377796),(3,17114726612),(4,139103321989175),(7,900799093063024662),(8,2147663877),(9,522446697188737029),(10,2089172),(11,127008962437172),(12,42373645592921855777125304437670215686),(13,9408924972111030395086),(14,459420491997159464),(16,64986515060305552884154408),(17,1135039063399112893),(18,1085491219684565152),(19,1148557008570081473),(20,132506520821961),(21,15100207189),(22,1148549861274738728),(23,609138438938087792938748141590),(24,563005484999876629),(25,472950223541218124266982146088),(26,8855139785649448198209),(27,77077581330123189646712872),(28,959372835784204340),(29,15944395137032),(30,215423632351540506054742949906),(31,7674638256168252833927),(33,574460400068223070638363279400),(34,574473397201542205999301558324),(35,869295340913229876),(36,563012080190791721),(37,77077286141694958757543976),(38,9408807857626909409320),(39,7969925795479465107591),(40,1013427027905683604),(41,77077286141694958757126184),(43,47831507533831),(45,29139809861637),(46,40135731363845),(49,631416523351591815068607111200),(51,21762140573662811898560516),(52,77077507511634893032833064),(53,8449478081103512387636),(54,110510113611816),(55,80274080735272),(56,5172611206155225509463818109321268),(57,110510717607976),(58,40878588658345834333469815890594422836),(59,1499222),(60,60452748093337568881442856),(61,4219251289307927616788253274832937),(62,9076667382909312073768),(63,72846340893926240267346056),(64,704566),(65,42373787515342087948130821173630369833),(68,16980385975),(69,9408839394920943394868),(70,1031427681042202664),(71,16980287575),(73,631423777865816817450250305576),(74,12885925941),(75,631423777865821340842898915368),(76,257521753346225520739598131221),(78,139103255052384),(80,4132399462224456990729),(81,1148557007630541001),(84,4503229787091758822713749588582441),(85,1148549861811683543),(89,123709488275657),(90,9408924972660920426711),(91,9297861642867714727958),(93,10470006881),(94,70125113998062017532010536),(95,77077913371455484730990614),(96,7084252354571519131708),(97,8523364137141049639047),(98,40136872591401),(102,1013427578131185728),(104,22542136090629),(106,9408807868623234850973),(107,72846340790326953545629736),(111,819734301918019604),(112,25389360799403214108672004),(113,86321663205428),(114,959348643239854132),(115,117107988783156),(116,6936777500419930759220),(117,8449577176790337634356),(118,7859096689706898915380),(119,117107988668468),(120,1842020079907446816),(121,15436529783),(122,8322211925),(123,8264961085924356571189),(124,9408924972109150609448),(126,106115288719400),(128,53330005270545),(129,1024092),(132,3578997151559049453608),(133,56631157776391),(135,3210111805282712813596),(136,609138438975003871654152167479),(137,391853303446970375),(138,6789194542828612812839),(139,968374534258720808),(142,74357498236005668642414632),(149,12886081569),(151,963886880704430134),(157,1139534415145738326),(158,5838708744),(159,1148544913673650366),(161,76473450434696401502257238),(162,4990022472863264538348701790502920),(164,139095066730549),(165,9076816018191838306356),(168,8523096087),(171,70126147164364874680680500),(176,35736074240020),(177,47833655091229),(181,1013427027636887699),(182,8302034749398053003409),(187,62129319632937),(188,8560118009300698333224),(195,7859182271294428389428),(197,77077913371533558714646569),(200,1148541614736023735),(201,1035951623716372582),(203,631423777828900811304695210024),(204,1148524020133584948),(205,95118829191208),(206,4685801179857093708947682840977448),(207,125905692565544),(208,90718635196456),(209,125905154768936),(210,122607560253492),(214,70126147164355527891656745),(215,9408924972110090608680),(216,1026915284114505769),(217,9408924972660919164967),(218,123153624596567),(220,139103657705574),(225,64383048193591432872501284),(226,2109623154869799301617614323761156),(227,100617059360808),(228,96218475716648),(230,100616522227752),(231,127005875298344),(232,127004801294376),(233,563007134804385833),(235,72846304058972241673969799),(236,1148541614467752086),(239,1035927981061619753),(241,101717039816745),(243,1008922871139590228),(244,972894630990553222),(245,9076811516241478590662),(247,1015895),(248,72846340749789057327202344),(250,1040457422299799716),(251,62128246136873),(252,64874877435942),(255,216057591799814),(259,140204712902871),(260,9408875411621320851508),(262,7121298999746991915048),(263,572010484829167648),(264,6789194543930004275240),(265,8560118009300832780328),(266,8560081975006121230376),(267,8560118003803140194344),(269,56630687997993),(278,62129319895125),(284,1148524020670799912),(285,1906761929699564263976769983397892),(286,15101247573),(290,631422266376505425375194177591),(292,72845197092194933309243432),(293,1148550411634614491),(294,16040190086),(295,77077913371533560258298049),(297,8523669591),(299,40135731421201),(300,609138438975003871660595593416),(303,106114751782952),(304,5172633493308648957171489309204512),(305,132503634845736),(308,132503634845841),(311,106114751537192),(312,106115355779217),(314,43985364631593),(315,132504104607784),(316,132506789388328),(318,8892253987565024190600),(319,463924093772029993),(320,6375858196),(323,8486511197878252994645),(326,12282388532),(327,12550823988),(328,12013690932),(329,5172608729973801017589340578422824),(332,1031430430359216180),(333,9408852893623250985012),(334,123708011454492),(335,9664602185),(339,9408879915220948369448),(340,139104396026044),(341,40134120751121),(342,8301998720046311596087),(343,631422266339584910687242535094),(344,74356022284786945529905204),(346,846777896962129972),(347,846777896961998900),(348,828760198978109492),(349,846774597487591476),(350,846777896022474804),(352,34088551759894),(354,1013427027636887685),(357,1085494519158989007),(359,9408681751889541693606),(360,1031448024424554697),(362,106115557081140),(364,855785096552431766),(371,101717106917416),(372,959370085729984564),(373,106115287646248),(376,105565532897321),(377,8560320691626237272116),(379,1085473625350602804),(382,123155771826209),(384,1040470),(385,132506789158952),(386,8560329705974398378119),(395,128108608659496),(396,42374274424412960611743309941286903990),(397,6912811078),(399,62129387085897),(401,53332153114677),(402,1148544913673674942),(404,972894631594532916),(405,1080989267780247616),(407,120411020501140),(408,139100905775156),(409,923325895078477957),(410,463918595274473513),(411,1135012671898640437),(418,8523792439),(421,140200686117036),(425,140200551833772),(428,1148541614333436064),(430,2751643665),(431,131948375449673),(432,9408870908021692596264),(436,1135007170179334231),(439,9408924972110761697320),(442,1139528367697559616),(444,864791192402313269),(446,574472188349523076264823423111),(451,8449568153646620778548),(452,6912925769),(454,6913040452),(456,77077323039685607903797445),(457,8301904132363334688808),(461,1085491219751690447),(462,1031443076219510932),(463,1761334),(464,4899127313),(476,1035927981531652233),(478,1144038014773264510),(479,14362787863),(482,1040457422299242536),(484,1085494519158644776),(488,10000015415),(491,30240126844950),(495,47833655091220),(496,64877494984723),(497,1139534415481471191),(498,128108474212392),(499,1761463),(503,9298194926832661749813),(505,132506789404712),(506,1026874047126208553),(513,70126147029240944149037108),(514,128108608430120),(515,8560320698773867495464),(523,8892362092100639424552),(525,9408708772937080242216),(526,8560262142083443753095),(531,6308945990),(532,391851654649405462),(538,106115556941876),(542,9408924972110693793856),(543,1026943868732178492),(551,8449437548705657290792),(562,16912384092),(564,4990047223805073543605530114949160),(571,68727262158877),(574,56630687973449),(588,3579091728801565245449),(589,51682885550102),(593,118761551454356),(594,1148550411231813792),(596,1013428127953821748),(609,139101174472756),(612,14295203927),(613,846777896961876020),(614,5839069201),(615,9298059833138968535081),(616,3691225096),(627,1085494519158644788),(636,117108525670452),(639,77076142290418558675877928),(644,1085491220154351821),(645,609122116668419422371508092960),(646,9076883578784056729640),(649,8302034749398523125920),(650,131954817957985),(651,1139534414206214216),(653,846777897297674292),(657,126459139653737),(659,53330676514871),(660,1139534415010627648),(666,77078282130749906077515828),(667,972894631326458004),(668,631418941572179510276503748808),(677,74357129229057801099329671),(679,117657878831238),(683,103915527053364),(685,9408970013605063614672),(687,118761551192116),(689,8523620439),(690,8892402623948134940845),(699,3763572688033050697768),(701,1148524020133707828),(718,8301904132362797957277),(719,1035937875122503702),(721,106115288719412),(727,1139543212379906212),(732,531488533543034899),(738,828760199582089268),(748,623979815286658157105034461236),(749,139100905914420),(753,9076626847213594787892),(757,855785096552194183),(768,6510272582),(775,1112490274037334068),(791,1139516820879081524),(798,8523276341),(799,57181517570121),(801,564565040962561218605871243316),(814,1135012667737473111),(815,123155772473377),(820,55616048501530842670792756),(822,140204712665140),(828,7859141735599918260276),(830,117107988676660),(833,9408924951217289035828),(837,140203706269886),(840,213856219611140),(841,8301904114219379490868),(842,216055242866692),(843,57181517307945),(844,68725181480989),(848,8449437545957482864692),(857,55617340012335922936791142),(861,1112492474402897972),(864,1040453574143418569),(868,9408974489714014150812),(869,76171182117838041390915780),(873,30829563935210284148375556),(877,1139527816062410804),(883,1148557009375125556),(885,4990022472863264538348701790576672),(886,828752501322186803),(891,8389042205),(893,125357748199465),(896,623979814585573784367605579829),(910,90718098751589),(923,40135865663495),(924,972894630654926900),(925,959370087072161844),(929,1130504672546816052),(936,12684599397),(937,391851654716334102),(938,8449622215536330580174),(941,3210017225841173512199),(942,9335178530950610403360),(1022,631422266376491898638158921885),(1028,8523620407),(1030,47832447057940),(1035,8043501078399339872396),(1036,51682885394454),(1039,47832917008437),(1041,522468140149022740),(1043,47834259308599),(1048,12819341489),(1065,1040446),(1076,77077913371533560258347208),(1083,950368930701697046),(1084,970580657874800283588296359942),(1088,463918595274367017),(1104,68725986730013),(1115,563013731605815325),(1123,47832446869511),(1124,1031441426146369683),(1126,8892402629996791210129),(1128,8892344059559383851165),(1131,117108525670534),(1136,1024060),(1162,10134659209),(1168,105563586043937),(1170,4827785482278566801817606686490711),(1174,9999482902),(1175,140204712976577),(1178,118761551708181),(1184,1013427027636887697),(1186,62870636653085369849487502),(1189,8560329705973458854023),(1190,9224480046622218576019),(1200,8523538497),(1201,68725181423645),(1208,9408708775686396182673),(1211,9076879066384309231657),(1212,14362534021),(1213,6936754982421794029713),(1221,109960826789897),(1226,8264708866751091703860),(1230,8523538487),(1235,9076870067985173766183),(1236,9371815281487770419216),(1237,508963937397014545),(1244,7121289990349184565393),(1249,126457259827241),(1263,8892371100950437871782),(1279,8523358263),(1286,3800484190580187258921),(1299,7969930299079092404295),(1301,131954817966121),(1304,8389435452),(1313,126459138875433),(1330,1026930678417924150),(1334,16913301621),(1336,1148550411231887567),(1341,68723839262749),(1351,68726456885284),(1357,16106659881),(1362,3691249684),(1367,7121262956098378498064),(1371,64875347238931),(1381,30239321489415),(1388,9408947495606255362220),(1403,1040481),(1407,40134926139414),(1408,16912384060),(1411,16912982132),(1421,118209782145156),(1425,3099377301490935939078),(1427,9076798001594171465878),(1435,74357129233564152391712914),(1438,468430990793433129),(1451,117112150016204),(1453,1148550411634589886),(1454,53332622778385),(1458,118211795779732),(1460,40134926139412),(1466,9076798001593969074199),(1473,77078319244940828349309135),(1474,7564011834922329342097),(1476,140204713058509),(1479,8560262142083442728969),(1494,828762947890700311),(1496,8523669598),(1506,508960090515644448),(1525,140204712665245),(1528,7121289991448763277457),(1532,1031448024021876937),(1539,522479686094987300),(1542,9224480049372071608498),(1543,8389140533),(1548,53330676203540),(1555,1085491220153893009),(1558,1148555360108077278),(1563,1148550411231813822),(1570,8449581680390569533588),(1576,9076798002144061571207),(1577,53330676473904),(1579,9335137996365948010660),(1584,118211795853513),(1591,1040439),(1600,22542136016913),(1602,1031448024021803156),(1608,4362526773),(1614,8892375605649106927791),(1647,8523251547150365376678),(1650,9408924972660920205478),(1652,1564799),(1654,563013731605979196),(1656,123709689569481),(1657,131956831232073),(1661,3557007382),(1674,8523358268),(1676,563003285574426644),(1677,6509740052),(1681,10804977684),(1683,1031442526463664276),(1698,1031441426750709908),(1705,224853684822022),(1709,13355458647),(1714,57181517570118),(1720,4353895502397200211990),(1726,33851730910282722201092100),(1728,47832446959624),(1732,1085491220154327241),(1735,8892344070555641061533),(1737,7859258841836291661972),(1741,51682885427238),(1742,8486367020566025150528),(1744,14362787959),(1750,1040471),(1752,123709689569425),(1754,124808865546388),(1756,5839003656),(1757,3763315956463528099844),(1771,6778429481),(1773,35062686146492527507054613),(1775,5839003668),(1776,11073806437),(1787,391853303446970388),(1802,531488533543010323),(1808,47833655287849),(1830,3689727155044968611844),(1832,69827377504309),(1835,7859159740101682143365),(1836,4161200181),(1854,120411020501188),(1857,106115691372716),(1859,9408924972109151125670),(1860,125352111046724),(1873,62128917299273),(1875,1148555360108077246),(1879,77077913403060406514606263),(1883,1085497268072390852),(1884,3763527634444456624148),(1909,1026930679089012800),(1915,5838905373),(1916,5838708756),(1924,9408924974858399776943),(1925,8486511135754705100873),(1932,1035937878343753792),(1934,2080855),(1956,1085491220153868433),(1960,1031444175731146949),(1967,40136536670225),(1972,1112516666678870180),(1983,132506252427473),(1994,10804707336),(2020,9408884439714383716527),(2025,7583834153),(2064,125351305322537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x314c55b80a10f39 0x5a40828123067e 0x17743e380a18c6e 0x5423580971dd6) (w 0x25c53281af0c8e 0x12c03486c100a6 0x54016846b0c8e 0x14e05b87ca8097)) (q (w 0x12e24980770095 0xac415c81a11635 0x45c173828d0cfa 0x25e1f980b480d3) (w 0x12e404b8a710a71 0x11ac016804b0166 0x2dd459e402d802a 0x1452025c6471ae2))) (q (q (w 0x1f1204bc02d1386 0x11ac04b87710096 0xb407989c3002a 0x3dc05483ee8097) (w 0x3544bb8053012f 0x314425680fb03be 0x12c25d80a3164e 0x54235864701e6)) (q (w 0x28ac28a404b805a 0xb400a804b0d82 0xb2025c3e70f8e 0x1f62029c207099e) (w 0x5a437580630636 0x162400a846b0c8e 0x396404040a3805a 0x124c0518b5b067a)))) (q (q (q (w 0x2fc408087068147 0x28c3b58723064e 0x78c04a8ad9043e 0xb432380531142) (w 0x2a43ee40538096 0x81c07980970ef6 0x12b452180d5005a 0x14c25d86c10052)) (q (w 0x12c016846b0c8e 0x1f1c2498077002a 0x3140688e4c8097 0x2b2c03180ff0032) (w 0x11e432386eb15fe 0x1484032801508d6 0x5a4016849307ea 0x12c0168589073e))) (q (q (w 0x1a5c3cd40198f3a 0x22c00c40539386 0x663e3804b002a 0x9d40ae842b0a31) (w 0x12e401680650246 0x7ac1d581d901f6 0x1e7400a86470032 0x6600a80190166)) (q (w 0x5bc016cbc50ef1 0x1dc43bd87691712 0x13cc20584ef09be 0xb2025c01909ea) (w 0x1dc43bd8b8902d2 0x13cc20584ef09be 0x1e12016c01909ea 0x2ac2a18c91003a))))) (q (q (q (q (w 0x1f8a00ec01909de 0x13cc205801d1712 0x7600c802d09ea 0x24bc013851f0631) (w 0x9e23586471712 0x1f9c399805504f9 0x2f1438b8cfb0246 0x1f2c0b48b5d020a)) (q (w 0x54016801d004e 0x13cc20584ef09be 0x761f3801909ea 0x31c5b284130eb9) (w 0x194c082833f023e 0x6427a84f30816 0x1e32013c167002a 0x12c01389951d46))) (q (q (w 0x137c33b8b890cda 0x13d4279840b09de 0x9e00e87e30032 0x74013804d00d1) (w 0x1f1a00ec647002a 0x422013c01909de 0x5a4091850507b6 0x137c1cf8027020a)) (q (w 0x3a8c3f0402d8032 0x202025c01909be 0x1e2c2ee84930142 0x13bc3e3804b07aa) (w 0x3c2416a404d8032 0x31c5b284ff0826 0x10bc26c8aaf1a46 0x57428285030856)))) (q (q (q (w 0x9dc0d786830126 0x7426f86470096 0x6427a84f30816 0xb402682eb002a) (w 0x414040401d804e 0x5a400e849315fe 0x1e7400c84ef0f8e 0x9e0e78ce4803b)) (q (w 0x13cc2058c610039 0x6600a801909ea 0x27fc040401d8fca 0x12e18b853a805b) (w 0x14241f1839b0815 0x1f9c26a87ae809b 0x13a4276875480c7 0x22e07e88d080d3))) (q (q (w 0x2332005c00b102d 0x8d401f80a7049a 0x26e41c08e830466 0x132049c457030a) (w 0x842026c4b900d2 0xee40bc4069848e 0x101401b40978426 0x3f4039819c806f)) (q (w 0x482050c2a7052a 0x12a051c49b171e 0xc5c2ae404b8a3a 0x1672052c51d039e) (w 0x16b474140a7993a 0x2a62c680a70bf6 0x160403283af0389 0x185c6c98db48157)))))) (q (q (q (q (q (w 0x170c0e78e870aba 0x25ea056c3030c92 0x26a057c34b06da 0x89c0428945007e) (w 0xfe0a78701066e 0x13e73e804f0815 0x26e3d983230f99 0x2c63d180290fad)) (q (w 0x2d661b85c91d5d 0x2de1fc841d07a5 0x2e65ae84df0289 0x33e1af85830fc1) (w 0x21e2068c1b90fb9 0x3ae4086873703fe 0x1d4a06ac635050a 0x207c06583d7007a))) (q (q (w 0x1f1a06cceb9021a 0x243c540cf819e 0x2043f287e313fe 0x3ce09d878281bb) (w 0x3de040863d0fc9 0xb6a07fc5290f61 0x3cc3df4101838e 0x24044877c81e7)) (q (w 0x2e005807a8013 0x1eea03dc649032d 0x1372044c0f70032 0x3de31286630dee) (w 0x352082cf1d0111 0x7bc04440d581b2 0x1c7c12b870281b3 0x1cb412b87108213)))) (q (q (q (w 0x1c08482930233 0x10c4389412981aa 0x1334381412d8bbe 0x4a609480d500f6) (w 0x9bc20d80d50eed 0x33c04a8129030a 0x35606c8089020a 0x18940f18b0712e1)) (q (w 0xccc0054129830a 0xc94397800b810e 0x6441a78db1027e 0xa7c0c287d90252) (w 0xf7c06980c707aa 0x414003808f01aa 0x36404a80cf0112 0x482003c0890712))) (q (q (w 0x1f82067c12502a2 0x10bc05c4007800e 0x186406140b982f6 0x35c1098021060a) (w 0x73c1f9827701fa 0x641a287e48043 0x2043dd80c38c6e 0x1fac00c87be81a7)) (q (w 0x35e31e808081ab 0x1ccc04982570e2d 0x197413b808b01fa 0x5242b187cb06d2) (w 0x1dea082c0d3000e 0x29628e80a50222 0x44419e86111d4d 0x191431a83f3103e))))) (q (q (q (q (w 0x44624980d10b86 0x4443bd8d5b004d 0x124c06883f30fd6 0x59c3088260804f) (w 0xdbc12c840b0f1e 0x9c3e5824b1706 0x1fac32285c3014a 0x52406883f3020a)) (q (w 0xf5406984930c6a 0xeac4ef4027800e 0xe140fd80c5036e 0x16a42d78eb7031a) (w 0x4084052c0650b12 0x1f640138589000e 0x1f8a013c7e30f76 0x1dc2013c0270292))) (q (q (w 0x31603b863d15ee 0x3460c181850211 0x37a053cce9014d 0x258c38f80a708ae) (w 0x344012876d01b6 0x1dd41bc83f304ee 0x9c003863d0ede 0x24c08c40a7818a)) (q (w 0x9dc04580fd0042 0x31400387bb0f16 0x860138e51014e 0x34406d80250ed9) (w 0x1eec31e80cf0ed2 0x8403280c5000e 0x8603b80271ca2 0x37dc6a986ef01ed)))) (q (q (q (w 0x24e2c480010226 0x1e0a010cdad0041 0x2e2053c7910032 0x743dd406180c2) (w 0x1f3205cc021003b 0x48a062c7b50032 0x180427181690932 0x10f43ec40cf820e)) (q (w 0xf8401e849a81a3 0x1dd426f828503f2 0x167c0458183184e 0x41c1ea87890e5a) (w 0x3bdc3f280cf01a2 0x1c05c86350042 0xf41b7878a807b 0x1c3f280cf01a2))) (q (q (w 0x35f201ec0b90042 0x3d7c02c836b0196 0x36e40b38ddf00ba 0x177401e830d020e) (w 0xf605c8027000e 0x1f5c213818f0155 0x115c7a480a909be 0x24c4d487190efa)) (q (w 0x17743c887cd0e6a 0x1741d080cf1dee 0x19408381210196 0x102c043803e80b3) (w 0x1c840958457094a 0x93c810403f82ba 0x164068824b007e 0x48c09080c70fb2))))))) (q (q (q (q (q (q (w 0x1c77b8107019e 0x124c01080270cc2 0xf42c4806507aa 0x2e401e8e210172) (w 0x1c1c48088800f 0xc9405a818a800f 0x86434858d0882 0x1f32013c0f30f69)) (q (w 0x35401380190012 0xf14464800c8013 0x1ef400c87e8807b 0x14744a5803c807f) (w 0x235c056403d880a 0x3f24111405981f2 0x101407e80a1059e 0x7bc040405d839e))) (q (q (w 0x22e016801c810f 0x1e5a049c1ef0f75 0x1f1a054c77f0a2e 0x23c07f40ab81ba) (w 0x27604e80270056 0x1eca004c009014d 0x643d187cd0166 0x1e5400c87a2815b)) (q (w 0x1cd400c8726816b 0x32e57b801c8173 0x174050819f03e9 0x28600a87b280bb) (w 0x1ddc3f283ab006d 0x1f64300879d012a 0x32c06c80070aee 0x3514744403795ee)))) (q (q (q (w 0xf8423080c71646 0x1e74303880d0a8a 0x6fc0b4860109c6 0x1894142810d07ae) (w 0x18cc19185630142 0x189440c801281a3 0x1b3c1a3815a81bb 0x141403381ff013e)) (q (w 0x4408f83b307c2 0x5a430084e30246 0x158c31980d1020e 0x303c00380370196) (w 0x17400a403781b2 0x1e5c3c287cd0ee2 0xc3b5405d8f8a 0xc097409f8efe))) (q (q (w 0x1ec39140cb8f02 0x37e3bf87a30ed6 0x1db204fc09f0f2d 0xd62079c76f0166) (w 0x1df438f80f78306 0x28414987e481f3 0x1f7c03d872c81ff 0x3fe05080f901fe)) (q (w 0x124451883851bb5 0x28a082c625018e 0x4ac229816d09be 0xcac3c38105023e) (w 0x1da43908405007a 0x28425f80ff0f12 0x177402e80df0056 0x321408287d6807b))))) (q (q (q (q (w 0x1f92051c0c7097e 0x28408f815d06b2 0x28c03d872e81ff 0x2842ee80f901fe) (w 0x414642878680f7 0x19a07fc4bf018e 0x137c1f080dd0216 0x4840b2812b02da)) (q (w 0x1ec39080ff023e 0x177431a8ef701be 0x8b405081070ae2 0x3bdc083803d0f8e) (w 0x41c3ad403d9b5a 0x3763698eb880f7 0x28c07f829d06b1 0x28e11680a10ae2))) (q (q (w 0xa040b283e100cd 0x19e31a880d1b02 0x19c3e380a30f39 0x7e4009807b01ba) (w 0x189401e8285103e 0x36b431a8ef7020e 0x28e00180f8807b 0x1e443b480590e41)) (q (w 0xac06580a30f12 0x27c3f0849300ba 0x36241c880b680b3 0xa405187911706) (w 0xac0658451097e 0x17604f87e10926 0x3f41bd80290ff9 0x1dc413b8015069e)))) (q (q (q (w 0x1743c287cd0e52 0x27c18180590a86 0x363c3c540598fc2 0x36c050879d0e5e) (w 0x4c03d80670f8e 0x164142881f03f2 0x3bdc6d6803d0fc2 0x18940698635020e)) (q (w 0xdc06c8661000e 0x1f1a009c0d9181e 0x36b406b40379012 0x1cac4a0870e807b) (w 0x16401487e080b3 0x2840838ef706ba 0x1c3ce8dd70056 0x16601e80890026))) (q (q (w 0x1f5c3c380f70e55 0x19e0c2835880bb 0x1ee39087350dfa 0x47c26f815d0a25) (w 0x321423080c7093a 0x1741688cf117f2 0x74c08380491dee 0xac05086350b0a)) (q (w 0xf4044801301b2 0x126003879d00b2 0x141407886e9086d 0xd743e384e302d2) (w 0x2240098007020e 0x5404d40598092 0x147472b81ac80bb 0x56204dc3970b1e)))))) (q (q (q (q (q (w 0x49c04880d1068e 0x1aac36886a70fb2 0x5fc00286950136 0x1cbc389805700b6) (w 0x13f418484330a02 0x177c81088a10b72 0x2543318b011fa6 0x36433080070f8e)) (q (w 0x12402e86250c6a 0x1642c2803d0112 0x16003879d0026 0x1104278855b1859) (w 0xcc433940078036 0x140a54013800a 0x143420b8f510446 0x192c28e84e70596))) (q (q (w 0x1b2c022401b800a 0x14741cb84bf0b1e 0x21dc1fd403d800a 0x1260638055188a) (w 0x1665c280af027d 0xf941e1806d07fd 0x141cb80eb0976 0x303202ec79d00b7)) (q (w 0x22614882e90cd6 0x2461a082fd06cd 0x13404888090f09 0x19cc26183090026) (w 0x16a413c8c570c22 0x312009c0050346 0x130c00980a70a4e 0x315c30886730612)))) (q (q (q (w 0x23c02685a904f2 0xb2009c0050346 0x14044402d811e 0x13408e8156809b) (w 0x33cc325851d0096 0x1423581a30ace 0x23c016801c809b 0x152c10840898fc6)) (q (w 0x9bc03784df01f6 0x1c640068bc5023e 0x18406380ef02ea 0x1b6c35d82bd0172) (w 0x2426182eb05d2 0x22463780a7007e 0x23c02e8013009a 0x6423581a30fc6))) (q (q (w 0xe1c0724013800a 0xa341738117089e 0x4c043404d800a 0x3da423440138126) (w 0xa340d1839707ca 0x176002808d05ce 0x71c1b38bad023d 0x2261e88d2680c3)) (q (w 0x23c04488090169 0x1c3432f8c808113 0x12ec06384f9009e 0x349c630839701d6) (w 0x2a2027c0050166 0x224056804f13fe 0x21c00987e308f2 0x1e2c26182a8809f))))) (q (q (q (q (w 0x2bfa016c005005a 0x142c48b690132 0xb43ef81bb02d2 0x1f8c05280870a42) (w 0x1454009804f0032 0x4c027858907aa 0x1f8c04780190156 0x61403c40138126)) (q (w 0xbcc109809702f2 0x6c13c8277004a 0x14175805b0346 0x12fc67880448037) (w 0x141cb83e505a2 0x12c011853c805b 0x68c0098661062e 0x269c1604023800a))) (q (q (w 0x10d402c40458852 0x1414d818509f2 0xa4407382b8809f 0x16e175818680b3) (w 0x1e2200ec0370039 0xde002872d00b6 0x385202dc00500b5 0x4446380e10512)) (q (w 0x5f445b8c190246 0x226014879c80f3 0x24678c863f0f11 0x360416380c70dd9) (w 0x5e41098055036e 0x18dc0d1827904ee 0x25600282eb021a 0x43431b861f00f1)))) (q (q (q (w 0x11e4009878b000a 0x31c0bd880c80f3 0xf9405e84030dfa 0x16c1758723072e) (w 0x119204bc0050346 0x187c23b409989b2 0x26c04b80788137 0x1f1c00e80cf0026)) (q (w 0x1e6045878a803b 0x1e43dd801b0fc1 0x1e7a00dc01d057e 0x43a03cc089005a) (w 0x29ec04bc167067e 0x28e0098479013f 0x29613181d70445 0x13e440681370e41))) (q (q (w 0x29414782bb018e 0x238418482e9001a 0xf24429833d0206 0x4c1c48789078a) (w 0x242052c0050346 0x28c0528791000e 0x1e41ea8279012a 0x1e00e801b0fc2)) (q (w 0x14254805b0f05 0x97c08a81f88037 0xaf415c82d50506 0x13445528055018e) (w 0x14175863702be 0x6c18080b9014e 0x6e00281a30116 0x6c03cc479012d)))))))) (q (q (q (q (q (q (q (w 0x2561878b008123 0x4c30f86610122 0x25e4ce801a8123 0x1b24343825f00d1) (w 0xaf43a1860f05aa 0x203409180c700aa 0xa6c391870702e2 0x1e8c3bf82eb00b6)) (q (w 0x1c12034c005021a 0x854021806f05d6 0x26ac10f822b03a2 0xba41c285bf02ae) (w 0x12c01184070826 0x4c330851d062e 0x8e00285dd0346 0xa6a01bc389006d))) (q (q (w 0x1f7c3c4871105d6 0x8c01b82ab0712 0x24404b80690b06 0x1c016801b021a) (w 0x68c0098661003a 0x1402c4007800a 0x760448a9a8037 0x59c086812300ca)) (q (w 0x19142e180748047 0xb6002858d0f9a 0x8e00380230115 0x13e421a80af06fd) (w 0xde002829b030a 0x2c43bf824f00a5 0x124c29087e10052 0x8c63780cf0087)))) (q (q (q (w 0x1a4a025c0d3000e 0x20c2cf8c27034a 0x57406383d50e5a 0x1f6c3e280650246) (w 0x1f7c26880050f12 0x843f2405380ca 0xf543f08493005a 0x22046fb80530c6e)) (q (w 0x1c025810d0086 0x8663780d30046 0x346c56580110475 0x14086816909c6) (w 0x34c04d8007005b 0x1c42021c4790026 0x1f7c3c487c500ce 0xf43ce404b8f36))) (q (q (w 0x19841ae804b0f8e 0x4c0bb85dd021a 0x31bc06980230086 0xc7a01ec0070042) (w 0x55401740438b0a 0xcbc20585cf008a 0x1314322851d073a 0x31bc24987cd0f8a)) (q (w 0x194091888107aa 0x10c6fb80c7021a 0x1c0698021007a 0x20c1478270805f) (w 0x1f7c3c4859f006e 0xde00283d50e5a 0x4b4397804f0fc9 0x22042c280370f16))))) (q (q (q (q (w 0x48c0ae8df7018e 0x31bc017810d00ca 0x8c0698021007a 0x4d43314021800e) (w 0x1946fb81230042 0x187c069810d007a 0xa6a003c0070026 0x1c3bb4021800a)) (q (w 0x1e5477c87228047 0x85c41885ea805f 0x140e682e70426 0xb7c07d8160806f) (w 0x1f041b086490f06 0x340e687270602 0xa341c381a30036 0x13422780c709f2))) (q (q (w 0x1cb201ec00505ce 0xbc01e8ef90c7e 0x17422784f9018e 0x3400b804d039a) (w 0xa3417383870036 0xdc2b380050346 0x23400d8387001a 0x1414681a305ce)) (q (w 0x1e0038080805f 0x8c00ec01d005d 0x1401180390f16 0x4e05d8012807b) (w 0x342f58a271ac9 0x168c39c8cf1070e 0xe5c25f82d10532 0x1c8c39687290e42)))) (q (q (q (w 0x10e002828d002e 0x3512022cdad000d 0x66408d854f08de 0x143c287cd0af6) (w 0x4f40248ef88097 0x33c41cb8635020e 0x124c02584bf05a2 0x41c0ae800e8093)) (q (w 0x1e8c2d182090042 0x114024877f0f2e 0xf400e80130086 0x1c011802f002e) (w 0x118423e400f800a 0x1e2419a8385091e 0x1400b803909f2 0x4c09e872e8027))) (q (q (w 0x1c00780651c42 0x1f6a003c023005e 0x16142ba89c30052 0x8c00b802f000e) (w 0x141944007800a 0x4e00387ac801f 0x1c00a88090fc9 0x1415a401d8eee)) (q (w 0xa600282b88047 0x168a017c005056d 0x1415e403d800a 0x11600284f88087) (w 0x3ba024c00501cd 0x140ca404b800a 0x13e002828c809b 0x146a029c005051d)))))) (q (q (q (q (q (w 0x142ab4059800a 0x19e00282d480bb 0x1712037c0050af5 0x142ec4075800a) (w 0x20e00285da8103 0x14d2044c0050bc5 0x14317408b800a 0x25e00286428123)) (q (w 0x382051c0050abd 0x141fa40a5800a 0x2ae00286788153 0x1a82057c0050995) (w 0x1433440b1800a 0x2de00282f6816b 0x1cea05cc0050dcd 0x140cc40bd800a))) (q (q (w 0x5e00280168197 0xe2023c005008d 0x140714039800a 0x35e00280ec81a3) (w 0x1aa06cc0050869 0x140d1406b800a 0x37600282ea81b7 0xb9a06fc0050341)) (q (w 0x140cd40e1800a 0x236002808c81c7 0x832072c005089d 0x1403840e7800a) (w 0x3ae00281f080e3 0x45a076c0050575 0x1403e40ef800a 0x1600280e880fb)))) (q (q (q (w 0x1eea00ec01d0f8d 0x1c00a83bd055a 0x1ef200ec01d0186 0x743bb402b8056) (w 0xbe06c802e803b 0xe0a061c0150f81 0x3640c183930472 0x3c600a83bc81d3)) (q (w 0x182c07bc1c708d1 0x1ec413c8c570106 0x36c02780070f5e 0x3e600e808d01c2) (w 0x3de13c80f70105 0x13c08f80fb0a15 0x394063808d0612 0x3f600e816701c2))) (q (q (w 0x3f207fc01d0c9e 0x1f8c13c8c570c16 0x3e407a80ff0f7a 0x17401a40f981b6) (w 0xb640bc81c704f2 0xd9c092833d00aa 0x47c1b580fb04a2 0x31c046830901b6)) (q (w 0x740b380e101ca 0x3201ac0f90026 0x39402780b101a2 0x84a02ac01d01c2) (w 0x17613b8067038e 0x1c3d7878104f2 0x7404680e101b6 0x3dc3c740b1806a))))) (q (q (q (q (w 0x36c027807d0f1a 0xd400e808d01c2 0x1f8c048878281a3 0x7407a80d10c9e) (w 0x346058803501b6 0x3bc03e80550181 0x7404683090c9e 0x30606880b1006a)) (q (w 0x1e4202ec0e100b9 0x1c4908015041e 0x1e0c01b80550162 0x9e402e87850182) (w 0xd400e80db011a 0x1ef40318822806f 0x31c00380370f92 0x198400e80e101ca))) (q (q (w 0x30405880d10c52 0x9e402e80cc806f 0x7404680db000e 0xac01b80c1006a) (w 0xae05880c1006e 0x20a00fc01f0065 0x23418487e300c2 0x59c07080e5018e)) (q (w 0x33b41434035803a 0x740468309002e 0xd4314802b01fe 0x345407840138026) (w 0x740468309000e 0x2c6a009c01301fe 0x71c04482db003e 0x7e32780e1009e)))) (q (q (q (w 0x7c04186990f1d 0x1f402a87810e42 0x36c003864f01de 0x23418480e101ca) (w 0xdd200fc013003a 0x36c00e80070122 0x1aa01ac01f0026 0x97c0e38211122a)) (q (w 0x36c003878100ce 0x7407080e5011a 0x34643e240138026 0x31c00b87bb045a) (w 0xac00e80e101ca 0x4c00f80350fc6 0x4e009801f047a 0x7200fc3e70039))) (q (q (w 0x86c3ef402b80ee 0x284009801d002e 0x21a01ac015000e 0x25840154037857e) (w 0x15401a80c280ab 0x2ec200fc01f000e 0x5c00387ab03ce 0x11c3c44055803a)) (q (w 0x7dc00085750b12 0x4c00e801700aa 0x64a009c02b003e 0x124c00e801704a6) (w 0x4e0158013000e 0x1c00980350055 0x2f4057800c800f 0x124025800c8027))))))) (q (q (q (q (q (q (w 0x12c06f8028802f 0x7e06e8248803b 0x34015c0df0085 0x1b40e4801e806b) (w 0x34025802a803f 0xd605e80348057 0xaa017c045005d 0x7c111402b817a)) (q (w 0xbc01a80e300a6 0x374022805b01b2 0xd6047878e803f 0xba024c0750361) (w 0x12e06e80450946 0x2cda029c0070fa1 0x2da202ac46b0146 0x12e4012815d126a))) (q (q (w 0x604005402588d6 0x13ec04e87e28017 0xc02030c49300bb 0x8bc0d840639b5a) (w 0x1140a7800501da 0x1240144005800e 0x12fc04b4049800e 0x60c002861b001e)) (q (w 0xaa002c00701b2 0x7bc069406780fa 0x1d600a87e480d7 0x1ddc2b58001013d) (w 0x6069805300d6 0x1ae006808b1299 0x40203bc0370001 0x1924070804f06aa)))) (q (q (q (w 0x1ae00b806a80fb 0x1aa041c0630fc9 0x24b4040406b8c92 0x73416f82db01f6) (w 0x192403e80ab00d6 0x7403b86610106 0x13c2a1851f06b6 0x1c000816701c2)) (q (w 0x162000c06300ea 0x1041a980e30066 0x1ac0e682df05b6 0x384027801d0156) (w 0x7a202cc07d0c92 0x3a1a035c07306fa 0x366c24d81b70756 0x1d6086824509be))) (q (q (w 0x5ac197805100d5 0x52035c4bf008a 0x6cc24d407780f2 0xfcc12284df1b36) (w 0x1dc0414079821a 0xf64744407781a6 0x181441383b707ba 0x1a546dd86dd058e)) (q (w 0x48c00880c9118e 0x43403b817302c2 0x29b400c8da10002 0x20c00a80d3011e) (w 0x5203bc777000e 0x18c28f87df00b2 0x10400b407d800e 0x38c01180290066))))) (q (q (q (q (w 0x337c041801506a6 0xd6c03e81cf0d66 0x1dc070804f0002 0x104019400180c6) (w 0x13c00d8023001a 0x43c5400d81c2 0x1b4075834a8037 0x1314025402381ce)) (q (w 0x8c015401f803e 0x9dc06e830300e2 0x20c00d879d0047 0xa603187e10142) (w 0x11430d818d0385 0x15e406e802f00b6 0x1f8c02980bb0057 0x28400d80d3011e))) (q (q (w 0x1eea014c0630052 0x20c017c019019e 0x1cc03f40298052 0x13c4275840b0146) (w 0x1dfc25f8d890606 0x1a2019c0010f0a 0x1dac1b7879b1bc2 0xcc01187970f32)) (q (w 0x1eec04780290fc2 0x28400080830032 0x1e22011c00700c6 0x3bac3b4863f00f2) (w 0x1e34003800107aa 0x20c00c87bb1b42 0x7c3e440338002 0x7e06e808301d2)))) (q (q (q (w 0x1063e1843d1e15 0x18fc3e7404b800e 0x16e00383d50a46 0xf54291863f0b3d) (w 0x841b783bf000e 0x400c87bb0096 0x1c52025c08301ba 0x1cc408680210556)) (q (w 0x7c02587790f92 0x1eec011803301ba 0xa405080830032 0xe343c4401f80c6) (w 0x1ac2488405070a 0x12fc0008787008a 0x1345474023800e 0x32446386910d5a))) (q (q (w 0x43440681230022 0x1774195878702be 0x10a019c0070002 0x28c46038309031a) (w 0x31c01880b48087 0x8c01987208063 0x1e0c3b480350efe 0xa405080010f0a)) (q (w 0x18c0418019003e 0x1f8c01587c28047 0x3740418beb01d2 0x4e421f402b800e) (w 0x43408f80c7016a 0x1c06281b50f86 0x1dc4394815f00c6 0x7c011802b01ba)))))) (q (q (q (q (q (w 0xce03180a10052 0x1cb2013c061004d 0x31c0288043027e 0x594087811f067a) (w 0x187c01087230dfa 0xc408f4035821a 0x1a2018c35902ba 0x43401a80310e3a)) (q (w 0x34c02985790cc2 0x1ddc031800101ba 0x8c0158033004e 0x7c01480a10002) (w 0x603180830032 0x3743e380210259 0x20c000801b0b06 0x32000c01f0052))) (q (q (w 0x337c16f835301c6 0x13c00e8649039e 0x32c033400d81c2 0x1924006851f00b2) (w 0x20c050800101c2 0x52000c063000e 0x6041800108f2 0xbc4006c61b0091)) (q (w 0x363c022800f058a 0x1f6200dc001097e 0x2a42c9801d84fe 0x7200fc0070002) (w 0x3684054801f00ea 0x1ddc00380010032 0x763f087c70106 0x377c00883e10149)))) (q (q (q (w 0x5f402b810709c6 0x132405440118002 0x4200fc0070002 0x18d40478a6d116e) (w 0x7c00380010152 0x1f1c00e80470f16 0x29ec06a40118f3a 0x2cc07981430e4e)) (q (w 0x254397401d80c6 0x23c5368093003f 0x1c00d801d0166 0x1c4a00dc7e10022) (w 0x17c1ac878b030a 0xd640ae83bf0246 0x20c00d80010166 0x29c45ab401b8022))) (q (q (w 0x12fc022800f00a2 0x1c536801e803b 0x6c00e80b9006e 0x7e3f080830022) (w 0x31c53884bf0a6d 0x7400187211df2 0x6c00f87e10f76 0x4404180b3097e)) (q (w 0xe03180a10f3a 0x18c0008e210189 0x4406780a88023 0x4600080070006) (w 0x43b488810f11 0x1eec01780408037 0x12200ec0070032 0x1bc0658979002e))))) (q (q (q (q (w 0x20c008801c802f 0x7f2008c7e10006 0x159412882691316 0x24940db81d50446) (w 0x102c308865b09be 0x170c1258ea70d16 0x760008c37009e 0x102a00bc03d002d)) (q (w 0x3884069400b8016 0x191c02a401f8002 0xa011c4b909de 0x4f43e0401f803e) (w 0x1439a8065004a 0x1ecc3c8800100c6 0x18c00f80110006 0x1c7c506872c804b))) (q (q (w 0x16c002813d0002 0x6e00080650036 0x30dc095800b0e41 0x41258f7f055e) (w 0x1da4002871e8017 0xefc005833d017e 0x31c09e80010046 0x1941df81230242)) (q (w 0x400d83d50046 0x9405080230f76 0x18c00f80110006 0x1c6ce87868017) (w 0x2dc0838f948037 0x57404280d68047 0xd7409187210e0a 0xd4c1aa8107027a)))) (q (q (q (w 0x1eec011801b003a 0x1941ea80190df6 0x9405080070002 0x44001801f0016) (w 0x58c398400b80c6 0xfc00f878d000a 0xc008800b0f5e 0x2001c00100c6)) (q (w 0x2a4062400b9fa6 0x460318001000e 0x42005c00b0005 0x2c3c5401b83de) (w 0x7e0168000803b 0x8e000810d06b9 0x46008801f0f8d 0x7e000805f0075))) (q (q (w 0x6c008809b0f8d 0xe439540118eee 0x4a012c0070f0e 0x1cd406580138ea2) (w 0x18c027803d0072 0x2c012801d004f 0x29b404c80630142 0x4a014c0070cc2)) (q (w 0x1f0c3c280cb007a 0x28400580290f9a 0x1c008804f0036 0x34007401180c6) (w 0x1c8425f8045058a 0x36000877f05e2 0x1c7c391802300f5 0x284005800d000a))))))))) (q (q (q (w 0x403180d30022 0x41c00f8712801b 0x20c3ce8359030a 0x44050800d003a) (w 0x1cba006c06301a6 0x44050801d000a 0x1609e800100c6 0x4069800d00ca)) (q (w 0x29c00b87c0801b 0x3402780a10016 0x400884fb015a 0x9c012400f80c6) (w 0x7c38740138016 0xf43eb8021020e 0x1c1a003c063000e 0x840838031003e))) (q (q (w 0xf400980070106 0x2b402e800f003a 0x13ec050800b0006 0xe031800d0022) (w 0x8407d82ab0e15 0x4c041806f0032 0x2c0538009007a 0xc00684fb0142)) (q (w 0x19400280630022 0x623c80010006 0x80150105 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h33 h44 h53 h60 h64 h76 h110 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u22 := (R u53 (R u21 Z1048 21) 53)
  have u23 := (R u53 (R u21 Z1052 21) 53)
  have u29 := (R u53 (R u21 Z1057 21) 53)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u53 (R u37 Z1876 37) 53)
  have u39 := (R u53 (R u37 Z1880 37) 53)
  have u45 := (R u53 (R u37 Z1885 37) 53)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u53 (R u37 (R u21 Z2710 21) 37) 53)
  have u55 := (R u53 (R u37 (R u21 Z2716 21) 37) 53)
  have u49 := (R u53 (R u37 (R u21 Z2719 21) 37) 53)
  have u61 := (R u53 (R u37 (R u21 Z2720 21) 37) 53)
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
  have u17 := (R u53 Z4005 53)
  have u81 := (R u53 Z4007 53)
  have u97 := (R u53 Z4093 53)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1016,Z1869,(R u57 Z2921 57)⟩,⟨(R (R (R Z270 u5 5) u22 22) u38 38),Z1232,(R (R Z2141 u44 44) u170 170),Z3252⟩,⟨(R u12 Z516 12),(R u85 Z1488 85),Z2450,Z3901⟩,⟨Z818,(R Z1657 u128 128),Z2663,Z4068⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1066 85),(R u101 Z1995 101),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z400,(R (R Z1309 u28 28) u154 154),(R (R Z2195 u44 44) u171 171),Z3328⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1537,Z2541,Z3946⟩,⟨Z923,Z1758,(R Z2694 u124 124),Z4112⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1159 85),Z2045,(R u57 Z3014 57)⟩,⟨(R u65 Z449 65),(R (R Z1362 u28 28) u155 155),(R (R Z2272 u76 76) u124 124),Z3551⟩,⟨Z703,Z1560,(R Z2593 u122 122),Z4024⟩,⟨(R (R Z957 u17 17) u23 23),Z1799,(R Z2804 u117 117),Z4132⟩⟩,⟨⟨(R u12 Z159 12),Z1214,Z2064,Z3158⟩,⟨Z484,Z1392,Z2388,Z3647⟩,⟨(R u15 Z780 15),Z1614,Z2644,(R u53 Z4044 53)⟩,⟨(R Z988 u81 81),(R (R Z1842 u44 44) u164 164),(R (R (R (R Z2881 u54 54) u55 55) u64 64) u184 184),(R u53 Z4154 53)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1026,(R u101 Z1895 101),(R u121 Z2935 121)⟩,⟨Z291,(R u57 Z1251 57),(R (R Z2164 u110 110) u122 122),(R Z3260 u128 128)⟩,⟨(R u12 Z520 12),Z1500,Z2466,Z3907⟩,⟨(R (R Z825 u76 76) u79 79),Z1732,(R u60 Z2667 60),Z4072⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1105 85),Z2009,(R u57 Z2952 57)⟩,⟨Z404,(R (R Z1314 u28 28) u154 154),Z2211,Z3417⟩,⟨Z651,Z1541,(R (R Z2565 u49 49) u178 178),Z3952⟩,⟨Z927,(R Z1763 u97 97),Z2790,Z4116⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1169 85),Z2049,(R u121 Z3038 121)⟩,⟨(R u12 Z460 12),(R (R Z1366 u28 28) u155 155),(R u101 Z2313 101),Z3598⟩,⟨(R Z720 u110 110),Z1580,(R (R (R Z2616 u49 49) u55 55) u179 179),(R u53 Z4028 53)⟩,⟨Z968,Z1810,Z2840,Z4137⟩⟩,⟨⟨Z173,Z1218,(R (R Z2086 u33 33) u45 45),(R (R (R Z3184 u54 54) u64 64) u190 190)⟩,⟨Z502,Z1425,Z2409,Z3696⟩,⟨(R u15 (R u12 Z784 12) 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2648,Z4050⟩,⟨Z993,Z1846,Z2888,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1036,(R u101 Z1935 101),(R u121 Z2939 121)⟩,⟨(R (R (R Z323 u5 5) u23 23) u39 39),(R u121 Z1271 121),(R (R Z2169 u110 110) u122 122),Z3317⟩,⟨(R u15 Z531 15),Z1519,(R (R Z2482 u110 110) u128 128),Z3911⟩,⟨Z899,Z1749,Z2677,Z4078⟩⟩,⟨⟨Z88,(R u85 Z1109 85),Z2030,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u1 Z414 1),Z1328,Z2219,Z3495⟩,⟨(R (R Z670 u69 69) u79 79),Z1545,Z2579,Z3957⟩,⟨(R Z932 u81 81),Z1775,Z2794,Z4122⟩⟩,⟨⟨(R u65 Z130 65),Z1182,Z2054,(R Z3050 u124 124)⟩,⟨(R u12 Z470 12),Z1375,(R u101 Z2322 101),Z3610⟩,⟨(R u15 Z730 15),Z1588,Z2626,Z4034⟩,⟨Z972,(R Z1815 u97 97),Z2850,(R u53 Z4142 53)⟩⟩,⟨⟨Z180,Z1222,(R u121 Z2102 121),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨(R Z506 u76 76),(R (R Z1445 u76 76) u124 124),Z2416,Z3756⟩,⟨(R u12 Z788 12),Z1637,(R u60 Z2652 60),Z4056⟩,⟨Z1001,Z1854,(R Z2906 u128 128),Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1040,(R Z1957 u110 110),(R u121 Z2943 121)⟩,⟨(R (R Z350 u69 69) u79 79),(R Z1282 u81 81),(R (R Z2191 u44 44) u171 171),Z3322⟩,⟨(R (R Z559 u76 76) u79 79),Z1530,(R Z2486 u128 128),Z3917⟩,⟨(R (R Z908 u17 17) u22 22),Z1753,Z2685,Z4106⟩⟩,⟨⟨(R u1 Z102 1),Z1128,(R (R Z2035 u38 38) u39 39),(R u57 Z3010 57)⟩,⟨(R u65 Z441 65),(R Z1338 u122 122),Z2250,Z3503⟩,⟨Z690,Z1550,(R Z2588 u122 122),Z4018⟩,⟨Z944,(R (R Z1791 u33 33) u39 39),Z2798,Z4126⟩⟩,⟨⟨(R u12 Z150 12),Z1202,Z2059,(R u121 Z3143 121)⟩,⟨(R u12 Z474 12),Z1388,Z2345,Z3635⟩,⟨(R (R u15 Z748 15) u143 143),(R Z1603 u79 79),Z2639,Z4040⟩,⟨Z982,Z1822,(R Z2856 u117 117),(R u53 Z4148 53)⟩⟩,⟨⟨(R Z189 u76 76),Z1226,Z2117,(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191)⟩,⟨(R Z511 u76 76),(R u85 Z1481 85),(R Z2434 u79 79),Z3866⟩,⟨(R u12 Z794 12),Z1653,(R u60 Z2658 60),Z4061⟩,⟨(R (R Z1011 u28 28) u148 148),Z1865,(R Z2910 u128 128),(R (R Z1011 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1017,Z1870,(R u57 Z2922 57)⟩,⟨Z284,Z1235,(R (R Z2143 u44 44) u170 170),Z3257⟩,⟨(R u15 (R u12 Z517 12) 15),(R u85 Z1490 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3902⟩,⟨Z819,(R Z1658 u128 128),(R u60 Z2664 60),Z4069⟩⟩,⟨⟨(R u65 Z65 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1996 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z401,(R (R Z1310 u28 28) u154 154),Z2200,Z3351⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1538,Z2557,Z3949⟩,⟨Z924,(R Z1760 u97 97),(R Z2695 u124 124),Z4113⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1166 85),Z2046,(R u57 Z3015 57)⟩,⟨(R u65 Z450 65),(R (R Z1363 u28 28) u155 155),(R (R Z2273 u76 76) u124 124),Z3555⟩,⟨Z705,(R u15 Z1563 15),Z2594,Z4025⟩,⟨(R (R Z959 u17 17) u23 23),Z1800,Z2837,Z4133⟩⟩,⟨⟨Z160,Z1215,(R u57 Z2067 57),(R (R (R (R Z3179 u54 54) u61 61) u64 64) u190 190)⟩,⟨Z491,Z1393,(R u15 Z2389 15),Z3651⟩,⟨(R u15 Z781 15),Z1620,Z2645,Z4046⟩,⟨Z989,(R (R Z1843 u44 44) u164 164),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u53 Z4158 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1027,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2936 121)⟩,⟨Z293,(R (R Z1256 u17 17) u29 29),(R (R Z2166 u110 110) u122 122),(R Z3261 u128 128)⟩,⟨(R u12 Z521 12),Z1512,Z2468,Z3908⟩,⟨(R (R Z826 u76 76) u79 79),(R (R Z1734 u33 33) u38 38),Z2670,(R u53 Z4073 53)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1106 85),Z2011,(R u57 Z2953 57)⟩,⟨Z405,Z1317,Z2214,Z3446⟩,⟨(R (R Z665 u69 69) u79 79),Z1542,(R (R Z2567 u54 54) u178 178),Z3953⟩,⟨Z929,Z1765,Z2791,Z4117⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1170 85),Z2051,(R u121 Z3039 121)⟩,⟨(R u12 Z462 12),Z1369,(R u101 Z2316 101),Z3599⟩,⟨(R Z721 u110 110),Z1583,(R (R (R Z2617 u49 49) u55 55) u179 179),Z4030⟩,⟨Z969,Z1811,Z2841,Z4139⟩⟩,⟨⟨Z174,Z1219,(R u121 Z2093 121),Z3193⟩,⟨Z503,Z1431,Z2411,Z3699⟩,⟨(R u15 Z785 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2649 60),Z4053⟩,⟨Z995,Z1848,Z2889,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1037,(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨Z332,(R u121 Z1274 121),Z2170,Z3318⟩,⟨Z532,(R (R Z1525 u22 22) u29 29),(R Z2483 u110 110),(R u53 Z3912 53)⟩,⟨Z903,Z1750,Z2679,Z4103⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1110 85),Z2031,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u65 Z434 65),Z1331,Z2220,Z3496⟩,⟨Z671,Z1546,Z2580,Z3959⟩,⟨(R Z933 u81 81),Z1785,Z2795,Z4123⟩⟩,⟨⟨Z139,Z1199,Z2055,(R u121 Z3132 121)⟩,⟨(R u12 Z471 12),Z1376,(R Z2325 u110 110),Z3613⟩,⟨(R u15 Z731 15),Z1592,Z2627,Z4035⟩,⟨Z979,(R Z1817 u97 97),Z2851,Z4144⟩⟩,⟨⟨Z183,Z1223,(R u121 Z2106 121),(R (R Z3209 u110 110) u122 122)⟩,⟨(R Z507 u76 76),(R (R Z1446 u76 76) u124 124),Z2420,Z3794⟩,⟨(R u12 Z789 12),Z1638,(R u60 Z2655 60),Z4057⟩,⟨Z1002,Z1855,(R Z2907 u128 128),Z1002⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1041,(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1288,(R (R Z2192 u44 44) u171 171),Z3323⟩,⟨(R (R Z560 u76 76) u79 79),Z1532,(R (R Z2487 u110 110) u128 128),Z3943⟩,⟨Z920,Z1754,Z2686,Z4107⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1156 85),Z2042,(R u57 Z3011 57)⟩,⟨(R u65 Z443 65),(R Z1339 u122 122),Z2251,Z3505⟩,⟨(R Z697 u142 142),Z1551,(R Z2589 u122 122),Z4019⟩,⟨Z945,Z1796,Z2799,(R u53 Z4127 53)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1205 u22 22) u23 23),Z2060,(R u121 Z3144 121)⟩,⟨(R u12 Z475 12),Z1389,Z2348,Z3641⟩,⟨(R (R u15 Z749 15) u143 143),Z1606,Z2641,Z4041⟩,⟨(R Z983 u81 81),Z1825,(R Z2858 u117 117),Z4150⟩⟩,⟨⟨(R Z191 u76 76),Z1227,Z2135,(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191)⟩,⟨Z512,(R u85 Z1482 85),Z2435,Z3868⟩,⟨(R u12 Z795 12),(R Z1654 u128 128),Z2659,Z4063⟩,⟨(R (R Z1013 u28 28) u148 148),Z1866,(R Z2911 u128 128),(R (R Z1013 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1020,(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨Z287,(R u57 Z1239 57),Z2147,(R Z3258 u128 128)⟩,⟨(R u15 (R u12 Z518 12) 15),(R u85 Z1493 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3903⟩,⟨Z823,Z1712,(R u60 Z2665 60),Z4070⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1103 85),(R u101 Z1998 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z402,(R (R Z1311 u28 28) u154 154),Z2203,Z3373⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1539,(R (R (R Z2562 u49 49) u54 54) u178 178),Z3950⟩,⟨Z925,(R Z1761 u97 97),(R Z2697 u124 124),Z4114⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1167 85),Z2047,(R u121 Z3036 121)⟩,⟨Z455,(R (R Z1364 u28 28) u155 155),(R (R Z2274 u76 76) u124 124),Z3559⟩,⟨Z709,(R u15 Z1572 15),Z2604,Z4026⟩,⟨(R (R Z962 u17 17) u23 23),Z1801,Z2838,Z4134⟩⟩,⟨⟨(R u12 Z161 12),Z1216,(R u57 Z2074 57),(R (R (R (R Z3180 u54 54) u61 61) u64 64) u190 190)⟩,⟨Z492,Z1421,(R u15 Z2392 15),Z3690⟩,⟨(R u15 (R u12 Z782 12) 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2646,Z4048⟩,⟨Z990,(R (R Z1844 u44 44) u164 164),(R (R (R Z2885 u54 54) u64 64) u184 184),(R u53 Z4160 53)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1029,(R u101 Z1932 101),(R u121 Z2937 121)⟩,⟨(R Z296 u69 69),(R u121 Z1265 121),(R Z2167 u122 122),(R Z3262 u128 128)⟩,⟨(R u12 Z522 12),Z1513,Z2470,Z3909⟩,⟨Z883,(R (R Z1735 u33 33) u38 38),Z2674,Z4075⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1107 85),Z2028,(R u57 Z2955 57)⟩,⟨Z406,Z1325,Z2217,Z3488⟩,⟨(R (R Z666 u69 69) u79 79),Z1543,Z2573,Z3954⟩,⟨(R Z930 u81 81),Z1773,Z2792,(R u53 Z4118 53)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1171 85),Z2052,(R u121 Z3040 121)⟩,⟨(R u12 Z463 12),Z1372,(R u101 Z2317 101),Z3602⟩,⟨(R Z722 u110 110),Z1584,(R (R Z2618 u49 49) u179 179),Z4032⟩,⟨Z970,(R Z1813 u97 97),Z2842,Z4140⟩⟩,⟨⟨Z177,Z1220,(R u121 Z2096 121),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z504,(R (R Z1443 u76 76) u124 124),Z2413,Z3703⟩,⟨(R u15 Z786 15),Z1633,Z2650,Z4054⟩,⟨Z996,Z1850,Z2897,Z996⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1038,(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨Z333,(R u121 Z1277 121),Z2187,Z3319⟩,⟨Z554,Z1527,(R (R Z2484 u110 110) u128 128),Z3914⟩,⟨(R (R Z904 u17 17) u22 22),Z1751,Z2680,Z4104⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1111 85),(R (R Z2033 u38 38) u39 39),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u65 Z437 65),(R Z1336 u122 122),Z2221,Z3498⟩,⟨Z684,Z1547,Z2583,Z3960⟩,⟨(R Z934 u81 81),(R (R Z1787 u33 33) u39 39),Z2796,Z4124⟩⟩,⟨⟨Z141,Z1200,Z2056,(R u121 Z3137 121)⟩,⟨(R u12 Z472 12),Z1379,Z2341,Z3632⟩,⟨(R u15 Z734 15),Z1597,Z2630,Z4038⟩,⟨Z980,Z1818,Z2852,Z4146⟩⟩,⟨⟨Z186,Z1224,(R u121 Z2109 121),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R Z508 u76 76),(R u85 Z1475 85),Z2425,Z3823⟩,⟨(R u12 Z790 12),Z1646,(R u60 Z2656 60),Z4058⟩,⟨Z1005,Z1858,Z2908,Z1005⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1060 85),(R u101 Z1986 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z353,Z1294,(R (R Z2193 u44 44) u171 171),Z3325⟩,⟨(R u12 Z567 12),Z1533,(R u121 Z2516 121),Z3944⟩,⟨Z921,Z1755,Z2689,(R u53 Z4108 53)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1157 85),Z2043,(R u57 Z3012 57)⟩,⟨(R u65 Z446 65),(R Z1340 u122 122),Z2254,Z3506⟩,⟨Z698,Z1553,(R Z2591 u122 122),Z4022⟩,⟨Z946,Z1797,(R Z2802 u117 117),Z4129⟩⟩,⟨⟨(R u12 Z156 12),(R (R Z1206 u22 22) u23 23),Z2062,(R u121 Z3150 121)⟩,⟨Z478,Z1390,(R (R Z2351 u38 38) u45 45),Z3644⟩,⟨Z777,Z1608,Z2642,Z4042⟩,⟨(R Z985 u81 81),Z1828,Z2859,Z4152⟩⟩,⟨⟨(R Z192 u76 76),Z1228,(R (R Z2138 u44 44) u170 170),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u85 Z1484 85),Z2437,Z3896⟩,⟨(R u12 Z796 12),(R Z1655 u128 128),(R u60 Z2661 60),Z4064⟩,⟨(R (R Z1014 u28 28) u148 148),Z1867,(R u57 Z2917 57),(R (R Z1014 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1023,(R u101 Z1891 101),(R (R (R u57 (R Z2929 u49 49) 57) u61 61) u185 185)⟩,⟨Z288,(R u57 Z1245 57),Z2152,(R Z3259 u128 128)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1496,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3906⟩,⟨(R (R Z824 u76 76) u79 79),Z1726,Z2666,Z4071⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1104 85),(R u101 Z2000 101),(R u57 Z2951 57)⟩,⟨Z403,(R (R Z1312 u28 28) u154 154),Z2205,Z3384⟩,⟨(R (R (R Z643 u5 5) u29 29) u45 45),Z1540,(R (R (R Z2563 u49 49) u54 54) u178 178),Z3951⟩,⟨Z926,(R Z1762 u97 97),(R Z2698 u124 124),Z4115⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1168 85),Z2048,(R u121 Z3037 121)⟩,⟨Z459,(R (R Z1365 u28 28) u155 155),(R (R Z2275 u76 76) u124 124),Z3560⟩,⟨(R Z719 u110 110),(R (R Z1575 u23 23) u29 29),(R (R (R Z2615 u49 49) u55 55) u179 179),Z4027⟩,⟨Z967,Z1808,Z2839,(R u53 Z4135 53)⟩⟩,⟨⟨Z164,Z1217,(R u57 Z2080 57),(R (R (R Z3181 u61 61) u64 64) u190 190)⟩,⟨Z495,Z1422,(R u15 Z2401 15),Z3691⟩,⟨(R u15 (R u12 Z783 12) 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2647,Z4049⟩,⟨Z992,Z1845,Z2886,Z4163⟩⟩⟩,⟨⟨⟨Z35,Z1030,(R u101 Z1934 101),(R u121 Z2938 121)⟩,⟨(R Z298 u69 69),(R u121 Z1268 121),(R (R Z2168 u110 110) u122 122),Z3263⟩,⟨Z528,Z1516,Z2479,Z3910⟩,⟨Z898,(R (R Z1737 u33 33) u38 38),Z2676,Z4077⟩⟩,⟨⟨Z87,(R u85 Z1108 85),Z2029,(R u57 Z2956 57)⟩,⟨(R u1 Z408 1),Z1326,Z2218,Z3493⟩,⟨(R (R Z668 u69 69) u79 79),Z1544,Z2574,(R u53 Z3955 53)⟩,⟨(R Z931 u81 81),Z1774,Z2793,Z4120⟩⟩,⟨⟨(R u65 Z129 65),Z1180,Z2053,(R u121 Z3041 121)⟩,⟨Z469,Z1373,(R u101 Z2320 101),Z3608⟩,⟨(R Z723 u110 110),Z1586,(R (R (R Z2620 u49 49) u55 55) u179 179),Z4033⟩,⟨Z971,(R Z1814 u97 97),Z2849,Z4141⟩⟩,⟨⟨Z179,Z1221,(R u121 Z2100 121),(R (R Z3206 u122 122) u128 128)⟩,⟨Z505,(R (R Z1444 u76 76) u124 124),Z2414,Z3749⟩,⟨(R u15 Z787 15),Z1634,Z2651,Z4055⟩,⟨Z999,Z1853,Z2901,Z999⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1039,(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨(R (R Z347 u69 69) u79 79),(R u121 Z1280 121),Z2188,Z3321⟩,⟨Z558,Z1529,(R (R Z2485 u110 110) u128 128),Z3916⟩,⟨(R (R Z906 u17 17) u22 22),Z1752,Z2683,Z4105⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1112 85),(R (R Z2034 u38 38) u39 39),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u65 Z440 65),(R Z1337 u122 122),Z2222,Z3500⟩,⟨Z687,Z1548,Z2586,Z4017⟩,⟨Z936,(R (R Z1788 u33 33) u39 39),Z2797,Z4125⟩⟩,⟨⟨(R u12 Z149 12),Z1201,Z2057,(R u121 Z3138 121)⟩,⟨(R u12 Z473 12),Z1384,Z2342,Z3633⟩,⟨(R u15 Z743 15),(R Z1600 u79 79),Z2632,Z4039⟩,⟨Z981,Z1819,(R Z2855 u117 117),Z4147⟩⟩,⟨⟨(R Z188 u76 76),Z1225,(R Z2112 u97 97),Z3211⟩,⟨(R Z509 u76 76),(R u85 Z1478 85),(R Z2430 u79 79),Z3854⟩,⟨Z793,Z1649,Z2657,(R u53 Z4059 53)⟩,⟨Z1008,Z1859,(R Z2909 u128 128),Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1062 85),(R u101 Z1987 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨Z360,Z1305,(R (R Z2194 u44 44) u171 171),Z3327⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1536,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3945⟩,⟨Z922,Z1757,Z2692,Z4110⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1158 85),Z2044,(R u57 Z3013 57)⟩,⟨(R u65 Z447 65),Z1341,Z2260,Z3547⟩,⟨Z700,(R u15 Z1559 15),(R Z2592 u122 122),Z4023⟩,⟨Z956,Z1798,(R Z2803 u117 117),Z4131⟩⟩,⟨⟨(R u12 Z158 12),Z1213,Z2063,(R Z3155 u117 117)⟩,⟨Z479,Z1391,Z2382,Z3645⟩,⟨(R u15 (R u12 Z778 12) 15),Z1609,Z2643,Z4043⟩,⟨(R Z986 u81 81),(R (R Z1839 u44 44) u164 164),(R (R (R (R Z2880 u54 54) u55 55) u64 64) u184 184),Z4153⟩⟩,⟨⟨(R Z193 u76 76),Z1231,(R (R Z2140 u44 44) u170 170),Z3251⟩,⟨(R u12 Z515 12),(R u85 Z1487 85),Z2439,Z3900⟩,⟨Z817,(R Z1656 u128 128),(R u60 Z2662 60),Z4067⟩,⟨(R (R Z1015 u28 28) u148 148),Z1868,(R u57 Z2918 57),(R (R Z1015 u28 28) u148 148)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
