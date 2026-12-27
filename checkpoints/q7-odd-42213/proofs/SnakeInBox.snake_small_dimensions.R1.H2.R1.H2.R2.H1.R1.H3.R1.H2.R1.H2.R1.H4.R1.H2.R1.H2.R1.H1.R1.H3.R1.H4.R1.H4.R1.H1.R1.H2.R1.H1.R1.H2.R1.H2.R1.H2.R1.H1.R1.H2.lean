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
private def s2720568 : Store4 := (node (node (node (node (node (lf 57349) (lf 132504104607919) (lf 9076770979996205891734) (lf 3342661)) (node (lf 97317584773257) (lf 12819325083) (lf 63778654560292) (lf 131953475846196)) (node (lf 2147663880) (lf 1459212463588810756) (lf 1135037413527748780) (lf 2064508)) (node (lf 127004935774343) (lf 14027448519) (lf 17114783975) (lf 127004935774343))) (node (node (lf 13221568645) (lf 12550840499) (lf 14698569883) (lf 92368640737296)) (node (lf 14161240211) (lf 139100906021045) (lf 131407277777063) (lf 117660629778496)) (node (lf 794657) (lf 56630687899719) (lf 7584153648) (lf 794657)) (node (lf 57727112224777) (lf 123709085573321) (lf 8389558332) (lf 57727112224777))) (node (node (lf 10134610055) (lf 828761849185206420) (lf 16980287645) (lf 109961632350236)) (node (lf 117108525670547) (lf 1564735) (lf 62129454227529) (lf 139651399532616)) (node (lf 123156108116112) (lf 1035941177416278150) (lf 974899) (lf 123156108116112)) (node (lf 1532077) (lf 1522263958689046546) (lf 1148555359906676926) (lf 1532077))) (node (node (lf 110512261111943) (lf 9076653869361651925158) (lf 140202699579599) (lf 123156577386536)) (node (lf 712727) (lf 35738221944865) (lf 128108474212521) (lf 125359358771296)) (node (lf 125906229502117) (lf 8560226109437932765320) (lf 958549) (lf 125906229502117)) (node (lf 12819226791) (lf 972894631594852500) (lf 3326245) (lf 12819226791)))) (node (node (node (lf 1204357) (lf 132504104607917) (lf 119311441764553) (lf 3342663)) (node (lf 7674638256168252850316) (lf 9224227824150620029082) (lf 1062977070778040516) (lf 109963377180726)) (node (lf 119859250946194) (lf 125907840344261) (lf 140203907735759) (lf 139654889193596)) (node (lf 819750800968704134) (lf 16040714439) (lf 16577781943) (lf 819750800968704134))) (node (node (lf 13221798021) (lf 12550824083) (lf 15101288605) (lf 109960827043856)) (node (lf 5704425491) (lf 139101174472885) (lf 9076870068535266394278) (lf 1572928)) (node (lf 2214830097) (lf 1468220762355195910) (lf 132507192107217) (lf 2214830097)) (node (lf 97318121824421) (lf 123709085556937) (lf 16980484285) (lf 97318121824421))) (node (node (lf 13355901063) (lf 279253416822489110) (lf 1135026967093543068) (lf 125354795368476)) (node (lf 117110136283269) (lf 8523341879) (lf 7584161865) (lf 126458065109076)) (node (lf 55528088969221) (lf 44535120453701) (lf 2023651) (lf 55528088969221)) (node (lf 12685025453) (lf 14698602707) (lf 3187075) (lf 12685025453))) (node (node (lf 110512261177481) (lf 9076653868811560468630) (lf 53332622835744) (lf 131952670539816)) (node (lf 47832446984211) (lf 35738154827808) (lf 1049465172316979368) (lf 138553498501216)) (node (lf 1368103) (lf 1695949) (lf 8389566517) (lf 1368103)) (node (lf 16040583343) (lf 531476438915366982) (lf 3309863) (lf 16040583343)))) (node (node (node (lf 1409359877) (lf 132504104607889) (lf 119311374647496) (lf 3195219)) (node (lf 1543675923) (lf 68723839311901) (lf 1062977070777794724) (lf 125356540198966)) (node (lf 4228128791) (lf 125907571875973) (lf 140203773452463) (lf 4228128791)) (node (lf 1384489) (lf 8781650092566125265038) (lf 16980598971) (lf 1384489))) (node (node (lf 2617319431) (lf 522450545680990228) (lf 15101239501) (lf 1179664)) (node (lf 5704491029) (lf 103915996946589) (lf 9076870067985174806694) (lf 116561655005256)) (node (lf 53330676293661) (lf 113812943986823) (lf 1085498367919587504) (lf 53330676293661)) (node (lf 128105521160329) (lf 132506252353737) (lf 8523792446) (lf 128105521160329))) (node (node (lf 4899020807) (lf 531458844581478422) (lf 8523620447) (lf 138548935098396)) (node (lf 954862087049461892) (lf 140200686117047) (lf 132506789404901) (lf 139652204838996)) (node (lf 1315106070263537668) (lf 44535120437257) (lf 2056403) (lf 1315106070263537668)) (node (lf 12684992653) (lf 1744981) (lf 3260675) (lf 12684992653))) (node (node (lf 95117487743109) (lf 106115288703145) (lf 15101272225) (lf 105565196386356)) (node (lf 118209782145159) (lf 869299194305118384) (lf 139104396091597) (lf 131956697071716)) (node (lf 56628540137479) (lf 14027432133) (lf 974951) (lf 56628540137479)) (node (lf 62126769446953) (lf 531476438915268630) (lf 3195187) (lf 62126769446953)))) (node (node (node (lf 4630814725) (lf 3557187603) (lf 1794259) (lf 3252619)) (node (lf 14161191059) (lf 106115557187765) (lf 64878166204454) (lf 138550679928886)) (node (lf 4362346525) (lf 954875284611965060) (lf 1144046262788145326) (lf 4362346525)) (node (lf 26940786663433) (lf 62127843385361) (lf 1144052860663316666) (lf 26940786663433))) (node (node (lf 4765048839) (lf 103916265447573) (lf 15101173917) (lf 92369446043676)) (node (lf 46732801187861) (lf 7084401006900703232156) (lf 7584161895) (lf 126457259802696)) (node (lf 106113677893777) (lf 127008023109831) (lf 1085497268139327664) (lf 106113677893777)) (node (lf 8560118005452542083208) (lf 1728595) (lf 140203773386943) (lf 8560118005452542083208))) (node (node (lf 4899086345) (lf 135802102669479) (lf 123710025162959) (lf 105564391079976)) (node (lf 3691175955) (lf 864796144299327662) (lf 132506789404841) (lf 1753174)) (node (lf 99517145063557) (lf 114912455614661) (lf 1728691) (lf 99517145063557)) (node (lf 11879702695) (lf 63777379221524) (lf 3195149) (lf 11879702695))) (node (node (lf 918828892453707908) (lf 105565532881064) (lf 15436906723) (lf 123157382692916)) (node (lf 1543675913) (lf 869298094524989600) (lf 139104127590573) (lf 131956831289446)) (node (lf 100617059377319) (lf 15906480325) (lf 8523800631) (lf 100617059377319)) (node (lf 1369155863667154960) (lf 122609976533143) (lf 3309885) (lf 1369155863667154960))))) (node (node (node (node (lf 155655) (lf 106114751766697) (lf 9076798002144061472918) (lf 3211591)) (node (lf 6493974569610265067656) (lf 16845889723) (lf 522474738158174244) (lf 138550545711156)) (node (lf 2147647496) (lf 1459221259681832964) (lf 140203907735783) (lf 2080894)) (node (lf 100617059360903) (lf 14966989007) (lf 17114783959) (lf 100617059360903))) (node (node (lf 13221601413) (lf 12148170899) (lf 16846119067) (lf 98965710602256)) (node (lf 7748434236364146507923) (lf 139100906021021) (lf 128108608413863) (lf 123158187999296)) (node (lf 4362346513) (lf 47833655336967) (lf 62129386946608) (lf 4362346513)) (node (lf 468396903785332744) (lf 132505178595529) (lf 8389558332) (lf 468396903785332744))) (node (node (lf 11208351879) (lf 846776247694688404) (lf 16980222109) (lf 116558702215196)) (node (lf 117110136283283) (lf 4362592311) (lf 7047258185) (lf 117661971955796)) (node (lf 123158188531868) (lf 1035945575462789254) (lf 679987) (lf 123158188531868)) (node (lf 1532079) (lf 14430150867) (lf 1148553160883421374) (lf 1532079))) (node (node (lf 92918464454789) (lf 9076653869361651925142) (lf 1008928926708973774) (lf 125355600674856)) (node (lf 3691175943) (lf 35738289143856) (lf 132506789159081) (lf 126458870415456)) (node (lf 125906229436549) (lf 8560262138234951729288) (lf 958517) (lf 125906229436549)) (node (lf 11745419407) (lf 1761367) (lf 3162407) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 106114751733905) (lf 123709622509769) (lf 3211601)) (node (lf 7674638256168252850312) (lf 1548349) (lf 1062977070778040484) (lf 116560447045686)) (node (lf 270233571774595084) (lf 112713432342661) (lf 140203907735727) (lf 270233571774595084)) (node (lf 1035923583082487942) (lf 13893165199) (lf 16577650871) (lf 1035923583082487942))) (node (node (lf 7231862348606289805445) (lf 1482805) (lf 16980336853) (lf 116557896908816)) (node (lf 46732801122323) (lf 106115557073053) (lf 8781695141208057757862) (lf 131954281152576)) (node (lf 4362346525) (lf 1468229558448218118) (lf 132507192107185) (lf 4362346525)) (node (lf 101716705222823) (lf 132505178579145) (lf 139105000063164) (lf 101716705222823))) (node (node (lf 13356032135) (lf 531458844581576742) (lf 1826911) (lf 126454307012636)) (node (lf 810733704834072708) (lf 106115691405495) (lf 7584161833) (lf 1736788)) (node (lf 55528894275589) (lf 57729259987013) (lf 2023635) (lf 55528894275589)) (node (lf 15906250925) (lf 14430134419) (lf 3195139) (lf 15906250925))) (node (node (lf 756683911430455428) (lf 106115288719541) (lf 6510215200) (lf 138549740404776)) (node (lf 5838921751) (lf 106115691389089) (lf 139104396091621) (lf 139653010145376)) (node (lf 30239321546759) (lf 1794253) (lf 7852564533) (lf 30239321546759)) (node (lf 16040452239) (lf 423386199232135190) (lf 3326247) (lf 16040452239)))) (node (node (node (lf 2483101701) (lf 8855301943827497320616) (lf 123159866687688) (lf 3318163)) (node (lf 3422724115) (lf 68723570810909) (lf 1892455) (lf 126456051843126)) (node (lf 6375858199) (lf 125908377247941) (lf 131407143362735) (lf 6375858199)) (node (lf 26940786663461) (lf 1712209) (lf 17114816731) (lf 26940786663461))) (node (node (lf 4764803079) (lf 522446697188851732) (lf 16980386005) (lf 131951059927056)) (node (lf 3556941829) (lf 139100905971885) (lf 1908841) (lf 117661166649416)) (node (lf 4362346513) (lf 127008023060679) (lf 8892402629997261095088) (lf 4362346513)) (node (lf 6789194545579406164104) (lf 123709085524113) (lf 69826907979838) (lf 6789194545579406164104))) (node (node (lf 2751537157) (lf 105015777091751) (lf 8523604055) (lf 139648446742556)) (node (lf 954862087519248516) (lf 140200686117039) (lf 128108608659657) (lf 123159664394326)) (node (lf 99517413531813) (lf 468414498119122952) (lf 2056371) (lf 99517413531813)) (node (lf 15906349229) (lf 63777379336260) (lf 3293443) (lf 15906349229))) (node (node (lf 95118293082253) (lf 105565532897460) (lf 15101206689) (lf 109963242962996)) (node (lf 100065692762246) (lf 869299194305118368) (lf 139104396091565) (lf 138553766936676)) (node (lf 1324087979945549830) (lf 1712333) (lf 974935) (lf 1324087979945549830)) (node (lf 62125695639569) (lf 119311441748119) (lf 3277107) (lf 62125695639569)))) (node (node (node (lf 9463472261) (lf 3691405331) (lf 2056411) (lf 3187075)) (node (lf 10403111059) (lf 106115557187741) (lf 531481937547149350) (lf 139650191573046)) (node (lf 6509830173) (lf 1026932878649892996) (lf 1144045712428351662) (lf 6509830173)) (node (lf 57727649128487) (lf 62128917192721) (lf 2072701) (lf 57727649128487))) (node (node (lf 10134560903) (lf 101716973625493) (lf 16980385949) (lf 98966515908636)) (node (lf 46732801122309) (lf 9298023808194401697948) (lf 7047274569) (lf 1638472)) (node (lf 123708011454621) (lf 127007486173319) (lf 958547) (lf 123708011454621)) (node (lf 8560118009301034123400) (lf 5839167571) (lf 1148555360443678942) (lf 8560118009301034123400))) (node (node (lf 4899282953) (lf 105015642841239) (lf 140202833862871) (lf 109962437656616)) (node (lf 5838659603) (lf 1144019321196298414) (lf 128108608430249) (lf 131955757547606)) (node (lf 125906229469349) (lf 119311039013063) (lf 1126035161941164210) (lf 125906229469349)) (node (lf 12819243183) (lf 117112149942421) (lf 3277077) (lf 12819243183))) (node (node (lf 95667176464518) (lf 12819341499) (lf 1876069) (lf 125356405981236)) (node (lf 17593662603272) (lf 1613893) (lf 130307497500845) (lf 138553901154406)) (node (lf 127005338443943) (lf 13758931085) (lf 7986798679) (lf 127005338443943)) (node (lf 106114751783081) (lf 9076798002144061571270) (lf 3350935) (lf 106114751783081))))) (node (node (node (node (lf 141838207991812) (lf 132503030833321) (lf 9076798001593970114710) (lf 3227975)) (node (lf 7674566190327676371080) (lf 12550824091) (lf 130307766132933) (lf 139650057355316)) (node (lf 119857237680274) (lf 1459221260487139332) (lf 132507192058063) (lf 138554572243056)) (node (lf 127005875364007) (lf 16040730831) (lf 17114783927) (lf 127005875364007))) (node (node (lf 11074183301) (lf 12550856883) (lf 15101288661) (lf 100065222246416)) (node (lf 1220629) (lf 106115557138605) (lf 131407143297191) (lf 125357211287616)) (node (lf 6509830161) (lf 56629748359175) (lf 62129386946608) (lf 6509830161)) (node (lf 468400752277372936) (lf 132506252353743) (lf 16980599021) (lf 468400752277372936))) (node (node (lf 13355835527) (lf 846777897163456660) (lf 1008926177527169180) (lf 117658213859356)) (node (lf 99516339626117) (lf 69823350956087) (lf 7047258153) (lf 123159530176596)) (node (lf 1351717) (lf 1035945575865442438) (lf 64878971338802) (lf 1351717)) (node (lf 12483674284) (lf 14698586323) (lf 9408965512754617893054) (lf 12483674284))) (node (node (lf 110510650499205) (lf 9076626847213796245654) (lf 1843297) (lf 126455112319016)) (node (lf 5838659591) (lf 35738289143840) (lf 1080992019110461640) (lf 1835104)) (node (lf 810742502202318980) (lf 8560262142083443769480) (lf 8389566565) (lf 810742502202318980)) (node (lf 16040452263) (lf 65427317907527) (lf 3211559) (lf 16040452263)))) (node (node (node (lf 9798992004) (lf 132504104607913) (lf 123709622493385) (lf 3244369)) (node (lf 7674638256168252833928) (lf 35738221977629) (lf 1044961022799544484) (lf 117659958689846)) (node (lf 10805813397) (lf 125908377215173) (lf 132507191861423) (lf 10805813397)) (node (lf 1035927981128999046) (lf 16040845519) (lf 17114833147) (lf 1035927981128999046))) (node (node (lf 1105927) (lf 270245118056103956) (lf 14698586269) (lf 123154966773776)) (node (lf 1946329093) (lf 139101174472877) (lf 9076843046387410583718) (lf 138551351017536)) (node (lf 6509830173) (lf 118211393167559) (lf 132507057660081) (lf 6509830173)) (node (lf 97318121808009) (lf 132506252353741) (lf 2089087) (lf 97318121808009))) (node (node (lf 1122313) (lf 531458844581576726) (lf 69825498701911) (lf 1277980)) (node (lf 954848892909928580) (lf 140200686117051) (lf 7047028777) (lf 131955623329876)) (node (lf 1315079681179164676) (lf 40136939708425) (lf 2023603) (lf 1315079681179164676)) (node (lf 12684992677) (lf 14698569875) (lf 3227907) (lf 12684992677))) (node (node (lf 900812293645844612) (lf 101717107974313) (lf 15101321377) (lf 139649252048936)) (node (lf 47832446984199) (lf 106115557105825) (lf 132507057823949) (lf 126459138850916)) (node (lf 56628540153895) (lf 1794255) (lf 7852433461) (lf 56628540153895)) (node (lf 1450033) (lf 531476438915366934) (lf 3244337) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 1466419) (lf 123159866671304) (lf 3211625)) (node (lf 10134659219) (lf 1423172670715232284) (lf 57731273252903) (lf 1490998)) (node (lf 1318945) (lf 125907840311429) (lf 140203773255855) (lf 1318945)) (node (lf 22542605918217) (lf 62128917192777) (lf 17114816699) (lf 22542605918217))) (node (node (lf 2617434119) (lf 522450545680875540) (lf 15101239453) (lf 138548129792016)) (node (lf 5704425477) (lf 139100905971869) (lf 7047274597) (lf 123158724870216)) (node (lf 6509830161) (lf 118210990497927) (lf 1085498367919390896) (lf 6509830161)) (node (lf 8560118009301034123428) (lf 132505178546321) (lf 140204578824415) (lf 8560118009301034123428))) (node (node (lf 4899020805) (lf 105015777091735) (lf 123710025195735) (lf 98967321215016)) (node (lf 1237015) (lf 140200551866551) (lf 128108608659625) (lf 125358687682646)) (node (lf 95119098552453) (lf 468418346611163144) (lf 1859795) (lf 95119098552453)) (node (lf 15906218125) (lf 63777379336212) (lf 3326211) (lf 15906218125))) (node (node (lf 112711552966797) (lf 101717040857256) (lf 1013431976446263456) (lf 116560312827956)) (node (lf 117657878806662) (lf 869299194305052832) (lf 132507057627309) (lf 139653278580836)) (node (lf 1324114368224616454) (lf 15906513101) (lf 974903) (lf 1324114368224616454)) (node (lf 62126769446929) (lf 122610110881943) (lf 3309875) (lf 62126769446929)))) (node (node (node (lf 10000343173) (lf 1378131176279400466) (lf 1794203) (lf 3219847)) (node (lf 12013723795) (lf 139101174472891) (lf 64878098825254) (lf 109964048269376)) (node (lf 270353) (lf 1026937276964839556) (lf 1974385) (lf 270353)) (node (lf 57727112241161) (lf 1513271052884049936) (lf 1024116) (lf 57727112241161))) (node (node (lf 11208302727) (lf 846777897163571364) (lf 16980287693) (lf 100066027552796)) (node (lf 83418980840616371454885892) (lf 9298023808194401632412) (lf 7047274537) (lf 131954818023496)) (node (lf 123708011454609) (lf 127008023044231) (lf 958515) (lf 123708011454609)) (node (lf 8560118009301034107016) (lf 5704933395) (lf 1148555360443678910) (lf 8560118009301034107016))) (node (node (lf 92918464454791) (lf 105015642742935) (lf 140202833862863) (lf 116559507521576)) (node (lf 188423) (lf 1581121) (lf 132506789388489) (lf 138552827412566)) (node (lf 125905424130181) (lf 8560262142083443769540) (lf 1024117) (lf 125905424130181)) (node (lf 11879702671) (lf 14564368533) (lf 3178789) (lf 11879702671))) (node (node (lf 113261375774854) (lf 16845873339) (lf 57731139018789) (lf 126455917625396)) (node (lf 2147663892) (lf 55531042054213) (lf 1080994217999302828) (lf 139653412798566)) (node (lf 100616656707719) (lf 1941709) (lf 7986798647) (lf 100616656707719)) (node (lf 132503030849705) (lf 8191327264458147414166) (lf 3178821) (lf 132503030849705))))) (node (node (node (node (lf 1106053) (lf 106114751766673) (lf 123709622509781) (lf 3260743)) (node (lf 7674638247921714299016) (lf 16845856923) (lf 128108474179749) (lf 105565330604086)) (node (lf 119859250954395) (lf 117111747322053) (lf 132507192058031) (lf 139654083887216)) (node (lf 127005875298439) (lf 14966972615) (lf 16577781975) (lf 127005875298439))) (node (node (lf 13221666949) (lf 12282388627) (lf 16980386011) (lf 105562780467216)) (node (lf 3556941843) (lf 106115557138589) (lf 9076870068535266394310) (lf 126456722931776)) (node (lf 6510092321) (lf 56630687883271) (lf 132507192107241) (lf 6510092321)) (node (lf 468400752277356552) (lf 123709085573265) (lf 139105067180221) (lf 468400752277356552))) (node (node (lf 11208417415) (lf 1499191) (lf 1135030266031079580) (lf 123155772080156)) (node (lf 117110136348821) (lf 8523358271) (lf 57731139051561) (lf 125358553464916)) (node (lf 55528894308389) (lf 1646665) (lf 2056439) (lf 55528894308389)) (node (lf 11879686309) (lf 14295916691) (lf 3162371) (lf 11879686309))) (node (node (lf 110512261111941) (lf 9076653869361651826838) (lf 6510329888) (lf 1376296)) (node (lf 5838921751) (lf 35738289045536) (lf 1080992019110461608) (lf 131956428636256)) (node (lf 1026915284316102788) (lf 8560262142083443753096) (lf 8389566549) (lf 1026915284316102788)) (node (lf 12819226767) (lf 52232641372183) (lf 3260711) (lf 12819226767)))) (node (node (node (lf 1089541) (lf 132503030800529) (lf 123159866687700) (lf 3342673)) (node (lf 1204243) (lf 68723839311925) (lf 1062975421309026468) (lf 123157516910646)) (node (lf 6936696433977169445004) (lf 117111478853765) (lf 140203773452495) (lf 6936696433977169445004)) (node (lf 1035927981531652230) (lf 16040714383) (lf 16980599003) (lf 1035927981531652230))) (node (node (lf 1543577607) (lf 522450545680990244) (lf 16980336797) (lf 126453501706256)) (node (lf 3557007381) (lf 139101174472861) (lf 9076870068535266164902) (lf 139650862661696)) (node (lf 35736342732817) (lf 127007486189767) (lf 1085498367919587536) (lf 35736342732817)) (node (lf 128104984289417) (lf 132505178579089) (lf 8523792478) (lf 128104984289417))) (node (node (lf 2751537159) (lf 531454995955236886) (lf 6510338135) (lf 131951865233436)) (node (lf 954862087519248530) (lf 106115691372719) (lf 108807456308923179341512744) (lf 138552693194836)) (node (lf 1315106069458231300) (lf 44535120453641) (lf 2056419) (lf 1315106069458231300)) (node (lf 15906218149) (lf 981902380739747986) (lf 3252619) (lf 15906218149))) (node (node (lf 147335631970308) (lf 106115288719529) (lf 15101272273) (lf 100067638165556)) (node (lf 118209782145171) (lf 7121298999747529801888) (lf 132507057823917) (lf 1867876)) (node (lf 56627600613383) (lf 14631420108) (lf 1040503) (lf 56627600613383)) (node (lf 35737416572945) (lf 531472590289027094) (lf 3326257) (lf 35737416572945)))) (node (node (node (lf 4630683653) (lf 3691421747) (lf 1827035) (lf 3285391)) (node (lf 12013707411) (lf 1423205656064065564) (lf 64878166204486) (lf 131953610063926)) (node (lf 270365) (lf 125908377182341) (lf 1080995317645164718) (lf 270365)) (node (lf 57727112241189) (lf 53331750363153) (lf 16846119099) (lf 57727112241189))) (node (node (lf 4764917767) (lf 103916265447589) (lf 16980385997) (lf 139647641436176)) (node (lf 5704687637) (lf 139100905906333) (lf 57731273498665) (lf 125357748158536)) (node (lf 6510092321) (lf 127007083520135) (lf 1085498367650955440) (lf 6510092321)) (node (lf 8560081976655523119240) (lf 8265082710607389065360) (lf 140204578824383) (lf 8560081976655523119240))) (node (node (lf 2751602697) (lf 101717107859607) (lf 140202833862875) (lf 100066832859176)) (node (lf 188435) (lf 140200551833775) (lf 132506789404873) (lf 126458199326806)) (node (lf 125905692598437) (lf 468418346611146760) (lf 1859763) (lf 125905692598437)) (node (lf 8707709976289488437388) (lf 522464291522641940) (lf 3350935) (lf 8707709976289488437388))) (node (node (lf 918820095555379332) (lf 105565532897448) (lf 15504023779) (lf 117659824472116)) (node (lf 2214780949) (lf 869299194036617376) (lf 139104127590605) (lf 1884262)) (node (lf 1324114369164140550) (lf 1679557) (lf 8523800663) (lf 1324114369164140550)) (node (lf 1369155862660448272) (lf 118211661586583) (lf 3195197) (lf 1369155862660448272)))) (node (node (node (lf 11074084997) (lf 12282405043) (lf 14967070931) (lf 85771570872336)) (node (lf 14161207443) (lf 103916399665309) (lf 131407277777095) (lf 116561118134336)) (node (lf 532513) (lf 1630279) (lf 7584153680) (lf 532513)) (node (lf 26940786647049) (lf 1513271053890756624) (lf 8389558332) (lf 26940786647049))) (node (node (lf 13355786375) (lf 846777897163571348) (lf 14295867549) (lf 105563585773596)) (node (lf 99516339626131) (lf 9298023808193998979228) (lf 7584161893) (lf 138551887888456)) (node (lf 105563922071696) (lf 963883583378350214) (lf 974931) (lf 105563922071696)) (node (lf 1433773) (lf 5839151123) (lf 1148555360443547838) (lf 1433773))) (node (node (lf 110510650499207) (lf 7010591510958326464662) (lf 140202699612375) (lf 117659019165736)) (node (lf 450583) (lf 35738356162593) (lf 132506789388457) (lf 139652339056726)) (node (lf 99517413499013) (lf 7969930299079227113608) (lf 958565) (lf 99517413499013)) (node (lf 16040468655) (lf 14295802005) (lf 3260709) (lf 16040468655))) (node (node (lf 1187857) (lf 12819325107) (lf 63778654560324) (lf 1474612)) (node (lf 1476558856) (lf 55531042021381) (lf 1135039063399170220) (lf 1966192)) (node (lf 127005875314855) (lf 15906480269) (lf 7986667575) (lf 127005875314855)) (node (lf 106114751783057) (lf 9076798002144061571222) (lf 3195205) (lf 106114751783057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c2e08c82c305c9 0x1c3634984b90d2d 0x97e12f854d04cd 0x3f2133c45f06dd) (w 0x87c131470f816e 0x15e416485b28e23 0x1c561dd83ec8e27 0xb3616682d30389)) (q (w 0xfaa38bc4db06c1 0xfae22783f10a7e 0x85c2b680b70461 0x160c23083fa87e3) (w 0x15342ab84a88a7f 0x1c6e07380fc8e33 0x1c762a585510b75 0x1c7e2a0854307d9))) (q (q (w 0x3ac390c2170499 0x1c961dd83d48e47 0xfba393c58307fd 0xeec394c57f01d6) (w 0xff42a584028e57 0x100e22c832d07fb 0xc3e064830f07c1 0xfaa396c0af0461)) (q (w 0x94c0c743eb81c2 0x185c2f3472f83c2 0x1a0c275867a8bcf 0x13ac36347318d02) (w 0x12b2399c6cd0d9e 0x1cd6199858702fe 0x8ca39bc3330959 0x15841ec4739842e)))) (q (q (q (w 0x1cee2c685aa87b3 0x1b8239ec2c50b65 0x15bc2d8473f896a 0x1d0e2a6823e8e83) (w 0x1ce23a2c2030389 0x4c00887478ac6 0x1d2e10682f88e93 0x8b23a6c2c105cd)) (q (w 0x16aa116c2350a7a 0x15bc2d942358aa6 0x1d3e28581c48a7b 0x1d460618223047d) (w 0x323a9c20d05e1 0x142c2984755866a 0x1d662c282628eaf 0xbc23adc3bb07ad))) (q (q (w 0x1d761548153059a 0xb5416b84f30389 0x1d86113800c8ebf 0x97a3b1c2b5047d) (w 0xb540e2476582f2 0x1d6e2b0875a8ecf 0x1da62a5855904c9 0xf5a3b5c4eb0a61)) (q (w 0x6040dd476d8a86 0x1d84132476f89b6 0x1d860bf8589066e 0x1dc627982050a71) (w 0x16823b1c21f0ec5 0x106c2ad47738526 0xe4c02683668eeb 0x1de6186848c8eef))))) (q (q (q (q (w 0x8c23bdc5970ab5 0xb1c173477d8a86 0x1e062c685ba8eff 0x122424681cf09fd) (w 0x72c0e781bc8f07 0xacc0e2478589fe 0xa442d047878542 0x15dc22683e88f13)) (q (w 0x1e3627b84888f17 0x156a3c7c4f70915 0x92a3c8c2290b22 0xadc0e24793842e) (w 0x175c2ea42b78546 0x175e11180a28bab 0x12223cac2250ab5 0x7123cbc3d305f6))) (q (q (w 0x163c2ad4799844a 0x15b405c83d48f37 0x1e7e16582f28f3b 0x1e8635282fd0d39) (w 0x11aa3d1c28b05e9 0x13d41b747a5872a 0x1e9e29b85310702 0x1ea629b81cb0a5d)) (q (w 0x1402391c57f0e45 0x7123d5c52f0f52 0x35408047ad8b2a 0x1ec6058863a8f5f) (w 0x16723d9c39308d5 0x173400247b58ace 0x159c2d045cd8b9e 0x7840ec82f08acf)))) (q (q (q (w 0x8cc2a183d48b9f 0x14dc1ba85008f6f 0x131c1a947b98a62 0x1ef614585a08f77) (w 0x1dea3dfc0570201 0x16c3dd47c18792 0x1f0e14785668f77 0x1a223e2c0d501f9)) (q (w 0x8f23e3c69105fa 0x5ec0e247c9843e 0x1f3616085b08f97 0x1f2239cc0b70e71) (w 0xa640e247cf82c2 0xac414f81c48fa3 0x8ca3eac63f0fa7 0x2c432047d78eda))) (q (q (w 0x1f6e058864e8fb3 0x8ca3eec1cd047d 0x1c3a3efc56d016e 0x2dc3d847e181be) (w 0x1f8e03981d68f63 0x18823f2c2150485 0x122a310c05b00b2 0xbec1eb47e789f2)) (q (w 0x4dc096863e8fd3 0x17242e380048fd7 0x172609684668b8f 0x4023f6c2fb07a5) (w 0xb0c12847ef81c6 0x16342de47f18afe 0x9442a082488fe7 0x94610b824e8493)))))) (q (q (q (q (q (w 0x15061f78543049d 0xaf23fac3170919 0x16723fbc1d304fa 0x2cc08147f98aca) (w 0x51c26381a28ff7 0x89c2ad47fd80b6 0x15b43924227878e 0x15e439e47ff8172)) (q (w 0x1cf605283d48af3 0x156a400c3c307fd 0xba2142c287050a 0xa4c31f428783de) (w 0x1f4615287d09007 0xaee15d81c1057d 0xba215fc3c307c1 0x16ca402c2910256))) (q (q (w 0x159a403c453058e 0xdd429848098526 0x2c431e480b8a6e 0xbe410382cc901b) (w 0x71c11e480f85e6 0x20460e585ab0aa6 0x3d2409c4770959 0x71240ac009000e)) (q (w 0x11641fd48178a22 0xf2422a83fa9033 0xb4422d85be9037 0x15c314481d8b16) (w 0xaac0e2481f80b6 0x18742ff48218536 0x8f2411c60b0bff 0x20960e0822102ce)))) (q (q (q (w 0x209e024804b04c9 0x12a2414c3890a31 0x5a424c482b88ee 0x1c4e2298712905b) (w 0x2082417c20105ed 0x20c617b82f9059e 0x8040e288210f3d 0x11d23cfc8310412)) (q (w 0x12c2419c3a508b2 0x8240e24835863e 0xbcc17c82cb059e 0x20e60c28260906f) (w 0x71241dc55d0b41 0x114c29e483d8596 0x16141688260907f 0x200620388009083))) (q (q (w 0x210e1dd855d07a9 0x211626684bd0d71 0x974423c0470311 0x13ac2d5425d83c2) (w 0x212e01f84ac9093 0x114c38ac5730e29 0x12c42a785bc909b 0x155c11e484f8b02)) (q (w 0x13741d8853690a3 0x17562ea800490a7 0x123a42ac45b07f9 0xe6429248578396) (w 0x132c26286f090b3 0x20fe160883e90b7 0x201a42ec2cf0fa1 0xb5c3b348078aee))))) (q (q (q (q (w 0x217e0b182408ecf 0x992430c1e504c1 0x218e10f871103c2 0x1c4241cc5891071) (w 0xc7c1f448658b12 0x14f6160853c90cf 0x1c9a3eec7dd0481 0x9f42ad472788b6)) (q (w 0x159e148856690d3 0x21ae2c287670e21 0x1c4616885850e21 0x18a2436c7ad0b79) (w 0x1222437c6bd03e6 0x712438c4ed0612 0x16f2439c2ad053a 0x11dc25348758aa6))) (q (q (w 0x16fc28587ac90ef 0xa4432048798b86 0x132c35e487b8d7e 0x82417c487d899a) (w 0x151c2e1487f854a 0x102c20145c18b82 0x170e2d387f68807 0x1dba388c26b0e21)) (q (w 0x15b439c476f80c2 0x1fc607587f08e73 0x123fbc2b31021 0x172c00245d38ba6) (w 0x162e880048b97 0x8722e8c5f30439 0x17d410e45f18be2 0xf0630883c0843b)))) (q (q (q (w 0x17622f1c61b0bc5 0x18742fb45d98c3a 0x172e30e85ca8be7 0xf022f8c61d0be1) (w 0x186430243c18c3a 0x177e30b85de8beb 0x122fbc6170c0d 0x184c2e940058c2e)) (q (w 0x17862fd85e08ba7 0x17ba2f5c5fb0bd5 0x9c43ae45ef8bf6 0x18160a384808bf7) (w 0xdba303c2c30e45 0xa3c328461188ba 0x131435b4613851a 0xc341b34617899a))) (q (q (w 0x167a30cc3b109ba 0x15942cf461b8ad2 0x18762c484ac8acb 0xeb4297475d82fe) (w 0x115c308481189da 0x1f7415e823e8c23 0x8c215ec5530b2a 0x88c1204881842e)) (q (w 0x1d9c3ac488382b6 0x15842af86c6910b 0x13642818530910f 0x16fc0f482d89113) (w 0x902445c58d0f02 0x19ea446c21f02b2 0x1c1a447c681097e 0x1a5a448c6f5097e))))))) (q (q (q (q (q (q (w 0x1bd2449c691097e 0x1ada44ac6c10986 0x1a2244bc4bf0992 0x1c1244cc6910986) (w 0x1be244dc6f3097e 0x1bca44ec4b5097e 0x1a2244fc55d0abe 0x130c33d48a18586)) (q (w 0x132442c48a38ce6 0x140c0bf84a890b3 0x161426f8477114b 0x7fc103883c914f) (w 0xbda41ec2f905e6 0x21cc0ff88a9859e 0x854126483d907a 0x22b609b87a49157))) (q (q (w 0x884457c0250479 0x2c40814825904a 0x22ce0a284829163 0x22d61be81cf09f9) (w 0x151c2a685ab047a 0x1db63b68230916f 0x148245cc58d0b7d 0x37c45548bb83e2)) (q (w 0x884412823e9157 0x81c0ff81c4904b 0x81e06f824c83ff 0x126245ec0df01f9) (w 0x2fc00648bf82da 0x230e0cc82489183 0xba2056c0ad0205 0x38c2ea48c583e2)))) (q (q (q (w 0x40c08080b50152 0x36405480fc918f 0x14c02785d49193 0x932463c8c9118e) (w 0x232e06c88c98436 0x233605480d701f9 0x22e2467c1150f89 0x9ac3e448d18b06)) (q (w 0x2356265852091a7 0x125a46bc5430499 0x51412148d98ae2 0x176e00285da91b7) (w 0xc0246ec0df0201 0x157c23f84810292 0x238616182e691bf 0x126a471c0c90019))) (q (q (w 0xcb429f48e582da 0x16c17e835691cf 0x23a6135826286af 0x23ae2b784510b5d) (w 0x37602780dd0201 0x3f406a87cd04c5 0x87c135823f014a 0x1f362b786950b16)) (q (w 0x35438884810de9 0x8fc0a280a501fa 0x1a5410f826b0f92 0x132c0f886a90f9a) (w 0x67c08047cd910e 0x132c377848101be 0x48444388d50f9a 0xaa435447cd8db2))))) (q (q (q (q (w 0x1f3646a81f10f9a 0x1aa2476c05b0201 0x88c2ad48ef83e2 0x1bf4079858d08f2) (w 0xfec1ff8333066a 0x402478c3c30812 0x22e406f82c11186 0x91c45f88f10d82)) (q (w 0x23ce22584669187 0x22fc37e48c39186 0x230e46185830b0e 0x9406180f10019) (w 0x102411e823f07fe 0x1b042c5821f04d6 0x145a47ac3c30d36 0x23c4204849311ce))) (q (q (w 0x1e0416882d30d12 0x23d42c685830b7e 0x147447788f30786 0x230a478c8eb0f4a) (w 0x1e9447588f10aea 0x235409086d90996 0xaa447747a58f9a 0x1c023d2c8d50f4a)) (q (w 0x230e14587cd8b3e 0x227c46ac59d0e01 0x17bc0fc47a58f4a 0xb740fcc39d0c1e) (w 0x23be13587628bdf 0x1cec27982cd11a1 0x23bc06f869491e3 0x15c0818101014a)))) (q (q (q (w 0x29408145ef8bde 0x5140cf824311df 0x231c34a8481043e 0x7bc35448f58c1e) (w 0x9da47bc8f5073a 0x23e61228243043e 0xd1c15a85ef11ed 0x1e942af812108d6)) (q (w 0x23d615488f48bdf 0x193c22888f10ca5 0xe7402b81030162 0x23d622582a911ea) (w 0x193403780b10215 0x1be1ce860b0bb2 0x7bc08180b10c7d 0xa2c037410b80ae))) (q (q (w 0x17bc47a810b11ee 0xd1c090846b08ce 0x157c3d2847f05fe 0xbf435d406f8e02) (w 0x1be037855f08fe 0x42e2c3833307f5 0x7e616e834703f1 0x10ac2ecc32d06dd)) (q (w 0x102421e83fd0bdf 0x175430048f58d16 0x8fa47bc0170602 0x23d247dc21f04d6) (w 0x29406a88fb01be 0x7e402b81030202 0x11ac233844b0552 0x182c2ff88de83f3)))))) (q (q (q (q (q (w 0x10241ff48df873a 0xd1c46f48f58786 0x3542c188f491fb 0x7bc080869f0d5e) (w 0x7e422888fd00ae 0x112c235806f0f4a 0x1a5a0fcc12108ce 0x237a47ec69b11e2)) (q (w 0x23ec052810300b6 0x23fe154844b11fa 0x237e46f805b11b9 0x23c436048ff91fe) (w 0x23fc03f839710de 0x112c23582a908a2 0xe5c34e407f88ce 0x140c23c439783de))) (q (q (w 0x160c3c0821f0ab6 0x1a24437c3c30b1a 0x23c635e86b10d82 0x1aac343886f0d5d) (w 0x514240486f8d3e 0xb9414588f911ff 0x404052886f0226 0x644478805b0206)) (q (w 0x1144225855f0f4a 0x140c45f86a691e3 0x1aac35785830f02 0xe5c46f88f09203) (w 0x1bc3d281f900fe 0x1be090846b08ce 0xb4417882a510f1 0x3bc006407f84d6)))) (q (q (q (w 0x1c021cbc0f103f3 0x208c1ce406f80de 0x2f62ed80bc9047 0x1be2af859d00dd) (w 0x126a2edc14511f1 0x140c37d48df806e 0x14c05a810291e3 0x24162af84809207)) (q (w 0x1942437c86f0d59 0x23ea483c2a9054e 0xd446f49098552 0x17b62e685ec806b) (w 0x90a46fc5030a6d 0x35c2e5490b8f0e 0x2436154873a81af 0x243e13582a90f91))) (q (q (w 0x244648787110e11 0x105c1be846106dd 0x1a6c154873b11fa 0xbc247ec6990d0e) (w 0x241c122491385a2 0x140c2e0490784d6 0x245e19984a6922b 0x126a48cc50309ae)) (q (w 0x16c1aa491b8ae2 0x23a610f88e8923b 0x3205ec0910179 0x16c081491f8052) (w 0x1be03786ee9243 0x1fba491c4f302cd 0x14c0d347ef809e 0x15c424c49258292))))) (q (q (q (q (w 0x24a60ca824e924f 0x12ba474c58b11d1 0x176a495c5830a06 0x176e08181a7014a) (w 0xb9c080811308cd 0x6442ed492d80b6 0xba42f982968bb7 0x15c1ce86a90c16)) (q (w 0x18fc15a86ac852f 0xa5c2ed828b05d2 0x18341ce42978456 0x13c2e6c0570b9a) (w 0x2c41ea8103077a 0x240c23587f9052e 0x23f214bc55f0f4a 0xb7406a80df0e22))) (q (q (w 0xbf42af847e877b 0xc0641183008be7 0x29418088b311f1 0x44c2ed80fd00ae) (w 0x64417482e70516 0x2402089c9250abe 0x44c356886f0aea 0x11ac03787a508a2)) (q (w 0x44e3fc84670896 0x1bc089892d0d51 0x176e06f824e8227 0x157c02b830108fd) (w 0x51448888fc8603 0x4040d380d501be 0x24943fc84510602 0xc0616e846b08ce)))) (q (q (q (w 0x114406f89110d29 0x69c06a81450b3a 0x44c180805b0202 0x157c03787a508ce) (w 0xf841bb84468227 0x182e28487808603 0x24221dec3bd0201 0xef61de870911de)) (q (w 0x1cea14bc5f3052d 0xa5a3fcc2b309e6 0x1732037c11300de 0x23f41de80dd119a) (w 0x237206ec2dd1206 0x231c307839d00ae 0xa5c22880dc852f 0x17cc23584670b3a))) (q (q (w 0x1bc089855f0f4a 0x1672037c6ef0242 0x131437740dd8aba 0x614254406f80de) (w 0x1bc36c41138a0e 0xa5e2ba88be80df 0xb4403f820910f1 0x1d9c2df407f8b0a)) (q (w 0x10121dec58d0ff2 0xb3443c45cd8786 0x804166886c8f4b 0x140c40548238412) (w 0x21b6281882309ae 0x42e20483c30215 0x21be1f083770635 0x12ba459c5910b55)))))))) (q (q (q (q (q (q (q (w 0x15f447248c78a0e 0x23be0b4826491cb 0x23f610482010389 0x1012480c7f90599) (w 0x12b2488c0d5063e 0xc3a492c4050aaa 0x30c471492d8786 0xd94010835c91c7)) (q (w 0x24c618e835c925f 0x8fa499c0c307c1 0x7a428b48af915e 0x24de4688781126b) (w 0xff249cc41b0b31 0x1eaa49dc33501e2 0x2c432247ab8a12 0x22bc491823c927b))) (q (q (w 0x248e2a3854d0b56 0x40249fc3850a31 0xb0c1264941869e 0xe4194494381be) (w 0x251e0c781b6928b 0x24aa4a4c2150a89 0x24ae271833302fe 0x24624a5c45f07f5)) (q (w 0x136445249198b06 0x25361c48340914b 0x10c44a7c42506dd 0xe1c1fc833e92a3) (w 0x113c23349538092 0x255e04f83ce92ab 0x224045801b00f1 0x22609884668037)))) (q (q (q (w 0xd12045c3a108e9 0x16143f94959870e 0x21cc47e88a892b7 0x208a41bc837053a) (w 0x212a411c5810a06 0x13b429c403d807a 0x198c25f86689097 0xbc4295873a92bb)) (q (w 0x257e3f9850b10e6 0x12c0f284a50315 0x258e1ca846892c3 0x1492200c7690801) (w 0xb3417945258736 0x1c524b3c87f12cb 0x3ac38a4969889e 0x196c25d866492d7))) (q (q (w 0x22de49188b692db 0x17f62e385fd0605 0x122a491c11508cd 0x19a24b7c4ef02c2) (w 0x11dc24549718992 0x21860f4886092e7 0x21024bac90112bd 0x21d60c2851110ea)) (q (w 0xbc24bbc0470315 0x7fc17c49798396 0x21843d641ff8272 0x25ee3b385c10b7e) (w 0x62a4bec0e11099 0xec429c497f83b2 0x20f609e883c9303 0xf624c1c2b10f9d))))) (q (q (q (q (w 0x314460498585fa 0x102c1d884749183 0x1d2e138874a930f 0x262610b85750499) (w 0x186a4c5c4770ab5 0x2bc07e461b851e 0x15124c7c12d131b 0x113c2e44991842e)) (q (w 0x265619784a69327 0x16ea4cbc5810a1e 0x1c2a4ccc5810a06 0x161c48b499b851e) (w 0x267e22e85c0933b 0xa3411849a18a12 0x268e2b082170172 0x5924d2c4cd06a5))) (q (q (w 0x9c412249a7839e 0xc341f049a982b6 0x24c649789309357 0x13e42c682ad0b55) (w 0x250e10b8942935b 0x81a1d3c3a708e9 0xddc1f049af842e 0xfec02483fe9363)) (q (w 0x26d609382e69367 0x24d42df49b78586 0x83c29b49358b76 0x26ee07381009373) (w 0x26f62a385511365 0x2c44dfc11701f9 0x270e16487409383 0x2716161811f05c9)))) (q (q (q (w 0x1d6a4e3c15b0481 0x77c29749c9814a 0x273602b81029397 0x14d2459c4eb1165) (w 0x75427f49cf83b6 0x274e1e389aa93a3 0x250a4eac4770919 0xe142e049d78aea)) (q (w 0x74c27f49d98706 0x27761e489b293b7 0x2122291c1f10a45 0x14da4efc58d056a) (w 0x158c39649e18746 0x1ddc235472d842e 0xc341ae47778206 0x278e19683a309ba))) (q (q (w 0x14da274c19109d1 0xd041fd49e58a12 0x27a609382e493cf 0x12224f5c3c907fd) (w 0x269c24449ed8aaa 0x6e24d3c555091a 0x162c13449ef82fe 0x27ce168825e93e3)) (q (w 0x8c24fac17f04c9 0x25e439d49f7842a 0x27e610f824092f3 0x1272305c45d0c15) (w 0x12ec24b49fb82d2 0x9b40ad89f893fb 0x24bc1bc831c93f3 0xe943d549ff86ba)))))) (q (q (q (q (q (w 0x1c7c12747ab86d2 0x280e0ef85189403 0x28160ad82210479 0x9823a2c1fb0e89) (w 0xeec1f74a078b12 0xe2401f83449413 0xc72505c35d06ce 0x129a1efc02707be)) (q (w 0x16243ca4a0d8b02 0x140c2c084ae8f2b 0x28460148164941f 0x175a509c4770eb9) (w 0xdba50ac3c70186 0x1be250bc3a10752 0x256a50cc4bb0992 0x1c7c126495b8ece))) (q (q (w 0x45c4c6471f8afe 0x10fc216836e9437 0x160c1e4894a943b 0x287e07083ec9297) (w 0x204a510c3bb0ae6 0x216c25e86f90666 0x123a409c4b310fa 0x13545094a2389f6)) (q (w 0x46608c80fc9427 0x210a496c4091259 0x26c07a4a258162 0x5f6130828902fa) (w 0x3f2415c1851055 0x15843924a27823e 0x28a609080fc8e4b 0x90248cc4771231)))) (q (q (q (w 0x3ac1274a2b8ab2 0x10dc27e85aa945b 0x28c608a88bc945f 0x26aa519c1610fcd) (w 0x1fca51ac3c30812 0x28e62818a378b02 0x245a0fac1f50a49 0x54c0da452588ee)) (q (w 0x28ee0ef8718922f 0x101251ec3790631 0x11342d74a3f8aa2 0x290e2c085be9483) (w 0x231a522c4bd0931 0xa6450248c782f6 0x4a40814a0584e2 0x1f44166882e8253))) (q (q (w 0xcfa417c96710fe 0x259e3ae84a90712 0x27824aac12112a9 0x5540de49e18a12) (w 0x29261128260948f 0x20aa525c50b10e5 0xe4c234482b8b12 0x293e0e584fc949b)) (q (w 0x1cd248dc4b51235 0x15d43c9473588ee 0x294e014831894a3 0xf7a4e8c37f13a1) (w 0x103430c43df86ee 0x2236136888c8c33 0x2292493c4b5124d 0x10244f148a58b02))))) (q (q (q (q (w 0x231e26c88c693c7 0xaf239ac4d50e69 0x12d448242bd8b1a 0x204e2658812920b) (w 0x1db23b9c5690ee5 0x131c1ab476d8ada 0xef62c283bc86af 0x1682263c58110d9)) (q (w 0x160c49b453b8a76 0x21d62c4887490db 0x28222bdc57b092d 0x15ac30249378ae6) (w 0x25ee2c2897a9413 0x16ba500c57f1401 0x240694a558aee 0x152425740cf819e))) (q (q (w 0x12dc14b40d38956 0x12be2bb8a408957 0x21d22bbc5631101 0x1314376487585ae) (w 0x54c4874881897a 0x25b6422896c94af 0x294a52cc16d049d 0x121c18d4a5386ee)) (q (w 0x125a014c9b10052 0x39c07f44878642 0x16342c2855a94b7 0x297e21b836e94bb) (w 0xc40b94a61884e 0x2996262866c94c7 0x299e2c183c90809 0x29a6074821b049d)))) (q (q (q (w 0x1b7a500c0e71401 0x1af2228c451089e 0x225e44b86f10986 0x29ae2b985750d19) (w 0x29b608d81250c3d 0x205e2c088170961 0x29be2c1845b0809 0x29c601d803f07f9)) (q (w 0x206e2c383331035 0xcaa52ac45314a9 0x47c0804a738c12 0x5d253bc0e114eb) (w 0x1a4a53cc5d30bd2 0x149253dc691096a 0x1354254452589a6 0x14ba53ec47702fe))) (q (q (w 0xffa53fc4f10756 0x2a061e5858b01de 0x2a0e2d5858f0889 0x1fca542c1470465) (w 0x7c0da4a4b9496 0x2bc3214a878376 0x38407e4a89816e 0xae2546c11f1517)) (q (w 0x1f2215cc1bf0386 0xcf42564a8f84da 0x22140bc87989523 0x1d9c2e24a9384be) (w 0x27d62c489f4952b 0x1c9241ac1691069 0x5a42584a97816e 0x2a6e2c48a7c9533))))))) (q (q (q (q (q (q (w 0x25aa54ec4d10951 0x5b41254a9f8896 0x2a8e2b88aa1842e 0x922092c12508d5) (w 0x402552c16d01be 0x2dc07f4aa7823a 0x9844bb82629553 0x2aae2c085bc92ef)) (q (w 0x1222539c5d514e5 0x1512508c48b1422 0xb1c17143bf877e 0x15e62268578955b) (w 0x29da3bfc11f0efd 0x235c3944aaf80b6 0x47c17348d781ce 0x2ace3b483fe9563))) (q (q (w 0x98255ac0b70ed9 0xb045584ab7843e 0x2aee16387409573 0x2af616080d504d1) (w 0x8f255fc44b1441 0x16c0d34ac18a9a 0x2b0e0258340834f 0x12622f4c5d30bd1)) (q (w 0xee41ea4ac58326 0x1160228340958f 0xc162ea86010609 0x2b2605b82fd0ed9) (w 0x2b2e06d80a901fd 0x5260a482ff0905 0x120e0b783271235 0x7dc02a80510bd9)))) (q (q (q (w 0x7de0f8877e80ab 0x17522f6c575135d 0x15023bfc0db01ca 0x150607380330062) (w 0x8ba48dc0eb12d1 0x85c17187930326 0xfe61fc84b092d3 0xd7a550c2c31541)) (q (w 0x5a43c94acd8726 0x39407f4acf8582 0xe40d24ad1809e 0x2b561958ad38066) (w 0xc9c0d2802f126d 0x8742a2416f82de 0x15cc2b08ad78ba6 0x5bc05480b50776))) (q (q (w 0x192c21d86fa82df 0x17442a24ad98dc6 0x15cc56289048ba3 0x2b6e1dd8ad6958b) (w 0x2b7624081950931 0x2b14115816f1519 0x2b860f886fe95bf 0x1dfc2ea8ad307dd)) (q (w 0x2b8e19583ee95a7 0x2b561dd8ad507dd 0x6942e585e502ed 0x182456a80f901ca) (w 0x2d41dd857315a6 0xbf423f4ad38152 0x2b4e2b08ad315ab 0x175430480e115c5))))) (q (q (q (q (w 0x2a405a83bb0ae6 0x2b8c0278a7695c7 0x2b5e0728ad695c7 0xc8c2ea860f073d) (w 0x2b8c1ab82fd0f76 0x7bc28e80a9016a 0x158456b41ef95a6 0x2b4a1abc3bb0ae6)) (q (w 0x2a3456f81ef15c2 0x5be562816e83df 0x404027805b14e5 0xeec2b9835707de) (w 0x8ac0f7816f026e 0x5be54680a9016a 0x29da0f7c8070cd9 0x5bc33343578066))) (q (q (w 0x29a40ca848082df 0xbfc2a084ab14e6 0x15841eb8a5b05fa 0x6562b983bb0e52) (w 0x2a405a8ad514e5 0x92416f81a485ff 0xbfc3f7816b009e 0x1ca42b081950956)) (q (w 0x5bc33380e70776 0x5be0bb81a282d7 0x5de214843906dd 0x15cc56d8add1595) (w 0x15840a484830456 0x1a540a2890e8293 0xb7e2b086a90902 0xb7e16f88430e01)))) (q (q (q (w 0x13c1f780390345 0x3e40b7404f81ca 0xbfc2e583ef0bca 0x2a405a83bb009e) (w 0x5be0b586a881f3 0x18f421d844f0d1d 0x241c34c41a39212 0x2940a281a30b3a)) (q (w 0x15cc16f80b101f2 0x28840a4816f0ac2 0xa9c3f240f982d6 0x1aa43268545028a) (w 0x65405280b10902 0xeec2b9856101f2 0x1bfa07cc66702d6 0x15841ea41498a3e))) (q (q (w 0x13e0a8804e82d7 0x120a8c5e10baa 0x15842e885df009e 0xeec11580b50152) (w 0x2a9453940058ae6 0x29dc16187ef00b6 0xfbc00286a9023e 0x1c9405a80a901c2)) (q (w 0x162b983bb01f2 0x8ac0a886010605 0x15841dd83d30ae6 0x168c21d8700809f) (w 0x1b9432685f9052a 0x2c402783230ba6 0x2d4054856107de 0xb742b983bb0456)))))) (q (q (q (q (q (w 0x1c940708005089e 0x17f2002c0f91442 0x40a027c015069a 0x1433340f9802a) (w 0x54610c8544800b 0x19fa0b7c5d30439 0x160028725016e 0x14e20cac44f1441)) (q (w 0xbe20d1c4eb09ba 0x1c4434c421d8552 0x61c25642958e12 0xb2c16781c485bf) (w 0x283a191c26305ff 0x11dc506439f89ae 0x9a2241c4d10a06 0x10ec32445a38b0a))) (q (q (w 0x10ec32045d38dc2 0x137424845e18d6a 0xb4413c45f989d6 0x1b9421d864c8c1f) (w 0x1e0413d874e920f 0x12240e6854910f2 0x212427584dd0bf2 0x163c1b745f98b1a)) (q (w 0x283e22886ea8e9f 0x29a62c282d11171 0x2aaa562c6910d4a 0x140c54e4acb8a06) (w 0x16fa54ec58108ee 0x1c0a569c58505a2 0x2b5e34a86ff077a 0x122256dca9d0dfd)))) (q (q (q (w 0x3a44644add89a2 0x1c0c56d86f681d3 0x143c1b748c98dde 0x2b7623b8adc95b7) (w 0xd7256fc1910009 0x4ec3a54ae189b6 0xa941664ae3854e 0x2592572c2f705f2)) (q (w 0x2b940fd82030fa2 0x2b9e27782cc95cb 0xbcc17c82030599 0x55c277849095d3) (w 0xf8c2284aeb89be 0x16143b3887888a3 0x17ec110874495db 0x17ee1548245047e))) (q (q (w 0xbda3a9c9010ea5 0x1d4a577c2cd0e8a 0x164451747538552 0x1d2c3fb8745140a) (w 0x1d1210ec2a9043a 0x1fde17c82f30596 0xa7443987451151 0x88444548a98fee)) (q (w 0x8940be488b8a9a 0x5f62c28a93038a 0x2752002c26d0009 0x2dc33c49d589aa) (w 0x137c2758490945f 0x2bc605b86809527 0xdba579c0b70cf5 0x4ec5724af5885e))))) (q (q (q (q (w 0x138c0dd4ae584e2 0x56c4ea4af7841e 0xa6c1558aee95f3 0x2ba6137829b95d2) (w 0x2bbe0fe82050389 0x196257dc0e1137d 0x2bf6335865714d2 0x1fda547c15b151d)) (q (w 0x2bfe137813b055e 0x5f2580c0b71519 0xb4417881fb0406 0x11a40268acc82fb) (w 0xa543414acd8206 0x14e40ef8786852b 0x13c41d58a7f0b56 0x2bbc28585349607))) (q (q (w 0x16ac1b982a10f0e 0x28e2582c58d09e2 0x14da1cfc39f159e 0x6ca567c3b109c6) (w 0x80c17b4b0783da 0x8142984b0985a2 0x194a585c4d90a06 0x1d8c3294b0d944a)) (q (w 0x27d2587c0a50162 0x155c3ae4b11843e 0x281a3aec4db13ea 0x282c56749f582fe) (w 0x2132589c20d09c6 0xa240e2484d81d6 0x13843a281bc962b 0x14c258bc15b140a)))) (q (q (q (w 0x1a0433d873109be 0x2a405a85d48e63 0x1bcc3b186489633 0x2c763e982429637) (w 0x1624509882914f9 0x1d763b0875c94fb 0xc9c3778a130ded 0xc9e1f78481063e)) (q (w 0x1bda3b0c4530b5d 0x2c7e0b4817f0932 0x1bdc5098ad50ddd 0x199c2b98561090e) (w 0x12641954b2195be 0xcae2f385f702e6 0xcac2e880931519 0x3541f7831f1642))) (q (q (w 0x2c7c42082650d52 0x15cc2b083bb0a8a 0x1c0c2c28adf0cce 0x1a54002821f14aa) (w 0x35419340938cfe 0x2c7c2ef8265029a 0x24c00180010ba2 0x199c2b985610776)) (q (w 0x2954381858515be 0x19fc34a8005043e 0x35458f82648003 0x2b7c33385730e2a) (w 0xbf457c86ee8007 0x199c2b984870dee 0x271a002c2fb15be 0x11fc1eb86ef014a))))))))) (q (q (q (q (q (q (q (q (w 0x90447f85fc8127 0x86c54680a5002e 0x85404980050002 0xeec56f86670a8a) (w 0x1633f85730ac2 0x3b41f780390fe1 0x15cc1dd8001000a 0x1639e85fa8003)) (q (w 0x4354859d0e02 0x2b7c33385610776 0x652a87030cfe 0x5140ad84810ddd) (w 0x90c15a864c8127 0x1c0454680a50162 0x85413886a90f6a 0x24c1dd85730a8a))) (q (q (w 0x2b7c333867f0002 0x3b605b80018ac2 0x1aa457f8afb0c99 0x3b422786e5151a) (w 0x2b7c333859d0e02 0x42a282170d2a 0x3b61dd85610ae6 0x16bc00185850e05)) (q (w 0x85c34a821501da 0x15841dd85730a8a 0x2c0435440038002 0x1a54001826f01db) (w 0x15841dd8545042e 0x456f86670ae6 0x20c40fd88208003 0xbec1b040038fee)))) (q (q (q (w 0xae4e8802a829b 0x9840d981c90ecd 0x2c432943278b0a 0xf5e05886468657) (w 0xc2e1d4830b06bd 0x1f9a243c5e914c5 0x1a457b45d182ae 0x179e28384a88bbf)) (q (w 0x4dc394894108d5 0x143429a45e981ce 0x17de3c385a903fa 0x17ee27584df0915) (w 0xbba3f3c3770631 0x28f424547f78272 0x23fe01c8a729063 0x123424580271479))) (q (q (w 0x15242a682411283 0x8840a981c4938f 0x324e8c23f048a 0xc453c48839106) (w 0xe09d8002947b 0x1e022fbc3a50bed 0x214a531c50f0b02 0x124256fc50b03fa)) (q (w 0x250257bc4ed0612 0x2b0257fc9a910a2 0x142c3984ac182b6 0x166c15182b715de) (w 0xc4424842a38a3a 0xac398c4e102ba 0x1db2015c15d0622 0x1524246476d8032))))) (q (q (q (q (w 0xfbc47f824e9643 0x209c0064b238776 0x2c9e0ec818e964b 0x27ca594c169049d) (w 0xeac29c49f384de 0xe13780029657 0x14e2596c11f0e1d 0x4ec14d4b2f89de)) (q (w 0x29f40f4825e8537 0x8ca598c17f1536 0xc7c5664b33829e 0x27be26d89ee959b) (w 0xe9459ac3ad06dd 0x1e8e16087a2966f 0x83427982ff05e1 0x16340be4b3984de))) (q (q (w 0xbec4ea417d84de 0x2e43294b3b828a 0x2cfe2218af4967b 0x16fc4d6c9ad0599) (w 0x16f41c688b89683 0x4d43df4b438b1a 0x2d160708a288f7f 0xdba5a3c1351399)) (q (w 0x79428b4b49882e 0x26462b689909697 0xb325a6c31d06c1 0x1d7c51c4b4f89e6) (w 0xbcc08a871a8ebf 0x8c4391828b0582 0xbce05b856d042e 0x122a391c1cd02c9)))) (q (q (q (w 0x13ac268848914a6 0x2d3c2984a5388ee 0x2d3e41185031472 0x2d4618881630919) (w 0xc241b783a30a71 0x2d4e244858f11fa 0x21cc32485070ed5 0xabc2598639098a)) (q (w 0x198426286e08a0f 0x216e42d895c8ed7 0x193a4aec87d0cb5 0x6ea5aac6390996) (w 0x153c5a94b578e8a 0x2d4e27588491166 0x1c1a532ca650de9 0x2d225acc66d0996))) (q (q (w 0xdf44d688b91686 0x28da5a4c5810e76 0x12fc3704a378a22 0x14442544b5b8dce) (w 0x21cc47e875696bb 0x1be42758849053a 0x163425988810996 0x1a0426586548eaf)) (q (w 0x1d143e581b496bf 0x11dc502815b0ba2 0x2d4c26286f496c3 0x12cc5a786c10cda) (w 0x1bf43ab866496c7 0x19a452986628eaf 0x1f9c2444b6592da 0x17ec275815d0fcf)))))) (q (q (q (q (q (w 0x132c37c4b6788ee 0x2d4c33146f98cca 0x1e5a5b4c65b0cd2 0x2dae27588490a9e) (w 0x281a5b6c4d7169d 0x87c0bf8a5705fe 0xb3451b4b6f84e2 0x4a251bc873055a)) (q (w 0x13745a94b7180ae 0x295e52b82fe96a7 0x1a420d1c3b10345 0x2dce344869716a6) (w 0x1bc42c089ad1171 0x25f43ab8b630e0e 0x13140c88a210896 0x2dd600084bd0996))) (q (q (w 0x193c32588fd0a0d 0x2bea14ec2af053a 0xa7415782a90f62 0x132c25e8b750002) (w 0x16ca14ec0010322 0x9c417882c10ae6 0x2b3c3714507841a 0x7142e781e90bce)) (q (w 0x17840a985570442 0x2c43a18245047e 0x9c410682f1014a 0x1d6c07c85fc8b67) (w 0x12d43ab40db81b6 0x3e62598b6916c6 0x1a6c3448b6d0d25 0x1bd45a986c08b9f)))) (q (q (q (w 0x1d0e0a787388bc3 0x1a6c3868b491125 0x22445b086fc8eaf 0x1d6a57dc2710966) (w 0x11f6000874708fa 0xeec4c8c9910cfd 0x39406d4b498ae6 0x26a42e940db81fa)) (q (w 0xbca072c0a50162 0x195457e8a6904ea 0x112c14e859b0cda 0xbc2179c97d1442) (w 0x26a610685cf04de 0x2bf6383817d1125 0x2ce43608981141d 0x2bf410685cf02fa))) (q (q (w 0x11ec25a84bf1692 0x288400084b307c6 0x29f22e7c2f312fa 0x224437e82f103f6) (w 0x26a43ab817d04de 0x5f42f087069353 0x29f437a4a0f96e6 0x26a40be82cf0dfa)) (q (w 0x283c28e84b90eae 0x41f185cf1692 0x216a0bec2f312fa 0x3e625f847b01f2) (w 0x1d4c22885b307a9 0x1c1a179c2710776 0x15841dd82f3000a 0x3e413880010966))))) (q (q (q (q (w 0x3e600084b5097e 0x12e44d68a430df1 0x2da4331858d0a3a 0x1782179c4b30cda) (w 0x2bea228c2710ea6 0x114400287070972 0xeec07c82f304e2 0x5f422585610002)) (q (w 0x1614e8a2112fa 0xaa415787b10e49 0x132c37f4005800a 0x1bc425c86ec81f3) (w 0x1a045b3867c82fb 0x2d9454b84b31146 0x133426484c30976 0x141a383d10002))) (q (q (w 0xabe45988fc853b 0xbce138815b15fd 0x1146154844d0a0d 0x1a4422880e50e35) (w 0x1bb43a58b6f022a 0xf445b282f30de2 0x132426682a9068e 0x425d84b30986)) (q (w 0x1bc2072c005053a 0x9c417986f50ea6 0x12cc5b2829d0552 0x426684c90986) (w 0xf44002834701ca 0x396282836e800b 0xa763ad8b3b0e8d 0x1aa2179c0b708f9)))) (q (q (q (w 0x13cc5854005800a 0x7143e58b5c88a3 0xc243c6447d8b02 0x16ce28289948a0f) (w 0x25ca240c4b70901 0x145c3f944b789a2 0x2140ee82128b9f 0x2d0c2e74085811a)) (q (w 0x776288882a811b 0x2860508421079d 0x108611287950512 0x299a2e7c40b1035) (w 0x161c29245e188be 0x1bc61368b108a4b 0x3a23a5c4dd15ed 0x132c45d40e98afe))) (q (q (w 0x1d5e09d8ae88ea7 0x16ca089c5890225 0x161454a45b389ae 0x206e2c389248f1b) (w 0x2c5a451c58b1565 0x9c410e48b384e2 0x1e7e09d879e843b 0xaa45dc26f1611)) (q (w 0x9bc454402b80ce 0x1ede2b687b69153 0x222a46bc57f11ad 0x37c596488b843e) (w 0x15062bf8540924b 0xa8a027c033009d 0x15fc59142a3856a 0x4cc02c810292e7))))))) (q (q (q (q (q (q (w 0x16ac52782f8932b 0x151c2a982689353 0x28861be873a941f 0xd82527c3df06bd) (w 0x254c3c64a67809a 0x144426982690962 0x10840e281dd030a 0x1e363b3858508ee)) (q (w 0x170254ac1e11539 0x14c422281db082e 0x277c27584dd1606 0x163442487870a16) (w 0x277e59e8684882f 0x1922559c0b90c95 0x9ec16c4ae98172 0x922046c2b9011a))) (q (q (w 0x2d4073872911fe 0xdba074c0e90776 0x2c3c34d42b988ae 0x1a5c3b187da85b3) (w 0x2c432547db814a 0x2bde3c389d091ff 0x1257dc6170cb5 0x12d43324afd900e)) (q (w 0x1b8a332c8810cc6 0x2b3257fc661097a 0x2b36226878b026e 0x2c0e25c84bd0cd1) (w 0x16340ee87870f19 0x11dc519821f16b2 0x12cc42d8b030df2 0x1fe43b38a388f1b)))) (q (q (q (w 0x2bec26186629613 0x12f437e46178c2e 0x25c44ae4b0b8cda 0x1334331495d90fa) (w 0x16cc1b746638986 0x2c3e2b083d292e3 0xd661ac83710631 0xec43c3850b0a5d)) (q (w 0x13ac2c684171092 0x2c46213836e882f 0x265c57a87ff16a9 0x12cc4ae84770a0e) (w 0x2d7c58186f910b6 0x219c50647ff8002 0x3e433348678896 0x195c265869681f3))) (q (q (w 0x12b40b487f08caf 0x42598937063e 0x2d643f8c58101d6 0x216c58186f908ee) (w 0x119a58bc657000a 0xeec1f683d501ee 0x266422585610ae6 0x3de00086650b1a)) (q (w 0x3dc3b5860b0571 0x140c4cc858114fe 0x2bec33284b30b1a 0x299207bc0010cc6) (w 0x1400080f7100e 0xae617d8b0e81ef 0x122417d83bb161d 0x3dc331c4eb08ee))))) (q (q (q (q (w 0x1e5a3b5c0010966 0x17f23cbc4eb08ee 0xfb41f48091006e 0x5c17d85f90896) (w 0x2c2c1a383d507a6 0x15cc1dd876b12da 0x3dc23d85610002 0x1dac5208afe8bf3)) (q (w 0x1dae2b985f90002 0x11dc25b81cd1421 0x68c0f68aac839b 0x13ac25981cd12da) (w 0x272c0d141cd8516 0x1e5c3c3896d0762 0x1dac2fc8b6b039a 0x15841dd80f709d6))) (q (q (w 0x3de00080050966 0x201c5ac41cd8ffe 0x3dc0008005039a 0x7343c68b16839b) (w 0x407b83e307a2 0x1d9a07bc005100e 0x11f20e6ca3908a2 0x2662228caef0f4e)) (q (w 0x1c0c2c6850310ce 0x15cc00084b30776 0xd2c00b8a728bf3 0xdc1ea83d30122) (w 0x266422583ed07d2 0xeec2fc854f0e06 0x15842b984930002 0xfa618f8936806f)))) (q (q (q (w 0x17e637a84b50df9 0x1bd633d84b50cf9 0x43b5c4b50ded 0x1b842278a1e8f1b) (w 0xdc2b983bb0f1a 0x1cfe39f86e28f1b 0x425a82f30d25 0x21e42258a1e85e7)) (q (w 0x1dc61d887710ece 0xeec26184b50d72 0x3dc00084b30ae6 0x1dc435b47978b0a) (w 0x16143cb86ed0976 0x3dc25985730776 0x1a423b8c0010bf2 0x1bd43b882f30c0e))) (q (q (w 0x1e340028001006e 0x155c29e8268806f 0xfb418f80d5095a 0xbce22685890f16) (w 0x198a01bcafd006d 0xf4a1f6c0010966 0xfb401b444d8776 0x36e3d880da87db)) (q (w 0xba40f687b30a71 0xa2c31d81310a7b 0x1a1433c873b0546 0x42598005152e) (w 0x3dc01b84eb08f6 0x4bc06d413195fa 0x83c311843b0c76 0x19f425d86730346)))))) (q (q (q (q (q (w 0x11ec1f68131152e 0x3dc0028001006e 0xe3420f836e806f 0x1fe41de8b0512b6) (w 0x36e23c85f914ba 0x1ca4080854114e5 0x2a405a813701ce 0x12d42fe412f8776)) (q (w 0x17a40808033025e 0x2a409b80e70e52 0xf541e980170002 0xbca097c5610776) (w 0x425985730776 0x3f2098c0f702fe 0x177c31681a38266 0x4c437084c30d6a))) (q (q (w 0x9b4002878d0002 0x3dc37880d502fe 0xfa44634131806e 0x35409880a515ee) (w 0x3dc13686f10b12 0x2b343e34131806e 0x103c3ad857905f6 0x1b941dd83d107c6)) (q (w 0xa8e09880050f1a 0xbce26182c501d1 0xa8c25786e10d1e 0x1e3400084930262) (w 0x12d43244131800a 0x4257873e8547 0x2c425a8b1a877b 0x2943b180a511fe)))) (q (q (q (w 0x4c41de878c87db 0x56c15c8a928263 0x3dc09880370776 0x177c0d186368263) (w 0x1bc40bf889501aa 0x9b40028001039a 0x36a0d1c03701ee 0xb640d140db843e)) (q (w 0x91c06d81cd04da 0x36e07b8001006e 0x5fc10f883f140d 0x36c07b803704da) (w 0x36c1f6816a81b7 0x9b400083bb0b36 0x1ae206dc0f7006e 0x1bb20b5c4c3096a))) (q (q (w 0x5ae0b586b70976 0x18420d1c43b0655 0x68c2c68999160a 0x174c179880c8347) (w 0x1423280010876 0x3dc0d184930162 0xdc098872501b6 0xa8e1518ad88347)) (q (w 0x10ec151812b0e35 0x1409884650b36 0x40d180db14f6 0xae6162874081b7) (w 0x11942cd843b0545 0x40d180db0162 0x17dc1b740db8262 0x109c21b854f1092))))) (q (q (q (q (w 0x4c406d815b0bf6 0x2c6a01bc0f7006e 0x36e13687db097e 0x12098c89d02f9) (w 0x91c06d417d951a 0x223c05880a50b36 0x160445c40db816e 0x3a416082c51122)) (q (w 0x36c449896b0896 0xd1c07b800502fa 0xdc0988493112e 0x12fc32740db8002) (w 0x7a453e40e98c92 0xa8e25c86fe8347 0xb1634084b90cf9 0xb6616286070e19))) (q (q (w 0x284c18f80e1126d 0xef606d80f705e7 0xef416280b702f9 0x1a521dec0370002) (w 0x36c1de80f7053a 0x1fc4342429d816e 0x11dc14e866f109a 0xb6400283bd01b6)) (q (w 0x141de80370002 0xa7601b86fe800b 0x113216cc4b90ded 0x36c2b08af905f6) (w 0x25ca1dec0f7000a 0x39c05a82b50fca 0xa7425c88ff0152 0x27e43868a1902b6)))) (q (q (q (w 0x36c002817d014a 0xdc1de800101ee 0x1af425c86b8800b 0x36e21e836e806f) (w 0xb445a140f78856 0xa760c281c482fb 0xef60028a8d0d3d 0xfba1f6c4330d45)) (q (w 0x103e2a1821914e6 0x2d141de8a8d07d9 0x122c2908732877b 0x67c363847709a6) (w 0x8cc0a281470342 0x16c029840f0d62 0x158c56880e101fe 0x15cc2cd86750cba))) (q (q (w 0x1de20cfc0050926 0x123a0d0c47709a6 0x1b821f6c4f70626 0x8cc0a281470342) (w 0x16c029840f0d6a 0x384568849301fe 0x15cc33086790ac6 0x67c2198b45033e)) (q (w 0x76e0ed81c4833f 0x103e0bf858912cd 0x4ac08c8abd05c9 0x190a146c28d13ee) (w 0x2a6a20fc4330876 0x295435741a38346 0x3f408a88a8889b 0x1a540cf83bd01c2)))))))) (q (q (q (q (q (q (q (w 0x1d9c1128268833f 0x15041df8a78877b 0x158c1278a5b0026 0x39c2bf82170e8e) (w 0x306060800c877f 0x10cc33c812d1515 0xefc33a84410c76 0x67c24980050322)) (q (w 0x1d1c49483be895f 0x13de073857f042e 0x1c4c3428a37101d 0x15c3118a8d0ce2) (w 0x3f408a84f70caa 0x124c257827514b6 0x15e0cf80e7048e 0x147a0cfc56b1509))) (q (q (w 0xc4c1b744af8992 0x15061a7851e89ef 0x2bc2b5c4410c99 0x2954381405780ae) (w 0x15fe4a186a28af3 0x1b2a2e9c50f09ed 0x118a02bc00500ae 0x19fa2efc36906d6)) (q (w 0xe141b7405780ae 0x16140be45e986e2 0x13744f689aa82fb 0x14d22fbc4eb061a) (w 0x12d437743838706 0x17ee10b8a588bf3 0x1e042d481c90705 0x17f61c3833e8707)))) (q (q (q (w 0x152e2a5855904c1 0xa22303c8ef124d 0x9c41784105820a 0x54c11e4289841a) (w 0x70416d461184e2 0xb3452542db837e 0xf142ad4623855a 0x195659484ac8c77)) (q (w 0x14242c2838312b5 0x198e22b89988707 0x2b02338c2d3133d 0x19c233cc2a904e2) (w 0x286401b45158a2a 0x19c604a80ca806f 0x244a28dc51b0a69 0x29407f46b784de))) (q (q (w 0x1c6e22e8a628deb 0x192a392c7a90ecd 0x45c0804733825a 0x12040c989268e7f) (w 0x181437744818abe 0x1e2e0c38a068ee3 0x1d623c6c9550dc9 0x1c0a3acc21501aa)) (q (w 0x14c05647978b5e 0x2b63a986fe80a7 0x1ece3818a390ded 0x1634424828b0a79) (w 0xf9c32a453d89d6 0x25242d143e7863e 0xc341b0465582d2 0x29a434a47c789c2))))) (q (q (q (q (w 0x295c14447db8d52 0x132434447e58552 0x12fc37746978d2e 0x1a9c25a86a48fe3) (w 0x1a94261869c8ff3 0x192c25c864e8fff 0x1904264864e901f 0x1a9c25d869c8c9f)) (q (w 0xa36057828c907f 0x213637e84bb0d81 0x219e33e84bb0ce5 0x10f4215838306dd) (w 0x1a921c1c4eb0e76 0xdba44ec6ab097e 0x10cc3c648a9874a 0xd9c01f835c8f1b))) (q (q (w 0xe8c1d5836e918f 0x5e00b835291df 0x24821a9c0e10e7d 0x162455b412b8256) (w 0x248239fc17f04da 0xc5c2474913822e 0x201c360492982c6 0x1c640ef81b6900f)) (q (w 0x343e581c5007a 0xf62a682230442 0x1bfc35d892b0db1 0x199c34a87030dee) (w 0x116c20583fa83bf 0x129c3d381c48f97 0x153c2c985950226 0xb4428188231556)))) (q (q (q (w 0x1aec39a86ee8f4f 0x1bfc07c84c9097e 0x162c25987a71257 0x20742a887ca9287) (w 0x248c17a49498b16 0x23543ed8a370896 0xb7419989490dca 0x250c29081ed05a2)) (q (w 0x1a5436c87030dfe 0x29a446182f49247 0x1b94318845b027a 0xe6616883950732) (w 0x1aea4adc06f0cfd 0x5240f683991246 0x1bdc4a186ff0a42 0xe6634a86d90e06))) (q (q (w 0x19fa3d9c7b311a9 0x94c380861b0f9e 0x1d9c2688a9d0a7a 0xb0409382e50516) (w 0x199c26686ba8f9f 0x24ac28188a70a4a 0x140c3c088d48a4b 0x1c0c22d86f70b16)) (q (w 0x24c13681b4914f 0x17443b388d08127 0x24c33f861b0e02 0x5fc22d847709aa) (w 0x174645380ac8127 0x208c43a87d105e1 0x1bdc168839904d6 0x1b2a491c6950e06)))))) (q (q (q (q (q (w 0x2dc32687010882 0x47c07e8a1b0c36 0x56413681b29257 0x148433381ed02fe) (w 0x229c02686ff015a 0x9124a1c6f70202 0x5fc0ac826d064e 0x1f3c0374327843e)) (q (w 0x174437280ad0f66 0x1c4437886a90cce 0x259e36c87030dee 0x2b43d987cf0ee1) (w 0x1bdc35485d10dca 0x1dc22e8c6d90e06 0x17441cc87a709a2 0x1b6438186f70b16))) (q (q (w 0xe540a445d18d2a 0x16e406947718dfe 0x158436547b39036 0x29406a8a288f9f) (w 0x1c0415987c89037 0x259c442855d02c2 0x25ce10f87031036 0x1aa433381371241)) (q (w 0x2944b9826b04da 0x259c2ae870092e7 0x40405680d51612 0x9ac354813700b6) (w 0x7e24e5c7030dee 0x217c3b3886b0f16 0x27e433389cb0fba 0x1b6438186f712e6)))) (q (q (q (w 0x26fc3264973843e 0x3442f80c5014a 0x87c06a80ef01e2 0x259c40087ce937f) (w 0x1b64381845b0b16 0x199c3a988c88f9f 0x9ac13682570d52 0x1b6437787cf137e)) (q (w 0x1c443a986a88f9f 0x12b40c3800d01de 0x134c37f866716a2 0x1aec19989190e6a) (w 0x162c3e786e512e6 0x1c0c37b86ef08ee 0x24c37247538db2 0x147c290839503da))) (q (q (w 0x23241cc86bb0d52 0x199c0bf88a50e6a 0x1d4c33f85630ba2 0x1bdc37784770a4a) (w 0x24e34a86d90e06 0x1aec199840b15c1 0xe4c21986cb05fa 0x229c30d81490e02)) (q (w 0x147e23f82fb0dee 0x162c1cc84d90f4d 0x157c34a86d90e06 0x147a1ccc6f70126) (w 0x1a438b451f8abe 0xe6c35d86310666 0x1bfc0a48393072a 0x1b9430d8701039a))))) (q (q (q (q (w 0xbec1cc86a90a3e 0x1c0c2e8866708fe 0x24c2af86950db2 0x130c0ef41cd8dee) (w 0x77e04984bf098a 0x13403783270ccd 0x250c08080a50dca 0x3c4006811f01fa)) (q (w 0x259c35480d501de 0x77c0e6867f1246 0x1a54049847b0abe 0x24e37b87030db2) (w 0x1d9a0e6c4bd11b1 0x199c54386ff040a 0x67425984b904c2 0x40424e849702d2))) (q (q (w 0x16fc12d819d8ae2 0x2074354811f01aa 0x26cc00683fb063e 0x1c9c22d8a810b16) (w 0x154c08f819c83bf 0x19c2718a4684b7 0x21844b082030a2e 0xb4442085c112f6)) (q (w 0xc9c12d86a8864f 0x124c19681df0aa6 0x341fd831f01aa 0x116c540858b1366) (w 0x27f435d41df8e4e 0x162c1fd831f03be 0x228a0efc45b0ae2 0x15c418f83f713f6)))) (q (q (q (w 0xcc0b7425b88b6 0x233407e8101016e 0x34007819d0a8a 0x96c42a80d501e2) (w 0x1b2c3548561023e 0x15641dc83c3103a 0x162c54081df0aa2 0x67622d85710d2a)) (q (w 0x121a0efc3f30ed1 0x3f408080b500b6 0x23340ef840501aa 0xc7c1928169023e) (w 0x1a542c584970932 0x19fa0efc4bb0ae2 0x4544c6825b8fa2 0x1d1445d864d0d6e))) (q (q (w 0x6fc06a89770536 0x154c2ca897b04c6 0x77c35482d1103a 0x101c20586cb0d76) (w 0x1a542c5845b033a 0x157446a419d8926 0xfd43ed81df8e02 0xb9c0af8b0684c7)) (q (w 0x1bc16087670cce 0x19fc10f89bf04c2 0x162c24c81691256 0x13407780f1001a) (w 0x48406a85710202 0x98c0ce86e50d2a 0x57e36c87030126 0x1bfc377853d11a9))))))) (q (q (q (q (q (q (w 0x57c25984b9096a 0x67437282630242 0x57e36c87030126 0x87c131c0c910bd) (w 0x157c365867f0dde 0x340af85610ac6 0x1b6434a80ef01e2 0x156c159885082bf)) (q (w 0xf0c10f886b02c2 0x1b2c33f86ef0b1a 0x15842b1855f0e02 0x1c02173c58b0aba) (w 0x19343e487890566 0x21ac354898302c2 0xb9c46a43278e22 0x97c4af8b4a8733))) (q (q (w 0x1aa416887f302fa 0x14f437f439b8e06 0x16aa1f9c4b30972 0xb5c32684f9056e) (w 0x5a412f828d0ece 0xe6c09b83f30932 0xc9c33f83990b1a 0xb9c2b884930b16)) (q (w 0x35c49542b78e06 0x27cc0b986a90bca 0x125c4938b1f0072 0x24140a581470cce) (w 0x35e25a85710d2a 0x19fc0a5c21f0c0d 0x57c15b86ef01ae 0x67437286950b16)))) (q (q (q (w 0x35e36c87030126 0x125c58f831f0801 0x19fc48281470cce 0x15c42c584b50296) (w 0xc7c0b484008297 0x4dc1f984970932 0x52c37783990736 0x15c424987030b16)) (q (w 0x1b2c22088d48297 0x3f450d80b70c9a 0x19fa0afc5630242 0x57e06a815f137e) (w 0x1bc40d888d0ccd 0x1b6407780f1001a 0xcc1a688f680df 0x29c080847f092e))) (q (q (w 0x1bc33f80fd016e 0x57c377855f096a 0x35c0a580d50242 0x1a542b8819d0dca) (w 0x1be04987030db2 0x1bba06bc26f0ccd 0x1bfc1a4847f1092 0x125c2c688ad08d6)) (q (w 0x52e14585710976 0x77c0a588f30fb5 0x21220a5c0930e06 0x181437f86ef0c46) (w 0x112c33f866712c6 0x1aa43ed826b04de 0x57e381858d0d2a 0xb9416088f311a1))))) (q (q (q (q (w 0x162c25d814b02be 0x1a5436c870303be 0x15120a5c06f0126 0x172c1e080b30be2) (w 0x1efc5a380911632 0x29a456b827882bf 0x57c1ce84690896 0x17ac30681730322)) (q (w 0xca430186090bea 0x77c24b84990072 0x24c34a87030ae2 0x1aa20afc14b00de) (w 0x199c377826f0a7a 0x57c25984bd096a 0x1a5438181df0a3a 0x19520afc06f0126))) (q (q (w 0x2c6406a80910782 0x1aa4081810105a2 0x17ac0b980ad0332 0xe419486030c12) (w 0x12e429084970932 0x15c40a5815f0dfe 0xe604986950e06 0x2b2048c46104cd)) (q (w 0x9ac33386a90706 0x1b2c33f86ef04da 0xe42b085630abe 0x77c090869500de) (w 0x2aa436540398e06 0x1aec06a840700b6 0xc7c3e58a6f07f6 0x15442b884bd092e)))) (q (q (q (w 0x9bc40e867f0cce 0x52e22d858b04d6 0x116c2c589eb14bd 0x9b4481866682bf) (w 0x5be34a867f02de 0x186c14689070e01 0x151408f88cd02de 0xc940b48a6f0772)) (q (w 0x12ec24b8499063e 0x102c35d85710ac2 0x2004365814b0d52 0x1b9422d86950b16) (w 0x1e041c4815e82df 0x57e42a845b0b16 0x5ce13681cd0ccd 0x5ce0b9861b0cfd))) (q (q (w 0x215418f815f0e02 0x1b940a586a902de 0xc7c0b9415f8d2a 0xfea0b7c14b0d52) (w 0x16fa0b9c3c3080e 0x5bc12a83fb0aa2 0x66634a858b08b6 0x404136805b0ccd)) (q (w 0x1aec07e80b70cfe 0x5cc36581990816 0x35422d858b02de 0x1a540a586a9023e) (w 0x52c46887008297 0x1b9422d815f04aa 0x1b6434a806f0072 0x1aa201cc0930e06)))))) (q (q (q (q (q (w 0xb1c2d8406f8c36 0x112c2d740938d52 0x10cc365414b8ade 0x10cc45886ca82bf) (w 0x1e7c3268837022a 0x1aec41e863100b2 0x2bc2b586ca82df 0x45c3264199816e)) (q (w 0x16c0cc81030876 0x9ac137867f0cce 0xf520b7c6bb02de 0x24bc05884dd110e) (w 0x3448386cb0772 0xcb4540817307f6 0x11942c5840b1276 0x5bc0494199874a))) (q (q (w 0x1b6401c81990ade 0x35407f40938d2a 0x125c37b8339080a 0x12bc1dc834906a2) (w 0x158426483d907aa 0x1b2c058858b0ade 0x5be23289070866 0x5cc48389c10d95)) (q (w 0x1aec201832d01aa 0x1bfc232858b02de 0x1a5436c80390126 0x5be28288768127) (w 0x77a049c09303bd 0xe40a5809314c2 0x52e47586e48127 0xf5201cc0390126)))) (q (q (q (w 0x12c0c441998efa 0x1b620cec4a9094e 0x1e3435041cd800a 0x24441aa42558d3e) (w 0x9bc3b2428d8202 0x1a840588118856f 0x47c08e86268233 0x18ac02c86b085af)) (q (w 0x24e123809285cb 0xfea173c78d0d95 0xb9c0494325865a 0x3ee02680fa864f) (w 0x24e19380050125 0xc92193c56f0dbd 0x12c2192c4590816 0x196a14ec477053a))) (q (q (w 0x22a194c621103e 0xdbc045c40b08b2 0x15542584349886e 0xfea1a6c58707f6) (w 0x160c3c043518aaa 0xe0e22c83a686ab 0x107a1ccc5830f95 0xe6e21986750e5a)) (q (w 0x10ec1cd87b101f9 0x1a2c55a866e8737 0xa2c21980930736 0xc7424285ab0552) (w 0x3541af836505f6 0x10cc08a89bd14e2 0xdbc04584590806 0x109c2ec800d142e))))) (q (q (q (q (w 0x100a1cdc4370816 0x3ca1cec08b119e 0xce450643a7800e 0xa4c39643c18a1e) (w 0x120c2fe85c087b3 0x40400880fc87e7 0xfd629086fe8023 0xfde2c1845b1171)) (q (w 0x1006241804b1539 0xfea234c5591361 0x27a2243c54d0ab2 0x4350449d8586) (w 0xa1a12ac255095f 0x1e3436242878266 0xa3c171451f800a 0x149622d835485c7))) (q (q (w 0x2a822a6c58d1091 0xd040b9455d8ae2 0x15be1c083408ad7 0x11aa29dc53b07a9) (w 0x251424b45af8242 0x116c40045d18932 0xdb422a856a8bd7 0x14ee2b0853a8ad7)) (q (w 0x2a3a2f8c0d5144d 0x48438745f58516 0x71c42b45fd81aa 0x115622a89b28c07) (w 0x164c2ca84511419 0x266428184d90a9e 0x156c211836e88a3 0x276a303c4770672)))) (q (q (q (w 0x9ac47c848d09a2 0x217c18b81631252 0xc5e23b89f9043e 0x8dc2e1c5c3091d) (w 0x28541e382848c1b 0x18ae2c9863a8c4f 0x210232ac0df0f7d 0x87c1358711008e)) (q (w 0x8fc51d89d08d6f 0x5be19c816e8e5b 0x269a014c02907c1 0x13b42444735861a) (w 0x1cd639a89aa8ea7 0xc8a171c1f105c5 0x2bc3a343238f32 0x1df618f84968ecb))) (q (q (w 0x20623c4c05b0519 0x1c823ccc5870672 0x8944fa479f8582 0x1e9e137817f16ae) (w 0x26e04a809b021d 0xa4e05782930459 0x24ca084c41d0211 0x47c08147bf878e)) (q (w 0x1f3e26681a68f97 0x323edc2a913b5 0x2caa012c025012e 0x137c29c409789ea) (w 0xdb4223480189da 0x7ac03e481986d2 0x7ae0f481c480fb 0x21ba065c0070195)))))))))) (q (q (q (q (q (w 0x74c0f546718ce2 0x7ae13d85390a6e 0xaba40dc3ab1095 0x5ba157c20110e6) (w 0x13b456e416f8b0e 0x252c4ee8340906f 0x1f61c7807c907b 0x1a0633984c90d01)) (q (w 0x19d633b80010ce9 0x19de2418401067d 0xe141c0871d0a7d 0x160c4d68b429097) (w 0x217e2c18b4090af 0x26e2435c45b10d9 0xd52437c3b509c6 0x5ba439c50908c2))) (q (q (w 0x160c3d2416f89a2 0x18419887c690ef 0x32e00580ca8f8f 0x1462443c5931269) (w 0xdec18c488d83d2 0x1654577437b8046 0x76a451c5370b76 0x3ca0edc27b0392)) (q (w 0x116c1fd88550796 0x1d243fd48a58b06 0x34c4a982688e93 0x162426c817f0e32) (w 0xc9e2b983268e33 0xb7a3fdc0af0c89 0x1dd2453c589066e 0xf343bd4775879a)))) (q (q (q (w 0x1d9c44684a88ef7 0x1624210823f04a6 0x95c2eb48ad843e 0x9a22ebc21f047e) (w 0x61441588b183d2 0x21c445648b98b12 0xe2413d836f067e 0x11dc2c4861d04d2)) (q (w 0x15440e0800b043e 0x27c04c83cb078e 0x94c11f48ad879a 0x13fa129c21f04f6) (w 0xde418c88bb92e2 0xa8411b848d0916 0x11dc2c4842110ca 0xf1c2a881c10012))) (q (q (w 0xf361e6809f0796 0xf3412988ad0951 0x94e23b85890132 0x3bc1b78871067d) (w 0x12a413483891052 0xa0c2cb800b0c3a 0x87c129855b0f5a 0x7040e1858908ee)) (q (w 0x122c1bc88ba879b 0x219411d8941091a 0xf342eb80c3012a 0x164413e85970506) (w 0x704129855b050a 0x94e10f84770b12 0xa161b689970b31 0x156c142841b06dd))))) (q (w 0x90c06180991282 0x1234245837903a6 0x6140e281611466 0x94c10f84770b12) (w 0x50b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,1013416031312748701),(2,16979255381),(8,2147663877),(11,3837251568588701106181),(13,515044718053547161499015979150),(18,98417364869254),(20,70427898945374174726889620),(21,76171182104311845520310405),(26,531481937546764295),(27,131956832010345),(28,704566),(30,4706091024656324719862899564380292),(34,1035941177416278159),(39,450399000030494729),(41,22542136090629),(42,33852616394542751668109321),(43,139103724535895),(55,12885925941),(62,16040190086),(63,9408924967160811806901),(66,4868293345967529398097962876371080),(68,53332622712861),(69,1013428127551529120),(70,42374274424412960685377150652775825564),(72,140202699579596),(73,16980385975),(75,8892375591354986004653),(77,6936696433976968110220),(80,117661972979867),(86,16106659881),(94,25389360799404313821626372),(96,959353042293014660),(101,98966516703367),(103,116560313417877),(105,1071984270166769830),(107,106115288719400),(109,139102852391118),(110,125),(114,1085498917339742412),(116,1080989265364328476),(118,105558955434037),(123,16980287694),(124,16107503721),(125,75318694166548),(130,619035913110468662295442718866),(132,12483518610),(133,1040453574143418569),(137,8892375605650314944687),(140,7896071201960847712278),(146,6510215185),(148,15944260919304),(149,328798509677649940),(151,436896998315532343),(152,131956832239721),(164,16106979408),(165,1835135),(166,8560226109437932273733),(168,531488533207490579),(175,16980385876),(181,126459139653737),(183,1085494519158989007),(185,9076811516241478590662),(187,15101182109),(190,1148557007093506231),(202,6510272597),(204,522464290046124052),(206,609138438975003871658447847592),(207,454892702778335252),(208,1040457422299799716),(209,76775645023141754001875113),(211,468414496642506788),(230,16980295765),(237,12819341489),(238,9408884439714383716527),(239,252),(245,8892375593003582464176),(247,1144006670167842856),(250,508963939007602705),(251,69826572197929),(252,968374535333134468),(255,7121289991448763277457),(259,64875347238962),(270,9335065917328211648672),(275,9224480046622218576019),(278,32988905898004),(282,139104060145843),(292,34088551759894),(296,531454996156563478),(297,70126220964837677233250451),(298,1139528366354661440),(301,106115557081140),(302,105014636109975),(303,855785096552431766),(305,8449568153646822473861),(307,1148540514956067020),(322,70126220964835478075662483),(323,35738154770449),(324,8892199942722308972713),(326,4990022472863264538348701790502920),(329,68723033800733),(330,76169447754543311553478708),(331,57181517307945),(333,9408852893623251181725),(334,609138438938101360918879723692),(337,16106987623),(343,1139543212245393585),(347,7121298996998146695318),(348,8523358263),(349,1135012671898681500),(350,77078282130749907755303060),(351,972895731307806868),(354,1080990366486569012),(358,140200686117036),(363,12886081569),(364,15435964521),(365,139650796011693),(367,74357498236005667501957255),(369,4612194960923569856553),(370,954873081829687305),(371,16979255380),(377,8523427186985136742485),(383,106115691372716),(384,623989487689483388551901184148),(386,3689727155044968611844),(389,68010047270111171421732997),(391,7969952822025367494789),(395,5111739217637233197269572685824133),(401,74356059178275094559817878),(402,9076811512392852299977),(403,17047404663),(404,109962438246409),(405,1144000075715485717),(420,9335065931074388959392),(422,71939609662750368669941926),(424,9076820523440800456902),(425,5838708744),(426,1148557009174118615),(427,47833521070087),(428,954878033323925636),(445,116561655931021),(449,8302007728900203085969),(459,118209782145156),(460,9408852905719624179910),(461,76472860093842898354847876),(462,1013428127551528980),(463,5172640919437358293401494295601205),(467,100065692762245),(478,77078097640790622163222678),(479,3763527634444456624148),(480,9408884439714182652111),(491,1008892084881104917),(492,68723168157725),(495,15302434965),(499,40878466961410817091843827611260608562),(500,109407246131222),(501,6510272582),(502,9335083949870810767524),(504,46733271162933),(505,5172611207969721205673515999019142),(506,16106979376),(507,1148557008301646014),(508,609138438938087863865838977175),(510,999917878962077846),(512,1148550411634647175),(513,1013428127551529110),(519,574474002033391393988452622470),(523,631425893486010170043717460149),(527,139103321096220),(550,139650862342208),(552,1148550411634589865),(554,74357239927539943622721671),(564,972894631259168916),(574,77077581330138582339649705),(576,56631627227177),(577,1148550411634647238),(579,999917878962077875),(590,53330676514871),(597,56631627276329),(599,963875880353570880),(603,1085497268072390820),(611,9408924972109419585729),(628,1049465172316979241),(635,1031444175731146949),(643,9335097462319832735945),(650,1148541613930717359),(653,628946386445504106124769886382),(655,139103254085719),(657,508963937866752041),(658,1148557009174143191),(669,68725181480980),(670,631425893486010170035998826528),(671,9408812373322977894598),(672,508963937397039113),(677,950363987329343654),(678,1148557009375502524),(686,463906499438485545),(690,8389435452),(691,68725181521949),(693,609136020865056176127402901638),(695,1035942826683719814),(699,32989040254996),(700,2080855),(701,57181517570118),(703,8265006101027963199541),(721,9408695262138332397718),(727,794704),(729,9076883578784056991945),(736,140203706269886),(737,621515119063244967929095422108),(739,213856219611140),(740,6510329885),(741,216055242866692),(742,9076798001594171441302),(743,1040455223679312073),(744,12027808617996174934088),(745,77077839584557265688633541),(746,224851335888900),(748,981902929958609095),(749,64874877435942),(751,123160269340877),(752,1148538315932745878),(753,3186983),(755,74357830281905344559308966),(756,131406270963909),(757,9408947486809692741782),(758,4161200181),(759,9335020892328597987527),(760,10133970964),(761,57181383336009),(762,1031424932129873981),(763,76473450452711899523522708),(764,15301681255),(765,4353895502397200211990),(766,83019638153269),(767,3219781),(769,1031448572636569773),(770,522474738158051369),(771,4990044760015396988735327860834459),(773,9408979023553701355727),(774,5091451855366102777275151107399836),(775,9408699766837807055016),(776,7121289988699581685929),(777,1134992872366907445),(779,125357748715625),(780,8892362091552025682056),(781,8389140533),(782,8560329705973257527462),(784,92368641007625),(785,9408979023553701093565),(787,74357276793990548076806291),(789,9408947487359716991154),(797,9224480046622621474994),(807,1080973872201539612),(810,53330005270545),(811,1080963977402196022),(817,9408965510005369086171),(818,126459139391593),(824,4624924244112600568747583270477956),(826,963886880570277940),(827,77077913371533560258347208),(828,9335165016312028504233),(832,1080973873812152372),(843,1080973873946370102),(859,1148524020133961863),(888,1040432131384615062),(890,9999400968),(892,1080990365681262694),(901,35738154885149),(902,1080990366620786742),(903,46732801212438),(904,1148524020133961878),(905,8523538487),(906,51682885672982),(907,69823140833611887920095368),(908,596759038545220537671904321705),(909,1148557008704381135),(910,140203706269907),(911,423386197889835030),(912,531458844581601302),(913,851279296895164548),(914,77077913403060406514606263),(915,9408852906269715611798),(916,47834259308599),(917,47834460635191),(918,4706091013171640122998312695808148),(919,1035932930072174726),(920,1062975419631083653),(921,1035913683048079393),(922,4706086069875033720009534223843460),(923,74357498236005668642955430),(924,46732935602212),(925,140204713017532),(926,81921401593938),(927,1040435979809628329),(928,1040446),(929,88255274563518880117227524),(930,106115355779241),(931,30240126828564),(932,30240126795781),(933,1085493418036633764),(934,105007722922016),(935,139105066926284),(936,959370087072440467),(937,8892375604550803497156),(938,968384434159108228),(939,9408852893623184072861),(940,9408695262688422813719),(941,47834460618772),(942,69822882502625414171771012),(943,9408979020804653899959),(944,8523792471),(945,9334881264245931221140),(946,30240126828573),(947,140200551833772),(948,950360688727212182),(949,15435898981),(950,3136216737647807332357),(951,8523301086745796616327),(952,131948375449673),(953,8389042205),(954,1108009767845380243),(955,70125667436419618410070036),(956,8560320698775009566884),(957,9076816018189959184531),(958,109409326661735),(959,224855966539780),(960,1148557009711120606),(961,76171182117838041390874820),(962,623994324093810174514053849224),(963,139100905971886),(964,4990022472863264538348701790576672),(965,8523251547150365376647),(966,16980287575),(967,9335097462319832735908),(968,9335160511064274591891),(969,531458844581601318),(970,9224412492627606724791),(971,17046618206),(972,8523409190731657134287),(973,9335160511064878760114),(974,46734747541533),(975,860252403705225238),(976,8412616123095850721344),(977,869291495843684413),(978,9408947495606255362220),(979,70126220802709739915255944),(980,1085498367650955437),(981,77078319244940828349309135),(982,140204578291884),(983,10133700616),(984,98966516178965),(985,631419546256445733528854118550),(986,1024085),(987,46732801245204),(988,76171219038349435975631020),(989,454903699237011497),(990,12684599412),(991,972894630655205523),(992,9076816018191838306482),(993,68725181521973),(994,10133700628),(995,69218862422775455957721223),(996,846777897297813668),(997,4362240008),(998,16912384060),(999,40135395975204),(1000,106115557138606),(1001,103915996954781),(1002,7084401004151520624668),(1003,4280027468455894876180),(1004,900805693085909013),(1005,8855504620655411175605),(1006,828761849185280148),(1007,46732801359908),(1008,46732935602208),(1009,71333560125763489279221905),(1010,9335137974922383892649),(1011,71335183677961896250114180),(1012,887272903971323924),(1013,105563586043937),(1014,108309680660562),(1015,30239321489415),(1016,15301746793),(1017,1148557009711120574),(1018,8560320698775009263749),(1019,58337681405931764137042065),(1020,1035953271506542656),(1021,963856087936049173),(1022,454903698095939622),(1023,1026930679089012800),(1024,8892362082205639770281),(1025,7084252354570109820981),(1026,68723839205405),(1027,1144024262353944641),(1028,68725181423645),(1029,1085498367650930864),(1030,819740899793092629),(1031,1080990364875956252),(1032,8892402627798036652237),(1033,9076879066384309231657),(1034,14362534021),(1035,77077544414117043620905126),(1036,138553499181212),(1037,8892375604549394178224),(1038,9408965501208202059959),(1039,109960826789897),(1040,106115557081245),(1041,1148550411634352305),(1042,8412562077158187901096),(1043,9076694401758298259591),(1044,1144046262788087982),(1045,8781695141208258961583),(1046,91817140617319),(1047,9408924951217289207968),(1048,574473397570472579475550011524),(1049,8892344072205848141984),(1050,9076870067985173766183),(1051,1085494519158907076),(1052,8523251547150365376687),(1053,1024060),(1054,5172623584951930333818784113606856),(1055,1035937878343753792),(1056,9408708773487305965734),(1057,68725315903508),(1058,126457259827241),(1059,819750800968704151),(1060,1139548160853319868),(1061,9408839395470833492175),(1062,1144040762612105321),(1063,9408911461310067622054),(1064,1022420481855627428),(1065,8892402626148500578480),(1066,9408852906269715513494),(1067,9408979014206107541697),(1068,62127306309649),(1069,131956697530473),(1070,869299744128032949),(1071,77078356178959722744570049),(1072,9076874545743393079471),(1073,9076626847213997645974),(1074,8523251547150365401238),(1075,1035937877538447412),(1076,9076816013242291151026),(1077,77078356133924276428005582),(1078,77078356133924276226678990),(1079,1085498365570261137),(1081,1148557009375387855),(1082,9408879915221015519407),(1083,9408924967162288283820),(1084,9408947495606255337644),(1085,9298059818841827450941),(1086,131954817966121),(1087,8892199939423304261792),(1088,126459138875433),(1089,69217792390001096586739844),(1090,9408668240540568223894),(1091,77078097879507244292989134),(1092,9408924974859943280809),(1093,9408979010356273127603),(1094,1144046262788145343),(1095,1080989266974941236),(1096,1144046262049292393),(1097,1080989267109158966),(1098,1144039663100477545),(1099,131956697792617),(1100,1026930678417924150),(1101,1135039062794535017),(1102,1080989267780247616),(1103,16913301621),(1104,900819985864597567),(1105,631423777865852867690364534953),(1106,77077323008161509486805126),(1107,8560329705973458854023),(1108,1085491219885859020),(1109,98414210039863),(1111,846777897163571333),(1112,74357756274223527499186326),(1113,8449514115399096279176),(1114,131957302001829),(1115,76473671809121789301661864),(1116,70126220964835477874401430),(1118,3691249684),(1119,531481937547026473),(1120,99516339626118),(1121,16912982132),(1122,508942496047636512),(1123,8560262142083443753095),(1124,747666814893080676),(1125,64875347238931),(1128,1148557008100319422),(1129,869298094457921700),(1130,2064500),(1131,47833453936695),(1133,846776247694557221),(1134,3691249672),(1135,9408924972660920287408),(1136,35737819283488),(1137,117110136283270),(1138,468430990793433129),(1139,9408812373322977894601),(1140,7932969250889076744342),(1141,1040481),(1142,40134926139414),(1143,132505782591689),(1144,9408974517205159870566),(1145,14966071328),(1146,9076798001594171465878),(1149,869298094457921684),(1150,132504104681649),(1151,1035913683047981077),(1152,9408979020801700782261),(1154,6913040420),(1155,16979329052),(1156,1139516820879220884),(1157,9334867750697800335508),(1158,1148557009039663285),(1159,1139516820879220900),(1160,9076798001593969074199),(1161,40134926114836),(1162,1148550411634589886),(1163,70124486754715918436475046),(1164,9408924972111030313161),(1165,53332153114679),(1166,468418346611163177),(1167,108312969494662),(1168,40134926139412),(1170,46733606707253),(1172,8707894651364685815941),(1174,968391031363379333),(1175,8560262142083443769477),(1176,574473094970082798742581878982),(1178,77078245480486929828659406),(1179,47834460635158),(1180,139654890217658),(1182,963856087936311317),(1183,1144046262788169902),(1184,70126147164364328548991125),(1187,4706088535477877643381044008779910),(1188,77077323003650213278130359),(1190,1076486768202145926),(1191,123709354000588),(1192,15101239502),(1194,794711),(1195,981902380739747991),(1196,1035950524204638342),(1197,1026874047126208553),(1198,131954818482281),(1202,9408708775686396280992),(1204,292188910518474554870438731817),(1205,51682885673015),(1206,126457260343401),(1207,8892375604550803300525),(1208,74357830277398995616235721),(1210,77078356160951919358443701),(1212,77078355922233101225754797),(1213,9408839377876499710124),(1214,8523538517),(1215,1035925232349929606),(1216,8892393620598513279152),(1218,55531042054164),(1219,8892344075504382976160),(1220,34088551882774),(1221,9224480049372071608498),(1222,29139205857302),(1223,53329870954518),(1224,810712809817653303),(1225,6510272541),(1226,40136536653841),(1227,9408884439714182586569),(1228,1148555360108077278),(1229,562985691240636445),(1230,8781695141208057897161),(1231,1148548761964372158),(1232,1148550411231813822),(1233,382841706145816605),(1234,328801260268757000),(1235,70126147096801536703266948),(1236,5132068672287477118411905649016992),(1237,8449581680390569533588),(1239,64875347238965),(1240,972894631594926228),(1241,9076798002144061571207),(1242,53330676531248),(1243,53330676473904),(1245,47832447057928),(1246,1130525566757953671),(1249,1040439),(1250,4362567735),(1251,611612505554079163135789801636),(1252,81919455436868),(1254,22542136016913),(1255,8892402629995650343087),(1257,8449581680389965119635),(1258,1040457421158686884),(1259,4362526773),(1260,140201759989950),(1261,1135039063399170237),(1262,9076798003793396162695),(1263,9371756723147742289941),(1264,9408924972659309617328),(1265,8892362086054467592393),(1266,9408924972659376775344),(1267,4990042282019735149658621567631494),(1269,9076798003793396162710),(1271,69822882502625414171885704),(1272,7932955736241568268438),(1278,64878098849862),(1279,586853704731496090487578239174),(1280,51682885427238),(1281,1144046262788145329),(1282,1031430430090764457),(1283,8523251547150365376678),(1284,57181383073833),(1285,591805464962424588981524570308),(1286,9408911461862038323398),(1287,1130507972356915350),(1289,1040457421293019305),(1290,959366236768223379),(1291,123709689569481),(1293,3557007382),(1294,14295875741),(1296,140204712763580),(1297,8449626711987856973988),(1298,68725315903517),(1300,6509740052),(1301,950360688592978068),(1302,531472588476923942),(1303,1008905279020638229),(1304,10804977684),(1305,9335097462319832539309),(1306,1031442526463664276),(1307,1148557008704118973),(1308,1148557009375518910),(1310,3763315956463528124420),(1311,9261373532570748764310),(1313,1148555359436914878),(1314,64878098587686),(1316,9076653871010986516646),(1318,114905475432480),(1319,68916741648332942184980616),(1320,34088551882790),(1321,9335137995816192082120),(1322,1040471),(1325,47832446959624),(1326,9408979012556504359090),(1327,139103322194126),(1328,16980385998),(1331,8560226109437932765193),(1332,1148557008100139191),(1333,14362787959),(1334,85771571437601),(1335,9408852905719624155286),(1336,999917878961578119),(1337,3763460089243790000132),(1338,4362256392),(1339,5839003656),(1341,1035953270835454006),(1343,9335137999664684048585),(1345,76473265962750964663812252),(1348,116558701961237),(1351,1031427681043259561),(1352,74357498236005668642668679),(1354,9408924972111030116527),(1355,5839167541),(1356,9076870067985174806567),(1357,1071983720276615337),(1358,1148550411634647206),(1359,122601385664567),(1361,463904850171043881),(1362,56629010030633),(1363,1476534280),(1364,46732801130504),(1367,47833655287849),(1368,4362584112),(1369,8486204891529061244949),(1372,12818325552),(1373,1040449),(1375,14965989461),(1377,1035941177416278183),(1378,77078356079876674463203382),(1379,116006262054932),(1380,454910296508039221),(1381,1148555360108077246),(1383,8892402623947866505385),(1385,1148555358832697527),(1386,522474738158313545),(1389,1148549312122929356),(1390,1085497268072390852),(1391,77077913362524161107681449),(1393,8892344059559182409885),(1394,9408852893623049855133),(1395,9408924975409565016255),(1396,8412417914134711410709),(1397,1085493417432424617),(1398,1148550411030290604),(1400,1080962874132307989),(1401,1026919677798555669),(1402,139102047010973),(1404,1040457421158785193),(1408,47834460594229),(1409,131952670482535),(1414,9371648620263943888981),(1416,139103322095820),(1417,40047658884367738124248332023035863209),(1418,75564874335436931207626906),(1420,224855832305670),(1422,6678523091085048389780),(1424,1112516666678870180),(1426,74356280539203979342659716),(1427,1035927981732978822),(1431,8892375604549595300013),(1432,628946084029577244935070228630),(1433,722992045481018437799791198212),(1434,1085491219885859022),(1435,132506252427473),(1439,16980230301),(1441,1148557009710866622),(1446,4706083592785844875715963922743428),(1447,9408979020804318355649),(1448,8560320698774204096645),(1449,9335137994714801250492),(1450,1080956280015495196),(1451,70124818818631641123307656),(1452,1144046258022760553),(1453,1080989269927731296),(1455,1080962877890568244),(1464,22541934690321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc24584ef1119 0x9942ad81c50476 0x25404c88b904d2 0x18741c48253043e) (w 0x162423b82850952 0x122c0e98242879b 0x141c3a7442182c2 0x27c19f855b1272)) (q (w 0x7140ee88b901de 0x12a41c483cd0842 0x2c12982850c3a 0x27e10f84770b12) (w 0x90c0e283cf10d1 0xcfc4a084ef06da 0x1c0b18b510916 0x146427587e684a7))) (q (q (w 0x12a4024833b1172 0x162445381870c3a 0x27c0068477043e 0x250445c890a850b) (w 0xa140b18b51102a 0x1b02142c21f08ee 0x1b7a19dc66d099a 0xa840e243cd9576)) (q (w 0xc54210824309fe 0x94c246848b1282 0x61c006816316a2 0x162425484a71056) (w 0x94e04f821f08ee 0x1d9c05087871629 0xa1452e858d0a22 0x94c10f84771466)))) (q (q (q (w 0x2504453800c8143 0x584210848d004e 0xa1604f821f08ee 0xa0c2ad8419079d) (w 0x61c30e804904d2 0x27c10f84770b12 0xa140e2809f001a 0x156c20c836e8b2f)) (q (w 0x90c27f827d0a0a 0x12342458941062a 0x7142cb816316a2 0x94c10f84770b12) (w 0xcfa050c2850142 0x1874024800d16a2 0x2840c285131172 0x94c04f821f08ee))) (q (q (w 0x13dc3a9836e8143 0x9a4141855b078a 0x87c252833f0092 0x11dc089896f038a) (w 0x44e28285890142 0x61c129c1630019 0x165e3fa800c8833 0x12b420cc1870832)) (q (w 0x28423b809f0226 0x58c2cb41138b12 0x10642544597801a 0x1624050809f08ee) (w 0x10841ed848c8833 0x16dc3b3855b02c2 0x12445c82691052 0x11dc2cb81870c3a))))) (q (q (q (q (w 0x1624050809f043e 0x2d4400640a18832 0x10640508113114e 0x165a050c09f08ee) (w 0x2692089c477013e 0xcf416f43db80b6 0x141427f42df8b12 0x90c245836f0542)) (q (w 0x34013891f062a 0x94c246441988ee 0xa140e287c10832 0x162425684a7030a) (w 0xb7c089809f043e 0x13fa20cc4770142 0x156c0c285e70b4e 0xdbc3e083c9038a))) (q (q (w 0x122c4a083150486 0xa140068163091a 0x44c04f821f0b12 0xce4199847705be) (w 0x1e6a04fc0a10832 0x276c24740a18792 0x196c462869c8227 0xe2142c1010c42)) (q (w 0xc5612382df87c6 0x9ac41380f504c9 0x191220cc21f0b12 0x16643b180050232) (w 0x87c3ee82ff0ece 0x9c2e141198506 0x340b180c5115e 0x156c08c80950832)))) (q (q (q (w 0xcfc06a836d12ae 0x11dc503882704ca 0x27c25184d3043e 0x1912013c3150b12) (w 0x197c35086b30256 0x466000893d0002 0x44a07ac04901e9 0x1aca089c237056a)) (q (w 0x7c4000865f034e 0x12cc000865f0d42 0x1832095c4d509a6 0x4ac0a282430226) (w 0x3d400480950632 0xda41b689570ab6 0x87c23b8049067e 0x162404f84d109a6))) (q (q (w 0x1b2c013826b062a 0x44e02d87ca81eb 0x197c35082658d66 0x9c13580a50002) (w 0x134c26a83150d96 0x1b7a19fc09f0966 0x432f86a103ee 0xcfc12182b10ece)) (q (w 0x135426984b30232 0x1b2c013826b062a 0x27c25180f504d2 0x4aa07ac21f0b12) (w 0x9c13580f5028a 0x9e18a809f0d96 0x9c36680010db5 0x27c26884b3062a)))))) (q (q (q (q (q (w 0x13545578668804f 0x27c26984d10d7a 0x1d4442e8a0681eb 0x46610f826b0832) (w 0x46436d80f50d55 0x27c26884a3004e 0x13540f8866681eb 0x21207ac0f5013e)) (q (w 0x3d41fa41f780f2 0x1aa404f84d10966 0x9c04f84a30232 0x106c1be836e81eb) (w 0x10fc08341199252 0x189c303833f8846 0x46400680ef142a 0xcf419c83c30ab6))) (q (q (w 0x11dc2c4802701ea 0x11040834027843e 0xcfc1b784610b32 0x285431384050846) (w 0xf0c2ad802701de 0x3be2c48477043e 0x90c2d2837d13b5 0x223207ac1631252)) (q (w 0x12c44f8838d0b6a 0x16240788187080a 0x3d606480f48233 0x46407a80ef0019) (w 0x11dc2c483c30ab6 0x9c04f84d1043e 0x584159824281df 0xa740c288b081eb)))) (q (q (q (w 0x9c10f8589038a 0x1aac14386328233 0xac408342878cd2 0x108c08c81610486) (w 0x30c10f8a150c4e 0x41e23b8589044e 0xa1a19fc6210201 0xa72142c2d7050a)) (q (w 0xa643e8828790c2 0x162413588fb0fba 0x7121c6c027043e 0x1f7420cc27d050e) (w 0x30c013821f0ea2 0x108623b8589044e 0xdba211c27d1271 0x197a1f6c58f07da))) (q (q (w 0x113435041ef83de 0x144c1f684228883 0x95c25881c5102e 0x89c13e8107004e) (w 0x108411b84770b12 0x20c2398142844f 0xac40e481d1010e 0x1f4004806d044e)) (q (w 0x162421082570962 0xa14005802708ee 0x41c06a80c3071a 0x27c26984d109aa) (w 0x10d423781f680fb 0xa420984710862 0xa1403e824302c2 0xf1c07784d1043e))))) (q (q (q (q (w 0x1354083806d01aa 0x2404f84d30016 0x40203ec0c3071a 0x1e404282d70652) (w 0x11c4218843508de 0x90c0b080290826 0x134410f807d0516 0x1b406a83c701de)) (q (w 0x134c00584d5020e 0x30c1c68009013e 0x1e62ca881680db 0x58412183530fa9) (w 0x3bc350821f037e 0x1964269869d00b6 0x1e203ec09f09aa 0x165403e829d0942))) (q (q (w 0x9c04f84770b12 0x156c07786a1089a 0x1f62c48477043e 0x20e2cc836d0a31) (w 0x12c404185930ba5 0x1834494800d030e 0x58412182b103a6 0x11dc2c481bf0382)) (q (w 0x9c04f84d1043e 0x201c359408380da 0x21402d81ee810b 0x134c08c80d514ea) (w 0x27c03e80ef09aa 0xb5c19f887a810b 0x11c421a801b050a 0xe3c01480d50826)))) (q (q (q (w 0x24fc121826906d2 0x9f414182130a32 0x12c403c80850386 0x27c26884d509a6) (w 0x87c2ad80ef004e 0x6e03e858908ee 0xa7413e82530485 0x20c00d84a1030e)) (q (w 0x156c0368027013e 0x6e2c48477043e 0xa740e2851301b5 0x6c2c7859101ea) (w 0x11dc10f855b004e 0x106411f401b8b12 0x16242ad801b0fba 0x6e013821f08ee))) (q (q (w 0x1c0c55d8a550d41 0x162414e81c50a22 0x1af2014c0ef004e 0x1e636d8669155e) (w 0x29dc070854107dd 0x2b432d865f0ae6 0x135426984b300f2 0xee4077809f09a2)) (q (w 0x5dc31f401b8036 0x40409081170d46 0x196434e80e100b6 0x1354269801b0d42) (w 0x6e1b480ef013e 0x6a03cc1611445 0x8e4082401b871a 0x14642ca876704c2))))))) (q (q (q (q (q (q (w 0x61c10f85890386 0x21c16b80fc80fb 0x8ec247837506fe 0xec020886104d6) (w 0x4640e28a0301aa 0x61c258807d102e 0x29406480c7001a 0x134410f85890036)) (q (w 0xda40368027013e 0x11dc189807906d6 0x1f440b088d28037 0x18ec1b7404185fe) (w 0x1d04357850f0b6e 0x18ac446407d8582 0x10d4329408386de 0x1c241ca88050dd6))) (q (q (w 0x1b043c6852303e2 0x21636f866d0e0e 0x143c06dc3270b62 0x7a4020807d0106) (w 0x1354259821f0582 0x61c258801b09a2 0x3bc01384770b12 0x36a03ec09f09a6)) (q (w 0x13442598085058e 0x27c26980ef09aa 0x98413580ef0882 0x16240c3821f00fa) (w 0x143c315836e80fb 0x9c0c384b100fa 0x162423b821f0036 0x13e4150802880fb)))) (q (q (q (w 0x24a418b838d0486 0x1f400680c902c6 0x1b410f84770036 0x1e2c43080408037) (w 0x61c258821f04d6 0xa601384770b12 0x162443288630081 0xa94143404184d6)) (q (w 0x3445782990fa2 0xe340148041012a 0x9c10f858904d6 0x10605281128053) (w 0x1b604f84d10dfd 0x46203ec05b14e9 0x20e121829f0562 0x16544f884a10b79))) (q (q (w 0x87c2c481190ece 0x401c4085813e 0x27c259824701b7 0x134c03e86b081df) (w 0x27c26a801b0cba 0x514041407d81aa 0x1f440281a70c86 0x197435886cf03e2)) (q (w 0x134c259821f01de 0x27c26a806d0036 0x20e148853a80fb 0x340c38ab904d1) (w 0x201432080bf018a 0x87c2c480410d7e 0xee43f4404183e2 0x16dc1b7855b00f2))))) (q (q (q (q (w 0x19b42f080850a1e 0x12c413482c10e82 0x20c31c88c1030e 0x19ac2b080010cbe) (w 0x11dc2c480410cba 0x9c26984b3043e 0x27c26a806d0036 0x2942f8807d014a)) (q (w 0xa4354402780fa 0xad446d4027804e 0x1acc32281f10f9e 0x29400280b10db6) (w 0x1ac455786c28083 0x1974002865e80db 0x14020826480fb 0x1f412a821f00da))) (q (q (w 0x6c0148027062a 0x135425984d309a2 0x10c4209401b813e 0x134c1b780f10822) (w 0x61c23b8589095a 0x119c0578646804f 0x10fc33f85630466 0x85413c82f5022a)) (q (w 0x16d42dc855b04be 0x104c1e184050896 0x12c425684d30862 0x123c0a281870b12) (w 0xa6509801b08ee 0x8bc30988030d59 0x16dc13440418ac6 0x48c316406d8ab6)))) (q (q (q (w 0x594301802880fb 0x6c27b848f0e46 0x9c23b8a1306de 0x29bc20a4029801a) (w 0xb4413485590822 0x9e43b48a6e8107 0x1a82042c411082a 0x1b6c32f86dd05c6)) (q (w 0xa40418084813f 0x134c509801b004e 0x61c23b8589095a 0x9e1b7837d001a) (w 0xa627d84f70911 0x7740ab83bd0389 0x20e2c484d513aa 0xcf419b84310821))) (q (q (w 0x104c006802706de 0x340138337067a 0x1a7c17186ce804f 0x27a042c65d0d9a) (w 0x257433a80850002 0x1b0c09586da810b 0x12242478057028a 0xb043b384fb010a)) (q (w 0x61c00d847704be 0x9e40248337067a 0x341b783770036 0x21628885bc80af) (w 0xddc244849f0b79 0x2140e284fb08ee 0xb445078269044a 0xdbc0c3858900ae)))))) (q (q (q (q (q (w 0x32a02bc00d0092 0x2c92042c469087e 0x15c04282690c1e 0xdbc0c3801b0b12) (w 0x9e0068049004e 0x11f202bc4f70105 0xde4112848b02ae 0x11dc2c4808300da)) (q (w 0x15c1e78a9b09aa 0x61c19e8049004e 0x32a013c00d06de 0x1261e283e1085a) (w 0x4a202bc13d0705 0x1254124406d815e 0x17aa041c0e711ae 0x5d412740858b06))) (q (q (w 0x10c0f18188813f 0x129c06983910b12 0x2be58186f88087 0x1842062c2cf056d) (w 0x15c44fe40ef854a 0x3d61e4845481e3 0x212a082c4dd1035 0x76c0f5410788c2)) (q (w 0x46626e84168227 0xfca094c5711489 0x164553412b8802 0x23604682ba8287) (w 0x1bea0bac3e507cd 0x1bca0c3c6bf0976 0x245a0d3c6fb096a 0x1cfc16582ff0e8a)))) (q (q (q (w 0xec446f41c382fe 0x1a2425d86928393 0x19ac265870483a3 0x24fc0a6875a83bb) (w 0xf4405280cd0536 0x3403080010966 0x34c0fd82990e5a 0xcdc0c0876f16ae)) (q (w 0x3403088b30262 0x33613880010966 0xb04074813b05dd 0x1444d8249144a) (w 0x9140d480e70002 0x224c0b4817b0fa2 0x12cc13881310386 0x2c41ea414d8002))) (q (q (w 0x22420d4cae501d2 0x70c44981a90e26 0xeec2b088830262 0x2c13880010966) (w 0x289407441a9819a 0x3a600080051136 0x3140bd8a5b0e19 0x1d140e2804d036a)) (q (w 0x56c50288b301de 0x29404a80bf01d2 0x12cc06682230352 0x53205fc2710002) (w 0x6e445980e91182 0x2fc003815900ce 0x2fe00084b304e2 0x124c1df80031125))))) (q (q (q (q (w 0x2940c88131111e 0x1dfc1f48360818b 0xc0c3c286010752 0x1400780670e62) (w 0xbec1a380010966 0x13c49b400f88f6 0x384027c75b01fe 0x1d6c00780d1011e)) (q (w 0x33c062847b014a 0x3e00080bf07a2 0x15cc047c9910d29 0x2fc007826f0776) (w 0x15cc05f808e801f 0x2dc34140c58776 0x3404e8a06819b 0x2cc40bf81a3114e))) (q (q (w 0x2dc16240d188ee 0x12fc579802b01a2 0x12cc3d88af10eae 0x54402740e984de) (w 0x15841dd857301c2 0x3be00082c508f6 0x229c006809d1081 0x11dc3ae817f01a2)) (q (w 0x3a425980ef04de 0x1405f800f018a 0x210c44d409d8002 0x3c06280e9013a) (w 0x2760008005017e 0x27bc3d3815505fd 0x274033802b0262 0x12cc00280c504de)))) (q (q (q (w 0xefa007c00f0002 0x85c1278747032e 0x39c0008573016e 0x400780f88057) (w 0x1aac2658658801f 0x8fc052804e813b 0x5d43e982150436 0x2d6450685810a22)) (q (w 0x25ac39482b9063e 0x6c13b865701ce 0x28945aa861b16be 0x140ee84b30776) (w 0x216c057847708f6 0x13e0078001013a 0x3b204ec0050e01 0x1bc444940af801e))) (q (q (w 0x2fe09880d501ce 0x4cc38b83b30c61 0xbec07f80fd009a 0xc7c098889d0eb6) (w 0x2bc44780bf126e 0x3160078001009e 0x2d4054835714e5 0x124c05f8937018a)) (q (w 0x444e8131111e 0x2bc007804f068e 0x90c17d89c8801f 0xa2c10a86f713aa) (w 0x1f342a284b902b6 0x2bc00786ff0cfe 0x140008573009e 0x90a007c3bb0ac2)))))))) (q (q (q (q (q (q (q (w 0x143ad80a51186 0x2b7c3e9404f8ac2 0x13a057c6510e12 0x2d44007896f007a) (w 0xbec00084b308ee 0x1a5201ec15b15f2 0xc0a027c67f0e72 0x2dc027875b0032)) (q (w 0x133c30a85ff0cfe 0x11ec007851d0322 0xf424983470002 0x824597401985e6) (w 0x13e1848836807b 0x1a6a05fc4530f2d 0xcbc4cb8043153e 0x425980e506de))) (q (q (w 0x6423b800f0762 0x7640ce401994aa 0x194a021c5330952 0x62062c6850f3a) (w 0xf5200cc00f009e 0x140c29740d193be 0xdbc276843901a2 0x6400d85890b66)) (q (w 0x425983bb0ac2 0x295423b800f0762 0x3462c986628033 0x3c52a80190e06) (w 0x10a419583d48033 0x3964be83bb0ac2 0x1bdc00082c30105 0x2894214864c8107)))) (q (q (q (w 0x8844b781c481d3 0x2bc0ad82430aae 0xf5405280b1019a 0x1bec25e866b15be) (w 0xeec2b0800501d2 0x16b400c80010966 0x1bf2057c0e5001e 0x2922066c573017e)) (q (w 0x186c34340e58ece 0xd8418f872b0cde 0x4259820d035a 0x3a63a5815b0612) (w 0x2bc38189e106dd 0x3c00084b3020a 0x4cc3a685c081db 0xdbc312850908ba))) (q (q (w 0x6438186a90106 0x83c074800f015e 0xec407681ed041a 0x2954333809d001e) (w 0x3a625e86f68107 0x20e00c80010106 0xf6576803d0d4d 0x1424076c74b06dd)) (q (w 0x19f457687a902c2 0x1bf455f803d0c36 0x3c1d880010966 0x20c04e80af0032) (w 0x14240e380ec8033 0xec427787a91302 0x1a1201ec4b315da 0x4cc30d82e90bea))))) (q (q (q (q (w 0x7b410686370d5e 0x2740078acf10de 0x2a3c3e98b0c81db 0x312077c61b0d0a) (w 0x3bc3578a050006 0x31604e83bb038a 0x7f4286810506dd 0x13bc102898081df)) (q (w 0x31407780ec81f3 0x3c259866d01f2 0x6425e8083015e 0x2afc01e40198002) (w 0x20c057800f0032 0x662b987610002 0x12cc00287ab0199 0xf600780190002))) (q (q (w 0x1994106837d0a71 0xec400084b30032 0x23fc1ea4083801e 0xf4041836f0852) (w 0x69a01ec3bb0ac2 0x400c8005144a 0xfc43d1824c8107 0x29ec33d80e7042e)) (q (w 0x192409d800315c6 0x83401e84b50106 0x4332800f0ae6 0xbec53340038032) (w 0x4259875b01fe 0x29ca01ec937063e 0x47c08080330bf2 0x24dc01e80b50152)))) (q (q (q (w 0x1fe400783b1068e 0x38400080190006 0x6641188de8007 0x153c3d681d90951) (w 0x2afc4cc40338b02 0x12cc28188df0066 0xc00783b10002 0x1ea201eca550e06)) (q (w 0xc01e85790a06 0x4259800f0762 0x34459b87a88007 0x16fa007c4b30a06) (w 0x6f40c7872f04b2 0x842c98457036e 0xeb418c800706de 0x2bac0ab8539074a))) (q (q (w 0x25b40b5820509de 0x3e25981bf001e 0xa2c1478a8f10cd 0x1a9c317812305d2) (w 0x20040f6820d041e 0x5ac37d836f075a 0x4ac30b403d92da 0x19ca041c5030e32)) (q (w 0xba4145828f151e 0x83c34e86290246 0xeb440081ed041a 0xf425d86bf06de) (w 0x115c041896d02d6 0xf8c576876708ba 0x4001800f000a 0x25ac0e8403d87a2)))))) (q (q (q (q (q (w 0x2262041c0030002 0x1174041867712d6 0x400183e30896 0x2a543d64083807a) (w 0x11444cc85c10c2e 0x10a402040a98a06 0x219a020c217000a 0x2be0a2815b0e72)) (q (w 0xc642c985bb1642 0x12cc1d283ad06de 0x2a40e8816b12da 0xc0078083007a) (w 0x31600383d10002 0x152418c80af0919 0x31429788a309da 0x5ac4b684b3000e))) (q (q (w 0x20c01e80a903a2 0xf440008003001e 0x79c107807a815f 0x1ee1d283910a6e) (w 0x5140ad804110cd 0xdbc0e8816b12da 0x1232020c0010006 0x16ec2a480410fda)) (q (w 0x204403d836f0b26 0x170416680af0686 0x12cc1dd856107c6 0x20c054816b12da) (w 0xc01e83d1001e 0x12ec325407b8002 0x43ce80af8c82 0x1cf412140c58776)))) (q (q (q (w 0x158421480c510ce 0x2a4284836f0776 0x71413f827b0106 0xf44007807b0a16) (w 0xb3402080010006 0x2a403d8509007a 0xc1e8800f0106 0x2e405740418002)) (q (w 0x56c43384290e8e 0x7440b5896d028a 0x1ec284836f007a 0x20c1e8800f0152) (w 0x251a062c0010006 0xc64010852b000e 0x15240628b210916 0xf4259804110f2))) (q (q (w 0x20c054816b12da 0xc00083d1001e 0x1d1a020c07b0a16 0x5140ad88670172) (w 0x10e41bb80af0922 0x5ac0e8804109da 0xf404180a912da 0x425983d1001e)) (q (w 0x1c013400f8006 0x11dc509840f0016 0x1c12013c36b06d2 0x1a0201ec6bf0992) (w 0x1a5c2498af90056 0x257444b8037004e 0xc00783e30966 0x2be2013c3770002))))) (q (q (q (q (w 0x257440486810fda 0x1e0a015c037112e 0x11dc20780070632 0x1a5c18f872a8083) (w 0x225c01b80270082 0xf4400284b312ba 0x4001800f07c6 0x56c4608b1c80f7)) (q (w 0x257410a82170d02 0x6040bd8a2d112e 0x1a5c03d84ad02d2 0x9c015864f0082) (w 0xdc23b8581007a 0xf8c007895d112e 0x158400283d10ae6 0xc00084b30776))) (q (q (w 0x2be40ad8830801f 0xbcc34a402788ee 0xf60c883be8057 0x172c2f280eb013d) (w 0x85c01e80bb0156 0xb424985730056 0x1d84342402b8322 0xf442b980270056)) (q (w 0xc00780010966 0x295419d4027800e 0x3c0018001004e 0xae3b08894804f) (w 0xc0008573004e 0x3c0154027801e 0xae2b980030002 0xc00780bf0d81)))) (q (q (q (w 0x103c34a402d8ae6 0x11dc25983e30cce 0xf4a01ec001099a 0xeec01e87290696) (w 0xc01580270002 0x2132013c02d0ac2 0xc00780270ec2 0x1b1a001c5730002)) (q (w 0x9e36a800f800a 0xae13582ff04c1 0xb626983110919 0x161c23b84d30e6d) (w 0x160c22d89b2807b 0x56c1ac80428083 0x11dc2c384a702c6 0x10e2688add096e))) (q (q (w 0x1b5c002878d0d91 0x20e28887ac80f7 0x24ba054c54f1531 0xcc41b240ab942e) (w 0x3161568978817f 0x3360ea837f0a01 0x1de2070c32107d5 0x39e2aa89a7003e)) (q (w 0x1eca076c4cd1239 0x1eb43ca40ef8666 0x12942e240f9838a 0x21cc07b4123880a) (w 0x83426c88de8257 0x5361a8899c8267 0x1120a8c36d110d 0x209447e40458716))))))) (q (q (q (q (q (q (w 0x56610682a9055e 0xe942e081db0a69 0x10dc1b7845d0a12 0x16342758849084e) (w 0x5d651c86d682c7 0x661d884d70031 0x19fa0cbc3b11625 0x48446e419d8552)) (q (w 0x25ba0d1c6bf00b6 0x16fa0d4c47709a2 0x5320e1c5810b26 0x5362c383330816) (w 0x712007c78d001d 0xaf433f41c784fa 0xaa40ac82f883ab 0x77622f815083b3))) (q (q (w 0xed417a8ae70a71 0x7840c741e78422 0x7be06f8a2883d7 0x7de2c1845f13d5) (w 0x912108c33106b9 0x84e154873b116a 0x2bb210dc26b0cfd 0xdf4280422588b6)) (q (w 0x11640b98448844f 0x8be1b4836d065a 0x77a11bc209012d 0x91c01c42398126) (w 0x23f427a851a84a7 0xda416582ff059e 0x1b5c00186c884ab 0x101c419895084af)))) (q (q (q (w 0x426084810e84b3 0x25fa087c2390295 0x52e17882891046 0x21c2ef806503f1) (w 0x14d426e80cd0a02 0x1960a083b50a6e 0x1f44176850b03c6 0x21040a582a7054a)) (q (w 0x20bc03f87110d6e 0x87c13586eb05a2 0x1fc0328710819b 0xa94153826b105e) (w 0x78c0c1829911fa 0x19638187d103ca 0xac2c589930dbd 0xa9403288410ca6))) (q (q (w 0x33410f826b054e 0x1adc0a5884080cb 0x43c032870305a2 0x9ac35d82390dfe) (w 0x952032c67f043e 0xb441d5809709ae 0xd7c02f800c80ff 0xf740a08b25076a)) (q (w 0x13cc03f8a830ea2 0x4341ef88b702ce 0x5644578b5305e2 0xaa4487890903b2) (w 0x9ac10f80650fca 0x1aec11c86ff0cfe 0x1961da814080bf 0x14d203fc51f0da5))))) (q (q (q (q (w 0x3c36a40cd949a 0x43e3bd836e801f 0x1eb42c9802906dd 0x52e22b81c28053) (w 0x56632180050c89 0x3120c1c2cf1071 0x37c0a140c585a2 0x34c2f483648387)) (q (w 0x130456a41d986c6 0x796287899e83c7 0x76601d804703b1 0x1e020fcc0df14e9) (w 0x1f8212ac50f08c2 0x37c50d42658242 0x9be172810084d7 0x1122087c229021d))) (q (q (w 0x9e60a8893506d2 0x2fe1b78a17017d 0x19fa0a8c58302a1 0xe243c0427b854e) (w 0x9f62c184610a7e 0x26ba13fc79f0b7d 0x22bc33f42838582 0xbdc1538274850b)) (q (w 0x135c0e4428785ea 0x29c450b8a4e8393 0x19fa07ac0f5066a 0x273c2de40c7818e) (w 0x117c41e42898a16 0x88c33f429986da 0xa6e17387008447 0x15ea14ec71b14c1)))) (q (q (q (w 0x40a14fc3210976 0x8ec0dd42a18026 0x254393423b836e 0xac433f40958132) (w 0x54e0a9867e8133 0x19fa11ec23d0cfd 0x8fc33f42418482 0xa96152867e847f)) (q (w 0x19fa121c2430cfd 0x30c33f4245848a 0x326064867e8187 0x19fa138c2710cfd) (w 0x87c33f426d84da 0x886110867e843f 0x19fa0adc15b0cfd 0x8ac13a416182c2))) (q (q (w 0x9ce115827284eb 0x19fa0b2c22b02c9 0x1f2433f42a78566 0xab63e9867e8553) (w 0x19fa157c87f0cfd 0x1e1c33f42b18fba 0xad6428867e8567 0x19fa15bc8e90cfd)) (q (w 0xc3c33f42b991a6 0xaf6471867e8577 0x19fa162c9750cfd 0x240433f42c7905e) (w 0xb3e11589a68597 0x33a171c92d0cfd 0x8ac51740cf8456 0xb9e445867e85cb)))))) (q (q (q (q (q (w 0x19fa174c22b0f61 0x87433f42ed951e 0xbbe4e3867e843b 0x232179cb510cfd) (w 0x19e433f408d8456 0x46608c867e8607 0x19fa187c7db0cfd 0x1d4433f43118f7e)) (q (w 0xc861158670862f 0x23a03cc0790cfd 0x25bc33f408f8456 0x1261158048864f) (w 0x19fa065c22b0195 0x6c33f426384c6 0xae015867e8037 0x39a021c0430cfd))) (q (q (w 0x28ac33f40e78456 0xcc6486867e8653 0x19fa115c22b0e69 0x84c33f41a98352) (w 0x8ee11d867e8427 0x5600a80130fad 0x8b2016c4770059 0x216205dc0bb0eda)) (q (w 0xdc424841f383e6 0xaca19ac4ed0a72 0x121442b873b011a 0x29c405f835f063a) (w 0x109c22d88a5000e 0x21ac1c483a106d2 0x7a42c1840b0876 0x156a046c3f70a4a)))) (q (q (q (w 0x145a05fc5950442 0x173c0a841e990c2 0x116c23a8987142e 0xcee2c185cc82a3) (w 0x136c1a6825d0b89 0x15441fe89970a1e 0xccc2c383fb0aaa 0xf0c20488e684bb)) (q (w 0xd0e4e18038867f 0xdbc19f83e30e06 0x16ea1a5c4250862 0xd362c1859308be) (w 0x6621a8c00901e5 0x137424441998ada 0x1242184c30909da 0xbc21a9c4e102b6))) (q (q (w 0x23bc1b342018402 0x76c298435789ba 0x164c1b743598fe6 0xdae1b9844686cf) (w 0x187a1b6ca6d08d5 0x1b431a4125824a 0x191c036862c86e3 0x1343b9837080db)) (q (w 0xdbc215806d024a 0xdcc1d883b50746 0xd8c1ae804d0726 0x18f2036c4dd061a) (w 0x1d1c34c81258ee6 0x294012898b0b12 0x111c1e2841b1356 0xd140d0804f028a))))) (q (q (q (q (w 0x1b41f1878d1032 0x1d1c34c402588ca 0x4d40f3861e86bb 0x23ac3298777022a) (w 0x186c41d863f0516 0x137418680f70ca2 0x4d651a80a513c6 0x1dda07bc9e301ed)) (q (w 0x29409a812d825a 0x4d626e830d146a 0x4d43fd812d0c89 0x9626e830d004a) (w 0xa4a096c43300fd 0x20641a281a1028a 0x4b403686e90c8e 0xb5c081412d804a))) (q (q (w 0x6b41c48536826b 0x7c0e7816506de 0xc342a48b210912 0x10c421283b109ba) (w 0x74035401f8c32 0x11d4073813d1356 0x13741868959032e 0x25c20b2c6190762)) (q (w 0x1a409a419788ee 0x20429b4135809a 0x29409a806b08ea 0x282c4ac800d13a6) (w 0x59418684dd0762 0x1094218801f032e 0x7e036812d0c32 0x19c00e80e71355)))) (q (q (q (w 0x186400f801d861a 0x1ba200fc4dd025a 0xd2c32380f70ee6 0x111a00fc025003e) (w 0x155403083090c32 0x1244d585f70456 0xc3400f80070196 0xe8c3e3401f89ba)) (q (w 0xf1c1b782cf001a 0x842012c4dd061a 0x26aa024c36f0746 0x10b402480250182) (w 0xc3426e801f087e 0x9400e8356804b 0x1374186801f085a 0x124179800c803b))) (q (q (w 0x10fc4d5842d0aaa 0x7418884dd018e 0xc44006401f861a 0x231a012c30d003a) (w 0xaea024c0490756 0x92036c2f30aaa 0x74036830d0092 0x2dc4330402589ba)) (q (w 0xe4c1b686470c5a 0x26ac0528425003e 0x1b400688c7076a 0xc3400e831109ba) (w 0x8ea024c025078a 0x12c02483530a5a 0x1b400688c7007e 0x941e289ab0622))))))))) (q (q (q (q (q (q (q (q (w 0xfe18684dd003a 0x40c08e8a6d0c59 0xed40528425003e 0x1341e289ab118e) (w 0x94006803f06c6 0x7418884dd00da 0x1034372401d861a 0xc241b7401f803a)) (q (w 0x156a012c54f0b26 0x102436c403f8446 0x7600f8955003a 0xada00fc78d0db1) (w 0x30c0064049872e 0x2622025ca3505c6 0x2e40cc406d8582 0x109c1ce8a5e8103))) (q (q (w 0x22f449086888183 0x24c33380c1022e 0x23421b8ada8183 0xd22065c34b0a4a) (w 0xcac07e40e7884e 0x37c07381150276 0x3de1a580e78da2 0x109c07b887314bd)) (q (w 0x3dc06580e681ef 0x32e123834b084e 0x1b62073ca890aed 0x166c06581cd0536) (w 0x154423683fa8197 0xbc207bc5ab0a8e 0x6c40d784fd05b6 0x2c1af806b09c6)))) (q (q (q (w 0x16a402b839b063a 0x2c441d0832d13fe 0xe9a096c34b0816 0x3ec1b240098012) (w 0x3ee18184e11512 0x1ac1af848506c9 0x2c1e5832501f6 0x4ec004839b025a)) (q (w 0x22c02b80d5022a 0x2c4419683a10806 0x32c2d68247086e 0x672035c40b0696) (w 0x22c07b828b01ce 0x10ec205834b065a 0x1b62035ca6100d6 0x1ae03580cb0e26))) (q (q (w 0x2dc45e8117120d 0x1bba045c46502be 0x107a065c6bb0be6 0x199c02d8101022e) (w 0x4f413740e78d62 0x22c073821d022a 0x39e21980df00d6 0x3fc08e80b10c3d)) (q (w 0xe041fe80d50202 0x207c46e40f7903e 0x199c07b8475022a 0x116421d80e700d6) (w 0x10dc213836f00ae 0x37c0a1861e81ef 0x45445e87d90162 0xdbc02b80f7043a))))) (q (q (q (q (w 0x22c213843b086e 0x87202bc06b01ce 0x15e02b808b08e2 0x15c32680b10181) (w 0x39c0e680e70876 0x130c56a86c280af 0x1414d406b8abe 0x166c00f802700d6)) (q (w 0x9e26b814c803f 0x171a035c2ed0ccd 0x27a045c0d901c6 0x22c1288aa90062) (w 0x15d43a185dd0bc6 0x27e19983988063 0x1a32018c2170061 0xf32049c0570126))) (q (q (w 0x24e04986a102c6 0x199a060c2c50425 0x9ec12240e3837a 0x3de0ce8a2081cf) (w 0x8fa07dc15b0ccd 0x132c000412d8aa6 0x50e25c8000826b 0x14da0a6c1b90ccd)) (q (w 0x140c33b88230702 0x14d20adc4d10906 0x153c4cc415f86e6 0x58e1b784610782) (w 0x222409984d906ea 0x4ce281834d1046 0x153c20288470961 0x266438e82d305a2)))) (q (q (q (w 0x140c2308339122a 0x70c31641658b02 0x13d43478535075e 0x24543d2819785a2) (w 0x131c35a88230b02 0xd34099816506de 0xa1c32341998a06 0x37c0808115022e)) (q (w 0x45e333868f00b6 0x86c178818304b5 0x68627a815e8307 0x3e40c283f90b45) (w 0x153c2a885530342 0x208c2c085bd022e 0x5941b784c70d6a 0x664281834d0266))) (q (q (w 0x45c0cb82cc822f 0x5941b784c70d6a 0x208c2818133069a 0x26640548248822f) (w 0x1c7c46b844b063e 0x3ac16085810a06 0xb4434781170da6 0x56c4cb80248153)) (q (w 0x16f42a7811709a2 0x3ae28185810152 0x202c46f89d906dd 0x2a42de85931046) (w 0x60a099c5030b02 0x5a4500868f0ffa 0x112c4118387109e 0x2a42de8553122a)))))) (q (q (q (q (q (w 0x1ad437085030b02 0x45c369813309ae 0x245423180eb0cce 0x160405485bd0b26) (w 0x4cc26c81170a06 0x3ae1b9852e8153 0x75a08bc43d0bdd 0x26c08441338412)) (q (w 0x1ce0e0809900e6 0x3203ec12700f9 0x138c3334099821e 0x4262c181dc8137) (w 0xa62087c58104a9 0x118412e415b8b06 0x546205815082cb 0x4620c1c2d30401))) (q (q (w 0xd2c2b54119803a 0x65e2c6885e830b 0x2382015c21f0055 0x15f424d4199823e) (w 0x48e2c081228343 0x78a07ac40b01e9 0x2d400a41ad8ad2 0xac40e3812c802b)) (q (w 0x80c33340b58aa6 0x6e61028666835f 0x199a0aac1550ccd 0x7ec333415382a6) (w 0x71e1058666837b 0x199a0e6c20d0ccd 0x135433341dd89be 0x79e270866683c7)))) (q (q (q (w 0x199a0fdc4d90ccd 0x9c4333420189b6 0x81610786668407 0x199a0fec1fd0ccd) (w 0x1a433341ab8356 0x18e031866680d3 0x199a02ec05d0ccd 0x9b4333406180c2)) (q (w 0x6c60d886668417 0x199a0bcc1790ccd 0x604333417b82f6 0x5fe0bf86668303) (w 0x199a0abc1570ccd 0x19c333415d82ba 0x6d60da866680cf 0x199a0d9c1b30ccd))) (q (q (w 0x6dc33341bb8376 0x6360c8818c836f 0x62a0c4c1910311 0x6440b3418b8322) (w 0x8360c8827682cf 0x9d2107c19109cd 0x5fc25641918322 0x7860f081888423)) (q (w 0x8ca108c5890421 0x4e05980ff0026 0x7ea03ec07d0205 0x153c25384b10312) (w 0xbc2059c9990a06 0x7f40e240ff8406 0x35c42041898372 0xc4c24841fd82fe))))) (q (q (q (q (w 0x20c2df421389da 0x31c07340838b82 0x39e06a8988818f 0x1b8210ec5650dc1) (w 0x132c26286e70906 0xcdc0c080d28457 0x11dc0ae87f481a7 0xb44024423383c6)) (q (w 0x8ee16485b08093 0x5360718b270299 0x3920dec1bd0389 0x76c0da40e58b0a) (w 0x288413341db84c2 0x28dc0878197047f 0x150c1eb83d48493 0x1a3c2ba8207085e))) (q (q (w 0x117c4688ad30582 0xdba103c07f0b1a 0x8fc53442519442 0x8fe03f8a37021e) (w 0x4e417a8a09038d 0x286c31682c10c8e 0x28dc06f81c30e42 0x15d403f82490dc2)) (q (w 0x8f209cc23f0d1e 0x73c14b82031156 0x5f416082cd0d1e 0x3dc0ce836f1686) (w 0x15c403f85830662 0x5f62c1862280ff 0x39419180470315 0x60c0e688fd0412)))) (q (q (q (w 0xaa072c2d105e2 0xae152825b02f2 0x288415983730511 0xd32124c58d09e2) (w 0x924159836f0a16 0x1a7a12ac8730b06 0xa2c21580818102 0x5f44398b3f0c7e)) (q (w 0x20212ec54d04aa 0xa2c12e836f087a 0x5f44398b3f0c7e 0x56a040c54d04aa) (w 0x1df42f04255882a 0x15c43f580b10f8a 0x2cfc31f842b0d3e 0xa04416826884bb))) (q (q (w 0x22f43e280a30d0e 0x8141148a6d019e 0xf2c2c185390312 0x2e43528571096a) (w 0x1a72102c69f0c7e 0x2e4102809b130a 0x13c412483730d3e 0x12d412e836f087a)) (q (w 0x18fc04086a50b06 0x3aa102c873167e 0x7ec1a6836f09e2 0x21cc10286a70a06) (w 0x2e43db4205801a 0x97435340b9828e 0x21cc2c6845f1332 0x51e04086a5098a))))))) (q (q (q (q (q (q (w 0x1a7c05c84430c7d 0x51c1b7843d0492 0x21cc2c186a5040a 0x35c07241478102) (w 0x8160be8a2081cb 0xa5c345425d828e 0x35408a870f0d92 0x33c0c880a305f2)) (q (w 0x1782051c2091102 0x18f2067c1f706b6 0x7de1748747131a 0x7dc32187650d15) (w 0x4cc0a280cf01aa 0x14e41da807714da 0x8d412a80a30136 0x13cc217842b083a))) (q (q (w 0x21dc56982cb0412 0xdbc22f88d11332 0xf2c0a3817d04ba 0x204439858d001a) (w 0x28e132869e80ef 0x117c1b7843d040a 0x5540db414790e6 0x19c04d8877039a)) (q (w 0x24140a2814c82ab 0x55435286a704e6 0xff2033c09b00ce 0x5361a0833b082a) (w 0x1b2437680b7033d 0x23d40338a5102da 0x234416081eb029a 0x2044398583028e)))) (q (q (q (w 0x7ec0754067842e 0x110c278863f0172 0x10f428186a50d3e 0x57a05cc5830492) (w 0xdbc27880b91046 0x2e64398503069a 0x2612075c5ed0d15 0x1d5424b86b91566)) (q (w 0x93406a85e1063e 0x22f20a3c2170aea 0x51c25a8ab30e66 0x2e4003800b0072) (w 0x10bc46882cb0582 0x46c45e40b988be 0x2e45628ae90c92 0xb042c68ad301d6))) (q (q (w 0x10ac21788d10596 0x54c16640b988be 0xec2778b4c81d7 0xdbc22f85e110ee) (w 0x149c00580070eaa 0x140c06940078a52 0x68c34c400b8136 0x34e1a6836e8077)) (q (w 0x41e28481070a6d 0x154c15281530479 0x142423085bb10ee 0x61a08dc2030b06) (w 0x9120a3c1a7003a 0x53610180ff01d6 0x5560fd817b0bcd 0x77427781b90a71))))) (q (q (q (q (w 0x116c02089e682bf 0x249434c417d8b06 0x45446e419f844a 0x1ea401941a780b6) (w 0x7ae28188df0067 0x227c3678ad50de5 0x1bec552869883ef 0x145405a85ba840b)) (q (w 0x5f40208389057a 0x160c1e1840702e6 0xe240be40b588b6 0xf0c20381730b82) (w 0x26c44a7422588b6 0x52c1b74235857a 0xd9c2df414b83ca 0x7962c1845b1342))) (q (q (w 0x93637d83d90c95 0x22a212ac71d14dd 0x7ec0e688df1016 0x29ba12ec50301a2) (w 0x160405984b1008e 0x26642a785030e3a 0x13d429a40b388b6 0x2cc19c836f075a)) (q (w 0xae40a982fe8167 0x9b60e6802b01fe 0x1704199855303d1 0xb444a480d7103a) (w 0x6d20f4c58308b6 0x1c0f2818f05d6 0x116c43b8237039e 0x142c4f089810032)))) (q (q (q (w 0x26c1d881cd0a6e 0x20344e68624800f 0xbac15840198d16 0x1044de85590b7e) (w 0x102c2c1845b01ea 0x55c24540f582a2 0x54c15441cf89f2 0x9be3b886ba83cb)) (q (w 0x79610582a703c9 0x9ba138c4af0d3d 0xa3c24e4275806e 0x6ec07d84e484ef) (w 0x25341fd41bb8366 0x16fc2e08551137a 0x9d437242818b06 0xa260ee853c850f))) (q (q (w 0x32a149c06f0e01 0x49e14381270512 0x56c144c24906dd 0x77a14cc58310e6) (w 0x112c43c4127824e 0x2bc0af81130112 0x21cc1b7844306e6 0x160c0b584b30a9a)) (q (w 0x12ec359408982b6 0x27404486d70227 0x61a044c7c3030e 0x22414c815b81ba) (w 0x44c03d4089882a 0x49c044815b000a 0x1b9435486cb050e 0x44e00180388113)))))) (q (q (q (q (q (w 0x47c45e41278112 0x3c41a781f882b7 0xdc00180390292 0x1aec35480890dee) (w 0xd4554429b8d96 0x53c2ee85c700a2 0x2b24118822d0432 0x2ec2b08571016e)) (q (w 0x182c53040358dee 0x22414d818700a3 0x14435f40bb8b06 0xa6c2c180bb006a) (w 0x2b2400740358112 0xd435987010126 0x3e04480030536 0x1f8a01ac87314c1))) (q (q (w 0x13bc0ab86350372 0x2ec0fb8995033e 0xa2c01a8613016e 0x1afc044829b001e) (w 0x3e14d8089006a 0x1acc3808093003d 0x224001829b001e 0xd4380400f8c36)) (q (w 0x75a00fc29b0112 0x164c1b784f500ea 0x268443c85bf02a6 0x2792028c58308b6) (w 0x3ec19a836f074a 0x2714093407583ba 0x70c02a81988127 0xb0405dc8cb03f2)))) (q (q (q (w 0x1420a7c5750a3a 0x116c0a788790372 0xa2c148864d0b06 0x3c044829b0126) (w 0x1b6435d801f024e 0x1aa436580890006 0x7e0d78964801f 0x1c02028c5c90c95)) (q (w 0x37416f82650532 0x2263728287082a 0x4ec13d801f05f1 0x15c380401f8406) (w 0x16540d781bc80af 0x28c414185bf05ea 0x15d41f880b70516 0xb7c06e80568127))) (q (q (w 0x15e365800f0112 0xdc044c0010db1 0x2a5c36c412780ae 0x1b120c3c057029f) (w 0x1ac436486c301c2 0x1ac2070c057030e 0x95c36c8003053e 0x742070c05701c2)) (q (w 0x9b408a804d1376 0x3ec16380e305de 0x1b6400084b302d6 0x80c02b8127039a) (w 0x3e365800f01c2 0x175430485d10ded 0x40c07e802f01b2 0xd1c09b80b70e92))))) (q (q (q (q (w 0x2cca017c57507c6 0x1c3c04585dd0ed6 0xbc09b80b70e92 0x3c05182170ac6) (w 0xbe16f85750afe 0x10ec19282e9158d 0xb7a02bc58310d6 0xee4192408b93ae)) (q (w 0x202431f817707aa 0x160c02b80a38d5a 0x28a02bc563016e 0x22c05b8057006a) (w 0xbc2c18563001e 0x1b62017c14f0d96 0xbc36540578006 0xa140bc82b2805f))) (q (q (w 0x22143b3839704c2 0x160c10f820b03ca 0x117c17380a08117 0x464124847906de) (w 0x56a050c58310e6 0x17440b886091632 0xd1c2ba80010932 0x1aa437b80db001e)) (q (w 0x3c045808c8147 0x76c0bc82ac8117 0x87c0f380fb00d6 0xb64051406b8416) (w 0x1bfc05081de81c3 0x286007802f01c2 0x1403d84b90db5 0x1b8c09786d681c3)))) (q (q (q (w 0x1aa093c70d0546 0x1ae09881270b0a 0x1c040358567101d 0x28c017800f01c2) (w 0x12d436a406b8142 0x77c002807b0232 0x28c017800f00d6 0x28402b86a90142)) (q (w 0x42412840058d96 0x994372402f90ae 0x1ee17481ee80d7 0x1ee03d826b0c8d) (w 0x1b5a035c06b0d29 0x1b4a050c4b9152e 0x1222051c6e30286 0x1f1439340e183ce))) (q (q (w 0x4ec17482790aa2 0x116c2058151022a 0xc36c8583011a 0x1ae002800f00d6) (w 0x1aa046c1c70fed 0x284044806b862a 0xba035c06b0dfe 0x15d4349402f833a)) (q (w 0x1ed438040a18ae2 0x14035802f0233 0x26a40868444824f 0x3dc0ce80c10212) (w 0x49c0ef85830b1a 0x436002806b0406 0x1ef4093c4970df5 0x38404a8131025a)))))))) (q (q (q (q (q (q (w 0xdf41bb831f01e6 0xdbc1cc87270142 0x153c2a889bd03d2 0x22c0848279045e) (w 0x43400f845b0816 0x80c2b0800f0b06 0x1b5a00fc00500d6 0x28c04484b9032a)) (q (w 0x7c02b86ff003e 0x8c43ac80fc803f 0x7c365406b8ac6 0xb0407380ce803f) (w 0x164c43b85bf02be 0x2784082836f08be 0x2262c1809b039a 0x38c0da8061031d))) (q (q (w 0x22e0e6809b0306 0x2e403b835100cd 0xf8c16e844306de 0x26c0e689e103be) (w 0x1a5403d86e50112 0x19e002801f001e 0x19c36c83bb011d 0x2dc03540678142)) (q (w 0x39417b828b022a 0x19c2c282d101ae 0x19e002801f039a 0x15c11c800702a1) (w 0x1400f800f00ce 0x3ac04540078d96 0x17c10181cd01fe 0x19202fc3470a3a)))) (q (q (q (w 0x142c3dc853710a6 0x9ec0ce82c704b6 0x734101805f054a 0x1400f80070136) (w 0x37c0094005801e 0x32a007c217000f 0xc423d8013912e 0x142498561001e)) (q (w 0x27436c400f8d2a 0x9c202fc7c3003f 0x19634e86ab0992 0x192007c315001d) (w 0xb2007c00f00be 0xf243c8800d02ba 0x141c0e7836f038a 0x5ec0c084770402))) (q (q (w 0x4dc150403d807a 0x1a64374835d0062 0x265c01e861b016e 0x1604249847b08ee) (w 0x1a403e405f8402 0x7b41fa4065809a 0x1d1c0a2806501c6 0x19605b82010d2a)) (q (w 0x5401884bf0dfd 0x224c5ad81370206 0x17c13980b700ca 0x9a200ac5610926) (w 0x2dc3e2858101de 0x5fc1088557023e 0x1aa41998201002a 0x560a78005001e))))) (q (q (q (q (w 0x2ac1e581d90019 0x173c199809f10aa 0x80402b805f8816 0x3e00a8005001e) (w 0x16043af83590e75 0x249416f40158a06 0x130c23f40658d52 0x1acc52986d505fa)) (q (w 0x142b0809d0e02 0x19e032800f0f86 0x562035c1fb0029 0xe7c4d1832f15ea) (w 0x29fc0358a6b0d1a 0x7ec281809d0e02 0x3c03387c3000a 0x2a5c350400f80ca))) (q (q (w 0x2cd2007c065001e 0x26642a781eb0782 0x97a032c0d108b6 0xb4406b817f0bfa) (w 0x19e00780050d2a 0x19c347823f0dd1 0x232035c00f000a 0x47431682310516)) (q (w 0x191c17280d501fa 0x7f4404825f042a 0x1a3c16880d702fe 0x1584002806b00ce) (w 0x2cfc2224067801e 0x28dc0cb8a2108be 0x994033406b821e 0x1b9c264813880ef)))) (q (q (q (w 0x6b4003803080f7 0x1b9c35a807b0dd2 0x124c033821700ee 0x1e0078561000a) (w 0x1a540fe85570421 0x3c00382010666 0x1e3728265000a 0x152c2ab80c501f1)) (q (w 0x35c0bf81fd10ea 0x994346403185a2 0x27438086d30062 0x374003800f000a) (w 0x140c1a68162800f 0x7ec5a788d48063 0x3c2b08005000e 0x7f42a9881c800f))) (q (q (w 0x78c1e0817680cf 0x1a242f9869108ee 0x18f409d81510d2e 0x97414e86991012) (w 0x3c003805700ce 0x80402f4067800a 0x116c049806680ef 0x3c00380570b02)) (q (w 0x265c01e4007800a 0x3e100858108ee 0xf6439824901a5 0x25040e282210481) (w 0x11dc0d480fb02aa 0x12cc065406783f6 0xd444f5407b83c6 0xdbc18c845f13ba)))))) (q (q (q (q (q (w 0x3ec24683c10f1e 0x91c009858108ee 0x1c16f841500f6 0xd8203dc701000a) (w 0x18c41c982fb00d2 0x7d4377814908fe 0x1ec00783330402 0x3c3f88561000a)) (q (w 0x1aa437f800500f6 0x3e06e87010dca 0x1604281803d0231 0x7c002800f000e) (w 0x2640e2400f81ba 0x13c0168155132e 0x160423b81a901f6 0x1c02005c00b03f6))) (q (q (w 0xb6007800500d6 0x25041bc830f0489 0x78c07d848b091a 0x9ba027c20308ee) (w 0x1c007804f112e 0x1f142f04069800a 0x43c1b780a5022a 0x3dc0ce80c11352)) (q (w 0x160401687010b1a 0xb619980070406 0x3740078069000a 0x7ec405803080d3) (w 0x1b8203dc1cd0a06 0x1ad402784c90be6 0x3c03d80690dce 0xb2027c005000e)))) (q (q (q (w 0x13c002800f00f6 0x37400f400f81ba 0x44c007c00f003f 0xb0406a8122805b) (w 0x15640b4824b049e 0x90c0db82150aa6 0x72c0e983190042 0x12344a0837909fe)) (q (w 0x11dc0f180fb0916 0x4a010c575000a 0xa74016802100ee 0x1c002845b00ee) (w 0x15c0074013801e 0x182c14440138026 0x2c0d580668043 0x3442c08a9d00ea))) (q (q (w 0x1ea4113852e8017 0x2c3d5836f075a 0x140c0fd80d10042 0x1c00285810026) (w 0x28f2002c6cb001e 0x176c0088101014e 0x15d409081ef01be 0x2b40024007842e)) (q (w 0xc7c51f85be8017 0x17ec47282c101aa 0x24c2007c5831546 0x83c1b4832d070a) (w 0x160c0cb886d0f02 0xff418f88e48023 0x860b681288027 0x4e2fd80d50025))))) (q (q (w 0x14842ed81930fbd 0x132c16f8575042e 0x1b62016c6ff000a 0xb4027c005026a) (w 0x2fc0e2402d8dfe 0x256c01786a880af 0x2c016800507c6 0x1a8c084807e80cf)) (w 0xb400580670dc6 0x19e38080050996 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,15100207189),(2,17114497064),(3,459420491997159464),(4,12215050373),(5,140203840405569),(7,5172564159292735371267307670511657),(8,347130055963071755094947809594722177523753),(9,4503229787091758822713749588582441),(10,9408979020804318355639),(11,3837251568588701106181),(12,64079783757058886867427360),(13,127008962437172),(14,132506520821961),(15,1753173),(16,6912663593),(18,9408970013604862083273),(19,72846562322415717403254985),(20,631425288691045456954275774638),(21,9076667382909312073768),(22,1148549860602585141),(23,631425893449107674697244876852),(24,9408924972660920344780),(25,631425289023127385977436897457),(26,1148557009375469783),(27,131956832010345),(28,704566),(29,9298059833138968535081),(30,77078356160951922378596404),(31,9224480046622016954420),(32,9408852906269715611783),(33,4888650045273899197649841059971124),(34,126457260597391),(36,9408807857626910064692),(37,8449577176790337634356),(39,1148535566951653461),(40,1035913683048079454),(41,22542136090629),(42,33852616394542751668109321),(43,77078097816445851171913780),(46,79723788034088),(47,9408884439714115543241),(48,110510113611816),(49,79723788017704),(50,9408924972660920426711),(51,5172608729671532678215176521916501),(53,631425893117061775022066663617),(54,105007051874326),(55,12885925941),(57,52291945363584463420923956),(58,631422266265797937140041416744),(60,8449626711987856973876),(61,9408924972110090608680),(64,9408979020804116897856),(65,9408947490108697198764),(66,1148541614467752086),(72,140202699579596),(75,8892375591354986004653),(77,132506789158952),(78,8322211925),(79,9408879932815282159817),(80,15436529783),(84,9408924972110694588512),(87,1035937875927834652),(89,347128062080515735300681835467559419625645),(90,5172583969359257645684273605705780),(93,35667444078102582680543272),(94,25389360799404313821626372),(96,631425893670459576589214711860),(97,117107988783156),(99,7859182271294428389428),(100,117107988668468),(102,72846562344906769115627552),(104,1148550411634614491),(109,6980018230),(110,125),(116,15435898921),(118,43985364631593),(120,6912811078),(122,5172579017599100450116128847487028),(123,1148557006959288372),(125,125905154768936),(131,77077913376030013127254192),(132,1148549861811642583),(133,1040453574143418569),(135,1148557008704299215),(137,15100190774),(139,1139528917520556231),(141,77077913299463870181965864),(146,819740902477447221),(147,9298194909241549848646),(149,1148557009375387861),(153,72846488364282292471103628),(163,9298244507117942702185),(165,1148544913673650366),(166,77076142290418558675877928),(168,1148541614467653792),(169,95118829191208),(171,125905692565544),(175,1085493418237730856),(176,125905692565556),(178,9408879927867479810249),(179,1026915284114505769),(181,126459139653737),(183,1085494519158989007),(185,9076811516241478590662),(186,77078356138419077612617814),(187,15101182109),(189,127005338427432),(190,631418941572179510276503748808),(192,127004801294376),(194,74357424422003927749927046),(196,132503634845736),(197,1035923583015108649),(198,1035927981061619753),(200,101717039816745),(203,9408979014206577369281),(204,4362526768),(208,468430990793433126),(209,9298059801251319046185),(211,88515585433641),(212,1085494519158644788),(216,128105520898088),(217,6789194543930004275240),(218,8560118009300832780328),(221,4868347817747552351949180765634600),(225,4899397649),(227,106114751537192),(228,9408924972110761762992),(230,132504104607784),(234,77078282130749906077515828),(238,132506789388328),(239,252),(240,860287595594170409),(249,62127306252305),(253,132506789404712),(255,7121289991448763277457),(257,106115287646248),(258,9298194941127789363241),(259,631425892858762304944784277589),(262,105565532897321),(265,8892375604549931081892),(269,106115288719412),(270,1026943868732178492),(271,12282388532),(273,12013690932),(274,631423777459965941927145701566),(277,77077544405109838929723433),(281,1040457422299242536),(282,68010047306144916779876404),(283,8892375591354986143917),(284,1843383),(285,8523792439),(286,846777896962129972),(288,828760198978109492),(292,9408979023553701191732),(294,9298194926832661749813),(297,1499222),(298,77077802664043672013160598),(299,1035951623716372582),(300,1085491219684565152),(305,8449568153646620778548),(306,53332018651189),(307,1148540514956067020),(311,131954817957985),(313,105565532897333),(314,131956832010337),(315,563003284097785909),(316,5172638446277916394754056061091996),(318,9408979007059281985743),(319,631424986976067802779225595926),(320,77077507502624395243356350),(322,846777896961876020),(323,131956832207048),(326,4990022472863264538348701790502920),(329,16913006645),(330,76169447754543311553478708),(331,57181517307945),(334,140204712976609),(338,106115557072948),(343,8892199939422767284276),(344,828760199582089268),(345,139100905914420),(346,1022420481855488052),(350,117107988676660),(351,972895731307806868),(358,140200686117036),(367,1761334),(369,968391031362986036),(384,623989487689483388551901184148),(386,3689727155044968611844),(388,1085493419445952713),(389,68010047270111171421732997),(392,972894630654926900),(394,1761463),(395,959370087072161844),(400,4624924244112600568734388795244597),(403,8892375604550803234868),(404,950360687451996212),(413,9408839394920943370390),(415,1148536116775346377),(417,1040470),(421,123709488275657),(422,140203706245335),(426,1148557009174118615),(437,1135030266031120540),(445,116561655931021),(459,118209782145156),(480,9408884439714182652111),(493,40136872591401),(507,1148557008301646014),(510,999917878962077846),(512,1148550411634647175),(576,56631627227177),(579,999917878962077875),(597,56631627276329),(628,1049465172316979241),(635,1031444175731146949),(678,1148557009375502524),(686,463906499438485545),(695,1035942826683719814),(727,794704),(736,140203706269886),(743,1040455223679312073),(748,981902929958609095),(758,4161200181),(765,4353895502397200211990),(770,522474738158051369),(777,1134992872366907445),(810,53330005270545),(890,9999400968),(901,35738154885149),(906,51682885672982),(912,531458844581601302),(914,77077913403060406514606263),(917,47834460635191),(938,968384434159108228),(947,140200551833772),(953,8389042205),(954,1108009767845380243),(960,1148557009711120606),(964,4990022472863264538348701790576672),(966,16980287575),(969,531458844581601318),(972,8523409190731657134287),(976,8412616123095850721344),(978,9408947495606255362220),(983,10133700616),(986,1024085),(989,454903699237011497),(1009,71333560125763489279221905),(1015,30239321489415),(1023,1026930679089012800),(1033,9076879066384309231657),(1040,106115557081245),(1041,1148550411634352305),(1050,9076870067985173766183),(1055,1035937878343753792),(1056,9408708773487305965734),(1058,126457259827241),(1078,77078356133924276226678990),(1081,1148557009375387855),(1084,9408947495606255337644),(1086,131954817966121),(1088,126459138875433),(1099,131956697792617),(1100,1026930678417924150),(1104,900819985864597567),(1106,77077323008161509486805126),(1118,3691249684),(1119,531481937547026473),(1124,747666814893080676),(1125,64875347238931),(1128,1148557008100319422),(1138,468430990793433129),(1142,40134926139414),(1144,9408974517205159870566),(1145,14966071328),(1146,9076798001594171465878),(1151,1035913683047981077),(1160,9076798001593969074199),(1161,40134926114836),(1162,1148550411634589886),(1164,9408924972111030313161),(1165,53332153114679),(1188,77077323003650213278130359),(1197,1026874047126208553),(1204,292188910518474554870438731817),(1213,9408839377876499710124),(1220,34088551882774),(1221,9224480049372071608498),(1223,53329870954518),(1228,1148555360108077278),(1229,562985691240636445),(1232,1148550411231813822),(1241,9076798002144061571207),(1242,53330676531248),(1243,53330676473904),(1246,1130525566757953671),(1250,4362567735),(1259,4362526773),(1291,123709689569481),(1293,3557007382),(1294,14295875741),(1304,10804977684),(1308,1148557009375518910),(1313,1148555359436914878),(1321,9335137995816192082120),(1322,1040471),(1341,1035953270835454006),(1352,74357498236005668642668679),(1358,1148550411634647206),(1361,463904850171043881),(1368,4362584112),(1377,1035941177416278183),(1381,1148555360108077246),(1408,47834460594229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2c4ad806b0d51 0x19c1f1802d000a 0x43c103836e80d3 0x1a400586a301ee) (w 0x2e033802d0ac2 0x1c02033c1f10331 0x952005c0dd0016 0x1a622d850f0672)) (q (w 0x1ca035c2cd0105 0x5941b740738dea 0x1de20584390b9e 0x194435f80b11225) (w 0x1fe14b86fa80fb 0xb7c26582970ded 0x1a40bb4083800a 0x1403382de80d3))) (q (q (w 0x35403940678d52 0x16c0f9863100d2 0x160c033806b0d76 0x2c041800508b6) (w 0x20c0058077005a 0x15842ce807c80cf 0x2c041829d000a 0x19e005815100ce)) (q (w 0x19c16f81a70d75 0xc2c0b34069800a 0x29402683290562 0xdbc06a80fd0202) (w 0x5941fe848709a6 0xccc02f809f0b9e 0xb7c123820d0106 0x45422d8005005a)))) (q (q (q (w 0x2c034840b00ce 0x229426980f4809b 0x25ec0df818a80e7 0x154c4de821b1082) (w 0x160c00882790032 0x46205845b000a 0x17c035894900e5 0x102c22d85830666)) (q (w 0x22f414b88fe8033 0x4ec09e80190022 0x19c08a8069009a 0xb400284cb0016) (w 0x1334137400b8dfe 0x2c0274011868e 0x1c02005c6cb0dfe 0x28e435f401982ea))) (q (q (w 0x14266800b108a 0x220451c86f2805b 0x13600284c50016 0x13448c80810df5) (w 0x2c00284bd005a 0x1ad448c86e0809f 0x1a4c48c869080bf 0x6c37040678d12)) (q (w 0x6e25e84c50dc6 0x113c38a811108cd 0x1a637282df0db2 0x2344439824904cd) (w 0xb0c034406b8b06 0x1c0404086ee80d3 0x181404e86d90016 0x27436c804f0ac2))))) (q (q (q (q (w 0x13e00282c100d2 0x13c034c06b0e01 0xb04005809d0db2 0x246c36c404f81ba) (w 0xc7c39586d280d7 0x1ad4370822b1232 0x12f426684c50dc6 0x13a039c00b000a)) (q (w 0x135c01940778226 0xec42818acb0392 0x1f61bd81328067 0x20e00280210df5) (w 0x83400781610479 0x3e12386a70d4a 0x13a403c816100f9 0xc24376407989ea))) (q (q (w 0xbc40c880790042 0xa2c00782090a72 0x142ba82470b3e 0x140c2a9854f0ac2) (w 0xdbc27a83ad0b82 0x21e44d085bf0b26 0xc36c845b0b06 0x28c417a400f8016)) (q (w 0x10e4104828b11fe 0x1425586a70b42 0x170428188790ac2 0x160c2df859306de) (w 0x268400186d908b6 0x20c007c00f0016 0xfdc22d85c10a06 0xc03b82c30db2)))) (q (q (q (w 0x86160800b009e 0x16fc44080251089 0x142c1845b00ca 0x96259800b1342) (w 0x9412b80330d65 0x2c00284bd099a 0x13c0018021004b 0xce55880218582)) (q (w 0x234445f88f10b81 0x1bec2218050809f 0x1de51c870080a3 0x2c0028aa300a2) (w 0x117c230836f0896 0x2c372804f00d2 0x374028c575000a 0x782034c02101b6))) (q (q (w 0x81203cca9d0802 0x14123895b0102 0x1e44ad407d8016 0x2c002826500fa) (w 0x167403ec2470002 0x158406d80690042 0x436c86e50066 0x1b6403e805080d3)) (q (w 0x3c02740518002 0x15d400086d908b6 0x692007c00b000a 0x1a9402d87bb106a) (w 0x1e42c1869d0f42 0x153c2818027048e 0x22fc00786f71332 0x116c06d80050aea)))))) (q (q (q (q (q (w 0x1a400080330db2 0xb4c05940278016 0x34401382cd1046 0x22fc00786f70a06) (w 0x1b6406d82470aea 0x1400080690066 0x2464026400f8016 0x1afa013c00b005a)) (q (w 0x1bca016c91914a6 0x12cc005802d002a 0xb600284c5099a 0x7a019c0790d21) (w 0x3a4007401f85be 0x5a4464404d800a 0x8428e85ad0f26 0x1400784c5097a))) (q (q (w 0x86005801f0aea 0x140c02184ed0061 0x12cc00583e312b6 0x840358031800a) (w 0x7c1238073009a 0x8e4349401f801e 0x7c0078005097a 0x1acc50b87248043)) (q (w 0x140c03280d10066 0x131426684b30042 0xc012800b000a 0x1b52010c01f001e) (w 0x134032803380f2 0xc0128021048e 0x3c25984c5003e 0x36a007c00b000a)))) (q (q (q (w 0x1200fc00501d2 0xaca010c6f70aba 0x160c2a6803d0a16 0x8600580210e02) (w 0x9637784810ded 0x1b640108005001e 0x1fa010c001003e 0x436c80050102)) (q (w 0x94010801f0016 0x7e06e8005001e 0x7e00f80e90009 0x25a427882e10199) (w 0xd34160844b06de 0x21cc51c803d06aa 0x1c04281858103da 0x15d400f800f0016))) (q (q (w 0x1b6400280db0ac2 0xb0403b40018002 0x2c00f800100a2 0x606e86e501b6) (w 0x124c005802d00cd 0x8600284c5099a 0x8434680150e01 0x6200ac4b30016)) (q (w 0xc200cc4930066 0x6401382c10f26 0x27400a82470aea 0x66c262801f0016) (w 0x1674002800f0002 0x2c0400d400f8ac2 0x17c34786a30da6 0x131400780730152))))) (q (q (q (q (w 0x1400f8001099a 0xd400540018016 0xc36c87010002 0x636587b50002) (w 0xa041ff80d500d9 0xe00083c30b06 0xc7c1a787af0675 0x2e02c8054800b)) (q (w 0x3e02e80630019 0x10f4048811707f5 0x5620483c30b06 0x1d54006806106bd) (w 0xb8c1888a1d06d6 0x661b783070812 0x6400080150525 0xa1c19f80150212))) (q (q (w 0x266c323401b8002 0x40958292803f 0x11c20240218036 0x1400b40259586) (w 0x404081828d017a 0x41e1858307a2 0x1aec16180ba802f 0x28428e82df004f)) (q (w 0x122018c01b005b 0xae10f802b050a 0x5cc1c4878103bd 0x160c00d840702fa) (w 0x18f200dc0010786 0x35400184351436 0x41438085080e 0xe542d74003862a)))) (q (q (q (w 0x3041ee827c8067 0xf0c2c1802f10da 0x2d401986e8805f 0x6c0018203005e) (w 0x3ec10e402f8002 0x88c18b82410516 0x11c07940338186 0x5a40d0831f080a)) (q (w 0x71c019800f0376 0x1b8c34781c30c5a 0xf0c2c1802f04ea 0xc10180b5006e) (w 0xaa007c0010036 0x1bfa015c2030b06 0x6c001802b001e 0x10fc1b740038d76))) (q (q (w 0x419f8a1c801f 0x3544c7864c8037 0x42c188f50036 0x1dcc323402b8006) (w 0x5400d802b0dd2 0x6e00180010696 0xfa015c98f0ca1 0x12c3aa859308f2)) (q (w 0xfec00d82e30032 0x102419f80151366 0xf0c2c180030696 0x28409340038002) (w 0xc085826e8033 0x6d200dc6e50002 0x7140ab848b0396 0x9cc006898b0452))))))) (q (q (q (q (q (q (w 0x12a419e85110b6e 0x1e4c06a8169080a 0x15d41e185831312 0xb0423b80010466) (w 0x124c00382de805f 0xd637280030067 0x262416084310295 0x21406a800305be)) (q (w 0x8d201ac001006a 0xf0c20380410f32 0x340c08a90806f 0x13dc2c9898b0446) (w 0x3ec23b83c1091a 0x6c25988970466 0xc0858035006e 0xe00083c30b06))) (q (q (w 0x176200dc0310d51 0x1c2a018c42d087e 0x1a6435686510c26 0x18fc13b863c806b) (w 0x7c35140378ee6 0xc401a80370d1e 0x160c00d840907f6 0x4001812b0786)) (q (w 0xc7c0788006803f 0x164c284800e800f 0x262416085bf0b82 0x1aec003840501aa) (w 0x160c00083c305be 0x37c01540078006 0x1dcc326400f8d32 0x40958007001e)))) (q (q (q (w 0x1c8409240078006 0x164c2df82c10032 0x3542ec831f0062 0x102447a809707f6) (w 0x1e9437280070136 0x160c050801f039a 0x4001812b0786 0x1c01986e4800f)) (q (w 0x3e0958700800f 0x88c00cc7750601 0x11e43aa82bd0062 0x7417189b307f6) (w 0x4ac1e185830812 0xc003801b003f 0x940d9401b8002 0x342dd805d0a12))) (q (q (w 0x8f40a080c90aa6 0xabc18b814d018e 0x1e9410182a502a6 0xf0c2c1801b039a) (w 0x40038003003e 0x15d401386a8800f 0x42c03d851d05be 0x1e0008003000e)) (q (w 0x1dcc05788210fc5 0x14c41098509076e 0x5ac277815702be 0x409581470966) (w 0x160c3d281bf039a 0x164c13f400d8006 0xfec53d80d50bb2 0x102400e88f5046e))))) (q (q (q (q (w 0x160c01087a5001a 0x405084b30786 0xc9a006c0070006 0x1e9410182a5056a) (w 0x5ac07d802d107e 0x12cc2c1800d003e 0x3600080070006 0x4ac34c89d70d59)) (q (w 0x6e000800300f6 0x6c14789c505bd 0xa4521401b801a 0x11dc0b7802f02f6) (w 0x1a7426186a5153a 0x1c259801b0d0e 0x34085800300f6 0x5ec02b401b8002))) (q (q (w 0x7e54e84770352 0x26dc465800b0d75 0x48406f81010586 0x1ffc28e86e50aea) (w 0x160c00083c3003e 0x6c00f889900f6 0x160c003800d0216 0x1e00080030786)) (q (w 0x1a005c02b0dd1 0xc82003c3e304a6 0x62408381dd0012 0x14242dd84350b2a) (w 0x2141a583c302fa 0x192004c583080e 0x18c043400d83f6 0x57c09f832100e2)))) (q (q (q (w 0xb543b382d10312 0x89412c80850012 0x5cc020856f008a 0xf0c00684350b06) (w 0x21a004c4070696 0x41c0d8831b0046 0x75415f813f00ea 0x46c2ca82bd0312)) (q (w 0x14242dd84350012 0x614022856f06d2 0x5cc12c800d02fa 0x1c1a584070082) (w 0x41e185830006 0x17ec48888e48007 0x211413740078b06 0x1c37140098006))) (q (q (w 0x41e180090d1e 0x1e00180a1108a 0x2609280130499 0x63401888130016) (w 0x23d44d983fb01aa 0x2840038409002a 0xc00083c30b06 0x42c43e826e800f)) (q (w 0x1b940018001000e 0xec0014007862a 0x2e00080070256 0x1e2400280f10ded) (w 0x41e185830242 0xe2006c003099a 0x3448a82c10bda 0x1954314400d87c6)))))) (q (q (q (q (w 0x1a2432082ab03fe 0x1bc3d281c1001a 0x160c00587730322 0x1bea005c0070006) (w 0x28400486990026 0xc00080070256 0x741fd88810062 0x160c00584090216)) (q (w 0x400380030786 0x1e37283e304a6 0x400780110005 0x7c445089b48013) (w 0x1afc34e812b0d7a 0x94c00180010012 0x65c0d1400987c6 0x2400183e312b6))) (q (q (w 0x98c1cb400b800e 0x1a6414a821b043e 0x244ad81970016 0xc00085ad07c6) (w 0x12c4ad4009800e 0xf8c00484091366 0xc00083c30b06 0x14c1824009800e)) (q (w 0x1406c801707b6 0x160c3c488ed0fde 0x16c00083c307a2 0xc1f1895b08f6) (w 0xc26682df0242 0x62002c6bb000e 0xc415e822308f2 0x26cc1fd87550096)))) (q (q (q (w 0x160c204810b05c6 0x242cd80050786 0x1637280070002 0x3b408a839308e9) (w 0x101c001805b0202 0x5cc18f808501aa 0x1aec0008583000a 0xe00080050696)) (q (w 0x116c372812111e6 0x8ec38140038006 0xe436c85750006 0x1600086d08007) (w 0x1c0c003ca550685 0xc3c681de8013 0x2001c007000a 0x4800307a2))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1217,Z2220,Z3641⟩,⟨Z396,(R u85 Z1487 85),(R (R (R Z2563 u49 49) u54 54) u178 178),Z4046⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R Z1734 u33 33) u38 38),(R Z2804 u117 117),(R u53 Z4158 53)⟩,⟨Z972,(R u101 Z1985 101),(R u121 Z3036 121),Z972⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1268 121),(R u101 Z2320 101),Z3900⟩,⟨(R u65 Z450 65),Z1533,Z2627,Z4069⟩,⟨(R u15 (R u12 Z784 12) 15),Z1773,(R (R (R (R Z2881 u54 54) u55 55) u64 64) u184 184),(R u15 (R u12 Z784 12) 15)⟩,⟨Z1005,Z2042,(R (R (R (R Z3181 u46 46) u61 61) u64 64) u190 190),Z1005⟩⟩,⟨⟨(R u65 Z125 65),(R Z1338 u122 122),(R u110 Z2374 110),Z3949⟩,⟨Z492,Z1553,Z2659,Z4113⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1814 u97 97),(R u57 Z2922 57),(R (R Z825 u76 76) u79 79)⟩,⟨(R u85 Z1062 85),(R (R Z2086 u33 33) u45 45),(R Z3261 u128 128),(R u85 Z1062 85)⟩⟩,⟨⟨Z177,Z1389,Z2425,Z4025⟩,⟨(R u15 (R u12 Z519 12) 15),Z1620,Z2689,Z4133⟩,⟨Z927,Z1867,(R u60 (R u57 Z2949 57) 60),Z927⟩,⟨(R u85 Z1166 85),(R Z2167 u122 122),Z3496,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1223,Z2251,Z3651⟩,⟨Z403,Z1496,(R Z2588 u122 122),Z4053⟩,⟨(R (R Z670 u69 69) u79 79),Z1750,Z2840,Z4167⟩,⟨(R Z983 u81 81),(R u101 Z1996 101),(R u121 Z3040 121),(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1280 121),(R u110 Z2359 110),Z3906⟩,⟨(R u12 Z463 12),Z1539,Z2642,(R u53 Z4073 53)⟩,⟨(R u12 Z788 12),(R (R Z1787 u33 33) u39 39),Z2888,(R u12 Z788 12)⟩,⟨Z1016,Z2048,(R u110 Z3204 110),Z1016⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1362 u28 28) u155 155),(R u110 Z2380 110),Z3953⟩,⟨Z505,(R u15 Z1572 15),(R u60 Z2664 60),Z4117⟩,⟨Z899,Z1819,(R u121 Z2936 121),Z899⟩,⟨(R u85 Z1104 85),(R u121 Z2102 121),Z3318,(R u85 Z1104 85)⟩⟩,⟨⟨Z186,Z1393,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4030⟩,⟨Z528,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2697 u124 124),Z4139⟩,⟨Z936,(R u101 Z1889 101),(R u57 Z2953 57),Z936⟩,⟨(R u85 Z1170 85),(R (R Z2191 u44 44) u171 171),Z3505,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1228,(R (R Z2273 u76 76) u124 124),Z3699⟩,⟨(R u1 Z408 1),Z1516,(R Z2593 u122 122),Z4057⟩,⟨(R u15 Z730 15),Z1754,Z2850,(R u15 Z730 15)⟩,⟨Z989,Z2009,(R u121 Z3138 121),Z989⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1311 u28 28) u154 154),(R u110 Z2366 110),(R u53 Z3912 53)⟩,⟨(R u12 Z472 12),Z1543,Z2646,Z4103⟩,⟨Z793,Z1798,(R Z2907 u128 128),Z793⟩,⟨Z1035,Z2054,(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),Z1035⟩⟩,⟨⟨(R u12 Z150 12),(R (R Z1366 u28 28) u155 155),(R u15 Z2392 15),Z3959⟩,⟨(R Z509 u76 76),Z1586,Z2674,Z4123⟩,⟨(R (R Z908 u17 17) u22 22),Z1831,(R u121 Z2940 121),(R (R Z908 u17 17) u22 22)⟩,⟨(R u85 Z1110 85),Z2117,Z3323,(R u85 Z1110 85)⟩⟩,⟨⟨Z285,Z1431,(R u110 Z2474 110),Z4035⟩,⟨Z558,(R Z1654 u128 128),Z2793,Z4144⟩,⟨Z956,(R u101 Z1932 101),(R u60 (R u57 Z3001 57) 60),Z956⟩,⟨Z1200,(R (R Z2195 u44 44) u171 171),Z3555,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1245 57),(R u110 (R u101 Z2307 101) 110),Z3854⟩,⟨(R u65 Z441 65),Z1527,(R (R (R Z2616 u49 49) u55 55) u179 179),Z4063⟩,⟨(R u15 Z780 15),(R Z1760 u97 97),(R Z2856 u117 117),(R u15 Z780 15)⟩,⟨Z995,Z2030,(R Z3155 u117 117),Z995⟩⟩,⟨⟨(R u1 Z104 1),Z1326,(R u110 Z2370 110),Z3943⟩,⟨Z478,Z1547,(R u60 Z2652 60),Z4107⟩,⟨Z817,Z1808,(R Z2911 u128 128),Z817⟩,⟨Z1039,Z2064,Z3257,Z1039⟩⟩,⟨⟨(R u12 Z159 12),Z1376,Z2413,Z4019⟩,⟨(R u12 Z515 12),(R Z1600 u79 79),Z2680,(R u53 Z4127 53)⟩,⟨Z923,Z1845,(R u121 Z2944 121),Z923⟩,⟨(R u85 Z1156 85),(R (R (R Z2143 u44 44) u46 46) u170 170),Z3373,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1446 u76 76) u124 124),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4041⟩,⟨(R u12 Z567 12),(R Z1658 u128 128),Z2797,Z4150⟩,⟨Z967,(R u101 Z1937 101),(R u57 Z3012 57),Z967⟩,⟨(R (R Z1206 u22 22) u23 23),Z2214,Z3603,(R (R Z1206 u22 22) u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1219,Z2221,Z3644⟩,⟨Z400,(R u85 Z1488 85),(R (R Z2565 u49 49) u178 178),Z4048⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R Z1735 u33 33) u38 38),Z2837,(R u53 Z4160 53)⟩,⟨Z979,(R u101 Z1986 101),(R u121 Z3037 121),Z979⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1271 121),(R u101 Z2322 101),Z3901⟩,⟨Z455,Z1536,Z2630,Z4070⟩,⟨(R u15 Z785 15),Z1774,(R (R (R Z2884 u55 55) u64 64) u184 184),(R u15 Z785 15)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2043,(R (R (R (R Z3183 u46 46) u54 54) u61 61) u190 190),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1339 u122 122),(R u110 Z2375 110),Z3950⟩,⟨Z495,(R u15 Z1559 15),(R u60 Z2661 60),Z4114⟩,⟨(R (R Z826 u76 76) u79 79),(R Z1815 u97 97),(R u57 Z2928 57),(R (R Z826 u76 76) u79 79)⟩,⟨(R u85 Z1066 85),(R u121 Z2093 121),(R Z3262 u128 128),(R u85 Z1066 85)⟩⟩,⟨⟨Z179,Z1390,(R Z2430 u79 79),Z4026⟩,⟨(R u12 Z520 12),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2692,Z4134⟩,⟨Z929,Z1868,(R u60 (R u57 Z2950 57) 60),Z929⟩,⟨(R u85 Z1167 85),Z2170,Z3498,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1225,Z2254,Z3690⟩,⟨Z404,Z1500,(R Z2589 u122 122),Z4054⟩,⟨(R (R Z697 u46 46) u142 142),Z1751,Z2841,(R (R Z697 u46 46) u142 142)⟩,⟨(R Z985 u81 81),(R u101 Z1997 101),(R u121 Z3041 121),(R Z985 u81 81)⟩⟩,⟨⟨Z87,Z1288,(R u110 Z2361 110),Z3907⟩,⟨Z469,Z1540,Z2643,Z4075⟩,⟨(R u12 Z789 12),(R (R Z1788 u33 33) u39 39),Z2889,(R u12 Z789 12)⟩,⟨Z1020,Z2049,(R (R Z3206 u122 122) u128 128),Z1020⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1363 u28 28) u155 155),Z2382,Z3954⟩,⟨(R Z506 u76 76),Z1580,(R u60 Z2665 60),(R u53 Z4118 53)⟩,⟨Z903,Z1821,(R u121 Z2937 121),Z903⟩,⟨(R u85 Z1106 85),(R u121 Z2106 121),Z3319,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z188 u76 76),Z1421,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z4032⟩,⟨(R u15 Z531 15),Z1638,Z2790,Z4140⟩,⟨Z944,(R u101 Z1891 101),(R u57 Z2955 57),Z944⟩,⟨(R u85 Z1171 85),(R (R Z2192 u44 44) u171 171),Z3506,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1230,(R (R Z2274 u76 76) u124 124),Z3756⟩,⟨(R u1 Z414 1),Z1519,Z2594,Z4058⟩,⟨(R u15 Z743 15),Z1755,Z2851,(R u15 Z743 15)⟩,⟨Z990,Z2011,(R u121 Z3143 121),Z990⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1312 u28 28) u154 154),(R u110 Z2367 110),Z3914⟩,⟨(R u12 Z473 12),Z1544,Z2647,Z4104⟩,⟨(R u12 Z794 12),Z1799,Z2908,(R u12 Z794 12)⟩,⟨Z1036,Z2055,(R (R (R Z3234 u61 61) u64 64) u191 191),Z1036⟩⟩,⟨⟨(R u12 Z155 12),Z1372,(R u15 Z2401 15),Z3960⟩,⟨(R Z511 u76 76),Z1588,Z2676,Z4124⟩,⟨Z920,(R (R Z1842 u44 44) u164 164),(R u121 Z2941 121),Z920⟩,⟨(R u85 Z1111 85),(R (R (R Z2138 u44 44) u46 46) u170 170),Z3325,(R u85 Z1111 85)⟩⟩,⟨⟨Z287,(R (R Z1443 u76 76) u124 124),(R u110 Z2476 110),Z4038⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1655 u128 128),Z2794,Z4146⟩,⟨(R (R Z957 u17 17) u23 23),(R u110 (R u101 Z1933 101) 110),(R u60 (R u57 Z3002 57) 60),(R (R Z957 u17 17) u23 23)⟩,⟨Z1201,Z2200,Z3559,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z1251 57),(R u110 (R u101 Z2310 101) 110),Z3866⟩,⟨(R u65 Z443 65),Z1529,(R (R Z2618 u49 49) u179 179),Z4064⟩,⟨(R u15 Z781 15),(R Z1761 u97 97),(R Z2858 u117 117),(R u15 Z781 15)⟩,⟨Z996,Z2031,Z3158,Z996⟩⟩,⟨⟨(R u65 Z116 65),Z1328,(R u110 Z2371 110),Z3944⟩,⟨Z479,Z1549,(R u60 Z2655 60),(R u53 Z4108 53)⟩,⟨Z819,Z1810,(R u57 Z2917 57),Z819⟩,⟨Z1040,(R u57 Z2067 57),(R Z3258 u128 128),Z1040⟩⟩,⟨⟨(R u12 Z161 12),Z1379,Z2414,Z4022⟩,⟨(R u12 Z516 12),(R Z1605 u79 79),Z2683,Z4129⟩,⟨Z924,Z1849,(R (R u121 Z2945 121) u122 122),Z924⟩,⟨(R u85 Z1157 85),Z2152,Z3417,(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R u85 Z1475 85),Z2541,Z4042⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1712,Z2798,Z4152⟩,⟨Z969,(R u101 Z1938 101),(R u57 Z3013 57),Z969⟩,⟨Z1213,Z2217,Z3613,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1221,Z2222,Z3645⟩,⟨Z401,(R u85 Z1490 85),Z2579,Z4049⟩,⟨(R (R Z666 u69 69) u79 79),(R (R Z1737 u33 33) u38 38),Z2838,Z4163⟩,⟨Z980,(R u101 Z1987 101),(R u121 Z3038 121),Z980⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1274 121),(R u110 Z2356 110),Z3902⟩,⟨Z459,Z1537,Z2639,Z4071⟩,⟨(R u15 Z786 15),Z1775,(R (R (R Z2885 u54 54) u64 64) u184 184),(R u15 Z786 15)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2045,(R u110 Z3192 110),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1340 u122 122),(R u110 Z2377 110),Z3951⟩,⟨Z502,Z1560,(R u60 Z2662 60),Z4115⟩,⟨Z883,(R Z1817 u97 97),(R (R (R u57 (R Z2929 u49 49) 57) u61 61) u185 185),Z883⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2096 121),Z3263,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z180,Z1391,Z2435,Z4027⟩,⟨(R u12 Z521 12),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2694 u124 124),(R u53 Z4135 53)⟩,⟨(R Z930 u81 81),Z1869,(R u57 Z2951 57),(R Z930 u81 81)⟩,⟨(R u85 Z1168 85),Z2187,Z3500,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1226,Z2260,Z3691⟩,⟨Z405,Z1512,(R Z2591 u122 122),Z4055⟩,⟨(R u110 Z710 110),Z1752,Z2842,(R u110 Z710 110)⟩,⟨(R Z986 u81 81),(R u101 Z1998 101),(R u121 Z3132 121),(R Z986 u81 81)⟩⟩,⟨⟨Z88,(R (R Z1309 u28 28) u154 154),(R u110 Z2362 110),Z3909⟩,⟨(R u12 Z470 12),Z1541,Z2644,Z4077⟩,⟨(R u12 Z790 12),Z1796,Z2901,(R u12 Z790 12)⟩,⟨Z1027,Z2051,Z3211,Z1027⟩⟩,⟨⟨Z141,(R (R Z1364 u28 28) u155 155),Z2388,(R u53 Z3955 53)⟩,⟨(R Z507 u76 76),Z1583,(R u60 Z2667 60),Z4120⟩,⟨(R (R Z904 u17 17) u22 22),Z1822,(R u121 Z2938 121),(R (R Z904 u17 17) u22 22)⟩,⟨(R u85 Z1107 85),(R u121 Z2109 121),Z3321,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z191 u76 76),Z1422,(R u110 Z2465 110),Z4033⟩,⟨Z532,Z1646,Z2791,Z4141⟩,⟨Z945,(R u101 Z1895 101),(R u57 Z2956 57),Z945⟩,⟨Z1182,(R (R Z2193 u44 44) u171 171),Z3547,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1235,(R (R Z2275 u76 76) u124 124),Z3794⟩,⟨(R u65 Z434 65),(R (R Z1521 u22 22) u29 29),Z2604,(R u53 Z4059 53)⟩,⟨Z777,Z1757,Z2852,Z777⟩,⟨Z992,Z2028,(R u121 Z3144 121),Z992⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1314 u28 28) u154 154),(R u110 Z2368 110),Z3916⟩,⟨(R u12 Z474 12),Z1545,(R u60 Z2649 60),Z4105⟩,⟨(R u12 Z795 12),Z1800,(R Z2909 u128 128),(R u12 Z795 12)⟩,⟨Z1037,Z2056,Z3251,Z1037⟩⟩,⟨⟨(R u12 Z156 12),Z1373,Z2409,Z4017⟩,⟨Z512,Z1592,Z2677,Z4125⟩,⟨Z921,(R (R Z1843 u44 44) u164 164),(R u121 Z2942 121),Z921⟩,⟨(R u85 Z1112 85),(R (R (R Z2140 u44 44) u46 46) u170 170),Z3327,(R u85 Z1112 85)⟩⟩,⟨⟨Z293,(R (R Z1444 u76 76) u124 124),(R Z2486 u128 128),Z4039⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1656 u128 128),Z2795,Z4147⟩,⟨(R (R Z959 u17 17) u23 23),(R u101 Z1934 101),(R u60 (R u57 Z3003 57) 60),(R (R Z959 u17 17) u23 23)⟩,⟨Z1202,Z2203,Z3560,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1256 u17 17) u29 29),(R u110 (R u101 Z2311 101) 110),Z3868⟩,⟨(R u65 Z446 65),Z1530,(R (R (R Z2620 u49 49) u55 55) u179 179),Z4067⟩,⟨(R u15 (R u12 Z782 12) 15),(R Z1763 u97 97),Z2859,(R u15 (R u12 Z782 12) 15)⟩,⟨Z999,(R (R Z2034 u38 38) u39 39),(R (R (R (R (R Z3179 u46 46) u54 54) u61 61) u64 64) u190 190),Z999⟩⟩,⟨⟨(R u65 Z117 65),(R Z1336 u122 122),(R u110 Z2372 110),Z3945⟩,⟨Z484,Z1550,(R u60 Z2656 60),Z4110⟩,⟨Z823,Z1811,(R u57 Z2918 57),Z823⟩,⟨Z1041,(R u57 Z2074 57),(R Z3259 u128 128),Z1041⟩⟩,⟨⟨Z173,Z1384,Z2416,Z4023⟩,⟨(R u15 (R u12 Z517 12) 15),Z1606,Z2685,Z4131⟩,⟨Z925,Z1865,(R u60 (R u57 Z2947 57) 60),Z925⟩,⟨(R u85 Z1158 85),(R u110 Z2156 110),Z3488,(R u85 Z1158 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u85 Z1482 85),Z2557,Z4043⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1726,(R Z2802 u117 117),Z4153⟩,⟨Z970,(R u110 (R u101 Z1939 101) 110),(R u57 Z3014 57),Z970⟩,⟨Z1215,Z2218,Z3632,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1222,Z2250,Z3647⟩,⟨Z402,(R u85 Z1493 85),Z2583,Z4050⟩,⟨(R (R Z668 u69 69) u79 79),Z1749,Z2839,Z4164⟩,⟨Z982,(R u101 Z1995 101),(R u121 Z3039 121),Z982⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1277 121),(R u110 Z2358 110),Z3903⟩,⟨(R u12 Z462 12),Z1538,Z2641,Z4072⟩,⟨(R u15 Z787 15),Z1785,Z2886,(R u15 Z787 15)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2046,Z3193,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),Z1341,(R u110 Z2379 110),Z3952⟩,⟨Z504,(R u15 Z1563 15),Z2663,Z4116⟩,⟨Z898,Z1818,(R u121 Z2935 121),Z898⟩,⟨(R u85 Z1103 85),(R u121 Z2100 121),Z3317,(R u85 Z1103 85)⟩⟩,⟨⟨Z183,Z1392,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R u53 Z4028 53)⟩,⟨(R u12 Z522 12),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2695 u124 124),Z4137⟩,⟨(R Z932 u81 81),Z1870,(R u57 Z2952 57),(R Z932 u81 81)⟩,⟨(R u85 Z1169 85),Z2188,Z3503,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨Z35,Z1227,(R (R Z2272 u76 76) u124 124),Z3696⟩,⟨Z406,Z1513,(R Z2592 u122 122),Z4056⟩,⟨Z718,Z1753,Z2849,Z718⟩,⟨(R Z988 u81 81),(R u101 Z2000 101),(R u121 Z3137 121),(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1310 u28 28) u154 154),(R u110 Z2365 110),Z3911⟩,⟨(R u12 Z471 12),Z1542,Z2645,Z4078⟩,⟨Z791,Z1797,(R Z2906 u128 128),Z791⟩,⟨Z1034,Z2053,(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),Z1034⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1365 u28 28) u155 155),(R u15 Z2389 15),Z3957⟩,⟨(R Z508 u76 76),Z1584,Z2670,Z4122⟩,⟨(R (R Z906 u17 17) u22 22),Z1825,(R u121 Z2939 121),(R (R Z906 u17 17) u22 22)⟩,⟨(R u85 Z1109 85),(R Z2112 u97 97),Z3322,(R u85 Z1109 85)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),Z1425,(R u110 Z2472 110),Z4034⟩,⟨Z554,Z1653,Z2792,(R u53 Z4142 53)⟩,⟨Z946,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u60 (R u57 Z3000 57) 60),Z946⟩,⟨Z1199,(R (R Z2194 u44 44) u171 171),Z3551,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1239 57),(R u110 (R u101 Z2304 101) 110),Z3823⟩,⟨(R u65 Z440 65),(R (R Z1525 u22 22) u29 29),(R (R (R Z2615 u49 49) u55 55) u179 179),Z4061⟩,⟨(R u15 (R u12 Z778 12) 15),Z1758,(R Z2855 u117 117),(R u15 (R u12 Z778 12) 15)⟩,⟨Z993,Z2029,(R u121 Z3150 121),Z993⟩⟩,⟨⟨(R u1 Z103 1),Z1325,(R u110 Z2369 110),Z3917⟩,⟨(R u12 Z475 12),Z1546,Z2651,Z4106⟩,⟨(R u12 Z796 12),Z1801,(R Z2910 u128 128),(R u12 Z796 12)⟩,⟨Z1038,Z2059,Z3252,Z1038⟩⟩,⟨⟨(R u12 Z158 12),Z1375,Z2411,Z4018⟩,⟨(R u15 (R u12 Z513 12) 15),Z1597,Z2679,Z4126⟩,⟨Z922,(R (R Z1844 u44 44) u164 164),(R u121 Z2943 121),Z922⟩,⟨Z1128,(R (R Z2141 u44 44) u170 170),Z3328,Z1128⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1445 u76 76) u124 124),(R u121 Z2516 121),Z4040⟩,⟨(R u12 Z566 12),(R Z1657 u128 128),Z2796,(R u53 Z4148 53)⟩,⟨(R (R Z962 u17 17) u23 23),(R u110 (R u101 Z1936 101) 110),(R u57 Z3011 57),(R (R Z962 u17 17) u23 23)⟩,⟨(R (R Z1205 u22 22) u23 23),Z2211,Z3599,(R (R Z1205 u22 22) u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1265 121),(R u101 Z2313 101),Z3896⟩,⟨(R u65 Z447 65),Z1532,Z2626,Z4068⟩,⟨(R u15 (R u12 Z783 12) 15),Z1765,(R (R (R (R Z2880 u54 54) u55 55) u64 64) u184 184),(R u15 (R u12 Z783 12) 15)⟩,⟨Z1001,(R (R Z2035 u38 38) u39 39),(R (R (R (R Z3180 u54 54) u61 61) u64 64) u190 190),Z1001⟩⟩,⟨⟨(R u65 Z118 65),(R Z1337 u122 122),(R u110 Z2373 110),Z3946⟩,⟨Z491,Z1552,(R u60 Z2658 60),Z4112⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1813 u97 97),(R u57 Z2921 57),(R (R Z824 u76 76) u79 79)⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),(R Z3260 u128 128),(R u85 Z1060 85)⟩⟩,⟨⟨Z174,Z1388,Z2420,Z4024⟩,⟨(R u15 (R u12 Z518 12) 15),Z1614,Z2686,Z4132⟩,⟨Z926,Z1866,(R u60 (R u57 Z2948 57) 60),Z926⟩,⟨(R u85 Z1159 85),(R u110 Z2161 110),Z3493,(R u85 Z1159 85)⟩⟩,⟨⟨Z353,(R u85 Z1484 85),(R (R (R Z2562 u49 49) u54 54) u178 178),(R u53 Z4044 53)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1732,(R Z2803 u117 117),(R u53 Z4154 53)⟩,⟨Z971,(R u101 Z1941 101),(R u57 Z3015 57),Z971⟩,⟨Z1216,Z2219,Z3633,Z1216⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
