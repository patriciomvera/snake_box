import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1950044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162395) (lf 57349) (lf 57349)) (node (lf 8117414155484147122316) (lf 126458199326806) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33539064504349) (lf 119311441666201)) (node (node (lf 92919001325701) (lf 3342673) (lf 92919001325701) (lf 92919001325701)) (lf 95119098552453) (lf 106115557105825) (lf 15504023779)) (node (node (lf 15944596496389) (lf 126454038577176) (lf 15944596496389) (lf 15944596496389)) (lf 1532077) (lf 8486430125394151096454) (lf 13429720636300764741676)) (node (node (lf 963857191877664902) (lf 13087703092) (lf 963857191877664902) (lf 963857191877664902)) (lf 106114751733905) (lf 15906480269) (lf 2023639))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1409392645) (lf 1409392645)) (node (lf 855771900802154638) (lf 16912449643) (lf 855771900802154638) (lf 855771900802154638)) (lf 103916399665309) (lf 14832853147)) (node (node (lf 86321394720901) (lf 3309923) (lf 86321394720901) (lf 86321394720901)) (lf 56628003282983) (lf 1613893) (lf 9003056068993060733092)) (node (node (lf 99516339626131) (lf 125354795368476) (lf 99516339626131) (lf 99516339626131)) (lf 11879686309) (lf 114912455598217) (lf 16040911055)) (node (node (lf 101715631349909) (lf 786486) (lf 101715631349909) (lf 101715631349909)) (lf 32988906012708) (lf 1712209) (lf 8389369917))) (node (node (node (lf 1543577607) (lf 3244349) (lf 1543577607) (lf 1543577607)) (lf 35736342700049) (lf 1564735) (lf 105181121531399715726917660)) (node (node (lf 927837190414786694) (lf 3187075) (lf 927837190414786694) (lf 927837190414786694)) (lf 22542605918217) (lf 125908377215173) (lf 7047274597)) (node (node (lf 7822230218758660702340) (lf 126454441230366) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3154436111) (lf 876623) (lf 130857723298000)) (node (node (lf 10404369013426501156891) (lf 138551351017536) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638307581975) (lf 14698602707) (lf 137455464202430))) (node (node (node (lf 22541666164743) (lf 3342661) (lf 22541666164743) (lf 22541666164743)) (lf 303139) (lf 12819226783) (lf 53332690001999)) (node (node (lf 1543675923) (lf 125353990062096) (lf 1543675923) (lf 1543675923)) (lf 128105521160329) (lf 56630687883271) (lf 15638241481)) (node (node (lf 47830836371463) (lf 11274731560) (lf 47830836371463) (lf 47830836371463)) (lf 35737416622121) (lf 6241787981) (lf 2023635)) (node (node (lf 33537051025429) (lf 116561655005256) (lf 33537051025429) (lf 33537051025429)) (lf 8254890043) (lf 9003002017000365523092) (lf 3178761)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 52229017165847) (lf 15301640288) (lf 52229017165847) (lf 52229017165847)) (lf 35738221977629) (lf 119311374549144)) (node (node (lf 110511187435657) (lf 3277149) (lf 110511187435657) (lf 110511187435657)) (lf 125905424130181) (lf 869299194305118368) (lf 55531981545509)) (node (node (lf 46730922074117) (lf 86871887822876) (lf 46730922074117) (lf 46730922074117)) (lf 128655344124076) (lf 40136939708425) (lf 15906676909)) (node (node (lf 13745439023113) (lf 12080382004) (lf 13745439023113) (lf 13745439023113)) (lf 1466419) (lf 6376005711) (lf 8389615675))) (node (node (node (lf 4630814725) (lf 3244331) (lf 4630814725) (lf 4630814725)) (lf 18144022470673) (lf 106115557138589) (lf 53332555817045)) (node (node (lf 918820095555379332) (lf 3244397) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540203047) (lf 46734143692805) (lf 56631493189671)) (node (node (lf 99516339658901) (lf 138548935098396) (lf 99516339658901) (lf 99516339658901)) (lf 11611185293) (lf 8560262142083443769540) (lf 16040714415)) (node (node (lf 119309428007049) (lf 1925174) (lf 119309428007049) (lf 119309428007049)) (lf 103915996995749) (lf 12396644407632502292552) (lf 139104127525053))) (node (node (node (lf 4765048839) (lf 3162431) (lf 4765048839) (lf 4765048839)) (lf 87046201075363972919820312) (lf 35738356211743) (lf 139103053766813)) (node (node (lf 44531361898505) (lf 3309947) (lf 44531361898505) (lf 44531361898505)) (lf 468396903785332744) (lf 117111747289221) (lf 7047274537)) (node (node (lf 30238247673875) (lf 11274616867) (lf 30238247673875) (lf 30238247673875)) (lf 7449468943) (lf 1695949) (lf 129757943038128)) (node (node (lf 102815008792731) (lf 14228676692) (lf 102815008792731) (lf 102815008792731)) (lf 34088551759894) (lf 51132995510293) (lf 211114554818624))) (node (node (node (lf 22541666230281) (lf 3260743) (lf 22541666230281) (lf 22541666230281)) (lf 1351717) (lf 35738356162593) (lf 52232641437727)) (node (node (lf 225194276496244755) (lf 86871619387416) (lf 225194276496244755) (lf 225194276496244755)) (lf 8560118005452542083208) (lf 118211393167559) (lf 1049465172316979368)) (node (node (lf 84023517438318590189256710) (lf 109962437656616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416572945) (lf 7315497029) (lf 2056371)) (node (node (lf 51131384602653) (lf 126457259802696) (lf 51131384602653) (lf 51131384602653)) (lf 8254873627) (lf 6308945990) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 52231030431759) (lf 16912449632) (lf 52231030431759) (lf 52231030431759)) (lf 68723570810909) (lf 8255152219)) (node (node (lf 7379454313395251101828) (lf 3211615) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 125906229436549) (lf 1597507) (lf 468429893160960036)) (node (node (lf 46732801187861) (lf 10469425180) (lf 46732801187861) (lf 46732801187861)) (lf 3288702989) (lf 468418346611163144) (lf 139104127590573)) (node (node (lf 13745371906056) (lf 15772057652) (lf 13745371906056) (lf 13745371906056)) (lf 3959873587) (lf 5302181903) (lf 16980599003))) (node (node (node (lf 13221568645) (lf 3178801) (lf 13221568645) (lf 13221568645)) (lf 35736342749209) (lf 139101174472861) (lf 53332555767885)) (node (node (lf 25840603750407) (lf 3162479) (lf 25840603750407) (lf 25840603750407)) (lf 127005338443943) (lf 55530505150469) (lf 495453140528185382)) (node (node (lf 117110136316053) (lf 10603642910) (lf 117110136316053) (lf 117110136316053)) (lf 15906218125) (lf 8560262142083443769480) (lf 16040960233)) (node (node (lf 7969822186296669536392) (lf 109964048269376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9002857885867424759972) (lf 14027448465) (lf 1139548160517701820))) (node (node (node (lf 13355786375) (lf 3309887) (lf 13355786375) (lf 13355786375)) (lf 106113677910173) (lf 11732417495893935505438) (lf 139103053652125)) (node (node (lf 2951695242168969052172) (lf 85771570872336) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 92919941079177) (lf 8412670172895966150788) (lf 57731139051561)) (node (node (lf 47830836387863) (lf 14227767331) (lf 47830836387863) (lf 47830836387863)) (lf 16040468655) (lf 1695939) (lf 8188084274)) (node (node (lf 120407194820755) (lf 15301640259) (lf 120407194820755) (lf 120407194820755)) (lf 106115288604825) (lf 50583239688212) (lf 3227907))) (node (node (node (lf 79791760533807327459983364) (lf 3244363) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 55528894308389) (lf 4362575921) (lf 53332690051105)) (node (node (lf 7748434236364146507923) (lf 10200989720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 483373) (lf 118210990497927) (lf 876643)) (node (node (lf 87421443301511) (lf 125355600674856) (lf 87421443301511) (lf 87421443301511)) (lf 106114751783057) (lf 14832771277) (lf 9224480056518695862450)) (node (node (lf 3394345040695296950284) (lf 14227865684) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 12685107355) (lf 1108004270019068102) (lf 3326223)))) (node (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (node (lf 3468267126628559273998) (lf 138553766936676) (lf 3468267126628559273998) (lf 3468267126628559273998)) (lf 95509714830349899516968988) (lf 8255135771)) (node (node (lf 42333143965709) (lf 3342687) (lf 42333143965709) (lf 42333143965709)) (lf 1026919682362613892) (lf 1614019) (lf 130307497435301)) (node (node (lf 83418980840616371454885892) (lf 109961632350236) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7315234853) (lf 110514274869385) (lf 1957999)) (node (node (lf 88520954929289) (lf 1597494) (lf 88520954929289) (lf 88520954929289)) (lf 12148170899) (lf 16040730831) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3326257) (lf 13221666949) (lf 13221666949)) (lf 35736342732825) (lf 139100905906333) (lf 68725987057693)) (node (node (lf 96216999387271) (lf 3285391) (lf 96216999387271) (lf 96216999387271)) (lf 126455515512999) (lf 97926681115943859833552900) (lf 9076843046387410583718)) (node (node (lf 117110136283269) (lf 116558836432926) (lf 117110136283269) (lf 117110136283269)) (lf 4228259887) (lf 745549) (lf 16040927409)) (node (node (lf 17044376608787) (lf 125357211287616) (lf 17044376608787) (lf 17044376608787)) (lf 9002857885867424645268) (lf 941365585509941392) (lf 137455464202430))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (lf 106113677893785) (lf 106115691307167) (lf 1135028616763637916)) (node (node (lf 7674638256168252850316) (lf 105562780467216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318121808009) (lf 56630687899719) (lf 128108608659625)) (node (node (lf 30238650327059) (lf 15435874339) (lf 30238650327059) (lf 30238650327059)) (lf 16040583343) (lf 1925339) (lf 2007251)) (node (node (lf 981886983952629915) (lf 1925187) (lf 981886983952629915) (lf 981886983952629915)) (lf 105565532782744) (lf 9003002018649834406084) (lf 3293443))) (node (node (node (lf 92919001325703) (lf 3178833) (lf 92919001325703) (lf 92919001325703)) (lf 88253503491431971867082756) (lf 106115691421857) (lf 436900847076114464)) (node (node (lf 46730922074131) (lf 116558433779736) (lf 46730922074131) (lf 46730922074131)) (lf 876591) (lf 127007486173319) (lf 1925347)) (node (node (lf 118208171532423) (lf 138549740404776) (lf 118208171532423) (lf 118208171532423)) (lf 11879686313) (lf 15906480325) (lf 16443547861)) (node (node (lf 6936696433977169445004) (lf 15772319828) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227824150620029082) (lf 1108004270018969750) (lf 3211543))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 8117414157133615890572) (lf 14362173526) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570860085) (lf 119311307448473)) (node (node (lf 110511187370117) (lf 3178845) (lf 110511187370117) (lf 110511187370117)) (lf 125905692598437) (lf 106115288670369) (lf 1053968771944571074)) (node (node (lf 29139004497941) (lf 10201423896) (lf 29139004497941) (lf 29139004497941)) (lf 1925293) (lf 8486466157489704943750) (lf 13429788191944845393964)) (node (node (lf 963857191810515078) (lf 109963242962996) (lf 963857191810515078) (lf 963857191810515078)) (lf 12953460905) (lf 8707854109071898083468) (lf 16577781975))) (node (node (node (lf 4630618117) (lf 3326247) (lf 4630618117) (lf 4630618117)) (node (lf 855771350710796430) (lf 16913358972) (lf 855771350710796430) (lf 855771350710796430)) (lf 139100906021045) (lf 14698569883)) (node (node (lf 112709673787525) (lf 3342691) (lf 112709673787525) (lf 112709673787525)) (lf 30239321546759) (lf 46734412161093) (lf 9003074083391570215076)) (node (node (lf 117108525670547) (lf 126454307012636) (lf 117108525670547) (lf 117108525670547)) (lf 12685025453) (lf 128107668906181) (lf 16040911023)) (node (node (lf 119307817394325) (lf 15301640246) (lf 119307817394325) (lf 119307817394325)) (lf 32988906012692) (lf 53331750412361) (lf 68726792364093))) (node (node (node (lf 4764803079) (lf 3277117) (lf 4764803079) (lf 4764803079)) (lf 53328528744465) (lf 35738356244535) (lf 105181121517887267174711324)) (node (node (lf 927837191354318991) (lf 3195259) (lf 927837191354318991) (lf 927837191354318991)) (lf 26940786663433) (lf 117111478853765) (lf 57731273498697)) (node (node (lf 7822230220957885309060) (lf 10604077086) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7449468967) (lf 745539) (lf 130857723297968)) (node (node (lf 10404369013426366930962) (lf 13422362691) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 34088551858214) (lf 14430134419) (lf 1024097))) (node (node (node (lf 40134925950983) (lf 3162439) (lf 40134925950983) (lf 40134925950983)) (lf 319523) (lf 864796144299262110) (lf 53332690001951)) (node (node (lf 3422724115) (lf 126453501706256) (lf 3422724115) (lf 3422724115)) (lf 6789194545579406164104) (lf 98530627489893313900199942) (lf 15638241449)) (node (node (lf 47832447049751) (lf 105564391079976) (lf 47832447049751) (lf 47832447049751)) (lf 26941189333009) (lf 7315529805) (lf 2023603)) (node (node (lf 51131384569883) (lf 117661166649416) (lf 51131384569883) (lf 51131384569883)) (lf 4228341787) (lf 9003002018649834291348) (lf 3326217)))) (node (node (node (node (lf 1106053) (lf 3211553) (lf 1106053) (lf 1106053)) (node (lf 52231030448159) (lf 15435874400) (lf 52231030448159) (lf 52231030448159)) (lf 35738221912093) (lf 119311240331416)) (node (node (lf 110512261177481) (lf 3293533) (lf 110512261177481) (lf 110512261177481)) (lf 99517413499013) (lf 869299194305052832) (lf 59930162274341)) (node (node (lf 46732801155093) (lf 10469269532) (lf 46732801155093) (lf 46732801155093)) (lf 1417261) (lf 44535120437257) (lf 16980484301)) (node (node (lf 18143619768329) (lf 125356405981236) (lf 18143619768329) (lf 18143619768329)) (lf 3691421747) (lf 7449747535) (lf 8255135803))) (node (node (node (lf 2508919334607006007301) (lf 3260715) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 35736342749213) (lf 139101174472885) (lf 53332555816989)) (node (node (lf 918828891648401540) (lf 3260781) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628540137479) (lf 55530236715013) (lf 495453140528414790)) (node (node (lf 117108525703317) (lf 10603487262) (lf 117108525703317) (lf 117108525703317)) (lf 15906218149) (lf 7969930299079227113608) (lf 16040911055)) (node (node (lf 6789122479188201341064) (lf 16912449590) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 12396576851988690042896) (lf 1139548161054703836))) (node (node (node (lf 9597689991) (lf 3211583) (lf 9597689991) (lf 9597689991)) (lf 87046201075363972919820304) (lf 34638576148511) (lf 139103053717709)) (node (node (lf 26940249612297) (lf 3342715) (lf 26940249612297) (lf 26940249612297)) (lf 468400752277372936) (lf 125908377182341) (lf 57731273269289)) (node (node (lf 47830433718291) (lf 12080021539) (lf 47830433718291) (lf 47830433718291)) (lf 4058562945784431820814) (lf 1679555) (lf 1007715)) (node (node (lf 120407194837147) (lf 14362894422) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703145) (lf 6174711876) (lf 3162371))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 40133852274697) (lf 40133852274697)) (lf 29140078370853) (lf 4362592305) (lf 12913153249393756454942)) (node (node (lf 10134659219) (lf 10200834072) (lf 10134659219) (lf 10134659219)) (lf 8560118009301034123400) (lf 127007486189767) (lf 1925227)) (node (node (lf 84023517546408279781031942) (lf 116559507521576) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11215908654132681342992) (lf 5167947789) (lf 1859795)) (node (node (lf 33537050976269) (lf 15772221512) (lf 33537050976269) (lf 33537050976269)) (lf 4501284810151336230938) (lf 6308945942) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 2287540397372235497486) (lf 126459138850916) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 68723570745373) (lf 6241869851)) (node (node (lf 7379454317793297612932) (lf 3244383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 810742502202318980) (lf 565315) (lf 486445941139210276)) (node (node (lf 46732801122309) (lf 105563585773596) (lf 46732801122309) (lf 46732801122309)) (lf 7315267629) (lf 468418346611146760) (lf 130307497500845)) (node (node (lf 17593863946248) (lf 138550545711156) (lf 17593863946248) (lf 17593863946248)) (lf 3691405331) (lf 7449862223) (lf 16980598971))) (node (node (node (lf 11074117765) (lf 3211569) (lf 11074117765) (lf 11074117765)) (lf 53328528793625) (lf 103915996946589) (lf 68725987057749)) (node (node (lf 9961593105863934074886) (lf 3211631) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 127004935774343) (lf 55531042021381) (lf 131407277777095)) (node (node (lf 99516339626117) (lf 105563719991326) (lf 99516339626117) (lf 99516339626117)) (lf 8707709976289488437388) (lf 8560262142083443753096) (lf 16040960209)) (node (node (lf 7969822190145161576584) (lf 116561118134336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9002857885867424759956) (lf 14027432137) (lf 9335178535360133824700))) (node (node (node (lf 13355835527) (lf 3326271) (lf 13355835527) (lf 13355835527)) (lf 88521357598865) (lf 11732412989545260630046) (lf 1135028616763703500)) (node (node (lf 2951695242168969035784) (lf 86871082516496) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 128104447402149) (lf 1630279) (lf 7047028777)) (node (node (lf 30238247673863) (lf 14362001443) (lf 30238247673863) (lf 30238247673863)) (lf 12819226791) (lf 1794255) (lf 2023669)) (node (node (lf 120409073901723) (lf 15302418532) (lf 120409073901723) (lf 120409073901723)) (lf 105565532881064) (lf 121510599237843) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 3260747) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 55528088969221) (lf 4362477601) (lf 6510338129)) (node (node (lf 1220629) (lf 105563317338136) (lf 1220629) (lf 1220629)) (lf 876589) (lf 127007083520135) (lf 1007723)) (node (node (lf 118208171548823) (lf 126455112319016) (lf 118208171548823) (lf 118208171548823)) (lf 12953460911) (lf 15906513101) (lf 16980549861)) (node (node (lf 3394471143134332141580) (lf 125358553464916) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 12819325107) (lf 972895731106496662) (lf 3178773)))) (node (node (node (node (lf 1409359877) (lf 3162407) (lf 1409359877) (lf 1409359877)) (node (lf 7010483411371519295630) (lf 15435915366) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557187765) (lf 549490837760466970)) (node (node (lf 9887797121270329483268) (lf 3162467) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1026919682631049348) (lf 1630403) (lf 9003074085041039229124)) (node (node (lf 86321931657363) (lf 116558702215196) (lf 86321931657363) (lf 86321931657363)) (lf 4094009357) (lf 119311039013063) (lf 1648378493627318350)) (node (node (lf 101715631349911) (lf 13422362678) (lf 101715631349911) (lf 101715631349911)) (lf 1482805) (lf 16040714439) (lf 8389615709))) (node (node (node (lf 13221798021) (lf 3277107) (lf 13221798021) (lf 13221798021)) (lf 53328528777241) (lf 7084401006900703232156) (lf 68725718556749)) (node (node (lf 113809185431687) (lf 3309935) (lf 113809185431687) (lf 113809185431687)) (lf 126455515504774) (lf 117111747322053) (lf 9076870068535266164902)) (node (node (lf 6641530511650192507012) (lf 117658348077086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719375) (lf 876621) (lf 16040730801)) (node (node (lf 32437673631771) (lf 126456722931776) (lf 32437673631771) (lf 32437673631771)) (lf 34638307680295) (lf 14430150867) (lf 16779231422))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106113677893777) (lf 12953575599) (lf 1135028616360984732)) (node (node (lf 7674638256168252850312) (lf 109960827043856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101716168319113) (lf 47833655336967) (lf 15638257865)) (node (node (lf 47830836371475) (lf 1925155) (lf 47830836371475) (lf 47830836371475)) (lf 16040452239) (lf 1053962173398220994) (lf 2007219)) (node (node (lf 981886983818403986) (lf 1925315) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 8117540287063797563540) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 3211601) (lf 110511187370119) (lf 110511187370119)) (lf 88255274378863047984037892) (lf 106115691389089) (lf 1859683)) (node (node (lf 29139004465171) (lf 117657945423896) (lf 29139004465171) (lf 29139004465171)) (lf 876603) (lf 127008023044231) (lf 2056427)) (node (node (lf 711652314142883974) (lf 12080037940) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751766673) (lf 13758931085) (lf 16443547829)) (node (node (lf 8117288054694580748428) (lf 138552693194836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1548349) (lf 1108003719927611542) (lf 3227927))))) (node (node (node (node (node (lf 548869) (lf 3277083) (lf 548869) (lf 548869)) (node (lf 1302559) (lf 15772336214) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 119311374647496)) (node (node (lf 110512261111941) (lf 3195229) (lf 110512261111941) (lf 110512261111941)) (lf 99517145063557) (lf 7121298999747529801888) (lf 1876069)) (node (node (lf 46731190542357) (lf 15771828248) (lf 46731190542357) (lf 46731190542357)) (lf 1532079) (lf 1646665) (lf 16980484325)) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (lf 11879653521) (lf 1695823) (lf 2056315))) (node (node (node (lf 2483200005) (lf 3162411) (lf 2483200005) (lf 2483200005)) (lf 1318945) (lf 139100906021021) (lf 1126020867820241050)) (node (node (lf 95118293082253) (lf 3178861) (lf 95118293082253) (lf 95118293082253)) (lf 56628540153895) (lf 55530505183301) (lf 9003074085041038983332)) (node (node (lf 117110136283283) (lf 10469859356) (lf 117110136283283) (lf 117110136283283)) (lf 15906250925) (lf 119310502109321) (lf 1958095)) (node (node (lf 119307817394313) (lf 15435874358) (lf 119307817394313) (lf 119307817394313)) (lf 29140413874196) (lf 53331750395977) (lf 563017030879117372))) (node (node (node (lf 2617434119) (lf 3309885) (lf 2617434119) (lf 2617434119)) (lf 53330676293657) (lf 35738356244511) (lf 139103053766869)) (node (node (lf 927837191354310790) (lf 3219847) (lf 927837191354310790) (lf 927837191354310790)) (lf 26940786647049) (lf 125907571875973) (lf 57731273498665)) (node (node (lf 1237015) (lf 15771877406) (lf 1237015) (lf 1237015)) (lf 4228243471) (lf 876635) (lf 130857723101360)) (node (node (lf 10404369013426501148690) (lf 13423370312) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34088551858198) (lf 14698569875) (lf 1024065))) (node (node (node (lf 22541666164741) (lf 3211591) (lf 22541666164741) (lf 22541666164741)) (lf 417827) (lf 1581121) (lf 53332689936415)) (node (node (lf 1812127763) (lf 138548129792016) (lf 1812127763) (lf 1812127763)) (lf 8560118009301034123428) (lf 98531217785703672605851654) (lf 128108474212521)) (node (node (lf 47832446984199) (lf 11274838056) (lf 47832446984199) (lf 47832446984199)) (lf 35737416605737) (lf 5436448781) (lf 2056419)) (node (node (lf 33537319477269) (lf 13422559304) (lf 33537319477269) (lf 33537319477269)) (lf 8254906427) (lf 1761367) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 1204357) (lf 1204357)) (node (lf 52228882882575) (lf 876640) (lf 52228882882575) (lf 52228882882575)) (lf 33538661785629) (lf 1794139)) (node (node (lf 110512261243017) (lf 3342685) (lf 110512261243017) (lf 110512261243017)) (lf 125906229502117) (lf 869299194036617376) (lf 486445941139456068)) (node (node (lf 29139004465157) (lf 92369446043676) (lf 29139004465157) (lf 29139004465157)) (lf 3288703013) (lf 468418346611163204) (lf 16980484269)) (node (node (lf 18143619751945) (lf 126455917625396) (lf 18143619751945) (lf 18143619751945)) (lf 3959857203) (lf 6375989319) (lf 13946297033705294348346))) (node (node (node (lf 10000343173) (lf 3309867) (lf 10000343173) (lf 10000343173)) (lf 53328528793629) (lf 106115557073053) (lf 68725718605909)) (node (node (lf 918828892453707908) (lf 3309933) (lf 918828892453707908) (lf 918828892453707908)) (lf 88859811120685952352403462) (lf 55531042086981) (lf 495453140528414758)) (node (node (lf 99516071190661) (lf 92369580261406) (lf 99516071190661) (lf 99516071190661)) (lf 12684992653) (lf 8560226109437932765320) (lf 16040911023)) (node (node (lf 7969714099905612644488) (lf 12885450816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 12396644407632502292496) (lf 1139548161054703804))) (node (node (node (lf 10134560903) (lf 3244351) (lf 10134560903) (lf 10134560903)) (lf 87046201075363972919787536) (lf 34638307647519) (lf 121510330736797)) (node (node (lf 2951623176328392572936) (lf 3211649) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 468400752277356552) (lf 7822338331541218279556) (lf 7047258185)) (node (node (lf 17044108140551) (lf 442403) (lf 17044108140551) (lf 17044108140551)) (lf 11879702695) (lf 1794253) (lf 1007667)) (node (node (lf 120407060603027) (lf 786499) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703129) (lf 6174711828) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 3162443) (lf 40134926016521) (lf 40134926016521)) (lf 55528357437477) (lf 4362592289) (lf 12913148743045081579550)) (node (node (lf 12013707411) (lf 92369177608216) (lf 12013707411) (lf 12013707411)) (lf 8560118009301034107016) (lf 113812943986823) (lf 893035)) (node (node (lf 87421443301523) (lf 117659019165736) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783081) (lf 7315628109) (lf 1859763)) (node (node (lf 51129237020685) (lf 138551887888456) (lf 51129237020685) (lf 51129237020685)) (lf 12819341499) (lf 5839044630) (lf 3244303)))) (node (node (node (node (lf 1597587) (lf 3260709) (lf 1597587) (lf 1597587)) (node (lf 3468132018089646800910) (lf 15301697636) (lf 3468132018089646800910) (lf 3468132018089646800910)) (lf 95507501207548606221221916) (lf 8255168603)) (node (node (lf 1155085) (lf 3277151) (lf 1155085) (lf 1155085)) (lf 1026919682631073957) (lf 581699) (lf 125909316706469)) (node (node (lf 83417800140907063963435012) (lf 10469531676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4094009381) (lf 114912455614661) (lf 139104127393965)) (node (node (lf 17593863929864) (lf 12885426230) (lf 17593863929864) (lf 17593863929864)) (lf 92484965266054652776169490) (lf 6375989263) (lf 2056411))) (node (node (node (lf 13221601413) (lf 3244337) (lf 13221601413) (lf 13221601413)) (lf 53328528793617) (lf 139100905971885) (lf 53332555767837)) (node (node (lf 9961593105864873598982) (lf 3244399) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 127005338427527) (lf 97926090784102505085681668) (lf 9076870068535266394310)) (node (node (lf 117108525670533) (lf 13087522846) (lf 117108525670533) (lf 117108525670533)) (lf 1433647) (lf 647245) (lf 16040960177)) (node (node (lf 7969822190145161560200) (lf 117660629778496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9002839869819446395028) (lf 14027432081) (lf 1139544861982818492))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (lf 106113677910169) (lf 106115691405471) (lf 995415378645057692)) (node (node (lf 6493974569610265067656) (lf 98965710602256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101716705222823) (lf 47834058006599) (lf 15638257893)) (node (node (lf 47830433718279) (lf 786467) (lf 47830433718279) (lf 47830433718279)) (lf 16040452263) (lf 1925327) (lf 2056437)) (node (node (lf 120409073868947) (lf 15436636262) (lf 120409073868947) (lf 120409073868947)) (lf 105565532881048) (lf 121510599237829) (lf 3260675))) (node (node (node (lf 92918464454791) (lf 3293515) (lf 92918464454791) (lf 92918464454791)) (lf 55528894341157) (lf 292768064666468384) (lf 6510338081)) (node (node (lf 15944596496403) (lf 13087473688) (lf 15944596496403) (lf 15944596496403)) (lf 385059) (lf 127008023109831) (lf 1941739)) (node (node (lf 118207768879239) (lf 11275165736) (lf 118207768879239) (lf 118207768879239)) (lf 11879702673) (lf 14027432077) (lf 16980549845)) (node (node (lf 121506840682645) (lf 126458065109076) (lf 121506840682645) (lf 121506840682645)) (lf 12819325083) (lf 1108004270019068054) (lf 3227925)))) (node (node (node (node (lf 2483101701) (lf 3211559) (lf 2483101701) (lf 2483101701)) (node (lf 720663361889681550) (lf 15772467302) (lf 720663361889681550) (lf 720663361889681550)) (lf 106115557187741) (lf 14832853203)) (node (node (lf 9887797121271134814221) (lf 3195235) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1368103) (lf 1728707) (lf 9003074085041039229092)) (node (node (lf 99516071190675) (lf 117658213859356) (lf 99516071190675) (lf 99516071190675)) (lf 7315365933) (lf 119310502125705) (lf 1648378493627121710)) (node (node (lf 119307817394327) (lf 14227767350) (lf 119307817394327) (lf 119307817394327)) (lf 29140480991253) (lf 13893165199) (lf 8389615677))) (node (node (node (lf 7231862348606289805445) (lf 3309875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35736342732817) (lf 9298023808194401632412) (lf 51132995575837)) (node (node (lf 96217938927759) (lf 3342703) (lf 96217938927759) (lf 96217938927759)) (lf 1384489) (lf 125907840344261) (lf 9076870067985174806694)) (node (node (lf 7822122132367603810436) (lf 10603986974) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449485359) (lf 647235) (lf 15906709681)) (node (node (lf 50029859676187) (lf 12885778496) (lf 50029859676187) (lf 50029859676187)) (lf 34638307680279) (lf 14698586323) (lf 16779165886))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (lf 106113677861009) (lf 12953575583) (lf 53332690034775)) (node (node (lf 7674638256168252833928) (lf 116557896908816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128105521160357) (lf 56629748359175) (lf 15638257833)) (node (node (lf 47832446984211) (lf 16912449571) (lf 47832446984211) (lf 47832446984211)) (lf 8781505959783715618958) (lf 1679437) (lf 2056439)) (node (node (lf 981886983952621714) (lf 16912449603) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228358203) (lf 9003002018649834406036) (lf 3326211))) (node (node (node (lf 110512261111943) (lf 3244369) (lf 110512261111943) (lf 110512261111943)) (lf 88255274414894044026257412) (lf 106115691323553) (lf 6913040483)) (node (node (lf 46731190509587) (lf 10201333784) (lf 46731190509587) (lf 46731190509587)) (lf 10994736881380318609442) (lf 8486466157489772093634) (lf 1941613)) (node (node (lf 963857191877664914) (lf 105565196386356) (lf 963857191877664914) (lf 963857191877664914)) (lf 12953460909) (lf 15906611405) (lf 16443416757)) (node (node (lf 8117414157133615939732) (lf 14362083414) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026805) (lf 119311441764553) (lf 3277079))))) (node (node (node (node (node (lf 155655) (lf 3326235) (lf 155655) (lf 155655)) (node (lf 34636831121431) (lf 138552827412566) (lf 34636831121431) (lf 34636831121431)) (lf 35738221977645) (lf 119311374647448)) (node (node (lf 92919001391241) (lf 3244381) (lf 92919001391241) (lf 92919001391241)) (lf 125906229469349) (lf 869299194305118384) (lf 59930162520133)) (node (node (lf 29138736029701) (lf 138548666662936) (lf 29138736029701) (lf 29138736029701)) (lf 1925295) (lf 44535120453701) (lf 15906676941)) (node (node (lf 18143619768341) (lf 117659824472116) (lf 18143619768341) (lf 18143619768341)) (lf 12953460881) (lf 5436465223) (lf 8389615707))) (node (node (node (lf 4630683653) (lf 3195179) (lf 4630683653) (lf 4630683653)) (lf 18144022470681) (lf 106115557138605) (lf 1810525)) (node (node (lf 112711552868493) (lf 3195245) (lf 112711552868493) (lf 112711552868493)) (lf 56627600613383) (lf 55531042054213) (lf 1892455)) (node (node (lf 86321931657349) (lf 15771861020) (lf 86321931657349) (lf 86321931657349)) (lf 12684992677) (lf 119311039013001) (lf 1958063)) (node (node (lf 119309428072601) (lf 876598) (lf 119309428072601) (lf 119309428072601)) (lf 32988905898004) (lf 53331750363153) (lf 139104664527069))) (node (node (node (lf 4764917767) (lf 3326269) (lf 4764917767) (lf 4764917767)) (lf 87045020344130017658339344) (lf 35738356211759) (lf 121510733455517)) (node (node (lf 1187857) (lf 3277179) (lf 1187857) (lf 1187857)) (lf 468400752277372964) (lf 125908377247941) (lf 7047274569)) (node (node (lf 17044108140563) (lf 138549069316126) (lf 17044108140563) (lf 17044108140563)) (lf 7449600047) (lf 12175328519692063703106) (lf 130857454665904)) (node (node (lf 87421711769747) (lf 14227767363) (lf 87421711769747) (lf 87421711769747)) (lf 30239925518358) (lf 1744981) (lf 794689))) (node (node (node (lf 40134925950981) (lf 3227975) (lf 40134925950981) (lf 40134925950981)) (lf 811043) (lf 4362592317) (lf 52232909938719)) (node (node (lf 3422740499) (lf 85772107743256) (lf 3422740499) (lf 3422740499)) (lf 8560081976655523119240) (lf 98531217821735768159698950) (lf 15638012073)) (node (node (lf 84022336846697872777953286) (lf 13087604776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 26941055115281) (lf 6241755205) (lf 2056403)) (node (node (lf 51129505521685) (lf 125357748158536) (lf 51129505521685) (lf 51129505521685)) (lf 3959840795) (lf 52232641372183) (lf 3195149)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 52231030431767) (lf 1925216) (lf 52231030431767) (lf 52231030431767)) (lf 68723570810925) (lf 6376104027)) (node (node (lf 6198790635083801870468) (lf 3162463) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 125905692565637) (lf 869298094524989600) (lf 486445941139456036)) (node (node (lf 46731190509573) (lf 98966515908636) (lf 46731190509573) (lf 46731190509573)) (lf 4094042157) (lf 468414498119122952) (lf 15906480301)) (node (node (lf 17593863946260) (lf 12080472116) (lf 17593863946260) (lf 17593863946260)) (lf 3557187603) (lf 7449731143) (lf 2072827))) (node (node (node (lf 11074084997) (lf 3326251) (lf 11074084997) (lf 11074084997)) (lf 18144022437905) (lf 139101174472877) (lf 51133398294557)) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (lf 96218610196615) (lf 46734412128261) (lf 468430992672604198)) (node (node (lf 117108257235077) (lf 98966650126366) (lf 117108257235077) (lf 117108257235077)) (lf 15906349229) (lf 8560262138234951729288) (lf 16040714415)) (node (node (lf 7969822190145161576596) (lf 13087801408) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 6936804533563976614036) (lf 14027448521) (lf 1139548161054572732))) (node (node (node (lf 11208302727) (lf 3277119) (lf 11208302727) (lf 11208302727)) (lf 88521357631641) (lf 11732417495893935570990) (lf 139103053717661)) (node (node (lf 2951695233922430500872) (lf 3342721) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 97318121824421) (lf 8412634141899923931268) (lf 7047258153)) (node (node (lf 30238650343447) (lf 12885426211) (lf 30238650343447) (lf 30238650343447)) (lf 12819243183) (lf 1925325) (lf 811059)) (node (node (lf 120409073885339) (lf 1597536) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 5704810516) (lf 3195139))) (node (node (node (lf 40134926082057) (lf 3195211) (lf 40134926082057) (lf 40134926082057)) (lf 29139809902597) (lf 35738221944865) (lf 6510338141)) (node (node (lf 14161240211) (lf 98966247473176) (lf 14161240211) (lf 14161240211)) (lf 385069) (lf 127008023060679) (lf 909419)) (node (node (lf 118207768879251) (lf 11275075624) (lf 118207768879251) (lf 118207768879251)) (lf 11879702697) (lf 14027432133) (lf 1728691)) (node (node (lf 51131384569877) (lf 117661971955796) (lf 51131384569877) (lf 51131384569877)) (lf 12685107379) (lf 51682885550102) (lf 3260687)))) (node (node (node (node (lf 106662426886276) (lf 3309861) (lf 106662426886276) (lf 106662426886276)) (node (lf 3468267126628559306766) (lf 15772450916) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 95509714830349899919622172) (lf 6376087579)) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (lf 1026915284316102788) (lf 811075) (lf 128108474179749)) (node (node (lf 83418980732527781374738436) (lf 13087506460) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3020201997) (lf 128106595147973) (lf 9298226494919463764140)) (node (node (lf 88520954929301) (lf 548918) (lf 88520954929301) (lf 88520954929301)) (lf 12550840499) (lf 14027448519) (lf 2056379))) (node (node (node (lf 11074183301) (lf 3260721) (lf 11074183301) (lf 11074183301)) (lf 18143888220177) (lf 139100905971869) (lf 53332555702301)) (node (node (lf 87420906365063) (lf 3260783) (lf 87420906365063) (lf 87420906365063)) (lf 95668787273862) (lf 97926681079912863791333380) (lf 9076870068535266394278)) (node (node (lf 117110136348821) (lf 109961766567966) (lf 117110136348821) (lf 117110136348821)) (lf 3288719399) (lf 630851) (lf 16040927441)) (node (node (lf 1269787) (lf 12885688384) (lf 1269787) (lf 1269787)) (lf 9002857884217955877012) (lf 14027399313) (lf 16779231470))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (lf 106113677910161) (lf 12953575611) (lf 1135028616763703452)) (node (node (lf 7674638247921714299016) (lf 9664118800) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101716168335497) (lf 56630151028807) (lf 128108608659657)) (node (node (lf 47832447000599) (lf 15301640227) (lf 47832447000599) (lf 47832447000599)) (lf 12819226767) (lf 1794243) (lf 2007267)) (node (node (lf 981871590655615122) (lf 876611) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716906541208) (lf 121510330671253) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 3342667) (lf 110510650499207) (lf 110510650499207)) (lf 55528894275589) (lf 106115691421873) (lf 6510321697)) (node (node (lf 29138736029715) (lf 109961363914776) (lf 29138736029715) (lf 29138736029715)) (lf 483375) (lf 118211393151111) (lf 1958123)) (node (node (lf 118208171532435) (lf 15771959336) (lf 118208171532435) (lf 118208171532435)) (lf 106114751766697) (lf 14832738501) (lf 16980549813)) (node (node (lf 121508719730837) (lf 14227955796) (lf 121508719730837) (lf 121508719730837)) (lf 16845856923) (lf 9076770979996205891734) (lf 3277077)))) (node (node (node (node (lf 4630585349) (lf 3227943) (lf 4630585349) (lf 4630585349)) (node (lf 855771900802187414) (lf 138553901154406) (lf 855771900802187414) (lf 855771900802187414)) (lf 139101174472891) (lf 16846135515)) (node (node (lf 9887797121271134789636) (lf 3228003) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 30239724216359) (lf 1859779) (lf 8707908163813707907236)) (node (node (lf 117108257235091) (lf 10469769244) (lf 117108257235091) (lf 117108257235091)) (lf 7315234829) (lf 119311039013061) (lf 1958119)) (node (node (lf 88520954912905) (lf 14362001462) (lf 88520954912905) (lf 88520954912905)) (lf 33538661720085) (lf 16040714383) (lf 68727731888189))) (node (node (node (lf 1105927) (lf 3178813) (lf 1105927) (lf 1105927)) (lf 53328528777233) (lf 9298010295745849426076) (lf 68725718556701)) (node (node (lf 96217938911367) (lf 3252619) (lf 96217938911367) (lf 96217938911367)) (lf 26940786663461) (lf 112713432342661) (lf 1908841)) (node (node (lf 7822230220957885309074) (lf 125354929586206) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4228243495) (lf 745551) (lf 15906513073)) (node (node (lf 10404368998033204142098) (lf 15772155968) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 14295916691) (lf 16510730430))) (node (node (node (lf 22541129293831) (lf 3293509) (lf 22541129293831) (lf 22541129293831)) (lf 725166411895472272) (lf 12819325087) (lf 53332690034719)) (node (node (lf 1204243) (lf 9664462864) (lf 1204243) (lf 1204243)) (lf 128104447385737) (lf 56630687948871) (lf 128108608430249)) (node (node (lf 30238650327047) (lf 98967321215016) (lf 30238650327047) (lf 30238650327047)) (lf 1450033) (lf 5436448837) (lf 2023651)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 4094124083) (lf 9002984002601856041108) (lf 3350935))) (node (node (node (lf 110510650499205) (lf 3293521) (lf 110510650499205) (lf 110510650499205)) (lf 99517413531813) (lf 106115557171361) (lf 106993846205060452603936802)) (node (node (lf 46732801122323) (lf 125354526933016) (lf 46732801122323) (lf 46732801122323)) (lf 1433773) (lf 7896134315035445444742) (lf 68726792429613)) (node (node (lf 963853893275631750) (lf 12080144436) (lf 963853893275631750) (lf 963853893275631750)) (lf 11879686289) (lf 14832738445) (lf 2023655)) (node (node (lf 8117414157133615939724) (lf 125358687682646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026781) (lf 119311441764505) (lf 3293463))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a23c6c6f30f19 0x19842f44a2589b2 0x1d6c1dc4a2789be 0x4cc14283af875e) (w 0x115c22d83089453 0x1ed43aa87b09457 0x1ed633185ee8f63 0x28b61c5810b0745)) (q (w 0x10a4517c3cd0765 0x28ce3c085f09463 0x28d6357874f078d 0x1a9251bc10b031d) (w 0x63a34fc69f0eae 0x2ec06b46a582ae 0x1eda05dc55b015a 0x133a51cc7610ece))) (q (q (w 0x17642ee87050072 0x16f43ba87910f56 0x178c3ac85da9477 0x178e1c583c48bb7) (w 0x1e3c3d54a3d82c6 0x1e042fa4a3f8eea 0xeca521c1731483 0x17b2522c3b705b6)) (q (w 0x1d842fc4a4782c6 0x130c2ef45f38be6 0x40c1d145f98272 0x1ed2525c4091493) (w 0x1c144c547b582a2 0x1c144f94a4d9326 0xf344b14a4f93f6 0x11641844a51879e)))) (q (q (q (w 0x19f4355445588aa 0x29563c787ae94a7 0x21ba52bc72706b9 0x22e44554a59918a) (w 0x95449e48ab9112 0x29762158a5494b7 0x10ac52fc77714a9 0x298e230830894c3)) (q (w 0x29964f2860313e1 0x27f2533c5bb1481 0x16a534c9e50c02 0x11743dd4a6b89e2) (w 0x26c437289b894db 0x1c1434d4a6f92c6 0x26c430189b294e3 0x29d6372869a94e7))) (q (q (w 0x23c44ca83d112c1 0x29e627786b894ef 0x186630c83e90389 0x23ca53dc2f70389) (w 0x29f652888ed0796 0x1eb253fc4bb0bb1 0x13c42f94a818f1e 0x1f5e3eb87ee9507)) (q (w 0x24223f7c6c11411 0x1fe40b34a8584b2 0x86e127821a950f 0xc22544c7630765) (w 0xf444864a8b86ee 0xd041e14a8d9226 0x12ec2ed4a8f868a 0x2a461c1848e8977))))) (q (q (q (q (w 0xe9210ec24f0439 0x1c143d84a938716 0x1f6e3ed87fe952b 0x1d6e3ad87690f59) (w 0x29444be83d112bd 0x1ddc3ba89848fff 0x20b444b8874952f 0xc2254cc2fd0a8e)) (q (w 0x10bc37b8a9b8e4e 0x2a763d68743083e 0x2a7e09283990765 0x5a550c383090d) (w 0x9fc1d74aa389e2 0x2a9e3938742954b 0x1dd43d74aa98e0a 0x1ddc21587ae9557))) (q (q (w 0x95422e848c955b 0xbf43ef882e955f 0x964094897c905f 0x13c43c085f69563) (w 0x2ad62dd85dc9567 0x244c4878a611251 0x28ac2434ab19562 0x2ae6215827f156f)) (q (w 0x1eba55dc74f0d21 0xc2255ec4370eee 0x58c4964abf8f26 0x1fee45f87fa9583) (w 0x2b0e4bd83cf12c1 0x15be297856f0a61 0x1ec2562c3210611 0x2af2563c6510e16)))) (q (q (q (w 0x2b2e3278ac98f1e 0xbb2551c49b1545 0x9644db4acd8706 0x2b46127893c959f) (w 0x1892569c6fd0f61 0x20b417e4ad58f22 0x1b7c15982ea905b 0x17140e6862495af)) (q (w 0xddc13f82ec8b8b 0x1c341bc874895b3 0x96409481b495b7 0x24d649a801695bb) (w 0x1b9c176832b0e85 0x1b9c1c182ea95bf 0x964218848e95c3 0x12ee32684ba95c7))) (q (q (w 0x1eda572c4c10d41 0x22fc3e84ae78f1e 0x2bae004882915d3 0x2bb621184350611) (w 0x151c0048ae910e1 0x2bbe1c583a095d3 0x1892578c8bf10e1 0xeca579c1cb0c92)) (q (w 0xe2c1e14af587f6 0x109421c830895ef 0x1f763ef87dc8873 0xb1a3efc39901e1) (w 0x1e443b84af984e2 0x2bf608885cc95f7 0x129c4d84aff8c6a 0x1c3c2ad4b019372)))))) (q (q (q (q (q (w 0x126c3a387430b2e 0x1d1c19287409607 0xc22582c7410e2e 0x10b422a4b078f2e) (w 0x2c26128848f091a 0x243a585c4a70b95 0x9442444b0d820a 0x1f4c3e88008961f)) (q (w 0xd4c1a684868fa3 0x1d1c2b987168fa7 0x1b4428747178e86 0x2c4e0e4821e9623) (w 0x2c4258ac0690325 0x129c4c54b1180de 0x5140c74b179306 0x2c6e15883089633))) (q (q (w 0xbf2575caeb05f9 0x1d3c1e148299052 0x21c64388546963b 0xc2258fc41b0611) (w 0x1892210c4330842 0xeca219c7950396 0x42c1d24b21864e 0x2c360858b0c9647)) (q (w 0x1a72592c389076d 0x53c1e44b278e22 0x91411d89129653 0x1f343e580089657) (w 0x1f3631a85cc8f97 0x55c2f64b2d9252 0x2c1e37d8b06965f 0x2cc613082651645)))) (q (q (q (w 0x64a599c4a10b95 0x95c2424b3582a6 0x2ce622483c8966f 0xf2259dc78f0f71) (w 0x5444984b3d8882 0x2d061c583c6967f 0x6525a1c4cb0d41 0x1b441644b45820e)) (q (w 0x23044004b4784e2 0x2d2626585da9003 0x17325a5c45f0f81 0x16ec2fa4b4d81e6) (w 0x151c52c8890969f 0x1e5c5a54a598cda 0x2c7e2138b1e9697 0x1a3a5a8c5bb0bbd))) (q (q (w 0x2d561d28b538e9e 0x2d5e3a385730e85 0x12342448371163d 0x12243888a2a96b3) (w 0x2d6e3c7842b0f5a 0x1eb43b483210761 0x18fc2e64b5d864a 0x6ec0de8a9896bf)) (q (w 0x2d8e396830896c3 0x2c7a5b2c5c10be1 0xc225b3c42b1446 0x21625b4c41d085a) (w 0xa5c1d84859918a 0xed25b5c301072e 0x2db609681b5005e 0x1eb25b7c3730919))))) (q (q (q (q (w 0xd342464b718dfa 0x2dce2138b1f08aa 0x1224247837b08a9 0xdc405e835c96eb) (w 0x109c58f8b7308aa 0x1da41d94b7396ea 0x189c07987af16ef 0xfe25bcc5cb0b9e)) (q (w 0xbc1d74b7b8392 0x1b244f44b7d805a 0x15415b4b7f8da6 0x1eb25c1c3531703) (w 0x1eb45114b858e0a 0x2e2626c85ec970f 0x2b125c5c0f3075d 0xe5c2478ac5869e))) (q (q (w 0x177a1dcc3b30772 0x1d943dc4b8d8262 0x2e463bf86bd171f 0x2e4e3ab876d0761) (w 0x2e563ab876d0769 0x2e5e3be85bb1719 0x225ccc3510f71 0x1b428947dd8fba)) (q (w 0x2e7605b80da9737 0x2e7e3bd82910769 0x1ab25d0c7190f71 0x2c841da4ba38cfa) (w 0x3400581829643 0x2e862208ba0974b 0x13645d3c67d0d5d 0x2eae58387b89753)))) (q (q (q (w 0x177c5d6c4c1052d 0x440be4baf876a 0x1154246417d8302 0x44005813c8303) (w 0x10bc20f8308827b 0x2ece0888b5e9763 0x10fe17f8305087d 0x177a5dac6810d69)) (q (w 0x1c9c5834bb78062 0x216a5dcc7bf0f76 0x2bc625b854715e2 0x1c7c5a58a631771) (w 0x58c4d54a638efe 0xdf42474b4b928e 0x1d943514bbb884e 0x117c3dd4bbd8f56))) (q (q (w 0x1eb25dfcb070612 0xecc1dc87690dea 0x1efa1dcc42b0912 0x26923dec7bd0eba) (w 0x28623dfc94102c6 0x60a5e0c9ed094e 0xca414b41838732 0x126c2814bc38066)) (q (w 0x13f624d84fc8a07 0x1a0a280c49b0a01 0x126c27f4683893e 0x134624c84d089ff) (w 0x133a266c4990999 0x17fc5cb44cf8932 0x28c60948a30972f 0x1c02381c6ed0e05))))))) (q (q (q (q (q (q (w 0x98c15647018dda 0xe561328394855b 0x12da25cc4930971 0x125427144b78926) (w 0x139e24a84e689c7 0x9e2272c49509c9 0x1bbc38e427984c2 0x12d624984b48e3b)) (q (w 0x19fa38dc6ef0e35 0x98413d467f8de2 0x9f6130827c84f7 0x2b5a56ec3cd15b9) (w 0xf2c56c4ad780fa 0x2b963bc8ae495b3 0x2d0a593c773164d 0x1df45c64b438ef2))) (q (q (w 0x2ea63618ba8971b 0x2ef25e2c1631671 0x10d45ae4bbd8ee6 0x2b7e1bc8ade96bb) (w 0x2652181c3031605 0x95c5ba4b0382ae 0x28ee2ab8a3a96eb 0x2d6a5b9c25716e5)) (q (w 0x4c05d4b5b8ee6 0x2de63bb8b788177 0x223ecc7d90011 0x1f5400447cf8f9e) (w 0x1f5641282fc8013 0xbf2412c82705f9 0x20ec1ca42fd9056 0xe5641e8394904f)))) (q (q (q (w 0x151a415c86d0a8d 0x21cc2a3483b90de 0x21b643a8546907b 0x19fa2a3c8770a8d) (w 0x228c33f486f913e 0x21d644e867e90e7 0x19fa43bc8a10cfd 0x231c3c6467f9136)) (q (w 0x2276465878c9137 0x1e3244fc8c30f19 0x2304424478d9192 0x206e460881a9093) (w 0x223a431c8c110c5 0x2304458488f9182 0x1f5646087d49143 0x19fa415c8c11055))) (q (q (w 0x23143f3467f9182 0x204646288108fcf 0x229a442c8c51109 0x23143e748a3918a) (w 0x209646288248f9f 0x21d241dc8c51075 0x231444f4875918a 0x1fd645f87f4913f)) (q (w 0x207a409c8bf1025 0x22fc42d481f917e 0x219e45f886690b7 0x2052437c8bf10dd) (w 0x22e445b48159172 0x217645c885c914f 0x21a241bc8b9106d 0x22e400448699172))))) (q (q (q (q (w 0xbf645c82fc8013 0x217a41ec8b91079 0x225c43f485f912e 0x222e44b888a90ff) (w 0x21b23ecc8970fb1 0x2154429486d912e 0x1fc642a87f090a7 0x201a40cc8551031)) (q (w 0x2154411480790aa 0x1f8e42a87e29047 0x20e2423c855108d 0x276c00b483990aa) (w 0x15462a8801690ab 0x5a24ec49d002d 0x124400b44998932 0x126e24d80168923))) (q (q (w 0x5a24fc49f002d 0x155c00b454b8a96 0x225e4b380168aaf 0x5a458c9d3002d) (w 0x272400b48b7938a 0x22fe4d780169173 0x5a460c9df002d 0x266400b48c39396)) (q (w 0x231e4ea8016918b 0x5a464c8f5002d 0x260400b48cb939e 0x5e48b801691eb) (w 0x156a00ac0150ab5 0x4c2ad400f801e 0x156e13388728027 0x19fa439c26710ed)))) (q (q (q (w 0x99c43a467f84ce 0x21be133886e90eb 0x28ea43bc77716b9 0xf2c55c49178a9a) (w 0x2ee00580ba92cf 0x1a4a4c0c27116a9 0x2aec1d0499984e2 0x130429949af84e2)) (q (w 0xbc14b49c58dc2 0xf124e4c3b51642 0x1eba4e5c44902c6 0xe641da49cf865e) (w 0x15a454c49d3850e 0x1a3c34886ed0626 0x260c26c898c93ab 0x277e38f874293b7))) (q (q (w 0xd642314a3b8dba 0x2ae63c78ae70f76 0x2aee334866710d9 0x262a5aac2850769) (w 0x27b25aec9830d9a 0x1a325e3ca190d9a 0xac45834bc98942 0x28ec3dc86b70e12)) (q (w 0x1b8c340877f0e3e 0x2f3622d848c9797 0x3525e7c3890789 0xec25e8c34f06ae) (w 0x2dac1cb8bd3806e 0x21dc1a7830916d7 0x21de1dc848f0912 0xebc5eacbc30405)))))) (q (q (q (q (q (w 0x2d4e5a983c497af 0x2afa5ecc1050329 0xc963d887af064a 0x2afe15082a715d5) (w 0x21da5edc78f0f75 0x2f3a43bc42b0eee 0xcac14b4bcf829e 0x1da41d883b3006e)) (q (w 0xeca5eec7b10f5e 0xc225b5c39716d6 0x3721b8c37b06e2 0x9a45e182cd00ba) (w 0x5243e8437b857a 0x2f8615286ac97bf 0x17da072c0e5037d 0xa945d14be38ece))) (q (q (w 0x2dee1cb8b7a97cb 0x2f9e0c983c10595 0x2baa5f4c14915d1 0x9841634beb8722) (w 0x17045794bed84c6 0x5dc0784af38f22 0x4840e383990b86 0x71e314854682ef)) (q (w 0x23825f7c1050b99 0x1ff2470c93f04ae 0x24425f8c16b0012 0x1af25f9c8d704b6) (w 0x54c3ee4bf589de 0x6540c9810901f2 0x52407c818e97ef 0x19403087dc97f3)))) (q (q (q (w 0xf125fbcbf917ee 0x2ff60a48bfb8726 0x2f6a5ffc6290b95 0x189c5694c018f02) (w 0x301637e8a809807 0x124c24b89d10d1a 0x301e22e893093a3 0x302607c8147031d)) (q (w 0x1d42605c14f031d 0x189c5a64c0d8d0e 0x30463c987ae981f 0x3002609c0b70931) (w 0x243fb4c1588ba 0x30662bd80ac982f 0x1a3434782730969 0xedc01d84ce9837))) (q (q (w 0x17843b485fd0af2 0x4dc3d787b10bba 0x30762dd87770c9e 0x307e0a480f5031d) (w 0x29fa610c4e91465 0x3d43ec4a7f8c96 0x4c00a88be9847 0x62c1644c25801e)) (q (w 0x98c1328261078e 0x1bc25385128317 0x30a615183c6984f 0x286050807f01b9) (w 0x122a615c0771739 0x8ec4884c2d88ba 0x424259802a985f 0x64a015c27300ca))))) (q (q (q (q (w 0x255a618c061029a 0x30ce13082670d1e 0x64a5efc15317bd 0x9444694c3580de) (w 0x53c1e24c3784b6 0x2a0e0bc8a829873 0x30ee08480f90fa1 0x213a61ec0b71181)) (q (w 0x30fe1ee845105fa 0x287a620c67d0559 0x310e26984ef14a6 0x133a622c4410915) (w 0x80c2f0857b006a 0x1772623c77d026e 0x312e09b8c498bfa 0x16ec3be89131362))) (q (q (w 0x9f43ec8816989b 0x17e63be85f8989f 0x2302628c4930b95 0x5dc2db80a11856) (w 0x314e3868a809857 0x315617982f906d5 0x30020a6c14d15d1 0x2a043868c579456)) (q (w 0x316e1ec83ae98b3 0x1840c980450591 0x317e3868a2a98bb 0x24a44a38c2b11c9) (w 0x89411d82330486 0x31861288c2c9857 0xdac38188a31065 0x1c0a631c3130ac6)))) (q (q (q (w 0x158c632c82b114a 0xb22633c6ed0626 0x12d419b8c6980ca 0x22b441c885f06d6) (w 0x1a2c2b48703115e 0x1bb46324c6b8626 0x10ac60e893898cb 0x1c3422a848a98db)) (q (w 0x1bd42158c6d18df 0x31ce1898c6498e3 0x20c263ac2690591 0x1a4a63bc36b0faa) (w 0x20ac43c4c79804e 0x20ec24b8c1a90f3 0x31ee2d5887b10b2 0x1a4c3a782bf0785))) (q (q (w 0xc4c3814c7d8d1a 0x12d43ee886098ff 0x3012640c493004e 0x306a602c42b0eee) (w 0x228c63f8c7b0de2 0x31ee2d5887b10b2 0x320e2dd85fd0be9 0x32163c1871f15cd)) (q (w 0xb0c1e34c87934a 0x9c0ca4c898326 0x9cc03286931917 0x32360a481530f9e) (w 0x30cc60d874f1912 0x150c42c88a318fe 0x21662d58c7b10f6 0x31ee3e5883106d5)))))))) (q (q (q (q (q (q (q (w 0x2c42647c9a918b1 0x3152588c4950926 0x19b452c8895106e 0x32461348b2498ab) (w 0x32563478c938ea2 0x2bb264bc6f10d1d 0x26ea64cc6f706aa 0x2b9c38c871f17ca)) (q (w 0x109c5dc4c9b8f02 0x327e3a786ae993b 0x64c6448a1f0586 0x17c40a284d309de) (w 0x32862dd85fd1906 0x95c5dc84271859 0x23940a7894708ba 0x27b403785a70326))) (q (q (w 0x1e041af89ab1942 0x5360a68a589943 0x29662148c2d1261 0x328e19c83370791) (w 0x172a652c3390785 0x95c6164ca7895a 0x32ae38f87449953 0x1a4260bcc170231)) (q (w 0x26aa620c2c91882 0x11c3574c87990e 0x64c07c8bf1195b 0x1a3c16282bf032a) (w 0x274643867d0056 0x31fc3f38c5117de 0x19b2015c8331146 0x223c01585350a72)))) (q (q (q (w 0xcdc5d1402b9062 0xac1b5809d867a 0x54c644402b990e 0x31dc41983910f9e) (w 0x1c7c50f47e786d6 0x32c66008caf8f7a 0x10ac1db4cb388ba 0x251c65bc777196b)) (q (w 0x326c4e04cb99966 0x19408481949937 0x62463a8cb89977 0xf241c485cd01e6) (w 0xcf419b8be50786 0x326c65d87e70672 0xae0158bf918a2 0x315a63ac67d0d1d))) (q (q (w 0x326c6598947128a 0xc4c1868c75190e 0x30544954c578616 0x3152659c95d129e) (w 0x150429d854513ae 0xae62b8cb30056 0xcf419b8ba3190d 0x12b407c8ae89967)) (q (w 0x30c462885cb0b9a 0x2d9c1d74cbd9976 0x32f417c89d4997f 0x1d3c1c88c51058a) (w 0xbe60a78c890326 0xbe617c89a71979 0x31663bb842b18b1 0x32f64ad895d129e))))) (q (q (q (q (w 0x2e8c63f82bf18e9 0x274336871d0a72 0x330e2c986aa9983 0x2284662ccc10b1a) (w 0x20cc41888a3111e 0x223e33e809d06d6 0x1f4413984b10d21 0x3156336889318aa)) (q (w 0x14dc663cc7f18f9 0x54c3a78c550926 0xcdc5fe83c90786 0x228c41b836b0672) (w 0x20de3368891112a 0x228c6448c7f1919 0xdac63b88330722 0x306a62ac5390a86))) (q (q (w 0x22bc2738c7f0a22 0x9cc3ee886110d6 0x1bc6354c8d858a 0x332634786910592) (w 0xf0c0a9874f191a 0xce419b8bfd0792 0x32342a28c54991b 0x223c41b85430a72)) (q (w 0x6542888c808a87 0x1f3c13980650d26 0x322463f81530292 0x31dc41983911146) (w 0x22bc663483786d6 0x65428887dd1902 0x33245fe82c504e6 0xf241e181530e9e)))) (q (q (q (w 0x163441b8339066e 0x150c29a853d0a82 0x150e65e888f190e 0x65441bc06f0969) (w 0x223e3ee8c1710c2 0x223a62ac0651915 0x315429c861703e6 0x7cc29a888e9917)) (q (w 0x200c64581c50cda 0x31543ee87d11132 0x1d3c24b8c890292 0x321c62e868f0d26) (w 0xc44186830f18ea 0xac2a182f10626 0x1f72015ccbd0736 0x9cc0ca819301c2))) (q (q (w 0x315441b4311858a 0xcdc18886930592 0x151c42d883906d6 0xdaa2a1cc6510e2) (w 0x3843e888351966 0xb1413981950326 0x10ac2148928906f 0x1c743588c869073)) (q (w 0x20c443188a109c6 0x1bc1618cb306d6 0x310242dcc310326 0x1f3c40d80650962) (w 0x32cc1b588331062 0x150c41b885b028e 0x12c64d38cbd1862 0xc4c1868c75190d)))))) (q (q (q (q (q (w 0x1a3a258c9970962 0x1bc162869118d6 0x53c64481930e9e 0x197c33282f90962) (w 0x32f433986750056 0x32b2015c7c70f86 0x224c66242f9808a 0x1ff43fd88a3114e)) (q (w 0x38417c816b0ff2 0x321c33e8193032a 0x12c604f80cc82d7 0x150e33680b50a72) (w 0x150c29a85950961 0x1f4444c87e90fda 0x32ec628810517ee 0x64c0a48153032a))) (q (q (w 0x2d406644b180d2 0x22543e787d70042 0x110465845439122 0x3340f583eb0faf) (w 0x20a405a8cc10722 0x305c3f688a9116a 0x185c2a283670fa2 0xd8c2a1866d0c2a)) (q (w 0x2d43f888ae8fdb 0x8434980cd0e06 0x14e43f68273004e 0xd8c1b385430cda) (w 0x2774602868c8a87 0x31f23f6c493092e 0x1f444548c7f0fae 0x2f940668c810042)))) (q (q (q (w 0x16342c985950a22 0x12c43f685430a6a 0x65464d81530292 0x32f41cd816b0326) (w 0x5ae1b1836700d2 0x32ec0a38ca70299 0x532258c0690326 0x3340108c170132)) (q (w 0x64c0ca820d028e 0x269c4cb84b11862 0x5ac0348cbd0736 0x2660a781928043) (w 0x5ac32f86650042 0x19d4339802b00d2 0x30ba010c7c30f8e 0x64a015c22514b2))) (q (q (w 0xb1415f8837195a 0x19e4631868f061a 0x321c4cb867d013a 0xd7c4ca802b197a) (w 0x9cc0138690828f 0x65417c80e117e2 0x321c4cb867d0326 0xac0a38069197a)) (q (w 0x31ea015c35f132a 0x51e62b810901f2 0x11744a38c6d1211 0x2d4a0a6c8390916) (w 0xbc4189830d08a2 0x328c426883506d6 0x83661d85cc82d7 0x27045958acb1365))))) (q (q (q (q (w 0x53611d8225029a 0xdac22888491061 0xb241e3830d0722 0x8340c682a30792) (w 0x3144651816b0b9a 0x5ac0c385cc82d7 0xd7c121818b029a 0x1d3c631868e829b)) (q (w 0x64c6448ca3058a 0xe241348cb882d7 0xcdc04e83c30592 0x314464d81470672) (w 0x54c2e6818901e6 0x157c25a414782d6 0x1a4c2b18c7e8317 0x1f7445488610316))) (q (q (w 0x14dc42c418d8fa2 0x194162818d0a7a 0x10ac64a418d80de 0x8363a7874d0eee) (w 0x12c63e18ca113f5 0xdac19c8b250785 0xafc13987d1106a 0xc222a1c269061a)) (q (w 0x117422b845b128a 0x1bc43f3830b1802 0x318c349868f18aa 0x10ac2a182c9066e) (w 0x54c64d84b10eee 0x1f0c0a3816b0292 0x150e0ca80f30f8e 0x14f429b8b1110b1)))) (q (q (q (w 0x54c0a3818d0a86 0x1f0c0a6816b0292 0x318c61941478f8e 0x1f0c3e3814705ea) (w 0x63622083c2828f 0xbd64a38c611251 0x2a0429bc6f518bd 0x150e3bb8c010a7b)) (q (w 0xd7c64d883905ea 0x197e1f2845085eb 0xbd2339c71f0e8d 0x1a3217ac195020a) (w 0x10ac2a147ed8cfa 0x1f1c64d84b10a87 0x51c03482f50f86 0x1f1c015814d0cf2))) (q (q (w 0x9cc63c402b8f86 0x1f2c1888c68828f 0xeda0a6c8a5115e 0x274217ac77715da) (w 0x27744d687770856 0x1ddc2158a808623 0x14fc29c85aa8963 0x1ddc2158c8e8ff3)) (q (w 0x5aa418c9ab132a 0x53c0c9867900d2 0x8401582331062 0x1a4a010c7c70f86) (w 0x190a015c5670ada 0x1f4444480f901ea 0x31220b5c871107a 0x2fa464448378b76))))))) (q (q (q (q (q (q (w 0x1a4c3a786f118aa 0xac6398c330d1e 0x7b404f484998ba 0x216663787b083db) (w 0x216e1db87690f5d 0x2b4a447c7770856 0x22ba450c68d0856 0x228e3768c7f105e)) (q (w 0x466314862b0231 0x265e5108a611379 0x1f4406687e903d9 0x65407081530fce) (w 0x172464041ed8326 0x2b4e33b802093a3 0x1a32592cc4d1365 0x18dc60b4b538ada))) (q (q (w 0x1fdc08c85470c62 0x5240a987dd0012 0x216a08cc193032a 0x1c7c3de47f78eee) (w 0x1ef438c8be490b7 0x2fa64a3845d195e 0x53c0798c9b111e 0xb144188193032a)) (q (w 0x27ea5f8c62704d2 0x1df441b4c058efa 0x30be4f689fb106f 0xe4c03789d10d21) (w 0x32240c9818f0e9e 0x1062618c02b18ba 0x228c45783eb108e 0x184c308831318fe)))) (q (q (q (w 0x46442481470202 0xf0419b81950056 0x46661882c9077e 0x29845118a2b195d) (w 0x14442c881ed0616 0x31fc34989d10b46 0x189c4cb87d11152 0x30c40a4802b18ba)) (q (w 0xb241528337032a 0x31fc455864283db 0x7b465d81470202 0xe6c0ca81190a7e) (w 0x326c0158627132e 0x114417887e68233 0x1a3c3a783c30672 0x240a6884f18fe))) (q (q (w 0x46403280690586 0xac6188149029e 0x2b4c5f8883118ba 0x4660108627132e) (w 0x5364ae8a61129d 0x4644ee8a611359 0x860108627029a 0x1c7c36d84ef0d69)) (q (w 0x5362dd85e08233 0x1442010c7c70041 0x1bb464b41ed80de 0x1df42dd8c4a8c87) (w 0x271c48a89c30fcf 0x38460b48499622 0x22ae01d8498909f 0x242248ac7a30d25))))) (q (q (q (q (w 0x1f9e49b89390fce 0x20de4ce88371335 0x824e1c5a70a25 0x1c3414b40218f86) (w 0x2b4e0308b3493a3 0x22c2588c0250591 0x2cd600780150026 0x285c3e18c591431)) (q (w 0x843e389b917e3 0x30c6250814c8043 0x30ce13980650599 0x64c0ca8045109d) (w 0x20da427cbed0596 0x20de488899d026e 0x2302602c7771809 0x31064fd8c3b8272))) (q (q (w 0x26cc48984371839 0x1f0c4184c1d9382 0x96c6234c498f8e 0x16ec2ee85fd11b6) (w 0x1c7c35d4c4b8852 0x15ec2684c4d8f02 0x13bc10180a10a5a 0x96c2db83870db6)) (q (w 0x312c4f088dd13ea 0x305c1c983c7054a 0x2b4c1cd818f01e6 0x2dc45c4c558852) (w 0x4dc6254c5782ee 0xe1c63887b09897 0x94462588dd13f6 0x301462a814f0fce)))) (q (q (q (w 0x2ec24c4c559072 0x17643868791024a 0x1ebc2fc8a7f0bba 0x16dc1c385bb0f62) (w 0x234448d89290bfa 0x20e462a89271232 0x1740378069164a 0x2fb41cd8849109e)) (q (w 0x17ca424cc051866 0x12640c784f1028a 0x17742ec80f3024a 0x213e2dd85fd0bf2) (w 0x65428980f31861 0x213c4d8806f0b46 0x26f44d987d110e2 0x213e6028ad3135a))) (q (q (w 0x3014617ca5d185d 0x315652a89ec9863 0x16dc1c382571739 0x2e764728c41128e) (w 0x4946028c5514aa 0x2e744f64c419862 0x53c6208b9d8856 0x30c40798125031e)) (q (w 0x125c45089dc9883 0x29744fd48a18926 0x310262ecc0518b3 0x317402e806f00d2) (w 0x168c2734c41909e 0x1284289850f09cf 0x3cc152814d1862 0x317462081950596)))))) (q (q (q (q (q (w 0x213c45087cf10ca 0x21243158637183e 0x2fb461987c3180a 0x189c0108c4915a6) (w 0x2b244e0462b8f8e 0x212631386379226 0xc22427c6350c66 0x1c3406d848b06ae)) (q (w 0x1ec42db83870f26 0x266c46b8bf3157a 0x20e44d489ab1222 0x2fce02e806f00d2) (w 0x30c641c87f71355 0x3cc61882690599 0x213c3138bf3032a 0x18d431987c70042))) (q (q (w 0x2e4460484f8c56 0x288c1cb83990612 0x53c05b89468173 0x3cc090818f1182) (w 0x37405280b9076e 0xe1c050837b01b6 0x24a4472825b0b6e 0x2e6034805d1072)) (q (w 0xc22090c25103b9 0x295405c437b86e6 0x1bc620c83918aa 0x30f60bb8c3c9893) (w 0x85410c83e30385 0x30f44a3814f0cca 0xe1c05080db015e 0x2394438825b0b6e)))) (q (q (q (w 0x1ddc510892913da 0x17403780691892 0x2fe400488050fa2 0x2be5698cbb17da) (w 0x1d2c37883eb1051 0x6fc20c87030d1a 0x1724136829f077e 0x65416682cb029e)) (q (w 0x22a40578be70326 0x243e888051086 0x2fe45f688491142 0x18a44278ad31976) (w 0x18ac31986310c6a 0x189c010839b0f8e 0x28462b80da815f 0x2864f085b7070e))) (q (q (w 0x304a0dfcc4b11ba 0x17742ec80db024a 0x16dc1c385bb0bf2 0x2464468891b0bfa) (w 0x28448d41bf837e 0x2860df877d11ba 0x6fe02e806f0fce 0x278403b807f1171)) (q (w 0x856625817711ba 0x16ec2ee8125002d 0x246c2fe807f00ee 0x85610a891911a2) (w 0x27844fa86db14f1 0x8543a987570efa 0x1f9c0508837054a 0x2f5462d40a1853a))))) (q (q (q (q (w 0x36c1a68324842b 0x5e403b85b714d6 0x85409988bf016e 0x26c40bb8777086e) (w 0x26fc49988d91382 0x91411281851656 0x2162099c2430466 0x27ac46d8937070e)) (q (w 0xe1c615417793da 0x2ba10ac24311ca 0x1f0c60e40af8cee 0xc963e389b28433) (w 0x18ae3e18a551381 0x2b9a332c9bf1849 0x270457687810e4e 0x1f1c4df862b0f86))) (q (q (w 0x1f9e3e18c048c57 0x2acc46048378c56 0x1194418484994aa 0x212242cc7c3109f) (w 0x2e742dd8c550bfa 0x21640c78145029e 0x4e4079805d00d2 0x6543e18c2f024a)) (q (w 0x21263e18c2f01e6 0x212642487c318b1 0x251c3b1876914d9 0x53c13487f7076e) (w 0x3cc3fbc831059a 0x216623281950326 0x28ac450c7270f79 0x10ac2138b671446)))) (q (q (q (w 0x212403787c310b2 0x1f9e3f38021106e 0x270241bc55f0b95 0x1ddc424c7c70f86) (w 0x31045f9462b8c56 0x1174657485997de 0x20e43fb48db928e 0x64c0ca80f3020a)) (q (w 0x28aa3fbc46510b2 0x96c06e848b014a 0x216651188391252 0x20c246eca6d128d) (w 0x216253cc465029e 0x41447285b7070e 0x64c0c7805d00d2 0x27b446e8a7910b3))) (q (q (w 0x1fdc3a987550eee 0x1f9c05780210f86 0xa9427347f78c56 0xb2c613850f10d6) (w 0x30c44ee8ad317ee 0x9a413087c3111e 0x6545ec82cd01e6 0x18ac3fb806f094e)) (q (w 0xb2a273c0210fce 0x28659281bf0142 0x6fe11d82450431 0x311a10cc38711ad) (w 0x29544fd89290b76 0x6fc3e18c051072 0x89401080a10a0a 0x90c11982450476))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c09940a189ce 0x852099cb0b057a 0x1f0c41c817714be 0x90c119823b044a) (w 0x139c0508b0b0266 0x1bc434640a1815e 0x53c1e341338dda 0x2b9c392866482ef)) (q (w 0x26cc32586450f02 0x27b20dfc7c71092 0x20c460285430172 0x1d3c3eb83c28173) (w 0xb1c13687031836 0x7ca10ac8a510ae 0xbc418e831f038a 0x85416086930e06))) (q (q (w 0x1f2c3e888a51006 0x2f940308065183e 0x14fc2c984b509cf 0x307c3e588570a6a) (w 0x852315c06500c2 0xc7c0f94215974e 0xb043498703063a 0x14e430b84b5042a)) (q (w 0x229431584e30cda 0x1f2c432889110ae 0x2e41888c1f0f9e 0x1840328cbd1062) (w 0x7c41f181c4842b 0x1d3c1e383c30312 0x14fc2c584e683e3 0x1f2c42b818b0a6a)))) (q (q (q (w 0x1945f68061183e 0x1a3416081f0863f 0x1fe42b185650d26 0x200c0c5831f0b56) (w 0x1f2c3e8887b10ae 0x19e405c8c1f0f9e 0x8544188bed0622 0x2e6032806100d2)) (q (w 0x150c4fd8c8313d9 0x2e40c981450f02 0x2e63e187c7037e 0x19142fe8c210cc9) (w 0x26cc4d885bb0c96 0x2c120c5c7c71092 0x310c28b85770e32 0x1e042db85f10bbe))) (q (q (w 0x288c47285bb0bfa 0xf120f8c9fb13da 0x2f6c37e8441041a 0x83621587811502) (w 0x1a40a78c0503e2 0x177c2bb865883e3 0x63c07981f0842b 0x62c418814f0326)) (q (w 0x2e63e187c70172 0xb2c152854311b5 0x64a0c5c06f1062 0x1bc0df818b14f2) (w 0x843e387c30172 0x2652010c0a1015e 0x10d462940a19936 0x15f454040b98eee))))) (q (q (q (q (w 0x6fe1c483b28317 0x1f1c050c7c30141 0xc462a18be883e3 0x83218fc85913d9) (w 0x63c079831f0eee 0x213c5858311029e 0x2bc01081f10f86 0x8412280a08043)) (q (w 0x1f0c18888308143 0x2840108233048a 0x28600a849a8043 0x84057c7c71371) (w 0x2ee41be848a83e3 0x7c2106c45d04a2 0x2ba010c02117e2 0x1b3c5f880210d9e))) (q (q (w 0x2f242f040218042 0xd841b2882c815f 0xc465f28a0083e3 0x2b9c38c871f133e) (w 0x1f1c4da431f8d9e 0x1c6418844358042 0x1b3c18f87bd0efe 0x3c00988c28623)) (q (w 0x267a18fca05002a 0x281405c8a2b0622 0x10d44ff87c3140e 0x1dac35a40218042) (w 0x1b6c277871f0bf6 0x1ad45c18b8e8623 0x1e0c38f8c4d0622 0x2c845d7431189de)))) (q (q (q (w 0x17e43be8399024a 0x138e2dd85fa886b 0x2ee2273c1e10c35 0x1d2c3d245179456) (w 0xc4c186830f0d1e 0xdcc5158baa8a87 0x12ac287456386fa 0x162e33e86908acb)) (q (w 0xc4230bc2a50591 0x28e42f843118db6 0xe1c12b848a8c57 0x2f942c786ae8cdb) (w 0x1f5e152867d0d8a 0x1f9e36d871f16ad 0x133a3fbc71f0ac6 0x1fe62ee85df0aee))) (q (q (w 0x1eb2418c00d024a 0xd645df484f8f26 0x216605c8c0115ce 0xc24576870d0f59) (w 0x236e00988aa911f 0x2c7a53cc4611771 0x2dd45b98b5906b2 0xdf41bd4ab384ae)) (q (w 0x1bdc37d87b686f7 0x2d6605c8a2a964b 0x121a5b9c7690769 0x134c2fd4b7586f6) (w 0x2e3e1c3848e9707 0x28627484f10141 0x14ca5cec1250935 0x134429744bf897e)))))) (q (q (q (q (q (w 0xd5415b456f8ade 0x1a0a5d5c6b90d6a 0xc429446838df2 0x4942ef4baf8a62) (w 0x2f4e5e983b29793 0x1ee25b8c3fb16e1 0x192c51f4bd58e4e 0x11843dc4bd98e16)) (q (w 0x175c1db4be78e4e 0x2dd65b58b748baf 0x1eb45e989d10761 0x270a4e8c75d0ec6) (w 0x135c66149c380d6 0x53c22483c497d3 0x111c15483c297df 0x2fce15583c697e3))) (q (q (w 0x20b441487d917be 0x9e618c827897ef 0x2ce208cc7810231 0x4242e84b39829e) (w 0x166c2804bf98966 0x153432b4c138d66 0x1ddc1dc46578cb6 0x196e38287aa8773)) (q (w 0x306e3bf871f0ac5 0x307626c84a70a1d 0x25e260fc7070e91 0x1cd45404c258f86) (w 0x2cec3938bb1090e 0x30be03d849c9857 0x30c65dd8a2b0911 0x25ca61ec1630bd5)))) (q (q (q (w 0x6d2620c9690d8e 0x2eb2621c1af009a 0x215c25b4bad8986 0x2c8414b4c478f96) (w 0x1782625c3b51893 0x9642444c4d8b7a 0x315e3be83b298ab 0x3166384828d0d39)) (q (w 0x17da62dc6810d39 0x2d646154c5d8b76 0x317e2d087449857 0x10c4631c64f14a9) (w 0x52c0aa87dc98d3 0x2da2635c5470bd6 0x117424487bd06a2 0x1742584cb0904a2))) (q (q (w 0xaa45f54c6d894e 0x2fae1e483c517fa 0xf0a637c60f0b99 0x2a42638c26304ca) (w 0xfd45624c738796 0x1dc263cc48f0912 0xe42ee4c7b8d02 0xe644554c7d8bb2)) (q (w 0x63a455c3af0766 0x116c4504c878206 0x1ef41ad82209913 0x32366448bb09917) (w 0x173a647c2271815 0x130c2ed4c958216 0x12545234c97826a 0x1cac27586b4948f))))) (q (q (q (q (w 0xeba650c77f1937 0x1eda656c3cf050e 0x1ef2657c77f0e3e 0x3c2484cb18e4a) (w 0x1dcc5c24491802a 0x32ce1e68488970b 0xe8a63ccc79075d 0x1dec4e94cb98222)) (q (w 0x32f6138858a93a7 0x33064e687c313b9 0x75a662c7051501 0xa4a663c25904aa) (w 0x10c43d84cc98656 0x33361c18ae29997 0x6ba667c383155d 0x2340d84cd184aa))) (q (q (w 0x1dcc21887ae99a7 0x335e3a98a5499ab 0x336614383cb075d 0x2eaa66dc4c10bbd) (w 0xfd43dd4cdd89ea 0x31a63ba8c6899bf 0x1eb2670c4110745 0x1dcc3c78ce3885e)) (q (w 0x339e22083c499cb 0x2f9a672c71119c9 0x12542f64ce98f1e 0x33b61c58c3899d7) (w 0x177a677c23b0d49 0x1772678c5dd0aee 0x13d45194215842a 0xfde1fb8cde99e7)))) (q (q (q (w 0x337e2f880570be9 0xbaa67ac0550bed 0x336a67bc07907a2 0x1dd453f4cdb8ef2) (w 0x121253fc5bb0bfa 0x1ddc6154cf988aa 0x33ee2d785329857 0x33f62dd85ff1481)) (q (w 0x1c3452a87530a2d 0x1ec44ec87c7135a 0x2a0439a848a99ff 0x13cc2974d018f7a) (w 0x34163b9865a9a07 0xe8a42cc78110b1 0xe2c6704d078716 0x34262148cd899c3))) (q (q (w 0x196a685c3830e91 0x13042ed465b8f1e 0x170c0784d0d8262 0x343e0b7811d0732) (w 0x1242688c5bf0bb9 0x1c1442744918026 0x344e515848c909f 0x1d12248c9d90921)) (q (w 0x16fc66d4d15869e 0x34662cc87bc9a2f 0x346e3c184ef0d75 0x2e1268ec5c119bd) (w 0x10dc5c24d1f8f1e 0x28ac6584d218f1e 0x192c322870d0922 0x1dd44ec8a551502))))))) (q (q (q (q (q (q (w 0x34962d787469a47 0x16bc37084c10a51 0x1ca43a14d2789d2 0x34ae0ba85f29a53) (w 0x19642a985010be1 0x34643a24d2d99e2 0x1ea45d8837308b6 0x1244691872513b2)) (q (w 0x26b44ee86450c96 0x12464e687c70f86 0x189c24885cb138d 0xe2c65c44918926) (w 0x96409481fc938f 0x34363018d0c9a47 0x2734660849119fd 0x27643e389ad191a))) (q (q (w 0x2ad2248ccc1139a 0x17d255ac1310bfe 0x1dac34d4c8d8b82 0x1a84664869a9983) (w 0x345a664c7590ed6 0x1dcc32d411f823e 0x33fe1a1871c8cb7 0x34be098877d0769)) (q (w 0x34c601880390361 0x1dec143811d0769 0x34d619482929a67 0x14a45d7857909a1) (w 0x34de08586a4975f 0x2e143a183731761 0x5445c4d398e0a 0x34ee4fc8013001e)))) (q (q (q (w 0x2baa5bdc45f16f5 0x2fc41e3844301c2 0xe5c1d84d3d8786 0x2a2a6a0c2871a7f) (w 0xdbc1754a8b86da 0x1442814d438562 0x351629485330b36 0x1aea6a3c77f0d69)) (q (w 0x352638f86bb8efe 0x42c4898abd12f9 0xec1494d4b820a 0x353e21b89129a9b) (w 0x354607f81130fb9 0x3c00980151191 0x4943ef4d53920a 0x55c2f547df8b7e))) (q (q (w 0x355e1f683089aab 0x35663d787ab065e 0x356e1d781f5091d 0x2d926aec227190d) (w 0x1c4c3514b658f02 0x594614827a8e27 0x20b441487d91026 0xf1c02485ec84f7)) (q (w 0x161c2724d5f82ca 0x1df409c8b549ac3 0x358e3e3894e96ab 0x4626b2c6030bf1) (w 0x1c2c5404d678d02 0x2eae3c18baa9ad3 0xf1a6b5c76f0769 0xa345934d6d82ae))))) (q (q (q (q (w 0x35c612a84889adf 0x841ec842b1989 0x23ac4aa8777057a 0x25241e58d62998b) (w 0x336a662c955198a 0x33126b9c5bb0bfa 0x98c4a688eb1ada 0x1dfc59d4cc584ca)) (q (w 0xf346b14d6d8e3e 0x2dd2662c955198a 0x10ac2438b850706 0x2d64662877712b6) (w 0x25546b1878f12b6 0x331638c87bc96eb 0x25526b1c5790999 0x2dd44ae8d758f86))) (q (q (w 0x35de0a285fa96eb 0x10d26bcc71f0e2d 0x95467c44358b7e 0x1dec20d8d4099f3) (w 0x8dc0ca4d418796 0x35f62208c709af7 0x2eec58f8a2b16dd 0x13042f04b6f9862)) (q (w 0x1c946924bbb8ef2 0x2dd4598894a9863 0x1a6c3138b329663 0x1dcc38286810f56) (w 0x1b3c364895712b2 0x35f44a649598d7e 0x253c48582590916 0xd7c1fd84710222)))) (q (q (q (w 0x25645f683a1074a 0x1e146ba895d04c2 0x252c13382650ea2 0x99e59888eb16ea) (w 0x253c4a6846715ed 0x2dd44a5826307a2 0x119c62a894e92b3 0x2532233c3fb0882)) (q (w 0x25642338b3398e2 0xe841d281111216 0x2dd44a5826104ca 0x2cc447582671292) (w 0x6ac046860484cf 0x1c143d94467835e 0xd42bd84d10ee6 0x12842e586270406))) (q (q (w 0x193c485457b8b8e 0xfec1d049598f5e 0x98413282550916 0x2cc62208b751296) (w 0xd7c598846b129d 0x31561e88d709663 0x253c2048c631215 0x25241d083fb18aa)) (q (w 0x1dd41308b3117da 0x35d44ae826712a2 0x31c42208b751296 0x98c1e381631256) (w 0x1f1c4aa490b84ca 0x2cc63938bb092ab 0x256c3c78d39170a 0x25544a7890b0d7e)))))) (q (q (q (q (q (w 0x2fb2485cd7512ba 0x122c4a4835f0d9e 0x9941d083fb18aa 0x9545ba894b04c2) (w 0x25544a7890b12ae 0x58c4958c710882 0x23ac1328263078e 0xfec4ac4263929a)) (q (w 0x1e3c1d283a10206 0x1dd4130826504c6 0x35d44ae826712a2 0x300a130cb751296) (w 0x3cc549426387f6 0x984600895284cb 0x2e12130cb330882 0x10c456342678862))) (q (q (w 0x35d4130895c91d7 0x21ce24b887284c3 0x156a437c49710dd 0x125c33f455b892e) (w 0x125e24b88748cff 0x2ad208fc603023d 0x1b045d348758efa 0x24ae3608ba29217)) (q (w 0x213a4a4c3871951 0x1b746a1484f8ee6 0x25362148d229297 0x34ca4a7c5fd1a4d) (w 0x191448b4951879e 0x254e3608c74922f 0x309a418c77d1061 0x1dfc3fb49558da2)))) (q (q (q (w 0x255e3a989d08fef 0x356a4acc77717b9 0x1ddc447495b8852 0x4fc0068142911f) (w 0x50e1cc8950827f 0x20c24a8c6c517c9 0x153c3fb48318b7e 0x257631d8ca68fef)) (q (w 0x284a41bc561106d 0x172a4e8c6c90d9e 0x168c0318d51038e 0x984286850f0b4a) (w 0x18a43188546838f 0x169613886908b47 0x40613081011845 0x310246dc01511b5))) (q (q (w 0x1b0465e4ab596fe 0x2c2c13189989667 0x2baa5bac6cd135e 0xce41ee80e105f2) (w 0xf1c16383a50742 0x984152838b15ee 0xb1c18783a095d7 0x2bae152838b15d6)) (q (w 0xe2c575801b0749 0x2dfe1648aeb8922 0x9c433e82a50d8a 0x2f764a886ef174f) (w 0xb244a886ef15d5 0x2bae33e82a50d8a 0x1d425f2c8b50e39 0x9dc1d24bed8ab6))))) (q (q (q (q (w 0x308e1308c469807 0x2efa613c6270b99 0x15e43d84c4199d2 0x173c6a885a2988f) (w 0xf0a62ac2611616 0x1ab21efc3dd07be 0xcf619e8339163a 0x33c401d8697099d)) (q (w 0x2c76098877d171a 0xbc4e480790939 0x13643554c638ede 0x282c4a8896e98e3) (w 0x19f46384ca99342 0x348e0ab819098e3 0x320259aca171669 0x9840ca819301c2))) (q (q (w 0x52c26f8ae89a4b 0x2ba613085eb0bd2 0x20ec693c8910cd5 0x2e7609c8b9c9a67) (w 0x34e63c085c10bf5 0x151c6a1c62d0b95 0x9843ee8c231ab7 0x5741c983c69ae3)) (q (w 0x1f2c3f981149aeb 0xf3c2334d7d84c2 0x17a42c485109aff 0xc3413e4d8189aa) (w 0x36161b385ac9b07 0x42408580f9189d 0xb2c1648191061a 0x34ba627c26100de)))) (q (q (q (w 0x3126098877d1892 0xb8c58f82b11a59 0x9542408559174a 0x6d463e81b1042a) (w 0x1d8c040800b0efa 0xa141d784290856 0x2d543b78d650262 0xd543dc4d2d879a)) (q (w 0x2c7c37b87b89a5f 0x11e424082e31a5e 0xebc3b487630102 0xf345aa8131050a) (w 0x2a2c1aa82e29a5f 0x1ee26c3c6f7163e 0xe5c6c387690ec6 0xebc5aa8ba508ba))) (q (q (w 0x17fc69781ab050a 0xf3409880811a5a 0x126432c85e0850b 0x17825aac54b0aae) (w 0x288c5b74d2d899e 0x10ac1e687c31a5f 0x1f0c5b34d89833a 0x6ac24082e3055e)) (q (w 0xed43b78b5500f2 0x4c43be8143050e 0x10a42158285079a 0x16e43a24d8b9b12) (w 0x2c7c2a785550dea 0x97424082e3055e 0x2d5403c81ab1b0e 0x1df41da876f0732)))))))) (q (q (q (q (q (q (q (w 0x180c14283cd0262 0x361e214841b0856 0x318c0d584790f71 0x19642f087610b7e) (w 0x1bdc2a78559099e 0xf34098877d0df6 0x3636214842b0c06 0x16c359859b09f9)) (q (w 0xabc67b87b906b6 0x1ace3b08767093a 0xd6c39484fd00b5 0x252c15784fd8f7a) (w 0x180c3be86b316aa 0x2c7c214842b0bfe 0x106c1428d8d1516 0x6ac23c8d8b1b0e))) (q (q (w 0x1ace0988d89079a 0x7642a686211a59 0x1acc696c5bf0fbe 0x4c43be81ab04aa) (w 0x106c3018285079a 0x1ace6c58d890852 0x2d52696c77d1a59 0x318e098877d18c6)) (q (w 0x1e463181811a59 0x363454586b3034a 0x10a46c48d8b1b0e 0x4c4213842b0836) (w 0x1ace3018285079a 0x2e1e37a87c3170d 0x1acc1e683b30ed2 0xe0c55b877d0262)))) (q (q (q (w 0x4c435983af04fe 0x283c51546b3879a 0xe5c13f8a8b090e 0x4c43be83b3075e) (w 0x2ade3598a0f079a 0xabc64e877f09f9 0xa140988d2d1196 0x2c7c21485ff0c06)) (q (w 0x11e43598a0f0836 0x13f60d2819d156e 0x232c696c2af05c5 0x69427e8143050e) (w 0x2a2c58f8285079a 0x1acc5078ab70836 0x2a2c21383cd1a26 0x1acc5078ab70836))) (q (q (w 0x2a2c213818089fb 0x2adc27e82550836 0x6061e686b3141e 0xf341758cf718c5) (w 0xa1c214842b050a 0x120416c81b489fb 0x13f4046883085b3 0x60416c828705d6)) (q (w 0xc2216cc131079a 0x156403c8a8b1a5a 0x1dbc1cc821516aa 0x109c215841b0852) (w 0x4c43be83af076a 0x13f60c08285079a 0x1c5a359c49d16a9 0x8542ac830906aa))))) (q (q (q (q (w 0x10ac20d86b30b7e 0x9fc14382850efa 0x15456e82d3059e 0x4c427e82d10362) (w 0x60a167c181079a 0xb3c1d988ab172e 0x6d40d8825500aa 0xf34098877d05a2)) (q (w 0x2b820c1c4fd0302 0x177c24c84cf00f2 0xecc3b7839919e2 0xa141e681310efa) (w 0x60c27e82870302 0x2c743b08c9c850b 0xb7c0da847915c2 0x13f40c1828505b2))) (q (q (w 0x6060c083cd0262 0x60e469823f1211 0x60c116823511a1 0x1af437b8b628307) (w 0x5946be42858efe 0x2602167c15702ba 0xcb46ab42d18216 0x8740fd81fd06ae)) (q (w 0x274c41841fb843e 0x1642f9421d824a 0x1442f942d380aa 0x199c2f542d9809a) (w 0x21ac27242df82a2 0x10c08487dd09fb 0x9846048193031e 0x42425785ce8d67)))) (q (q (q (w 0x1394432883b0f9e 0x82c1e48bfd0092 0x17ac3338b2f0d66 0x64a257c26102a2) (w 0x2d82359c1510462 0x98455f483184c2 0x274e13089d491a7 0x223e5c2610f95)) (q (w 0x9843e7400984c2 0x1f7613087dc8f9f 0x1f623e8c2610fa1 0x98441647d984c2) (w 0x20be130882e905b 0x1f52414c2611051 0x98441247d584c2 0xbf613082fc904b))) (q (q (w 0x7c24eac2611531 0x98463b41f184c2 0x5ae130816a9533 0x320255bc261182d) (w 0x9844514abf84c2 0x2c761308c3e9147 0x2fda5aac26117bd 0x9845f54b6184c2)) (q (w 0x2f7e1308c6a96c7 0x35425f5c2611a79 0x98413d4bf784c2 0x9ee3ec882c84c3) (w 0x239260bc29d05c5 0x151a61fc9ed0b4e 0x15a43814c6397ee 0x19f465e868f18d7)))))) (q (q (q (q (q (w 0x1f2c3f04c7784e2 0x3c00988ca8fc3 0x151a640ca0f002a 0x29f45504c9d8fba) (w 0x254265ec46511da 0x24044788cf7998a 0x24145ac8d6d197a 0x1e3c5c288ff0856)) (q (w 0x96c2454cbd8856 0xf1c3a786ac9a27 0x2b9a69ec2a51a5b 0x28f44744d518f02) (w 0x355e220845d11e2 0x1952623c577188d 0x361e3d687b10f22 0x2cea6c4c2710749))) (q (q (w 0x40c48d4b319662 0xcc419782029b17 0x363e58d86ba9b1b 0x3be077862303b5) (w 0x5d416982d914d5 0xa3e147869e8c47 0x136426d8bf70ab5 0x2a1e3e78a869b23)) (q (w 0x35f26c9c151031d 0x19744384d9581c2 0x102465c4d978cc2 0x3f42518c9c9973) (w 0x13545af85cb021e 0x180c2ed4d9989b6 0xf126cdc4c3025e 0x367e1c58d9d82ae)))) (q (q (q (w 0x1af26d0c38312ed 0x1dfc5924da3853a 0x1bec3ba87ac964b 0x1f0c6404da58dea) (w 0x369e2ac85550a9e 0x1ad26d4c6d50d6d 0x13926d5c6b700b2 0x1eb26d6c87110ce)) (q (w 0x36be37a86fb0eee 0x11dc6d78da71445 0x36c615282ca88ef 0x36ce1c582a50785) (w 0x288a6dac4411352 0x36d46d04db79b4a 0x11dc4c88b25143a 0x6cc07581b488ef))) (q (q (w 0x1bd461387b0964b 0x2ca61528b28984f 0x21526d0c22f0325 0x2c9659281b302ea) (w 0x11dc6dac6f70f79 0x6d40978b2488ef 0x31266b28c48964b 0x36e61d18103124d)) (q (w 0xc1c5118b671b5d 0x36be26c850c860f 0x13f26ddc77f0f71 0x353434d44fd8fba) (w 0x1f1c5074dbd8d3a 0x242c2f383c89b7f 0xc5418e868e9b83 0x37166df89be9b87))))) (q (q (q (q (w 0x224298447788ee 0x9bc1664dc78c02 0x1c63f080709b93 0x1f8627081650bd9) (w 0x1bdc6e5c4410f79 0xa9464f83c29b9b 0xa946e08d54993f 0x374603782cc9b9f)) (q (w 0xe8267ac05919e9 0x9a41d34dd384d2 0x375e09581ae9bab 0x14026ecc2710741) (w 0x9c55b4ddb80a6 0x255428982a3044e 0x33b41e481930322 0x26a44a2814f17fa))) (q (q (w 0x27ac220845d00de 0x1b6c6dd8977142e 0x276437d8a3b0daa 0x1d142d087430d7e) (w 0x2ade23b86f50dee 0x36e61fd84311b71 0x42c6eec4a70b9d 0x27e40858c6c9bbf)) (q (w 0x36e43d88da50c4e 0xc1c4c889a90716 0x369c4f586f51446 0x1d0c37386e3142e) (w 0x369623b86f50dee 0x110422e8b291289 0x26a46d289771b6a 0x2d8255bcab7143a)))) (q (q (q (w 0x2adc4df4da581ee 0x9e43464905920a 0xe341d042798d22 0x2ade2538d42937f) (w 0x350e13683650599 0x1a4243cc8790b59 0x242a6d3c2730966 0x2412153c2a709c2)) (q (w 0x1bc28949059b7e 0x20a415187d09b73 0x52c0aa87dc9b7f 0x378e3c087b89bc3) (w 0x2cba6f2c6f70df6 0x1243ee4de78086 0x7061f181c09bd3 0x2d226f5c3fb075d))) (q (q (w 0x28f44a24b49826a 0x25166da844108ba 0x11dc37a86f70e85 0x1d2c3564db58d7e) (w 0x37be37387429bdb 0xc1a6f8c08901b5 0x26446e283078f86 0x5943e84df3941e)) (q (w 0x26a44a28df29beb 0x37ce3a987ac928b 0x6ca4a2c9451b89 0xd1c35641b38c0a) (w 0xafc1d04df7867e 0x1b5450b4df995ee 0x37141838a0e9bf7 0x28741388dfa860f))))))) (q (q (q (q (q (q (w 0x1d0c1c58db30742 0x11dc37a86f71352 0x25dc18389911b9a 0xa7413482e29bf7) (w 0x16e40438af70742 0x1d143a1838b0dce 0x26446fd83d11352 0x1bdc6e28dcd060e)) (q (w 0x11dc37a85550a9e 0x1e0c5fa4555920a 0x1bdc14e82a5143a 0x134c0e34bf58df2) (w 0x28744f586bd094e 0x36cc50b829d17ea 0x1d4c3b98c2715ee 0x37945c38a230882))) (q (q (w 0x1bdc37d89a90f86 0x283c4ec86f90dd6 0x15541fd8945140a 0x2dfa0e3c3071322) (w 0x36da375c2710cfa 0x283c0e389f90f86 0x71e4bb855507f6 0x288c12c86550f61)) (q (w 0x153c2e387c3091e 0x283c23b86f50ab2 0x71c1e8855507f6 0x375a23bcdc5120a) (w 0x10446db454f84b2 0x17fc2a78559924e 0x2514502847713f2 0xc1c4c8855507f6)))) (q (q (q (w 0x371448281c707a2 0x2c9412c85588a9f 0x20423b89f90bfe 0x153c0ba816f10aa) (w 0xc1c4c881c707a2 0x24142aa83fb1b8a 0x2bda0e3c945140a 0xb9a183c441053a)) (q (w 0x44c3e844778536 0x71e6da81c68a9f 0x155603081550321 0x10c2acc0490595) (w 0x17b443586f589ca 0x1bde03081890fba 0x17ac2f480471b29 0x9cc16646f98922))) (q (q (w 0x8c46c946fb8036 0xb2c15187ce90ab 0x163437a86f710ca 0x2cbc08480f90bd6) (w 0x172a37bc49102ae 0x13842f649059846 0x172a493cde10fba 0x21842a384b70c1e)) (q (w 0xf9e1f3861a928b 0x25de2568b530b95 0x1d424c8c7c51355 0xbee37982fb104e) (w 0x2e8c485858f0e39 0x22f463f8953057e 0x356a413c09d115e 0x1ab24d4c861096e))))) (q (q (q (q (w 0x10dc52a49d98e3a 0x27e6308875093d7 0x21c457484df1985 0x281600487d105f6) (w 0x20f641e88890c81 0x36c2ce80b70a05 0x181c29740b78a5a 0x1c7c3bf8ae6941f)) (q (w 0x287629f8640942f 0x1ca511c7c71341 0x3072592c5470fc6 0x1842ac4b5380de) (w 0x15666f087dd0bda 0x5aa5bfc6f105f5 0x136c41b81330c1e 0x4244aa84a71616))) (q (q (w 0x2adc272416b8b1a 0x1f745c3c86b0a8e 0x3076653854697eb 0x25446ba86ef1939) (w 0x190c41d4c27854a 0x13946ba88650582 0x12cc6f38c2709fa 0x348c6378567094e)) (q (w 0x163424885cd0b9e 0x330e0ab85eb165e 0x25443e8844717c9 0x2fd25f2c2a71b9e) (w 0x129c0b588370266 0x4242c684fd12aa 0x11a4165416b81f2 0x2b4c15180610792)))) (q (q (q (w 0x42407c8be502d6 0x2cbc2c684911986 0x2c92234c1570bd6 0x129c25982411bce) (w 0x1a946918c6f0ace 0x163424885cd0b9e 0x20de0ab85eb165e 0x25dc3e88d9712dd)) (q (w 0x2cbc248867d09c2 0x3e408481570bd6 0x288c2348975106e 0x2c2c2d1896e92ab) (w 0x163424887dd09fa 0x4240ab85eb165e 0x11a44ba883701f2 0xf22234c9551446))) (q (q (w 0x379c024819308da 0x288c0ab8b2f08d2 0x11b6564891088d3 0x189c317862d1356) (w 0x10ac6a748378b9a 0x1844649869092ab 0xe52511c0f30b92 0x2eba1f3c74d07ce)) (q (w 0x2a042d0848b0e7a 0x24c44cd867904a2 0x181c4ca8c071342 0x1ddc4aa8a231222) (w 0x134c34285e50b8e 0xf9c3a8473d8bd2 0x1cf44d5862d0f0e 0x281441b8105030e)))))) (q (q (q (q (q (w 0x2d4c6d389770fb2 0x11a41cd81850cfa 0x17ac0a881550296 0x11b6313846c8e7b) (w 0x11a43bb8a5d1329 0x268241bc5cd0c4e 0x173441b89ab0c66 0xb3419b82ac906f)) (q (w 0x358433c4a238592 0x17a44d0846d1616 0x37844358187020a 0x55439e88370212) (w 0x252446b446d8bd6 0x265421488d79262 0x161c2c880cd1222 0x26ac4ae8bf5013e))) (q (q (w 0x2dfc511826d08da 0x1f2c004881d0fca 0x4240c381890f9e 0x54439e8837020a) (w 0x17ac2f4814b02aa 0x2682236c4690736 0x52c0c7873d8ce2 0xe6c2e68c6f140a)) (q (w 0x25dc6d382a708da 0x19744d048378cfa 0x20dc07c8a0514bb 0x19f41538da712ee) (w 0x168a41bc46d0736 0x19c4330818f1bc2 0x1840c84a058b9a 0x2682592cde10fba)))) (q (q (q (w 0x173c25989a7140a 0x2ebe02482c896a7 0x2f960aa80610bda 0x17b440e81891445) (w 0x4245f2816b0f9e 0x11a44ca4c9381f2 0x198c60387ba9a9f 0xedc3b187691342)) (q (w 0x26826adc77712aa 0x356c4d58d938f86 0x41464982691a9e 0x11b441b8b5301e6) (w 0xb7c228446d88d2 0xd1c2a383911096 0x249c4bb83c70f9e 0xa941538dcf12a2))) (q (q (w 0x17ac597858d0cfa 0x330c07c810902ae 0x20944258450906f 0xb2c13684af0672) (w 0x2f9426d83c90722 0x5ac1518d5f00c2 0x2cbc2c68cc3106e 0xf2241bc1570bd6)) (q (w 0xa8c1af8225188a 0x10a40b586f715a6 0x26f44928951094e 0x41441b86ef0266) (w 0x55c5978cc30bd6 0x5ae234849108da 0x2582236c42b12b1 0x70407446f782d6))))) (q (q (q (q (w 0x2ff41c98237045e 0x201c3f187dd00e6 0x129c2598de70a8e 0x1a946918c6f0ace) (w 0x2cbc2c685cd0b9e 0x25ba039c1570bd6 0x249c4bb85470cba 0x16344ba89650cfa)) (q (w 0x1f8e0ab85eb165e 0x24b441bc45d1ad9 0x8325a9c96f0cc6 0x136c257892d0efe) (w 0x25e4597858d17ea 0x3e43f1897316a6 0x1cc082890d0212 0x55c2f5896512ea))) (q (q (w 0x25cc5a9897912ba 0x3e448684290fc6 0x17ac03981050212 0x25d44b186f702ae) (w 0x5ae234816b12ca 0x1d4413e82f10729 0x207440b86111446 0x156c03784d517be)) (q (w 0x378461187cf0fb2 0x12540aa814b02ae 0x17aa1cac5670bd2 0x348448844699606) (w 0x11cc16646f79346 0x1f8e00f80291976 0x2c0e24a84d91846 0x55c0048b7f0729)))) (q (q (q (w 0x17a424a81550296 0x2c0e2b38b02872b 0x11a458187e30729 0x17a41cd85cd0b9e) (w 0x11a62f581550296 0x9f416582ef0559 0x11d23f1ca231b06 0xbc4177831508a6)) (q (w 0x2642229cd8304fa 0x11a408289950dee 0x11a62f5815702d6 0x17344c8c62714c1) (w 0xe5426c8c229607 0x17a424a81550296 0x296448843958ace 0xd7c4d58b5f14b3))) (q (w 0xa465d82cd044a 0x173c5818395003e 0x5440ab839b0b9a 0x19e44d04b038bd6) (w 0x26442e58c230abe 0x1f6440b87e309b2 0xe6c24a87cf103a 0x9918bd2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(16,8412530502476195242009),(21,468429892825489444),(56,178283313818643190094904737796),(57,2150185508172285532132468093820948),(76,247715573772001288),(78,468430992873758767),(80,70730204196258027646017668),(87,4949452701291341344346171952111714),(91,315820256148460409418912161102249963167880),(92,16980025517),(93,38884340957047103400135936313234882695),(114,10404368998033204142103),(119,116010960257179),(128,14942159953224739758086),(140,127008761372873),(143,1031441426146336915),(144,65893578449967793822720146),(153,58830852235332),(158,954848893111279751),(159,954862087519273109),(161,1031423831812808851),(163,3984965149810598518789),(166,9003002018100078477460),(181,54710091912000628987699225),(187,247725469846462489),(190,117658348617879),(192,959372835650085017),(193,711654512695975969),(197,1139544860976062652),(198,105007051849766),(217,529902417262108712789540520072),(223,9002857885867424514099),(224,10404369016175280226331),(227,235),(246,3837283095438648746009),(248,14905446628855839596585),(253,4746628589234676002875033202638996),(262,1107991623822991517),(266,623995532318581461697774715028),(268,106114750791696),(269,57429843203460139597349006),(270,65289853472986468395065491),(304,1182075622925584638699248678375628351238979588),(305,139095536541757),(306,81917307691044),(307,1139548160047718557),(316,722988418740655753939327975428),(317,262463237744553761983627837444),(318,10773348927599370608644),(322,8523413684433733386406),(327,8707908163811694452869),(339,463926292795170823),(342,10847144912193109417990),(359,215421516141055859897210675204),(360,32644834507272614469509145),(361,118761685573767),(364,118761685328007),(367,50033617788953),(378,76473191982101192137539732),(380,468430992672219143),(381,14757877198007464001554),(382,1806001728584532012),(385,8781695134059420057773),(387,105014568083509),(392,127008023060648),(399,981902380337037398),(402,116561118240852),(414,3837386668333064380454),(440,1053948428160475281),(445,128655813984433),(458,141574081895834498136421696372120695791620),(471,846777897163456660),(476,9334921797192333394068),(495,33539064520742),(499,1000283964893958972723050209298),(507,16510312603),(528,1053946228801650845),(537,990912328638914717),(538,65289853477490068022427795),(540,1139539361270186141),(543,1135011022027219100),(553,52842735543662327129817483431800717316),(554,1053948428495978655),(563,529902416671745348436424310932),(564,3894670828974063799025342087503897),(566,76472970796820940098805928),(571,4706083583113257583045430704406660),(584,67),(587,216060880781411),(588,108311694327940),(589,109411205955716),(590,116008275722372),(591,124804368744580),(599,17614339965356967173698035830191546393),(600,139104060186805),(602,11953868503918762827780),(603,11953940561512800755716),(604,11953940565911115702276),(605,7969952819276588228756),(607,70125667467949770584162437),(614,954875284611965060),(615,1026932878649892996),(616,1026937276964839556),(625,1108003720128938134),(626,12027736546106405347334),(627,36875705900513244815269909),(638,252563344724350999821138575364),(639,963883583378350214),(640,1035941177416278150),(641,1035945575865442438),(651,135255635271852),(667,139104127295679),(670,1139544859096899772),(673,4612154448320146055213),(675,15053020595190753755202),(677,112709740839044),(679,119989023840511190087385094),(680,113809252466820),(682,391835709247488007),(683,120406322233476),(684,8295763045718276325522842784514052),(685,224307217989731),(689,1108016365921902769),(690,3837377671030823256069),(695,574473094970082794893887996036),(701,626473225010992263165352509525),(709,468430992873914404),(721,123314344747336099095494722),(722,3837377684774584754217),(738,1126020867819806867),(747,604181540181999570305777287332),(749,990910679573102740),(753,34088551882774),(761,118761685827734),(764,7969952822025367494789),(779,3837386668332527419400),(780,1270082716897075218),(785,7969961824273598365831),(789,1108016364714123462),(795,8117432183074782183452),(801,58830852235300),(811,138553297895580),(813,16980418780),(815,11732683208822041722910),(818,981897982156210240),(822,869299194304913553),(825,127558852673712),(831,213861857525859),(833,15436906723),(847,1062977070777794724),(850,391843406298685460),(857,391848903789715464),(861,1071984270166769830),(885,262474724200294771623815618598),(890,807168341448865030987638505513),(891,1139510218238378012),(892,28412966728615186464415748),(893,3837377657284981858309),(896,1639370194458083372),(897,1639378441399271468),(905,73752924623204367514050724),(907,76171108339870595208839340),(909,201218077802574),(910,201218077605934),(926,52233043886113),(941,139104060145843),(966,1819522427433730106),(984,139104060407996),(986,436896997308620825),(990,1949886),(991,1035914782559625239),(997,1751936540138848260),(998,53332018438164),(999,1769950938648330244),(1000,1787965337157812228),(1001,869298094524981415),(1002,1751958533056086060),(1003,463926292258414633),(1004,1823994134176776196),(1005,3318039),(1006,1842008532686258180),(1007,959366236768223379),(1008,56630687752199),(1009,400220582430492951235215441899464352120836),(1011,127007351972016),(1014,486445941273698372),(1015,125351372841056),(1016,3350799),(1018,3252501),(1019,127007351972033),(1020,604183655912936430039030988932),(1021,3252503),(1023,833250047998459944),(1024,3186971),(1027,3350811),(1032,3219749),(1033,3252517),(1034,3285285),(1036,3350821),(1037,3186983),(1039,3252519),(1041,3350823),(1042,1769972931565568044),(1043,1010196552594665051445745033257),(1044,1783483730447679532),(1045,14352044320389790793794),(1046,1819512527466643500),(1047,1842030525603495980),(1048,2150128559605231334346751075393563),(1051,139103724642463),(1052,869298644079050780),(1053,14499618272979467206722),(1054,2515281263158786803703400460992540),(1059,3350845),(1060,16913006689),(1063,139103590383803),(1065,3350847),(1066,391848903789715476),(1068,1139539363015073951),(1069,1892542),(1070,3285317),(1071,3318085),(1073,3187015),(1075,3252551),(1076,3285319),(1078,14942340130748496445506),(1079,218259904036963),(1080,14610298737421724516418),(1081,222108194734179),(1082,990910129817165977),(1083,626468390451434468412533047456),(1084,262472305868950137102397882384),(1087,3318097),(1090,3219805),(1093,3318109),(1095,9335178529859219923118),(1099,756685010740740136),(1101,1801508028924248122),(1102,1837536825943212090),(1103,1769982831532654650),(1104,1556655),(1105,37480722140567033904218156),(1107,3285359),(1109,73751743860435318383739014),(1112,1026900988382969956),(1115,900800198816596040),(1116,954843394345042004),(1119,864771401797632064),(1120,1134987379439861884),(1121,963850593599782998),(1122,80273342496822),(1123,1035908187637710950),(1124,684627416702812184),(1125,80273342496864),(1129,2150190453584585897409895756611588),(1131,869298085799641104),(1133,8634058124478226407589),(1134,9298285048309339881502),(1136,8412584580857035210768),(1141,139101979811997),(1146,810728206269186100),(1154,2028468767024873448570838644211716),(1157,56631627399206),(1162,37782769240639187515318308),(1163,1139531116745236680),(1171,123616465476724470424158212),(1173,60480052568102),(1178,711649014467035166),(1186,67792777968065419576748815993490915332),(1188,106115489849489),(1189,1040432680737775752),(1190,8117436686676624883865),(1191,1031442526463713481),(1192,495452590638030889),(1193,59380540940324),(1194,1139514621720789020),(1195,76473671809121789301661864),(1196,76472970796818191319736488),(1197,66800272805682562840428701),(1198,68726255427661),(1203,76473192036146037067686053),(1211,468429893161099341),(1216,3984965149811403989012),(1224,1551029923636471062346142223485046906739809859367570817028),(1227,990891432146198592),(1228,3984965149812410720297),(1236,67793163348704680587185952576523223044),(1239,3837377668281373466665),(1247,32989308690468),(1249,3837359656632179695633),(1250,8449581680390435315848),(1251,382838957366747165),(1252,604183654732200676539210301577),(1253,391848905400533023),(1255,9335178535360200933549),(1256,126459138875433),(1257,17282012711237326575327518455906025508),(1258,262470492037476332793191841836),(1260,110620549881430543996141606),(1261,8486403092793753395252),(1263,129757943226544),(1269,1139544860908757149),(1276,53882311630898),(1282,2150175607069896760870261315764228),(1287,574468863582090649856797507720),(1291,2072807),(1294,105181121531399714988720156),(1297,727940178934492589958258294790),(1298,56631157776457),(1299,56631359103055),(1300,6936804533563372576901),(1301,128655814025388),(1302,382838957366747161),(1303,73751596286481079238598804),(1304,9002880402216092672153),(1305,118761685926086),(1306,3837386676579804168214),(1307,382835107532316694),(1308,1949907),(1309,129757875667113),(1310,391847256133115935),(1311,139104060408021),(1312,118761685926038),(1313,972895731106177177),(1314,73751411787513494880026761),(1315,47833252552735),(1316,270245118056046617),(1317,292763116192899097),(1318,1067452076055625780),(1319,1067469668241670228),(1320,833265447134036008),(1321,495453140528439366),(1322,139104597278908),(1323,855780697969049742),(1324,58337349310482039508811804),(1325,869283249036984350),(1326,52232909938742),(1327,139102986404021),(1328,139102986444981),(1329,128658364006559),(1330,977365238222061640),(1331,118761685950614),(1332,977365238222078024),(1333,64987179143083960426365063),(1334,137455463833759),(1335,8597047484457519939624),(1336,9335151507164830122180),(1337,8006751703236677795904),(1338,73753182891143743537709225),(1339,833201119059836952),(1340,135251675676831),(1341,10404369007379187195922),(1342,833265441161150488),(1343,1139528917520589001),(1344,139104597409980),(1345,972895730502197383),(1346,7121168378863580069916),(1347,163424406791147737239764647940),(1348,9113790554088039424148),(1349,1053948428160475305),(1350,6825997952931338715164),(1351,30239925592079),(1352,869298094524932256),(1353,30240126828564),(1354,139103590645948),(1355,139104663273524),(1356,32038895664264827462058000),(1357,131407344517292),(1358,76473782561670217097289904),(1359,9002970478057333629075),(1360,869299194305118377),(1361,968384434159108228),(1362,6936804533563641110676),(1363,129757942775983),(1364,1139538264442929327),(1365,1139548159443902652),(1366,1139548159443738805),(1367,869295894964723865),(1368,544742282195181600853513895964),(1369,8633945522391370424465),(1370,126457260343401),(1371,563005484866117705),(1372,1139545958541377694),(1373,122407650373614628820762655),(1374,1139548159443640477),(1375,25390246441303524251942918),(1376,6198817625339981004823),(1377,833250047327371304),(1378,1053947328648847525),(1379,139101979771037),(1380,139102986346653),(1381,139102516584605),(1382,8560158546095726952584),(1383,725165861937872960),(1384,725165861937872926),(1385,247720521641435143),(1386,1139531666702352538),(1387,8523301086745796616327),(1388,8560158544446727987336),(1389,1139538263033618601),(1390,7969862734086948462728),(1391,8781555503777529012360),(1392,7416460413525734768776),(1393,9334921797191997825177),(1394,8560320698775009566884),(1395,16980558062),(1396,17614360265099242864697709635766894596),(1397,3800484172986658922532),(1398,1139539361270243502),(1399,32989040255012),(1400,2150183033198643116711202311913476),(1401,1139531116677685405),(1402,9002839869819446263869),(1403,34088551882790),(1404,3837377660034230853670),(1405,76473634987712128990462130),(1406,50583239565341),(1407,53332018634781),(1408,8412616123095850721344),(1409,32071296771971111171380288447104360468),(1410,76171108339870595209101516),(1411,16845750444),(1412,1053948428026110109),(1413,55531511914569),(1414,810733700538114069),(1415,7121298999747529662621),(1416,3837107435808439205893),(1417,7010605009111549714582),(1418,184665178586136593),(1419,8412616116498780954676),(1420,83015275585556),(1421,8634116660276118233255),(1422,32038895686789422668677150),(1423,1053948428361834670),(1424,9002839869819446468756),(1425,382835108740366361),(1426,1012661248707172562111654150148),(1427,9335097462319832473764),(1428,3800308532600386084889),(1429,864776896871931929),(1430,9297861642867714990100),(1431,47833453879321),(1432,9335160515461180276925),(1433,463926291520200745),(1434,1026940575633997924),(1435,58337681405931764137058449),(1436,292764214899236889),(1437,139104731644094),(1438,105007051751446),(1439,711616573504430103),(1440,30240126844950),(1441,8560320698775009263749),(1442,238708374114467845),(1443,3726571094801937383432),(1444,8449599696438547423365),(1445,1134993975838171159),(1446,9999974485),(1447,1108004270019092630),(1448,9002984003701568995476),(1450,14647012062339038109700),(1451,130857454641328),(1452,1139539361538760885),(1453,76473192198282221259759776),(1454,1026930678283706420),(1455,68725181227028),(1456,144296838723706290810476723457673614475268),(1457,17614360195766137003243353391516139524),(1458,120411020517574),(1459,869298644079460476),(1460,1053948428361777309),(1461,73752887558569537844977832),(1462,604180027954741832651149353093),(1463,1053948428026290336),(1464,1139548161053663293),(1465,9261364504478491115668),(1466,76468284715774289694335017),(1467,9261364506677715837076),(1468,9334899279194195927108),(1469,9224218816401206665373),(1470,846777897163235461),(1471,1801498678444589074),(1472,95668787273879),(1473,1108003719927218247),(1474,139105000005820),(1475,555361594152593699966346006912925086269446),(1476,56630687899670),(1477,846777897163456533),(1478,7969952822025031950489),(1479,869298094524858513),(1480,1071983718196297894),(1481,1022420481855627428),(1482,1022418282630906004),(1483,968391031027835033),(1484,1126035159524974767),(1485,3837283095438514528273),(1486,959376134184804486),(1487,8449437547608159715461),(1488,137455463161919),(1489,495453140528439334),(1490,117658348609669),(1491,3911173669917072728105),(1492,463926292795432998),(1493,70126220951342272520454278),(1494,7859218307238809895077),(1495,3837242545447534395399),(1496,1139539361538744494),(1497,68725181423645),(1498,9076870068535266418886),(1499,73752444949314401467441285),(1500,16510337196),(1501,8449599694789079015572),(1502,9335115476717939490980),(1503,1108014162871943327),(1504,9298185943824139460677),(1505,125355601207437),(1506,391848905400434719),(1507,1135032463845720169),(1508,73752444949314404689027219),(1509,1040457420756091049),(1510,869295894964854944),(1511,806178421851021337),(1512,7047444454062500708488),(1513,9002857885867424759941),(1514,137455463809199),(1515,4624934140076169162931527503552660),(1516,16980287693),(1517,16980558014),(1518,463926290647785513),(1519,2150168177918503742550628370685956),(1520,4058752127208773836841),(1521,9261373529272213880982),(1522,3837314603041572462599),(1523,137455463686303),(1524,3837386691975651647561),(1525,144296838723723621971026709771024144056324),(1526,1837535725022380082),(1527,292764215704543257),(1528,463906499438460975),(1529,463901001544548359),(1530,1393940871581444104355520597332455419044478980),(1531,15089819494550180372486),(1532,454914145603756037),(1533,34088551628819),(1534,34088551653395),(1535,53332421550148),(1536,16980304062),(1537,454892702778163205),(1538,134702322122836),(1539,106115690315806),(1540,382823562593116179),(1541,247715573772001300),(1542,549499084701474866),(1543,14832279637),(1544,1139544860908814523),(1545,1076488417469587590),(1546,139102650900639),(1547,6789194545579271716903),(1548,887303695062114436),(1549,128658364178609),(1550,1010191112317746775529590734914),(1551,1044961021591658672),(1552,972895731106570441),(1553,247610980104290664207699984388),(1554,138549740183592),(1555,140213118500505720982149428001397092171780),(1556,247725470047715335),(1557,9335160515461180227765),(1558,869298093987987615),(1559,7785431306752970793092),(1560,127557242003632),(1561,3837377657284981891077),(1562,328785314934104086),(1563,869283249304879120),(1564,279253416822431769),(1565,76170185763930494244798588),(1566,51682885427231),(1567,9298059812248247607377),(1568,1139545961359835295),(1569,7969822190145161560199),(1571,139101979844796),(1572,4624916815565338378304592417194137),(1573,604183654732200676539210301572),(1574,9003002020299101733012),(1575,17281992396636143524669386430844420102),(1576,6174711875),(1577,139104597016749),(1578,17614319707706164307739722080800120838),(1579,7859159753297432559764),(1580,9003056068993060610221),(1581,9003074085041173471396),(1582,9076770979996407218326),(1583,130857722839121),(1584,869298093987979421),(1585,2150158272886700134584118252052486),(1586,37480722203628425615786028),(1587,37480722203630075017445425),(1588,139102516682909),(1589,1639378441399214124),(1590,454914145604149268),(1591,52232909922324),(1592,4058752127208975425609),(1593,869298094323605664),(1594,486445941273698340),(1595,901257829137551587253078556713),(1596,579414275993158908073238290580),(1597,75566940623003906559590578),(1598,9003002018649834406021),(1599,1639378441399271473),(1600,119860593524832),(1601,1108003720128962710),(1602,16980435159),(1603,238708374383042582),(1604,1581231),(1605,855780147206545558),(1606,1108005919353659542),(1607,247715023881969684),(1608,9002857884215941685285),(1610,46733808017433),(1611,8117540287063193264261),(1612,1139542110049312935),(1613,9076843046387410657481),(1614,262470492037476332790507159556),(1615,3837386676580274069545),(1616,1044962122311262409),(1617,30239858483222),(1618,247725470584791078),(1619,55531511914573),(1620,1035920280654749792),(1621,129757875929264),(1622,8449455562006065258644),(1623,2048231),(1624,1695934),(1625,7121298999747328344217),(1626,76473560971027511392895124),(1627,9334921795542864658580),(1628,382841706011574301),(1629,382828510462550021),(1630,1139516820744765464),(1631,58337460013472183867310204),(1632,9003074085041039106244),(1633,257522056758420671598789074964),(1634,1556591),(1635,8043649699386536173714),(1636,70126147096801536703266948),(1637,1139540462862344349),(1638,9334921797191528063129),(1639,869295894494961817),(1640,65289115531152180200521876),(1641,65289410679062857111486612),(1642,9335178527112722653341),(1643,139104798605500),(1644,8449478083853298245780),(1645,8449581680390569533588),(1646,609136625549358437523493552262),(1647,1108004270019068039),(1648,562980193548083220),(1649,9335178535360133603501),(1650,139103590424749),(1651,105007051849750),(1652,139104731127967),(1653,5839020054),(1654,279253417023758361),(1655,3579060193705750372372),(1656,9002984002601856114836),(1657,1040450275608510671),(1658,9076770979996205637767),(1659,855740560827670569),(1660,579414275993158905325264560281),(1661,8560262141533687939208),(1662,118211795427478),(1663,201218077605927),(1664,9335151485721735823520),(1665,70126220906298579530875015),(1666,139105000005852),(1667,32989040254996),(1668,8449478080004202143892),(1669,1062977069368484009),(1670,8449599694788474871961),(1671,968373436022988947),(1672,9003002018649833898131),(1673,7121298999746992775313),(1674,1071986467646464175),(1675,8449581680389965119635),(1676,14027448510),(1677,8781695141207319584934),(1678,1108005919353659527),(1679,16980418748),(1680,139103590326429),(1681,391843405828882440),(1682,207996898847158476719700115462),(1683,14462679751585358790686),(1684,1062977069301235887),(1685,972895730300821639),(1686,4058752127205888016406),(1687,9298028309044914290812),(1688,7969880750134456926341),(1689,262472306053458110236139733022),(1690,810740302977540228),(1691,3210116305033915269145),(1692,120410953269398),(1693,981901280825409620),(1694,4058752127205888040982),(1695,9002857887516893552804),(1696,1031430430090764457),(1697,3837377666631099293704),(1698,591805464962424588981524570308),(1699,1071984270166999238),(1700,127558852591782),(1701,626473225859560463716573192213),(1702,887308094182588581),(1704,16980492503),(1705,981897982155882520),(1706,51682885427225),(1707,7121303483549437304856),(1708,76473782561669116780339374),(1710,238707824627228694),(1711,47832447205383),(1712,12027736547755672788998),(1713,1067469673342738564),(1714,7859258841835083341957),(1715,127008962699465),(1716,139104597156028),(1717,9002961468658854166676),(1718,16980435134),(1719,9335097462319832539309),(1720,170158797759864815615706548080821821030404),(1721,1031442526463664276),(1722,47832447107091),(1723,1108003719927611415),(1724,76170960756910256521871532),(1725,130618134431408136),(1726,163423802254450952530827460612),(1727,529902416561064883994167001236),(1728,468422195304538120),(1729,10773348927599706152964),(1730,831924723608170158329017245737),(1731,76473561164699339545084060),(1732,454892702778335252),(1733,7822122094977765023765),(1734,8744747577974843482260),(1735,589330189420618157237992784041),(1736,2028486098790218399601680219283477),(1737,1024054),(1739,119687567288493311217205314),(1740,20771337597365468860754538394114605085),(1741,990909029500002437),(1742,391847256133091353),(1743,391847256133115929),(1744,139625333820366856),(1745,9076870067985174806567),(1746,1182079702824601934320332160512943456423944196),(1747,3837377684775725506565),(1748,9076870067985376362662),(1749,9076870068535266394247),(1750,2150187984958800258232302042628102),(1751,3837386685927331012676),(1752,3837386668332997222408),(1753,463904850171043881),(1756,3837283095438514528281),(1757,137454927274174),(1758,604186074354943536044875022504),(1759,17613609726801645310645872814238875652),(1760,31133566525269388095316006),(1761,468429893160902701),(1763,70125630574459423940616337),(1764,3837161484502867968005),(1765,1949759),(1768,3837251556495415607321),(1769,90713736257586),(1770,90713736257556),(1772,454896551270432809),(1773,1035941177416278159),(1774,55531042054164),(1775,454910296507981849),(1776,15089828501747556081668),(1777,137454927143102),(1779,391843405828792327),(1780,15089756444154457636868),(1781,828761848245551165),(1782,554003234286264358),(1783,1071986467176579241),(1784,62871559003799853940744334),(1785,1139548161256030396),(1786,119989097627488584571437060),(1787,468430992672546863),(1788,18740564061042717273497641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1950044,get4 s1950044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1950044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c6c180d311ad 0x33461b848a91af 0xb3419b835f016a 0x301c21488d70592) (w 0x172c2af856b1222 0x26444d58d710c76 0x2dfc3f184d909be 0x243f5881d102e)) (q (w 0x61c0c487cf0fb2 0x11a458181050212 0x52c0aa8151092a 0xe6c2f585e902ae) (w 0x16242a3446982d6 0x246118b7f03da 0x52c0ab84931bc2 0x3941f548d78bce))) (q (q (w 0x235c39e8cba9323 0x31bc0b5839b02ae 0x173c2b3855508d2 0x2834578473d8b9a) (w 0x163403780650ce2 0x1cf42f68191031e 0x173c63784930ace 0x1cf6234816b0b9a)) (q (w 0x365c32087c51329 0x1f2c44187d1020a 0x42407c800916fe 0x183c1cd815702aa) (w 0x14d4318866a9607 0x544234860f1606 0x42407c87cf1122 0x16b2581c1550e7a)))) (q (q (q (w 0x265422982cd06d2 0x365c611853f03da 0x1f442f3815111ae 0x245bf887b1096) (w 0x5543e787d9102e 0x19aa229c39b02ae 0x5543e7889102a2 0x2d4c3e3899496a7)) (q (w 0x172c22985350a72 0x424234816b1606 0x6240c3815701f2 0x94449e44538e7a) (w 0x25406982189607 0x2c0c52c820306be 0x151c2c489110852 0x235a069c6270c1e))) (q (q (w 0x365c06985cb14ba 0x5440aa81570736 0x14e429a866a81a7 0x296637b89aa8433) (w 0x114c06982190f86 0x1f743e8889116fe 0x5ac1cd87cf0012 0x42408280f308d2)) (q (w 0x5440aa815701f2 0x124439e8189030e 0x1f746c18be481a7 0x2f920c3c8190ab2) (w 0x2dfc40a800904fa 0x183c335418985e6 0x11a4229c5ed0b1a 0x34c67581871132))))) (q (q (q (q (w 0x5ac39e810901f2 0x1f144de45598736 0x11a43378558902b 0x27043bd89ea8ab3) (w 0x28424f5c9b91226 0x1d4252ec9a30cb6 0x18ec52e4b538f1a 0x33ac0c381890a8e)) (q (w 0x189c1cd810901f2 0x27ac31d854694bb 0x13f24f5c627137a 0x1124569806f1652) (w 0x29744f582310d66 0x41430785590cc6 0x61c23485ed0b1a 0x42407c80d319d6))) (q (q (w 0x8c61cd816b0e7a 0x1f6440e88170fc5 0x136426d85598f9e 0x19ac29c894500de) (w 0xecc396842093d7 0x1d4414e83890d7a 0x156c62786810efe 0x251426c84db1376)) (q (w 0xf6433585390c2a 0x26e44de89130ef6 0x134c08280f3030a 0x226423485ed0b1a) (w 0x3e40698ceb030e 0xe6c0b5873d0212 0x6244f54a5d838e 0x61c44c85ed0b1a)))) (q (q (q (w 0x27ae08480f919d6 0x1e943bb877b1781 0x9a418c8315076a 0xe4441681f1059a) (w 0x313c3a8829f0712 0x136426d855b0fb2 0x18544a2850500de 0xf6433585450a72)) (q (w 0x3cc0c28a5d13d6 0x226423485ed0b1a 0x3e40698ceb030e 0xe6c0b5873d0212) (w 0x64a4f5c2310b96 0x1b8429746758cea 0x360c1644a5d80ba 0x13f440b82a51b62))) (q (q (w 0x297433a4c378fb2 0x26f42a384a31362 0x17b42c684d31372 0x3e40698ceb030e) (w 0xe6c0b5873d0212 0x197411885cb0942 0x17944f5860708d2 0x27ac3e381850b8e)) (q (w 0x266c3708a0e93d7 0x6142f285c71346 0x172c02e84a109a6 0x2976359806f0bda) (w 0x13f452e82a51789 0x26dc359806f00c2 0x5ac11889eb0cc6 0x33ac39e80f90212)))))) (q (q (q (q (q (w 0x11a406985ed0b1a 0x357c6488be48463 0x61c44c84528d67 0xe6c08480f919d6) (w 0x12dc29c866a88a7 0x226443085ed0b1a 0x172c1cd8ceb030e 0xb3418b80ce93d7)) (q (w 0x1d441c8882d06ce 0x2d433585450c2a 0x205c12587e3053e 0x313c3f5880b103a) (w 0x64c2ad87cf0fb2 0x1bc26c850709b6 0x41422985cb13d6 0x61c44c85ed0b1a))) (q (q (w 0xe6c08480f919d6 0x2f8427e445388ca 0x6243bd84290d66 0x1bbc3788a15124a) (w 0x29844d541898736 0x11343a789d893d7 0x12bc1528b29078e 0x151c31d89eb14bb)) (q (w 0x61c45e85ed0312 0x189c16f839b19d6 0x1584506887097c3 0x2f8426d8db90fa2) (w 0x42408280f30b92 0xb7c2f68ceb01f2 0xb246c182ca97c3 0x62452e89a097cb)))) (q (q (q (w 0x33ac0c388bd0bda 0x28342a341898736 0x172c0c484a314bb 0x3cc22982df17c2) (w 0x61c2f6858d020a 0xe6c08480f919d6 0x62639a87bc830f 0x94422e87771a01)) (q (w 0x20e4490893f1432 0x2f861a3845088a7 0xf1c3a783910d5a 0x13f442582a50792) (w 0x114c3bd86b30f9e 0x11942f6883914b2 0x114e67580f30f86 0x198c229806f0ce9))) (q (q (w 0x17b42c68231030e 0x41408480f901a6 0x34e0b584690e7a 0x17ac0c3c15712c1) (w 0x1424611423181a6 0x14245784453803e 0x17b40c8858d003e 0x19c400f819488d3)) (q (w 0x1ace2e785cd140a 0x8c4637818708d1 0x159c4ba896502d6 0x8c606985cd0b9e) (w 0x159c2f58c6f08d1 0x61c39ec5cd0b9e 0x16343e78d26830f 0x31161c3848a940b))))) (q (q (q (q (w 0x3092627c0d312dd 0x4144868c4f1a42 0x5ac06989710462 0xe346e1841681a7) (w 0x5ae4be8271074e 0x9c41d3840718ed 0x19f43a8816b12f6 0x190429f861109fa)) (q (w 0x5ae24a87d9108a 0xb4413887a3074d 0x8c43e2897c8463 0x5540ab84a702d6) (w 0x22342e685cf0ace 0x17a424a8b25115e 0x313e0ef85eb0296 0x268c4d587051779))) (q (q (w 0x288c13484a10c4e 0x1f3c40e8c2309b2 0x12540aa814b08a6 0x17340ab85670bd2) (w 0x2f7a648c5eb0b9e 0x1354648862d102a 0x5540a58c4f1846 0x159c2f484950bd6)) (q (w 0xe9a40ac5cd0b9e 0x26544bd82710812 0x17342b3815702d6 0x2c94457888d02aa) (w 0x17ac0a585e9092a 0x243a0b5c5cf094e 0x17340b58b5f0462 0x26f45ef416b902a)))) (q (q (q (w 0x135424a862f0472 0x308c0ca89110bd2 0x55c40a816b08a6 0x12542f581550296) (w 0x17342e785670bd2 0x105c17e884282d7 0xe9c1c6830f102b 0x210e4de897d1646)) (q (w 0x25f442181e9074d 0x210e19b85cd08e6 0x25f43d0c7a1074d 0x11bc1d38988989f) (w 0xb241668843189e 0x5ac00f80291976 0x25ea0b5c5cd0b9e 0x55c0b5846f8216))) (q (q (w 0x25ea0b5c0d30bd6 0x1c0a421c5eb02ae 0x313e1d3831d863a 0x22bc42182d104e2) (w 0x17ac2f484951bc2 0x32462e685cf0ace 0xd8c1658341019d 0x18443a8838d105a)) (q (w 0x190404f824b0a8a 0x18bc4d38bde8497 0x21cc511826b0496 0x65426c850709aa) (w 0x32441ca84531846 0x1f64232815102ae 0x20744058de1111a 0x52c3e587e50f9e))))))) (q (q (q (q (q (q (w 0x17ac0aa85e9092a 0x92e2e685cf0ace 0x2f7a118c23112f5 0x8c461184d5141a) (w 0x173c2b3824b0c5a 0x5540a581570b9a 0x11bc2f484950bd6 0x1902125c5eb02ae)) (q (w 0x21143ea888b0a8a 0x7a41878417107e 0x25ec59183a7071a 0x1e844bd41e988ca) (w 0xb24166833703d2 0x17342e785670052 0x92c08480651976 0x34c2f5815702d6))) (q (q (w 0x7a6661897a82d7 0x15544c788d708d1 0xe3c3a8424b8926 0x1cf422986f30de2) (w 0x29721cac5ed0322 0x378461181ed0b12 0x124c2aa814b0bce 0x31bc2aa824b072a)) (q (w 0x17342e785670926 0x1c0a0f4c1e903db 0x370c592824b915e 0x1a1c59183a7071e) (w 0x124c0f482d104e2 0x7b42e685cf0ace 0x17340f68cc30462 0x2ee20f4c16b01a6)))) (q (q (q (w 0x26220f6c20d085a 0x34c0f4820d8216 0x424691897a83d3 0x8c60f4806501a6) (w 0x164c40e86ab1445 0xb3419b89d5104a 0xe3418789a70592 0x8c459183a70e9e)) (q (w 0x159c01485e7059a 0x173c6378d230322 0x408480650b9a 0x160b581e9000a) (w 0xe346e187c7082d 0x1a1c59183a7108a 0x12cc16882710fb2 0x12542f581550296))) (q (q (w 0x18cc2e78aff0bd2 0x6520b5c10b0b9a 0x18c40b584530cee 0x210c08585cd0b9e) (w 0x17a40a58155092a 0xf5c244416b8bd6 0x7a622e82510862 0x7a4118c7c31325)) (q (w 0x1acc58687c712fa 0x198c4bf898f125e 0x14069818502d6 0x19c469b89a683d3) (w 0x124408585cd0d66 0x34c002816b03d2 0x5ae36d8a0e800b 0x25d44b2807312c1))))) (q (q (q (q (w 0x14069895f0216 0x42c4ba8965030e 0x34e069800512be 0x247c0c3cac91421) (w 0x18b44c4862703d3 0x57447842d18c5e 0x23c461e88e8872b 0x1dfc3968b3b08c2)) (q (w 0x1f742a384df1202 0x1ddc52a8aed072a 0x71c2f480470922 0xe543e28906872b) (w 0x17ac06988ef11e6 0xb4425985670c4e 0x26821cac5cd0b9e 0x151c3ee846982ba))) (q (q (w 0x11c2e685670922 0x2bb2249c5cf0966 0x1ddc3c787af17ce 0x30f449e8555838e) (w 0x2844505877f1342 0x17a42f5849309be 0x26242e682d10c4e 0x19c61a38ba28927)) (q (w 0x1f74073879b0ea1 0x11c33e84df0a8e 0x14a40d489c88f43 0x10cc64085b30a5a) (w 0x1dac4d08c3d127a 0x1c7c35a87570eda 0x282c2c2877f0db6 0x247c09487a11b5a)))) (q (q (q (w 0x124c5af898913ca 0x189c24882d1072a 0x134c2e685670942 0x1a142f585e9008e) (w 0xb462e784a70966 0xe564778cbd120d 0x2842249c07b1181 0x262434283cd08da)) (q (w 0x2f5a236c0d3072a 0xf343d0c1290852 0x247c56787a09087 0x26243d0c465079a) (w 0xb442368b5f11fa 0x1a142e6862701a6 0xbec61384fc85a3 0x1bc43a880e70012))) (q (q (w 0xb4437985410a8a 0x159c24884b3094e 0x17a402385cd0b9e 0x207c3f142d18bd6) (w 0xbee4158871101e 0x11b63a883bf17c9 0x156c40788230fc5 0x11a461148458cfe)) (q (w 0x11a602385670922 0x21143a8861105f5 0x11b217dc55901ce 0x11b62ad88170c22) (w 0x5743ee87d90a8e 0x135428484d905f6 0x11c2b3849108d2 0x264c32d898a88d3)))))) (q (q (q (q (q (w 0x235e3178a58908b 0x8ac4188445042d 0x1fc432081670166 0x151c4ea88830ff6) (w 0x2ce248882b10e2 0x8ac22281bb042d 0x20943ed864102ce 0x288c40e8821110a)) (q (w 0x235c059859109be 0xda41648337008e 0x3522059c2cd06ca 0x279450581678dae) (w 0xa94222ca090377 0xa744db88450166 0x12a400f80290592 0x189c2f584690006))) (q (q (w 0x2ce2f484d30ace 0xa9461180290591 0x3272234c45309b2 0x26da3edc4a909aa) (w 0x173c05987f18f8a 0x2ce06982d10b9a 0x1f6c3ee87d908d9 0x57423484530952)) (q (w 0x2842236c567008e 0x20c64c487fb94c2 0x10a463c48858c4e 0x24445678129129a) (w 0x25ec0e38465079a 0x134c0dd87a091af 0xa740ddc9890bd2 0x11a461180290592)))) (q (q (q (w 0x124446b815d08da 0x17a402385670c4e 0x57446b494d8bd6 0x22145af894d08a6) (w 0x34c24888fd0166 0x17342e785670c4e 0xb442f585e9008e 0xa844ea40b3941a)) (q (w 0x2b2448942a189be 0x22161f0875085a3 0x18cc31387c70c6d 0x1f1c4be46378c6a) (w 0xbea31bc63711af 0x12a426a850908da 0xbee0238567144a 0x1e3c32d8abd1241))) (q (q (w 0x27b40b38a1e88db 0x24a412c884282cf 0x210e41c83cd12b2 0x31844a6c7351675) (w 0x25ec61e892f08ba 0x332c21887af0ea6 0x210c4c9890f0f1e 0x189c0698685072a)) (q (w 0x210e31b86350c66 0x33412c825d11a1 0xb341af8677091e 0xa401185870b22) (w 0x11a42298c231b5a 0x20e41e689eb02ba 0x11c2b386270922 0x18cc31485eb0bd2))))) (q (q (q (q (w 0x1e3c66a40238c6a 0x264c4c5890f019b 0x210c17d83950046 0x17ac06984910c6e) (w 0x18d431986270bd2 0x190c22982c88047 0x269c1db83bf04d2 0x4a421b838901ce)) (q (w 0x288449287510eee 0x1bcc3788903131e 0x2cc31986350046 0x173c2f48567008e) (w 0x34c24885eb0b9a 0x18bc31e8c9c8047 0x6c58840b3821e 0x6c01282cc81cf))) (q (q (w 0x135443c851285f7 0x210e564891e8c6f 0x21e637986f10ea1 0x27944acc6db1a91) (w 0x21e431b8a0b12cb 0x210c508863b0c5a 0xda414e83bf054a 0x6c01282fb0592)) (q (w 0x172431384910df2 0x26842f484d30bd6 0x9b426f855a8c6f 0xb1c3a880b31052) (w 0xef41e0878d10f2 0x79c23a8443088e 0x1f7431f862f03de 0x38408787d90fa2)))) (q (q (q (w 0x1dfc50541e7808e 0x2cc26f855503df 0x30f43138a0d127a 0x17ac2f4804701c2) (w 0x18dc31f8a110922 0x8c06989b71342 0x72434082848aab 0x51c0fe8d8d1372)) (q (w 0x24cc4dd86fd049e 0x255461e82a50f66 0x2654489878f0eee 0x134c07988f31382) (w 0x151a317c29d0bd2 0xd8c414478d8946 0x181403d88ca86c7 0x33e40d781ab0516))) (q (q (w 0xe641d7893d04aa 0x1ddc21583cd0766 0x101c1d347b3838e 0xc3c1d349eb84d6) (w 0xc4c1664a5984d6 0x9c253855894bb 0x1a0437089da8ab3 0x26024edc6a30d3e)) (q (w 0x26ba588c271189e 0x98e2e5899904c6 0x2c9628484d91445 0xb34068c0d100e1) (w 0xc6e248830f0636 0x288a5bac4a716e9 0xb2441482a1103e 0x289c5128af08543)))))))) (q (q (q (q (q (q (q (w 0x1c7c3408d46903f 0x135425b4bd78daa 0x220c444882b10ba 0x21ca42ec5670c82) (w 0x222626a84d910da 0x2bc442b84df0cfd 0x1e7c3a88889096e 0x2d4a33fc56710ba)) (q (w 0x2d4e26a888910da 0x28445efc65b1411 0x324632d89a2989f 0x324e50f86d51a91) (w 0x21ca18ec31d135d 0x1e6c4d4875109be 0x10c44ca479b8c76 0x1e6c3e449a99222))) (q (q (w 0x18ec31688708f37 0xd8a65dc7c9135f 0x10e4491436386ce 0x1c145c286a30d02) (w 0x1a7a1b3c1c70ee6 0x1f22661c7050dc2 0x128c43887510f0e 0x33561ce84d51b22)) (q (w 0xd8c19b80710591 0x33ae24887d11052 0x288a4dfc403137d 0x15544224cf980e2) (w 0x14242ac45558c4e 0x233c3e4455989b2 0x1e92690c7dd1a03 0x2872202c789080a)))) (q (q (q (w 0xd0410b4a1d8a6a 0xce410b4341867e 0xcee1a082c70676 0xb1a068c0d10595) (w 0xd0624888d319d6 0x85a068c49101a1 0x1c41a383490452 0x13f446982cb1746)) (q (w 0x1f44414853f037a 0x208c15642298922 0xd2626a84d90a8e 0x159c3ed887313f1) (w 0x2a4c2e685cf04e2 0x208e26c838b10f2 0x234e57b82c10a25 0x227432084430ac2))) (q (q (w 0x9c46c887510c22 0x27e62e4888d0716 0x2e8e163829f1051 0xe84238840707fa) (w 0x2a3c1a54d278716 0x9840f88447053e 0x1d4425187db0f16 0x208c4fc8d910b96)) (q (w 0x21e426a84d90e36 0x32e43ee88bd0fb2 0x1c6e13582710716 0x17342e785671845) (w 0x2a3e1528bea93f3 0x241629a8a1d1209 0x1c6c4fc8a8f09fa 0x32e4693827104d6))))) (q (q (q (q (w 0x1f441c588790f8a 0x227238dc7dd111a 0x349e3088beb87c2 0xe2c43c84911975) (w 0x20a265dc4d5119e 0x1d4414f830f07c2 0x21cc16482cd0742 0x172c585850919aa)) (q (w 0x21e426c88231976 0x233c3ec87d10716 0x32ee248871b0fba 0x3356549827113f1) (w 0x1f641c588790f35 0x32ec38d87dd119e 0x1a8a3cdc2710922 0x348269bc7730f52))) (q (q (w 0xd1c1304d4f8922 0x1e943a587890d5a 0x13f41528db31a9e 0x172c61185350ad2) (w 0x9c4135839f0f36 0x335438d838b10f2 0x12440ae81651976 0x1d441a088728f37)) (q (w 0x34843ce8403081e 0x12443ec838b10f2 0x1e766758ba28683 0x164418d87c90806) (w 0xd0457584fd1ac2 0x444124879b0742 0x203438d8cbb19aa 0x1f743e8886b119e)))) (q (q (q (w 0x58c0ae80d30922 0xc6e1c5887902ca 0xd06089826f1525 0x101c1fe81f11745) (w 0x2bda1fec38b0742 0xf94469471b8582 0x1844320889d0ac2 0x1e6e088888d0b92)) (q (w 0xa7c57b83390595 0x128c2a3878b04c2 0x9ac3cd85cb0a12 0xb323cdc4d50716) (w 0x105c2e5830f0a12 0x1e6c1d083e11a4e 0x172a187c1110716 0xc3c4d787870f1a))) (q (q (w 0xe2c43c8d910ea2 0x2412187c4d51082 0x2d23c6c7dd111a 0xce4414479b868a) (w 0xc6e1a0831a9083 0x71c5098a63127d 0x2bb4674894091a7 0x276c69b875f0d02)) (q (w 0x71c3b98b850e0a 0x234c482c4d31926 0xefc3a88785189e 0x128428482cb053a) (w 0xc2c17980b30b96 0x58c134827d1b06 0x1f6443984d5102e 0xbce26c816502ba)))))) (q (q (q (q (q (w 0xefc2e588790165 0x276e16682c70a12 0xefc0f986190ea1 0x142425182c90136) (w 0xda423985550b96 0x1fa40b1846508e2 0x1f6443987d11006 0x135417989db09b2)) (q (w 0x17a418d80230df2 0x26842f5815d02ca 0x233c3e480d30922 0x17ac0ae81650fba) (w 0x1f22238c4911342 0xbcc4ed847106ca 0x233c18d80230df2 0x34c24881650fba))) (q (q (w 0x17a426a85eb02ba 0x1e1c6cc42f39342 0x2f941df88790ea2 0xbcc31f85cb0a12) (w 0xc6c01186f910e6 0x12440ae87d9102e 0x13642f5816501a6 0x2ca179c9a10bd2)) (q (w 0xbcc2538b0b0266 0x5940ae849109aa 0xc6c01180d30df2 0x4ce4d085eb0bd2) (w 0x308c2e581e70f91 0xb1c15284fd0a6a 0x205c3ee88cf04fa 0xbce0b2815d0fb2)))) (q (q (q (w 0x714038823d03e5 0x308c29a8539186e 0x200c0b181e70b96 0x12440b2815d0fa2) (w 0x233c18a83170f92 0xbc40ae81650fba 0x17ac2f486f905e6 0x22743a843178922)) (q (w 0xefc27e88730a7e 0xbc418b82c7054a 0x1f7437c85e905e6 0x594248815d0fb2) (w 0xda43e442f38bd6 0xd962328554862f 0x26842f585e90636 0x11ce3bf8a6c88e3))) (q (q (w 0x26dc3fd892f131a 0x172c3c2862708e2 0x14d44398c230ea2 0x2f9461b82a5077e) (w 0x58c179831700e2 0x233c2f4831b0046 0x5743ec88170fba 0x17ac0b280d30922)) (q (w 0x37b2179c1331342 0xc5417787a50e3a 0x1c41b182c704fa 0x13f461b8405054a) (w 0x308c29a853b0ad2 0x1be4179863f0b96 0x1f442f4831b0046 0x1f6440b87dd117a))))) (q (q (q (q (w 0x594069849102ba 0xbce09989a10bd6 0xef430d81e108e9 0x1f24547823d0e9a) (w 0x1c413680b30a8e 0x36c416386ef12ee 0x13f415289510cfa 0xc5e24887dd119e)) (q (w 0xef41df834b1051 0x259465443bd8722 0xf94238c3c3053a 0x5943ee84d3113a) (w 0x163c29f815d0922 0xffc23a45558bd2 0xa7c1e0823d1052 0x1a2416682c700e2))) (q (q (w 0x1f441de85550ea2 0xc5c2c8858f0a82 0x5740b2813305e6 0x8c37c81e70b96) (w 0x12442f585e90636 0x11d20f3c9a101a6 0xb1c03883c1047a 0x79c136840b1a86)) (q (w 0x1be40b2815d0922 0x17a418d802301a6 0xbcc09989a10bd6 0x5943ee88cf0f92) (w 0x26842f5815d0922 0x13f438e895083cf 0x11c211ec7dd117a 0x15042c781f10722)))) (q (q (q (w 0x134c2358361047a 0xbcc09987d90bd2 0x574248816503ce 0x1d420f3c9a10bd6) (w 0xd861e1831787ca 0x11ae1c882bf0d12 0x26dc4c487b31421 0x79c3e4447191fa)) (q (w 0x12440b287dd119e 0x79e4d085eb02ba 0x1e1c34584e70f49 0x13f41528c27058e) (w 0x101441444e78bd2 0xb2c136868b053e 0xf340d54555859a 0x24023c3ca5b1312))) (q (q (w 0x1743c388f702d6 0x150426f89b70aaa 0x5142f285c709ce 0x3cc2f484d302c6) (w 0x17ac0b2815d0fa2 0x172c250895d0922 0x8f20b5c6f90c7e 0x123a04ec4fd013a)) (q (w 0x23f452d8989079a 0xdac53d81f289cf 0x303204dc24d0136 0xd8c1c884050f12) (w 0x26dc27383fb0136 0x150c04e853f0a82 0x25742e5816b06be 0xbcc0f387c50c7e))))))) (q (q (q (q (q (q (w 0x8c37c81630266 0x200c3f485e90636 0x5743e88835101a 0x12444d085eb02ca) (w 0x265c4c7409b81a6 0xf0c1f181f2813b 0x32c1b1839107be 0x13f461b82a500e2)) (q (w 0x172461185350ad6 0x172a099c4910fa2 0x8c04d802706ca 0x26842f585e90636) (w 0x34c2f285c708e2 0xd7c0798163028a 0xc6c011809b05f6 0x5ae4d085eb0bd2))) (q (q (w 0x21ec3c48d85105d 0x21bc2a3883b0ea2 0x15840b589af0c5a 0xbec24884d50a26) (w 0xa9414f80270b96 0x6c16483bf10f2 0xc6c011809b004a 0x5ae4d085eb0bd2)) (q (w 0x79e2f484d30889 0x6ee4db81bb11f9 0xa9414e816b03cd 0x26c012801b0592) (w 0x17ac2f4831b0046 0xda420c416b9342 0x211c43f83eb0b5a 0x319c45788ad0c26)))) (q (q (q (w 0x79e18987031146 0x1e8c4ea88071321 0x144c0f38ab7170e 0x79e18985cb09aa) (w 0x79c0dd86371311 0x369c0a3802b0e96 0xefc313887902d6 0xa7414f83c1054a)) (q (w 0xbec08782c90b96 0x26c00d8027004a 0x5942f4831b0046 0x12444d085eb02c6) (w 0xbdc5a9409b81a6 0x128c3ed8349071e 0x1f6a0b5c491134e 0x5ac1c5815d10f2))) (q (q (w 0x5ae25180470922 0x6ee4e0865b1371 0x79e4d183671355 0x1e2c4148335053e) (w 0xe743e887510f0a 0x18a42e680e11b22 0x9a4135816b0a8a 0x12a428482cb059a)) (q (w 0x11c57f84910942 0x5ae51285eb0bd2 0x26f450a80cd1441 0x2fdc2d180cd924a) (w 0x5ac2e585cf0c4e 0x11c57f84910f8e 0x5ae2f484d50bd6 0xe3c5a988850745))))) (q (q (q (q (w 0x269a126c8890fb6 0x173a179c8790716 0x18c42d18bf7049a 0x79a17dc4d50c52) (w 0x1d441b58785066a 0x9a4135839d046a 0x20cc40e8a23150e 0x79e24880e10f9e)) (q (w 0x1d44123878b06c5 0x202c0f3838b02c6 0x1f6c3e787d10cf2 0x128428485070946) (w 0x172c07081131b22 0x1f1c17982fb0b9a 0x11c57f849102d6 0x1f0c51285eb0bd2))) (q (q (w 0x308c2298dc882d7 0x1d4440f887283cf 0x211c20b83e110f2 0xe94430885f04d6) (w 0xc1c784b70746 0xcdc4d382a08637 0x29641d282c9071a 0x114c0f3826f0682)) (q (w 0x17243e3831b1846 0x17a40238aff0922 0x18c4314816b0bd6 0xb1c19d82ac83cf) (w 0x70e1c6839d0386 0x22741f483e5042d 0x2a1c33b81c30ea2 0x1f3c40e87d11006)))) (q (q (q (w 0x284a0e1c49101c2 0x59a150c9e712b2 0x2bdc14e82a11a0a 0x1d443c2889d07ca) (w 0x164443981c30716 0x1f6431384d3144e 0x12442f4804701c2 0xe741b18cf882cf)) (q (w 0x1f3c40e87d1071a 0x19dc10b41c38922 0x1d4444e83e907ca 0x1f644398a870386) (w 0x37e20e1c49101c2 0x1d4444e8d2707ca 0x59c43981c30716 0x3342d18a270b22))) (q (q (w 0x44c5fb87d90f8e 0x18a40f385cf01c2 0x11c57f84910c4e 0x3360b585eb0bd2) (w 0x24620b3ccc31361 0x70e6618b850862 0x1e145a589a302ce 0x1aa4134839d0ea2)) (q (w 0x8d403882cb059a 0x2bfc2488a87040a 0x1f1c08980e1008e 0x122c589837a83cf) (w 0x248449f89b90862 0x1e3c0e142a1838e 0xc6e0a282a102ce 0x1a7c29687330f79)))))) (q (q (q (q (q (w 0xc6c4f68a190dc2 0x174163844104d2 0x58c6d882a51b66 0x12842698aff03ce) (w 0x8943e3853509fa 0x44c611855f0cf2 0x3840b585e9008e 0x172c24885eb0b9a)) (q (w 0x79e069809b019a 0x268c3c789a91709 0x2a1c1028b4b0677 0xd263e3849115fe) (w 0x1d4c3aa8be70611 0x122c370842d0d42 0x2d2c4f689291432 0x19ec134831b1092))) (q (q (w 0x32c35683db0592 0x91c220871d08a2 0x58c1528db3067a 0x8940f3835f0692) (w 0x157c27e86790f8e 0x22f4426880d0a6a 0x2fdc25087d11846 0x17342e580e10226)) (q (w 0x11c57f8491019a 0x26c0b585eb0bd2 0x26c3e181c701a6 0x3363e3809a8197) (w 0x123c5bc82591251 0x18bc41c8395079a 0xb341af82c9108a 0x34c37c801b004a)))) (q (q (q (w 0x33406580230b92 0x26c31a86330c4e 0x8b42af8678819b 0x12442ac8a871846) (w 0x5ae023802701c2 0x79e4228aad0375 0x262a18dc9051371 0xe540d783cd120a)) (q (w 0x32ac4dd431b8636 0xbc1e682928693 0xd241ca81ad035e 0xc6c13489db06be) (w 0x3840a280f30922 0x15c426a8163008e 0x171c0f386550afa 0xf340d7431b83be))) (q (q (w 0xc6c4248993120e 0x1e2c30688290616 0x21e43a887db0f0a 0xa7414f83bf044a) (w 0x18142ad8be50cf2 0x289428485070946 0x3cc2f285c70a0a 0x1f7425081450f8e)) (q (w 0x3843ec88170fa2 0x1be40b580470922 0x17ac2e585e9004e 0x26c0658023019a) (w 0x8fc038431b81a6 0x14d42af8c370cf2 0xc6a1a4c4911846 0x1be40b583490f86))))) (q (q (q (q (w 0x172c2f48027008e 0x26c06985eb01c2 0x32e06680cb0046 0x2c42066c267121d) (w 0x12cc1c787dd115e 0xe94318863302d7 0x9c424885cd0b9e 0x172418e899884cf)) (q (w 0x12445fb88af0c62 0x17a42f5804704ce 0xb344138a228637 0x28ac39287b8863b) (w 0x1eb40558753001e 0x26a412c81f911d6 0x71c3c788f11222 0x265410b81b71356))) (q (q (w 0xc2c17882ef089e 0x254c63b860d0dfa 0x161c6b080c90a8e 0x1c406382350cf2) (w 0x9c43218a87063a 0x1f4442688af10d6 0x124402387cf103a 0x1ec5f382b68193)) (q (w 0x6ac3bf86db1a92 0xf4c49989bb0f1e 0x6de47989c11602 0x7e4060800b0155) (w 0xdcc18481c90436 0x117463088eb06fa 0x71c4ac89411246 0x27a441b89368183)))) (q (q (q (w 0xb1c1ef8362842f 0x3044ac89008437 0x256450f40c1842e 0x86c14e80c11782) (w 0x89412380c7036e 0x35841fd85850cf2 0x58c57583a109fa 0xe6c34280c90716)) (q (w 0x3cc2698aff028a 0x1f444068bf710d6 0x44c07f87c70922 0x17a42f5804704ce) (w 0x12b458582710c86 0x34c04d831b0b96 0x30604d87c30196 0x3941f587c70831))) (q (q (w 0x211c15681630782 0x229445788011036 0xcdc0238c7f1146 0x1d3c3a5867d0626) (w 0x1bec6d381470592 0x18d437c801b004a 0x26c06986290c62 0x17ac06080230196)) (q (w 0x370c0f940c78bd2 0x1d443c58229012e 0x19f441383e7037a 0x161c6b085470b56) (w 0x2a1c5bf822d0cf2 0x220443580090fb2 0x25e24880470fba 0x71c4be82f51381))))))))) (q (q (q (q (q (q (q (q (w 0x263441b892e8193 0x30b20a3ccb701cb 0x51c4c98b4b16ce 0x20a41af83350192) (w 0x58c1c48391077a 0x2c044ac89ba828f 0x6f61e683ae836f 0x27b210bc0e50856)) (q (w 0x85e10b8a1f12b2 0xb2c14e81b7072a 0x51c3a8889d08d6 0x1a14134826d0d12) (w 0xf34246414782c6 0x71c10b82951456 0xdac0db830b072a 0xb241af8337053a))) (q (q (w 0x8fc0388147059a 0x163c2c88679044a 0x13946b0853f0a82 0x21ac26980f30d0a) (w 0x11c3e888350fba 0x25c0b187c70922 0x172c25984ad0df2 0x3842f480c71616)) (q (w 0x26c06580c10046 0x1ef20a3c5eb01a6 0x32fa0dbc92f08ba 0x3241ca81b7079a) (w 0xcd41e182690712 0x8f438c8347058e 0x289c4138951054a 0x3cc04b8163028e)))) (q (q (q (w 0x12b404d87c71616 0x172c25987dd0df2 0x17a402380cb018e 0x17ac07080d30922) (w 0x26c3e180c10046 0x25e3138c908047 0x26aa04dc4db0499 0x3062e686271922)) (q (w 0x2a541fd8dd51779 0x9a466140c78e0a 0xe3425183a113ca 0x1f743ec81f10a8e) (w 0x824107816108ea 0x283425080ff0226 0x1f6a064c6670cd2 0x2a6a065c4a309b6))) (q (q (w 0x1d7c5dc8ae707da 0x1b84661869b064e 0x1e3c5c287050ee6 0x32c2f64147838e) (w 0x283407f86670192 0x1c9c35583668193 0x1a8c3a2867b0e32 0x14441af82690b42)) (q (w 0x11402082cb0592 0x1e3c24885e7150e 0x2c920dbc7050ee6 0x1f3c3a8881d073a) (w 0x32c6c884db0c2a 0x279406481b70bda 0x12445c283fb028e 0x12843c780ff0226))))) (q (q (q (q (w 0x3264d18111141a 0x134c0658bd71435 0x266c0db85ed1712 0x268c2508491028e) (w 0x172c06486630cba 0x3fc0898111012e 0x17b40b08bf68193 0x3fc25180cb0a8e)) (q (w 0x26aa0dbc6690cce 0x34c01180c10192 0x19844458a1c8193 0x1c0c6328409115a) (w 0x31bc4f583a70056 0x82613885cd1302 0x269210bc043175d 0x365c3e882a7142e))) (q (q (w 0x9c43218263095a 0x3fc08984911342 0x8a602082c88437 0x82410dc21b1355) (w 0x8a2104c4910046 0x85e10b85ed008a 0x2792064c2090191 0xcea104ca09028e)) (q (w 0x8a606089ab0222 0x173c1d2802b02d5 0x251a0b5c2710b9a 0x86c0b542478cc6) (w 0x3241148271042e 0x34d2064c4910046 0x5743e5416b8066 0x190442e88830bda)))) (q (q (q (w 0x574074421b8ace 0x164c35888728453 0x208c2a3829f0ea2 0x27e43ee82611136) (w 0x78c11480090fb2 0x357c43c83410802 0x159c1c583a318de 0x2a4c13585cd0b9e)) (q (w 0x26c0ae85ec849b 0x19846cb8af10fa2 0x31bc2b3824d0436 0x21e41a085cd0b9e) (w 0x144204dc38b1abe 0x16243c684430e36 0x2264335889d0b1a 0x2a3c2ad87510c2a))) (q (q (w 0x21e44e583fd04d6 0x1f443ec8bf70222 0xe2c6af809b01fe 0x13f210dc3410922) (w 0x98e1e3824d854a 0x58c33481b70bda 0x1c720dbc0ff0716 0xa946d986b1068e)) (q (w 0x1d446c8887304cf 0x14fc29c8615128a 0xa5645e838b10f2 0x156c3a883e51139) (w 0xab61c58af70d62 0x156c1d08beb0ea1 0x144415682a50582 0x16342c485930f1a)))))) (q (q (q (q (q (w 0xab644c838b0cd6 0x36cc35884411989 0x1d446c88873054a 0x14fc29c8615128a) (w 0x1f645fb8111055a 0xe2c43c81b701fe 0xc3c12642ef8922 0xab40b185ed078e)) (q (w 0x1f445fb81110716 0x172c3078a1d01fe 0x2234088821b05de 0xd04011809b17ee) (w 0x1244064838b1abe 0x9362f382628437 0xa820b3c1671371 0x70c49f88e108ba))) (q (q (w 0x287a0e1c14502ce 0x70c4e08b4b08e6 0x9a416082bf019e 0xf9405a83a115ee) (w 0x1e1444e82f707c2 0x99c1c5855b0ea2 0x15ac3e3824d0bda 0x172c25084a30abe)) (q (w 0x198432e8d970b46 0x22f43f5821b0cc6 0x3fc5fb87cf0fa2 0x8c248809b0222) (w 0xe2c6af88790682 0x7bc3dd409b8192 0x2fdc68040b58f1e 0x168c65340cf8922)))) (q (q (q (w 0xff406786611b2e 0x3fc5fb87d90fa2 0x357c04d82711526 0x3241c5834110f2) (w 0x19aa04dc0230922 0x20ec3ee889102b6 0xb0428840c98a8e 0x21842ad84b70d62)) (q (w 0x1a0438f8da8819f 0x364c04d41c38efe 0x164c3ee80ce83df 0x17b4064815d0b12) (w 0x18ec3cf867f0ea2 0x2a4c63783a30c66 0xd045d985cd0b9e 0x3261c58d5f10f2))) (q (q (w 0x342067c2a50d61 0x98414f8af70672 0x1f941c5826b013e 0xe8204fc4910f96) (w 0x1d443c4809f0f3e 0x1f1412480cf0ab6 0x16542c986690a1a 0x18ec4d7858d0b12)) (q (w 0x21e45d986330b92 0x1f2c40487d117ee 0xe2c6af80c901fe 0xa5204fc3410922) (w 0x2fdc1a080ff0fb2 0x86e1c58d5f0192 0x92644c87c30cd5 0x1efc4718b691291))))) (q (q (q (q (w 0x71c3dd877f1246 0x9841a583350882 0xe8413582c50582 0x164c2ca838b0922) (w 0x2bdc19c82c6849b 0xe7c207882d053e 0x1d443c28789049a 0x33c036855b136e)) (q (w 0x164c25b85ed0a22 0x14d4330858d0b12 0x1f140db821b0492 0x1f64430809f0b96) (w 0x124406480ff17ee 0x26c5d9802301a6 0xe2c6af88790682 0xce457b409f83de))) (q (q (w 0x1f64416829f15f2 0xe8407f8403081e 0x357c04f82711526 0x7bc1c5834110f2) (w 0x1f8a04dc4910136 0x27e2f68b890a12 0x3260dc815b01d1 0x2f9425b885f102d)) (q (w 0x17b402080450a22 0x56e000858d0b12 0x18c5f280450bd9 0x21b4578881709b6) (w 0x1732000c00102b6 0x189c42240638cde 0x19a40008c9c836f 0x208404f41ef8cce)))) (q (q (q (w 0x457880e1102e 0x19a401381ef1576 0x51c4cd409f8cce 0x166c3a0421b9346) (w 0x27c251821a8493 0x12844d58491134e 0x27e4d580970b96 0x124454385590bd9)) (q (w 0x1d7c620424d804e 0x93410b82691a6e 0x86c49880b9170a 0x3f44d184a10f1e) (w 0x26ac4bd8c910dee 0x25c2e5809f038e 0x1d9434d40979356 0x86e3af869a813f))) (q (q (w 0x25a126c0fd0165 0x30404d802301a6 0xe4c3ed8dac812f 0x2f144e585ed054a) (w 0x1732060c1630cd2 0xe4c06441b7836e 0x70c50a40c983de 0xa9406082619436)) (q (w 0x31bc5e2829d0546 0x98e2e685cf0ace 0xc254846909c9 0x20f441d80c910ca) (w 0x17b4131809d0002 0x189c63781630cd2 0xe2e685cf0ace 0x1eac1978d0511a5))))))) (q (q (q (q (q (q (w 0x2763bb878f0f5e 0x272064c6d50d35 0x1634131c593019e 0x34cc32d8a1484cf) (w 0x5745fd426784ce 0xa400f82c8852b 0x6da150cd750fba 0x159c3138c6f04ce)) (q (w 0x124400185cd0b9e 0x70c4c640039422 0x32c27e41b79316 0x9342364267804e) (w 0x98413385cb0c4e 0xa7415182a5036e 0x12442248bc5052a 0x2f6a126c1630bda))) (q (q (w 0xf3451583b30ec6 0x28244db8ce50856 0x9860e3877711fa 0xc079824d1312) (w 0x287a126c6670cd2 0xab614e82a50386 0x2f92126c24d1421 0xb1615182bf8086)) (q (w 0x59415182bf0bd9 0xa4a15fc8110f9e 0x26c4c442ef8e22 0x218c15284e485eb) (w 0x206442b82c50542 0x14e42a28945096e 0x282c05c8a6285ef 0x179c17b8b89127a)))) (q (q (q (w 0xc3e0e380270922 0x1c643a7818d0f79 0x63615280cf0d5e 0x1d7c55c8be7177d) (w 0x108c3d488d30d46 0x9a413e83b70616 0xe441df81f1058e 0x156c04e87510712)) (q (w 0x1ddc23280f3031a 0x203c3ec87dd0942 0x9c24880e10f96 0x59404d81c70f1e) (w 0x151430a830f0bda 0x13920f8c09b0046 0x21e41528d330946 0x5740718d750bda))) (q (q (w 0x225415f8869000e 0x12440f8866b1122 0x7c6013809b0046 0x181446f82530359) (w 0x17403688fd127a 0xc3e2828d8104a7 0x17b40a280e11846 0xc4e29a858d02b6)) (q (w 0x17942e3802703e2 0x93400180f30922 0x34c011809b012e 0x111c4ec41f185ea) (w 0xa941e383c90e9e 0x19ac44a88a7013a 0x183c313858d0bce 0xafc0878842813b))))) (q (q (q (q (w 0x183c313866b1122 0x172c04e85ed01c2 0x98c0018491049a 0x7c42e58627013a) (w 0x8c04d8097049a 0x281204ec2f501a6 0x13845c48d7505ee 0x27450841f1854a)) (q (w 0xa7413081b6813b 0x14243e5880f17ca 0x224433582f709b6 0x2d2130c491057e) (w 0x9c13082950882 0x12442f381f101e6 0x3944be40b5804e 0xefc1298be481cb))) (q (q (w 0x308c3a8850503e3 0x203c33585390c2a 0x1f743e588910ab6 0x5140708165057e) (w 0x171c05a85ed031a 0x3cc01384910bca 0x12442f285c70626 0x32205ac02701e6)) (q (w 0x71c51540c98d02 0x9860e3830884a7 0x115205dc1c70175 0x71c4b34263838e) (w 0xc260e3871685eb 0x1082189c1c70871 0x71c58f431b838e 0xcde0e38b68863b)))) (q (q (q (w 0x2c1219dc1c716b5 0x71c5314341838e 0xd2e0e38ac48693 0x2bb21b2c1c71761) (w 0x71c5df4367838e 0x3e0e3800e86d3 0xdc21c6c1c710ed 0x71c0094371838e)) (q (w 0x560e380148027 0x158a1cec1c710b1 0x71c44743bd838e 0xf7e0e3851687a7) (w 0x2aca1f2c1c71855 0x71c1bd43e7838e 0xfa60e38b6e86f7 0x306a1f5c1c716b1))) (q (q (w 0x71c05043fd838e 0x100e0e38c788143 0x356220bc1c71611 0x71c5454419838e) (w 0x7ee0e381fa8843 0x35e221cc1c711b5 0x71c6c74445838e 0x11560e38b1a889f)) (q (w 0x2a620e3c1c71661 0x204c6518363061a 0x85c16286f50722 0x219413380cb1abe) (w 0x79a162c027057e 0x2d43c785cb0c4e 0x25c001809d049a 0x14011809b0f32)))))) (q (q (q (q (q (w 0xe443a840b5857a 0x9a465a816683cf 0x1ddc1c483bf058e 0xd861c8836082cf) (w 0x22741b181670ea1 0x1e645f2807106c2 0x1f2c40787d10fba 0xdac16641678922)) (q (w 0x9f40f9823f00e2 0x227430c82f107c2 0x59c14f83bf0ea2 0x2440287dd0f32) (w 0x15ac24887cb101e 0x156c2a385ed0946 0x198c6be87dd04ce 0x8c05a865d0cc2))) (q (q (w 0x20cc2e484a101e6 0x1e6404b8027057e 0xaf400284910136 0x59416285ec82cf) (w 0x25c248809b02ce 0x2d432e86610f32 0xcea0b3c2bd0046 0x250c4de83cd04aa)) (q (w 0x140b38903142a 0xaf401180b50cc6 0x9f632f875082cf 0x2194435849710a6) (w 0x222418b8b52859b 0xa7c16684e50946 0x35d414a85ed10f2 0x59c003815d01c6)))) (q (q (q (w 0x25c248809b01ca 0x197433086630f32 0x59e15e8023016a 0x1c743a783470785) (w 0xb3615280cf0d5e 0x4cc1e4879b01a1 0x1c411f82cd0bce 0x151c2af84a30ad6)) (q (w 0x2d432e86610cc6 0xa8445e8d7d0046 0x203c5f282bf0fd6 0x12446ba87e10f96) (w 0x9c152809b000a 0x1c615e8799012e 0x14ec3778469019d 0xa946ba87e100e2))) (q (q (w 0x1e6404b849102ce 0x39c08a4071857a 0x19bc2e541679aea 0xaf401180b500e2) (w 0xaf401180b500c6 0xb3650b8a1a80e3 0x1c605a87c700e1 0xa7c071827d0529)) (q (w 0x214c01382a10fba 0xf3412a83e8816b 0x264c48389c1128e 0x1c4002809b0f86) (w 0x9f615e80230cc6 0x17b4022804117c9 0x10610b8d830dea 0x84a150c4e50bd9))))) (q (q (q (q (w 0x23c20f0c1e103ca 0x9f44d04213879a 0x17b426d82f68677 0x26c01181650002) (w 0x6aa000c2bd0922 0x216a1b1c3cd14b6 0x5140f8436b88ba 0x26c00285e50b8e)) (q (w 0x29720f8c2bd0a0a 0x20b420987a50632 0x17b42298be5053e 0x18543a8839103e2) (w 0x308c2ad8547101e 0x43ee87cb0fb2 0xaf4248809b0046 0x308c0a2830e83e3))) (q (q (w 0x7c42c6815b0bda 0x26c2f285c701fa 0xaf401180050922 0x172419d827d01e6) (w 0x1c043d2415b804e 0x22a422882f107ba 0x1d442ad886f10a6 0xa5414f8d330c2a)) (q (w 0x46be80e31aea 0x56c16785ed0b1a 0x14248809b0046 0x172419d827d057a) (w 0x613e8a0d004e 0x1ef4244872d16cd 0x450840e388ba 0x2d2000c27d00e2)))) (q (q (q (w 0x204424b88690082 0x19ac44888951132 0x14d429c84a3004e 0x124404d80230002) (w 0x619d827d057a 0x10650481c31415 0x1020adc4290911 0x7c66ba8041853a)) (q (w 0xf341c4877b15e9 0x21e450a89bd0f4a 0x1bb43798903131e 0x12440f882c4861f) (w 0x93418786670cd2 0x17b407985c90046 0x9f419d800102c6 0x615e80050136))) (q (q (w 0x1244699863b1421 0x1c415e80230c1e 0x7c600085cb04fa 0x18fc167804101cd) (w 0x172c13e84910136 0x7c42c685ed0002 0x284419d82bd0046 0x79a0f8c27d00e2)) (q (w 0x1040b341e78f12 0x93431f89af0fea 0x124404d81f10cd2 0x42e5827d000a) (w 0x10615e80230676 0x1dec31f8a311249 0x28844de81678712 0x240c4c78879142a)))))))) (q (q (q (w 0x1400085cb0082 0x603882bd0136 0x106134835f058d 0x247a0f8ca5b11f9) (w 0xbdc335424d84b2 0x9f40c6858d09b2 0x172c01182bf1122 0x12440738d7d0c7e)) (q (w 0x1f8415e809b000a 0xcec00082a51aea 0x84409980d0857f 0x17b42af856b0416) (w 0x58c0f783c91712 0x12440738d7d0046 0x1f8415e809b000a 0x172c15f82a51aea))) (q (q (w 0x1f840738d7d0c7e 0x26c19d82a51aea 0x415e80050922 0x26f40b3830e8003) (w 0x240c4c78879142a 0xaf404d80050002 0x1c413e8a1101e6 0x173431989b68003)) (q (w 0x4ce03889c10002 0xf343e1824d07d1 0x23f40008b5f0266 0x4ce3e182bd000a) (w 0xb3c00f11e9 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31435761050655001573400597),(1,168797335985209355352089722337923185319956),(2,6198574430962116272153),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(16,8412530502476195242009),(17,6198574434810541547561),(21,468429892825489444),(32,797227850733527078),(49,53332689985556),(56,9334520930639700205609),(57,2150185508172285532132468093820948),(75,415985333737669000999305920553),(76,247715573772001288),(77,6198574430962116370473),(78,3407751853978984496719812339703849),(79,9261364533069216522436),(80,8043748802220925706372),(87,4949452701291341344346171952111714),(89,2150165700526935801809428260470790),(90,4560643966848959231701267347828882716636651526),(91,315820256148460409418912161102249963167880),(92,16980025517),(93,4422080338314117699579800034803847),(96,9683507755230271207883646823065028551208243290118),(99,9335083946571133788180),(100,1099008066954502340),(101,2150158273491421285300415744196626),(102,76473782494092579695919132),(103,4058752127206894788649),(104,9500652770468108066127486679072313332726499426308),(105,756661917842055193),(113,69822587354719134703411324),(114,9334863205309348216862),(115,468396903785209861),(119,116010960257179),(128,14942159953224739758086),(140,127008761372873),(143,1031441426146336915),(144,65893578449967793822720146),(153,448172076990543791803976908841),(158,954848893111279751),(159,954862087519273109),(161,1031423831812808851),(163,139103590490308),(166,9003002018100078477460),(173,7121298997548305088669),(179,65894058146388948185825332),(181,98967322140813),(187,247725469846462489),(190,117658348617879),(192,959372835650085017),(193,711654512695975969),(195,990891434360930400),(196,15906357425),(197,1139544860976062652),(198,468430990793433129),(217,529902417262108712789540520072),(219,810739199237718068),(221,990897479460094016),(222,7121289988698641997972),(223,9002857885867424514099),(224,10404369016175280226331),(225,15504023718),(227,1139545958608519357),(240,18740600846431277616898062),(243,68726053888055),(244,990891432146108444),(246,1107991623957209245),(248,869283245211238424),(253,544741980185123671376401711252),(260,1139518464575930440),(262,810700715189280789),(265,869296445055221784),(266,623995532318581461697774715028),(267,468422192754098183),(268,1576312652513779742),(269,9113790580479540109508),(270,65289853472986468395065491),(276,3209981194294503047187),(280,138550545489972),(286,137487037669527341066768320722123347771396),(291,9297870650066969813079),(292,1062977069368598727),(293,1837536825003573292),(294,869283249036984348),(297,12953575596),(304,12483674284),(305,106115691282591),(306,81917307691044),(307,1182078345683406502083690742530483288358928390),(316,722988418740655753939327975428),(317,262463237744553761983627837444),(322,8523413684433733386406),(327,8707908163811694452869),(330,47832917008403),(336,98531217826239367853817862),(339,463926292795170823),(342,9298190405637694103591),(358,16979419238),(359,215421516141055859897210675204),(360,9335043398780318122012),(361,118761685573767),(364,118761685328007),(367,50033617788953),(375,76473302878739515617616004),(377,876597),(378,9334921795542730481829),(380,468430992672219143),(381,1382790498649790684009870206999104276272685062),(382,1806001728584532012),(385,8781695134059420057773),(387,105014568083509),(388,9298230997419579277484),(392,127008023060648),(393,139100905914525),(395,53880298102834),(397,103915996954781),(398,106115557138606),(399,981902380337037398),(402,116561118240852),(411,106115557081245),(414,3837386668333064380454),(416,9298230997419579539660),(420,15503556767),(421,105015844151461),(432,53880029634598),(433,477899564702873655953433821214),(434,139101174472878),(435,139100905971886),(436,135251608567967),(437,15503728799),(440,106115355779217),(445,12953534641),(454,76472970675218802156044448),(458,869278299288141848),(462,139102650802335),(471,846777897163456660),(476,9334921797192333394068),(478,135255903707313),(489,1139548157161939118),(495,16510361772),(498,1139545958608470197),(499,869295895300268177),(500,106115221594272),(501,139101174489269),(507,16510312603),(510,15503728817),(513,58337607600939420448153748),(514,563009333223710749),(523,106115221414045),(524,9335178535359059845294),(528,106115355779241),(537,990912328638914717),(538,65289853477490068022427795),(540,981897982156251301),(543,1135011022027219100),(546,9298203975272059240620),(551,71939646596761015184359593),(554,1040433780048076967),(563,529902416671745348436424310932),(566,1139531664151314460),(567,810694665794953237),(571,4706083583113257583045430704406660),(584,67),(585,76169742915970285777748092),(588,108311694327940),(589,109411205955716),(590,116008275722372),(591,124804368744580),(599,17614339965356967173698035830191546393),(600,139104060186805),(602,11953868503918762827780),(604,11953940565911115702276),(605,7969952819276588228756),(607,70125667467949770584162437),(614,954875284611965060),(615,1026932878649892996),(616,1026937276964839556),(625,1108003720128938134),(638,252563344724350999821138575364),(639,963883583378350214),(640,1035941177416278150),(641,1035945575865442438),(667,139104127295679),(670,1139544859096899772),(675,15053020595190753755202),(677,112709740839044),(679,119989023840511190087385094),(680,113809252466820),(682,4415717708106904416096414770383984068233764872),(683,120406322233476),(690,3837377671030823256069),(695,574473094970082794893887996036),(701,626473225010992263165352509525),(709,468430992873914404),(721,123314344747336099095494722),(722,3837377684774584754217),(738,1126020867819806867),(747,604181540181999570305777287332),(749,990910679573102740),(753,34088551882774),(761,118761685827734),(764,7969952822025367494789),(779,3837386668332527419400),(785,7969961824273598365831),(789,1108016364714123462),(801,58830852235300),(811,138553297895580),(813,16980418780),(818,981897982156210240),(822,869299194304913553),(824,3837386693622771343398),(825,127558852673712),(826,436901392335159304),(831,9683563515261041362980145776082603870209303609348),(833,15436906723),(847,1062977070777794724),(850,391843406298685460),(857,262472608284899506942170570772),(861,1071984270166769830),(885,262474724200294771623815618598),(890,807168341448865030987638505513),(897,1639378441399271468),(905,73752924623204367514050724),(910,201218077605934),(926,262473514684107295087332081684),(941,139104060145843),(974,36173347605004798216156109762231513391728762601476),(976,564567155955470666312295645212),(984,139104060407996),(986,436896997308620825),(990,1949886),(991,1035914782559625239),(997,1751936540138848260),(998,53332018438164),(999,1769950938648330244),(1000,1787965337157812228),(1001,869298094524981415),(1002,1751958533056086060),(1003,463926292258414633),(1004,1823994134176776196),(1006,1842008532686258180),(1007,959366236768223379),(1008,56630687752199),(1011,127007351972016),(1014,486445941273698372),(1015,125351372841056),(1016,12885925984),(1018,3252501),(1019,127007351972033),(1020,604183655912936430039030988932),(1023,833250047998459944),(1027,3350811),(1033,3252517),(1034,307041168638452088749129302044),(1036,3350821),(1042,1769972931565568044),(1044,1783483730447679532),(1045,14352044320389790793794),(1046,1819512527466643500),(1048,990898029215875124),(1052,869298644079050780),(1054,2515281263158786803703400460992540),(1056,14610298722576975142956),(1058,990890882390327348),(1060,16913006689),(1063,139103590383803),(1065,3350847),(1066,391848903789715476),(1069,1892542),(1075,3252551),(1078,14942340130748496445506),(1080,14610298737421724516418),(1081,222108194734179),(1082,990910129817165977),(1099,756685010740740136),(1103,1769982831532654650),(1104,1556655),(1109,73751743860435318383739014),(1112,1026900988382969956),(1115,900800198816596040),(1116,954843394345042004),(1119,864771401797632064),(1120,1134987379439861884),(1121,963850593599782998),(1122,80273342496822),(1123,1035908187637710950),(1124,684627416702812184),(1125,80273342496864),(1131,105565196656692),(1134,9298285048309339881502),(1141,139101979811997),(1157,56631627399206),(1162,37782769240639187515318308),(1163,1139531116745236680),(1171,123616465476724470424158212),(1173,60480052568102),(1178,711649014467035166),(1188,106115489849489),(1189,1040432680737775752),(1190,1139545961561309361),(1191,1031442526463713481),(1192,495452590638030889),(1193,59380540940324),(1194,1139514621720789020),(1195,76473671809121789301661864),(1196,127007083511974),(1197,66800272805682562840428701),(1198,68726255427661),(1211,468429893161099341),(1236,1139514613868970012),(1239,119688268305299409180672066),(1247,68723436593188),(1249,3837359656632179695633),(1250,8449581680390435315848),(1251,382838957366747165),(1252,604183654732200676539210301577),(1253,391848905400533023),(1255,9335178535360200933549),(1256,126459138875433),(1257,17282012711237326575327518455906025508),(1258,262470492037476332793191841836),(1263,129757943226544),(1276,247613700187371261035693522948),(1282,1947346557761475259192859433156612),(1287,574468863582090649856797507720),(1291,2072807),(1294,12839492374438441771036),(1298,56631157776457),(1299,56631359103055),(1300,6936804533563372576901),(1302,382838957366747161),(1303,73751596286481079238598804),(1305,118761685926086),(1306,3837386676579804168214),(1307,382835107532316694),(1308,1949907),(1309,129757875667113),(1310,391847256133115935),(1311,139104060408021),(1312,118761685926038),(1313,972895731106177177),(1314,73751411787513494880026761),(1315,47833252552735),(1316,270245118056046617),(1317,292763116192899097),(1318,1067452076055625780),(1319,1067469668241670228),(1320,833265447134036008),(1321,495453140528439366),(1322,139104597278908),(1323,855780697969049742),(1325,869283249036984350),(1327,139102986404021),(1328,139102986444981),(1330,977365238222061640),(1331,118761685950614),(1332,977365238222078024),(1333,64987179143083960426365063),(1335,8597047484457519939624),(1336,9335151507164830122180),(1337,8006751703236677795904),(1338,73753182891143743537709225),(1339,833201119059836952),(1340,135251675676831),(1342,833265441161150488),(1343,1139528917520589001),(1344,139104597409980),(1345,972895730502197383),(1346,7121168378863580069916),(1348,9113790554088039424148),(1350,6825997952931338715164),(1352,869298094524932256),(1353,30240126828564),(1354,139103590645948),(1355,139104663273524),(1356,32038895664264827462058000),(1358,76473782561670217097289904),(1359,9002970478057333629075),(1360,869299194305118377),(1361,968384434159108228),(1362,6936804533563641110676),(1363,129757942775983),(1364,1139538264442929327),(1365,1139548159443902652),(1366,1139548159443738805),(1367,869295894964723865),(1368,544742282195181600853513895964),(1370,126457260343401),(1372,1139545958541377694),(1374,1139548159443640477),(1375,25390246441303524251942918),(1376,6198817625339981004823),(1377,833250047327371304),(1379,139101979771037),(1380,139102986346653),(1381,139102516584605),(1382,8560158546095726952584),(1383,725165861937872960),(1384,725165861937872926),(1385,247720521641435143),(1386,1139531666702352538),(1387,8523301086745796616327),(1388,8560158544446727987336),(1389,1139538263033618601),(1390,7969862734086948462728),(1391,8781555503777529012360),(1392,7416460413525734768776),(1393,9334921797191997825177),(1394,8560320698775009566884),(1395,16980558062),(1396,17614360265099242864697709635766894596),(1399,32989040255012),(1401,1139531116677685405),(1403,34088551882790),(1404,3837377660034230853670),(1405,76473634987712128990462130),(1406,50583239565341),(1407,53332018634781),(1408,8412616123095850721344),(1409,869283249305419806),(1411,16845750444),(1413,55531511914569),(1414,810733700538114069),(1415,7121298999747529662621),(1417,7010605009111549714582),(1418,184665178586136593),(1419,8412616116498780954676),(1420,83015275585556),(1422,32038895686789422668677150),(1424,9002839869819446468756),(1425,382835108740366361),(1427,9335097462319832473764),(1428,3800308532600386084889),(1429,864776896871931929),(1430,9297861642867714990100),(1431,47833453879321),(1433,463926291520200745),(1434,1026940575633997924),(1435,58337681405931764137058449),(1436,292764214899236889),(1437,139104731644094),(1438,105007051751446),(1439,711616573504430103),(1440,30240126844950),(1441,8560320698775009263749),(1442,238708374114467845),(1443,3726571094801937383432),(1444,8449599696438547423365),(1445,1134993975838171159),(1446,9999974485),(1447,1108004270019092630),(1448,9002984003701568995476),(1450,14647012062339038109700),(1451,130857454641328),(1454,1026930678283706420),(1455,68725181227028),(1456,144296838723706290810476723457673614475268),(1457,17614360195766137003243353391516139524),(1458,120411020517574),(1459,869298644079460476),(1461,73752887558569537844977832),(1462,604180027954741832651149353093),(1464,1139548161053663293),(1465,9261364504478491115668),(1466,9334507411593541099561),(1467,9261364506677715837076),(1469,9224218816401206665373),(1470,846777897163235461),(1472,95668787273879),(1473,1108003719927218247),(1474,139105000005820),(1475,555361594152593699966346006912925086269446),(1476,56630687899670),(1477,846777897163456533),(1478,7969952822025031950489),(1479,869298094524858513),(1480,1071983718196297894),(1481,1022420481855627428),(1482,1022418282630906004),(1483,968391031027835033),(1484,1126035159524974767),(1485,3837283095438514528273),(1486,959376134184804486),(1487,8449437547608159715461),(1488,137455463161919),(1490,117658348609669),(1491,3911173669917072728105),(1492,463926292795432998),(1493,70126220951342272520454278),(1494,7859218307238809895077),(1497,68725181423645),(1498,9076870068535266418886),(1499,73752444949314401467441285),(1501,8449599694789079015572),(1504,9298185943824139460677),(1505,125355601207437),(1506,391848905400434719),(1507,1135032463845720169),(1508,73752444949314404689027219),(1509,1040457420756091049),(1510,869295894964854944),(1511,806178421851021337),(1512,7047444454062500708488),(1513,9002857885867424759941),(1514,137455463809199),(1515,15504023750),(1516,16980287693),(1517,16980558014),(1518,463926290647785513),(1519,139102985683040),(1520,11732629165626513375262),(1521,9261373529272213880982),(1522,722988418703555085364703068164),(1523,137455463686303),(1524,3837386691975651647561),(1526,1837535725022380082),(1527,292764215704543257),(1528,463906499438460975),(1529,463901001544548359),(1530,1393940871581444104355520597332455419044478980),(1531,15089819494550180372486),(1532,454914145603756037),(1534,34088551653395),(1535,53332421550148),(1536,16980304062),(1537,454892702778163205),(1538,134702322122836),(1539,106115690315806),(1540,382823562593116179),(1541,247715573772001300),(1543,14832279637),(1544,1139544860908814523),(1545,1076488417469587590),(1546,139102650900639),(1547,6789194545579271716903),(1548,887303695062114436),(1550,1010191112317746775529590734914),(1551,1044961021591658672),(1552,972895731106570441),(1554,138549740183592),(1555,140213118500505720982149428001397092171780),(1556,247725470047715335),(1558,869298093987987615),(1559,7785431306752970793092),(1560,127557242003632),(1561,3837377657284981891077),(1562,328785314934104086),(1564,279253416822431769),(1565,76170185763930494244798588),(1566,51682885427231),(1567,9298059812248247607377),(1569,7969822190145161560199),(1570,869299194304921745),(1571,139101979844796),(1572,4624916815565338378304592417194137),(1573,604183654732200676539210301572),(1574,9003002020299101733012),(1576,6174711875),(1577,139104597016749),(1578,17614319707706164307739722080800120838),(1579,7859159753297432559764),(1580,9003056068993060610221),(1581,9003074085041173471396),(1582,9076770979996407218326),(1583,130857722839121),(1584,869298093987979421),(1585,2150158272886700134584118252052486),(1588,139102516682909),(1589,1639378441399214124),(1590,454914145604149268),(1591,52232909922324),(1592,4058752127208975425609),(1593,869298094323605664),(1594,486445941273698340),(1597,75566940623003906559590578),(1598,9003002018649834406021),(1599,1639378441399271473),(1600,119860593524832),(1601,1108003720128962710),(1602,16980435159),(1603,238708374383042582),(1604,1581231),(1605,855780147206545558),(1606,1108005919353659542),(1607,247715023881969684),(1610,46733808017433),(1611,8117540287063193264261),(1612,1139542110049312935),(1613,9076843046387410657481),(1615,3837386676580274069545),(1616,1044962122311262409),(1617,30239858483222),(1618,247725470584791078),(1622,8449455562006065258644),(1623,2048231),(1624,1695934),(1625,7121298999747328344217),(1628,382841706011574301),(1630,1139516820744765464),(1632,9003074085041039106244),(1634,1556591),(1635,8043649699386536173714),(1636,70126147096801536703266948),(1637,1139540462862344349),(1638,9334921797191528063129),(1639,869295894494961817),(1640,65289115531152180200521876),(1641,65289410679062857111486612),(1643,139104798605500),(1644,8449478083853298245780),(1645,8449581680390569533588),(1646,609136625549358437523493552262),(1647,1108004270019068039),(1648,562980193548083220),(1649,9335178535360133603501),(1650,139103590424749),(1651,105007051849750),(1652,139104731127967),(1654,279253417023758361),(1655,3579060193705750372372),(1656,9002984002601856114836),(1657,1040450275608510671),(1658,9076770979996205637767),(1659,855740560827670569),(1661,8560262141533687939208),(1662,118211795427478),(1663,201218077605927),(1665,70126220906298579530875015),(1666,139105000005852),(1667,32989040254996),(1668,8449478080004202143892),(1669,1062977069368484009),(1670,8449599694788474871961),(1671,968373436022988947),(1672,9003002018649833898131),(1673,7121298999746992775313),(1674,1071986467646464175),(1675,8449581680389965119635),(1676,14027448510),(1677,8781695141207319584934),(1678,1108005919353659527),(1679,16980418748),(1681,391843405828882440),(1682,207996898847158476719700115462),(1683,1837536825943236669),(1684,1062977069301235887),(1685,972895730300821639),(1686,4058752127205888016406),(1687,9298028309044914290812),(1688,7969880750134456926341),(1689,262472306053458110236139733022),(1692,120410953269398),(1693,981901280825409620),(1694,4058752127205888040982),(1695,9002857887516893552804),(1696,1031430430090764457),(1698,591805464962424588981524570308),(1699,1071984270166999238),(1700,127558852591782),(1701,626473225859560463716573192213),(1702,887308094182588581),(1704,16980492503),(1705,981897982155882520),(1706,51682885427225),(1707,7121303483549437304856),(1710,238707824627228694),(1711,47832447205383),(1713,1067469673342738564),(1714,7859258841835083341957),(1715,127008962699465),(1716,139104597156028),(1717,9002961468658854166676),(1718,16980435134),(1719,9335097462319832539309),(1721,1031442526463664276),(1722,47832447107091),(1723,1108003719927611415),(1725,130618134431408136),(1726,163423802254450952530827460612),(1727,529902416561064883994167001236),(1731,76473561164699339545084060),(1732,454892702778335252),(1733,7822122094977765023765),(1737,1024054),(1739,119687567288493311217205314),(1741,990909029500002437),(1742,391847256133091353),(1743,391847256133115929),(1744,139625333820366856),(1745,9076870067985174806567),(1746,1182079702824601934320332160512943456423944196),(1747,3837377684775725506565),(1749,9076870068535266394247),(1750,2150187984958800258232302042628102),(1751,3837386685927331012676),(1752,3837386668332997222408),(1753,463904850171043881),(1757,137454927274174),(1758,604186074354943536044875022504),(1759,17613609726801645310645872814238875652),(1760,31133566525269388095316006),(1761,468429893160902701),(1763,70125630574459423940616337),(1765,1949759),(1768,3837251556495415607321),(1769,90713736257586),(1772,454896551270432809),(1773,1035941177416278159),(1774,55531042054164),(1775,454910296507981849),(1776,15089828501747556081668),(1777,137454927143102),(1779,391843405828792327),(1780,15089756444154457636868),(1781,828761848245551165),(1783,1071986467176579241),(1784,62871559003799853940744334),(1785,1139548161256030396),(1786,119989097627488584571437060),(1787,468430992672546863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1950044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c3e181331311 0x18c0014133857a 0x26c0118133012e 0x1f14000c001057a) (w 0xc424809c8007 0xaf4038800108ca 0x17b419c86f48003 0x2c4153816103c2)) (q (w 0x34cc4ea88670fa2 0x370c20a400390e2 0x26243d089b680c7 0x100c0fc407191fa) (w 0x4a421483af1786 0x1e9204bc68504b2 0x2d4228868707ba 0x2e1c333861510a6))) (q (q (w 0xa5414f82a51b5a 0x257424880071aea 0x364c2e58b0b0b9a 0xaf4011858d0002) (w 0x9b442082ca813b 0x85c02183910792 0x35f43fa8d5f0546 0xb3c2f6809d022a)) (q (w 0x26c2e685cb0966 0x364c15e80050922 0x112c699409d8002 0x189c03840b193aa) (w 0x1404d86850c66 0x1c6000809d057a 0x1a1c37f81e70f39 0x1e7204ec4910fa2)))) (q (q (q (w 0x1e9205ac4910fa2 0x1a3c05a874b0826 0x27610b809d080a 0x328c1e4834501a1) (w 0xd8c4db40b5853e 0x30b208ac8fd1312 0xd7c4db893d03e2 0x45402e82cb0267)) (q (w 0x7ac2d480b5028a 0x18543d283fb03ca 0x3cc04d88710cce 0x25746cb887d0d16) (w 0x1f44414829f0046 0x9b434481e70922 0x2d7c07e810f013a 0x1c431f8b0b0b96))) (q (q (w 0x364c00082bd000a 0x155402e8114816b 0x1e943a683c30672 0x34208ac29f0c7e) (w 0xfec0f281eb0266 0x19a42f68145022a 0x2d42c685890b2a 0x1f446cb8829053e)) (q (w 0x257401184910136 0x1a240f3826d01e6 0x3f4087809d0d16 0xaf40028b0b16be) (w 0x364c038863f0b96 0x199c58e40b58002 0xb2c3e18ca30006 0x1d342c680430f4a))))) (q (q (q (q (w 0x357c15185ed0792 0x1a2c0f380b502ca 0x43c04e826d0d12 0x2d7c58585cb01fa) (w 0x124401180710c7e 0x364c4ae82bd000a 0x3cc6f540038002 0x249431f8b5f0f4a)) (q (w 0x190c1e68269012e 0x1bcc481898f137a 0x26c00280030dda 0xe3e28001057a) (w 0x2f6c4bd895512ad 0xf344ca8c071356 0x2654331839512f6 0x26c2e680fd1342))) (q (q (w 0x1a1415e8023000a 0xeba038c0010006 0x265410982690856 0x26ac3e8897b042e) (w 0x1c44d084911b2e 0x26c01184b3095a 0xc00082bd000a 0x1c62e585cd01e6)) (q (w 0x1c0ae8c270541 0x1bd419c882c812f 0x17b41c883c904da 0x357c1518217054e) (w 0x219c04b87d102ca 0x198432e8d9710da 0x27641c8cb2812f 0x27405ac0e51325)))) (q (q (q (w 0x199c4db88fd03e2 0xa94220858d1b5a 0x35d414a80fd0bda 0x1e248800702ba) (w 0xa941b08be11b81 0x287a04ec67d12a2 0xf341c6894701c6 0x26dc05a839503e2)) (q (w 0x27634282bd013a 0x274334866710e1 0x2d62568491109a 0x2094333884b0139) (w 0x163437a83390162 0x17b41c883c904da 0x357c1518217054e 0x2d443387d102ca))) (q (q (w 0x12442598097000e 0x173458585cb095a 0x26c00180710002 0x1e15e80050046) (w 0x1a038c831136d 0x1c415e80230cde 0x26c00180070c4e 0x369c6134007857a)) (q (w 0x19f43eb82a712ee 0x1a04bc0010922 0x54462409d8f8e 0x2744d040b1801e) (w 0x34638f898c816b 0x34cc6d682a31789 0x2d404e8491012e 0x1c2e584ad1616)))))) (q (q (q (q (q (w 0xaf4011858d0002 0x45600a88c081c7 0x4ce04e80031421 0x111c22182fd1129) (w 0xb3c4e583c50cd6 0x9cc13685cf0e9e 0x20f401584ad12ee 0xc00084910136)) (q (w 0x183c05a809d000e 0xd22015c2bd0046 0x78649e81618172 0x38c50585ed02c6) (w 0x262409980b5012e 0x38e04e82bd0136 0xa941538d751af9 0x1cac57341e58922))) (q (q (w 0x32040f28a0b0efe 0x262448f8ac90ca2 0xa9c11e818c83cb 0xd241b38a0b066a) (w 0x124405c8a5f03cf 0x2e40f38a8083d7 0x3f40f586550afa 0x199c49e81e503be)) (q (w 0x1ddc071853f0c1a 0x124404d85c71312 0x2d404e8023000a 0x12cc58585cd0266) (w 0x1600082bd0b96 0x3c00a8013118d 0x2cc06085ce81c7 0xac14a82a30c7a)))) (q (q (q (w 0x12443348449178a 0x1430780b5000e 0x282a003c2bd0046 0x2744c4802b83c2) (w 0x143078097000e 0x26c01180b50266 0x25444d34005857a 0x28843778001059a)) (q (w 0x23b2000c003000a 0x241a001c00101a6 0x249c2a340058f86 0x172c62880f9095a) (w 0x26aa003cbf90b9a 0x1d943db40238f86 0x26e3e18946812f 0x19d204ec7270639))) (q (q (w 0x2cbc2568dad0086 0x55c58585cb000e 0x19740118491000a 0x2c0c0ad40b38cc2) (w 0x24444ca83cb180e 0x23c42e68105016b 0x1082060c0b30006 0x34e24684890836)) (q (w 0x23cc47481f108ba 0xeec338413394fa 0x1e9437f8b63105a 0x1f641c8883f00c6) (w 0x19f427087510f96 0x34a031c1570922 0x64c1e482250882 0x18c5fa8de70092))))) (q (q (q (q (w 0x12441cd83cb1422 0x4145978bf902ae 0x172c25685cd01f2 0x16346998615136e) (w 0x4cc2e58b2f095a 0x405980c10922 0x6e407440b38006 0x2c2c00384ae8183)) (q (w 0x23f44d080d3948e 0x2cc33386690cc6 0x1f0c4ee86b28167 0x56e085823081d3) (w 0x3a6059800501d2 0x23c40dcc46f0b99 0x1ef403180d083c3 0x24bc699845d0c2a))) (q (q (w 0x3e4256858d1326 0x172c597810b020a 0x124447e8bf90b9a 0x18e07480b303c2) (w 0x23cc068c10b0b99 0x318c2e640e992fa 0x23c41c58d5f12ba 0x786248890711de)) (q (w 0x199c0f080d30371 0x2cc07480630cd2 0x2ce0008c2480c7 0x29443e18ccf128d) (w 0x2ce03180b30002 0x2cc0c281f107d1 0x2ce031800114a2 0x333a074c38b1abd)))) (q (q (q (w 0x1f0c4bc894707a2 0x24320dcc0630002 0x24b44af8111082e 0xe0c557893c83c3) (w 0x6e4059800103c2 0xf444b740b380c6 0x333c49741e18002 0x78405985cc83cb)) (q (w 0x26c2059c0630372 0x21244db41b99616 0x2fda059c0b303c3 0x44b741e781d2) (w 0x111439382ba83d7 0xfc56c8ae10612 0x27943ee808d0dce 0x1a144ae8b0b0a8e))) (q (q (w 0x121a0f7c3830922 0x3f40f7409d813a 0x29440f5824d021e 0x452883e90002) (w 0x109c12940fd9422 0x12220f7c48d091e 0xdb41bb831d04a6 0x3f42e641ef83de)) (q (w 0x2fdc074896081fb 0x257c4ae85cd0a8e 0x7c6248800112f2 0x198c4c48bb30499) (w 0x123c21682528423 0x247c10bc383091a 0x8f64c485cd0222 0x9b60888b0b1231))))))) (q (q (q (q (q (q (w 0x284433182110479 0x19a433380fd03e2 0xf4403180b30cc6 0x198c03180fd03e2) (w 0x26dc05986670cd2 0x20e2031c0b30cc6 0x28644838cd9020a 0x2ce00180f30f86)) (q (w 0x1f0c4ee86b3120d 0x247a059c0630166 0x342448f40fd9606 0x3cc47e81051412) (w 0x109c3b183de83e3 0xa1c3bd8cd9076a 0x18c0f880028423 0xcda059c5cd0166))) (q (q (w 0xe0c3de8c610e4e 0x56c00241f188ba 0x8f6384825282b7 0x9f6059815b11f9) (w 0x59e00a801302cd 0x2cc0ad820d04f9 0x1f0c0f540b38b9a 0x1cd439c869a82b7)) (q (w 0x1d7c3938337185a 0x11740f687bd0ea6 0x24b4331896e84fb 0x243412c84a104fa) (w 0x25e213ec95f0222 0x26a0adc00102b6 0x844504409b8cc6 0x2abc04d421187a2)))) (q (q (q (w 0xf441c182110137 0xf4404d421181e6 0xa86088824c8137 0x1e415d42bf9312) (w 0xb1617682e51476 0x1b8c12982830e12 0x116c1c183d11316 0x1c2437182c4859b)) (q (w 0xcdc12989210506 0x44422d838307a2 0xafc247848d059a 0x8441e883830136) (w 0x18e03180b302b6 0xa0c04dc7090d3d 0x18c2e640b38dc6 0x26a4587406383c2))) (q (q (w 0x56e4888c071262 0x357c3bb842b037d 0x17b4003826701ca 0x12440ad81570b96) (w 0x6fe07c810501e6 0x6fc1e5800701c9 0x3960018799072a 0x6fe0748bf71839)) (q (w 0x1244072810b11e2 0x198c330865d0b9a 0x105c49740e580c6 0x3cc07e83b9161a) (w 0x199c06940fd820a 0xf2c07e866901a7 0x1e641ca89a11312 0x42c47e40fd8006))))) (q (q (q (q (w 0x3942e680fd03c3 0x108424240e580c6 0x7c447340fd84c6 0x1e641ca88e90222) (w 0x2482108c6630006 0x10ac66c893f082e 0x3344c542c58796 0x844082810b058a)) (q (w 0x198c3c7800301e6 0x33603180e50b9a 0x8342158cd91411 0x3342e680f311fa) (w 0x336072800300c6 0x2fdc4af87ff0771 0x294c25684e10a8e 0x1dfc38c85cb12e6))) (q (q (w 0x95422e8bdb0f7a 0x198c2488001125a 0x396079865d0cc2 0xecc17a83970841) (w 0x8463bb842b075e 0x2abc548841f0841 0xf4449782c584aa 0x4440df815a859f)) (q (w 0x3941e88211059e 0x18c066849101e6 0x39632e86610cc6 0x56e21583eb1541) (w 0x225a072c0e50b99 0x12320dfc00f002a 0x10bc20f82530842 0x84415f82f59522)))) (q (q (q (w 0x56a15fc3d101e6 0xafc2e642f787a2 0x33407282bf83d6 0x29441dc40e580c6) (w 0x172c079827d05fb 0x25c449682550b9a 0x2a1213ec6630002 0xf4417a830f84aa)) (q (w 0xbdc1678aff0673 0x18c066866304fa 0x33403182bf01ca 0x3964d686b2819b) (w 0x14bc133800714dd 0x134c250805d1bce 0x172c59780cb1362 0x26ea133c9ad01f2))) (q (q (w 0x14bc36f8a6f000e 0x64c12188d90116 0x134c06589b104ce 0x55c2e58b2f0942) (w 0x181c07280f9132a 0x17942e386610cba 0x23cc0008963135a 0xda2003c0cd136e)) (q (w 0x118445040e597ce 0xecc13ec36704cf 0x1e3c05c80e50ec6 0xa2417442bf8eee) (w 0x5c41e388bf053a 0x2340d5814502da 0x128c4dc8a6f1362 0x2fdc2e58547095a)))))) (q (q (q (q (q (w 0x93c4ca838b01d2 0xafc4be81111226 0x44b189ad01e6 0x26c20b6c9330b9a) (w 0x12b425189b9028e 0x172c5fb84a10a8e 0x1ffc53b80e90b9a 0x198c330865d02da)) (q (w 0x3344d680630002 0x2ae2003c007030a 0xda2031c763072e 0x1d8c031827f19d2) (w 0x5b63bb83b3075e 0x1e0668007136d 0x1a066c7531511 0x37a42f641718f8e))) (q (q (w 0x11240b18bc5052a 0x1a820d5cd330a8e 0x452167c3b70eda 0x284208ac00f0026) (w 0xcee0b880070f8a 0x23f2106c20d11f9 0x283a1a2c0070f8e 0x2cf43dd4349948a)) (q (w 0x248c27e877f0092 0x10dc3b1834886c3 0x24f448f80e50dce 0x2e43c7877713ca) (w 0x2cbc269858d01a6 0xc2f285c71342 0x173408280f31616 0xd143e385cb0942)))) (q (q (q (w 0x1a7a069c33b000e 0x12841a2c6e30e0a 0xcec47f82870b96 0xb3a1a4c0d30006) (w 0x279414384370dca 0xb3e3bb8a09123e 0x1f6443983890ea1 0x10dc26d84d9076e)) (q (w 0x282448f82cf050e 0xb3e59786150eee 0x2cbc16780cb0411 0x1f1c248833b1342) (w 0x3e4082802701e6 0x1c2e584a10b9a 0x9e00180d30692 0x6aa069c4db0bd9))) (q (q (w 0x7aa104c6690cce 0xafc49e42cf82e2 0xd8e1e786690693 0xd8c0d586670691) (w 0xcec00380f31342 0xb3c1e781710922 0x173401384ad0966 0x33a403141ab8b96)) (q (w 0x32b41da83670ec6 0xba2167c2870eee 0x2e143718367055e 0xb3c09688c500f2) (w 0x268c3c782870286 0x119400089611586 0x118464541438736 0xb3e1e782ce86c7))))) (q (q (q (q (w 0x1ef45c484611581 0x25a450b872712e6 0x1e3c5c2814706ce 0xb3c504437792e2) (w 0x172c07984a106ee 0x5c40d581430b9a 0xcec00384650002 0x4444774027804e)) (q (w 0x26820a1cb0d11ce 0x285c50541ab82e2 0x16342c98a53059f 0x1d4433e82ce86ef) (w 0x272c1bb8d330c2a 0x79c44c82190676 0xe2c4e585cd0922 0x28240b880070356))) (q (q (w 0x1e0b880271312 0x2622069c16501a5 0x247a013c171004e 0x86c072421995a2) (w 0x1e3c38286e30166 0x374a072c93d0ee6 0x7ac5c2834507f6 0x6ac00380270716)) (q (w 0x128419d878f02e2 0x298416840078b96 0x5c613e8a5e804f 0x2d20d5c66f000d) (w 0xc0008133165e 0x183c699858d0f8a 0x2d6003863b0922 0x30240848de70fb9)))) (q (q (q (w 0x9f60b186a50326 0x1f4408480730e79 0x82c14a83c90092 0x58c0008b2f04fa) (w 0x21c44d088fd0093 0x18ec24886690a8e 0x284405a80070c1e 0x16341138d32816b)) (q (w 0x4145978157031e 0x18fc31e89ab120e 0x1244003860f016a 0x2d40b88930816b) (w 0x2af2105c0070c4e 0x9f63c780070c4e 0x1f4449380d306c1 0x224c2e7810901f2))) (q (q (w 0x20f433585671132 0x23f459781570b1a 0x1e3c3cc80070c1e 0x2cbc0b888e881a7) (w 0x34c31e8d330b1a 0x183c313820b04fa 0x6ac05a8491000e 0x1d3c4bb846c81a7)) (q (w 0x159c2e78d4b1396 0x6ac30788fd107a 0x189c530878f0f32 0x173a07cc669000e) (w 0x196c08788ff0966 0x151c02488f30412 0x268407c863d10e2 0x2d453080d30cd2)))))))) (q (q (q (q (q (q (q (w 0x6ac003860f0c4e 0x6ac4d040b58922 0x34cc31d81e881a7 0x1244003860f0c4e) (w 0x35fc4b740f98356 0x42f285c70252 0x247c2c685ed028a 0x2d40d5821901f2)) (q (w 0x28440b8893c81f3 0x1c31380f90c7e 0x1f140c340f98356 0x85a084c627159e) (w 0x28443f8891f079e 0x189c48f81091592 0xba2084c00112de 0x282404682870dca))) (q (q (w 0x173c06584b313ca 0xa542f6829d021e 0x1c42248bc50412 0x58c084863f0c7a) (w 0x44b789a1079e 0x6ac003860f0c4e 0x1c607c80b50922 0x26bc2a380491a65)) (q (w 0x1c30786330c76 0x352024cb2f0b1a 0x19bc4c440b5817a 0x173a038c071000e) (w 0x1244d040d58952 0x1c31989cd11fa 0x3e63e28ace8093 0x42608d81271195)))) (q (q (q (w 0x44b783d1042d 0x18fc48f804901f2 0x18cc3f880070c66 0xde41304049800e) (w 0x1b9c173810f86de 0xa540e082288237 0xe942e780290fa2 0x201c074838b03ce)) (q (w 0x1cc0ab873c824f 0x61e0a88d5c80e7 0x23f410680731341 0xe6c00081ab139a) (w 0x93c499407380e2 0x2fdc2e741c1861e 0x34cc33585671132 0x49c44341e98c1e))) (q (q (w 0x183c0f48a1d111a 0xf4417a412781d2 0x272c4db8acf03d3 0x2844248891f024e) (w 0x19a443841278716 0xbd41148a5b0fa2 0x26dc01481e307a2 0x32e454983a30b9e)) (q (w 0xe2c09381110c7a 0x25bc50880d301d2 0x12403984910356 0x1c4003860f0002) (w 0x544113818e800f 0x265417a89aa8093 0x1ce000896080e3 0x17aa069c2111329))))) (q (q (q (q (w 0xe544794127828a 0x26ac0ad89948357 0x78e4bd87c30006 0xc4bd83cb1329) (w 0x34e06989aa8413 0x78e3e3820903c5 0x23c2104c2f51325 0x944488420b81a2)) (q (w 0x1c40a889951262 0x18cc00188f10bd6 0x1c0f1820b0c6a 0x24c46308910841b) (w 0x5444ca847f0906 0xe0c245421794ee 0x24444d582298862 0x2ba44dd424f980e))) (q (q (w 0x26c453786df0966 0x65412188d884fb 0x9f4297805d0116 0x134c10b824f1362) (w 0x173c2f484a10196 0x5440aa814b0922 0x83453b85eb0216 0x18a431986350c62)) (q (w 0xc00380010416 0x78c2e385e50c0e 0x78e25382fa8297 0x6aa0a5c7c70295) (w 0x8a4483420b8f86 0x23a412880030f86 0x355c4798aff11ce 0x23cc10585eb02c6)))) (q (q (q (w 0x1c0a587c71aaa 0x264c666890e8297 0x25ea069c99501a6 0x822105c9ab0422) (w 0x82c4ca420983de 0x1cc0008a7701e6 0x82e2e681850f86 0x26540698ab10411)) (q (w 0x82c31386330c6a 0x6140008a7700e6 0x244412c807081a7 0x166c3db40718f86) (w 0x1c657f80708413 0x2652105c6490cc9 0x453b807300e2 0x1b9c2974071830a))) (q (q (w 0x1c603880d280e7 0x10c42458b1306f5 0xbf44af8aff121a 0x173407987c312f2) (w 0x258c496825508ba 0x29543a9894c81a7 0x24342188ccb0916 0x189c319863512f2)) (q (w 0x24b422e825501a6 0x258c2f5814502c6 0x1c0a580710002 0xf446678b4a81a7) (w 0x2bfc0f2420d8f86 0x58c106815b0672 0x1d42106c3d10bd6 0x85e3ee86891a4e)))))) (q (q (q (q (q (w 0xbec26a81e318a9 0x52c106807083c7 0xafa114c0d3000e 0x58c4248933169a) (w 0x8a400380710bd6 0x704233424f8296 0x173457f80f31226 0x17942e3824f12fa)) (q (w 0x8a42f58163028a 0x1c0a5807101a6 0x19240e581fa849f 0x14b42d785b30cca) (w 0xd120e5c08d0dce 0x181458081ad05b6 0x244c26981c10396 0x2bfc2f480f30942))) (q (q (w 0x93c3ff85cd0b96 0x17ac0a281631266 0x42f285c71092 0x34c003814b00e2) (w 0x18cc0f141fb8452 0xe8c601821683c7 0x113a10bc5cf074a 0x109418989bb0e4e)) (q (w 0x147c2bd8a2715b6 0x79c0d681cb0b46 0x6ec373821701e6 0x134c0f189b1011a) (w 0x5742f489330382 0xe2c2f5814502c6 0x1e3c013897d01d2 0x18cc31a89c11226)))) (q (q (q (w 0x34c11481fb0c4e 0x52c248800700e2 0xabc05f805a804f 0x54009801680e3) (w 0xc1c6b640bf801e 0x1f1c01340d392b2 0x4ca074c9a1004f 0x3a46aa88ef187a)) (q (w 0x9c00380010006 0x26dc52d81ee8007 0x2cea099c5eb02c6 0x1eba0a5c77f0e5a) (w 0x1e3c3bb81c186ce 0x43ff81328397 0x9c00189a103d6 0x30f40f241e3800e))) (q (q (w 0x26840f581e312fa 0x1c00080030ffe 0x355447e4003804e 0x78e013800701d2) (w 0x58c2e680f30691 0x28441e785eb1342 0x78c3e2800112de 0x262400380270006)) (q (w 0xf3c1a441e5804e 0x7020f3c00112de 0x4b4465807900e2 0x17a426981e7023a) (w 0x17ac0a28163127a 0x28443c787771342 0x1f14313800112de 0x1c013800303c6))))) (q (q (q (q (w 0xe013898903ca 0x302038c02913f1 0x1a2433f40c1871e 0xa43cf862d0ea2) (w 0x2ecc2e685cf0bd2 0x28440798a930746 0x58c52d82f508ce 0x49c2f589a10716)) (q (w 0x17942e389b707a2 0x49e000896f139a 0x17341d2821700e1 0x14140d940718b9e) (w 0x3cc084807100f2 0x27342f285c708ce 0x1d443c5882c8213 0x137c33e8bf10a8e))) (q (q (w 0x101c13a83a08367 0x6cc0698a0a8383 0xe2c26984ad0382 0x273408987d917ee) (w 0x34c0728a0881a7 0x2844000896f0942 0x19f44bb81b281a7 0x13f45ef838b0382)) (q (w 0x34c2e58627143a 0xe2c65c8a110a0a 0x2fdc44681130fb2 0x352450540d3939a) (w 0x6b426c82e105ae 0x3cc069860513ca 0x44b785e50b8e 0xe2c65c821909a6)))) (q (q (q (w 0x18443ee8bec81a7 0x1c4065802909b2 0x17342e78a93042e 0x247c10c810901a6) (w 0xe2c0b1815d1972 0x17a402387c501d2 0x78c09385eb028a 0x1c00089cd12de)) (q (w 0x1992001c003004e 0x4c0df40078e56 0xa600980b0804f 0x7f4038c1c901f9) (w 0x15fc1c080aa8163 0x98c05881f9090a 0x2ddc556407180e2 0xbb2055c7770856))) (q (q (w 0xa1c6a086e50842 0x32e37187428163 0x1b8c3828773013d 0x333448c409f9a0a) (w 0xa069c9b113da 0x1f0c50640e5934e 0x1f1c50640e98006 0x1a9448140fd8006)) (q (w 0x84417b822501e6 0x288407e89bd03de 0x263c000897501d2 0x2812074c0e50006) (w 0x64442a8de7003e 0x190c50a41098b9e 0x2492093c269050e 0x3cc08283b7086e))))))) (q (q (q (q (q (q (w 0x1f1c51081090eee 0xe241c981270f8a 0x26f40ab8b2f0ea2 0x3a41e783cb1206) (w 0x275c37885450de6 0xc4c7800112ea 0x83409940e981ca 0x240c1e780fd137a)) (q (w 0x263c07280e91aaa 0xbcc000800312ea 0xa0c59340018006 0x28a455280708007) (w 0x1c8c35b40718852 0x9845838b7a81cb 0xe0c04e87bc81d3 0x3f63948744813b))) (q (q (w 0x42638286e30d39 0xed41b3876319d1 0x1f843ee4127875e 0x2302099ca270a8e) (w 0x2ae20d9c08100f2 0xebc211842b024e 0x358a093c3b50ec6 0xe6350869d0072)) (q (w 0xebc1cb827f04c1 0x29e41b441bf8766 0x78e5d28d308393 0x79638384bd0d3d) (w 0xe666c8b930071 0x10b40f3c7270611 0x1d7c35041eb866e 0xd3415d41ef8ea6)))) (q (q (q (w 0x7ee2d9874883f3 0x83602e84d30a59 0x2a4210bc7090e91 0xcdc2474219866e) (w 0x96410c422984b2 0x116c1b6848c8433 0x9ea10cc2590432 0x43c694424f8556)) (q (w 0x32e213dc4250626 0xc5440a427d8716 0x2de04580b6857f 0x82a167c3130f5d) (w 0x14c27f420b8ca2 0xb5e2d38b9a85a3 0xbce33e82710d1d 0x295217bcce504a5))) (q (q (w 0x1ce41de42fb8862 0xc1e1218b1485fb 0x14b2184c7210d75 0x1c34131430f89a2) (w 0x1a9218ac7ad090e 0xfec2208489044a 0x42c1c583a31b3e 0xcee29e8d6c8673)) (q (w 0x311a1b0c7210e8d 0xec6a684cd085e 0x1c1436a869b0d3a 0x1aea1b4c6810ee6) (w 0xbbc350434d869a 0x1d0a177c7730d36 0xff438f8d6d0a6e 0x131414886a086ef))))) (q (q (q (q (w 0xee662384cc871b 0x1c643a143bf8522 0x100e1298bda87c3 0xddc480440599ca) (w 0x1d22203c0010d7e 0xdec25e84390b5e 0x104e34e869b0f22 0x10564b786cf1411)) (q (w 0xbaa212c72306c9 0x1d9420944378842 0x1c143b98b85109e 0x10e635f83768827) (w 0x107c1b2837b154d 0x1afc4e88705170a 0x2bfc50544438f1e 0x25cc1e882191246))) (q (q (w 0x420384390886 0x262c367895e880f 0x110e2218972888f 0x56c4c6444f8872) (w 0x6ac227843907a2 0x101e0008799080e 0x1a7434d842b077d 0x1dcc340870506d2)) (q (w 0xda635f8ab512e2 0x1c1414483b90d35 0xee63b986810212 0xefe47b841311fd) (w 0x114e4b4841312e1 0x11a649b8413127d 0x2a546c385710e91 0x2a4a235c7730e0a)))) (q (q (q (w 0xbb4088846d84d2 0xfac04682cd1346 0x121c23589e71242 0xf442e3838315c6) (w 0x435f83bf08a6 0x101c00086c90d82 0xefe54688e6859b 0x11be21b83550e85)) (q (w 0x108404683650e0a 0x1e6448680d31242 0x2822069c431083e 0x10dc1aa87430e0a) (w 0x271c1df4437811a 0xb3421883fb14ee 0xefe20380010d92 0x23fc1b284211551))) (q (q (w 0x25c2238c41f11da 0x10dc4f244739552 0x1afc1bd847315fe 0xd9400086c10d92) (w 0xefc23880d3083e 0x1b0436486bf059a 0x11ba069c4070002 0x293404683650842)) (q (w 0x260c477895f0ffe 0x10ac20f879901a6 0x1b0436486bf059a 0x2069c4070002) (w 0x34e20380d30d8e 0x52a166c6db06ed 0x52e1b2842f04a6 0x268c1dfc6e10825)))))) (q (q (q (q (q (w 0xefc50444079336 0xaf4227441393ca 0x22da21bc0010d92 0x113e00a800f0026) (w 0x114c21c86c10885 0xddc4c644398d7e 0x266c16689a48887 0x43608d5508a7)) (q (w 0x11bc6aa840688df 0x56e1e5815a880f 0x257c4b083d70671 0xce60698437030a) (w 0x1c3452a875307bd 0x110c06886270f62 0x436080d30d7e 0x2c343e6892088df))) (q (q (w 0xe0c23481f108d6 0x435f86630b8e 0x34c2378339080e 0x7c4237841283e3) (w 0x189c66b87ba83e3 0x1e3c6cf80d10882 0x298460782108673 0x7c400084390796)) (q (w 0x1afc22141f1886e 0x28b422944078d82 0x101e00086c1080e 0x28b448787cd1311) (w 0xfec2158431161a 0x108455489a28873 0xd94203843912c2 0xfec21b80010d7e)))) (q (q (q (w 0x34c0f8842b083e 0x31e31380c683e3 0xee61dc84250e85 0x2d744c68a4d0706) (w 0xee2203c6bf0f32 0xe0c4d189a50e0a 0x1096427837a8773 0xe61e582870071)) (q (w 0xda43638339080d 0x141400086cd0da6 0xce606985c703e2 0x1b1c19c86bf0771) (w 0x141436986cd06d2 0xce62e3800103e2 0xce41fd8a2d0771 0x1b1c35f80d3080e))) (q (q (w 0x141436986cd06d2 0x56c2e3800103e2 0x436986cd06d2 0x34e2e381f10a0a) (w 0x2e143a18791000d 0x1a6c1938321188e 0x1c14340869d1b7a 0x1b244dc89bb0ee6)) (q (w 0x1e35f82bd0d9e 0x82a0f8c4eb0611 0x2bf4489427b84f6 0x2e14313827b0613) (w 0x1b044dc81bb0e0a 0x1afc3cc8a171376 0x1e3c003896312fa 0x26ea003c0d30002))))) (q (q (q (q (w 0x43c786c1195e 0x115407241bb81a6 0xd82072c77f04c2 0x16bc3a0427b8b5e) (w 0x1e4413086650e46 0xce63828b85109e 0x1d043a185150699 0x12f419c83670e46)) (q (w 0x26ec3408d6f0d36 0x1afc36986c91362 0x46a19cc7050eee 0x1d0c3a48c990a42) (w 0x108c363836f1362 0x1a045c289bb06ce 0xa1c1a2869d0eca 0x26e4382833912c6))) (q (q (w 0x34c00086bf0376 0x982003c0070eee 0xc8c3a140d38e1a 0x73c31241bb8e1a) (w 0xce63ac8755039f 0xc4a1a2c6c518e9 0x1dcc3c78a8117ce 0xc8434e434d8e0a)) (q (w 0x1b5462d43619b7a 0x1a4120819486d3 0xee603081928483 0x3062203c26b0741) (w 0x1b840f24035806a 0x7c636d81f083cb 0x84221bc6010c45 0x1dcc08442118796)))) (q (q (q (w 0xe363bd838c8213 0x36c221cc6db1935 0x125427e44438d92 0x2c61e580b088a7) (w 0x302074c31b01d1 0xf4410c40c181f6 0xb161e882c48433 0x27218dc4951b59)) (q (w 0xf2c038409d8796 0xe63bd803880e3 0x7b219ec2a90679 0x1b1417941ed88ba) (w 0x5b61e7816c85e7 0x1c2234c6c318e1 0x10c40f5407184a2 0x5b6108816c83d7))) (q (q (w 0x34a108c06f1a45 0x11ae3d787b10f26 0x1ca43a3446f8626 0x1ac0ca44718b5e) (w 0x11fe3708a7088e7 0x120e6b683530385 0x1b843a1834f0f79 0x2e141b387270e0a)) (q (w 0x41448644858f1e 0x444488449591da 0x128e0888922892f 0x6fa256c1111241) (w 0x1b044b944af86ce 0x282a259c9d112e2 0x1a25bc96f0d92 0x285c25944cd8f8e))))))))) (q (q (q (q (q (q (q (q (w 0xd844ef44d58002 0x1c143b980010d7e 0x27921b0c4d50d02 0x1f1c4b784850da6) (w 0x1354000800706c2 0xd843e384b686c3 0x36f21b0c0070002 0xda63408369064e)) (q (w 0x13564c586c11319 0x1f1c26dc7ef1415 0x137e50b80070002 0x247a272cdd30211) (w 0x13943af834d1972 0x2684540838b07f6 0x137c3828773099a 0x2f6a1a6c00706c2))) (q (q (w 0x13943af8ab907da 0x2684540838b07f6 0x1c232834d099a 0x137c382877306c2) (w 0x13363e38988869b 0x12ba003c007069a 0x1afc553434d8eee 0x43c1b387050002)) (q (w 0x4243b28b850846 0xd8426f8007050e 0xd9c6088260800f 0x1b044f443618eee) (w 0x1b1c50944238d9a 0x127a211c42313ce 0x12be0098015001e 0x9a26fc7910f55)))) (q (q (q (w 0x176a272c6450c96 0x139e2658b43006e 0x1dd43c789cf147d 0x1a0436b8ae489fb) (w 0x145e1a782608a0f 0x14e6322864b017d 0xffe1ff840b1059 0x102e200840d1059)) (q (w 0xb3e3ba864f059d 0x131c00980150931 0x10c229453b8996 0x5560aa83b88087) (w 0x10a1bac3750e8d 0x10e2f585ed0cc2 0x2cfa1dcc4c30c11 0x192c0b3445382ae))) (q (q (w 0x167c02d453f8c8a 0x247a27cc4f90d7a 0x3cc0958d070812 0x5960b28c288a83) (w 0x102c07d810d0fb1 0x150e1c58dd88817 0x15163b087631891 0x13043708cc119b5)) (q (w 0xeda2a3c7750e0a 0x1d843b18d65052e 0x15660868c028aab 0xe841d3838f157d) (w 0x1bf42b48a8107f6 0x2ccc1388953054e 0x16f42ec42a7800e 0x33a2adc7750c8a))))) (q (q (q (q (w 0x52c19d4561998a 0xcee11d818e8297 0x159e22985638206 0x1bf44a9839f031d) (w 0xfec5c28a811242 0x1c943a1439f8f1e 0x196c38286e30a72 0x15ee3318d548ad7)) (q (w 0x161e63485671212 0x23a42c4c6631879 0x55c2b145918b0e 0x11a42c2871c8b27) (w 0x1b9c48b8919017e 0x9a43ec82e71176 0xe8408380f700ba 0x1dd41cf818f0326))) (q (q (w 0x37dc3f0849117b2 0xf1c14e867d1b3e 0xe0c2b589210d82 0x2fe1c5815718d2) (w 0x23441b280bd14ad 0x2fc11282430916 0xe2c1c183c7053a 0x2f60ab845d18d2)) (q (w 0xe2c05fc2a5078d 0xe7c05e890c873f 0x31a40ab85931246 0x354c3228a54817b) (w 0x1dd4393872506ca 0x164422e80bd0f7a 0x22841b240bd97b2 0x28f422084870ad7)))) (q (q (q (w 0x121a2c8c3d10706 0x133a29bca810a6e 0x4240f187a91bde 0x3cc13485df0bba) (w 0xe2c3ba8d070742 0x1c9c3af876107f6 0x14dc1b28479038e 0x1dd41e8838305ea)) (q (w 0x2f7449f410997b2 0x2e120f1c3fb170a 0x376449f84cf8ad6 0x24b46d9844103c6) (w 0x1e3c2f285890212 0x11e445041098716 0xe0c17a853706ca 0xbd63ba81e387a2))) (q (q (w 0x1efc4a086630bd5 0x15ac52a41098212 0x32c43ba84e50ad7 0x191459a459588ba) (w 0x1e3c3ba8a55170a 0xd8c1b2459f97b2 0x32c43ba82a70b3e 0xa941e3814508ba)) (q (w 0x13642b042a78716 0xa9e22e86c9054e 0xa9c07186450ad5 0x2f643ba82c50b2a) (w 0x42422e8cb104aa 0x74c21d40bd817a 0x191431284fd0f5e 0x32c43dd86650ec2)))))) (q (q (q (q (q (w 0x2f6413382cf0eea 0x36bc4d841098f1e 0x1d1425085a10b5e 0x341c07985df0646) (w 0x28e40dd83fb0d7e 0x199438687251502 0x106422f864504c2 0x162449982670212)) (q (w 0xe6c3ba80bd1376 0x244205ecbd90f1e 0x24c463488f1030e 0x1ea462f86788377) (w 0x12843f641d38c4e 0x28fc2ec89a30dfa 0x1d843ba81d30cb6 0x94c1bd8727038e))) (q (q (w 0x74e217841f06ca 0x268c153c6fd05e5 0x1b240e98b851502 0x198c11682f512c2) (w 0x1dd40dd89311222 0x2f44d28c690f1e 0xd8e133836483a7 0xd8c52a86450051)) (q (w 0x11746588bd90eea 0x2f44ca80bd03a6 0x2f63c787c7195e 0x74e1e8808d15c1) (w 0x10ee1c183d1090d 0xda638286d506d1 0x10bc1b282531141 0x30c42b38d528ac3)))) (q (q (q (w 0x179430483830dce 0x158452a864b0c8a 0xe0c29b45678eea 0x1dd42b0856707a2) (w 0x239c2c381ba8acf 0x1dd42b381e318d2 0x12241c3825e8377 0x1c3412983d70a6e)) (q (w 0xe6c3ba85611502 0x122a0ddc1bb18d2 0x1c341298537034e 0x1c3412981891502) (w 0x6ec3ba85611502 0x9c41a280e28313 0x2a042cf86450dfa 0x2f643ba836314aa))) (q (q (w 0x69e2ca845d1962 0x14e401485931aa5 0xb141b18a550c8a 0x32c45ec8c690eea) (w 0x11746b681a708ba 0x17ba014c0bd0312 0x55c1cf418982c6 0x198c61e8994834f)) (q (w 0x197409941bb9266 0x143433c8025094a 0x8fc14a83a11a0e 0x16c435188d91372) (w 0x1364363875f0b42 0xc9c5398ae70e8a 0x23cc39283fb0646 0x1c342c986651502))))) (q (q (q (q (w 0x244c31386450baa 0xe2c167841904c2 0x99c220845f1376 0x6ec0848caf132a) (w 0x1f1c4de89ad17b2 0x2f41cd8775000e 0x1d1a014c0290f1e 0x9a44a940bd8a3e)) (q (w 0x25ec4d289a3076e 0x32c40b341098ec6 0x2a04386825317b2 0x1dd42b08a550c8a) (w 0xf346aa81aa8267 0x2f6c099815b12ae 0x1e3c5c2879904a6 0x1dd42b08a810e1a))) (q (q (w 0xfac67b892c8267 0x24bc4a0893f02b6 0x1dd40a581330cc6 0x4ce3c78561170a) (w 0x8b41098453031d 0x24440ad895701e6 0x52c4bd81091262 0x2a0437e878f170a)) (q (w 0x2a0438681330806 0xa463487750ac2 0xf2c24341098f8e 0x4240dd41338706) (w 0x33dc46241098f8e 0x54007815b0b2a 0x191400980e302ce 0x32c41b18a550b3e)))) (q (q (q (w 0x11743ba8bd90296 0x6ee0ab83068357 0x78e1e5827f0761 0x78a109c5d70d45) (w 0x4cc18a82630ed2 0x4ce21583830796 0x6ae08480290355 0xf4c332845f1961)) (q (w 0x2f640b882670c8a 0x4240d5897d0f1e 0x2f2014c0290f8e 0x17842ee86090dce) (w 0x1d603a80ba817b 0x2ee2178253038d 0x4263c784610831 0xe2c1798b711bb1))) (q (q (w 0x27c3c8853a82e3 0x1e44682409f9a0a 0x78e6588c808357 0x107c1b2837b01f9) (w 0x9c457789a081fb 0x8fe01483fb1312 0xbcc14accaf1415 0x282411f8a810dfa)) (q (w 0x1e3c4c4896f0eea 0x110457b423f8052 0x26841528cb1059f 0x19141b48c811416) (w 0x2f6411f865b170a 0x1dd44c4896f0f1e 0x19140f1423f8052 0x78e5ec8a6107d6))))))) (q (q (q (q (q (q (w 0x1d3c33e89cb0055 0x4c42f084a10d1a 0xdd446f402b8eea 0x182428f80690a46) (w 0x3cc2ee85e10326 0x23f411c8157031e 0x247c3ba85e50056 0x1bf439389a11596)) (q (w 0xd9c3938a39147e 0xc9e1528ba8862b 0x32c21a2c78f052a 0x27942d78745069e) (w 0x19143d48c81068a 0xd9c39389a1062a 0x1554573431597b2 0xd144f287750262))) (q (q (w 0x282405c87251342 0x297c3228c8112de 0x255c573434597b2 0x3204392834507b2) (w 0x26dc18a8a5f0c8a 0x10544b78bd903c6 0x8dc0c941e39412 0xa40f1823e862b)) (q (w 0xd160988a2e83c7 0x168450584d90a21 0x1ca43a187450daa 0x1bc109828d04c2) (w 0x192c640834511fa 0x1b4c3b287690f22 0x2e14212884f152a 0x1a143ba842b0826)))) (q (q (q (w 0x2f1449e42138e0a 0x282c4d082a504ce 0x26dc54083670906 0x25bc0f187050426) (w 0x78e11f80290eea 0x1b4413984ab0d21 0x8fe1b2846a8427 0x1c9c05d87610179)) (q (w 0x1dd411f838314aa 0xd542618476868b 0x2f430485250a46 0xd3e17f85dd0bc2) (w 0xe8c1b1c38b1341 0xbd42f2834486d3 0x29541fd8368868b 0x1dd44c4834501e6))) (q (q (w 0x16c403a88ca868b 0x1c2c09281391902 0x1ec4055879104be 0x6040998aad18e6) (w 0xd14565842b0796 0xe0c3ba823f05fe 0x136c13d89e480eb 0x2ae50486bf0d9a)) (q (w 0x24f4099c45d1961 0x262417a88fd030e 0x1914640864f123e 0x1d40ad80290c96) (w 0x2ba03ac02903c6 0x282c640867d0b7a 0x24f40848d6d1962 0x2f643ba89cb0a82))))) (q (q (q (q (w 0x2be1c58a3f0dfa 0xfb414d83530235 0x35b40468d9b0832 0x282436684db13ca) (w 0x1dd43c787af09fa 0x28244c489a1015e 0x28e401540af936e 0xd843938a3f0dfa)) (q (w 0x2344a5402b89fa 0x282436684db13ca 0xf3c1b089a10056 0x26dc50484fd015e) (w 0x1c7423489e48057 0x1f3c3a188b30dce 0x282c15582a90e1a 0x32bc57b810f04c2))) (q (q (w 0x99c658844108be 0x272c08680fb127a 0x1e3c4e6838b1a0e 0x2be20487250b0a) (w 0x13ac04685af0a61 0x1b3426d89e514ca 0x2682084ca090d7e 0x2be4db8989015e)) (q (w 0x1d3c1c889d308e9 0x49c4e583fb04d2 0xcd42f5866702da 0x11240b183cf069a) (w 0xf3c1a489a10456 0x161408480af0262 0x193c322891f1902 0x27343ba80070056)))) (q (q (q (w 0xae5ec89b71412 0xdbc6748761069d 0x247c5f7846f127a 0x23f41d180f30206) (w 0x1dd43c787af07f6 0x26dc4d089890716 0x3cc51c80bc815f 0x26840ab85e5031e)) (q (w 0x247c1b787270472 0x13f40578acb06c2 0x26dc47e87750bca 0x2f635289a0815f) (w 0x26dc11c89890206 0x274c186882c8213 0xb7c23a874f0722 0xffc49e844917de))) (q (q (w 0x28344e6833504ce 0xa52086c5850472 0x1bf41db826912a6 0xd9c1e98a81072e) (w 0x64c6f38101021a 0x1e3c4e6818f01e6 0x4364d081570472 0xb543ef8bd31195)) (q (w 0xfd43b683670566 0xdbc08781f102fa 0x27940b08d6d1942 0x1afc36684db0156) (w 0x247c6408109021a 0x23f4057864f0c8a 0x1d44db8bd90056 0x78c3ba85e51412)))))) (q (q (q (q (q (w 0x192c640402b8052 0x27e04f80758c8a 0xc0878d2904c1 0x1b8c38287650f26) (w 0x34641f6810e8007 0x2e1439287410e86 0x1c14371809f0006 0xe0f180290056)) (q (w 0xe8a014c1031a0d 0x28f449e402b81e6 0x2ae26c8b2e813f 0x802057c0eb0275) (w 0xc9c4ce41098242 0x25ac0a589f5021b 0x24e2087c003000e 0x110422e899d147a))) (q (q (w 0x2a5c08689f51ada 0xc003896b021e 0x24e43318a24821b 0x1c0a589f5058a) (w 0x2cbc47c410f8006 0x27d426c810d021e 0x1c3e389b30296 0xc003899d0006)) (q (w 0x11a438c8ae6821f 0x27d436e83768237 0x43408787530236 0x1c00187c71366) (w 0xc4f989e113e2 0x55c0c9410d800e 0x1e3c17b84ce821f 0xc08687c71366)))) (q (q (q (w 0x1c00189f1000e 0x1e3c3718a9c821b 0x1f1c4d98a4f0706 0x46e3b986850f32) (w 0x1ef2090c2a50dd5 0x1c64090898507d6 0x27cc36789f712a2 0x43416689f512d6)) (q (w 0xc4ce8003000e 0x1d7c0e34121800e 0x1b8424283bf1b7a 0x1e645278ce505ee) (w 0x43409087730d0a 0x27c41928003000e 0x24e2090c003000e 0x56c4c282c50b22))) (q (q (w 0xc0038121133a 0x10c46c583a2824f 0xec2b7416187f6 0x64c02e82e700e6) (w 0xa740b0848b044a 0x367c1e384d30882 0x23e43038157165e 0x26144ce838b024e)) (q (w 0x17940ad86e70706 0x1c0018121021a 0xc00389f10236 0xc4f883250242) (w 0x1d4c5ed4003800e 0x248c11d8900821b 0x48636d827a8237 0x49e22e82550915))))) (q (q (q (q (w 0x22630180890a65 0x58626086030bb1 0x37820b6c60319b5 0x1945a2417d80ca) (w 0x2262608088830f 0x334a0f1c12b0bb5 0x5746fa41f18c06 0x1c609b80708403)) (q (w 0x8ae37284c10a59 0x26e211cc6e515c9 0x127211fc9bb0d82 0x180c0f1427b801e) (w 0xa560978cc883c7 0x14a214dc5bd0865 0x3a162c53300a2 0x1ac2166c5af0b66))) (q (q (w 0x3c216ac5ed0782 0x89c0c942df8b7e 0xe0459b415182a2 0xa4426586a285eb) (w 0xc9e09c8b9e864b 0x17c21a2c7211769 0xfe41bd43498eb2 0xa7c6df434d890e)) (q (w 0x176c14a85d8869f 0xd3c5aa83c6852b 0xd861c580f7020e 0x6521b7ccdf0a01) (w 0x53c64343758216 0xf060348d7a8703 0xf66386842f0f61 0x36821ffc4a70fd9)))) (q (q (q (w 0x1c69d440380d2 0x16646a84413863e 0x165c0098500883f 0xd263a98348885f) (w 0x2f8a219c143031d 0x1e3c32944498eba 0x191c14d44538f2a 0x1cac27a8d468537)) (q (w 0xa6208802888bf 0x11860c9801b031d 0x372234c4e1165d 0x70a1bfc5b706fe) (w 0x101a235cbd700b2 0x2e545a14407881e 0x1dbc2f844758522 0x1f1c45f44778ec6))) (q (q (w 0xf2c18e81be8907 0x12160018986837f 0x153a252c0f30ff1 0x137435844ab81fe) (w 0x14042fd44dd8556 0x1ef43b3872509c3 0x12d227ec7810f76 0xd2c247450d90c2)) (q (w 0x1df42ec434b8912 0xbd622e82f48a47 0x10f2292c77d1899 0x14c61f682ff08b6) (w 0x177a29bc14f060d 0x4c462b4539825e 0x153e07b87ce8a83 0x2a4a1a2c4f50689)))))))) (q (q (q (q (q (q (w 0x1bc30b45558206 0x159e0378b468ac3 0x15ae3268647001d 0x6522b7c23b0329) (w 0x1df45e4458580de 0x40c20883a68b0f 0x161e2df8586874f 0x16dc27980770a59)) (q (w 0xc6e2c6831a80ef 0x37422c6c5bf0bbd 0xca401a45918da6 0xca62af84b8806b) (w 0x173c2e684a1018d 0xf2c1c182e4818f 0x14e626185388973 0x126a2afc6470bb9))) (q (q (w 0x7ea076c03701da 0x15bc47741fb8e1e 0x164e0b785f68adf 0x16562a485530cb1) (w 0x28605084e9001d 0x98204bc0970d79 0x2c09d44e986b2 0x169e12d8b8e8b3f)) (q (w 0x24ba2d4c4d314a5 0x16ae220845d1652 0x1d243a3832f09d1 0x1b422144e987da) (w 0x1c9402580c48b5b 0xcb43a280d901ba 0x1234129845b065e 0xe1c12e8aaf091e)))) (q (q (q (w 0x9645e682288097 0x8a619b890e81b3 0x122a196c6fd07c1 0x1f0c4c443e199ce) (w 0x116c3ca87b88b63 0x1c7c15b81670b93 0xff42358ca10fce 0x263434081b70efe)) (q (w 0x111c36986c91306 0xaf400086bf0d9e 0x111e2d88992836f 0x16c63c081fb07bd) (w 0x242c38c84d30c55 0x1756152878112a2 0x17544c58ce50461 0xaf4188898d12f6))) (q (q (w 0x6dc4c3878107be 0x6dc4c386011312 0x26342d688d48bab 0x16b61af83fd070e) (w 0x16d406e80a707bd 0x17403688d504ba 0x29e0db89870f02 0x24bc52187670f75)) (q (w 0xe441e184410896 0x12a45f245d78f02 0x2a6440982d7094e 0xcf418685d71052) (w 0x263c15284430592 0x264a2ebc6d308ca 0x1d1438585cb0c66 0x1b5458b85130b42))))) (q (q (q (q (w 0x175c4c6871f16ae 0x16b405381b7130e 0x2112053c9830da6 0x235416b84a70f86) (w 0x144e36985710b6a 0xf8c30d80e118dd 0x1f5441587cb0b46 0x203c40c833d061a)) (q (w 0x14245f284430592 0x1b4c4c7897f0952 0x1f42254c4d7054a 0x173c43880e701c2) (w 0x135c1e184a917fe 0x1ac426e874f0e96 0x263415286ad1a5a 0x1c1c3a287190e3e))) (q (q (w 0x1b4c4c7897f1316 0x1c7c37440e18aba 0x3742c087450e92 0x235412e804b0352) (w 0x38434284a705ae 0xaf44c480a70a26 0x17544c186d30b5a 0xcb41ff404b92f6)) (q (w 0xaf44c686e912a2 0x8c2053c6851306 0x1b4c053871f15ce 0x1b543a140a79306) (w 0x35dc1e440dd8e3e 0x1d142208795085e 0x1e043de87b71472 0x5142698d3881c3)))) (q (q (q (w 0x1c9469686b102ce 0x263415280e10e32 0x260c369870901ba 0x262c053898881bb) (w 0x16b402583df01ba 0x1e044bd85d51306 0x111a025c1b7130e 0xf5c2d58487038e)) (q (w 0x6dc4c3878112f6 0x263415e804b11de 0x29c1be83de814f 0x29e0db89870f02) (w 0x8941138229091d 0xf5c497814f0326 0x1ef417f845d12f6 0xc444c1806f07be))) (q (q (w 0x23bc05383fd0e3e 0x261c15e87810096 0x16cc60f404b836e 0xdcc1b28424814f) (w 0x3863c1834481bb 0x14ec0d4c7070191 0x2d9468e8500836f 0x1f0c6a88992838f)) (q (w 0x8e614482388453 0x74a144c41f0909 0x16e406184370576 0x257c3ff848f04ba) (w 0x1c7c05d8c150096 0x25f439d87270f02 0x15c424287c70452 0xa244c4853f130a)))))) (q (q (q (q (w 0x3054605892e8623 0x12143e3897b12fa 0xd160a1823b065b 0x2624487831111de) (w 0x59c29f8649130a 0x13fa144c5710512 0x111a188cbd708d6 0x28e451942898512)) (q (w 0x32220fc5990b2e 0xbe45f940c98e12 0xefe1b283be85f3 0x59a212ca1709a9) (w 0x1d2423882890356 0x1afc06e83bf014e 0x25f20d5c4250e0a 0x6ae0d58425899a))) (q (q (w 0x137a212c0dd0849 0x1d2423881670512 0x13344be83bf014e 0x1dcc38286e1084a) (w 0x10163c08404877f 0x235a212c083185d 0x1c64529442f982a 0x262c0d589890452)) (q (w 0x13bc4c684d3077e 0x50c2b741ab890a 0x15dc295805d084a 0x2d942f881670b86) (w 0x12143c089890356 0x14fc4c28289121e 0x23bc0a1832c8453 0x14fc4c282290c02)))) (q (q (q (w 0x23ba114c4851312 0x17ec30081450866 0x10643ac8a970692 0x6ac487822d0452) (w 0x30041ac87811312 0x6ae3c784851aa2 0x11bc3d8833901a5 0xc4c56381670c92)) (q (w 0x6ac217892e81a7 0x30046a8835901a6 0x344a0d5c4851312 0x1c946a84229870e) (w 0x6ae0d584850513 0x235a070c6d501c1 0x1c2c196c7b10176 0x984386832c877f))) (q (q (w 0x1d643c08ad507ee 0x35443938c010832 0x59a196c78f090a 0x12143c0832d077e) (w 0x17c2196c98902cf 0x16a41dfc5fb033a 0x1ffc6298a910eb2 0x12c05d83df12be)) (q (w 0x260c3c086cd12fa 0x12146a887190356 0x1f1c3c78caf131a 0x2624196853f130a) (w 0x4b9316 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,2072663),(2,138548666441752),(3,16979255381),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(16,8412530502476195242009),(17,16912228406),(19,981897982156013608),(20,562980193548083225),(21,81917643235378),(26,108312969576589),(28,574473397053909698367259582633),(32,797227850733527078),(33,252569087675400970931376562180),(36,391830211957825556),(37,9335079435273852100660),(49,1139516270989172894),(56,7859182269645496508573),(57,7969898772232433639560),(58,1139532216055480416),(59,8560329692229227651207),(68,70126147105815334436937873),(75,1108016365720617126),(76,247715573772001288),(77,1044961020786090148),(78,106115624247465),(79,5829603520689362886709),(80,981902929958609095),(83,1044961021390299312),(85,463918595274367001),(87,6641530511650326749316),(88,8449514115399096279176),(89,125907236135081),(90,53199193144132843315757192),(91,315820256148460409418912161107197832716433),(92,16980025517),(93,139104731275453),(94,432393395131064340),(95,463901001544704022),(96,238707824627204115),(99,1139536605510803476),(100,1099005318040944813),(101,1071986469055627433),(102,1112492474403037332),(103,4058752127206894788649),(104,50583239565337),(105,9334980341787996168244),(106,46734143291397),(108,869295894964707481),(110,139103590424753),(112,127008962699471),(113,1035947774888738918),(114,8560329705972452130985),(115,468396903785209861),(116,815247201609703581),(118,896314743211597958),(119,116010960257179),(124,725165861938110560),(126,9335115465172194959549),(128,14942159953224739758086),(132,36558191927280464109599749622318907532),(134,16980549822),(135,391843406298685448),(138,1135026966690889852),(140,127008761372873),(141,8486204919017993150497),(143,1031441426146336915),(144,127007486189744),(147,869298093987979417),(153,13893116063),(158,954848893111279751),(159,954862087519273109),(161,810733705034899477),(163,139103590490308),(165,139104597369025),(166,9003002018100078477460),(168,391830211957825544),(170,391835709717291015),(173,139101174407337),(176,73752924596187168736092313),(178,391843407506776071),(179,9335043406476832677940),(181,98967322140813),(182,8449568167941815607444),(184,626473226744603367683284967465),(187,247725469846462489),(190,123615875086324775648419849),(192,959372835650085017),(193,711654512695975969),(195,238713322386694149),(196,423386198426705951),(197,1139544860976062652),(198,468430990793433129),(211,3800421122591875735577),(212,1099005318041018564),(217,9297920205609078169724),(219,73752998423698609201070285),(220,7379562376143787696192),(221,3579060193706555678737),(222,7121289988698641997972),(223,9002880402215824334996),(224,454899300049502253),(225,15504023718),(227,74357424394980680718205128),(228,16510189727),(229,139102986346670),(231,9224362949183414952093),(233,905329639316308121),(240,684599925623136277),(241,8117526769666905841817),(242,125907840344228),(243,9298203973619302129836),(244,1139516819939524761),(245,8560316177031829520541),(246,135252883529885),(247,1112516666678870180),(248,64382716314351885230456980),(252,126455716831366),(253,1044947826982125741),(256,14647106643980540108804),(260,137455463948487),(261,9335047910077265846336),(262,8560226109437797523465),(264,3210062261837581459476),(265,454917443333464069),(266,623995532318581461697774715028),(267,1044961021591421101),(268,106114214764697),(269,9113790580479540109508),(270,65289853472986468395065491),(276,869299194304897169),(277,69218862422772157221511304),(280,138550545489972),(284,8449626716386238996613),(286,130307497402559),(287,1035953271506542656),(288,292756517445337105),(291,9297870650066969813079),(292,1062977069368598727),(293,1837536825003573292),(294,869283249036984348),(295,17614360195764928077432756408097587204),(297,12953575596),(304,12483674284),(305,106115691282591),(306,81917307691044),(307,1433759),(310,60452046819796601719398421),(316,722988418740655753939327975428),(317,8043730788922128744582),(318,382841706145816605),(322,8523413684433733386406),(324,16980304079),(327,8707908163811694452869),(330,40546159957511018193840255936633307289),(333,120410818732189),(336,58336611337101117405700117),(339,1067409743314067497),(342,9298190405637694103591),(351,307041168638452088749129244700),(354,8560262142083443753095),(358,119860794826885),(359,105007051874342),(360,963883583378350223),(361,118761685573767),(362,33249297426088228964261943),(363,3837359656632179826705),(364,118761685328007),(367,7859114700806403817619),(375,626467786025566774630070681732),(377,486445391383273513),(378,7121289990348245033105),(379,139103590424767),(380,3837386691972967055367),(381,1139544860908855453),(382,135255568162993),(385,8781695134059420057773),(387,436871705521209361),(388,7084252336429577273397),(391,4706083592785844875715963922743428),(392,1040457422366949576),(393,139100905914525),(394,130618134565625864),(395,53880298102834),(397,262474119442187531080121769990),(398,106115557138606),(399,981902380337037398),(402,73753182891143744342892677),(403,8449568153646822473861),(404,11953940565911451246596),(411,106115557081245),(412,1103502869683200157),(413,436865108451442708),(414,468430989786751023),(416,9298230997419579539660),(418,5131895335291730566222460366331929),(420,134704671678662),(421,7121289991448763343008),(422,75564985024914070948954266),(423,2150098843603716459575852614696964),(432,65965089389670053909351535265074847765),(433,6442885171),(434,139101174472878),(435,139100905971886),(436,52780585099284),(437,15503728799),(439,609136020532996765652872659143),(440,106115355779217),(442,382835107532316680),(443,139103792062657),(445,12953534641),(447,7416370328337436999816),(448,2029380556482567970841),(454,8560320698774204096645),(458,869278299288141848),(462,139102650802335),(463,463901001746030614),(467,562979092895604761),(471,846777897163456660),(476,8006850815421412737157),(478,135255903707313),(479,9076766473646993842329),(480,184663529318678545),(489,1139548157161939118),(492,139102986444973),(495,16510361772),(496,58337607564899071509807126),(498,1139545958608470197),(499,869295895300268177),(500,106115221594272),(501,139101174489269),(507,16510312603),(510,15503728817),(511,3984965150914137202761),(513,184664628830322705),(514,139103590604993),(515,562979093835259945),(517,262463237855265752723526688774),(521,9335034403677772824780),(522,125355600715872),(523,106115221414045),(524,9335178535359059845294),(527,118761685917903),(528,106115355779241),(529,126459139653737),(530,950370032562618505),(538,65289853477490068022427795),(540,1108012517094449353),(541,869299194304995481),(543,1135011022027219100),(545,463901001410486280),(546,9298203975272059240620),(548,1130522268155822230),(551,981897982156275784),(553,138003542081740),(554,1040433780048076967),(559,1044962122311327951),(560,17593863946245),(563,529902416671745348436424310932),(564,463918594066161671),(565,15504023687),(566,90713400713236),(569,328780366661976081),(570,70126147105802138955186309),(571,118761685827763),(575,9335151505515361149124),(577,864771401797632097),(578,139102583685172),(584,67),(585,76169742915970285777748092),(586,6198808653876867432469),(587,702608274738290709),(588,108311694327940),(589,109411205955716),(590,116008275722372),(591,124804368744580),(593,8486204891529061244949),(594,604183655912936430039030857749),(597,14647097636781151133702),(598,8412417914134711410709),(599,124809201172684),(600,139104060186805),(601,126459139391593),(602,11953868503918762827780),(603,126455112343648),(604,8560158544446459527332),(605,7969952819276588228756),(607,70125667467949770584162437),(615,1139548160047718590),(616,1026937276964839556),(621,126459138875488),(624,609136020496080757307890385030),(625,1108003720128938134),(626,9335047913926496157736),(627,70126147164368727669645445),(628,1044949475578585264),(636,609136323133350497794323972231),(638,8486470657790193090694),(640,1035941177416278150),(641,1035945575865442438),(643,1040457422299799716),(646,15052921508301967499268),(651,105015844151468),(657,8117540287063797563573),(658,8117553797861740028052),(664,1135012122142826652),(667,3578916070821227339793),(668,73752444949314405024342149),(669,1031444175731146949),(670,1139544859096899772),(671,9335047913926496256052),(672,7859159753297432559769),(673,454896551404675113),(674,611611296037914189755713912985),(675,9335083944373252595860),(677,112709740839044),(679,118779396986059571631013892),(680,113809252466820),(682,247727118979670041),(683,120406322233476),(684,454892702778236933),(685,1139531116745236676),(687,73752555643291296035217556),(688,31435871668052554829561881),(689,436878302859436054),(690,3837377671030823256069),(691,3726571094801937383449),(693,995412629462950021),(701,436896996301987865),(706,328785314934104084),(707,972894630655205523),(708,53332152868895),(709,468430992873914404),(710,9002984002600916123795),(712,328789163828871193),(713,74356907868128918665109651),(714,138553297854620),(719,6641530511650192507015),(722,3837377684774584754217),(723,869298094524833937),(724,896276805966422117),(728,8560257636834548916400),(738,1126020867819806867),(740,1108016364915269807),(749,990910679573102740),(753,34088551882774),(761,118761685827734),(764,7969952822025367494789),(779,3837386668332527419400),(811,138553297895580),(813,16980418780),(818,981897982156210240),(822,869299194304913553),(825,127558852673712),(833,15436906723),(847,1062977070777794724),(850,391843406298685460),(861,1071984270166769830),(890,807168341448865030987638505513),(897,1639378441399271468),(905,73752924623204367514050724),(910,201218077605934),(941,139104060145843),(984,139104060407996),(986,436896997308620825),(990,1949886),(997,1751936540138848260),(999,1769950938648330244),(1000,1787965337157812228),(1001,869298094524981415),(1002,1751958533056086060),(1004,1823994134176776196),(1006,1842008532686258180),(1007,959366236768223379),(1014,486445941273698372),(1016,12885925984),(1019,127007351972033),(1020,604183655912936430039030988932),(1034,307041168638452088749129302044),(1044,1783483730447679532),(1046,1819512527466643500),(1052,869298644079050780),(1060,16913006689),(1063,139103590383803),(1069,1892542),(1082,990910129817165977),(1103,1769982831532654650),(1104,1556655),(1109,73751743860435318383739014),(1112,1026900988382969956),(1115,900800198816596040),(1116,954843394345042004),(1119,864771401797632064),(1120,1134987379439861884),(1121,963850593599782998),(1122,80273342496822),(1123,1035908187637710950),(1124,684627416702812184),(1125,80273342496864),(1131,105565196656692),(1134,9298285048309339881502),(1141,139101979811997),(1157,56631627399206),(1162,37782769240639187515318308),(1173,60480052568102),(1178,711649014467035166),(1188,106115489849489),(1189,1040432680737775752),(1191,1031442526463713481),(1192,495452590638030889),(1193,59380540940324),(1197,66800272805682562840428701),(1236,1139514613868970012),(1247,68723436593188),(1249,3837359656632179695633),(1250,8449581680390435315848),(1251,382838957366747165),(1252,604183654732200676539210301577),(1256,126459138875433),(1291,2072807),(1302,382838957366747161),(1305,118761685926086),(1306,3837386676579804168214),(1307,382835107532316694),(1308,1949907),(1309,129757875667113),(1310,391847256133115935),(1311,139104060408021),(1312,118761685926038),(1316,270245118056046617),(1317,292763116192899097),(1321,495453140528439366),(1322,139104597278908),(1327,139102986404021),(1328,139102986444981),(1330,977365238222061640),(1331,118761685950614),(1332,977365238222078024),(1333,64987179143083960426365063),(1338,73753182891143743537709225),(1339,833201119059836952),(1343,1139528917520589001),(1344,139104597409980),(1345,972895730502197383),(1353,30240126828564),(1356,32038895664264827462058000),(1359,9002970478057333629075),(1360,869299194305118377),(1361,968384434159108228),(1365,1139548159443902652),(1367,869295894964723865),(1370,126457260343401),(1372,1139545958541377694),(1375,25390246441303524251942918),(1379,139101979771037),(1382,8560158546095726952584),(1383,725165861937872960),(1385,247720521641435143),(1387,8523301086745796616327),(1390,7969862734086948462728),(1391,8781555503777529012360),(1393,9334921797191997825177),(1394,8560320698775009566884),(1395,16980558062),(1399,32989040255012),(1401,1139531116677685405),(1403,34088551882790),(1404,3837377660034230853670),(1405,76473634987712128990462130),(1406,50583239565341),(1407,53332018634781),(1408,8412616123095850721344),(1409,869283249305419806),(1411,16845750444),(1413,55531511914569),(1418,184665178586136593),(1420,83015275585556),(1424,9002839869819446468756),(1425,382835108740366361),(1429,864776896871931929),(1430,9297861642867714990100),(1431,47833453879321),(1433,463926291520200745),(1436,292764214899236889),(1437,139104731644094),(1440,30240126844950),(1444,8449599696438547423365),(1445,1134993975838171159),(1447,1108004270019092630),(1448,9002984003701568995476),(1451,130857454641328),(1456,144296838723706290810476723457673614475268),(1458,120411020517574),(1459,869298644079460476),(1461,73752887558569537844977832),(1462,604180027954741832651149353093),(1465,9261364504478491115668),(1466,9334507411593541099561),(1470,846777897163235461),(1472,95668787273879),(1473,1108003719927218247),(1474,139105000005820),(1477,846777897163456533),(1478,7969952822025031950489),(1480,1071983718196297894),(1483,968391031027835033),(1484,1126035159524974767),(1486,959376134184804486),(1487,8449437547608159715461),(1488,137455463161919),(1491,3911173669917072728105),(1493,70126220951342272520454278),(1494,7859218307238809895077),(1497,68725181423645),(1499,73752444949314401467441285),(1501,8449599694789079015572),(1504,9298185943824139460677),(1505,125355601207437),(1507,1135032463845720169),(1509,1040457420756091049),(1511,806178421851021337),(1512,7047444454062500708488),(1514,137455463809199),(1515,15504023750),(1516,16980287693),(1517,16980558014),(1518,463926290647785513),(1524,3837386691975651647561),(1534,34088551653395),(1536,16980304062),(1537,454892702778163205),(1538,134702322122836),(1541,247715573772001300),(1545,1076488417469587590),(1546,139102650900639),(1547,6789194545579271716903),(1552,972895731106570441),(1554,138549740183592),(1560,127557242003632),(1561,3837377657284981891077),(1562,328785314934104086),(1564,279253416822431769),(1565,76170185763930494244798588),(1567,9298059812248247607377),(1569,7969822190145161560199),(1570,869299194304921745),(1573,604183654732200676539210301572),(1577,139104597016749),(1580,9003056068993060610221),(1582,9076770979996407218326),(1584,869298093987979421),(1588,139102516682909),(1589,1639378441399214124),(1590,454914145604149268),(1597,75566940623003906559590578),(1598,9003002018649834406021),(1599,1639378441399271473),(1600,119860593524832),(1601,1108003720128962710),(1602,16980435159),(1603,238708374383042582),(1604,1581231),(1606,1108005919353659542),(1607,247715023881969684),(1610,46733808017433),(1611,8117540287063193264261),(1615,3837386676580274069545),(1616,1044962122311262409),(1618,247725470584791078),(1623,2048231),(1630,1139516820744765464),(1634,1556591),(1635,8043649699386536173714),(1636,70126147096801536703266948),(1640,65289115531152180200521876),(1645,8449581680390569533588),(1646,609136625549358437523493552262),(1647,1108004270019068039),(1648,562980193548083220),(1649,9335178535360133603501),(1650,139103590424749),(1654,279253417023758361),(1655,3579060193705750372372),(1656,9002984002601856114836),(1657,1040450275608510671),(1658,9076770979996205637767),(1661,8560262141533687939208),(1662,118211795427478),(1663,201218077605927),(1665,70126220906298579530875015),(1667,32989040254996),(1669,1062977069368484009),(1670,8449599694788474871961),(1671,968373436022988947),(1672,9003002018649833898131),(1674,1071986467646464175),(1675,8449581680389965119635),(1676,14027448510),(1677,8781695141207319584934),(1678,1108005919353659527),(1679,16980418748),(1682,207996898847158476719700115462),(1685,972895730300821639),(1686,4058752127205888016406),(1687,9298028309044914290812),(1692,120410953269398),(1694,4058752127205888040982),(1695,9002857887516893552804),(1696,1031430430090764457),(1698,591805464962424588981524570308),(1700,127558852591782),(1704,16980492503),(1705,981897982155882520),(1706,51682885427225),(1710,238707824627228694),(1715,127008962699465),(1716,139104597156028),(1717,9002961468658854166676),(1718,16980435134),(1721,1031442526463664276),(1722,47832447107091),(1725,130618134431408136),(1732,454892702778335252),(1742,391847256133091353),(1744,139625333820366856),(1745,9076870067985174806567),(1746,1182079702824601934320332160512943456423944196),(1749,9076870068535266394247),(1753,463904850171043881),(1757,137454927274174),(1761,468429893160902701),(1763,70125630574459423940616337),(1765,1949759),(1769,90713736257586),(1773,1035941177416278159),(1774,55531042054164),(1775,454910296507981849),(1777,137454927143102),(1784,62871559003799853940744334),(1785,1139548161256030396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1950044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9c0698345121d 0x261447784851aa2 0x59c025853f1312 0x179424282308097) (w 0x59e3c083de81a7 0x1e040b380bb18a5 0x1f4276822a8357 0x4be0978bb68457)) (q (w 0x7f2118c0110b3d 0x1e040f641fd866e 0x10641ac8ae6865b 0x1dd41a2c78f0f76) (w 0xf4412a846686b3 0x10be083854e8833 0xc8e1f683230a2d 0x261c47d81031239))) (q (q (w 0x7e00f84b48867 0x316221bc7c71195 0x170457d44478ef6 0x11be3cb828488cf) (w 0x11c63bd828d0e25 0x12164b5800712d9 0x12a63bc853b0d35 0x8c20b5c16b0b05)) (q (w 0x16f42ef85d90c8e 0x1de426080c8896b 0x1d943cb80e48193 0x242c67f8a5281cb) (w 0x13563bc8c7a899b 0x58226bc77d153d 0x1dec19241618ef2 0x4e609c8474864b)))) (q (q (q (w 0x1da053c6e1014d 0x170c2c940778db6 0x137619184e888eb 0x1582237c76508dd) (w 0x1de414a44df8d96 0x35608980d4852b 0x13a64f686c7143d 0x13fe4a086c1127d)) (q (w 0x144e50f86c11431 0x145e483810b1325 0xa1c6a084550971 0x792223c681088e) (w 0x85a0b5c70702d6 0x12f40d4421786fa 0x11563ca8cae8353 0x12e650c86cf12f1))) (q (q (w 0x14fe4f686d312f1 0x24e00680110125 0x29222a7cca5058d 0x5d446545618822) (w 0x4b40de456f82de 0x160e0918d108b03 0x55c597831b0bd5 0x25e218dc06f00c2)) (q (w 0xca428745938006 0xdbc1a443298a22 0x143e3b28da286df 0x167e36482a51469) (w 0x1f2c1c8831717f9 0xc6413c880f0faa 0x19f42c587ed004a 0x1c646e583c8862f))))) (q (q (q (q (w 0x16861528d2d0633 0xa1c6a0842105c9 0x90c47245a38796 0x17404581930b57) (w 0x264c2178a928117 0x118411d892900e2 0x114442589dd0f9e 0x1d422d6c465128e)) (q (w 0x212c2f6889f0d52 0xaa40ab83bb08a2 0x2744c943bb88ca 0x16e622e81570bc6) (w 0x17ac32e86630775 0x31ac2c543bb82ae 0xa1c50c867d0d1e 0x40402e88ad05c6))) (q (q (w 0x24a411d8cef0326 0x2bbc4c983cb00e2 0x112c1ee8421128e 0xa741dd83db05e2) (w 0x55c00089fb13ba 0x16b2178c97908d2 0xf1c6ba86630722 0xbc469683471aaa)) (q (w 0x11a40ab800113f6 0x55c1e442f192f2 0x16e412385ea8777 0xbc64bc815705e2) (w 0x3a2052c0a506fd 0x251c1338c6106fa 0x55c4d540e98cc6 0x20e407485eb06ff)))) (q (q (q (w 0x284408285171252 0xdfc0c740e9830a 0x284442480e906ff 0x19b4133833681d3) (w 0x270412188e508ba 0x251c11d8929048a 0x3a650880e90466 0x284459680d91091)) (q (w 0x91607980e9120e 0x91450883831091 0x99e1e88848848b 0x3a44838a11048a) (w 0x241c1338a10848b 0x2124508426781d2 0x36421f87d287b7 0x2c41c180550576))) (q (q (w 0x13a4289808d03a6 0x28ec11e8bca87bb 0x99c1ed83dd0706 0x8f600080e9120e) (w 0x1c7c0468adf0889 0xf7411e8bc70706 0x3a448380010d7e 0x251a11ec3db04ce)) (q (w 0x8f420c82678b12 0x179412283db1356 0x3a44838a110b8e 0xadc2e4811481d3) (w 0x212438f877f0fee 0x1a0423581c31942 0x12e429f86c9143e 0x435f80e912f2)))))) (q (q (q (q (q (w 0x6ec47240e99422 0x3cc0948b2c8377 0x8f604184928253 0x17aa122c7950f75) (w 0x251c1eec6631696 0x34bc50882550833 0x4bc3b78b6c8927 0x2bbc2058a928b13)) (q (w 0x345c28e8bd68817 0x1fc4608293024a 0x130403b80c90a0e 0x1b2450f853f0972) (w 0x1dfc26a45ad92f2 0x230430f839909ab 0x1a041c68b9d0a4a 0xdfa292c5bd0982))) (q (q (w 0x191c494823b0206 0x264c14980371776 0x281c08a85bd0a4a 0x284429685fd09d6) (w 0x6a403b85ad0a66 0x1de428384c10192 0x1b2450f84b90d7e 0x1de4bc853f0b6e)) (q (w 0x3a408cc119140d 0x14fc483807713f6 0x25e43648a1f0d02 0x13bc6e340778972) (w 0x3a404489fa86ff 0x16dc03b837f140e 0x287c29f84b90d7e 0x336a03bc9790d92)))) (q (q (q (w 0x45446085bd006e 0x14cc29785af09e6 0x141c301811f047a 0x2263bc81a90982) (w 0x2844121810f1355 0x241c03b88e500d2 0x287c07489fb0112 0x12e429f89790d92)) (q (w 0x287c34081190d7e 0x25e425c853f0d92 0x24a43238bba80ef 0x264c1498563006e) (w 0x55c2de8a110a4a 0x6a448389ab022a 0x1de428380c90112 0x13cc50380e913f6))) (q (q (w 0x2265eb84ef09d6 0x3260ba816f1181 0x1f1c08cc4931381 0x6d42c480c9140e) (w 0x28443be8131035e 0xf343e389c0835f 0x6be50881af06ff 0x6c40f884350479)) (q (w 0xf3442441f18262 0x7c650881f1047b 0x2421bfc37f1421 0x281c5cb803105b2) (w 0x6c40d7825d0926 0x7c41bf83db0262 0x8740d981b08063 0x7c40188131079e))))) (q (q (q (q (w 0x11e43b187ba8063 0x85445583b50c3e 0x16ec0ba80c90076 0x124c5038875172e) (w 0x1df409883db15ba 0x6bc01881990336 0x4643e38a108063 0xdfc01885ff140e)) (q (w 0x2463aa8b728063 0x27ec0748de3140d 0x1d646b541198062 0x6be0b78a408337) (w 0xf3c0f8cd2f1091 0x11e43938118842b 0x284410a884916ce 0x4661e783af0122))) (q (q (w 0x46413f81671091 0xc44fd80e9140e 0x9fc0b341199422 0xb8a10ac0e9140e) (w 0x21241c1821505a6 0x6cc1e780e9140e 0x68c096811d1182 0x284401889fb0232)) (q (w 0x4640f88a108233 0xbc4604119879e 0x284411e81f08367 0x8561e683e883e3) (w 0x66a10eccaf143d 0x17d416c85c30366 0x281c3c083cd0362 0xc44fd83db01d2)))) (q (q (q (w 0x27ec0948a108367 0x872094c1b30062 0x1d541a484d30b3e 0x134c23b8b9e8367) (w 0x1b416b85111782 0x3a450389ed187e 0xf3408c807712f2 0xf6c508825d11ca)) (q (w 0x87601889fb03e2 0xecc11ec4790f75 0x1e042f884770ece 0x13bc2cf8a1e85a7) (w 0x6cc10e82d309a6 0x51406481971356 0x25e40748a070252 0xc44fd83cd0232))) (q (q (w 0x2c82094c1f107b6 0x1dec2fd81670ede 0xb5c2888bc109a6 0x6744f68c3f00da) (w 0x1e0409486010346 0x1dc4bc80e9140e 0x97447283cd0232 0xf6c508803113f6)) (q (w 0x131c238403183e2 0x59c2fa81150c16 0x4cc12287650ece 0x4a63c0894711ba) (w 0x5f60c7817d0329 0x34940be8861003d 0xb2200fc155157e 0x84c139867b1b46))))))) (q (q (q (q (q (q (w 0x13242ed41558da2 0x65e3ac836e82fb 0x6762a485530ca5 0x1dac664802f15c9) (w 0x7c603385648367 0x7c403384d302a9 0x34e069898880cf 0x264c20282890095)) (q (w 0x34c4c389890f86 0x19ca025c98911ae 0x3682069c3830dba 0x16746ed415580d6) (w 0x36c2ba80ac83e3 0x109c191835717a2 0x2dac1bd40ad863a 0xe0c215877701ba))) (q (q (w 0x36c1f5848681b7 0x153a06dc3cd0856 0x3f43d64213853e 0x117461c893a81fb) (w 0xfec4e3421d8882 0xbec52a8273923a 0x85610a804a85a7 0x338217dc44b1b49)) (q (w 0x2c2c534436f8222 0x79402080a686ff 0xf3e18e804a8083 0x23ea1edc4330745) (w 0x24ec22081e91872 0xfac025838b08ba 0x1b6c4f14405933e 0x36cc5008b0b06ee)))) (q (q (q (w 0x189c4f7840512da 0x1c343d687b10eea 0xd944cf804b13fe 0x116c1f582f704a6) (w 0x82202c78f0882 0x36c21588fb170a 0x2f7426789fe81b7 0x28043c780db0096)) (q (w 0x25b44cf84339ada 0x10c41ed4471880a 0x267c245838b07f6 0x7a40ad83830096) (w 0x26d4503840508e2 0x7a64fe87c70f86 0x1fb4250802b0bc1 0x1b043b0899f0716))) (q (q (w 0x1bf450083fb0176 0x1dd451f814b14aa 0x298432d89ff0096 0x2984169804a8057) (w 0x1b9c3038d448297 0x1fb44f184a10876 0x1a9c5d3896d07fe 0x2802169c9ef1406)) (q (w 0x1ee439982d31ada 0x1ec437e870d04a6 0x1e3c0a587530176 0x298432d89ff0096) (w 0xddc500414b93de 0x267c0a586bf0d82 0xae32d89ff0056 0x278c0a5c11118d9))))) (q (q (q (q (w 0xa7410c81d3123a 0x110410e8af711f6 0x864139421d8716 0x43454042738876) (w 0x9cc47d8a2d07f6 0x12c5ee896d043a 0x28044f786270962 0x23ea086c02b142e)) (q (w 0x56c21d804b01a2 0x1ea4129843312da 0xac313810d0e1a 0x32a068c9ef13fa) (w 0x10cc1b2896d0e4e 0x1c1406e82f7170a 0x27f43c780d113fe 0x12c1c088fa8197))) (q (q (w 0x7a4112815b0876 0x4cc49d8c69123a 0x1e3c68c80fd0f52 0x1dd43258645063e) (w 0x12a068c02b0196 0x3444b682f301b6 0x3f437e870513fe 0x285c500878f1a32)) (q (w 0x191418f877513fa 0xae01580cb0c96 0x1dd401584790a79 0xae4cf81e90196) (w 0x27f2065cd410095 0xae0158a070f86 0xac4da87c713f9 0x346215804a8057)))) (q (q (q (w 0x36e00187c313f5 0xec45b383550f79 0xf1c1e483890882 0x287a06ec157053a) (w 0x1b9436c89ed0156 0x46448380dd0b46 0xc3be82870796 0x6fc26b8c3a81bb)) (q (w 0x3f61e5877d063a 0x2e7428e85190b19 0x1c8c04286bb1182 0x2b5c07e894b0562) (w 0x1afc2898bc70706 0x34fa086c3cb0efa 0xb8c1b68421063a 0x2844178808b04d2))) (q (q (w 0xaf40ab80dd021a 0xc08c89070efa 0xc50f89ab0796 0x136459789aa8117) (w 0x287c04589ed01bb 0x22e0018119120e 0x43612b82471421 0x3cc47282370d49)) (q (w 0x1df418e81bf05ea 0x24a401889070796 0x3f2038c00300e2 0x251a07ec2b30562) (w 0x241c024c04900e2 0x4dc49480f30062 0x1c6001877d037e 0x3cc09b80491251)))))) (q (q (q (q (q (w 0x241c3be89ab037e 0xb42024c0030062 0x394237859d0dbe 0x116c39687c106ba) (w 0x12417f836d0efe 0x12600185e501fa 0x12404583530139 0x12600189ab00e2)) (q (w 0x1612038c1251875 0x28444f6808b8476 0x3cc01889070bfa 0x284204ec1371252) (w 0x27450380e599de 0x24a40798031120e 0x84508409d826e 0xec408cc28d01fb))) (q (q (w 0x241c22c8263063a 0x323c4a341258062 0xc448380e5024a 0x1df407981371252) (w 0x2f4401980ac81cb 0x100c0c988e500ba 0x53c23c8b670852 0xc44838839044e)) (q (w 0xed45908263128e 0x26ac4bc877d0766 0xce4bc89ab01ca 0xeba04ec09d19bd) (w 0x1164131831d0232 0x1794056c031120e 0x241c04e8c39128e 0x281a04ec4410062)))) (q (q (q (w 0xc4483809d1b3a 0x2b44a3409d8882 0x241c1e28c3902ae 0x27403884410062) (w 0xcc3b183890ede 0x4e2019c9ab12f2 0xa9450f80fd0daa 0x241c1e283c302ae)) (q (w 0x179407e409d8062 0x121a056c031120e 0x182403f803d0752 0x1df467884c90146) (w 0xe5c1b8876f0062 0x3961b884868147 0xf8c37a87b50389 0x1fc01e809503e6))) (q (q (w 0x8ec2ef86090a0a 0x30d426189ec807b 0x200c4358535007a 0x1f443ee82c30636) (w 0x196407a81930c1a 0x10a41d48cef0476 0x189c07283fb1072 0xe5c4ee8a210efa)) (q (w 0xa940b2809d0032 0xc1c4728389078e 0x281c0ab876f1422 0x178201ec031120e) (w 0x28c01e8c7d0772 0x55c508830711ca 0x23043be80ad140e 0x241c038876f0732))))) (q (q (q (q (w 0x1cc43dc403d8062 0x230401e8139064a 0x1d8c3b4876d0732 0x18242f28020807b) (w 0x1fe01889071422 0x14ac04ac5710cb1 0x251c112821e813b 0x27b403781510326)) (q (w 0x55c59784d3013a 0x174c0778a0702fe 0x27648385bb0c3a 0x1a443478569003d) (w 0x7c33e8042803f 0x33bc11d80f50326 0x17f45038a1102ae 0x2742ef807f0a0a))) (q (q (w 0xc9c017803b1432 0x27742e3800d0032 0x106c41c8031120e 0xed413483b30852) (w 0x363be8071007a 0xeec2288391078d 0x17ac0218663054a 0x22200cc06502ae)) (q (w 0x214400c401f8dae 0x64c0c780198202 0x55c00f8a1f08d2 0x35cc5088a070476) (w 0x241c4bc89dd0a0a 0xb2203fc0df0062 0x1df41da8269055a 0xc448389ed00de)))) (q (q (q (w 0x344608c4b00fe 0x2d9c19a883908ca 0x1dc019803d0766 0x1df403889791356) (w 0x251c1b880b4801b 0x89411b822711ca 0x1e0c66e853a813b 0x1f7c503894703a2)) (q (w 0x64c0a28157029e 0xd426f8a1f013a 0x27b404986970d2a 0x23042df807f0bc2) (w 0xc44838465064e 0x9a4214841b1072 0xecc5b38335076a 0x26ac03b8033007a))) (q (q (w 0x343be807112f2 0x64c0ab8a06806b 0x2f0c01d809d029a 0x241c01a89c91896) (w 0x106c41c83b50062 0xcc01e83b316ce 0x1c44bc89ab00ee 0x6201ac00d0efa)) (q (w 0x55c0c7801981ea 0x28440a6823b140e 0x1bc03089ed175a 0x241c4ee8465006a) (w 0x20e459083b50062 0xf41d98b67066a 0x25e44d580770066 0x36006877d00e2)))))))) (q (q (q (q (q (q (q (w 0xc43c08c830251 0xcec0a2814f006b 0x8407981371252 0xc448385e51422) (w 0x284401a8020807b 0x241c0a781450bca 0x13ec14240618062 0x137c1648a1f053a)) (q (w 0x1db41cb8269051a 0x284401083b3075e 0xc4483806f0bca 0x20e411d819280ff) (w 0x27b4037806100fe 0x2844010803d1ae6 0x241c4bc877d0bca 0xcc4d580770062))) (q (q (w 0x55c61a4033801a 0x63c1a38018807b 0xa941dd8d2d0326 0x8ec01e815713ba) (w 0x3d402140199422 0x10e0c9818f00ca 0x284411d803d0032 0x241c0ab807712f2)) (q (w 0xfc0198a070062 0x3623289ab001a 0x89412d8b1511c9 0x55c00689291a5e) (w 0x241c4bc8033140e 0x2c52006c9ab0062 0x96c4a388e5029e 0x281a019c22504a2)))) (q (q (q (w 0x5140ab814f006a 0x1a40c98031120e 0x284401889070486 0x1a40878020806b) (w 0x284447280350486 0x20e46228031120e 0x241c4d589290066 0x239201ac9790062)) (q (w 0x14dc02e89ed014a 0x53c1198193186a 0xcc129845d128e 0xd401889071252) (w 0xce4bc89ab1422 0xd62f28d730041 0x7e00f8c3513d9 0x6650384690031))) (q (q (w 0x63c4f680f30069 0x28440188907186a 0x241c4a3814f00c3 0x15ec50840658062) (w 0x251c1138065140e 0x26ac018890712f2 0xf402140658066 0x640ab8a110476)) (q (w 0x241c4bc8465140e 0xcc4d580770062 0x17f45418070807b 0xc44838a11006a) (w 0x17ec42d81f0806b 0x1e0461a81450442 0x8ec01a89ed08ba 0x16ec01889071422))))) (q (q (q (q (w 0xcc4bc8065007a 0x23940868d54807b 0x8940ab819300d2 0x10c0568a068087) (w 0x182021c031120e 0x1864bc803d044a 0x53c4a380350251 0xc44838061028a)) (q (w 0xf4006804308f6 0x287a01ac9791356 0x281c00c8157003e 0xf41128043006a) (w 0x26ac23280770066 0x66018890712f2 0x27ea00fc63513f5 0xaea019ca0701d2))) (q (q (w 0x1714551403586a6 0xcfc127403d8f2a 0x10e1c585e3078e 0x14a2030c7811919) (w 0x2c1c1fc406589da 0x2c203fc26104a6 0xdf40fd4093811a 0x28e3e180e8813b)) (q (w 0xf4c02540a5800e 0x2c63e189e4815b 0x281c01980490019 0x1260188906801b) (w 0x246a05ac28b0b01 0x17ea06fc6330c72 0xc4fe40a18142 0x3be2b48abe81cb)))) (q (q (q (w 0x251c07ac2331869 0x15ac0be40fd93da 0x424101410d801e 0x43e2de855e8213) (w 0x3f208cc26915dd 0x4c13d4125829e 0x20a41b082108253 0x55c1e3829f0922)) (q (w 0x8240cb41398716 0x2aaa0a6c7550692 0x10a4025415189ca 0x28cc2cd8ae682b7) (w 0x13941a2417d8f02 0x25b43c085bb02fa 0x5f661280030eea 0x16a20b9c17319a1))) (q (q (w 0x1c641a489730966 0x25c457381ab195e 0x1e0405d878f170a 0x2944b687c312f2) (w 0x28a0bec17d12d6 0x28e2e3896d090a 0x5fe0518c151849 0x2e44b8814b0095)) (q (w 0x18d43e1897919ca 0x302a0a5c0a302ce 0x25a430088ed092a 0x8b405181df0296) (w 0x542051c17f125a 0x25e43c780bb0512 0x164a0a5c7810f86 0x25ac0a5896d0f86)))))) (q (q (q (q (q (w 0x59a051c17d0146 0x9c32487b10e1a 0x10c42428289158e 0x28c4868c2518d2) (w 0x53c0aa402792c2 0x52e5c5804a8147 0x346a013c02712dd 0x130414a41518db6)) (q (w 0x4dc025417d8c06 0x1f1c0138962826f 0x34543dc402792de 0x154c0e3417f8e4e) (w 0x6ae1cc804a832f 0x12a0dbc779036d 0x1b6401c41bf879a 0xb9c1d582ea8073))) (q (q (w 0x71e145804a838b 0x12a0efc27f0095 0xed402541e98762 0x7ce1d9804a83e3) (w 0x12a0fdc41b0095 0x4c40254203884e 0x8261db804a8263 0x4ea10ec3af0095)) (q (w 0xe6c0a0413b8736 0x47608e804a8283 0x12a096c12d0095 0x1df4025421f8eee) (w 0x90e3bd804a8443 0x12a123c3cb0095 0xa1c025424f872e 0x98e146804a84a3)))) (q (q (q (w 0xf5a139c2910095 0xe6c1ea427b8736 0xa161cd829284ff 0x12a143c39b0531) (w 0x2df4025428b875a 0xa465c6804a851b 0x12a149cb970095 0x2e7c025429586ce)) (q (w 0xa7e1cd843e8533 0x12a158cc050095 0xe7402540b98172 0xb4652f804a8587) (w 0x12a169c4350095 0x298402542f18bf2 0x86010804a85eb 0x12a17bc3e50095))) (q (q (w 0xfa4025430787ce 0xc761f5804a8637 0x12a18fcd0d0095 0x343c02543259156) (w 0xcd61cd8cc8864f 0x12a19dc8750095 0xe6c09f434992b6 0x6060c0804a827f)) (q (w 0x12a1a9ccbd0095 0xe6c0a1406380c6 0x336066804a8287 0x12a177c39b05dd) (w 0x15140254355871a 0x72e0e5804a86cb 0x12a057c39b015d 0x150402541bd837a))))) (q (q (q (q (w 0xdb6291804a86cf 0x145a1b8c5870095 0xe6c0b543778736 0xe26223804a82d7) (w 0x8c21c6c39b0969 0xc402542318736 0x246048804a8063 0x12a0d9c39b0365)) (q (w 0x124025419b8336 0x36006804a8093 0x12a05ac0b50095 0x12c4025407180e2) (w 0x24e049804a872f 0x5f200cc0190095 0xe4025417d8736 0x12e0e2804a8073))) (q (q (w 0x5a4225844d1059 0x2600487d90ffa 0x5a63cb824f0ee1 0xd720e2c62103b1) (w 0xc1421e85310902 0xd763c084e2860b 0xe662dd85fd1841 0xe6e3c087950f6d)) (q (w 0x7c2074c00701d1 0xf220f8c7530ec6 0xf1a1cecd2d1742 0x2c2a1d4c2a302be) (w 0x1a6a1d5c4a7122a 0xeb625e87070dc2 0x121a1d7c373090d 0xec612982611732)))) (q (q (q (w 0xece37082cd0a65 0xc8e59d83230e85 0xd0e1a1834715ed 0x3ba1dac2530f79) (w 0x1a3c549858b01ee 0xe2c33e86c11646 0x5b6095816c81df 0x27121dbc0030055)) (q (w 0xee608f84250c06 0x16f42b885af0251 0x5f21ddc3b9023e 0x4a20bec3bb0dc2) (w 0x29d429785730b2e 0x180c26087790dca 0x47c21285bd0ed6 0x1eda0bec17d0772))) (q (q (w 0xc7c2b881290b32 0x1d9c2de83b902fa 0x340a0bec11f0ec2 0x1ec24d431f8dae) (w 0x28421dcc5330a52 0x74c1ddc8490fe2 0x16bc2b880130c8a 0x47c3bc85390772)) (q (w 0x14bc02c817d02c2 0x1304301807b0dc2 0xf2e0c689aa8787 0x9c3e18a1f00ee) (w 0x10441b4407789a6 0xf0c03b8a11123e 0x4c18f852f0c8a 0x336c079816d00f6))))))) (q (q (q (q (q (q (w 0xee42d781610ae2 0x47c3bc85390dc2 0x1304301817d0522 0x196404682ee80ef) (w 0x126c2ab849f0a5e 0x1b841dc857100ee 0xa440b681610a72 0x1de408f860302fa)) (q (w 0x1c1425440778982 0x212208fc659095e 0x35ec47e4161876a 0x1ccc0b0891f11be) (w 0x17403b877914ea 0x58626080b30b6e 0x247c47e83630ac1 0xf7c424416d9422))) (q (q (w 0x1d7c0b684c10166 0x3cc016808f02c2 0x47c2de864519b6 0x14a42b885b70b5e) (w 0x1b8403b84c10a5e 0x336c07684d482c3 0x6a432c85bd0c3e 0x3b62ca85030a0e)) (q (w 0x5843bc85e50006 0x29fc2ad811e82db 0x5f64a786e10982 0x27401b83830509) (w 0x79637081e5014e 0x59c0578709051d 0x21240f2865900c2 0x1dc2608d7302fa)))) (q (q (q (w 0x5b60b6802b0dc2 0x3940b0877901d9 0x6cc66d40ed82da 0xb62608085005a) (w 0x1b8401680af14cd 0x2be07680771ae6 0x3ae6b980eb14cd 0xdc34f87330735)) (q (w 0x14cc04a80eb0aae 0x3b46b9817d015e 0x196201bc6e10982 0x336c2a3876b075a) (w 0x1de401b8231071a 0x4ea01bc0770982 0x176c3b585bf09ce 0x13043bc80370bb2))) (q (q (w 0x4a01bc6e100ee 0x12741d6807d19f6 0x160c3b585bd066a 0x13043bc85d91692) (w 0x8aa04ac0370dc2 0x4a419a849d0b5e 0x2be37084c10b7e 0x19600985af00c9)) (q (w 0x23c16d848f1091 0x2b9434d85b70e7e 0x127c465852f0a52 0x48c0fb81f50936) (w 0x1dc3bc80af19b6 0x193432380650c9e 0x13043708037012a 0x23c01683b2811f))))) (q (q (q (q (w 0x130401b80950c8e 0xd542a8402d8dc2 0x43c3b5812900ca 0x1de409b84bb19b6) (w 0x130401683710dc2 0x127408f836c806f 0xdc4370854b0aa2 0x23e01b84c1005a)) (q (w 0x19603285b30589 0x2561aa876b05e1 0x2542608065011d 0x23f2032c6e1005a) (w 0xf7c1dd408f800a 0x1edc399869f04c6 0xdb430f855b0ebe 0x1942ab82c50b7a))) (q (q (w 0x1b840168371012a 0x9044bc40eb8982 0x6402489c111ca 0xf044b740ed8f86) (w 0x2caa08fc91f11be 0x47a091c225091e 0x2b94128808f01da 0x3cc16285b701d6)) (q (w 0x16f42ad855719b6 0xdc401b809500ca 0x1b8403b84c1005a 0x1f0c00c8848805b) (w 0x287c0d389aa8033 0x9c3e18019120e 0xb42fe80770056 0x2f5c01685fd076e)))) (q (q (q (w 0x86a01bc02d0a36 0x1963de83df0e66 0x241a047c2531541 0x94c03240958b56) (w 0x1f1c00189c100cb 0x2cc37087790056 0x17f43e184c1006e 0x16f40944037805a)) (q (w 0x191c48f40eb8b7e 0x23f407981031776 0x1944db40ed80ee 0x13043bc80b30f8a) (w 0x17f40728a110dc2 0x24f2032c02d006e 0x47c0ca829b045e 0x47e46f896f00d2))) (q (q (w 0x268448f81570629 0x47c0798bbb0c8e 0x1a42fe89fd1902 0x23f42db88df12de) (w 0x16cc2d780eb006e 0xde0328077005a 0x89c46f80b71279 0x23f405e8225046e)) (q (w 0x34c2fe89fd00ee 0x26dc26086e10706 0x191c0e74065805a 0x32c0768065123e) (w 0xe0c3a3872704c2 0x1b843e28795136e 0x17f40728a11006e 0x19626080b3005a)))))) (q (q (q (q (q (w 0x1f144db83831861 0x17f40728a110dc2 0xef44db40b7805a 0x2f639287c51862) (w 0x17f40728a110dc2 0x342c4db40cb805a 0x2dc64087070f8a 0x284401b86e100ca)) (q (w 0x19601685fd01ca 0xeb411c80af04a1 0x1943b585bd15ca 0x2682032c6e10ef2) (w 0x10e405bca0b034e 0x16fc2de83ad0252 0x27f43bc87610ed6 0x23f4032896f0bfa))) (q (q (w 0x2da076c077005a 0xa14017852d09d6 0xdc37084c10e12 0x1dc47e806512de) (w 0x47e01685fd13fa 0x130401782490a59 0xdf43a441298dc2 0x1b8408f8129050a)) (q (w 0x1943e289b7006e 0xb42fe80e51422 0x19341d3891e823f 0x284401b84c102d6) (w 0x23f403285fd01ca 0xa12094c077005a 0x191c5dd8135042e 0xdc37083a7123e)))) (q (q (q (w 0x23f403287c5136e 0x39450880ed00ee 0x9a40948c810bfa 0x2da076c11f005a) (w 0x17f44fe80ed0a0e 0xb447e806512de 0xeb464040b780ee 0xe72076c7650f2a)) (q (w 0x25bc50584b7054a 0x6ac3b8411f82ae 0x2f5c1aa80eb0936 0x47c34081a908d6) (w 0x1de44d080cb01da 0x27f403b88fd0dc2 0x2dc032802d0bfa 0x1c24131869e816f))) (q (q (w 0x167c10682c88197 0x282c25b8157054a 0x7bc3bf82691342 0x17f44fe8037016e) (w 0xb447e806512de 0xde26086e100ee 0x22448381a7143d 0xc01387c30032)) (q (w 0x6601b86e100ee 0xaa032c4c1028d 0x6601685fd0032 0xb601685fd0055) (w 0x1eec00182531091 0x1d9401b80190166 0x22601684c10ebe 0x24a2057c5bd015d))))) (q (q (q (q (w 0x2de32380b38ac6 0x45405b82651775 0x1f0c42483831862 0xb4001803702ae) (w 0x2b9412880af04d2 0xeb400c82390dc2 0xc00287790112 0x1601b8077005a)) (q (w 0x1401b80650045 0x660998012800b 0x178a011c111018d 0x9a016caf7008a) (w 0x1f74286403787a2 0x19612e8df0808b 0x292a044c6c307fd 0xf4456640af8716))) (q (q (w 0x37c00f8928816f 0x15bc2788c5c803f 0xd9416982f10932 0xa4c0df818100ee) (w 0x8f2063c5bb0bfe 0xc940da809103e2 0x1fe4005812f0076 0x17fc0988221037e)) (q (w 0xac06382930b76 0x7ec0e283268077 0x884192849902b6 0x17fc0b982930676) (w 0x6c2063c131037e 0x4c40df817505b2 0x132c01d40df8bfe 0xac14980df018e)))) (q (q (q (w 0x31e0e381668077 0xf3c23c878117a9 0x6d4063821d0122 0x9a063c12d037e) (w 0x6642fb40df85da 0x1cb41a88501091a 0xf3c12987b90e5e 0x66c04881f10406)) (q (w 0x31c017828d0106 0x2822017c12d037e 0x1ee43b482991616 0x1e0409681bf0e4e) (w 0x18fc1018253079e 0x20e018815b123e 0x2d412981bf0911 0x93431f8b0a8123))) (q (q (w 0x6f41398a090122 0xbdc09680310106 0xbc53481bf0f02 0xbe01d802b13e2) (w 0x231c01383891161 0x1afc36386d30d9a 0x87c06881f28107 0x2d610181668123)) (q (w 0x6f40df808f052d 0x7641bf8060818f 0x90c50480c70602 0x93431f80b503e6) (w 0x119410a8acf04aa 0xc419389f10ade 0x232c08e81ab0122 0x6fc017802b0076))))))))) (q (q (q (q (q (q (q (q (w 0x3440c582f4805f 0xc841d7807e818f 0x6fc3aa876903d2 0xd34127837a81d7) (w 0x3ae0df848701d6 0x80c1e787270609 0x3b62328acf01a2 0x327a063c21f018d)) (q (w 0x77c171411f8d8e 0x94c23e811f004e 0x282c07680eb0882 0x14402c805313ca) (w 0x34ac26984f109f6 0x6fc03089a1198e 0xac01781750022 0x8740ef825281d7))) (q (q (w 0x185a076c1bf08f2 0x3b408fc02700da 0x874134825d11be 0x13e2076c1bf08f2) (w 0xd5c1df80c30ed6 0x4a627d817500b6 0xacc013806d0591 0x282c094812f853a)) (q (w 0x97446f825501da 0x11e410e8269019a 0xe450440ed837e 0x1b4c3668a0b004e) (w 0x3b44d040398d8e 0xbc01d84790072 0x68c534802b0c02 0x162a076c0eb034a)))) (q (q (q (w 0x87413486c7094e 0x94408f4129837e 0x87413481291412 0xf3a08fc6c7037e) (w 0x282c08f81299142 0x47e4d0825d11be 0xad402d835b1721 0x1db40f9413b879e)) (q (w 0xd6c06141618eae 0x4bc02d84f90d7a 0x4ec10e826902c2 0x97446f8255037e) (w 0x9c4a583ce80b7 0x13ec02d86d30072 0x694076811f0f06 0x3ac3008a690346))) (q (q (w 0xec4f88175037e 0x9a017c02b005e 0xbc10a403984a2 0x1e0417b402f8f86) (w 0xac0df802f0062 0xee3e18030805f 0x16e3aa876903e5 0x420a81df011d)) (q (w 0xbc0df803b13e2 0x2441b381bd01d7 0x2460df81f30486 0x3b64d089511415) (w 0xea08fc7c31411 0x3b40df80cd05ee 0x9c08f87190e3e 0x93c1d8826303be))))) (q (q (q (q (w 0x33417b803100b6 0x1edc0de8091037e 0xee0df805b019a 0xec10182530251) (w 0xbc36480008077 0x36c4f84091804e 0x4c40178091019b 0x33401740918076)) (q (w 0x3aa066c03b0262 0x2dc14580cd000e 0xec098802f0dce 0x1e0488093011a) (w 0x2ad403c8251016d 0x22dc00086bf0846 0xec08e812d005e 0x1b1c06680070d4e))) (q (q (w 0x1e01780cd0002 0x12c12882b31425 0x1c01d8383016e 0x1b4c041802700f2) (w 0xec08e812d0d9a 0x1f0c505404b8d7e 0x1e01780e9000e 0x1052041c2b303a5)) (q (w 0x13cc04180a517ae 0x9a003c007005e 0x1c058407980f2 0x1e017804b01d2) (w 0x1c025c7c31195 0x3a401d811d025a 0x3340178001005e 0xee1748026800f)))) (q (q (q (w 0x20e32586450025 0x1ca048c1751481 0x282a039c4990936 0x282426984d917ae) (w 0x634505409384e2 0xb0457b844110b6 0x5743e588570652 0x9bc13880930bda)) (q (w 0xe2c0b286d30922 0x2fc07382008127 0x1d1a052c491054a 0x1c7c18883fd0b2e) (w 0x27a058c6d517ae 0xff42458c610882 0x23f456780a51416 0xfec09c8829123e))) (q (q (w 0x2bbc4df89b70816 0x12443e28a930426 0x101c0b286d3141a 0x1b4c00080930716) (w 0x1b545ab8c808127 0x5641f0409f81c2 0x23f408b893d049a 0x247c3f9836118c2)) (q (w 0xeac20887d51052 0x9c44e68a0d137e 0x150c1fd838b1b12 0x2de2b88744814b) (w 0x94c640871507b2 0xff43c08b3b0512 0x29205fc71f0736 0xe2c0338213080e)))))) (q (q (q (q (q (w 0x32ba033c2710da6 0x320422f80a58eca 0x28ec06986dd0ae6 0x33638f839b07fa) (w 0x1d942fd8b810d79 0x216c6578a3908b6 0x34e3bf871f09ea 0xbc46f80a311f9)) (q (w 0x24f43a280670b6a 0xf7c22e870f1342 0x9c2f2877f10b6 0x27c50480bf1422) (w 0x32043fb89e507fa 0x1c7c1cd80cd01a6 0x32bc28783c8805f 0x1c47e8b2f09a6))) (q (q (w 0x11043bf871f147a 0x27f422e893d02c6 0x19e42d89a1005e 0x370a04fc5710e81) (w 0xafc40a83a50e9e 0x3365ba8026817f 0x122a069c37d0665 0x1c3467140db84a6)) (q (w 0x234300807281c3 0x3ae36d8baa80e7 0x230c30080cd116d 0x37ca076c8b10006) (w 0x2bbc2fb844907f6 0xbcc5a086fd028a 0x113c07580e3054a 0x127c07688c5019a)))) (q (q (q (w 0x127424d80031186 0x9c42a585570aa2 0x177a066c0271162 0x1dd42ff88c504ca) (w 0x230c13880cd1172 0x22c424c849d0006 0x10dc45f40cd804e 0x3ae066800701c7)) (q (w 0x2afa076c77308fd 0x5240a985690216 0xbcc1cf8b331526 0x231208bc02104e2) (w 0x2f5413081690702 0x230c60a8781126a 0x5c129823b0006 0x127c3c78c6901c2))) (q (q (w 0x23044658775093a 0x67c60b8af6802f 0xfec21d848f0882 0xf4454982690746) (w 0xe2c46080cd0706 0x1a8a070c0f3000e 0x3cc070870508da 0x230c2ff88c516a2)) (q (w 0x5c6a980070006 0x155c2a88499093e 0x38c46087750a96 0x104c03980ea802f) (w 0x15442a58557002e 0x127c24c88c101da 0x386373802680e7 0x2314071c2331815))))) (q (q (q (q (w 0x1f1c45f8c15126a 0x1cc46488cb0216 0x152c2ab8413089e 0x5c45c88c10aa2) (w 0x30540bd85f680e7 0x126c3e388bf0f02 0x23042ab8413093a 0x61430585510a96)) (q (w 0x1ce0398505002e 0x864047865507b1 0x2ec68f80cd07a2 0x354c3e388bf0f02) (w 0x155c00b841300e6 0x232c2a8854b1182 0x23e003835280e7 0x1a066c0070729))) (q (q (w 0x4d408640eb8542 0x4362a481b681db 0xeba08ec781032d 0x116c5ea411f88b6) (w 0x4b63c081c88253 0x300a097c7530299 0x1b0426641318226 0x262488008826b)) (q (w 0x9a09cc379004d 0x77c013413b8502 0x5361c180268293 0x9a0a9c6e3004d) (w 0x91c013415d8dba 0x5961c2802682c3 0x9a043c087004d 0x204013408d811a)))) (q (q (q (w 0x1f603e80268103 0x9a0b5c2e1004d 0xabc013416d85ba 0x5ee159802682e7) (w 0x9a0bec283004d 0xb940134085810a 0x62e17180268303 0x9a0cac2eb004d)) (q (w 0xaf415c402785ce 0x66e15e82b6832f 0x9ea0d1c2bd050d 0x4a424141a5857a) (w 0x1e043c78169015a 0x1274039821f093e 0x5c2a885570826 0x5e46588c10a96))) (q (q (w 0x2ce40bb83911531 0x5f404d40738146 0x67c0d080de8137 0x67e01b80d8815b) (w 0x12c00b41a1829a 0x117442d84fc802f 0xa9418c89508097 0x58400641a782ae)) (q (w 0x6a64958a18801b 0x41c0c8801d0749 0x41e1108208803b 0x1ad435e819b02b9) (w 0x646657871f0eca 0x241a0d5c161090d 0x30cc02241b18006 0xe92022c6cf0b22))))))) (q (q (q (q (q (q (w 0x325a0d9c0f7071e 0x43c64041b78ad6 0x4de11081370976 0x6dc5b286470079) (w 0xe64640403d8732 0x3e40d6403d807a 0x19c4db405780ae 0x15c28180f98f8a)) (q (w 0xf40728a110a32 0x12ec640864703c6 0x4a40fe40578256 0x7343e289b7159e) (w 0x169401b41ad8f2a 0x2b3c5058c430cfa 0x12843e280f9136e 0x6fe0bd86b8837b))) (q (q (w 0x6b446581bd1411 0x191c087875303c6 0x39450881371902 0x1dc09584bb007a) (w 0x6fc26d4137836e 0x232c09b86bf0d9e 0x1dc5048057035a 0x6dc01e80e51422)) (q (w 0x191c08787570ea6 0x15e09584bb1902 0x26dc56780370369 0x2844095808d0f8a) (w 0x58c5a0410f81ca 0x4cc49e89a1054a 0x1f144db80f91416 0x39450889fd021e)))) (q (q (q (w 0x15c09584bb007a 0x39407c8a10807b 0x13cc0bd86ba80af 0x2462dd8090821f) (w 0xee06f81f90075 0x279202bc5e500ad 0x2f7450480770126 0x1b2400089f11342)) (q (w 0x284402b8a0b000e 0xb52049c5e501ca 0xe2c1e28441198a 0x15c50584d9000e) (w 0xdc0a68aae8257 0x3645d9891e826f 0x136c03b814d13e2 0x1c2f280e51422))) (q (q (w 0x1de049803700ae 0x37c1c584111ba5 0x53407089a1123e 0x44f88a65007a) (w 0x28444f2808d00ee 0xdc00385e501ca 0x58c095403d8126 0x24c09b893d1342)) (q (w 0x15c505803d0d8e 0x17940728a110fe2 0x26dc0178a0a807b 0x1b1c00289e4805f) (w 0xd1202bca0b09b6 0x285c508407780ea 0x147c2f8409381f2 0x51c26e80d98a2a))))) (q (q (q (q (w 0xa2464085c11802 0x51a095cd1f0f02 0x1d22095c12b097a 0x5f4384869f01b2) (w 0x29c64085c102ce 0x1f1405e89b7029a 0x1afc3c0812b1422 0x1b1c4f286c909b6)) (q (w 0x2d0205ec0931416 0x37c0138161053a 0x36601e88fd02ae 0x36401c81e10b9d) (w 0x4ae01e84a10a42 0x1d7c3de87330d35 0x26c1ef82530ea6 0x26e0a689a10256))) (q (q (w 0x1fc312841d0cad 0x1d8c03e801703aa 0x13141ef80d90ec2 0x3514384869904c2) (w 0x26c3a387490e4e 0x181c07289f11342 0x32043ca89fd007a 0x15c0a68c31014e)) (q (w 0xc50880f909b6 0xaa02bc6bf0bca 0x15e4db8057017a 0x1f1450880bd01c9) (w 0x24c505405780ae 0x15e02b86c90127 0x15c4f286c70125 0x5845e781e880af)))) (q (q (q (w 0xcac38c814f1a7a 0x11041298ae71342 0xe5c10f80d117b6 0x305449e8781011e) (w 0x17fc2ee408f81ca 0x24e2dd877500ea 0x113421780bf0745 0x178c6ae82f90896)) (q (w 0x23c33e814f0716 0x2ec4668b851412 0x1e0401787c9127a 0x28344e6878f182a) (w 0x3943cc846500ae 0xa2403a8a54811f 0x23c4d040758eea 0x53401b8ae2811f))) (q (q (w 0xb2402f8a988137 0x102c07d834f15f2 0x3624109840d0802 0xe2c2ac854304e2) (w 0x564060891e80bf 0xbe45ee87cf0136 0x19f44d0838b0262 0x233449e8a0913e2)) (q (w 0x1f2460a8d1f00ea 0x119402b89cd005e 0x23f400380e50f32 0x1e0405d402f811e) (w 0xbe072802f00eb 0xa740a680370315 0x15bc1e3839f0102 0x23e003838b028a)))))) (q (q (q (q (q (w 0x2204dc5ff169d 0x101c1cf8db30752 0x4b4246893d006e 0xcdc216837308b6) (w 0x44407580ff123e 0x9a40478cfd13e2 0xe2c68383a1004a 0x17940338a0b141a)) (q (w 0x2684003818507f6 0x23e6448336804b 0x268405a8029123e 0x96508802511fa) (w 0x3842078119004d 0x279407b805d16c2 0x55460581930896 0x122c46f82251606))) (q (q (w 0x53414e833f0452 0xe7c5a0801d0882 0x247c50689cd0bc6 0x24f200ec38b0ac2) (w 0x247c00e814f03da 0x1e040338a0b0ac2 0x39c54940bb8716 0x36cc203800904de)) (q (w 0x5640af838b054a 0x2834196893d0342 0x23f42f280671416 0xdbc04d89f0817b) (w 0x1e040a280bd123e 0xdc243409b91fa 0x178c1cf8441029a 0x282c05d88fd0136)))) (q (q (q (w 0x52c605409b80ce 0x94c112893d0292 0x5840d5831b08ba 0x2ee00388fd029a) (w 0x8942308ad30f9d 0xef438e848b1166 0x163c1a383930882 0x34f41e383c90e32)) (q (w 0x2e0a05ec2a50b3e 0x11743dd818d0ece 0x2f40a2814f127a 0x26c00388fd0176) (w 0x1e040338a0b139a 0x2fe02c835c8137 0x2844012809b1341 0x742d080ba804b))) (q (q (w 0x19c50589a102ae 0xf3a00ec03d11fa 0x247c014820303ce 0x69c0a680e103d6) (w 0x13644f280051412 0x27c40338a0b165e 0x7401e88fd0002 0x944fe89a11422)) (q (w 0x5fa000c057005e 0x35a43d582950ae2 0x7610f878f0e16 0x961f6884f0d05) (w 0x18c55c84671802 0x87c00e8c81195e 0x1e04144878f0586 0x2682014ca1101ca))))) (q (q (q (q (w 0x32bc2208a0b1b66 0xa43c780e51802 0xce41a240299422 0x1e043248af31572) (w 0x1c0c04489e4805f 0x5fc25588a90b66 0x27c41fd83131a0e 0x15745ec870b158e)) (q (w 0xbe40e0802f1902 0x273448f89a10716 0x26dc3c082890f1e 0x39450b8a0b0cfa) (w 0x3cc049403d9422 0x2bc68389f111fa 0x19e20480e504fa 0x1e04144877500ed))) (q (q (w 0xf403389a080ef 0x284407282891412 0x1c9c189403d936e 0x8c0a98323123e) (w 0x1e0401e87051a3e 0x39403b89f10052 0x943b840239422 0x170460080631572)) (q (w 0xb0c10f801d1902 0xa243c08a170046 0x1f1450880e50f1e 0x602b8001136e) (w 0xa5433287270735 0x1d41448781003a 0x9625085d08047 0x1914014cafd1365)))) (q (q (q (w 0x196c10589130c4e 0x347c01180750512 0x19945ec8028807b 0x82c4898627007a) (w 0x8c03a82890cb6 0x191426840299a3e 0x34e201ec5770cca 0x474280860b02de)) (q (w 0x34e426986aa80af 0x19e59581051632 0x19c4798601035d 0x191438c89b300ae) (w 0x82c48985c30736 0x23429940678d4e 0x138203bc4750a02 0x170c0b780770c02))) (q (q (w 0x23cc605899480ef 0x4b4499818300ee 0x1e043a4813902ca 0x26cc48981110d4e) (w 0x38463689b080ef 0x15c44d9811100ee 0x19945ec870b003a 0x1e04360867d00ce)) (q (w 0x244c31380291372 0x27a044c2890416 0x5741cd86650e16 0xf404489bb0e3e) (w 0xf600b80290512 0x199438583230f61 0x1e0438f815d0736 0x9403b40898512)))))))) (q (q (q (q (q (q (w 0x244c31a8111002e 0x5bc2fd40259366 0x14045808c9511e6 0xc4c01285b300ef) (w 0x170c14483230e4e 0x7438589bb002e 0x965ec89b30f02 0x1ec401280e100ed)) (q (w 0x2f64385801d1366 0x5c2e182890f02 0x74423140258112 0x3004312872707ee) (w 0xf401286650736 0x170c14487810f1e 0x26ca012c029002e 0xd640e5891315fe))) (q (q (w 0x26ec33e80670b8a 0x1e3c1cd8caf0e4e 0x26e436782890f02 0x150c4d4403d8052) (w 0x2bfc4898ac707f6 0x19945ec801d1366 0x1e044dc8025007a 0x9600b80290512)) (q (w 0x123c09783bf0c15 0x97c06d403d8f02 0x5b40b580d301ae 0x384609803d006e) (w 0x5343a287490e3e 0x68c069816680cf 0x1ec42b8857f00ce 0x1c2c47580c71ad2)))) (q (q (q (w 0x5c2e1802917b2 0x1e3c09480c500ea 0xa240128c150f02 0x27d469e899c80cf) (w 0x34f451b890080ef 0x24e57f89108113 0x51411280770112 0x4fc0d280f1091e)) (q (w 0x34c05485b700ca 0x1961be81a313a2 0x186030851b1a71 0x2a4c53b8c871221) (w 0x155447c40778286 0xd2c03b891b133a 0x1840a2816f04be 0x2a40c180d304d2))) (q (q (w 0x19407087490b6e 0x1914310875b00ae 0xf641be870d0c92 0x59c38c831d08ae) (w 0x541cd8c01195e 0x4a403a80c500ce 0x5c2e18025182a 0xa414487810f1e)) (q (w 0xdc09d80de802b 0x178a012c167029a 0x51460080578882 0x9a032c0030056) (w 0x3840b3814d0276 0x9a401d4067810a 0x26ec479827f01de 0x21401680671372))))) (q (q (q (q (w 0x17ca016c50501c2 0xee280835d0c16 0x2404509810b1b11 0xb457b82a513ea) (w 0x110401a803b1906 0xa414487811802 0x5c44dd402d8716 0x1d646b480751372)) (q (w 0x1e3c64685f5001e 0x284a01dc2890f02 0xa944fa89e916ea 0xec2ff860115ee) (w 0x26ca01dcc010882 0x1d431389b90372 0x3c3ac8d69068a 0x14041ae8d390bf6))) (q (q (w 0x12fa033c2890f02 0x384646800f059a 0xec04080670c02 0x2201dc2890f02) (w 0xb1c023826b02b2 0x1c641af80cf1a7a 0x36cc15287410e92 0x19401d802c8013)) (q (w 0xc01580150052 0x2672016c0010f8e 0x2f64475803b8126 0x1924322803a808f) (w 0x11c007816707b2 0x54144802d132a 0x43e380030056 0x119c0b38062805b)))) (q (q (q (w 0x87c05c801d001e 0x1e04341802d0586 0xac00a80290512 0x321400087c70006) (w 0x2a4a00ac0030056 0x31b44cd402d84da 0x2a4a016c02d092e 0xb601689a3095a)) (q (w 0xb44fa8a5313e5 0x3840b6803d09a6 0x1d143a487190d7e 0x34c1be82690346) (w 0x189c2b8857f00fe 0x1ec43ad81d70eb2 0x1c2c00e88eb1ad2 0x3054014854d17b2))) (q (q (w 0x1d43c0878f0252 0xee134818a803b 0x23e403c80370816 0x2bdc61c829d0552) (w 0x27dc49c891b0716 0xf601f899d13ea 0x294c4f484a318d9 0x51469c84d31546)) (q (w 0x302a023c38b078a 0x180425189010236 0x11c21184ff0d82 0x11c24b85cc808f) (w 0x32140058011008f 0x11041cd8719182a 0x1e0468e8c01063a 0x59c1ec86490c4e)))))) (q (q (q (w 0xb402c803a80c7 0x1e401b86011a72 0x8b460588ff02ea 0x24fc4d184ad1242) (w 0x3054642803d00c6 0x1e0468e837d0882 0x19243138c01063a 0xb60b383d90c8a)) (q (w 0xee5098db31345 0x11c4ce895113e9 0x1924322802d0076 0x124418e83d90c4e) (w 0x59c68e87190882 0x74009839b1802 0x441448781182a 0xa400a8c850016))) (q (q (w 0x43e380030056 0x1c0c58087ec803b 0x4c0bf855d0b66 0x244c454802f0626) (w 0x341c4e382750956 0x1ec41fd899515de 0x26b401f87810f1e 0x26e464289bb047e)) (w 0xfd4312402d8512 0x4c2e08c011572 0xb4386870b025a 0xb614487810f1e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,96),(1,2072663),(2,15369674953),(3,12953264180),(4,21559736320206391254579361584529465279740545007620),(6,9298122889581065306152),(7,119860593524869),(9,119860593524871),(10,2072710),(11,9798992004),(12,981896881906114695),(14,2072769),(15,1135023664799686749),(16,8412152194057900466201),(17,1139528915908821044),(18,70125630506879037090078760),(19,8560081975006121230376),(20,139103590604864),(21,1753174),(22,42041460300846201193968943958002761781),(24,138548733771828),(25,138552828133500),(26,126456656355462),(27,106115288473640),(28,125905154768936),(32,8449532134190483841062),(33,17614360195764928077464281604348329988),(34,137488034671648866407864261814329586892806),(36,138546787024920),(37,7933000777734124912774),(43,105007051874326),(45,1130506872912248884),(47,2150192940043060627783320254881821),(48,986406529921523862),(56,9298118361792853803060),(57,2150116173857350738268693261967385),(62,110510113611816),(64,84121834528808),(65,1139532216055480455),(67,84122371432488),(69,3578997135614385790996),(70,110511187370024),(71,12953559197),(72,972895731307454599),(74,9297843639466133823521),(75,1108016365720617126),(76,247715573772001288),(78,1044947826982265005),(80,74356981655105213906362518),(81,328793011448389649),(82,1892579),(83,125907840344240),(85,463918595274367001),(86,70124191530241297738801192),(88,1040457422366900417),(89,76168082578372319051456534),(90,118210453545012),(91,1071986468518994096),(94,40877675840936558507123399642627383318),(95,968391029081424007),(100,9298127371192272715900),(101,1044961020786090036),(102,106111194005528),(106,46734143561733),(110,9297717516134095855641),(111,8560118009300698333224),(112,15638011944),(113,436879402505281556),(116,8322211925),(118,8043753310768690602117),(119,255046176126312479749035991046),(122,3578997135614520008726),(126,623982231920542016982971785238),(128,14942159953224739758086),(131,7859159749997756579892),(132,4462669912998103529001676059066508),(134,1040457422635442381),(135,8781695141206379520040),(138,1135026966690889852),(139,4624644435809629645965442890932249),(142,1035948325315731656),(143,106115490054319),(144,127007486189744),(145,56826302716425999160188953),(146,5111662443893080203132202519879705),(147,869298093987979417),(148,137455463833775),(150,14429814943),(153,13893116063),(154,1648374095245066310),(157,95118829854760),(158,954848893111279751),(160,7822104116319625445429),(164,95118829191208),(166,12953460776),(168,1071983719337238694),(169,15638241320),(173,106115556941876),(174,15638257704),(176,106115287646248),(179,14429986988),(180,9076897086833086128180),(185,96218475716648),(187,247725469846462489),(189,127004801294376),(192,8560118009300832780328),(195,238713322386694149),(196,423386198426705951),(197,6789194543930004275240),(200,1108012515215130758),(202,8560118009300832550952),(203,126455515504681),(205,95668719894569),(206,138553297895631),(207,869291495643095080),(211,3800484190578979184665),(212,9298185902041758228518),(213,7121298999746991915048),(216,83571205922840),(217,29139474259987),(221,623965305704567212475718901785),(225,15504023718),(244,9002857885867223318580),(245,8560316177031829520541),(256,14647106643980540108804),(257,106115557072948),(261,9335047910077265846336),(264,3210062261837581459476),(270,846777896022474804),(271,16980549684),(276,869299194304897169),(290,16510574782),(293,1837536825003573292),(297,12953575596),(304,12483674284),(307,9297870650066969747511),(316,722988418740655753939327975428),(324,16980304079),(333,120410818732189),(335,1135011021691519029),(339,1067409743314067497),(342,9298190405637694103591),(344,134698496589876),(359,105007051874342),(360,139102986403892),(363,3837359656632179826705),(367,7859114700806403817619),(381,9683596925539969813449526631342597677736429527044),(382,135255568162993),(385,8781695134059420057773),(387,869295893823758388),(388,7084252336429577273397),(391,4706083592785844875715963922743428),(395,9683608126280673479743481142049248843134893465606),(397,106115221422132),(406,118210453299357),(411,106115557081245),(414,468430989786751023),(416,9298230997419579539660),(417,61026586763311),(418,139104731693276),(420,66800272805679813255995444),(430,118211795796118),(437,15503728799),(442,382835107532316680),(443,9297843628468399939605),(460,118211795869897),(461,15973703895),(463,463901001746030614),(478,135255903707313),(485,9297717516684925386793),(487,106115557081140),(494,9297870650066969747487),(510,15503728817),(511,3984965150914137202761),(523,106115221414045),(524,1134993975838253143),(527,118761685917903),(545,463901001410486280),(546,9298203975272059240620),(553,138003542081740),(554,1892571),(563,76473634987712128990503090),(565,15504023687),(567,1130530513351966886),(569,328780366661976081),(594,604183655912936430039030857749),(623,3800358072196287201305),(628,1135033563357347945),(649,1135033565236396137),(673,454896551404675113),(684,454892702778236933),(689,436878302859436054),(691,3726571094801937383449),(723,869298094524833937),(728,8560257636834548916400),(811,138553297895580),(825,127558852673712),(833,15436906723),(910,201218077605934),(990,1949886),(1006,1842008532686258180),(1019,127007351972033),(1060,16913006689),(1069,1892542),(1134,9298285048309339881502),(1157,56631627399206),(1188,106115489849489),(1193,59380540940324),(1249,3837359656632179695633),(1307,382835107532316694),(1308,1949907),(1310,391847256133115935),(1312,118761685926038),(1333,64987179143083960426365063),(1344,139104597409980),(1353,30240126828564),(1361,968384434159108228),(1367,869295894964723865),(1372,1139545958541377694),(1399,32989040255012),(1403,34088551882790),(1406,50583239565341),(1407,53332018634781),(1411,16845750444),(1413,55531511914569),(1431,47833453879321),(1433,463926291520200745),(1440,30240126844950),(1445,1134993975838171159),(1447,1108004270019092630),(1451,130857454641328),(1491,3911173669917072728105),(1504,9298185943824139460677),(1507,1135032463845720169),(1524,3837386691975651647561),(1536,16980304062),(1541,247715573772001300),(1560,127557242003632),(1567,9298059812248247607377),(1582,9076770979996407218326),(1584,869298093987979421),(1590,454914145604149268),(1599,1639378441399271473),(1601,1108003720128962710),(1602,16980435159),(1604,1581231),(1654,279253417023758361),(1657,1040450275608510671),(1658,9076770979996205637767),(1678,1108005919353659527),(1686,4058752127205888016406),(1692,120410953269398),(1694,4058752127205888040982),(1700,127558852591782),(1715,127008962699465),(1749,9076870068535266394247),(1753,463904850171043881),(1757,137454927274174),(1774,55531042054164),(1775,454910296507981849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1950044 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x119c60083f31571 0x1c2c3d3812d0026 0xbe14487810e1a 0xb4313820b0611) (w 0xd12016c2890052 0xa243c087750106 0xb440178a808077 0x26cc016821f0046)) (q (w 0x3214341801d0076 0xc0158029002a 0xe00087c30f8e 0xd2400ac14904a5) (w 0x56c0a681610356 0x287c36480bc803b 0x74010846b0047 0x1240ad89ab029e))) (q (q (w 0x251c3c080e913ba 0x762e38033065a 0x42c014cc0b1355 0xcb44a3802d8466) (w 0x29aa017c5c70066 0x30fc01dc19700f6 0x8a433c83730186 0x1104103820f0916)) (q (w 0x9644d5839f1b66 0x251c017890702ea 0x287c2e38033065a 0x241c1bb80e2805f) (w 0xbc0a689ab033e 0x171c019832d128e 0xf62be80b6805f 0xdcc393812908a6)))) (q (q (q (w 0xe6c01e8012808f 0xcdc017871f07fa 0x195c0ce801d008e 0x171c01987810c4e) (w 0x241c1bb8028803b 0x171c019832d128e 0x122c15282ce807b 0xf412c819f1356)) (q (w 0x287c424802f0cee 0x2f0418b402f8f86 0x54c07082a91432 0x53c6058d3d1a5a) (w 0xbc02482331356 0x1afc38c871f143e 0x28844ee87490e8a 0xcc1968947007e))) (q (q (w 0x11e3e188490b8e 0xbc02480a31355 0x171c019832d128e 0x1663e189ed1092) (w 0x2f1c5e082d702b9 0x16438f846b0e86 0x16cc2da89ed11ca 0x18e3e18549008e)) (q (w 0x28e42fd81750c15 0x4c2cb841f0b5e 0x1963c0839b0e8a 0x2124305802f000d) (w 0x4c3c08d1d0e3e 0xcc03180650e4a 0x43e180030b8e 0x45c0b08194800f))))) (q (q (q (q (w 0x15451b80cb1432 0x147c4838095028a 0x18042db80610a4e 0x34744d580070a0a) (w 0x11c009873702ce 0x19438f8725143e 0x1e04074884900c6 0x1f0c00185c70066)) (q (w 0x1c2418740078002 0x4c69c8167009a 0x1cc4008800b1546 0x45c03e40478e66) (w 0x15e4383852d1432 0x3a43988733008e 0xcc0058aa30a0a 0x382023c0110b8e))) (q (q (w 0x1c1c5ab8a19022e 0x3a4023839b0026 0x11e28285c70066 0x1f0c4248a1f1356) (w 0x1fdc1cd801280c3 0xbc06640638e3e 0xcc424806300c2 0x2f2030c7c30b8e)) (q (w 0x169c4d58161029e 0x16401788e50092 0x1e044ee8a1f09d2 0x171c019832d128e) (w 0x36ea017c7c31092 0x4c3878253160e 0x184017871f0736 0x1f0c2e380331092)))) (q (q (q (w 0x50423d81e880b3 0x774084817503fe 0x1e5c2fd832b0662 0x28e40b387550ed2) (w 0x1c9427b87b70f7a 0x1e0400580110aa6 0x13ec2374065865a 0xbc17f8129056a)) (q (w 0x1c032806100b2 0x742e380330f02 0x43e180031092 0xb2c15289aa800f) (w 0x7650f86c900da 0x26aa017c1750075 0x1a401082cb055a 0x27b40178907007a))) (q (q (w 0x30c3648235003a 0xe1c50f872511ca 0x5341b983fd077a 0x1e04074800706be) (w 0x171c019832d128e 0xc00087c31092 0x28641538744800f 0x29c2d980e1143e)) (q (w 0xe6c0098b5700c6 0x212404780068027 0x2372003c0010006 0x41409e805b1816) (w 0xc41e781610246 0x2bf449485c70092 0x24a400f87811912 0x171c01989ab029a)))))) (q (q (q (q (q (w 0x2bfc0108048803b 0x414045402f81d2 0xc457e80cc8063 0x171c00f89ed003a) (w 0x10400c401d9252 0x53c1528d39128e 0x8ec0c789ab028a 0x1b2457e8049020a)) (q (w 0x2a8c017846b143e 0x442e380330016 0xa7438c81a88033 0x37c0ca87430072) (w 0x1f40248161008e 0x30c40318a1f1356 0x171c01980e1029a 0x24a400e801915fa))) (q (q (w 0x1f0c2e38007003e 0x1e00080031092 0x9a401b80ef120d 0x22d200cc027032a) (w 0x4c38e802b0402 0x242c38c83430b1e 0x6414e81a91682 0xfc4ee838b0ab2)) (q (w 0x384618807d0a0a 0x5da009ca19029a 0x318400c8947053a 0x24a40cf81eb120e) (w 0x14140a6803f0026 0xe2c50c807d01c2 0x1c7c08740139356 0x15462e401981c2)))) (q (q (q (w 0x6543c08aa30bfa 0x287c0098161001a 0x14070807d0032 0x4e0a6800b0022) (w 0x13c130814901bd 0x1341ae401982e6 0xbe0ca801d80a2 0x1e0434181690032)) (q (w 0x13c0c040198b76 0x3400c803901be 0x5344fd82b102c2 0xc602a80be8033) (w 0x2abc133402f805e 0x13644d58b2f0362 0xbe4fd802f0056 0x33b447284410451))) (q (q (w 0x24a463089470146 0x2a4c577810307f6 0x9a400e80268073 0x2ac01580310072) (w 0xbc01b89071356 0x27b4353814d0032 0x1f0c42489fb0026 0x76c02982228033)) (q (w 0x9140bc879706ba 0x251c46e845d065a 0xbea008c7810022 0x8cc6058ced089a) (w 0xac13b82750022 0x26ac1c580ab0072 0x27740b08037120e 0x4c4f6814d1442))))) (q (q (q (q (w 0x10a00ec7c31092 0xe407b844b04ea 0x53c51089dd19da 0x189c5f48678805f) (w 0x142c28485e1026a 0x205c45d82790942 0xc6c12d89290202 0x6c472802f0562)) (q (w 0x302c051819301e6 0x27ec4ee8233029e 0x6e33e86c7029a 0xc648385ff0121) (w 0xfc2dd89ab0036 0x6244d5401b93f6 0xee01584d90cc6 0x27ec00989ed0036))) (q (q (w 0x11cc472401b9432 0x24a411282570206 0x105c006848d120e 0x251c008845d155e) (w 0x54c50c801d0036 0x4c4f6814d0032 0x4e3e1884913f6 0x35241958051004d)) (q (w 0x5740bd84450e86 0x4c50f871f08d6 0x4e42487c3029a 0x1dfc38f80a51b55) (w 0x8141ee802a8033 0x241c2b380208037 0x286414e8cf50bfe 0x13ec04b85bb0bca)))) (q (q (q (w 0x11ac3bf871f0036 0x6e00c86db13da 0x33409383fb0a85 0x1824252401d8362) (w 0x26ac00e81850422 0xac6dd87550ece 0x6c4a3801108ba 0x286400c86db13da)) (q (w 0x2c38f846b07fa 0x69c024400b93f6 0x664d58a21174e 0x144f684d90795) (w 0xac00dc0191432 0x1f0c4fd88490022 0x26aa008c0130d92 0x27b4119806f0132))) (q (q (w 0x17fc0ba85f4807b 0x1e042dd803d120e 0x286400289ed0076 0xee0058a1f13f6) (w 0x1f7402288af18fd 0x254c2b481870366 0x841198b3304e2 0xfc4ee85e50062)) (q (w 0xaa018c68513f6 0x4401d80310032 0x1c009800b143e 0x400188490f86) (w 0x2e364801a800f 0x4843fb84550229 0x7420c401187fa 0x440588a191356))))))) (q (q (q (q (q (q (w 0x27ec0058a1f07fa 0x11745a580fc8017 0x287a008c50510b6 0xac005801101ba) (w 0x43e180031092 0x1400c8a188023 0x26aa009c9fb13da 0x1b6c1a085b70376)) (q (w 0x4c50f871f0fee 0x2c00889ed000a 0xc4fd88490056 0x452005c0010f86) (w 0x4638f87f70736 0x28642f281171355 0x3345d389aa8027 0x28640088a1f0026))) (q (q (w 0x28844f680050732 0x5141cf401393f6 0x241c2ff89ab169e 0x251a00cca1f019a) (w 0x1cc0a2801b8096 0xa942828a21073e 0x110c19e84df061a 0x49200ec6d300de)) (q (w 0x80c0834031840a 0x251c46e812d0ed2 0x9a400e80710062 0x6450f850509be) (w 0x251a00cc9ab0f02 0x17c50c401d86d6 0x3c076810d1252 0x241c2ff80c919e6)))) (q (q (q (w 0x27740a280f5019a 0x7436985bb1442 0x241c2ff85f4801f 0x53c07a40318b76) (w 0x7400780310077 0x6438f839b1356 0x2c3c089fb0026 0xc42487c30f8e)) (q (w 0x92a005c0070002 0x2c2c3ee86930ada 0x2bdc08980ff0546 0x2f1c4f682711bba) (w 0x70c0a88a191782 0x94c22d830b0336 0x277438f885b0882 0x171c01989ab019a))) (q (q (w 0x1cec06a8008801f 0x251c24589ed05fa 0x96419b80410e0e 0x34e44948115065a) (w 0x1c9435884d315fe 0x5143de87190e4e 0x2bdc50c8441073e 0x287c36482a5174e)) (q (w 0x33448389ab001e 0xcc3c080e91442 0x1b8404e40098b8e 0x4b412287670142) (w 0x53c4a388dd0036 0xa9469681a9028a 0x1c6438f8a1f0d92 0x171c01987bd0f02))))) (q (q (q (q (w 0xf3c6b38022801f 0x53c4f68a370042 0x116c4a3803b0466 0x3a44ee800f08ba) (w 0x26ac2e380330f02 0x21243e1800b0012 0x2600380010006 0x454618860b083d)) (q (w 0x574339839b16ae 0x2e019814d0e3e 0x3e392841f0e8d 0x1bf438383ff1431) (w 0x5240c0401393da 0xf3c0d582bb04a6 0xdd400cc14d02c2 0x16d4472809500d6))) (q (q (w 0x2d5c39380130e92 0x182c08e800f022a 0xcc0a689ed09d2 0x6142e3800b143e) (w 0x4e0a685b0801f 0x1e043ca802d11b9 0x45200ec5c70066 0x171c019801d0026)) (q (w 0x452009c14d1862 0x64393839b16ae 0x5340078c310026 0x6142e3800b0066) (w 0x24a408280288017 0x2394183825b128e 0x58418d82251386 0x2f044f68ddf13da)))) (q (q (q (w 0x1afc0a980e11432 0xbc605400b8016 0x3e01c82770466 0x6c19681450165) (w 0x2ac015800f128e 0x26ac3e189ed1092 0x5740708a19143e 0x21240a687c302a6)) (q (w 0x144c00284e8801f 0x1e04641801a8027 0x5140ab814f0056 0x26aa00cc8490f86) (w 0x3bc50c401b80ae 0x9a403589ed000a 0xcdc114802711ca 0x34b4494805d0556))) (q (q (w 0xaec00985630326 0x1c64393871f143e 0x6c3de89ab029a 0xcdc3938b56800b) (w 0x4cc14d8949022a 0x2541198929128e 0x26ac00c80050476 0x27ec0c2814d001e)) (q (w 0x212400380090016 0x1600087c30006 0x5840d580150439 0x14038800d016a) (w 0x1c3e1800b13f6 0xc4248009029a 0xa7c08f40058002 0x17fc0648a408017)))))) (q (q (q (q (w 0x3451e802a801b 0x251c09d80170b7e 0x26ac1298441155e 0x3e01b814d090e) (w 0x564d58a3d128d 0x940c5815d0069 0xac2dd800d0102 0x53401b8aaf002a)) (q (w 0x3c42484410f86 0xdc0668007090e 0x240a68005120e 0xc00087c31092) (w 0x17fc0648b4e801b 0x144426c802b0f02 0x1740408087187e 0x3e3e189ed143e))) (q (q (w 0x38400782bb0315 0xdc00586bf02ba 0x56424814d033e 0x23438f8013001d) (w 0xcbc00a80df0e86 0x212401b814d0f86 0x66416f8016801f 0x5406f80ad0102)) (q (w 0x98424683f107de 0xdc005800f04a6 0x3e424814d033e 0x4e1348aef1355) (w 0x4a00ac2bb0329 0x334483800f07f6 0x340038009000a 0x43e180031092)))) (q (q (w 0x30c40088014801b 0xdc0a680e1011a 0x54c6368a18801f 0xaec54982690302) (w 0x27b449481111356 0x67c01b800b001e 0xc0c0c8400f829a 0x3c38f815d0736)) (q (w 0xcc00f878102ce 0xdc005800d13f6 0x140668907033e 0x21240038009029a) (w 0x87c30006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h28 h41 h44 h58 h59 h60 h64 h81 h91 h111 h112 h120 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1950044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3441,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z722,Z4126,Z722,Z722⟩,Z1506,Z2258⟩,⟨⟨Z181,Z3696,Z181,Z181⟩,Z921,Z1646,(R u121 Z2516 121)⟩,⟨⟨Z470,Z3933,Z470,Z470⟩,(R u85 Z1062 85),Z1814,(R Z2776 u56 56)⟩,⟨⟨(R Z563 u91 91),Z4037,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1225,(R u101 Z1941 101),(R u127 (R u121 Z3037 121) 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z775 u111 111),Z4158,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1532,(R u101 Z2311 101)⟩,⟨⟨Z284,Z3773,Z284,Z284⟩,Z943,Z1712,Z2591⟩,⟨⟨Z491,Z3953,Z491,Z491⟩,(R u85 Z1103 85),Z1857,(R u120 Z2838 120)⟩,⟨⟨Z603,(R (R Z4056 u91 91) u112 112),Z603,Z603⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2011,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3601,(R u1 Z90 1),(R u1 Z90 1)⟩,Z794,Z1553,Z2353⟩,⟨⟨(R Z349 u69 69),Z3866,(R Z349 u69 69),(R Z349 u69 69)⟩,Z992,Z1752,(R u60 Z2649 60)⟩,⟨⟨Z509,Z3974,Z509,Z509⟩,(R u21 Z1141 21),(R u37 Z1880 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z642 u5 5),Z4077,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1358,(R u121 Z2102 121),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨⟨Z149,Z3641,Z149,Z149⟩,(R u21 (R u1 Z836 1) 21),(R u127 Z1599 127),Z2387⟩,⟨⟨(R u1 Z408 1),Z3910,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1035,Z1785,(R u120 Z2685 120)⟩,⟨⟨Z530,(R Z4018 u91 91),Z530,Z530⟩,Z1187,(R u37 Z1907 37),(R u121 Z2937 121)⟩,⟨⟨Z677,Z4103,Z677,Z677⟩,(R u21 Z1456 21),Z2168,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3469,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z731,(R Z4133 u112 112),Z731,Z731⟩,Z1512,(R (R Z2274 u112 112) u124 124)⟩,⟨⟨Z185,Z3746,Z185,Z185⟩,Z925,(R Z1655 u128 128),Z2551⟩,⟨⟨Z474,Z3940,Z474,Z474⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1822,(R u120 Z2792 120)⟩,⟨⟨Z567,(R Z4041 u112 112),Z567,Z567⟩,Z1235,(R u37 Z1960 37),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,(R u1 Z45 1),(R u1 Z45 1)⟩,Z779,Z1538,Z2330⟩,⟨⟨(R Z295 u69 69),Z3813,(R Z295 u69 69),(R Z295 u69 69)⟩,Z954,Z1727,Z2610⟩,⟨⟨Z497,Z3959,Z497,Z497⟩,(R u85 Z1108 85),Z1865,(R u120 Z2842 120)⟩,⟨⟨Z611,(R Z4060 u91 91),Z611,Z611⟩,Z1319,(R Z2032 u56 56),Z3204⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3606,(R u1 Z104 1),(R u1 Z104 1)⟩,Z800,Z1559,Z2365⟩,⟨⟨Z360,Z3871,Z360,Z360⟩,(R (R Z1013 u28 28) u148 148),Z1756,(R u60 Z2656 60)⟩,⟨⟨Z515,Z3981,Z515,Z515⟩,(R u21 Z1145 21),(R u101 Z1889 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z647,Z4082,Z647,Z647⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2135,(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩⟩,⟨⟨⟨Z158,Z3647,Z158,Z158⟩,Z883,Z1614,Z2400⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z3919,(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,Z1039,Z1796,(R Z2697 u124 124)⟩,⟨⟨Z534,Z4022,Z534,Z534⟩,Z1199,(R u37 Z1911 37),(R u121 Z2941 121)⟩,⟨⟨Z687,Z4107,Z687,Z687⟩,(R u21 Z1467 21),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z744,(R Z4139 u112 112),Z744,Z744⟩,Z1519,(R u37 Z2284 37)⟩,⟨⟨Z190,Z3752,Z190,Z190⟩,Z929,Z1659,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z478,(R Z3945 u91 91),Z478,Z478⟩,(R u21 Z1079 21),(R (R Z1843 u44 44) u164 164),Z2797⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4045,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u57 Z1248 57),(R u37 Z1971 37),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R u65 Z65 65),(R u65 Z65 65)⟩,Z783,Z1542,Z2340⟩,⟨⟨Z317,Z3818,Z317,Z317⟩,Z969,Z1731,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z501,(R Z3965 u91 91),Z501,Z501⟩,(R u85 Z1112 85),Z1869,(R u120 Z2886 120)⟩,⟨⟨Z615,Z4067,Z615,Z615⟩,Z1336,(R u120 Z2047 120),(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3611,(R u65 Z118 65),(R u65 Z118 65)⟩,Z806,(R Z1577 u63 63),Z2375⟩,⟨⟨(R Z377 u136 136),Z3896,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1018,Z1763,Z2663⟩,⟨⟨Z519,Z3995,Z519,Z519⟩,(R u85 Z1159 85),(R u101 Z1894 101),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z657,Z4087,Z657,Z657⟩,Z1437,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3321⟩⟩,⟨⟨⟨Z163,Z3665,Z163,Z163⟩,Z898,(R u64 Z1621 64),Z2439⟩,⟨⟨Z455,(R Z3924 u91 91),Z455,Z455⟩,(R u21 Z1046 21),Z1800,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z543,Z4026,Z543,Z543⟩,Z1216,(R u101 Z1933 101),(R u121 Z2945 121)⟩,⟨⟨(R Z693 u142 142),(R Z4115 u112 112),(R Z693 u142 142),(R Z693 u142 142)⟩,(R u85 Z1481 85),(R Z2217 u111 111),Z3390⟩⟩⟩,⟨⟨⟨⟨Z35,Z3496,Z35,Z35⟩,⟨(R Z749 u143 143),Z4146,(R Z749 u143 143),(R Z749 u143 143)⟩,Z1526,(R u37 Z2296 37)⟩,⟨⟨Z262,Z3757,Z262,Z262⟩,(R Z933 u81 81),(R u101 (R u65 Z1692 65) 101),Z2586⟩,⟨⟨Z484,Z3949,Z484,Z484⟩,(R u21 Z1083 21),Z1848,Z2806⟩,⟨⟨Z596,(R Z4052 u91 91),Z596,Z596⟩,(R u121 Z1271 121),(R u101 Z1987 101),Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3551,(R u65 Z70 65),(R u65 Z70 65)⟩,Z789,Z1546,Z2345⟩,⟨⟨Z332,Z3823,Z332,Z332⟩,(R (R Z984 u81 81) u91 91),Z1737,Z2644⟩,⟨⟨Z505,Z3970,Z505,Z505⟩,(R u21 Z1131 21),(R u37 Z1875 37),(R u120 Z2892 120)⟩,⟨⟨Z619,Z4071,Z619,Z619⟩,Z1340,(R Z2059 u112 112),(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,Z815,Z1587,(R Z2379 u112 112)⟩,⟨⟨Z403,Z3903,Z403,Z403⟩,Z1027,Z1773,Z2677⟩,⟨⟨Z524,Z4003,Z524,Z524⟩,(R u85 Z1170 85),(R u101 Z1901 101),(R u121 Z2933 121)⟩,⟨⟨(R Z668 u69 69),Z4092,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1445 u91 91) u124 124),Z2164,Z3325⟩⟩,⟨⟨⟨Z175,Z3689,Z175,Z175⟩,Z904,Z1635,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z463,Z3929,Z463,Z463⟩,(R u21 Z1052 21),Z1810,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z556,Z4032,Z556,Z556⟩,(R u120 Z1221 120),(R u101 Z1937 101),(R u121 Z2980 121)⟩,⟨⟨Z718,Z4119,Z718,Z718⟩,Z1496,(R Z2221 u111 111),Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z723,Z4127,Z723,Z723⟩,Z1507,Z2264⟩,⟨⟨Z182,Z3742,Z182,Z182⟩,Z922,Z1649,(R Z2537 u81 81)⟩,⟨⟨Z471,Z3934,Z471,Z471⟩,(R u85 Z1064 85),Z1817,(R Z2777 u56 56)⟩,⟨⟨(R Z564 u91 91),Z4038,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u120 Z1226 120),Z1957,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z776 u111 111),Z4159,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1533,(R u101 Z2320 101)⟩,⟨⟨Z286,Z3774,Z286,Z286⟩,Z944,Z1723,Z2592⟩,⟨⟨Z492,Z3954,Z492,Z492⟩,(R u85 Z1104 85),Z1858,(R u120 Z2839 120)⟩,⟨⟨Z604,(R Z4057 u91 91),Z604,Z604⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2016,Z3178⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,(R u1 Z92 1),(R u1 Z92 1)⟩,Z795,Z1554,Z2354⟩,⟨⟨(R Z350 u69 69),Z3867,(R Z350 u69 69),(R Z350 u69 69)⟩,Z995,Z1753,Z2650⟩,⟨⟨Z511,Z3975,Z511,Z511⟩,(R u21 Z1142 21),(R u37 Z1882 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4079,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2106 121),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨Z151,Z3642,Z151,Z151⟩,(R u21 (R u1 Z842 1) 21),(R Z1600 u91 91),Z2389⟩,⟨⟨(R u1 Z414 1),Z3911,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1036,Z1787,(R u120 Z2686 120)⟩,⟨⟨Z531,Z4019,Z531,Z531⟩,Z1188,(R u37 Z1908 37),(R u121 Z2938 121)⟩,⟨⟨Z681,Z4104,Z681,Z681⟩,(R u21 Z1461 21),Z2169,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3470,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z734,(R Z4134 u112 112),Z734,Z734⟩,Z1514,(R (R Z2275 u112 112) u124 124)⟩,⟨⟨Z186,Z3747,Z186,Z186⟩,Z926,(R Z1656 u128 128),Z2560⟩,⟨⟨Z475,Z3941,Z475,Z475⟩,Z1076,Z1831,(R u120 Z2793 120)⟩,⟨⟨Z570,Z4042,Z570,Z570⟩,(R u57 Z1239 57),(R u37 Z1961 37),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3522,(R Z61 u130 130),(R Z61 u130 130)⟩,Z780,Z1539,Z2333⟩,⟨⟨(R Z296 u69 69),Z3814,(R Z296 u69 69),(R Z296 u69 69)⟩,Z956,Z1728,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z498,Z3961,Z498,Z498⟩,(R u85 Z1109 85),Z1866,(R u127 Z2849 127)⟩,⟨⟨Z612,(R Z4063 u91 91),Z612,Z612⟩,Z1328,(R Z2034 u56 56),(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3608,(R u65 Z115 65),(R u65 Z115 65)⟩,Z801,Z1565,Z2372⟩,⟨⟨Z370,Z3872,Z370,Z370⟩,(R (R Z1014 u28 28) u148 148),Z1758,Z2657⟩,⟨⟨Z516,Z3983,Z516,Z516⟩,(R Z1154 u151 151),(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨⟨Z648,Z4084,Z648,Z648⟩,Z1431,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3317⟩⟩,⟨⟨⟨Z159,Z3651,Z159,Z159⟩,Z894,(R u64 Z1615 64),(R Z2406 u63 63)⟩,⟨⟨(R u65 Z434 65),Z3920,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1040,Z1797,Z2700⟩,⟨⟨Z538,Z4023,Z538,Z538⟩,(R Z1206 u56 56),(R u37 Z1912 37),(R u121 Z2942 121)⟩,⟨⟨Z688,Z4109,Z688,Z688⟩,(R Z1470 u157 157),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z745 u143 143),Z4141,(R Z745 u143 143),(R Z745 u143 143)⟩,Z1520,(R u37 Z2285 37)⟩,⟨⟨Z191,Z3753,Z191,Z191⟩,(R Z930 u81 81),(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z479,Z3946,Z479,Z479⟩,(R u21 Z1080 21),(R (R Z1844 u44 44) u164 164),Z2798⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4048,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R u57 Z1251 57),(R u37 Z1972 37),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,(R u65 Z67 65),(R u65 Z67 65)⟩,Z784,Z1543,Z2341⟩,⟨⟨(R Z323 u5 5),Z3820,(R Z323 u5 5),(R Z323 u5 5)⟩,Z972,Z1732,Z2626⟩,⟨⟨Z502,Z3966,Z502,Z502⟩,Z1128,Z1870,(R u120 Z2888 120)⟩,⟨⟨Z616,Z4068,Z616,Z616⟩,Z1337,(R u120 Z2049 120),Z3209⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3612,(R u65 Z127 65),(R u65 Z127 65)⟩,Z808,(R Z1579 u63 63),(R Z2376 u112 112)⟩,⟨⟨(R Z379 u136 136),Z3897,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1019,Z1765,(R u60 Z2667 60)⟩,⟨⟨Z520,Z3997,Z520,Z520⟩,(R u85 Z1166 85),(R u101 Z1895 101),(R u121 Z2930 121)⟩,⟨⟨Z660,Z4088,Z660,Z660⟩,(R (R Z1442 u91 91) u124 124),Z2144,Z3322⟩⟩,⟨⟨⟨Z164,Z3666,Z164,Z164⟩,Z899,(R u64 Z1626 64),(R u64 Z2443 64)⟩,⟨⟨Z459,Z3925,Z459,Z459⟩,(R u21 Z1048 21),Z1801,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z545,Z4027,Z545,Z545⟩,(R u120 Z1217 120),(R u101 Z1934 101),(R u121 Z2977 121)⟩,⟨⟨(R Z695 u142 142),Z4116,(R Z695 u142 142),(R Z695 u142 142)⟩,(R u85 Z1484 85),(R Z2218 u111 111),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z771,Z4148,Z771,Z771⟩,Z1527,(R (R Z2299 u41 41) u173 173)⟩,⟨⟨(R Z270 u5 5),Z3765,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z934 u81 81),(R u101 (R u65 Z1698 65) 101),Z2588⟩,⟨⟨Z486,Z3950,Z486,Z486⟩,(R u21 Z1084 21),Z1849,(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z597,(R Z4053 u91 91),Z597,Z597⟩,Z1288,(R u101 Z1996 101),(R u64 Z3161 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3559,(R u65 Z71 65),(R u65 Z71 65)⟩,Z790,Z1547,Z2346⟩,⟨⟨Z333,Z3824,Z333,Z333⟩,(R (R Z988 u81 81) u91 91),Z1749,Z2645⟩,⟨⟨Z506,Z3971,Z506,Z506⟩,(R u21 Z1132 21),(R u37 Z1876 37),(R u120 Z2895 120)⟩,⟨⟨Z621,Z4072,Z621,Z621⟩,Z1352,(R u121 Z2093 121),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z139,Z3635,Z139,Z139⟩,Z817,(R u127 Z1588 127),(R Z2381 u112 112)⟩,⟨⟨Z404,Z3906,Z404,Z404⟩,Z1029,Z1774,(R u120 Z2679 120)⟩,⟨⟨Z525,Z4006,Z525,Z525⟩,(R u85 Z1171 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2934 121)⟩,⟨⟨(R Z669 u69 69),Z4094,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1447,Z2165,Z3326⟩⟩,⟨⟨⟨Z176,Z3690,Z176,Z176⟩,Z906,Z1638,Z2488⟩,⟨⟨Z465,Z3930,Z465,Z465⟩,(R u21 Z1057 21),Z1811,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z559 u91 91),(R Z4034 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,Z1222,(R u101 Z1938 101),(R u121 Z2981 121)⟩,⟨⟨Z719,Z4122,Z719,Z719⟩,Z1500,(R Z2222 u111 111),Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3446,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z724,Z4128,Z724,Z724⟩,Z1510,(R (R Z2270 u112 112) u124 124)⟩,⟨⟨Z183,Z3743,Z183,Z183⟩,Z923,Z1653,Z2541⟩,⟨⟨Z472,Z3935,Z472,Z472⟩,(R u85 Z1066 85),Z1818,(R u120 Z2790 120)⟩,⟨⟨Z565,Z4039,Z565,Z565⟩,(R u120 Z1227 120),Z1958,Z3105⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R u1 Z43 1),(R u1 Z43 1)⟩,Z777,Z1536,(R Z2325 u111 111)⟩,⟨⟨Z287,Z3810,Z287,Z287⟩,Z945,Z1724,Z2593⟩,⟨⟨Z495,Z3955,Z495,Z495⟩,(R u85 Z1106 85),Z1859,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z609,(R Z4058 u91 91),Z609,Z609⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2022,(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3603,(R u1 Z102 1),(R u1 Z102 1)⟩,Z796,Z1556,Z2361⟩,⟨⟨(R Z352 u69 69),Z3868,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1001,Z1754,Z2651⟩,⟨⟨Z512,Z3976,Z512,Z512⟩,(R u21 Z1143 21),(R u37 Z1885 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z644 u5 5),Z4080,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2109 121),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨Z155,Z3644,Z155,Z155⟩,(R u21 (R u1 Z847 1) 21),Z1606,Z2391⟩,⟨⟨(R u1 Z417 1),Z3916,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1037,Z1788,Z2689⟩,⟨⟨Z532,Z4020,Z532,Z532⟩,Z1193,(R u37 Z1909 37),(R u121 Z2939 121)⟩,⟨⟨Z683,(R Z4105 u112 112),Z683,Z683⟩,(R u21 Z1462 21),Z2170,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z742,(R Z4135 u112 112),Z742,Z742⟩,Z1517,Z2276⟩,⟨⟨Z187,Z3749,Z187,Z187⟩,Z927,(R Z1657 u128 128),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z476,Z3943,Z476,Z476⟩,(R u21 Z1077 21),(R (R Z1839 u44 44) u164 164),(R u120 Z2794 120)⟩,⟨⟨Z576,Z4043,Z576,Z576⟩,(R u57 Z1242 57),(R u37 Z1969 37),(R Z3129 u63 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R u65 Z63 65),(R u65 Z63 65)⟩,Z781,Z1540,Z2335⟩,⟨⟨(R Z298 u69 69),Z3816,(R Z298 u69 69),(R Z298 u69 69)⟩,Z962,Z1729,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z499,Z3963,Z499,Z499⟩,(R u85 Z1110 85),Z1867,(R u127 Z2850 127)⟩,⟨⟨Z613,Z4065,Z613,Z613⟩,Z1331,(R Z2035 u56 56),(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3609,(R u65 Z116 65),(R u65 Z116 65)⟩,Z802,Z1570,Z2373⟩,⟨⟨(R Z375 u136 136),Z3888,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R Z1015 u28 28) u148 148),Z1760,(R u60 Z2661 60)⟩,⟨⟨Z517,(R Z3985 u91 91),Z517,Z517⟩,(R u85 Z1156 85),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨Z651,(R Z4085 u112 112),Z651,Z651⟩,Z1432,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3318⟩⟩,⟨⟨⟨Z160,Z3661,Z160,Z160⟩,Z896,(R u64 Z1616 64),(R Z2408 u63 63)⟩,⟨⟨(R u65 Z440 65),Z3922,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1041,Z1798,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z539,Z4024,Z539,Z539⟩,Z1213,(R u37 Z1913 37),(R u121 Z2943 121)⟩,⟨⟨Z689,Z4112,Z689,Z689⟩,(R u85 Z1475 85),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3493,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z746 u143 143),Z4142,(R Z746 u143 143),(R Z746 u143 143)⟩,Z1521,(R u37 Z2290 37)⟩,⟨⟨Z247,Z3754,Z247,Z247⟩,(R Z931 u81 81),(R u37 (R u1 Z1672 1) 37),Z2577⟩,⟨⟨Z480,Z3947,Z480,Z480⟩,(R u21 Z1081 21),Z1845,Z2799⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z4050 u91 91),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1256,(R u37 Z1973 37),(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R u65 Z68 65),(R u65 Z68 65)⟩,Z786,Z1544,Z2342⟩,⟨⟨(R Z326 u5 5),Z3821,(R Z326 u5 5),(R Z326 u5 5)⟩,Z981,Z1734,Z2641⟩,⟨⟨Z503,Z3968,Z503,Z503⟩,Z1129,(R u37 Z1873 37),(R u120 Z2889 120)⟩,⟨⟨Z617,Z4069,Z617,Z617⟩,Z1338,(R u120 Z2053 120),(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,Z809,Z1582,(R Z2377 u112 112)⟩,⟨⟨Z400,Z3901,Z400,Z400⟩,Z1020,Z1770,(R u120 Z2674 120)⟩,⟨⟨Z521,(R Z3999 u112 112),Z521,Z521⟩,(R u85 Z1168 85),(R u101 Z1896 101),(R u121 Z2931 121)⟩,⟨⟨Z663,Z4090,Z663,Z663⟩,(R (R Z1443 u91 91) u124 124),Z2154,Z3323⟩⟩,⟨⟨⟨Z173,Z3668,Z173,Z173⟩,Z901,(R (R Z1627 u28 28) u160 160),(R u64 Z2445 64)⟩,⟨⟨Z460,Z3927,Z460,Z460⟩,(R u21 Z1049 21),Z1808,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z547,Z4028,Z547,Z547⟩,(R u120 Z1218 120),(R u101 Z1935 101),(R u121 Z2978 121)⟩,⟨⟨Z710,Z4117,Z710,Z710⟩,(R u85 Z1487 85),(R Z2219 u111 111),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z772 u111 111),Z4149,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1529,(R u101 Z2307 101)⟩,⟨⟨(R Z271 u5 5),Z3767,(R Z271 u5 5),(R Z271 u5 5)⟩,Z936,(R u101 (R u65 Z1703 65) 101),Z2589⟩,⟨⟨Z488,Z3951,Z488,Z488⟩,(R u21 Z1085 21),Z1853,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z598,(R Z4054 u91 91),Z598,Z598⟩,Z1296,(R u101 Z1997 101),(R u64 Z3162 64)⟩⟩,⟨⟨⟨Z87,Z3560,Z87,Z87⟩,Z791,Z1550,Z2347⟩,⟨⟨Z334,Z3825,Z334,Z334⟩,Z989,Z1750,Z2646⟩,⟨⟨Z507,(R Z3972 u112 112),Z507,Z507⟩,(R u21 Z1133 21),(R u37 Z1878 37),(R u120 Z2898 120)⟩,⟨⟨Z622,Z4073,Z622,Z622⟩,Z1353,(R u121 Z2096 121),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,Z820,(R u127 Z1589 127),Z2383⟩,⟨⟨Z405,Z3907,Z405,Z405⟩,Z1030,Z1775,(R u120 Z2680 120)⟩,⟨⟨Z528,Z4013,Z528,Z528⟩,Z1180,Z1905,(R u121 Z2935 121)⟩,⟨⟨(R Z670 u69 69),Z4099,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1449 21),Z2166,Z3327⟩⟩,⟨⟨⟨Z177,Z3691,Z177,Z177⟩,Z908,Z1640,(R u57 Z2490 57)⟩,⟨⟨Z466,(R Z3931 u112 112),Z466,Z466⟩,(R u21 (R Z1059 u5 5) 21),Z1812,Z2753⟩,⟨⟨(R Z561 u91 91),Z4035,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u120 Z1223 120),(R u101 Z1939 101),(R u121 Z2982 121)⟩,⟨⟨Z720,(R Z4124 u112 112),Z720,Z720⟩,Z1501,Z2251,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3449,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z730,Z4131,Z730,Z730⟩,Z1511,(R (R Z2272 u112 112) u124 124)⟩,⟨⟨Z184,Z3745,Z184,Z184⟩,Z924,(R Z1654 u128 128),Z2547⟩,⟨⟨Z473,Z3938,Z473,Z473⟩,(R u85 Z1068 85),Z1819,(R u120 Z2791 120)⟩,⟨⟨Z566,Z4040,Z566,Z566⟩,(R u120 Z1228 120),(R u37 Z1959 37),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,(R u1 Z44 1),(R u1 Z44 1)⟩,Z778,Z1537,Z2329⟩,⟨⟨Z289,Z3811,Z289,Z289⟩,Z946,Z1726,Z2594⟩,⟨⟨Z496,Z3956,Z496,Z496⟩,(R u85 Z1107 85),Z1862,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z610,(R Z4059 u91 91),Z610,Z610⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2029,Z3201⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3604,(R u1 Z103 1),(R u1 Z103 1)⟩,Z798,Z1558,Z2362⟩,⟨⟨Z353,Z3870,Z353,Z353⟩,(R (R Z1011 u28 28) u148 148),Z1755,(R u60 Z2655 60)⟩,⟨⟨Z513,Z3979,Z513,Z513⟩,(R u21 Z1144 21),(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z645,Z4081,Z645,Z645⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2117,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨Z157,Z3645,Z157,Z157⟩,(R u21 (R u1 Z849 1) 21),(R u64 Z1610 64),Z2395⟩,⟨⟨(R u1 Z420 1),Z3918,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1038,Z1791,(R u120 Z2692 120)⟩,⟨⟨Z533,Z4021,Z533,Z533⟩,Z1194,(R u37 Z1910 37),(R u121 Z2940 121)⟩,⟨⟨Z684,Z4106,Z684,Z684⟩,(R u21 Z1464 21),Z2188,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z743,(R Z4136 u112 112),Z743,Z743⟩,Z1518,(R u37 Z2278 37)⟩,⟨⟨Z188,Z3750,Z188,Z188⟩,Z928,(R Z1658 u128 128),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z477,Z3944,Z477,Z477⟩,(R u21 Z1078 21),(R (R Z1842 u44 44) u164 164),(R u120 Z2795 120)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4044,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u57 Z1245 57),(R u37 Z1970 37),(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,(R u65 Z64 65),(R u65 Z64 65)⟩,Z782,Z1541,Z2336⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,Z968,Z1730,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z500,Z3964,Z500,Z500⟩,(R u85 Z1111 85),Z1868,(R u127 Z2852 127)⟩,⟨⟨Z614,Z4066,Z614,Z614⟩,Z1335,(R u120 Z2043 120),(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3610,(R u65 Z117 65),(R u65 Z117 65)⟩,Z804,(R Z1575 u63 63),Z2374⟩,⟨⟨(R Z376 u136 136),Z3892,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1016,Z1761,(R u60 Z2662 60)⟩,⟨⟨Z518,Z3987,Z518,Z518⟩,(R u85 Z1157 85),(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨⟨Z654,(R Z4086 u112 112),Z654,Z654⟩,Z1434,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3319⟩⟩,⟨⟨⟨Z161,Z3663,Z161,Z161⟩,Z897,Z1620,(R u64 Z2438 64)⟩,⟨⟨(R u65 Z450 65),Z3923,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1044 21),Z1799,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z542,(R Z4025 u112 112),Z542,Z542⟩,(R u120 Z1215 120),(R u101 Z1932 101),(R u121 Z2944 121)⟩,⟨⟨Z690,Z4114,Z690,Z690⟩,(R u85 Z1478 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3495,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z748 u143 143),Z4143,(R Z748 u143 143),(R Z748 u143 143)⟩,Z1524,(R u37 Z2291 37)⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,(R Z932 u81 81),(R u37 (R u1 Z1678 1) 37),Z2583⟩,⟨⟨Z481,Z3948,Z481,Z481⟩,(R u21 Z1082 21),Z1847,Z2804⟩,⟨⟨Z592,(R Z4051 u91 91),Z592,Z592⟩,(R u121 Z1268 121),(R u101 Z1985 101),(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3548,(R u65 Z69 65),(R u65 Z69 65)⟩,Z788,Z1545,Z2344⟩,⟨⟨Z331,Z3822,Z331,Z331⟩,(R (R Z983 u81 81) u91 91),Z1735,Z2642⟩,⟨⟨Z504,Z3969,Z504,Z504⟩,(R u21 Z1130 21),(R u37 Z1874 37),(R u120 Z2891 120)⟩,⟨⟨Z618,(R Z4070 u112 112),Z618,Z618⟩,Z1339,(R u120 Z2056 120),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,Z811,(R u127 Z1583 127),(R Z2378 u112 112)⟩,⟨⟨Z402,(R Z3902 u91 91),Z402,Z402⟩,Z1023,Z1771,Z2676⟩,⟨⟨Z522,Z4001,Z522,Z522⟩,(R u85 Z1169 85),(R u101 Z1898 101),(R u121 Z2932 121)⟩,⟨⟨(R Z666 u69 69),Z4091,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1444 u91 91) u124 124),Z2161,Z3324⟩⟩,⟨⟨⟨Z174,Z3670,Z174,Z174⟩,Z903,Z1634,(R u64 Z2451 64)⟩,⟨⟨Z462,Z3928,Z462,Z462⟩,(R u21 Z1050 21),Z1809,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z551,Z4029,Z551,Z551⟩,Z1219,(R u101 Z1936 101),(R u121 Z2979 121)⟩,⟨⟨Z716,Z4118,Z716,Z716⟩,(R u85 Z1493 85),Z2220,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3501,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z773 u111 111),Z4152,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1530,(R u101 Z2310 101)⟩,⟨⟨(R Z272 u5 5),Z3769,(R Z272 u5 5),(R Z272 u5 5)⟩,Z941,(R u101 (R u65 Z1704 65) 101),Z2590⟩,⟨⟨Z489,(R Z3952 u112 112),Z489,Z489⟩,(R u21 Z1086 21),Z1855,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z602,(R Z4055 u91 91),Z602,Z602⟩,Z1305,(R u101 Z2000 101),Z3168⟩⟩,⟨⟨⟨Z88,Z3598,Z88,Z88⟩,Z792,Z1551,Z2348⟩,⟨⟨Z343,Z3854,Z343,Z343⟩,Z990,Z1751,Z2647⟩,⟨⟨Z508,Z3973,Z508,Z508⟩,(R u21 Z1140 21),(R u37 Z1879 37),(R u120 Z2901 120)⟩,⟨⟨(R Z640 u5 5),Z4074,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1355,(R u121 Z2100 121),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z147,Z3639,Z147,Z147⟩,(R Z825 u112 112),(R u127 Z1595 127),Z2386⟩,⟨⟨Z406,(R Z3909 u112 112),Z406,Z406⟩,Z1031,Z1782,Z2683⟩,⟨⟨Z529,Z4017,Z529,Z529⟩,Z1182,(R u37 Z1906 37),(R u121 Z2936 121)⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,(R u21 Z1452 21),Z2167,Z3328⟩⟩,⟨⟨⟨Z180,Z3694,Z180,Z180⟩,Z920,Z1644,Z2511⟩,⟨⟨Z469,Z3932,Z469,Z469⟩,(R u85 Z1060 85),Z1813,Z2771⟩,⟨⟨(R Z562 u91 91),Z4036,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u120 Z1224 120),(R u101 Z1940 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z721,Z4125,Z721,Z721⟩,Z1503,Z2253,Z3428⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
