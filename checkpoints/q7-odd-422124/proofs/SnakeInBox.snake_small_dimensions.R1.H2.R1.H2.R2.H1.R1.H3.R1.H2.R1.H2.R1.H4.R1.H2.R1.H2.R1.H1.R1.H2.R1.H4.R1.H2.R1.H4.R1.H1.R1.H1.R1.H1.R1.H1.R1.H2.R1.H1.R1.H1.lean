import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2735402 : Store4 := (node (node (node (node (node (lf 57349) (lf 104465954168998) (lf 68726792429613) (lf 2081016)) (node (lf 7674638256168252850312) (lf 11953940561512599404548) (lf 3514795) (lf 7674638256168252850312)) (node (lf 87421711769747) (lf 8781650092566125265038) (lf 3162443) (lf 87421711769747)) (node (lf 55528894275589) (lf 53332690034775) (lf 14228324376) (lf 55528894275589))) (node (node (lf 2483200005) (lf 68723839311917) (lf 1007715) (lf 2483200005)) (node (lf 117108525703317) (lf 127008023060679) (lf 3211553) (lf 117108525703317)) (node (lf 52231030431771) (lf 123709085556881) (lf 3440993) (lf 52231030431771)) (node (lf 10994736881380318609442) (lf 140202699579551) (lf 2031651) (lf 10994736881380318609442))) (node (node (lf 13355835527) (lf 106115691372719) (lf 68726792364093) (lf 13355835527)) (node (lf 47832447049751) (lf 1044945627757707400) (lf 3375413) (lf 47832447049751)) (node (lf 35736342732825) (lf 14899929238) (lf 3211631) (lf 35736342732825)) (node (lf 11879702695) (lf 1153045214564941984) (lf 1736899) (lf 11879702695))) (node (node (lf 110510650499205) (lf 141300197695665) (lf 141304358969569) (lf 110510650499205)) (node (lf 118209782145159) (lf 7315628109) (lf 3440961) (lf 118209782145159)) (node (lf 88521223381137) (lf 68725718605853) (lf 3219847) (lf 88521223381137)) (node (lf 3691421747) (lf 131407277777063) (lf 2031828) (lf 3691421747)))) (node (node (node (lf 1335429) (lf 136901614297269) (lf 7449927727) (lf 1335429)) (node (lf 10134659219) (lf 918844288368394372) (lf 3522833) (lf 10134659219)) (node (lf 120409073885339) (lf 6510223439) (lf 3293515) (lf 120409073885339)) (node (lf 6912663591) (lf 53332689936415) (lf 86871887822876) (lf 6912663591))) (node (node (lf 10000343173) (lf 106115557187741) (lf 811059) (lf 10000343173)) (node (lf 1237015) (lf 127008023044231) (lf 3375401) (lf 1237015)) (node (lf 7010483411371519295630) (lf 6107619411) (lf 3539297) (lf 7010483411371519295630)) (node (lf 3288703013) (lf 53332690051153) (lf 16644472884) (lf 3288703013))) (node (node (lf 1122313) (lf 140200686117023) (lf 14020088513050138345532) (lf 1122313)) (node (lf 118207768879251) (lf 745551) (lf 3506485) (lf 118207768879251)) (node (lf 53328528744465) (lf 53332287348761) (lf 3408241) (lf 53328528744465)) (node (lf 16040452239) (lf 106993846205060452603936802) (lf 14228717640) (lf 16040452239))) (node (node (lf 95118293082253) (lf 9445602264933327044768) (lf 141303956119745) (lf 95118293082253)) (node (lf 10330320810210796666888) (lf 15906480269) (lf 3547567) (lf 10330320810210796666888)) (node (lf 123705863938193) (lf 123709890978005) (lf 3441021) (lf 123705863938193)) (node (lf 3691405331) (lf 16644907238) (lf 126458199326806) (lf 3691405331)))) (node (node (node (lf 1335443) (lf 136902151184537) (lf 1076488969238724782) (lf 1335443)) (node (lf 29138736029715) (lf 56630151028807) (lf 3408153) (lf 29138736029715)) (node (lf 85837127663781805736280084) (lf 53331750363153) (lf 3473751) (lf 85837127663781805736280084)) (node (lf 819750800901554310) (lf 123710025162959) (lf 17046929436) (lf 819750800901554310))) (node (node (lf 2617434119) (lf 35738356211759) (lf 2040021) (lf 2617434119)) (node (lf 30238650343447) (lf 48933166964805) (lf 3506473) (lf 30238650343447)) (node (lf 1318945) (lf 52232641372183) (lf 3391845) (lf 1318945)) (node (lf 15906218125) (lf 53332555800609) (lf 16644489270) (lf 15906218125))) (node (node (lf 40133852209157) (lf 140200551833759) (lf 140754603065566) (lf 40133852209157)) (node (lf 118207768879239) (lf 1679555) (lf 3473719) (lf 118207768879239)) (node (lf 88521357631641) (lf 6241869907) (lf 3506545) (lf 88521357631641)) (node (lf 4362477613) (lf 1603336999258325028) (lf 16644636744) (lf 4362477613))) (node (node (lf 96217938911367) (lf 680003) (lf 3195139) (lf 96217938911367)) (node (lf 10330573015638421438472) (lf 7449731143) (lf 3227975) (lf 10330573015638421438472)) (node (lf 7084274890716363292816) (lf 123709890928845) (lf 3383707) (lf 7084274890716363292816)) (node (lf 1387141674136125460) (lf 876643) (lf 876644) (lf 1387141674136125460)))) (node (node (node (lf 872488965) (lf 104466222637210) (lf 202317522370608) (lf 872488965)) (node (lf 86321931657363) (lf 56630687883271) (lf 3522841) (lf 86321931657363)) (node (lf 8117414157133615939732) (lf 114912858284177) (lf 3244381) (lf 8117414157133615939732)) (node (lf 162730271342600) (lf 140202833862815) (lf 1597603) (lf 162730271342600))) (node (node (lf 11208302727) (lf 11732417495893935505438) (lf 140754200363192) (lf 11208302727)) (node (lf 47832447000599) (lf 12101460473106039078920) (lf 3244331) (lf 47832447000599)) (node (lf 35736342749209) (lf 12617996333166656798742) (lf 3539301) (lf 35736342749209)) (node (lf 4228243495) (lf 12986944728738332016672) (lf 138551351017536) (lf 4228243495))) (node (node (lf 4899151881) (lf 1441187618913386528) (lf 140203706269886) (lf 4899151881)) (node (lf 118209782145171) (lf 5436448837) (lf 3277119) (lf 118209782145171)) (node (lf 106113677910169) (lf 14967070875) (lf 3506547) (lf 106113677910169)) (node (lf 4362477585) (lf 1612349146651181094) (lf 1736804) (lf 4362477585))) (node (node (lf 6493974569610265067656) (lf 1613893) (lf 3293443) (lf 6493974569610265067656)) (node (lf 828750302635278472) (lf 14027448463) (lf 3424585) (lf 828750302635278472)) (node (lf 3557138469) (lf 121510330736797) (lf 14228258832) (lf 3557138469)) (node (lf 1396149973036711974) (lf 8389501029) (lf 17047535718) (lf 1396149973036711974))))) (node (node (node (node (lf 9518817198302440767492) (lf 104465954168982) (lf 130307833036972) (lf 17047715964)) (node (lf 7674638256168252833928) (lf 117111747322053) (lf 3547567) (lf 7674638256168252833928)) (node (lf 102815008792731) (lf 1712209) (lf 3195211) (lf 102815008792731)) (node (lf 3691372583) (lf 53332690034719) (lf 10201366552) (lf 3691372583))) (node (node (lf 4630683653) (lf 68723839311901) (lf 1007699) (lf 4630683653)) (node (lf 117108257235077) (lf 118210990497927) (lf 3211559) (lf 117108257235077)) (node (lf 88521357582479) (lf 123709085524113) (lf 3473761) (lf 88521357582479)) (node (lf 1532077) (lf 140202699514015) (lf 2031779) (lf 1532077))) (node (node (lf 11208417415) (lf 140200686117047) (lf 1711436586065690716) (lf 11208417415)) (node (lf 47832446984199) (lf 1044949476249747592) (lf 3391797) (lf 47832446984199)) (node (lf 53328528777241) (lf 14430027926) (lf 3285391) (lf 53328528777241)) (node (lf 16040468655) (lf 1153045214564843680) (lf 2031683) (lf 16040468655))) (node (node (lf 110511187370117) (lf 7121298999747529801888) (lf 141304358969537) (lf 110511187370117)) (node (lf 6715326495144419672198) (lf 14027432133) (lf 3473729) (lf 6715326495144419672198)) (node (lf 106113677893785) (lf 68725987057741) (lf 3375485) (lf 106113677893785)) (node (lf 3959857203) (lf 130857454854342) (lf 16913170556) (lf 3959857203)))) (node (node (node (lf 1597573) (lf 106115288719513) (lf 13503516619794991923246) (lf 1597573)) (node (lf 10403111059) (lf 954875284410613892) (lf 3358995) (lf 10403111059)) (node (lf 837756402579759250) (lf 5436448841) (lf 3342667) (lf 837756402579759250)) (node (lf 56628540203047) (lf 52232641437727) (lf 109961632350236) (lf 56628540203047))) (node (node (lf 13221601413) (lf 106115557073053) (lf 679987) (lf 13221601413)) (node (lf 30238247673875) (lf 8486430125394151096454) (lf 3408169) (lf 30238247673875)) (node (lf 8191210140627843104918) (lf 5839151123) (lf 3162467) (lf 8191210140627843104918)) (node (lf 4094042157) (lf 53332690051105) (lf 14228570166) (lf 4094042157))) (node (node (lf 1677795335) (lf 140200551866551) (lf 1711436585126035516) (lf 1677795335)) (node (lf 87421443301511) (lf 876635) (lf 3522869) (lf 87421443301511)) (node (lf 53330676293657) (lf 48934106505241) (lf 3441009) (lf 53330676293657)) (node (lf 1450033) (lf 59930162274341) (lf 123158724870216) (lf 1450033))) (node (node (lf 112710479126669) (lf 9445602263833815416992) (lf 1157564759124410560) (lf 112710479126669)) (node (lf 10330573015638421454868) (lf 1695823) (lf 3178821) (lf 10330573015638421454868)) (node (lf 123708011454621) (lf 139103322218715) (lf 3473789) (lf 123708011454621)) (node (lf 1482805) (lf 15638249672) (lf 16644751446) (lf 1482805)))) (node (node (node (lf 1597587) (lf 1116994424628740248) (lf 7449976881) (lf 1597587)) (node (lf 29139004497941) (lf 56630687899719) (lf 3424537) (lf 29139004497941)) (node (lf 85837127663781805736230924) (lf 5436416017) (lf 3490135) (lf 85837127663781805736230924)) (node (lf 1035923583015338118) (lf 140202833862871) (lf 109961766567966) (lf 1035923583015338118))) (node (node (lf 4764917767) (lf 35738356211743) (lf 2039989) (lf 4764917767)) (node (lf 47830836387863) (lf 12101460473106039095364) (lf 3522857) (lf 47830836387863)) (node (lf 18144022470681) (lf 12617996333166656897094) (lf 3424613) (lf 18144022470681)) (node (lf 3288719399) (lf 53332555735073) (lf 109964048269376) (lf 3288719399))) (node (node (lf 1677860873) (lf 140200551768223) (lf 140754603065534) (lf 1677860873)) (node (lf 118209782161559) (lf 1794255) (lf 3506487) (lf 118209782161559)) (node (lf 88521357631633) (lf 6376087579) (lf 3539313) (lf 88521357631633)) (node (lf 401453) (lf 1603340847750348836) (lf 17047289928) (lf 401453))) (node (node (lf 82209907429036952849072136) (lf 811075) (lf 3227907) (lf 82209907429036952849072136)) (node (lf 101715094462613) (lf 14027448519) (lf 3342663) (lf 101715094462613)) (node (lf 319523) (lf 123709890928797) (lf 83572547584016) (lf 319523)) (node (lf 1387137825643986964) (lf 1007723) (lf 2031716) (lf 1387137825643986964)))) (node (node (node (lf 1409359877) (lf 1548349) (lf 1657385143260282928) (lf 1409359877)) (node (lf 117108257235091) (lf 98531217785703672605851654) (lf 3277083) (lf 117108257235091)) (node (lf 8117414157133615939724) (lf 123709085573265) (lf 3318163) (lf 8117414157133615939724)) (node (lf 162730942447624) (lf 140202699612375) (lf 1736739) (lf 162730942447624))) (node (node (lf 13355786375) (lf 106115691405495) (lf 8389615707) (lf 13355786375)) (node (lf 30238650327059) (lf 114912455614661) (lf 3260715) (lf 30238650327059)) (node (lf 53328528793625) (lf 12617996332616565440534) (lf 3359079) (lf 53328528793625)) (node (lf 7449468967) (lf 12986944727638820388896) (lf 17047224384) (lf 7449468967))) (node (node (lf 84122371432583) (lf 106115691421881) (lf 141304359002361) (lf 84122371432583)) (node (lf 100615985488007) (lf 6241787981) (lf 3350935) (lf 100615985488007)) (node (lf 106113677910161) (lf 122060556427418) (lf 3252619) (lf 106113677910161)) (node (lf 106114751783057) (lf 1612345298024710182) (lf 15436775526) (lf 106114751783057))) (node (node (lf 7674566190327676371080) (lf 55530505183301) (lf 3326211) (lf 7674566190327676371080)) (node (lf 828750302635262088) (lf 14966972615) (lf 3457353) (lf 828750302635262088)) (node (lf 3557072901) (lf 139103053717661) (lf 16644177936) (lf 3557072901)) (node (lf 1396149973036711958) (lf 7315693645) (lf 2031723) (lf 1396149973036711958))))) (node (node (node (node (lf 1106053) (lf 101167352037526) (lf 1957999) (lf 1106053)) (node (lf 1543675923) (lf 117111478853765) (lf 3383707) (lf 1543675923)) (node (lf 120407194837147) (lf 53331750412361) (lf 3244363) (lf 120407194837147)) (node (lf 6912598055) (lf 53332690001999) (lf 126454038577176) (lf 6912598055))) (node (node (lf 4630814725) (lf 68723570810925) (lf 1007667) (lf 4630814725)) (node (lf 117108525670533) (lf 127007083520135) (lf 3227943) (lf 117108525670533)) (node (lf 87421577519247) (lf 1008921229322191048) (lf 3490145) (lf 87421577519247)) (node (lf 1532079) (lf 8265145767599913156766) (lf 2080931) (lf 1532079))) (node (node (lf 13355901063) (lf 106115691307167) (lf 1711436586065690684) (lf 13355901063)) (node (lf 87421443301523) (lf 1044949476249731208) (lf 3424565) (lf 87421443301523)) (node (lf 53328528777233) (lf 122060220711062) (lf 3342703) (lf 53328528777233)) (node (lf 16040452263) (lf 1153045214430625952) (lf 2031811) (lf 16040452263))) (node (node (lf 110511187435657) (lf 9445602264933595545760) (lf 141304358772929) (lf 110511187435657)) (node (lf 1253401) (lf 14832771277) (lf 3506497) (lf 1253401)) (node (lf 123705863938201) (lf 68725987057693) (lf 3391869) (lf 123705863938201)) (node (lf 3557187603) (lf 127558852591782) (lf 2080980) (lf 3557187603)))) (node (node (node (lf 1204359) (lf 136902151184567) (lf 140203773452495) (lf 1204359)) (node (lf 84672462880915) (lf 1630279) (lf 3178773) (lf 84672462880915)) (node (lf 1286173) (lf 6510223437) (lf 3359063) (lf 1286173)) (node (lf 88859811120685952352403462) (lf 123710025195735) (lf 14228357148) (lf 88859811120685952352403462))) (node (node (lf 2617319431) (lf 1564735) (lf 1666398938913718322) (lf 2617319431)) (node (lf 47830433718291) (lf 8486466157489704943750) (lf 3424553) (lf 47830433718291)) (node (lf 8191210140627843104910) (lf 14832804037) (lf 3309923) (lf 8191210140627843104910)) (node (lf 7315234853) (lf 53332689952801) (lf 117659958689846) (lf 7315234853))) (node (node (lf 40133852209159) (lf 140200551866527) (lf 1153060608667254972) (lf 40133852209159)) (node (lf 100615985504407) (lf 12175328519692063703106) (lf 3359031) (lf 100615985504407)) (node (lf 53330676293649) (lf 53332287234073) (lf 3457393) (lf 53330676293649)) (node (lf 4362477615) (lf 1603340847750594628) (lf 13422592072) (lf 4362477615))) (node (node (lf 87420906365063) (lf 565315) (lf 3162371) (lf 87420906365063)) (node (lf 10330573011789929414664) (lf 5436465223) (lf 3227973) (lf 10330573011789929414664)) (node (lf 123708011454617) (lf 123709890977949) (lf 3506557) (lf 123708011454617)) (node (lf 33538661720085) (lf 893035) (lf 16644833376) (lf 33538661720085)))) (node (node (node (lf 873787397950718084) (lf 4228358203) (lf 7315529777) (lf 873787397950718084)) (node (lf 29138736029701) (lf 47833655336967) (lf 3473689) (lf 29138736029701)) (node (lf 121508719730843) (lf 6510223377) (lf 3539287) (lf 121508719730843)) (node (lf 3288653861) (lf 123710025162911) (lf 14228373534) (lf 3288653861))) (node (node (lf 4765048839) (lf 34638576148511) (lf 2072789) (lf 4765048839)) (node (lf 30238247673863) (lf 12101460469257547055112) (lf 3162411) (lf 30238247673863)) (node (lf 53328528793629) (lf 12617996333166656897046) (lf 3457381) (lf 53328528793629)) (node (lf 4228259887) (lf 12986944728738600517712) (lf 14228652096) (lf 4228259887))) (node (node (lf 40133852274697) (lf 1441187619047702576) (lf 140754602934462) (lf 40133852274697)) (node (lf 100615985488019) (lf 1053962173398220994) (lf 3522871) (lf 100615985488019)) (node (lf 106113677910173) (lf 8255135771) (lf 3359091) (lf 106113677910173)) (node (lf 532529) (lf 1892455) (lf 14363033686) (lf 532529))) (node (node (lf 82209907429036952849055752) (lf 1614019) (lf 3252619) (lf 82209907429036952849055752)) (node (lf 720660063086346376) (lf 14966989007) (lf 3375433) (lf 720660063086346376)) (node (lf 811043) (lf 139103322218701) (lf 86871082516496) (lf 811043)) (node (lf 1387141674136010772) (lf 1941739) (lf 2080868) (lf 1387141674136010772)))) (node (node (node (lf 2483101701) (lf 68723570860085) (lf 202317522141232) (lf 2483101701)) (node (lf 117108525670547) (lf 118211393167559) (lf 3293467) (lf 117108525670547)) (node (lf 8117414157133615890572) (lf 123709085556937) (lf 3375457) (lf 8117414157133615890572)) (node (lf 162730942431240) (lf 140202699612319) (lf 1736867) (lf 162730942431240))) (node (node (lf 10134610055) (lf 106115691405471) (lf 8389615675) (lf 10134610055)) (node (lf 47832446984211) (lf 1044949476249747652) (lf 3309867) (lf 47832446984211)) (node (lf 53328528793617) (lf 14899929286) (lf 3457383) (lf 53328528793617)) (node (lf 7449600047) (lf 1153045214564942032) (lf 13422362691) (lf 7449600047))) (node (node (lf 110510650499207) (lf 141300197744829) (lf 141304359002337) (lf 110510650499207)) (node (lf 118208171532423) (lf 6241755205) (lf 3375425) (lf 118208171532423)) (node (lf 123705863954577) (lf 1810525) (lf 3449251) (lf 123705863954577)) (node (lf 106114751766673) (lf 1612349146650951718) (lf 1736811) (lf 106114751766673))) (node (node (lf 7674638247921714299016) (lf 55530236715013) (lf 3350935) (lf 7674638247921714299016)) (node (lf 10404369013426501156891) (lf 16040714439) (lf 3490121) (lf 10404369013426501156891)) (node (lf 6778429477) (lf 9298154428528259072156) (lf 100065759117336) (lf 6778429477)) (node (lf 1396146124410372118) (lf 8389501005) (lf 2031851) (lf 1396146124410372118))))) (node (node (node (node (lf 1204357) (lf 104465886920854) (lf 7449927759) (lf 1204357)) (node (lf 82814444134824463330082835) (lf 117111747289221) (lf 3490065) (lf 82814444134824463330082835)) (node (lf 120407060603027) (lf 5436465225) (lf 3260747) (lf 120407060603027)) (node (lf 3691307015) (lf 53332690001951) (lf 16644243480) (lf 3691307015))) (node (node (lf 9463472261) (lf 68723570810909) (lf 811091) (lf 9463472261)) (node (lf 6641530511650192507012) (lf 127008023109831) (lf 3326247) (lf 6641530511650192507012)) (node (lf 122606218076303) (lf 941365585509941392) (lf 3514795) (lf 122606218076303)) (node (lf 1053944579064430754) (lf 1843297) (lf 14228553780) (lf 1053944579064430754))) (node (node (lf 7305658333200028598407) (lf 140200686117039) (lf 1711436586065559612) (lf 7305658333200028598407)) (node (lf 100615582834835) (lf 876621) (lf 3473717) (lf 100615582834835)) (node (lf 35736342700049) (lf 53332287348809) (lf 3375473) (lf 35736342700049)) (node (lf 16040583343) (lf 6913040483) (lf 2080963) (lf 16040583343))) (node (node (lf 86321394720901) (lf 9445602264933595480224) (lf 141304224751809) (lf 86321394720901)) (node (lf 18143619768341) (lf 13758931085) (lf 3522881) (lf 18143619768341)) (node (lf 106113677893777) (lf 12839366271999406604316) (lf 3416479) (lf 106113677893777)) (node (lf 3959873587) (lf 136904835915977) (lf 14362116182) (lf 3959873587)))) (node (node (node (lf 1597575) (lf 136901614297241) (lf 140203773452463) (lf 1597575)) (node (lf 1220629) (lf 47834058006599) (lf 3375385) (lf 1220629)) (node (lf 33537050976269) (lf 6510223433) (lf 3408215) (lf 33537050976269)) (node (lf 127005875298439) (lf 140202833862875) (lf 16644276252) (lf 127005875298439))) (node (node (lf 4764803079) (lf 35738356244535) (lf 2072825) (lf 4764803079)) (node (lf 17044108140551) (lf 1646665) (lf 3457321) (lf 17044108140551)) (node (lf 8191210140627843072142) (lf 120960574849172) (lf 3375461) (lf 8191210140627843072142)) (node (lf 12685025453) (lf 53332555800657) (lf 12214632502) (lf 12685025453))) (node (node (lf 1677795333) (lf 140200551833775) (lf 140203773386943) (lf 1677795333)) (node (lf 100615582834823) (lf 1695949) (lf 3408183) (lf 100615582834823)) (node (lf 87046201075363972919820304) (lf 6376104027) (lf 3482023) (lf 87046201075363972919820304)) (node (lf 401455) (lf 1603340847750594596) (lf 13422649416) (lf 401455))) (node (node (lf 113810124972175) (lf 581699) (lf 3187075) (lf 113810124972175)) (node (lf 10330573015638421454856) (lf 7449747535) (lf 3342661) (lf 10330573015638421454856)) (node (lf 123708011454609) (lf 121510733455517) (lf 3539325) (lf 123708011454609)) (node (lf 1387141674136125476) (lf 909419) (lf 15435874404) (lf 1387141674136125476)))) (node (node (node (lf 1089541) (lf 8254873627) (lf 202317522370640) (lf 1089541)) (node (lf 10182728842672787832836) (lf 56630687948871) (lf 3490073) (lf 10182728842672787832836)) (node (lf 6936696433977169445004) (lf 123709085573321) (lf 3178845) (lf 6936696433977169445004)) (node (lf 162730942447652) (lf 140202833862863) (lf 16644292638) (lf 162730942447652))) (node (node (lf 10134560903) (lf 34638307647519) (lf 1745077) (lf 10134560903)) (node (lf 47830433718279) (lf 12101460473106039095304) (lf 3195179) (lf 47830433718279)) (node (lf 18144022437905) (lf 12617969311018801217558) (lf 3506533) (lf 18144022437905)) (node (lf 7449485359) (lf 12986944728738600517664) (lf 16644571200) (lf 7449485359))) (node (node (lf 4899086345) (lf 1441187619047702560) (lf 1153061708313116862) (lf 4899086345)) (node (lf 118208171532435) (lf 1679437) (lf 3211583) (lf 118208171532435)) (node (lf 88521357598865) (lf 14832853147) (lf 3391859) (lf 88521357598865)) (node (lf 401425) (lf 1612349146651181126) (lf 15034122336) (lf 401425))) (node (node (lf 97316511015053) (lf 1630403) (lf 3260675) (lf 97316511015053)) (node (lf 828750302635278484) (lf 16040730831) (lf 3408201) (lf 828750302635278484)) (node (lf 1368227) (lf 123709890863261) (lf 109960827043856) (lf 1368227)) (node (lf 1499191) (lf 1958123) (lf 16644882534) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 68723839311925) (lf 202317387923504) (lf 4630585349)) (node (lf 86321931657349) (lf 127007486189767) (lf 3490077) (lf 86321931657349)) (node (lf 1302559) (lf 114912724066449) (lf 3408225) (lf 1302559)) (node (lf 483375) (lf 140202699579599) (lf 1925283) (lf 483375))) (node (node (lf 11208351879) (lf 140200686117051) (lf 68727732019261) (lf 11208351879)) (node (lf 30238650327047) (lf 936859236700815496) (lf 3326251) (lf 30238650327047)) (node (lf 53330676293663) (lf 122060220711062) (lf 3539303) (lf 53330676293663)) (node (lf 7449468943) (lf 1013431976714698912) (lf 1736771) (lf 7449468943))) (node (node (lf 84122371432581) (lf 141300197728441) (lf 141304359002305) (lf 84122371432581)) (node (lf 118209782210711) (lf 7315497029) (lf 3408193) (lf 118209782210711)) (node (lf 123708011454623) (lf 68725987057755) (lf 3187075) (lf 123708011454623)) (node (lf 97318457409680) (lf 131407277777095) (lf 1925332) (lf 97318457409680))) (node (node (lf 7674638256168252850316) (lf 11953832472922519257092) (lf 3482023) (lf 7674638256168252850316)) (node (lf 10404369013426501148690) (lf 16040714383) (lf 3539273) (lf 10404369013426501148690)) (node (lf 55528894341157) (lf 1826911) (lf 109961363914776) (lf 55528894341157)) (node (lf 855785096552431766) (lf 8389500973) (lf 16913465468) (lf 855785096552431766))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181614983470665 0x124e249855d0a41 0x8fe11f8247034d 0x14c2303c4650789) (w 0x18262a485318ace 0x123c242850d0671 0xd24306c0ef0c17 0xd2419c460f870e)) (q (w 0xe7c19e4611870e 0x18562b8850c8c27 0x186619c861789ea 0x134c1ed842903f9) (w 0x144c23f84810a7a 0xa4c0c483390a22 0x186e2b884cc88ff 0x78407581fb091e))) (q (q (w 0x187e2b385648c3b 0x10ac19a46218a3e 0x3040f081fa8c47 0xe4414e833e8c4b) (w 0x189e30f8548867f 0x7c2314c4170886 0x2cc308462b8126 0x8f412281a68c23)) (q (w 0x165c0af85b6848b 0x159c26f462d8bda 0x118c22d85b88c5f 0x180c23385ba88b7) (w 0x15c428e445b88b6 0x12142aa842c88cf 0x16e623283c08aab 0x13122ddc15f0732)))) (q (q (q (w 0x117c2db44c58aba 0x116e22d85ff0c02 0x117e29e854f0a21 0x1432318c61b0981) (w 0x149c292446788ce 0x14961dc84e50a1b 0x3fa319c62f0985 0xd0a07fc355042e)) (q (w 0xe541a042178542 0x18d630d84dc86ab 0x7e231bc283065d 0x15c42a34639899a) (w 0x120424f463b8a76 0x127e21a85e08903 0x146c284463d885e 0x18fe0d082cd097a))) (q (q (w 0x12fa320c2a30029 0xf4225fc1a108fa 0xb8c16146438852 0x159c26142c38582) (w 0x168c2e280148c8b 0xde404e832e8b8b 0x92c0d346478506 0x190613b86408497)) (q (w 0x14bc29dc5710a75 0x12f625e81a08c93 0x44a083c10706b5 0x18d412b411386ca) (w 0x131626285688c6b 0xd94113844703e2 0x10c42e4464b8126 0x193e21885d48c9b))))) (q (q (q (q (w 0x3d2328c3790c6d 0x75412c465380ca 0x65a32bc4df0cab 0x118c2f2465983aa) (w 0x18bc2b2465b8b6a 0x130c2b384aa8acb 0x19760ec82588c5f 0x111232fc09f01f5)) (q (w 0x7bc212866187f2 0x12b42ae84e08cc7 0x19962ae84f889c3 0xee415b86678a42) (w 0x15ce02b85728cd3 0xc25c855b08e5 0x152c2ae84ac8cd7 0x19b63108446895b))) (q (q (w 0x7840f7466f8776 0x19ce21083ce8ce3 0x11ea33ac1e103f1 0x149c289447b88fa) (w 0x65a289c4d308fb 0x18841dd467782fa 0x19ee21885808cf3 0x7c4319c63304ad)) (q (w 0x19fe18783ba8cfb 0xeda340c66d076d 0x1594222468388ce 0x7f2342c21f04b2) (w 0x78419c85138a26 0x2cc30746878172 0x13f629384fc8c1f 0x3c424cc4830931)))) (q (q (q (w 0x1a2e21885e48d13 0x9ac134822b0489 0xc541dc468d82aa 0x11d423980028d1f) (w 0x11d6242863888e7 0x173231cc1030255 0x120c259469187f2 0x135624184d48967)) (q (w 0x164349c30f056d 0x46e081811a8d2b 0x682241c4830995 0x199c1dd44cb8cd6) (w 0x12e625c81a08ccf 0xf32335c4230885 0x141416646978842 0x15362a7854c8a0b))) (q (q (w 0xeec20f86998a46 0xe74082835a8d37 0x130c2b384908d3b 0x13ea34fc0f10987) (w 0x1a8624a84fb8a9e 0x1a8e18783150aed 0x11b6237846d0005 0x12ba237c1010255)) (q (w 0x1a9624a84af8a9e 0x114a353c513066d 0x4ec30746a98486 0x1aae04780ea8c1f) (w 0xcda356c4c303e5 0x94422c46af8856 0x1ace04a80f08d63 0x7f235ac17d0331)))))) (q (q (q (q (q (w 0x19d2242c485099a 0x40408c44cd8c6a 0x1ae621284468d6f 0x119c1dc46bb83e2) (w 0x1a8407746bd8672 0x1afe02c86b48d43 0x23604e81010119 0x1aea344c6890a51)) (q (w 0x178a2b6c56d0992 0x1b0621786bb8862 0x1a02319c63303dd 0x1112361c227026a) (w 0x16d2362c3ff044a 0x10c42d346c78862 0x642365c4330d93 0x18c40f8419182ee))) (q (q (w 0x1b361ca83be8c63 0x66a367c279065d 0x10a41e746d1895a 0x66a36ac1f30da7) (w 0x109c1eb46d780b2 0x9ac0ee823e8db3 0xc4c15b46db84ca 0x1b7e034811c8dbb)) (q (w 0x70c0d7c1af03bd 0xcf20efc26904ca 0x3641a146e1871a 0x1b9606c85c48dc7) (w 0x1b9e121839308a9 0x15de02c80530aed 0x8a6114822b034d 0xf6a115c39908a9)))) (q (q (q (w 0x15742a546e9884e 0x9ac12082288a97 0xc741e246eb84d2 0x14ca377c3750ddb) (w 0x153c29e45338aba 0xe341b683c08a7b 0x18e031865e8abb 0x90c22983e10401)) (q (w 0x14d62a7853487c3 0x153e07c802901ed 0x9a227cc54b09f1 0x8ec0d341c18382) (w 0x197e12182008a97 0xf92373c4650dcd 0xc4c15c46f18076 0x11ee23d80028de7))) (q (q (w 0x70612081c10401 0x802125c24f0495 0x13e415b424f838a 0x1bd61e383d889f3) (w 0x139a37bc3930681 0xc4c20f44e789d2 0x1bee12182028df3 0x15e2180c06f0601)) (q (w 0xfc03c46fd83ae 0xd2c2e8403f8072 0x9940d782688dff 0xcca0d7c2430382) (w 0xf7c22841c18526 0x69c126845487bf 0xab613b82ac8e03 0xaaa1fbc3f70821))))) (q (q (q (q (w 0x9d414542ab84ee 0x9d613a82888517 0x100a0c9c1770325 0x5cc0c6428987ea) (w 0x636136828082e7 0x9fa140c26f0535 0xfbc205427f84da 0xf261f883c88537)) (q (w 0x1b0a1fac34d0d29 0x11e4001440386ca 0x104623880028817 0x21a001c4770005) (w 0x12d40d040878916 0x11de25b81a088e3 0xb320d0c4bb0341 0x140c16644798a02))) (q (q (w 0x12d628382cc8917 0xb3225bc5090599 0x14b41e442cd8a16 0xf2629583c88977) (w 0x10b2280c5570859 0x15c4043442d8ab2 0x14062b38500810f 0x125a243c527090d)) (q (w 0x13a424444978a4e 0x11c62af84708913 0xf2223cc55f08f1 0x158420843c98abe) (w 0x11de2b084768823 0x1292245c5610915 0x156c27644a58ab6 0x13b62ad84f089d3)))) (q (q (q (w 0x682001c5430005 0x150c25a41a18a86 0x127628d849c896b 0x12da205c51b0815) (w 0x136c25344b78a36 0x9de13b8014894f 0x52168c2d10029 0x171c00a44db8b82)) (q (w 0x4e00982d4802b 0xb52278c59905a9 0x3c16a400b8016 0xb562cf84f0801f) (w 0xf2225dc1750975 0x167426d417582ea 0x562d280148793 0xf4a26dc17d0da9))) (q (q (w 0x190c0f744f182fa 0x78c265450382fa 0x7d40f8817b03ca 0x191429885028a0f) (w 0x3c00985c48a07 0x672284c5fd0016 0x1b4c0f7450b80ae 0x15bc2b484830a66)) (q (w 0x146e0be83f9088a 0x149e0ec83f90df1 0xce4195829508e5 0x18c4312452b866a) (w 0x12b420f452d83c2 0x14c18a819d0a67 0xe8412484548a87 0x150e0eb85428aaf))))))) (q (q (q (q (q (q (w 0x10842638535079d 0xfe40be851b03de 0x91e12382688ab3 0x9940ed81dd0a95) (w 0xc7c041454b84d6 0x146c21285588ab7 0x19fa2acc21b0a37 0x13ac13f455f869a)) (q (w 0xf3c21084428ac3 0xae22b3c5310c3e 0x199c15c4569861e 0x7740ed81a68ae3) (w 0x167e05584728b33 0x1696184830d0599 0x1bd22e0c3fb082d 0x12642a945c78312))) (q (q (w 0x190e1cd85088c63 0x7f2333c29d0c25 0x924133467f830e 0x1b0e18683ba8d2b) (w 0x1b561f683ef082d 0x3ba2cfc0b50b3d 0xfe41e646f980b2 0x8e40d084d88e07)) (q (w 0x8b413341a1842a 0xb9c01582748e0b 0xfce1f984428057 0x1712383c43d088d) (w 0x1b9206ec0d701ba 0x55434a46e581c2 0x1c26150833c8d2b 0x8c13f847b09dd)))) (q (q (q (w 0xfc41e7470b84da 0x1c360da81f887e3 0x110a1f9c3ed07e5 0xcc1ed470f8d2e) (w 0x6dc0d986f48067 0xce01880328deb 0xada388c3c70799 0xfb41f8471380b2)) (q (w 0x10040d5844487e3 0x1a5e34b84448e2b 0x1c5238bc305056d 0x9da200c4010ce6) (w 0x74425e42778026 0x3841a141cd839a 0x108422440e18546 0x48c03e4715879e))) (q (q (w 0x135429f407d8106 0x11d623a84a88247 0x14fe2e983a10b25 0xfd22e9c49701d1) (w 0x1a94077471989f6 0x1c761fc841e8e37 0x1c7e07884930771 0x9da154c2a90685)) (q (w 0x1c3a13bc29d0546 0x7ea387c5310c3e 0xb02390c4dd0c36 0x642145c2c30516) (w 0x6461f283e3038a 0x115422881c707ed 0xb0e01b82be8583 0x4721f1c31f057d))))) (q (q (q (q (w 0xd342e8472380d6 0x8c40c581f88e4b 0x9b415985bc8317 0x9c03f42b384de) (w 0xe241dc40278102 0x2061cd833c80ff 0xab2393c3170785 0x34c07b42ad85f6)) (q (w 0x1bc601c86f085f7 0x119e1db84670669 0x107a394c0d30685 0x32c07c472b862a) (w 0xf5a02dc05b02ae 0x3ea148c4070522 0x112a1ebc0f7006e 0x1ba430246798cf2))) (q (q (w 0x71e0e3824e8dd3 0x11ea127c2930671 0xb3429580ad016e 0xf1c381472d8a0a) (w 0x117e22f83da8e07 0x99422b81c30451 0x70e34681550492 0x1a360ad859904c5)) (q (w 0xf3a397c46308a9 0xca42334731878e 0x112a399c35f0702 0xd8c1fe855f0c42) (w 0x1cde05c83368e6b 0xf0239cc21f0a35 0x126437c473b88d2 0x1cfe21885be8e7b)))) (q (q (q (w 0x1d0622b81c9025d 0x119a347c13d0d1d 0xcba09ac387026a 0x170a3a1c0a5050a) (w 0x17c07a473f8e7e 0x1d161cb845681eb 0x14e23a3c31b0785 0x55c32947498906)) (q (w 0x1d2e255819c8ca7 0x95a153c2a70c25 0x11a421c474d8e42 0x11f4216474f8422) (w 0x1d460ae83c2885b 0x11619e80450681 0xf961f280430685 0x18261e68609082d))) (q (q (w 0xa9421886f10515 0x1442145c00507ce 0x7840f846f18e32 0x1d4e32281f08e33) (w 0x115e17a82f708ad 0x10723a8c3990ea1 0x185c159475583aa 0x16f418783470c0a)) (q (w 0xf940c842b384e2 0xeda1f2c3e70542 0xec39445bd870e 0x129625281728077) (w 0x7f2302c251040d 0x4c1e446178c46 0x1ca62ef800f0016 0x7f411780850995)))))) (q (q (q (q (q (w 0xc023abc1f90316 0x11942ab43018632 0xc5c18e800e8aaf 0x2e431181fa8eb3) (w 0x19fa3adc6150c36 0x12f4205867f8186 0x6b60d6844a8ebb 0x7260e482ff07ed)) (q (w 0x191411281ad03dd 0xbb414041ad8c3e 0x1d861fc83ce8ebf 0x1d8e02c82930c1d) (w 0x3e23b2c05301e1 0x4ec2de403b8076 0x166c21885a08b7b 0xba40d882888b37))) (q (q (w 0xa2604786ce8363 0x85a174c2f50789 0xac19740c98192 0xe4c19e402b823a) (w 0xbd624284c0842f 0x5d225dc2730975 0x6a4200417584e6 0x15dc2b9857e8353)) (q (w 0x11340d8811c84e7 0x10341cb84508363 0x21401984ca8803 0x7cc0f781b5042a) (w 0x120c33a81fd032e 0x6240f084d50966 0x6ac0f741b58b36 0x12cc24181b5032e)))) (q (q (q (w 0x65a0d5c18903c2 0x62437a81bd08ea 0x21420541b58b8e 0xf440fe80230066) (w 0x1914298861b03e6 0x1cfc0f084ab0952 0x166c0c4817d078e 0x6ac00d81f28067)) (q (w 0x6ae39f81e10906 0x6ac29c8413079d 0xcc0cc81970357 0x6d41e38189097a) (w 0x171c1f7817d03c2 0xfbc0d540338b36 0x6240cc81970b8e 0x6040f941ab878e))) (q (q (w 0x186c30a8616836b 0xcac0568336837b 0x3b210ac2930696 0x21438543d18172) (w 0x104e2cd80f101de 0xfe42af85670a3d 0x9ec1fd83cc889b 0x7a40fe43cd884e)) (q (w 0x6ec14d41e9817a 0x11d6207845887f7 0xf02265c6730cc1 0x6ec20e42e985d2) (w 0x92411545738366 0x136e29884da8457 0x1b822bbc72104a9 0xb6c1db457f8542))))) (q (q (q (q (w 0x166c28345a18772 0x11b62cd846c8a0f 0x1042001c59b0005 0x166c23d44118b36) (w 0x11ce2cd847288f7 0x12f2205c59b0815 0x166c25f44bd8b36 0x12e62cd84b8897f)) (q (w 0x11da238c59b08e1 0x166c29544778b36 0x171e2cd863e8a57 0x1c2a0e6c59b0399) (w 0x166c0d046178b36 0x167e2cd859e8343 0x1d5a31fc59b0e59 0x166c3ae46738b36))) (q (q (w 0x1b3e18285c68b37 0x1b8604c809f0b89 0x73237ac40b0979 0x73612b8259045e) (w 0x7ca385c0d90681 0x24c2c6472182fa 0x11e428b83668e5b 0xe141c085048eaf)) (q (w 0x1d9e12584588ebb 0x1da614280a3065d 0xa141978029057d 0x78405c81fa857f) (w 0x177e21885de8ed7 0x6723b6c30f0769 0x13b4140476f82fa 0x22407d42818a0a)))) (q (q (q (w 0x177c2fe44ed81f2 0x17f61ff85c68bbf 0x7ba3b8c46308a5 0x5f40f0819d0c5e) (w 0x1dd605c81bc8ee7 0xcd2280c32b0a01 0x82c17d4777817a 0x1ba614986e885f7)) (q (w 0x1ba23bcc0590339 0x1512374c6150a76 0x10242e3477b897e 0x1cc432480328efb) (w 0x146c112821d02fa 0x18d43b5403387f2 0x19260be81ee8c6b 0x138612c84e10339))) (q (q (w 0x1d82344c6890abd 0x7ba3b0c3c702fa 0x6a437a41e383c6 0x23606a808c8353) (w 0xefa3bfc0590571 0x61c23943bf8646 0xd7c2d247818972 0x11ea3c1c3b70772)) (q (w 0x11123c2c0ad016e 0x171c222c43d043a 0xf6621083d88f0f 0x11ca3c4c35f0b8d) (w 0x6540f7478b8186 0x135424182550cea 0x6cc0b9419589ce 0x67212ac199033a)))))))) (q (q (q (q (q (q (q (w 0x135c11c44e780a6 0x4a6081812889af 0x1bea252c4a50971 0x5dc0d346758416) (w 0x80c102823b0482 0x840ce41778bbe 0x128c12a401b8036 0xbb417884168407)) (q (w 0x11e0368046840b 0x73c0cd81bb0835 0x74c0e784b88483 0x78e10e81e284ab) (w 0xa4c16684a702e5 0x10942214173851e 0x4bc17f845885db 0x106e121845485ff))) (q (q (w 0x197a1eec18907b9 0x177c11f44a38416 0x69e2ef81a6847f 0x8a2122c5df0489) (w 0x177c37542298bbe 0x92e2ef824a894f 0x2a375c5df0e01 0x177c2a5400b8bbe)) (q (w 0x1b6e2ef86da8a97 0x3a2ccc5df0b31 0x177c009400f8bbe 0x9de2ef82768027) (w 0x70a346c5df0d19 0x177c3ac41c38bbe 0x177e2ef87668df7 0xa6a0f3c1e70aa9)))) (q (q (q (w 0x155620b841f036e 0x107a0f3c43d03cd 0x8c425e470183aa 0x9a60e582688eb3) (w 0x7ba3b3c253034d 0x724097478d884a 0x1d0612987408f1f 0x1baa129c25308e9)) (q (w 0xfe41e944758e82 0x1bae204841c87a7 0x35606d80d50b89 0x4b220ec6990839) (w 0x32c2e247418392 0x117c39b40c5818a 0x117e1ce85088197 0x17f2233c13b08cd))) (q (q (w 0xddc00945fd87fa 0x924397473786da 0x119e1c384668e5f 0xbbe20f82ef0831) (w 0x1e461c783970a11 0x116222fc3a308bd 0x17120e4c12f0392 0x130c07547938202)) (q (w 0x1e5e0dc81a08f2b 0xed23ccc76b03fa 0xc541dd479b8b4a 0x93431c479d8292) (w 0x4de09b857a8c73 0x9aa3cfc38f0a11 0x14223d0c1630452 0x1bd21b5c36b06ea))))) (q (q (q (q (w 0x17421bac22f0462 0x1d62377c5ed0dde 0x1a641dc46f5845e 0x144c19a4699882e) (w 0x61c14a86a68a27 0x1bce02b86f28eb3 0x1d92349c0570d25 0x7141fb47658292)) (q (w 0x1e8e26180ec838b 0x144a038c071034d 0x1d9a3d2c0c3030e 0x12c077424d849a) (w 0x3f61a980fc8ecf 0x1ac21a9c4070ef9 0x1ac612880cd0f1e 0x9623bec79f0781))) (q (q (w 0x7ba0a6c14d0a4a 0x30c3ac452582f2 0x1d6616e86168187 0x16f2115c4650455) (w 0x9bc14045bd8692 0xfb61f685fc8503 0x119a1a9c3ef06a5 0x5f40d544678692)) (q (w 0x5ce14a81728357 0x119a2fec34b0c7d 0x9bc0b944678166 0xf4602c83d082e7) (w 0xc02091c12307b5 0x123a180c3a3081a 0x1dec14d43db890a 0x18fe082812a890b)))) (q (q (q (w 0x1df23bdc17b03e5 0xe5c393477d85d2 0x1bbc3be836b0e4f 0xdae2f6845d0ba2) (w 0x2e406584290d4d 0x2b43ca81f28197 0x182c07540ad83ca 0x117632284da8853)) (q (w 0xee226dc0590b91 0x174023441d883a 0x11e0c782a501b6 0x1c7a152c49301d5) (w 0x472249c059061e 0x4ba305c067014a 0xc841e246ef80de 0x1412394c7290e3f))) (q (q (w 0xcd42958329079a 0x9d61718274879b 0x18d235bc09d0d6d 0x183209cc2330272) (w 0x80a026c04d052a 0x13ac0c642038822 0x1d9e05b87668c1b 0x166a026c0b70099)) (q (w 0x166e39f81e102f2 0x1cf61dc873d0a51 0x25a3bec3290669 0x25e39f846d091a) (w 0x1ea246c32b0eed 0xa240fa477780da 0x78432442898a06 0x12bc29e81aa8a07)))))) (q (q (q (q (q (w 0x188c0f841ab89a2 0x124424786450c2a 0x62437441f181d6 0x15ec02a85d08a7b) (w 0x1a8635082b680ab 0x1a9c0fe84270245 0x32e065842b0247 0x32a374c27909e1)) (q (w 0x5b430340cb8172 0x62414980ca8c0f 0x1e3e18b83bc8197 0xf423cac089014d) (w 0x6ac0fe46ad8d5a 0x6ae05c81e10312 0x1d2e0eb80530e95 0x4ba065c34b0195))) (q (q (w 0x9c419940418082 0x72c382426f84de 0x1c16027878484e3 0x1e2a1e6c28f0799) (w 0x24423d4785817a 0x36c103478b812a 0x81e0b483be81b7 0x8621dfc1d709cd)) (q (w 0xf3419c42198476 0x36e0c780da8477 0x1742042c085012d 0x1b520c7c5ed068e) (w 0x5ac39d43cd861e 0x1b5629883f089cf 0x106239dc1830f01 0x167c0fe478187f2)))) (q (q (q (w 0x78404880950e76 0x70e1cc81c28b3f 0x106a155c0450555 0xa7419e479f871e) (w 0x1ad40d9819c8f4f 0x1e9a0d9c17d00b2 0xe443a347a78722 0x1ea600280e28e8f)) (q (w 0xbde22c82f70649 0x1382192c36f0d39 0x7460a581d10442 0x1492110c6f50aed) (w 0xc342e044e1844a 0x178c39c85b48a4b 0x10cc2d3842f0cea 0x17622bbc5e50bb2))) (q (q (w 0xf842da45c18e72 0x10bc2f187390cb6 0x176421985a70bca 0x1ce432d43e1841e) (w 0x10bc2ec84390bc6 0x83c21985a707c2 0x1a76188866887c3 0x1eae2da85c10bc5)) (q (w 0x64a2e0c5c10b69 0x179432d86a9038e 0x16d406783e1041e 0x128c2f241938aee) (w 0x178a0c9c1930b6a 0x169c2ec842f0e72 0x64e0c981c78866 0x178a107c353082d))))) (q (q (q (q (w 0x59c2c643e1885e 0x15de0a3865c8947 0x16762d184310b39 0xf2c197835d0895) (w 0x10c41e443cb84f2 0x168e1b886ec8793 0x169e23283930785 0x146a32ec28f0671)) (q (w 0x1b4c0da46ed844e 0x6060c086450a62 0x1b32369c373065d 0xff422146cd8646) (w 0xf261e485c48f5b 0x1b14112817f0f19 0xe461c880448b8b 0x16e2022c38d0089))) (q (q (w 0x108c19b45b982da 0x1ebe19481e68f1b 0xf22208c0910821 0x1bec00987b18016) (w 0xf141c786fb863a 0xba623083c105d2 0x192202ec05d0eed 0x1ae6322861f0d72)) (q (w 0x2b6048817d0159 0xeea3bbc71b0339 0x10c430047b386c6 0x1ede1fc85668f6b) (w 0x1e2356c1e10d59 0x1e60b3808305f2 0x18ca17cc1db0451 0x1e342214633843e)))) (q (q (q (w 0xf6e1ed80ee8f73 0x14d4241856b0cc5 0x198e1fc87310a72 0x1ad2135c1cb04d5) (w 0x2a38dc0590e36 0x7d2398c37906de 0x1cea0fac093044e 0xb640c647bb843a)) (q (w 0xee105803a85b3 0x1be23dec38d0681 0x28436946f9869a 0x9dc14e800a8da7) (w 0x77e0ef845284ef 0xd02053c005014d 0x1b242d4429d81be 0x19b633683b48b53))) (q (q (w 0x1e8222bc4570785 0x107a123c163048e 0xbe42a546c983a6 0xf9c21c42f9894e) (w 0xaae1558080894f 0x184a2a5c74108b1 0xc8c3a842f385e6 0xe0e1c185c68c27)) (q (w 0x46a006c00d014d 0x29e0ed85990452 0x1a5a03fc30500fd 0x104208dc5310c3e) (w 0xc7c02e4411812a 0x166411e812880bb 0x7c13f412982a6 0x8f637f85ea803f))))))) (q (q (q (q (q (q (w 0x9fe105824304c5 0x8fa34bc7390be5 0xd7c367423f8b3a 0xede2d083b70772) (w 0x1b3e1b483710a11 0x20a37fc1030259 0xe5414e4741814e 0x169e0b685a6853b)) (q (w 0xbfa0aec15d0d99 0x33c01d42ff8746 0x11d62ce84748077 0x14aa053c167014d) (w 0xd34249452b84de 0x1b361a6873c8927 0x80211dc26f0475 0xd3c22342018496))) (q (q (w 0xfdc2ef424b8876 0x65a0d1c1a3034a 0x89c31541978e1a 0x176035805c834b) (w 0xad2137c2dd0f59 0x18fa15ac2b705b2 0x13220a8c39d02a2 0x78433e42b78ba6)) (q (w 0xfde272865485b3 0x184a272c34b0d59 0xdcc3a145d388c2 0x416082854a8bbf) (w 0x152e075870501e1 0xe0416685a50f65 0xd24309c783070a 0x158623c85608c57)))) (q (q (q (w 0x104c2a584ef003d 0x1c5a00fc7670c2e 0x1abc0fd4413851e 0xcba277c61b0c2a) (w 0x118422a4287850e 0xa3c33446178732 0xd6422c4305860a 0x19f6232879e8cab)) (q (w 0xce204fc09f01e9 0xbe40d740f58166 0xffc36441af88ca 0xb5616a82768d5b) (w 0x1abe08b81030d19 0x60c26a84b3032d 0x1141c8800e832f 0x8e0118560808b))) (q (q (w 0xe4609d83870d99 0x8405d80bf012d 0x91437f40bb8e9a 0x190a122c59903ba) (w 0xdc41434643873e 0x34606882a88d93 0x100c06084230269 0x16341c385ab06ca)) (q (w 0x1cba09ac5950326 0x2c415b42a98742 0x164c1398093034a 0x5ac0af816f0b16) (w 0x19020afc1e10262 0xf02083c39b020e 0xcba139c16b06e6 0x100e1ae84410dd2))))) (q (q (q (q (w 0x18da211c3690b71 0x794280459386e2 0xa841f482c483cb 0xdc436482bf0052) (w 0x16a2014c285063a 0xdc0ff42bf8e5a 0x1ef413b40398072 0x16a206cc0d90dc6)) (q (w 0xd942c641ff886e 0x10de0488758858b 0x18fa280c1930b01 0x10943a9439d873a) (w 0x1152212c68509be 0x1a0c19c4637871e 0x182c35b83c88c7f 0x75c29983be8c17))) (q (q (w 0x117404784028a67 0x100e0be85310ace 0x16aa142c2850791 0x11a425346838862) (w 0x1a0c2188500894f 0x1ade21885d88d0b 0x83425346e38e72 0x1ba60b581ae894f)) (q (w 0x1a2a37fc6e30d8d 0x1bfc106816b035e 0x6be36586830b3a 0x1643b7816f04d1) (w 0x17942e485790486 0x5f422e84ab077e 0x11a410685d907f2 0x10c415f85c1094e)))) (q (q (q (w 0x1a140d784330b52 0xa220d7c6c10d06 0x1ae2134c17d0c8a 0x1eaa134c26906ba) (w 0x10bc10485a90862 0x1c82104c683041a 0x2cc1c842898d3e 0x31c02f83c8857f)) (q (w 0x17e07b80fb07ae 0x86c11384a304c9 0x150c121851b0af2 0x14042da85e50cb6) (w 0x5f4218873907f2 0xf8434182090d6e 0x132a07bc6cb0862 0x8261fc85310c3e))) (q (q (w 0xcea1c8c4310bad 0x6bc1c842b18562 0xd1c18240f781ee 0x3a424b856c835f) (w 0xf5e1c0877c860b 0xf4a1f0c51b0be9 0x5f439084a38e92 0x132e1fc870e894f)) (q (w 0x1d321e8c34b07a1 0x89c38a456d8dea 0x19742fe45c187f2 0x2c39882868cbb) (w 0x5360ec814c850f 0x19b61af843b0cd9 0x1dba341c6c50f0d 0x1924024821b04d6)))))) (q (q (q (q (q (w 0x23c259848301f6 0x5f41e984a70a72 0xe4c1ef82168093 0xf0c1bb832681f7) (w 0x1d3c33d426b8b72 0x113c13543278722 0x167411482650db6 0x9960b6821108d2)) (q (w 0xd7431b872903bd 0x15bc0fd85c1045a 0x131c241861b0a6a 0x89c06086490982) (w 0x994115858d0b2a 0x5b43458401081e 0x10cc2d4817d03c2 0x3dc23482110862))) (q (q (w 0x8ec21382b083bf 0x134c298847d079e 0xdfc0608625099e 0x1dc42288595045a) (w 0x9f42ee84690456 0xfe40ef868b01ee 0x7840b6804902fa 0x172407b84330b52)) (q (w 0x12623482110862 0x1242ea80fb0d15 0x11a41f384310bb2 0x1b0419383910cf6) (w 0x3ee20687448093 0x16a20cac1e10329 0x1aec0efc4330dc6 0x12602486c7085e)))) (q (q (q (w 0x99639f82250f75 0x7dc1f241ef83de 0x1a8c20f426b81ee 0x58c12386db0396) (w 0x86c11385490b16 0x1a440be851b0ace 0x91a13ec59d0b9a 0x15242c6841f0396)) (q (w 0xfe428d8567044e 0x9f418785d902fa 0x3dc2ce81f707ca 0x10c423184330b52) (w 0x9f602482110d16 0x154c2bc84b30a15 0x72c10d841f0db6 0x5f41fc851b061e))) (q (q (w 0x17642e48163048e 0x10cc2d4827d058a 0x12434584630862 0x167407b81f707ca) (w 0x91e21786bb0422 0x9f6345865b0db5 0x15c20f84ad0edd 0x86c13e85790dfa)) (q (w 0x167436382110a36 0x1b041fc8049061e 0x5640b1813484fb 0x10e4231868a826b) (w 0x846108864d07ce 0x176413e83470269 0x10cc21885a90baa 0x1b0410882470092))))) (q (q (q (q (w 0xc02024c67b0d8e 0xf2c1044135853e 0x46e30f83f90236 0x18ca024c1df0091) (w 0x1aea0efc1e102fa 0xf22024c42f0092 0x1ec2104c09b01a2 0x1cdc1b68211801e)) (q (w 0x4c108424786ee 0x9f60b4871e8423 0x9f42ae87470421 0xd342e4416982d2) (w 0xac61fc872a84fb 0xe1414786190825 0x1acc26181b4858b 0x164144405180a2))) (q (q (w 0x14604a8050836b 0xa2605a81870e35 0x186c39080e703f9 0x1ad425584a90c8a) (w 0x1c82073c05903c2 0xa2c0c843018f46 0xc9e1f380f703ee 0x11742b3843707a5)) (q (w 0x1a9c28781870a62 0xfe405c81e1066e 0x18440d0434d82fa 0x14bc0cb861509de) (w 0xd3421383cf0a72 0x7840be851b044a 0x71c1fc83490172 0x175c15785dd0bb2)))) (q (q (q (w 0x1b2c146842f0bc6 0x175419380f70092 0x1a2a0cbc26b0862 0x1a2a0d0c22d0c2e) (w 0x18d40a385790ba6 0x3dc09c85950342 0x1aec365821f0092 0x16d42ea842f032e)) (q (w 0x3dc0fb83e50862 0x5ac12382e88273 0xd740b782e88343 0x5f41df85c10af2) (w 0x14d4257868b0862 0x694241856f098e 0x12407b86cb03c2 0x4e421781970d76))) (q (q (w 0x6842c684310bb2 0x10c40c8829f0d16 0x7dc0cb81390516 0xc0209cc3e701ee) (w 0x7f2027c095009e 0x78426a848303de 0x126c07f864a8323 0x2ac05a80190006)) (q (w 0x3ac08981110162 0x132424b848101e2 0x1cfc0d2822706ca 0x1b2c04980f703c2) (w 0x9f42f180490286 0xe0248139085e 0x66024813909b5 0x2a405883550b29))))))))) (q (q (q (q (q (q (q (q (w 0x1702055c0f70092 0xf042ec817d06ba 0x16d42ca8469072a 0x3a409881410266) (w 0x642eb85d50156 0x120c29a84970ade 0x1aec0d284c70992 0x10bc07b81e10006)) (q (w 0xe36580490126 0xa00cc3930d15 0x7441ba40038862 0x5f40ef82890122) (w 0x14439f8059036a 0x17242ec81e10296 0x12407b827d0bba 0x1b1c21881390d96))) (q (q (w 0x16418040ab8d82 0x1c6c0488264816b 0x784058813b016a 0x3a4322850281d3) (w 0x4e42e440e98922 0x13c07486f881ff 0x3a60f080b10276 0x177407482a90b29)) (q (w 0x1b2c34586b701fe 0x10c413e86c101ee 0x2ae05580490272 0x66123801909cd) (w 0x6600c82a70d15 0x64074c4310b19 0x153429340198722 0x138c2e485d90af2)))) (q (q (q (w 0x4c42da821f04ae 0x11541e08169045a 0x11841c982a7048e 0x3a409c86cb0d16) (w 0x10c421786bb0032 0xe00180ab0722 0x193a00cc45d0e95 0x6dc25e40038006)) (q (w 0x17142228417083e 0x1344322861f0a9a 0x1242055c3f9099e 0x89410e873b0daa) (w 0x146c38d80ad01de 0x2e439f805902fa 0xc0f0834b00a2 0x14636580f70092))) (q (q (w 0x159c24b8363003d 0x14e426784d309e2 0x2b439d819103fa 0x78439f8349009e) (w 0x1daa00fc17d0172 0x133c2a4841f04e2 0x11a41e284030606 0x7c2e5815f06e6)) (q (w 0x89c112821d0b16 0x146c2e485b30436 0xfe402885cf0e72 0x12407b86cb01ca) (w 0x173200fc0030272 0x1c62028c01f0272 0x3f2056c0eb0986 0x14ac19580870242))))) (q (q (q (q (w 0x1274272817b0b36 0x1cfc25c84bd0b3e 0x60c3b586150696 0x78405c861b03fa) (w 0x184c3d78366810f 0x102c23d85190976 0x111c1fe809108e6 0x10f422280ad02f6)) (q (w 0x17c4043821d03c6 0x14a40d284e10cfe 0x1264322861f0c36 0x1640778491091e) (w 0xf5400f80510696 0xc05c81e10e7e 0x7e36580f70092 0xca42b4828f0ead))) (q (q (w 0x13ac0f3818d056a 0x244205846d0976 0x1c640bd844707fa 0x8740f1843d088a) (w 0x13ec270867f010e 0x1254322861f0c36 0x78439f8491091e 0x632028c0590696)) (q (w 0x1534379841f05be 0x3960eb831309f6 0x111422383fd06cd 0x8740a780e50ad6) (w 0xff431440e5887a 0xb1414d850506c6 0x79c19480e5061e 0x150428c84bb09d6)))) (q (q (q (w 0x11cc205846d0942 0x19fc11782350822 0x78439f861b0ed6 0x24405c80590696) (w 0x67c02883d1012a 0x11e430640e5887a 0x3f6162835f0ad2 0x102c19a84bb0859)) (q (w 0xd9c14a83290496 0x111c2758517056a 0x1c4c20a819a81ff 0x3fc2368295030e) (w 0x111422383fd01fa 0x3942b184a909ea 0x78439f821d087a 0x24405c80590696))) (q (q (w 0x39602883d1012a 0x13a423982950569 0x12a427a819b04aa 0xd2c39f80870e76) (w 0x18bc3bc40fd80b2 0x3fe0e9817909c2 0x44604987a30349 0xf4404a809101f9)) (q (w 0x44407f805101ca 0x78405c834b00b2 0x12407b83d50be2 0x14600f86cb0006) (w 0xfca072c38f0421 0x15242b583cd06ce 0xb2c1f885310a6a 0x11cc39d8519058e)))))) (q (q (q (q (q (w 0x44410e81870122 0x39c07f804f016a 0x14402c817d0a36 0x2e40f0873f0696) (w 0x1b2c07b80490006 0x4e43264003803e 0x39c38d40038006 0x14141a7844904ca)) (q (w 0x30c19b8473051e 0xf3c13d8421084e 0x14e42b7823b09e2 0x5f404881910a2a) (w 0x1cfc1fc80b5009e 0x7e1a580b903c2 0xe21780030d75 0x7840d284e1010d))) (q (q (w 0xba439382468093 0x5941be404f88c2 0xb4c16783bd0786 0x21e00185da80a3) (w 0x14b2061c1890cb1 0xa941dd40e7845a 0x3f6050865081ef 0x9241d080d708dd)) (q (w 0xe8c37740d782aa 0x44621e81e481ff 0x44e18683fd0cf1 0x486169839b0555) (w 0x4e621d835f0d01 0xae20a7c0a30d91 0x169a0afc26f0616 0x7ac109416985e6)))) (q (q (q (w 0x6460f5879482f3 0x1782006c1eb0019 0x5ec1324197810e 0xdbc1bc8210833f) (w 0x6d604a877a8343 0xe5c121846508ad 0x74633d8586838f 0x1b040e9c49f0bfd)) (q (w 0x46e08d865683bf 0x16dc0a082230be6 0x5060ef858f03a2 0x81c2bd81470235) (w 0x16dc2c9879106e6 0x46c10f81fe8237 0x17cc0e885b70282 0x24c073411b83be))) (q (q (w 0x7fc2f58455044e 0x1e7c15d82170b62 0x1b3c284832f077a 0x164c3c882730b1e) (w 0xcb43c740e788ca 0x11942c9879101ce 0x7961f482bc8283 0x50422882fd081a)) (q (w 0x8ac2cb80e7062e 0x46c2c9879108ca 0x7d2073c1df03a2 0x10c4073411b8e92) (w 0x50618b86fa81cf 0x1ca00cc17d0031 0x10942bb40738912 0x51e10f814703b2))))) (q (q (q (q (w 0x1424036810105a1 0x41407f812f0256 0x3562ce825101aa 0x1782082c4350bfd) (w 0x5fc33141d183fe 0xd8c089417f844a 0x1d0c04e82d08227 0x180c37685f4813b)) (q (w 0x164437381ff086a 0x16420ecc6e70c8e 0x3841e485df0dce 0x89c37383e083bf) (w 0x180a0efc1df03fe 0x77e31e81df0dce 0x77c00881d901b1 0x1c2c1c987b48023))) (q (q (w 0xa601483c881b3 0x76621880d901c2 0x77e1de81a308d5 0x68c0b8846b0781) (w 0xd6c08581df0646 0x1da421a800b071a 0xa7400484310bbe 0x76406c80110f4e)) (q (w 0x2606c80e10792 0x764004857f0421 0xb0c1a140098f4e 0xa206cc2a30023) (w 0x36421885930112 0x1802014c31d0506 0xa621880290dee 0x51c2db822b0c01)))) (q (q (q (w 0x17fc2c3857b07f2 0xb541a140d98be6 0x1e9c02280e30f7a 0x4a004c0290012) (w 0xa4044833f0f7a 0x10d421880d88113 0x224004815d03fe 0x1141e44009811e)) (q (w 0x2404d87690052 0x114142832e8013 0xd6a004c0290012 0x4c1c683410116) (w 0x2601487a70012 0xdc41b487a70421 0xc5c02840098012 0x61c05f81fc8027))) (q (q (w 0x169c17285b88053 0x193c2f540458726 0x22610f84cc80a3 0xf0a045c1cf0dd5) (w 0x1e2a04dc79108ca 0xcca05fc54b0ece 0xa5c30a853b0db2 0x119a06cc385080e)) (q (w 0x18841b183fd0cd6 0x3861c383490b42 0xf62085c3790e45 0x1c3d441478ae6) (w 0x174412785ea800f 0xedc03f838282bb 0x5c61ea819680ff 0x75c3b286310e55))))))) (q (q (q (q (q (q (w 0x5406485f8830f 0x1bf415885d8802b 0x1b2c0e840c98af2 0x74601985d88347) (w 0x68c0cb81930b56 0xd9422541938d82 0x10c40c94197844e 0x68e06081bc8327)) (q (w 0x2a036c06d0f25 0x1e4041835705ca 0x97c130811d022e 0x84042400b80ce) (w 0x1e620684588043 0x172041c161013d 0x294143405d82a6 0x27e1cf8708810b))) (q (q (w 0x132052c0030581 0x11940e1404d8696 0x7660b382f88387 0x12120efc3470825) (w 0x9b42b041e787de 0x8e136802283d7 0x9120f7c1530c15 0xe140d741f582aa)) (q (w 0x56e0ad8740835f 0x3820a6c3150299 0x5ec2cd40e18276 0x54e0a986ae840f) (w 0x9a2109c1e10441 0xc40d442178806 0x1afc0d9876f03c6 0x7ca018c05902fa)))) (q (q (q (w 0x7604a80ed003a 0x6a600181930b09 0x1d60a2810f00e9 0x17841bd87b70bfd) (w 0x116c0d8410f86ba 0x163c087871d0bfe 0x154c390808f00ea 0x12cc10d8645090e)) (q (w 0x1dbc3b984ab0962 0xc4402b81e103ae 0x87c38c407582fa 0x8f414980f4821f) (w 0x1b7207ac5d10bd6 0x5162e8857b00aa 0x13b407c80cf0791 0x33c01c83c8819f))) (q (q (w 0xec04c83c88073 0x82c0b182fb0a9e 0xfe410b403b81a6 0x33e39887428133) (w 0x33c040836f020d 0x8cc16c40d38cce 0x197c33381c481f3 0xc231820d0d52)) (q (w 0x6c61c885ec820f 0x141425b87850425 0x112c21d83fd0367 0x81a0e2c21f088e) (w 0x7a40c580c3045e 0x131c30d84af03f2 0x30e0c481e10982 0xde15180370685))))) (q (q (q (q (w 0x40408180710791 0x19da038c12b025e 0x4060e787810376 0x1714222847709ad) (w 0x6840f7418b87f2 0x1ab40f384168377 0x7a6274818c83c7 0xcba063c0c70ce9)) (q (w 0x53c10841f384ea 0x5b406381c70072 0x53e33e82430416 0x3ee07d86370421) (w 0x1140b481210421 0xca40da85fc808b 0x502090c1c10856 0x5a61e183c106d2))) (q (q (w 0x168c0b4839701c9 0xbfc1ce821081cb 0xd8c220820e82d3 0x2a40e441c186be) (w 0x54407f8210838f 0x5c0f5415182ae 0x55e1c3868e802f 0x2a0b0c1610e45)) (q (w 0xd8c361400b80c2 0x7e62a780388393 0x19b2107c0bf0c55 0x12940b9821d0702) (w 0xa54149830f0ae6 0x5d4088846c82e7 0x5ec0c684eb08e2 0x1afc36b8199039e)))) (q (q (q (w 0xc3c356805902e6 0x78a088c2950526 0x4441fe84450482 0xfd43bf81df0526) (w 0x44630f830f00b2 0x166409282290431 0x55403e807b03b6 0x496232841a80fb)) (q (w 0x6000801b0a0d 0x1c1a00dc1e109c1 0x49c08b4173843a 0x5d610f8194824f) (w 0x34c320864704ed 0x6362ce8667019e 0x420b0c0a102c1 0x634328809d063e))) (q (q (w 0x16242ba828306f2 0x50c0a4813b0a7e 0xe7c1cd82110742 0x934038409d8b3a) (w 0x1c62ce806700d2 0x3e411980bb0c65 0x1a5a05dc21f03c2 0x4fc05d40f98dc6)) (q (w 0x4fe07c81048177 0x3e436041958bc2 0xbcc05240f9832a 0x2962308393077a) (w 0x66618d83210421 0xfaa052c0a50d15 0xc1068439020e 0x7442f1410788c6)))))) (q (q (q (q (q (w 0x176c2f281070b56 0x10bc36380030862 0x76e24f810781f2 0x17442bd80550d39) (w 0xf24020834480ab 0x92406b815501ba 0x6dc03f40418742 0x1714222871d082e)) (q (w 0x191430f854d0a52 0xc3c24884950932 0x8dc2e3407f87f2 0x1e2c056861d043a) (w 0x2b206bc0b1059a 0xb3406b878b044a 0x7bc2bd40ad8162 0x5f428d85330436))) (q (q (w 0x10400285f307f2 0xb343c580f0800b 0x13fc05783890932 0x1641fa86a10cd2) (w 0x17ca020c13b061e 0xd1405486f900fe 0x1fe09d85c30bf6 0x187c018c0310be5)) (q (w 0x24425984830a62 0x1b34294851f012a 0x1fc1bf83b90926 0x165c09d8041051a) (w 0x170c2fd830f000a 0x1aac32840418bc2 0x1424248809d0152 0x17cc04c833d0686)))) (q (q (q (w 0x17440c6866701a6 0x16742ff85e10082 0xdc1f1857a8083 0xfe40be83c90a66) (w 0x14242f986470506 0x199c3a1818d01a6 0xd740208725075e 0xd7c1b180f90b6e)) (q (w 0x17fc2f083650b1e 0x161c0ed86010b3a 0x7ca01bc1070bda 0x16ec1de80070322) (w 0x178400486f70dce 0x16dc232839306ba 0x17ca003c03701f2 0x5ac1e040418a36))) (q (q (w 0x18041c98465000e 0xdc07c85b706ba 0x1c1ae80a4800f 0x190c00a4007806e) (w 0x34407e87690e12 0xcc10d85f70056 0xd742f985b10a36 0x178401d80a102c6)) (q (w 0x17b40e983650b1e 0x5607c85b7000e 0x28c10480450c01 0x16dc00385e10012) (w 0x128a01bc01501f2 0x1162f9864902fa 0xcbc2d8827903c2 0x89c2f0803705f6))))) (q (q (q (q (w 0x18f42ff816d06ba 0x5407c85b7000e 0x9e410d8044806f 0x28400486d30056) (w 0x18f42ff816d06ba 0x163c01d85b103c2 0x3e42db8015006e 0x1c0c985e1000e)) (q (w 0xd4c0a385c6800f 0xffc29d854d0522 0x148c210843b087a 0x1cd433786790a3a) (w 0x1744392830f0abe 0x1a2200ac5c30bf6 0xde2e8872500b2 0x163c2f986ed0209))) (q (q (w 0x57c0f48254808b 0x187c332844d0ef2 0x148410e81ed0966 0x19bc04a85290a3e) (w 0x17ec01b855f0ae2 0x174418780590e4a 0x1bc0d080a680ff 0x2762ce812900ee)) (q (w 0x14c430f80310df1 0x147c24c84b30906 0x157c04a80910a52 0x170c2fd8007006e) (w 0x45413140318ba2 0x37c09681f502f2 0xde40d0816900de 0x15ec12483a1000a)))) (q (q (q (w 0x4c409d81490b2e 0x180421a85ff0062 0x17b42c385d1061e 0x38a002c59d008a) (w 0x191c141831f0022 0x33c10883a10dca 0x34c3338343067a 0x150c2bd8601031a)) (q (w 0x5f421a85ff07f2 0x161c02280050be6 0x16dc2f0859d0bda 0x1c62002c5e1027e) (w 0x461138093056e 0xc12018c5590be5 0x163c0998093044e 0x1bdc13985970152))) (q (q (w 0x18041c984650aae 0x16431e85ff000e 0x178400285870ba2 0x16740d340078b6e) (w 0x1162ce8228806f 0x1662051c59d0db5 0x167434640a58b3a 0x2be2ce81c2814f)) (q (w 0x56a058c59d03b1 0x16740a940cf8b3a 0x34e2ce81f481a3 0x80206bc59d0dd1) (w 0x167403e40dd8b3a 0x1c00485e080fb 0x127c2ff8697000a 0x163c37685f2800b)))))))) (q (q (q (q (q (q (q (w 0x17ca003c49f0bfe 0x17dc21a85ff0066 0x14003803b0b62 0x1b82004c5b70bc2) (w 0x654004403b80b6 0xde20780368013 0xa9c0d080310055 0x10d405085ff0c02)) (q (w 0x1400381630012 0xae0ca85e10b6e 0x20428480fd0bc1 0x140038601013e) (w 0x16004802b0542 0x22c0e781850da1 0xae3cb81fa8013 0xc60d284c5032d))) (q (q (w 0x122002c1070009 0x13d4241861f088a 0xb6c3bf84ff09ee 0x74a024c2e105ba) (w 0x7843cc405b8082 0x125c05f40818172 0xe1c166808109a6 0x8941b183ab070a)) (q (w 0x2bc1c585968117 0x17b402481790eae 0x17ac2fd85c30116 0x8f42e885b70c02) (w 0x163c00285b10b0e 0x22e0e9805b044e 0x125c23e801d0cb9 0x7626784d30c8a)))) (q (q (q (w 0xd8c00e82bf0101 0x89405c81e1061e 0x20411b8470813f 0xd9c00e85170ed6) (w 0x27c02480b903c2 0x89c10e82250116 0x17ec2e185b100b6 0x1411e85d10bd6)) (q (w 0x7ba00ec1d30b0e 0x61a024c24301b6 0x1242bd854303da 0x17ac18782bf0b2e) (w 0x1411e85d10c02 0x110410d835d0b0e 0x13e2045c2270b1e 0x1d5c177828f060e))) (q (q (w 0x99c16b80590396 0x17b423280fb02d6 0x89c220858f0116 0x74121805b0436) (w 0x16dc2f585fb0b86 0x161c002823d0ba2 0x7630085f703a6 0x1062045c6610be5)) (q (w 0x110413381e70396 0x6e4045821b043a 0x15343b586c5045a 0x143c28884d50c3e) (w 0x2e428983350a2a 0x142f585b103c2 0x1de2045c16b08ca 0x126425980ed03da))))) (q (q (q (q (w 0x1014229409f80b2 0x2cc04f85530832 0x99c0e5822b0b2e 0x90c02d821b0882) (w 0x163c232816b0116 0x10ec1a783510bda 0x74164835f06c2 0x8f42e885b70bd6)) (q (w 0x18040e98587000a 0x7c2f9401d8bc2 0x174400285eb0bf6 0x3bc3528202803f) (w 0x1422026c059009a 0x114206811d05ce 0x924197825308b2 0x74a022c155064a))) (q (q (w 0x7e2c385b1003e 0x90c02480790341 0x1fc21f869a8093 0x1242bd814903ae) (w 0x17b418783870b2e 0x8f42e886010bd6 0x86c1bf8587000a 0x10409282270b1e)) (q (w 0x12630085f706fe 0x12cc332854d0221 0x14a428f85210a46 0x170c2f6830f076a) (w 0x8f42e885eb0bf6 0x1fe0fb8587000a 0x1411e80b50be5 0x4dc026408b8ba2)))) (q (q (q (w 0x25404881ed0216 0x1454311808b011e 0x72c2cb80b3013e 0x3ec0b582670456) (w 0x89c2c7807f08ca 0x170c02480410436 0x1411e85d10bd6 0x90c0fb85f70b0e)) (q (w 0x16dc00f85e10c02 0x1ee200ec01d03a6 0x133c269861f08fa 0xd940a180148083) (w 0x34c17b8026802b 0x35404282cf00de 0x9e19281550486 0x13ec24c8523041d))) (q (q (w 0x15ec0a2814909fe 0x8f42fd85c3004e 0xdfc2e8829307aa 0x17ac2f683870b2e) (w 0x89c00a4049800a 0x8f4378815c802b 0x17ac2f685d10526 0x15ec0a48054809b)) (q (w 0xf2401f860480ab 0x117c04e808500d6 0x13401380a90746 0xf54300808d064a) (w 0xa4c2f6805502ce 0x1411e85d10bd6 0x1d8c2cb40278b0e 0x542c78049004e)))))) (q (q (q (q (q (w 0x161c00285eb0bda 0x16da00ac5d10c02 0x74c00e8015024a 0x9e00f85b70c02) (w 0x143c29887610be5 0xdfc1cc859701ea 0x74c2c38015004e 0x180400f801d000a)) (q (w 0x7f200ac5e10b6e 0x12dc14080ab006a 0x760f083630752 0x7ac22c84050a49) (w 0x132c2b3854d004a 0x89404084cf09a2 0xfe405c801d0a36 0xe1c1c2838106fe))) (q (q (w 0x105c3138444803b 0x1dac0dc83fb0472 0x13642a080ab03fa 0xea425a848b096e) (w 0xfe405c81e106c6 0x7e1c383850702 0x146c11280410101 0x17ec2e1801d003e)) (q (w 0xd242d880b9055e 0xe1c2cb824907f2 0x762db80050bd6 0xa04017803507b5) (w 0x142402e81ee803f 0x1e742bd81350342 0x89404084d30a1a 0xc941a485fb0436)))) (q (q (q (w 0x17ac2d885e10b2e 0x2ac0fe4025800a 0xa0400f80350766 0xd8c1af81e1096e) (w 0xbe0dc818a804f 0x120c30f87750eb6 0xd62a985490a8e 0x170c1fc8205004d)) (q (w 0xd2401a80b9055e 0x17ec00285eb0b62 0x187c017876a804f 0x145428784d50906) (w 0x17ec01386870672 0x17ac1a485b10172 0xc2434c4027800a 0x78400f802f85e2))) (q (q (w 0x7e09d83490172 0x1af401683090159 0x4ec00f86870c1e 0x170c1af8363004e) (w 0x16c405c82af0bf6 0xfe400285eb0692 0x1ccc00f863e804f 0x146c012813b01c2)) (q (w 0xc42c7801d004e 0x17ec1a485f307f2 0x7842ff85f7055e 0x142f585b10172) (w 0x15ec0298010803b 0x4c40b5816f0b1e 0x142f580b901ca 0x742f685e108ca))))) (q (q (q (q (w 0x16dc30085870b62 0x4631e85ff002a 0x150405f86310aa9 0xeac1d4848b059a) (w 0xd242fd85c306c6 0xe141c085f307f2 0x2fa00ec0050bd6 0x19e42b785a50932)) (q (w 0x170c1138143032e 0x142f583490bf6 0x4d402381ba803f 0x150c10d857b004b) (w 0x7c2c7817d0a36 0xe041c38597003a 0xfe400886010b0e 0x18f42ff80150be6))) (q (q (w 0x7600285eb0bee 0x86c2bd804703dd 0x161c0be851b0a86 0x542f983f90022) (w 0x17fc1b2858f06ba 0x1dda013c5f70c7a 0xa042e3804b039e 0x1e2c2d2402d805e)) (q (w 0x183c35e84290096 0x165c059813b005a 0x170c1af8363004e 0x161c1a482af0bf6) (w 0x8740be801d07f2 0x542f9851b044a 0x142f5863d0bfe 0x16f40128596803b)))) (q (q (q (w 0x150c2c7851f0af6 0x86c00e86ed0ace 0x17cc1fc817d0a36 0x17fc00a86010b0e) (w 0x17ac00885f70c7a 0x62008c5e1000a 0x17cc047857b07f2 0x161c07280e702de)) (q (w 0x119431e85ff002a 0x16dc30080110bda 0x6ac2f940118bc2 0x161c00880050bd6) (w 0x6040f587028033 0xfe407584910a62 0x15ac21e8682803b 0x182429a840906a6))) (q (q (w 0x961e383f90e22 0x9e25585490201 0x87406c85c70a62 0x5fc3b0851b0a5e) (w 0x17ac2f985fb0b86 0x74c1b1835f000a 0x89c0f8402d8022 0xef4059858f06fe)) (q (w 0x4c4316816b011e 0x19f407280e70282 0x17ac01685ed08ca 0x16c41ae81d30b6e) (w 0x161c30080150032 0xa0c0f2402d800a 0xef4017c791055a 0x39c0a0816b001a))))))) (q (q (q (q (q (q (w 0x6c4232867d01ca 0x16dc2f5802d0692 0xf5400c85b106ba 0x161c30080150022) (w 0x352016c5e1000a 0xeb42bd8025002e 0x17ec2e1801d0292 0xe041bf834907aa)) (q (w 0x5fc1c38597070a 0x33a00bc0050bd6 0x35418c806100ce 0x142407b81490af6) (w 0xabc00b82d7061a 0x5541bf834907aa 0xe041fc801f0b1e 0x142f583870b2e))) (q (q (w 0x12441d68766802f 0x8c23984cb004a 0xd242fd85c30eba 0x17ac0bf83850702) (w 0x760488095000a 0x19e428f81ed0acd 0xc618683f90392 0x3fc030806700f9)) (q (w 0x15ec01ac0d50632 0xb5c28480310292 0x90c1578017003a 0x5541bf834907aa) (w 0xfe400f858f064a 0xe1c2cb83810be6 0xd200bc0050bd6 0x9200ec1550486)))) (q (q (q (w 0x52407b80310046 0x68400e857b062a 0xabc2fd85c3002e 0xe141bf834907aa) (w 0xe1c2cb801f0b1e 0x17ac0bf838107f2 0x71a00bc5f3000a 0x55400b837f07aa)) (q (w 0xe1c2cb801f0b1e 0xb42db82430702 0x642d881d307f2 0x542f986010022) (w 0x5e00285eb0b0e 0x9c25f83d70f35 0x14c410e86150a1a 0x1d8428d852f0a6e))) (q (q (w 0x17cc2fd85c302fe 0x7600285eb0692 0x89c0a18139003d 0x7e00285eb0692) (w 0x7bc07f805d001d 0x146c2a1821b0af6 0x17cc1fc824302fa 0xc942db81550152)) (q (w 0x142f580b30b2e 0x3c17f81a0801f 0x165c00f858f02aa 0x90c00e80a90166) (w 0x17cc0e983f90b6e 0xb400b80050bd6 0x180400880190b62 0x492007c0150b0e))))) (q (q (q (q (w 0x5040b5800d005e 0x119433e80e501ce 0x54002800f0bda 0x16c42db801107aa) (w 0x1a5c2f086010032 0x48a006c63d0bfe 0x8fa007c1e10312 0x112008c25d0dbe)) (q (w 0x5e0d080158142 0x6611f825b0dbd 0x1ac4149800f0b61 0x3400285eb0bee) (w 0x7741308474803b 0x8e1498668803f 0x561ae801502e1 0x5e1248079002d))) (q (q (w 0x4bc095808300d9 0x7400b85e0804b 0x163c0b183a7031e 0x174402d81d3044e) (w 0xdfc2db8601001a 0x67200bc0050bd6 0x13fc259819b033e 0x7602b81d70d26)) (q (w 0xcc400e80250af5 0xdfc00b80a9017a 0x17ac0c785d10bf6 0x163c0b183a7000a) (w 0x16c402d81d3044e 0x1804124800d0416 0x1d42f940178b6e 0x584012c57b003b)))) (q (q (q (w 0xd7400a817108be 0x58c30085d10436 0x16c0e982270b1e 0x342db820b0b62) (w 0x135401581bc802b 0x543b685290a3a 0x17442fd847f0bee 0x74c11283a7031e)) (q (w 0x78400285eb00b6 0x342db820b0b62 0x702015c017023e 0x542fb853d0a8e) (w 0x74c112821d0b86 0xc3c00285eb00b6 0x16dc10585b10ba2 0x81a00ac017001a))) (q (q (w 0x75c0ce819b0306 0x6840b0402d80ae 0x15ec07f81510bc2 0x14a426a84b3005a) (w 0x2a405e80150eda 0x17ec12480170056 0x18041d3818f0436 0x89c2c78163043a)) (q (w 0x142f5805b03a6 0x16dc10585b10ba2 0x58c00e4015801a 0x16c0e982270b1e) (w 0x342db820b0b62 0xdc22c40178ba2 0x7603c85090212 0x60c2aa81a30a8d)))))) (q (q (q (q (q (w 0xbac24585c70a82 0x1a400e83590a12 0x58400c8119023a 0xd8c22081710142) (w 0x17ec2e1835d06be 0x82c2d881630436 0x78a00cc5f7070e 0xce40c1828f07da)) (q (w 0x18540d1854d07ae 0xae3b6851d0a46 0x11fc00b857b0032 0x542cb83870182) (w 0x342e1820b0b62 0x18041d3818f0b6e 0x89c2c78225043a 0x142f5805b03a6))) (q (q (w 0x9200ac5d1061e 0x74c113858f02c6 0x174400685b700b6 0x1dc37080d0802f) (w 0x29c0698639007a 0x660b1824904c6 0x17ac1c38597002e 0x163c00a837f000a)) (q (w 0x86c30081d3044e 0x9600685b700b6 0x942d880cd0ce9 0x142f583870b2e) (w 0x9600685b70c02 0x12cc30a848d0059 0xb6294851d09aa 0x117c035803b01a1)))) (q (q (q (w 0x86c12480170032 0x74c113858f0c02 0x5400685b700b6 0xb60168156802f) (w 0x151c2e381830345 0xd641d2841f05d6 0x1a4131801d0396 0x58408c811d0022)) (q (w 0xd8c22081710142 0x17ec2e1835d06be 0x28c2cb85eb074e 0x15ec015821b02c6) (w 0x30423f85f7005a 0x17ec2e180170b2e 0xe9c0c785b7001a 0x163c112821d0c02))) (q (q (w 0x17ac02d81d3044e 0x542e8830f000a 0x3340fc4011804a 0x5e12180c702c6) (w 0x14a40f381bf00e5 0x55c0d78023083a 0x15c00b8597027a 0xc3c2f583a7031e)) (q (w 0x1b8402f40178ba2 0x77406e81770086 0x9fc0e580170af6 0x5401280110b62) (w 0x874300821b000a 0x89c2c78163044a 0x342db805b03a6 0x1c7404c85488023))))) (q (q (w 0x178418a81d70be6 0x156a00bc57b002b 0x5640a88071003e 0x29200ec0650492) (w 0x19c34a81170206 0x7407980c50016 0x5c005c1590032 0x165c0e982270b1e)) (w 0x17ac1bf83870c02 0x86c2db800d000a 0xbc01100b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51181281693425179819614325883934179333),(1,2040039),(2,1761333),(3,16644276277),(4,56630217924616),(5,42374172952932032149508442739539386513),(6,16644243509),(7,31133086873885328309395478),(8,1117002665260744757),(9,633901470742785171235058294937),(10,1116961433574613009),(11,1116946040277696565),(13,1387177408398270509),(16,1365185175439756402694),(19,1873566171241291823),(20,1396146124410314759),(25,563006585048588341),(28,57430765657760713921413252),(39,9408960997607634895005),(40,1753174),(45,16643489845),(46,7564070381167729320071),(49,7416419867934143488133),(67,16711843942),(68,37781330218940160975093792),(75,1033125766064871882756),(76,1878118150991290421),(77,77078171598917448884560032),(88,9445602261634724896913),(93,309514328670795180183153508376),(97,93393430738892324908490805),(99,1148524020133732499),(100,1657441220769587297),(101,463918595274367001),(107,9408852893623251296413),(108,15237474528977929035855),(114,9445881507353623863456),(116,16711385116),(124,532533),(126,959379434061930649),(135,11363757335096324431892),(137,4612122915974922338336),(141,13171538247721515458585),(144,31243031957005462884255605587444865246603701035033),(147,552178082938475752425625084044),(159,136353736564789),(166,3579091737047500029969),(167,9408852904618971553945),(185,1711436584052023349),(186,15975443353524182114357),(201,2039961),(202,16643530805),(204,123709689569425),(208,121510330744989),(212,16710942744),(214,15385147558008279416877),(216,1835104),(217,9683451999282390914212826949053867856548195565572),(218,1387137825643896837),(226,34712057827478863932476069913911183876064002015236),(230,122113314174702019414515744),(232,954831847391944757),(233,2031740),(255,1744948),(263,479164098140097501676468528583909868568601),(266,12618036865012607426579),(291,123709890871453),(345,7379161553578062700611),(374,1711436585126035507),(378,1391642524783001622),(437,9408979024647776108616),(486,202317320953929),(494,1612349146650951735),(502,37782953658532082238308398),(506,1477234008990990361),(507,235299850911776),(529,77077323035185307281006745),(559,1148554259388268703),(569,1787965337157812228),(577,3547445),(587,3514649),(588,3547417),(601,3547433),(603,14942340130748496445506),(604,1783483730447679532),(607,1842030525603495980),(618,3547447),(637,3481929),(638,3514697),(640,136903426236440),(644,136354073264332),(646,3514721),(649,232759326963785807757710770198),(682,13578452015094321250382),(690,3121473),(694,8194355942810861777645007618179094),(722,15053020599039849799746),(732,9408852909568585900185),(771,9408852908468268966041),(778,3383639),(781,3383607),(783,3416445),(786,11437373172956055117855),(797,3023207),(798,253),(802,3416373),(809,7416307274094698725521),(810,1148548761561579675),(813,141303956013120),(824,1387141674270367780),(825,3456759802610970310560007358970267057571020804),(831,1396163716932059143),(843,136347830984757),(854,202318528774189),(864,2039932),(869,2039860),(873,1013427027301343385),(880,1116979029519540358),(886,68726255165469),(896,202317387923521),(908,1387141674270367764),(927,67),(938,202317522141249),(943,12027736547755672788998),(944,1603350193733673013),(950,12986944728738600517705),(953,3726512549107098583048),(964,20771337609745775615891122542405337132),(966,12618126937555850543126),(968,1148554259522642124),(978,28413003779759009736048647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2735402,get4 s2735402 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2735402 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x49a00ac01503a5 0xc7c02e807b0dc2 0x194005845f00d6 0x163c30080150af6) (w 0x340ac81d3044e 0x4402d821b0b6e 0x142432a81188017 0x155420282eb0342)) (q (w 0xca419d4015882e 0x151400a85a50ebe 0x189425f822d09e6 0x143c2a480270052) (w 0xfe40198099099e 0x170c05080fd0be6 0x44157821b0bf6 0x58c112821d002e))) (q (q (w 0x16c0e982270b1e 0x784300800d0b6e 0x17ac00585970182 0xe2005c5e1000a) (w 0x82c063824300c6 0x58c300800b0b62 0x340e982270b1e 0x2e008805b0b6e)) (q (w 0x6b411880010389 0x12cc24181750c3e 0x87c0ea85530a92 0x654005400183c2) (w 0x19c4010856c8017 0x191433f801b021e 0x73426e84df0c36 0x712008c21f03c2)))) (q (q (q (w 0x5610f82590aca 0xf041e282e30f21 0x661908606802f 0x760eb87730be5) (w 0x1b4a00cc3710031 0x5e2c78373002e 0x89c2bd80570039 0x762e8863d0bfe)) (q (w 0x26c3c884230331 0x5a00cc16d0032 0x340b68019003a 0x178400585ed08ca) (w 0x16da00bc5b10c02 0x16da00bc017032a 0x34300814f027e 0x178400b800b0bda))) (q (q (w 0x6634b85b6802f 0x3942dc8013048d 0x181a009c16508ca 0x4c3c8831d06ee) (w 0x5940e9836b0032 0x3400b82af000e 0x1e300800b0bda 0x160a005c00500a1)) (q (w 0x1b04003400d8326 0x5e0c985808027 0x1a00cc50d041d 0xcc006401d81d2) (w 0x7e2188006801b 0x17a42d680330bcd 0x8e0038003000a 0x9600186ed0bdd))))) (q (q (q (q (w 0x62438c80b905e9 0x46c3b0402783c2 0x9c2d7802982fa 0x961138093004a) (w 0x64c0d4800d0af9 0x360038023004a 0x140404380290bb1 0x4c003800d003e)) (q (w 0x2dc239400d803a 0x110c176878d036a 0xeac0b984b907da 0x1cfc1c08349041e) (w 0x1db41b18120803b 0xf34356801d0566 0x3642a88523042a 0x1264241861f0c2a))) (q (q (w 0x13dc27a84fd09f6 0x1641fa800909fe 0x261a48293061e 0x661a484970031) (w 0x1cfc08984b70021 0x19fc3394011843e 0x760e2856f09aa 0x863d280210a25)) (q (w 0x8bc11883630f11 0x7200ac089002a 0x19c40bd80150762 0x624061801b021e) (w 0x560ea821f03c2 0x21c2e480090bad 0x7c00980070016 0x2600f8007002e)))) (q (q (q (w 0x7600181d10bb5 0x52406480190aa1 0x83432d80b10af2 0x16fc2da801d0b56) (w 0x4c00680070bba 0x7c2eb800b003e 0x2e00f8007002e 0x17742df801907ed)) (q (w 0x2c2ea821f0296 0x175c0028013003e 0x43804019803e 0x6cc1d583ad07fa) (w 0x87c1c083850022 0x3a000c1d50e7e 0x194c04b80a90532 0x53401085790656))) (q (q (w 0x16540f085810002 0x23c00d81890176 0x30c338817b021e 0xf72000c21f0bba) (w 0x101c14b87550c76 0x16ac00080150612 0xc2ed85dd0a02 0x7c006810d000e)) (q (w 0x14028873f0026 0x2400580190362 0x83406b85e48003 0xc2ed80cb0b56) (w 0x172402785e48007 0x5c2da816b0006 0x3400380050baa 0x607c8001003e)))))) (q (w 0x4365400383fe 0x30bc2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h42 h52 h56 h59 h63 h64 h108 h114 h122 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u60 := (R (R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735402 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1389 u89 89) u123 123),Z2771,(R (R Z4166 u60 60) u63 63)⟩,⟨Z404,(R Z1737 u42 42),Z3337,Z404⟩,⟨Z645,Z2009,Z3661,Z645⟩,⟨Z903,Z2383,(R Z3929 u42 42),Z903⟩⟩,⟨⟨(R u1 Z43 1),Z1515,(R u57 Z2923 57),(R u1 Z43 1)⟩,⟨Z498,Z1799,Z3470,Z498⟩,⟨Z740,Z2052,Z3760,Z740⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2427,(R Z4011 u60 60),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1584,Z3178,(R u65 Z127 65)⟩,⟨Z531,(R Z1868 u108 108),Z3563,Z531⟩,⟨Z789,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3820,Z789⟩,⟨(R u85 Z1156 85),(R Z2484 u108 108),(R Z4082 u42 42),(R u85 Z1156 85)⟩⟩,⟨⟨Z180,Z1650,Z3296,Z180⟩,⟨Z558,(R u37 Z1913 37),Z3616,Z558⟩,⟨Z814,Z2339,Z3868,Z814⟩,⟨(R u57 Z1239 57),Z2627,(R (R Z4121 u42 42) u60 60),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1424,(R u56 Z2813 56),(R u65 Z22 65)⟩,⟨(R u65 Z434 65),(R Z1761 u114 114),Z3399,(R u65 Z434 65)⟩,⟨Z654,(R u56 Z2019 56),Z3668,Z654⟩,⟨(R u20 Z945 20),Z2391,Z3940,(R u20 Z945 20)⟩⟩,⟨⟨(R u65 Z63 65),Z1529,(R u57 Z2927 57),(R u65 Z63 65)⟩,⟨Z512,Z1811,Z3508,Z512⟩,⟨Z771,(R u57 Z2076 57),Z3764,Z771⟩,⟨(R u21 Z1077 21),Z2437,(R Z4047 u60 60),(R u21 Z1077 21)⟩⟩,⟨⟨Z141,Z1589,(R Z3183 u58 58),Z141⟩,⟨Z542,(R u37 Z1879 37),Z3569,Z542⟩,⟨Z795,Z2230,Z3827,Z795⟩,⟨(R u85 Z1171 85),Z2511,(R Z4103 u42 42),(R u85 Z1171 85)⟩⟩,⟨⟨Z287,Z1657,Z3309,Z287⟩,⟨(R Z586 u28 28),(R u101 Z1941 101),Z3620,(R Z586 u28 28)⟩,⟨Z818,Z2356,Z3876,Z818⟩,⟨(R u57 Z1251 57),(R (R (R Z2695 u84 84) u114 114) u120 120),Z4126,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1439,(R Z2855 u120 120),(R u65 Z31 65)⟩,⟨Z462,Z1771,Z3433,Z462⟩,⟨Z694,Z2029,Z3721,Z694⟩,⟨(R Z983 u84 84),Z2413,(R Z3960 u63 63),(R Z983 u84 84)⟩⟩,⟨⟨(R u1 Z102 1),Z1558,(R u122 (R u121 Z2975 121) 122),(R u1 Z102 1)⟩,⟨Z518,Z1820,Z3514,Z518⟩,⟨Z777,Z2188,Z3776,Z777⟩,⟨(R u85 Z1112 85),Z2448,(R Z4062 u60 60),(R u85 Z1112 85)⟩⟩,⟨⟨Z156,Z1598,(R (R Z3258 u123 123) u125 125),Z156⟩,⟨Z547,(R u101 Z1890 101),Z3577,Z547⟩,⟨Z804,(R u37 Z2281 37),Z3831,Z804⟩,⟨(R u20 Z1193 20),(R (R Z2565 u52 52) u58 58),(R Z4111 u60 60),(R u20 Z1193 20)⟩⟩,⟨⟨Z343,(R u37 (R u1 Z1677 1) 37),Z3319,Z343⟩,⟨(R Z591 u28 28),(R u37 Z1970 37),Z3645,(R Z591 u28 28)⟩,⟨Z824,Z2366,Z3881,Z824⟩,⟨(R (R Z1311 u28 28) u58 58),(R u37 (R u21 Z2719 21) 37),(R Z4142 u114 114),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1496 u89 89) u125 125),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u1 Z36 1)⟩,⟨Z486,Z1785,Z3439,Z486⟩,⟨Z720,Z2044,Z3745,Z720⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2418,Z3992,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1577 u63 63),(R (R Z3103 u108 108) u123 123),(R u65 Z117 65)⟩,⟨Z522,(R Z1844 u52 52),Z3521,Z522⟩,⟨Z783,(R Z2195 u59 59),Z3783,Z783⟩,⟨(R u21 Z1140 21),(R Z2460 u64 64),Z4077,(R u21 Z1140 21)⟩⟩,⟨⟨(R u20 Z161 20),(R (R Z1632 u28 28) u64 64),(R (R Z3263 u123 123) u125 125),(R u20 Z161 20)⟩,⟨Z554,(R u37 Z1906 37),Z3610,Z554⟩,⟨Z809,(R u101 Z2317 101),Z3840,Z809⟩,⟨(R u56 Z1202 56),(R (R Z2616 u52 52) u59 59),(R (R Z4116 u42 42) u114 114),(R u56 Z1202 56)⟩⟩,⟨⟨Z400,Z1712,Z3325,Z400⟩,⟨(R Z616 u108 108),(R u101 Z1988 101),Z3654,(R Z616 u108 108)⟩,⟨(R u20 Z894 20),Z2373,(R Z3907 u42 42),(R u20 Z894 20)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u56 Z2764 56),(R Z4153 u63 63),(R (R Z1363 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1390 u89 89) u123 123),(R (R Z2802 u114 114) u120 120),(R Z4167 u63 63)⟩,⟨Z405,Z1749,Z3339,Z405⟩,⟨Z647,Z2011,Z3663,Z647⟩,⟨(R u20 Z941 20),Z2386,(R Z3932 u114 114),(R u20 Z941 20)⟩⟩,⟨⟨(R u1 Z44 1),Z1516,(R u57 Z2924 57),(R u1 Z44 1)⟩,⟨Z500,Z1800,Z3500,Z500⟩,⟨Z755,Z2055,Z3761,Z755⟩,⟨(R u85 Z1062 85),Z2428,(R Z4012 u60 60),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1586,(R (R Z3179 u58 58) u64 64),(R u65 Z128 65)⟩,⟨Z532,(R Z1869 u108 108),Z3564,Z532⟩,⟨Z790,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3823,Z790⟩,⟨(R u85 Z1159 85),(R Z2486 u108 108),(R Z4097 u60 60),(R u85 Z1159 85)⟩⟩,⟨⟨Z182,Z1653,Z3297,Z182⟩,⟨Z559,(R u101 Z1932 101),Z3617,Z559⟩,⟨Z815,Z2343,Z3873,Z815⟩,⟨(R u57 Z1242 57),(R (R Z2641 u113 113) u123 123),(R Z4122 u42 42),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1426,(R Z2832 u63 63),(R u65 Z23 65)⟩,⟨(R u65 Z443 65),(R Z1763 u114 114),Z3401,(R u65 Z443 65)⟩,⟨(R Z665 u69 69),(R u56 Z2023 56),Z3670,(R Z665 u69 69)⟩,⟨Z954,Z2400,Z3949,Z954⟩⟩,⟨⟨(R u65 Z68 65),Z1540,(R u57 Z2928 57),(R u65 Z68 65)⟩,⟨Z515,Z1814,Z3509,Z515⟩,⟨Z773,(R u57 Z2080 57),Z3765,Z773⟩,⟨(R u21 Z1078 21),Z2439,(R Z4054 u42 42),(R u21 Z1078 21)⟩⟩,⟨⟨(R u20 Z149 20),Z1592,(R (R Z3184 u58 58) u64 64),(R u20 Z149 20)⟩,⟨Z543,(R u37 Z1885 37),Z3570,Z543⟩,⟨Z796,Z2232,Z3828,Z796⟩,⟨Z1182,Z2560,Z4105,Z1182⟩⟩,⟨⟨Z288,Z1658,(R Z3312 u120 120),Z288⟩,⟨(R Z588 u28 28),Z1958,Z3632,(R Z588 u28 28)⟩,⟨Z819,Z2358,Z3877,Z819⟩,⟨Z1288,(R (R (R Z2696 u84 84) u114 114) u120 120),(R Z4130 u60 60),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1444 u84 84),(R u56 Z2863 56),(R u65 Z32 65)⟩,⟨Z471,Z1773,Z3434,Z471⟩,⟨Z697,(R u56 Z2030 56),Z3722,Z697⟩,⟨(R Z985 u84 84),Z2414,Z3969,(R Z985 u84 84)⟩⟩,⟨⟨(R u1 Z103 1),Z1559,(R u122 (R u121 Z2976 121) 122),(R u1 Z103 1)⟩,⟨Z519,(R Z1839 u52 52),Z3515,Z519⟩,⟨Z778,(R Z2191 u59 59),Z3778,Z778⟩,⟨(R u21 Z1130 21),Z2450,Z4067,(R u21 Z1130 21)⟩⟩,⟨⟨(R u20 Z158 20),Z1599,(R (R Z3259 u123 123) u125 125),(R u20 Z158 20)⟩,⟨Z548,(R u101 Z1895 101),Z3578,Z548⟩,⟨Z805,(R u37 Z2291 37),Z3832,Z805⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z2567 u52 52) u58 58),(R Z4113 u63 63),(R u56 (R u20 Z1195 20) 56)⟩⟩,⟨⟨Z378,(R u37 (R u1 Z1678 1) 37),Z3321,Z378⟩,⟨Z594,(R u101 Z1985 101),Z3651,Z594⟩,⟨(R u21 (R u1 Z842 1) 21),Z2368,Z3895,(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u37 (R u21 Z2720 21) 37),(R (R Z4145 u60 60) u114 114),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1500,(R u56 (R Z2882 u52 52) 56),(R u1 Z37 1)⟩,⟨Z489,Z1788,Z3446,Z489⟩,⟨Z721,Z2046,Z3756,Z721⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2420,(R Z3995 u42 42),(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z118 65),Z1580,(R u57 Z3111 57),(R u65 Z118 65)⟩,⟨Z524,Z1845,Z3522,Z524⟩,⟨Z784,(R Z2196 u59 59),Z3784,Z784⟩,⟨(R u21 Z1142 21),(R Z2461 u64 64),(R Z4078 u63 63),(R u21 Z1142 21)⟩⟩,⟨⟨Z172,Z1633,Z3291,Z172⟩,⟨Z555,(R u37 Z1907 37),Z3613,Z555⟩,⟨Z811,(R (R Z2325 u105 105) u125 125),Z3854,Z811⟩,⟨Z1216,(R (R Z2618 u52 52) u59 59),(R Z4117 u42 42),Z1216⟩⟩,⟨⟨Z401,Z1724,Z3327,Z401⟩,⟨(R Z617 u108 108),(R u101 Z1995 101),Z3656,(R Z617 u108 108)⟩,⟨(R u20 Z897 20),Z2374,(R Z3915 u60 60),(R u20 Z897 20)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u56 Z2765 56),(R Z4156 u60 60),(R (R Z1364 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1391 u89 89) u123 123),Z2806,(R u65 Z19 65)⟩,⟨(R u1 Z408 1),Z1753,Z3341,(R u1 Z408 1)⟩,⟨Z648,Z2016,Z3665,Z648⟩,⟨(R u20 Z943 20),Z2387,Z3933,(R u20 Z943 20)⟩⟩,⟨⟨(R u1 Z45 1),Z1518,(R u57 Z2925 57),(R u1 Z45 1)⟩,⟨Z503,Z1801,Z3501,Z503⟩,⟨Z761,(R Z2058 u120 120),Z3762,Z761⟩,⟨(R u85 Z1066 85),Z2430,(R Z4016 u63 63),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1587,(R (R Z3180 u58 58) u64 64),(R u65 Z129 65)⟩,⟨Z539,(R Z1870 u108 108),Z3566,Z539⟩,⟨Z792,(R (R Z2222 u105 105) u123 123),Z3825,Z792⟩,⟨(R u85 Z1168 85),(R Z2487 u108 108),(R Z4098 u60 60),(R u85 Z1168 85)⟩⟩,⟨⟨Z185,Z1655,Z3300,Z185⟩,⟨Z565,(R u101 Z1933 101),Z3618,Z565⟩,⟨Z816,Z2345,Z3874,Z816⟩,⟨(R u57 Z1245 57),(R (R Z2644 u113 113) u123 123),(R (R Z4123 u42 42) u63 63),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1427,Z2849,(R u65 Z25 65)⟩,⟨(R (R Z455 u89 89) u105 105),Z1765,Z3412,(R (R Z455 u89 89) u105 105)⟩,⟨Z671,(R u56 Z2025 56),Z3716,Z671⟩,⟨Z962,Z2409,(R Z3950 u42 42),Z962⟩⟩,⟨⟨(R u1 Z91 1),Z1553,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z91 1)⟩,⟨Z516,Z1817,Z3510,Z516⟩,⟨Z774,(R u122 Z2160 122),Z3773,Z774⟩,⟨(R u21 Z1083 21),Z2444,Z4055,(R u21 Z1083 21)⟩⟩,⟨⟨Z150,Z1595,(R Z3208 u125 125),Z150⟩,⟨Z544,(R u37 (R Z1888 u5 5) 37),Z3572,Z544⟩,⟨Z797,Z2241,Z3829,Z797⟩,⟨(R u20 Z1187 20),(R (R Z2562 u52 52) u58 58),(R Z4106 u114 114),(R u20 Z1187 20)⟩⟩,⟨⟨Z331,(R u37 (R u1 Z1666 1) 37),Z3317,Z331⟩,⟨(R Z589 u28 28),(R u37 Z1959 37),Z3635,(R Z589 u28 28)⟩,⟨Z822,Z2359,Z3878,Z822⟩,⟨Z1305,(R u37 (R u21 Z2710 21) 37),(R Z4138 u60 60),Z1305⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1449 21),(R u56 Z2875 56),(R (R u65 Z34 65) u69 69)⟩,⟨Z473,Z1774,Z3436,Z473⟩,⟨Z707,(R u56 Z2031 56),Z3724,Z707⟩,⟨(R u20 Z990 20),Z2415,(R Z3970 u42 42),(R u20 Z990 20)⟩⟩,⟨⟨(R u1 Z104 1),Z1565,(R u122 (R u121 Z2978 121) 122),(R u1 Z104 1)⟩,⟨Z520,(R Z1842 u52 52),Z3517,Z520⟩,⟨Z781,(R Z2193 u59 59),Z3780,Z781⟩,⟨(R u21 Z1131 21),(R Z2456 u64 64),(R Z4068 u42 42),(R u21 Z1131 21)⟩⟩,⟨⟨Z159,(R (R Z1628 u28 28) u64 64),(R (R Z3260 u123 123) u125 125),Z159⟩,⟨Z550,(R u101 (R Z1904 u69 69) 101),Z3579,Z550⟩,⟨Z806,(R u37 Z2296 37),Z3833,Z806⟩,⟨(R u56 (R u20 Z1200 20) 56),Z2594,(R Z4114 u42 42),(R u56 (R u20 Z1200 20) 56)⟩⟩,⟨⟨Z379,(R u101 (R u65 Z1692 65) 101),Z3322,Z379⟩,⟨(R Z613 u108 108),(R u101 Z1986 101),Z3652,(R Z613 u108 108)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2369,Z3897,(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u101 (R u85 Z2736 85) 101),(R (R Z4147 u63 63) u114 114),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1507,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u1 Z38 1)⟩,⟨Z492,Z1796,Z3447,Z492⟩,⟨Z723,Z2048,Z3758,Z723⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2424,(R Z3996 u42 42),(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z125 65),Z1582,(R u57 Z3112 57),(R u65 Z125 65)⟩,⟨Z528,(R Z1865 u108 108),Z3524,Z528⟩,⟨Z786,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3789,Z786⟩,⟨(R u21 Z1144 21),(R Z2482 u108 108),Z4079,(R u21 Z1144 21)⟩⟩,⟨⟨Z174,Z1636,Z3293,Z174⟩,⟨Z556,(R u37 Z1910 37),Z3614,Z556⟩,⟨Z812,Z2329,Z3861,Z812⟩,⟨Z1222,(R (R Z2619 u52 52) u59 59),(R Z4118 u42 42),Z1222⟩⟩,⟨⟨Z402,Z1728,Z3328,Z402⟩,⟨(R Z642 u5 5),(R u101 Z1996 101),Z3658,(R Z642 u5 5)⟩,⟨(R u20 Z898 20),Z2380,Z3924,(R u20 Z898 20)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u56 Z2767 56),(R Z4157 u60 60),(R (R Z1365 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1393 u89 89) u123 123),(R u56 Z2812 56),(R u65 Z21 65)⟩,⟨Z429,Z1756,Z3397,Z429⟩,⟨Z651,(R u56 Z2017 56),Z3666,Z651⟩,⟨(R u20 Z944 20),Z2389,(R Z3937 u60 60),(R u20 Z944 20)⟩⟩,⟨⟨(R u65 Z62 65),Z1519,(R u57 Z2926 57),(R u65 Z62 65)⟩,⟨Z506,Z1808,Z3506,Z506⟩,⟨Z765,(R Z2060 u120 120),Z3763,Z765⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2435,(R Z4039 u42 42),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z139,Z1588,(R (R Z3181 u58 58) u64 64),Z139⟩,⟨Z541,(R u37 Z1876 37),Z3568,Z541⟩,⟨Z794,Z2228,Z3826,Z794⟩,⟨(R u85 Z1170 85),(R u57 Z2490 57),(R Z4102 u63 63),(R u85 Z1170 85)⟩⟩,⟨⟨Z284,Z1656,Z3303,Z284⟩,⟨Z566,(R u101 Z1938 101),Z3619,Z566⟩,⟨Z817,(R Z2351 u42 42),Z3875,Z817⟩,⟨(R u57 Z1248 57),Z2681,(R Z4125 u114 114),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1430,Z2850,(R u65 Z27 65)⟩,⟨Z459,Z1770,Z3432,Z459⟩,⟨Z688,(R u56 Z2028 56),Z3718,Z688⟩,⟨Z982,Z2411,(R Z3958 u60 60),Z982⟩⟩,⟨⟨(R u1 Z92 1),Z1554,(R u122 (R u121 Z2973 121) 122),(R u1 Z92 1)⟩,⟨Z517,Z1818,Z3512,Z517⟩,⟨Z775,(R (R Z2165 u105 105) u108 108),Z3775,Z775⟩,⟨(R u85 Z1104 85),Z2446,(R Z4057 u114 114),(R u85 Z1104 85)⟩⟩,⟨⟨(R u20 Z155 20),Z1597,Z3257,(R u20 Z155 20)⟩,⟨Z546,(R u101 Z1889 101),Z3574,Z546⟩,⟨Z801,(R u37 Z2278 37),Z3830,Z801⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z2563 u52 52) u58 58),Z4108,(R u56 (R u20 Z1189 20) 56)⟩⟩,⟨⟨Z335,(R u37 (R u1 Z1672 1) 37),Z3318,Z335⟩,⟨(R Z590 u28 28),(R u37 Z1961 37),Z3641,(R Z590 u28 28)⟩,⟨Z823,Z2362,Z3879,Z823⟩,⟨(R (R Z1310 u28 28) u58 58),(R u37 (R u21 Z2716 21) 37),(R Z4141 u114 114),(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1467 21),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z35⟩,⟨(R Z481 u42 42),Z1782,Z3437,(R Z481 u42 42)⟩,⟨Z718,Z2042,Z3742,Z718⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2416,(R Z3978 u60 60),(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z116 65),Z1570,(R u122 (R u121 Z2982 121) 122),(R u65 Z116 65)⟩,⟨Z521,(R Z1843 u52 52),Z3519,Z521⟩,⟨Z782,(R Z2194 u59 59),Z3782,Z782⟩,⟨(R u21 Z1133 21),(R Z2458 u64 64),(R Z4076 u60 60),(R u21 Z1133 21)⟩⟩,⟨⟨(R u20 Z160 20),(R (R Z1629 u28 28) u64 64),(R Z3261 u125 125),(R u20 Z160 20)⟩,⟨Z551,Z1905,Z3608,Z551⟩,⟨Z808,(R u101 Z2311 101),Z3835,Z808⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z2615 u52 52) u59 59),(R Z4115 u42 42),(R u56 (R u20 Z1201 20) 56)⟩⟩,⟨⟨Z382,(R u101 (R u65 Z1698 65) 101),Z3323,Z382⟩,⟨(R Z614 u108 108),(R u101 Z1987 101),Z3653,(R Z614 u108 108)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2370,Z3906,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1341,(R u101 (R u85 Z2742 85) 101),(R Z4151 u60 60),Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1513,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u1 Z39 1)⟩,⟨Z496,Z1797,Z3456,Z496⟩,⟨Z724,Z2050,Z3759,Z724⟩,⟨(R u21 Z1050 21),Z2425,Z4008,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1583,Z3167,(R u65 Z126 65)⟩,⟨Z529,(R Z1866 u108 108),Z3525,Z529⟩,⟨Z787,(R (R Z2218 u105 105) u108 108),Z3792,Z787⟩,⟨(R u21 Z1145 21),(R Z2483 u108 108),(R Z4081 u42 42),(R u21 Z1145 21)⟩⟩,⟨⟨Z178,Z1645,Z3294,Z178⟩,⟨Z557,(R u37 Z1911 37),Z3615,Z557⟩,⟨Z813,Z2332,Z3866,Z813⟩,⟨(R (R Z1231 u84 84) u120 120),Z2626,(R Z4119 u42 42),(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨Z403,(R Z1734 u42 42),Z3335,Z403⟩,⟨(R Z644 u5 5),(R u101 Z2000 101),Z3660,(R Z644 u5 5)⟩,⟨Z901,Z2382,Z3928,Z901⟩,⟨(R Z1388 u89 89),(R u56 Z2768 56),(R Z4165 u60 60),(R Z1388 u89 89)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
