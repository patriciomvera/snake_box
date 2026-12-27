import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126454307012636) (lf 57349) (lf 57349)) (lf 92919941079177) (lf 127008023109831) (lf 131407143297191)) (node (node (lf 92918464454789) (lf 126456051843126) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622097) (lf 7449862223) (lf 2007267)) (node (lf 3691175955) (lf 106115288719541) (lf 52232641372183) (lf 563017030879117372)) (node (lf 123705863938193) (lf 69823216705591) (lf 139103053717709) (lf 3277117))) (node (node (node (lf 2483101701) (lf 14227767331) (lf 2483101701) (lf 2483101701)) (lf 483363) (lf 114912455614661) (lf 1958123)) (node (node (lf 44531361898505) (lf 14362894422) (lf 44531361898505) (lf 44531361898505)) (lf 1466419) (lf 123709085573321) (lf 958549)) (node (lf 2214780949) (lf 12550824091) (lf 123709622509781) (lf 2089213)) (node (lf 55528894341157) (lf 35738289143856) (lf 6376087639) (lf 3342667))) (node (node (node (lf 1006706695) (lf 98967321215016) (lf 1006706695) (lf 1006706695)) (lf 7315267629) (lf 1695949) (lf 69826438094895)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (lf 522450545680990244) (lf 6107619411) (lf 974951)) (node (lf 6936696433977169445004) (lf 68723570810909) (lf 16846151899) (lf 3260675)) (node (lf 8412526040113556504708) (lf 55531042054213) (lf 53332690051105) (lf 3285391))) (node (node (node (lf 13356032135) (lf 109963242962996) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 7315628109) (lf 15906513073)) (node (node (lf 46731190509573) (lf 139653010145376) (lf 46731190509573) (lf 46731190509573)) (lf 279253416822489110) (lf 522468140014665748) (lf 8523849851)) (node (lf 270353) (lf 139100905906333) (lf 68725718556701) (lf 3162407)) (node (lf 127005875364007) (lf 8412634141899923931268) (lf 6778560549) (lf 126453501706256)))) (node (node (node (node (lf 1106053) (lf 11274616867) (lf 1106053) (lf 1106053)) (lf 101716705222821) (lf 8486430125394151096454) (lf 1071983720075411622)) (node (node (lf 756683911430455428) (lf 13087801408) (lf 756683911430455428) (lf 756683911430455428)) (lf 11215841098488869093392) (lf 16040714439) (lf 2023651)) (node (lf 712727) (lf 105565532897460) (lf 531472590289027094) (lf 2089087)) (node (lf 303139) (lf 8523341879) (lf 9298167940976811278492) (lf 3227973))) (node (node (node (lf 4630814725) (lf 15033172003) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 114912455614601) (lf 68726792429645)) (node (node (lf 7674638256168252850312) (lf 1925315) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959873587) (lf 123709085556937) (lf 8389566517)) (node (lf 2147663880) (lf 35738222026805) (lf 123159866687700) (lf 2089153)) (node (lf 95119098552453) (lf 12953575601) (lf 8523604055) (lf 3178845))) (node (node (node (lf 2617434119) (lf 109962437656616) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 1695939) (lf 16040911023)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99517816152213) (lf 14698586323) (lf 8523800663)) (node (lf 4228128795) (lf 106115557187765) (lf 1810525) (lf 3178761)) (node (lf 56628540153895) (lf 55531042021381) (lf 53332488618016) (lf 3187075))) (node (node (node (lf 2751537159) (lf 125356405981236) (lf 2751537159) (lf 2751537159)) (lf 11879702695) (lf 15906513101) (lf 958515)) (node (node (lf 99516339626131) (lf 139653278580836) (lf 99516339626131) (lf 99516339626131)) (lf 531458844581478422) (lf 121510599237781) (lf 8523833403)) (node (lf 6509830161) (lf 9298023808193998979228) (lf 123709890978005) (lf 3162411)) (node (lf 8486285992611741450374) (lf 47834058006599) (lf 125909316706469) (lf 10469269532)))) (node (node (node (node (lf 1204359) (lf 12214255651) (lf 1204359) (lf 1204359)) (lf 792726454291169416) (lf 40136939708425) (lf 843877)) (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766697) (lf 8781650092566125265038) (lf 2056403)) (node (lf 5838659603) (lf 4094124083) (lf 135804250415255) (lf 572024230268092478)) (node (lf 1351843) (lf 106115691372719) (lf 6510338139) (lf 3227975))) (node (node (node (lf 10000375941) (lf 15435874339) (lf 10000375941) (lf 10000375941)) (lf 1925295) (lf 972891882211819716) (lf 15906676941)) (node (node (lf 3422724115) (lf 117661166649416) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 15101206729) (lf 16980549861)) (node (lf 120407060603027) (lf 35738221977645) (lf 6376104027) (lf 16980385985)) (node (lf 125905424130181) (lf 12953526433) (lf 140202833862871) (lf 3318163))) (node (node (node (lf 10134560903) (lf 125355600674856) (lf 10134560903) (lf 10134560903)) (lf 11611185293) (lf 1925339) (lf 131407143362735)) (node (node (lf 5704425491) (lf 126458199326806) (lf 5704425491) (lf 5704425491)) (lf 134702322458773) (lf 14698569875) (lf 7986667575)) (node (lf 6375858199) (lf 139100906021021) (lf 68725718605909) (lf 3277077)) (node (lf 88859811084653856798556166) (lf 125908377215173) (lf 8302034753247350751392) (lf 98965710602256))) (node (node (node (lf 4899020805) (lf 139650057355316) (lf 4899020805) (lf 4899020805)) (lf 11745419407) (lf 15906480269) (lf 1007715)) (node (node (lf 117108525670533) (lf 16913358972) (lf 117108525670533) (lf 117108525670533)) (lf 135802505322647) (lf 134704470204565) (lf 17114816731)) (node (lf 6509830173) (lf 69823350956091) (lf 121510733455517) (lf 3309867)) (node (lf 22542605918217) (lf 56630687883271) (lf 1062975421309026468) (lf 100066027552796)))) (node (node (node (node (lf 1597587) (lf 1597475) (lf 1597587) (lf 1597587)) (lf 385069) (lf 5436416069) (lf 827433)) (node (node (lf 9961593105863934074886) (lf 138551351017536) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751733905) (lf 53331750395977) (lf 1728691)) (node (lf 118209782145171) (lf 12685107355) (lf 9076798002144061571222) (lf 17114587327)) (node (lf 1351717) (lf 140200551833775) (lf 69825498701903) (lf 3195211))) (node (node (node (lf 13221666949) (lf 16912449571) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 972891882211819656) (lf 130307497500845)) (node (node (lf 10134659219) (lf 15772221512) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 1728595) (lf 16443547829)) (node (lf 51131384602653) (lf 68723839311917) (lf 4501428942933745877018) (lf 3187075)) (node (lf 125906229436549) (lf 1728707) (lf 1144037465621479630) (lf 3309933))) (node (node (node (lf 11208351879) (lf 139649252048936) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488437388) (lf 6241787981) (lf 16040960177)) (node (node (lf 5704491029) (lf 125359358771296) (lf 5704491029) (lf 5704491029)) (lf 9002839869819446395028) (lf 64327135043605) (lf 16577781975)) (node (lf 1318945) (lf 106115557073053) (lf 68725987057741) (lf 3178789)) (node (lf 100616656707719) (lf 117111747289221) (lf 8634112179769926238370) (lf 109960827043856))) (node (node (node (lf 79791760605864921497911300) (lf 116560447045686) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452239) (lf 7449747535) (lf 679987)) (node (lf 954848892909928580) (lf 9076653869361651925142) (lf 9002984002601856041108) (lf 68726792364093)) (node (lf 6509830161) (lf 4362592303) (lf 123709890928797) (lf 3244337)) (node (lf 2751766537) (lf 113812943986823) (lf 1892455) (lf 116558702215196))))) (node (node (node (node (node (lf 155653) (lf 15771861020) (lf 155653) (lf 155653)) (lf 101716705222823) (lf 118211393151111) (lf 135805189808295)) (node (node (lf 110510650499205) (lf 15772074038) (lf 110510650499205) (lf 110510650499205)) (lf 35737416605737) (lf 14966989007) (lf 2007251)) (node (lf 5838659603) (lf 101717107974313) (lf 531476438915366982) (lf 563013732344234044)) (node (lf 123708011454621) (lf 8523341883) (lf 121510330736797) (lf 3309885))) (node (node (node (lf 4630585349) (lf 14228414548) (lf 4630585349) (lf 4630585349)) (lf 1342104577880981538) (lf 119310502125765) (lf 1925347)) (node (node (lf 6493974569610265067656) (lf 15033983072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691421747) (lf 14027448521) (lf 958517)) (node (lf 1543675913) (lf 16845856923) (lf 119311441764553) (lf 17114833121)) (node (lf 55528894275589) (lf 35738289143840) (lf 8523604059) (lf 3211601))) (node (node (node (lf 1543577607) (lf 100066832859176) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 1679555) (lf 1648378493358686254)) (node (node (lf 12013723795) (lf 125358553464916) (lf 12013723795) (lf 12013723795)) (lf 522450545680990228) (lf 5839151123) (lf 974935)) (node (lf 8117288054694580748428) (lf 95507501207548606221221916) (lf 14967070875) (lf 3293443)) (node (lf 1368103) (lf 46734143692805) (lf 53332622934096) (lf 3309935))) (node (node (node (lf 7305658333200028598407) (lf 116560312827956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243495) (lf 7315496973) (lf 130857723101360)) (node (node (lf 46732801187861) (lf 126459138850916) (lf 46732801187861) (lf 46732801187861)) (lf 531458844581576742) (lf 121510599237843) (lf 8389615707)) (node (lf 532513) (lf 9298023808194401697964) (lf 105180088500219139439820828) (lf 3211559)) (node (lf 127005338427527) (lf 8412670170696942895236) (lf 59930162274341) (lf 15771762704)))) (node (node (node (node (lf 1204357) (lf 11275624488) (lf 1204357) (lf 1204357)) (lf 101716168319113) (lf 8486466157489704943750) (lf 1108012517094375590)) (node (node (lf 900799099506311300) (lf 109964048269376) (lf 900799099506311300) (lf 900799099506311300)) (lf 106114751783081) (lf 13893165199) (lf 2023635)) (node (lf 3691175943) (lf 105565532897448) (lf 531476438915268630) (lf 572024230805094494)) (node (lf 319523) (lf 8523341871) (lf 1826911) (lf 3293509))) (node (node (node (lf 10000343173) (lf 15033720928) (lf 10000343173) (lf 10000343173)) (lf 1925293) (lf 119310502125705) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 16913031292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 14027432137) (lf 7852564565)) (node (lf 2147647496) (lf 35738222026781) (lf 123159866687688) (lf 17114603713)) (node (lf 125905692598437) (lf 12953575585) (lf 8523604047) (lf 3277149))) (node (node (node (lf 4764917767) (lf 116559507521576) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 1794255) (lf 17114718415)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 103916265447589) (lf 14295916691) (lf 8523800631)) (node (lf 4228128791) (lf 106115557187741) (lf 53332555817045) (lf 3211529)) (node (lf 30239724199943) (lf 11953940561512800755716) (lf 15101305041) (lf 3219847))) (node (node (node (lf 4899020807) (lf 126455917625396) (lf 4899020807) (lf 4899020807)) (lf 12819243183) (lf 14832738501) (lf 1007735)) (node (node (lf 117108525670547) (lf 15772467302) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091751) (lf 119311307415701) (lf 17114833147)) (node (lf 6510092321) (lf 1564735) (lf 139103322218715) (lf 3195179)) (node (lf 8486322024707295297670) (lf 56630687899719) (lf 130307497435301) (lf 10940022812)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (lf 828755251310133384) (lf 5436416071) (lf 843849)) (node (node (lf 112710479126669) (lf 125357211287616) (lf 112710479126669) (lf 112710479126669)) (lf 97318390276241) (lf 1712209) (lf 2056371)) (node (lf 47832446984211) (lf 4228341811) (lf 122609976533143) (lf 572022031244836926)) (node (lf 1368227) (lf 140200686117047) (lf 53332690001999) (lf 3293511))) (node (node (node (lf 11074117765) (lf 15436374118) (lf 11074117765) (lf 11074117765)) (lf 1532067) (lf 7969930299079227113608) (lf 15906676909)) (node (node (lf 5570207763) (lf 123158724870216) (lf 5570207763) (lf 5570207763)) (lf 12148170899) (lf 123709085524113) (lf 16980549845)) (node (lf 119859250946194) (lf 35738221977629) (lf 6241869907) (lf 1843393)) (node (lf 99517413499013) (lf 7121298999747529801888) (lf 140202699612375) (lf 3228003))) (node (node (node (lf 11208302727) (lf 126455112319016) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 1053962173398220994) (lf 9372022478413690945710)) (node (node (lf 46732801122323) (lf 15772336214) (lf 46732801122323) (lf 46732801122323)) (lf 6936804533563976614036) (lf 8043744303020015894674) (lf 17114783975)) (node (lf 279240770828025870) (lf 106115557138605) (lf 53332555767885) (lf 3293461)) (node (lf 100617059377319) (lf 117111478853765) (lf 6913040483) (lf 100065222246416))) (node (node (node (lf 2751602697) (lf 105565330604086) (lf 2751602697) (lf 2751602697)) (lf 16040452263) (lf 1695823) (lf 1007699)) (node (node (lf 117110136348821) (lf 17047576702) (lf 117110136348821) (lf 117110136348821)) (lf 135801968320663) (lf 9003002018649834406084) (lf 17114816699)) (node (lf 53328528777233) (lf 35738356211759) (lf 139103053766813) (lf 3326251)) (node (lf 2751782949) (lf 12027736546106405347334) (lf 1099004218327990436) (lf 105563585773596)))) (node (node (node (node (lf 873787397950718084) (lf 1597603) (lf 873787397950718084) (lf 873787397950718084)) (lf 368675) (lf 4899512329) (lf 6778593321)) (node (node (lf 95667176464518) (lf 139650862661696) (lf 95667176464518) (lf 95667176464518)) (lf 12953460905) (lf 53331750395921) (lf 9224480056518695862450)) (node (lf 118209782145159) (lf 16845873339) (lf 9076770979996205891734) (lf 140204578824383)) (node (lf 29140078370853) (lf 1144019871287689390) (lf 6510338127) (lf 3244363))) (node (node (node (lf 13221798021) (lf 16912769148) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 972891882211803272) (lf 1957999)) (node (node (lf 10403094675) (lf 138551887888456) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 5839167571) (lf 16443416757)) (node (lf 51131384569877) (lf 68723839311901) (lf 14967087323) (lf 3195139)) (node (lf 6641602578041397330052) (lf 1859779) (lf 1144037465621446862) (lf 3342701))) (node (node (node (lf 13355835527) (lf 100067638165556) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 7315529805) (lf 1958065)) (node (node (lf 3556941829) (lf 126458870415456) (lf 3556941829) (lf 3556941829)) (lf 9002857884217955877012) (lf 522468140014780484) (lf 16577781943)) (node (lf 270365) (lf 103915996946589) (lf 53332555702301) (lf 3195173)) (node (lf 127005875314855) (lf 125907840311429) (lf 1876069) (lf 117657408552976))) (node (node (node (lf 92918464454791) (lf 117659958689846) (lf 92918464454791) (lf 92918464454791)) (lf 8781505959783715618958) (lf 5436465167) (lf 4501537042519412064306)) (node (lf 954862087049461892) (lf 9076626847213796245654) (lf 9003002017000365523092) (lf 563017031416119388)) (node (lf 6510092321) (lf 69823350956079) (lf 139103322218701) (lf 3309875)) (node (lf 3288670217) (lf 127008023060679) (lf 7449927751) (lf 117658213859356))))) (node (node (node (node (node (lf 155655) (lf 138548935098396) (lf 155655) (lf 155655)) (lf 97318121824393) (lf 127008023044231) (lf 1108016365720846534)) (node (node (lf 110512261111941) (lf 138550679928886) (lf 110512261111941) (lf 110512261111941)) (lf 35737416605713) (lf 14027448463) (lf 2007219)) (node (lf 188423) (lf 106115288719529) (lf 423386199232135190) (lf 16980484285)) (node (lf 123158188531856) (lf 4228309039) (lf 139103053717661) (lf 3350935))) (node (node (node (lf 2483200005) (lf 14362001443) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 110514274869385) (lf 2056427)) (node (node (lf 7674566190327676371080) (lf 15302418532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959857203) (lf 15101206735) (lf 8389566565)) (node (lf 2147663892) (lf 9224227824150620029082) (lf 123709622509769) (lf 17114833089)) (node (lf 88255274378863047984037892) (lf 35738289045536) (lf 69825364418639) (lf 3293521))) (node (node (node (lf 2617319431) (lf 105564391079976) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 1794253) (lf 17114718439)) (node (node (lf 14161207443) (lf 126458065109076) (lf 14161207443) (lf 14161207443)) (lf 522446697188851732) (lf 12470404365078758055954) (lf 974903)) (node (lf 8117414155484147122316) (lf 95509714830349899919622172) (lf 14698569883) (lf 3326211)) (node (lf 30239724216359) (lf 55531042086981) (lf 53332622934048) (lf 3342703))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 14027432133) (lf 1007733)) (node (node (lf 46732801122309) (lf 15772450916) (lf 46732801122309) (lf 46732801122309)) (lf 531458844581576726) (lf 119311307530389) (lf 8389615675)) (node (lf 794657) (lf 9298023808194401697948) (lf 105181121531399715726917660) (lf 3227943)) (node (lf 127005875298439) (lf 8412670172895966150788) (lf 4280131069392286416932) (lf 138548129792016)))) (node (node (node (node (lf 1335429) (lf 12080021539) (lf 1335429) (lf 1335429)) (lf 6789194545579406164104) (lf 1646665) (lf 1108016365720617126)) (node (node (lf 900812293645844612) (lf 116561118134336) (lf 900812293645844612) (lf 900812293645844612)) (lf 11879702697) (lf 16040845519) (lf 2023603)) (node (lf 5838659591) (lf 105565532881064) (lf 122610110881991) (lf 572024230805094462)) (node (lf 417827) (lf 106115691405495) (lf 53332690034775) (lf 3342661))) (node (node (node (lf 11074084997) (lf 15301640227) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 119310502109321) (lf 1639370194458083372)) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (lf 92484965266054652776169490) (lf 15101206733) (lf 7852564533)) (node (lf 1269787) (lf 68723839311931) (lf 123159866671304) (lf 2072801)) (node (lf 99517145063557) (lf 12953559217) (lf 123710025195735) (lf 3293533))) (node (node (node (lf 4765048839) (lf 117659019165736) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 1925327) (lf 17114718383)) (node (node (lf 1946329107) (lf 123159664394326) (lf 1946329107) (lf 1946329107)) (lf 101716973625493) (lf 14698602707) (lf 7986798679)) (node (lf 6375612439) (lf 103916399665309) (lf 68725987057755) (lf 3326217)) (node (lf 56628540203047) (lf 117111747322053) (lf 15101304993) (lf 85771570872336))) (node (node (node (lf 1140924421) (lf 15772057652) (lf 1140924421) (lf 1140924421)) (lf 11879702671) (lf 15906480325) (lf 974931)) (node (node (lf 117110136283283) (lf 138553901154406) (lf 117110136283283) (lf 117110136283283)) (lf 101717107859607) (lf 134705007206597) (lf 16980599003)) (node (lf 2214830097) (lf 35738356244535) (lf 123709890977949) (lf 3244331)) (node (lf 1384489) (lf 47833655336967) (lf 1099008066820260036) (lf 92369446043676)))) (node (node (node (node (lf 1597575) (lf 12885426211) (lf 1597575) (lf 1597575)) (lf 828759099802173576) (lf 44535120453641) (lf 843817)) (node (node (lf 918828891648401540) (lf 126456722931776) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686313) (lf 53331750412361) (lf 1859795)) (node (lf 5838921751) (lf 4228341787) (lf 9076798002144061571270) (lf 17114816735)) (node (lf 1466531) (lf 140200686117039) (lf 69825498701911) (lf 3342663))) (node (node (node (lf 13221601413) (lf 1925155) (lf 13221601413) (lf 13221601413)) (lf 1925307) (lf 936859236700815496) (lf 139104127590605)) (node (node (lf 3422740499) (lf 125357748158536) (lf 3422740499) (lf 3422740499)) (lf 12550856883) (lf 14027399313) (lf 16980549813)) (node (lf 1286173) (lf 68723839311925) (lf 8255152219) (lf 139654889996480)) (node (lf 125906229502117) (lf 1614019) (lf 140202699579599) (lf 3309923))) (node (node (node (lf 13355786375) (lf 15771959336) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 1679437) (lf 1958125)) (node (node (lf 1946329093) (lf 138552827412566) (lf 1946329093) (lf 1946329093)) (lf 9002857885867424759972) (lf 1744981) (lf 17114783959)) (node (lf 423372451980984334) (lf 106115557138589) (lf 68725987057749) (lf 3244315)) (node (lf 96218610196615) (lf 125907571875973) (lf 1594330349893869602) (lf 105562780467216))) (node (node (node (lf 4899086345) (lf 13087719478) (lf 4899086345) (lf 4899086345)) (lf 12819226767) (lf 5436465223) (lf 1007667)) (node (node (lf 117110136283269) (lf 139654889193596) (lf 117110136283269) (lf 117110136283269)) (lf 7010591510958326464662) (lf 8117540287063797563540) (lf 16846119099)) (node (lf 53330676293661) (lf 4362592311) (lf 123709890928845) (lf 3178801)) (node (lf 3288670247) (lf 118211393167559) (lf 9003074083391570215076) (lf 13087506460)))) (node (node (node (node (lf 1089541) (lf 13422362659) (lf 1089541) (lf 1089541)) (lf 483373) (lf 5436416009) (lf 598057)) (node (node (lf 113261375774854) (lf 13423370312) (lf 113261375774854) (lf 113261375774854)) (lf 11879653521) (lf 53331750363153) (lf 1024117)) (node (lf 100065692762246) (lf 12819325083) (lf 9076798002144061472918) (lf 140203773386943)) (node (lf 29139809902597) (lf 1581121) (lf 8523620447) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 17046683683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094042157) (lf 745549) (lf 69826438291535)) (node (node (lf 12013707411) (lf 139651399532616) (lf 12013707411) (lf 12013707411)) (lf 29140480991253) (lf 6107603027) (lf 2023543)) (node (lf 3394471143134332141588) (lf 33538661785629) (lf 16846135515) (lf 3227907)) (node (lf 8412526040113757855906) (lf 1613893) (lf 1843297) (lf 3211631))) (node (node (node (lf 11208417415) (lf 105565196386356) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 6241755205) (lf 1941713)) (node (node (lf 5704425477) (lf 15772418144) (lf 5704425477) (lf 5704425477)) (lf 9002857885867424645268) (lf 522468140014780436) (lf 16577650871)) (node (lf 4362346525) (lf 139100905971885) (lf 68725987057693) (lf 3227941)) (node (lf 127004935774343) (lf 125908377182341) (lf 59930162520101) (lf 123154966773776))) (node (node (node (lf 110510650499207) (lf 123157516910646) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 6375989319) (lf 2023669)) (node (lf 1237015) (lf 9076653869361651826838) (lf 9003002018649834291348) (lf 563017031416119356)) (node (lf 53330676293649) (lf 8523358271) (lf 123709890863261) (lf 3178813)) (node (lf 97318121824421) (lf 118210990497927) (lf 6912794663) (lf 123155772080156))))) (node (node (node (node (node (lf 1161947396767268868) (lf 139648446742556) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 101716168335497) (lf 7896134315035445444742) (lf 1108016365720846502)) (node (node (lf 110512261177481) (lf 139650191573046) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 14966972615) (lf 2056439)) (node (lf 450583) (lf 106115288703145) (lf 531476438915366934) (lf 9335178535360133824700)) (node (lf 1335331) (lf 69823216672815) (lf 139103053652125) (lf 3178821))) (node (node (node (lf 4630683653) (lf 14362632278) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 119311039013063) (lf 1941613)) (node (node (lf 7674638256168252850316) (lf 15436636262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187603) (lf 14027448465) (lf 8389566549)) (node (lf 1476558856) (lf 1548349) (lf 123709622493385) (lf 2089185)) (node (lf 99517413531813) (lf 35738154827808) (lf 6376054863) (lf 3227987))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 1925325) (lf 16040911055)) (node (node (lf 14161240211) (lf 15772319828) (lf 14161240211) (lf 14161240211)) (lf 522450545680875540) (lf 14430150867) (lf 8523800679)) (node (lf 8117414157133615890572) (lf 95509714816837451367415836) (lf 9224371956933029675162) (lf 3350935)) (node (lf 30239321546759) (lf 46734412128261) (lf 53332622835744) (lf 3252619))) (node (node (node (lf 1140924423) (lf 123157382692916) (lf 1140924423) (lf 1140924423)) (lf 7449600047) (lf 14832771277) (lf 958547)) (node (node (lf 83418980840616371454885892) (lf 138553766936676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 531454995955236886) (lf 121510599237829) (lf 8523833435)) (node (lf 4362346513) (lf 9298023808194401632412) (lf 105181121517887267174711324) (lf 3309863)) (node (lf 6715398561535624495238) (lf 1630279) (lf 130307497681061) (lf 139647641436176)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (lf 828759099802173604) (lf 4899528773) (lf 9076870067985174806694)) (node (node (lf 86321394720901) (lf 117660629778496) (lf 86321394720901) (lf 86321394720901)) (lf 12953460911) (lf 16040714383) (lf 2056419)) (node (lf 5838921751) (lf 4228358203) (lf 119311441649815) (lf 572024230804963390)) (node (lf 811043) (lf 140200686117051) (lf 69825498701915) (lf 3211591))) (node (node (node (lf 13221568645) (lf 15302156388) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 119311039013001) (lf 16980484325)) (node (node (lf 1543675923) (lf 116561655005256) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 14027432081) (lf 7852433461)) (node (lf 10404369013426366930962) (lf 68723570860085) (lf 1794139) (lf 2072769)) (node (lf 125906229469349) (lf 12953526449) (lf 123710025162959) (lf 3342685))) (node (node (node (lf 9597689991) (lf 123156577386536) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 1794243) (lf 140203773452463)) (node (node (lf 3556941843) (lf 125358687682646) (lf 3556941843) (lf 3556941843)) (lf 103915996881045) (lf 14430134419) (lf 7986798647)) (node (lf 6375858209) (lf 139100906021045) (lf 53332555816989) (lf 3211535)) (node (lf 56628540137479) (lf 125907840344261) (lf 15101272273) (lf 10939924496))) (node (node (node (lf 2751537157) (lf 138550545711156) (lf 2751537157) (lf 2751537157)) (lf 12819226791) (lf 13758931085) (lf 974899)) (node (node (lf 99516339626117) (lf 139653412798566) (lf 99516339626117) (lf 99516339626117)) (lf 105015642742935) (lf 121510330671253) (lf 16980598971)) (node (lf 4362346525) (lf 4362592315) (lf 139103053766869) (lf 3260715)) (node (lf 26940786663461) (lf 56630687948871) (lf 1099008066820260004) (lf 98966515908636)))) (node (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (lf 828759099802157192) (lf 4899528713) (lf 827465)) (node (node (lf 918828892453707908) (lf 15772155968) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953460909) (lf 53331750412305) (lf 1859763)) (node (lf 47832446984199) (lf 12819341499) (lf 8191327264458147414166) (lf 17114718399)) (node (lf 1859747) (lf 140200551866551) (lf 6510338135) (lf 3162443))) (node (node (node (lf 11074183301) (lf 1925283) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430754) (lf 972888033719779464) (lf 139104127590573)) (node (node (lf 5570224147) (lf 126457259802696) (lf 5570224147) (lf 5570224147)) (lf 12282388627) (lf 15101206673) (lf 16443547861)) (node (lf 51129505521685) (lf 35738221912093) (lf 6376087635) (lf 3162371)) (node (lf 125905692565637) (lf 1630403) (lf 1144037465621479638) (lf 3178861))) (node (node (node (lf 10134610055) (lf 138549740404776) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 5436448837) (lf 16040960209)) (node (node (lf 3557007381) (lf 139652339056726) (lf 3557007381) (lf 3557007381)) (lf 9002857885867424759956) (lf 51132995510293) (lf 17114783927)) (node (lf 423372451980951566) (lf 139101174472885) (lf 53332555767837) (lf 3293467)) (node (lf 127005338443943) (lf 125908377247941) (lf 15504023779) (lf 13087408144))) (node (node (node (lf 4899282953) (lf 109963377180726) (lf 4899282953) (lf 4899282953)) (lf 16040583343) (lf 6376005711) (lf 811059)) (node (lf 810733704834072708) (lf 9076653869361651925158) (lf 9003002018649834406036) (lf 2072701)) (node (lf 4362346513) (lf 69823350956087) (lf 139103322218709) (lf 3211569)) (node (lf 3288670245) (lf 127007486189767) (lf 1099008066820014244) (lf 109961632350236)))) (node (node (node (node (lf 1409359877) (lf 13423108168) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 360328107062231048) (lf 1941739)) (node (node (lf 26939175854089) (lf 14228676692) (lf 26939175854089) (lf 26939175854089)) (lf 12953460881) (lf 12396576851988690042896) (lf 958565)) (node (lf 117657878806662) (lf 16845889723) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (lf 55528894308389) (lf 35738221944865) (lf 69825364451415) (lf 3293515))) (node (node (node (lf 1105927) (lf 17046986878) (lf 1105927) (lf 1105927)) (lf 3288702989) (lf 181425459019852) (lf 69826438291503)) (node (node (lf 14161191059) (lf 117661971955796) (lf 14161191059) (lf 14161191059)) (lf 270245118056103956) (lf 5704933395) (lf 1040503)) (node (lf 3394471143134332092428) (lf 68723570810925) (lf 14832853147) (lf 3252619)) (node (lf 8412490009117514285188) (lf 46734412161093) (lf 53332690051153) (lf 3244399))) (node (node (node (lf 13355901063) (lf 13087703092) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 7315497029) (lf 1941681)) (node (node (lf 5704687637) (lf 138553498501216) (lf 5704687637) (lf 5704687637)) (lf 1499191) (lf 522464291522641940) (lf 2056315)) (node (lf 6509830173) (lf 139100905971869) (lf 68725718556749) (lf 3309861)) (node (lf 100617059360903) (lf 7822338331541218279556) (lf 7315693637) (lf 125353990062096))) (node (node (node (lf 110512261111943) (lf 125356540198966) (lf 110512261111943) (lf 110512261111943)) (lf 35737416622121) (lf 7449731143) (lf 2056437)) (node (lf 188435) (lf 9076653868811560468630) (lf 1761367) (lf 563017031415988284)) (node (lf 106113677893777) (lf 4228341815) (lf 139103322218653) (lf 3244349)) (node (lf 101716168335525) (lf 127007083520135) (lf 61029808136231) (lf 125354795368476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23de0ae83750745 0xbf247cc3eb0a05 0x49217ac2f50d1a 0x1a1416e42fd81be) (w 0x6cc1ad82d385a6 0xabc17c42dd81de 0x3bc0d682d291f7 0x23fe370870e91fb)) (q (w 0x141a480c6cb0712 0x9440a049038976 0x19cc26d4905849e 0xe5411b49078df6) (w 0x19cc387438f871e 0x19b428243958cda 0x1aec1f245058a16 0x165c282450b8d72))) (q (q (w 0x242e06f82c29213 0x1452486c2a30d5e 0x2402487c6d50b6a 0x1a042fb49118b3a) (w 0x1a5c30345f18be2 0x43c09245f78d1a 0x51c18c81329227 0x19d417249158286)) (q (w 0x141a48cc70f122f 0x13d248dc66f0cf2 0x13da27ac4fd0d06 0xa8c17244fd8d22) (w 0x137248fc115123b 0x1b5428c49218976 0x249637086fe9247 0x249e16d820b05ad)))) (q (q (q (w 0x24a636881150a11 0x1a2c28e492b8976 0x16bc1fa85178a2e 0x24b61e984f88a3b) (w 0x424484492f81ea 0x21bc31788689213 0x24ce3e587989263 0x17b249ac3fd00c5)) (q (w 0x24e61e889378c5e 0xfec36c81db0c15 0x2114445889510e6 0xfec305493b911e) (w 0x24fe36e82f8927b 0x1c2a4a0c3fb0a35 0xa8c16249438dc2 0x251e339870a928b))) (q (q (w 0x13824a4c5950b8d 0x252e2ab84e18d42 0x1c324a6c3cd09e5 0x239411b494f8dc2) (w 0x25460c881a7035e 0x23624a9c3770e1d 0x1afc38649558c22 0x25660d3823692af)) (q (w 0x8da4adc68d05ad 0x1a8c4a2495d8522 0x2586010801f12bf 0xe924b1c3cd09e9) (w 0x19a415f496586d6 0x1afc38742bf858e 0x1dc43d8879e858f 0x8da4b3c223087e))))) (q (q (q (q (w 0xbea4b4c6210c9a 0xacc16b496b83b2 0x6a4b7c0ed12db 0xdac17c497187fa) (w 0x88c3a3877292e7 0x25d626384f68ee7 0x140a4bbc6d705f1 0x12ec26f4979872a)) (q (w 0x25f635984f692f7 0x119421c497f8b0a 0x92411b4981886e 0x160c07584f49307) (w 0xddc1d24985879a 0x76c36d860c930f 0x262e1af82d69313 0x8da4c6c1d305e9))) (q (q (w 0xedc4b8498f872e 0x25ee350897a92e3 0x137a4c8c6e70e1d 0x1dc411149938cf2) (w 0x26560ee82148ee3 0x151a4cbc4890ca5 0x141a4ccc4d10262 0x157409f499b872a)) (q (w 0x267636e82fa827f 0x262e15786b51315 0x1bfa4cfc29b0429 0x2686354855d0682) (w 0x258a4d1c53d0d35 0x19421d49a58b06 0xb8a4d4c493134f 0x26b636589ab86ee)))) (q (q (q (w 0x1a6a4d7c3d10be5 0x24cc3de49b18dea 0x26ce3218933887e 0xe924dac54909e5) (w 0x26e60b589b786fa 0x1db44ddc7c70e79 0xd7411b49bd800e 0x26ec3cd49bf869e)) (q (w 0xb624ddc43f000e 0xa8c160495992b2 0x270e3e3879a9383 0x140a4e2c3270df9) (w 0x17b24e3c6c90b2a 0xa8c17146358c6a 0x8da4e5c6cb1393 0x171a1a8c35106c2))) (q (q (w 0x1d1c3a249cd8b3a 0x1d1e15980c88e8b 0x1bd44e7c2b50d35 0x3a44b649d1899a) (w 0x274e15a823692db 0x1bea4eac0ef1315 0xddc4e549d78dc2 0x2766376869a9397)) (q (w 0x8da48fc6d1123d 0xcd41d349db8de6 0x277e087850493bb 0x1fba4f0c1090251) (w 0x124c2e449e381b2 0x279e31386fa93cb 0x13724f4c6a70bde 0x1cf400349eb8ce6)))))) (q (q (q (q (q (w 0x1a9c37f473d8e7e 0xb1433c84dc8e7f 0x27be039812893db 0x1cfa4f8c4cd1361) (w 0x1dcc3e2473f866a 0x21fc1e0887693e7 0x27de22f86fa93eb 0x64c0f089d305f1)) (q (w 0x27e606584e093a7 0x1a6a4fdc2af05a9 0x75c11b49fd863e 0x251606f894493ff) (w 0x88a500c2990765 0x19d416149bd937a 0x1cfc19a80df1407 0x281635388451082))) (q (q (w 0x1a9c39f83351405 0x1a6a501c0df0e7f 0x88a503c6f30572 0x19cc37d476d8eda) (w 0x1e6c21f4a0989ba 0x282e1a482368f37 0x28361ad834d046d 0x1894349831b12b1)) (q (w 0x283e33986fe92b3 0x1940954a1189b6 0x28564c982c49427 0x93c16b4a178d5e) (w 0x1abc06f82c49433 0x287608382fc9437 0x17ba4f1c0df13c5 0xef426f4a1f8c6e)))) (q (q (q (w 0x1b2c08382e89443 0x5ec0b887f29447 0x289e33a870e944b 0x154c26d49ab9356) (w 0x1ce439b80069453 0x1ce61c48a228e6f 0x1a6a511c55709b9 0x155c2e24a2b818a)) (q (w 0x28be0b885c4945b 0x276a518c0fd0a09 0x63450d49db8c4a 0x162c2e24a338312) (w 0x28de1de84da946b 0x278251cc10b0251 0xad419249e182ca 0x28f606581249477))) (q (q (w 0x28fe368837505d1 0xb86174866f05c1 0x99c321837113e5 0xb9a174c70b0e1e) (w 0x19e417349f38546 0xf742f94a418a12 0x291606d812a9487 0x1bfa523c091014d)) (q (w 0x492524c2c30cea 0xf7427a4a4b819e 0x21342ca8858949b 0x132c15b869a949f) (w 0x21cc0ed884494a3 0x1abc2ab892094a7 0x1b2c4a94a5581c6 0x295e1ba89c892a7))))) (q (q (q (q (w 0x1a6a52cc4c70a31 0xd8a190c3230642 0xa1c1d343198632 0xd8e1a98a0a8647) (w 0xda2505c24f06cd 0x17ba1b2c3650452 0x13e21b4c5f308da 0x5bc1d34a5b898e)) (q (w 0xdf43874a5d8676 0x9c404e4a5f8b52 0xfac2d4850484e3 0x298e06c87f094c3) (w 0x1372532c0b901f1 0x2408f4a678ac2 0x16bc28a4a698016 0x13342d6851494d7))) (q (q (w 0x29be267851a94db 0x51a538c6dd0232 0xd6411b4a738306 0x158437f434b8696) (w 0x259a1acc6a70dc2 0x181a53ac63d0c7e 0x16a44804a778bae 0x18ec1f3860e94f3)) (q (w 0x23542d488f494f7 0x29fe2a484f494fb 0xb6416b83171415 0x2a0634e89249417) (w 0x1afc47f4a838a92 0xbda543c5a9150b 0x2962544c6d70726 0xb41694a598a42)))) (q (q (q (w 0x18ec3024a8b8056 0x12ec34e84dc951b 0x185445b4a8f8ac2 0x1740f34a918c3a) (w 0x1422549c26f05de 0x9ac4c14a9587d6 0x2a5e02a860a9307 0x240a533c6a114cd)) (q (w 0x162c5424a998d86 0x2a762d48a989537 0x2a7e340869705a9 0x2a86340869705b1) (w 0x1a04bc471012d 0x1b4c30344718e8a 0x175c36c860a8e8b 0x2a961b58a869547))) (q (q (w 0x297a553c1e505f5 0xc5c1cd4aa98d92 0x263e1cc898e9557 0xb62117c22f06cd) (w 0xbea556c6b90372 0x2abe15788fb04de 0x140a558c6db11f5 0x2abc5554ab387ce)) (q (w 0x286416c4aab91f6 0x2ad618d869a9433 0x2ade2b0833b1249 0x2aa55cc98f11f5) (w 0x1b8452f4abb896e 0x2aac16b4a5f8d92 0x1b5c55c4aab855e 0xe4c36b88fa9573))))))) (q (q (q (q (q (q (w 0x13e41e881be957b 0x12c421c4abf85b2 0x2b0e2bb84f69583 0x2b1631883cf0bd9) (w 0x1812546c3e71519 0x9342f74ac78bae 0x221419d87f09593 0x23b419d88009597)) (q (w 0x22ec19d87f6959b 0x10fc4e18788959f 0x9440df49c38796 0x1641384ad18066) (w 0x2a4e0c98a9284e3 0x194a568c19115a1 0xedc20546538c42 0x10261db84088817))) (q (q (w 0x101a2ecc3bb0bb1 0xee42694407876e 0xf961da83e489a7 0xf7a285c3b50a15) (w 0xed41f043df876a 0xf8e1da83e287c3 0x79a28ec5250a39 0x64c0f541e78326)) (q (w 0x7a60c981e883d7 0x6ea0dfc191037d 0x6440e041bb8322 0x6f60c881bc8383) (w 0x2af24cbc621132d 0x6444c14abd8602 0x7460c581d09307 0x692156c18d0559)))) (q (q (q (w 0x1fc4ca41a58312 0x25163578944932b 0x287a4d7c6b7135d 0x1adc5214a1f8d62) (w 0x23e636688f89487 0x28fa530c10914c1 0x1b6c4e94a3f822a 0x256633f895893a7)) (q (w 0x28ba569c6cb0e1d 0x1b3454a4ad58aba 0x1d0e3a18006952b 0x1a39dc73b000d) (w 0x1da411140078e82 0x1da63b582228e83 0xab2111c76f0445 0x1e5c21f42ad8ef6))) (q (q (w 0x1dbe3cc843e8ed7 0x10fa3bdc79d087d 0x1e8421f47978f3e 0x13163d384c4887f) (w 0x17523ccc7b30ba9 0x1f243b045d58f6a 0x1d063e487408ec3 0x1d6a3b5c7c90ed5)) (q (w 0x1f2c39d475b8f96 0x1da63e587688e77 0x1d723b7c7cb0edd 0x1f1c3b2475d8f8e) (w 0x1e263e387888ecb 0x13123c8c7c70f21 0x1f1c3cc44c58f8e 0x1e3e080068f33))))) (q (q (q (q (w 0x1dea111c7c10445 0x1ec43a9477b8f82 0x1d5e3d887568ea7 0x1e4a3c5c7b10f15) (w 0x1ec43d247938f62 0x1e7e3d887ac8f3b 0x1e5a3a1c7b10e85 0x1e143a647978f62)) (q (w 0x1e16454801a8e9b 0x6a224c4490035 0xed400d43b98772 0x1e8640c801a876b) (w 0x6a1dbc3b70035 0x110c00d43bb8776 0x113e227801a8887 0x6a3d2c8470035))) (q (q (w 0x227400d47a7914a 0x1ec644f801a8f5b 0x6a3d9c8890035 0x22b400d47b59156) (w 0x1f1e450801a8f83 0x6a3e4c8750035 0x228c00d47cb914e 0x211e42f801a9033)) (q (w 0x6a3ebc7d70035 0x64229401b8fea 0x1fd640d84528033 0x114a007c00f08a5) (w 0x20dc3fa4015802a 0x1e1641b878488a7 0x1e822ecc1970bb1 0x65c1dd47a1830e)))) (q (q (q (w 0x17560c785d48777 0x1e923ccc18f0f31 0x20bc3d347a59016 0x1eb640f87ac8f4f) (w 0x1eca3d8c8230f61 0x20ec3da47b3902e 0x1f0641f87c08f6b 0x1f223e3c8270f8d)) (q (w 0x20cc3e547c99026 0x1fd641588188f97 0x1f5a40cc80f108d 0x1fac00d47cf8f9e) (w 0x1f5e4e982f48037 0x17d240dc16b1399 0x247a41bc7030c4e 0xcd4402484786ea))) (q (q (w 0x186445a485f8666 0xa944de48758c3a 0xb0c0ce8889854e 0xf4421d489d857e) (w 0xf5421d489f8962 0x45417248a18962 0x1b6c30548a386ea 0x702453c1db114b)) (q (w 0x7744ca82130492 0x28641b382d69153 0xb0a455c6930de6 0xacc16c48ad8546) (w 0x263c4bb49d3835e 0x2b661be83a295af 0xfb439e4adb8666 0x2b7628385050986)))))) (q (q (q (q (q (w 0x2b7e2d385a10f2d 0x2b861be8375110d 0xabc571c1ad05b1 0x185c4744ae58d6a) (w 0x185c43b4ae7917a 0x19fc4554ae990fe 0xcd419d87ee9157 0x1a7434f88e695d7)) (q (w 0x2bbe1ba887695db 0x2bc6430861710d1 0x2bce47386171175 0x23da57ac6450bed) (w 0xccc47b4af78676 0x2bee0ed860695f3 0x1b5c2eb8afd8c8a 0x2c0607e851a95ff))) (q (q (w 0xb52581c327074d 0x12f44dd4b05806e 0x36427049bb897e 0x2c264c982c2960f) (w 0x1712585c1010e79 0x41c1724b0d8b3a 0x2c460838124961f 0x1ec24c8c58f1321)) (q (w 0x3540954b1381d2 0x2c5e2c885c4962b 0x138248cc1071231 0xaac1724b1988be) (w 0x49258ec1011637 0x2c5a58fc0d101fe 0x152c26d4b218a96 0x2c962c785c49647)))) (q (q (q (w 0xc044fd4b278a96 0x2cae33c82e49653 0xd1e1a382230f01 0x2c92003c0070ea1) (w 0x41c09447518a9e 0x2cb619b83a6964b 0x2cbe1c4859d0e25 0x1ad42c280f309ed)) (q (w 0x243e1fa890e9663 0x1d0a599c5811299 0x643d94b35819a 0xb8a59bc00f002a) (w 0x543e04b398cea 0xbe259dc8f3001e 0xe0c3874b3d8602 0x2d06374859d167f))) (q (q (w 0x1a45a1c1050251 0x2c2e0858b0a968b 0x4a25a3c0770251 0x46c3e04b019602) (w 0x2d2e2aa85c89693 0x171a3bec77d0685 0x148c27b4b4d8b36 0xe925a8c0f3169f)) (q (w 0x1b9437f4b5386f2 0x24be35d892e96ab 0x2d5e12f82610e19 0x2d6612f82610e25) (w 0x1e8a5adc0cb0255 0xabc18547a38ede 0x127a5aec2d305b6 0x2ce45ab47a38f46))))) (q (q (q (q (w 0x145259cc25f04ba 0xb5a5afc6d907f6 0x14625b0c2af0602 0x1ed25b1c4c70a46) (w 0xb825b2c11b0232 0x1c0a5b3c25f04ba 0xcb45aa4b69847a 0x1e00380e696ab)) (q (w 0x4aa5b5c1650b89 0x26ea5b6c06f01ba 0x2dbe26e84e1078a 0x2dc61ab83551009) (w 0x2dce35a835716c1 0x1e6a3bcc73d0ef1 0x3fc39d4b75892a 0x27ea5bbcb450252))) (q (q (w 0x2de618086b506ae 0x21ca04cc47b0131 0x2df64428b7b8e5e 0x1eac06880cd0acd) (w 0x2dfe3cd877b0e7a 0xb1a5c0c4c7169d 0x226a5c1c3710dd2 0x2e1e3908b858e5e)) (q (w 0x2e1c44c872911e9 0xc045b882d29713 0x2e3635d88c89717 0x19145c7c3fb0c09) (w 0x2e4e26384fa9723 0xfec5cac4b50869 0x2e5e45e88ef0fce 0x16642e384790e15)))) (q (q (q (w 0x2e6e1b883a29733 0x2d4635d84c716a1 0x171a59ec2af1679 0xec1da4b9d88f6) (w 0x2e8603b812a973f 0x2e8e196836f0745 0x13dc1fe80ed0f4d 0x131c291851b125e)) (q (w 0x32c5a788b4974b 0x131c094812500ee 0x6400a87a6969f 0x9045b44ba7801e) (w 0x2ea6322871e96d3 0x2eae26385231281 0x2a120f8c1f105cd 0x1ad45c64bad8b3a))) (q (q (w 0x2ebe36e8b3c971b 0x18325d8c0f50f69 0x13ea5d9c6d50c8a 0x1c3a5dac4c701e6) (w 0x6445cf4bb786d6 0x2ee60a88124973f 0x2eee07e858b0a2d 0x5442e24bbd8b8a)) (q (w 0x2cde44b8b36977f 0x1c7a5e0c59d1195 0x1efc3214bc38dbe 0x2f1e374870c978b) (w 0x16225e4c10705cd 0x2e925e5c4f908d6 0x2d3e35d8b4f01fa 0x241a5d2c019076d)))))))) (q (q (q (q (q (q (q (w 0x18b25e6c45708b6 0x116c5e7c7970f72 0x2f4e3e2864297a3 0x2db45a28b1f1379) (w 0x26f6141827f1746 0x2f5638f8a930a3d 0x20b439089bd11cd 0x2f5e37b8734937b)) (q (w 0x1d3c04c4bd98b7a 0x2d145bb81550b8e 0x514096859d06fa 0x1ad41af8b5d15a2) (w 0x3643ff8bd911ce 0x23a45b6812b0196 0x7ec143827f137a 0x2d3c461882d03da))) (q (q (w 0x185447186d91126 0x171204cc61910ea 0x1c8447341fb8aaa 0x2f542c581fb0e9f) (w 0x1914302868f0d2a 0x2b4636c81ed1766 0x2b445bbc9b711d1 0x1b645a788c30132)) (q (w 0x21d430a88e307f6 0x145204cc6191126 0x2b462638523146a 0x26f45eccb0d11d1) (w 0xfec36c8ad11186 0x21d430c861511c6 0x1a5451a8bd4937b 0x2ecc32286050d1e)))) (q (q (q (w 0x26f45bb86d903da 0xfec44980990a92 0x21d430c861511c6 0x155439788e68133) (w 0x28d63948bd8937b 0x1b645a788c3137a 0x26f42a48a34937b 0x186430a88e30132)) (q (w 0x1bfa04cc16510ea 0x191430349bd8dc6 0x2b461968b9a946b 0x2d3e13f82830ee1) (w 0x181a5bbc37b0749 0x233a5cdc64903c2 0x1f1a04cc0990c32 0x234c00c800f002a))) (q (q (w 0x1c44363864297ab 0x1a543024bd98e1e 0x2f6e1fd86450a3e 0x2a4c5eec68f0e3d) (w 0x19145d98bdb0c0a 0x2afa549c3fb0db2 0x1aec15980ed1432 0x46c28d4abf925e)) (q (w 0x2f625d9c6dd07fa 0x259c3de83710dd2 0x12f426d476f8ede 0x1c4c33587108f7b) (w 0x1c4e37787068e23 0x2f66172867512a5 0x1aec1aa80f316c1 0x148c2638b5e97b7))))) (q (q (q (q (w 0x2f7e1fd843896bf 0x13dc27c846b07c1 0x2f8e00580ed17c3 0x2f9626d85df0df5) (w 0x18325f3c59d11e9 0x133c28f4be98c92 0x2c7c5b6873c97d7 0x545cf4b6d968a)) (q (w 0x2fbe2ae85c497db 0x2fc62cc858f0f2d 0x2fce2cc858f0f35 0x2cea591c4bd1645) (w 0x26aa59dc8f30032 0x18ec38849ab8d96 0x2fde24d85c897eb 0xa3e14b828f046d))) (q (q (w 0xb5224ec49d0b8d 0x182a5fcc1950322 0x22125fdc51f0d2a 0x3d400d4bfd8aaa) (w 0xd545fc4bff81e6 0xff45d24c018fd6 0x1b2c5ec4ba587ea 0x300e07683b697b3)) (q (w 0xe9a602c4c7125d 0xfec28b4c078672 0xf9421b4c0981fa 0x3b45ff49819302) (w 0x2f661bb8bd897ff 0x182c302827303cd 0x176631185d89817 0x303621c802f0861)))) (q (q (q (w 0xb5a607c0ed09f1 0x1442194b05960a 0xff408d85169823 0x305626783b89827) (w 0x305e0798a0d05ad 0x3066428830310fd 0xe925a9c28116a5 0x306e1ba8b6796ce)) (q (w 0x41c0c5818d05cd 0x307e20a8128983b 0x3086083837505c9 0x1ee25a6c4951699) (w 0x308e31683cb0f16 0x309626e8247004e 0x1a9431483c5120d 0x18a60328210878b))) (q (q (w 0x1b3c1b981cd05c5 0x2c2c0e782e6984f 0x30a63b8876d0e86 0xbda615c27d0429) (w 0x198a616c1d30732 0xa141d34c2f8c8a 0x30ce0e982f69863 0x85a61ac5b30a29)) (q (w 0x1b545c84c37835a 0x41c1ba82e09723 0xf2406e84e09873 0x30a63678c289877) (w 0x101a61ec3350df9 0x30fe02f84870a26 0x1712620c0c10265 0xf440df4c438b2e)))))) (q (q (q (q (q (w 0x12760bc849c988b 0xe8a623c1751459 0x3f417a4c4986ee 0x313602b809c9897) (w 0x140a627c4870815 0x15dc27a4c518b16 0x2a9e36d8aa698a7 0x2a5a62ac6270be1)) (q (w 0x167456a4a9780a6 0x9cc30081e898af 0x165c54c4c5980c2 0x317608a8a9898b7) (w 0x212462fc61310a5 0x31161e98c4498c3 0x17ca5f2c6e117c9 0x1b0c2834c639542))) (q (q (w 0x1cdc3c383ca98cb 0xb6450c81be8f0f 0x31a626484fa98cf 0x31ae31981b50bdd) (w 0x171a636c5551501 0x31c60b58c6f8b2e 0x23fa639c5d70bdd 0x131c28d4c758d92)) (q (w 0x31e607487a498ef 0x7a2583c3c1160d 0x4342384c7b80ba 0x1e6c21f8add0206) (w 0x31fe3ae879a98fb 0x2162640c4c709e5 0xf442794c838b3a 0x14844ba4c858a4e)))) (q (q (q (w 0x260e1c6898292eb 0x27ea643c1091539 0x3bc55649839306 0x322e08d8c769913) (w 0x171263cc0ef18f1 0xe9a646c54d0b1a 0x255a647c33916d2 0x14dc26e49578dc2)) (q (w 0x63417145378a62 0x1b141724c918316 0x175c34d4c938546 0x13cc01c84f6992b) (w 0x32660b885c8992f 0xb4c16b82b3173d 0x327606b81249937 0x5ec0924c9f82e2))) (q (q (w 0x326e64d84fa9943 0x311a4a5c0d91295 0x165c5174ca38b2a 0x13d2652c55d145f) (w 0x13da653c0f107a6 0x1812654c5190cfa 0x6bc1074cab87ee 0x32be36c8b8e995b)) (q (w 0x146a4e9c6b913a5 0x94c0dd4cb18db2 0x250636c89409967 0x83a65ac3d109f1) (w 0x1c1a65bc29b060e 0x2a265cc6b30b0a 0xd041614cbb82fe 0xa8c6104cbd81ae))))) (q (q (q (q (w 0x32fe2eb89ae9843 0x2c3a660c17b0b89 0x11ac27c4cc38546 0x2f2c27b4cc589ee) (w 0x331e14383a49797 0x330a664c6e112a5 0x33363658ccb8712 0x333e28a805f0a31)) (q (w 0xdd4668c16b0749 0x335631785ee99a7 0x4a266bc3df0be5 0xf442f64cd980ea) (w 0x33762ca8cc899b7 0x337e15186a90585 0x2cca65ac6b71969 0x2cce26385230d66))) (q (q (w 0xb8248bc6c5122d 0x128c21d4ce18386 0x33960658cb499c7 0xcec673c16f0745) (w 0x33ae0ad812499d3 0x33be07e8ced81b2 0xe8a678c4a90ba1 0x33d61ba8cf382c6)) (q (w 0x25ea451c6c51145 0x1cc0954cf78196 0x33ee26584f699f3 0x17ca67ec4cb1969) (w 0xddc1d04cff8bae 0x30863628c209a03 0x1832681c3f70861 0xb92682c6d907f6)))) (q (q (q (w 0xb02683c2a306ee 0x24c0554d09866a 0x2c32686c4af1a17 0x26a42e44d0f82e2) (w 0xf4421849a98256 0x17c2688c3f50946 0x5d41d14d138332 0x345e0f386069a2b)) (q (w 0xe8a68cc55509b5 0xf446404d1b82d6 0x34761b582fe9903 0x17b268fc4cd0a31) (w 0x32cc2f64d218d2a 0x32ce34186950be6 0x140a691c4b10875 0x76c1094d258b2e))) (q (q (w 0x25964b2871e9a4f 0xbfa49bc6b1126d 0x1acc2794d298dba 0x76c17d4d2b8aee) (w 0x34be15082c29a5b 0x1c1a56dc15d15b5 0x1ae416c4d318a92 0x5ac1d34d33855e)) (q (w 0x34de12881ba9a6b 0x34e626881310191 0x34ca69dc30305ad 0x84a69ec303035e) (w 0xcd41d14d3f810a 0x350e04184329a83 0x1ec26a2c91b05cd 0x231c00a800f0032))))))) (q (q (q (q (q (q (w 0x14642028c149a8f 0xb5260ac6d90a2e 0x25726a4c1af0562 0xa3410a495d8516) (w 0x1b6c17b4d4b83ae 0x353e25d85089a9b 0x10ec24480550815 0x1b4c3024d518862)) (q (w 0x182436c84069aa7 0x14c421f4d558c0e 0x1b645d54d5788c2 0x273e36d89ce9757) (w 0x356632286d30c19 0x1fca6adc03b0375 0x175c4534d5d86be 0x8dc1a887129abf))) (q (q (w 0x34c07284708e27 0x358e2aa8a109ac3 0x43c368891b05c9 0x32760ad8c9c9acb) (w 0x3202444c8890585 0x133461a4c818d6e 0x5a42e34c358daa 0x35a608485069acf)) (q (w 0x25326b5c4bb0d86 0x914381494d8aea 0x14226b6c33f0582 0x35be08b82e7009a) (w 0x266a6b8c47507e5 0x34226b9c3770b2a 0x20343548189031a 0x1afc1be899a9aeb)))) (q (q (q (w 0x17645154d778b52 0x30ce1c88c329457 0x2b8a541ca8309f5 0x25aa571c6bb01ea) (w 0x574092496b8236 0x30162918c0482bb 0x1e825f7c17517dd 0x17644fe4d7983b2)) (q (w 0xb440d381af046e 0x20e24fec835030e 0x205416a86b5156e 0xe5c1c68317107a) (w 0x2ade3508303055e 0x20a42928b071039 0x162c2ce88250a32 0x2af441e8a85150e))) (q (q (w 0x20e42b08ce9102a 0xdac35c86b5105a 0x5bc5094abd8fd2 0xd8c1258815042e) (w 0x2adc11b8abd05aa 0x3a441087e913fa 0x20d40c380ed017e 0x76c47d8aaf0196)) (q (w 0x27f618182af05f6 0x92c58286831579 0x1fa410b8ab7046e 0x6b4077802b1042) (w 0x7644fe87a115c6 0x61c17d8aaf11f6 0x27f618182af106a 0x284e0d6802b0425))))) (q (q (q (q (w 0x263c40a8d771079 0xb4416781a71306 0x1444128213042a 0xbbc50987a10236) (w 0x3f41818835030e 0xa6c40a42d18172 0xac3f4821702ba 0x1743d081ad01de)) (q (w 0x3f405c82d105ee 0x32c18182af13fa 0x260e308882c85a3 0x14410989fd835e) (w 0x2e41798a130f42 0xb4436d88310606 0x2ade2ca8d669427 0xb4436d89fd1061))) (q (q (w 0xd8c1c8898c93fb 0x20d40c389fd05aa 0xb4433e8303055e 0x4246bb49fd9426) (w 0x27f455ec8151427 0x1b5c36e883d104a 0x36454742d185a2 0x1aec515811e93fb)) (q (w 0xbdc410805d03b6 0x4941b580d912ee 0x256450687e90746 0xabc41a8187064e) (w 0x13fc1688d3d0606 0x20f436b81630212 0x30408f49599426 0xbdc19281d912ef)))) (q (q (q (w 0x69c55c898f046e 0x256416b82d30cfe 0xc0c1578835030e 0x20f436b84ff05a2) (w 0x20f436b8c2d1426 0x256618182af1426 0x9ac3d081ad041d 0x74c55782f70232)) (q (w 0xabc36e830312d6 0x49406c87e89457 0x6b441082d3141a 0x4643d0816315c6) (w 0x25ac41a818701fa 0x28ac15786dd0606 0x2a3e1688959104a 0x20e46748a0d0fd1))) (q (q (w 0x6b45728ab985a6 0x28ac1688835030e 0xc0c54788fb06d6 0x2b964ac88250dba) (w 0x28640d386b51571 0x133c064831d046e 0x23ec1b58ae50f42 0x1b744b58a2b151e)) (q (w 0x20d40c38959104a 0x25661688303055e 0x23ec17b80c11af1 0x69c11b838d064a) (w 0xb4c33e867f035a 0x20d40c3836305ae 0x20541688303055e 0x260c4184a2b92b2)))))) (q (q (q (q (q (w 0x28ac1c881d31a9a 0xb4469e8959102a 0x29da168c2af0606 0x58c56c495983c2) (w 0x28ae0b181249307 0x29de16886151011 0x1864416864912b1 0x202453b88310db6)) (q (w 0xfec5514a7785a2 0x186440e882d151f 0x1e443df4ab98c3a 0x20e449c882095cb) (w 0x2092583c69d0d42 0x1afc361883d1722 0x133c4ec8018985b 0x17bc2f68b9f079e))) (q (q (w 0x167441449d98c5e 0x12e42c585150a4a 0x20e4370867b0e16 0x20f431d864713b2) (w 0xfec5c881e50c0a 0x63c41a818d1572 0x175c6168b070db6 0x18544188619105a)) (q (w 0x279a4ecc61d103a 0x321455cc5ed0a92 0x1654410882907a2 0x19ec38584b90976) (w 0x18ec322883d0dc2 0x35de2eb818f031a 0x1e8411b86f50031 0x17b40dc81b50c62)))) (q (q (q (w 0x12ec41083d1135e 0x61c0c686df0cf6 0x2c1c53b818f106a 0x181c0f28c2d0d72) (w 0x20b42eb860507ee 0x187440e86db0c32 0xb4440486151062 0x35ee2cb88289af3)) (q (w 0x140c370883d0e4e 0x35e434d84b90cf6 0x6346bb860507ce 0x30b458386db031e) (w 0x207430a88310bae 0x1ae44ec88250c3a 0xb444048619105a 0x34c426d4c2d855e))) (q (q (w 0x208437784bb1a63 0x6d41de83d1046e 0x26fc31785ef0bda 0x27644128c2d1072) (w 0x29dc1578835030e 0x20b42eb86b9160e 0x207430a88310c32 0x61e16888090c3a)) (q (w 0x492168c5571a1d 0x251c28349d982ca 0x29de2eb8b90928f 0x1e82583c11505cd) (w 0x30b600780150032 0x61c40886c51839 0x30760da8a1e830f 0x16741c4891715a5))))) (q (q (q (q (w 0x148c65a4ad3820e 0x175c5c74d0f898e 0x32461c48c90971f 0xf7a6bbc1a7041d) (w 0x16543854d7988da 0x15544904d7d8dc2 0x2fa60eb8be89243 0x2afa6bfc0fd0a3d)) (q (w 0xd246a44abf8996 0x4aa6a4c3070d72 0x12242034d8182da 0x61c6ba4d838c0e) (w 0x160c2b88c2c9aeb 0x10ac4cf4d85906a 0x20c440481db114e 0x1adc41686110c32))) (q (q (w 0x361e27d84f50d02 0x10b4453868109ed 0x20240ed899f084a 0x20b430886191062) (w 0x18326c3cd8707a2 0x20240ed83f70c8e 0x362630886191062 0x1ca431d8d7d1079)) (q (w 0x1854404829b0cc6 0xf442f685d71062 0x189c6c4882d0d6e 0x361441484a30df6) (w 0x12e46c385490af2 0x35d440a818f0cf6 0xb1406b87e90196 0x20340c4818d0d52)))) (q (q (q (w 0x3626410881d030e 0x362e35b83d109f5 0x8543238a97080d 0x76c6af829b0c0e) (w 0x20c441688090bae 0x103430986170c3a 0x36366c188a6952f 0x205427f8a971b11)) (q (w 0xf4455c4a979aea 0x2074308882d1b0e 0x1a2436d88310c26 0xb140658a970cfa) (w 0x19ec25c88210312 0x63c0c3880d0d52 0x2a5e6ba8815031a 0xf446c585d71571))) (q (q (w 0x2074418882d0d6e 0x1aa430e86150c32 0x20240658187101a 0x62454b8305058a) (w 0x1aa433d84b91042 0x6340c78187101a 0x204254bcd75102a 0x6340c58a97160e)) (q (w 0x2ae60b28c42952f 0x2052583c0cb0589 0x35ea621cd750e52 0x19cc08485070e56) (w 0x35d440a86e1107a 0x61c4068a33152e 0x61c519880c8e57 0x28de2a48a36952f))))))))) (q (q (q (q (q (q (q (q (w 0x35ee0c4818d0589 0x19ea6c3c187101a 0x63c0c684c10dce 0x63e0c3880d0d46) (w 0x33026c4c4590acd 0x1cc441c4d8f8b2a 0x16545b54d918e56 0x284c40a8d911052)) (q (w 0x36560b285c69b27 0xd143c1879f1b12 0x2a5c39582210436 0x61c40680d70b2a) (w 0x11d433989c68437 0x1ea43b582219732 0x5ec2e38d8908b2 0x35c0c782c10436))) (q (q (w 0x6240c685951b0e 0x20343518a970e56 0x25620c7cd93030e 0x364455e421b8db6) (w 0x24220c7c18f1052 0x1c8441e479f87ce 0x1b0c3958839031e 0x1cae3628a56831f)) (q (w 0xb9a41ac8351859 0x1a8c6bd49598d8a 0xf7a52bc187101a 0x28cc4104abd8076) (w 0x61c4068585185b 0x1acc2908ac29af7 0x18744044ac3898e 0x20c45c88afd103a)))) (q (q (q (w 0x1b5436286c11022 0x20426c8c18f104a 0x364441e4d939792 0x1c8441c4d918d7e) (w 0x10046af4d979886 0x1bb41eb8811106a 0x20543838b93135a 0x62c3978d7b0c5e)) (q (w 0x1adc0c78825031a 0xadc01687a0906b 0x143c17d8215041e 0xc146af81db080a) (w 0x364c0c788250db2 0x20f441a87350536 0x20b42eb8d911b2e 0x62c30986171062))) (q (q (w 0x148406582c1064e 0x63c4128a331042 0x202416280d70fd2 0x6240c686a30c3a) (w 0x32420c5c187101a 0x148c61648358d7e 0x63c412818b103a 0x1e820c5c187101a)) (q (w 0x76c08c899f010a 0x20b430888311756 0x62c40e8cb51766 0x209441084c7060a) (w 0x10046c247a1831e 0x20b435b8d5f09ee 0x2094263818b0c2e 0x184c4184a33831e))))) (q (q (q (q (w 0x37c41087a11466 0x268452b87e90196 0x61c40687331052 0x25f23d0c8390dc2) (w 0x35c3f487a11af6 0x20842638a570196 0x20940c3880d152e 0x20423d0c18b031e)) (q (w 0x20e23d0c7a1106a 0x1fa42638d7512fe 0x32c54b80d71042 0x20540c5818f104a) (w 0xb140c3880d0f42 0x20343518189031a 0x2a5c4104189830e 0x6360c78825098e))) (q (q (w 0x1fa44bf8c431071 0x1a8c6c380cb01ae 0x6340c4883d0316 0x2a5c4108187101a) (w 0x361c2638ce48313 0x20744168a971042 0x624404861d0c32 0x63c41286a30316)) (q (w 0x32020c3c187101a 0x149c44f41898a46 0x63635d8bb48317 0x32120c7c6d315f9) (w 0x1b7464547a18d6e 0x202636e896a8fd3 0x2cba406c5231a21 0x1bac45548118d96)))) (q (q (q (w 0x207635d8be2902b 0xf12410c017157d 0x59c5a943c58abe 0x20a600488a8904b) (w 0x2842416c6af1611 0xddc4d548318d4e 0x20e63658b38906b 0x283a41ec6bb182d)) (q (w 0x1aec64d46678cce 0x22a63618d4e913f 0x2f32455c6d11add 0x1b446a2496b8d4e) (w 0x251e364894692fb 0x35ca4d0c6d31751 0x112c2dd49ab8d96 0x1a2430645b78b6e))) (q (q (w 0x132c40e45bb8c12 0x18363648d7c8c13 0x22b240ec07f1051 0x157c4b548298d46) (w 0x10dc01c8980915b 0x185430c88e292d7 0x1f7c30887e09467 0x1f8605c8a6e8fbf)) (q (w 0x10fa52bc19f12bd 0x2cd2537c54b0aa6 0x2fb254bc18701aa 0x2a446304abf8032) (w 0x2c2635182c295fb 0x1e1a597c1a30589 0x1e743dc4787830e 0x130c0818508966b)))))) (q (q (q (q (q (w 0x2d4e35682c49673 0x1de60c387790511 0x2ea6187831105c5 0x2e9a5dac10f024d) (w 0x1b5c34d4ba791ca 0x141a5f1c6eb179b 0x186442c4bed8206 0x300e07a8c02982f)) (q (w 0x13ec616c42309ed 0x133428f4c439806 0x154426d4c618daa 0x61c2388787087e) (w 0x44c15582e69903 0x157c4fb84da8557 0x3216087897c93ef 0x235a0b9c1730b91))) (q (q (w 0x221a645c59d0b2e 0x21ea648c6bf0d8a 0x1f9264dc6c30d8a 0x1712672c7cd0aba) (w 0xe244cd4d119916 0x1f324cdc1150b52 0x1c1a0afc15f02d2 0x14846954d458afe)) (q (w 0x34ee1578d3a9a57 0x1822618c1771861 0x145a6a7c0ed13a6 0x29b26b7c05100aa) (w 0x350a6b9c6d907f6 0x167c3854d4387a6 0x16a44a34d758dce 0x16842834d7b8212)))) (q (q (q (w 0x245c38645a18212 0x35f63ca83f2922f 0x61c2cf85a512cd 0x242e152890a9b0b) (w 0x361e340869509f5 0x4246c8c1630251 0x171c22c85c49b27 0xba60c382e89b2f)) (q (w 0x227253ac18714e9 0x61c39b489d830e 0x1cee0c3873a8e6f 0x11c24ddc1871375) (w 0x61c39e4471830e 0x1d0e0c387428e7b 0x1dca3b8c1870ee1 0x61c3b64773830e))) (q (q (w 0x1d060c387408edb 0x88a3b4c1870ed1 0x61c56e4223830e 0x2dbe0c38b6e95bb) (w 0x259a3b7c1870edd 0x61c5a74967830e 0xd1e0c38346969f 0x2dfa5b6c18716d9)) (q (w 0x61c0034b7f830e 0x2c2e0c38b0a800f 0x31f2614c1871851 0x61c4444c7d830e) (w 0x61e0c38d609113 0x1e926b0c49512cd 0x19bc5134d9981d6 0x1d0c3b381d08cdf))))) (q (q (q (q (w 0x21fc3088880944f 0x36763bd87aa9b37 0xdf468d4d9f9b12 0x368e3a187709b43) (w 0x1efe321873d0f7d 0x23e44e3847f07da 0x1e8c142896691f3 0x369e2fb82fa9b4b)) (q (w 0x198a6d4c5d715f5 0x1d226d5c2530492 0x1d7a3a4c0790e6e 0x1c426d6c1a50e86) (w 0x543fa4daf8b2a 0x36c646e8019001e 0x14626d9c471087d 0x36d626786dd0232))) (q (q (w 0x36de10a802d041d 0x36e635f86c111dd 0x158a4ffc19313fd 0x36b22b1c76b0f52) (w 0x1ea616082c3004a 0x140a6ddc1b70be1 0x36f635f85a507d2 0x58c6dfc1090249)) (q (w 0x370e082873c9b83 0x182a6e2c30313f5 0x371e36c81dd080a 0x37262c9858d0f35) (w 0x190a6e5c6c91321 0x38c5244dcd84c2 0x263c38f4a498ac2 0x37461df8db29b9f)))) (q (q (q (w 0x3302696c6db1a59 0xac2194dd38aaa 0x2b8a6eac3d309ea 0x3d427d4dd78606) (w 0x16a46b44dd98d76 0x183a6edc6c91ad3 0xa6c42a4ddd83b6 0x17ba6f0c6191bbf)) (q (w 0x215255ec5ed157a 0x379614d8de38c3a 0x188c30f84471579 0x36a636d8da8957b) (w 0x336a6f3c55509b9 0x336e311861f0d6e 0x2bea6f4c055080d 0xf9c2dd4afb8db6))) (q (q (w 0x181c03086049bd7 0x37be31186211bdb 0xfca5d3cde1174d 0x2c123c8c79b0f22) (w 0x17226f0c67d0d1a 0x18546ef416982d2 0x37c60b0812a9bbf 0x37ce0e4810705c1)) (q (w 0x23fc6fac5a314e9 0x5840944df78e1a 0x37ee06f81269bf3 0x32126fec2f71105) (w 0x31ec17c4dff8392 0x336c45c4c7b85ee 0x131c36e869a9c03 0x266a701c6230c4a))))))) (q (q (q (q (q (q (w 0x16546424e058d86 0x18140e186d911a6 0x381e31186210b76 0x70c36d87391105) (w 0x23cc31185bb0c0a 0x382e0e187389c13 0x28c26bec4711af9 0x200a518c2ff07ce)) (q (w 0x2e9a706c8f11972 0x43c45488c719b6 0x16ec36d83e71106 0x22e465788d30c0e) (w 0x23ac31086231bca 0x111c22684511bbe 0x11342288ba69c1f 0x33dc16b4e11888e))) (q (q (w 0x17b446381bb077a 0x247088cdb0bde 0x19f434686db03ce 0xeb430f82310456) (w 0x22e465788d3075e 0x23ac31086231bca 0x17ba115ce0f1bbe 0xa843428a1b0332)) (q (w 0x3f459e82f910da 0x187c66d88c71152 0x18141f38caf11a6 0x79c5d386230c42) (w 0x8c4707822b1bde 0x379445c83a9075e 0x11342288ddf11d6 0x43c520422b888e)))) (q (q (q (w 0x70c0ed83e71106 0x234c36186070c0a 0xea63108623195e 0x220c3698e0511e5) (w 0x234c11583a90db6 0x188c6f288b9195e 0x8ae6ef88eb0c42 0xeb62f78d5b0bd9)) (q (w 0x141a1d7c58b1201 0x284c47944518226 0x240611588970e4e 0x234c1fd861d1171) (w 0x240642a8901174f 0x38224cdc99b11a5 0x240648086210e4e 0x2f6267bc36b19a1))) (q (q (w 0x234c5ecc595022a 0x1b6c36c88f31106 0x188c31086051aa6 0x8ac44b890111ba) (w 0xe405d83b69bbf 0x345e2028d169bcb 0x240446e827d1371 0x26e6479822b112e)) (q (w 0x231c66d861911c9 0x165c20385030976 0xf9c22684ff0d86 0x26e45d386d31bde) (w 0x215448088dd1bbe 0x26e60b189b69203 0x36ca5d3c0771b25 0x25442f74ddf88ee))))) (q (q (q (q (w 0x187c11a823111ca 0x188457d42358c46 0xddc66849518c46 0x9f447989511106) (w 0x2404115889711ba 0x37be33782e295f7 0x2bec3698cf70e3d 0x9f4310862511ba)) (q (w 0x1e1257dc22b112e 0xb4c40180ef01d2 0xdac1d083270676 0x1b4c391871f11e2) (w 0x225c13e86210c4a 0x80c0ee8afb0456 0xb8267bc90103fa 0xddc6f783a5029a))) (q (q (w 0x9f40e18cf711e6 0x33de11588970d8a 0x2cae0878b2b1251 0x1b4c36c899b11e5) (w 0x188c3108cf70c0e 0x19f46a2499b8d8a 0x70c47888030c0e 0x272419383350666)) (q (w 0x187c31086250742 0x225c362827d0c46 0x1b4c38f48038456 0x18941b5837711e6) (w 0x200c4364cf78c42 0x225c67b8afb1336 0x131c69548038456 0x2bee0b183a49337)))) (q (q (q (w 0x8ac44b827d1371 0x23cc0b1896499ef 0x9f4310862519ee 0x220c11588970db6) (w 0xddc4bc48039006 0x1af44b2c6d311e6 0x234c4a886071106 0x188c3108061080a)) (q (w 0x162c480822b112e 0x23724bcc3e71006 0x200c13e85b119a6 0x37ba669c22b112e) (w 0x334c67bc8f306ee 0x162c11588970d8a 0x188c30381c31006 0x220a669c6d90c42))) (q (q (w 0x25e42038cd312a2 0x37724bcc901089a 0x334e31186210db6 0x33da695c6210b75) (w 0x70c3028d530d7a 0x188466988831a56 0x240411588970c46 0xea2669c8030b16)) (q (w 0x240466989790c06 0x33dc4b2860699ef 0x254446988830da2 0x334c1f3897907f6) (w 0x188448088030b16 0x200e11588970c46 0xe92480c29d0fc5 0x8ac44b827d02ee)))))) (q (q (q (q (q (w 0x8ac44b837d1202 0x23ac30882349203 0x38324b2c67d1006 0x18941938333066a) (w 0x211c44b49798c3e 0x220c4b2886d0456 0x23cc36a86d711a6 0x28dc38348479202)) (q (w 0xa841518dfc9203 0x25960cc82090582 0x231c51bc0df1059 0x17bc2f886b7077a) (w 0x187c1d0836b12ca 0x8ac44b827d0c46 0x334e06f84e092cb 0x17b438383bd0a92))) (q (q (w 0x25e447888c70d62 0x18944b28327066a 0x1a8c42386230c3e 0x2392312c22b112e) (w 0x23ac31288478c22 0x184447546259006 0xabc17b49659006 0x239435c823499ef)) (q (w 0x2bee1b58afa846b 0x189443689650469 0x184c70088e48c4b 0xcc43b949658c22) (w 0x1a1417b4d2b8652 0x200c30a88ea9a8b 0x37f61be89569bbb 0x2a12700c6b70bdd)))) (q (q (q (w 0x38362c58e0986fa 0x18963128ddd10a9 0x21b26eec4710f29 0x25ec2f780df0a16) (w 0x187c22388c707ca 0x23921f2c3bd0c46 0x1a8434f88c719b6 0xdac07e82fe888f)) (q (w 0x383e3ae876c8d3f 0x384637185510df5 0x7a2625c36b1895 0x17ba102c053040a) (w 0x1894311861f03fa 0x38561be88fe9c27 0x215270bc6131171 0x1dcc3e24e198c2a))) (q (q (w 0x38762938ac09c37 0x387e401896511d5 0xe82710c1fd0be1 0x1e1419a811912e6) (w 0x18447881eb0816 0x228433e86850d62 0x80c709886d1582 0x215447282351172)) (q (w 0x113430a86110c26 0x8c4312820504fa 0x8ac44b880311d6 0xf541f288d28407) (w 0x22e40fe8e210a4a 0x1844309885511ca 0x200c475861f0c2a 0x23741018e1f0c4a))))) (q (q (q (q (w 0x23c419a8d628407 0x388443686b1077a 0x185442a82351c26 0x23ac312861f0bb6) (w 0x387c46386a11006 0x211c11588970406 0x280a101c80311d6 0x1b8437e42058aaa)) (q (w 0xf961bb87108457 0xafa312c54d14e9 0x31040a247858332 0x36c0678c289007) (w 0x22861b58bac908f 0x8524b9cb0b0ed9 0x80c1d484290c06 0x10a430b88b88853))) (q (q (w 0x1f8a214c307046a 0xfec25a88d3156e 0x16544ef46038926 0x6644a288c693bf) (w 0x187c2f685f10d6e 0x90c3b64ab78c46 0x48c585895f0586 0x2392709c2a300e2)) (q (w 0x107c30b83bd156e 0xb9c1c383811c26 0x371c6aa81c31392 0x1884214886d0546) (w 0x1afc2498623089a 0x1b6468b88b907ce 0xf9c30189df11a6 0x198c31182311c0e)))) (q (q (q (w 0xb7c30f86210406 0x852118c72911e6 0x184411a442980ca 0x1a7411888eb089b) (w 0x2cc08081248c07 0x23942e9867b098a 0x16545f988c719b6 0x171c2a685550ab2)) (q (w 0x12d43f181790b92 0x80c33184930dc2 0x1a7435f861f0c42 0x180c43682a31c2e) (w 0x8c4475872911e6 0x8c44758e190d3a 0x5e44e642318d3a 0x198c24984b50fc6))) (q (q (w 0x174e30f86210406 0x23aa301c9511bc5 0x174c45c86030c26 0x1ca447982311106) (w 0x1cbc478873311ba 0x1adc7014231912e 0xf0c4dd84dc8ba7 0xa941604603877e)) (q (w 0x166431e870a912f 0x220c0e18c38956f 0x188c31089510c0e 0x184c4758de30da6) (w 0x1bdc1ce85bd0e6a 0x41c4414c398462 0x4a430988eb12a2 0x12dc3f1807502ee)))))))) (q (q (q (q (q (q (q (w 0x80c30f86210cc6 0x336e19a898292a3 0x1eda4a8c95111b9 0x25446f14d178e82) (w 0x231a4a8c2311872 0x5ec2e4855512ca 0x23ac36983a89873 0x12c446e87351872)) (q (w 0x187c31086630926 0x22e437b839d0406 0x234c2498c6e8753 0x18544758b910cc6) (w 0x18842de817b0e6a 0xe7410186230c3e 0xea442a88b90dee 0x30e619a8ad88753))) (q (q (w 0x198a637c0df057d 0x22e41d488dd0962 0x80c30f862112a2 0x252446943a98462) (w 0x198c4758493195e 0x187c31088b90c2a 0x23cc42a82030c46 0x2374118817b0e42)) (q (w 0x18741d488f10e5a 0x1134436485590aa 0x1acc5c0444d81be 0x252422688c69293) (w 0x1524478812b0196 0x18843118caf11d6 0xa842e98882889b 0xe8c16088d306ee)))) (q (q (q (w 0x171c35189790b2a 0x17bc249886d0332 0x1ac43318235157a 0x188c30f862111ca) (w 0x1cec3bb45d38406 0x220e144807100d6 0x26ec0c389c309bd 0x231c436855314de)) (q (w 0x23ac3088965046a 0x32bc3f1806d00ce 0x22e422384b5089a 0x188410186630c46) (w 0x185c2e942358c3e 0x16544698235081a 0x17242e385310b32 0x23740bd86630926))) (q (q (w 0x1884390872d11e6 0x215447882030c3e 0x2f1a101c2310752 0x2db43b6423186e2) (w 0xea65b6879a846b 0x270a223c4b30ba1 0x136c26e844d81ba 0x1db40e3873c8ba7)) (q (w 0x188608789028c3f 0x188e37185310df5 0xb123f1c16503f5 0x43423848559236) (w 0xcbc37e486d8206 0x7c00348b98dca 0x234e02f8406918f 0x172246ec17b1a81))))) (q (q (q (q (w 0x11452048e58aa6 0x23c608788eb808e 0x10fc3a6816100f1 0x25463b4876291e7) (w 0x7424b2c36b0745 0xdc43b8495192a2 0x12ec4fb497986f6 0xe6c6944abd8d3a)) (q (w 0x29360788a4c9703 0x259a5e3c4250be1 0x246c4514d5588f2 0x2fda6f1c597022a) (w 0x45462d4bf78ab2 0x27240f782c098b7 0x259a0f7c2a30742 0x10ca701c825092e))) (q (q (w 0x6644af4e078926 0x1a408681269c27 0x37766ee8d709c2f 0x142270cc2430ee1) (w 0x387e436847107e2 0xab418983110741 0x140c23f89428627 0x1eac2b24e238b4a)) (q (w 0x35c428145658ef6 0x1a842a889bc8ef7 0x26f61ab8d5c8f57 0x4946aec86d14dd) (w 0x1a8426e85c10b26 0x2e2c4424e258976 0xf2447888f29717 0x2ed429b845d0782)))) (q (q (q (w 0x1a8426e84df1226 0x240c25d892908fa 0x213a479c6c3021e 0x1b0c6ba4e278b2e) (w 0x1c1c36f870a9aeb 0x1b9637286fc9c53 0x29bc26d84570b91 0x8c20887869c57)) (q (w 0x8c20889c29c5b 0x1046284812708fa 0x38942e080230255 0x1a8425d84df09ba) (w 0x240c29b84108b83 0x12ec26e84df08ba 0x38962ff82e08823 0xafa715ce2b087d))) (q (q (w 0x1b5c4774e2f8df2 0xafa718c2fb0db6 0x88c3c04e338666 0x370442e4223868a) (w 0x38d623a85c68f03 0xafa71bc5971ad5 0x211271cc3310342 0x17046b54e3b9b82)) (q (w 0x35ae25884308b83 0x1b925facbf50b75 0xfa46d946e5865a 0x11fc3c84e3d8786) (w 0x390623f8e289c7f 0xbe2721c1e50c15 0x2ede34386df176e 0xe341c88193046d)))))) (q (q (q (q (q (w 0x391610182f905f6 0x391e0cd8331057d 0x10fa59fc6e9167d 0x1c44387847f0dce) (w 0x1ba4187870e9c93 0x19142eb8d528dd3 0x392e3cb85d49aa7 0x263a726c6d705fd)) (q (w 0x393e1018393102e 0x39462af85510f35 0x17c2727ce4f1c99 0xcbc44b4e538c5e) (w 0xdbc1bc876c912f 0x2cb61418b2c9cab 0x137426f845d0f0d 0x396633a86fa9caf))) (q (q (w 0x21c472dc72110dd 0xefc1f68e3c9cbb 0x397e39788909c7b 0xcc69b4e618e5a) (w 0x34de39888e08067 0x398e0ca819305ed 0x399639287231121 0x39967328d371135)) (q (w 0x399e36985d71469 0x1d7a734c72d10cd 0x1a3c2f64e6b8f16 0x2c6e0898b1a9cdb) (w 0x38f60138e3d1af9 0xe8a737c6370375 0x17b209bc13b026e 0x24c43588e718bae)))) (q (q (q (w 0xe3a498c86910d6 0x80c11b438f8406 0x1f5e10187d6846f 0x28321a8c20306a1) (w 0x80c1b14a0d8406 0xd2e101834a86c7 0x26fa4c7c203131d 0x80c56b49bf8406)) (q (w 0x3e101800e95af 0x6200ac2030029 0x80c41e40198406 0xa3e101828e907b) (w 0x25725d2c2031749 0x80c389495d8406 0x2afe1018abe8e27 0x27fa6e7c2031b9d))) (q (q (w 0x399c41942038406 0x27fe0c9882f107e 0x21f43fe835516c1 0x39d600788189ce7) (w 0x1df273bc3730ee1 0x19d437e477d8e82 0x39ee00c87b49cf3 0x39f625484a11675)) (q (w 0x318e0d786b918c5 0x39d273fc1d306c5 0x17ba73ac019002a 0x3a0e0d58e818c66) (w 0x3a160d586330be1 0x1e9241bc327106d 0x256a743c00f0032 0xcd4381495b8cfa))))) (q (q (q (q (w 0x3a2e33a82c09d13 0x39ee00780151cf5 0xb043d4823b0741 0xca419887709d1b) (w 0x3a4619d87ec9d1f 0x1bfa749c0df10cd 0x64416c4e959d16 0xa7410a4e97832a)) (q (w 0x1ae40d78cfe9d33 0x3a760658dc09d37 0x11c474fc0670251 0x8da750c0dd01a2) (w 0x844751c28d052a 0x23cc08784109d4b 0x3272479c6c30d42 0xde44b34ea78212))) (q (q (w 0x3aae0848cea9d53 0x3ab635c81af1b89 0x201a757cd5f11dd 0x35c42e34eb19d56) (w 0x171c0328e069d67 0x15cc59b4e078256 0x6400a801a9d6b 0x34f446c4eb7801e)) (q (w 0x1b8c29c4eb990ce 0x3aee0148e568a73 0x3af646d8d5f11b1 0x3a1a75fce5109b5) (w 0xe3411b4e87802a 0x27f64fe88069d83 0x32c06c898b100d 0x3b161578d2c9d87)))) (q (q (q (w 0x3b1e6968697114d 0x2c6c0e8c26303a1 0x11d421f4ec98556 0x171c5938d9710da) (w 0x3b2e2ca812101ba 0x3532766c8a70f95 0x2dcc46f4ecf83b6 0x45454e4ed190fa)) (q (w 0x35244ae8216953b 0xe447604ed3835e 0xf0e1e18dd09d83 0x374606880dd08e1) (w 0x1042766c3bb1d99 0x20021e0c4df0782 0x1ffa76ac8ed1316 0xe9a76bc8e71316))) (q (q (w 0x3ae443e4ed98476 0x3b6e12282c09d73 0x3b763868dcd0741 0x3b7e399872d1131) (w 0x2aa2770cb570741 0x90c0d246e78dce 0x182a771c2c31553 0x3644034d839b06)) (q (w 0x3b9e06c87fc9dcb 0x12ec4818ecb0a05 0x39145554ecb8d92 0x1df2774c2af1432) (w 0x3bb61338eeb848e 0x1592777cc3306c5 0x2a9417b456588ba 0x30066008816954b))))))) (q (q (q (q (q (q (w 0x3bba778cec11319 0x37a410a4eef855e 0x287e0d58a1e9bd3 0x181a74cc0871d31) (w 0x307c2e44ef38c92 0x307e087817b1252 0x852660c5971981 0x240a77ac28d03aa)) (q (w 0x11ac1ef4ef78b2a 0x25ae1ff896a9df3 0x17ba77dc17f0765 0x1cf46e44efd9af2) (w 0x3c066e8843e9dff 0x35e2781c04d1af9 0x35e62f985ef0072 0x3c166a5842b17d1))) (q (q (w 0xb4c15881a7046d 0x1a9c6f34f0785ae 0x1f2407487f09bcf 0x3c2e35384da9e13) (w 0x3362786c045144d 0xf3c2f84cd982ee 0x175c66a4f0f8c62 0x12247518de89e23)) (q (w 0x34b476382b50bee 0xdec7704de983b6 0x3c4e03581269dc3 0x16ea559cab3086d) (w 0x2b241084f158c76 0xa44164ac98356 0x19f434485f29e2f 0xb9c23e8f029e33)))) (q (q (q (w 0x3c6e25d85091206 0x85c109826903d5 0x3c760e182e683d7 0x3c7e2af855112cd) (w 0x3952790cd170c59 0x1dec2e14f238e7a 0x3c960b182fc8ef7 0x83a793c7651b91)) (q (w 0x36ca794c1910326 0x3c526d9c3f107de 0xa426f4f1587ce 0x3cae35782c51cae) (w 0xb0c16283310349 0x383e70781a49e5b 0x159626f856509b9 0x137c26e83c91ab9))) (q (q (w 0xf9c7034d5d8976 0x39de1b68e769e5f 0x1abc4168ebb057d 0x3cc601082be9d77) (w 0xc3c111c2430445 0x38e07188069e67 0x33522c3c5871d69 0x5e44f74eb58322)) (q (w 0x3cd608489d893df 0xafa79bc17919f1 0x191c2dd4f39864e 0x17b473785f29e77) (w 0x6e42f94e6f8d62 0x1743054f3d87aa 0x1dec0c387949e7f 0x1a8436184bb09ba))))) (q (q (q (q (w 0x3d0630c88d88ef7 0x1ac466a4f43909e 0x202c30c882f1e8b 0x23a27a3c191032e) (w 0x193c3034c17982e 0x3d2e30c88409e93 0x11fc71e4f4d90d2 0x3c460d78f109c7b)) (q (w 0x18644744f4f8d72 0x3d4e62d88869ea3 0x2bc070804b1bb9 0x13744e38a990b86) (w 0x155c2ca86a10976 0x38631d8810815f 0x3602510c0cb1441 0xa9c72b4ddd80e6))) (q (q (w 0x152c71f870a9eab 0x137433a89c7078e 0x12ec4bd8f2b1cae 0x1eb21e3c6a10d86) (w 0x395e00c800f002a 0x2aa64a28aa91219 0x23cc62e85951d25 0xf1c75e887c9d27)) (q (w 0x3cac33a870b0bf6 0x140c086810307ce 0xf1e36184bb1532 0x2a64150869f0cdd) (w 0x16544bd85e11436 0xfdc79d4ebd81be 0x8dc1018f489e57 0xf3c31a4f3b8da6)))) (q (q (q (w 0x294c36d8ebc8c6b 0x1864361862110e6 0x39842ca8611112a 0x1cbc42e86f71712) (w 0x12c71f8e288c43 0x271c54c85490aa6 0xef41b084db1646 0x175c3f985ed075a)) (q (w 0x187430a8895015e 0x1a8436184bb03da 0x1884449862f0d62 0x2e2473085950e5e) (w 0x3a4c1e34e3f8dee 0x1884396885d01be 0x1bdc5c48e610b2a 0xf1e3978e3f108a))) (q (q (w 0x1c4c324828d0cc5 0x6c41ef846b08ca 0x175c50f8cd50bda 0x184c52a88950fe6) (w 0x38fc42283c7081a 0x205c26a8e610c5e 0x188444986b110ba 0x3b2c4bd43c78e5e)) (q (w 0x175c2f683bd0b2a 0x2e2444a8e610c5e 0x1bdc30c86151126 0x18861e386b50e5e) (w 0x2e43d9807f12d5 0xc0c69d8ec5160a 0x31742948873055e 0x225442284ff09aa)))))) (q (q (q (q (q (w 0x26f24b5c8930c22 0x224c308896b015e 0x1cb431083c70d6a 0x1bdc5c48e610b2a) (w 0x28b24b5c72f1116 0x37141af89bd144a 0x25ac0d78c5d10e6 0x188442283c70d6a)) (q (w 0x2e2473085950e5e 0x3c4444a496b8dee 0x25ac30b86131126 0x188442283c70d6a) (w 0x191c59d43c78e5e 0x1b6c6d346218c8a 0x26f63238caa92d7 0x17ba655c16f0ff9))) (q (q (w 0x1c1a66ac3ad0492 0x3c522b9c6ed0ae6 0x2e6c11b4da78386 0x3a4e34786ef1c7f) (w 0x171a75dc1031d75 0x5dc0954ebd892e 0x3a3a7a4c0731e23 0x1a40944f578e86)) (q (w 0x3d6e15289669eb3 0xb027aec64f0435 0x15142694f5f8336 0xad44e78325018e) (w 0x15162928d72818f 0x375a630c5b318c1 0x1b645c74d73855e 0x375e1818ec4971f)))) (q (q (q (w 0x250a155c6d10555 0x1a744eb4ec58d7e 0x2c6e3688b1a93af 0x3ad2683c6cb1a0d) (w 0x1ae479e4eb5832e 0x2e6e36d8b9a9e7b 0x2cba2d0c4c10b41 0x1abc4854b2f8d5a)) (q (w 0x373e36b8dce9217 0x24c25fdc6d917f5 0x1b1c55b49318dee 0x3bbe1838eee956f) (w 0x30f2769c3071da5 0x1aa47444c3d8d52 0x3c1e5fc8f069d13 0x35b26b1c6a71ac5))) (q (q (w 0x1aec6214d6d8d52 0x27de35389f69887 0x29224f6c6af13d9 0x1b445954a498d52) (w 0x37be3658dee9657 0x1bfa792c1071e49 0x1a4c5db4f618d3a 0x23c636888f0976f)) (q (w 0x2dba002c0051d91 0x1afc48b4b6f8d56 0x387e3668e1e922f 0x25b2640c9bb1901) (w 0x3bd2764c6b506be 0x13dc23683e1085a 0x6fc5fc82b1046e 0x17ac44f800904a6))))) (q (q (q (q (w 0x1a4c383869909f6 0xb4c35a858505ae 0x3ad244fc35f01e6 0x11c7164eb58d62) (w 0x29261a08a489c5b 0x1277ac6c91ded 0x1a9c64040058da2 0x3bde3688f1a9903)) (q (w 0x3d1278dc3f90869 0x1a3c3834f63835e 0x234a7b3c5491ecb 0x36a46af8de90912) (w 0xef4736870691a7 0x2b943214de98a92 0x38663a18e1895cb 0xb12736c3c309bd))) (q (q (w 0x2a343884f69833a 0x3db602984349ed7 0x10d277ac10f1de9 0x3dc60948f6f80ca) (w 0x3dce39e8dc90b89 0x21c27bac0d90fd9 0x3c0c17040e381c6 0x12ec06e810f1252)) (q (w 0x3b0c4434f039636 0x3dde06c88009d87 0x26fc75181d30429 0x3de635a8d3b069e) (w 0x3b927bdc9bf1e0d 0xef455f84df0ae6 0x17b44de86350596 0x1b6c31785d718e6)))) (q (q (q (w 0x185430c88ef11d2 0x1a8425d8859117a 0xe7418686b50616 0x21d44244ee5878e) (w 0x3dfe50983c69efb 0x28cc428861110a5 0x25ec6f484dc9467 0x236a6f4c6a10976)) (q (w 0x3e0e4278f818c2a 0x3cba765c5951d95 0x3cbe2ca89c702f6 0x17b41658e931201) (w 0x1b6c2eb8c73183a 0x3b92480c62f0d6a 0x2142772c7211efe 0x187457e880b1202))) (q (q (w 0x12ec772840d0c2e 0xe74185830d0d42 0x185c4284901878e 0x23ba772c8751efa) (w 0x3e1642c8f7d8c2a 0x1dec2a9854b0f21 0x1b0c25d85070096 0x37bc6d387108ef7)) (q (w 0x25ea6f7c595138e 0x18d459d857301c6 0x216430e88bd137a 0xeb412785ed077a) (w 0x1ac43178c730bae 0x38a423f82e881c7 0x1b0c25d8595138e 0xba638386df078e)))))))))) (q (q (q (q (q (q (w 0x1ac44de86351b61 0x26f459d4e298bae 0x34c27c3c6870dda 0x34c631786b10d42) (w 0x3e26210846507bd 0x37a27c5c37d0e21 0x1c4436f8d311c7a 0x254c089835f1322)) (q (w 0x1ac4440880106ee 0x271c0258ca30c5e 0x12ec1e385950a0e 0xddc6f749538d86) (w 0x1c845098c169bdf 0x3a4c6984e3d878e 0x17b41de8c1d137e 0x2e6c36d862f0d62))) (q (q (w 0x1c840714f8d8bae 0x93c3438d3081c7 0x31cc25d83ad01c6 0x1ac42eb85ed077a) (w 0x22ca071ce3d0c5e 0x1c844704f8f8c3a 0x34c431a8f869f23 0x201c30e835f117a)) (q (w 0x136c2ab872110b2 0x17b41de80e31f22 0x1ac435084bb0bae 0x3e12071ce3d0c5e) (w 0x3e3a071c0e30e42 0x1a1c376884f1c52 0x8e41278d3105d2 0x136c2a48c730bf2)))) (q (q (q (w 0x1ac42eb85ed077a 0x38c25d8e3d0c5e 0xd7c72042e98d42 0x141c02587f10f22) (w 0x37bc0578b230aa6 0x15242fc8595138e 0x1b0c1e384bb09b6 0x256c71440af8d42)) (q (w 0x4dc3fe835f0ae6 0x1034057887d06ee 0x32c35084db1202 0x38c2f683bd12f6) (w 0x175c17483ad1f1a 0x3d1c71e862f0d62 0x210a09bc4bb078e 0xef46f780af0c3a))) (q (q (w 0x18bc35885d70bda 0xf1c7a38e3d1f1a 0x3e3c42740af8976 0xba41d68137015e) (w 0x38f431786b10bae 0x1dec43540af81c6 0xbe209bc47f0bf6 0x34c2174c6890d2e)) (q (w 0x17bc1d683bd049e 0x1ac45db82e90bda 0x185442143ad8c5e 0xdac1d683771102) (w 0x38f448081370e22 0x3f44e38afd081a 0x2bc7c185950a0e 0x1b0c25d83c701c6))))) (q (q (q (q (w 0x32c1678de8875b 0x394c2f686891dd2 0x38f431786b11202 0x165428380fd0e12) (w 0x12ec07180af1f06 0x1fb24adc3ad0d86 0x32c1af8ed50c2a 0x256c1de897b1a62)) (q (w 0x38f448086f7176e 0x165428380fd1946 0xf1c07180af1f06 0x256e1d686c30976) (w 0x18542fd83e51085 0x271c1d6895b12a6 0x38c0578f830b2a 0x1cb471e83c70976))) (q (q (w 0x16a47b58502815f 0x169478140e386fa 0x31740878411075b 0x1dea1f2c6a10d86) (w 0x185c638850308ea 0x13fc47488711916 0x1c8447086c30976 0x22a2208c5f9078e)) (q (w 0x1cb4208477b87ce 0x23a430888ee8823 0x21a4308886a92a7 0x25564aa88da92b7) (w 0x1044591c72112a5 0xbfc1b587108823 0x182c2dd86970c76 0x271c28383e701fa)))) (q (q (q (w 0x10425dbc5950db6 0xd4440344119efe 0x3a4c4708d3114aa 0x12ec36d8aff1736) (w 0xef40578a1f1d6a 0x1ac431785d70bda 0x2bfe3908f5294ab 0x1c844388a5511c2)) (q (w 0x1cb41e38a130822 0x10c20d8eba94ab 0x37a40958125064e 0x12ec06f817b12f6) (w 0x18bc1e386b10bb6 0x1bdc72e8f910822 0x1c4420981368823 0x16544e3837d18e2))) (q (q (w 0x140a09bc3c70976 0x16a43888ca38bf6 0x12ec09b88db06fa 0x104452a83c70d86) (w 0x3b0c09241378e5a 0x2b9c74c87e702fa 0x76c39080fd11c2 0x2c8c18182df1bae)) (q (w 0x7b447988868823 0x2bc09b84110e42 0x23c46be4a55878e 0x43c49481290b26) (w 0x34406e817b18ba 0x221c30b8b238976 0x4dc20888e911c2 0x29542fc83c7015e)))))) (q (q (q (w 0x37a635a8f7a94ab 0x1e1a52ac72114a9 0x11c59184570c22 0x24a460f81290b92) (w 0x9c068817b021e 0x1a8425d84dd09b6 0x25546f18d9a9647 0x2bc1e3841114aa)) (q (w 0x12ec5db4411826e 0x295605781db0d86 0x3a643ee81770249 0x295446c86171166) (w 0x76c18183c70822 0x4dc0578dd701fa 0x37a43bd8be894ab 0x3f452a80cb1d2e))) (q (q (w 0x2bc1818dd70db6 0x27d23bdc1370d6a 0x25ec6f783bd1e5e 0x12ec26a84ff0a52) (w 0x2954479887c94ab 0xf1c20880af03da 0xeb462e4a558ef6 0x236443e861706ee)) (q (w 0x17e43bd8a551d96 0x35721d6c3c70822 0x271c2e38e2d08ea 0x171408185530256) (w 0x12ec0bd897b024a 0x3bdc5950d42 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10847144930335655264275),(3,25389360799403214108672004),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(25,98967322140813),(75,1067447680156934276),(76,1026920227353051177),(87,139099495915605),(99,41543324348218522390642658449754120375),(112,131400163139639),(113,609136323132990183431626965057),(155,139100301221973),(159,37782510801541033137176588),(174,35736074240020),(175,85771571437601),(180,53332488618001),(185,436899746758762513),(195,1842018980395655174),(196,1031445275377049801),(197,1031448024021803144),(198,8117535783463230546077),(199,1148544913740587177),(210,10773348923201055662084),(221,810742502202318980),(222,1026919682631073957),(223,1026915284316102788),(224,1026919682631049348),(232,10847144917140509089798),(243,819750800968704134),(244,1035923583082487942),(245,69520023849408354581545094),(247,292188910518474554870438731817),(248,35665341045682192544612361),(253,563003286044188704),(257,1040433780048076967),(258,563003285440045109),(269,1071983720276615343),(272,38387748641262869798314016),(273,37479061866046405432614940),(277,572025879938302012),(279,9298023808193663434908),(280,572022031244599355),(282,3136207726600731828256),(283,102266259734690),(312,13825794191),(327,106115355779234),(341,47832447107091),(342,14905230450026009223186),(351,32988905898004),(355,69827176415294),(360,69825498619933),(361,846777897163456660),(366,828761848849604741),(368,34088551759894),(372,1022421581367271574),(378,855785096552431766),(382,46732801212438),(393,122103906101030099490308114),(396,9298023808193998979227),(400,9076897086833086128283),(401,292766963879641105),(419,37478951172067865758367772),(421,869298643609600157),(424,1139514621251829917),(428,572025877857533981),(433,869298644079460514),(434,1135012671898681500),(436,1099004218328064164),(455,1148524020670759074),(458,69825297276990),(468,3320796782122099875872),(470,9335092958170314367061),(471,122604070346807),(474,887298196832829572),(475,896305396087570564),(476,950348591616016516),(477,124804368744580),(480,292188911330234889000924135444),(481,27203967239142594794635270),(482,68726255427661),(483,139094060081216),(495,954875284611965060),(496,1026932878649892996),(497,1026937276696404100),(498,314467601276627437511900643383),(515,963883583378350214),(516,1035941177416278150),(517,1035945575865442438),(520,9335079445165832331349),(532,828759099802173449),(543,224306412503116),(545,923326993851793540),(547,68010268698602296885641361),(548,932334193106534532),(550,247615211824315199224088666133),(551,986377388634980484),(552,4353854987594686193683),(553,119860593524899),(568,224851335888900),(590,53332622778385),(610,14647120165776485146642),(617,981902380739747986),(624,50583239688212),(634,990910679573102740),(638,9261364524272049627284),(642,51682885550102),(645,1103494072113733764),(651,999917878962077846),(654,1013428127551529110),(667,522469789684899860),(668,4612109407376003186714),(674,1040455223679312073),(689,29017651170518961356374044),(690,2515306021959461808328657206476820),(697,9335151509363181977757),(707,9335047910077265846336),(720,7919591511),(731,139653010940118),(733,130857387475110),(736,53332153114644),(745,2353007129840065493153653249900616),(746,222108194734179),(748,15436906723),(760,129757741613220),(763,130857387319462),(769,287229897544357173685978824710),(772,8412688192242479177875),(774,572025879535558743),(783,143617668984422448746939432964),(784,1076487319165960318),(785,563013732344258651),(786,2576175538225075449395465706487852),(788,792726454291169289),(794,9335151505515361181897),(809,1144045712428351662),(819,68725651431484),(823,69825297104947),(847,9076622340864583655447),(882,563013732344012859),(883,69825095983169),(884,572022030170824763),(904,69826371108926),(905,626471413061253001856599474333),(917,35737819324454),(923,213856219611140),(924,8523276326),(925,216055242866692),(926,218254266122244),(927,4612100396326712680468),(928,213858904293420),(929,222652312633348),(930,1148548762367180966),(931,7748447747163028619411),(932,21762140573662811898560516),(934,3350793),(935,140203034378340),(936,572010485097168925),(937,3318037),(939,3318043),(941,3219749),(942,3252517),(944,3186983),(946,3252519),(948,216057927548972),(949,213861052039244),(950,217707194990636),(951,314465183056012789434441646124),(952,222105241501740),(953,224854020571180),(956,121332028120386467543837097988),(957,4685909891720541642772),(958,19345063877848428137775132),(960,864790090340532244),(962,90713736257556),(963,30225949719762040749342724),(964,3252549),(965,3318085),(968,30830929165428868883472390),(969,3318087),(971,222657145061452),(972,218259904036963),(973,217709342736460),(974,3318097),(975,13355458647),(976,8449622216635707965641),(977,3320778767723590647824),(978,756685010740740136),(979,1026900988382969956),(980,2353007120167293719528285115924486),(981,68725584339004),(982,900800198816596040),(984,954843394345042004),(985,864771401797632064),(986,1134987379439861884),(990,522468140417458244),(991,33551454981403057256972292),(992,1143994578694602878),(995,963850593599782998),(996,819735405523927094),(997,1035908187637710950),(999,657604719426961424),(1003,8523251547150365327510),(1007,126459139194896),(1008,9076770979995400183955),(1009,68725987065941),(1012,7969961830873688367239),(1018,1008886589873487968),(1025,544759510679549845812915896460),(1028,7932928714643804070023),(1030,1031442526463713481),(1032,69826371133495),(1034,77078282130749907755303060),(1036,810728206269186100),(1037,69825498579009),(1038,69823878703367138647023751),(1040,65289853477490068022427795),(1042,4362461201),(1044,32989040254996),(1046,382843355748802580),(1048,563000536661000252),(1050,572008834085085222),(1051,4949474988140541070782973543874652),(1052,69822679752751),(1054,64382089111547529435299997),(1059,255033179546553315131432206357),(1066,35062317148552410517651476),(1071,1134992872366907445),(1078,224855966539780),(1082,15302459433),(1089,180754056774254434498985984009),(1092,287220224957064504800886964228),(1099,563013729055580196),(1102,287220224957064504802296365062),(1103,1139527816062607517),(1104,105011884302433),(1105,47833118335026),(1106,1040455772025577638),(1107,1040455772025577641),(1108,47834460635158),(1109,391858251249369095),(1110,68725181653069),(1116,563013732343963701),(1123,25389360799403214108696582),(1129,571997517049125909164161573026),(1134,563003284097843253),(1138,436895898468458528),(1141,4353823444801081647111),(1144,47832446869511),(1145,391859900516728852),(1147,35738154885149),(1148,21103746020740325405992516473046843396),(1149,9076653869361651949718),(1150,6936804533563372576901),(1151,572025880072405054),(1152,1139512421825306709),(1153,531476438915391510),(1154,6383316631413488566420),(1155,4612208495363965493316),(1156,6510272582),(1157,46733271195701),(1158,46733271162933),(1159,9408812373322977894601),(1160,69827377766455),(1161,47832447057940),(1162,66498963579883003948712076),(1163,572017629976780822),(1164,572022030170832951),(1165,51682885394454),(1166,531458844581601302),(1167,47832917008437),(1168,4612208489316315996180),(1169,9408839395470833500310),(1170,572025879938170940),(1171,73751411787513494880026761),(1172,47834259308599),(1173,47834460635191),(1174,73752444949314405024301189),(1175,7969952822025367494789),(1176,9334935305786890158132),(1177,201766424133708),(1178,64987179143083960426365063),(1179,139103590695108),(1180,9335151505515361247433),(1181,559606929959856526646206447656),(1182,9076838540038265970854),(1183,7932955736791659724950),(1184,8523368657784919367830),(1185,572025880072536158),(1186,46732935602212),(1187,572017632124526614),(1188,9335043411426850447508),(1189,53332018757661),(1190,73752777004220180550230217),(1191,572025880072536126),(1192,30829748429675369062522886),(1193,139653413634174),(1194,126459139850336),(1195,69827377872958),(1196,30239925518358),(1197,126459139489844),(1198,869296994543542434),(1199,30240126828564),(1200,30240126607365),(1201,8117540287063462060180),(1202,105007723020320),(1203,3320765255823988736044),(1204,1148549309102653602),(1205,8781690611767021191318),(1206,9002857885867424587923),(1207,9002970478057333629075),(1208,7933005284632488460420),(1209,2140070035821533782020),(1210,9003024538847128756372),(1211,117658147283078),(1212,1819524072808636460),(1213,47834460618772),(1214,423386197419933718),(1215,9335025395928627650708),(1216,68916741666347340694356100),(1217,8523358268),(1218,7969952819276588228755),(1219,571992890495336480),(1220,1071983718196240553),(1221,9334881264245931221140),(1222,7010591510958125162646),(1223,1148522920622260386),(1224,572022030372397118),(1225,522464290582978580),(1226,8523301086745796616327),(1227,1144045712428294318),(1228,9224371956933029240979),(1229,1139534415213011140),(1230,7932928714643804045462),(1231,869295894495019144),(1232,1148555359436914878),(1233,74357940935342691024781490),(1234,7969952819276588228756),(1235,972891882211803145),(1236,65289410733066466126725140),(1237,4685909891719199383574),(1238,571992890495352870),(1239,1031448573777617060),(1240,74357940935341590908985522),(1241,4095636601008770613294),(1242,9002984002601856041053),(1243,69823350833184),(1244,8523358256),(1245,3136320334185749331972),(1246,1108012517094449353),(1247,1139514621721690274),(1248,522450545815232548),(1249,30226466255621554296102916),(1250,851249057237991532),(1251,572010484829143110),(1252,531458844581601318),(1253,571992890495377446),(1254,69825498578976),(1255,75566866777478066511241399),(1256,74357940935341591244529847),(1257,8449437547607555735699),(1258,9334881264245931221125),(1259,69827377856604),(1260,6509740052),(1261,1148555905367113890),(1262,562985691106377760),(1263,572010484829044791),(1264,6510272520),(1265,98966516178965),(1266,114905475416096),(1267,1067421839351775324),(1268,604183958513105492054295412821),(1269,554006532015693844),(1270,414377898519330836),(1271,53329065590801),(1272,74357940935341591244529842),(1273,531454996156563478),(1274,8412616117598292582454),(1275,563017029335531597),(1276,81919790981188),(1277,9002857885867559002276),(1278,9371648620263943888981),(1279,89618654216292),(1280,58337681405931763667304593),(1281,563000536660975669),(1282,58035080926042198874169384),(1283,77078097897519442973646995),(1284,4612208495363965493268),(1285,5111771392894879038909064716451988),(1286,851279847053607069),(1287,563013731270418492),(1288,4612208486567402569788),(1289,8523538497),(1290,4280027468455894876180),(1291,382843355278901268),(1292,9002839869819446468756),(1293,46732801359908),(1294,46732935602208),(1295,1139536614974136489),(1296,887291047993581650),(1297,4280081520999218257940),(1298,105563586043937),(1299,30829305680793252013326340),(1300,4280081520999218651204),(1301,4362256404),(1302,436900846605959197),(1303,53332488675357),(1304,609126650398519927660924878935),(1305,15436906664),(1306,1148553160413692070),(1307,46733808074805),(1308,30238717313031),(1309,9224227824150620070042),(1310,9999482902),(1311,47833118335014),(1312,4353823453049633685526),(1313,1031448573777313925),(1314,29139205685253),(1315,62870636653085369849487502),(1316,68725181423645),(1317,29139205799955),(1318,8449599696438547423365),(1319,9371909852130196578344),(1320,75566940623001156706558099),(1321,8523260544995784310824),(1323,454893802491289620),(1324,9076811516241478590614),(1325,9002984003701568995476),(1326,68723839205405),(1327,69827377684545),(1328,69825901289545),(1329,819740899793092629),(1330,954848893044170884),(1331,562996688168656916),(1332,14362534021),(1333,74357239914028594649227462),(1334,9076811514592278274246),(1335,1837521980522930254),(1336,972895730301067411),(1337,68010194790013415992754316),(1338,38387490413869084560539692),(1339,1148544913942175945),(1340,69827377684535),(1341,9076838540034976899143),(1342,1144052858179518559),(1343,972894630654935133),(1344,69827377725500),(1345,604179122219675351011686326332),(1346,69827377741886),(1347,69827377684542),(1348,9408708773487305965734),(1349,846777897163235461),(1350,1108012517093662791),(1351,1040457422434017446),(1352,15436677161),(1353,9408879931166014644392),(1354,463918595878494230),(1355,222653050953734),(1356,51682885672982),(1357,122604070346814),(1358,69824827531319),(1359,1022420481855627428),(1360,1022418282630906004),(1361,1040457422433992870),(1362,609122116668419431171762397271),(1363,8523224525002509566087),(1364,88255274563518880117227524),(1365,5152341179578412069757485218709652),(1366,8449437547608159715461),(1367,9076626847213997645974),(1368,8523251547150365401238),(1369,534850852725456145193412255826),(1370,74357940935336641697374386),(1371,572024229798355023),(1372,6510313559),(1373,8301827554674377588872),(1374,563017029469773901),(1375,981897982156251301),(1376,1013428676904665224),(1377,1139534415213011092),(1378,1099004218328064201),(1379,1108016365720871110),(1380,73752924623186773516009608),(1381,9297978754048064987190),(1382,9298194926832661831741),(1383,9298059818841827450941),(1384,572025876515348512),(1385,8523620407),(1386,68725987065885),(1387,77075810226508334890238102),(1388,69823350931488),(1389,69823350874141),(1390,119990241451739539671531524),(1391,222657480679500),(1392,139650191073343),(1393,7859141737249454235781),(1394,1472738107891236910),(1395,139653279187070),(1396,125357748830262),(1397,810733703222796349),(1398,16913301621),(1399,900819985864597567),(1400,125357748813876),(1401,138553767559292),(1402,140203236155558),(1403,68723839262749),(1404,35737819324445),(1405,12818325552),(1406,15436677288),(1407,9334872225704957370453),(1408,74356907868128918664118280),(1409,103908211294240),(1410,9002857885867424759941),(1411,671100119709794340),(1412,32988906012692),(1413,218256749289476),(1414,69825498677280),(1415,64875347238962),(1416,3691249684),(1417,64079746868077093224218708),(1418,17594132267013),(1419,53332488708128),(1420,490942942623146004),(1421,47832917008403),(1422,64875347238931),(1423,5704515603),(1424,53332421550112),(1425,3579082729299831693367),(1426,3691249672),(1427,572010485097603104),(1428,9002880406064719110308),(1429,47833453936695),(1430,292758717542432797),(1431,454892702778163205),(1432,9335025395928627847325),(1433,1139528917520589001),(1434,2990417),(1435,981897982156210240),(1436,64877025083411),(1437,1144034165945630846),(1438,9076667383459068944534),(1439,69826907979835),(1440,69826908004411),(1441,2147549191),(1442,2751725575),(1443,40134926139414),(1444,76774722469722402436710526),(1445,563003285440167968),(1446,53331616145440),(1447,1819489987478298665),(1448,8117535783463566090397),(1449,454892702778294292),(1450,563013731270271035),(1451,572024230804594735),(1452,572022030170726447),(1453,9999482888),(1454,73751559392992931148497044),(1455,1040453574143418569),(1456,9002880406064719110292),(1457,9076798001594171465878),(1458,9298127387684947132540),(1459,2398355982998862823446),(1460,563013731270139949),(1461,6510329948),(1462,218258762702880),(1463,30528771529027799841030148),(1464,869298644079050780),(1465,1139516820879220884),(1466,14610258205025279508553),(1467,571992890025566240),(1468,1139516820879220900),(1469,139100435251254),(1470,100063880151094),(1471,307037240588845604124800106500),(1472,5152264411579719355755028811137174),(1473,69825297129531),(1474,139654956302400),(1475,16979574848),(1476,8456732736),(1477,623980117149088090800767025180),(1478,134702322122836),(1479,1071983720276877513),(1480,1148544913740849353),(1481,9003002018100078477460),(1482,905332389907144840),(1483,628938526951513701686440427536),(1484,4686022498754461556768),(1485,127008761110703),(1486,436900846203305999),(1487,108312969494662),(1488,40134926139412),(1489,68723839295520),(1490,65894390187793823386845316),(1491,47833655287849),(1492,531458295094239270),(1493,1040449725718405270),(1494,69827377766462),(1495,7932969250889076744342),(1496,76170185763930494244798588),(1497,7969961829224622252167),(1498,47832446959624),(1499,571983612630984110790081699922),(1500,52231030439956),(1501,972895730300346391),(1502,65289927250907729248911383),(1503,436899745617936407),(1504,1144030860094988372),(1505,9408947493956987895931),(1506,1783486482179801134),(1507,8707894637619850805385),(1508,64874877435942),(1509,5111771402567281864138860839272596),(1510,77078245471472032650027186),(1511,4021840617514677665836),(1512,4021840617514879008812),(1513,1837529677708247086),(1514,981902380337037398),(1515,139653010686077),(1516,572010484829003831),(1517,959372835784401053),(1518,9408947493957323702462),(1519,8523368657784785150088),(1520,604183655912936430039030988932),(1521,77078356151936474907336882),(1522,38388006981255991971717202),(1523,1144052852139499615),(1524,1108012515215138985),(1525,9076798001593164415123),(1526,531476438915366931),(1527,563003286044024861),(1528,1824027674583752780),(1529,1783495277937418316),(1530,8523287566048020906046),(1531,563003284902903825),(1532,1098981675520925859),(1533,8523395679381877997718),(1534,9297978721614351212598),(1535,959366236432547868),(1536,9002839869818438942748),(1537,7859209291242790887558),(1538,968391031363379333),(1539,562985690770808864),(1540,8523395679932774948887),(1541,74357461319984127709347974),(1542,972891882211819653),(1543,73752444949314404689027219),(1544,65289669010057028514799751),(1545,8191327264457543311495),(1546,69823657410009289765077124),(1547,139653278924926),(1548,8412548563055132721192),(1549,292764215503224854),(1550,1139536614974202029),(1552,4362526773),(1553,32946918275626545650696196),(1554,19276016969143894476424433561640673341),(1555,463906499438460975),(1556,255033179546539802133392408580),(1557,828755251309903921),(1558,604181237950603220591673122964),(1559,1148547662855405744),(1560,35738154803217),(1561,74356059178275094828277929),(1562,1148538315999994054),(1563,6789217067426034811013),(1564,572025876515299360),(1565,55531511914501),(1566,563017030878896181),(1567,122608969900183),(1568,119859250946199),(1569,544758000333999643855835906182),(1570,7859218307238809895077),(1571,436900846606229533),(1572,571992890830938144),(1573,828762947890700311),(1574,113261375840399),(1575,1035950524204638342),(1576,1004367593928802374),(1577,9335065929974743072916),(1578,125907236061293),(1579,69827377766429),(1580,131404995559591),(1581,53332153114679),(1582,51682885673015),(1583,126455112081448),(1584,1148538315932745878),(1585,8449491592453157101716),(1586,51682885648406),(1587,604183654732200676539210301572),(1588,9003002020299101733012),(1589,1099004218327867565),(1590,572025878663045180),(1591,46733271146532),(1592,53332153073729),(1593,1099008066954502308),(1594,572025878461734974),(1595,9076770979996407218326),(1596,6678478045741919027240),(1597,609136019573626447386241253544),(1598,292182262348916477983153790980),(1599,161084493905996),(1600,2535548814156867580247910194921476),(1601,1144006670839177256),(1602,51682885427238),(1603,8523538517),(1604,8449437547608159789189),(1605,139652338819167),(1606,563003285842878496),(1607,4612208486566060204064),(1608,17047142519),(1609,34088551882774),(1610,75566940623003906559590578),(1611,9003002018649834406021),(1612,53332488618013),(1613,14362787959),(1614,3557007382),(1615,53329870954518),(1616,53330676203540),(1617,4353931557585250082898),(1618,68725987008541),(1619,8117540287063193264261),(1620,549711876332749477534313398420),(1621,1008892084880941089),(1622,8449437547608025669798),(1623,1071983720075550921),(1624,8523368657784919343254),(1625,8449559153044570308740),(1626,8449581680390569533588),(1627,869294245227577508),(1628,9335178530960543547549),(1629,62871263855893024783581320),(1630,563013728652902429),(1631,1040457422299799716),(1632,53332488675393),(1633,64875347238965),(1634,9002984002601856114836),(1635,292768063391268881),(1636,572025878461554743),(1637,69826907660341),(1638,8523276341),(1639,9076798002144061571207),(1640,53330676531248),(1641,50583239688245),(1642,73753182891143742128267432),(1643,604183958513321708272353575044),(1644,40136536670225),(1645,69827377504309),(1646,4686035998007800373303),(1647,562982942461566996),(1648,91813382119446),(1649,972891332455989384),(1650,9297861653862831333392),(1651,35738289143837),(1652,68723839320093),(1653,1946337300),(1654,5704491030),(1655,10134134813),(1656,68010268698602297154412704),(1657,4362584124),(1658,4362567735),(1659,9076653869361651949734),(1660,22542136016913),(1661,9003002018649833898131),(1662,8449581680389965119635),(1663,1099005318040944804),(1664,571992890830938160),(1665,8523368653936427344068),(1666,1071983719337238694),(1667,571992890495377430),(1668,4612208471721847963684),(1669,62871706577752443885592712),(1670,7563957791726800871560),(1671,1031442526463664276),(1672,1144031959606591520),(1673,129757741613093),(1674,436884902144081949),(1675,200664764760108),(1676,4612208489316181753924),(1677,53330676531260),(1678,9076622340864584368191),(1679,9076798003793396162710),(1680,1099008066820137156),(1681,1013428676904648840),(1682,531478088182808646),(1683,8523224525001905701000),(1684,7932955736241568268438),(1685,1842007985816510510),(1686,8523224525002509721750),(1687,806208109000695828),(1688,76473782494089824541753412),(1689,8449437548707872800916),(1690,53330676514864),(1691,1144053406526062688),(1692,8080475631340185878675),(1693,9002857885317668872340),(1694,1031424932129874068),(1695,7416419872882549883013),(1696,562985691710398496),(1697,65289853509024612403519621),(1698,9076901570639759335590),(1699,981901280825409620),(1700,1031430430090764457),(1701,1040432680737775752),(1702,8523251547150365376678),(1703,65289853472986468395065491),(1704,72241804197143180798927044),(1705,140203236565190),(1706,33551012273072582468943916),(1707,1837528577726980174),(1708,140203236311206),(1709,887308094182588581),(1711,1040457421293019305),(1712,240187571441019956135555612716),(1713,563003285440069692),(1714,51682885484599),(1715,53332622835729),(1716,69826907922514),(1717,1013428676904665284),(1718,563000534513369133),(1719,999917878961578119),(1720,12027736547755672788998),(1721,959367338091946117),(1722,69826371084375),(1723,6789217067426303516838),(1724,73752924623208216073109653),(1725,8523726935),(1726,30830486416546749686530052),(1727,9076798001593970114583),(1728,15944260919304),(1729,74357461319992925010313350),(1730,38386900045993434027507756),(1731,1022438075987951764),(1732,105181121517887267174752284),(1733,8449599694789079015572),(1734,4990044759108665685488665401540742),(1735,572010485164728385),(1736,4362256392),(1737,5839003656),(1738,6510329936),(1739,53332622811168),(1740,64381498707634834069553192),(1741,126459139506230),(1742,191870819483724),(1743,307037240588872628475169177628),(1744,69825498456124),(1745,2140029502323630850052),(1746,1825617434191872281639170223775790),(1747,127001042673703),(1748,1071983720276615337),(1749,130855843766437),(1750,30224768984008543076139012),(1751,572017632325853246),(1752,1008926177124515936),(1753,31133160660864922755940356),(1754,999917878961954963),(1755,828759099802173573),(1756,17047535735),(1757,1062975419295572101),(1758,572004986935435337),(1759,5838733332),(1760,5839003668),(1761,218254601764868),(1762,9002857885317668872356),(1763,1040455773166313607),(1764,1783478785128718412),(1765,572010485097619518),(1766,1648378493358686257),(1767,77078245444448234050519202),(1768,224855832305670),(1769,563003286044188737),(1770,66498890031625530464845957),(1771,1040432131384615062),(1772,8117526774614708363397),(1773,8523538514),(1774,22541934690321),(1775,28715308994614063085436932),(1776,1112492474403037317),(1777,53332152950839),(1778,7342691439533838475398),(1779,563003285440184340),(1780,76471347307691621823561876),(1781,130857387212871),(1782,1108016365720846471),(1784,1342316552),(1785,56629010030633),(1786,38387490413871833339609132),(1787,2576175541550174882670158199341100),(1788,1476534280),(1789,46732801130504),(1790,69827377872961),(1791,463922444504588329),(1792,1062975421309165732),(1793,240187571441019951737509085201),(1794,8523538487),(1795,534850852799513325921020149780),(1796,69827377741889),(1797,11208220727),(1798,122604070346817),(1799,30225285519868054475153412),(1800,563013732344225877),(1801,90713400713236),(1802,572025880072405057),(1803,47831507435527),(1804,18438258778621570254422020),(1805,201764276387884),(1806,1013427027637223560),(1807,15089900570890291265540),(1808,8707894634869595381927),(1809,4686036009552672604239),(1810,4095641094161963606038),(1811,1008898681883779112),(1813,1010194134484712849564615950368),(1815,4612176961917619044372),(1816,55617340012335922936791142),(1817,292763115253374996),(1818,436900846203625504),(1819,6510272597),(1820,454899300049461268),(1821,864783493270667284),(1823,74357461319977530706722978),(1825,9076838540037124972679),(1826,74356059178275094828253334),(1827,292763115857453076),(1828,123315119605163336223219774),(1829,3763586205431351590988),(1830,9408695262138332397718),(1831,77075773310498890396647488),(1832,1783494178157273166),(1833,139103590449316),(1834,217707664891948),(1835,981897982156275784),(1836,563013732344234035),(1837,140199813152820),(1839,139103254085696),(1840,16979329088),(1841,1107989974287311011),(1842,139096677417024),(1843,140203236565158),(1844,139100301295668),(1845,2662693),(1846,2352982368923364421787225772146694),(1847,76473007717332334281031812),(1848,1099008066954502340),(1849,604182446138422438739300499484),(1850,981897982156111924),(1851,1819489987813892140),(1852,563013732343971891),(1853,1135026966690889852),(1854,9371959419221405409406),(1855,58337644489923968843964578),(1856,1099004218327802020),(1857,1099004218327802025),(1858,125907236135081),(1859,981897982156013608),(1860,563009333223759925),(1861,554006529867948068),(1862,19275834340792590995299066704159719430),(1863,1819489987679658030),(1864,6198808639032118452264),(1865,76473819464162811703558306),(1866,4612208486565724725284),(1867,1098979476296196244),(1868,905324691513983121),(1869,1040457421158785193),(1870,9999933505),(1871,17593662578695),(1872,15089819475856402325521),(1873,102266461036706),(1874,6862949995027451101320),(1875,5838905373),(1876,27203708975713965157335084),(1877,5838708756),(1878,1031427681043259561),(1879,76775239046128054444212326),(1880,1144000075715502100),(1881,807167736801559840529993433094),(1882,16980418723),(1883,981897982155915292),(1884,67706081564503874487107636),(1886,436900846203306001),(1887,119688268350331007206539332),(1888,869299743725289634),(1890,69827377872990),(1891,8523287575947384266902),(1892,1139511872942481555),(1893,572010484829167637),(1894,59848580340443732211957862),(1895,8523251547150365376681),(1896,67706967156864590407270454),(1897,8449478080004202184840),(1899,564556275254159242178469855260),(1900,292766964148117536),(1901,4280135550448905371693),(1902,7423676388583081251012150938812476),(1903,15100510272),(1904,4686022498752313917487),(1905,5922750836580503042455890636734468),(1906,15302459560),(1907,1008892084881104917),(1908,628947897897719350262158770324),(1909,32945590042491546430193692),(1910,274855634311405921422960656412),(1911,74356059200793093166407842),(1912,477900472504155614534926876822),(1913,1108012517094187174),(1914,572010484829167671),(1915,2069021206831636285093404989341700),(1916,995412079304810628),(1917,58337681405931764137042065),(1918,604183958513321706073128992900),(1919,29319956398883712532529156),(1920,3320796782122099712006),(1922,74357461279453380464730281),(1923,73751411801025943365296276),(1924,55012803184930330922893340),(1925,563000536661114948),(1926,30829305680793252013350916),(1927,125907840344228),(1928,35735470219272),(1929,40133650972679),(1930,127004733988935),(1931,3136216737647807332357),(1932,135805055565988),(1933,7674777890300112208007),(1934,752166012648308758),(1935,37782363340203724858834988),(1936,4021840609816753848364),(1937,2398360480549229871108),(1938,46733606707253),(1939,1328615222764298316),(1940,101166882300067),(1941,127007486189734),(1942,5922750836580945777829956307550212),(1944,270245116042616837),(1945,37479061875055253954797596),(1946,6510272532),(1947,53329065574417),(1948,103907405889556),(1949,77077544414110445611589794),(1950,1031448572972146821),(1951,9076838540037124710535),(1952,125359358738473),(1953,125359359328352),(1954,139103590695076),(1956,35736879530001),(1957,98967321616436),(1958,125356406538292),(1959,1139537714687156393),(1960,139653278580777),(1962,19275834390316237638534209163440996356),(1963,19647295310230786880356356),(1964,22542136033287),(1965,27203708975707367282163756),(1966,1148544913941913775),(1967,4279914870218672152617),(1968,68727664771132),(1969,1139536614974202025),(1970,9335151509363719110844),(1971,9335151509363718848605),(1972,4279883343371408932869),(1974,7674750867053080797319),(1975,936859236700815369),(1976,7674750867053079691286),(1977,240188176125290669791984533508),(1978,756690505009790997),(1979,1035913683047981077),(1980,626453277218428267470848688264),(1982,139653412798505),(1984,126458870366249),(1985,126458870956128),(1986,139653413142654),(1988,954878033323925636),(1989,69826371108929),(1991,123158724870185),(1992,139103254331488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf1a52ac6110ffd 0x3b5a1e3c9550ef6 0x32c7bb80d90c22 0xc0c1e380cb1316) (w 0x104409b80af0dee 0x2a746cd43c7875a 0xeb620883ad078e 0xe407c80b9155d)) (q (w 0x3ab469e835f137e 0x2bfc77340f98606 0x3e4698835f12f6 0x394c1de84d50d12) (w 0x12ec0d78f450d1e 0x2bc1d68eb5026e 0x298c77a8ee6878f 0x34c41af83c712f6))) (q (q (w 0x1a2434783bd01f2 0x6bc75a8f451ca6 0x2bc25d84d5075a 0x184441940af826e) (w 0x184445b40f9905e 0x238a1d6c617026f 0xf1e1d688b50c26 0x65c41f86450e89)) (q (w 0x3c1dd44118326 0x2ba3a2c0150032 0xad479d40af8e5a 0x263c6a6898b8d2e) (w 0xf9c6924a6383b6 0x87419487a895ff 0xf9c08488a88f53 0x17c2692cd5f183f)))) (q (q (q (w 0x1c1675681af0e0a 0x171a698c4750f45 0xa9c1624d5d882a 0x38a608181249bdf) (w 0x2222716c10d0249 0x1ab471c82bf0346 0x35c429985028d5b 0x314a299c7930f2e)) (q (w 0x26bc2938e6f006e 0x25fa629c5d707a2 0x13d271ec0eb0996 0xf745218e41806e) (w 0x39be26089c69cbb 0x1c424a841518fa 0xca45a74ebb8d86 0x6540c982fa9d87))) (q (q (w 0x3b5e15082fe9dab 0x386618780211c31 0x3e425bbc27f16ed 0x37044464f038e5a) (w 0x162c42a4f2f815e 0x12cc44985d1033e 0x1f542bb852718a6 0x35f242ac8911116)) (q (w 0x246c2848c5388fa 0x21527a3c679054e 0x3cd43518f2f1b82 0x1cc03b8dbf02b2) (w 0x38ec3c08109024e 0x3d1c0fc82c48f03 0x424093807700de 0x218c42586a31c2e))))) (q (q (q (q (w 0x7e605785f90d86 0x6640cf8cbf11b1 0x1bc7a388b3058a 0x385c2fc812700ee) (w 0x213c43386a30212 0x1cc479a81f90d86 0x9ac11b41f98f02 0x76c36d8d8c84d7)) (q (w 0x15bc2c08eb68f03 0x363c40348558b0a 0x36362a485850ffa 0x5bc0ae869f0745) (w 0x4ac13e86289c2f 0x152455c4629874e 0x18a63c286289c77 0x1e161998d2f1c2d))) (q (q (w 0x34be2eb81b11485 0x18ec2dd85f71461 0x19cc1ca870b06d6 0x28c636d8595176e) (w 0x2ede6e08f351121 0x385e1dd83b7114d 0x16a431d8deb0a09 0x424391889b1af6)) (q (w 0x2edc0fc81db1b82 0xcac19b877083f3 0x7e639781f8976f 0x21ca75bc28119a1) (w 0x3862797c1f91b82 0x11c16182c504ce 0x246c4a384c3072a 0x221c2ca85070a0a)))) (q (q (q (w 0x21f408481270e4a 0x216c3518f2f0e62 0xb0a0fcc6c303f2 0x1a5c6a64e19854a) (w 0xf9c31d836b0c1e 0x141c2828947072a 0x37ac595460f8db6 0x338408789170c76)) (q (w 0x130c5134ce1821e 0x90c18789509bd7 0x2ed4414826311e2 0xa8c4af891f05ce) (w 0x251a797c10f0da2 0x369e4ef897d1b4e 0x3cba79ac72510e1 0x1b44151895f03e2))) (q (q (w 0x381479a41f1821e 0x2ed40f88dc110ba 0x37aa0f8c1f90bf2 0x35944be8507070e) (w 0xafa0fcc10f0da2 0x369a6f5c3311db2 0x14126d3c595021e 0x45c1738ed9809a)) (q (w 0x284c4394f358da2 0x5400c83b49e8f 0x3d4e1ee83d708a6 0x28c27b5ca131119) (w 0x2f127bbc6c903b6 0x14144a38add08fe 0x284c7304add8d92 0x3dee0238d7c978b)))))) (q (q (q (q (q (w 0x48c282894708fe 0x48e2ca80cf01b6 0x1ebc6b88e6f1b11 0x4a4086886d0f2a) (w 0x3d1a3d7c40d0246 0xdec47c4d719eee 0x31f42608d751b96 0x1fdc2e38d97092a)) (q (w 0x165436487f3144a 0x365c1b58e4891f3 0x3f4090886d05f2 0x1a6425c89c70a0e) (w 0x13fc29588f912fe 0x33c06d80d70196 0x23e636485950b7a 0x23e4206812313c1))) (q (q (w 0x21da091c6db0bf2 0x363c3d788f98c3a 0x21cc421817b0b8e 0x17e405786f70246) (w 0x35c42ca80db01ae 0x2f146b8830d1ed6 0x48e39781f1015e 0x1e8a3d7c10d1eb1)) (q (w 0x141c4a3847f0982 0x1654364850513de 0x2f16509885c93c3 0x59443341238246) (w 0x141c13383949ae3 0x2b763648add128e 0x7e2091c72f0245 0x7e6087897d1db2)))) (q (q (q (w 0x2d3a091ce050245 0xdc61d383a306e2 0x624b2c16312c9 0x48c7814d899332) (w 0xdcc4788a269b97 0x3dea724c12905ce 0x3b6628385090b26 0x289a698cd971a61)) (q (w 0xa8c78e4f4784c6 0x11c23a8b7e9e3b 0x2ae409485c71b2e 0x4240b289090b42) (w 0x1bdc39084ff1916 0x1b0c6e581f101b6 0x372e390887083e3 0x141a091c12303e2))) (q (q (w 0x130c2284f598982 0x171c3a88b7488a3 0x7144e44b759b2e 0x29ec2814f6b870e) (w 0x2f4a53dc3950e22 0x3b043eb4bd38ee6 0x3dfe3588c729ef7 0x18bc1e88d211969)) (q (w 0x13242794d218d66 0x244a7c3c6b30ade 0x42464f4f8d81ae 0x1b0c0e48bc89f23) (w 0x3ad407c4f938546 0x1a2c34c82f69f2b 0x3e660b889129f2f 0x27ba7cdc6111125))))) (q (q (q (q (w 0x69c16a4f9d821e 0x19e44e342d5860e 0x3e860ac8a3c9f3f 0x36c27d1c61d1179) (w 0x3da7d2c56f0b02 0x16143fe4fa78172 0x3eae22983b89f53 0x45445186791529)) (q (w 0x2a562c585049147 0x4a27d6c5f915f9 0x156c2e44faf82b6 0x21b27d8c4990ab7) (w 0x1b423840d581aa 0x38b47d9c43f0f46 0x1d4406b812b1c52 0x38b62ca85c71b2e))) (q (q (w 0x3cda7dac1710fd5 0xdac68a40d581aa 0x11fc57283f29a2b 0xb8c4e385ff04ca) (w 0x45c1ca87110cde 0x165436189ab06ee 0x259c19b8c309357 0x1b0c1104ae58f46)) (q (w 0x1b9e3738d9e8443 0x365c3a8822115c9 0x2b962ca8b830b8e 0x1fca7dbc3cd1b61) (w 0x2fe44074a2f945e 0x1d44110879697f3 0xa0c4bc85c71b2e 0x3ee62ca83a70746)))) (q (q (q (w 0x2112768ce051da1 0x2c5463e4fbb8e5e 0x334275dc6c31d76 0x3aec572837b16b2) (w 0x1d446cb85c70442 0x13fc3908859149e 0x3eec572c1750d86 0x171c11086e69f7b)) (q (w 0x1bdc6cb86e78b8a 0x1c845278859015e 0x3ef47dd816b09fe 0x159e6ce85669f7b) (w 0x10fc4f080d50f45 0x365c2e382211d76 0x3562ca81710ea2 0x171c11085a10acd))) (q (q (w 0x16540578d970b8a 0x1bdc5c486c301aa 0x21b206ac1651f7a 0x1bc58a49e180de) (w 0x36760378a44962b 0x365a110c2210b8d 0x18647de4ebb82d6 0x2ddc3a8876e9f7f)) (q (w 0x16547dc8221066e 0x3547de833782ea 0x3ef67df872111d2 0x35405786f70dcd) (w 0x3ef439088e90b2a 0x1b9e06a816b1f7e 0x365a7dec5950441 0x1b9a7e0c59502ea))))))) (q (q (q (q (q (q (w 0x1c8447485951d76 0x190a373cfbf01aa 0xe5475dc70b04ce 0x12c3c84fbf8ce6) (w 0x365a7e1c5030a0e 0x14047b84fc58b2e 0x1a4465c450187ce 0x1fb2598c35f1662)) (q (w 0xcda572c0d515ca 0x1fdc45e83379f82 0x3e1419b88009ee3 0x3dc41e885ed0bae) (w 0x1acc572861d0c2a 0x1b9c317872101aa 0x14ac598812281ab 0x6ea19bc4ff15fa))) (q (q (w 0x32e407880f306c2 0x394c2f6868f1b0e 0x3542c2833707a2 0x1b9c2de86b30c5e) (w 0x1a6c1648d8a81ab 0xcde1c587108593 0x2e1a1b0ceaf110d 0x33c23846e78e12)) (q (w 0x10542824ae581b6 0x3ec46e484158b8e 0x11d42a78b7e9663 0x171c2e28d970a0a) (w 0x372424d855a8a9f 0x1d2c59880790a9e 0x7c066873d0e76 0x156e3c987668a9f)))) (q (q (q (w 0x227a3a5c3d10869 0x130c00347938606 0x141400f80470a9e 0x153e09481250a0e) (w 0xdec321489f8212 0x224a1bdc9911aea 0xe2444d46438c2e 0x217443986e7123e)) (q (w 0x11942f646e78e5e 0x26ac6cd446588d2 0x11a630985f912a6 0xf440658d870bd9) (w 0x3e3445e8ca11b1a 0x16f43598bd9021e 0x35d42fd89c69357 0x365c71685670982))) (q (q (w 0x221c2ca8fbd1b1e 0x1bdc234862f1356 0x1c8430986e7015e 0x216c5ec887088d3) (w 0x11a6373872108d2 0x324c06d80cf1c91 0x21ac08782a31e5e 0x48c23486c31102)) (q (w 0x11a606a81ed0dce 0x2bc37b8597113d 0xaec06a81ed0d86 0xdec7e1446988d2) (w 0x43429987c31f7e 0x363c2a785c71b2e 0x3ef42ca86c30c2e 0x14ce7cd889486f7))))) (q (q (q (q (w 0x224c2a7c6171115 0x11a60b284688bf7 0x2254373c6131115 0x26ae3978532913f) (w 0x35d2598c72f113d 0x159a5c3c4c11946 0x8842e28d971c5a 0x16545c381650b2a)) (q (w 0x225442e87211136 0x10341e887050e5e 0x2bc37b89ab1662 0x88623480d50d86) (w 0x1c843978f771135 0x88606a84690442 0x1e12382cf4f0245 0x284c4a9478581ae))) (q (q (w 0x22f24d5c2210e42 0x36364778b318c26 0x365c2098e6f1b3d 0x16547de85c50b8e) (w 0x21ac30988608827 0x367c5c388b69c5b 0x17142e38d970826 0x5ec36185951f7a)) (q (w 0x38b43908d8d15b6 0x104e11080af0dee 0x2b6e43880d71c65 0x1a2417481ff05fd) (w 0x284c56d4d9f8d2e 0x32c3144adb8332 0x32e46c381d3064e 0x201c0bd85850e26)))) (q (q (q (w 0x18a634786b310e2 0x361c38380cb1e71 0x18a2724c68f0d66 0x17b43908adb1426) (w 0x104c1e88e851ca6 0x18bc11084690d66 0x104e06a89ab1d6a 0x26fc75181d3041d)) (q (w 0xc0c0d78ead069e 0x3544d58eb50826 0x18a6091841388d2 0x1442dd865b0429) (w 0xc0c6eb8e1700be 0x65c3c049ab83b6 0x14ac6a789ab0026 0x13e256dcd730606))) (q (q (w 0x37a47828be9084a 0x26ac26580ed1ef2 0x35cc18186db0d66 0x3ed41bd883e9357) (w 0x1e4c56d89ab105e 0x13fc37b86290576 0x8840f685bd015e 0x11a420987210bf2)) (q (w 0x354209870501aa 0x6440cb89ae81ab 0xa9c0868dac8443 0xb0c0928deb057e) (w 0xdee351833301ae 0xdec209cf310255 0x39221bdc33301ae 0x3547c144698332)))))) (q (q (q (q (q (w 0x58c1d346298e5a 0x10ec02a84308e0b 0x128c255800e8f27 0x354396895495b7) (w 0x4341f885049a9f 0x2fb62618bec9ae7 0xdea223c181088d 0x1614724437b82de)) (q (w 0x6bc433837b0ffa 0xf442f68e530332 0x184c459862f1cc2 0x176c0f680d50d66) (w 0x1ea615287a89b5b 0x18a46a7872d1b59 0x353e39688da8c53 0x3eba314c0d50c52))) (q (q (w 0x375e03b8dad8212 0x18a26f4c0d51cbd 0xddc6704e6f8246 0x37a44d5887d1e06) (w 0x3d0c30b88b30246 0x18a406a882b11b2 0xc0c36d8cf69357 0x185c40f4cf783b6)) (q (w 0x1cb44d54de9905e 0x399437b8ed09357 0x399606a8e6f1122 0x1ff4751c15b1741) (w 0x213c73280cb01e6 0x2e9c06a88b31cde 0x35606a88b3109e 0x26ac06a8f4f1cdd)))) (q (q (q (w 0x21ca06ac72d0c52 0x1acc49c4ba79c0a 0x26ac31480d50bae 0xa243a0877481ab) (w 0x21641bb88428c53 0x26ae181820e9273 0x1c765fd871d0b75 0x3d82732c0f51559)) (q (w 0x5945d04e6f8aaa 0x131c29085149d5f 0x2b1e3238ac69da3 0x2ee2781c6830a29) (w 0x3c1606f8bb9829e 0x187a798c6330375 0x189c61e461f838a 0x239c0c588ba9e73))) (q (q (w 0x18b27a7c8df1192 0x1840f34f7188be 0xf027bcc6070c0a 0x35444743c18976) (w 0x4142384f9b911a 0x26327d7c43f01fe 0x65c34d4fb5860a 0x5843ea4fc1832a)) (q (w 0x18417f4fc782c6 0x218c05788649f93 0x351633e8d449f97 0x3f36467861111a1) (w 0x3f3e06a80af0f61 0x5c0068013104e 0x3f4e1fa85149fa3 0x235a7eac61d115d))))) (q (q (q (q (w 0x14947e94fd78d7e 0x30341dc4fd38b5e 0xfd47e98c131b6a 0x16bc36e85250942) (w 0x3f6e0398df89fb3 0x3c1da8ba51ad5 0x3f7629280150032 0x351e5ea80af1a8d)) (q (w 0x25627efc6950a29 0x19f478149598546 0x3f861c4891c9e07 0x218a7f1cccd0f91) (w 0x39627f2c6a10d46 0x199438146698cd2 0x14ec5d246658e02 0xed2380c7e116c6))) (q (q (w 0x140a72cc11b0232 0x4927f3c9431e2a 0x1db200fc129003e 0x2dba7f4cc8f16aa) (w 0x30ec092812b0086 0x354c0308e669fd7 0x3d4c2ba84f29fdb 0x3d7e19f8f5e9fdf)) (q (w 0x2a860dc8aa11485 0x31c27f8c6270cc9 0x165c2d089091a62 0x8c4dd4d318d86) (w 0x4ac27084dd0086 0xa043d14ff3824a 0x1aec07989749feb 0xadc08c80c892eb)))) (q (q (q (w 0x1146d14ff7899e 0xb8400f81290552 0x1b1458e8b6705ca 0x1a3434c85149b47) (w 0xedc1dc85149ff3 0x1ec40c6801a9ff7 0x3ff62a485550aba 0x2ffa7ffcc2f0e69)) (q (w 0x346a800c0cb1f32 0x2bc43c500386ea 0x9dc4b5500590f6 0x1f5e11281e10fae) (w 0x47a6d0c3351b41 0x5dc19150078172 0x19d479c85f08647 0xcd415f82c30332))) (q (q (w 0x2bc06a88c09e73 0x342634e8d08a013 0x402e18383631e0d 0x40360c981970c15) (w 0x403e41386d907f6 0x404643280d51f95 0x3dfa794c29b1e51 0x1acc7e04f7f8c5e)) (q (w 0x4c6c14fc1898e 0x3f026c1c1970326 0xddc48b46eb8dd6 0x404e2a486649f83) (w 0x38060cb81911c01 0x207a375c6d50dd5 0x65c0c88613135e 0x288e3508a22a02b)))))))) (q (q (q (q (q (q (q (w 0x644358862f0be9 0x15f46785017832e 0x3e4787881e99e3 0x40662fc81910c26) (w 0x3e280dc4bf09b9 0x199a80ac5f9202a 0x32c5fc84dd064e 0x407e33384dca03b)) (q (w 0x6440ca901d05b1 0xda280ec6a1101e 0x2d1a1b4c1970322 0x5942e4502182ca) (w 0x203c5ff82daa047 0x172423b8ff2a04b 0x282634e8a08a04f 0x59409550298aaa))) (q (q (w 0xb640798366a057 0x6440ca822717f2 0x4092113c80f0466 0x65419383350676) (w 0x407a1b3c1910026 0x409634e901f81b2 0x275a816c561064e 0x199c533502f8c4e)) (q (w 0x3f451546678ac2 0x25d62bc89749457 0x2f8a533cea70035 0x3d825f1c2af0d6a) (w 0x3743a150318a92 0x1aec279503381a2 0x38ee71d8d8aa06b 0x15242ae8bff09f5)))) (q (q (q (w 0xabc5e650378d76 0x40e633a8f60979b 0xd0406b903b9612 0x40fe2d78ccea07b) (w 0x1422820c5ad199d 0x31a2335c66b0ce6 0x33c39d4c698d76 0x2c6c48f8006a087)) (q (w 0x147938450a08b 0x411e2aa88f49e4f 0x412624c85590b91 0x3902563c401158d) (w 0xf446594e418076 0x2ac24280a2a097 0x18c42f6448582fe 0x412e8258cb4a09b))) (q (q (w 0x3422827c5711675 0xad411b50518546 0x35c4af50539c8a 0x1b74028811ca0ab) (w 0x14747e984330172 0x15a45d28b3b1cfa 0x148c263883f129a 0x175c6e388589cfb)) (q (w 0x415e45e8d8d0c3a 0x415c42c81b10f81 0x34a282bc8bd0c3a 0x29440ed8237063e) (w 0x1b6408c8b9b056e 0x381c5dd8124a0b3 0xd0447a4bbb82e2 0x3ac38088070b02))))) (q (q (q (q (w 0x1b745d987c10172 0x20fc15f895f110e 0x1c060658523098e 0x201c3e083fd1775) (w 0x1c0443880f301da 0x1adc0cc8e7d11c2 0x32c0c483d10a46 0x1c064658d0f006e)) (q (w 0x201c3808ea31179 0x232c0d780f310b2 0x121c6da4bbb8196 0x161459d80f714e2) (w 0x160627485810ade 0x1f0459d84030fd1 0x201c07585830ae2 0x13a42c088f50682))) (q (q (w 0x150459d458190e2 0x17a41eb84030d36 0x131c2798ccf0fd2 0x2162201c6dd0d6e) (w 0x2022703c0cb1d5e 0x2384703ce07060a 0x3ac3e084030a42 0xcd41a0889b100e)) (q (w 0x6644af8887006e 0x221a73ec8710196 0x32c0cc895f1c0e 0x18bc3894e0790e2) (w 0x6ac39e876d04b6 0x2e84095885900e2 0x381c44d817b1bd6 0xfc201852111c2)))) (q (q (q (w 0x1adc41f87c101ee 0x39f447a82a5054e 0xdc4af88870b02 0xafc35182c50542) (w 0x100e0cc80cb10e2 0x21640d583051c89 0x1cc447081711742 0x3ac40383331136)) (q (w 0x39f447a84030172 0xb1415f82a10b02 0x1a8c4af88870dba 0x6644658bbb10e2) (w 0xdc0658701117a 0x14ec2438f528807 0x1b642638c150a36 0x14f45638f528b03))) (q (q (w 0x1b642c080c30d36 0x131c41f8d8d20ae 0x13dc2f4803b0d6e 0x232c35b84c709f2) (w 0x30a25ddc7010806 0x305648e82e704c6 0x80c31082b913e1 0x381e36c8aa30c0a)) (q (w 0x266409886930191 0x381c2868401157e 0x221c4af80d7100e 0x6bc0d5887120b2) (w 0x363482b861d10b2 0x20fc2f483d709ce 0x22f435b84c70332 0x232c5dd84030e02)))))) (q (q (q (q (q (w 0x35c2b888068193 0x221c200895f1676 0x6bc82c8e0710e2 0x39c442c82530c62) (w 0x363482b861d0bae 0x22f435b8199107e 0x1cf40358b428263 0x1ac024812889cf)) (q (w 0x1adc0988b928bd3 0x232c38080c90806 0x4c608c8b488193 0x3c72201c7011661) (w 0x21c43058b318d8a 0x144407e81af06c2 0x175c5dd80c90a1e 0x302a1b0c40311de))) (q (q (w 0x408442c44039e7e 0x238406480fd06c2 0x1c0445e8bbb0a42 0x15c400740c99196) (w 0x100453543618b06 0x32460b45118db2 0x29ae28e8abe8e03 0x131c2d685691951)) (q (w 0x2afc1e68ae69687 0x19f428d8519090e 0x2f825a4cb43098e 0x2d0c5a48cc514d6) (w 0x254a535c03b098e 0x14625a1c4c71282 0x19f422084450b72 0x29ac5a18be107c2)))) (q (q (q (w 0x201a535c03b098e 0x4154114824f1006 0x111423788710382 0x2f841f086bb09da) (w 0x201a401c03b0332 0x31045a1c14520aa 0x20fc72c88870332 0x333c3e04b498076)) (q (w 0x2d245a180c10a86 0x704114824f04a2 0x19f435d84ed10e2 0x20fc72c88870332) (w 0x254a276c4c70076 0x16ea5a1c53b16be 0x120c24684390402 0x2e9455f895316be))) (q (q (w 0xf3427684f71686 0x29ac72c88871006 0x123601d84c7107e 0x34a4276c3050735) (w 0x148c57348039a5a 0x76c401448d891a 0x8941149055110e 0x2f443881c1100e)) (q (w 0x10143e08c0301d6 0x66441f86d90a36 0x1234275803b098e 0x232c064870112a6) (w 0x56c51e848c89d7 0x384c43880f3100e 0x13ac07e8e59110e 0x20fc01d848d0196))))) (q (q (q (q (w 0x123638080c91196 0x24f429d80b91b0d 0x1441008b3b0f82 0x10dc25184ab005a) (w 0x2eac1fd8b5f0862 0x2b9c4a985230db2 0x200e35d8c0e89d7 0x324380848d09d5)) (q (w 0x9041d340c99196 0x1ac51c448d848e 0x25bc0ec87c089d7 0x24f667b89528e03) (w 0x20fc0d781a71d82 0x3aac0658c669473 0xc0415786bb14d2 0x235c51c8bdb100e))) (q (q (w 0x2382535c8cb0192 0x362c29385491a22 0x2d262658cfd1687 0xbdc3458b431969) (w 0x22f45a487c100ba 0x3aac6d680cb00ee 0x6d40dc8ec102b6 0xc04157883f14d6)) (q (w 0x28e442c8bdb100e 0x28e646580c911ae 0x1524535cab911c1 0x33f46c58b438a4e) (w 0x175c4524b498996 0x3b3c06187c09777 0xc146af8ec100be 0x5025f0c83f0356)))) (q (q (q (w 0x28a0a0c0b90182 0x5043e0805100ae 0x92412887e702fe 0x2f8442c81bb1fb6) (w 0x21c407e8ea7100e 0x35c1a082be981f 0x28c2428c4c9883 0x28e112824904a2)) (q (w 0x3b040dd83051401 0x29a40b087e70146 0x494093815900ca 0x310440380fd107e) (w 0x235c06a88f510e2 0xa6c1d940a38332 0x2422242c3051d82 0x23843f38bf71b66))) (q (q (w 0x12140ac818302fe 0x7040dd8c0f11de 0x23d46208807107e 0x21c42d0819901aa) (w 0x11d43cd44858d86 0x2fdc484873d0b8e 0x23843f380671916 0x5640c1817f0252)) (q (w 0x60e46b86c30b42 0x5040a3853f0265 0x8a41288183120a 0x310440380fd090a) (w 0x66446b80d511ea 0x28c06d80cf0196 0x1bf2051ca6910e2 0x23ba099ce951aae))))))) (q (q (q (q (q (q (w 0x4cc5cd82a71c3e 0x361c1a5850908fa 0x201c33a86791236 0x3a5462082c10a92) (w 0x20fc00e803b006e 0x23d434e86c30332 0x21c407e88d701aa 0x32451c80a3064e)) (q (w 0x11f409941839196 0x246c06d85091c3e 0xafc33a8679054e 0x23bc34e86c30582) (w 0x60c0e081bb17c2 0x21c40518327049e 0x23d40cc80fd1472 0x232c06488d701aa))) (q (q (w 0x7c6d988ee8147 0x24245f68d9703b6 0x322c17a81090b42 0xc1446b81590756) (w 0x11d405087a28267 0x10542e38d9702ae 0x165c0b289090252 0xecc1b581090b42)) (q (w 0xa6c39988e10266 0x235c361830511ae 0x93c778834a8143 0x201c41f83050142) (w 0x35447a88711882 0x17b2050c19911ae 0x1adc6c386fd0c4e 0x356c2a486750196)))) (q (q (q (w 0x3a5416082bf037a 0x21c434e8327049e 0x4ce0cc80d511ea 0x5fc3f381091fb5) (w 0x15242bc8a6a8307 0x6ec01b81bd828e 0x60c0de434b8066 0x35447a8c41100e)) (q (w 0x1cc6f841bd8332 0x12cc45e43ab90b2 0x19403b88e10156 0x42448d81271916) (w 0x32c16283ab0fce 0x60c1a58249037a 0x28442c80330266 0x6644388c41100e))) (q (q (w 0x235c06a88f50d3a 0x13e45a184fa8143 0x3ba450c868b188a 0x1dc09288bd0196) (w 0x1aec0848dad02b6 0x2f6c4038301055e 0x4ce05088d710b2 0x263417a83630e01)) (q (w 0x4cc0d381ad1d82 0x28c05086bb0602 0x28606488cb107e 0x7541d98fa11e0d) (w 0x3c1a051c30703fa 0x201c1d980f30516 0x1aec0928eab02b2 0x10a40944133860e))))) (q (q (q (q (w 0x3c1c14583b302b2 0x43c05181330196 0x28444380c911ae 0xc1c35d896f0f82) (w 0x3ac2051c1ad1196 0xa8416b80cb01e6 0x1aec08786c305ca 0x32446b80a306d6)) (q (w 0xc1c46580a1110e 0x4ce26588028147 0x16ec3e084250856 0x26541018d4b0c92) (w 0xd241458ae712a6 0x6b418380a306c6 0x232c41f81af034e 0x4a40a785048147))) (q (q (w 0x60e51388f1009a 0x36c19f832f1852 0x257c4e08263019e 0x21c4151891f05ce) (w 0x1b0c0cc81ed0146 0x232c06a88f50d3a 0x221c06488d7021e 0xcbc30f40a38142)) (q (w 0x27047af80cf01b6 0xa8c34e82e712be 0x23d4361819910e2 0x6f642c810f01aa) (w 0x7561ff807d0869 0x7543e090011691 0x23844f787e7096a 0x22f40dc83d10e66)))) (q (q (q (w 0x43c7c2861d182e 0x7520fec1bd10b2 0x149c6b541d5896a 0x7543f389ef11c2) (w 0x11f43c8424987fe 0xeae2938d228697 0x28444380a303f9 0x28606488d71196)) (q (w 0x28e6c583272025 0x1f0426580ed12de 0xf4473882490c4e 0x23d47c28c170372) (w 0x284185810f01aa 0x7b40de86bb05be 0x3e8c46580c911ae 0x21c40d78ae6837b))) (q (q (w 0x23d4050889b20a2 0x32446b88cb01aa 0x7f60de88590332 0x19ac28388ab0695) (w 0x1bf422e86730a6a 0x1792124c5df0cca 0x39a1a5c6fd0ce2 0x4a45da816f000a)) (q (w 0x1d8c0e8800111e2 0xb9c73b87690ea6 0x43c172837306da 0x9241a540018d86) (w 0x1a7400083390c56 0x18443619051021e 0x39dc0b28b668003 0xcec3cb856312ce)))))) (q (q (q (q (q (w 0x1794311845d0672 0x6bc47486690dfa 0x21640cc905110e2 0xaa433b8675037a) (w 0x246c33c850908fa 0x35447a869d021e 0x32446b86c31196 0x2792073c0a11136)) (q (w 0x38744708fff02ca 0x3cc49382d70412 0xc9c37c833b100e 0x21c435d889b11ea) (w 0xf9c0738cf50c4e 0x415086790a12 0x6bc474810f12a6 0x28444d905110e2))) (q (q (w 0x1b0c46580d511ea 0x21640cc80c911ae 0x60fe840d037a 0xe8a073c4cb09f1) (w 0x76c1b58e991f8e 0xc9c573895319ee 0x1aec1818e9d1a76 0x176c44d88d710e2)) (q (w 0x43474f8288837b 0x1dc43b487430eee 0x7f61d383a304be 0xa9415f80db02c6) (w 0x21640de8335054e 0x235c06a88f50332 0x23d431586191136 0x32446b88cb01aa)))) (q (q (q (w 0x6f600088870142 0x187445e83d11ce1 0x9260f686b71f0a 0x6f447486271196) (w 0x43456f891a8553 0xe8c12f87710e86 0x11840b1848d074e 0xa9415f8e9501b6)) (q (w 0x6bc4388335054e 0x6f447482a910b2 0x35447a869d0332 0x226c06488d71196) (w 0x31a459d41bd8142 0xf44154c9bd0c62 0x1b6c2eb88bd0492 0x21647c2861d182e))) (q (q (w 0x201c35d80f31a76 0x1524193833b10e2 0x6f433486fd187a 0x35447a869d0cea) (w 0x226c06488d71196 0x6f600088870142 0x175c45e85eb0551 0x3e1430e82490db6)) (q (w 0x18c482742a990b2 0x1b6c2eb88bd137a 0x3e1430e82490552 0x3cc69d8859182e) (w 0x221c193833b100e 0x342443886bb0002 0x35447a8199037a 0x32446b80a11136))))) (q (q (q (q (w 0x28444d87051196 0x171423b849e8493 0x6bc49e42a98b92 0x60429385d08697) (w 0x12d4470858b0af2 0x1c45e8d3117da 0x3704034807700de 0xa1c3f38d9302c6)) (q (w 0x6640de8d0910b2 0x226c46580d511ea 0x32446b86c30142 0x352a20ac1350492) (w 0x18446c988ef00ca 0x6bc18188e9107a 0x21c4157883f082a 0x23d40cc81bd1a12))) (q (q (w 0x28444d88cb01aa 0x444380c911ae 0xe8c1b5834a882b 0x1a454b8b4e8697) (w 0x2e8c6e0834b10b2 0x23d419d816f1b26 0x21c41248415100e 0x444381bd1a12)) (q (w 0x23d40cc80a11136 0x232c06488d701aa 0x2861f785028003 0x3260a18319028d) (w 0x347a0a1c33b0645 0x178447441478b5a 0x25ec1de82bf1e72 0x6f619a80df0d5e)))) (q (q (q (w 0x13da124c3fb1ad5 0x3b427b43198ae2 0xafa191c6bb0996 0xeda1a5c23d0476) (w 0x331a1f7c037017a 0x162c0fd441582ce 0x39541d2448582f6 0x155445685c88a13)) (q (w 0x110422585888a6b 0x2e941fa800e8ac7 0x120c2338e748bc3 0x15a473a44838a76) (w 0x9e613c809c8bcb 0x250a30fc00901ed 0x18ec76246238b52 0x19ae0e487388c57))) (q (q (w 0x1df2338c4050fd1 0x140a380c381070e 0x1c163618ec5151a 0xf3473a47538b52) (w 0x131c28882490a8a 0x20344a685e48f23 0x1e444ad86b70312 0x39d22f2c521098e)) (q (w 0x13da3c8c6b71fde 0x1e442b481470172 0x21046e38d2f1032 0x1b642eb85110d6e) (w 0x21847168af10c3a 0x179626385210bca 0x2f428c85410d35 0x30c34d47918172))))))))) (q (q (q (q (q (q (q (q (w 0x13dc27c853d0b02 0x1b6435b84c70f22 0x1b6456340c38bae 0x1e463188e708b03) (w 0x160473a87e99ea6 0x371c69788190186 0x38b430e85d71082 0x30e35b880f10c2)) (q (w 0x2d7c1fd84830861 0x15c40b987ee8907 0x12d425587d11cea 0x62440685490926) (w 0x200e0bc812a82e7 0x10ec03280870fa2 0xf4468780cb02e6 0x120c43586151082))) (q (q (w 0x30e06183d10312 0x21c3e881790251 0x250407e8bdf00ca 0x359c3e84173898e) (w 0x162c0b98493096a 0x2bc44ad8f4d16be 0x38443840c38186 0x4646a9860510b6)) (q (w 0x3862eb86d90a1e 0x34b417f822909d9 0x76c5cd82b720b2 0x1b644078b2510b6) (w 0x371c69788190e12 0x171a0b9c5d70d6e 0x3840b9841d883a 0x21046e38d2f1032)))) (q (q (q (w 0x38b42eb88610c3a 0x594061852315e2 0x281c79d40e18b3a 0x5cc070887082e7) (w 0x371c69788191d06 0x1b642eb86b71082 0x21847168af10c3a 0x131c40780c30a46)) (q (w 0x30c2f288668187 0x152401b84fa8187 0x189c31989d70376 0x24c473885f310de) (w 0x175c2fc86b70bb6 0x5ce247827881c3 0x9e6038806b0e79 0x2792241c1b1135d))) (q (q (w 0x219c0b288670a92 0x354c7f6840689db 0x13b62e584ec8a1f 0xb9c172876303a1) (w 0x17961c489568b97 0x39c2380c3770e01 0x1afc48c48ab8c66 0x273443849058712)) (q (w 0x16647f549198e42 0x1cb44338557145a 0x30c43189e310d2 0x2fa41a887ef02de) (w 0x256c1fd8f4d0db2 0x1c84438880f2022 0x273632a8706927b 0x206e390881b10e1))))) (q (q (q (q (w 0x216a4f1c17b1619 0x229c0e18835906a 0x76c41a48a78c16 0x27342dd48358386) (w 0x229c34088350d1e 0x206c4f185490b7e 0x24f41fd86d91e9a 0x256c39088712022)) (q (w 0x1cbc42e481b9cd2 0x5f448c481b9036 0x217424984b50fa2 0x20d639688670e5e) (w 0x219c453c59d1f15 0x21c4397885d0e5a 0x20d4331863b0e42 0x21aa41ac81b0c5e))) (q (q (w 0x210466a86150bae 0x5f44db8dca9233 0x246414e87d11cd2 0x1cbc42e883504fa) (w 0x5f640d86b10c5e 0x2daa40dcad310b5 0x24662a488358b3a 0x28a249ec59d1b29)) (q (w 0x3aec387495b877e 0x27960be8af093c7 0x28062cc84950b85 0xc3c37d8eed1d89) (w 0x281e3708a851502 0x194a514c5d71b8d 0x32c251cc6630e52 0x46417d4a6b880a)))) (q (q (q (w 0x1d2a546c6dd056e 0x259a54bc07f07f2 0x5c45034ac78b22 0x281e34e85c502f6) (w 0x5bc56fc33b15b1 0x2d0e2ae8a069677 0x151a30fc0110c3d 0x2dd25a4c4f31bca)) (q (w 0x1a741154b6797e6 0x231e46381288457 0x2dd635b83dd1725 0x33445c9c23d1b45) (w 0x2e961ba817b1a36 0x373a5f0c1810ba1 0x41c5d2496992d2 0xf4c72c8baa974b))) (q (q (w 0x287e2eb8a1e97d3 0xd601a846f07bd 0x9aa237c0db2085 0x28d2125c3170496) (w 0x2912135c6810cfa 0x30fc17f496192c2 0x1b6c0ed85f70b76 0x303e3618fd6946b)) (q (w 0x386a61fc0d70ff5 0x31d44f186e904ce 0x1b24370859f1aea 0x3fc0828f22989b) (w 0xe9c09482831953 0x370a658c1630746 0xdbc3a04cc781fe 0xffc7214cd186f2)))))) (q (q (q (q (q (w 0x13444d14cd58db6 0x1ae42eb8c6a9347 0x8dc26889b09a23 0x20ec4de8b9b1cf6) (w 0xbb43a349b18db6 0x26c2176c2af05ae 0x1ed435c82af0c62 0x34442eb8cd51e7a)) (q (w 0x86c13b82fe8e8f 0x101a13bc6db03c2 0x12244d8c019158a 0x4435c85d7114a) (w 0xb5a68fc4d1099e 0xbae157831705d6 0xf7c18bc9bd0031 0xb2c2f985ef08da))) (q (q (w 0x175c36d80c71562 0x132c348800b0d72 0x31e26880c5099e 0x31c1758d1f0c0d) (w 0x1ae42eb86db017e 0x122408c89b0817f 0x44452860705fe 0x2fc34d831f0dea)) (q (w 0x1ae436d85d7055e 0x17bc2368316818f 0x2ac41668d790be6 0x31c17680ed0172) (w 0xc8418d86f5063e 0x175c36d80bf0d36 0x8da05fc6b9055e 0x1ae42eb81e118d6)))) (q (q (q (w 0x3a02063c0bf002e 0x9dc17d8237059a 0x5c35c82af0172 0x1b6c2eb80c7017e) (w 0x17bc12a82da8597 0x8da12ac6b9036a 0x31c16582551de6 0x175c36d8017017e)) (q (w 0x35e455640bf855e 0x31e35c81b91e7a 0xb6c11b84d31569 0x101c6bc86330896) (w 0x240dc8f3d0bde 0x3be42f642cb8d72 0x26fc3178e93139a 0x2294303805f04ee))) (q (q (w 0xabc36d8cd503ca 0xbae2eb8c1d0d72 0xbac3d889010f8d 0xb6a176c303017e) (w 0x29a46bc8277137e 0x175c17681b91e7a 0x3dfa176c6b9055e 0xed42f643178322)) (q (w 0xbb406382eb0c5e 0x1ae415785d7062e 0x3e8c42c40c7817e 0xbb6509889885d7) (w 0x18343fa431b91ea 0xc5e18b883a8643 0x64c0f282cb076d 0x1b6c30386050436))))) (q (q (q (q (w 0xb2e05f82af0bae 0x33541da446d8c8a 0x9542f980391af2 0x1ae415785d7036a) (w 0x19542f64039817e 0x1a6c269844507be 0x229402f82ff063e 0x175c36d8cd503ca)) (q (w 0xb2c05f86b9055e 0x1ed4364862284ab 0x2fc12a87c70f82 0x8dc06382cb0c76) (w 0x17ba063c03908da 0x175c06381b90caa 0x101a063c2cb0d72 0x229402f83b71e7a))) (q (q (w 0x31c0f0865104ee 0xb2c05f82af0bae 0x255c34f88a8818f 0x208c806831707ce) (w 0x31c0c989ff104e 0x17e42ed82cb0c76 0x360a063c2af0db6 0x1ae463542558442)) (q (w 0x3d4c826801484ef 0xbfc18f869b0992 0xabc300840700be 0x2e6c13b82370d72) (w 0x1b6c06382550bae 0x18743d242cb8c8e 0x11b60dc87ad062f 0x290c1da44d183ca)))) (q (q (q (w 0x357c26844d38be6 0xb2c30581e509a6 0x9542eb86b9017e 0x134a165c6db018e) (w 0x18140f283b70372 0x2fc35c85d70c0e 0x134636d80c704aa 0x1d1c21885270641)) (q (w 0x1f1c2f6862f0cae 0xf4465f8001076e 0xb2c3228cd51e7a 0x135412a84d10c76) (w 0x1ae42eb86db018e 0x35ac2dc40c7817e 0x2d7c22784491aa6 0xfec1e8900f0a46))) (q (q (w 0x2fc2eb8cd51e7a 0x1eb212ac0c709fe 0x6bc23642cb8c3a 0x1ae42eb80bf09a6) (w 0x26ac3d2432184aa 0x207c30386590c3a 0x340c881931c02 0x1b6c2eb80bf0642)) (q (w 0x1014721425584aa 0x191c00743218db6 0x275a236c3b507b6 0x1eb47ee87f51ffa) (w 0x188431787b5062e 0x6e431384430892 0x27c423685f30bda 0x40340f08039046e))))))) (q (q (q (q (q (q (w 0x1b6c3058d5f0c0a 0x95405f86b9055e 0x7862eb80c70642 0xf6c00789f11c7d) (w 0xe41db81b90be6 0x2fc35c82af0db6 0x10042eb832104aa 0x335a01cc0c703c2)) (q (w 0xe4006819106d2 0xc8412a81e107f6 0xe635c85d7018e 0x2ca2063ca1311a9) (w 0x1ae47608363036a 0x95608d8aa683c3 0xabc50c8ad71555 0xda60658a2a862f))) (q (q (w 0xf6e3f985612049 0x17b20b3c1670fb9 0x187a236c6b71ea6 0x132427c84f30ae2) (w 0x12f42a8853889a3 0x120429889b289a7 0xe84163870d04c2 0x1b8461e84610d7e)) (q (w 0x14e634e8335124a 0x16e62b485751d0d 0x188635b83d11155 0xf34311c4ab0875) (w 0x97c22d89668ca3 0x2d541d383a30e06 0xc3c7754657991e 0x1a7e36888ea8cb3)))) (q (q (q (w 0x156e1f9855b03a1 0x24ca381c0d71b01 0x2a0437e8edd08c2 0x14c437086bf0d3a) (w 0x120434e86e10dfe 0x3cea3a3c957150a 0x202a452c68f0de6 0x24746f9880f196e)) (q (w 0x20cc08381930322 0x23ae0658cea9157 0xdac38484111155 0xe4c1c788130d8a) (w 0x22ae35d880e871f 0x20ac68d88dd06ce 0x1bae375883b0e4e 0x22aa480c965102d))) (q (q (w 0x24041b3c367066a 0x1bac4138fcf1076 0x4c006801706d6 0x1ae407c46eb902e) (w 0x11dc7f980cb05b6 0x15540fd8b4b0a6a 0x203c393882b02f6 0x6440ca8327066a)) (q (w 0x259435087090822 0x1bae3758823102e 0x10443758f951075 0x184c4ff46eb8e12) (w 0x20dc16d48278c2e 0x37c26b880f0d72 0x65c0c881950196 0x209c40f4197877a))))) (q (q (q (q (w 0x7c0269044904f 0x43c595891305c2 0x2cac2fe82e0906f 0x1adc64a48ab821e) (w 0x171c2a68d609203 0xb9a499cd970b8a 0x30ca4b2c2e503a2 0x364442e49ab860a)) (q (w 0x58c5b685089363 0x373441c8e1a8a13 0x21bc52f88649073 0x90437e4a2ba022) (w 0x250a1d0c3390742 0x3e92555cc7504ce 0x1aec4b74aad8aee 0xfbe0c883ee92df))) (q (q (w 0x18d2558c3911f69 0xd4c16a46358d62 0x1146368845085ab 0x2532368c0f51541) (w 0x1aa445c494d8a4e 0x2a8626690409173 0x782124c5250491 0x1a9c70841e18722)) (q (w 0x2ad63548f5e8723 0x3a4a2adc04d0ab5 0x114c7ee4b298d0e 0x30ce3548e94983b) (w 0x37ba18bce97062d 0x19b47df4c6b819e 0x65e26c81968cdb 0xb2226cc6c91461)))) (q (q (q (w 0x1b345c342c98d72 0x2e1e03a8df89463 0x3692307c6c90c1d 0x1dc6584c759fea) (w 0x38e36480e2992b 0x272658c0eb12c5 0x29605580a504da 0x22ec055c61311d9)) (q (w 0x23b430888e684db 0x3b044ae8d7699ab 0x3ca40ed8cf7071a 0xe4c0f08952871b) (w 0x220266bcf29071a 0x21ba675c8770c26 0x189c6894d1f81be 0xef426b8e891866))) (q (q (w 0x1c9c47a44d7866a 0x35241018cb69a5b 0x80e2eb8277035e 0x9de14d8305041d) (w 0x19ea65bc73310e5 0x22a41b580fd1dae 0x1a8436186e112ae 0x38c44c4d318976)) (q (w 0x175c36d84bb0e66 0x12ec36d8753015e 0x3cc473840e38bae 0x221269dc67d1e32) (w 0xf3c3c84d5b953a 0x38c0578d5a8f23 0x2c44e1897a81c7 0x16a47e140038006)))))) (q (q (q (q (q (w 0x2af42fc840d0163 0x1b0c25d8e230dc2 0xe441238c4c9387 0x38c71189c30f56) (w 0x38e2fc84bb0d86 0x1eac1c88c250f79 0x1a8425d843d0aa2 0x181c1348f78887b)) (q (w 0xadc69c42698cc6 0x30960de889a9387 0x21c405788f50e66 0x313601c80e30e4e) (w 0x34e60b183391b45 0x1ccc44d8cf515c2 0x221c08780af11ea 0x38c3938c4d1ab7))) (q (q (w 0x2b8657088aa81c7 0x2b84626c7331135 0x23b2570c8ef110e 0x321c5704d618c2a) (w 0x22ac1f24ae181c6 0x1c9c57043e586ee 0x2b8639e8ebe9157 0x1b8455e8e230161)) (q (w 0x34f451085f0990f 0x189c1154a21835e 0x28867568a21064e 0x16a4651cca31285) (w 0x117401187869acf 0x137c0958103021a 0x3640b7815d09ba 0x167c51847878976)))) (q (q (q (w 0x32c69e8d1e9463 0x15942d280a09aeb 0x3b7c3c38a311aea 0x1b0c2de872711ea) (w 0x176c20684bb0d42 0x38c476861510ae 0x381444240a1815e 0x2bc69680af0142)) (q (w 0x169619c8c308143 0x38c3c3c72711dd 0x3ab450689fc81c7 0x27f641f81bd10e2) (w 0xe3e1c786eb131d 0xa340e983031959 0x226c0de89fd10e2 0x1854393873310b2))) (q (q (w 0x38e45580a101c6 0x388c2d48ca31f85 0x38c370843d157a 0x176c20684bb0d86) (w 0xef47b740a18142 0x22a41f3897b024e 0x5dc04387de81c7 0xf9c5198501086a)) (q (w 0x4a40238f008a03 0x136c2a8855f02c6 0x11f40718501077a 0x12c425d88a91532) (w 0x28466a87330a66 0x1ef2071c6a1015e 0x15441c8843d0bbe 0x42407145018d42))))) (q (q (q (q (w 0x1ef65f285d281c7 0x1f7e473861910ad 0xab2455c63b1af5 0x1b841158c3d065a) (w 0x9146378312855b 0xab437c862d0482 0x1e643db867b0006 0xf94728876b0f2e)) (q (w 0x1b8455e87bd1126 0x12ec36185011c46 0xf1405840038d42 0x103425d85011c46) (w 0xbb436180e30bf2 0x239a120c733015e 0x2bc39982410006 0x38c2fc80a1081a))) (q (q (w 0x90639388e88007 0x38c6ad8c1f1311 0xc39380a1182e 0x364c1818428855b) (w 0x226c0ed81bd10e2 0x38c3998d5b0cb6 0x1c9c47a80a1182e 0xe15680af0006)) (q (w 0x2863fb86131001 0x19ea071c3e71255 0x6bc77e41bd9c96 0xab62eb86b91d36) (w 0x774189c5a91fcd 0xf9c31d8d3087cb 0x10a66af8da90db6 0x10fc1e1818712f5)))) (q (q (q (w 0x388c2cf842910ee 0x19d425d8fe7157a 0x10a636182a70cee 0x2bc2148d251109) (w 0x3092214c1dd007e 0x23d444388d3060a 0x1e5a32dc0af09fe 0x17546de8fe70b3e)) (q (w 0x22143708abd0cf6 0x196c2148d2510ee 0x12ec35080af0d86 0x7742ed80130bf2) (w 0x17560f68f2e8853 0x1cec3b1811512c9 0xa8c2ea80e501a6 0xc39386c30852))) (q (q (w 0x34e0f6803f0bf2 0x34c438831310dd 0x135436181dd055a 0xc39384bb015e) (w 0x187444540d38012 0x187442b42ad908a 0x34c53c83139176 0x2182214c0af0006)) (q (w 0x21022eac8770072 0x175430e88430072 0xef469d87528cb7 0xc4c2eb800912f6) (w 0x196c15d84bb015e 0x278c2cf843e8cef 0x19dc0c3859f8f8a 0x2af471184290cb6)))))))) (q (q (q (q (q (q (w 0x17e425d86c30dc2 0xc0698313007e 0xc06982eb015e 0xf9457340d38e4e) (w 0x1b0c0698ee515e6 0x1c9c00184bb015e 0x17e428080b081a7 0x2b9c71186e1157a)) (q (w 0xc0578af30e4e 0xf0a058c6c30976 0x154445481bd016a 0x1b0c4bd84dd081e) (w 0x185c55e84bb0d42 0x61e2cf8dd1016b 0x2af425d8e230162 0x2b9c0578af30dc2))) (q (q (w 0x1b0c00187270bf2 0xfb408688a8837b 0x2c605881bd05d7 0x6f645e843d190d) (w 0x1c9c25d86c305d6 0x2c42ed85f90006 0x1c9c25d81bc85d7 0xc05885db0bf2)) (q (w 0x1b8405a41bd8d86 0x2d636184bb1c46 0x12ec71185f9030d 0xbac36186e1157a) (w 0x3445704187837a 0x23cc1f4840f01ba 0x21643c088871252 0x13fc0de861d030e)))) (q (q (q (w 0x1c9c00184bb0d42 0xbac05885d701a6 0x1c9c54e88f4830f 0x13fc1898781110a) (w 0x34c05885d70006 0x9b2058c0af030e 0x2c46c680af14f2 0x2d2069c0030e4e)) (q (w 0x38b406f83c1021a 0x184c0698ceb1442 0x2bf425d86a10d86 0x3634057826d078e) (w 0x2d639380030162 0x9b405a8d67116d 0xc39380b11b1a 0xe36180af0976))) (q (q (w 0xcfc11582451381 0x31b445940b18d3a 0xf3c60e40b5917a 0x34e12485810a8a) (w 0x1bfa0c3c225045d 0x230a0dec6e30a62 0x1264472422f815e 0xc0476082f685d7)) (q (w 0x2c008808c8783 0x2234001888e8017 0x99c23c8bd2811b 0x2a1476285c314ea) (w 0xf963548cbc8787 0xfa6188830f05c9 0x9a2207c0eb19f5 0x18140dc81af1f12))))) (q (q (q (q (w 0x39c463985d70db2 0x17f477b44298d72 0x1bc06e8126887b 0x2bc06a88c48933) (w 0x167e39788948a63 0x3b12298c53111a1 0x3b1223ec47d08fe 0x17ca23fc47908ee)) (q (w 0x1adc0d883dd1b0e 0x1d4e74182368cef 0x34a23b1c2e9131a 0xad43a9476b8236) (w 0xad43b147538d2e 0x16540fd476385f2 0x49422880068f03 0x594094869f003e))) (q (q (w 0x1a7e2aa855d0b2e 0x1e6642b80d51095 0x329a3dec0730fc9 0x33c42f048d38af2) (w 0x13242b487a091cb 0x35244ae820e8f43 0x1f924c6c307035e 0x17fc4a349fd82f2)) (q (w 0x28862cb8c848bff 0x1cf445d8dc91565 0x19420d80230aa6 0x4ac26e8103021a) (w 0x12ec4bd83bd024a 0x1a8427f84d50a52 0x40e00188df0d86 0x12c23a854b16fd)))) (q (q (q (w 0x365c2e389030b8a 0xc46f84bb0a06 0x105c76c404b81ba 0x21b470f81291152) (w 0x163471586c30976 0x374068804b0b26 0xc46f84bb0206 0x237c0b286c30d42)) (q (w 0x256c793404b8006 0x2c6c45485fd0ab6 0x1b0c25d81130556 0x44e0d882168207) (w 0x4aa155caff1aa5 0x7a220dc4b50f7a 0x9ea0f4cc591eda 0x152e0f185bb00b6))) (q (q (w 0x237c6a98da711e9 0x149c215888511aa 0x3b467e80391a1e 0x32fc04187b50376) (w 0x1f7c1e881d50c42 0x215c30a88ed0626 0x1b4c4ef88f48ab7 0x1ed429e82b31202)) (q (w 0x3cf46018c69110a 0xf442eb883b0072 0x20122fec4c907ce 0xdc6c585711f22) (w 0x13242fe886f0376 0x148c1fb88d51cf6 0x156c21d8f4f086a 0xf44310879103aa)))))) (q (q (q (q (q (w 0x1f7c26a86b7197e 0x185447686190c3a 0x75642b8313096a 0x229c44c829f1975) (w 0xef44a5880504e2 0x2a3c1fd84b5086a 0x175c5c888f50b02 0x34c46f8b8f0c76)) (q (w 0x2fc68f902a8ab7 0x1f40418c0b0f6a 0x34c46f855b00ca 0x12c46a83fb0db2) (w 0x175c18981d51192 0x1f7c42b861511da 0x201406b841a817f 0x6e46c5886f0ae2))) (q (q (w 0x39ec2648cbf006e 0x232435b87910946 0x3e7444241d58096 0x5e40ea81bb0072) (w 0x188465f84b111be 0x12c46480bf0fca 0xc4c42b861511da 0x132448041d58fbe)) (q (w 0x8dc73d82b50dea 0x20ec36d8b9b137a 0x1adc3c886210bae 0x2fc7ce87e48837) (w 0x12c464841b110a 0xc4c42b861511da 0x340c73d455b8fbe 0x156c46f87a10a4e)))) (q (q (q (w 0x1adc1e8879103aa 0xc4c3ef804b1192 0x75642b861511da 0x175c5d5841b0805) (w 0x2212201c6d907f6 0x23d45c7863b1022 0x34c46f85d71722 0x23b43ef81d511aa)) (q (w 0x106e18988570c2a 0x106c01c8d1f1e6d 0x34c46f84031192 0x2fc3f281d511aa) (w 0x1f7c189861511da 0x15c46c540bf90ae 0xc4e30184e083ab 0x1e6a201c2af1339))) (q (q (w 0x16140c6441b8b36 0x17f61c48b0e8ab7 0x2d2a301c0c310c5 0x12ec0bd84db08ae) (w 0x21947e5804b0d4e 0x1ebc7b947bd90c6 0x37406887bd02f6 0x12c35384bb09ba)) (q (w 0x3464328fcb10c6 0x1ef609289e10255 0x2aaa3efc283180d 0xfac48448118b2a) (w 0x39d42048a6c90db 0x13542aa80d08813 0x240e0bd8b4a81a3 0x2db24adcb6d1ca9))))) (q (q (q (q (w 0x424282497b82c2 0xf661ec84f4933b 0x26ba4f0c59b12cd 0x28c634a8cb3005a) (w 0xe4253cc4950b8d 0x2aae3dd843f0c5a 0x278a559c1a91a7d 0x2e64570c7970f86)) (q (w 0x1b8435f85f90b2a 0x48c43785590a9a 0x1654091886f140e 0x275c32c86fe95ff) (w 0x31ca32cc6e10d3a 0x59457f4b1b8d6e 0x2bac6734aff90e2 0x219a3f7c85d0fde))) (q (q (w 0x21725bfcbc50e66 0x2bfc5bf4bc58e66 0xfec5784aff90e2 0x3b1a5bfc5db1312) (w 0x36dc40c811b080a 0x76c182829b151a 0x255c4f2886e97cb 0x2dfc31d85db06fa)) (q (w 0x21ba4f2cbe510ba 0xc7c4ab869b0d62 0x46415b82ff06d6 0x6ac40c8237099e) (w 0x1d4a18fc80f0362 0x37f443746858d0a 0x3bcc31d831f1efe 0x21a42eb8da91452)))) (q (q (w 0x76c5f2885d13ca 0x21c457f88650db6 0xb7c547865a863f 0x394432c475390d2) (w 0x2ee41c58b6d01b2 0x3b141be85ab029e 0x196642080c310c6 0x2e7c396852d14e1)) (q (w 0x17e40be89311efe 0x24c643485d70642 0x24c4437865912ad 0x18ec06187530c02) (w 0xc7c4388aff10ca 0x18045c7865a8c03 0x2bfc43282df10d2 0x601863e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139649050722388),(1,15100207189),(2,10847144930335655264275),(3,25389360799403214108672004),(5,109962438271113),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,2147663877),(25,98967322140813),(26,116561655931021),(28,127008962437301),(37,138546787311701),(70,1013427578131185728),(75,1067447680156934276),(76,1026920227353051177),(80,126457260245020),(81,567040921041136483304247107692),(82,62871743399174749788635270),(85,138553901154377),(87,16979255381),(88,572025875844210733),(90,76775054587662625128644668),(95,16912810108),(97,118211795648564),(99,1135024762365378625),(100,5111711971772587458231506138464396),(104,529892743088148330294536470569),(105,1040457423105220809),(106,16980287575),(112,4685803659364576981892174697193524),(113,109407246131255),(115,9002984002600916123795),(124,15436906659),(129,287231408775450196212516716563),(137,8449437544858776567941),(145,139103724535895),(152,9371914363979785339006),(153,972894630655205523),(155,126457259794504),(159,37782510801541033137176588),(160,6936696433976968110220),(161,562985690300915729),(163,9076811514592278274198),(174,35736074240020),(175,85771571437601),(179,1008885487811174433),(180,53332488618001),(185,16040190086),(190,139101711269940),(193,16949421671890264452108659426204991492),(195,1135012671898640540),(196,1031445275377049801),(197,1031448024021803144),(198,8117535783463230546077),(199,1148544913740587177),(203,8449342941223417585685),(210,10773348923201055662084),(221,810742502202318980),(222,563013731471810620),(223,1026915284316102788),(224,1026919682631049348),(232,10847144917140509089798),(234,69219083806223987876536468),(240,8449478085502700003490),(243,819750800968704134),(244,591804859687790478531419766951),(245,69520023849408354581545094),(247,292188910518474554870438731817),(248,1139537711398051893),(252,38387158331941710465400836),(253,563003286044188704),(254,1764730585858829741031511661101060),(257,1040457420957458601),(258,563003285440045109),(269,1071983720276615343),(272,125908377215139),(273,37479061866046405432614940),(275,76171329606201894363226164),(277,69827377856572),(279,1139536064278200407),(280,572022031244599355),(282,3136207726600731828256),(283,102266259734690),(288,125359426093156),(292,1040455223410761924),(293,105016045478050),(298,8523364137141049639047),(308,609138439122577824249869156520),(309,140204176105638),(310,138553901777020),(312,13825794191),(315,869295344739205284),(316,218257957208073),(327,106115355779234),(340,101553347930352102320373776),(341,77077544427583856064520274),(342,109964049055808),(351,32988905898004),(355,69827176415294),(356,41543364908085969758207428724790829221),(357,900800198816596009),(360,69825498619933),(361,846777897163456660),(362,9002880402216092803241),(366,828761848849604741),(368,34088551759894),(372,1022421581367271574),(373,436895898267099168),(374,1135012667737473111),(378,855785096552431766),(382,46732801212438),(393,35062243352582662803062790),(395,609140250887782074883392061588),(396,73752555643291296035217556),(397,1144052856703123543),(399,9371986421575769727028),(400,1040455773166428295),(401,990910679572979859),(411,69826371108911),(419,37478951172067865758367772),(421,29140346839060),(424,1139514621251829917),(428,572025877857533981),(432,995412629462950021),(433,869298644079460514),(434,1135012671898681500),(435,959356339216719933),(436,10134659137),(440,14905541204448148529184),(445,3689740663647176556573),(454,8523265057949247512745),(455,140200551833772),(456,68726725238869),(458,69825297276990),(464,4612235521357964099629),(468,3320796782122099875872),(469,1013427027637207176),(470,15436677221),(471,122604070346807),(474,887298196832829572),(475,896305396087570564),(476,950348591616016516),(477,124804368744580),(480,609124836751527081486377599138),(481,2576175533993503016831289418793004),(482,68726255427661),(483,15436906696),(492,8117540287063461625989),(493,7084252354571519131708),(495,954875284611965060),(496,1026932878649892996),(497,1026937276696404100),(498,68723033915421),(500,531458295094239254),(503,896314743211597958),(513,7932928714644005372054),(515,963883583378350214),(516,334876068919159280285267509521704643772468),(517,1035945575865442438),(519,9003002018649833971859),(520,15503483006),(521,270245116848013317),(522,35738288988177),(525,1783478785128742988),(526,436900845800652809),(532,589330793846625478553500041397),(542,14457078637262096629574906081605468164),(543,224306412503116),(545,923326993851793540),(547,68010268698602296885616785),(548,932334193106534532),(550,247615211824315199224088666133),(551,986377388634980484),(552,51682885427219),(553,119860593524899),(562,1099004218328096973),(564,626468994877572400713565511733),(566,8707894651365021622478),(567,216057591799814),(568,224851335888900),(574,69827377619015),(575,69827377635407),(577,8449626716386238996613),(578,1004371442890612801),(582,59927746158624),(588,46731995824133),(590,53332622778385),(610,14647120165776485146642),(616,73752555643291295095881863),(617,563001636575420442),(619,69215615241799853479993365),(620,8523220012053610373207),(624,50583239688212),(627,1787969186388131844),(629,40135865663495),(630,121510062096436),(634,990910679573102740),(638,9261364524272049627284),(640,562999987039543368),(642,51682885550102),(644,382841705675980841),(645,1103494072113733764),(647,9408879935014238273736),(648,8523409190731657134287),(651,999917878962077846),(654,1013428127551529110),(664,139103657705574),(665,126459139588160),(666,563003285440143392),(667,522469789684899860),(668,4686036000755103023157),(674,1040455223679312073),(677,8781690615065086386311),(679,109964048506944),(685,9335020892328060952733),(689,1135030266232430748),(690,2515306021959461808328657206476820),(691,37480131907821365579317276),(697,9335151509363181977757),(704,127008962699471),(707,9335047910077265846336),(719,139103656788032),(720,7919591511),(722,68723839180817),(731,139653010940118),(732,8302030245798761267240),(733,130857387475110),(736,53332153114644),(741,970580657874800283588296359942),(745,2353007129840065493153653249900616),(746,8523427196324475748404),(748,15436906723),(752,8043748802220925706402),(754,69827377872951),(756,40134791921671),(760,129757741613220),(763,130857387319462),(765,125357748912192),(766,69826907660338),(767,38387195225429858958237718),(768,9371986421575769161780),(769,118209580269620),(772,8412688192242479177875),(774,572025879535558743),(775,571983915489803958286568579094),(783,98966516703367),(784,1040457422299799725),(785,972890232944361608),(786,2576175538225075449395465706487852),(788,2140043014223769698320),(789,131400163369054),(794,1139536614974398665),(801,125357211066432),(808,972894631259349128),(809,1144045712428351662),(811,2535588430354187641121376878166048),(813,8523427196330918199348),(818,68726725247036),(819,562996686692261908),(820,68726725247027),(821,69825901027369),(822,13503588675189469765710),(823,69825297104947),(824,8523368657785120546951),(827,8449599694786327117957),(834,8449433042908752453794),(847,37782510950190059155259414),(854,30527775292244086690578438),(872,1031441425005715589),(882,563013732344012859),(883,109964048523328),(884,572022030170824763),(885,140200619008163),(896,38385719337267581029810204),(897,29139004432392),(898,609136323132990187280387465298),(904,69826371108926),(905,626471413061253001856599474333),(910,77077544364577448055324822),(917,35737819324454),(923,213856219611140),(924,8523276326),(925,216055242866692),(926,218254266122244),(927,4612100396326712680468),(928,213858904293420),(929,222652312633348),(930,124809201172684),(931,4686036000755103023164),(932,21762140573662811898560516),(933,8449568166842304348296),(934,3350793),(935,140203034378340),(936,572010485097168925),(939,3318043),(941,3219749),(942,3252517),(944,3186983),(945,4990076946455495954313652563361942),(946,3252519),(948,216057927548972),(949,7932955736241568268423),(950,217707194990636),(951,314465183056012789434441646124),(952,222105241501740),(953,224854020571180),(956,121332028120386467543837097988),(957,4685909891720541642772),(958,19345063877848428137775132),(960,4686035998007800537120),(962,74355690162291986120744989),(963,126458937720934),(964,3252549),(965,3318085),(968,1099005318041018569),(969,972891882211803271),(971,222657145061452),(972,756672912958324776),(973,217709342736460),(974,3318097),(975,13355458647),(976,1031448024424554697),(977,3320778767723590647824),(978,756685010740740136),(979,1026900988382969956),(980,287232314658041060605963681798),(981,68725584339004),(982,900800198816596040),(983,47831507533831),(984,954843394345042004),(985,864771401797632064),(986,1134987379439861884),(990,1842020079102066708),(991,33551454981403057256972292),(992,1143994578694602878),(995,963850593599782998),(996,819735405523927094),(997,1035908187637710950),(999,657604719426961424),(1003,1040432681274695830),(1007,562985690569449504),(1008,9076770979995400183955),(1009,68725987065941),(1012,73752998423698609201070285),(1015,7084360458007690592308),(1018,1008886589873487968),(1025,53327656263688),(1028,7932928714643804070023),(1030,1031442526463713481),(1032,4686036009553343733807),(1034,77078282130749907755303060),(1036,810728206269186100),(1037,819754096751550516),(1038,69823878703367138647023751),(1040,65289853477490068022427795),(1042,4362461201),(1043,13423108222),(1044,32989040254996),(1046,382843355748802580),(1048,563000536661000252),(1050,8523620444),(1051,3210111805282712813596),(1052,314470321433467999481187672108),(1054,64382089111547529435299997),(1059,255033179546553315131432206357),(1066,1139532216055480348),(1071,1134992872366907445),(1078,56631359103049),(1082,15302459433),(1089,180754056774254434498985984009),(1092,287220224957064504800886964228),(1099,563013729055580196),(1102,287220224957064504802296365062),(1103,126457260539968),(1104,105011884302433),(1105,463918595274448951),(1106,9408970008103478436002),(1107,69826371133505),(1108,47834460635158),(1109,16040058967),(1110,68725181653069),(1116,68726724976693),(1123,207989643816316609965339066374),(1129,8302007727800288780421),(1134,563003284097843253),(1138,37389040616189916651943964324111057053),(1141,9999458326),(1144,47832446869511),(1145,391859900516728852),(1147,35738154885149),(1148,109963377033257),(1149,9076653869361651949718),(1150,6936804533563372576901),(1151,572025880072405054),(1152,75566940564456010818404530),(1153,563003285440168001),(1154,8523595831),(1155,4612208495363965493316),(1156,6510272582),(1157,46733271195701),(1158,46733271162933),(1159,9408812373322977894601),(1160,69827377766455),(1161,47832447057940),(1162,66498963579883003948712076),(1163,572017629976780822),(1164,14832099425),(1165,51682885394454),(1166,531458844581601302),(1167,47832917008437),(1168,4612208489316315996180),(1169,9408839395470833500310),(1170,572025879938170940),(1171,73751411787513494880026761),(1172,47834259308599),(1173,47834460635191),(1174,73752444949314405024301189),(1175,7969952822025367494789),(1177,309514329740787404001386004512),(1178,64987179143083960426365063),(1179,139103590695108),(1180,9371765736939972976680),(1181,559606929959856526646206447656),(1182,8523620432),(1183,7932955736791659724950),(1184,8523368657784919367830),(1185,572025880072536158),(1186,46732935602212),(1187,572017632124526614),(1188,9335043411426850447508),(1189,53332018757661),(1190,9003024534998502449353),(1191,572025880072536126),(1192,30829748429675369062522886),(1193,139653413634174),(1194,126459139850336),(1195,69827377872958),(1196,30240126844950),(1197,3136239261143972257824),(1198,869296994543542434),(1199,30240126828564),(1200,30240126795781),(1201,8117540287063462060180),(1202,727944410174865749708068012038),(1203,3320765255823988736044),(1204,77078245372370848803291298),(1205,8781690611767021191318),(1206,9002857885867424587923),(1207,959370087072440467),(1208,7933005284632488460420),(1209,2140070035821533782020),(1210,1013428127954018461),(1211,117658147283078),(1212,1819524072808636460),(1213,218258762702865),(1214,423386197419933718),(1215,9335025395928627650708),(1216,68916741666347340694356100),(1217,8523358268),(1218,7969952819276588228755),(1219,571992890495336480),(1220,1071983718196240553),(1221,77077544220451813343961250),(1222,8449478080004202217634),(1223,1148522920622260386),(1224,572022030372397118),(1225,522464290582978580),(1226,8523301086745796616327),(1227,1144045712428294318),(1228,9224371956933029240979),(1229,1139534415213011140),(1230,6308945990),(1231,869295894495019144),(1232,1148555359436914878),(1233,74357940935342691024519315),(1234,7969952819276588228756),(1235,972891882211803145),(1236,65289410733066466126725140),(1237,9076667379610442653865),(1238,571992890495352870),(1239,1031448573777617060),(1240,864790087991476232),(1241,4095636601008770613294),(1242,9002984002601856041053),(1243,69823350833184),(1244,8523358256),(1245,3136320334185749331972),(1246,1108012517094449353),(1247,1139514621721690274),(1248,522450545815232548),(1249,8080498149338322731155),(1250,851249057237991532),(1251,572010484829143110),(1252,531458844581601318),(1253,571992890495377446),(1254,9335178535360335151292),(1255,75566866777478066511241399),(1256,74357940935341591244529847),(1257,8449437547607555735699),(1258,9334881264245931221125),(1259,69827377856604),(1260,6509740052),(1261,1148555905367113890),(1262,562985691106377760),(1263,572010484829044791),(1264,29319956412394514099322924),(1265,110621398517237324282839118),(1267,1067421839351775324),(1268,604183958513105492054295412821),(1269,554006532015693844),(1270,414377898519330836),(1271,53329065590801),(1272,74357940935341591244529842),(1273,531454996156563478),(1274,8412616117598292582454),(1275,563017029335531597),(1276,81919790981188),(1277,9002857885867559002276),(1278,1134986279256858657),(1279,89618654216292),(1280,572010485164662857),(1281,563000536660975669),(1282,58035080926042198874169384),(1283,4686035998008270356532),(1284,563009333223923732),(1285,5111771392894879038909064716451988),(1286,851279847053607069),(1287,563013731270418492),(1288,4612208486567402569788),(1289,8523538497),(1290,4280027468455894876180),(1291,382843355278901268),(1292,9002839869819446468756),(1293,46732801359908),(1294,46732935602208),(1295,1139537714687090857),(1296,53332152868902),(1297,436895898602283028),(1298,105563586043937),(1299,30829305680793252013326340),(1300,1040457422433755271),(1301,963869284827144244),(1302,436900846605959197),(1303,7084252339178826293312),(1304,567040921078029975302104744073),(1305,15436906664),(1306,71939609667245170526445737),(1307,46733808074805),(1308,71335109796399012845584558),(1309,9224227824150620070042),(1310,9999482902),(1311,47833118335014),(1312,4353823453049633685526),(1313,1031448573777313925),(1314,29139205685253),(1315,62870636653085369849487502),(1316,68725181423645),(1317,29139205799955),(1318,8449599696438547423365),(1319,9371909852130196578344),(1320,75566940623001156706558099),(1321,8523260544995784310824),(1322,125354795393052),(1323,454893802491289620),(1324,9076811516241478590614),(1325,9002984003701568995476),(1326,68723839205405),(1327,69827377684545),(1328,69825901289545),(1329,77077544224957611994587298),(1330,954848893044170884),(1331,5756041750219114340405),(1332,14362534021),(1333,8523368657784918950023),(1334,9076811514592278274246),(1335,1837521980522930254),(1336,972895730301067411),(1337,68010194790013415992754316),(1338,38387490413869084560539692),(1339,1148544913942175945),(1340,436900846203641888),(1341,4990044759106894469259077324824638),(1342,1144052858179518559),(1343,972894630654935133),(1344,69827377725500),(1345,604179122219675351011686326332),(1346,69827377741886),(1347,69827377684542),(1348,9408708773487305965734),(1349,846777897163235461),(1350,968375087236694163),(1351,1040457422434017446),(1352,15436677161),(1353,9408879931166014644392),(1354,122601385541654),(1355,69218862422775455957721223),(1356,51682885672982),(1357,122604070346814),(1358,69824827531319),(1359,1022420481855627428),(1360,9076811514592278274183),(1361,1040457422433992870),(1362,609122116668419431171762397271),(1363,8523224525002509566087),(1364,88255274563518880117227524),(1365,123315045737117300424278060),(1366,1139532216055480416),(1367,9076626847213997645974),(1368,869295345141883030),(1369,7416419875081774481541),(1370,562979093835259945),(1371,572024229798355023),(1372,6510313559),(1373,8301827554674377588872),(1374,563017029469773901),(1375,981897982156251301),(1376,1013428676904665224),(1377,1139534415213011092),(1378,1099004218328064201),(1379,29319956358351318570876972),(1380,73752924623186773516009608),(1381,9297978754048064987190),(1382,9298194926832661831741),(1383,9298059818841827450941),(1384,572025876515348512),(1385,8523620407),(1386,68725987065885),(1387,77075810226508334890238102),(1388,69823350931488),(1389,119860794826885),(1390,38387158331941711673212932),(1391,572025876515127325),(1392,314473646569875856254739005516),(1393,7859141737249454235781),(1394,224853684822022),(1395,139653279187070),(1396,125357748830262),(1397,810733703222796349),(1398,16913301621),(1399,900819985864597567),(1400,125357748813876),(1401,138553767559292),(1402,140203236155558),(1403,68723839262749),(1404,35737819324445),(1405,12818325552),(1406,15436677288),(1408,74356907868128918664118280),(1409,103908211294240),(1410,9002857885867424759941),(1411,671100119709794340),(1412,32988906012692),(1413,218256749289476),(1414,69825498677280),(1415,64875347238962),(1416,3691249684),(1417,64079746868077093224218708),(1418,22542136090629),(1419,53332488708128),(1420,490942942623146004),(1421,1062976521022120100),(1422,64875347238931),(1423,5704515603),(1424,53332421550112),(1425,3579082729299831693367),(1426,3691249672),(1427,572010485097603104),(1428,9335183031809378451618),(1429,47833453936695),(1430,292758717542432797),(1431,454892702778163205),(1432,91812912341014),(1433,1139528917520589001),(1434,2990417),(1435,981897982156210240),(1436,64877025083411),(1437,69827377504285),(1438,9076667383459068944534),(1439,69826907979835),(1440,69826908004411),(1441,4686035998008270028829),(1442,2751725575),(1443,40134926139414),(1444,2787925302296982284059550938786404027631575174),(1445,563003285440167968),(1446,53331616145440),(1447,1819489987478298665),(1448,8117535783463566090397),(1449,454892702778294292),(1450,563013731270271035),(1451,572024230804594735),(1452,572022030170726447),(1453,9999482888),(1454,73751559392992931148497044),(1455,1040453574143418569),(1456,9002880406064719110292),(1457,9076798001594171465878),(1458,9298127387684947132540),(1459,119688342051733960718024733),(1460,563013731270139949),(1461,6510329948),(1462,218258762702880),(1463,30528771529027799841030148),(1464,869298644079050780),(1465,1139516820879220884),(1466,8449599695888791535749),(1467,571992889958408224),(1468,1139516820879220900),(1469,139100435251254),(1470,100063880151094),(1472,5152264411579719355755028811137174),(1473,69825297129531),(1474,139654956302400),(1475,4899127313),(1476,8456732736),(1477,623980117149088090800767025180),(1478,134702322122836),(1479,1071983720276877513),(1480,1148544913740849353),(1481,19647332239752681201336342),(1482,905332389907144840),(1483,628938526951513701686440427536),(1484,4686022498754461556768),(1485,127008761110703),(1486,436900846203305999),(1487,108312969494662),(1488,40134926139412),(1489,68723839295520),(1490,6510092343),(1491,864791192536801344),(1492,531458295094239270),(1493,1040449725718405270),(1494,69827377766462),(1495,7932969250889076744342),(1496,76170185763930494244798588),(1497,7969961829224622252167),(1498,47832446959624),(1499,1819489987679600669),(1501,1040457421293019302),(1502,65289927250907729248911383),(1503,436899745617936407),(1504,1144030860094988372),(1505,9408947493956987895931),(1506,123707138244660),(1507,8707894637619850805385),(1508,64874877435942),(1509,5111771402567281864138860839272596),(1510,77078245471472032650027189),(1511,4021840617514677665836),(1512,4021840617514879008812),(1513,4095636594410358423596),(1514,981902380337037398),(1515,139653010686077),(1516,572010484829003831),(1517,959372835784401053),(1518,9408947493957323702462),(1519,8523368657784785150088),(1520,68010268698602297355378833),(1521,9408979012556504359093),(1523,1144052852139499615),(1524,69823399142073764716929186),(1525,9076798001593164415123),(1526,64877494984723),(1527,563003286044024861),(1528,1824027674583752780),(1529,1783495277937418316),(1530,8523287566048020906046),(1531,563003284902903825),(1532,1098981675520778292),(1533,8523395679381877997718),(1534,9297978721614351212598),(1535,959366236432547868),(1536,9002839869818438942748),(1537,7859209291242790887558),(1538,968391031363379333),(1540,8523395679932774948887),(1542,972891882211819653),(1543,17047404663),(1544,65289669010057028514799751),(1545,8191327264457543311495),(1546,19608202169634354490088709730781511684),(1547,139653278924926),(1548,8412548563055132721192),(1549,292764215503224854),(1550,8302016736099391078601),(1552,4362526773),(1553,32946918275626545650696196),(1555,463906499438460975),(1556,255033179546539802133392408580),(1557,828755251309903921),(1558,604181237950603220591673122964),(1559,1148547662855405744),(1561,563000534983155748),(1562,1148538315999994054),(1563,6789217067426034811013),(1564,572025876515299360),(1565,55531511914501),(1566,563017030878896181),(1567,963856087936049173),(1568,68723033800733),(1569,544758000333999643855835906182),(1570,7859218307238809895077),(1571,436900846606229533),(1572,571992890830938144),(1573,828762947890700311),(1574,139653077254208),(1575,1035950524204638342),(1576,1004367593928802374),(1577,30831113605845255811284996),(1578,125907236061293),(1579,69827377766429),(1581,53332153114679),(1582,51682885673015),(1583,126455112081448),(1584,1148538315932745878),(1585,8449491592453157101716),(1586,51682885648406),(1587,604183654732200676539210301572),(1588,8117553797861740028052),(1589,63775231475731),(1592,53332153073729),(1594,222853690697250034379781521457),(1595,9076770979996407218326),(1596,6678478045741919027240),(1597,609136019573626447386241253544),(1598,292182262348916477983153790980),(1599,161084493905996),(1600,2535548814156867580247910194921476),(1601,1144006670839177256),(1602,51682885427238),(1604,8449437547608159789189),(1605,139652338819167),(1606,563003285842878496),(1607,4612208486566060204064),(1608,17047142519),(1609,34088551882774),(1610,328798510952816644),(1611,9003002018649834406021),(1612,53332488618013),(1613,14362787959),(1614,3557007382),(1615,53329870954518),(1616,53330676203540),(1618,68725987008541),(1619,8117540287063193264261),(1620,292768613348335620),(1621,1008892084880941089),(1623,1071983720075550921),(1624,66498890031623881197068435),(1625,8449559153044570308740),(1626,8449581680390569533588),(1627,123707272462390),(1628,9335178530960543547549),(1631,1040457422299799716),(1632,53332488675393),(1633,64875347238965),(1634,9002984002601856114836),(1635,26642407428),(1636,572025878461554743),(1637,69826907660341),(1638,8523276341),(1639,9076798002144061571207),(1640,213859374194732),(1641,50583239688245),(1642,138553902006396),(1643,58337718281404963626492030),(1644,40136536670225),(1645,69827377504309),(1646,4686035998007800373303),(1647,562982942461566996),(1648,1040401338749927479),(1649,972891332455989384),(1650,9297861653862831333392),(1651,35738289143837),(1652,68723839320093),(1653,126457260458038),(1654,5704491030),(1655,10134134813),(1657,4362584124),(1658,4362567735),(1659,1040435979809628329),(1660,22542136016913),(1662,8449581680389965119635),(1663,1099005318040944804),(1664,571992890830938160),(1666,1071983719337238694),(1667,571992890495377430),(1668,562985691106394148),(1669,62871706577752443885592712),(1670,7563957791726800871560),(1671,1031442526463664276),(1672,127008962420909),(1673,129757741613093),(1674,860240859504279581),(1675,200664764760108),(1676,4612208489316181753924),(1677,53330676531260),(1678,9076622340864584368191),(1680,9335083944373252595860),(1681,1013428676904648840),(1683,8523224525001905701000),(1684,7932955736241568268438),(1685,1842007985816510510),(1687,1040457422299537541),(1689,8449437548707872800916),(1690,53330676514864),(1691,1144053406526062688),(1692,4611978786492121538582),(1694,1031424932129874068),(1696,562985691710398496),(1697,65289853509024612403519621),(1698,1103486374659940518),(1699,9335034403677772824780),(1700,1031430430090764457),(1701,1040432680737775752),(1702,8523251547150365376678),(1703,139103656788064),(1704,72241804197143180798927044),(1705,140203236565190),(1706,33551012273072582468943916),(1707,1837528577726980174),(1708,140203236311206),(1710,3579091728801565245449),(1711,1040457421293019305),(1712,138553901154345),(1713,563003285440069692),(1714,51682885484599),(1716,69826907922514),(1717,1013428676904665284),(1718,563000534513369133),(1719,999917878961578119),(1720,123157382332449),(1721,56631157776391),(1724,73752924623208216073109653),(1725,8523726935),(1726,30830486416546749686530052),(1727,9076798001593970114583),(1729,1108012516289085603),(1730,38386900045993434027507756),(1731,1022438075987951764),(1732,75566055071188231870718099),(1733,8449599694789079015572),(1735,572010485164728385),(1737,5839003656),(1739,53332622811168),(1740,64381498707634834069553192),(1741,126459139506230),(1742,29139809861637),(1743,8375677594009993519254),(1744,572025878662881333),(1745,2398355982998661496854),(1747,1040401339421220919),(1748,1071983720276615337),(1749,130855843766437),(1751,572017632325853246),(1752,1008926177124515936),(1753,31133160660864922755940356),(1754,999917878961954963),(1756,17047535735),(1757,1062975419295572101),(1759,5838733332),(1760,5839003668),(1762,9002857885317668872356),(1764,1783478785128718412),(1767,77078245444448234050519202),(1768,224855832305670),(1769,563003286044188737),(1770,66498890031625530464845957),(1771,47833655091229),(1772,8117526774614708363397),(1773,8523538514),(1774,22541934690321),(1775,28715308994614063085436932),(1776,1112492474403037317),(1777,53332152950839),(1779,563003285440184340),(1780,15302459555),(1781,292763115857379348),(1782,1108016365720846471),(1784,1342316552),(1785,56629010030633),(1786,38387490413871833339609132),(1787,2576175541550174882670158199341100),(1788,1476534280),(1789,46732801130504),(1790,69827377872961),(1791,463922444504588329),(1792,129757741752483),(1793,240187571441019951737509085201),(1794,8523538487),(1796,69827377741889),(1797,11208220727),(1798,122604070346817),(1799,30225285519868054475153412),(1801,90713400713236),(1802,572025880072405057),(1803,69822218352273219801628804),(1804,522450546083667988),(1808,8707894634869595381927),(1810,4095641094161963606038),(1811,1008898681883779112),(1812,47830903455763),(1814,126457260441652),(1815,4612176961917619044372),(1816,55617340012335922936791142),(1817,292763115253374996),(1818,436900846203625504),(1819,6510272597),(1820,454899300049461268),(1821,69218862431779353120219223),(1822,1139529467276009619),(1824,990910679572848773),(1826,74356059178275094828253334),(1827,292763115857453076),(1828,626468994877572400713564594212),(1830,9408695262138332397718),(1831,77075773310498890396647488),(1833,139103590449316),(1834,217707664891948),(1835,981897982156275784),(1836,7932987261437885997188),(1837,140199813152820),(1838,8449626720235536687237),(1839,139103254085696),(1840,16979329088),(1841,1107989974287311011),(1842,8449568153646822473861),(1843,140203236565158),(1845,2662693),(1846,2352982368923364421787225772146694),(1847,563017030140862524),(1848,1099008066954502340),(1849,604182446138422438739300499484),(1852,563013732343971891),(1853,1135026966690889852),(1855,58337644489923968843964578),(1858,125907236135081),(1859,981897982156013608),(1860,563009333223759925),(1861,554006529867948068),(1862,19275834340792590995299066704159719430),(1863,1819489987679658030),(1864,6198808639032118452264),(1870,9999933505),(1871,17593662578695),(1872,15089819475856402325521),(1873,40134926114836),(1874,6862949995027451101320),(1876,27203708975713965157335084),(1878,1031427681043259561),(1881,807167736801559840529993433094),(1882,16980418723),(1883,436884902143975441),(1884,67706081564503874487107636),(1886,436900846203306001),(1888,869299743725289634),(1889,14905261979071758606377),(1890,69827377872990),(1892,1139511872942481555),(1893,572010484829167637),(1894,59848580340443732211957862),(1895,8523251547150365376681),(1896,9076811516241478590662),(1897,8449478080004202184840),(1898,1107986675685154966),(1901,4280135550448905371693),(1903,15100510272),(1904,4686022498752313917487),(1905,5922750836580503042455890636734468),(1906,15302459560),(1907,1008892084881104917),(1908,628947897897719350262158770324),(1911,74356059200793093166407842),(1913,1108012517094187174),(1914,572010484829167671),(1917,58337681405931764137042065),(1919,29319956398883712532529156),(1920,3320796782122099712006),(1921,1103503968993730758),(1922,52232507088949),(1924,55012803184930330922893340),(1925,563000536661114948),(1926,30829305680793252013350916),(1927,125907840344228),(1928,35735470219272),(1929,40133650972679),(1930,127004733988935),(1931,3136216737647807332357),(1932,135805055565988),(1933,7674777890300112208007),(1935,37782363340203724858834988),(1936,4021840609816753848364),(1938,46733606707253),(1941,127007486189734),(1942,5922750836580945777829956307550212),(1943,3763527634444456624148),(1945,37479061875055253954797596),(1946,423386197420032007),(1947,53329065574417),(1948,69218234859628143854395412),(1950,1031448572972146821),(1952,125359358738473),(1953,125359359328352),(1954,139103590695076),(1955,30829932870091758138081284),(1956,35736879530001),(1957,98967321616436),(1958,125356406538292),(1960,139653278580777),(1961,1031444175731146949),(1962,19275834390316237638534209163440996356),(1963,19647295310230786880356356),(1964,531476439183843350),(1965,27203708975707367282163756),(1966,1148544913941913775),(1968,68727664771132),(1969,1139536614974202025),(1970,9335151509363719110844),(1971,9335151509363718848605),(1972,4279883343371408932869),(1973,4686004449718382747689),(1976,1639370194458026028),(1978,756690505009790997),(1979,8523220013702877814871),(1980,74357719596934550942761128),(1981,69822587354720235020370070),(1982,139653412798505),(1983,139103724937380),(1984,126458870366249),(1985,126458870956128),(1986,139653413142654),(1987,1139531116745236676),(1988,954878033323925636),(1990,391843407708028957),(1991,123158724870185),(1993,463918594066391081),(1995,950363987329343654),(1996,436896996301971476),(1997,1139528366354497600),(1999,572010484829044787),(2003,810733704968315012),(2004,9335061429123893952540),(2005,65894242622850078675615876),(2006,13423149159),(2007,405366852517289988),(2008,436891499951816733),(2009,222853690697250034376627003398),(2011,67707889638215354966122592),(2012,314466089639638480371205799965),(2013,139099495727144),(2014,572010484829118496),(2016,572017630178107414),(2018,53332153049120),(2019,12886081569),(2020,74356280566225577106915463),(2022,126459139768406),(2024,16980295843),(2025,9076811512392852299977),(2026,116561655005225),(2028,8302003220902126739618),(2029,2751643665),(2031,9076820523440800456902),(2032,572022027553513494),(2033,6715272442052011352117),(2034,14228553845),(2036,119688268350334854356123680),(2038,140203236565127),(2040,130300517253180),(2041,35062243352582663004487700),(2043,968374535534575763),(2044,999917878962077875),(2045,609133602681357510002217107588),(2046,4361203391989789400602839052197981),(2049,53330676514871),(2050,1139528367697477686),(2051,117657878831238),(2052,139103254085719),(2053,73751596254952032952402068),(2055,127007083225174),(2056,139102583685172),(2058,14295523431),(2059,139103590449315),(2060,13758652519),(2061,522468140014272531),(2062,73751264132466969684910132),(2063,4612208486567402504221),(2065,6510313552),(2067,287231409070629630438961053716),(2068,563009333559468052),(2070,103912238129181),(2071,130300651741276),(2072,121504424476732),(2073,222656809050118),(2074,8117540287063797563573),(2075,527425932573040667241065750621),(2076,68725651243059),(2077,563000534983155732),(2078,68725651185693),(2079,74357239914028594649227399),(2083,9372080965826292457557),(2084,563003284903239712),(2085,567041827846181653771925487748),(2088,562985691240636452),(2089,609124836788429574634028155030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180232cc5551069 0xc7e18f88410c32 0x38c2300c6210cb5 0xc7c38485f915ea) (w 0xbc6dd465b83b6 0xa4c1268bc70116 0x298c0d5820f1a4e 0xbe0ed8d5f00be)) (q (w 0x203c18f865b15e2 0xe940328c2a8117 0x21741b581631362 0x206415b8a891d9e) (w 0x22c40e8a631566 0x203c32d80fd005e 0x30ba017c1db063e 0x7f2045c14509da))) (q (q (w 0x944127808b15d6 0x8e40f6821104a6 0x7c5d189b100ca 0x21740b1817d10de) (w 0x19c39e414590ca 0xe943e88e5509db 0x7c0a2827d0526 0x2e406081631362)) (q (w 0x76c18f80fd0232 0x8e4017830510ba 0x1043a44145815a 0x22c0968153013e) (w 0x94c128824f0196 0x8443f7801f024a 0x4a41d2806504fa 0x10340f688650212)))) (q (q (q (w 0x58c1b5817d10de 0xfec38e404190ba 0xadc0a28e4d0082 0xc140ed831f015a) (w 0xffc6ac402f805e 0x3a92020c1db063e 0x10440c81a9010a 0x76c4078229005e)) (q (w 0xf9c2828864805f 0x373c4c4858b0a26 0x262c72680fd114a 0x203c017898f03b6) (w 0xbe18f8645063e 0x76c0178e6715e1 0x314438f402f863e 0x3d2a020c6910972))) (q (q (w 0x157464c408b805e 0x4b6394831e813f 0x51611b89db139d 0x34443186010d6e) (w 0xf9c020872710ce 0x203c6a98f5d0c8a 0x210418f86db05be 0x217404588690bae)) (q (w 0x404443786c3025a 0x11b2020c02f10ca 0x121442e408b8c72 0x2a4c2d8872910ce) (w 0x21bc431802f063e 0x30c30e886102fa 0x10601788410082 0x55c0aa8111025d))))) (q (q (q (q (w 0x15343ab87a308f6 0x2fbc6cb87711266 0x9fc5d185c518e2 0x5ac2cb83a5050e) (w 0x4044437872710ce 0x8e443180c310ca 0x27846e940d19082 0x5ac5908ba30a6a)) (q (w 0xe9413f8e5b0223 0x344420816b0472 0xdac1c7839310ba 0xbe18f802f0082) (w 0xbc4338727063d 0x10613f876c805f 0x12942e7803f0811 0x138433190330962))) (q (q (w 0x275c22a86271ee2 0x1dc478f8a750f76 0x18f430885a30ee6 0x2e8c47f8b570c76) (w 0x1cb443786e112ae 0x26dc13e8983047a 0x1c9c438837d02c6 0x1b74017886b0d82)) (q (w 0x166c41287a281a3 0x2c846e981111206 0x21bc2aa8c8f0a6a 0x5ac350840d02fa) (w 0x3742088c0d110ce 0x9e40958129020a 0x2c8458f843f0f36 0x5ac096cb4d05d6)))) (q (q (q (w 0x219c088815390c2 0x155466040d181a2 0xc02588670223 0x34606888652022) (w 0x218c0abc0c31455 0x2fbc463422981a2 0x4246e083f117da 0x9460bd89090b2e)) (q (w 0x21bc128860310c9 0x21ac360886102fa 0xa4e32b85c884a3 0x942175c55d0676) (w 0x94643380d1005e 0x944061886d10c9 0x21ac068886310ce 0x8a44388727005e))) (q (q (w 0x8a600f8db281a3 0x15642e1845b0df5 0x4245f6822884a3 0x8a62cb81651212) (w 0x1b0455c85590a9a 0x4044437802f10d6 0x21c3a5402f89fe 0x1ca4438431f896a)) (q (w 0x1026068885d0b3a 0x219406187e310c5 0x4b2204c409005e 0x5f4430812d82ca) (w 0x218c204886f08f7 0xbe01788650186 0x2f12089c0850225 0xbe017886701a2)))))) (q (q (q (q (q (w 0x168c0a785ab0751 0x21c4017881a81a3 0x244442d43a98e52 0xea44334409805e) (w 0x21c40718d528753 0x18547a68cdd10d6 0x218c43290110096 0x38e017884110b6)) (q (w 0x3d344358a7710c1 0x21c442086150c3a 0x38e204885d01c6 0x38c437817d02a5) (w 0x218c43383a910ba 0x54e0e48a2081c7 0x21ac0e4c1c31ab1 0x14146ff897d07ce))) (q (q (w 0xbc42d81150b2e 0x102606190108753 0x30c43283a910e1 0xea607188671082) (w 0x165434584b90e09 0x175c43283a901c2 0x30c435886107a2 0x21bc30a861d1e9a)) (q (w 0x219c42080e30812 0x11d434f85c281c3 0x216c2c9810f0a0a 0x13fc808886f005e) (w 0x8a40e840e390ce 0x130412887970ece 0x1414283804d0ce6 0x7b4362897d1aca)))) (q (q (q (w 0x43c071869d01c2 0x21bc017885b10ce 0x219c2cb84ff2022 0x38e0ba82ea81c3) (w 0x2194061847b10c5 0x21ba0e8c86701c2 0x30c43181d10fc6 0xbae070886510ce)) (q (w 0x41c21f8ea10f45 0x11dc7f98591025a 0x15546b885351696 0x7444318fe510de) (w 0x219c017885b0186 0x38617580e110ca 0x217204bc257012d 0x1874420415782ae))) (q (q (w 0xfec7ef8cae83a3 0x18ec30a886b0db2 0x149443789571c1a 0x21940e8886102fa) (w 0xddc0ab88630006 0xbc42e80e110b6 0x1c9c07041579082 0x55e0ab887103a3)) (q (w 0xbae67a81071a71 0x18f44eb86e51e3d 0x255c31383a10c7e 0x5dc3e843a98dc2) (w 0x216c13e829d130e 0x55e42e8157005e 0x12c443783a90cc5 0x3f940ab8e2d02fa))))) (q (q (q (q (w 0x21ac07080c310c6 0x21c4017885b06ee 0x2caa0abc85d03a2 0x43c43789571c4a) (w 0xbc42d88652022 0x255c396886e82fb 0xddc0be81570c76 0x216c43581d110e2)) (q (w 0x55e017885d01c2 0x39b20bec72d01c1 0x48433c810b0a6e 0x9944c389ad05c2) (w 0xddc58e8bd31072 0x26ca0e8c4810d8a 0x87c5aa855f0aa2 0xb842928c08843f))) (q (q (w 0x2f4c0e8826510c2 0x383447f8481043e 0x30c43189570742 0x1a743708ce110ca) (w 0x1b141bb817d10de 0xbc42e80e110b6 0x21c2017c1570bf2 0x1ccc070802f0e4e)) (q (w 0x42c789402f81c2 0x2f82070c3130187 0x149447241578af2 0x74664588fe82fb) (w 0x365c2e3823d1aa9 0x229c5ac8991167e 0xdf40b583a515b2 0xea61b1802e843f)))) (q (q (q (w 0x274a1abc357005d 0x85c02987b501da 0x35244ae86d1131a 0xc1c06a883b035e) (w 0x402c4b78bb08813 0xc1c41d86bb06c6 0x10ac21280e688f7 0x2142dd87b51806)) (q (w 0x11ec6a581d70c92 0x3354579829b132a 0x1024183883b0d76 0x3b45d840e781aa) (w 0x12160808c288813 0x52252c15b1649 0x2322260caa1207e 0x35411745378aae))) (q (q (w 0x385c5948a50845f 0x205c50f8f9b1452 0x34bc35b85d70db6 0x46417f45c3911a) (w 0x1b6c5148e17056e 0x173c2d4888e8b9f 0x1afc385870d06d6 0x34bc31d88170dc2)) (q (w 0x36a42e18899111a 0x2b244c58e4e8b87 0x173e2eb805500be 0x1bc40d58f5319fd) (w 0x385c2658a51028a 0x175c36d8f5d0b9e 0x34bc35b8da90912 0x1adc3f48b368b9f))))))) (q (q (q (q (q (q (w 0x226c26a85c28c03 0x10da2e1c8170b9e 0xe1478645cf97d2 0x18e62ba83d88c07) (w 0x1eca32bc815005d 0x196e35d8323192e 0x1a7e46a804b1191 0x1c162aa8c3b16dd)) (q (w 0x248238ec0f11259 0x25c23a5c6af01be 0x1d4e37885b31332 0x88a3abc10713b1) (w 0xb9c17283e904c6 0xb9622f8c228447 0x138401485e31845 0x305222fc95f1412))) (q (q (w 0x258a3b3c2a30d8a 0xfe421847d18aea 0x115c0858dde8fc7 0x4ac25f84bd0046) (w 0x252c51681250b92 0x5c42ab80d91446 0x3ab473f898c81b3 0xd042ae90388aaf)) (q (w 0x8a46be47ef87ca 0x171c6cb8475008e 0x1b0c2cb8c8d1212 0x11d60b2801f0252) (w 0x15540fd8535204d 0x203e0b286a301be 0x205621f8dc91d79 0x10ea40cc301005d)))) (q (q (q (w 0x149425486390056 0xfec60644a987a6 0x206e18084028c73 0x20761fa85af0921) (w 0x234241cc3410455 0x348a420c6c30d82 0x27b242dc4f50056 0xc465485d81be)) (q (w 0xef4689486191ae 0x40ba432c62710c7 0x14417a48678ac2 0xedc218486980a6) (w 0x21ae08d81191cb2 0x5400c83b50861 0x3f6443581470bc2 0x1782436c6dd0a4a))) (q (q (w 0x149408c8a71028e 0x147400a486f8dba 0x1b74292811b1542 0x1f4629387d090e3) (w 0x20e2452c305133d 0x167447f48398c4e 0xf0c0a484d2914f 0x2a1437485c504a2)) (q (w 0x275c12386e10b3a 0x5262aa86bf0d42 0x22f21e1cbdb005d 0x22ea269c3931142) (w 0x345a269c4d30e5e 0x8ac161862d054a 0x5945cc46e98d3a 0x1afc374832f12ce))))) (q (q (q (q (w 0x190476246e98dc2 0x1e8c49e46418b32 0x231e12282be9143 0x3eba472c33f0456) (w 0x4945cc87d900da 0x1b60ac817f0256 0xa6c3ec8f371091 0x1904450492d853e)) (q (w 0x212479b86190dd2 0x134c19383b3060a 0x1afc370806d11ca 0x15642a6855d0fee) (w 0x22ec39488bd125a 0x1b639988b30e5e 0x23943748641179d 0x4de76781368c83))) (q (q (w 0x19040cf8849060a 0x8ac16182bf0542 0x156434e84d300da 0x22ec39488bd0a9a) (w 0x1b639988b30e5e 0x131430885950cd9 0x1afc2ee82bd0cf6 0xa8409b42bd819e)) (q (w 0x24fa09bc2bd0582 0x103c27d852b1cb2 0x19dc15087ad0996 0x22d412286b70582) (w 0x207c1158137179e 0x155445785490d3a 0xc14065855d0fee 0xfc3cb87c30f36)))) (q (q (q (w 0x5945cc843f08e2 0x22f437086bf09a6 0x22cc2ac854d0e52 0x36c399872f1176) (w 0x3a7a09bc06d019e 0xecc0bf87d9020a 0x10fc2388137064e 0xc1414d81651732)) (q (w 0x1fdc2a6855909a6 0x22f437086bf0aba 0x22cc39788bb0e52 0x1b406780db0e66) (w 0x10fc5a28470826f 0x59442486bf1732 0x1b406d80cf026e 0x153439488bd0dc2))) (q (q (w 0x22cc39788bb0ab2 0x1ca445e406d8e66 0x1b439988b3106a 0x2d40a488bc80db) (w 0x2f6c45788b30e52 0x4de7658920816b 0x1fdc3948c571179 0x22ec036802f016a)) (q (w 0x1b639988b30e5e 0x116c24f8b350c59 0x1ae451e8b60816b 0x4940598c648293) (w 0x2ce084816508ea 0xdac59e42bd8b3a 0x20243d88119150a 0xc0404c884b11fa)))))) (q (q (q (q (q (w 0x22fc36e8355055e 0x3f45d7445b97b6 0x22fc22d81e10292 0x208c0b2859d057a) (w 0x13da0a4cbdb06aa 0x131c2918bb317fe 0x39041dc42bd8d76 0x116e35d84f70646)) (q (w 0x1a2c265811f1dd1 0x74c4cf411f8d76 0x47c81b842d188a 0xb5c16c836308b6) (w 0xabc1808bff1432 0x15242ae82bd0d76 0x362c4cf81be823f 0x77c17a8f9700a2))) (q (q (w 0xb5c16c8ec106c6 0x1aec15783011432 0x38a423a41df8012 0x77c065810902ca) (w 0x1fe415e87fb023e 0x15542ae81490fd6 0xbc03688350a92 0x39c05f411f8e12)) (q (w 0x2322073c8d50d3e 0x20244d5847b145a 0xc0407386dd055e 0x2eba0a4c171017e) (w 0xc040f08c8916ca 0x2e2a0efc83b055e 0x2d940749053034e 0x20244d588fd0f6a)))) (q (q (q (w 0x2dc40ef809910ae 0x1b745f38149100a 0x47c41d80e709fe 0xbc157830105be) (w 0x15743fc411f8e12 0x3d453f41498aaa 0xd644608f6107a6 0x1b8419383550ffa)) (q (w 0x3d0c1c6895483bf 0x2c1215ec3010d72 0xaf4157830103be 0xd6441088c083bf) (w 0x39cc16b83271dde 0xb7c0ef87f50172 0xaf441582af0602 0x6fc8188d8a83bf))) (q (q (w 0x25bc16c83271dde 0xc043fa80c50172 0xabc41583c100ba 0x2b8c7328f42818b) (w 0xaf40ef8529018a 0x174370830109fe 0x316157882b0782 0xd543fe8ee70ccd)) (q (w 0x3b9c09241bf864e 0xa7c1d9815902fe 0x77e4278fdb0fba 0x2a2c0ef829b186d) (w 0x1fd460288c1037e 0x17406288cd0232 0xabc1808ec10782 0xb5a062c0fd1056))))) (q (q (q (q (w 0xabc18080b9057a 0x17455288cc837f 0xabc18087f50236 0x2304433825880bb) (w 0x1ff416986bb0062 0x17416e81b3160a 0x31414b8353037e 0x3e0a018c2af0602)) (q (w 0x6fc3fa8051133e 0xbcc36d83011bc2 0x15c315827a80bb 0x6ce2a48d8a818b) (w 0x25520dfcc671502 0x2e40df81df8aae 0xc042d480c50fea 0xd8c1a4828f055e))) (q (q (w 0x1ff41ac88c11056 0x316193802f06aa 0x3141e980f51505 0xd543fe83591182) (w 0xbcc466805d064e 0x1a2c36e86db05e2 0xc601780310cfa 0xd8c7bd8ab11f05)) (q (w 0x176415830106a6 0x20ac36d81df1f05 0x391415e82d4818b 0x2faa0dfc2af0602) (w 0x16413887f507ea 0x1f743fe84b5148e 0x2db44bd815902b6 0x2d8c46083c50f36)))) (q (q (q (w 0x162c2d185a9119a 0x213c4ab8a850902 0x78414b88d9037e 0x2cf417d8e4506d6) (w 0x20ac1578301018a 0x16415e8b0480b3 0x47c46f803100ba 0xabc180806d0e66)) (q (w 0x1ca44704031805e 0xc0466b8c1680b3 0x3e1202ec83f03c2 0x1b641f89530aae) (w 0x1b467b8039182d 0xbc018872900ba 0x322c5b540318e5e 0x159a036c8cd00bb))) (q (q (w 0x402446640c59b2e 0x6fe11788ce823f 0x242a0efc5590c49 0x3a3c1b8422f8652) (w 0x3d740a2425996ee 0x1bc40458b36851f 0x19d461e408b93b6 0xaf619c8772852f)) (q (w 0xba16ac2970585 0x15b400740998132 0x14ec56d42dd8afa 0x22c2178cc0d192e) (w 0x16ea091c8bb0246 0x2c4a179c6470802 0x2502180c7f901de 0x75c779434990d6)))))))) (q (q (q (q (q (q (q (w 0xacc07682da86b3 0x20c03e87c086c7 0xdc62c68f588107 0xe36007836107b1) (w 0x45e08b83ed0a09 0x272c07e81c317f5 0x132418c43b39a0e 0xf662c287fa8633)) (q (w 0x10421f6c00f1f55 0xedc3fa87c713be 0x3a4442b442d87ce 0x1fea23dc84508b7) (w 0x223a24fc88f0676 0x4a2262c88d015e 0x541f644d39afe 0x1324376890087db))) (q (q (w 0x155e0b28a1c8a53 0xed22b3c205117d 0x13cc64b85470176 0x151e62985068177) (w 0x1bf22c6c33519bd 0x3b6c37e45dd8d52 0x3ce2312c6a9067e 0xddc6a0462b877a)) (q (w 0x199e25d8d188c83 0x13da336c1631089 0x1bb42b786b31692 0xd561aa802e8cef) (w 0x1e6a33dc72910b1 0x2c7c2cd87a309da 0x7ec5a5812d1642 0x4a429a801f02ca)))) (q (q (q (w 0x342a276c165020e 0x32c20bfc17f053e 0xba14fc5830a46 0x177c2e946e9a06e) (w 0x174e25d8abd0df6 0x174c33a843d05cd 0x170408188a9004e 0x1a7436285550cce)) (q (w 0x40e6638a4a804f 0x10f65f6810908e9 0x160c2b8890f1d0d 0xba23ac4c70a46) (w 0x36c09345c1960a 0x162c4ce45d380e2 0x199e56988428bbf 0x124c51986390691))) (q (q (w 0x202c569893d1086 0x131c33d8733109e 0x212c2a481890a46 0x1ccc41a884e8693) (w 0x1e621a4c3490cf6 0x10341a4884d0166 0x19ec399884f0b3a 0x196439788568693)) (q (w 0x19ec399884f0692 0x18e62ce867a8693 0x1bb657e85811dc9 0x2b823e1c4931279) (w 0x87a3ecc4950b7e 0x366210fc6bf0b3a 0x165c05947eb81e2 0x14d463a89028167))))) (q (q (q (q (w 0x21245198d0f1096 0x2cc426859b0b22 0xba404c1631746 0xdd4175481f92ea) (w 0x3ce079802e907f 0x29e2433c0031099 0xacc017486b8b26 0x37ac7ad82c28567)) (q (w 0x22861d183a704be 0x1fa247ec54d0b89 0x8409547e98d6e 0x5bc06b8dea9217) (w 0x30f411d8e8a9243 0xcc4351848d074e 0x8441668214891b 0x24c65128124925b))) (q (q (w 0xba1adc35b005d 0xb6401741a7834e 0x23ee47d802e85b3 0xba16bc2d7005d) (w 0xb6c017435386a6 0xb4e169802e85b7 0x3ea07bc2bb01ed 0x142c01740fb8576)) (q (w 0x3be077802e8a17 0xba074c0e9005d 0x3d401740ed81da 0xb36166802e81eb) (w 0xba35ac6b5005d 0x1ae401746bb8d76 0xc1e183802e8d73 0xba0d6c1ad005d)))) (q (q (q (w 0xc0c0174927924e 0xabe157802e8607 0xba158c2b1005d 0xd3c017434d869a) (w 0x6be0d7802e869f 0xba0dac1b5005d 0xaec18641b98372 0xc2615d8308861b)) (q (w 0x7020ddc2bb0375 0xaec1b241c18576 0xb3e167802e86cb 0xba1afc35f005d) (w 0x27ec017435d86ba 0x252e15d8a04927f 0xba4aec9d5005d 0x2a2c0174963941a))) (q (q (w 0x25ee50c802e92eb 0xba4beca0b005d 0x2abc017498b937e 0x265654f802e931b) (w 0xba4cccb8d005d 0x2dcc01749ad967a 0x26fe5bc802e9363 0xba0c6c18d005d)) (q (w 0x2d8401749d396ba 0x1826304802e93ab 0xba410c821005d 0x20f4017492f925e) (w 0x27665ff802e907b 0xba4f0cc19005d 0x31e401749e596a2 0x27ee644802e93db)))))) (q (q (q (q (q (w 0xba502c2bb1965 0x34f40174a0b980a 0x2866699802e941b 0xba50fcc43005d) (w 0x37640174a219806 0x28a66e2802e9447 0xba515cee9005d 0x318c0174a2d9da6)) (q (w 0x292e756802e948f 0xba531cc01005d 0x25b40174a7f9e12 0x2a0e764802e92db) (w 0xba545cf3d005d 0xaec0f84a9f9ec6 0x2a9667b802e83e3 0xba164c2c9005d))) (q (q (w 0x3ff401746d18da2 0x2ac615d8fa6955f 0x322191c323005d 0x40d401740c98576) (w 0x2af65e6802e9567 0xba099c133005d 0xaec019496f92de 0x2b26634802e8067)) (q (w 0xba570cbe3005d 0x80c01741e183c2 0xc5e18b802e8407 0x187a268c2bb09a1) (w 0x3994017461f8576 0xe601c802e95c7 0xba1e0c3c1005d 0x100c01744298852)))) (q (q (q (w 0x156e2ad802e8807 0xba518c2bb1461 0x39c017465b8cb6 0xd8e1b1802e81cf) (w 0xba204c409005d 0xaec82543018602 0x48e15d812295d7 0xba15dcd11005d)) (q (w 0x24b4017481b9036 0xf244c98b2e805f 0x8c0108a148793 0x24b63518f388047) (w 0xafa4c9c61511a1 0x23fa578c0e51e2e 0x3dac4b9414d829a 0x3da257ac2a305ce))) (q (q (w 0xe0457a4aff81b6 0x6760ce819b1392 0x1bce37982b10d35 0x2f7a57ac32705b5) (w 0xd3416d4b058a4a 0xcb415e434d8562 0x7340108e0e857b 0x1b3c15182e7058a)) (q (w 0x131c291890e8d9f 0x4ee09d8f48921f 0xb52589c1751f71 0x2b7c3ff42d58d52) (w 0x56443f8ccd103e 0x239c39988930ba2 0x62439388e90e5a 0x287a56fc5250962))))) (q (q (q (q (w 0x1b745d98ed11872 0x564473889315be 0x14942e8872d0e66 0x23a441784b1098e) (w 0x224a417c7270312 0x1cb447387331c12 0x624474882f0b16 0x184444a482f8e4e)) (q (w 0x12a422187e107f6 0x1b740c48893102e 0x131c29287d11766 0x1ffc30888008953) (w 0x217c4c189528fa3 0xfec59984a9053e 0x36d4538886f0b62 0x62429280170646))) (q (q (w 0xf4c42d43238e66 0xd9c7fd44a98a4a 0xdf45428ad90b16 0x1cb43da47e182c6) (w 0x1c9c3e087e110b7 0x2ecc36e84a90f66 0xc8c3998525098e 0x56432088948647)) (q (w 0x1c9c2e888ef0e66 0x22042d685250962 0x19dc47683230a8a 0x14942608a6d143e) (w 0x15142d68833098e 0x35bc1fe8ac08953 0x19f434384f70176 0x15142d688330952)))) (q (q (q (w 0x23b205dc4c70a4a 0x3f044ab88950e62 0x15c40e83890c76 0x19f427b80b90f96) (w 0x23bc07e8dd51102 0x12842888fd307ea 0x131c292890f0a3a 0x1b147f044a98646)) (q (w 0x3f41d78a588983 0x23b419188810982 0x14941e68ab31666 0x1e1c263894d0cfa) (w 0x12a405d8c1c8647 0xf3412483230177 0x304463b40bb8176 0x2ec308882e8493))) (q (q (w 0x20a419787668177 0xa8c5a981a10346 0x35c66688068347 0x333447a41a38346) (w 0x332c47441a38346 0x40f444241a38346 0x37da0d1c1a30fe2 0x179476f43238dc2)) (q (w 0x226a1d7cfc71892 0x18ec1d7880711ee 0x1ccc0c3809b103a 0x2b040438927064e) (w 0x3c0c0d18ff90022 0x131c07e8fd30d7a 0x178448784a10b5e 0x14942a48579015a))))))) (q (q (q (q (q (q (w 0x6428e80b91a1e 0x15d400b886f0ad2 0xc2a04dc0bb0aee 0x68c04d88210e66) (w 0x131c07e8fd30d7a 0x2b400b886f121e 0x343c29285490af2 0x15a400c851d0172)) (q (w 0x366c05d85770aea 0x5c687851110de 0x6428e80b90a4a 0x131c05d85750ad2) (w 0x2b639988948137 0x2b44768acd1249 0x23b447788e30d4a 0x15e42bb85490136))) (q (q (w 0x14946878511121e 0x15a400c851d0172 0x26e26380bb0aea 0x26c08e80510871) (w 0x14941fa851d0962 0x30742638fd30dba 0x26e05d85690aea 0x2ee2b5857b0bc1)) (q (w 0x255a08ece05117d 0x1e6a0c3ca851bea 0x4840d1c73d1b2e 0x2bc02543af81b6) (w 0x3f1c04987f28097 0xe404c44a182b6 0x1fcc25b81568953 0x222c5c387d5193a)))) (q (q (q (w 0x296407e85210136 0x2c48a41578db2 0xdac31d80cb146a 0x1945428ec5024e) (w 0x60404980a51dbe 0x32745c387f30faa 0x162c59b84ad1116 0x24e04d82ac8017)) (q (w 0x24c0ed85c30c85 0x3f4083851b10e6 0x148404d888b0db2 0x19c40054093898e) (w 0x226c04d8ccd10e6 0x16b459b85750b62 0x24c26385210a22 0x185c30088928017))) (q (q (w 0x1fcc07e88ea8127 0x1aec40f8a6b09ee 0x2cdc2ba800b0cb6 0x131c29085110b5a) (w 0x15d42b48b368017 0x2940ab865a814b 0x1484288800b199e 0x3b7a005c6d9098e)) (q (w 0x1a1417f836b12ae 0x36a41ac85130c76 0x1b6440b85d71546 0x294c43985b11136) (w 0x28d443940a583da 0x5cc04e8275199a 0x3434053807b010e 0x12840ad829d0fe6))))) (q (q (q (q (w 0x1ee25681591f8e 0x4ac0328b050a9d 0x224c005888d01be 0x1ec50e84ad014a) (w 0x226c2d785ad166e 0x1ee005888d0b62 0xdac1c48aa510e5 0x27454d8ede813b)) (q (w 0x1ee2d8889b00f6 0x224a04ec3fb1311 0x186415680a581a6 0x117a03dc07b108a) (w 0x25420abca091632 0x9d63d48e8d0662 0x2352156c2530375 0xd6619a833307b2))) (q (q (w 0x17c21ecc4610c59 0x1ccc466445f835e 0x2b6c21d44618aaa 0x12b615082d88943) (w 0x1cfc19a84d71ac5 0x99c4e444c18aaa 0x233226bc6c504ca 0x67c1ec4511843e)) (q (w 0x87610e88971172 0xf6646a87ef0ff5 0x2332289c729111d 0x95c01e454595a6) (w 0x223a01ec1b70bea 0x119c2c441b786b2 0xd042ae903a84af 0x153e0af85c886b3)))) (q (q (q (w 0x16243a2862f08d9 0x5a60b487cc88db 0x1f722b4c7030fc9 0x15a22e1c7fd0e06) (w 0x170c0b480650fde 0x12d4251846d0ade 0x19424984670962 0x15241e884370862)) (q (w 0x22141ac87f082d3 0xfbc48086db12be 0x132429e8cb50196 0x32fc3c881990b12) (w 0x13fc06a85630816 0xd662de81690d6e 0x201a233c95f1109 0x3ce43f989190e52))) (q (q (w 0x1a8c1e88855100a 0x14f668780cb101a 0xf445998f8708d9 0x5c44d44569901a) (w 0x343c065853d0bcb 0x1fea29ec54907a2 0xd6429e8c3f0bca 0x47a1acc54907a2)) (q (w 0x664620453d8aee 0x158c2058cbf0aef 0x14f40b488df0ffa 0x3f1c095453d86b2) (w 0x6ec04387330bcb 0x32d401682530196 0x1a243458f190bda 0x62c03283d10d6e)))))) (q (q (q (q (q (w 0xb400c83b684a7 0x8842eb8cbf137a 0x1fc40b788728c03 0x80417d895f0256) (w 0x6646d581bb0416 0x21c2f2420180ca 0x173405345e580ca 0x25c2f280890cbe)) (q (w 0x2f406582010be2 0x8841db8cfd0172 0x1ccc1e884b11aa2 0x94c300840b0916) (w 0x14f40c587a10aea 0x28c465a408982d2 0x25e1e880850056 0x22629e818b0112))) (q (q (w 0x1a2447088390bd9 0xf4435b8b631246 0x3c3a053c09b098e 0x29c29d85890aee) (w 0x237c68780971562 0x22404d87fd0ad2 0x2e405340bd86b2 0x19742f840a79a1e)) (q (w 0x29c227803702d3 0x2f421d82570a76 0x26c2b488df0ffa 0x8841ac80891a1e) (w 0x1e44205408987a2 0x62c2c440a78882 0x2bac34a807f158a 0x187c2688cb51a42)))) (q (q (q (w 0xf4435b80890012 0x132c72e80f68113 0x22427984f50d2a 0x52044c3d10d6e) (w 0xee4562807f19c6 0x103c34a84c9140a 0x1adc11084f3149a 0x2a5a05ec08907a2)) (q (w 0xfb450283b90946 0x62e1e882210996 0x80600a84a30fc5 0x12d43e781791351) (w 0x3ac1db87f50862 0x8840c58cb50196 0x15c410085790a92 0xf4404480bd0b06))) (q (q (w 0x94c04b84a084a7 0xf4404480bd0ae2 0x80454584488113 0x32d418c869507da) (w 0x1adc11080f3134a 0x25e1e880890266 0x10c455984b108d9 0xedc22184490772)) (q (w 0xf4404481330442 0x12ac3c940bd812e 0x1a5449742018402 0x80405e42539516) (w 0x2f6044825307a2 0x1ff43ee8ddd109d 0x1e8404b84930a9e 0x12d42a48cb50196))))) (q (q (q (q (w 0x884129844f0f26 0xf440448ab30266 0xba100c0bd0992 0x184100845f0cc2) (w 0x94c227879300aa 0x132465a81330442 0x8061e88089017a 0x4ac0b0815f0fb9)) (q (w 0x12d406587a1012e 0x1942648cb50f26 0x2f42278201086e 0x224099822104a6) (w 0x3cc0ea408987a2 0x2f66df8512812f 0x3cdc3ed85950fcd 0x3ce42e380bd149e))) (q (q (w 0x33e442b40bd8d46 0x32c05e87e502c3 0x15241e884c91b16 0x124c25a902302ca) (w 0x17b205ec0890a46 0x2b6c3a289af055a 0x12ac1e886b7017a 0xee437440bd8946)) (q (w 0x2b6c00a80191cf6 0x1fb20eac4a30956 0x15740b0420199f2 0x32c0798ce50402) (w 0x59405e81d51592 0xf4411090230a92 0x362a05ec4b50926 0x1cc2b7817916b6)))) (q (q (q (w 0x21345ea87db0d2a 0x2f431780d50bda 0x22429183d10d6e 0x2f625184ab096a) (w 0x6ca0b0c0b30a25 0x3ce40d9cc330196 0x10340b081d5866a 0x22434e852307a2)) (q (w 0x405e81af0332 0x7520b0c4d50f86 0x6cc15f41d587a2 0xf440b081688367) (w 0x3540bc87da82c3 0x11a42f6416993fa 0x1adc3178e5308be 0x165c46a420187a2))) (q (q (w 0x17242e385490402 0x5840b480bd0926 0x2f60448523096a 0x58626584c907d9) (w 0x1fd44af81d910f9 0x267c10b81130332 0x1a7479c88910536 0x362c2b887fc8227)) (q (w 0x1b3a100c0cb01ae 0x257c5da8243065e 0x21f40878f2f19be 0x3ce40898891060a) (w 0x10bc1e885db0402 0x237c34e81ed1b62 0x58405e88cd023e 0x149c29184ab0946))))))))) (q (q (q (q (q (q (q (q (w 0x28fc43e42538112 0x85c10883030386 0x28b422f88910cc2 0xf441108253035e) (w 0x2f429188cd085e 0x149c25584a302c2 0xc443e42538112 0x4a4448810f055b)) (q (w 0x50e039816d0286 0x50c04bc0970ff9 0x1f746d888cd081a 0x148c08f88df096a) (w 0x128c0b080bd109e 0x50e04485270956 0x1cc0a182011be1 0x12d43ee8db1109e))) (q (q (w 0x12ac2518161017a 0x362a0a1c0890a4e 0x85a1acc57101d6 0x3e340cc887d060a) (w 0x3ce4448829b1882 0x148c46683d10402 0x28a234c0890a4e 0x117c07683630c4e)) (q (w 0xf4435b8469035e 0x148c08f88df0d3a 0xd643fe816d085e 0x1f746d8814304a6) (w 0x12ac2518161017a 0x28e0448527096a 0xc141088e1310f9 0x1fc21a811300c2)))) (q (q (q (w 0xd646c580f10fea 0x224414d80a30ae2 0x237c34e82011e72 0x149c1e88523023e) (w 0x315437e40bd8112 0xf9462086750332 0xf4405e87fd0682 0x148c08f88df0d3a)) (q (w 0x297205ec0890a4e 0x184448802f04fa 0x1fd403f8435145a 0x8846c58a2301da) (w 0xbe044852707a2 0x15242748af50cc9 0x237c05186b7005e 0x2242938523023e))) (q (q (w 0x1a5c1e8845f0c4e 0x25c05e81af135e 0xbe0448527017a 0xc1c030c83f1121) (w 0x176c0798a471d72 0x149c291811f11be 0x3c6a04bc3d10112 0x44e22480bd80fe)) (q (w 0x158c6c58a2301da 0x6bc7878db1012e 0x47c05183d10442 0xbc04485270a46) (w 0x238437085dc812f 0xdec448872911be 0x23342ed87fd0682 0x149c291811f11be))))) (q (q (q (q (w 0x7aa0a1c1ed0112 0x5b63948dcf0612 0x50c07880eb0891 0xf4405180bd0442) (w 0x10d4243816c8287 0x22420b6c64b017a 0x238474481eb8e52 0x50c6c5854913ae)) (q (w 0x3c3c2f88db10c4e 0x148c08f88df07a2 0x2242938097005e 0x1a740ea81ea8287) (w 0x25c291811f11be 0x50c0cc80890a4e 0x189c45586628403 0x3ac6c5854913ae))) (q (q (w 0x310444887fd0536 0x1a7446688e103aa 0x25c291811f11be 0x11240cc80890a4e) (w 0x8841e880a3017a 0x2f610081430362 0x251a0d9c3350365 0xe0408780b11b0a)) (q (w 0x96c4d5895710fa 0x198c51c88e10c76 0x6cc448829b0e52 0x1e4431886890d2e) (w 0x2f46d88455158a 0xbc04b81430332 0x237c46680a30d6e 0x2242938523023e)))) (q (q (q (w 0x120c0c581ae805f 0x1a5426489af158a 0x2382017c6b7005e 0x21f46e785030b52) (w 0x121c24488db1f26 0xf421a89bd07ce 0x28145188ac507da 0x1a5426584c909ca)) (q (w 0x88434586910972 0x1b0c05183d10d6e 0xbc4278523119a 0x16201ec0890a4e) (w 0xdc6c5854913ae 0x224431386330376 0xf401781990366 0x149c291811f11be))) (q (q (w 0x39c47c1403d8112 0xbc1e886b7007a 0x3e0a01ec0890a4e 0x149c017803d197e) (w 0x14417f403d8112 0x36c202cc43500a6 0x25e34786f1158a 0x3e0a058c05f1f91)) (q (w 0x224293802f0072 0xfdc7c040bd807a 0x37cc0a78dfe8287 0x354c03288db0252) (w 0x28c1e88143086a 0x21f4087802f109e 0x149c29188cd017a 0xacc34d40bd8112)))))) (q (q (q (q (q (w 0x354c5458161076e 0x3e0c2eb87911fda 0x1adc11080bd012e 0xf401780890a4e) (w 0x18cc0da85f0812f 0x25c3698f82817b 0x25e0448527005e 0x4e444889130559)) (q (w 0x32c07987fd0676 0x275c37e85491b16 0x1a2434585ed0c4e 0x23341e886b7081a) (w 0x2384370803d0d3a 0x148c08f88df012e 0x3bca0a1c0890a4e 0x3b411b87f503c6))) (q (q (w 0x15241648d8b0dea 0x189c6d8816113ae 0x1e4473889bd1516 0x50c7c185d7197e) (w 0xf405e809711c2 0x88408f88df005e 0x149c29183d10d6e 0xf6569802f8112)) (q (w 0x32144ef85ff03f1 0x6da04bc595021e 0x25a0a1c8d50e5e 0x1034059409781b6) (w 0x35401780bf029f 0x6d63448bdc817f 0x144c390883f11a9 0x148c05f81b791ae)))) (q (q (q (w 0x6da05fc03d0112 0x6de01e80890a46 0x49406585491b0d 0xf4408a81650b8a) (w 0x45601781b70b2e 0x38ea0c5c4c90315 0x664017895f0196 0x120c4d781af0316)) (q (w 0x1adc08a8ac5017e 0xd9451d40bf836e 0x14ec29f872912d2 0x4564c786f10ae2) (w 0x235a0dbcff10be1 0x103441a88f50166 0x78e01780890a46 0x78c0fccab90a25))) (q (q (w 0x152401780890a46 0xafa0f1c72f073a 0x16140cc8143187e 0xf4437b8e5301aa) (w 0x21ca0a1c0890a46 0xbda100c8850366 0x3bfa104ce210412 0x171423b87a300ce)) (q (w 0x31ac2e48129003e 0x160c1ec8a2506e2 0x3f4325874508aa 0x4541048d9f0cc6) (w 0x66439a8201131e 0x17c434486971082 0x88420685ed1ce2 0x28c29385230d6e))))) (q (q (q (q (w 0x1a8c2718549017e 0xbc0a183d11d0a 0x2352104c08903c6 0x1b7c37d82539572) (w 0x6cc59b42ad8a92 0x217c3f941b39cf6 0x35c08981b30ae2 0x1a6c15082c1058a)) (q (w 0x179c35b822114a2 0x138c0cc8201055a 0x189c31881b1017e 0x1a8c0a181e30412) (w 0x22429180a3005e 0x363c44c411387a2 0x1b5c00089d711aa 0x148c26a82010226))) (q (q (w 0x2242718549017e 0x189c0f1802f0286 0x1712089c1990412 0x21c6e7858b1f8e) (w 0x4543a2816d0c96 0x148c02e868f0a92 0x3a24439405d8a92 0x32fc4d7805d110a)) (q (w 0x82431386310226 0x88474281e30286 0xbc051808907a2 0x7e202ec549017e) (w 0x2ae446b41138a92 0x15244eb8e890226 0x189c2a4852304a6 0xbc1e88e530be2)))) (q (q (q (w 0x246400041138112 0x50e01784d50226 0xc343498a6905f1 0x122424387290e3e) (w 0x263c36b8115001e 0xb421a80a70286 0x1adc11081bb0012 0x224051852307a2)) (q (w 0x31ea053c05d0226 0x4563948717061a 0x1b61b58daf00d9 0xec402881410775) (w 0x158c0368c7b05fe 0x265c3298735086a 0x1a2434b81150002 0x93c0f485ed0c76))) (q (q (w 0x18843198dbb1b56 0x1adc26a80a7044a 0x28c293852307a2 0xcc0448549005e) (w 0x38ca019c05d0226 0x1cbc7cd87fb187e 0x135401980d50b0a 0x44c0cc80890a46)) (q (w 0x17605988848067 0x1034019887b01aa 0x22405f802f0a46 0x165450388848067) (w 0x148c43d888701aa 0x2242a480bf005e 0x87c000406d8066 0xc439a8e531f36))))))) (q (q (q (q (q (q (w 0x148c26a840d00da 0xcc044802f0a4e 0x264c426406d87a2 0x1bea089c039014f) (w 0x330408941418d3a 0x152401984e9141a 0x50e0448523005e 0x44c0a180b31131)) (q (w 0x1c842748a0d0062 0x148c017803300da 0x172019c40d0112 0xcc291887b0e42) (w 0x1034044802f017e 0x53c442403380da 0x224291887b01aa 0x6d202ec02f017e))) (q (q (w 0x36aa036cc4f0c96 0x17b42f88697022a 0x89474286210c66 0x1b5c05183d10d6e) (w 0x2c402c40bf80ba 0x9ec02d843480b3 0x193414681d300fe 0xad44d782370376)) (q (w 0x28c1e880590d2e 0x88405f898f0dae 0xfbc17f405b80ba 0x1d8c10581ff086a) (w 0x28c1e886b70376 0x88405f898f0dae 0x148c02d900700ba 0x1b420541138112)))) (q (q (q (w 0x81c394830c80db 0xba417f806d086a 0x401c08989af0d2e 0x22429183d100b6) (w 0x2fc4c786d70146 0x10d202dc05d0442 0xdc01589af00da 0x148c1e8805b0012)) (q (w 0x2fc4c780a30112 0xa3a02dc05d0442 0x88405f805b0bae 0x224272805d0d6e) (w 0x1b640187ce80b7 0x2fe3518f9f0589 0x4aa089c3d907ce 0x10d418f806502be))) (q (q (w 0x32c05180eb0226 0x18bc0cc80890a46 0xbc26a805b0002 0xf442f686330376) (w 0x44e35b89af006e 0x10d418f806500d9 0x28c1108113076e 0x18cc0dd802f0196)) (q (w 0xdc35b83d10bda 0x2294447406d935e 0xf9c05f88d503aa 0x1b40ec807f086a) (w 0x431786330376 0x26bc2f68199006e 0x28c1e886b709aa 0x32c351805d005e))))) (q (q (q (q (w 0x224291805b09ca 0x1641b581d080db 0xf6446a80eb0f8e 0x1a5c344805d0146) (w 0x13540008e49006e 0x148c02d8c0f005e 0xcc1e881990112 0x6ea05fc06d0bce)) (q (w 0xdac07e8dab1b3e 0x1c2c387891b0c76 0xb1433a80bf0b2a 0x32c351805d0146) (w 0x1b40448523181e 0x16c00080370332 0x183205fc02f09aa 0x20044eb88e503be))) (q (q (w 0x44e3f788b9100e 0x5c43a88d730345 0x23d447688050b2a 0x102c59c84730226) (w 0x3c421a83d907ce 0x32c004801d0056 0x3ecc2e3402b981e 0x1d440958fbd1b2e)) (q (w 0x4562ca8bed02e2 0x1641b583951ad1 0x45440280eb0776 0x23d447685951ae6) (w 0x1a24065840d11aa 0x226a08acc0f0d2e 0x50e1b58ec103a2 0xeec075811307b1)))) (q (q (q (w 0x45479c814300b2 0x17c431386330056 0x1a5c2eb80bf1ca6 0x16c607806d0d12) (w 0x148c1e882210196 0x17401780a30112 0x271c053402b8d46 0x313c2448dcf0002)) (q (w 0x24016843507ce 0x62c0d88633137a 0x1a2c34884b902c2 0x362c4d785ed158a) (w 0x88426a802b1b0e 0x22429183d10d6e 0x174019802f0146 0x201409d8b128057))) (q (q (w 0x235442b88990fca 0x18ec0af89570b8a 0x2540c28491122a 0x322c2db807d009e) (w 0xdac4c784350002 0x18bc1dc805907f2 0x2a2c34584cb02c2 0x28344d785ed158a)) (q (w 0x13546c38d8b1592 0x28c29386b70442 0xf4405e8033005e 0xac157840d0062) (w 0x13e044852300ba 0x23d436b898f00b1 0x235420488991426 0x28c04485230442)))))) (q (q (q (q (q (w 0x103401883d1017a 0x13c02e802b055e 0x17b41678f6480b7 0xf4435b862f1ca6) (w 0xce027802b0066 0xdac4c781d10001 0x2adc19c876e80db 0x20043f988110b2a)) (q (w 0x15342ae8559093e 0x189c37089d70456 0x1a2436b85ed0002 0x3f4498407d9082) (w 0xb34036807d11f6 0x2f435b822109aa 0x148c01c884107a2 0xbc02780f30196))) (q (q (w 0x174206802b0062 0x1b6019805b0112 0x50c47f8bef100d 0x1641b5898f1916) (w 0x1b478c89af0776 0x3b407a803300b6 0xabc420804f01e6 0x17401580bd0072)) (q (w 0xf4411080a3005e 0x2b92015c0890a46 0x8a2017c7bd0f5e 0x149c22340338b42) (w 0x1660258798809f 0x3a1a02dc7331089 0x2bf477286ed0fd2 0x13dc05c8ffa80bb)))) (q (q (q (w 0x51c55085ad192e 0x17436c86b70b72 0x202c57e8ee50dda 0x1b629084c70136) (w 0x216203eca5f1089 0x213402c807d0e4e 0x1f2036c73300da 0x16439388590e66)) (q (w 0xfac2d089b280fb 0x204430683491092 0x1a7437082510d86 0x213c02c847d0b2a) (w 0x284c422408980da 0x1b442789090112 0x164c435843c8113 0x21140bd80590d86))) (q (q (w 0x1b442780890cf6 0x4a402384708147 0x10fc0848505003e 0x2fb42e28d970a9a) (w 0x21140bd80590d86 0x1b442780890cf6 0x1b442785970146 0x16610f8858808f)) (q (w 0x22603687ef109d 0x30f47b08b4d1aad 0x1dcc0bd8933066a 0x18440d240a384be) (w 0x268406d8853014f 0x19d436f8d090586 0x1db42c5875d0146 0xdac42c869d1266))))) (q (q (q (q (w 0x237419a83a704be 0x2114427817b091a 0x2e8c42240a38cf6 0x32d43088850817b) (w 0x2d7c66788530fd6 0x11c4268523098e 0x31d424b8288817f 0x162c47e85c71b2e)) (q (w 0x28c3ba8849017e 0x97c24680bd0e82 0x1fb40bd88dd074e 0x1b5442283350112) (w 0x1b442788590cf6 0x229a044c047109a 0x10fc3b980a38716 0x1afc3708b990ab2))) (q (q (w 0x33c27340bd8a9a 0x1e6c05e88e501b6 0x21247b085590a9a 0x2e646d088450692) (w 0x1afc036884f0dc2 0x1afc05140bd8112 0x213c3708b9912ce 0x28e19f86bf00da)) (q (w 0x28a05fc58f11f9 0x212405e80bf2092 0x2246d088450692 0x3b12051c06d109e) (w 0x1d045f8899104ce 0x28043db87b9179e 0x2f635f86f90c5a 0x28a05fc4d70e19)))) (q (q (q (w 0x28e036884f02ca 0x213c04486bf1681 0x2b52044c0a300da 0x28e33d87091906) (w 0x28c3f683c30ccd 0x224036884f0cf6 0xf8401c8afc8147 0x263c4d041138012)) (q (w 0x2dd44e985d906b6 0x2af4089844f173e 0x111437885b31b12 0x1aec263880b0896) (w 0x11c426818d01e6 0x11c02e884c8227 0x210c044811300bb 0x211410f8859107e))) (q (q (w 0x44e036884f0146 0x176089857100b9 0x216402e847513c9 0x224023884d043e) (w 0x28c422806d109e 0x38c23b8bee808f 0x157437f86e30b92 0x11c3f6847b00bb)) (q (w 0x213c051884502f6 0x11e34e86f700da 0x11c044c72110ad 0x3eec036884f00b2) (w 0x215a023c04710ae 0x213a02cc6c71c2a 0x16410f806d8e5a 0x21141a48fac80b3)))))))) (q (q (q (q (q (q (w 0x91c05e405980b2 0x15544eb8251061e 0x1a8437088ff1cde 0x1c846e988568147) (w 0x16433d884510b2 0x274a05ec0471096 0x38e3d289ed0372 0x216405e8727109d)) (q (w 0x20fc421405980b2 0x21c46da80e2817b 0x18ac51b40e38a4a 0x44e19a86a701be) (w 0x1cb408ac12d109d 0x4ee023884b1092 0x50e0238dd31095 0x211433d86bf0145))) (q (q (w 0x11c42585db0286 0x28c399884e8147 0x51e424813b10ae 0x44c47f80391271) (w 0x11c42587090d7e 0x53c0a38844829f 0x28c427872710b2 0x214c424813b10ae)) (q (w 0x8ec4e040a380b2 0xc0a1884e8277 0x11c425884d0096 0x15cc7434147908a) (w 0x1fb41a885810caa 0x212c405884f188e 0x2e3c1398845008e 0x1ac41a48147151e)))) (q (q (q (w 0x214c2eb80a30c6a 0x21140a1885700b2 0xd240a380d3109e 0x16602c88530146) (w 0x191442c893912ad 0xe2051c63b10ae 0x212c05181438982 0x215a051c857008e)) (q (w 0x2114023884b0286 0x1bec5e188588287 0x11c42586a113ae 0x51c3138428828f) (w 0x50c7bc826f0982 0x162c42280a30c0e 0x155436c85d700b2 0x18e4023884b10ae))) (q (q (w 0x191442c40a380b2 0x167439088588287 0x8da051c0590146 0x1b642eb821b13a2) (w 0xe244d98956828f 0x210c0f3825b0b56 0x275c297855f028e 0x18c442b88591d0e)) (q (w 0x189c31787270c66 0x212c2fc80591016 0x37b4051884f008e 0x175c30386050802) (w 0x37c50a41478db2 0xec7c482690072 0x17b42f783bd0332 0x11c42586a1028e))))) (q (q (q (q (w 0xee36c85d70c0a 0x51e06f8e2f10b9 0x28c427811300b5 0xec35c86b110ae) (w 0x210a01dc0471096 0xec31d89570712 0x53e782895680b7 0x1640a781430075)) (q (w 0xec31d80471096 0xef40cc8a14829f 0x57e06f85ed0bde 0x213c0a7872d10ad) (w 0x28c036414f8146 0x53c01c805a8147 0xec0a180a310ae 0x16e54187ec8077))) (q (q (w 0x10fa051c03b18bd 0x21120a1c5a30b56 0x210a0a7c8571bfa 0x1ae422a80e305d6) (w 0xaf423d8335087e 0x2b6442b8845064e 0x17440ac814f0c7e 0x213c292872d0962)) (q (w 0x16742d185ab06fa 0xec42980590b16 0x28c4248349108a 0x10ec23285e081c7) (w 0x1a0c2f9802d086e 0x202c1ea84cd0d2a 0x7c1428748829f 0x2c7c1d28da30252)))) (q (q (q (w 0x210c07e83750cda 0xfc1fe8c130a2e 0x202c267814f0772 0x1642c580471096) (w 0x1034071867b108a 0x33b402d8856829f 0xc2c1ba82eb1e4a 0x11c4258db51086)) (q (w 0x213a02dc0fd108a 0xe9c42b87271012 0x6e44e9832706be 0x1fb406580df0d72) (w 0x1643368ced024a 0x38c33d884510b2 0x103401d80471096 0x248c02d87a501fa))) (q (q (w 0x162c0a78ccf0cf6 0x38c42c86d500b2 0x216448180888077 0x19ec42280471096) (w 0xec292884f01c6 0x53e456808880b7 0x331c09480670f45 0x1e6c7f980dd1ba2)) (q (w 0x53c0b6c6a1087e 0x1642c8805b0b7e 0x213c0bd840d10b2 0x38c33d88450a4a) (w 0x16e01d80471096 0xec292859b109d 0x212201dc05b00b2 0x389a01dc03b0146)))))) (q (q (w 0xec42680590006 0x2bf201dc0471096 0x13841de86271ce2 0x1ae401d85491412) (w 0x11c42587ed1492 0x166023884b1eea 0x49409580430625 0x212c7ba816f0d42)) (q (w 0x11cc3988845008e 0x215c2bd856b1d0e 0xec2a4884900b2 0xe405e40598fda) (w 0x15242bf88571296 0xec023884b073a 0xb7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139649050722388),(1,15100207189),(2,10847144930335655264275),(3,25389360799403214108672004),(5,8523409190181766955072),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,2147663877),(17,4280027460207342854149),(19,20771155050726369070395988754315935766),(21,15369674953),(23,1842020079907446816),(24,106115153592372),(25,531481387388821580),(26,116561655931021),(28,127008962437172),(29,125908846706728),(30,1031441426146123831),(32,14610114072242869862441),(35,14295564328),(37,8322211925),(39,68010268698600647618175121),(44,8449622205637571346472),(45,69823915704932879485640744),(46,37783211944467164335177757),(48,1008911878036652087),(54,139099495989288),(61,8523409194579947683904),(62,123706333126696),(65,9371851293243634425982),(68,140199007846440),(69,42374233817499560178838475746980413504),(70,1013427578131185728),(73,69823509822540955416862784),(75,38386973832958183658029077),(76,1026874047126208553),(77,123709488275657),(78,8781690628810659520681),(79,68725986951197),(80,126457260245020),(82,69823768085962437826478144),(83,10773362433999937773572),(85,138553901154377),(86,126458937524288),(87,16979255381),(88,9076694405056833142919),(89,68725987008584),(90,32946918298147842523758608),(93,76472860120872193237770402),(95,38387896309777306009116719),(97,40135865565191),(98,2515258979633616757054436358225948),(99,1135024762365378625),(100,5111711971772292256281481385705525),(104,4685900883421171277865),(105,1040457423105220809),(106,16980287575),(108,53332018651165),(112,35062243352582662803349524),(115,1135024766794563636),(116,86321663205428),(118,117107988783156),(119,86321663090740),(121,117108525670452),(122,117107988668468),(123,702643465285042229),(124,15436906659),(125,954845044417790005),(129,1787958191271862276),(136,563003285574426689),(137,1031393039849365557),(138,1008898681212575784),(139,423386198628032519),(142,963886877013344311),(143,139103255052384),(145,8523359642333554999349),(150,6510256201),(152,9371914363979785339006),(153,972894630654926900),(155,4686036008453832106069),(157,4279914871318385139757),(159,37782510801541033137176588),(160,68727664902236),(161,224308895670348),(162,5172618633494152180603390147264674),(163,563009882509713444),(164,954848891298914397),(166,4686036009550994481175),(169,463924093772029993),(171,309512818251466987139720642580),(174,35736074240020),(175,73753182891143737832546357),(176,117112150016204),(179,1008885487811174433),(180,7896165809441477500961),(182,227808171195762626724364877856),(185,16040190086),(190,4564091872093458728512109260570781),(191,7674768878700193783944),(193,16949421671890264452108659426204991492),(195,38388006922695450907066412),(196,1031445275377049801),(198,8117535783463230349364),(199,1148544913740587177),(203,8449342941223417585685),(206,38387748452092991066390565),(210,10773348923201055662084),(211,95119098552372),(214,92919806599220),(215,125905424130100),(218,1148548762098712766),(219,8449491581454282096700),(220,125905155432500),(222,563013731471810620),(223,139103523487844),(224,1026915284114505781),(228,140203236311079),(240,8449478085502699847732),(245,140202765713472),(247,292188910518474554870438731817),(248,139103723774005),(253,563003286044188704),(254,1764730585858829741031511661101060),(257,1040457420957360180),(258,563003285440045109),(270,110016861793418370311692329),(271,8523620417),(272,125908377215139),(273,2515310964047142346650864492707862),(275,76171329606201894363226164),(277,69827377856572),(279,46733606740021),(280,572022031244599355),(282,3136207726600731828256),(283,102266259734690),(288,125359426093156),(292,4990007617582904262690735348285575),(293,105016045478050),(296,4612235521360111845453),(298,8523364137141049639047),(299,9298167940976811319452),(300,14905541204447678767136),(309,140204176105638),(310,138553901777020),(312,13825794191),(314,1293582073337148342558435469907224824335450118),(315,869295344739205284),(316,218257957208073),(329,2535588431865418743148354831089696),(331,563009331411722291),(335,7933059331129169125523),(340,101553347930352102320373776),(341,77077544427583856064520274),(343,12282388532),(344,12550823988),(345,12013690932),(349,127008962355252),(350,1842040971433844782),(351,32988905898004),(355,69827176415294),(357,900800198816596009),(360,69825498619933),(361,846777896022474804),(362,4612172442925298786324),(363,9002857885867223187508),(364,9002839868169239298100),(365,9002857882567748780084),(366,1013431426018943109),(368,34088551759894),(370,4021840607618468773892),(374,1135012667737473111),(376,604182144755661911752630124677),(377,127008023109798),(378,855785096552431766),(382,46732801212438),(384,7822090597270244720668),(385,101717107875892),(387,106115288604724),(388,105565532897333),(390,105565532782645),(393,35062243352582662803062790),(395,609140250887782074881311670324),(396,9002997515050206601364),(397,1144052856703123543),(400,1040455773166428295),(401,314474553264245060928763543596),(411,69826371108911),(419,37478951172067865758367772),(420,110513871978536),(421,29140346839060),(422,9002853371271070253108),(423,139100906020916),(424,1139514621251829917),(425,106115557072948),(426,106115556941876),(427,139101174472756),(430,139100905906228),(431,139100905775156),(432,995412629462950021),(433,9002970478055991173172),(435,959356339216719933),(436,10134659137),(440,531478088451285014),(454,65894427121817113412665477),(455,140200551833772),(456,68726725238869),(464,4612235521357964099629),(468,869298643609600052),(469,1013427027637207176),(470,15436677221),(471,1967626491485306554722645574828038),(473,571995401465826033167269027893),(474,887298196832829572),(475,896305396087570564),(476,950348591616016516),(477,124804368744580),(480,609124836751513567388557918260),(481,959372835784204340),(482,68726255427661),(483,15436906696),(484,4280099535395781509125),(493,7084252354571519131708),(495,954875284611965060),(497,1026937276696404100),(500,531458295094239254),(513,7932928714642998607924),(515,963883583378350214),(516,9298118361792853803060),(519,9003002018649833971859),(520,15503483006),(521,270245116848013317),(522,35738288988177),(525,1783478785128742988),(526,436900845800652809),(532,589330793846625478553500041268),(534,571996005891846866384056254519),(543,224306412503116),(545,923326993851793540),(547,68010268698602296885616785),(548,932334193106534532),(550,247615211824315199224088666133),(551,986377388634980484),(552,51682885427219),(553,119860593524899),(557,9297915703653281800232),(560,7896075727001489162325),(563,9297978736455073431572),(567,216057591799814),(568,224851335888900),(573,9298023796647515365416),(574,69827377619015),(575,69827377635407),(578,255033179546539802133392449540),(582,562985691106353184),(588,46731995824133),(590,53332622778385),(594,3691225096),(596,8523219974117707382825),(598,9002839860471583375411),(608,8449171789044414685237),(610,1139528367697559616),(617,74357129229057803178737672),(620,8523220012053610373207),(624,50583239688212),(629,40135865663495),(630,68725986992183),(634,990910679573102740),(638,9261364524272049627284),(640,562999987039543368),(642,51682885550102),(644,382841705675980841),(645,1103494072113332276),(647,9408879935014238273736),(648,1008923972798693441),(649,140202094542912),(654,1013428127551529110),(660,76473634929166983102111922),(664,139103657705574),(665,126459139588160),(666,563003285440143392),(667,9298113844446847803421),(668,4686036000755103023157),(674,1008923972798693431),(675,19608181959033434067323578772849999876),(677,8781690615065086386311),(683,53332018651189),(685,9335020892328060756020),(690,2515306021959461808328657206476820),(691,64685353331873199203819573),(697,9335151509363181977757),(704,127008962699471),(707,9335047910077265846336),(710,562985691240636436),(719,139103656788032),(720,7919591511),(722,68723839180817),(733,130857387475110),(736,9002857885867223064628),(737,8264843985735029006344),(741,970580657874800283588296359942),(743,4685771473528129174804678913048712),(745,40135731363845),(746,8523427196324475748404),(748,15436906723),(751,14965989446),(752,8043748802220925706402),(756,40134791921671),(760,129757741613220),(763,130857387319462),(765,125357748912192),(766,69826907660338),(769,252558810625198520023753236484),(772,8412688192242478899252),(775,571983915489803958286568579094),(785,972890232944361608),(786,563017027187785773),(788,2140043014223769698320),(801,125357211066432),(808,972894631259349128),(811,77078282130749906077515828),(812,69827377766485),(818,68726725247036),(820,68726725247027),(821,69825901027369),(823,69825297104947),(829,106114147401768),(847,138552828133500),(854,30527775292244086690578438),(858,16980549684),(860,16443547700),(861,16443416628),(872,1031441425005322292),(882,563013732344012859),(883,109964048523328),(885,140200619008163),(889,77078097897519442973646900),(896,38385719337267581029810204),(898,37782658542155949372768262),(904,69826371108926),(905,626471413061253001856599474333),(910,73752444949314405024374917),(917,35737819324454),(923,213856219611140),(924,8523276326),(925,216055242866692),(926,218254266122244),(927,4612100396326712680468),(928,213858904293420),(929,222652312633348),(931,4686036000755103023164),(932,21762140573662811898560516),(933,563003285574426677),(934,3350793),(935,140203034378340),(936,572010485097168925),(937,5172559208745083154613084496306308),(939,6510010388),(941,3219749),(942,3252517),(944,3186983),(946,3252519),(948,216057927548972),(949,7932955736241568268423),(950,217707194990636),(952,222105241501740),(953,224854020571180),(956,121332028120386467543837097988),(957,4685909891720541642772),(958,19345063877848428137775132),(960,4686035998007800537120),(962,74355690162291986120744989),(964,3252549),(965,3318085),(968,1099005318041018569),(971,222657145061452),(973,217709342736460),(974,3318097),(975,13355458647),(977,3320778767723590647824),(978,756685010740740136),(979,1026900988382969956),(981,68725584339004),(982,900800198816596040),(983,47831507533831),(984,954843394345042004),(985,864771401797632064),(986,1134987379439861884),(991,33551454981403057256972292),(992,1143994578694602878),(995,963850593599782998),(996,819735405523927094),(997,1035908187637710950),(999,657604719426961424),(1000,126459139293212),(1003,1040432681274695830),(1004,21103969179241865444976811115213848649),(1007,562985690569449504),(1012,8523427206229543993549),(1015,68725986730013),(1018,1008886589873487968),(1031,68725986992181),(1034,1010278759292085874705953980433),(1036,106115288719412),(1037,7932969247039644942388),(1039,1013428127953821748),(1042,4362461201),(1043,13423108222),(1044,32989040254996),(1046,382843355748802580),(1048,563000536661000252),(1050,8523620444),(1051,3210111805282712813596),(1054,64382089098034530724585524),(1055,8389140535),(1056,15436791927),(1059,255033179546553315131432206357),(1066,1139532216055480348),(1069,1013390189500858492),(1070,50583239565348),(1072,1144038014773264510),(1073,129757740572709),(1074,125901396811813),(1075,1013427575177519144),(1076,855785096552194183),(1077,436896997912944672),(1078,557138005115989789523104252036),(1079,68010010372119423368839315),(1080,8302003219252859297927),(1082,15302459433),(1089,180754056774254434498985984009),(1092,287220224957064504800886964228),(1099,563013729055580196),(1102,287220224957064504802296365062),(1103,126457260539968),(1104,2352982366807522817978800435101716),(1105,463918595274448951),(1108,47834460635158),(1116,68726724976693),(1123,490925348289355796),(1129,8302007727800288780421),(1134,563003284097843253),(1138,572025875709927444),(1144,47832446869511),(1145,391859900516728852),(1148,109963377033257),(1149,9076653869361651695668),(1150,563003286044237856),(1151,572025880072405054),(1152,75566940564456010818404530),(1153,563003285440168001),(1154,8523595831),(1155,4612208495363965493316),(1156,6510272582),(1157,20343112761349),(1158,46733271162933),(1159,1148536116775346377),(1160,69827377766455),(1161,47832447057940),(1163,572017629976780822),(1164,14832099425),(1165,51682885394454),(1166,531458844581601302),(1167,47832917008437),(1168,35737685041181),(1172,47834259308599),(1173,47834460635191),(1174,8449491560009778503700),(1175,7969952822025367101492),(1176,864776896871841812),(1177,309514329740787404001386004512),(1178,64987179143083960426365063),(1179,139103590695108),(1181,559606929959856526646206447656),(1182,8523620432),(1183,9002857885867558862900),(1184,8523368657784919367830),(1185,572025880072536158),(1186,46732935602212),(1188,9335043411426850447508),(1189,58034638010511503456116776),(1191,572025880072536126),(1192,30829748429675369062522886),(1193,139653413634174),(1194,126459139850336),(1195,69827377872958),(1196,30240126844950),(1197,3136239261143972257824),(1198,9334881264244320411700),(1199,30240126828564),(1200,30240126795781),(1201,851275997957562420),(1202,727944410174865749708068012038),(1203,3320765255823988736044),(1204,77078245372370848803291298),(1205,8781690611767021191318),(1206,9002857885865813893172),(1207,959370087072161844),(1208,7933005284632488460420),(1209,2140070035821533782020),(1210,846777894210412596),(1211,117658147283078),(1212,1819524072808636460),(1213,9002839868169843277876),(1214,5111771392894879038907413972549684),(1215,9335025395928627650708),(1216,68916741666347340694356100),(1217,8523358268),(1218,7969952819276588228755),(1219,571992890495336480),(1220,1071983718196240553),(1221,1139514621251829812),(1222,9076626847213594787892),(1223,1148522920622260386),(1226,1022420481855488052),(1228,134698496589876),(1229,1139534415213011140),(1230,6308945990),(1231,869295894495019144),(1232,1148555359436914878),(1233,74357940935342691024519315),(1234,7969952819276588228756),(1235,972891882211803145),(1238,9076667383459068690484),(1240,1139516820878950452),(1241,4095636601008770613294),(1242,9002984002601856041053),(1243,69823350833184),(1244,8523358256),(1245,3136320334185749331972),(1247,1139516820879081524),(1248,522450545815232548),(1249,8080498149338322731155),(1250,851249057237991532),(1252,531458844581601318),(1253,571992890495377446),(1254,9335178535360335151292),(1255,75566866777478066511241399),(1258,9002880406064718839860),(1259,69827377856604),(1260,959348643239198748),(1261,1148555905367113890),(1262,562985691106377760),(1264,8412548518521824772136),(1265,110621398517237324282839118),(1266,8117535783463565893684),(1267,1067421839351775324),(1268,604183958513105492054295412821),(1269,554006532015693844),(1270,6198813155830515793960),(1271,53329065590801),(1272,74357940935341591244529842),(1273,531454996156563478),(1274,8412616117598292582454),(1275,563017029335531597),(1276,81919790981188),(1277,8449437545957482864692),(1278,1134986279256858657),(1279,89618654216292),(1281,563000536660975669),(1283,4686035998008270356532),(1284,563009333223923732),(1285,968391031362986036),(1287,563013731270418492),(1288,4612208486567402569788),(1289,8523538497),(1291,382843355278901268),(1292,8449437548706731819060),(1293,46732801359908),(1295,544758000333999643854560608308),(1296,7859209280796557885492),(1298,105563586043937),(1299,30829305680793252013326340),(1300,9002857885316863524916),(1301,628947897897719350260078379060),(1303,7084252339178826293312),(1305,15436906664),(1306,71939609667245170526445737),(1310,9999482902),(1312,4353823453049633685526),(1313,1031448573777313925),(1314,29139205685253),(1316,68725181423645),(1317,1031427681043161140),(1320,75566940623001156706558099),(1321,8523260544995784310824),(1322,125354795393052),(1323,454893802491289620),(1324,9076811516241478590614),(1325,9002984003701568995476),(1326,68723839205405),(1327,69827377684545),(1328,69825901289545),(1329,9002839859916190416924),(1330,954848893044170884),(1331,5756041750219114340405),(1332,14362534021),(1335,1837521980522930254),(1336,972895730301067411),(1337,68010194790013415992754316),(1338,38387490413869084560539692),(1339,1148544913942175945),(1340,436900846203641888),(1341,4990044759106894469259077324824638),(1342,1144052858179518559),(1343,55011622525754514354896924),(1344,69827377725500),(1345,1139511871331786804),(1346,69827377741886),(1347,69827377684542),(1348,9408708773487305965734),(1350,968375087236694163),(1351,1040457422434017446),(1352,15436677161),(1353,9408879931166014644392),(1354,122601385541654),(1356,51682885672982),(1358,69824827531319),(1359,1139536614974103604),(1363,8523224525002509566087),(1364,88255274563518880117227524),(1365,123315045737117300424278060),(1366,1139532216055480416),(1367,4361203381411245748106015319760948),(1369,8117540287063797563444),(1370,562979093835259945),(1371,572024229798355023),(1372,6510313559),(1373,8301827554674377588872),(1374,77078245471472032650027060),(1375,981897982156251301),(1376,1013428676904665224),(1377,1139534415213011092),(1379,29319956358351318570876972),(1381,9297978754048064987190),(1382,9298194926832661831741),(1383,9298059818841827450941),(1384,572025876515348512),(1385,8523620407),(1386,68725987065885),(1387,77075810226508334890238102),(1388,69823350931488),(1389,119860794826885),(1390,38387158331941711673212932),(1392,9408979012556504358964),(1393,8449568153646620778548),(1394,224853684822022),(1395,139653279187070),(1396,125357748830262),(1398,16913301621),(1399,900819985864597567),(1400,46733271146501),(1401,138553767559292),(1403,68723839262749),(1404,35737819324445),(1405,12818325552),(1406,15436677288),(1407,522446697188892677),(1408,74356907868128918664118280),(1409,103908211294240),(1410,8523409190181431484552),(1411,671100119709794340),(1412,32988906012692),(1413,218256749289476),(1414,69825498677280),(1415,64875347238962),(1416,3691249684),(1418,22542136090629),(1419,53332488708128),(1421,1062976521022120100),(1422,64875347238931),(1423,5704515603),(1424,53332421550112),(1425,3579082729299831693367),(1426,3691249672),(1427,572010485097603104),(1428,9335183031809378451618),(1429,47833453936695),(1430,292758717542432797),(1432,91812912341014),(1433,1139528917520589001),(1437,69827377504285),(1440,69826908004411),(1441,4686035998008270028829),(1443,40134926139414),(1445,563003285440167968),(1446,53331616145440),(1447,1819489987478298665),(1450,563013731270271035),(1451,572024230804594735),(1452,572022030170726447),(1453,9999482888),(1455,1040453574143418569),(1457,9076798001594171465878),(1458,9298127387684947132540),(1459,119688342051733960718024733),(1460,563013731270139949),(1462,218258762702880),(1467,571992889958408224),(1469,139100435251254),(1470,100063880151094),(1472,5152264411579719355755028811137174),(1473,69825297129531),(1474,139654956302400),(1476,8456732736),(1479,1071983720276877513),(1480,1148544913740849353),(1481,19647332239752681201336342),(1482,905332389907144840),(1483,628938526951513701686440427536),(1484,4686022498754461556768),(1485,127008761110703),(1486,436900846203305999),(1487,108312969494662),(1488,40134926139412),(1489,68723839295520),(1490,6510092343),(1491,864791192536801344),(1492,531458295094239270),(1493,1040449725718405270),(1494,69827377766462),(1497,7969961829224622252167),(1498,47832446959624),(1499,1819489987679600669),(1501,1040457421293019302),(1502,65289927250907729248911383),(1503,436899745617936407),(1504,1144030860094988372),(1508,64874877435942),(1509,5111771402567281864138860839272596),(1512,4021840617514879008812),(1513,4095636594410358423596),(1515,139653010686077),(1516,572010484829003831),(1523,1144052852139499615),(1524,69823399142073764716929186),(1526,64877494984723),(1528,1824027674583752780),(1529,1783495277937418316),(1530,8523287566048020906046),(1531,563003284902903825),(1532,1098981675520778292),(1534,9297978721614351212598),(1545,8191327264457543311495),(1549,292764215503224854),(1552,4362526773),(1555,463906499438460975),(1558,604181237950603220591673122964),(1562,1148538315999994054),(1571,436900846606229533),(1573,828762947890700311),(1574,139653077254208),(1579,69827377766429),(1581,53332153114679),(1582,51682885673015),(1584,1148538315932745878),(1592,53332153073729),(1595,9076770979996407218326),(1598,292182262348916477983153790980),(1599,161084493905996),(1600,2535548814156867580247910194921476),(1602,51682885427238),(1605,139652338819167),(1607,4612208486566060204064),(1608,17047142519),(1609,34088551882774),(1610,328798510952816644),(1613,14362787959),(1614,3557007382),(1615,53329870954518),(1616,53330676203540),(1618,68725987008541),(1619,8117540287063193264261),(1620,292768613348335620),(1621,1008892084880941089),(1627,123707272462390),(1628,9335178530960543547549),(1631,1040457422299799716),(1632,53332488675393),(1633,64875347238965),(1634,9002984002601856114836),(1635,26642407428),(1636,572025878461554743),(1638,8523276341),(1639,9076798002144061571207),(1640,213859374194732),(1641,50583239688245),(1642,138553902006396),(1644,40136536670225),(1645,69827377504309),(1648,1040401338749927479),(1651,35738289143837),(1652,68723839320093),(1653,126457260458038),(1654,5704491030),(1655,10134134813),(1657,4362584124),(1658,4362567735),(1663,1099005318040944804),(1664,571992890830938160),(1666,1071983719337238694),(1667,571992890495377430),(1668,562985691106394148),(1670,7563957791726800871560),(1674,860240859504279581),(1677,53330676531260),(1678,9076622340864584368191),(1681,1013428676904648840),(1684,7932955736241568268438),(1685,1842007985816510510),(1690,53330676514864),(1691,1144053406526062688),(1697,65289853509024612403519621),(1698,1103486374659940518),(1699,9335034403677772824780),(1702,8523251547150365376678),(1703,139103656788064),(1705,140203236565190),(1708,140203236311206),(1710,3579091728801565245449),(1712,138553901154345),(1713,563003285440069692),(1717,1013428676904665284),(1718,563000534513369133),(1724,73752924623208216073109653),(1725,8523726935),(1729,1108012516289085603),(1731,1022438075987951764),(1737,5839003656),(1739,53332622811168),(1741,126459139506230),(1742,29139809861637),(1747,1040401339421220919),(1749,130855843766437),(1752,1008926177124515936),(1754,999917878961954963),(1756,17047535735),(1760,5839003668),(1767,77078245444448234050519202),(1771,47833655091229),(1773,8523538514),(1777,53332152950839),(1779,563003285440184340),(1780,15302459555),(1781,292763115857379348),(1785,56629010030633),(1788,1476534280),(1789,46732801130504),(1792,129757741752483),(1793,240187571441019951737509085201),(1794,8523538487),(1797,11208220727),(1804,522450546083667988),(1818,436900846203625504),(1819,6510272597),(1820,454899300049461268),(1822,1139529467276009619),(1826,74356059178275094828253334),(1827,292763115857453076),(1834,217707664891948),(1835,981897982156275784),(1836,7932987261437885997188),(1839,139103254085696),(1840,16979329088),(1841,1107989974287311011),(1843,140203236565158),(1845,2662693),(1848,1099008066954502340),(1852,563013732343971891),(1859,981897982156013608),(1863,1819489987679658030),(1870,9999933505),(1873,40134926114836),(1876,27203708975713965157335084),(1881,807167736801559840529993433094),(1882,16980418723),(1883,436884902143975441),(1888,869299743725289634),(1889,14905261979071758606377),(1890,69827377872990),(1893,572010484829167637),(1894,59848580340443732211957862),(1898,1107986675685154966),(1904,4686022498752313917487),(1905,5922750836580503042455890636734468),(1906,15302459560),(1907,1008892084881104917),(1913,1108012517094187174),(1914,572010484829167671),(1917,58337681405931764137042065),(1920,3320796782122099712006),(1925,563000536661114948),(1927,125907840344228),(1928,35735470219272),(1930,127004733988935),(1936,4021840609816753848364),(1938,46733606707253),(1941,127007486189734),(1942,5922750836580945777829956307550212),(1943,3763527634444456624148),(1945,37479061875055253954797596),(1946,423386197420032007),(1947,53329065574417),(1952,125359358738473),(1953,125359359328352),(1954,139103590695076),(1955,30829932870091758138081284),(1956,35736879530001),(1960,139653278580777),(1961,1031444175731146949),(1962,19275834390316237638534209163440996356),(1963,19647295310230786880356356),(1966,1148544913941913775),(1968,68727664771132),(1971,9335151509363718848605),(1973,4686004449718382747689),(1976,1639370194458026028),(1978,756690505009790997),(1979,8523220013702877814871),(1981,69822587354720235020370070),(1982,139653412798505),(1983,139103724937380),(1991,123158724870185),(1995,950363987329343654),(1996,436896996301971476),(1997,1139528366354497600),(2004,9335061429123893952540),(2007,405366852517289988),(2008,436891499951816733),(2011,67707889638215354966122592),(2018,53332153049120),(2019,12886081569),(2022,126459139768406),(2024,16980295843),(2026,116561655005225),(2028,8302003220902126739618),(2033,6715272442052011352117),(2036,119688268350334854356123680),(2038,140203236565127),(2041,35062243352582663004487700),(2043,968374535534575763),(2049,53330676514871),(2050,1139528367697477686),(2051,117657878831238),(2052,139103254085719),(2055,127007083225174),(2058,14295523431),(2059,139103590449315),(2060,13758652519),(2061,522468140014272531),(2062,73751264132466969684910132),(2063,4612208486567402504221),(2068,563009333559468052),(2070,103912238129181),(2073,222656809050118),(2077,563000534983155732),(2083,9372080965826292457557),(2084,563003284903239712),(2088,562985691240636452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c4f6803f0625 0x2bf201fc0471096 0x275202dc05900b6 0xec2a486b9007e) (w 0x12f41df8c7e807f 0x13742708029034a 0x1df2014c0df10ba 0x42c1f482e10396)) (q (w 0xd0c1888b0e8147 0x38405190330f06 0xa401f88430e02 0x91c19381350bb6) (w 0x15244eb86e11ec2 0x1a9c33d86bf0076 0xa642280471096 0xfe4e480491239))) (q (q (w 0x3a1c239805b0051 0x15fc2be856d10ae 0x454424803b00b2 0xa642480471096) (w 0x136c26e84570899 0x138422b8ff28093 0x15242c8816c80b3 0x212c014840d0076)) (q (w 0xb6a02dc477008e 0x14d402d40a393f2 0x17142e4872110ae 0x216401d854902d6) (w 0x16e023884b043e 0x211433d89190075 0x1f4427405b80b6 0x15f4436407d80b6)))) (q (q (q (w 0x2a047ec847b05ba 0x202c1a484b10616 0x213c014803b0a92 0x1bdc03e884d00b6) (w 0x3a1c677851c817b 0x15fc2bd856b0fda 0x11c42580bd10ae 0x213c03e884d0076)) (q (w 0x282205ec02900b6 0x17c416e86271eea 0x1e941ea81b91fb2 0x215c1858c131b6a) (w 0x216433d85b10e42 0x11c425880b017a 0x2134292803b0a92 0x16c427802900fa))) (q (q (w 0x1fb422d901e817b 0x38637b80471096 0x3f425c80bb0a35 0x3840ae84dd10ae) (w 0x152440587ed1eea 0x212c35085250076 0x213c03e884d008e 0x1e9205dc02900b6)) (q (w 0x15f44fd887110de 0x213c014803b1016 0xabc03e884d00b6 0x4561a4884481c7) (w 0x2f436e80e30176 0x2ee014807d109a 0x3a1a05ec3490051 0x3f42bd856b0a3a))))) (q (q (q (q (w 0x2114070815d10ae 0x15243f68f75017a 0x11c42586a10076 0x16c427807d109a) (w 0x20fc08a407d8052 0x210c03e857f10ae 0x16c427803b0176 0x2f44a540298052)) (q (w 0x11c425857f10ae 0x16c427803b0a92 0x28cc014c07d0052 0x25e475b8d2a8077) (w 0xf24450804300f2 0x37c17e812b1c72 0x16e0bd8b270d56 0x7ec2c58a930075))) (q (q (w 0x211410f885902f6 0x224023884b0692 0xd24422821f10b2 0x50a036c06d0077) (w 0xf141d182c7057a 0x1b844db895704c2 0x214403cc37d02c6 0x2114023884b0052)) (q (w 0x216403688570692 0xee01d884f0e4e 0xf22036c0cb05b5 0xa4772407d81ca) (w 0x212c433803b8076 0x164c0134089808e 0x9e025810f1532 0x3b941a48cc11089)))) (q (q (q (w 0x12c044884f0aaa 0x212c014803b109a 0x1b2c2fe4029808e 0x6540c882da8077) (w 0xe1c36580be808f 0x36743a182588113 0x2f652580288177 0x2fe4998b4d158d)) (q (w 0x1cda070c4b51b55 0x2592071c1010216 0x38c4f98dfb008a 0x1b1455487590ec2) (w 0x38e5fe8878808b 0x3960a485371009 0x22ea08ac48d03f9 0x2bc46b4143825a))) (q (q (w 0x19cc0a0414f9196 0xc43d41419e16 0x1120c5c87d10f2 0x2c2c5b340458546) (w 0x4ac0928fb100e2 0x6ce56d84328347 0x1e9a0dcc2170051 0x185c3e580290406)) (q (w 0xb4a0ddc6130c3a 0xd5c16b41cb86aa 0x6bc01441d18d6a 0x75615982d8835f) (w 0xb5a0efc2b10649 0x1eb20f1c67f0d26 0xf445941e78376 0xf6470887d1182)))))) (q (q (q (q (q (w 0xa20f4c5a70a0d 0x267c01441f98426 0x186394806083fb 0x186030872111bd) (w 0x8061b9836d12e5 0x2244390883f11bd 0x186030887c8407 0x181c1f381c31481)) (q (w 0x722103c10f0c0a 0x2cac17081c987ce 0x43c10381b506d6 0x28d2104c6d30c8a) (w 0x184322809d0e32 0xcd40d38a28813b 0x6d41b58cf3064e 0x20ac04e82139b9e))) (q (q (w 0x63c340868f0c8a 0x2244030872111be 0x20ac109409d8e52 0x1c8446f868f0c8a) (w 0x63c34087291122 0x27446685df00c2 0x1914030898907ce 0x1842eb8f4280c3)) (q (w 0x2763248d0480c3 0x22220c7c48117a5 0x10c1d1892104be 0x1a8c0958125074e) (w 0x234a109c0d70666 0x5ac65542178a4e 0x59e0b581668437 0x8b473186eb0735)))) (q (q (q (w 0x21ec06a900482d7 0x8a610f8872844b 0x93e2d685af08a5 0x1ed439380790f81) (w 0x1e9c39988170e5a 0x1e61da809b0f62 0x189c129c50b0bdd 0xc8a12cc9d71406)) (q (w 0x2b443e7837d0b4a 0x174400d8159088e 0x9642a485610abe 0x1c9c3e08733102e) (w 0xf3c3da824f0d82 0x1f2c3d880791d6a 0x403c04d85250962 0x13fc1da8b9f0776))) (q (q (w 0x1eb430987ca80f3 0x1954303424f80f2 0x17bc0c9824f0db2 0x93e1da8b9f0776) (w 0xc9c00d8a730f65 0x20b41a0811308d6 0xd41ef80df01f6 0x93c35b86b90f62)) (q (w 0x3d143da8079077a 0x260a01ac3bb173e 0xed4399881706ce 0xd41f187270f82) (w 0x1cb441d403580f2 0x1f1a01ac3b5006a 0x1ccc40b803514be 0x35441d4079876a))))) (q (q (q (q (w 0x1f1c39387c100f2 0x1ec203cc3b5006a 0xd43e380790006 0x37a480780f8806b) (w 0x44e0de88fc80f3 0x31f2127c0790769 0x4242cb85a1003e 0x104407c425982ca)) (q (w 0x369c7bb881284c3 0x98407c86190052 0x1fd41da87a7049e 0x11f44b340f9806a) (w 0x1f240328089083e 0x9dc45c833f0422 0xd9c3d981bb0536 0x15642a6822b0fb2))) (q (q (w 0x1afc30e802913ae 0x1fd40c983bd202a 0x3d143da86e1006a 0x8843d683bb173e) (w 0x3e41da8e010c4e 0x138406f86b88113 0x15544eb86270bde 0x1fd41de80890f62)) (q (w 0x3e47a287b5006a 0x94a044c3bb173e 0x241c270862701be 0x1a7480c87b10aaa) (w 0xd43fa83bd202a 0xeec5cf8f450f6a 0x22407c85db13fe 0xc9c0514035876a)))) (q (q (q (w 0x1b6193806c8113 0x2262aa80891ac5 0x3e60ca855519a6 0x1f2a0cac6dd1a39) (w 0x405c03c41bb8c22 0x3f443da84ff006a 0x1cbc3da42218f6a 0x13cc2c280f6849f)) (q (w 0x98606a87b484a7 0x24c2134c9370131 0x2acc0658549177a 0x5ec35983b714b6) (w 0x266c3fa82210772 0xd42ad824f0f66 0x93e13087c70f6a 0x2a7c137c6170f4d))) (q (q (w 0x1fd41dd82690052 0x1eb43da80351336 0x9843e3824f0a46 0xd41dd8936849f) (w 0x9ce3da826984de 0x395c291825314b5 0x9843e3824f04e6 0xee43da80350d66)) (q (w 0x884221844f0892 0x24dc30887a6849f 0x94e3da83bb006a 0x94c76686190051) (w 0xd449b87a7076e 0x3f8c3da82210776 0x1f045c881ba84a7 0x395c49b87a704a6))))))) (q (q (q (q (q (q (w 0x113c6a380350776 0x88422484430f6a 0x6ee3da8269049e 0xd8a110c0170441) (w 0x2764180424f8d76 0x9863658f6a84a7 0x12a113c6bb044d 0x1e0402542698e96)) (q (w 0x9de078838c84e7 0x1fa213dc6a9112d 0x5c43742858882 0x5fe257817e851f) (w 0xf02027c579009d 0x19242a542ad855e 0xfe362803e857b 0x5aa160c6b119fd))) (q (q (w 0xd4557416b8466 0xb26280804a858f 0xb5203ec6af00f9 0x1fbc5a142cd866a) (w 0xb563708ee0859f 0x12a16ec1651f89 0x205c0454137826e 0x8e06e80228117)) (q (w 0xa2019c6cd0065 0xa5401440dd8522 0x6a60d480288523 0xa20d3c1a70051) (w 0xa64014428b8516 0xa6614d8028852b 0xa214dc3050051 0xa7401442e1860e)))) (q (q (q (w 0xa361468028853b 0xa2043c0870051 0x1fc01440818102 0x6b60d6802880ff) (w 0xa2174c3030051 0x75c01441d383a6 0x7760ee802883af 0xa20edc1db0051)) (q (w 0x6c401441ab8356 0x21604280288363 0xa20ffc1ff0051 0x764014420b8416) (w 0x83e107802883b3 0xa2106c20d0051 0x8440144215842a 0x8460f6830a8053))) (q (q (w 0x1f020f6c1ed0619 0xbae3da8ad30e42 0x58c4dc8b931305 0xe8a17cc377020e) (w 0x1f02180c3a51726 0x1cc439187b305f2 0xbae3da82eb0fea 0x1f0410f885b0fe9)) (q (w 0x8841dc83bb15c2 0x6ec17587c90f6a 0x6ec39787b28377 0x7844d641bb8f6a) (w 0x5441c2893283c3 0x1f020a8c14b06fe 0x367464a422193ae 0xc0e2a68b1685d7))))) (q (q (q (q (w 0x17ca182c5251ad5 0x3f8a183c6b9035e 0x1b6430587c103b6 0x184c18387cb1aa6) (w 0xedc01a83bb0c3a 0x203c30a83068617 0x19643e08d530f96 0xac18287b11b62)) (q (w 0xd41dd830b0f5a 0x113c22183b70376 0x76c305430b8892 0xc3e5ad8a5a861b) (w 0x1ec4187867d1601 0xee41db80351696 0xee4269430f8376 0x3c043824311876e))) (q (q (w 0x1f043e4810b164e 0xc4436a86dd0252 0x125c24d81fb0b16 0x21c29187cf0f62) (w 0x124c21a843100ca 0x6ec18587a70b92 0x112422783051b62 0xd41db87ad0886)) (q (w 0xc4e0438b948623 0x10c40328493061d 0x15543d88523086e 0xc4c3e781790622) (w 0xd43d683051b62 0x113c22183b70376 0x1adc2f941798892 0xa5e14b8d08861f)))) (q (q (q (w 0x18743d3802b0f59 0x354c11043118c32 0xc3636d830c8443 0x203c189c7330fe9) (w 0xcd418fc7b30376 0x7b40b543238376 0x1f2418f86dd073a 0xc2c1918b090546)) (q (w 0x5ae06f86110f4e 0x1e9c185900f0595 0x13fc0b587cb0c32 0x1ecc2aa831282d7) (w 0x189c06f892d1412 0xd418581910be2 0x1ccc3d942cb8376 0x185c03c81788627))) (q (q (w 0x181218fc7a709fe 0xeec3228411076e 0x5ac18f43238f82 0xc443d8416b8596) (w 0x1e21a0c16b0597 0x13fc3d681790056 0x185c1a0816b0f62 0xc3c0c8830a80f3)) (q (w 0xeec01a80790f4e 0x40ea03cc16b0f62 0x13d406b8549066a 0xd40dd80f70036) (w 0x13d207bc7330f66 0x1ecc07b85791d3a 0x1e43e380350e66 0x1e46e087c681ef)))))) (q (q (q (q (q (w 0x9bc3d6416b8626 0x17ca07bc0f70a4e 0x1adc27d83b90322 0x32c1dd803501ee) (w 0x15e453340f782d6 0x3de03c87c701ee 0x1fd403c8ab90f8d 0x5945a6416b81ee)) (q (w 0x96636180b304b2 0x6ec0b5826f8ab2 0x3dc3fa80790f8e 0x2d3c10e8fe881ef) (w 0x227406787430e7a 0xbc3d78d9d0f76 0x2052017c3350d52 0x1ddc7f482890ab2))) (q (q (w 0x33c237873d08e2 0xcd408986ad01b6 0x237412f86a902f6 0x876369832282d7) (w 0x1f1c00182690fe9 0x1e607b87b100f2 0x8b411987271701 0x1e415783b70326)) (q (w 0x4a407e83050e66 0x3de59287c9006a 0xdac1be89ad0f65 0x1f0435f86e10e1e) (w 0x6ec03c858b0b62 0x1b41d1422d8dba 0xba41b587b31742 0x64c76a8d291036)))) (q (q (q (w 0x147c34183b90322 0x1f2415786dd045a 0x3dc3d68079164a 0x3b5430e82e880db) (w 0x4a407e806d076e 0x1f2436e80f70f5a 0x18a2036c079164a 0xc1c18f40f796ae)) (q (w 0xd41dd80790327 0x8ce0368077045b 0x1eb425885250875 0x1b403280350466) (w 0x1ccc0b187b280db 0x6f4149406d80da 0xba20dec5c908ee 0x94c18582d70132))) (q (q (w 0x13fc193833b06ce 0x1f2415787b10d76 0x6ec03687f5107e 0x2af436f8f6100f2) (w 0x20fc58687c90f82 0x1aec0dd82c70776 0x5943d884c700f2 0x1f02119c06d0fea)) (q (w 0x1fd416388350e52 0x1ecc0dd807900da 0x407418542338466 0x13fc11680990d72) (w 0x1fd40dd8079058e 0x40a2116c23300da 0x3e42fa8627032e 0x26435c830b0322))))) (q (q (q (q (w 0xeec01a822d05d2 0x1fd40dd84ff00f2 0x40a207cc23300da 0x11c2fa80cb0c4e) (w 0x1ae418583550322 0xeec01a80990422 0x36400d84ff00f2 0x1b43fa80f90f92)) (q (w 0xd40c982330376 0xc7a00dc0790776 0x1fd403c84ff0132 0x6f42e2404780da) (w 0x2fe4531832702f6 0x6c02386b90616 0x8cc07c87c901b2 0x1e403687f5058e))) (q (q (w 0x88200dc1bb0d3a 0x64431387cb076e 0xc1c2f985ed0c2a 0x1e41dd80350d72) (w 0x1f1c00187f50aaa 0x1f02023c1bb0036 0x1f2c09b80f9843a 0x1fd402387a70c22)) (q (w 0x1f1c0dd869d0006 0x38143e340478036 0x89c1db41378036 0x1f2401882e9061a) (w 0x1f2c07c8137826e 0xeec18886170c22 0x1ec403c81bb0dee 0xeec09b4191808e)))) (q (q (q (w 0x1ec403c81bb0dee 0xeda09bc0f9008e 0xeec36d830d1b06 0x38143e441938036) (w 0x3e409b840d0326 0x1e9a09bc01b0f8e 0x11c16541918322 0xeec03c8191060e)) (q (w 0x1a8480d4035806a 0x6460c08aba80f3 0xb12047c08f053a 0x8606d81270042) (w 0x64e14e81db0051 0x65e5798bbb04d9 0x17242a480c901c9 0x32624984b111be))) (q (q (w 0x123c39a8c61157d 0x14941e785eb0cc6 0x3220ddc439086a 0x12ac04a8167030a) (w 0x22640dd84b50962 0x6ac0d7829b01f6 0xac34f8029042a 0xad457d876a812b)) (q (w 0xa341488899046e 0x24d404a827d0532 0x1a7c30a811b00fe 0x20ec5dd802b11da) (w 0x2262008c0090022 0x149414d88df043e 0x2434f898104aa 0x1b6c305869700fe)))))))) (q (q (q (q (q (q (q (w 0x2352004c3ff03b6 0x18ec02b8bab1af6 0xffc6ac88f50b76 0x25608d80c680af) (w 0x226404a805700c5 0x356447a807f0536 0x226202bc1db07fe 0x8545538299012a)) (q (w 0x15c004406383b6 0x1fc34b88f500c6 0x76c1ff860b1ab2 0x239c66a86190db6) (w 0x7640f28d608013 0x441fe869e80af 0x2602b80090056 0x4614881ab0051))) (q (q (w 0xad40588ec105d9 0x3bcc46a8011046e 0x175c202805511ea 0x65c30e86db1cce) (w 0x2445d8af304da 0x3fda004c83b00ae 0x1c3400d8675160e 0x9f401481990362)) (q (w 0xc7444c8163074a 0xbec17f829b06d6 0x23d435f80390d46 0xad4303863b1cce) (w 0x175c7798011046e 0x2262008c83b0db6 0x9f414c8fc7136e 0x2d940d880290326)))) (q (q (q (w 0x4673388f50022 0x2d940408df90fc9 0x83a02ac06501fa 0xa6c14c8f7b0356) (w 0x82c546801a80af 0x162c52c4063805a 0x237c06f88c90e22 0xdf40b1821f0256)) (q (w 0x19402a80571132 0x18ec24484070022 0x399c2eb88f50c0e 0x65c30e86db0072) (w 0x20ec45d8af304da 0x37c4fe812a8023 0x2a3414782e911be 0x21c031801b1e1e))) (q (q (w 0x1a7c4648065010a 0x23c43640558056 0x237c14e84b51a1a 0x1e140bd87e5100a) (w 0x56436e883b02ee 0x20614d81fc80af 0xf2a04ac6791ea9 0x1e4058c4df08ba)) (q (w 0x1d7c39b878b097e 0x10c04a8f2d0eb2 0x15c09581250046 0x20444c86a1081a) (w 0x6bc0fc405781be 0x185402a805705d2 0x232434f8a8f11da 0x1562ed80110056))))) (q (q (q (q (w 0x35341c78a1311e9 0xadc01882e91132 0x201202bc0350382 0x13643c288df042e) (w 0x361c30340798db6 0x23d4402864506c2 0x1b6c0bd80790426 0x22641e9801d1e56)) (q (w 0x741d588de803b 0x6b41e980370102 0x26d42e4401d805a 0x5a42498421084e) (w 0x1c9c0708dab11be 0xb63228d5904d6 0x21c07e81690251 0x20417d88df00ca))) (q (q (w 0xb418d829b0e66 0x132c15b88d50db6 0x103400e803500ae 0x18645768cd50022) (w 0x7646a805511ce 0x10ac2128b5b09f1 0x132c0bb8d5904d6 0xd43f288990636)) (q (w 0x19404280870536 0x18640088029041e 0x235402a8cd511ce 0x2c0c1924029803a) (w 0xe3c4ed82ff0182 0x235436d81770636 0x1f9414c889904fa 0xa3411b82b5053a)))) (q (q (q (w 0xbfa016c83b0522 0xad436d838f14d2 0x23d201bc83b046e 0x7e4174803700f2) (w 0x226401687b5010a 0xa414c828d0522 0x335400888d5003a 0x154473861915da)) (q (w 0x10dc0428b64803b 0xfec5f485231756 0x3354008883b003a 0x7602a88e70c32) (w 0x237a014c4b11609 0x2264014802d843e 0x341432288f50102 0x59c09540298d3e))) (q (q (w 0xba4292889901be 0x6c5468a710536 0xa40328085010e 0x74464869f07f6) (w 0x1544738cd50c32 0x6a476040118022 0x6e14d81f91a9a 0x84a00ec6bb05b5)) (q (w 0xa606b83330826 0x76c004c0090021 0xa60b780288023 0xde819901b0e85) (w 0x15628f84230a31 0x17242e3859914dd 0xa44146823680af 0x76c14d8a8880f3)))))) (q (q (q (q (q (w 0x31e14d82f68183 0x472064c0f30395 0x7c429840e18006 0x1a5c53d40fb89fe) (w 0x3f417a82fb06d6 0x47636d81db0c1e 0x6920acc0d5115d 0xa9413d82c3004a)) (q (w 0x59e3ad8769065e 0x3c607880eb0069 0x22520b4c37d0a71 0x2e427a41858016) (w 0x2146d887f50a76 0x10dc25584a300fe 0x30d46d840b98862 0x282c09987f4832f))) (q (q (w 0x1a6c2788ff68353 0xadc2f085410a86 0x1543fa8c770bb2 0xf4c1e68e5917d2) (w 0x131c5d986dd1056 0x6ee1b08ca680ab 0x3cc4d283191b61 0x15c43a941cb8d76)) (q (w 0x79648781bb186a 0x82e30c8d5311b1 0x8461ff81dd0b75 0x6c62eb81b11485) (w 0x10ca109c3fb0b9d 0x2ccc1e68ab304ae 0x243c2638c351b62 0xfec2ec89a2842f)))) (q (q (q (w 0xac55682b31796 0xff450f89711442 0x20ac35d892f042e 0x85e48784c70daa) (w 0x31dc28a8fb70171 0x243c26386d5186a 0xf342128196843b 0x14463b4197921e)) (q (w 0x85c0cb81a907fa 0x1540d441978daa 0x8dc15a801a80ab 0x7e406e828b0382) (w 0x188a00dc1db042a 0xac02a40dd879e 0x237a02ac4c71766 0x74c11b41a9a012))) (q (q (w 0x2b5c4c782b505ea 0x8860d78a18842f 0x852113c1691121 0xcbc70c421583b6) (w 0x8ce0ed8606845b 0x9ee32281db12d5 0x83a146c1db1775 0x2382147c2f70496)) (q (w 0xac459429183d6 0xa4e46d89550c26 0xd4c1d481d30559 0x1fc0ec8080855b) (w 0x8463228210856b 0xb1e015861911cd 0x9b2165c1a7041d 0x3bca17accd50056))))) (q (q (q (q (w 0x1cc444642ff83ae 0xc3e0d785f08617 0x83a188cf530c62 0x3c01a41dd83ba) (w 0x2c6a007c019002a 0x17ba00ac1ab0c66 0x6635886370356 0xb62189c1a7127d)) (q (w 0x46c2014319835a 0xc4a08dc2e903b2 0xc4e35a82e906ba 0xc0218dc3352005) (w 0x2244180c375020e 0x121218ec89102c6 0x184c458431f9bd6 0x1304390826c8647))) (q (q (w 0xc547904325878e 0x4f411f846304be 0x28409f83a3074e 0x74c06589632052) (w 0x2f41478221064e 0xeb41748163055e 0x2862aa83c7035e 0x1a6434a8d7905b5)) (q (w 0x1dcc60d80fd0a32 0x11dc0de8aab064e 0x14d464785c90b16 0x1a845aa86b90b8a) (w 0x28467581630aaa 0xeb436a872104da 0xc940d78709104e 0x14c209ec3c70a5a)))) (q (q (q (w 0x28209fc0af0646 0x28638488270dae 0x19a404484190169 0xa0412e82e30542) (w 0x2aac3b98373074a 0x14d464785c908ee 0x1a842aa8b550b8a 0x284675808982f6)) (q (w 0x4f4420813f04da 0xeb419281af0d72 0x378c43c40a1878e 0x22bc30988c4816b) (w 0x1382050c89f0142 0x37c42e902910ca 0x13b4439413d8aaa 0x236c30988b2827f))) (q (q (w 0xa440240a18142 0xa060b18300847f 0x1b2050c7270141 0x1b600b800d0026) (w 0x282129c25305a5 0x1c8444240a18e52 0xa8c6b681568603 0x1d24412877082af)) (q (w 0x37ac08280230e86 0x8bc17e8b1f0256 0x1d24412876c862b 0xc8e58f8105198e) (w 0x1a8c18ac0df0629 0xc92197c163064b 0x4f45c4432582f6 0x4f638483250a66))))))) (q (q (q (q (q (q (w 0x103409e832f1121 0x70c106413d8142 0xcbe2aa8156864b 0x178c1e58e6b0349) (w 0xafc416855f048a 0xcd450182cd15e2 0x1c9c09e424581be 0x8b479082cc827b)) (q (w 0x1d740d282968667 0x12345d18e551e42 0xa245fb833301b6 0xe8c12f81670eee) (w 0x5ec24686a31a6a 0x1c844648167866a 0x231444686111182 0x237a09ec727027a))) (q (q (w 0xca08fc11f048a 0x6966388cc108b2 0xa22122c28110f1 0x2c840b642898eea) (w 0x10e42b6817c82db 0x12cc04384470302 0x28a036c52500da 0x17c42f783bd0d2e)) (q (w 0x5f631380a38d72 0x2f414781d312c5 0xd0617482af035e 0xd0e46f8ba51109) (w 0x240c0fd847702d9 0x38c0bd816d8a6a 0xa04050840d10fa 0x5b21a1c3430693)))) (q (q (q (w 0x255466a816d8aaa 0x1c841a181630682 0x28409e86d5081a 0x3400980468687) (w 0x3644024047802e 0xd261a488df110a 0xc9c07e8d1511f5 0x335440280bd19da)) (q (w 0x6e21a9c2e911be 0xe9c095827d00ca 0x88419380cb06b3 0xd6e17481af017a) (w 0xd4c1ad816d12a9 0x10341a1821b0692 0x4f402387210daa 0x283c6f3416d8142))) (q (q (w 0x88419380cb0aaa 0x14cc09f82e9017a 0x1c840b688911132 0x4fe39386a1027a) (w 0x6da0b6c6d70681 0x9a0dbc831077a 0x366c7e680278592 0x11dc024434392aa)) (q (w 0x240c25d82c903f6 0x21f443d855502f6 0x176c14080498d42 0x25da164c40d0686) (w 0x25a417b81df03b2 0xb4c0d3838f042e 0xc9c02c80cb03c6 0x2d2c2c581bd08ee))))) (q (q (q (q (w 0xd044aa855503f6 0x1b5c15782e902c6 0x284390869f0592 0x4fc02386a1027a) (w 0x233477388f283bf 0x6bc35c80490112 0x1a7c420840d0bb6 0xd6a024c40d0686)) (q (w 0x2954566408982c6 0x3940fd81bd0676 0x1240b1808912aa 0x2840ef87210d3e) (w 0x12609f86a1027a 0x5b4013c02710e5 0x15545178047081a 0x223c44888990a66))) (q (q (w 0x4f40508049098a 0x230a024c727027e 0x92c10640a18c22 0x378c45f413f85de) (w 0x6f6122888c82db 0x23140de80890141 0x12609e8049111a 0x5f2044c2951df5)) (q (w 0x365c01940a1864e 0x1ca4024403382ca 0x11e02388228093 0x181c305840502e5) (w 0xc8c092413d84e2 0x5ec48541738256 0x221446f8467008a 0x38c508404581be)))) (q (q (q (w 0x1bdc350887d13ea 0x814486887c82fb 0x76c02281bd866a 0x17e42ed8e670e42) (w 0x4b443e40458092 0x1c840a141df90ee 0x77c0ed860700c2 0x50e79286450da6)) (q (w 0x24340be80610465 0x1140a18335040a 0x11602486450da6 0x35b44ac815105c5) (w 0x226436282a30aaa 0x399c39081c314a6 0x2e220a1c88b0092 0x50c32141518e12))) (q (q (w 0x50e022888b1122 0x76c0e1872b0601 0x12432281431a0a 0x191468281db037a) (w 0x5420bec0490286 0x224452980df065e 0x50c2068d0502fa 0x1a7a0a1c0490c8a)) (q (w 0x81408f417d8e42 0x50c022840d02fa 0x2244134888e808b 0x1163938143008a) (w 0x1dfc0e18ba90689 0x50e0a58bbe823f 0x502022c7290089 0x17bc2f98627077a)))))) (q (q (q (q (q (w 0x5062eb81af0d72 0x21fa0dec0111109 0x21dc07181410c2e 0xa3c49f41df90fa) (w 0x181c07c8681035a 0xba40ed8a8d0236 0x170453f41e3855e 0x3bc53f421785ae)) (q (w 0x258c10b81ff05b6 0x26841b58ce90fe2 0x1a0434b81fb0b16 0x34145c881d70d1e) (w 0x21f40ef817b0422 0x1c840de81e310e6 0x1b4c02387090c8a 0x22620efc0450092))) (q (q (w 0x21407c41ff8502 0x1c840ff421780fe 0x80c0ef84ed048b 0xe3c6a641df83be) (w 0xabc17481db0626 0x80c14082248407 0x124025869f111e 0x401a101c1df008a)) (q (w 0xa3c0fc82d300fe 0xbec6a6898f034e 0x1b4c15782e903b6 0xa56140887c84e3) (w 0x17c340900712f5 0x35346ac8607131e 0xabc17481db04f6 0x1b4c023814115d2)))) (q (q (q (w 0x15540248645008a 0x9c4088887a80bf 0x114024804700be 0x80c276820303be) (w 0xe413885fa80bf 0x222c0a086428223 0x50420680268283 0x155402f888f0222)) (q (w 0x11402480470406 0x81c43e402783be 0x82202fc5d70072 0x9c443e8c5d0b16) (w 0x17c46c86171166 0x191401388cd0d86 0x124369804703be 0x9e3938729008a))) (q (q (w 0xe1408b8451144d 0x11648f8597190a 0x163b280050e79 0x7c09480cf0c05) (w 0x1d5c66181071792 0x17e15186c502ca 0x2e8c5a681131d51 0xcd4246904911ba)) (q (w 0x22bc0bd87211192 0x230435181db1a0a 0x124394888d0c8a 0x2c2c5984111804e) (w 0xdb413e876d041e 0x237469a848d06e6 0x664012830902f6 0x232419a90510b1a))))) (q (q (q (q (w 0x223408888790e42 0x9601388c10e52 0x5ac0da810d1529 0xcd41d1848d06d6) (w 0xf9c0bd88c913ba 0x356430381f11186 0x1ca40ed888d1cce 0x12432288c10da6)) (q (w 0x4360138025117e 0x33c4ac8f351e8d 0x43c48f858b01b6 0x21e415182091e5e) (w 0x9445f86c3021a 0x9602480270bf2 0x33c4ac82630305 0x247c797810f01b6))) (q (q (w 0x963938024821b 0x78c43c883f1119 0x1c8446487290e12 0x12436980250c8a) (w 0xb2a088c027008e 0x35341cb898f00f2 0x44e15782e903b6 0x44c43c811102d9)) (q (w 0x23040238049004a 0x2232012c727004e 0x9c01280478e52 0xe9476183a2804b) (w 0xb1443184e0804f 0x37ac72a80268093 0x414037873d0e86 0x594092812b01fe)))) (q (q (q (w 0x2e840cf82e4804f 0x58c57882bf105a 0x1be19a82cd1c8e 0x1422088c6f3046d) (w 0x26546bc41178672 0x5ae15889f08283 0x2fa034c0690e79 0xb7412c416da092)) (q (w 0x78e39088ba83bf 0x1d3a101c0250c3a 0x23b2103c0250c32 0x81c0be8a770e42) (w 0x96601286150406 0x98e4598a7711b1 0x21dc4408a7710fd 0x58c08b83a684e3))) (q (q (w 0x236c01c88d8822f 0x9213dc6150c32 0x222a08bc259022e 0xb26394889314ee) (w 0x7ec29a83030835 0x964012816516da 0x199208bc11703d6 0x9662aa8d631ee2)) (q (w 0x2332165cc5b0a25 0x82c53b83e71256 0x186446d88b311b2 0x82e01286150c3a) (w 0x226208bc727022d 0x1bea166c8850726 0x81a123cf61048e 0x542101c20314ee))))))))) (q (q (q (q (q (q (q (q (w 0xb2444a8031101e 0x1854384829104e2 0x54601286190c3a 0x220444a82690061) (w 0x9430e861511b6 0x224a103c1510a26 0x186439488910556 0x144c25d86c3004a)) (q (w 0x23b20a8c20702a2 0x82c30a872109da 0x1ca44454271804a 0x13fc04c8a770557) (w 0xb2616580250c3a 0x5562cd8b9d02a9 0x172415484951555 0x1edc12c839f0a6a))) (q (q (w 0x1dc43a087730f3a 0x966350855516aa 0x9fc141872111da 0x186410388db050e) (w 0x81e08b80250c2a 0x9620a1c14312b1 0x15545b4828704fe 0x9c410342598d42)) (q (w 0x81c101817c840f 0x45c30c825882fb 0x5460a8817d004a 0xb2436281431391) (w 0x5f42aa815104b2 0x45c0fa8619040e 0x51c14b4143804a 0x2244466827b0096)))) (q (q (q (w 0x82c394826310fa 0x187430c81f70286 0x1c9c08b8025040e 0x39540348128822f) (w 0x1a66ce80cf1952 0x34d43ef827f005d 0xdbc05f402f82f6 0x232419a802e817f)) (q (w 0x29dc45f80390e42 0x187445786191186 0x45c0128615118a 0x230c53b88bf016a) (w 0x231430e88af0c32 0x230408b80250c2a 0x3eba012c1170e4e 0xc0c5a38b4d2092))) (q (q (w 0x59403b8a4502ca 0x45c0128046805f 0x309c18f8ca0804b 0x220a023c17b0546) (w 0x3a3c44440b580ea 0x41407f80710e86 0x1a8c6f581250256 0x45e4ec831681ff)) (q (w 0x2bbc12f9049017d 0xcd44ee848d0746 0x17619d805c817f 0x2fc0a1c1ff1109) (w 0xca402340bf82f6 0x11e0bd89611052 0x2fe39080bf0529 0xd20a3c28119d5))))) (q (q (q (q (w 0x3600b800d0026 0x4e43b883f1175 0x327c40240179116 0x5f614a889082a3) (w 0x83a02ec17500b9 0x8dc0d585ef049a 0xc2409b89010572 0x181c202864f0e36)) (q (w 0x272407e81c30a3e 0x1b1426386d51926 0x175c01286b70362 0x83209bc00d06d6) (w 0x17820fac27d00ca 0x6ec0f28971130a 0x796006890f0a46 0x21f446f883f0521))) (q (q (w 0x7fe585895883ef 0x287c15989a31795 0x17644b88a2103ca 0xac5058ccf0a2a) (w 0x131c36a85230407 0x81e00686bb0e42 0x366a05fc0bf113d 0x2fc01585330636)) (q (w 0x94149872105ea 0x1ca444f40bf8e52 0x9405f8207028e 0x7943f787d0817f) (w 0x1b54291802b0a2a 0x9439082f5098e 0x22146108898828f 0x59a103c7290e42)))) (q (q (q (w 0x2fc5af88770c2e 0x81c19a8cf5004a 0x75c04589a0840f 0x399c2eb8581026e) (w 0x21cc44586171126 0x2fc5af8729040e 0x1c8438481f7004a 0xaec0eb81108117)) (q (w 0x4460068e670bae 0x1aec088883f0bf5 0x1ca436a8025098e 0x4445798ae9026f) (w 0x2fc5af808b0d76 0x9439084c70daa 0x32a405a81288117 0x3fc24680db019e))) (q (q (w 0xcd44ee83a304be 0x2fe44880b582c6 0x227a07fc15111bd 0x51c1d6872902ce) (w 0x9439082f50526 0xdac46e8060828f 0x181c00485fb036a 0x1ca45af81db1cce)) (q (w 0x1c8436a81470c8a 0x2d92030c0250116 0x102418b82d9035a 0x46c17482af0d76) (w 0xd40658318828f 0xabc07e8119024a 0x147a0a8c11b05d2 0x1aec26383171442)))))) (q (q (q (q (q (w 0x3d418c41b5801a 0x46c0da8119006a 0x1ca435d82af05d2 0x1b54012808b00c2) (w 0x22e30e80618e4e 0x1c84030861d1175 0x7de030802f036b 0x346c013828300d1)) (q (w 0x222c19a817b1a6a 0x1ca40da806103ee 0x1a630c87fe804f 0x79407f81f78fde) (w 0xac5b1851501fa 0x131c36a80270a46 0x9e012872100c2 0xa4a07fc16305d5))) (q (q (w 0x81e04588b316be 0x262013c025004e 0x9427f81b50056 0x5a0dac02700c2) (w 0x1ca404581b50dee 0x148c5af82028117 0x3435d84c70daa 0x13fc2548a908407)) (q (w 0x1bdc101808b00c2 0x9e0138025036a 0x1c9c01382070049 0x1861228300804f) (w 0x4a4402806502fd 0x127408387e5193a 0x18439088df02ca 0x3c2d8858b0602)))) (q (q (q (w 0x18601385b50b66 0x1a0413b840f01f1 0x3564303850d080a 0x160c05581db0c8a) (w 0x3c36a8025047e 0x1c8438485b50b66 0x1c245c4802700c2 0x1c84394814280c3)) (q (w 0x1c8439481468117 0x1b5401280610116 0x59420e812880c3 0x4141d7408b820e) (w 0x5940958129019e 0x1c408182788157 0x2d34181879b0156 0x162c007845502ca))) (q (q (w 0x18401385b50b66 0x18401385b1017e 0x4dc1e340718e52 0x16cc007831115d2) (w 0x103401280270b6a 0x2af2030c07100c2 0x18408985d90e2a 0x16cc00784c70622)) (q (w 0x1c435d80270b6a 0x1874030c00d004a 0xde4668828880e3 0x123470183a70746) (w 0x2fe18183351746 0x3e6548828510e9 0x162c2e380bf03c5 0x16d42d9800f08aa))))) (q (q (q (q (w 0x356205fc071004e 0x2fc445410383b6 0x269c09540bf80e2 0x152424984f50196) (w 0x148c2c585c50b8e 0x16d42d9800f079a 0x2fe05f8025004e 0x16d42d980f9001d)) (q (w 0x226207cc025004e 0x146c0f281f7047e 0x13d4065812501fa 0x1b542e285490312) (w 0x2ccc291858b098e 0x3c05f80f9079a 0x9401385b50b66 0x17408b40bf8e52))) (q (q (w 0x4c174811b02a2 0x22ec35d86d51116 0x59405f831115da 0x16cc007872100e2) (w 0x1ca401280270b6a 0x1fdc56a81e28027 0x162c2e28549031a 0x13fc00980991ea6)) (q (w 0x16cc0388165017e 0x4e01385b5004a 0x95c4b882490069 0x3314559813301e6) (w 0x148c5058b33079a 0x59405f86bb0026 0x16c401284c70daa 0x9c2da85b3001e)))) (q (q (q (w 0x21c2e14013801a 0x87432881e500ca 0x1c400988b30a46 0x16d42d9800f0b62) (w 0x236205fc025004e 0x9430c8293050a 0x16d42d9800f0b62 0x2fe05f8013004e)) (q (w 0x148c05f81cb032d 0x16d403880131166 0x4e01280270b62 0x9e009812d1781) (w 0x1c6009821f1195 0x5b413c82a70c49 0x1534133879b0156 0x2324370894311fe))) (q (q (w 0x17146cb8b410e5e 0x1c444685c7092a 0x4b446586bf004e 0x16c44540278026) (w 0x1e2426f83cb0e5e 0x1d345f98bf11376 0x172402b88bb0aa6 0x166406f86a31696)) (q (w 0x16fc02c4057917a 0x22f4351859900ae 0x87c45e405781be 0x1cbc44540598026) (w 0x7ec45d805900b7 0x4ac011804300ae 0x9c45780df05fa 0x9e0b286a30026))))))) (q (q (q (q (q (q (w 0x18bc00cc0190e25 0x15e00685870d62 0x16615081950cdd 0x1c653a833712cd) (w 0xddc0f7803f1ead 0x2fe13086c50d46 0x3e61618f330589 0x3431785d70031)) (q (w 0x1abc317815e8033 0x15cc00741138bae 0x226208bc62f0f22 0x4b644688910aaa) (w 0x492099d0471195 0x4de083843f15ca 0x50e2c18571001d 0xf4c22583f50365))) (q (q (w 0xb920a3c1bb010a 0x138437d867915fe 0x27ac06f86af09ba 0x8da0a8c0df0d5e) (w 0x341a8416d801a 0x63600683a882ff 0x20f20cac00d1315 0x342f04197801a)) (q (w 0x6d60068ec08367 0x39620ddc00d1651 0x3412541cb801a 0x7960068be883c7) (w 0x7820a2c00d0289 0x3409f41e1801a 0x7be0068212827f 0x1e200dc00d0035)))) (q (q (q (w 0x340bc4079801a 0x7de00682ac82f3 0x348a006c00d051d 0xd404281b9173e) (w 0x80e33f84fc83f7 0x81e14d82170035 0x30638480c1056e 0x512105c5d70465)) (q (w 0x76c10741458356 0x30b46c341ab8536 0x356413586070d2a 0x83636b864503b6) (w 0xd2062c0c50b89 0x2382109c08500fe 0x233210bc8cb04d2 0xac474421d8ace))) (q (q (w 0x5c40d14233917a 0x25e04b8f2e8347 0x7fe3b6895103fd 0x1120d1c0d70345) (w 0x23b2022cf2f01b6 0x3543fd42378a62 0x11bc2e5423f900a 0xa8c797810f09d6)) (q (w 0x1cc444742458d86 0x341c08080be8493 0x92e18588c8817f 0x2352126c1d305ed) (w 0x2b0c46542498492 0x21fa12bc0cb01be 0xb0a12cc8811636 0x22fa12fc6a31cf2))))) (q (q (q (q (w 0x8a2130c8c1004e 0x144c46b42638e5e 0x21ec009888684d7 0x9de10f889484e3) (w 0x18c190869704a9 0xa6414d8081041e 0x4c468406383b6 0x97413a408191de)) (q (w 0x272c4c38b1d007e 0x1afc35182a306ee 0x236c3978276807f 0x956206826d0e5a) (w 0x15a12ec26310f9 0x16042eb87f305fe 0x21cc44885fb0346 0x95436c840d0e5e))) (q (q (w 0x23642c2801880af 0x9d40bd821b04b6 0x272c01f80c3163a 0x1a8c35f82a306ee) (w 0xfa061c25d0d66 0x6201fcd070242 0x1fc42eb858505fe 0xa4061803f15d2)) (q (w 0x185c20686b300ae 0x221201fc2550db2 0xfe01f8057999a 0xadc1908b9f1ce1) (w 0x14a42eb862f1efe 0x1b6420680930bf6 0x2e6c00c40938d66 0x87c46c87fd0bae)))) (q (q (q (w 0x1acc049878510aa 0x76c031800905e6 0x1a8c30b86d9007e 0x5844e7401984aa) (w 0x2e6c0dd864702da 0x333443d86db0416 0x18bc00a8e7107ae 0x235446786b30bae)) (q (w 0x6612a86170032 0x236401fc6b10225 0xfc467409391be 0x984049802711aa) (w 0x95430b840d0032 0x1cb466681bc8033 0x30e2d6800e8127 0x6612a80930031))) (q (q (w 0x1c8457380011efd 0x23d403088d48127 0x53c01388e080c3 0x18404984d5004a) (w 0x4c46a4027881a 0x9c396806191ea 0x136200cc0190102 0x8dc04b888503b6)) (q (w 0x1ccc176402789fe 0x3ec013809391be 0x5ec5c440278032 0x1e7c0814097848a) (w 0x8dc47a8097110a 0x1c9c46f409789fe 0x3ec01388f5012e 0x2b7200cc61d0032)))))) (q (q (q (q (q (w 0x99c4d940278ba6 0x3b1447f854d08fe 0x167441a893d04a2 0x25e35186e10d7e) (w 0x40e00c8ccd10fa 0x236c4668063044d 0x187400c8103012e 0x44e399888e8207)) (q (w 0x3334399816910e5 0x702090c1030032 0x2a4048813d0bae 0x60404781910326) (w 0x1d43ea84b7053a 0x294c17986dd00ca 0x52c0a6407585be 0x1d46fd808f8256))) (q (q (w 0x223406f8a490fe6 0x44c3998895030a 0x48408186bf0032 0x1d630e801919b6) (w 0x1d408485a9004d 0x226c009888e804f 0x1ca403188d680eb 0x41242f481368123)) (q (w 0x22c0b285910b36 0x9c436282a31792 0x2382045c0750122 0x1d404580918e66) (w 0x244017826b0026 0x6403a826b0026 0x2382017c0270102 0x2d2045c8cd0026)))) (q (q (q (w 0x64017833501fe 0x221c00081aa805f 0x244477804504d2 0x236a022c89b0532) (w 0x3574094409183be 0x424484859702ca 0x2a439381ea8153 0x9e0178027008a)) (q (w 0x123406783790ef1 0x336403583a3074e 0x364c0b18dc10ba6 0x6401383350212) (w 0x66309861d005e 0x255a013c2a3108d 0x2c22017c63f0716 0x260a022c329054a))) (q (q (w 0x309c24240b58662 0x4c12b40ff8546 0x48611288848207 0x4de19f88c704bd) (w 0x1d445f88a790f2d 0x90c4af413d9f62 0x5d409e414b9052 0x1a8c09d8d00827b)) (q (w 0xadc722413b8662 0x239a0a6c6dd0232 0x23b20b0c8d90e62 0x167419b41699a9e) (w 0x416082812482eb 0x23020c0c2491199 0x2a3410341858496 0x76c46b88bd0323))))) (q (q (q (q (w 0x25220c9c29b0e4a 0x22f446581a38b0a 0x34da0d5c8d7100e 0x60603081810026) (w 0x145421c84cf0425 0x1b6429284b100f6 0x4c467407b87f6 0x167c47641bb91d2)) (q (w 0x222c03188768383 0x7ae397888e83bf 0x81e448806310f9 0x171406585491291) (w 0x3f42c5820b824a 0x1d22112cbab16be 0x5a2113c3731d6e 0x82a121c1c1043e))) (q (q (w 0x2d7c07e858b02ca 0xa3443c420b9756 0x6c5468212848b 0x84e66681de8037) (w 0x2732124c72f1119 0x1a3c340858702fe 0x24ec2dd82f3013a 0xb4439787f314a6)) (q (w 0xfec1058ccd0492 0x22640318056813b 0x90c00c8213013a 0x18e12288c280af) (w 0x5ca02bc21f00ad 0x1f606f822f00fa 0x1cb4459409d82c6 0x81a109c8bb02e7)))) (q (q (q (w 0x2502103cccd0e5a 0x19425c8dfb01fa 0x37c1de8b0509be 0x26c0c283050962) (w 0x1a8c10388df0a4a 0x2fd20c2c21307f6 0x272c1d981c30b16 0x79405c420786ee)) (q (w 0x26c5af852310fa 0x230205cc3fb1756 0x1cb446c42458e5a 0x64122803f013a) (w 0x61410381bd0172 0x90c02b821307f6 0x82c45e40578032 0x232a04ec0190026))) (q (q (w 0x4c030809d0aae 0x64a05cc0570102 0x226c05c8271051a 0x4c45e83fb00c2) (w 0x2e602b80810032 0x4040ff82270255 0x258406f822f0216 0x6404e88cb05fa)) (q (w 0x2760bd80130102 0x2d7c29182f10261 0x1f2080c3fb1756 0x1a5408088cb02f6) (w 0xa3418681bb0d02 0x18405c809d04e2 0x6400988bd07f6 0x1f9a03ec0570102)))))))) (q (q (q (q (q (q (w 0x2c1403280871e22 0x1cc408180750962 0x18445e807d11c2 0x6400980570102) (w 0x15c0f588d480af 0x1cb4466407d843e 0x15c46a807d013b 0x2e639088d680fb)) (q (w 0x15e02b88d500fa 0x48414d8a7d0239 0x1c2436188991c0a 0x1f650984ff046e) (w 0x32fa080c10d00ad 0x35142eb8f5d028a 0x76c14d80c11f2e 0x22640808121059a))) (q (q (w 0x48c03e88f50d3e 0x3ec00c84ff046e 0x13c0d4410180ae 0x5dc0bd858b0fca) (w 0x23c402681290a0a 0x33c4ac8373144e 0x3cbc087891f01b6 0x13fc34f8029047e)) (q (w 0x50c078820c809b 0x13e0ed8f2b0422 0xa411f804d0242 0x1a7c03e88f50202) (w 0x13fc07d82370246 0x2002026c01900ae 0x37c06b88c50346 0x34d40b440578196)))) (q (q (q (w 0x15c1a581c10662 0x22f203ec8b711da 0x3c600c8013199a 0x4c45e80b503bd) (w 0x64026807d01e2 0x35c66681aa81e3 0x640a580cb01be 0x3ee026801309fe)) (q (w 0x1940f7816510f9 0x148c04d8125024e 0x1fc2080cbab01fa 0x35c52d897f03ca) (w 0x148c35981010196 0x5844494101898e 0xb4441683bd0582 0xafc0cc81a100c6))) (q (q (w 0x6d40634063867a 0x18ec07c8710818f 0x2dec0ed85bb00b2 0x5942ce812501fa) (w 0xfec03182190d46 0x1cc4439405980fa 0x1ec448406390fa 0x76c1868697018e)) (q (w 0x1b6411c805900c6 0x92202cc07d07f6 0x40405a805901be 0x64026807d01e2) (w 0x214098405981f6 0x18e5d5852303de 0x18c46580df1bd5 0xa340c9807502c6))))) (q (q (q (q (w 0xfec07d805904e2 0x1f400984ff01e2 0x18202cc019009a 0x6f4042c4ff199a) (w 0x13400c807d00b2 0x7c405a81ea80b3 0x8dc02681f10172 0x60c4ac407d80b2)) (q (w 0x43c48f80db019e 0x2d646a82191e5e 0x1f405a80110241 0x460268059046e) (w 0x15c4af81f30339 0x1b1427f88b70102 0x1cc456988b2809b 0x6400988bd1116))) (q (q (w 0x1a8c57f80be80af 0x4c45e80570546 0x2a3a02bc0190022 0x88c0dd8b0b023e) (w 0x24344a280d914ae 0x60410588cb01be 0x4c57f86c51136 0xa0415186a309fe)) (q (w 0x640268057199a 0x35c0d5404d8022 0x33344af80cb01be 0x4400c804d0336) (w 0x5ca026c01309fe 0x2ea02bc21f0032 0x1660b18b1f020a 0x6439780571115)))) (q (q (q (w 0x1f67d484f280af 0x1e8c23c81750ed9 0x16745908b6d1b2e 0x3cdc0b28b41127a) (w 0x64397888d01be 0x2d60808e610d7e 0x1f205dc17b0449 0x2ec43e802903ca)) (q (w 0x131c04d85230d66 0x1ac42c0811680fb 0x4410f80b48177 0x2fe026824300ae) (w 0x31e0b18b770469 0x11603e8045048a 0x11406bc0df0489 0x15c05a807d017e))) (q (q (w 0x11602680110486 0x13e205ac0131709 0x148c35981e506d2 0x285a05fc4c71756) (w 0x5fc05d81bb033e 0x201c5cb83bd0fae 0x4ac07e80650052 0x37c7a4817b024a)) (q (w 0x22f413880bf1196 0x2ee27f80130102 0x149453880831581 0x3d243f380bb11c2) (w 0x7b405f88cb01be 0x9c41fd80b5073a 0x640228081117a 0x13427f80130022)))))) (q (q (q (q (w 0x20e3978892808b 0x404124803f0c32 0x1f469a80d6807f 0xfc19882831c8e) (w 0x134008824300ae 0x37c723403f808a 0x1cbc03a80bf1196 0xfc04088bd04e2)) (q (w 0x13400984ff0032 0x350a01fc011008a 0x27bc49e87e50926 0x148c07e8b6511be) (w 0x1841fd8bab0136 0x116042888509fe 0x1e6c097838b02a9 0x2c846cb87550eda))) (q (q (w 0x59458f8b6d1682 0x1afc00982d117ce 0x13fc02288c900c2 0x237a026c0191176) (w 0x44476804d0e66 0x1c2a026c03f1132 0x239c5c7863b17ce 0x1ccc33a88df0c32)) (q (w 0x2264026819b058a 0x1a8c03086bf0026 0x13fc02288c901be 0x4400c88bb11da) (w 0x232406f8059007e 0x22ec4768061008a 0x4400c84ff007e 0x8dc0f881ea807f)))) (q (q (q (w 0x87c04e4045807e 0x8dc0f88045009b 0x7c405c4045807e 0x11601f8237008a) (w 0x8dc09182c70021 0x11401f869f0032 0xac30880828023 0xfe00c801100b6)) (q (w 0x1240af83271ecd 0x254358862f0586 0x8c02186110a66 0x1cbc0b282fd0256) (w 0x17e4351824901be 0xfe008803f0032 0x4ec1d1832901fd 0x6aa022c3771a0e))) (q (q (w 0x11402380cb01be 0x13fc0bd8af912c2 0x87c01f40458026 0x2ecc71e8178808f) (w 0x1acc26385230e3a 0x12418a88ca8093 0x22f41388029100e 0x13fc0098045008e)) (q (w 0x5ec00880190d46 0x35405c4029807e 0xfc012814e807f 0x4430a8029008e) (w 0x53 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139649050722388),(1,15100207189),(2,119989651124386389173518340),(3,25389360799403214108672004),(4,138550747381884),(5,8523409190181766955072),(6,609123627862609962203474067496),(7,14631420108),(8,8322334773),(9,2089175),(10,1040457422299570216),(11,1135017070146535496),(12,598069),(13,38386083300054050947375217561318105128),(14,7859159749997756579892),(15,2147663877),(16,522446697188737029),(17,522464289576001541),(18,2089172),(19,31131979925116371207553045),(20,139096543207477),(21,15369674953),(22,1135030259923517505),(23,69827377815599),(24,106115153592372),(25,56631359160407),(26,9798992004),(27,14942385167844750966788),(28,127008962437172),(29,8523276338),(30,76775239163221090100740168),(32,14610114072242869862441),(37,8322211925),(38,1139528361992437825),(39,77077544355571897531080744),(42,554662427527168882059179196468),(46,563013731605815325),(47,459420491997159464),(48,138546921832534),(49,628943363356115253412532043816),(52,125354794885148),(54,68010268676076049458667560),(55,4612068860133399404564),(56,314467903286734919235539517484),(58,105561572687936),(60,12483698728),(61,69823768085962437826183208),(63,110510113611816),(64,126452293746774),(67,110510650499112),(68,58337681405931762861875240),(69,123153758814294),(70,1013427578131185728),(71,4686036009548377128968),(72,1035951067986968663),(73,1134976933408014423),(74,2353007127723781081909164251332612),(75,572025878998687797),(76,1026874047126208553),(77,123709488275657),(78,139102582997078),(79,68725986951197),(80,69217054195936639607873588),(81,71335072812815776356147252),(82,69823768085962437826478144),(83,10773362433999937773572),(84,6510272585),(85,3579091738147884015624),(86,126458937524288),(87,16979255381),(88,6571787943898832393197178492977156),(89,68725987008584),(92,139102583242838),(94,1031427681042202664),(96,631419243914247312285203079208),(97,1013432526134952140),(98,307038449662293218941051600924),(99,4685855836428573179945),(100,7859182271294428389428),(104,4685900883421171277865),(105,1040457423105220809),(106,16980287575),(110,1031443075682607240),(112,8301998720046311596087),(113,9298113876332685008950),(114,1135023664799686749),(115,1135024766794563636),(116,86321663205428),(118,117107988783156),(119,86321663090740),(121,117108525670452),(122,117107988668468),(123,314473646569677673129035759632),(136,631423777976501805285156225064),(137,123709420126272),(138,20770952164725169343903549225187819524),(141,968374534258720808),(142,571983915489628312953298804776),(144,117659959001142),(150,9298167936027263213632),(152,9371914363979785339006),(153,9372081013107238641757),(155,68723033874452),(158,14942434710188626288669),(159,472950223541218124266982146088),(160,4949474983909448271591759215239220),(163,65289927318518902627016744),(164,954848891298914397),(166,7932969247590541787283),(168,309515236361419189571008430121),(169,463924093772029993),(171,37782326446712278703579156),(172,1139520662726672456),(174,35736074240020),(179,4612136431720801411112),(181,74357940935341591244529716),(182,12483674284),(188,7932757550916841308200),(190,123158188703840),(195,38388006922695450907066412),(196,1031445275377049801),(197,963886880704430134),(198,106115557081140),(199,4095636603756207259692),(200,314458794394042785360897782262322816262184),(202,139100905914420),(203,7859141735599918260276),(210,56631359103041),(211,95118829191208),(214,90718635196456),(215,125905154768936),(216,1040457422299242536),(217,981902929958609095),(219,8449347444823514849340),(220,828759099466383400),(221,125352782102614),(223,139103523487844),(228,140203235270695),(229,968382234062151812),(232,9334921797192131969076),(233,100617059360808),(234,9002839860471584153652),(235,127005338427432),(236,100616522227752),(237,127005875298344),(238,8523224521153279221800),(239,69823399083456042134585384),(240,9076829514694921470004),(241,12819341489),(243,7379566904485245648948),(244,531472590289100822),(250,6789149506826500636681),(251,9076667382909312073768),(252,828753601908244520),(253,557138307089100190409538191400),(254,869295894293446696),(256,2398360486598288793604),(257,1130524467246309524),(258,563003285440045109),(260,9408879931159504150583),(263,828759099600830504),(266,8523224525002375233576),(267,9371954912317672185909),(269,123155771826209),(270,67707742059714627722813493),(271,8523620417),(272,8449437548705657290792),(276,864791192536883254),(277,69827377856572),(278,563013729055580180),(280,572022031244599355),(281,1144031411797000264),(283,126458199507046),(288,125359426093156),(291,563017031415988269),(294,74355948497810652570968104),(295,959370085729984564),(297,56826302662370708131577884),(300,71334482489983820557484086),(309,117656200593472),(311,68725987057751),(312,100064014549046),(313,572010484829167648),(317,1008906928287809577),(320,532535),(325,106114751782952),(328,123153758814272),(329,126458871324768),(332,12953460776),(333,106115288719400),(335,7933059331129169125523),(341,140201154904128),(343,12282388532),(344,12550823988),(345,12013690932),(346,905329640255578152),(349,127008962355252),(350,1040435979339817095),(351,32988905898004),(359,572025878663118877),(360,69825498619933),(361,846777896022474804),(362,4686036009551196028975),(363,9002857885867223187508),(364,9002839868169239298100),(365,9002857882567748780084),(368,106115287646248),(372,101717106917416),(374,1135012667737473111),(378,138553901883516),(380,8523358263),(383,1108012517094187048),(385,68725987041312),(387,1031448572635545640),(388,105565532897333),(391,1062975419294580776),(393,1139511322648936488),(395,609140250887782074881311670324),(398,123158187999287),(402,6789194542828612812839),(409,2535588432771522699445232151658516),(419,37478951172067865758367772),(422,9002853371271070253108),(423,139100906020916),(426,106115556941876),(427,139101174472756),(428,55616638527096082581946388),(431,139100905775156),(440,531478088451285014),(455,140200551833772),(456,68726725238869),(464,4612235521357964099629),(481,959372835784204340),(482,68726255427661),(483,15436906696),(493,7084252354571519131708),(513,7932928714642998607924),(516,9298118361792853803060),(522,35738288988177),(532,589330793846625478553500041268),(534,571996005891846866384056254519),(543,224306412503116),(560,7896075727001489162325),(568,224851335888900),(574,69827377619015),(575,69827377635407),(588,46731995824133),(590,53332622778385),(594,3691225096),(598,9002839860471583375411),(630,68725986992183),(642,51682885550102),(647,9408879935014238273736),(648,1008923972798693441),(674,1008923972798693431),(675,19608181959033434067323578772849999876),(690,2515306021959461808328657206476820),(697,9335151509363181977757),(704,127008962699471),(722,68723839180817),(736,9002857885867223064628),(746,8523427196324475748404),(748,15436906723),(763,130857387319462),(772,8412688192242478899252),(775,571983915489803958286568579094),(786,563017027187785773),(811,77078282130749906077515828),(812,69827377766485),(821,69825901027369),(847,138552828133500),(860,16443547700),(861,16443416628),(872,1031441425005322292),(882,563013732344012859),(883,109964048523328),(923,213856219611140),(924,8523276326),(925,216055242866692),(927,4612100396326712680468),(929,222652312633348),(931,4686036000755103023164),(936,572010485097168925),(942,3252517),(950,217707194990636),(952,222105241501740),(953,224854020571180),(957,4685909891720541642772),(965,3318085),(968,1099005318041018569),(973,217709342736460),(977,3320778767723590647824),(981,68725584339004),(983,47831507533831),(991,33551454981403057256972292),(1007,562985690569449504),(1015,68725986730013),(1031,68725986992181),(1036,106115288719412),(1039,1013428127953821748),(1050,8523620444),(1051,3210111805282712813596),(1055,8389140535),(1070,50583239565348),(1072,1144038014773264510),(1076,855785096552194183),(1077,436896997912944672),(1082,15302459433),(1103,126457260539968),(1105,463918595274448951),(1108,47834460635158),(1134,563003284097843253),(1138,572025875709927444),(1144,47832446869511),(1148,109963377033257),(1151,572025880072405054),(1154,8523595831),(1156,6510272582),(1160,69827377766455),(1161,47832447057940),(1163,572017629976780822),(1164,14832099425),(1165,51682885394454),(1172,47834259308599),(1182,8523620432),(1183,9002857885867558862900),(1191,572025880072536126),(1193,139653413634174),(1194,126459139850336),(1195,69827377872958),(1197,3136239261143972257824),(1198,9334881264244320411700),(1200,30240126795781),(1203,3320765255823988736044),(1206,9002857885865813893172),(1207,959370087072161844),(1210,846777894210412596),(1212,1819524072808636460),(1214,5111771392894879038907413972549684),(1217,8523358268),(1222,9076626847213594787892),(1226,1022420481855488052),(1228,134698496589876),(1230,6308945990),(1240,1139516820878950452),(1241,4095636601008770613294),(1243,69823350833184),(1244,8523358256),(1247,1139516820879081524),(1248,522450545815232548),(1249,8080498149338322731155),(1250,851249057237991532),(1259,69827377856604),(1264,8412548518521824772136),(1265,110621398517237324282839118),(1266,8117535783463565893684),(1267,1067421839351775324),(1268,604183958513105492054295412821),(1275,563017029335531597),(1277,8449437545957482864692),(1283,4686035998008270356532),(1289,8523538497),(1291,382843355278901268),(1293,46732801359908),(1298,105563586043937),(1299,30829305680793252013326340),(1301,628947897897719350260078379060),(1310,9999482902),(1320,75566940623001156706558099),(1326,68723839205405),(1327,69827377684545),(1328,69825901289545),(1330,954848893044170884),(1336,972895730301067411),(1338,38387490413869084560539692),(1345,1139511871331786804),(1346,69827377741886),(1347,69827377684542),(1351,1040457422434017446),(1352,15436677161),(1358,69824827531319),(1370,562979093835259945),(1371,572024229798355023),(1381,9297978754048064987190),(1383,9298059818841827450941),(1384,572025876515348512),(1385,8523620407),(1388,69823350931488),(1393,8449568153646620778548),(1394,224853684822022),(1396,125357748830262),(1398,16913301621),(1400,46733271146501),(1403,68723839262749),(1415,64875347238962),(1416,3691249684),(1418,22542136090629),(1421,1062976521022120100),(1422,64875347238931),(1425,3579082729299831693367),(1430,292758717542432797),(1437,69827377504285),(1440,69826908004411),(1451,572024230804594735),(1452,572022030170726447),(1455,1040453574143418569),(1458,9298127387684947132540),(1462,218258762702880),(1467,571992889958408224),(1470,100063880151094),(1473,69825297129531),(1479,1071983720276877513),(1484,4686022498754461556768),(1488,40134926139412),(1489,68723839295520),(1491,864791192536801344),(1494,69827377766462),(1498,47832446959624),(1499,1819489987679600669),(1501,1040457421293019302),(1508,64874877435942),(1512,4021840617514879008812),(1515,139653010686077),(1516,572010484829003831),(1526,64877494984723),(1549,292764215503224854),(1571,436900846606229533),(1573,828762947890700311),(1574,139653077254208),(1579,69827377766429),(1600,2535548814156867580247910194921476),(1602,51682885427238),(1605,139652338819167),(1608,17047142519),(1613,14362787959),(1618,68725987008541),(1620,292768613348335620),(1627,123707272462390),(1628,9335178530960543547549),(1636,572025878461554743),(1638,8523276341),(1642,138553902006396),(1644,40136536670225),(1645,69827377504309),(1648,1040401338749927479),(1651,35738289143837),(1653,126457260458038),(1654,5704491030),(1677,53330676531260),(1681,1013428676904648840),(1690,53330676514864),(1702,8523251547150365376678),(1705,140203236565190),(1724,73752924623208216073109653),(1752,1008926177124515936),(1754,999917878961954963),(1756,17047535735),(1760,5839003668),(1771,47833655091229),(1773,8523538514),(1785,56629010030633),(1794,8523538487),(1797,11208220727),(1818,436900846203625504),(1819,6510272597),(1826,74356059178275094828253334),(1839,139103254085696),(1840,16979329088),(1848,1099008066954502340),(1873,40134926114836),(1881,807167736801559840529993433094),(1890,69827377872990),(1893,572010484829167637),(1905,5922750836580503042455890636734468),(1907,1008892084881104917),(1914,572010484829167671),(1930,127004733988935),(1952,125359358738473),(1954,139103590695076),(1960,139653278580777),(1961,1031444175731146949),(1982,139653412798505),(1991,123158724870185),(1996,436896996301971476),(1997,1139528366354497600),(2019,12886081569),(2026,116561655005225),(2038,140203236565127),(2049,53330676514871),(2070,103912238129181),(2084,563003284903239712),(2088,562985691240636452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1a8c04a8ee31435 0x2dc058403f81be 0x1d7c39b878b006e 0x37c351803f0eb2) (w 0xfe14988c0806f 0x4401485f90e5a 0x8c0218036808b 0x37c35181250256)) (q (w 0x114021c163006f 0x184400c80291cc2 0x56445840298022 0x4430a8028808b) (w 0x238404d88ca8053 0x22ea023c013117a 0x442fc8cd50056 0x12601488c90032))) (q (q (w 0x640b28611006d 0x4430a80490022 0x237c3998898806f 0x26c04988d48093) (w 0x6446488df1176 0x10a02bc029006e 0x15c30a80490c22 0xa400c8011006e)) (q (w 0xce2cb8032806f 0x17e447a82f50049 0x460088029006e 0x4c45e4029812e) (w 0x4c3fd40379162 0x2a3c0c84043900e 0x302024c29b03b6 0x12446b80250056)))) (q (q (q (w 0x20403a805f04e2 0x1260148019006e 0x23744b082010251 0x9f411d81b900ca) (w 0x41441848d350332 0x4419a839d05be 0x18c465405782f6 0x13c46b40598026)) (q (w 0x15c1388059043a 0xdc0218049040a 0x1fbc2de80190102 0x232a014c0290022) (w 0x640594049804a 0x6ea014c0290022 0xcfc4e081a10056 0xdfc09281cd004e))) (q (q (w 0x5940838bc9161e 0xdc15186c10d46 0x37c0ab40279222 0x9c01288cb0266) (w 0x2b92013c6f71222 0x10fc3d188e500ce 0xc0c2ac80710156 0x20d42ce893d1682)) (q (w 0x1b843608ab702ca 0x15e4e181b2809f 0x64008804f0051 0x3ac02b8a70809f) (w 0x51c0bc8131053e 0x9ac0098523056a 0x1d4138880f0092 0x9c02780370086))))) (q (q (q (q (w 0xa400887ef0032 0x9c3088166804f 0x82013c0290022 0x9a010c6a31236) (w 0x9e00c80110166 0xa645881df116d 0x222a027c1131199 0x16645980578e66)) (q (w 0x76c14d8bbb0035 0x2244466887d07f6 0x223a00dc8db1166 0x16e399889500f6) (w 0x6466680290036 0x17e401f401b804e 0x18442af83ca8053 0x6e40cc885d142e))) (q (q (w 0x37c35180650046 0x17e0478126807f 0x8b43b9878d007e 0xa6c01480df026e) (w 0xbc14c8ccd10fa 0xa635f86a31122 0x1ccc447809b1119 0xef40538a16807f)) (q (w 0x1a8c03280231a46 0x1db43ae805f01be 0x13c0178525045a 0x15c01f80df026e) (w 0x1a8c35f801b0052 0x6e01380110032 0x6c03a87330115 0xfc44f1401b804e)))) (q (q (q (w 0x1dc423e87c50e86 0x8431280238ee6 0x130c1c1838b133a 0x376c54385a90cf2) (w 0xa636181090dc2 0x1ccc017c7271135 0x4400d80290522 0x2e8c08a401b804e)) (q (w 0x33c06d833502c6 0x6c6e080110036 0x6c66d80108053 0x17e39388d6807f) (w 0x4400c8cdb008e 0x37c014801b004e 0x11c66d808a808f 0xa400d80270022))) (q (q (w 0x17e04d805e808f 0x4dc5788ca90745 0x232c0b18335024a 0xdc045805f004a) (w 0x6c0148047007e 0x6e0088019004e 0x4404d8cdb0225 0x9c66d8056804f)) (q (w 0xcca013c0190022 0x4dc15f82d5033e 0x1a8c06f873f0abe 0x2252014c3350d7e) (w 0x1ccc30a8619014a 0x4400d8cdb0226 0x22bc0148058807f 0x642de8027007e)))))) (q (q (q (q (q (w 0x3d02013c0110036 0x1cc05540298056 0x15642a6859d0f46 0xfe49e847f106a) (w 0x2e3c46d40478052 0x3b1202cc63b14ea 0x157c02c895701a2 0x8b446c81510aa2)) (q (w 0x230406f8619026e 0xfc02386a3119a 0x44013801b0032 0x11c01f88b2808f) (w 0x6c0088019004e 0x267455a8022804f 0x246c26183830716 0x376c54385a90042))) (q (q (w 0x4437086bf0212 0x6ea010c0270036 0x232a011c02b0c32 0x9e011802500de) (w 0xdc013873300e9 0x37c0118048804f 0xdc00d8011004e 0xda013c0190042)) (q (w 0x203c46540238046 0x9c0458023004a 0x8400d80110032 0x12401582408047) (w 0x22f2001c6190006 0x6c00c80030e4e 0xa2001c0210046 0xc00880190166)))) (q (q (q (w 0x85a00dc01b0046 0x2cc4594027804a 0x9c00880190036 0xe01080230006) (w 0x1b406e85af0185 0x26ca008c525010e 0xd7c65c401984ca 0xc0b5401b8006)) (q (w 0x3d4c011c16d0043 0xaec2c082ff060e 0xc35c86d90bae 0xa610f8060804f) (w 0xfe090803905e9 0xc01484ff17b2 0x444265842c808f 0x354c36986b90362))) (q (q (w 0x82202cc0031fda 0x8dc2878d53090e 0xa436184ff0c26 0xac45d804711ea) (w 0xe40d28236808f 0xa427f80470242 0x187401340298006 0x235404d88bb05ea)) (q (w 0xfa014c02911be 0xc01484ff0502 0x10240ea80348053 0x1b4410781b900a6) (w 0xb840d786b90532 0xfe01488990006 0x237c40f84a51009 0xac45d807715a6))))) (q (q (q (q (w 0xc01f806111aa 0x20645718b64807f 0x221436e82af03c2 0xa444c88d5007e) (w 0x13fc073403f8006 0xc01f80291132 0x1c1c277801c8053 0x86c1d1403f8006)) (q (w 0x2b4c448404786ee 0xc9c00d872d008e 0x1a3c34b803f06ae 0x6bc317830f1e8a) (w 0x22a023c0030d72 0xd5c02380752006 0x1a3c34b803f064e 0x1cb43178f45061e))) (q (q (w 0xc0d780d50d72 0x72c4c640478052 0x21f2029c00305d2 0x65402982710452) (w 0x1a5c1ee803f06ae 0x3d1418786890d1e 0x35435c872d0c5e 0xa40238003035e)) (q (w 0xe8c6258124807f 0x654065816303a6 0x2f41108f9b064e 0x11c09089bf05d2) (w 0xa426a81af007e 0x2b4c01e403f8006 0x13542ed872d0466 0xf601482df0026)))) (q (q (q (w 0xf401585d51521 0x346a01ec003007e 0x4f45968bb712f2 0xf2023c17b16ee) (w 0x21f201ec03f0c3a 0x14e001881f0786 0x32c2c282030035 0x5ec0238ba10ff6)) (q (w 0x1cbc7cd401b81aa 0x114317803f0036 0xac295802909aa 0xf405c85bd007a) (w 0x35404e802901aa 0x244400dc03d0052 0xdc48888b28053 0xb6201ec01b0056))) (q (q (w 0x83a01fc2b301da 0xc7417082991c16 0xa600181af0052 0x1292022c2e10191) (w 0x16446b404780ca 0xa43098081004e 0xc0224027807a 0xf6059801a8053)) (q (w 0x143cd4045804e 0x21ac094801f00d6 0xdc4309817b2092 0x227a002c10f0d8a) (w 0x103427f889b00b2 0x1600d8e05000a 0x2ed417380cb0959 0x6e410780650386))))))) (q (q (q (q (q (q (w 0x1b140d786b90532 0x17e00182e1021e 0x160138045000a 0x224402c88a311b5) (w 0x2384015805f1166 0x9c27f8e05000a 0x1fdc5678ce6800b 0x22c401b881f06ee)) (q (w 0xc00d86f70056 0x227a013c02b00ae 0x16f4140804f0016 0x1ccc0028027081a) (w 0x17c00b400b800a 0x6c16f86f70056 0x58c1ba8836802f 0x6c26a8af7004f))) (q (q (w 0x1e415e816c808b 0x244c09c87f2809f 0xac400e80cb01e6 0xc9c1278035009e) (w 0x189c1b589d70456 0x2c6c0d8801519c2 0x6bc00d8613112a 0x17c022802f0006)) (q (w 0x16002800b002e 0xa8414583251791 0x32c16982d9031a 0x56c2528b1100ca) (w 0x2e00182e10d8a 0xfa00bc4d5004d 0x207c45840278006 0xbe00187f71166)))) (q (q (q (w 0x1d444eb824717a1 0xba01fc55d013e 0xfa017c03715a6 0xfe370869d1732) (w 0xbc01f87331165 0xdc44586c50bb6 0xba022c01b0056 0x1874015804502b6)) (q (w 0xbe7028281000a 0x176c01582ab0465 0xbc14080050c3a 0x21f40148228800b) (w 0xc0028271035e 0x1fc40b8803e805f 0x176c13886bf005e 0xbe002887d0036))) (q (q (w 0xbc01580a910ed 0x622017c00510fa 0x23e443d82711232 0xbe002887d005e) (w 0x21f401780a90079 0x17dc00e402f800a 0x8ac0eb8649064e 0x96400a862702da)) (q (w 0xd3400d85db1102 0xc0d780f30d72 0xb8414c81dc802b 0x2b2c127887303ce) (w 0x221c1158015064e 0x9640d887270c4e 0xac43b861319d6 0x1437b85db035e))))) (q (q (q (q (w 0x56001802f0036 0x5430e802b10ed 0x78c4344005800a 0x764174820f03f2) (w 0x7d409540158006 0xc174816314ba 0x2b8c00a80348037 0x6bc17480bd004e)) (q (w 0x7600182af0d72 0xc291809b00a9 0x740158a90804f 0x1600180050072) (w 0xc0db80a113ad 0xae10f8270803b 0xbe0128bd91195 0x2bc5918ef50265))) (q (q (w 0x1dea017c025005e 0xbc43c88871d96 0x2b4c465402f804a 0x3a01ec005004a) (w 0x2e3c3c886490046 0xbc140802a8047 0xd54129402b800a 0xbe00181490aba)) (q (w 0x1401284ed11e9 0xf4569889b0e5e 0xf60158005004a 0xd544b689750069) (w 0x1964442403f8006 0xf443c8025110e 0xf4439872f000a 0x279c051402b8056)))) (q (q (q (w 0x27a201ec0030d4e 0x1fc6bc4045932a 0xb4c4ca81b9007e 0x1ae41aa829905c2) (w 0xfe00181af000a 0x11600186b90089 0x112027c14105a5 0x1ae40274045864e)) (q (w 0xb62027c003000a 0xc16b40558006 0x17e001881880b3 0xb4a030c00305b5) (w 0xc07940638006 0x1ae00180ec80cf 0x1aea036c00301e9 0xc35c406f8006))) (q (q (w 0x1ce00182ae80e3 0xd5a03cc003069d 0xc49f407b8006 0x1fe001895c80fb) (w 0x25f2041c0030319 0xc0ca40858006 0x22e0018656810f 0x26c2047c0031331)) (q (w 0xc4df40938006 0x25e0018608812b 0x1a04ec003068d 0xc04c40078006) (w 0x27e00181968133 0x1702050c00313c1 0xc4f240a38006 0x29e00189fa814b)))))) (q (q (q (q (q (w 0x2a0a055c0031455 0xc40f40af8006 0x2d6001896e8163 0x281a05bc003062d) (w 0xc01c40b98006 0x2ee00184288073 0x39a05fc0030805 0xc01840c18006)) (q (w 0x30e00182ba8063 0x3a2064c0030785 0xc1aa40cf8006 0x35e00180ee81a3) (w 0x6ba06cc0030699 0xc17040db8006 0x37e00181d081bb 0xba2073c0030359))) (q (q (w 0xc0d340e98006 0x2f600180bc81d7 0xc4a076c0030441 0xc08d40ef8006) (w 0x3ce00181f681e3 0x5b2001c00304f5 0x5b207ac02104b6 0x1406180bb0c92)) (q (w 0xcb419c818e81f3 0x3ee3a38a8512ae 0x3c2af80f512cd 0x12044eb83910dca) (w 0xe8466486270c62 0xddc4ab863b0176 0x175c353800500e2 0x1b642c086e10186)))) (q (q (q (w 0x9417c88e08177 0x397c07ac0050056 0x11437f40ff8056 0x37401f87fd0ac2) (w 0x11600288c101b6 0x1b8407a88910cd6 0x238435080ff11be 0xac00288c1004a)) (q (w 0x1c1c235800e81eb 0x3e403c86ef0042 0x18bc2c086d91ce2 0x1c402588df119a) (w 0x175c002802b1182 0x175c0388022801f 0x3e3c36c85810186 0x1a8405d8891008a))) (q (q (w 0x236c00786e11182 0x1401288e101ea 0x2a74466400f8056 0x230401288e1001e) (w 0x61a007c02b000a 0x182010c55f0b4a 0x17bc6bc8627138a 0x1403886890d1a)) (q (w 0x11606b80348047 0x446408fc7003d 0x33b433c87f313ee 0x10342ed8107161e) (w 0x2c7439688990dc2 0x13fc03a8005111a 0x1840e7873880c3 0x1cb444c89570c7a))))) (q (q (q (q (w 0x22541c484ff00ea 0x13fc069873300ea 0x18600280251922 0xfc0dc80470ff1) (w 0x1444680dd0532 0x11c402407981b6 0x37414c803f0372 0x1b9a023c0db1132)) (q (w 0xc9c01e40bb8e66 0x2ea01ec5510f56 0x2ee007828100c2 0x255c24080190e71) (w 0xe2400cc6e10e1e 0xf400e855f0176 0x11c03c80db0dc2 0x1cb400280251922))) (q (q (w 0x10a05dc00f0502 0x37401f804f205a 0x1e402380bb00ea 0x36c27f828100c2) (w 0x2b201fc00f0e5a 0x202021c0d30c2a 0x10c00740478c2a 0x1efa021c03f0502)) (q (w 0x2c740e381c50b56 0x1ce44828499122e 0xfa027c1070712 0x3f5401f40618cd6) (w 0x18402780050086 0xfc00280251922 0x13c30e8036809f 0xde01f84ff0086)))) (q (q (q (w 0x9443080e10225 0x3c1408037000a 0xdf45d18020801f 0x444408fc70fa6) (w 0x742b087f101a6 0x1cb444280db073a 0x1443c802b10fa 0x2e8c53a4011801e)) (q (w 0xdf40b183a1129e 0x1a843848c910dc2 0x742af86e1007a 0x21f4396888501b6) (w 0x3c00288790056 0x35e406c816c8043 0x22042eb80c305fe 0x1fc400880230042))) (q (q (w 0x2214370801d0ac2 0x1a8403880db0e5a 0xac43e800510f2 0x1cb443e4011801e) (w 0x31a00ec02b001e 0xdf40b183a11746 0x2214010c6e10d42 0x3c43c8011003a)) (q (w 0xac43e8cb7000a 0x34402c4011801e 0x14008818a803b 0x221a008c02b001e) (w 0x140078011004a 0x21c0e9800c801f 0xc9c06d8358801b 0x3a407680cb017a)))))))) (q (q (q (q (q (q (q (w 0xd2008c00f02c6 0x3b403980a7019e 0x83a011c00f01d2 0xae14c808303a6) (w 0x3a406d8005111a 0xde008800f017a 0x1cc079800d1131 0x3c05e80e901b6)) (q (w 0x254447400d8022 0x12c00686dd0d3e 0x4406d800f000a 0x8c1ed400d806e) (w 0xc9c36e80f101e6 0xdc008800f017a 0x3a4015400d801a 0x94139889a8057))) (q (q (w 0x8c01b8005144a 0x2244006888f002a 0x3c06d80bd0056 0xac04640158022) (w 0x3c05e80db000a 0x3600a800d0022 0xe446280118c2a 0x27200ac005001e)) (q (w 0x8e2ce8b41188e 0x11546d884a70cc5 0x236c31e879a8057 0x18ec2d185730056) (w 0xcac1188b830ffa 0x1f745b680c70c5e 0x9f4141802d0046 0x2b644dc8415064e)))) (q (q (q (w 0x36e45bb807106fa 0x58c00a87090072 0x11a011c00d001e 0x3c006803909fe) (w 0x4447640238046 0x8c396800f0072 0x2e8c02083a48023 0x343ef895b16da)) (q (w 0x4600a801102c6 0x3400780391ef9 0x284c0264015804a 0x8e00880050d3e) (w 0x22fa015c0210019 0x44015802d9426 0x1400a8023000a 0x18740188894800b))) (q (q (w 0x3400780390c2a 0x2b4c4394005800a 0x3e5698878801b 0x360be821f0019) (w 0x1bc05a80a30069 0x1ac03680348023 0x1b40738054802b 0x46405b402380de)) (q (w 0x3c4011803500d6 0x1b74037807301d2 0x9c30b88b28057 0x87c46c88c1119a) (w 0xaa01bc005001a 0x2234448888f0132 0xde002800d006e 0x27201cc511111d))))) (q (q (q (q (w 0x1afc5c188ff16b2 0x1fc01a403d847a 0x2d5c4b3403f815e 0x237c370832d078a) (w 0xf42d585a3007e 0xdf44dc8983047a 0x3a446c86bf026a 0x255201ec00501e2)) (q (w 0x49407e80bf03b6 0x58c074803d1dce 0x3410f8003000a 0x4b441a403d806e) (w 0x3a444884d5007e 0xb443f9404181e2 0xf444880990082 0xe4002800d006e))) (q (q (w 0x3c40798010801b 0x4606e80730dba 0x441ce8ad316f9 0xfc5324037801a) (w 0x24c07780a31c8a 0x37403986dd01e2 0xdc464800f00f6 0x292007c00d011e)) (q (w 0x12743e940379232 0x21dc5d6836b0112 0x1fc42ce80d1006e 0x315c00880dd15a6) (w 0x39c0a68034806f 0xe607880dd01d6 0x3c401c802f1069 0xdc06e8ad310f2)))) (q (q (q (w 0x37a007c00d001e 0x19c00e402f8196 0x1940fe401d80de 0x70c00e87fd094a) (w 0x37401d87390542 0x3c460801110fa 0x1404c800f801a 0x2d7c30d88b28023)) (q (w 0x24146f9858b11b6 0x1446c88c10712 0x2aa00ec00f0022 0x3a8c09480cb01fa) (w 0x1ff4459815b00ee 0x14c36e805f004e 0x2304037801d10fa 0x34384800f0022))) (q (q (w 0x460718834801f 0x11200ec0e51069 0x3c401c8063019e 0x7406e80d10022) (w 0x3c569872f09aa 0x184400c4011801a 0xe2448285a3078a 0xbc2b240198d7e)) (q (w 0x16ac2d1801911be 0x241467682a10cf2 0x1a840838389161e 0x3c00286bf11b2) (w 0x3e006801101ba 0x21f400cc6170061 0x3400888d9001e 0x1404c400f800a)))))) (q (q (q (q (q (w 0x3e002800f1e82 0x322c16740118a8a 0x1cbc46a401d8e12 0x7606487fb003a) (w 0x22fc34f84611069 0x2334008887b003a 0x34397800f001a 0xbb2007ce05001b)) (q (w 0xb4446401181aa 0x3402584ff0022 0x2262008c70917ae 0x9bc05c401d81aa) (w 0x35406040278b2a 0x9c006801109fe 0x38dc43c4027801a 0x230a016c40d0062))) (q (q (w 0xc430b80051c6e 0x3814002802d15d2 0x9e008800d004e 0xb600281bf11cd) (w 0x424530860f11b5 0x8c01a81d90b52 0x17c0398027001a 0x103429580971bae)) (q (w 0x21f406480310ffa 0x9c00684ff001e 0x255a008c0050022 0xdac07e88a91e2a) (w 0x76c36d8d4d05f6 0x12c001895501d2 0x1cc00680111182 0x14013800f10fa)))) (q (q (q (w 0x14473872d001b 0x224a008c83f001f 0x3400880278e66 0x36d40fd4011800a) (w 0x26dc47f827d0b16 0x14940b186bf06fa 0x21fc05080f1001a 0x84017c005119e)) (q (w 0x233c006809b1186 0x3c00883c7000a 0x3401380050bf2 0x2cec3ff4037800a) (w 0xe6002800d0162 0x33641d283a101ed 0x353445a80fd06d6 0x2840ed802f017e))) (q (q (w 0x238c35f80730dc2 0x1a744678ad1006e 0x4443f8163001e 0xe44618021000a) (w 0x9c002800f119e 0x3a008c005001a 0x34013801114be 0x184407d400f800a)) (q (w 0x1afc1be89b716ae 0x3352008c00f0dc2 0x14442800903b6 0x3c00686190e5a) (w 0x58c00840098502 0x16c02b40098012 0x2430886170c32 0x852008c00f001a))))) (q (q (q (q (w 0x4a41d2806504fa 0xdac17d80fd02c6 0x3a436d81db05ee 0x284c5d3402180e6) (w 0x3a406e80278022 0x343998026805f 0x16a408e8894804f 0x3401386110e66)) (q (w 0x2400780110d92 0x18640074009805e 0x20fc01640098012 0x1443f88e90026) (w 0xa04138400d8012 0xa04443400f8012 0x36308800c8023 0x9e01a808b14a1))) (q (q (w 0xe7401586110059 0xe64126402b801a 0xb636b80e900e6 0x6a013c015004d) (w 0x19c00a880703b2 0x1cc00080550196 0x2403784d501d2 0x1b5c0378026802b)) (q (w 0x3f451e80848037 0x6c0ec82fb05ee 0x5436b802d013e 0x1bc011802b0dee) (w 0x1cc2fc85d9073a 0x14006816301d2 0x340128952801b 0x3600280090bf2)))) (q (q (q (w 0xe3c075813f00f9 0x76417d82f700a2 0x1bc011809f0036 0xb436b80e900e6) (w 0x460048010802b 0x162c64281c90a09 0x9200dc10f0412 0x151c4944017802e)) (q (w 0x23c451382e70cf2 0x4a460d801f019a 0x43c00b816f02ba 0x2cc43e4023881a) (w 0x8c090840d0e4e 0x3c0098c9b001a 0x5c00840238022 0x105c1f94017801e))) (q (q (w 0xb9c33c892903d2 0x23c439d8a270f1e 0x4a460d801f019a 0x43c00b816f02ba) (w 0x3c0098c9b001a 0x140118ae90022 0x23bc00a8024801f 0x8400280090bb2)) (q (w 0x36007839d001a 0xa4403806f0015 0x226c44380490002 0x23d2000c009001a) (w 0x24006889b0e5e 0x4004888709da 0x240068c4c8003 0x6004800111c2))))))) (q (q (q (q (w 0x3444d801911d1 0x600280090002 0x34005c0b30039 0x302007c0090092) (w 0x9ac06a800f0166 0x3402480010026 0x2a4135400f8012 0x240008013001a)) (q (w 0x1c9c448400f801e 0x40078729001a 0x3426a8024801b 0x247a880018002) (w 0x38d4062400d800a 0x3e0b285971212 0x3c00d81530121 0x326c04c810f06e2))) (q (q (w 0x1400081350026 0x3c0598120801f 0x1400080130132 0xcc7598908801f) (w 0x1e5400087af0b2e 0x1ebc008c0cd08e2 0x20140b88b151f32 0x4e00280010132)) (q (w 0x329400280690001 0x3c04c80d50026 0x3e0028001001a 0x4007861910fd) (w 0x140008f41000a 0x7c5f68006801f 0x1ebc08485971b82 0x1b0c003c00102f6)))) (q (q (q (w 0x400281350132 0x408480988027 0x440924015800a 0x1ebc4028b15002a) (w 0x4c04c80d502f6 0x1a008c0050002 0x1b0c06a8aed00ba 0x4400280010132)) (q (w 0x26400780310016 0x3a003c0050002 0xe00080070006 0x12400187270019) (w 0x103443a40038012 0x135400280010006 0x4012800c8003 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h33 h44 h52 h53 h60 h64 h76 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3954,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1018,Z1808,Z2639⟩,⟨⟨Z179,Z4058,Z179,Z179⟩,Z1190,(R u37 Z1972 37),(R u121 Z2932 121)⟩,⟨(R u12 Z515 12),Z1421,Z2188,(R (R Z3182 u64 64) u190 190)⟩,⟨Z818,Z1566,Z2372,Z3602⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3995,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1053 21),Z1845,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z360,Z4084,Z360,Z360⟩,Z1235,Z2042,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u12 Z566 12),(R u85 Z1490 85),Z2250,(R u128 (R u120 Z3292 120) 128)⟩,⟨Z901,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2395 15),Z3670⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4017,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1080 21),(R u101 Z1889 101),Z2826⟩,⟨⟨(R u65 Z443 65),Z4115,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1310 u28 28) u154 154),(R u57 Z2076 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z718,Z1519,(R u101 Z2316 101),Z3323⟩,⟨Z934,Z1726,Z2439,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R u37 Z1913 37),(R u120 Z2901 120)⟩,⟨⟨Z477,Z4140,Z477,Z477⟩,(R (R Z1362 u28 28) u155 155),(R (R Z2143 u44 44) u170 170),(R u57 Z3106 57)⟩,⟨(R u15 (R u12 Z782 12) 15),Z1546,Z2348,Z3498⟩,⟨Z980,Z1761,(R u52 Z2557 52),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3981,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1026,Z1814,(R Z2643 u116 116)⟩,⟨⟨(R Z188 u76 76),Z4066,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1205 u56 56),(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R Z1443 u76 76) u124 124),(R (R Z2194 u44 44) u171 171),Z3211⟩,⟨(R u21 (R u1 Z836 1) 21),(R u15 Z1572 15),Z2379,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3999,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),Z1851,Z2770⟩,⟨⟨Z404,Z4094,Z404,Z404⟩,(R u57 Z1248 57),Z2048,(R u57 Z2953 57)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1501,(R (R Z2272 u76 76) u124 124),(R u128 (R u120 Z3299 120) 128)⟩,⟨Z921,(R u128 Z1641 128),(R u15 Z2401 15),Z3742⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4022,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u101 Z1894 101),(R u120 Z2839 120)⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,Z1322,(R u121 Z2096 121),(R u57 Z3011 57)⟩,⟨(R u15 Z727 15),Z1527,Z2329,Z3351⟩,⟨Z945,Z1732,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4042,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1156 85),(R u101 Z1934 101),(R u57 Z2918 57)⟩,⟨⟨Z491,Z4147,Z491,Z491⟩,(R (R Z1366 u28 28) u155 155),Z2156,(R u57 Z3118 57)⟩,⟨(R u15 Z786 15),Z1552,Z2356,Z3517⟩,⟨Z985,Z1770,Z2577,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1038 u116 116),Z1822,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z287,Z4070,Z287,Z287⟩,Z1219,Z2009,(R u121 Z2940 121)⟩,⟨(R u15 Z525 15),(R u21 Z1452 21),Z2206,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1584,(R u15 Z2386 15),Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4003,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1068 85),(R Z1865 u116 116),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z414 1),Z4104,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1268 121),(R u120 Z2054 120),(R u121 Z2977 121)⟩,⟨Z651,Z1511,(R u37 Z2278 37),(R u128 Z3306 128)⟩,⟨Z925,(R u128 Z1651 128),Z2414,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1108 85),(R u101 Z1901 101),Z2851⟩,⟨⟨(R u12 Z463 12),Z4126,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1334,(R u121 Z2109 121),(R u57 Z3015 57)⟩,⟨(R u15 Z743 15),Z1536,Z2335,Z3417⟩,⟨Z959,Z1752,Z2483,Z3901⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4049,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1167 85),(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨Z503,Z4159,Z503,Z503⟩,Z1386,Z2163,(R u121 Z3143 121)⟩,⟨(R u12 Z790 12),Z1557,Z2362,Z3524⟩,⟨Z992,Z1785,(R Z2590 u116 116),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1044 21),(R u52 Z1830 52),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨(R Z323 u5 5),Z4077,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1225,Z2022,(R u121 Z2944 121)⟩,⟨Z554,(R u85 Z1481 85),Z2219,(R u128 Z3247 128)⟩,⟨Z883,Z1597,Z2390,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4013,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,(R Z1869 u116 116),Z2798⟩,⟨⟨(R u65 Z434 65),Z4109,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1280 121),Z2064,(R u121 Z2981 121)⟩,⟨Z687,Z1515,(R Z2299 u173 173),Z3318⟩,⟨Z929,(R u101 (R u65 Z1703 65) 101),(R Z2432 u79 79),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4033,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1128,(R u37 Z1907 37),(R u120 Z2889 120)⟩,⟨⟨(R u12 Z472 12),Z4133,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1338,Z2137,(R u121 Z3039 121)⟩,⟨Z777,Z1540,Z2343,Z3488⟩,⟨Z970,Z1756,Z2537,Z3906⟩⟩,⟨⟨⟨Z164,Z4054,Z164,Z164⟩,(R u85 Z1171 85),(R u37 Z1961 37),(R u57 Z2928 57)⟩,⟨(R Z507 u76 76),Z1390,Z2167,Z3178⟩,⟨(R u12 Z795 12),(R u15 Z1561 15),Z2368,Z3547⟩,⟨(R u52 Z1005 52),Z1798,Z2594,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3956,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1020,Z1809,Z2640⟩,⟨⟨Z180,Z4060,Z180,Z180⟩,Z1193,(R u101 Z1986 101),(R u121 Z2933 121)⟩,⟨(R u12 Z516 12),Z1422,(R (R Z2191 u44 44) u171 171),(R (R Z3184 u64 64) u190 190)⟩,⟨Z819,(R u15 Z1569 15),Z2373,Z3603⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3996,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u21 (R Z1059 u5 5) 21) u53 53),Z1846,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z400,Z4086,Z400,Z400⟩,(R u57 Z1239 57),(R u120 Z2043 120),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u12 Z567 12),(R u85 Z1493 85),Z2251,(R u128 Z3293 128)⟩,⟨Z903,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2398 15),Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4018,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),(R u101 Z1890 101),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u65 Z446 65),Z4116,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1311 u28 28) u154 154),(R u57 Z2080 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z719,Z1521,(R u101 Z2317 101),Z3325⟩,⟨Z936,Z1727,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3824⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,(R u21 Z1140 21),(R u37 Z1915 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z478,Z4141,Z478,Z478⟩,(R (R Z1363 u28 28) u155 155),Z2144,(R u57 Z3111 57)⟩,⟨(R u15 (R u12 Z783 12) 15),Z1548,Z2351,Z3500⟩,⟨Z981,Z1762,Z2560,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1029,Z1817,(R Z2644 u116 116)⟩,⟨⟨(R Z189 u76 76),Z4067,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1213,(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨(R u12 Z520 12),(R (R Z1445 u76 76) u124 124),(R (R Z2195 u44 44) u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u15 Z1573 15),Z2382,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4000,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1064 85),Z1853,Z2771⟩,⟨⟨Z405,Z4100,Z405,Z405⟩,(R u57 Z1251 57),(R u120 Z2049 120),(R u57 Z2954 57)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1503,(R (R Z2274 u76 76) u124 124),(R u128 Z3300 128)⟩,⟨Z922,(R u128 Z1642 128),(R u15 Z2402 15),Z3746⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4023,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u101 Z1895 101),(R u120 Z2840 120)⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,Z1325,(R u121 Z2100 121),(R u57 Z3012 57)⟩,⟨(R u15 Z730 15),Z1529,Z2330,Z3352⟩,⟨Z953,(R Z1735 u33 33),(R u128 Z2475 128),Z3868⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4043,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1157 85),(R u101 Z1936 101),(R u57 Z2919 57)⟩,⟨⟨Z492,Z4149,Z492,Z492⟩,Z1372,Z2158,(R u121 Z3132 121)⟩,⟨(R u15 Z787 15),Z1553,Z2358,Z3519⟩,⟨Z988,Z1773,Z2586,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1039 u116 116),(R u52 Z1824 52),(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨Z288,Z4071,Z288,Z288⟩,Z1220,Z2011,(R u121 Z2941 121)⟩,⟨Z528,(R u21 Z1458 21),Z2214,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1586,Z2387,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4004,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1069 85),Z1866,(R u120 Z2792 120)⟩,⟨⟨(R u1 Z415 1),Z4105,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1271 121),Z2055,(R u121 Z2978 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1512,(R u37 Z2281 37),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z926,Z1653,Z2420,Z3769⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R u101 (R Z1904 u69 69) 101),Z2858⟩,⟨⟨Z469,Z4128,Z469,Z469⟩,Z1335,Z2112,(R u121 Z3036 121)⟩,⟨(R (R u15 Z745 15) u143 143),Z1537,Z2340,Z3418⟩,⟨Z967,Z1753,(R u57 Z2490 57),Z3902⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4050,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1168 85),Z1958,(R u57 Z2924 57)⟩,⟨⟨Z504,Z4161,Z504,Z504⟩,Z1387,Z2164,(R u121 Z3144 121)⟩,⟨Z792,Z1558,Z2365,Z3525⟩,⟨(R u52 Z993 52),(R Z1788 u33 33),(R Z2591 u116 116),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3992,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1045 21),(R u52 Z1834 52),(R u52 Z2663 52)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4078,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u120 Z1226 120),Z2026,(R u121 Z2945 121)⟩,⟨Z558,(R u85 Z1482 85),Z2220,Z3252⟩,⟨Z894,(R Z1603 u79 79),(R u15 Z2391 15),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4014,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),(R Z1870 u116 116),Z2806⟩,⟨⟨(R u65 Z437 65),Z4112,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R u57 Z2067 57),(R u121 Z2982 121)⟩,⟨Z690,Z1516,(R u101 Z2304 101),Z3319⟩,⟨Z930,(R u101 (R u65 Z1704 65) 101),(R Z2433 u79 79),Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4034,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u37 Z1908 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u12 Z473 12),Z4134,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1339,(R (R Z2138 u44 44) u170 170),(R u121 Z3040 121)⟩,⟨(R u15 (R u12 Z778 12) 15),Z1543,Z2344,Z3489⟩,⟨Z971,Z1757,Z2541,Z3908⟩⟩,⟨⟨⟨Z173,Z4055,Z173,Z173⟩,Z1180,(R u37 Z1962 37),(R (R u57 Z2929 57) u185 185)⟩,⟨(R Z509 u76 76),Z1391,Z2168,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u12 Z796 12),Z1562,Z2369,Z3560⟩,⟨(R u52 Z1008 52),Z1799,(R u52 Z2600 52),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3959,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,Z1811,(R Z2641 u116 116)⟩,⟨⟨Z183,Z4063,Z183,Z183⟩,Z1196,(R u101 Z1988 101),(R u121 Z2934 121)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1425,(R (R Z2192 u44 44) u171 171),(R u128 Z3199 128)⟩,⟨(R (R Z828 u76 76) u79 79),(R u15 Z1570 15),Z2374,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3997,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),Z1848,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z401,Z4088,Z401,Z401⟩,(R u57 Z1242 57),(R u120 Z2045 120),(R u57 Z2951 57)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1496,Z2254,(R u128 Z3294 128)⟩,⟨Z906,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2399,Z3694⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4019,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R u101 Z1891 101),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z447 65),Z4117,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1312 u28 28) u154 154),(R Z2086 u33 33),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z722,Z1524,(R u101 Z2320 101),Z3327⟩,⟨Z941,Z1729,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3825⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,(R u21 Z1142 21),(R u101 Z1932 101),(R u57 Z2915 57)⟩,⟨⟨Z479,Z4143,Z479,Z479⟩,(R (R Z1364 u28 28) u155 155),Z2147,(R u57 Z3112 57)⟩,⟨(R u15 (R u12 Z784 12) 15),Z1549,Z2353,Z3501⟩,⟨Z982,Z1763,(R Z2566 u178 178),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3983,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1036,Z1818,(R Z2645 u116 116)⟩,⟨⟨(R Z191 u76 76),Z4068,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u120 Z1215 120),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨(R u12 Z521 12),(R (R Z1446 u76 76) u124 124),Z2201,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1580,Z2383,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4001,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),Z1859,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,Z1256,(R u120 Z2051 120),(R u57 Z2955 57)⟩,⟨Z618,Z1504,(R (R Z2275 u76 76) u124 124),(R u128 (R u120 Z3304 120) 128)⟩,⟨Z923,(R u128 Z1647 128),Z2409,Z3747⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4024,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R u101 Z1896 101),(R u120 Z2841 120)⟩,⟨⟨(R u12 Z460 12),Z4124,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1328,(R u121 Z2102 121),(R u57 Z3013 57)⟩,⟨(R u15 Z731 15),Z1532,Z2332,Z3359⟩,⟨Z954,Z1749,(R u128 Z2477 128),Z3896⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4045,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1158 85),(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨⟨Z495,Z4152,Z495,Z495⟩,Z1375,Z2160,(R u121 Z3137 121)⟩,⟨(R u12 Z788 12),Z1554,Z2359,Z3521⟩,⟨Z989,Z1774,(R Z2588 u116 116),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3987,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1040 u116 116),Z1825,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R Z296 u69 69),Z4072,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1221 120),Z2016,(R u121 Z2942 121)⟩,⟨(R u15 Z531 15),(R u21 Z1461 21),Z2217,(R u128 Z3240 128)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1588,Z2388,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1073 85),(R Z1867 u116 116),Z2796⟩,⟨⟨(R u1 Z420 1),Z4106,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1274 121),(R u120 Z2056 120),(R u121 Z2979 121)⟩,⟨Z671,Z1513,(R u37 Z2284 37),(R u128 (R Z3313 u124 124) 128)⟩,⟨Z927,(R u101 (R u65 Z1692 65) 101),Z2425,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4029,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),Z1905,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u12 Z470 12),Z4131,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1336,Z2117,(R u121 Z3037 121)⟩,⟨(R (R u15 Z748 15) u143 143),Z1538,Z2341,Z3445⟩,⟨Z968,Z1754,(R (R Z2511 u33 33) u53 53),Z3903⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4052,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1169 85),(R u37 Z1959 37),(R u57 Z2925 57)⟩,⟨⟨Z505,Z4167,Z505,Z505⟩,Z1388,Z2165,(R u121 Z3150 121)⟩,⟨Z793,(R u15 Z1559 15),Z2366,Z3545⟩,⟨(R u52 Z996 52),Z1796,Z2592,Z3948⟩⟩⟩,⟨⟨⟨⟨Z35,Z3993,Z35,Z35⟩,(R u21 Z1046 21),(R u52 Z1837 52),(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4080,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1227 120),Z2029,(R u60 (R u57 Z2947 57) 60)⟩,⟨(R (R Z559 u76 76) u79 79),(R u85 Z1487 85),Z2221,Z3257⟩,⟨Z897,Z1606,(R u15 Z2392 15),Z3666⟩⟩,⟨⟨⟨Z87,Z4015,Z87,Z87⟩,(R u21 Z1078 21),(R u37 Z1875 37),Z2823⟩,⟨⟨(R u65 Z440 65),Z4113,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1296,(R u57 Z2070 57),Z2999⟩,⟨(R Z694 u142 142),Z1517,(R u101 Z2310 101),Z3321⟩,⟨Z931,Z1712,Z2435,Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4035,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1130 21),(R u37 Z1910 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u12 Z474 12),Z4136,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1340,(R (R Z2140 u44 44) u170 170),(R u121 Z3041 121)⟩,⟨(R u15 Z780 15),Z1544,Z2345,Z3491⟩,⟨Z972,Z1758,Z2548,Z3909⟩⟩,⟨⟨⟨Z174,Z4056,Z174,Z174⟩,Z1182,(R u37 Z1969 37),(R u121 Z2930 121)⟩,⟨Z512,Z1392,Z2169,(R (R Z3180 u64 64) u190 190)⟩,⟨Z797,(R u15 Z1563 15),Z2370,Z3598⟩,⟨Z1016,Z1800,(R u52 Z2604 52),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3960,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1023,Z1813,(R Z2642 u116 116)⟩,⟨⟨Z186,Z4064,Z186,Z186⟩,Z1199,(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1431,(R (R Z2193 u44 44) u171 171),Z3209⟩,⟨Z830,Z1571,Z2375,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3998,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),Z1849,Z2753⟩,⟨⟨Z403,Z4090,Z403,Z403⟩,(R u57 Z1245 57),(R u120 Z2047 120),(R u57 Z2952 57)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1500,Z2260,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z920,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2400 15),Z3701⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4021,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u101 Z1892 101),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z450 65),Z4119,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1314 u28 28) u154 154),(R u121 Z2093 121),(R u57 Z3010 57)⟩,⟨Z723,Z1525,Z2325,Z3328⟩,⟨Z944,Z1730,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4041,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1144 21),(R u101 Z1933 101),(R u57 Z2917 57)⟩,⟨⟨Z484,Z4146,Z484,Z484⟩,(R (R Z1365 u28 28) u155 155),Z2154,(R u57 Z3117 57)⟩,⟨(R u15 Z785 15),Z1550,Z2354,Z3505⟩,⟨Z983,Z1765,Z2574,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1037 u116 116),(R u52 Z1821 52),Z2646⟩,⟨⟨Z284,Z4069,Z284,Z284⟩,(R u120 Z1217 120),(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨(R u12 Z522 12),(R u21 Z1449 21),Z2205,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1583,Z2385,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),Z1862,(R u120 Z2790 120)⟩,⟨⟨(R u1 Z408 1),Z4103,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),(R u120 Z2053 120),(R u57 Z2956 57)⟩,⟨(R Z643 u5 5),Z1507,Z2276,(R u128 (R u120 Z3305 120) 128)⟩,⟨Z924,(R u128 Z1650 128),Z2413,Z3749⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4025,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),(R u101 Z1898 101),Z2850⟩,⟨⟨(R u12 Z462 12),Z4125,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1331,(R u121 Z2106 121),(R u57 Z3014 57)⟩,⟨(R u15 Z734 15),Z1533,Z2333,Z3384⟩,⟨Z956,Z1750,(R u128 Z2478 128),Z3899⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4048,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1166 85),(R u101 Z1938 101),(R u57 Z2922 57)⟩,⟨⟨Z502,Z4153,Z502,Z502⟩,Z1384,Z2161,(R u121 Z3138 121)⟩,⟨(R u12 Z789 12),(R u15 Z1556 15),Z2361,Z3522⟩,⟨Z990,Z1782,(R Z2589 u116 116),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1041 u116 116),(R u52 Z1828 52),(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨(R Z298 u69 69),Z4074,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1223 120),Z2020,(R u121 Z2943 121)⟩,⟨Z532,(R u85 Z1475 85),Z2218,(R u128 Z3246 128)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1592,(R u15 Z2389 15),Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1868 u116 116),Z2797⟩,⟨⟨(R u1 Z421 1),Z4107,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1277 121),(R u120 Z2057 120),(R u121 Z2980 121)⟩,⟨Z684,Z1514,(R u37 Z2287 37),Z3317⟩,⟨Z928,(R u101 (R u65 Z1698 65) 101),(R Z2431 u79 79),Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4032,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1112 85),(R u37 Z1906 37),(R u120 Z2888 120)⟩,⟨⟨(R u12 Z471 12),Z4132,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1337,Z2135,(R u121 Z3038 121)⟩,⟨(R (R u15 Z749 15) u143 143),Z1539,Z2342,Z3447⟩,⟨Z969,Z1755,(R u121 Z2516 121),Z3905⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4053,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1170 85),(R u37 Z1960 37),(R u57 Z2927 57)⟩,⟨(R Z506 u76 76),Z1389,Z2166,Z3158⟩,⟨(R u12 Z794 12),Z1560,Z2367,Z3546⟩,⟨(R u52 Z1002 52),Z1797,(R Z2593 u116 116),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3994,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),(R (R Z1840 u44 44) u164 164),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z359,Z4082,Z359,Z359⟩,(R u120 Z1228 120),(R Z2034 u56 56),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R (R Z560 u76 76) u79 79),(R u85 Z1488 85),Z2222,Z3263⟩,⟨Z898,Z1620,Z2394,Z3668⟩⟩,⟨⟨⟨Z88,Z4016,Z88,Z88⟩,(R u21 Z1079 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824⟩,⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1309 u28 28) u154 154),(R u57 Z2074 57),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z697 u142 142),Z1518,(R u101 Z2311 101),Z3322⟩,⟨Z932,Z1723,Z2437,Z3821⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4037,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),(R u37 Z1911 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u12 Z475 12),Z4139,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1341,(R (R Z2141 u44 44) u170 170),Z3105⟩,⟨(R u15 Z781 15),Z1545,Z2346,Z3495⟩,⟨Z979,Z1760,(R u52 Z2553 52),Z3910⟩⟩,⟨⟨⟨Z177,Z4057,Z177,Z177⟩,Z1187,(R u37 Z1970 37),(R u121 Z2931 121)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1393,Z2170,(R (R Z3181 u64 64) u190 190)⟩,⟨Z817,(R u15 Z1565 15),Z2371,Z3601⟩,⟨Z1017,Z1801,Z2613,Z3953⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
