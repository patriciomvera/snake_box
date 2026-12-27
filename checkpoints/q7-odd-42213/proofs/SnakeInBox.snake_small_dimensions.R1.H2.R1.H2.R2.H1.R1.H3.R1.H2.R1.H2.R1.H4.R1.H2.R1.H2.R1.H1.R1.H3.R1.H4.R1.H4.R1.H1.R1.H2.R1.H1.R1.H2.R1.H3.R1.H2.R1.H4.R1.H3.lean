import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885426211) (lf 57349) (lf 57349)) (lf 26391030841352) (lf 55531042086981) (lf 139104127393965)) (node (node (lf 86321394720901) (lf 139650862661696) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 14966989007) (lf 7852433461)) (node (lf 5838659591) (lf 105015642742935) (lf 4501428942933745877018) (lf 69826438225983)) (node (lf 319523) (lf 4362592311) (lf 59930162274341) (lf 3211591))) (node (node (node (lf 1409359877) (lf 16912449571) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 56630687883271) (lf 1076488969238724782)) (node (node (lf 7674638256168252850312) (lf 125358553464916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288670225) (lf 102157552558725185994768402) (lf 7986798647)) (node (lf 1319049) (lf 12685107355) (lf 6241820701) (lf 141304359002305)) (node (lf 88255274378863047984037892) (lf 140200686117047) (lf 61029808365639) (lf 3342691))) (node (node (node (lf 13221798021) (lf 139649252048936) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 139653278580836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 522468140014665748) (lf 16980598971)) (node (lf 51131384569877) (lf 68723839311917) (lf 995415378645057692) (lf 3277077)) (node (lf 30239724216359) (lf 35738154827808) (lf 9076870068535266394278) (lf 98965710602256))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 15906513101) (lf 2056403)) (node (lf 10537312389) (lf 103915996995749) (lf 14430134471) (lf 141304224768189)) (node (lf 2214830097) (lf 106115557138589) (lf 140202699579599) (lf 3326251)) (node (lf 127004935774343) (lf 1153027620096835744) (lf 1958123) (lf 105563585773596)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824393) (lf 125907840311429) (lf 8523735143)) (node (node (lf 918828891648401540) (lf 14362894422) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 16040714439) (lf 16443547861)) (node (lf 14429642899) (lf 1107986125593821334) (lf 14967070875) (lf 572024230268092478)) (node (lf 1368227) (lf 8523358271) (lf 522476937181429796) (lf 3195211))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 483363) (lf 127007486173319) (lf 7382859824)) (node (node (lf 3422724115) (lf 138552693194836) (lf 3422724115) (lf 3422724115)) (lf 97318524493969) (lf 14698602707) (lf 17114783927)) (node (lf 102814874558611) (lf 9224227824150620029082) (lf 68725718556749) (lf 3162371)) (node (lf 125905692598437) (lf 864796144299327662) (lf 531485236082262086) (lf 3211631))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 1925325) (lf 679987)) (node (node (lf 46732801122323) (lf 139653412798566) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 16443482325) (lf 2072701)) (node (lf 8117414157133615939724) (lf 68723570810909) (lf 8523604059) (lf 3260709)) (node (lf 56627600613383) (lf 106115691323553) (lf 9076870067985174806694) (lf 116557896908816))) (node (node (node (lf 1140924423) (lf 15772074038) (lf 1140924423) (lf 1140924423)) (lf 4228243495) (lf 15906611405) (lf 1728691)) (node (lf 14295408773) (lf 1098981675319574676) (lf 14430036119) (lf 141304224522429)) (node (lf 270353) (lf 139101174472861) (lf 770140) (lf 3178813)) (node (lf 127005875298439) (lf 680003) (lf 8389501029) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (lf 128104984289445) (lf 1630279) (lf 8523735087)) (node (node (lf 113811198713999) (lf 1925187) (lf 113811198713999) (lf 113811198713999)) (lf 3288719401) (lf 16040714383) (lf 1040503)) (node (lf 118209782145171) (lf 4228358203) (lf 1810525) (lf 140204578824383)) (node (lf 29140078370853) (lf 4228309039) (lf 130307497435301) (lf 3342667))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 1035941177349128326) (lf 1007733)) (node (node (lf 3025491222364862709779) (lf 14362173526) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751766673) (lf 1744981) (lf 2056315)) (node (lf 119857237680274) (lf 68723839311931) (lf 139103053766869) (lf 3252619)) (node (lf 99517413499013) (lf 1581121) (lf 131407277777123) (lf 3342703))) (node (node (node (lf 4765048839) (lf 126455917625396) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 1794243) (lf 2007267)) (node (node (lf 46732801122309) (lf 17047576702) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 52232641470487) (lf 68727329366077)) (node (lf 6375612443) (lf 95509714816837451367415836) (lf 778327) (lf 3227943)) (node (lf 88858040197222780681601030) (lf 141300197728433) (lf 15638249640) (lf 15771762704))) (node (node (node (lf 2751602697) (lf 13087801408) (lf 2751602697) (lf 2751602697)) (lf 7449600047) (lf 1695823) (lf 958565)) (node (lf 117110136348821) (lf 1499191) (lf 122609976533143) (lf 9445872513899808129212)) (node (lf 4362346513) (lf 139100905906333) (lf 1859683) (lf 3326269)) (node (lf 1384489) (lf 1728707) (lf 8389500973) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 1044931881915957412) (lf 6912925767) (lf 140203773452495)) (node (node (lf 6493974569610265067656) (lf 16913031292) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288703017) (lf 6107603027) (lf 8523800679)) (node (lf 1319063) (lf 4228341787) (lf 68725718605909) (lf 9445881521099733975230)) (node (lf 55528088969221) (lf 96114251527134608856891438) (lf 9003056068993060733092) (lf 3318163))) (node (node (node (lf 11074117765) (lf 126455112319016) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 4698177544) (lf 1007735)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 51132995510293) (lf 8523833435)) (node (lf 33537319477269) (lf 35738221977645) (lf 121510330736797) (lf 3211529)) (node (lf 6641602578041397330052) (lf 35738289143856) (lf 128108608413863) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 139650057355316) (lf 10134610055) (lf 10134610055)) (lf 15906218149) (lf 6241755205) (lf 2023651)) (node (lf 12147925139) (lf 522450545680990228) (lf 423386199232135190) (lf 563017031415988284)) (node (lf 4228128783) (lf 103916399665309) (lf 69825364451415) (lf 3195179)) (node (lf 96218610196615) (lf 1153027620231151792) (lf 909419) (lf 10940022812))) (node (node (node (lf 11342520455) (lf 126456722931776) (lf 11342520455) (lf 11342520455)) (lf 11879702671) (lf 7449862223) (lf 8389566549)) (node (lf 3691175955) (lf 531458844581576726) (lf 6376104027) (lf 69827243663455)) (node (lf 12953329809) (lf 35738356244535) (lf 8634112179769926238370) (lf 3178821)) (node (lf 26940786647049) (lf 6778626117) (lf 110016824868412175078228012) (lf 12080021539))))) (node (node (node (node (node (lf 155653) (lf 12886237248) (lf 155653) (lf 155653)) (lf 26391030824968) (lf 55531042021381) (lf 1067481769849749676)) (node (node (lf 95117487743109) (lf 14227767363) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 16040730831) (lf 16980549861)) (node (lf 5838921751) (lf 855784546461073558) (lf 14967087323) (lf 572024230805094494)) (node (lf 417827) (lf 69823350956087) (lf 522476937181675588) (lf 3227975))) (node (node (node (lf 2483101701) (lf 16912769148) (lf 2483101701) (lf 2483101701)) (lf 368675) (lf 98531217821735768159698950) (lf 1144045712696787118)) (node (node (lf 7674638256168252833928) (lf 126458065109076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4362477585) (lf 14430150867) (lf 7986667575)) (node (lf 87970997764232) (lf 16845873339) (lf 8389369933) (lf 17249059068)) (node (lf 88255274414894044026257412) (lf 140200686117039) (lf 61029808365607) (lf 3178861))) (node (node (node (lf 7231862348606289805445) (lf 100067638165556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 1695949) (lf 1007667)) (node (node (lf 1220629) (lf 15435915366) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 14295916693) (lf 17114816731)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 1135028616763637916) (lf 3178789)) (node (lf 56628003282983) (lf 106115691421873) (lf 8781695141208057757862) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 125356540198966) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 14027432077) (lf 2056371)) (node (lf 12147990677) (lf 103915996881045) (lf 14967038151) (lf 139105067180221)) (node (lf 4362346525) (lf 139101174472885) (lf 122610177982670) (lf 3178801)) (node (lf 100617059360903) (lf 1597507) (lf 1925347) (lf 13087506460)))) (node (node (node (node (lf 1106053) (lf 14227767331) (lf 1106053) (lf 1106053)) (lf 128104984289447) (lf 125908377182341) (lf 7449927759)) (node (node (lf 918828892453732493) (lf 15301640259) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 13893165199) (lf 16443547829)) (node (lf 12282159239) (lf 1107989974220062870) (lf 14698569883) (lf 572022031244836926)) (node (lf 1466531) (lf 4228341815) (lf 128108474425509) (lf 3244363))) (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 127008023044231) (lf 901168)) (node (node (lf 5570207763) (lf 139652204838996) (lf 5570207763) (lf 5570207763)) (lf 106114751783057) (lf 14430134419) (lf 16577781975)) (node (lf 120407060603027) (lf 1548349) (lf 68725718556701) (lf 3187075)) (node (lf 99517145063557) (lf 9371810785588751548590) (lf 531485236082262054) (lf 3244399))) (node (node (node (lf 4764803079) (lf 116560312827956) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 1695939) (lf 4501537042519412064306)) (node (node (lf 29139004465157) (lf 16912449643) (lf 29139004465157) (lf 29139004465157)) (lf 12550856883) (lf 9003002017000365523092) (lf 68727732019293)) (node (lf 8117414157133615890572) (lf 68723570745373) (lf 778331) (lf 3309861)) (node (lf 56628540203047) (lf 141300197744817) (lf 128108608659625) (lf 117657408552976))) (node (node (node (lf 2751537159) (lf 138550679928886) (lf 2751537159) (lf 2751537159)) (lf 3154436111) (lf 14832738445) (lf 9224480056518695862450)) (node (lf 14295670933) (lf 1098977826827436180) (lf 16577650839) (lf 9445872513900345131228)) (node (lf 532513) (lf 103915996946589) (lf 6308986912) (lf 3244349)) (node (lf 6715398561535624495238) (lf 811075) (lf 7315693645) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 15301640227) (lf 1204359) (lf 1204359)) (lf 128104447385737) (lf 5839118407) (lf 69826438291535)) (node (node (lf 113261375774854) (lf 1597547) (lf 113261375774854) (lf 113261375774854)) (lf 4362477615) (lf 14027440332) (lf 974951)) (node (lf 118209782145159) (lf 4094124083) (lf 6241869909) (lf 140203773386943)) (node (lf 55528357437477) (lf 69823216672815) (lf 9003074085041039229124) (lf 3162451))) (node (node (node (lf 11074084997) (lf 116559507521576) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 1035945575395639430) (lf 958563)) (node (node (lf 10134659219) (lf 15772336214) (lf 10134659219) (lf 10134659219)) (lf 106114751733905) (lf 51132995625029) (lf 8523849851)) (node (lf 119859250954395) (lf 33539064504349) (lf 121510733455517) (lf 3293443)) (node (lf 125906229502117) (lf 35738356260913) (lf 131407277777095) (lf 3252619))) (node (node (node (lf 10134560903) (lf 12080472116) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 1925339) (lf 2007251)) (node (node (lf 10182836931262867980292) (lf 139654889193596) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 33538661720085) (lf 47834326425623) (lf 68726792364093)) (node (lf 2214780943) (lf 106115557187765) (lf 8523604047) (lf 3309863)) (node (lf 88859811084653856798556166) (lf 141300197728417) (lf 15638233256) (lf 138548129792016))) (node (node (node (lf 9740061023700435124228) (lf 116561118134336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4058562945784431820814) (lf 6375989319) (lf 958549)) (node (lf 117110136283269) (lf 34638307581975) (lf 9076798001593970114710) (lf 9335178535360133824700)) (node (lf 10805813393) (lf 9298023808194401632412) (lf 6913040483) (lf 3277119)) (node (lf 26940786663461) (lf 1859779) (lf 7315497005) (lf 139648446742556)))) (node (node (node (node (lf 1597587) (lf 1925155) (lf 1597587) (lf 1597587)) (lf 1044928033423917192) (lf 5839052807) (lf 140203773452463)) (node (node (lf 7674566190327676371080) (lf 17046683715) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4362477613) (lf 5704933395) (lf 8523800663)) (node (lf 1237129) (lf 8254906427) (lf 68725718605853) (lf 9445881521099197104318)) (node (lf 55528894341157) (lf 106115691405495) (lf 9003074083391570215076) (lf 3162467))) (node (node (node (lf 13221601413) (lf 11275165736) (lf 13221601413) (lf 13221601413)) (lf 1532067) (lf 573448) (lf 974931)) (node (node (lf 14161207443) (lf 15301697636) (lf 14161207443) (lf 14161207443)) (lf 3691421747) (lf 522468140014780484) (lf 8523833403)) (node (lf 51129505521685) (lf 35738221977629) (lf 139103053717661) (lf 3326217)) (node (lf 8412490009117514285188) (lf 35738289143840) (lf 131407143526599) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 105565330604086) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 7315497029) (lf 2023635)) (node (lf 14295408787) (lf 522446697188851732) (lf 531476438915366934) (lf 563017030879117372)) (node (lf 6375858209) (lf 139100906021045) (lf 69825364418639) (lf 3244331)) (node (lf 127005338443943) (lf 1153027620231151776) (lf 876643) (lf 92369446043676))) (node (node (node (lf 9731907717) (lf 12885778496) (lf 9731907717) (lf 9731907717)) (lf 16040468655) (lf 7449731087) (lf 8389566517)) (node (lf 5838659603) (lf 531454995955236886) (lf 6241869907) (lf 69827243663423)) (node (lf 105563922071696) (lf 4362592315) (lf 1876069) (lf 3227973)) (node (lf 26391030841380) (lf 6778691653) (lf 139104127590605) (lf 12080930868))))) (node (node (node (node (node (lf 286725) (lf 1597475) (lf 286725) (lf 286725)) (lf 97318121824421) (lf 97926681115943859833552900) (lf 1135037413930401964)) (node (node (lf 95118293082253) (lf 14228676692) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 14027448463) (lf 16980549845)) (node (lf 47832446984199) (lf 1107989974220161190) (lf 14832853147) (lf 572024230805094462)) (node (lf 811043) (lf 4362592303) (lf 522476937181675556) (lf 3342663))) (node (node (node (lf 4630585349) (lf 17046683683) (lf 4630585349) (lf 4630585349)) (lf 483373) (lf 127008023109831) (lf 7449976881)) (node (node (lf 1204243) (lf 14227955796) (lf 1204243) (lf 1204243)) (lf 91880723694654925561987088) (lf 14698586323) (lf 17114783975)) (node (lf 1269787) (lf 12819325083) (lf 6241755165) (lf 17249059008)) (node (lf 99517413531813) (lf 140200551866551) (lf 56631493189671) (lf 3309933))) (node (node (node (lf 1105927) (lf 105565196386356) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 1679555) (lf 811091)) (node (node (lf 29139004465171) (lf 15772467302) (lf 29139004465171) (lf 29139004465171)) (lf 12282405043) (lf 117112149942421) (lf 17114816699)) (node (lf 8117288054694580748428) (lf 33538661785629) (lf 1826911) (lf 3195173)) (node (lf 30239321546759) (lf 106115691421857) (lf 9076843046387410583718) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 126456051843126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228259887) (lf 15906480325) (lf 1859795)) (node (lf 14295474325) (lf 846776247694688404) (lf 14967038103) (lf 141304224719037)) (node (lf 270365) (lf 106115557073053) (lf 139652943790286) (lf 3211569)) (node (lf 127005875364007) (lf 565315) (lf 2056427) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 14228414548) (lf 1204357) (lf 1204357)) (lf 128104447402121) (lf 954875284410613892) (lf 7449927727)) (node (node (lf 918828892453707908) (lf 15302418532) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622121) (lf 16040845519) (lf 16443416757)) (node (lf 14429642887) (lf 9076653868811560468630) (lf 16846119067) (lf 141304358887615)) (node (lf 1859747) (lf 69823216705591) (lf 130307766132901) (lf 3260747))) (node (node (node (lf 2508919334607006007301) (lf 105564391079976) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1433773) (lf 1035945575865442498) (lf 884784)) (node (node (lf 3422740499) (lf 125358687682646) (lf 3422740499) (lf 3422740499)) (lf 106114751766697) (lf 14698569875) (lf 16577781943)) (node (lf 120409073885339) (lf 35738222026805) (lf 68725718491165) (lf 3195139)) (node (lf 125906229469349) (lf 1144019871287689390) (lf 531481387455791142) (lf 3285391))) (node (node (node (lf 2617434119) (lf 117659824472116) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 1794255) (lf 2023669)) (node (node (lf 46731190509573) (lf 16913358972) (lf 46731190509573) (lf 46731190509573)) (lf 12282388627) (lf 1761367) (lf 68727732019261)) (node (lf 2214813719) (lf 95507501207548606221221916) (lf 6376054863) (lf 3326245)) (node (lf 56628003266567) (lf 141300197744801) (lf 15638249700) (lf 125353990062096))) (node (node (node (lf 1140924421) (lf 139650191573046) (lf 1140924421) (lf 1140924421)) (lf 7449468967) (lf 15906480269) (lf 2007157)) (node (lf 99516339626117) (lf 9002857884217955877012) (lf 122609976631447) (lf 9445872513900345131196)) (node (lf 2214830097) (lf 139100905971885) (lf 770080) (lf 3277117)) (node (lf 8486285992611741450374) (lf 1614019) (lf 7315693613) (lf 10469859356)))) (node (node (node (node (lf 1335431) (lf 15302156388) (lf 1335431) (lf 1335431)) (lf 128104984289417) (lf 6912860231) (lf 69826438291503)) (node (node (lf 26940249612297) (lf 1925315) (lf 26940249612297) (lf 26940249612297)) (lf 3288719377) (lf 1728595) (lf 974935)) (node (lf 963870385950048390) (lf 8254890043) (lf 8389369947) (lf 9445881521099734106334)) (node (lf 29139809902597) (lf 8523341879) (lf 9003074085041039229092) (lf 3277139))) (node (node (node (lf 13221568645) (lf 117659019165736) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 4765294601) (lf 958547)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (lf 864788446912544936) (lf 51132995624981) (lf 8389615707)) (node (lf 119859250946194) (lf 68723570860085) (lf 139103053766813) (lf 3326211)) (node (lf 125905692565637) (lf 35738356260897) (lf 131407277777063) (lf 3187075))) (node (node (node (lf 11208302727) (lf 15772057652) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 1053962173398220994) (lf 2007219)) (node (lf 10182981046450943836164) (lf 270245118056103956) (lf 52232641372183) (lf 563017031416119388)) (node (lf 4228128791) (lf 106115557187741) (lf 778319) (lf 3326247)) (node (lf 88859811120685952352403462) (lf 141300197630113) (lf 1925227) (lf 139647641436176))) (node (node (node (lf 9731907719) (lf 117660629778496) (lf 9731907719) (lf 9731907719)) (lf 11879702695) (lf 7449731143) (lf 958517)) (node (lf 7822230220957683957892) (lf 279253416822489110) (lf 1761493) (lf 9445872510601273245884)) (node (lf 12953329821) (lf 9298010295745849426076) (lf 106993846205060452603936802) (lf 3326271)) (node (lf 22542605918217) (lf 1613893) (lf 68726792429645) (lf 11274616867)))) (node (node (node (node (lf 873787397950718084) (lf 1335403) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957384) (lf 6912794631) (lf 131407143362735)) (node (node (lf 7674638247921714299016) (lf 17047249022) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416572945) (lf 6107619411) (lf 8523800631)) (node (lf 1319061) (lf 4501284810151336230938) (lf 6241820749) (lf 9445881518900173848766)) (node (lf 55528894275589) (lf 140200686117051) (lf 9003074085041038983332) (lf 3228003))) (node (node (node (lf 11074183301) (lf 15771959336) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 557064) (lf 974899)) (node (node (lf 12013756563) (lf 15772450916) (lf 12013756563) (lf 12013756563)) (lf 3959857203) (lf 522468140014780436) (lf 17114833147)) (node (lf 51129505521677) (lf 68723839311925) (lf 139103053652125) (lf 3178773)) (node (lf 8412526040113556504708) (lf 292768064666468384) (lf 131407143297191) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 7315628109) (lf 2023603)) (node (lf 99516339626131) (lf 4279914870218672078868) (lf 531472590289027094) (lf 563013732344234044)) (node (lf 6375858199) (lf 139100906021021) (lf 8523604055) (lf 3260715)) (node (lf 100616656707719) (lf 9445602264933595480224) (lf 1007723) (lf 98966515908636))) (node (node (node (lf 11342520453) (lf 15772155968) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 495447641359433742) (lf 7852564565)) (node (lf 47832446984211) (lf 531458844581478422) (lf 8255152219) (lf 69827243532351)) (node (lf 1335331) (lf 69823350956091) (lf 59930162520133) (lf 3260741)) (node (lf 216195324652584968) (lf 5704818693) (lf 139104127590573) (lf 12214255651))))) (node (node (node (node (node (lf 286739) (lf 1335363) (lf 286739) (lf 286739)) (lf 128104447402149) (lf 125908377247941) (lf 1957999)) (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 14966972615) (lf 16980549813)) (node (lf 12282159251) (lf 1107989974220161174) (lf 14967070931) (lf 572024230804963390)) (node (lf 1351843) (lf 69823350956079) (lf 522473088689405988) (lf 3162443))) (node (node (node (lf 2483200005) (lf 17046986878) (lf 2483200005) (lf 2483200005)) (lf 483375) (lf 118211393151111) (lf 901228)) (node (node (lf 1543675923) (lf 15772319828) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 14295916691) (lf 17114783959)) (node (lf 3959660571) (lf 16845889723) (lf 8389369885) (lf 17249042624)) (node (lf 95119098552453) (lf 140200551833775) (lf 61029808136231) (lf 3342701))) (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 1794253) (lf 811059)) (node (node (lf 46731190509587) (lf 138553901154406) (lf 46731190509587) (lf 46731190509587)) (lf 12550840499) (lf 14832804037) (lf 16846119099)) (node (lf 8117414157133615939732) (lf 68723570810925) (lf 6376087639) (lf 3227941)) (node (lf 56628540153895) (lf 141300197744829) (lf 9076870068535266164902) (lf 13087408144))) (node (node (node (lf 1122313) (lf 12214689846) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 13758931085) (lf 1859763)) (node (lf 12147925125) (lf 1098981675319574692) (lf 16577650887) (lf 141304224653501)) (node (lf 4362346513) (lf 139101174472877) (lf 6376103969) (lf 3309873)) (node (lf 127005338427527) (lf 581699) (lf 1941613) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 14362001443) (lf 1335429) (lf 1335429)) (lf 97318121808009) (lf 1026932878448541828) (lf 8523735119)) (node (node (lf 96216999387271) (lf 15436636262) (lf 96216999387271) (lf 96216999387271)) (lf 26941189333009) (lf 14966972559) (lf 2023543)) (node (lf 14429905047) (lf 1531963) (lf 9224371956933029675162) (lf 141304358756543)) (node (lf 1351717) (lf 8523341883) (lf 128108474179749) (lf 3293515))) (node (node (node (lf 9463472261) (lf 11274838056) (lf 9463472261) (lf 9463472261)) (lf 1417379) (lf 963883583311200390) (lf 974965)) (node (node (lf 5570224147) (lf 126458199326806) (lf 5570224147) (lf 5570224147)) (lf 97318390276241) (lf 8043744303020015894674) (lf 16577650871)) (node (lf 102265051635858) (lf 35738222026781) (lf 105181121517887267174711324) (lf 3227907)) (node (lf 125905424130181) (lf 1144019321196298414) (lf 531485236082032678) (lf 3309935))) (node (node (node (lf 4764917767) (lf 125356405981236) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 1925327) (lf 2056437)) (node (node (lf 46732801187861) (lf 17046683755) (lf 46732801187861) (lf 46732801187861)) (lf 12550824083) (lf 52232641470535) (lf 68727731888189)) (node (lf 4228128795) (lf 95509714830349899919622172) (lf 8523604055) (lf 3211559)) (node (lf 56628540137479) (lf 106115557105825) (lf 128108541542568) (lf 126453501706256))) (node (node (node (lf 2751537157) (lf 12885450816) (lf 2751537157) (lf 2751537157)) (lf 4228243471) (lf 8707854109071898083468) (lf 1024117)) (node (lf 117108525670533) (lf 1098981675319459988) (lf 118211661586583) (lf 9445872513900345000124)) (node (lf 4362346525) (lf 139100905971869) (lf 753696) (lf 3309885)) (node (lf 8486322024707295297670) (lf 1630403) (lf 8389501005) (lf 15771861020)))) (node (node (node (node (lf 1597575) (lf 15435874339) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 5302181895) (lf 110621361574202983892762670)) (node (node (lf 97316510998665) (lf 16912449603) (lf 97316510998665) (lf 97316510998665)) (lf 35737416605737) (lf 5839167571) (lf 974903)) (node (lf 1237141) (lf 4228341811) (lf 6241869853) (lf 9445881521099734106302)) (node (lf 55528894308389) (lf 8523341871) (lf 8707908163813707907236) (lf 3277149))) (node (node (node (lf 10000375941) (lf 125355600674856) (lf 10000375941) (lf 10000375941)) (lf 1532079) (lf 573508) (lf 958515)) (node (node (lf 14161191059) (lf 139652339056726) (lf 14161191059) (lf 14161191059)) (lf 797232803100295312) (lf 46734814781461) (lf 8389615675)) (node (lf 1286173) (lf 68723570860061) (lf 139103053717709) (lf 3350935)) (node (lf 125906229436549) (lf 35738221944865) (lf 135805324288167) (lf 3219847))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 1679437) (lf 2056439)) (node (lf 10537312403) (lf 522450545680990244) (lf 531476438915366982) (lf 563017031416119356)) (node (lf 6375612439) (lf 139101174472891) (lf 1040479) (lf 3162411)) (node (lf 100617059377319) (lf 869299194305052832) (lf 893035) (lf 10469269532))) (node (node (node (lf 92918464454791) (lf 125357211287616) (lf 92918464454791) (lf 92918464454791)) (lf 12819243183) (lf 5302181903) (lf 8389566565)) (node (lf 1237015) (lf 531458844581576742) (lf 1753300) (lf 2089087)) (node (lf 106113677893777) (lf 1564735) (lf 15504023779) (lf 3350935)) (node (lf 26940786663433) (lf 5704884293) (lf 68726792429613) (lf 11275624488)))) (node (node (node (node (lf 1089541) (lf 1925283) (lf 1089541) (lf 1089541)) (lf 1044931881915941000) (lf 56630687948871) (lf 140203773255855)) (node (node (lf 7674638256168252850316) (lf 117661971955796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4362477609) (lf 5839151123) (lf 7986798679)) (node (lf 1220745) (lf 12819341499) (lf 8389369941) (lf 9408965512754617893054)) (node (lf 88253503491431971867082756) (lf 106115691372719) (lf 1892455) (lf 3309923))) (node (node (node (lf 13221666949) (lf 138549740404776) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430754) (lf 876635) (lf 1007715)) (node (node (lf 14161240211) (lf 138553766936676) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 522464291522641940) (lf 16980599003)) (node (lf 51131384602653) (lf 35738221912093) (lf 1135028616763703500) (lf 3227925)) (node (lf 1368103) (lf 35738289045536) (lf 9076870068535266394310) (lf 92368640737296))) (node (node (node (lf 11208417415) (lf 116560447045686) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 14027432133) (lf 2056419)) (node (lf 117110136283283) (lf 522450545680875540) (lf 531476438915268630) (lf 141304224768221)) (node (lf 1318945) (lf 106115557138605) (lf 140202699612375) (lf 3309867)) (node (lf 127005875314855) (lf 1153027620231053472) (lf 1941739) (lf 100066027552796))) (node (node (node (lf 11342585993) (lf 138551351017536) (lf 11342585993) (lf 11342585993)) (lf 11745419407) (lf 14027448519) (lf 7852564533)) (node (lf 3691175943) (lf 100617327796375) (lf 6376087635) (lf 69826975227999)) (node (lf 303139) (lf 35738356211759) (lf 59930162520101) (lf 3293509)) (node (lf 22542538801160) (lf 6778560517) (lf 130307497500845) (lf 12215148598))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23560b183810775 0xc2a46bc41909ad 0x158a181c3030cba 0x19a4283830d09da) (w 0xb9432a82ee8617 0x3b40d8836b05cb 0x141e162830689db 0x236607681ab05c9)) (q (w 0xe5446dc6b30e0d 0x125c26d48dd8d3a 0x95412b814291bf 0x1b5432084ba91c3) (w 0xe741d1823e91c7 0x18ec320870691cb 0x137c31d84d891cf 0x137e233808889b3))) (q (q (w 0x1bc637a864f0de1 0xba237ac55109b1 0x191c17d48e986c2 0x106426c48eb8b5a) (w 0x23be2ab88dc91db 0x165e2cb86510b39 0x8ac1c981c105ed 0x1cc43a1875b0342)) (q (w 0x24394872f0e56 0x8241eb459d8d3a 0x197433385c08413 0x23ce304870491e3) (w 0x1c5438d86a90751 0x52c190813491eb 0x190c17c4145828a 0x136a47bc7070643)))) (q (q (q (w 0xbe247cc63d0c92 0x23f608188fb8576 0x23fe34286bd0dd5 0xb3e16782cd0755) (w 0x1b621d5c4970979 0x40c26e49018d66 0x241624b86a31207 0x241e35e87210ddd)) (q (w 0x241a484c7b70f11 0x161a485c3630d0e 0x1acc381490d8c8a 0x244615d82da921f) (w 0x135c489c6410e05 0x245e33984c0922b 0x8fa48cc6bd0dd9 0x61c0d281ad117a))) (q (q (w 0x24761c187069237 0x8fa48fc6910e09 0x3ac3f24921834a 0x197417449238fba) (w 0x249e156823e924b 0x84488c6751221 0x9ac17b49298046 0xddc1df426b84de)) (q (w 0x24ae2f386f284df 0x18dc16a492d8a22 0x6fc17b42d585be 0x216407588aa85bf) (w 0x24c63488706925f 0x1e3a499c6b10e0d 0x8ac220875f0f32 0x24de0ee8308926b))))) (q (q (q (q (w 0x37c49cc2c905d1 0x11dc23d89149277 0x11ee0d282e488ef 0x24f634383630ddd) (w 0x1d8611587370ec1 0x48a49fc6a9060d 0x23941ec494181ae 0xc1a4a1c363034a)) (q (w 0x191c2c34945859a 0xdbc34386ee928f 0x252e360823e9293 0x248c07180e51095) (w 0x2536127823e9247 0x171a4a7c383077d 0xba24a8c1df0d5a 0x3c4342895386de))) (q (q (w 0x255e1d2823e92ab 0x1bc24acc5730b0d 0x1ae4383495b8bce 0x196c334830892bb) (w 0x2586354830892bf 0x8aa4b1c649097d 0x1824385475f8ebe 0x259e32a86ea92cb)) (q (w 0x4ae256812b0a1d 0x25a62b986090b51 0x25ae15681a5043d 0xc224b6c8e709b5) (w 0x62c3ff896f8d5e 0x1a1c4a949718312 0x41c00e4953858a 0x25ce44e886d0216)))) (q (q (q (w 0x25d60ba836907c1 0x25de29383490db1 0x1b624bcc5e90db9 0x1b7c335497b8a4e) (w 0x25f61c083b88dbf 0xf5a4bfc38305ed 0x25fa4c0c27d04ea 0x1b1c335497f8d3a)) (q (w 0x19ec1a482d68d8f 0x261632482d89307 0x242622089090f51 0x10da4c3c18f03f5) (w 0xe241df498987ea 0x1af438a498b82d6 0x263e3d9872e931b 0x18124c8c0090eb6))) (q (q (w 0x264e2c9859904b2 0x26561ad836d047d 0x1104004898f0f15 0x248649082ea931f) (w 0x1e2a4cbc2bb05ad 0x18fc2c249998f66 0x26762a784d69337 0xcac1de499f8d36)) (q (w 0x268e2fd85949343 0x1a744d2c2bb05ed 0xd741b8823e934f 0x26ae2ab856c9353) (w 0x30239ac7370e69 0x19142c147378592 0x19aa4d7c4bb135b 0xfd42c949b18596)))))) (q (q (q (q (q (w 0x37606e89389367 0x7ea499c3771265 0xb2c11f4939832e 0x26de35986d4936b) (w 0x19aa4d3c383134d 0x33c25e49b98d7e 0xb6a4ddc6810a42 0x65c2c349bd831e)) (q (w 0x27061cd83da937f 0x218a4e1c3fb10ed 0x1a8c47e49c58bd2 0x271e14f83be91fb) (w 0x1b5a4e4c6c5047d 0x189436b49cb8be2 0x273e1fd84ba939b 0x1cbe398872f0011))) (q (q (w 0x12f2398c6790db1 0x1b1a4e8c2db0c92 0xfec42749d38952 0x275e19e873093ab) (w 0xefa4ecc3fb10c5 0x26d418349db8516 0xb9a4eec18903ca 0x76c11f49df858a)) (q (w 0x26464c8822a93c3 0xb624f1c1b313bd 0x19e44eb833d0c86 0x1d6e3ad822a93af) (w 0x1c7a4f2c64705ed 0x190436a49e786ee 0x1e2c22049e9897a 0x27ae1a9823e8f17)))) (q (q (q (w 0x27b61b58359047d 0x179433183231241 0x27be32086d89243 0xfec21b49f18976) (w 0x1a044b182da93e7 0x27de12a82e893eb 0x52a4fcc5210fb9 0x17f42ca49fb8102)) (q (w 0x27fe321870693fb 0x22500c51d0975 0x12f2394c72b0e52 0x280e3f8872b8a42) (w 0x15aa502c32b07ad 0x3dc26c4a078a42 0x27262f289c89413 0xbd2505c6bd0e2d))) (q (q (w 0x1f7a17ac2fd0c7a 0xaec17d42fd8a42 0x137432482fa941b 0x28462058598941f) (w 0x284e33b85e90da9 0x27a50ac19703fd 0x190c36c4a17810a 0xae41834a1985b2)) (q (w 0x20d42a788409437 0x129c166866a943b 0x2840438492943f 0x1f6a510c1730132) (w 0x1ec04d4a238a42 0x4a609483ac944b 0x2472513c0f70245 0x118c249491d8d3a))))) (q (q (q (q (w 0xb62514c0a10132 0x28ae33d8349019e 0x2692516c0670875 0x5942b54a2f8702) (w 0x17c41a386d69463 0x28d603381229467 0x2045124a3781ee 0x7ac1d2871e944b)) (q (w 0x28e60c482370d8a 0x27aa51dc3490fc1 0x184438149eb86be 0x16642328594947b) (w 0x15741c48706947f 0x290e32385849483 0x9fc0494a4585b6 0x291e32285a884ff))) (q (q (w 0xaac4f54a4989ba 0x2392525c3df07b6 0xd8c37683db0bfa 0x93c1734a4d8d7a) (w 0x293e12986ed0cc6 0x12f2528c6090e05 0x2140a54a538a56 0x295e30d823e94ab)) (q (w 0xf6c13d8251056d 0x23344f54a5987be 0xd9411f4a5b86c6 0xfd42cd4a5d86aa) (w 0x29862b985aa94bf 0x298e359852b0db1 0x6ec1734a658cf2 0xc22533c231058e)))) (q (q (q (w 0xb92534c06100c6 0x12243114a6b831e 0x184c30a893494db 0x29c632285ac94df) (w 0x16aa539c5770b81 0x157446e4a758c12 0xf841cf8a5c94ef 0x43c4b84a7987be)) (q (w 0x9d408581ec92e3 0x29ee18283070312 0x172253ec5e90dad 0x2a063038a7f8822) (w 0xb92541c5e90b11 0x1842e44a8581c6 0x2a26038843c950f 0xc12545c27507bd))) (q (q (w 0x10642d64a8d83ca 0x2402548c573151f 0x29c426e4a938cde 0x2a5e3038702952b) (w 0x16b254cc5111525 0xe6c11f4a9b8822 0x2a7e34888da953b 0xe841824aa18aba)) (q (w 0xfd42c34aa38d52 0xc401982e4954b 0x29c653884d6954f 0x19bc25e4aa98832) (w 0x22a2555c52b092e 0x7aa556c66f0ce6 0x2abe13e830100be 0x2592558c6091145))))))) (q (q (q (q (q (q (w 0x106426e49658d22 0x253613b894c9567 0x253255ac0570b89 0xf8417482ef058e) (w 0x294e3398a5285df 0x243a46fc69511bd 0x17242e84ab78c12 0x4be097850e9573)) (q (w 0x1c5a287c55d11bd 0x2aee35285c90cbe 0x2af6328866705cd 0x2afe328866705d5) (w 0x1c5a560c6ab0b91 0x1cd40044ac384f6 0xcac1bb83da8e6b 0xe7c5458304958b))) (q (q (w 0x43c28788b29517 0x7a41844ac781ee 0x2b2e15087d49593 0xeb2566c69b1481) (w 0xe9c4ab4acf863e 0x1a2c0db82ea92af 0x2b4e140830495a3 0x1aa435e83a70e2e)) (q (w 0x141c13e830895ab 0x1ab45464ad7858a 0x2b663568506951b 0x2b6e2838ad7159d) (w 0x4524fbc9f705d5 0xc0a56ec00d0016 0x18a256fc1bf06ee 0xcac5354ae18c12)))) (q (q (q (w 0x2b8e303871e94d7 0xd0c4804ae586ee 0x2b9e13a83029203 0x16b2574c9570a0d) (w 0x6cc1734aeb8ae6 0x179c35886f295db 0x1a6c3598a4095df 0xb1456d82e89483)) (q (w 0x2ba63548ae895b7 0x141a548c69f1521 0x2652578c3a10d52 0x1f4a56ac2c515aa) (w 0xa843e44af38542 0x15402d809895eb 0x2be615087cc95ef 0x25c257dc05f0609))) (q (q (w 0xd5c11f497185e2 0x9ec5054afd86ce 0x198c38b4aff95fa 0xe7c57383de9603) (w 0x2c0e30385c895cf 0x1f7a582c2a10f89 0x1faa583c86b0686 0x1c62584c8c70686)) (q (w 0x190c35882f906ee 0x11044cc877a9617 0x2c3632f859a9333 0xbbc33185df0dd9) (w 0xbbe1b183db05d2 0x1c6e38d86570e39 0x6ea38ec3fb117d 0x137a587c03904ae))))) (q (q (q (q (w 0x16c13f44df8076 0x9fe0c48aae80b7 0x1882557c187161d 0xfbc21646218bc2) (w 0x10c61f78430885b 0x10ba2bcc3f30af1 0xfc4257442f87de 0x10361f6840c895f)) (q (w 0x7aa207c3ed081d 0x6240f741eb8312 0x7b60c481ec83df 0x188a219c3ef0865) (w 0x177c30146238bc2 0x18162ef86048c07 0x6e20ddc1870375 0x61c0de41b9830e))) (q (q (w 0x25360c3894c837b 0x23a2536c5e114d9 0x175c2fc48e981c6 0x7460c081d08bf3) (w 0x74a0eac18103a9 0xfa425041d38302 0x10161f284048943 0x67a211c3e70845)) (q (w 0x176430b419f82fe 0x15d62ed85748c2f 0x68a0d0c17f0341 0x209c4b941a382fe) (w 0x268e34189a292e7 0x28924fec68313f9 0x1a245084a2582e6 0x2c3e34f88d69423)))) (q (q (q (w 0x26fa479c69911e5 0xdb452749bf8cfe 0xc2e32d830a949f 0x24824eec6ad13b9) (w 0x8ec53349218c9e 0x11de2ad847694cf 0x28c2588c69d0e0d 0xf4457f4b138a4e)) (q (w 0x29be2ec8a6e95ff 0x250a585c6391615 0x1a0c5264943830e 0x2ace34f8ab2949b) (w 0x222cec17f0b39 0x1cb400447338e66 0x1cb63ab822a8013 0x8aa3abc7590455))) (q (q (w 0x1e1c220422b8eba 0x1d763c484408eb3 0x11023c3c78d0881 0x1e4422047898f1e) (w 0x1e363ca84a08883 0x15d2250c7930941 0x1e842ba478f8f3a 0x1e4e3cf85748f23)) (q (w 0x1cb22bac79b0ae9 0x1ed43ac472d8f6a 0x12863da84a08eb3 0x1d122bac7b50ae9) (w 0x1edc00447458f6e 0x1d5e3db87568013 0x1cfa3aec7b70eb9 0x1ecc3a3473f8f66)))))) (q (q (q (q (q (w 0x1d463d987508e8f 0x1e0a3bdc7b30ef5 0x1ecc3c747838f66 0x1d263d687488f1f) (w 0x8aa3bec7ad0ef9 0x1eb43c3422b8f5a 0x1dfe3cc877e8f0f 0x1e22399c7990e65)) (q (w 0x1ddc3ba47898f32 0x1d363bb874c8eeb 0x1cea3aac7770ea9 0x1ddc3b8473b8eee) (w 0x1dde44a801c8ee3 0x72225c44b0039 0xfb400e43f187e2 0x1e56402801c87db))) (q (q (w 0x723ccc8930039 0xfbc00e43e387c6 0xfce1f9801c87df 0x72222c4450039) (w 0x20c400e445188a2 0x1e76446801c8f37 0x723cfc8850039 0x226400e47a190e2)) (q (w 0x1ece44e801c8f5b 0x723dac8890039 0x223c00e47b790ba 0x20c6424801c900b) (w 0x723e3c7c70039 0x6c22a401d8fc6 0x1f8e40484548037 0x1152008c01108a9)))) (q (q (q (w 0x207c3f14017802e 0x1dde40f877688ab 0x1e522bcc18d0af1 0x20743cc479582fa) (w 0xf8e40383e28f33 0x1e421f9c18d07e5 0x6143c94791830a 0x15d60c285748f27)) (q (w 0x1e6a3c7c1850f1d 0x20543ce479b8fee 0x1e7e406879e8f3b 0x1eb23d0c8030f41) (w 0x209c3d947ad9046 0x1ed640887b48f67 0x20123dbc7ff0f6d 0x1fec41847e39032))) (q (q (w 0x1ef63de87c6900b 0x293a00ec7d90039 0x277418147c78d0e 0x11de34d84769013) (w 0x2932418c3c315fd 0x191c16d48498e42 0x21c60cb8a4490bb 0x221608581070f41)) (q (w 0x1622444c5e70b35 0x251c16b488d832e 0xaf44c8488f832e 0xb640ca8893857e) (w 0xcc0dd489585aa 0x223a44cc2eb13ee 0xcec1e0488f8cfe 0x277633d8a7c913b))))) (q (q (q (q (w 0xe04522c10305f1 0x293e33b8a7c949b 0x77c53ec6ad0b89 0x2c5612d86ee95ff) (w 0xe5447e4b178c06 0x27dc1b982e89633 0xb621b9c6630d8a 0xb241754b1b8576)) (q (w 0x255c49f4b1d835a 0x2c861c483ba963f 0xa8c591c5e90c59 0x19cc33888a0964b) (w 0x91c22d8934964f 0x2ca62c285870bae 0xea2595c41910a1 0x1af44c68719050a))) (q (q (w 0x127c20d872e965b 0x2142597c4db09b2 0xfec4604b318c12 0xe241c0886c9667) (w 0x2cde15183be966b 0xb1459cc1ab05d5 0x193c1b94b3b8d0e 0x257c0ee83f086e7)) (q (w 0x2c5e58b86ea967b 0x2cfe3378671117d 0x2d063388675109d 0x2d0e08581070f35) (w 0x20125a2c34311a9 0x17025a3c10b020e 0x19fc16b4b4983be 0xe8c1ef4b4b832e)))) (q (q (q (w 0x2a72418cafd1062 0xf841ed82ab0562 0x2d361fa84ca953b 0x2d2a418c83107b5) (w 0xc224eec9dd0c86 0x2d3e357811315ee 0x2d4613b82830131 0xb1c5a9c03d05cd)) (q (w 0x2abc0a54a6794ce 0x18fc36a4b5585ca 0x263a5abc6770b0a 0x161a4c7c49b0932) (w 0x30c32282e5031e 0x2d6633e89170976 0x2d6e23482590c05 0xb625aec54509e5))) (q (q (w 0x94c4a54b5f92c6 0x26424a5c6f10dde 0x1c624c8c1c30392 0x299c1744b618d7a) (w 0xaac11f4a67858e 0x155c2b54b638562 0x2d9e1bb83d696cb 0x16aa5b4c39505f1)) (q (w 0x2dae2b98609038e 0x189a5b6c54912b9 0x24b43164b6f8bd6 0x152c2b5492d8ade) (w 0xf025b9c51716e3 0x17643144b75853e 0x5fc0fd4b778bae 0x1ebc30b4b798302)))))))) (q (q (q (q (q (q (q (w 0x1e243d285f896f7 0x2df616182f88f4b 0x12ea5bfc51316e1 0x15242b54b818a26) (w 0x2e163538b609707 0x180a5c3c51112b5 0x181c3154b8988d2 0x2e3603382029717)) (q (w 0x1db25c7c6c10ddd 0x15ba5c8c3510456 0x145c5c14b938a3a 0x2e561c083be9707) (w 0x1c2a5cbc1c70b59 0x2daa5ccc3950aae 0x11a43774b6b8d3a 0x5c00d87a09737))) (q (q (w 0x2bbc3814b9d8022 0x190c17b4aef8c4e 0x1aec28e8934973f 0x1c2c38385690c1e) (w 0x71417d4ba196da 0x4400b87b29747 0x1c845b04ba591a2 0x1bcc28884bc974f)) (q (w 0x2eae2f386269753 0x155c5d6c38f0e0d 0x17643134baf8d76 0x16144094bb18bae) (w 0x192a5d9c17f030a 0x155c3814bb5896e 0x2ee63388588976f 0x160a5ddc1350291)))) (q (q (q (w 0x222c44b8bbd8bd2 0x15ba445c3e507d6 0x1b5c4654bbf8a3e 0x293a5e0c5d70bba) (w 0x1da41a64bc38d66 0xf5c1d08722978b 0x147c5ab4bc787c2 0x204c4108bc98bd2)) (q (w 0x15542b64bcb82fe 0x2f3e3ac8bc4979b 0x103a5e8c3a10e3d 0x132c5e9c4670076) (w 0x2f5e2ee86d497ab 0x1b625ecc2c10c95 0xcde19b8bdb8d6e 0x16aa5eec6a70e3d))) (q (q (w 0x1c120e1c60d0386 0x1c2a5efc26504ce 0x24625f0c26504ce 0x2e7c5ef4be38e42) (w 0x16225cfc26504c6 0xb141744be58052 0x2fa62ed858497cf 0x6242f082811329)) (q (w 0x99413182f497d7 0x2fbe13282f697db 0x7fa5ebc5d717ad 0x1b725f8c18102fe) (w 0x10044d74bf3848a 0xcc45ed4bf58bea 0x2fe602785ac97ef 0x2fee133826314c1))))) (q (q (q (q (w 0x16a25fec5730b09 0x1fc25ffc47308f2 0x2f9a600c36306c2 0x2fe2601c68706c6) (w 0xddc17b4bf9809a 0x301e2b98582980b 0x277a5f2c19917c9 0x1622604c68706c6)) (q (w 0x1282605c45908ba 0x128625a84fb0156 0x303617686630ddd 0x303e2ee85d90e05) (w 0x30461be86bb1261 0x3032609c45d0b05 0x1a4c5754c0d8d0e 0xddc19583ba95d7))) (q (q (w 0x2fa62eb8be8982b 0x305e2fb82450dad 0xeea60cc04107d9 0x305a60dc33106f6) (w 0x7fa60bc5f71336 0x5c3ce4c1d804e 0x2fca60fc0110036 0x1c9c38c4bf3848e)) (q (w 0x308e3498a609843 0x141a612c557153d 0x208c52d4c278d5e 0x155c3834a5b86c6) (w 0x30ae1bb87069853 0x2e7260cc1871831 0x63c2c44b9d90fa 0x30be2ab88aa985b)))) (q (q (q (w 0x160a618c6b10e3d 0x1c12619c5d70bb6 0x1e0c3c54c358d76 0x9fc2794c378846) (w 0xa5c3af427f8e3e 0x5c3da4c39851a 0x30ee459801b0022 0x1c2261ec4990975)) (q (w 0x2472384c70b0c72 0x1722385c2f90c86 0x3c45f34c3f884a 0xbe2620c68d06c2) (w 0xc8c5334c438582 0x311e2ab88d2988b 0x15aa624c4ab09e5 0x2a6c2794c4b8a4e))) (q (q (w 0x154c2a487889537 0x154c2a4878a989b 0x2e0624c8b80989f 0x2e96468801b1749) (w 0x1c7a5cbc6a1172d 0x1c544684c518912 0x61c1734c538bca 0x17846294c558316)) (q (w 0x315e33182ea98a7 0x13ca62cc17707c1 0x317607b8c5b8822 0x27c262fc51f10d5) (w 0x26ba630cb590656 0x318e33e851f0bd2 0x319607880f30039 0x1c2a633c36105c9)))))) (q (q (q (q (q (w 0x1ad436a470b8d3a 0x31ae1a083c098d3 0x1152632c0df18c9 0xfcc1f7818b1372) (w 0x1c2e1c1870a98db 0x17142df828103d5 0x15e62f1857898df 0x7ea5a9cb5305d1)) (q (w 0x9643794c71838e 0x31d6142862098e7 0x52a63bcb85131a 0x1ac436c4c79810e) (w 0x3c44f682e898f7 0x31fe0e3861698fb 0x320621b84730ad9 0x2fb61c08bed077d))) (q (q (w 0x320e0c0818305f5 0x19dc1fc85f50b05 0x321e5ff856c990b 0xbda5fac67717e9) (w 0x3226350837f0396 0x10da645c1cf05f5 0x19dc6304c8d8822 0x323e0eb830498c3)) (q (w 0x67a648c5e70db9 0x181c2d54c938496 0x1b64358863f0e3e 0xcf436b4c958d26) (w 0x16cc2448430992f 0x121c278842e9933 0x2e409a4c9b80c2 0x327e2a8856a993b)))) (q (q (q (w 0x27c050802f0119 0x27e0b78a06805f 0xba2650c3830775 0x1a6455b4ca381c6) (w 0xbbe34382ee956f 0x1e6a652c6a91415 0x1aa44184ca780aa 0xfec63048318742)) (q (w 0x32a602a81ec98c3 0x10e2564c6ad1591 0xb346534cab87f6 0x32b62f38596994f) (w 0x136a55ac0551569 0x155c5894caf81ee 0x20c639088309963 0x18c14085bd03d9))) (q (q (w 0x32d63908a0a9967 0x16a265bc0e10295 0x259265cc60b082a 0x32f61c48cbb8aae) (w 0x237a65fc55111bd 0xcac6484cc18206 0x6dc33382e50b2a 0x3246073868b15a2)) (q (w 0x6ea661c557140d 0x10da662c0410b1e 0x1a5426d4cc78832 0xbac4fb81ba9993) (w 0x32be65781229997 0x1c1a666c5fd0de5 0x5b42b64ccf8d76 0x334e15883d699a3))))) (q (q (q (q (w 0x15a266ac1651355 0x1a341744cd78aa2 0xc0c0df8a7099b3 0x2a7c476837701ee) (w 0x15ba538c4190d2a 0xfec5ac4a239446 0x35c070879a99b7 0x337e2a8856c99bb)) (q (w 0x19f44e74ce182d6 0x38403d8122939f 0x339634d88da99c7 0x2a8a569c28515a5) (w 0x2c060f2861b1602 0x339e1b4853b120d 0xf62674c60f0e05 0x11dc23e4ceb84a6))) (q (q (w 0x294223bc60f0826 0x2d8c1f04a518d32 0x19dc5de4ced82ee 0x33be1fd8586977b) (w 0x278a678c18f16ad 0x26b425f436b86d6 0x33ce1fd8916935b 0x12f248fc6b3123d)) (q (w 0xbda67ac4f909fe 0x253267bc1810306 0x33e61f083db064a 0x33ee15d869705f1) (w 0x306267ec6b30c95 0x132c17282e90592 0x27364e6870499ff 0x15b2680c2bb0c95)))) (q (q (q (w 0x15445184d0382d2 0x10da683c5271a0b 0x240a684c3e507ce 0x240e34b83e907ce) (w 0x3dc685c38119f5 0x343e0d682e49a1b 0x34461f483e7133d 0x2cda689c31517b1)) (q (w 0x8142e04d158702 0x240633789009a2f 0x33c68cc33b05b1 0x347633982bb1a37) (w 0xb9268fc3690de1 0x16442654cf999f2 0x1a1429d86f29a43 0x1af41b386ec9a47))) (q (q (w 0x48a692c5fd0d06 0x5ac2b54d2780fe 0xa7614e83be9a53 0x180a695c6b31239) (w 0x5ac1df4d2d88ca 0x1662698c3811a5f 0x31d438c4d33881a 0x153c6954c758e2a)) (q (w 0xaec33d82d89a57 0x34de06182d89a6b 0x346269cc0790439 0x1a5c1904d198576) (w 0x346633a8d188643 0x247a68ac1671a29 0x1a5c526491f8c12 0xb2425580c0949b))))))) (q (q (q (q (q (q (w 0x181269dc10901b2 0x15dc2cc4d3d84ba 0x350615983e09a7f 0x339a6a1c3830771) (w 0xd044e54ce78d0a 0x3516151862a9397 0x18aa6a3c25b0c09 0xcf416b4d49853e)) (q (w 0x1cfe39f876a9a97 0x22726a6c18f0b2d 0x5bc1dd4d4f82de 0x5d407181469aa3) (w 0x35560b583ba9aa7 0xddc1864d5786ee 0x356e0b88b369ab3 0xc226aec16b0ad9))) (q (q (w 0x77c10d4d5f859a 0x1bcc2f3862c9ac3 0x3596137871e9ac7 0xc0a6b3c1bf0b59) (w 0x77c1844d698742 0x3ac34682ea9ad7 0x35be34a84d69adb 0x24626b8c0eb1805)) (q (w 0x14443794ceb99d6 0x35d634582ea9ae7 0x3641754d77858a 0xee26bcc68b035a) (w 0x1d440ea4d7b8636 0x35fe0b583c09afb 0x35da6c0c2570371 0x23e417d4d83835a)))) (q (q (q (w 0x35c070879e9b0b 0x362613d86229b0f 0x362e0d682c705cd 0xc12493c2a7124d) (w 0x125c26e4d8d8d5a 0x364635285be9b1f 0x17042e186ab085d 0x117427c84409b27)) (q (w 0x26c635689b09b2b 0x365e1c683931269 0x1f826ccc0410371 0x9b40e84d9b86de) (w 0x2bfa6cec5a90b5a 0x1db41a74d9f8aee 0x368613883110456 0x18be31b862f05f1))) (q (q (w 0x368e06480d10e69 0x1cda6d2c51f13e1 0x32926d3c4a701be 0x23e417c4ca592ae) (w 0xc7c11f4da98d46 0x1bbc375825b1b57 0xf401882169b5b 0x224e44982d89b5f)) (q (w 0x166a4bbc6b312ed 0x36ce2048db18bfe 0x6826cfc5cb1b3d 0x1ccc3a381051746) (w 0x1b726dac75f0eb6 0x12443104db78496 0x36dc16b4db9850e 0x60c6a54db7868e))))) (q (q (q (q (w 0x1fe46a5c67b02fe 0x1f458e87949b77 0xe244b64b1d80f2 0x2aca6dec55d0d22) (w 0x104426c4dbf892e 0x370e0738ad09b83 0xb1408581070f2a 0x323e1cf8c8e9b8b)) (q (w 0x2a3a6e3c3f50b2d 0x37260c281810d3e 0x204c5d9c5e91765 0x27ac576823e9b97) (w 0x37142838ad70736 0xb1440d817d1b96 0x24043eb4aed8cde 0x372c6e28adb01c6))) (q (q (w 0x2bb440086f70cde 0x2bb653a88169203 0x203c357851f1201 0x614359864b092e) (w 0x1a2c0c1866f0d22 0xcac54c84ca9203 0x35b4174858f1533 0x1a2c480880b01d6)) (q (w 0x1acc3258495058a 0x60c3378691030a 0x3ac54c82e88b1f 0xfec40549018d1a) (w 0x204c2c383f51202 0x60c32584950b1e 0x19bc162818502fe 0x2ce22c7c6b30d22)))) (q (q (q (w 0x24da54cc68d01e6 0x27dc57449378226 0x81c4ab83049673 0x206c0be82eb13ee) (w 0x3ac6e5c6a9058a 0x1a342c788251b9b 0x2ba44ab8afa9b9f 0x206c0be80eb13ee)) (q (w 0x2bee34686a9058a 0x162c2888c7b0cd5 0xcac66281bb0996 0x129c17482eb13ee) (w 0xb1457d879501be 0x163c41286a90cde 0x162e4058dcf0d1a 0x372c1628ad10ba5))) (q (q (w 0x202c346858b01e6 0x2de22c5c58f104a 0x7743ca4afb853e 0x360c6bc830901ce) (w 0x204a63dc2c51b8a 0x6140bf8c7b19de 0x163c41286a90cde 0x5fc6774cc58b16)) (q (w 0x2bec3fa4dcf830a 0x2bc2662ccc51ba3 0x209466288011b8a 0x7942e7458f8b1e) (w 0x43c65f880e998b 0x2f2a6e9caf101ee 0x162e2c7858b0d92 0x202a2c7c6711b9d)))))) (q (q (q (q (q (w 0x6b4409858f1ae2 0x2f2e2c588211812 0x162c41086871b99 0x37344d588249b9b) (w 0xb144aa87d702de 0x2f2c400858b1042 0x9be137893e9797 0x1e540ee810b0611)) (q (w 0x1aa46e580d901ce 0x162c4108687058a 0x204c2e58aec9b97 0x372c41286910b1e) (w 0x6140c08bcb1016 0x239a6e5cdd11797 0x203c61383770aae 0x148408583ab097a))) (q (q (w 0x36407387d70f2a 0x200460188e90186 0x1a1c16286731b96 0x2c826e5c58b1042) (w 0x2004174816f0656 0x25546b880eb0fae 0x1a1c1628dcb1016 0x173a4aac58b1042)) (q (w 0x2ba418481b303d2 0xb9c06c87950216 0x206c0be8b5305d2 0x20843548687058a) (w 0x331418245cf8b16 0x265457489571b8a 0x209435485cf06da 0xb1440d817d12aa)))) (q (q (q (w 0x162e5e5858b1042 0x32922e7cafb1001 0x39c59d49558c0e 0x42c08387949643) (w 0x1abc6e4880e9677 0x32525e5c6ad102e 0x209429588df0a8a 0x75c4f6850f0fae)) (q (w 0x208419588170602 0x202c1728d610436 0x39c0d5807d1642 0x43c59d880f1532) (w 0x206c0be818101ee 0x204c338858b058a 0x36aa287cbcb18f6 0x1f4172821f04a2))) (q (q (w 0x237e40d817d0356 0x20843eb852b18c1 0xb94405868713da 0x206c0be8d6d05d6) (w 0x204c162850f15ae 0x302590cbcb18f6 0xe6c1928adb0ca6 0x2c840d28ae9047e)) (q (w 0x206c0be88df0f2a 0x7742838ad70b16 0x2f2c162850f0612 0x2c86073879491bf) (w 0x77446f8c7b81b2 0xb145e5850f0612 0x237e2f48b568a1f 0x202c410849719f9))))) (q (q (q (q (w 0x6140c1868d0d0e 0x33162938a929797 0x300c1b088210fae 0xba419586a9104a) (w 0x1fd42e782c50c9a 0x15744b645cf8a1e 0x1a541bb83a7104a 0x205c0c08a9099fb)) (q (w 0x204c67e830503ca 0x3dc087880f1b8a 0x173e2e782c515ae 0x1a5438f854509b5) (w 0x29ce0f28a7299fb 0x171c05980611641 0x1ab40f28ad315ae 0x162e2e7858b058a))) (q (q (w 0x16b4033841100c9 0x1e54181828303fe 0x60406c80e71676 0x1a4c2e7818502fe) (w 0x143c3fa858b102e 0x162c0f18c7a8b17 0x19cc1d541e38b9e 0x162e2908a308757)) (q (w 0x173e29085571461 0x16ac57886091049 0x2c863498181030a 0x205c590829f1001) (w 0x1fd45bc8c7b03d2 0x2c8616283090a1e 0xd0c17486871041 0x20043eb83bb0656)))) (q (q (q (w 0x2cee0af817902e6 0x48c59d80710f75 0xb1428383771642 0x5fc0c081ff00ce) (w 0x2092590c50f0fea 0x1a3c35486ad15da 0x2bb60c081851642 0x2f2c4058dd31049)) (q (w 0x20044f58be70d1a 0x203c3388695053e 0x42c087881318f6 0x206c0be8aed1b8a) (w 0x143c3fa8b7903c6 0x143e48984da83c7 0x60c0c0810305f5 0x78c08187fc9227))) (q (q (w 0x1ff43518c8295db 0x1e52576caed03c6 0x2c8600880170036 0x27f2576caed101d) (w 0x1a5c6414b3b8366 0xe541908b109797 0x35861c08cf69623 0xd8c1ec4dab9002)) (q (w 0x2de457d828b1002 0x1ff434b8cf706ee 0xe543fe4dc583c6 0x5bc2b74dcb83c6) (w 0x144440087d71b9b 0x2464375836306de 0x5fc33885850bce 0x209435e8687030a))))))))) (q (q (q (q (q (q (q (q (w 0x1ff434b8cf71b96 0x1a5c6b04dcb83c6 0x249a6b0c1e30ffa 0x20041b183d91b16) (w 0x1fd46e588131ac2 0x5f467b83771b8a 0x1ff434b86871036 0xcac3794dc583c6)) (q (w 0x18b41e085110bce 0x372e15181710ade 0x16ee33585bb09e5 0x78c3fe87211b55) (w 0xe5467b4dab9b8a 0x20940f187fd1b8b 0x60453a4dab9b56 0x1e1c3c64a75830a))) (q (q (w 0x37460af83be8f1b 0x36aa6e9c38311e5 0x36ae0f187fd0d2e 0x13ca6eac4650819) (w 0x192a6ebc71f0cc2 0x6140c18679092e 0x1acc2a787029bb3 0x3776293856e9bb7)) (q (w 0x2c7410d81db13d5 0x1a2c2e58d0f035a 0x202c28f8c611026 0x208440d817d09ea) (w 0x31ec6b088011b56 0x5e43dd4ddf8856 0x3dc03380710246 0x60c0c082fb17e2)))) (q (q (q (w 0x1ff46b088010d2e 0x377c3fa8de183c6 0x15a26efc42b18f6 0x13cc2958de38a8a) (w 0x38c07b880b0fae 0x6046f082fb01d6 0x1a5c6d588210306 0x15a26f2c1e30ffa)) (q (w 0x20844058de78a3e 0x37a62a284f51b56 0x147c40985cb1921 0x13d43ca880b1b9e) (w 0x37a4279810d0212 0x1fd46d588210cde 0x32463558ddf1bca 0x1fd258ecc7b1639))) (q (q (w 0x30c1758de1035a 0x14ac630881314a6 0x358440088e90fae 0x128c4058dab1042) (w 0x32443298669092a 0xd4c6c54aed95da 0x15145894c918d16 0x1a5c53a88250e3e)) (q (w 0x36ac41081e30ffa 0x198c3eb8aed102e 0x343c17583610cba 0x1a2c0ec828118f6) (w 0x31ee0d68d611002 0x2c7634580791639 0x2c7410b827d18f5 0x20046488927035a))))) (q (q (q (q (w 0x31ee40d817d1ac2 0x14ac4078de309e5 0x19a440587d71556 0x30c07580e30cba) (w 0x343c173805f00c6 0x85c63d89eb03de 0x6b434581e3163a 0x35844008c91124e)) (q (w 0x36ac410881b02fa 0x10d448b4b1d95da 0x38c40587d70a56 0x16b46f080c301d6) (w 0x1a5c0c2818117e2 0x78c3fe8dab1042 0x2bb440b8b1d0fea 0x20843378bb283c7))) (q (q (w 0x78e0f188131b56 0x39416e83490fad 0x19ec0bf81830186 0x10ba21ac1e30ff2) (w 0x48a576c5c10912 0x2ece0858b1d80f2 0xc2403e82cd0f29 0x1ab40ef8bb30246)) (q (w 0x1e5407b86f48f2b 0x2ecc26684110866 0x204c2f485848867 0x154447688171b3e) (w 0x19ec0c2817f01ee 0x10ce21981e30ff2 0x1e5403381ff0fe9 0x1bd60bf81810246)))) (q (q (q (w 0x2de43cac28b178d 0x10cc3fa4b799002 0x372440b86f516f2 0x1ff440081750d92) (w 0xcac1a487d71226 0x5fc21a8d4b05ae 0x78c3fc867b1016 0x78c6dd44338306)) (q (w 0xe845508824886b 0xb2c1824b7986ee 0x31ee145862c97e3 0x1b345bc8d4b87ae) (w 0xcac3eb81751bb2 0xb6c16b8801019e 0x19ec0bf8183086a 0x244c3fe81e30ff2))) (q (q (w 0x270449344338866 0x256e195895a9227 0x60c0bf80cf05b5 0x27060f187f90d02) (w 0x2de6236825d0c05 0x12c46b0c4cd09ed 0x5fc0c182da9b17 0x36ee0f187f91b57)) (q (w 0xcec377853b0fad 0x19842654dc98656 0x37660bc83de9b9f 0x1a140f18dc90ff1) (w 0x1c1c1da856c9b93 0x1ac435e88250a9e 0x202c21988211b92 0x1cfc06a4dc99b16)))))) (q (q (q (q (q (w 0x88c0038005069e 0x4e464f40058452 0x362c6e480050282 0x60c16b82db0866) (w 0x78c3fc867502fe 0x20942a7856a800f 0x1439081410272 0x362c21988211002)) (q (w 0x1c6dd82d719c2 0x1fe433a817f0306 0x1ab4539400583c6 0x1aa41d08cb4800f) (w 0x1364540850e8273 0xc0c18280f70cce 0x180a111c54f0d5a 0x1a54002422984a6))) (q (q (w 0x43c5e587fc800b 0x206c590443381ee 0x2c861958b868e7f 0xbea53ac69314e9) (w 0x10cc4074b878d2e 0x10445164433800a 0x1fe433a8daa9797 0x1a5c4d24dab83c6)) (q (w 0x17f44aa86269b77 0xcac4aac9190bce 0x163c409868305ae 0x1a5c34887fd104a) (w 0x5fc40d817d0306 0x202c0f187f90cea 0x3726002880f09ea 0x1a0c40d817d12a9)))) (q (q (q (w 0x377e020840c92ab 0x1bc42ca85930a7a 0x1b044d84de18d06 0x16fc53984e1047e) (w 0x179c2fe86270c0e 0x29d440b85771bc2 0x5f43578955104a 0x163c40986831036)) (q (w 0x33c3eb82d70656 0x5fc0c1867505b6 0x1440784f51016 0xf724aac1e30ff2) (w 0xa2c1d9880102ea 0x3782539c3770656 0x18b42f386ed0cbe 0x25543fe8cf714e6))) (q (q (w 0xb5c067832b0fae 0x1a0c0bf818305b6 0x13d4405858f1026 0x19d46e48005101e) (w 0x202a4aac1e30ff2 0x172c40984f50b1e 0x29ce4aa8005101e 0x1f5c400828b12e9)) (q (w 0x202c0678afb03f6 0x1fe40bf818109ea 0x36ac002880f03c6 0x1cfa539ca730fea) (w 0x1c54234855f0ac2 0xcac30386ef1232 0x60c0c082d70b56 0x1fe433a818502fe))))) (q (q (q (q (w 0x203c353869303c6 0x29d441286bd000a 0x17320c2ca73102e 0x29cc4aa81850d06) (w 0x1cfe2558b3c830b 0x10d40c2c1851041 0x29e452e891292ab 0x5f640d817d15ce)) (q (w 0x1a5c67b8ac505ad 0x5fc0c1817d0ffa 0x5f60f187f90cea 0xb5c145832b07c1) (w 0x5fc0c1818103f6 0x6060f187f90cea 0x5d40c0817d0fe9 0x1fe451587d70866))) (q (q (w 0x2554400818303c6 0x19c21e417d830a 0x1427a880e8303 0x37120bec17d1016) (w 0x1bd43fe41858d22 0x209453a8817030a 0x5f421981750e42 0x5cc69341858fae)) (q (w 0x1af43fa8dcb0f76 0x614400872515f6 0x163c06188130d06 0x60c4e087d705b6) (w 0x78c3fc867502fe 0x13d4405817d0866 0x1c8a0c2c005101e 0x32a20bec17d0dee)))) (q (q (q (w 0x48c18182750412 0xcac1d08bc70dea 0x19d416d80c305ae 0x5fc0f187f90306) (w 0x5fe41084351002 0x1a5c641815519ed 0x57c219817f0ffa 0x147c2b7817d104a)) (q (w 0x13d440581851042 0x2442002c005101e 0x15142b6417d8186 0x60e1f5879282ff) (w 0x1e420c2c3eb0f1d 0xfac2ba41e387d6 0x10ce2368d3c8413 0xdaa21ac7211a49))) (q (q (w 0x1abc49b436b8d16 0x163e1b08d528aeb 0x2e6237ac5d71b29 0x19fc446478f8d3a) (w 0xdce35e83728f23 0x250a3c9c67b12ed 0x1a045af47bb8e42 0x1fd633c89f08faf)) (q (w 0x26ba3d2c5d70f49 0x1a745cf47f98cfa 0x20063468c7c8ffb 0x31da405c63513dd) (w 0x2cfc445480f8d4e 0x205e3468cfe9027 0x292240dc6ad1601 0x1a546c748218d3e))))))) (q (q (q (q (q (q (w 0x21c633f8870904b 0x9fa445c243182d 0x156c23b427f8d4e 0x22363518d8488ef) (w 0x16ea287c69b0a1d 0x1a9461045bb8d56 0x88e34a82229227 0x171a49bc66f1929)) (q (w 0x35e22e1c5c30cb2 0x1a644b445c78592 0x255634d8dda9287 0x206a4b4c6751635) (w 0x19dc445481b874e 0x25de0cb89109117 0x26be289851d0881 0x34824e0c573137d))) (q (q (w 0x1bbc3788c0d0cc2 0x27be078836f0a76 0x198412c8d2d0995 0xdbc4a48c0d0de2) (w 0x2526342853b01e2 0x223c4e78b210f21 0x29265bc814a93e3 0x78c3254a738de2)) (q (w 0x2b160ce82da94eb 0x26ba573c1c705f5 0x1a044e784bf1b46 0x19fc16d4afb800a) (w 0xc4418982f69603 0x9944f285aa9643 0x1e41f849e584ce 0x61c33480331132)))) (q (q (q (w 0x2cf620c85a89133 0x12545a64b5f8ae6 0x307a5bcc4d7086e 0x1aa43354b99917a) (w 0x1c8468f4b9f8d7a 0x191431984bc982f 0x43c4b88b1e983f 0x18ce319885c9843)) (q (w 0x217603c81dd0435 0x31de08681090f65 0x160a63ec5110add 0x18d41fc8c838bd6) (w 0x12a42794c958c8a 0xb0c17d4ca98d4e 0x185a67fc0fd19ef 0x1cf40694d2184da))) (q (q (w 0x68a069c0050e52 0x11ac0454d258486 0x1732045c4c70086 0x37743f744c783b6) (w 0x102c26389eb14b6 0x85c10f808b0996 0x1a340af8179079e 0xd841af807d001e)) (q (w 0x19a407581ab05ca 0x5b42b7408b9532 0x85a69ec527098f 0x27ac4938d538502) (w 0xb1456e4d798bc2 0x13d404581231532 0x132a045c0eb00fa 0x11441f68d858a86))))) (q (q (q (q (w 0x173410d4d8f888a 0x363c02f80610b92 0x62c33482c91af2 0x1a341758abf0cba) (w 0x36561b0835306c6 0x23b26d5c40f0995 0x5942b64dc58aa2 0x376e54f87f31b93)) (q (w 0x37862ab8551116d 0x37966ed8dc90fe1 0xf7c1bb8de99bc2 0xf7a6f5c6a50e46) (w 0x2484142861b0e46 0x17346f5866b0b92 0xd841b1868d0422 0x337a170c2e1030e))) (q (q (w 0x1f443f788b302c2 0xd841a982b3124e 0x1a5c4364161830e 0x23946f449218d22) (w 0x27ac2d8828906ee 0x34e417085e30af2 0x17c02c806102c2 0xd841b1835f09ea)) (q (w 0x46c6ca81870232 0x22b20b0c0eb0116 0x149c2b5855112f2 0x191426d42e182ca) (w 0x1a8c2a885e90b0a 0xb843f487df0fce 0x16c60b28cde85c3 0x2cfc17087f1116a)))) (q (q (q (w 0x5846c7810705c3 0xd8c19584f50d1a 0x63c0c380f706c2 0x3ac045811b1b2a) (w 0xfc408582e082c3 0x61c0c78161094e 0x13d404580eb1b2a 0x3dc1b083630656)) (q (w 0x378447641618236 0x249c38b88b3118a 0x85c2e483d10786 0x35e46c7805f00c2) (w 0x1974331818b0cd2 0x171c0d682eb157e 0x1a3407b811b02c2 0xd8c27a808b01d6))) (q (q (w 0x1fba0b0c36106a6 0x7644f58a5b1896 0xf4c38b82171bc2 0x35e40af83c5079e) (w 0x19a46c780790246 0xbac32e86630316 0x3ac34685c7035a 0xd4c1b184f50116)) (q (w 0x1732170c16106c2 0xf3c10b821f03c2 0xb246c780790246 0x1a34175818b0cd2) (w 0xd841b1808b01d6 0xf141e9871692f3 0x129c46888990246 0x149c2658a930cb6)))))) (q (q (q (q (q (w 0x23343f7840f0a86 0x17942f0844908a6 0xd8c19580eb0d1a 0x17242e6454386c2) (w 0x2cfe0ec828900ba 0x1942d984890859 0x76469c8b3f050e 0x10b632d866507e2)) (q (w 0x158c22385031b55 0x35e66f0856c967f 0x1c6c55d8487167d 0x34e42e68d790c36) (w 0x1a342168d8f03b2 0x27ac1b0836309ea 0xd4c0458543124e 0x57c1708979030e))) (q (q (w 0x58409183d3078a 0x14146d5442d81d6 0x129c6d38133088e 0x3ac346842d0a87) (w 0x5841b083530116 0x1a342a1442d85c2 0x1a3444c8d8e8a87 0x361244cc18701d6)) (q (w 0x186c2e14abb881e 0x1a5434b88609af3 0x1ee429387d29b0b 0x1e42a188989b1f) (w 0x5841708979085a 0x3ac1b1835306c2 0x5a42b741618116 0x1fc28887bd05c3)))) (q (q (q (w 0x19a469c821d102e 0x3ac34682e90592 0x31f440b442d854e 0x19a44c081d902be) (w 0x150e34680eb05d2 0x378440bc61b0e3d 0x15ac6f088e50a8a 0xa1454348998472)) (q (w 0x25e609183d7022a 0x1bcc59f88170e45 0x132c20784650886 0x57c1e688990a22) (w 0x10b410985cd12f2 0x13d404582a70a86 0x19745f38c551a1e 0xb2433486670cc6))) (q (q (w 0xb940d2868d05d2 0x335a216c0eb02c2 0x103c26585438a22 0x10b411f84491166) (w 0x19a462a8d0f0116 0xb940d282e9058e 0x13d434680eb02c2 0x2334591891a885b)) (q (w 0xbbc14582a7124e 0x2aea40bc2e507c2 0x112422985df0dda 0x144449e8de49133) (w 0xddc4728de10ad6 0x5d444c892707b2 0x343c045881702be 0xb1c334866318aa))))) (q (q (q (q (w 0x58417281a505d2 0x10b427a868d01d6 0x15741ca896c8117 0x266c52741618206) (w 0x5940b487b8885b 0x17242f08a56902f 0x6c3de48998d4a 0x25b63e880170022)) (q (w 0x12f448b83fd131d 0x25e600286d30bde 0x13ee27d84ff0ad1 0x2606131826d0c55) (w 0x266e320863b19d1 0x189c31582470f49 0x116c2f6893494af 0x2a1e00285870b0a))) (q (q (w 0x2aee35c85590e05 0x142ac855b1269 0x194433284ca967f 0x29be0028a6e99d3) (w 0x22525d0c0051741 0x144c84895800a 0x2ca60028b289323 0x22394c0050e51)) (q (w 0x144c74009800a 0x1cd60028734931f 0x1cca397c0050e5d 0x143af4733800a) (w 0x1d8600287608ebf 0x1cb23adc0050eb5 0x143ab472d800a 0x8ae002822a8eaf)))) (q (q (q (w 0x24d2597c005165d 0x1461c4935800a 0x2e460028b909873 0x365a69cc0051b41) (w 0x144494d95800a 0x365e0028da29127 0x158a002c0051b69 0x18f44ff4da18a06)) (q (w 0x1e40ee821c93ff 0x1ccc3a981d29b47 0x1e1e3c387969b57 0x1d7a3cbc3891aa9) (w 0x10742d64db58e66 0x37a647883089bcb 0x15dc0ef85cb0b81 0x22b40cb88349bd7))) (q (q (w 0x37be03f82169bdb 0x11026f8c1bf042d 0x1ccc3a54df39b2e 0x7426fac1a10e97) (w 0x1c220e8c75b0ea2 0x1cd42204df78a9e 0x37ee20984369bf3 0x37f617d86470b55)) (q (w 0x259a6ffc19705b5 0x1a4c46449678cc6 0x96c0a54e018d22 0x6244f04e0384ba) (w 0x196c087830693c3 0x9c6fa4e058cd2 0x2626fac2d705b2 0x381e03d8b630106)))))))) (q (q (q (q (q (q (q (w 0x190c35982d910b1 0x183c3134e098db2 0x78421585c49c17 0x29c0694e0d8d56) (w 0x15342a3878a9c1f 0x384e34d8b6c9c23 0xc0c58f81d71369 0x14ac0678a18936b)) (q (w 0x38564ab871e9433 0x314a68dc6811a35 0x2e960088ba50d4e 0x35aa70bc3f71bf1) (w 0x147c6944d6b8d5a 0x386e0df8a7e9c33 0x172270ec1df0b91 0xeac4594e1f83d6))) (q (q (w 0x179434186ec8757 0x377c2ca4e218bbe 0x177c2248ddf8b26 0xcd449a4e238bc6) (w 0x17543088a930a92 0x314a712c4791122 0x151471288d10d4a 0x147c2f785f10ad2)) (q (w 0x24e40df85c09c4b 0x38843268b990ba6 0x18b471288cd0dda 0x17842f2828b0c56) (w 0x177c229844f0892 0x20f41e183cb0bc6 0x17ac4c78afa9c4f 0x18b4034806d08ea)))) (q (q (q (w 0x175421e89f30c56 0x2342714c3fb1122 0x38944664e2b8742 0x22f4315862d1c42) (w 0x389c159896d1c52 0x113c1e183cb0516 0x37aa713c4530892 0x147c25e4e298d5a)) (q (w 0x147c37888cc9c5b 0x3392717c5df0a22 0xddc1d088d11bc2 0x23f44344e31899a) (w 0x1bb2719c3771c62 0x38d62ef85e50d0a 0x22f271bc057085d 0xfd46464e398b2e))) (q (q (w 0x2d263568b489c77 0x1bb43428e27114d 0xf0c1e585df0bca 0x7d40be81229c7b) (w 0xaec17c89a501ee 0x38cc459417d80ce 0x80a720c4f51c7f 0x39044534e43832e)) (q (w 0x389e71e88cd1c4e 0x2f9c35684c30cd5 0x1a342f185e5058a 0x38f62e585948987) (w 0xae41018a3705f1 0xb94174883d031e 0xf2414580eb0116 0x21a434b83770d1a))))) (q (q (q (q (w 0xf0c71388550986 0x17841088d168987 0x18c2df4a378bc6 0x178c2f08d178b82) (w 0x7a453485c89c83 0x1b5a722c5e30bc2 0x64c5298581069a 0x1dac5cc88cd097e)) (q (w 0x1cbc34586870186 0x63c01182e705ca 0x190c32482c10586 0x20f417b81fb0402) (w 0x112414581bf0416 0x21544488453089e 0xd3643486970ce6 0x1a1c3f78aab1199))) (q (q (w 0x48c33580c301c6 0x15c03088b3095e 0x39141a685c90856 0x179400980451c82) (w 0xddc2f184530bc2 0x31821a6c8a710aa 0x2dc3bb476b8a3e 0x17945a982e90cd6)) (q (w 0xa2c5914e458bc6 0x392607187ee9c8f 0x391c4664e4b9556 0x39143458b990d0e) (w 0xec41e484c3069a 0x114c71388550786 0x392a1a6c44f0892 0x22cc4668e458186)))) (q (q (q (w 0x193435586ed05d2 0xf2c2ef85e5069a 0x229c71388550786 0x1bdc1d7434d8986) (w 0x1722723c23d0472 0x178c2f0842b05be 0x22ca16fc8690d2e 0x314c2a282df1982)) (q (w 0x130c45383771c8e 0x215416288690572 0xd3432e83cb1c4e 0x28dc2748e1e85bf) (w 0x178407382e50246 0x197455385e30472 0xb7c3bb83c3058a 0x389c42a834d0592))) (q (q (w 0x10bc2e444c38792 0x39c1728a3703d6 0xb1416f87770986 0x21541a6865d0592) (w 0x113c11c85e11c4e 0x2a4216fc3c30bc6 0x2f9c434834d838e 0x2e640d5883d0d1a)) (q (w 0x113c2248453036e 0x2d4a261c0e705ca 0x229a274c64d0cba 0xeba261c4c31b7e) (w 0x30ec08784e50e2a 0x48c07b84e90986 0x17842f28aa701ce 0x113c224823d0472)))))) (q (q (q (q (q (w 0x43c18444c388a6 0x389e2e885929c3f 0x22f4345859b035a 0x38bc2f185df18c2) (w 0x391e16f83cb0786 0x177c2f286870dd9 0x229c2068e469c97 0x2314261844909ea)) (q (w 0x392c46683c905be 0x229a723c3cb0786 0x3ac453852b0756 0x23a417487ef0186) (w 0x391445343ab8cba 0x15146604e4581d6 0x1c142d182f69983 0x393633786b30c96))) (q (q (w 0xddc7268cc118a5 0xba415c84970d3e 0xeac7228be710d2 0x391c45982df118a) (w 0xf0c1e58e4b119a 0x33060e382f68757 0xeac453808b107a 0xba45f382b910d2)) (q (w 0x22cc34f83771c8a 0xf0c72588cd1c8e 0xeae1e582df118a 0x6ec6df820f144d) (w 0x1a2c4538e4505ca 0x391c45983ab0d1a 0xb7c46284c30466 0xf0c72588cd0792)))) (q (q (q (w 0x71c10043ab8796 0x130e15d8cc08793 0x38d44664a278d26 0x41c08587769983) (w 0xe8448288689b7f 0x13d471f88cc920b 0x26744684e3f9c6a 0x1a4c24b8419120a)) (q (w 0x1c52482ce3f114e 0x15a446885450d4e 0x17842f2862b0c12 0x229c4828c3b1c5e) (w 0x113c224828b1c7e 0x23141e183cb08a6 0xb7e1d5885505be 0x15ba1d5c65309e5))) (q (q (w 0x63c52f49058a42 0x31c66388868933b 0x1c7a717c5570ad1 0x38fe391851f1bc6) (w 0x229c46685e10bca 0xb7c32686890d06 0x167c2e84e47917a 0x177c0fd818f0b2a)) (q (w 0x36fa726c83d0bc6 0x177c2e885950082 0x21a4181859f0bc6 0x389c0df883d038e) (w 0x39342cf85e30bbe 0x22f416f828b1c8e 0x18243598bb69c4f 0x1a9c2b14bb78d26))))) (q (q (q (q (w 0x2edc46887170e36 0x114c22785e10bca 0xda42a086ea976f 0x2edc4668e210d06) (w 0x177c22984490bca 0x2ede71388bd05be 0x178c2ef85d10b29 0x1aa46384e478d12)) (q (w 0x39362f085e50e2e 0x393446886090c55 0xa2c5db8e47031e 0x20f445e859f05be) (w 0x17c449a4bb79c4e 0xbac7228a5a9c4f 0x63c0cb885505ce 0x71c11c828b03f6))) (q (q (w 0x1a9c35488b310d2 0x20f438b864d0cba 0x2edc2f285e105be 0x393659188cc9c8f) (w 0xa2c5db8e470e42 0x71c1ca82f49c8f 0x393e07b810f10d2 0x21546138b6b10d1)) (q (w 0x13d445383fb137e 0x20f42b982df1c9e 0x30ec72388d1176e 0x2dae224844f08a6) (w 0x30241758e451199 0x24044534e45858a 0x13a41958a5b14ca 0x1fbc72281bb0082)))) (q (q (q (w 0x29ec326865b11d2 0x8cc1a68869058a 0x15ec2cf82df0472 0x391c468883d176e) (w 0x157447644e996d6 0x7ec0df830301ee 0x391c46882df0516 0x20f45db819716d6)) (q (w 0x65c63884e910aa 0x2edc14584e910aa 0x33443f744e9907a 0x19342a286ed06d2) (w 0x177c3908cb50e36 0x114c22782b312da 0x178416f84e90892 0xa2c72689018bca))) (q (q (w 0x29ee08188ec94cb 0x233452d87211c95 0x37d442a4b6b8472 0x229c49a808b0582) (w 0x41428f85150da6 0x1754476856901fa 0x154433781f11122 0x17bc2f8860d0c16)) (q (w 0x340a5dbc62d0c56 0x1794353871f0a8a 0x158c38f4c718bc2 0x2edc43486a919a3) (w 0x17942f08c711166 0x1124229844f12da 0xb7c27482b30516 0x240446644e994ca))))))) (q (q (q (q (q (q (w 0xa2c31544e989d2 0x13a446889018c12 0x128c357866a89d3 0x128e16285e30bca) (w 0x1c5a532c69502c1 0x10445044bb78d4a 0x282635685c9061a 0x31c64668d230fdd)) (q (w 0xb942cd803f0819 0x178c2ef84490d16 0x164c3268a369c8b 0x391e2f185df0b2e) (w 0x22f4725c64d0b29 0x6fc0c781970b82 0x177c2f082010406 0x36642c94e4d8bc6))) (q (q (w 0x177c1198d998b2a 0x8147254e4f8bc6 0x10dc20885c30b7e 0x177c2f08e4707ea) (w 0x391e27488c50bc6 0xbec35581031165 0x13d44534e4b8576 0x104421789f31ca3)) (q (w 0x21a434b8e4b0b7e 0x23140df81df03c2 0x2e642f085e309d2 0x113c22484531c8e) (w 0x2c0de821a9ca7 0x394c2e18d9300ae 0x178c22785e10466 0xb4472384e9118a)))) (q (q (q (w 0x43c41288b29c8f 0x10440f5830701ee 0x1a242df8e41114e 0x22f42ca864d0caa) (w 0x6fc0fd8939031e 0x178c41e85df0472 0x1846c948258bc2 0x170c033844f0246)) (q (w 0x25dc06185e10bc6 0x1ab472788691732 0x393441285c10c9a 0x391c41e82b702f2) (w 0x8e42f082330516 0x178c229844f0892 0xb4427488c505be 0x364e24f864a904b))) (q (q (w 0x1d6c05781850c95 0x1ac1c9838d0b3a 0xbec17b8191032a 0x2be15d81fb0402) (w 0xbdc05786fb0c55 0xaec44885d51272 0xe540be40af8d3a 0x20f415b81790d3a)) (q (w 0x2da20c2c2390466 0x10ea5b4c69d01ee 0x390635585c90822 0x11242f08a651876) (w 0x23142f18453089e 0x174a0c2c18509d2 0x30c4b44e478af6 0x15a403386d30246))))) (q (q (q (q (w 0x233464d843b0c5a 0x226465a85450822 0x61446886a50e3e 0x8cc14582b702f2) (w 0x8e440f85e10bca 0x231416f85e3047a 0x1c7c468418589d2 0x13642a2855d1c9b)) (q (w 0x43c20888b31c9f 0x1ab418185c901ee 0x17842f2818510d2 0x13a446282df0bc6) (w 0x166c2058776830b 0x38fc4538689143e 0x391c0fd88bd031e 0x179438b8cb5119a))) (q (q (w 0x20f42f185df0bc2 0x394e07081229c8f 0x25163bb8dbf1289 0x204453840b0085) (w 0x18b43f78e2501c2 0x2334391862b0f26 0x13a446288d10516 0x48c56388a69c4b)) (q (w 0x1a0c2cd803f0816 0x19c0bc88bd1c4a 0x80415b818f032e 0x177c11c823303f6) (w 0x391c468883d0bc6 0x7a44a2828b037e 0x13a446281850b6e 0x229a712c2df104a)))) (q (q (q (w 0xd2471f87ef01ca 0x1c5c65a82d9119a 0x2bc09188d10186 0xaec33a85e10bca) (w 0x17c02a82b702f2 0x16dc712886903d6 0xa2c41e8185037e 0x231416f82390466)) (q (w 0xb6a057c82509d2 0x48c21b80c30b02 0xbec2e480f70822 0xaec2f185e11c96) (w 0x34e40a08568830b 0x48c07b82f90e02 0xec448882d70186 0x16de34b82bb0cea))) (q (q (w 0x156469cc0fd09b5 0x243ae88b3093e 0x74c2e4874f0d56 0x10f421b80690822) (w 0x6142db819d0b02 0x17542f086110c1e 0x19d446288910bc6 0x1a5c2f485ed0bd6)) (q (w 0x6163528cb480d3 0xf541e78c7d0de1 0x7c42ef806902be 0x234431582150416) (w 0x18b42f488cd030a 0x2e6414582b312da 0x114c41280af0b96 0x13a4462844f0892)))))) (q (q (q (q (q (w 0x10ba034c5e105be 0x172408782158216 0x1a443486ad0606 0x178441280af0416) (w 0x231416f85e3089e 0x370c2e9406989d2 0x77c35685071b7e 0x1a442a82c51b1a)) (q (w 0x2be27488c505be 0x2bc2df84111c9d 0x141c07b810f1166 0x178c2f085e50d5a) (w 0x215427488c505be 0x1a9466840af80d2 0x17842f2816111a2 0xf562668453089e))) (q (q (w 0x16de06c80e70eed 0x2bc43486a307a9 0x23141eac2df1166 0x364091482589d2) (w 0xadc1f781790212 0x388c2cd85cb036e 0xfd41fd88bd0d16 0x12c421d843700ce)) (q (w 0x177c11c881f0466 0x1a442a84110bc6 0xade27488c5104a 0x39424b6cbb711a1) (w 0xf5215bc825056e 0x13a446282b70856 0xf5602f81ea856f 0x8040bc80710fa1)))) (q (q (q (w 0x20f402f80550246 0x16fc0df820b03d6 0x178c11c85e10b92 0xadc27488c50516) (w 0x1a442a80eb015e 0x331666287ee904b 0x23a4468832b14b6 0x209432e86a505d2)) (q (w 0x1a442a868d01d6 0x209627488c50472 0x298e1958a6314b5 0x2aac28886f31199) (w 0x298c17480c3097a 0x22cc3f78673092e 0x1a9435588e911a2 0x8e42f2864d0cba))) (q (q (w 0x15043794aab8bbe 0x11242f288cd0d0e 0x22f2668c5df08a6 0x245c7228e2587f6) (w 0x7ec0c78cd10a56 0x16fc105883d0516 0x229c55585c9037e 0x178427488c5104a)) (q (w 0x1fbc06182b70bc6 0x38fe034885501c6 0x38fc1e88a6312d9 0x8e42f280e30fde) (w 0x1a442a867305be 0x229c27488c50bc2 0xf3c17242df904a 0x7ec0c782df0246))))) (q (q (q (q (w 0x7ac02f8055107a 0x17242df81bf0416 0x1a405788551556 0xa2c2f182390bc2) (w 0x229c15b84e9118a 0xfec71c4069904a 0x1c2a057c5df07ea 0xcf466042b78206)) (q (w 0x8cc15a42df8656 0x21f2274c0690472 0x25b6034882582d6 0x276e03489db10f9) (w 0x1794531c6a51ac9 0x1a443e828b0bc2 0xcac71a4aab92da 0x1c042f483bd119a))) (q (q (w 0x22f4392862b0c5a 0x25b4274828b0b96 0xef6034887d11a2 0x17040ef894f10d1) (w 0x22cc35583bd0e03 0x25b455588d10a9e 0x21f414585e30bc2 0x1c021dec4e900d2)) (q (w 0xa2c2a788b30d56 0x21f42f185e109d2 0x298c468470180d2 0x178414585e50e02) (w 0x21f40b5806910fa 0x10444f9470180d2 0x22cc35585c914c7 0x2aae2f185e10a9e)))) (q (q (q (w 0x2aac4688c8d1131 0x172c10588bd07f6 0x8cc1de88a70e02 0x13a42f1823d103e) (w 0xee41958d22877b 0x5bc1fd87ef114e 0x1044393856d086e 0x1c7c44c8c5306ee)) (q (w 0x179411986f70d4a 0x177c11e881f0bc2 0x82c1de828b0bc6 0x172c45e806910fa) (w 0x1a14453470189d2 0x1d8446689af0dd6 0x183c30885e90bda 0x15a4315862d0a22))) (q (q (w 0x1c0446887251822 0x17542f285cb117a 0x21f414588910bbe 0xef61de84e900d2) (w 0x1c062f185e11691 0x1c0443483831a5d 0x21f414583bd11a2 0xbda555c4e900d2)) (q (w 0x39241724b4993fe 0x2694195816f10aa 0xddc0df83b9077e 0x1a9438f8a370b82) (w 0x1c044348aab0d2e 0x178c2f085e5077a 0x13a4034887d0516 0x1c060ab82f4877b)))))))))) (q (w 0x23441dc870f05bd 0xb141bb88551262 0x21f41458d6b0606 0xef42a284e900d2) (w 0x5bf 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10779756650938334606390874889960962898313741484036),(3,8781695141208258961583),(4,1769950938648330244),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(23,515044718053547161499015979150),(45,13825794191),(52,15772164273),(69,117110941851817),(79,51682751291421),(87,1058473466787438661),(105,19949194611137382822494212),(110,1098981675319402643),(148,76773873955536453938405523),(149,9224371956933029240979),(151,619037123143232545580559597714),(156,1148557009173881015),(162,66498963579883003948712076),(176,69826907922487),(190,48361386495439979466268681),(191,1826848),(192,1122372),(193,222108194734179),(194,9408979019154983493822),(207,10773132750418941878276),(208,10773348923201055662084),(209,10773348927599370608644),(220,810742502202318980),(221,1026915284316102788),(222,1026919682631049348),(225,531481387455602729),(232,262460819745340580137078677510),(233,10847144907794660253702),(234,10847144912193109417990),(241,224307217989731),(245,819750800968704134),(246,1035923583082487942),(247,1035927981531652230),(260,213861857525859),(266,963883583311110295),(273,8523251546599468294231),(276,130307430383793),(277,1806001728584532012),(309,531454995955310607),(311,77075773310486788989911072),(319,5172633490890096238072543470485671),(334,292768063391268881),(347,572008835561562167),(359,9371810785588281720979),(362,32988905898004),(367,581901641789348705487425814650),(368,753681),(370,103366241058964),(375,77380587377131808972079252),(378,34088551759894),(382,819740900330217526),(385,104465886920854),(389,8228198229658285039782),(400,67624126308374),(411,563013731270221853),(422,463926292795285545),(437,1031424932129906845),(441,9408969986663605567636),(469,9076901588234025877654),(478,129208120230065),(484,463901001410486280),(490,819750800968704151),(497,80273342496835),(502,887298196832829572),(503,896305396087570564),(504,950348591616016516),(505,124804368744580),(514,11953940565911115702276),(518,116561924366468),(519,125358017388676),(529,12027736550504854511622),(534,4612208495364569268260),(535,117661570228358),(536,126457663250566),(537,16913375373),(538,1148557008569901229),(544,15053020595190753755202),(546,923326993851793540),(549,932334193106534532),(552,986377388634980484),(554,119860593524899),(571,8523538511),(573,846776247359185044),(592,1751951388109856789),(593,9003069572094488928437),(599,981902380739747986),(609,4353895506245625225257),(611,6174253073),(620,51682885550102),(623,108313439240333),(628,15772033192),(630,99517413433477),(637,745555),(643,1107989974220185750),(647,572017632124526614),(673,1810519),(698,968374537145360519),(700,15436906723),(709,6308929565),(711,990898033041580186),(715,1062977070777794724),(718,1416241616446957777358985134688689933623803908),(728,712733),(731,129204764188806),(733,5071206587893929989214439466221718),(737,1071984270166769830),(739,125906229469331),(743,8523522077),(764,13429788191944442740780),(769,130307430383788),(770,138554371571884),(779,13503584176538181550126),(784,131407076245678),(785,139654017433774),(791,64325591425046),(793,54429382639636),(867,74357940935341590908985522),(879,636377653827673173427274530994),(888,1153060608667254972),(890,15053034108739421585474),(896,427876053151957025),(900,69826371108926),(901,572008834085085206),(909,1153061708313116862),(910,1135032458745126981),(916,1751936540138848260),(917,522464291522322452),(918,1751958533056086060),(919,1787965337157812228),(920,563017029805318204),(921,1823994134176776196),(922,1842008532686258180),(923,7748447747163028619411),(925,3350793),(927,64987548154537074985451652),(930,3219749),(931,3252517),(932,3285285),(933,1319590975911280644),(934,3350821),(936,3252519),(938,3350823),(939,1769972931565568044),(940,14352044320389790793794),(941,1783483730447679532),(942,14499618272979467206722),(943,1819512527466643500),(944,1842030525603495980),(949,99514191749205),(952,3350845),(954,3350847),(955,129202415255684),(957,3252549),(958,3285317),(959,3318085),(961,3252551),(963,12876304794493026664514),(964,14942340130748496445506),(965,14610298737421724516418),(966,2150158273189152981948456065581074),(967,8523726903),(968,486444289657053225),(969,69827377405981),(970,9298028311244071764017),(971,8523358268),(972,80273342496875),(973,756685010740740136),(974,1026900988382969956),(975,954843394345042004),(976,864771401797632064),(978,307042076661112988414421516332),(982,1134987379439861884),(985,1143994578694602878),(986,963850593599782998),(987,819735405523927094),(989,631425893227580086235621040293),(990,657604719426961424),(995,1153060604975915181),(1003,382843355748802580),(1009,1035908187637710950),(1018,563000536661000252),(1020,486444291267928132),(1022,69822679752751),(1024,70730019575680607756501149),(1026,810728206269186100),(1028,8634116662475879710870),(1029,68725651431484),(1031,77380661434351023514378446),(1033,16913301571),(1035,10470162465),(1037,9445881510650816422063),(1040,495452589698629654),(1042,15772155937),(1048,77078356106882334879662240),(1060,631425893227742222419611631776),(1070,1044935730206638215),(1080,486444288650321940),(1090,864791743903596608),(1092,9003042556542897651821),(1093,68726255132717),(1094,423386197419933718),(1095,454900949786730537),(1097,19275956037725488262696618093675855876),(1098,19275956037725488262696618095085256710),(1100,631419243840446821342454792354),(1102,292763116058705949),(1130,35738154885149),(1131,531481387187494994),(1132,846776247090651269),(1133,572025880072405054),(1134,69827377741879),(1135,68726255484964),(1136,6383316631413488566420),(1137,4612208495363965493316),(1138,9408893426020367302818),(1139,69825297276990),(1140,1098984424098644125),(1141,4353895510643671613462),(1142,56631157776406),(1143,8523849783),(1144,1071984270166614182),(1145,69827176489022),(1146,633902378359559148983006216366),(1147,4686004471159463534614),(1148,51682885394454),(1149,531458844581601302),(1150,47832917008437),(1151,9445881522748330311893),(1152,11879309415),(1153,5839020087),(1154,5704515613),(1155,9408979022452780179644),(1156,13540387581146570522690),(1157,1148557007965921461),(1158,522473087682773028),(1159,572025880072536158),(1160,30240126828564),(1161,77078319285472674836906174),(1162,4686004479957704302662),(1163,50583239688212),(1164,9445881522748867313852),(1165,6863004042621361627236),(1166,572024229194113079),(1167,69827377815614),(1168,17047142519),(1169,81919253839900),(1170,1112523260997050516),(1171,8633945523490613698722),(1172,30240126607365),(1173,9335178535359059820653),(1174,9335178535356911190048),(1175,1143996227424780340),(1177,1130508518354239582),(1178,262470492037476332793191841836),(1179,5172623582532897679568312717508646),(1180,454892702644117542),(1181,1098995419684708499),(1182,9445872513898734166197),(1183,1148522370866495638),(1184,720662262109593736),(1185,69825901404230),(1186,9076856534643418120324),(1187,522473086676000804),(1188,9445872501803636400285),(1189,5192923329947815094563755007525026),(1190,1053947328648847525),(1191,571992890495336480),(1192,8781695141206178586793),(1193,1139511323186667668),(1194,69827377872983),(1195,9408893424920318804130),(1196,522474188402360356),(1197,1153060607592603709),(1198,572022030171070526),(1199,116010759012502),(1200,1148518522240155798),(1201,522464290582978580),(1202,69825901346878),(1203,1153060608667254963),(1204,32989040254996),(1205,8560158544446727987336),(1206,15772033057),(1207,968374537145335958),(1208,14429905059),(1209,1143997327339405366),(1210,1153060605781213341),(1211,454893802491289620),(1212,20771540463556302342621660388704550918),(1213,563017031415726109),(1214,35738154885168),(1215,571992890495352870),(1216,385063),(1217,562979093835186205),(1218,522463190534496276),(1219,90712930852902),(1220,1613894),(1221,8523358256),(1222,9445881522749001547998),(1223,262468981064678267941168398340),(1224,2150190453584585897409895756611588),(1225,623995532908949338447685451972),(1226,9335106447525834768546),(1227,522450545815232548),(1228,11990861078954968186946),(1229,69825297277007),(1230,9003074083391569174565),(1231,69824827506758),(1232,851216067862069280),(1233,9335097462319832735908),(1234,531458844581601318),(1235,571992890495377446),(1236,9335106447525364908189),(1237,1040416),(1238,4280131069391414001684),(1239,15053020596840490975298),(1240,75566866777478066511241399),(1241,9003074085041039228997),(1242,631420149206578397316054794390),(1243,572025879938302044),(1244,76473634987712128990462130),(1245,46734747541533),(1246,743157713747722260),(1247,454917442998018089),(1248,463926291520200745),(1249,1026926273861558336),(1250,1026920778988101686),(1251,35738288988192),(1252,1148555905367113890),(1253,563017031415767085),(1254,314474553411886589503083085873),(1255,55531511914578),(1256,4280059002999135305748),(1257,74357940935341591244529842),(1258,1026919676791791668),(1259,4612100396326712680468),(1260,1026920776303419446),(1261,129204495040544),(1262,563005482785480745),(1263,1098981675453816996),(1264,8634116660276118233255),(1265,9003042535651304448173),(1266,4353895502396931825702),(1267,9408965512754617892927),(1268,4612208495363965493268),(1269,8633945525140149616802),(1270,8633927506343123763357),(1271,77380587606841781669765277),(1272,633901768398830479985848262697),(1273,6778691654),(1274,382843355278901268),(1275,1098977826827509908),(1276,810733701075476532),(1277,66497856775238581375606917),(1278,9335097462319832473764),(1279,69825297104947),(1280,522464291522715716),(1281,76168082578382766559870996),(1282,869299193499615293),(1283,51682751021085),(1284,4827785482278566801817606686490711),(1285,9445881522749001547966),(1286,531454996156563478),(1287,4353823453049633685526),(1288,8560320698775009263749),(1289,68727664844892),(1290,454892702174330888),(1291,62870636653085369849487502),(1292,4612208482717434028061),(1293,1107989974219931699),(1294,1144031964371345448),(1295,75566940623001156706558099),(1296,7600851278224147202184),(1297,756690505009791008),(1298,936835043887792261),(1299,463904850171043881),(1300,7600851279873414643848),(1301,562996686222671901),(1302,1122374),(1303,531460493849042982),(1304,6308986909),(1305,563017031415668781),(1306,87970997764105),(1308,631423777755100320911433457798),(1309,7084252354570109820981),(1310,572024230804963375),(1311,9003056068993060806820),(1312,69827377684545),(1313,522476937181290532),(1314,531472588946726962),(1315,531485236082139206),(1316,71637267518359673010102420),(1317,633896029395861152452834492561),(1318,47833118335026),(1319,68727664844860),(1320,69827176489054),(1321,562996688168656916),(1322,66497856833787026402869393),(1323,37480759142159166512660546),(1324,77380070868302693309612176),(1325,869298644079460476),(1326,8633945525139679756445),(1327,9003074083391569952837),(1328,531485236082286630),(1329,13355491413),(1330,8523538487),(1331,9003038032051945513128),(1332,1107994922022486151),(1333,99515734925349),(1334,139654017376430),(1335,314470321470415540720478142508),(1336,6752080356856761663575),(1337,633901773084911518938060529812),(1338,1010195948648322625541547638834),(1339,69827377684535),(1340,633896029395829624506663829661),(1341,56631157776439),(1342,8560329705973257527462),(1343,9076870067985174544455),(1344,9076838540034976899143),(1345,563013731874275364),(1346,103366241058973),(1347,19275956124392777173162765053535305764),(1348,4563738641),(1349,77380329122715877623849120),(1350,1040435979809603759),(1351,531481387455930406),(1352,56631627538470),(1353,69827377725500),(1354,4353895519990527082518),(1355,1076430138118160478),(1356,959366238378991749),(1357,4990022472863264745535177384280102),(1358,633896029395852146353091379345),(1359,69827377741886),(1360,69827377684542),(1361,1148524020133937318),(1362,887272905045196836),(1363,103366240837765),(1364,531481387187494950),(1366,16913170549),(1367,125355601207437),(1368,1035944471051493460),(1369,56630687973398),(1370,9076843046387410083975),(1371,69827377815646),(1372,74357719605941751271194790),(1373,572022031244812375),(1374,124807187701924),(1375,124806717800596),(1376,8781690634858913120422),(1377,77380661420849018577494191),(1378,4280099517803394138117),(1379,1058446527880486997),(1380,1040432131183132807),(1381,1143993478645424169),(1382,69827176357953),(1383,1144019871287713966),(1384,1031423832416747653),(1385,1108016912255041711),(1386,633902378470221580884208165026),(1387,1107986125795221654),(1388,1040435979809628310),(1389,628947897897755379059177734292),(1390,117659959222405),(1391,100615380787239),(1392,69826236964912),(1393,9408965512753543889007),(1394,9408965512753543241791),(1395,4353895502396998885398),(1396,77077654900917355112841366),(1397,56631627399206),(1398,609136625549358436973200851078),(1399,626471412470813050467670409310),(1400,1148524020133961878),(1401,1134986279256465449),(1402,954842291477291049),(1403,6494006103054195196039),(1404,1026899886588960809),(1405,2150185507567711995911055348244486),(1406,9335106449725394895010),(1407,8560329705973257527465),(1408,454892702778294292),(1409,9076838540037124833391),(1410,864770297587703849),(1411,9297978754048064987190),(1412,9298194926832661831741),(1413,77380661402821421431185430),(1414,9261364533069014925476),(1415,56631157776466),(1416,69825297047574),(1417,8389378077),(1418,77380587633871627382128813),(1419,77380587633871626778149068),(1420,69824827285557),(1421,522450545815232532),(1422,761196308023378055),(1423,77077654900915705845399702),(1424,531458295094239270),(1425,8389435440),(1426,68726255263761),(1427,15302557813),(1428,19275854704914700384683229046326542372),(1429,1035926876180766772),(1430,633902378470275642222282490038),(1431,119990241451739539201769476),(1432,1035926878865449012),(1433,1144039658134085701),(1434,139650191073343),(1435,35738288914449),(1436,5172618634399259994716884228554900),(1437,9335097462319832539309),(1438,531485236082262103),(1439,2576128491667288936085707345477676),(1440,15302295669),(1441,824251100920053800),(1442,68723839262749),(1443,824257697989820468),(1444,4686004471159463534630),(1445,454896551270432809),(1446,9003002017000365129797),(1447,532369531816794499237045960839),(1448,7047444454062500708488),(1449,1098981675319574661),(1450,564567155771003225575670390932),(1451,563009333827960868),(1452,6936790978778857381956),(1453,130307430523045),(1454,9076766473646993752159),(1455,531485236082286679),(1456,9445881522749001416894),(1457,8633945523490613641361),(1458,8523579424),(1459,869298093987987519),(1460,83021651173426),(1461,1148547110549233788),(1462,69826907955262),(1463,7382802509),(1464,6174760992),(1465,6107168797),(1466,35738154770464),(1467,876592),(1468,604181237950323951777996267590),(1469,14905536726140107472942),(1470,531458844581347347),(1471,6107602976),(1472,63777782014020),(1473,69825095532573),(1474,9445881522747390746814),(1475,30239925518358),(1476,130307430523052),(1477,1957936),(1478,75319768064036),(1479,9445872510600199241915),(1480,307041168527758110209454997532),(1481,5704884256),(1482,35737819283488),(1483,463924642386993193),(1484,1026940575633997924),(1485,77380587633871627382005948),(1486,981897982156210240),(1487,77078356151936474907336882),(1488,2576158205553036084101964003393580),(1489,4353679326865501896711),(1490,633892403540852115988185915518),(1491,9408979023552426025150),(1492,5132068673496698013831782027902996),(1493,1941614),(1494,572024230804963387),(1495,8523792443),(1496,107),(1497,824251651279978631),(1498,302093037177397443234013528085),(1499,9445881521099197178046),(1500,59380406452260),(1501,544759510679549847462585974924),(1502,68726255534148),(1503,8389304352),(1504,138546250604604),(1505,69827377799228),(1506,117268165960611931365933084),(1507,9298028311244071895200),(1508,68726255427620),(1509,1630345),(1510,647200),(1511,144294678971646624732480153884450944811036),(1512,77078245480485829779923127),(1513,15302434957),(1514,73752887702699021316554893),(1515,68727262240860),(1516,36876591452319023630868535),(1517,563013731270230075),(1518,9408965508355497582782),(1519,572024230804594735),(1520,572022030170726447),(1521,9408979022453853921468),(1522,4280131069388460826629),(1523,1098981675453816980),(1524,63778855886884),(1525,1139542110049312935),(1526,292764215503224854),(1527,4353679326866038972454),(1528,1107989974488637606),(1529,563013731270139949),(1530,563005484933226573),(1531,563013731270271035),(1532,531481387455406087),(1533,531481387656945711),(1534,522476937315917860),(1535,531481387455995983),(1536,869298644079050780),(1537,1139516820879220884),(1538,860252403705200678),(1539,522476937315917892),(1540,1139516820879220900),(1541,522473088353935396),(1542,77380587498732848476881044),(1543,69826908086366),(1544,69825297129531),(1545,4280099542545291911236),(1546,105016044560416),(1547,9408979018054733668509),(1548,108312969494662),(1549,68723839295520),(1550,184668476852469765),(1551,54432000286740),(1552,9408893438114458386604),(1553,60480052568102),(1554,8523849790),(1555,968378385771700374),(1556,69827176611902),(1557,860257356004376670),(1558,743157717439127620),(1559,139652204585044),(1560,9408947493956987895931),(1561,63778855886916),(1562,572022031244574779),(1563,2150187984959095415146879673450502),(1564,14905446628855839596585),(1565,981902380337037398),(1566,522468140417458244),(1567,74357719596934553157623974),(1568,959372835784401053),(1569,531458844850053142),(1570,9261364528668149719208),(1571,139654889177183),(1572,9076798001593164415123),(1573,68725785231389),(1574,14942434715137905098818),(1575,14610393321811133169730),(1576,77078245480477032680317118),(1578,134153036538019),(1579,1130537659036631188),(1580,9445602263833278390417),(1581,9076798001593969721415),(1582,9076798001593969074199),(1583,1135007167897313334),(1584,815220258809544789),(1585,68726255427652),(1586,959366236432547868),(1587,869294244891959444),(1588,563013732344234075),(1589,562985690770808864),(1590,42041825443638678169279933591151755396),(1591,609136625549358428175966994566),(1592,75566571647580137365405724),(1593,76473782561661418051313829),(1594,77380661420849021262217422),(1595,1144032512986611838),(1596,66498484090639526938181777),(1597,1450092),(1598,1810464),(1599,906210194015744717419274641447),(1600,5302157344),(1601,522473088689479748),(1602,68726255534157),(1603,531481387455864864),(1604,463906499438460975),(1605,4353895502396998729735),(1607,9076667379610442653865),(1608,1031430430090764457),(1609,10773389459995748507652),(1610,6778675277),(1611,4612235521360849805365),(1612,131407277514886),(1613,14966907031),(1614,119859250946199),(1615,6174728224),(1616,571992890830938144),(1617,1098981675319574685),(1618,633902378470239620021729198242),(1619,55314960938444228576444456),(1620,9408839397120100843670),(1621,55531042029576),(1622,1044961020786016365),(1623,48362493633385411832897618),(1624,8523849757),(1625,131404995559591),(1626,9408979023553499766974),(1627,8117414157133615825029),(1628,64878099054671),(1629,8523669566),(1630,8523669569),(1631,5839167510),(1633,69824692879389),(1634,1058431682862882876),(1635,6912925764),(1636,51682885648406),(1637,73752887527039391577047172),(1638,76473782561666368001245357),(1639,572022030170832955),(1640,8670924581130732798076),(1641,7121298999746791473297),(1642,1040413),(1643,753751),(1644,959370086871089300),(1645,846776242526715989),(1646,756691059061342248),(1647,712736),(1648,712769),(1649,720662262109577349),(1650,572025878461734974),(1651,1148557007496159389),(1652,1022438075987951764),(1653,633902378470266619079974944941),(1654,633896029395852148002358796433),(1655,522473088689545252),(1656,743162665241452636),(1657,55531511914516),(1658,522469789684899860),(1659,531454995149799443),(1660,633896029395852145253445492884),(1661,34088551882774),(1662,631424986976139899957829845014),(1663,531472588476825619),(1664,36876591452319023630835765),(1665,770065),(1666,6174728221),(1667,8389320733),(1668,67),(1669,35737819324438),(1670,83017490423861),(1671,1031427680908943508),(1672,8523538499),(1673,35667591764654508822978615),(1674,4362526737),(1675,9076870068535266394247),(1676,292764215905853460),(1677,382841706011574301),(1678,382841706145816605),(1679,9445872506202152771741),(1680,13503584176538181550119),(1681,9335178530960543547549),(1682,10773348927599706152964),(1683,761196308023378065),(1684,6308986945),(1685,572025877991792695),(1686,130307430326444),(1687,4362584112),(1688,4362526768),(1689,604184865318429938479590047876),(1690,562982942461566996),(1691,671100120179580978),(1692,4353854987594686193683),(1693,118209647952019),(1694,8388845585),(1695,9003056070092773687460),(1696,9445602263832808652945),(1697,571992890830938160),(1698,7382507537),(1699,138554371571901),(1700,7382507561),(1701,869299194304921708),(1702,1062977070777794597),(1703,35737685065757),(1704,35738289143837),(1705,8818336396986193051784),(1706,4362584124),(1707,12818325564),(1708,9076622340864584368191),(1709,4362584081),(1710,770113),(1711,1107986124788383891),(1712,1736791),(1713,9335178535359059820592),(1715,752166015869927494),(1716,1148524020133838998),(1717,1040432131183288470),(1718,117110136520868),(1719,51682885648454),(1720,1139527816666603701),(1721,9335178535360133562461),(1722,1031423832416878740),(1723,1031424932129833108),(1724,9408884439712303276198),(1725,553978492321488944),(1726,14647174191377277050886),(1727,4362567728),(1728,810740302977540228),(1729,1031424932129874068),(1730,14362787959),(1731,954849442665644116),(1732,139654017433777),(1733,712789),(1734,1040435979809603750),(1735,1134992877668769808),(1736,9408911461862038323398),(1737,36876591452319023966339091),(1738,2576128490155799620174094440783916),(1739,15089819494550180372486),(1740,604186074354943536044875022504),(1741,9334917296341484306460),(1742,727944410211952903635519995910),(1743,1040457421293019305),(1744,122610379309262),(1745,1044935730676441223),(1746,563013730800533564),(1747,959366236768223379),(1748,423386197889835030),(1749,252559716987521837668862312452),(1750,5192923331761572821935160869372066),(1751,792726454291046533),(1752,73752924623204367514050724),(1753,73752924623204365970473093),(1754,262463237744553761983627837444),(1755,4612208486565254938669),(1756,16040902799),(1757,34088551882790),(1758,69824827367446),(1759,129204898422916),(1760,109407715909654),(1761,125906229543045),(1762,6912925718),(1763,1062977070777532485),(1764,770077),(1765,1139548161053302801),(1766,6174547997),(1767,9261364524271848161428),(1768,88515048620080),(1769,572024229798092855),(1770,130306356584580),(1771,631423777755100336306609701014),(1772,1153027620231053457),(1773,1144000075648450622),(1774,8388870173),(1775,73753182904656193365115084),(1776,17047404639),(1777,1826908),(1778,531481387455528967),(1779,8389378133),(1780,74357719601440899416244374),(1781,9076870067985376010409),(1782,8412679160296561352741),(1783,792726454291169425),(1784,792726454156722215),(1785,2150158272886700134584118252052486),(1786,19275834343267866352692088810019897350),(1787,69826371051582),(1788,262470492037476332790507159556),(1789,5839118404),(1790,4353927053983005065238),(1791,4280099517803394310164),(1792,17047535735),(1793,8744747577974843482260),(1794,118211661512887),(1795,4746561748331088951190638287765637),(1796,76773430936409219302653972),(1797,8523710543),(1798,8560329705974398263431),(1799,19949194611138482535448580),(1800,14610298740171107565634),(1801,69825095983166),(1802,5172633493308538258687149508755618),(1803,2150158272886700103058918511525892),(1804,68725785665601),(1805,9076870067985173766183),(1806,74357719596934552016576681),(1807,1108003718115508390),(1808,1153060608600219836),(1809,1099007517265797332),(1810,129207917781061),(1811,2535571103424878000936832075251758),(1812,1071983720276615337),(1813,1058452028123439230),(1814,563013730800648212),(1815,1040476),(1816,8670839014387214164055),(1817,8670839014383321538613),(1819,117661570228361),(1821,1630405),(1822,73753182900152593737392292),(1824,8781690634858912858120),(1825,454892702644117512),(1828,129204764188700),(1830,75566940595984507348697214),(1832,15772344404),(1833,720662262109503621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229c16f8a4d10d1 0x135c3248641092e 0x1514034887d0d2a 0x18c1de8c9b0822) (w 0x1d5a16fc42b1166 0x74c543874f0492 0x183c308863f0d72 0x3044384891d009a)) (q (w 0xe0c5a4870b1a86 0x167c14588910baa 0x1a5c1de854503e2 0x21f42e588bd0ce2) (w 0x2d2224bc4e900d2 0x10ba48ec8d10706 0xef422782df09c6 0x17843568e1c85bf))) (q (q (w 0x125c46849318bc6 0x178411985c31132 0x21a42f1823d103e 0x247224bc4e91262) (w 0x82c2df8d910d1e 0x24c44348497037e 0x1a443e85e30bc2 0xb7c1de854509d2)) (q (w 0xb7c48088c485bf 0x125e55284ca877b 0xcac19d833d18e1 0x245a274c5df0bca) (w 0x5ac643468f85a6 0xb7c462806910fa 0x18340e68a609203 0x22442ea8935131e)))) (q (q (q (w 0x245c22e89010932 0x160c169819d097e 0x15cc34986750b0e 0xcb419c82df118a) (w 0x1a443e84e9114e 0x13a60aa84da839b 0xc0a480c2b91499 0xce43b0491d821e)) (q (w 0x19541824a37865a 0x2aae3448594954b 0x2702629c7350f09 0x43c2b149c187f6) (w 0x2a52638c453089e 0x392254ac421020a 0x35c3bb4c8d82de 0xc0c638871e9983))) (q (q (w 0x17941c088690d52 0x276c1bb887d0bc2 0x1d6a412c069104a 0x146436a49db8e8e) (w 0x192426b4c718d6a 0x38764af84f29acb 0x38d6326865d05cd 0xef641283bd11a1)) (q (w 0x19cc42a84a3114d 0x1652251c66d0cea 0x178c2ef820b040a 0x22f434482b5077a) (w 0x1a411c82331522 0xb7c46283bd037e 0x1ec2336c4f51166 0x18c21848258ec2))))) (q (q (q (q (w 0x8cc10582b49c73 0x82e1de80690472 0x190c057818f05ad 0x147c19e86d91b4a) (w 0x1a2c3418855119a 0x229c339820b1c46 0x2be034887d0cda 0x73605781cd1179)) (q (w 0x1ca105c60d1269 0xf0421e873902e2 0x67424d81cd0012 0xfec20e858715f6) (w 0xa2c44885d503e2 0x15cc33688a70ce6 0x2bac3498a6108ea 0x2bc45e806910fa))) (q (q (w 0xef40df82df118a 0x6fc1458939107a 0x73605788bd077a 0x147c46686870de5) (w 0xb940618cf30a22 0x19b445385df0bca 0x73442a80af117a 0xf02057c3bd040a)) (q (w 0xa2c057832b12da 0x8cc15a806910fa 0x2ff2034c0690472 0x2be33d85e9032e) (w 0x15b20e6c6b30dad 0x5d43f742b58a9e 0xef61b087ee85bf 0x24d2336c54f0ad1)))) (q (q (q (w 0x10c24b6c5ed0bd6 0x14542b44a6180ba 0x29c62a78a7095f7 0x324e2c38c930b05) (w 0x331619583611989 0x1c0a71fc2bd05ad 0x30f2722c5530c26 0x1ccc61c4e478a32)) (q (w 0xfe4609856e9c93 0x393e1be8c349c97 0x1cba72ac38f1269 0xbec72bc75b038a) (w 0x396e34186f29cb3 0xa7c1dc4e5d86d2 0x39860e3888c9cbf 0x398e35b83350dad))) (q (q (w 0x10ba732c6110eb5 0xfec5de4e6780c2 0x1a2c2cd4e698ae6 0x189a735c8bd1236) (w 0x189a736c62b048e 0xaf418e4e6f88ba 0x39ce14989349ce3 0x234273ac339065a)) (q (w 0x1a0c2cd4e778aae 0x39aa73cc5e30bbe 0x1d5c3a74e6b87ea 0x39ee2f786268e9f) (w 0x74a73ec473086d 0x33141ec474f8e9e 0x17943548bd0998b 0x157415b4bd18bc2)))))) (q (q (q (q (q (w 0x10ec20c88c4856f 0x36fc54c88a69cff 0xeea54cc2c5158e 0xddc47e4ac782ae) (w 0x3a0654f88cc9b7f 0x2344741c29f1315 0x35c44748cd09d0b 0xb14364868706c6)) (q (w 0x1c8c7188cc499a3 0x23440348cd1119a 0x5860b08868998b 0x1a54742887d198a) (w 0x2312662c83d11a2 0xb1454c8d6b197a 0x1a540b08cc511a2 0x22c27b416191a2))) (q (q (w 0x1334662816110fa 0x294431f85aa82c3 0x281c4534a998c12 0x5941b487ee998b) (w 0xf5c1ef856d0e46 0x1a468187d102f2 0x338443e88d10a9e 0x144472e802e9ae3)) (q (w 0x8cc33684930ba6 0x177c22784490bca 0x16fc02d817900d2 0x1f4446286ad0b92) (w 0x267c2088d03161e 0xddc71988e7119a 0x178458c88691ae2 0x23442a785e3089e)))) (q (q (q (w 0x338443e816110aa 0x24c44b288c482c3 0xebc473899f0822 0x8e40b08d7106ee) (w 0x586468854f047a 0x271a498ccc50fdd 0x338443e4cc582d6 0x35c42b18bd09ae3)) (q (w 0x5842668453089e 0xbcc6e088989c63 0x8f440f8233037e 0x23e45264dc18bc6) (w 0x15ba526c5510206 0x37044624e338a46 0x223447c82f9038e 0x370634a85510206))) (q (q (w 0x39760b08e3110d2 0x229c65fc103197d 0x35c472e883d0116 0x35c6718886910aa) (w 0x20f272ec1050e5d 0x58471888691b82 0x38c452688689b83 0x3a1e081888c9d0b)) (q (w 0x19c71b88991cfd 0x8cc74381bf042e 0x178c227823d103e 0x37040b084cd00d2) (w 0x21a415d82d7031e 0x37066b886751c62 0x113c2f085630e35 0xb7c1eb4e3788a6))))) (q (q (q (q (w 0x23346e0832b0692 0x21f46df8e370e42 0x58426680691d0a 0x5866b88e3110d2) (w 0x16aa16fc1cf1529 0x58254ac26904e2 0x254c46641618aa2 0x43c6ab85069ae3)) (q (w 0x36fe0b088b30d5e 0x15b26bfc29f1afd 0x1f40918dc182be 0x77416c87770186) (w 0xc1c18182b9059a 0x43c2518d7f107a 0x21540b088b30d5e 0x36fe43e83771b7e))) (q (q (w 0x36fe6df8d5510f9 0x21a4718c3811aa9 0xb5a6dfc87d1b7e 0xaec1dc89a503e6) (w 0x13d401a840c9c6f 0x370401ac4490246 0x63c0cb88bd0b36 0x177c16c82d70186)) (q (w 0x19540b088b30bc6 0x309c18388550572 0x22cc251810f0d5e 0xf5a251c83d02c2) (w 0x1a40af816d077a 0x162c3f743bd8ada 0xd84742c8a71cff 0x1f440bc83d709ea)))) (q (q (q (w 0x5844598069077a 0xe440aa8e589d13 0x22442ea80c90716 0x22cc72882bb0d2e) (w 0x15b442a883d02c2 0x172272cc3771d12 0x1a9c38f88c509e2 0x2da417d88d1038e)) (q (w 0x17842f280f707aa 0x1a5c41e85e30472 0x64472c43d590d2 0xaec4b482d7032a) (w 0x21a474488550cea 0x20f46df83770946 0x1dac7358da489e3 0x1f440bc83d714b6))) (q (q (w 0x22c4538673077a 0x178c2ef823d0472 0x36fc278837700d2 0x5d427a8930877b) (w 0xb64061812302be 0x77415c894500fa 0x43c3578303060e 0x13c40b088b306ee)) (q (w 0xef442a86751b7e 0x1fc68187d09263 0x57c5b4c12314b7 0x5e46934e598186) (w 0x39642b64d278fa2 0x6fc03e82169cb3 0x43408482fb0eee 0x396434b806901ee))))))) (q (q (q (q (q (q (w 0xaec4b482d7031e 0x584459893110d2 0xef442a867509e2 0x13c67448dbe877b) (w 0xe846688e8111a1 0x24c627883bd1b7e 0x6fc0e38e411189 0x58445985e30bc2)) (q (w 0x2dac28f86d899a3 0xbdc5a4864311a2 0x16dc0914e6b8d2e 0x17243e8842b02f2) (w 0x231403380710d56 0x39ac0df81c719a2 0x21a41de85e30bc2 0x5844598dbf1262))) (q (q (w 0x22cc27a88a70ce6 0x17dc3af4e6b82c2 0x2b4439986d7117a 0x7040e28b6b003e) (w 0x1ddc15c82c10586 0xc8417a83af0b6e 0x434084862f05f2 0x8f411c8e6b01ee)) (q (w 0x58445988910baa 0x21a434b84f1077a 0x18be41e89311b7e 0x85c2908cf31235) (w 0x30c071811f0fde 0x246e034823d0472 0x57c0ba8a070fdd 0x171c712843c9cd7)))) (q (q (q (w 0x19c03e80790eee 0x2bdc0b687d09d03 0x246c3f7808d140e 0x48c07380e30b6e) (w 0x1a422482331d02 0x3a2e04588a71cd6 0xb9427283c70e29 0x16dc3bb86a70356)) (q (w 0x3a2c0868109075e 0x179427889310c5e 0x22cc11e82390bc2 0x3902278cdbf02c2) (w 0xb5c0df88c503ea 0x1a5c15d89a50986 0x58445985e30bc2 0xf34710462f8cea))) (q (q (w 0x22f473c8035078a 0xb5c061818f032e 0x2a7c46689ff05b2 0x21a425183a111a2) (w 0x36fc0b088b30c5e 0x215441e8675077a 0x18bc43443c589e2 0x22cc41e83c5021e)) (q (w 0x13c442a83bd02c2 0x27fc7158306878b 0x340c69344a38572 0x22f42908cf28c5f) (w 0x3a42cd87ef114e 0x19544a2803f01c2 0x177c181830703ba 0x1cfa498c6af0bc6))))) (q (q (q (q (w 0x38e404c84f3006e 0x1fc10b81df00b6 0x159468187d102f2 0x113c40f89310742) (w 0x18bc357806908a6 0x19d472c82dd031e 0x85a01bc6af0946 0xb5c0df818f14b6)) (q (w 0x21a434b82bb134a 0x5844598069006e 0x13c442a8675077a 0x21a201bcdbf078a) (w 0xdc07b810f19f6 0x21541de81611166 0x12545d4403789e2 0xef62ef85e50ca6))) (q (q (w 0x26fa1e2c3810985 0x128e0cb83fb0c66 0x26f2278c5110ad1 0x7742ba82170572) (w 0x15d603c867500d2 0x3a12317cd5d10f9 0x21a2319c0eb01c6 0x6ec668868b17ce)) (q (w 0x48c033803303fe 0x63c41e82331cd6 0x18cc01b832b05ca 0x5844598e510c5e) (w 0x18cc745862e8c67 0xebc3b58b6a8c67 0x22f427a8e89114e 0x16dc3bb82e5036e)))) (q (q (q (w 0x18cc087810d0212 0x584459823d0472 0x18ce31780370656 0xef43bb842b09e5) (w 0x1cfe06180e101ae 0x10f427984b90779 0x19c21d84110ad2 0x2594462873f0246)) (q (w 0x239c46689bb0fde 0xe844688565153e 0x1abc73583d706ee 0x22cc0348453089e) (w 0x18bc01b832b02c2 0xef631988550cea 0x1da446883930e59 0x1754466834f0e42))) (q (q (w 0x396c466473f8762 0x17943f785410692 0xcac2ef84530892 0x229e126862c903f) (w 0x15a4290873f0532 0x1a41bb83dd0622 0x18bc73580370656 0x12e42b4473f9bce)) (q (w 0x17244888411086e 0x334446281f50d56 0x1cfc4d284c3037e 0x58445985e30bc2) (w 0x21541de88690d2e 0x22cc41e8e510c66 0xddc1ea473f82c2 0x21a434b80f705f2)))))) (q (q (q (q (q (w 0x43c43482bb021e 0x21540b088b30e7e 0x35c73f43d58c66 0x63c10b80790eee) (w 0x1a40618daf1222 0xddc4d281bf16d2 0x1a5c0348e6b07ae 0xdc19583bd10d2)) (q (w 0x18bc1ea863310aa 0xef60b088b31ca2 0xbe41bb8e6b07ad 0x18bc01b832b00d2) (w 0x21a415d869701ee 0x58445983bd021e 0x22cc728863310aa 0xddc662403782c2))) (q (q (w 0x58445986af0a0e 0x1a9c73b43bd907a 0x179425582c90cd6 0xdc0b088b30bc6) (w 0x18be1fd890c87ab 0xff40698e0f16f9 0x155c72646338976 0x224431984bc8e7f)) (q (w 0xbda319c6970ce6 0x190c1908633009a 0xdbc46686d91016 0xeec0b785670fde) (w 0x215433980370656 0x48a319c3810d2e 0x334403381f71ba2 0x1bc724490d8702)))) (q (q (q (w 0x7ec16082c300d6 0x63c48682f703fe 0x1a5c44885d505ca 0x24143f745d58702) (w 0x18cc2ea80e3191a 0x20f442a83bd10d2 0x19a427943bd90fa 0x17941bb873e8bab)) (q (w 0x1abc01b85450bc2 0x3302319c1611166 0x5c414e473f81c2 0x20f43198cc4853b) (w 0x19244dd463390fa 0x10ac2e448919a36 0x2434462873f0d56 0xe044d284c3037e))) (q (q (w 0x1fbc31988690d2e 0x178443e83bd1122 0x20f40b088b30bc6 0x1ddc02b84f2877b) (w 0xba41ea865d0cd2 0xb9455381bb0d16 0x5d41b080e30246 0x15140b088b30466)) (q (w 0x57c2b741bb806e 0x17842f28bdc87ab 0xdc2a281611166 0xdc2f0ce770987) (w 0x18ce0b2856e8bcb 0x6ec3f788c58a42 0x2f4473b41bb877a 0x5f4668490d8a8a))))) (q (q (q (q (w 0x179434b8377134a 0x6ec42a883d02ea 0xdc1de890d10d2 0x65c40f88bc82fb) (w 0x1fbc067891105b2 0x243443482bb02fa 0x19cc1de81bb10aa 0x394441e80370962)) (q (w 0xea20bec1611166 0x15bc261851f1ae2 0x48c0af855711a2 0x8f411c80e31d02) (w 0x1cfa0ddc17d006e 0x31f21dec0c30aea 0x2243e8814b02e2 0x8cc091807d00fe))) (q (q (w 0xddc59b45758892 0x1f442ab88d10986 0x179601b815f02e6 0x35541bb8bb31289) (w 0x48c2ba807d0656 0x22cc35783bd0bca 0x17821dec17d02c2 0xdc11e82390752)) (q (w 0x6ec42a83bd0473 0x373443e41bb90fa 0x6ee0dd87ef0a42 0x38c1dece810245) (w 0x15d60be81bb02ea 0x85c1bb81bf1349 0x2444195818f07ae 0x21a434b82bb05b2)))) (q (q (q (w 0x30c39f8079121a 0x17860ba803700d2 0x193471182130b35 0x10441fd84f3117a) (w 0x1ddc255843b087a 0x48c033807d00f2 0x15d442a85e1006a 0x22cc2f185df02ea)) (q (w 0x12c401b854502c2 0xd60be81bb0ce6 0x246c2b78af7102d 0x1fbc290817d00d2) (w 0x1124073808d0b6e 0x1a608e80350466 0x5f403483d50779 0x1a601a87ef0a42))) (q (q (w 0x5f60dd890d006d 0xb6448b881f1c49 0x148425886730576 0x1fbc0348855019e) (w 0x5f44344035806a 0x5844598e51006a 0x327439f8146806b 0x2e941e683c7047a)) (q (w 0x43408487770a8a 0x8e42298449089e 0x155c46884c3021e 0xdc0b088b3006a) (w 0x1a431987ee80d3 0x2334258851f0a7e 0x1ddc2a28ba50e42 0x1124227810d0212)))))))) (q (q (q (q (q (q (q (w 0xdc2ab88d108a6 0x22cc01a810f0472 0x5844598e5102c2 0xde068872e806b) (w 0x18aa034c4750c55 0xac101416188f2 0x6ee082873482fb 0x8ce2008c130975)) (q (w 0x156c26b8475121d 0x8f61b18d9a8473 0x1fcc3ef8af10fc1 0x80c13181d4877b) (w 0x1440ff43cd83fe 0x113e34a8aba8893 0x114e37986b10e05 0x7fa261c6b70dad))) (q (q (w 0x15d60e383c91a4a 0x16de0ff8d250401 0xc2435686a91191 0xd3c115876c8bbf) (w 0xb522f1c2450bc3 0x2ba22f2c3390336 0xd416285df0312 0x38c1b08b548e7f)) (q (w 0x19cc1fd84be8edb 0x16862d0864a8eef 0x2ce23e8c0e312a5 0x216c34580e3058a) (w 0x200c43b8881077a 0x130a1dec035108a 0x17e431347ef8662 0x35a4421481f8532)))) (q (q (q (w 0xa7c5bb483d90b2 0x1f843e8885a90ab 0x35f43ad486990fe 0x5f6012817c90fb) (w 0x1db2434c8691089 0x22ce3f8876d82ea 0x259245ec3a1060d 0x1712466ca9915be)) (q (w 0x24cc1ed48d183d2 0x30ac183490d8dde 0x8fa48dc6570d62 0xc241cd839f0312) (w 0x30b2498c035060e 0x24ce3788c0d0bce 0x207e23a881f0c55 0x80a4a2c0211839))) (q (q (w 0x25824a9c021004e 0x176c3254a5b858a 0x11d43134abb8bba 0x2da635d8bac9673) (w 0x27c25b5c6110e11 0xe3466749f187f6 0xaec0c8859c974b 0x2ea625884f68b3b)) (q (w 0x15b22cec1970b39 0xc443834bad82aa 0x1aa445e4bd18d76 0x30363c48182917b) (w 0x192a609c4130832 0x1aa41864c1d8306 0x1f7c1b4885a985b 0x32941d08802991b))))) (q (q (q (q (w 0x329601a86a91416 0xd41d0880312ad 0xa64148875a9983 0x349622e85f899a3) (w 0x38fa693ccc11859 0x1d540ea4d71866a 0x35f620984190882 0x24426cdc1f50879)) (q (w 0x192a6d7c0d1032a 0x1b5218dc2f70636 0x305c42c4dbf8c86 0x137402584489ba3) (w 0x4a406044498202 0x4a622d862c8183 0x11026c0c0391b01 0xe845d341298252))) (q (q (w 0x218c43b8e218d52 0x389603382009c47 0x38ae0c8834505a9 0x29d271fc0fd09b9) (w 0xbec17c81c70dfa 0x29d63398e2c8dfb 0x38b635483a10e31 0x3072720c1c70b5d)) (q (w 0x1eb237cc6f90c12 0x1af47164c1d8216 0x1c8442c8843108a 0x2df2724c859108a) (w 0x940ff4b7d81fa 0x393667f87350056 0x2392728c29f0c59 0xd411f48e5806a)))) (q (q (q (w 0x1eee01a87ba847f 0x26a2404c0351011 0xd44f649a9806a 0x264e01a899293db) (w 0x29724f5c03513d5 0xd44244a5d806a 0x29e601a8a789093 0x255a4a6c0351299)) (q (w 0xd457e4957806a 0x265601a899495fb 0x2ba256ac03515a9 0xd45254ae9806a) (w 0x2c7e01a8b1e9497 0x2a72008c0350021 0xd44a54a9d806a 0x2d8e01a8b629297))) (q (q (w 0x6a00bc035002d 0xd4400401b806a 0x20c601a88309003 0x33b267cc03519f1) (w 0xd46d64ced806a 0x249e01a89269b5b 0x3852610c0351841 0xd47034e15806a)) (q (w 0x278601a89e09c0f 0xc6a01ac0351369 0x2f5c465431b8582 0x2f5e12581a2936b) (w 0x18b272cc9eb05c9 0x396e31386170522 0x2f62735cbd703f5 0xd845f34bd98d6e)))))) (q (q (q (q (q (w 0xf5a73bc86d0fe6 0x444024e798516 0x3a0634588e89cff 0x2412742c37f0ebd) (w 0x348452b4e8982de 0x232c3c487af038e 0x3a2e55187b69a43 0x17a45ab8a6b0db9)) (q (w 0x2f163968bc49d1b 0x215a747c38b1269 0x380c3014e499c92 0x380e0a586f308da) (w 0x3a46008801b0f6d 0xdbc35e86871c05 0xf841af88e49c07 0x23941ed4e9387be))) (q (q (w 0x3a4c15382ad13d6 0xf841b288e49d27 0x5c73f4e9587be 0xab44724e7f8036) (w 0x205274bc3db07c2 0x35d60c581871aea 0x3c00a81891d15 0x249a745c0190316)) (q (w 0xb9417487bb058e 0x1eee343836318aa 0x3a66008801b0f35 0x3a6e472892707bd) (w 0x1c8474b836706ae 0xf6c1cd892686af 0x19344924e9d87c2 0x36765fc8d9c924b)))) (q (q (q (w 0x1b7274fc0810085 0x190c16b4ea1867a 0x34fe2e58d3e9d47 0xb5c6fa82430771) (w 0xcb419c875e9d4b 0x3aa61a187da9d4f 0x1372755cea30db1 0x61c1754ead8836)) (q (w 0x21c3014eaf8316 0x3ac60a586f3010a 0x3ab2759c6070e35 0xa2c5c54ead820a) (w 0x3ade5d586ea9d6b 0x11ea75cc3310775 0x11ee1d3895713da 0x3a5c1aa83651d35))) (q (q (w 0x3a6e1bd893486ab 0x682418ce8b1061 0x367c43c4ebb8e86 0x20ac710882c9d7b) (w 0x6b44ef4ebf907e 0x367c4644ec18d16 0x1bcc23680889d87 0xb9433181a51d62)) (q (w 0x11b66518d0f0296 0x2e7201ac9570069 0x5c00e4ca38a6a 0x1ffa762c0110036) (w 0x1ffe0c5818912c2 0x35124b0cc1d10d5 0xb346b54c1d8c0e 0x3a6600b8e989d8f))))) (q (q (q (q (w 0x2eea748c0171d21 0xe6c11f4ec981ae 0x3b3629087f29d97 0xefa767c60d0c55) (w 0x74a768c37f0526 0x1a1c2364ed384d2 0x77c6c6446d91b2 0x1fc460187de91b3)) (q (w 0x3b5e194823e9dab 0x85a765c39f1d95 0x210a76cc1d900f2 0xff470b4edb8206) (w 0x137402384389c2f 0x29b46f54edd8836 0x18a26f5c6ad1b3e 0x92c3164edf8c22))) (q (q (w 0x3b8e3a8878a9dc3 0x1c2431583771cf1 0x29e41538a5c9cf3 0x171274ec1751d3a) (w 0x29b42e04aed95da 0x3b9e1d38dac9dcb 0x84774c0290879 0x27dc4988ada9dd7)) (q (w 0x9345e24eed858a 0x323c4f54eef84e2 0x3bc62a28ae2991f 0x323a779c5710b89) (w 0x6a44fe4c8f858a 0x2a161b78a8493fb 0xf5a77ac5fd047d 0x1e43d64ef782ee)))) (q (q (q (w 0x37542ca4ef980fa 0x27b41724efb8b32 0x1cbc7084efd81c6 0x3c0629089ce9dff) (w 0xb941ad83631659 0x74a596c2eb0cba 0xfc6ea4f039302 0x16aa6eac5990b2a)) (q (w 0x389a782c60d0396 0x19e425d4e278bde 0x2a1e31f8a869e0f 0x2112784c6071755) (w 0x36aa785c7dd06d2 0x140c2a04f0d9302 0x343c55e8dd49e1f 0x1eec08e8e969e23))) (q (q (w 0xa4c76f47bb86c6 0x32b61fa8cac9d2f 0x37e276fc619085d 0xac3eb4f138836) (w 0x3c5e53483ee9e2b 0x24d20f7c27503dd 0x2fc213ac5290a32 0xc2228cc9270796)) (q (w 0x66c49a4f19820e 0x5d452e83e09e37 0x36743a88e109e3b 0xb760c782dc9e3f) (w 0x37e21aac17506a9 0x36d2210c421083e 0xaa411f4db5839e 0x276c0d04f21855e))))))) (q (q (q (q (q (q (w 0x3c963a287389e47 0x3a12793c2a30c59 0xe244b24e8586f2 0x3cae12485e09e53) (w 0x1fca46bc69b11ad 0x14f46514f2d819e 0x16760ca859c9947 0x50a797c2771295)) (q (w 0x3dc4664f318072 0x2392466c69b09b6 0x3cd638c8f33886a 0x1c5a79bc369120d) (w 0x1f6457e88e50c36 0x1af41b383690fd6 0x3cee038843a9e73 0x1af438b848d16c1))) (q (q (w 0x80c3a88cd096c3 0xf9470b4f3d879a 0x3cfe14083029c2f 0x21c27a0ce2b1129) (w 0x23924adc2d512b6 0x25d448c83db04a6 0x2cf27a1c36902ea 0xa043104b3d8d3e)) (q (w 0x34063408d009e8b 0x2a1a7a3c2550371 0x1c2438386110c1e 0x186c0c24a8796d2) (w 0x3d2e30d85c09e93 0x3d22772cee50b89 0x3d2657e836711ca 0x3d2a788c1ad1e21)))) (q (q (q (w 0x3d2e352823f13c2 0x16526f4c6ad1bd1 0x1bca7a6cd9904aa 0x282a7a7c6bf0a6a) (w 0x1ccc7534a0b8c42 0x3bd63608ef49ea3 0x3d4e2fd853d0dd5 0x1bc27aac59d05ad)) (q (w 0x3bd64d486ef1dea 0x1bc2505cb611415 0x3d5e4d4823f0c02 0x10ea7acc1730245) (w 0xa4c7534f5b80d6 0x3d7e30d80069ebb 0xb5a105c60b0415 0x3844fd4f618322))) (q (q (w 0x1426284813493f7 0x142e05f850b095d 0x32a26c3c0e51b0d 0xb146e14ca98abe) (w 0x27be34589ee9b87 0x243a67fc6a319fd 0x19bc4db4f638d22 0x2df63518b7c936f)) (q (w 0x263a7a9c6831ea5 0x3424069498f87d2 0x2b1633f8ac481a7 0x38525afc69f16bd) (w 0x34247074e158d52 0x39063508e409c1f 0x28ca39fc6f70e7d 0x1a647224a338cf6))))) (q (q (q (q (w 0x2a0e33b8a829c8b 0x325a418c2f11061 0x19ec7504c978cf6 0x3ab63518eac9d43) (w 0x3ce2782c6a11e09 0x155c6814f398e42 0x3bd63418ef49ecb 0x36da6d2c6791b49)) (q (w 0x1a044e84db78cf6 0x2aa634f8aa893a3 0x2862703c00f1c0d 0x1a745a44a198cf6) (w 0xb7e35182de9ecf 0x3d0a1f5c3eb1825 0x175c7134c138e42 0x25b62eb896c9c4f))) (q (q (w 0x2a62210c3e70841 0x1a2c7884a998d32 0x82e2ec820a9e23 0x27927a1c66f0db1) (w 0x19f42c349e58396 0x246e331891a9ed3 0x11b2119c67d0465 0x106c6be446d86de)) (q (w 0x1be637f86f89afb 0x3a32094c3e50251 0x1b444bc43e58ce2 0x1635180048da3) (w 0x37237fc8971a41 0x34b206ec68706de 0x19a4265859104b2 0x14ec17486630de6)))) (q (q (q (w 0xdbc07882e50d0e 0x25264f789488b23 0x28624bcc1791c0d 0x176c1f549ef8692) (w 0x279635089e487d7 0x35f23ddc7210f75 0x2ddc0944a1987ce 0x1b462eb86d08253)) (q (w 0x2dde1b780e31249 0xf82690c377144d 0xc32114c6ed0452 0x2462696c6570cc6) (w 0x209430b4b9b9736 0x35f670b84be904b 0x299e343835b14cd 0x1faa703c0cf0fbd))) (q (q (w 0x33c3f44e8d819e 0x3db6120875a9ed7 0x3dbe14d82930ec1 0x196632c8667060d) (w 0x1a1c4ca8b8f047d 0x199c1658f4a971f 0x3d2e0ef89571b1a 0x37d26f5c2851bd5)) (q (w 0x256a7b8c225065a 0x674449495b832e 0x179633f85e505aa 0x2d820eac04903a9) (w 0x14ec68f4f738742 0x3dd67a489069a3f 0x252e1ee82ab1295 0x1a1435e8b1511fd)))))) (q (q (q (q (q (w 0x1f6429d879e962b 0x3dde00c800f002a 0xeec16c83771435 0x3de615e82da9437) (w 0x79411f4f7b9e7a 0x1da4138872c9efb 0x2f441a789ff08a6 0xb5416d85e70bda)) (q (w 0x1da6364819710e2 0x3d761dd8f5d077d 0x52a7bfc1950799 0x18b27c0c08101de) (w 0x3e161258f838486 0x3cbe1ed8f2f07c1 0x38f27c3c277047d 0x14dc7624e3d8aee))) (q (q (w 0xfbc57f4f898a62 0x37ac7144aff87e6 0x179675385e49bd7 0xcfe197833f0ebd) (w 0x3e2e2278b6f0881 0xd1619983450ebd 0x67456283ff128d 0x224c3088f8a928f)) (q (w 0xb5415f819b0e6a 0x32543c54f8b85b2 0x3e3626d8b2f093a 0x358a7c7c54f08ee) (w 0xb626b1c32b076e 0x199c6c64f91857a 0x104430383770b92 0x136c26c850f11ce)))) (q (q (q (w 0x19fc6ff4f938d5a 0x2c6e19c8b1a9bff 0x41417d805109b1 0x39bc52b4f958d46) (w 0x1ac454b8a089cdf 0x30ac34d865f0cc6 0x2452504c6b10d36 0x367c71484110c0e)) (q (w 0x6c1f649158d36 0x102c2038455002e 0x10ec1fc8f12952f 0x103c6e74c2b887a) (w 0x3c4e3bc8404881f 0x28227cbc0f715bd 0x6440024f9983ca 0x21c2074005832e))) (q (q (w 0x1a140a58f811d62 0xaec002440f8a76 0x4ac00d40059a12 0x110c22385628257) (w 0x3ac624e84da8ac7 0x181c75b4f818ab2 0x3e6e39e80d49d6f 0x39927cecd090e52)) (q (w 0x3344316862b0be6 0x40459745f38f16 0x9c16b4e658e5e 0x34e27d0cf9d1f3f) (w 0x7044d24d39893e 0xa7c6a74fa38726 0x3e9654084d69a9f 0x1c22763c1071d8d))))) (q (q (q (q (w 0x17ca7d2c8e71f4a 0x3e9e26d849d165e 0x34663db8d190039 0x1d827d4c8fd10d9) (w 0x2df469c86fd04d2 0x167424f80fd19fe 0x92415d867512ee 0x2e8a37ec91112d2)) (q (w 0xaec37e8ba3820a 0x134439986f88dfb 0x2f4417c8b7d038a 0x1bf41c68b21186a) (w 0x19d44888977032a 0x290c5a544d18576 0x2d3237ec1970df3 0x256c4478a438186))) (q (q (w 0x3b2c4044b7d8d0a 0x31406587329f57 0x1c41014345868a 0x297e2f38a5e9f5b) (w 0x3ebe072853b14e5 0x3dca7d8c2bb1695 0xe443a74f738d52 0x2b9e15d8ae69f67)) (q (w 0x3ed632d86690609 0x256a730c1031cc1 0x290c3c84fb78186 0x125432284969487) (w 0x3ee60d282e6892f 0x3eee11682310751 0x3e8c4888ba30689 0x36a27dec69b0576)))) (q (q (q (w 0xba27dfc103072a 0x2d344994fc181d6 0x2d3631a84969267 0x3f0e0cc83ff0b0d) (w 0x61c0c5836305cd 0x79c21485c89f8b 0x181c65a44298c3a 0x30c265865b16be)) (q (w 0x132a7e3c68512d2 0xa2c7124fc98cb6 0x3f2e22a83f09c4b 0x178e7ce85e312a5) (w 0x3e8c7de8bd11a72 0xaec5d189030a9e 0x1bc0164fbd8d2a 0x1e2c397819907fe))) (q (q (w 0x4ec28b84130836 0x15a45bc8525027a 0x4f6292856e805b 0x23fc19585e70df1) (w 0x1af40cb86850dde 0x2ff40f98c228df3 0x5943f94fcd8ce2 0x34e41c68f549f9f)) (q (w 0x16727aac2bb1746 0x3d5416b8ba3199e 0x333e60782bb1a72 0x1f827aac1650fb1) (w 0x5fc75f4fd182ca 0x23947ba88391f8e 0x1fdc41688411052 0xcac34286c9106e))))))))) (q (q (q (q (q (q (q (q (w 0x3afe12d860308ca 0x25a465a80c31f91 0x329443b886311ca 0x189a37cc6850df2) (w 0x230437c8fc78c0e 0x179c19586fd102a 0x180e12d860308ca 0x2144652834d1085)) (q (w 0x1a143fd88451eea 0x3f34314434d90b2 0x3dd4428834d0c0e 0x213c42287fb10b2) (w 0x2d043428ebf0c06 0x1f6a1a6c25b0bce 0x20b41b486f982ca 0xda40b287dc9d7f))) (q (q (w 0x3afc3018fc9908a 0x7ea1a6cb41069a 0xd320eac20303aa 0x5943f4434d856a) (w 0xcac37e887706d2 0x179c1a68ebf1f92 0x2df442c434d9682 0x10ba301c8c11082)) (q (w 0x174c2e085bf03ce 0x294457e883903cf 0x1bf626687f7105a 0x198419582b50c05) (w 0x23fc34286eb1f93 0x2a2c57e4fd3869a 0x2df4431881510ee 0x2bf2545c32b199e)))) (q (q (q (w 0x21143fd8b3103ce 0x1bf47e9815f1516 0x153c68887030c0e 0x197c33086b10c06) (w 0x23fc37589670cae 0x1a142668b41069a 0x21e20f3c32b0d2a 0x181c30d86291f9a)) (q (w 0x15b4075802c869b 0x329442d85511a72 0x220447f85e7069a 0x21ec43786950d0a) (w 0xb643b8803171e 0xb41a6c1650569 0xd8c11e836d105a 0x174c2df402d83ce))) (q (q (w 0x2d8c048802f08fe 0x57c0b687bf005f 0x2bf441c87db0ada 0x20b45288d1f06ce) (w 0x2462a784430fee 0x110c58b86bd1f91 0xbc3e041e78d0a 0xd9c57e87dd02da)) (q (w 0x21143fd8b311a3e 0x2440f3815f1516 0x153c68887030c0e 0xcac34a8b410c06) (w 0x198c330865f0cae 0x1b8c35e86c10d62 0xbe3428443162e 0xd8c11e834d1101))))) (q (q (q (q (w 0x110c58b86bd005e 0x28c2016c685005a 0x55447c402f8a8a 0xb2048cb4b13fe) (w 0x1444682402d8a86 0x79e67389070fb6 0x5e44a546038d0a 0x5b47d787da8caf)) (q (w 0x195c3df856d02be 0x1c1c1bb87f70d0a 0x1a5434286ef0d62 0x13343018a1d1082) (w 0x14ec37c856a8caf 0x180c50e86570a22 0x256a301c4cd105a 0x216232bc6851486))) (q (q (w 0x198433186571f82 0x1bc437788c10bce 0x8a2375c685120e 0x3f3c0af86850d7a) (w 0x14ec28885510ad6 0x1bae30186eb0a6e 0x144429d8d050fc1 0x1bac44086bd0dde)) (q (w 0x57c48646eb8d0a 0x1a142a78695056a 0x19b237cc02d0dd6 0x1bac37c86fd8a22) (w 0x3ac49946f9805a 0x179c3308657108a 0x19c434286f10dde 0x3f442b5465790ee)))) (q (q (q (w 0x1be432b85110a76 0xb430186eb0a9e 0xc3c49a402d99c2 0xf9c1f484d68c07) (w 0x1aa46608b6087cf 0x71c67f8f9c8caf 0x1bae34a82bb1746 0xda479c86a50fd5)) (q (w 0x25a44a286ea8df3 0x8f478546eb838e 0x24ce75f8cde847b 0x25a44b3c13b0ad1) (w 0x362c37586f89463 0x348438d46eb8656 0x18b430382670c2e 0x15142a687af0c4e))) (q (q (w 0x240c0628a310e66 0x65434a8ba312d2 0x1be633a82bb05ae 0x1544481cd391f39) (w 0xb5c5d181950df2 0x1a546c582bb12d2 0x19d447f85e70656 0x225402784d68df3)) (q (w 0x1764133864911f2 0x189c31682d91c56 0x179c2b483e70276 0x20c4646489591fe) (w 0x15440af832b112a 0x216c7e38ca4912b 0x1a5433a86f9112a 0x1be647f85e7162a)))))) (q (q (q (q (q (w 0x1be444ac1650479 0x22041b48fce8df3 0x59437546f98df2 0x3e2432b8c8c8dd7) (w 0x14ec1b386eb02ca 0x3f3c44a853b1fa2 0x24cc66f86f90a76 0x20b40f388408caf)) (q (w 0x31ec1ee41e78d0a 0x5947bb8f3307bb 0x1bbc48c85e71b16 0x3f440af86850d7a) (w 0x14ec288802d193e 0x195c34286bd0dde 0x1be6565862c8dd7 0x252c1bb8ecb1f51))) (q (q (w 0x1bc42f385fd0df2 0x14ec7e74933904e 0x24ce0af86851266 0x24cc42c89491f9d) (w 0x79c375888119be 0x1f6a0f3c02d0cae 0x195e4168369069a 0x88a375c2ab1bb1)) (q (w 0x3b2c375493383ca 0xda40b28817191a 0x3d54375cafd06ce 0x1a5433a8d11199e) (w 0x22541b4832b0a9e 0x252e0f382b50cae 0x28c652886411199 0x7945048eb70b91)))) (q (q (q (w 0x106443c85770d5a 0x3bd40728b790822 0x1a140b287e10a76 0x216c401854f0d2a) (w 0x153c34a8675199e 0x252c15a886f0656 0x195e01681e70cae 0x132c0df865b0b91)) (q (w 0x1bc21e83f51c9a 0x181c43c872f0aee 0x110420884190836 0x11dc5bc8a570f16) (w 0x15a428885250a2e 0x3ac43d886f0af6 0x2252437c54f1a72 0x195e0f382b50cae))) (q (q (w 0x2256528864111ad 0x333c26882d31f79 0x1a542a78c0f1a22 0xad40f342d38cea) (w 0x13460f48d8c856b 0x153c33685111219 0x24360b287de91af 0x57c34a868511ad)) (q (w 0x252e0e38a9891af 0xad432b88d703cd 0x235e62a87fa856b 0x21144a4886f0fc1) (w 0x21e47cc885b05a6 0x1ac43608a51047e 0x1b2437886ef0bfa 0x153c34a86851b16))))) (q (q (q (q (w 0x14ec7e846c19006 0x20b42a7856d0d82 0xb40f38657056a 0x8ac3b9402d99c2) (w 0x8ae07584ca83cf 0x250c46684d30a1d 0x24cc57e42b58c12 0x28746e4450f878e)) (q (w 0xb44168721099a 0x348c3308bd48caf 0x3940ba8a490296 0x1b061b4853b0d0a) (w 0x195e41686570fb6 0xf041dd829b1d09 0x195e67086568ee7 0x21be29d80f11c05))) (q (q (w 0x233659780fb1cc9 0x384a297c7870a5d 0x1d4091478782aa 0x3e740378f3c9267) (w 0x125c26d8449014e 0x1a146c587690186 0x2f4437e81970fda 0x1fac287856d0122)) (q (w 0x1b2416987df056a 0x1fcc33886951b16 0x3b52048c7d90e42 0x2443ee892314ca) (w 0x1b2439086c10fe6 0xffc21e40919b16 0x240c4bb42b580de 0x7946bc44978d2a)))) (q (q (q (w 0x240e5248d228ed3 0x125c42d87691352 0x106c20c8879056a 0x174c4228b790822) (w 0x14ec0728dc110de 0x200c39287e10d7a 0x1a543428d8b0122 0x2462d88657005a)) (q (w 0x125e43b86c10fd1 0x24232bc53b1205 0x2462d884970aa2 0x6ee1f38d390375) (w 0x233a24bc5250ad1 0x30c4384769981e 0x246670809090df 0x1012438cae30c51))) (q (q (w 0x240e21d843700de 0x396c30b82210f49 0x1de43d489030832 0x295c2ec87590eba) (w 0x13a470947a99a12 0x133450e8695093a 0x20b401687211082 0x21045b388e689d3)) (q (w 0x19c657882d06d2 0x1164316843d0516 0x394274852f08ba 0x19b423b85b10fb6) (w 0x20b43908841143a 0x362c26686c91076 0x337c0af802d0d2a 0xb6449744e99a12))))))) (q (q (q (q (q (q (w 0x135c5bc86490c6a 0x4fc09d87a90826 0x144434a84970a2e 0x2cbc3d546358ad2) (w 0x117421e8e5b00de 0x134c26587a907ea 0x10642098495093a 0x1a542b4851116f2)) (q (w 0x40c7d5886c9287 0x23243f98827010a 0x2674101494981ee 0x1be40388a890bce) (w 0x136c4a48acb0faa 0x106446485771286 0xda4072814b16f2 0x362c36486350fe6))) (q (q (w 0x57c2bd86950d0a 0x18d62b485111a12 0x80c1e682991b29 0x1cd4037843d0056) (w 0x110444a849f11ce 0x3e9a1e6c7890ea6 0x10dc03784d316d2 0x12742978459087a)) (q (w 0x15dc2e846f99a12 0x63c4a4c59b0b2e 0x18b410183f50bce 0x267615080711512) (w 0x1bc5b488cd0be5 0x34242978459087a 0x1c843b4856908ee 0x1e1c34a86c91b16)))) (q (q (q (w 0x11dc0b286f909b6 0x1b243b485690c6a 0x337c04886951b16 0x3784016872109d2) (w 0x18d601684cd0e42 0x1ac37cc7290ef1 0x10ec481849f00de 0x145c3d4841309ae)) (q (w 0x125e2b48695092e 0x1ca410480ad0c95 0x3dea056c4050ef2 0x19d405680290056) (w 0x14bc27e8103077a 0x104c43d843d08b2 0x15a42888b790836 0x250c26d80f7161e))) (q (q (w 0x1bdc24b87e101ca 0x1b246c586851a12 0x23343d540ad8d2a 0x79444c42099a12) (w 0x1bcc1b8835d1352 0x216c1048e5b0bce 0x15dc056806f0206 0x136c208841310f2)) (q (w 0x3944a18b79161e 0x1af428884970fc2 0x1b2439285690dee 0xb434a86851b16) (w 0x13a468480910af6 0xb62a886351006 0xb2048c8e7161d 0xd5c7e7402d99c2))))) (q (q (q (q (w 0x1f02056cf5502be 0x2b42b6420982f2 0x25a2056c02d0d82 0x251a1aec13f0276) (w 0x3efc05643bd8196 0x13a61cb8708892f 0x205a31ac3b10dd5 0x3d540af86351a82)) (q (w 0x125c360802d0ada 0xb640278d648c6b 0x4fc09d8f8f1f16 0x303c43187df077a) (w 0x37bc40b413f88ee 0x14643798ecb04b2 0x1ab428782231412 0x5943ec87eb03be))) (q (q (w 0x19b444a8511027e 0x18d42b686951a12 0xb40458b410d0a 0x2b624b80ad0d82) (w 0x1b040568dc90fb9 0x25a2056c02d0116 0x3b4419f413f9f42 0x3e3219fc7890ee6)) (q (w 0x40c4b482bb1f3e 0x3e321dec6710d2a 0x48c07b8885003e 0x8f420983bd10b6) (w 0x103c03f8b790656 0x1f843e2853b01ca 0x5940b4887b10ee 0xb434a868502d6)))) (q (q (q (w 0x15b40af80ad1a12 0xef62098f8c815b 0x15a2207ceeb1f39 0x1d543d886171cde) (w 0x127420c841303a6 0x136417c805104d2 0x40c44684db11f2 0x34240f886c91f7e)) (q (w 0x2b401686950af6 0x225448a87ea892f 0x1f7c3f088310fe6 0x146675e885a8a1f) (w 0x45231acec310d9 0x170c09181e10172 0x1f0c432807f0b96 0xf5c40c8eca822b))) (q (q (w 0x367c3e782b3010a 0x181c0af8169022a 0x52c0a3863515de 0x106428c8ce706d2) (w 0x143c0728b790822 0x1a1426685690a22 0x15b40af80ad0d2a 0x5ac01684971b92)) (q (w 0x37bc3de402d8ada 0x3c00a81870312 0x3f472e40ad8032 0x10dc0128404822b) (w 0x1dec70844978876 0x127c71f450f892e 0x9403987390012 0x106416f84370876)))))) (q (q (q (q (q (w 0x3144b442df9a12 0x187c1438a208a33 0xb62a8802c8c6b 0x19b63c48ea70ee5) (w 0x14ba360c13d067d 0x19d409f46eb88ba 0x187c144413f8576 0xeec1bd875e8513)) (q (w 0xcec3c4829b0526 0x12546644773913a 0x8c01285888f0f 0x1eae2ae88948f53) (w 0x3dc23d8c33b1aa1 0xef426c4895857a 0x240e3738f4c877b 0x2e5248ac0a71f39))) (q (q (w 0xa7c4a7494382c6 0x1d8e3968762929f 0x80a0b8c1710ad9 0xa7c21e8e510b02) (w 0x25764ae8a869413 0x287642083831055 0x16f4521c4890c41 0x198469684f30502)) (q (w 0x2a1e35487190e36 0x2fa2545c3fb18c5 0x3da2565c8bb032e 0x147c7a14ae387f6) (w 0x214c64b887a962b 0x176c2ec85aa962f 0x19c41fd8c328bb7 0x2df624a84f296cf)))) (q (q (q (w 0x1b5a4c2c9850979 0x70472b4b8f9c4e 0x2f56093831c972b 0x18a2607c10f0619) (w 0x18c0f546298bd2 0x30aa0f5c5c10b7e 0x21d2615c43b0826 0x262619c873005a)) (q (w 0x26b44274c558126 0xfec54449ad93aa 0x327e1b386f098f7 0x32964258d8b1099) (w 0x1e7a552c64d1549 0x301a657c02d1b16 0x181c55c4ccf87f6 0x6247be4ab98822))) (q (q (w 0x204267fc5770b92 0xaec5c34d0592e2 0x19cc33a884a970f 0x18de31b8dbe9a23) (w 0x18c636d86310db9 0x1b6e2a9860f0e11 0x347e30c84251b21 0x34862f885e91be9)) (q (w 0x1bc437986bd0e49 0x35061a38f609a47 0x35963db88d50f41 0x21846bccd8b10bd) (w 0x36fe6c588749b3f 0x1e9c2fc4dd99866 0x248c1744def8ec2 0x384e168832b0686))))) (q (q (q (q (w 0x79440482851bd1 0x1ad47134de9845a 0x149c19b86d91c7f 0x38fe35b8e3e9c9b) (w 0xf6a72bc20b0c4d 0x1f457f4e5d94ba 0x3b1c0ef821b10ba 0x323c7dc8eca90bb)) (q (w 0x171257fcc27058a 0x39fa647c189031a 0x3292732c5610abe 0x7ea737c84d005a) (w 0x3ade0c98bfd048e 0x2b060c681891581 0x3af614582a30159 0x6240c3807f0435))) (q (q (w 0x3c00c8d450f7a 0x35243cd4ebf802a 0x5400c800f1d7e 0x1ed435585c10c0e) (w 0x6340c48823195e 0x3afe00c8015001e 0x2052761c3810f6d 0x2a2c3138437195a)) (q (w 0x20342e28411030e 0x63435585c10c0e 0x206475f84f50312 0x62400a8aec995b) (w 0xadc3db4aed831a 0x2bb435286ad104e 0x20643d08cad1022 0xade00c8015001e)))) (q (q (q (w 0x1fec491868d05d9 0x62c195833d0686 0x64007879f030e 0xddc5634aed802a) (w 0x35bc26e86b10e3e 0x208c34a880b1e86 0x1a942e48411195e 0x3c00a80190f66)) (q (w 0x2b1e0c4818d1032 0x32b624e84f91add 0x39ca75fc459086d 0x1fdc2e5879d1116) (w 0x5400780191872 0x3b1e40e88070f12 0x3b1c26185e9092d 0x1dec6c58aed0772))) (q (q (w 0x32b44038ebf0f16 0x1ecc35285c90822 0x19bc0c4818d1032 0x6400a8caf1046) (w 0x13621dcc81d001e 0x3b1c1e0815b02aa 0x32b475f83b906f6 0x17242088487158e)) (q (w 0x6340c487b30d4a 0x32bc4118aed1032 0x362c0078019002a 0x208c15b8a4108e2) (w 0x3c00c87a1195e 0x34ac3db43b9802a 0x172435286ad104e 0x32bc41183b9085e)))))))) (q (q (q (q (q (q (q (w 0x1e840c681891022 0x6400a800f1032 0x290627a879e8773 0x2b1e00a8019001e) (w 0x18b4656ca5f086d 0x172c341879b053e 0x61c00a800f0032 0x27cc3ce4ec7831a)) (q (w 0x5400780191d8e 0x303c3db88ef1046 0x6240c586f7075a 0x10443d0823b046a) (w 0x20643558ac1158e 0x5400782b70772 0x30841d442b78032 0x62c11786bd0e3e))) (q (q (w 0xea6355823b046a 0x147c1d6c16b0add 0x15141d488231843 0x2b1c15b87b31aba) (w 0x3c40c87a10772 0x1c2215bc019002a 0x3af43fb43a98aae 0x3c3d0862b1a92)) (q (w 0xadc00a86070032 0x61c0c58d6c856f 0x6340c38aaa8773 0x32bc2f488229557) (w 0x3af60078019002a 0x1d4c0c981151b39 0x11e43c489350f16 0x190435a8ab31ade)))) (q (q (q (w 0x1b5c261858507fe 0x32141368ebd180e 0x201c2b98b5f1522 0x362c5768419103a) (w 0x32bc41186930cde 0x2a460078019002a 0x2aac2cc84070c09 0x8bc54888150d12)) (q (w 0x362c3cf818d030e 0x3c00c8015195e 0x1d643bc8496880f 0x2cf46b784790ef3) (w 0x18fc32086b51d7e 0x207440386d70c62 0x208c3378d8b0832 0x3c00c8015195e))) (q (q (w 0x2a464c4859a8daf 0x20543448cad0dad 0x2bb420c818d030e 0x32bc4118d8b0f3e) (w 0x3c00c87a1056e 0x15ec2e646d7802a 0x643d084070dae 0xadc2cf8015001e)) (q (w 0x1b5e52087b4880f 0x2aae00a8019001e 0x72576c16f1941 0x3c00c80151aca) (w 0x3abc3fd4b3d8656 0x38c59e88d696bf 0x19cc3954b3d8ff6 0x1a1c5a288228e57))))) (q (q (q (q (w 0x1e840718b3d003a 0x5400787b70ff6 0x39a44114b3d8032 0x1a1c345879d056e) (w 0x3c00c8b3d16be 0x1fec2038aab002a 0x3c20387b512e2 0x115259ec0150032)) (q (w 0x25c43da4b458952 0x1e6c34983c496bf 0x34143db87a1056e 0xf1600c8015001e) (w 0x14f437985fb1491 0x5cc68a87bc9943 0x5400787b71a32 0x21c3de4cad8032))) (q (q (w 0x4d41c081491ab6 0x208c3ec853d195a 0x25a4195833d0676 0x3c3db84470476) (w 0x28ba11dc019002a 0x201c7538733039e 0x21c62a4cad903a 0xa8c3de817300fe)) (q (w 0xf1422182350516 0x1e8415d8d1b0fb2 0x2cf468287b71556 0x6400a800f080e) (w 0x3240688cad12fa 0x2aac15d8c890476 0x101c59e8d050f6e 0x643d082b70d26)))) (q (q (q (w 0x375a11dc015001e 0xf16353848b0922 0x5422a84311951 0x1edc71887a088ab) (w 0x5400784071a0a 0xedc315497d8032 0x24d43048b9318ab 0xce4403838316da)) (q (w 0x2aac3498c89065a 0x34143db82bb056e 0x1e84203897d103a 0x2cf400a800f0032) (w 0xde0648036995b 0x209c65686130f1d 0xe0467d80f708aa 0x2cf468287b70b3e))) (q (q (w 0x101c3da823b056e 0x5400780190f42 0x201c4d783ac8477 0x8ec238881d0ec2) (w 0x25f419683391912 0x2cf468287b70576 0x1e8415b84071556 0x8ee00a800f0032)) (q (w 0x191424c8a951269 0xd3a15bc81d100e 0x12f428f89af0ee2 0xc4412482b71376) (w 0x2074403896905b6 0xade35086810576 0x2044203c1031b89 0x56c2b74455958e)))))) (q (q (q (q (q (w 0x2a5628f897d8ad2 0x72555c43109e5 0x12f43908975019e 0x1ad427e87b31046) (w 0x16944c78d010d72 0x10ec1fe83f71c2e 0x61c10b80670302 0x269422a881d0312)) (q (w 0xaec17c80ff01f2 0x3c33a8a270fee 0x8ec35080150032 0x1a9c390898c803b) (w 0x18ac3d985450c0e 0x3c00c8f651a06 0x1b4227ec23b002a 0x348471f8437176a))) (q (q (w 0x18ac31685a30b4e 0xacc3de84fd1046 0x3fc0e5801d0516 0xbe44d287f701f2) (w 0xaec11d8807144e 0x19d422a8d8b0f6a 0x1a8400a8019001e 0x7454a8454803b)) (q (w 0x208c3908a0a89fb 0xe543d986a709fa 0x362c3da801d06ee 0x54007801908aa) (w 0x762cf823b046a 0x2ada11ac47f0861 0x204465788230aba 0x6400787b712e2)))) (q (q (q (w 0x8ec7458827002a 0xcac405401d803a 0x30c46b84bd08ab 0x1dac40a8d750d16) (w 0x35b440686730a3e 0x208c0c581870ff6 0x13f640584bc88ff 0x235a23fc01d08fd)) (q (w 0x168e3fd83630d0e 0x7611d801d08fe 0x85c145860b0c55 0x390223fc189030e) (w 0x19c23f879b0c16 0x5400780190876 0x8ec745801d082a 0x16a431f8e4488ff))) (q (q (w 0x209c3098699082a 0x28fa00ec01d08fe 0x181423fc18d030e 0xec411d45a58b2a) (w 0x10945a28c6c8b53 0x5400780190b92 0x303a3dec18d0312 0x235e0c4818b0d5e)) (q (w 0x2a8c3f187ab104d 0x3c0c580191b1a 0x16a44018189002a 0x2d7a46bc8d71022) (w 0xddc54f8823195e 0x8bc66088270aae 0x6400a85a911ae 0x3c00c87b7001e))))) (q (q (q (q (w 0x201c1de48d7802a 0x28fe46b86a3103a 0x540078019195d 0x2a545de8822952b) (w 0x136c51f864507fe 0x169251fc8d70d46 0x8be0c68187045e 0xf3421e8a5f1cb5)) (q (w 0x8bc2e5879b00de 0x1e2c3c48b2f0f5e 0x15a4209841b0a46 0x332440c849d09b2) (w 0x6340c386c911da 0x235c351881d100e 0x3c6c5879f0d12 0x28fc40a80150032))) (q (q (w 0x8bc6578822845f 0x8be00a800f0032 0x1e6c3b689771009 0x5400780190f3a) (w 0x2544a38c2a879b 0xf3404580ad100a 0x1e742f4862d0516 0x1e7c337881d100e)) (q (w 0x5400c800f1b16 0xaec367864a815b 0x201426983eb12d2 0x15ec3448e8116f2) (w 0x1f642078d87015a 0x144429385230a2a 0x19bc3cf856d0ad2 0x3f454a88231b16)))) (q (q (q (w 0x64351822f020a 0x200c00a800f0316 0x1b5c056c8d70b52 0x3f600a8019001e) (w 0x8be2fd84111521 0x206435587bd1582 0x209c57786090c0e 0x1f643418369120e)) (q (w 0x144428f85211046 0x6340c380fd0ad2 0x2b43da85a91006 0x1a5c00a8019001e) (w 0x2b0440c43cd91ae 0x209c57786090c0e 0xadc4d244d3920e 0x11043f18d970b4e))) (q (q (w 0x6430384750b92 0x6340c48015001e 0x104434b881d100e 0x1d944df82a4856f) (w 0x1c0c3fe87570c7e 0x25460b8827174a 0x189c31585e70bda 0x19343438805056e)) (q (w 0x1f64025836909a6 0x144c21e88230822 0x2a2c4f9851d0a42 0x16a4401881d07f6) (w 0x14442b680ad0f6a 0x641e6879d0ad2 0x235c34b8015001e 0xade3b182a4815b))))))) (q (q (q (q (w 0x1544056c0ad01f9 0x3f427a87b481fb 0x3f600a800f0032 0x37e21e6c38d1869) (w 0x33cc24d8c950042 0x2e0440e8807139e 0x12c0568e7d0cfa 0x1e741fd843d13e6)) (q (w 0x203400a800f0032 0x7421144d381fa 0x134c28e878b0f06 0x27cc73e843d0096) (w 0x19f41fd8d8b1702 0x5400780190f3a 0x2034056881d100e 0x8bc3de401d81fa))) (q (q (w 0x182440c86ab0b92 0x209c2a98a570c0e 0x362c34187b5120e 0x147c3ec882306d2) (w 0x144427c851d0a42 0x61c00a800f0032 0x200c403818d0312 0x3f440680ad0b52)) (q (w 0x10da07ec01d0af6 0x23ec402418d9c2e 0x5940ab87d91d02 0x3c0c5801912fa) (w 0x5634b856f002a 0x62e1fb85ef11c5 0x8be38f8c9909e5 0x235c2d480151005)))) (q (q (w 0x5607e801d015a 0x1b5200ec51518d1 0x19bc4f440ad9112 0x119c22f80a281fb) (w 0x202c52944d3881a 0x19cc27e45a58a56 0x8ec0718c6689fb 0x27346a145a9830e)) (q (w 0x1b5e33786b30706 0x1edc49a86971885 0x43c5c98b7f0aaa 0x15b42a284f301ee) (w 0xfc41f783e30f32 0xa4c14d86a7002a 0x1d5e520816b077e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,8781695141208258961583),(4,1769950938648330244),(8,119860593524869),(10,163),(11,119860593524871),(13,119860593524883),(14,68727262249051),(22,16980287575),(23,14966030365),(26,9408663730893022838934),(27,14647097636781151133702),(45,13825794191),(52,5302181936),(69,117110941851817),(72,572013783833829438),(79,51682751291421),(86,4949474988140540958171542181544028),(87,563006585048571945),(96,42207248647614553676782130088520089747),(105,1918587496001439842308),(110,139100368904339),(126,563009333223923732),(138,14647106643980540108804),(148,1837518131225468976),(149,75566055071188231870718099),(151,619037123143232545580559597714),(156,1148557009173881015),(158,5167644701),(159,25389656068923176257732614),(162,66498963579883003948712076),(176,6375989296),(184,6308765713),(190,37936372719621),(191,1826848),(192,1122372),(193,222108194734179),(194,9408979019154983493822),(197,563013731270434893),(198,32039855016569794826747910),(207,10773132750418941878276),(208,10773348923201055662084),(209,10773348927599370608644),(220,810742502202318980),(221,123617018910583425987698692),(222,1026919682631049348),(225,531481387455602729),(230,572025879938302012),(232,262460819745340580137078677510),(233,10847144907794660253702),(234,88859811120687052333850660),(241,224307217989731),(243,1436706559140151340),(245,609138438975003871658447847592),(246,1035923583082487942),(247,1035927981732978822),(260,869293694933958672),(261,33551491928950896100589612),(266,963883583311110295),(273,8523251546599468294231),(276,5192923331761572794904767146459296),(277,9003002017000365523125),(279,42374213577182033815137242367451644038),(281,454917444139106381),(282,126457864577158),(284,4686036009552672604239),(285,1573027),(286,1139514613868953628),(287,102266259734690),(309,531454995955310607),(311,77075773310486788989911072),(314,2535563671855448907461402672087084),(319,5172633490890096238072543470485671),(324,77076658808259823610937486),(334,35738288988177),(346,6778331141),(347,262462633281657466569179332624),(359,9371810785588281720979),(361,314474249889006449711018057769),(362,32988905898004),(366,6087947994869833023508),(367,4353895519989520465936),(368,753681),(370,103366241058964),(375,77380587377131808972079252),(378,34088551759894),(382,819740900330217526),(385,104465886920854),(389,8228198229658285039782),(397,35667591764654508688728102),(400,67624126308374),(411,563013731270221853),(415,2150158270771006118245676462899229),(418,262463237855265752723526688774),(422,8523538461),(426,9445881489758484709533),(427,9408978994411810865312),(430,418865005472260125),(437,1031424932129906845),(441,9408969986663605567636),(468,8523726910),(469,9076901588234025877654),(470,753729),(476,14295670947),(478,292185889532235221636810457092),(482,77077212323189069018480783),(484,463901001410486280),(486,572022031244550199),(490,1319004),(494,9445602264933595349100),(497,80273342496835),(498,815232904803950684),(499,64877494984771),(501,3689794720588882346055),(502,887298196832829572),(503,896305396087570564),(504,950348591616016516),(505,124804368744580),(514,11953940565911115702276),(515,6912925751),(518,116561924366468),(519,378317763271344134),(528,262474421489161483201370275844),(529,12027736550504854511622),(532,9076838540037728886919),(534,4612208495364569268260),(535,117661570228358),(536,126457663250566),(537,16913375373),(538,1148557008569901229),(544,15053020595190753755202),(546,923326993851793540),(548,4353823459645763911687),(549,932334193106534532),(551,69826371084375),(552,986377388634980484),(553,5132053815797784654234915712122974),(554,103912238186579),(566,76472675473262179528188052),(571,8523538511),(573,631407152995754114171500994708),(575,1099005867796832419),(587,1459221260487196742),(592,1751951388109856789),(593,454910295165706260),(599,981902380739747986),(609,563013732343971899),(611,6174253073),(616,1040435979809603719),(617,64080337249461892902092932),(620,51682885550102),(623,108313439240333),(628,69826371108911),(630,99517413433477),(632,1810526),(637,745555),(638,563000536660934676),(643,1107989974220185750),(644,122608030015634),(645,117661972979867),(647,262473514979264217364967243842),(652,270246217769000979),(663,2515281262251981731506388558430236),(673,1810519),(689,14967029965),(698,722988116472113698553806782468),(700,15436906723),(709,6308929565),(711,990898033041580186),(712,139102516584605),(715,1062977070777794724),(718,21103644531929143198848045331077283846),(720,302093037177455999925646581810),(721,139101174259764),(722,562996686692261908),(724,12148039837),(728,712733),(731,88255274414892394825711620),(733,5071206587893929989214439466221718),(737,1071984270166769830),(739,125906229469331),(743,8523522077),(746,9076798001593164652694),(749,64878367531046),(751,6752310062980900307046),(752,307041168638452088749129302044),(753,1382790495990665293686189290620779661417922566),(754,8194355953691415560143200380420102),(761,980486898419909052674674737193),(764,13429788191944442740780),(769,463021614547717266309927780396),(770,138554371571884),(779,13503584176538181550126),(784,131407076245678),(785,139654017433774),(788,68726859538480),(791,522473087817113636),(792,68726725247036),(793,753693),(794,77077839336829595275108488),(795,68726725247027),(811,626473226154803001119393161364),(812,124807321936022),(822,17614096554156082120668581585479909408),(839,3394583752918373408805),(864,262470492037431296246960881693),(867,74357940935341590908985522),(872,309517956186227376959327993862),(875,4686036009551196028983),(877,8523472958),(879,636377653827673173427274530994),(885,2515288693821337065024921461604380),(888,1153060608667254972),(890,15053034108739421585474),(892,1463706163987136516),(894,14832099415),(895,41873237757874266315973269480630722599),(896,427876053151957025),(900,69826371108926),(901,572008834085085206),(909,1153061708313116862),(910,1135032458745126981),(916,1751936540138848260),(917,46734747344916),(918,1751958533056086060),(919,1787965337157812228),(920,563017029805318204),(921,1823994134176776196),(922,1842008532686258180),(923,7748447747163028619411),(925,3350793),(927,9408663735841026392166),(930,3219749),(931,3252517),(932,3285285),(933,1319590975911280644),(934,3350821),(935,262474118076930293647676858374),(936,3252519),(938,3350823),(939,77076953757983526728769598),(940,14352044320389790793794),(941,1783483730447679532),(942,14499618272979467206722),(943,1819512527466643500),(944,1842030525603495980),(948,139645896450142),(949,99514191749205),(950,8412706195644597207197),(952,3350845),(953,2150158270771006118245676328681501),(954,3350847),(955,55531042127892),(956,262473514794783262530454732866),(957,3252549),(958,3285317),(959,3318085),(961,3252551),(963,116004785676310),(964,14942340130748496445506),(965,14610298737421724516418),(966,2150158273189152981948456065581074),(967,8523726903),(968,486444289657053225),(969,69827377405981),(970,9298028311244071764017),(971,8523358268),(972,80273342496875),(973,756685010740740136),(974,1026900988382969956),(975,954843394345042004),(976,864771401797632064),(978,307042076661112988414421516332),(980,522476937180946437),(981,8523669591),(982,1134987379439861884),(984,35738289086493),(985,1143994578694602878),(986,963850593599782998),(987,819735405523927094),(989,9408978994412616229026),(995,1153060604975915181),(1000,139100503318685),(1003,382843355748802580),(1009,1035908187637710950),(1015,563013732344012859),(1018,563000536661000252),(1020,486444291267928132),(1023,140198672515126),(1024,7859128224801036189853),(1026,810728206269186100),(1028,1040435979809554582),(1029,68725651431484),(1031,77380661434351023514378446),(1033,16913301571),(1035,10470162465),(1037,9445881510650816422063),(1039,110016824827864933414264873),(1040,495452589698629654),(1042,311994441502579288907440308268),(1048,1148557006153900192),(1054,58337312371952403089899572),(1060,77078356084364336608592032),(1066,7181180969),(1070,8560329682331811217570),(1076,7084108205846258155548),(1079,671095724884533289),(1080,77078245480477031538720816),(1086,262474118076966323544475885574),(1090,864791743903596608),(1093,68726255132717),(1094,423386197419933718),(1095,454900949786730537),(1096,46733606690845),(1097,19275956037725488262696618093675855876),(1098,2353007121981125211345342355881990),(1100,631419243840446821342454792354),(1102,292763116058705949),(1107,4094033965),(1113,623990696688986379089479696412),(1118,1148524020133937302),(1122,696349),(1126,14647246270964299218948),(1128,74357498236005667501957255),(1130,35738154885149),(1132,1040435979809603753),(1133,572025880072405054),(1134,69827377741879),(1135,68726255484964),(1136,6383316631413488566420),(1138,1148524020670759074),(1139,69825297276990),(1140,1098984424098644125),(1141,4353895510643671613462),(1142,56631157776406),(1143,8523849783),(1144,1071984270166614182),(1145,69827176489022),(1146,633902378359559148983006216366),(1147,4686004471159463534614),(1148,51682885394454),(1149,531458844581601302),(1150,47832917008437),(1151,9445881522748330311893),(1152,98412129689655),(1153,5213205739551393018564695593222312),(1154,5704515613),(1155,9408979022452780179644),(1156,13540387581146570522690),(1157,1148557007965921461),(1158,100066027552801),(1159,572025880072536158),(1160,30240126828564),(1161,77078319285472674836906174),(1162,3099179117818564100100),(1163,50583239688212),(1164,9445881522748867313852),(1165,9261089766205899587678),(1166,118210252169382),(1167,69827377815614),(1168,17047142519),(1169,81919253839900),(1170,135802303979668),(1171,869296994543542434),(1172,30240126607365),(1173,9335178535359059820653),(1174,9335178535356911190048),(1175,1143996227424780340),(1176,9076667379610442629270),(1177,720658413684662407),(1178,262470492037476332793191841836),(1179,5172623582532897679568312717508646),(1180,454892702644117542),(1181,1098995419684708499),(1182,9445872513898734166197),(1183,1148522370866495638),(1184,720662262109593736),(1185,35737819283485),(1186,22542538678277),(1188,9003074083389556719780),(1189,572013783833567273),(1190,105015844151461),(1191,571992890495279136),(1192,8781695141206178586793),(1193,26391030702085),(1194,69827377872983),(1195,1148522920622260386),(1196,522474188402360356),(1197,77380587498685011130130452),(1198,2576158208575793427069293438681124),(1199,116010759012502),(1200,9297839136966555172918),(1201,522464290582978580),(1202,69825901346878),(1203,51679261335573),(1204,32989040254996),(1205,8560158544446727987336),(1206,32946955232168386186657838),(1207,968374537145335958),(1208,14429905059),(1209,1143997327339405366),(1210,1153060605781213341),(1211,454893802491289620),(1212,7121280977100065587333),(1213,563017031415726109),(1214,753727),(1215,571992890495352870),(1216,385063),(1217,562979093835186205),(1218,4280059002999605207060),(1219,90712930852902),(1220,1613894),(1221,8523358256),(1222,9445881522749001547998),(1223,32039670540121858879045636),(1224,2150190453584585897409895756611588),(1225,76171329691790631067287748),(1226,1139514621721690274),(1227,522450545815232548),(1228,11990861078954968186946),(1229,69825297277007),(1230,1099004214434406417),(1231,69824827506758),(1232,851216067862069280),(1233,9335097462319832735908),(1234,531458844581601318),(1235,571992890495377446),(1236,1139514621251829917),(1237,1040416),(1238,68915413068377334504390676),(1239,15053020596840490975298),(1240,75566866777478066511241399),(1241,9003074085041039228997),(1242,138546250604636),(1243,69827377856604),(1244,76473634987712128990462130),(1245,46734747541533),(1246,743157713747722260),(1247,454917442998018089),(1248,463926292661051433),(1249,1026926273861558336),(1250,1026920778988101686),(1251,35738288988192),(1252,1148555905367113890),(1253,563017031415767085),(1255,55531511914578),(1256,414377898519330836),(1257,74357940935341591244529842),(1258,1026919676791791668),(1259,4612100396326712680468),(1260,1026920776303419446),(1261,1319612968828518444),(1262,563005482785480745),(1263,1098981675453816996),(1264,1040433780048076967),(1265,9003042535651304448173),(1266,56628540219439),(1267,9408965512754617892927),(1269,869298644079460514),(1270,851279847053607069),(1271,68725181423645),(1272,77380586962747861326274601),(1273,6778691654),(1274,382843355278901268),(1275,1098977826827509908),(1276,810733701075476532),(1277,8117414157133615865989),(1278,9335097462319832473769),(1279,69825297104947),(1280,522464291522715716),(1281,76168082578382766559870996),(1282,869299193499615293),(1283,51682751021085),(1284,55529699614728),(1285,77380661434359820144066734),(1286,531454996156563478),(1287,4353823453049633685526),(1288,8560320698775009263749),(1289,68727664844892),(1290,454892702174330888),(1291,62870636653085369849487502),(1292,262470492369517728868474404903),(1293,4989925893891687546412296248229908),(1294,9371765736939972976680),(1295,75566940623001156706558099),(1296,7600851278224147202184),(1297,756690505009791008),(1298,936835043887792261),(1299,463904850171043881),(1300,7600851279873414643848),(1301,562996686222671901),(1302,1122374),(1303,531460493849042982),(1304,824228557710147671),(1305,68727664451629),(1306,87970997764105),(1307,15089914069593136472110),(1308,631423777755100320911433457798),(1309,7084252354570109820981),(1310,572024230804963375),(1312,968354193227153492),(1313,131407076188334),(1314,531472588946726962),(1315,531485236082139206),(1316,71637267518359673010102420),(1317,77378373754332164943773841),(1318,5839003703),(1319,68727664844860),(1320,69827176489054),(1322,66497856833787026402869393),(1323,37480759142159166512660546),(1324,77380070868302693309612176),(1325,1148518522441482390),(1326,869298643609600157),(1327,9003042556540749717573),(1328,126457663250575),(1329,13355491413),(1330,8523538487),(1331,1139536062601142440),(1332,1107994922022486151),(1333,99515734925349),(1334,139654017376430),(1335,314470321470415540720478142508),(1336,824228559186616407),(1337,633901773084911518938060529812),(1338,68725181661204),(1339,69827377684535),(1340,77378373722804218773110941),(1341,56631157776439),(1342,8560329705973257527462),(1343,9076870067985174544455),(1344,9076838540034976899143),(1345,68726255288356),(1346,139100368961693),(1347,77380661294731186580938902),(1348,4563738641),(1349,8389435477),(1350,1040435979809603759),(1351,531481387455930406),(1353,69827377725500),(1355,1031444175731146949),(1356,69825901346854),(1357,4990022472863264745535177384280102),(1358,77378373745326065200660625),(1359,69827377741886),(1360,69827377684542),(1361,1148524020133937318),(1362,134702926586022),(1363,103366240837765),(1364,56631157776422),(1365,609136020754357694537386868870),(1366,16913170549),(1367,125355601207437),(1368,1035944471051493460),(1369,56630687973398),(1370,9076843046387410083975),(1371,69827377815646),(1372,74357535106943928798928967),(1373,531488534885449778),(1374,124807187701924),(1375,124806717800596),(1377,77380661420849018577494191),(1378,454892702778163205),(1380,1040432131183132807),(1381,1026884493895966761),(1382,69827176357953),(1383,1144019871287713966),(1384,1031423832416747653),(1385,1108016912255041711),(1386,77380661434328480908484770),(1387,1107986125795221654),(1388,1040435979809628310),(1389,628947897897755379059177734292),(1390,117659959222405),(1391,100615380787239),(1392,69826236964912),(1393,55531914567716),(1394,9408965512753543241791),(1395,4353895502397200211990),(1396,9408663735841026490518),(1397,56631627399206),(1398,571992890830938141),(1399,626471412470813050467670409310),(1400,1148524020133961878),(1401,1134986279256465449),(1402,954842291477291049),(1403,6494006103054195196039),(1404,1026899886588960809),(1405,8389378139),(1406,1139516821281816738),(1407,4990076942224366261622193570201750),(1408,454892702778294292),(1409,9076838540037124833391),(1410,864770297587703849),(1411,9297978754048064987190),(1412,9298194926832661831741),(1413,77380661402821421431185430),(1414,9261364533069014925476),(1415,56631157776466),(1416,69825297047574),(1417,8389378077),(1418,68727664713788),(1419,7084360440965059412075),(1420,69824827285557),(1421,4279937389316521959444),(1422,761196308023378055),(1423,9408663734191759048854),(1424,531458295094239270),(1425,8389435440),(1426,68726255263761),(1427,15302557813),(1428,19275854704914700384683229046326542372),(1429,1035926876180766772),(1430,5192928284428424274103145426354324),(1432,1035926878865449012),(1433,1144039658134085701),(1434,139650191073343),(1435,35738288914449),(1436,7248404551),(1437,9335097462319832539309),(1439,2576128491667288936085707345477676),(1440,15302295669),(1441,824251100920053800),(1443,824257697989820468),(1444,4686004471159463534630),(1445,454896551270432809),(1446,73752592523232903128834084),(1447,532369531816794499237045960839),(1448,7047444454062500708488),(1449,1098981675319574661),(1450,564567155771003225575670390932),(1451,563009333827960868),(1452,6936790978778857381956),(1453,130307430523045),(1454,9076766473646993752159),(1456,9445881522749001294014),(1457,869296994543485073),(1458,8523579424),(1459,7181475925),(1460,69826907979835),(1461,69825297104943),(1462,69826907955262),(1463,7382802509),(1464,6174760992),(1465,6107168797),(1466,35738154770464),(1467,139104798285981),(1468,604181237950323951777996267590),(1469,14905536726140107472942),(1470,9076798001593164415059),(1471,6107602976),(1472,63777782014020),(1473,69825095532573),(1474,9445881522747390746814),(1475,30240126844950),(1476,130307430523052),(1477,1957936),(1478,75319768064036),(1479,2535603292888213969855054428454958),(1480,307041168527758110209454997532),(1481,5704884256),(1482,2150098843603716459575852614696964),(1483,463924642386993193),(1484,1026940575633997924),(1485,77380661434362020106969276),(1486,981897982156210240),(1487,77078356151936474907336882),(1488,2576158205553036084101964003393580),(1489,4353823444802960957447),(1490,572022030170808375),(1491,9408979023552426025150),(1492,1753173),(1493,1941614),(1494,6308749335),(1495,8523792443),(1496,107),(1497,824251651279978631),(1499,9445881521099197178046),(1500,59380406452260),(1501,544759510679549847462585974924),(1502,68726255534148),(1503,8389304352),(1504,138546250604604),(1505,69827377799228),(1506,262462633392378466706752110620),(1507,9298028311244071895200),(1508,68726255427620),(1509,1630345),(1510,647200),(1511,144294678971646624732480153884450944811036),(1512,572022030170824763),(1513,15302434957),(1514,4501284810151336230941),(1515,10773389486384832880644),(1516,37783285817029995511898167),(1517,563013731270230075),(1518,9408965508355497582782),(1519,572024230804594735),(1520,572022030170726447),(1521,9408979022453853921468),(1522,4280131069388460826629),(1523,1098981675453816980),(1524,63778855886884),(1525,1139542110049312935),(1526,292764215503224854),(1527,4353679326866038972454),(1528,1107989974488637606),(1529,563013731270139949),(1530,563005484933226573),(1531,563013731270271035),(1532,531481387455406087),(1533,531481387656945711),(1534,522476937315917860),(1535,531481387455995983),(1536,869298644079050780),(1537,1139516820879220884),(1538,860252403705200678),(1539,522476937315917892),(1540,1139516820879220900),(1541,522473088353935396),(1542,262474119626695511910847709250),(1544,69825297129531),(1545,9408979022450967986333),(1546,105016044560416),(1547,9408979018054733668509),(1548,108312969494662),(1549,68723839295520),(1550,16039550993),(1551,54432000286740),(1552,8389304385),(1553,60480052568102),(1554,8523849790),(1555,968378385771700374),(1556,69827176611902),(1558,9408695262138332397718),(1559,139652204585044),(1560,9408947493956987895931),(1561,1139528366354497600),(1562,572022031244574779),(1563,2150187984959095415146879673450502),(1564,14905446628855839596585),(1565,981902380337037398),(1566,522468140417458244),(1567,74357719596934553157623974),(1568,959372835784401053),(1570,9261364528668149719208),(1571,139654889177183),(1572,9076798001593164415123),(1573,68725785231389),(1574,14942434715137905098818),(1575,14610393321811133169730),(1576,77078245480477032680317118),(1577,1472713363241877508),(1578,60477502103585),(1579,1130537659036631188),(1580,9445602263833278390417),(1581,9076798001593969721415),(1582,9076798001593969074199),(1583,1135007167897313334),(1584,815220258809544789),(1585,68726255427652),(1586,959366236432547868),(1589,562985690770808864),(1591,609136625549358428175966994566),(1592,563013732344225877),(1593,76473782561661418051313829),(1594,77380661420849021262217422),(1595,1144032512986611838),(1596,66498484090639526938181777),(1597,55531041792017),(1598,1810464),(1599,906210194015744717419274641447),(1600,5302157344),(1601,522473088689479748),(1602,68726255534157),(1603,531481387455864864),(1604,463906499438460975),(1605,4353895502396998729735),(1606,9334903781686459678748),(1607,1108013067185733795),(1608,1031430430090764457),(1609,722992045518114597826852093956),(1610,6778675277),(1611,563017030878896181),(1613,14966907031),(1614,119859250946199),(1615,9445872506202152771757),(1616,626473226745062782681079849108),(1617,9335047910077265846336),(1618,117661972725812),(1619,55314960938444228576444456),(1620,1148538315932745878),(1621,55531042029576),(1623,1139490979067232343),(1624,8523849757),(1625,131404995559591),(1626,9408979023553499766974),(1627,8117414157133615825029),(1628,64878099054671),(1629,8523669566),(1630,8523669569),(1631,5839167543),(1632,1148522920622260288),(1633,69824692879389),(1634,4362584105),(1635,6912925764),(1636,51682885648406),(1637,73752887527039391577047172),(1638,76473782561666368001245357),(1639,522476937315917909),(1640,1783483730447704105),(1641,7121298999746791473297),(1642,1040413),(1643,753751),(1644,959370086871089300),(1645,846776242526715989),(1646,756691059061342248),(1647,712736),(1648,712769),(1649,720662262109577349),(1650,572025878461734974),(1651,1148557007496159389),(1652,1022438075987951764),(1653,633902378470266619079974944941),(1654,77378373745327714468077713),(1655,522473088689545252),(1656,743162665241452636),(1657,55531511914516),(1658,522469789684899860),(1659,531454995149799443),(1660,77378373745324965554774164),(1661,34088551882774),(1662,631424986976139899957829845014),(1663,609138438938101360918879723692),(1665,770065),(1667,8389320733),(1668,67),(1669,35737819324438),(1670,83017490423861),(1671,1031427680908943508),(1672,14228553845),(1673,35667591764654508822978615),(1674,4362526737),(1675,9076870068535266394247),(1678,382841706145816605),(1679,9408884439714182652111),(1680,20771540463544212161975711623293321222),(1681,9335151509363249119420),(1682,13429788191944442880044),(1683,77075773310498890396647488),(1684,6308986945),(1685,572025877991792695),(1686,1130507972356915350),(1687,4362584112),(1688,4362526768),(1689,604184865318429938479590047876),(1690,562982942461566996),(1691,671100120179580978),(1692,531476438915145747),(1693,118209647952019),(1694,8388845585),(1695,9003051565391419875492),(1696,4612208465124576829481),(1697,571992890830938160),(1698,7382507537),(1699,138554371571901),(1700,7382507561),(1701,869299194304921708),(1702,1062977070777794597),(1703,35737685008413),(1704,35738289143837),(1705,8818336396986193051784),(1706,4362584124),(1707,12818325564),(1708,9076622340864584368191),(1709,4362584081),(1710,770113),(1711,1107986124788383891),(1712,1736791),(1713,76473782561661409796005921),(1715,752166015869927494),(1716,1148524020133838998),(1717,1040432131183288470),(1718,117110136520868),(1719,51682885648454),(1720,563013729055580196),(1721,9335178535360133562461),(1722,99516742271076),(1723,1031424932129833108),(1724,116560447070262),(1725,553978492321488944),(1726,2353021984515889526955898558365702),(1727,4362567721),(1728,98967322140813),(1729,1031424932129874068),(1730,14362787959),(1731,86321663098964),(1732,139654017433777),(1733,712789),(1734,1040435979809603750),(1735,1134992877668769808),(1736,9408911461862038323398),(1737,36876591452319023966339091),(1738,2576128490155799620174094440783916),(1739,15089819494550180372486),(1740,604186074354943536044875022504),(1741,37386147127333),(1743,117661972742198),(1744,122610379309262),(1745,1044935730676441223),(1746,68725181546556),(1747,959366236768223379),(1748,423386197889835030),(1749,252559716987521837668862312452),(1750,633901773896676362166604251298),(1751,382836208453361669),(1752,73752924623204367514050724),(1753,73752924623204365970473093),(1754,17614360195764928077432756408097587204),(1755,563000534513369133),(1756,16040902799),(1757,34088551882790),(1758,69824827367446),(1759,117660629770304),(1760,1319006),(1761,125906363785349),(1762,6912925718),(1763,1062977070777532485),(1764,770077),(1765,1139548161053302801),(1766,6174547997),(1767,9261364524271848161428),(1768,626468994619196368347133362228),(1769,572024229798092855),(1770,73753035317191154599231637),(1772,139102583783488),(1773,1144000075648450622),(1774,8388870173),(1775,73753182904656193365115084),(1776,17047404639),(1777,1826908),(1778,531481387455528967),(1779,8389378133),(1780,1044962119425319062),(1781,9371986446865275478185),(1782,8412679160296561352741),(1783,307042076882518952194490089516),(1784,792726454156722215),(1785,2150158272886700134584118252052486),(1786,19275834343267866352692088810019897350),(1787,69826371051582),(1789,5839118404),(1790,4353927053983005065238),(1791,454892702778335252),(1792,17047535735),(1793,631425893006340754539971584148),(1794,118211661512887),(1795,6715317451105015078933),(1796,76773430936409219302653972),(1797,8523710543),(1798,8560329705974398263431),(1799,1918587497101152796676),(1800,14610298740171107565634),(1801,73751153519556521301123133),(1802,77078245444448234050519202),(1803,32039855016569794759639046),(1804,68725785665601),(1805,9076870067985173766183),(1806,74357129229051205103435926),(1807,1108003718115508390),(1808,1148557008100139191),(1809,77078356079876674463203382),(1810,97315973308454),(1811,37782953658532082238308398),(1812,1071983720276615337),(1813,238715522013962260),(1814,9445881521098123124919),(1815,1040476),(1816,4362567735),(1817,8389238816),(1818,135802303979684),(1819,292188910518474554870438731817),(1820,126457663250599),(1821,1630405),(1822,9003074084491282948260),(1823,4612240021110173220910),(1824,495452588557656105),(1825,454892702644117512),(1827,563013731203326020),(1828,67102024384000181699788852),(1829,522473088689479712),(1830,309520072691855418098375311389),(1831,572022031244599355),(1832,7248289833),(1833,720662262109503621),(1834,2576128490155799620174094440710188),(1835,32644797564239924219559980),(1836,7121258459652959781012),(1837,13503584174888914108457),(1838,77378373754328316653076637),(1839,35738289143849),(1840,463922444504588329),(1841,563013732343963701),(1842,9408843898519966613556),(1843,117661570228375),(1845,722989929860829607499663720452),(1846,901165),(1847,139102583685172),(1848,4501284810151336255514),(1849,2150158270771006118245676664365100),(1850,2150158270771006118245676865724465),(1851,628947291553228117385169780764),(1852,7121289977151286526046),(1853,8389509197),(1854,6375989316),(1855,981897982156111924),(1856,1031430429688086685),(1857,8523358249),(1858,14905446628856175190060),(1859,51682885427238),(1860,5704785949),(1862,8486204891529061244949),(1863,2150158270771006118244576951386156),(1864,981897982156128310),(1865,77380661164108104280064160),(1866,77380661164105355031216285),(1867,69826236653615),(1868,981897982156013608),(1869,2150158270771006118245676999884844),(1870,9445602261084029599901),(1871,59243416400319521383055493),(1872,563009333223759925),(1873,554006529867948068),(1874,157907634940062743282098514886717505421318),(1875,14905446628856040955950),(1876,6198808639032118452264),(1877,4612208486565724725284),(1878,47834259185671),(1879,134152566628500),(1880,531476439183843350),(1881,1153061707239112815),(1882,1958065),(1883,4280108551390592573478),(1884,562985691710447648),(1885,14315123785353289572356),(1887,6241755206),(1888,1031427681043259561),(1889,6715272442052010844223),(1890,981897982155915292),(1892,544759510679549847462585999500),(1893,869299743725289634),(1894,1144000075715551317),(1895,6912606255),(1896,35737819275296),(1897,10847144917140509089798),(1899,619027450555899340452879679642),(1900,792729753027379335),(1901,819754094066827287),(1902,531472590289010695),(1903,9408915964910768808070),(1904,3221594149),(1905,10884056434532395089986),(1906,76775866388575340004229286),(1907,5192928284428645734132113135296674),(1908,1409351685),(1910,76775866442592144233513108),(1911,2251617368972795316747496375877660),(1912,9408965512751395758175),(1913,9076843046385531273315),(1915,7121298999746992775313),(1916,1135000024628928636),(1917,73753035317191154599231620),(1918,815247201072857245),(1919,262472003526792244403747471364),(1920,55531042127901),(1921,1324114368224616454),(1922,56631425949743),(1923,563000536661114948),(1924,1958125),(1926,30830043550556200395390980),(1927,1004424227167240348),(1928,8560320691076750287017),(1929,14315123807345938309124),(1930,3136216737647807332357),(1931,74356280534697629862477956),(1932,1107986125593821331),(1933,17614319690372888063741565640496234533),(1934,9445602257236074447005),(1935,1315888263552679600365969981277125010969133079),(1936,837766848812695697),(1937,262473513614020486333089488900),(1938,2400521),(1939,7248289809),(1940,69825901346881),(1941,307041168638452088749129244700),(1942,9371648620261259255829),(1943,633901773675207332047424340128),(1944,56825601668094157741260933),(1945,9408979014204631015586),(1946,5192928284428645743144262272819362),(1947,9408979022452780179613),(1949,4697956369),(1951,1076464776828543126),(1952,19275956037725488262696616445012508678),(1953,68727664771132),(1954,131407076245671),(1955,851279296895164548),(1956,9408979015304142626978),(1957,77077581330114941900103842),(1959,9335151509363181977757),(1960,2150098845719558045365482201071620),(1961,9445872513899338244253),(1963,633901772789696058665725083805),(1964,707147614802550920),(1965,4697956359),(1966,14905446628856108064800),(1967,9408884439714383716527),(1969,69827377872990),(1970,1040401),(1971,572008833883758630),(1973,8412417914134711410709),(1974,1783520567308533806),(1975,1842030526073356337),(1977,9445881522746383933623),(1978,77078356151939224357576866),(1980,522449995925061652),(1983,727939572700690847966047551493),(1984,572022029969711126),(1985,7248125989),(1986,368677),(1987,860289795288826018),(1992,522450546083667988),(1993,571983612630984110789880373270),(1994,423386197420032007),(1995,100609542119447),(1997,14315051718961883398148),(1998,3099179116718851145732),(2001,4686004449718382747689),(2002,4990044759106894469259077324824638),(2005,8523265057398753345686),(2006,26391030824977),(2008,454896551404675113),(2009,2150187976797813011479619313131526),(2010,116011228913830),(2011,77380587498711402630520873),(2013,105565935550637),(2017,522473088689184773),(2018,1139544859096817827),(2019,1957996),(2021,65894242622850078675615876),(2023,139648446742561),(2024,105563585773601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfbc087817f09e5 0x1b523b1c01507e2 0x1d8c76147658bde 0x1d5e3ab86a702d6) (w 0x35720c5c5290315 0x1d5c3d985298aae 0x114422585648eaf 0x1eda3b1c6f7002a)) (q (w 0x1f6608787bd872a 0x1d8c27986af0f79 0x541f883ef0fb2 0x16fc14086228ec7) (w 0x1acc50947bd8b8a 0xf6c4a683e08fb3 0x1d8c61287ac8ffb 0x1a443b18c289007))) (q (q (w 0xb147b387b6900f 0x1aac2e4866b037e 0x259438487e30c0e 0xfcc40386b10aae) (w 0x1a1c3b183f107de 0x1eda401c0151006 0x1f8c30486af0f1e 0x159427948078d56)) (q (w 0x1bdc1f883ef021e 0x159600a84510896 0x25943848b030fc5 0x6fc07b84f30a8a) (w 0x1edc15d89a505f2 0xfcc40188050aca 0x1d8c00a83f107de 0x29ca2b2c8070d22)))) (q (q (q (w 0x1e6c341879d10de 0xd5440289070bce 0x1c8449e8369182e 0x57c3d68ec50d7a) (w 0x15b4288851f0a42 0x15143ab8b9d0ad2 0x111422585650f66 0x1d8e520801508a2)) (q (w 0x25f45d3851f0f59 0x22642e8480386ee 0x264c33581ad0d8a 0x1a2c42489f705d6) (w 0xae415d81bf100a 0x1a5c40182f905ea 0x45c08c879f0f6e 0xfb41f984f5021e))) (q (q (w 0x11442258757173a 0x1d8c27980f7088a 0x1a9c00a83f107de 0x31ba401c5650f66) (w 0x1c8440783570ba6 0x4643cf8a8b0f5a 0x200c3ce84f5021e 0x112c3ab8b9d07e6)) (q (w 0x1d8c279844508a2 0x1a9c00a83f107de 0x24d22b2c5650f66 0x99c29185150a9a) (w 0x189c316856f0ada 0xd1c0cd8ea28eaf 0x132a33fc67f1466 0x1a34288852718ca))))) (q (q (q (q (w 0x104c77181d28ec7 0x16fc0ef85d29007 0x151c2b448078b92 0x32bc3d688158a2a) (w 0x111422585651876 0x7ea40cc01508a2 0x1e6c71382911302 0x1f8c32585cb0626)) (q (w 0x125c20c84cf07d6 0x264c2cd877b031e 0x17bc2a68e110d12 0x1b542b48b990bce) (w 0x1e641f98a130db2 0x1e7c33783ed07c6 0x1a5465787ad1b16 0x111422585651876))) (q (q (w 0x207640c801508a2 0x13641ff81150f6d 0x159c2098dfb100e 0x1d5c3ad89350fc6) (w 0x398c30382670416 0x1e742f486270c5a 0x361c265864d0d12 0x149c4028ec51466)) (q (w 0x207428885230ec6 0xfb41f1879907e6 0x1e7c33783f107de 0x30ec65787ad1b16) (w 0x1144222844b0aca 0x30ea1f9c819002a 0x1114225856519ae 0x8aa3b1c01508a2)))) (q (q (q (w 0x104c6b7422b8d1a 0x99c3ab89350ace 0x1614313862d0336 0x132c344879d0a46) (w 0x206433783e30f32 0x1b2c35b86410c7e 0x201465787ad07e6 0x1e7c3b185110456)) (q (w 0x112c2b28c3b1b16 0xfb41f88451088a 0x8ac4028d37002a 0x190c3b185110d9e) (w 0x362c337879f07e6 0x159461d8caf0f5a 0xfb4225844507e2 0x1372115c01508a2))) (q (q (w 0x2a8a1f1c6390c82 0xfc61628af100be 0x10f459c804b186d 0xfec28e851313e6) (w 0xb6406881a087e7 0x114619682bd05ae 0x137606c80e70f69 0x18e6083810b0f69)) (q (w 0x1ed23abc0eb19b1 0x1ed23b1c07b00ea 0x67a3ccc07900fa 0x1cb436687431ca2) (w 0xe18a80031722 0x2aca18acde11895 0x226c2bd8df517f2 0x23240f886950cea)))))) (q (q (q (q (q (w 0x15a476e8efe8d9b 0x15dc2cd83f50bde 0x179c34a889b119e 0x2644547479d8d12) (w 0x65c460879d1192 0x1a5444d88cf1082 0x19d436c86410c7e 0x1e76318824b031e)) (q (w 0x17d42108de109ad 0x233c46486cd1182 0x18fc3218695099a 0x92c36c86b50c82) (w 0x32c062879d0c62 0x22ac75582d11c12 0xd2433a833713de 0x1a2471e44218a4e))) (q (q (w 0x1e7421085e91182 0x63c2f380cb018a 0x22ac75586311c12 0x149c4f78349066e) (w 0x234a065c67505a2 0x1b8417444218a3e 0x12ea2fac6870cc6 0x1e22317c67d0c5e)) (q (w 0x121404c46cd8826 0x1e760bb86e18146 0x423f1c2ab14b9 0x14ce29c85330f3a) (w 0x1fca29cc6af15fd 0x91c1e048198c66 0x13d4455481d849a 0x22262bb8a7c9093)))) (q (q (q (w 0x235e05980b90285 0x52c282c5050269 0x24f619a8b9491c7 0xd2e1a585f10c61) (w 0x22da4a3c9730245 0x3a724e6c84919c2 0x335c29387f30e46 0x27a601688d3104e)) (q (w 0x1fc6f08d030fa9 0xd1c19a8fb2947f 0x23f4476888d1f2a 0x251c6f082bb132e) (w 0x22dc0f8866f119e 0x27a456e494781ee 0x63c08d8947116e 0x32c3f9817501ca))) (q (q (w 0xb4469808b10b2 0x48a4a3c881116e 0x3940ba8947147e 0x22c42c80cb0fe6) (w 0x212445b802d11a6 0x251e4e688811156 0x1fcc12a84f10295 0xb440658d810372)) (q (w 0x1fca4f4c02d11a6 0x2f44748a3f9626 0x1f5403a87b31b4e 0x27a442c868d1a06) (w 0x48c01688d31102 0x22ac4a389cd1bc2 0x48a05ec849116e 0x1fca05ec0bd0066))))) (q (q (q (q (w 0x234c49780e50196 0x22ac42488b7005a 0x251c6f089e8925f 0x22ac42488b7125e) (w 0x27a61788adc928f 0xb6c20d849f1f39 0x378447c84d909b6 0x63c0658947003e)) (q (w 0x234c07b866f0d2a 0x22ac42488b7005a 0x149c22a84da8197 0x21b473b8de117ce) (w 0x234c4f488b70d2a 0x1a3407b88b7005a 0xd8439183da88ab 0xbe41bb8a3f128f))) (q (q (w 0x11544b98de111f2 0x220434a80cb10b2 0x22ac01688d3139a 0x2f407b8849116e) (w 0xc543f940bd925e 0x234c05e815f02ea 0x22ac42488b7005a 0x3a7a05ec9cd1102)) (q (w 0x2d41f740cb8816 0xa1c049403d807a 0xa1e52c8716816b 0xc5608681091009) (w 0x108a22acb311a91 0x1c5e4f9843d00d6 0x212608981111009 0x2ff2497c2ad0379)))) (q (q (q (w 0x19c42f68ae10486 0x27361608b9492e7 0x18b24f4c1751d29 0x284c4274a3f8532) (w 0x29e43f18a9c9483 0x294e40b856a8fc7 0x2d252cc9ab10b1 0xfdc48b40b58922)) (q (w 0x5ac4224a8f8186 0x2a5620a8e169523 0x160c36d861112d9 0x2b0622c8568953b) (w 0x160c5608f831269 0x2574308860f12da 0x1c245d28853108e 0xe5438386b90c7e))) (q (q (w 0x2fe46454ac18d3a 0x1a9c7998b60958f 0x1c843538f3495c3 0x2b863908ae095ff) (w 0xbfe33482ff09e5 0x144438f8c150de5 0x1af42b6856f0a8a 0x2c4e66288289607)) (q (w 0x268615189a11259 0x2022597c55710b1 0xcac3cb480999a6 0x28061fb8a008f2f) (w 0x1c0c59ec475086d 0x4642794b458aa6 0x10f402584228233 0x154c2b44b5f886e))))))) (q (q (q (q (q (q (w 0x1b547778f629733 0x1acc54f8a930622 0x21641bb8cba976b 0x1fec52e835507b6) (w 0x215c69e82de97fb 0x3d427a884d1cde 0x2c00981f1026e 0x210c34b81e110a2)) (q (w 0x17c03c812303ba 0x126c24c8a94981f 0x307c25e89170b5a 0x308c52b4a958ce6) (w 0x216454c8b310aa6 0x1474289885706ae 0x30c4918a950a3e 0x211c3ee81750246))) (q (q (w 0x1e402287fb10a6 0x784428805f037e 0x17e0ee88430d2e 0x34f442b872114b1) (w 0x303c0af81790f82 0x13d4425405f80be 0x2a562b7852114b3 0x341c42b4c0f82ca)) (q (w 0x303c60ac84d1cde 0x1f740ba8bfc981f 0x784428805f181e 0x309442b405f83b2) (w 0xa9c1ef897506ee 0x1fec1aa8bfd10b2 0xa24510435582ea 0x29644264289811e)))) (q (q (q (w 0x340c2b785510a3e 0xe8c14487c102d2 0xea2144c6c90e46 0x21641bb83a99662) (w 0x215c11e872107ae 0x1f740ba83b10512 0xd5402f8079054e 0x215a144c7dd10a2)) (q (w 0x155c28f88590e42 0x21324bac56d0ade 0x48c27a80f71b8a 0x5a44ba884b1246) (w 0x1e41eb82b30f82 0x2974428835502ea 0xa263ee87fb0512 0x6a447283a910b1))) (q (q (w 0xa241bb83cb042e 0x21441aa805f00f2 0x86a144c7dd0ff6 0x17341aac21d125e) (w 0x17c03c800b0512 0x15dc2e58e0c8513 0x8c5a2898e8753 0x19141ab8cef10b2)) (q (w 0x10f422e88570c82 0x26b45458cf30eee 0x213c33987fb10a6 0x1a5c41e492f93aa) (w 0x30c1d4892f0d22 0x362c426810d0246 0x5d402f8079008a 0x337a41ec2890fba))))) (q (q (q (q (w 0x1f04426892f82d2 0x8741aa82b30752 0x17e03c805f0016 0x19145de83ff0779) (w 0x213c2a888571992 0x36142e5884d1cde 0x2ecc07b805f09ea 0x20f442589230246)) (q (w 0x1e442988470512 0x305402fc7dd02ea 0x48c27a80f48513 0xa240058013021a) (w 0x3d602f813700f2 0x13347378ddd10ad 0xd561ca88428513 0x57c1448a951099))) (q (q (w 0x1e3202fc05f01ea 0x24d207ac4ff0156 0x25cc7828b6f079a 0xc22144c6090ae6) (w 0x13fe35782cd0222 0x1e362a285571c91 0xefa41ec54b1269 0xa2452b4973848a)) (q (w 0x211c598891f0db6 0x1a445b6885110a6 0x259456f8a988513 0x73633781cc92eb) (w 0x263254ac6c318e9 0x1af438c8dad050a 0x2b7e14180929533 0x139e27184e70e3d)))) (q (q (q (w 0x35da311c2850c45 0x1cfe39f80d90366 0x27f62bb85cb13f9 0xee01d84670819) (w 0x2cc01880530f3d 0x1c7c33183048063 0x2b1c69044678d52 0x31436c86dd0c7e)) (q (w 0xaec34b866f12d2 0x41c3cf46dd8692 0x9447c34bb38216 0x19dc00e4bbd863e) (w 0x10bc2438c50803b 0x12fc3248b0097fb 0x12b625686c69603 0x1a2c2bb81b31df5))) (q (q (w 0x1c142830c8d8f 0x2f9a142c6ad03ca 0x2ec56c431f863e 0x2ee34580b7063e) (w 0xc9c5f380b315b1 0x1ab405d866b0646 0x2ee34582c50aee 0x96c17680df0d8d)) (q (w 0x79411f81b30b2a 0x3434582c50aee 0x188a18fc0bb0032 0x2dc186866b0e22) (w 0x122434582c50166 0x15dc18f85c114fa 0x96c17640b78d5a 0x96e34581b30b2a)))))) (q (q (q (q (q (w 0x2dc12d8ad3047d 0x6405d831f0b82 0x6616285770d5a 0x1a2c0db8dd515a1) (w 0x1ef40f4844a816f 0x1ab405b8f170b8a 0x5400c82c50aee 0x18141ad823e816f)) (q (w 0x3754204825b05da 0xfbc0db85990b2a 0x16fc003818903d2 0xb142bb86ad0b82) (w 0x3b5a003c0190d16 0x186c4ab850b132a 0x2cec05b8b9f0d7a 0x1c34582c50aee))) (q (q (w 0x16540db840c816f 0x12bc22386051326 0x15dc35689c90cd6 0x2dc00c868b058a) (w 0x6cc6ea825a8177 0x62634582c50aee 0x1ab40f48a6914f9 0x1eb218fc2c50aee)) (q (w 0xc7c3da87b312aa 0x2dc00386070032 0x2de6e181890176 0x18741428e6714f9) (w 0xb142bb80b703ca 0xfb2003c015000e 0x6dc05bc5991422 0x17042df81e907de)))) (q (q (q (w 0x5400c868b0aee 0x8aa05dc6ad000e 0x2de34580b7036e 0x6cc12d84c50b31) (w 0x29b438889570cd6 0x29f40308285061a 0xb142bb80b703d2 0x1c00a80190d16)) (q (w 0x13d4003c0bb0d5a 0x1ab421588d0816f 0x16541ad86048177 0xfc60c840905da) (w 0xfe345857707da 0xfc2cc81b70ac9 0x323c0f28189047e 0x1a2c16286ad0b8a))) (q (q (w 0x1c05d80b70032 0x1b8c302403f8aee 0xbb400884a90cd6 0x16642ca8dd50812) (w 0x1ab40c483ef036e 0x2dc00c868b058a 0xfc21285770176 0x11fc6994007800e)) (q (w 0x2dc003800f030e 0x26e2003c68b0aee 0x3c6478b400f8952 0x542dc82c51b86) (w 0x33fa003c6ad000e 0xd4c4f5801995a6 0xb143568be713ee 0xfe00380150d16))))) (q (q (q (q (w 0x2de34581b31b61 0x1a2c76589eb13c5 0x96e0858ac88313 0x370c1154285858a) (w 0x2b4c0c44285850a 0x172400a82c509a2 0x1c2bb86ad03d2 0x2b6456b8188863f)) (q (w 0x62191c0150d5a 0x2d4c1a989eb06be 0xc7c19180b30456 0x1a2c16286ad007e) (w 0x2b6a003c007002a 0x1ab42cf81070e7e 0x1e14280070d16 0xb144fb8b1f15b5))) (q (q (w 0x1c06c82848033 0xfe6c58834800f 0xa7c58240b39066 0xc7e1d083d6850b) (w 0x1f9a191ca970b25 0x227c42688b51456 0xc8e3448322864f 0x112a1f6c3fb0ff1)) (q (w 0x25321f7c0db01d2 0x124507444b8596 0x327a23fc6a30096 0xb2411544af8c02) (w 0xb9434581b705d2 0x13463248eac898b 0xbea285c01511c9 0x29fa2b2c2f91da6)))) (q (q (q (w 0x9c448746018ae2 0x1a1c7e2460599ca 0x1b8e3908f728d8f 0x24ea31cc10f0c71) (w 0x61c01e47118d1a 0x1cfe1188978807b 0x34e2468c17313f5 0x19ec731493b8d46)) (q (w 0xf1624783c492f3 0xf324dcc69d1749 0x193c62243cd8d3a 0x6261cf818893c7) (w 0x1eea4fdc67918e1 0x14f47ab46c78d8e 0x283e3518ba28f77 0x37ba508c67d199d))) (q (q (w 0x1ab467f4a2b8bae 0x29b633d8d4094d3 0x240a065c0ef0195 0x1a8c0dd40ef8dca) (w 0x176e34985da8377 0x3aaa351c6bd1941 0xfec31746e58cf6 0x6675780188c5f)) (q (w 0x37f2481c6871659 0xf9c4664a7d8d42 0x201e3568806919b 0x1142563c6a1158d) (w 0x1a4436b44518d02 0x2b6634d8f928daf 0xb7a1dec3e70779 0x2fa44ae42df8d3e)))))))) (q (q (q (q (q (q (q (w 0x1b060b786c087cf 0x24a4aec1f11339 0x26e051809b04f2 0x353213cc60f121d) (w 0x12e475086e50bce 0x2c5a56dc33d07ea 0x255c5f84b058bae 0x142c11d8956962f)) (q (w 0x2cee008822a965b 0x2aee55d8c0d0c95 0xd1c0e6824b132d 0x13e436c4ba38cde) (w 0x362c4504ba58d6a 0x2fa6765830497cf 0x7ea5f8cdbf10e5 0x43c58f4bef97de))) (q (q (w 0xc4c18882f8981b 0x305607382e4981f 0x30666c5802d1145 0x22ba611ca2b0c4d) (w 0x11d47b14c199832 0x11643b24c2988e6 0x137c15583d68ecb 0x6cc265850b047e)) (q (w 0xb9433482c70296 0x23a40ba808b0eda 0x3c634680f106c2 0x303c12685ef179d) (w 0x20ca26fc6d90daa 0x16ba5e7c83f005a 0x22d2615c26904e2 0x10f261dc8a91b16)))) (q (q (q (w 0x19d44cb4c438e3a 0x2d362888b4c988b 0x312e07380d90f59 0x22ce28885211165) (w 0x280e06180e31405 0x1fc2628cdc5118d 0x11c23f45b18b62 0x265c1a28910808f)) (q (w 0x1d43d6447f8cea 0x4243d64c6580f6 0xe044e34c67821a 0x31b614e87d298d3) (w 0x31be27a8a4d1169 0x16c4411854301e1 0x31bc43f84f5116a 0x267c53f88c681e3))) (q (q (w 0x239c04881bf0c0e 0x153c1bb82f71bee 0x199c07888d3128e 0x23a40ba865d0572) (w 0x1a34637887f0b62 0x3c627a88b50d2a 0x21ac16287970ead 0x150e469887f01e2)) (q (w 0x2445548f9709b1 0x3142048c4190a9e 0x2c7c4ab80f7151a 0x208c47488010a86) (w 0xb144fb84f5116a 0x1a3407580f110d6 0x3c627a88b50b62 0x31b22a1c3ad10fd))))) (q (q (q (q (w 0xdac5aa883f02e6 0x1fc407189ed08f6 0x208c60685110a42 0x43c183837715ae) (w 0x362c45a86a7058a 0x20fa1b5c0f11152 0x150a23dc16b138e 0x11ea1b5c87f06d6)) (q (w 0x1554360447b8702 0x3fc4ac81d28a87 0x89c6078b21031e 0x1dc4071835105ca) (w 0x14844d787f10eaa 0x22fc38e8b591902 0x19cc16888971196 0x7c407888a90d2e))) (q (q (w 0x155470b41d38656 0x148404f8045122e 0x280c3f887ad0936 0x343c06180e301ce) (w 0x91419581d30b8e 0xe045bf83bf0776 0x22a433988cb02d6 0xdac435847b01e2)) (q (w 0x357443f409f90fe 0x27c46981d38aae 0x303c1228b90844f 0x5ac1df8bed0776) (w 0x315a23dc3810d2e 0x231460045b18c9e 0x3c445488d3013e 0x3be42e38c428d83)))) (q (q (q (w 0x171e07888a900ce 0x311c113858b1801 0x3c445486c10dee 0x1d5648287f08d83) (w 0x1d52360c6c105c9 0x22a4113815f02ea 0x171c091422781e2 0x362c45a8c67044e)) (q (w 0x1b040d580f11152 0x38c46287f08b8f 0x171e07888a90b8e 0x12f424c849b1c2d) (w 0x311c2b446c1922e 0x38c29087f08eab 0x1e5e07888a90246 0x1eb623a8af30c55))) (q (q (w 0x108a4a3c2c512dd 0x1e2c3a687830aea 0xfec1fe87ad135e 0x144c28e8a890876) (w 0x1f4c6c588971196 0x319402a894710d6 0xb443aa879700ce 0x11400985c7107e)) (q (w 0x22a46c588b5021a 0xe5447b457581e2 0x30da3d6c0f70eab 0x7145008a2d08ea) (w 0x2db47b388e7038e 0x225c46583950f1e 0x48c33986911b16 0x3c44548c470f5a)))))) (q (q (q (q (q (w 0x15d462588d30d22 0x2a723d6c5c7107e 0x1c1c384863f0d76 0x32ac20884f30a8a) (w 0x1a2c45f871d1702 0x3bb41bb80670ca6 0x43c35785070246 0x15d462587ad10d6)) (q (w 0x22d444b88d30d22 0x3c445486731b16 0x43c578836a8aeb 0x22a46c588b510d6) (w 0xd4c099436b81e2 0x12ac39b84c51d02 0x1d46328c4b0592 0x32a4345899d0fa6))) (q (q (w 0x10ec21e84110e3a 0x22d42e3883f00ce 0x1cde07888a91b16 0x38c2b781650fe1) (w 0x27c39b81230f2e 0x22cc2b4409f8aea 0x319c6ae887f15a2 0x362c45a810d1896)) (q (w 0x27c07b82f90572 0x171c2ba836b0d2e 0x1e2a39bc0f11152 0x280439b854b0aaa) (w 0x71432482c30e5e 0x319c17a82f9003e 0x225c465809f01ee 0x1a5c41f8d8b116a)))) (q (q (q (w 0x19cc2e3857506d6 0x7ea04fc0f11152 0x28fc12585ed0dfe 0x15545c989350532) (w 0xe441c5815b0a96 0x20fc37b88971196 0x22a42e3857506d6 0x2d8a0adc09f01e2)) (q (w 0x300474083d7058e 0x15a40b288b30fe2 0x340c43f87d30ada 0x27c1bb815b0702) (w 0x15d42e3882306d6 0x27e11380f11152 0x33aa078c671180d 0x11744c7415b86ce))) (q (q (w 0x89e1fd89170eee 0x139a1b5c007115d 0xa5c63545759966 0x15ac0b28bb4852f) (w 0x1bfe2a786048b8f 0x2a643ee85451b91 0x1cde39087fb1e6e 0x2bfc42789d50ff1)) (q (w 0x1fec2f384691cca 0x144435e84f51096 0x2464319823c8f2f 0x1c8439b85110f2e) (w 0x15a239bc6a70762 0x18c471f87978aaa 0x3bc431547ad8db2 0x149c49148238ad2))))) (q (q (q (q (w 0x2d1244bc56916f2 0x1ddc34882270c82 0x20c40618859135a 0x1ac08781790246) (w 0xfec15a843d00ce 0x15ec42984f51096 0x22ce42b8e6f0ce2 0x256432580031af5)) (q (w 0x1a4c2b9860d0416 0x1e0c78080a90e2e 0x11043c5898f0e6a 0x27cc5c08475044e) (w 0x17b427a884b07f6 0x39446a4806b0bd6 0x211c4298a09056a 0x215c73784cd0ce2))) (q (q (w 0x22cc4228003853e 0x22ce27a8e6e8153 0x31ec42548f790ae 0x2a605487c111ee) (w 0x19043ee8b451ba1 0x1ddc11385110a42 0x179c1fd8853122e 0x161c3558ef291ef)) (q (w 0x6fc0e381f510a2 0x148470782fa9233 0xfec2c3862f0c8e 0xc6c105871692df) (w 0x11d43c5898f0f06 0x25bc0fc857f0c56 0x214c2f585ed11ee 0x2e0442284cd108e)))) (q (q (q (w 0x104448c806b056a 0xfec34b843d086e 0x19c473780a91086 0x7c42bd88570ba6) (w 0x1fe450883f28153 0x133442388530152 0xc42b83fb1cde 0xe42b8e6f14b2)) (q (w 0x3942054c3431245 0xa1f9c0030bd2 0x1a6c11c47179516 0x1fe659c84d68473) (w 0xa47bc3f51505 0x45417d49199646 0xcac18f8cd11086 0x6640f988590d6e))) (q (q (w 0x26dc50986370c62 0x17a4423885316ae 0xa843e081790516 0x13d442686951232) (w 0xfcc42287171096 0x2ce421d496f8006 0x16144cfc93503f2 0x211c429863f0d6e)) (q (w 0x246414c82910cee 0x25bc29185e9003a 0x291442149ad8006 0x271e34a8179063e) (w 0x271c42c854f17a1 0xcac5e283110626 0x214c29389ad149e 0x1f0414c82910516))))))) (q (q (q (q (q (q (w 0x213434a89190542 0x211438b884b09ea 0xe4b7800307e6 0x29021f9c4130875) (w 0x113429f47178d66 0xc427453f8886 0x25be0f488049233 0x1e040df87451cd5)) (q (w 0x1ac20884230b92 0x167c21e843700de 0x271e7418858935b 0x8f44f6c6831999) (w 0x144428f852110ae 0x2cbc348891b0ad2 0x2464652810f1f56 0x1fec42589c7108a))) (q (q (w 0x1bf426549c790b2 0x7a440280e90816 0x287c18383030cd2 0x1ab4672891b06ee) (w 0x2164426854f0d22 0x15dc27a8e6f10ae 0x1bf648c89c70d12 0x125426585110b8d)) (q (w 0x19bc2a788531992 0x215c42686890816 0x246407484f51cde 0xec437e80f7168e) (w 0x21122e3c9c710b2 0x215c35985c7159a 0x271c27a884d1cde 0xddc67245c790b2)))) (q (q (q (w 0x1c5a111c54f0446 0xddc38286071c52 0x43c42583030a3e 0x1acc111884d09ea) (w 0x171c41481df0d22 0x1234311422390b2 0x27cc208880709e6 0x257c3338deb109e)) (q (w 0x43c4258d6b0606 0x88c42b8e6f09ea 0x171c41481df0d5a 0x172c0d4885c8447) (w 0x93c6d188048b8f 0x1bf63fd885d034e 0xfd452780a90995 0x14442c28a830c7e))) (q (q (w 0x362c42b85e916ae 0x2a64268e6f194a 0x1c5e403871309e5 0x69c40280a90856) (w 0x35a442286ad031e 0x2d04427822303be 0x1c5a054c7fb0b8e 0x31f437947178d5a)) (q (w 0x23d40b3872710bb 0x94412984e30f82 0x201403e8217055e 0x198c38b85b30856) (w 0x35a4422822d0596 0xb3405486fd0b8e 0x1bdc2ef86550cce 0x77c181895f0b3e))))) (q (q (q (q (w 0x59e11187fb006a 0x1f0403f8f21042d 0x59c7378857164a 0xd42e3884f0152) (w 0x21144af83030ff6 0xb3433386551ad2 0x167c37b85df0596 0x3d2a01ac1df0446)) (q (w 0x215a054c5cb0b8e 0xa2c0878e6f1646 0x2a442781df042e 0x2a63fd8223006a) (w 0xd4054807d168d 0x2a40d38b468153 0x326c38f40a9806a 0xb2c11f88990c36))) (q (q (w 0x255c46c86630cce 0x88c35687fb0152 0x20a201ac03503be 0x39fa054c0350006) (w 0x59e3448a971b62 0x138e11f89c91361 0x10bc22189891325 0x36442e0841103d2)) (q (w 0x1a242bb82230d5a 0x119a221ce6f194a 0x213c22185b9090e 0x2eda243c2230152) (w 0x42c6b48d2d0e4e 0x39bc2dc8487085e 0x2a442782230886 0x59c14f8986885f)))) (q (q (q (w 0x22f427186c3108a 0x201416684a7143e 0x32943448829168e 0x6fc3fd8223006a) (w 0x10bc2e481e903ca 0x2a442785770d5a 0x59e0da81668887 0x121e3fd86c31392)) (q (w 0x33f407b88bd0e4d 0x29a427182cb092a 0x1a244268e6f02ce 0x110c2438bb70ff6) (w 0x1ab421785c903ca 0x2a44278577194a 0x140c26541678446 0x121c38f8167094a))) (q (q (w 0x88c22180e90816 0x17240f28ca50d12 0x213c2bb86ad085e 0x28943ee41678152) (w 0x340c2b687c102ca 0x110e2a28481091e 0x132c0da85110159 0x1c7c33086b11392)) (q (w 0x19bc3fd840b0886 0x1d2c0d140ad8d12 0x7ec100806f00d6 0x138c4228241053e) (w 0x29416684a7117a 0xfbc0568b47100a 0x6fc0f281e902ce 0x211c3fd842f0b92)))))) (q (q (q (q (q (w 0x215c41482230d5a 0x329434485771cde 0x2b6054884f006a 0x1b0c73f85ff0645) (w 0x7a42da8805143e 0x186434485770d5a 0x352442241678446 0x1fec27181671ad2)) (q (w 0x329434485771052 0x181c054884f006a 0x2d1c11180ad0c36 0x129c4b7830c82cf) (w 0x1ab45a381670cd2 0x2eac2c94167994a 0x36320d1c40b0d12 0x15dc33481a30b6a))) (q (q (w 0x2a44278ca50c0e 0x166a0d1c0ad02ce 0x68c27181b51756 0x181c30d81670816) (w 0x15dc6528689015a 0x88c3fd80a9109e 0x13cc2de871e8153 0x2b46d98e64815b)) (q (w 0x3eac3318655036a 0x1fec45e8e051ad2 0x213c2bb82230d5a 0x43c01a88290006) (w 0x15146ae41678152 0xc3635e87268347 0x181c0d18a870e3e 0x43c11186ad1a92)))) (q (q (q (w 0x20a40b388450152 0x2e2c38f4167806a 0x211414f87270d7a 0x212411186ad150e) (w 0xd441480a902ce 0x25ba191c8450346 0x88c45e8d69059a 0xc8c05481671092)) (q (w 0x59e491814a8153 0xddc1d08b131089 0xd611180350152 0x38541b885fd1a45) (w 0x275452b86830c0e 0x211c3fd843713e6 0x215c0d186bd0762 0x9740b981488153))) (q (q (w 0x268409a8d230f82 0x38541bb83a506e2 0x1af41d887fb0e3e 0x24fa09ac56f0a22) (w 0x12ac54c81350e1a 0x32a427986530cd2 0x1abc3fd80a90822 0x2f345c98b7f021e)) (q (w 0x5ac2b785110346 0x308442b84b1194a 0x2a60b5856f13f2 0x216401a8cbd10a1) (w 0x337c42640a98152 0x2a40b5884b09ea 0x98c13385ae8153 0x1a4c61583bf026b))))) (q (q (q (q (w 0x88e29185688347 0x6fc6b48a7110b1 0x21444768aa901ee 0x13347378857006a) (w 0xc8e2a880a9108a 0x340a1d2c9411009 0xfbe05482f10f1a 0xfbc217c51f05c1)) (q (w 0x213427a884b07df 0x98c31544438646 0xcac49b87ad0c1a 0x214442382b3178e) (w 0x1f0468886af006a 0x212c28f86c90886 0x1514191884d09ea 0x21142ab88590742))) (q (q (w 0x198c2ba44438152 0x381445e8d6909e6 0x12061d086af021e 0x15142ab88590886) (w 0x2a44228323109a 0x13d46f3884a8887 0x110e2218323109a 0x43c418897510b1)) (q (w 0xd4054884510a2 0xbc422188570f1a 0x8240548323109a 0x212c1f780a9108a) (w 0xd6191884d09ea 0x2a60bc8f650f81 0x82601a88ef1085 0x191417d8c5d0b59)))) (q (q (q (w 0x1cb2191c649092a 0x5ac58143ef86fe 0x18ac72886070bce 0xa7c001884f0d06) (w 0x308442b44438d4e 0x110e42288590886 0x159c3d28bf71269 0x9344d68ba107ee)) (q (w 0x1aac2bb86070c22 0xefc22a862b1ca2 0xe0c6a186db16da 0x214c422829f0886) (w 0x34444218697108e 0x213c4258d8b194a 0x110e01a88290006 0x166c6c08cb70371))) (q (q (w 0x28fc4d685e707ea 0x15dc49a82410532 0x181c308860f0d56 0x252c4dc8aef10a2) (w 0x144428e85130ace 0x215c341823d1c5e 0x211c42987dd0412 0x362c65288430d2e)) (q (w 0xd4001884f1096 0x20a422180a90762 0x1ac2db40a999aa 0x211c3a3872f038a) (w 0x26aa22ac0351086 0x152c2b440a98152 0xc8426f44878a3e 0x214c4be815702ca))))))))) (q (q (q (q (q (q (q (q (w 0xd44218697108e 0x121c2aa85690ade 0x28fa190c51f0ad2 0x1a0c39b44878be2) (w 0x123c1908856891f 0x110c1d880a910b2 0x34440018ca5109e 0x185a054c8291096)) (q (w 0x1dec3d784970832 0x15342a38e110f12 0x1ebc63f8b208643 0x110e49a87890986) (w 0x14542218413112d 0x99c19085690a22 0x211c429862d0c4e 0x1a2433784b10d2e))) (q (q (w 0xd44218487109e 0x1bc49d86f88643 0xfcc2a68497008e 0x3d1c0b340478826) (w 0x15dc1fa859b1b02 0x7c0378b2b087a 0x1f743bd8455092e 0x144428a85270f16)) (q (w 0x24ec2b6856902be 0x20a4023884f10a6 0x59e42380351086 0x704315827105e9) (w 0x13545ec8e270522 0x1dec24b84cf07d6 0x11c0b385471c22 0x211c42983210bce)))) (q (q (q (w 0x210c33784b10d2e 0x213c34480351052 0x11c2918cd6808f 0x2a400184f5109a) (w 0x22cc42b82091052 0x38ec2c940038152 0x2cc435585770b7e 0x190450040478c0e)) (q (w 0x11c52b87050153 0x212c423857b0d06 0x1a5c5b684f51a22 0x11e42b80351086) (w 0xd442185571581 0x13d46888167909e 0xe4c1238a2a8413 0xa2431583cd0c4e))) (q (q (w 0x15ec2e582899662 0x212c28f851d0412 0xd442180031c5e 0x167c144420989ea) (w 0xd52144c0351086 0x57c0a34321806a 0x26ac0968d3f007a 0x39fc4d483f5001e)) (q (w 0x10940ed89e1086e 0x181c2df85c10822 0x1b6c0238a570bf6 0xea42bb89fd0642) (w 0x1a0c14488510d56 0x147442387fb0af6 0x14843ee88570a26 0x38bc288884b0a3e))))) (q (q (q (q (w 0x59c10484f50006 0x215a007c4f51a22 0x3c4268e6f1542 0x3e01a8843072a) (w 0xfca01ec54d0ad1 0x136407b812300ce 0x248c0ba80478826 0xf428f85270fba)) (q (w 0x15342668e6f10ae 0x4b45268844825b 0x1592096c0351086 0xc0f8869711f2) (w 0xd442187890ea6 0x14542918cdf0ace 0x214c2668e6f10ae 0x3b6a0b3c847025a))) (q (q (w 0x106c20c8167006a 0x10ec01281ba82cf 0x210c0b384d9086e 0x14542918441006a) (w 0x214c2668e6f10ae 0x337c2b3812d108e 0xd5c548412d99ae 0x15a40af851f10ae)) (q (w 0x216400187fb0ada 0x213427a884b001e 0x2efc42b4167825a 0xc3fd817506ae) (w 0x13d4425800f10b2 0x35120ddc12d109a 0x2df2104cb3715ca 0xa264f987770822)))) (q (q (q (w 0xa2c39d81610251 0x10ec51083fd00e6 0x1044213805d086e 0x3e46be405d808a) (w 0x10f401084be8253 0x3e44d78e170e6a 0x2014022855508f6 0x211c42984950956)) (q (w 0x344401a884302ce 0x13d442585130a3e 0x385a190c12d109a 0x2942aa847b01fe) (w 0x104402e8437100a 0x214c18a832109e6 0x3c42c86a703e2 0x210c3ee81670a8a))) (q (q (w 0x212c289851f006a 0x1fc096884d09ea 0x1c7a02ec0030f82 0x26a41548b510c6a) (w 0x1fc02e88d10102 0x215c35e82090f82 0x1fec2b785110a3e 0x3c42c86a70006)) (q (w 0x13d442581670a8a 0x6ec422812d109a 0x34543e0405d8fba 0xd4421805d02e6) (w 0x24143ee81bb108a 0x4b442684f51096 0xe9202eca91006b 0xacc3ce8081062a)))))) (q (q (q (q (q (w 0xb840b287c10fba 0x59c01a856702be 0x17402f812d109a 0x28143d641bb8006) (w 0x288404982610746 0x5943e087dd0566 0x59c2b3884705c2 0x4b442684f51a22)) (q (w 0x1741ab885700be 0x3c42c803502be 0xd60dd87fb0006 0xc5440284111891) (w 0xd4033807d0876 0x1a9c001805d00be 0x21342a2800f10b2 0x2a52001c167025a))) (q (q (w 0x91c15b400f889a 0x298201ac6270c56 0x162c3f3405d8916 0x284231808c80bf) (w 0x23611682ab16a2 0x4b66e186390a0d 0x59e6c2869306d5 0x25a20ddc1c117dd)) (q (w 0x27ac00142098692 0xaa66488002848f 0x226215bc3630005 0x71c53e43158856) (w 0x1a9436187188643 0xdae2688a0e86ab 0x621d2c5211151 0x2f9a1d4c6530cb6)))) (q (q (q (w 0x2e6436043eb805a 0x239c4cd8d9487e7 0x11562a28de68887 0x11ee21b8a810c55) (w 0x27321b9c3730005 0xb146b642c38586 0x332c06c822a8917 0x3e2af800e891f)) (q (w 0x2e8c54f82231b29 0x72c4f28272894b 0x9ae1c9826b0c2a 0xbe460782691e55) (w 0x9a46da427385f6 0xaec34b88fb05f6 0x129e06b822a84d3 0x2f8c4858b5b05c9))) (q (q (w 0xafc6c9436386c6 0x44c088822a899f 0x1356083822a89a3 0x22ba26fc3490399) (w 0x22aa281c6950d26 0x15d645b85659b16 0x1f922d9c3f51a99 0x38ba2dac7e71b16)) (q (w 0x238c0a145b78a3e 0x25e449a45b986ca 0x171e62080028b7b 0xd1c0e6824b05a9) (w 0x6c60d88c148bff 0x185628f85270fc9 0x6a1f5c3eb1159 0x120c24944ad895a))))) (q (q (q (q (w 0x102620480108c6b 0x24d2231c4630c69 0x2b241154635947a 0xb1407380d90c72) (w 0x1be61a087608cb7 0x2a3237ec0711c85 0xe840ad4705873e 0x17a433b842c82b7)) (q (w 0x1cde2828142885b 0x3ac239dcd030f91 0x106c26c45478a8e 0x28cc2de4105820a) (w 0x16f6086822a8837 0xdfe1c1837f1049 0x342417c82c305e9 0x34241a3893c8587))) (q (q (w 0x1d2e5ac80028e8f 0x1d4e2a881030779 0x1e3606480d10e8d 0x17a45e48a6b0c61) (w 0x14f40a2479d8a3e 0x1f061fd88328f5b 0x389a3eec53b0fcd 0x447e542c18582)) (q (w 0x20b4754883e8023 0x6c00b8b3a8ff7 0x18642b0898c8037 0x12b400b8010900b) (w 0xb0c2f886368023 0x183c713401785f2 0x20a6131874e895b 0x210e29a853d0035)))) (q (q (q (w 0x6a422c32d0e9d 0x1f9a298c5310a6e 0xacc62c45378a4e 0x21263ac8f12908f) (w 0xa1f7c37907dd 0x17bc24b436186c2 0xd7c173484b8bd2 0x32e4360484d8366)) (q (w 0x20d46838bce909f 0x231441984f5118a 0x5cc1588a1690a3 0xb8424884830f7e) (w 0x2d842b088e5131a 0x144429e85351d32 0x2cc35387210fee 0x3f1c4c6448399ce))) (q (q (w 0x32d2248c6a70e42 0x3a64257850b1f8e 0x1a9c24885610abe 0x1bc42f38ce70166) (w 0x120e24183690e42 0x23ea23ec41508f9 0x12462b7897d02ae 0x147c257c6970ad2)) (q (w 0x20fc27a88330de3 0x55c17c48538906 0x15a42b7897d0572 0x38c1f288371d02) (w 0x20cc28f88530006 0x120c41f869709ea 0x214e42088510fb6 0x20ec4178a7b1005))))))) (q (q (q (q (q (q (w 0x223417c83910446 0x23e47ca854709b2 0x20fc34b85510206 0x1f6c42988350906) (w 0x20d2241c84110a2 0x20ac2a285510902 0x22f465381229007 0x233400f8b431ad2)) (q (w 0x20d434a80470f16 0x148c41980e509ea 0x20c441f85150a3e 0x20bc0af81650fb6) (w 0x15b4401882b1076 0xb3445e48039006 0x200c6f1848090a7 0x2d4c00148579056))) (q (q (w 0x20d44018cd690b3 0x120e420848310ae 0x120a401c64f1b9d 0x12ac3cd48578f26) (w 0x1a1427884ca8f37 0x12541fa84b71066 0x4ec29744b78186 0x20bc2b6856909f6)) (q (w 0x12d42b4413b9076 0x12dc2c185eb0276 0x192c604800305b2 0x1c1c5e18317107e) (w 0x1a4433886bb17a2 0xb5c0c784830c1e 0x36545e882bd1056 0x183c2b4851312da)))) (q (q (q (w 0x20bc38387030c22 0x120c34886711076 0x2a7209dc5ed0bd6 0x39e435d86b90df6) (w 0x19c441782d70b02 0x26ec3ed83690c86 0x57c41f813b0c82 0x18aa18bc4830ada)) (q (w 0x178425bc61117c2 0x17b41d8883b062e 0x4ec32089bb0d76 0x20d209dc4830d22) (w 0x20cc5e7831789ea 0x120a09dc5e90276 0x15c11a44f18aae 0x1740428a170132))) (q (q (w 0x1bee6c58bce80bb 0x1f6c41687fb11a9 0x38e07180028ff7 0x15aa164c2c90005) (w 0x193c58648978a2a 0x18445ef862a9167 0x232c01688a491b3 0x23d60b287e491c7)) (q (w 0x3a8a47cca6510bd 0x20741e08c970486 0x3c4240ec3390cea 0x121c49a49198b96) (w 0x25063b2843c927b 0x252e34886b311b1 0x1d843c881e3099d 0x182451f8e51178a))))) (q (q (q (q (w 0x1cbc3b28e7b0a5a 0x26dc5d885f3127a 0x19bc4a58e27039a 0x1ac34884770d66) (w 0x1d6a267cd0900de 0x15643028487119a 0x1bc34884cf087e 0x6960d28002887f)) (q (w 0xa267c8e90005 0xbac00142e785ce 0x13b6276800285d7 0xa283c5070005) (w 0xd4c00142e985d2 0xd7e1af800286a7 0xa075c0eb0005 0xb9400142ed85da))) (q (q (w 0x3b6076800285cb 0xa06cc0d90005 0x39c00140df81be 0x3ce079800281cf) (w 0xa296c6870005 0x1a2c00145598d1a 0x6ae0d580028d0f 0xdd2162c2c50005)) (q (w 0xb1c001437585a2 0xd661ac8002858f 0xa1adc35b0005 0x6cc00141ad835a) (w 0x6de0db80028367 0x6f20dcc2d10371 0xb8c00141bd85a2 0xdbe1b7800285c7)))) (q (q (q (w 0xa1b6c36d0005 0x277c001468b92d6 0x1e4657880028d1b 0xa474caa70005) (w 0x27dc00147c78f8e 0x252e4ca8002927b 0xa4b5cad50005 0x2b44001496f95d2)) (q (w 0x264e5258002930f 0xa4cacabd0005 0xbbc00149a1957e 0x26b6613800285df) (w 0xa4d8cc030005 0x2fac001490b9216 0x20064008002938f 0xa4e6cb550005))) (q (q (w 0x33e400149d59a1e 0x278669d800293bf 0xa4f5cd6d0005 0x360c001458f8b1e) (w 0x27e66bb800293ef 0xa045c08b0005 0x38d400149fd98c2 0x281656b80029407)) (q (w 0xa50bcdc30005 0x1f44001476b8ed6 0x1db63b680028fa3 0xa512ca5b0005) (w 0x3bb400143e587ca 0x29067408002947b 0xa522ce590005 0x3a4c0014a4b9d82)))))) (q (q (q (q (q (w 0x11b6236800294b3 0xa52dce030005 0x35d40014925924a 0x1b1e363800294c3) (w 0xa534cefd0005 0x2a1400149039206 0x16462c8800294d7 0xa538c2d11b31)) (q (w 0x3740014a7b96ee 0x299e533800281bb 0x3ba3abc7570005 0x384c00140ef85a2) (w 0x14e629c800294fb 0xa1dcc3b90005 0x17d400145a98b52 0x1c4638880028beb))) (q (q (w 0xa1f8c3f10005 0x62400149e393c6 0x29fe1688b048313 0xa00cc0190005) (w 0xb4419340b7816e 0xc9e262800285a3 0xa003c0070005 0x27c00144c5928e)) (q (w 0x16c62d88002813f 0xa4a3cc150005 0x122c001412d825a 0x196e32d80028917) (w 0xa0b3c1670005 0xea400144dd89ba 0x6c60d880028753 0xa247c48f0005)))) (q (q (q (w 0x336c001436386c6 0x1e763ce80029503 0xa426c84d0005 0x258c56240039232) (w 0x2ac7cd44038806 0x6543a340ab8942 0x26944b4891101f2 0xa8410144a191f6)) (q (w 0xf9c1198f1a9233 0x1c1c31f88e70ce6 0x8ce38486110c1e 0xf6a4b1c7d91159) (w 0x12d47a14a858a16 0x2e540f186b717b2 0x29b47d881c50e6a 0x289c4b480d10192))) (q (q (w 0x78e33982bb134a 0x2a361ef8e250245 0x1d7c21d84170e65 0x1b6431886b71c7e) (w 0xe2c1c8875e9523 0x3c5416a4a958e66 0x2ae42cb4a9781a2 0x18ac21d8651037e)) (q (w 0x8041fa818f0bce 0x10f448c862d12ba 0x24660f882a100e2 0x2a761008e1b0875) (w 0x1c6a553ca93116d 0xc36352871f061a 0x197c332827f0b85 0x158468f861912a2))))) (q (q (q (q (w 0x181c70a427f884a 0x1b14163866a8b87 0xb942888cf08cbf 0xcac216466b939a) (w 0x24d2335c5e90cd6 0x17a44fd827517ea 0xb1c1ac82ec84eb 0xcc619886f886b3)) (q (w 0x17a42f889db17ad 0x1cc61a187308df3 0x254617b8647172d 0x2736326865d05d5) (w 0x25460e386a112a1 0x25441bb8eb31c81 0x16e611885b892a3 0x26120adc72102b5))) (q (q (w 0x53c17c49858d02 0x3fc17d414d829a 0x35c222414f838a 0x378454f41c581c2) (w 0x276e01c8088888b 0x1d3a554c5911169 0x225644a8ea50672 0xcf419d87dd1169)) (q (w 0x2ae631c87908fbb 0x22d455ec5270c65 0xd8415b87e7157f 0xaac0bc83d69583) (w 0x2b1448c87ca958b 0x6cc16388e5047e 0x2b0417282e9124a 0x20d407586891022)))) (q (q (q (w 0xa847d64ac18116 0x3ac172818f1593 0x2342228aa8959b 0x1d8c0478ac506ee) (w 0x8fc56687cb02f2 0x6dc0d982c70f6a 0x204417282e90e22 0x22c41a80eb0d12)) (q (w 0x111643a8ac1116e 0xcac5608527154d 0xadc45a83610fce 0x3aea222c875088a) (w 0x3446aa899707de 0x111c249809a87df 0x3840408145089a 0x26e0b9800d0016))) (q (q (w 0x275c19e8adb1b49 0x38c17441458a3e 0x14dc5ab4aa786de 0x22d429bc5e90cd6) (w 0x6cc1f088ad0e42 0xb940c781a5129a 0x260a335c39d0a16 0x3ba47ce49838576)) (q (w 0x23ec02684f70962 0x48c0338911134a 0x1f9c2dc80a511ae 0xf8439088b51306) (w 0x1a5c0c7894d04ae 0x19ac1ce850b06ee 0x1e3407c840e91af 0x269447d814f1222)))))))) (q (q (q (q (q (q (w 0xaec34b88b10dca 0x1d1c5ed440f906a 0x269447d80f9172a 0x22c441a840f032a) (w 0x103e33a8697110e 0x85c03f82e10f95 0xab434b89a5037e 0x142c1208377081e)) (q (w 0x1adc18e440f826e 0x26043af8747866a 0x15b44d285550f12 0xaec34b88871162) (w 0x21409287cb02d2 0x1454291814b028e 0x9041bb840f0a22 0x49646b866b0a16))) (q (q (w 0x37b43e5828b1f59 0x10d441a8ced07c2 0x49445a83570e42 0x19ac1ce850b1022) (w 0xe7621a8dec824b 0x33c168891106ae 0x1f9c15d8811113e 0x22d40938746881f)) (q (w 0x37b40ca8f33172a 0x53c0e080f908fe 0x22c441a89a511f6 0xddc34b88871022) (w 0x49e15d850b0482 0x1f9c0938357157d 0x496408866b024a 0x20441ab82091169)))) (q (q (q (w 0x22d41ce82da8413 0x1f9c10489690692 0x3ac07286750576 0x82609280c30a16) (w 0x37b42508f331169 0xddc40888b1106a 0x85a1cec6971222 0x6fc1ce82ad0f32)) (q (w 0x244406b818f134a 0x142c1bb8697081e 0x103e10481250186 0x103c07188c50fcd) (w 0x4960928209113e 0x91c1b281270fcd 0x142c40883a3024a 0x1fc69e87ca824f))) (q (q (w 0x49c4d281bf042e 0x2bf412a87e7116a 0x49412383650786 0x20441bb850b0746) (w 0x2af43f341258d2e 0x2692093c81114ba 0x82634b826d04e2 0x209471f84fb0b41)) (q (w 0x1d7c2f784750f12 0x10bc42543c38be2 0x8243af877f0786 0x22b431582a90576) (w 0x22c431685e90be2 0xc3c3378697110e 0xa2c15989270f96 0x22d4092812707ae))))) (q (q (q (q (w 0x49e45b881106ae 0x18c435b85e91e45 0x2832207cf431b6e 0x29405387991be2) (w 0x293c0d0442f8d2e 0x125a21ac72d0d6e 0x1df420b84350336 0x1cf43a087590e92)) (q (w 0x148c217813f01aa 0x13dc258840f0a2a 0xb5c09b818f004e 0x22c415d837512d2) (w 0xcac33781f1110e 0x22c27b40d5916a 0x98415383d701aa 0xd5c093822d046e))) (q (q (w 0x35645b81251022 0x2c5419a854b1c4d 0x15a431681611c7e 0x221c145862b0412) (w 0x25f40f141278a3e 0x147c09383d70656 0x22dc09288871162 0x49e06a88350d2e)) (q (w 0x58423981f90875 0xa44104862a83c7 0x15c42e88a7086af 0xd9455d864b0b3e) (w 0x3d0c3f385150156 0x1a244438e3f1c9a 0xb5c0ca88ad113e 0x179c41a86750656)))) (q (q (q (w 0x7e403443758bde 0x166c1fa843d086e 0x2ac365864b0ae2 0x78c2b6856906ba) (w 0x227c34485e706ea 0x6540c78969115a 0xaec33a832b05ae 0x1a641a869706ae)) (q (w 0x1dfc055c4050879 0x18c43af81f90a46 0xd5c03484c30c5a 0xf5c19582d7032a) (w 0x29b433a81251162 0x212a034c8350576 0xc3c3af83c30efe 0x22c44ae87cb16c6))) (q (q (w 0x227c34488871022 0xd5c145862d0c56 0xaec34b8a6d0cea 0x22dc456812700d2) (w 0x352a034c0d5106a 0x1a44ee85e90656 0x35441a88b7024a 0x283407b8a8c80d3)) (q (w 0x22bc4b481c70186 0x1c841ed832b1e92 0x1a5c4088069116a 0x35441a88b7024a) (w 0x16c44e6828680d3 0x227c2aa805e824f 0x17a472688ad088a 0x1f9c45a85270c62)))))) (q (q (q (q (q (w 0x91c1b082b704c2 0x1a41d888870656 0xb1c44c41e39022 0x1a1c2bb806105d2) (w 0x14dc4564287864e 0x71c09188af050e 0x80c0fd8067037e 0xa2c0c7824f116a)) (q (w 0xf6c1eb82e50e42 0x49406181e3050f 0x20d445b881100d2 0x49414341e381aa) (w 0x227a143c8351022 0x1904456872b088a 0x149c31886d90bd2 0xd8415b87e7116a))) (q (q (w 0xa1e1d882870656 0xcac15b8b151169 0x3f436884fc86eb 0x1c8414588b502c2) (w 0x19041ba83db07ae 0x227c02f85210e56 0x137407587e7008a 0x221c0f1828701c6)) (q (w 0x35445b8069024a 0x227c56088ac80bf 0x1a402f86730ce2 0x2ce424b405f916e) (w 0x3560b5844480d3 0x2754430832b1c61 0x49622280eb13ee 0x21841bb86a90259)))) (q (q (q (w 0x14a471883bb116e 0x24ca06ac0d5088a 0xa7417c87cb01ee 0xb143da88610702) (w 0xba438881b70572 0x20d406a832b05ca 0x3ac3438167024a 0xcac06a4167888a)) (q (w 0xb14634886081ab 0x49441a80d505d2 0x3ac222816702be 0xba206ac4f70d0e) (w 0x148426341258592 0x25140c88a9482cf 0xaec33a896905ae 0x166c12e804283c7))) (q (q (w 0x37743ed41b5836a 0x22d449787d284bb 0x191c0e18892850f 0xb5416c8191032a) (w 0xdd61488ece853b 0x1b521e1c8170add 0x624181440f8cde 0x107c52384d6885f)) (q (w 0x3b9a20fc54d0c16 0x20fa21ac6bd0e1e 0x20b43ed816f04ba 0x12c39a425d826e) (w 0x2c7c2948840888b 0x1fdc0758559127a 0x3322239c82b058a 0x20dc2a88d29169a))))) (q (w 0x11cc07b8b43142e 0x122c0758559031e 0x25ec3ed44739056 0x20b424185c70d66) (w 0xb143ab832b08e6 0x11ce37d866f1056 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8523427202929331085364),(2,17614035657403322253988199937570127876),(3,127008962437172),(4,1769950938648330244),(7,9445881518899636953303),(8,4990076945549834728880645088960690),(10,163),(11,2535593386345658852688934509658116),(12,74357940782199408342237236),(13,14631420108),(14,68726725320795),(22,16980287575),(23,14966030365),(24,954846144130785364),(26,33249371037408193805615120),(27,14647097636781151133702),(29,14228693133),(30,6174728271),(31,117659019157544),(35,720657310548680783),(45,13825794191),(46,69520577224711166858862737),(47,7896075746245157240887),(52,11953976603504764641356),(69,117110941753396),(70,3914977999496187675971710406951044),(72,100613837611095),(77,990878239416189061),(79,16912449588),(84,67627750432845),(85,11953940565911115202564),(86,42374213577181429352227435052864430230),(87,563006585048571945),(89,117661972627496),(90,16040190086),(91,8449626711987856973876),(93,8560329705974398378119),(94,139649050722388),(96,42207248647614553676782130088520089747),(101,69218862224589580804358277),(105,1918587496001439842308),(106,125908443381812),(108,10000425012),(110,139098758209588),(111,117107988783156),(113,10537312308),(115,10000310324),(117,14295408692),(118,86321663090740),(119,636377653311096785366848700469),(120,59380540940356),(121,117107988668468),(122,2150170652589545835751205056823317),(126,563009333223923732),(130,51682885427207),(138,14647106643980540108804),(140,9076798001593970114721),(146,1098981673104728116),(147,42540468357468524448313100551071072308),(148,19275956097154167004822740231920975878),(149,75566055071188231870718099),(150,9076829513045653504052),(151,619037123143232545580559597714),(154,531481385576570927),(156,1148557009173881015),(157,477895634070425726049824710696),(158,5167644701),(159,25389656068923176257732614),(162,8560320643241081315381),(166,531454995955195931),(167,531454995955261447),(173,9408979022450968158381),(176,6375989296),(179,5704491025),(184,6308765713),(190,37936372719621),(191,1826848),(192,1122372),(193,222108194734179),(194,9408979019154983493822),(196,8449478085502699847732),(197,68727262060621),(198,32039855016569794826747910),(207,10773132750418941878276),(208,10773348923201055662084),(209,463909248888594464),(210,95119098552372),(213,92919806599220),(214,125905424130100),(216,103365703934004),(217,125905692565556),(218,604183958513249633632395526277),(219,125905155432500),(220,774711505958502453),(221,4353679326865904705572),(222,1026915284114505781),(225,531481387455602729),(226,923326994590113926),(230,69827377856572),(232,262460819745340580137078677510),(233,138551351042172),(234,88859811120687052333850660),(241,17613609739182557192856119573049655302),(243,1436706559140151340),(245,609138438975003871658447847592),(246,1035923583082487942),(247,1035927981732978822),(260,61026586763311),(261,33551491928950896100589612),(266,963883583311110295),(273,8389378125),(275,269902968825057839341090422788),(276,5192923331761572794904767146459296),(277,9798992004),(279,42374213577182033815137242367451644038),(281,172883050658960077236609901202725342232629),(282,126457864577158),(284,572025877991931983),(285,1573027),(286,1139514613868953628),(287,102266259734690),(291,869298643609600052),(301,127005875388551),(302,1135012670488248349),(308,17614360195764928077464281604348329988),(309,4686004476106796056623),(311,77075773310486788989911072),(313,20605427521462060319483990017751351318),(314,2535563674273300546690661021499436),(316,572025880072405071),(319,9408884439713444389047),(322,105562780344361),(323,138552827576444),(324,74357129229024811320778772),(331,562985690569449504),(334,19608465959815953322696489847260086278),(340,1031430430090666036),(346,6778331141),(347,139101174472756),(352,309517956370694817696021110830),(353,292185888093213519860820262916),(354,12282388532),(355,12550823988),(356,12013690932),(359,9371810785588281720979),(360,76170222797034074375888946),(361,314474249889006449711018057769),(362,32988905898004),(366,6087947994869833023508),(367,463918594066284560),(368,753681),(369,103914923008052),(370,103365100077108),(371,1098981675118133300),(372,1098981675118002228),(373,1098976176620339252),(374,9002857882567748780084),(375,77380587377121363477299252),(378,34088551759894),(382,819740900330217526),(383,74357129229051205103542439),(385,104465886920854),(389,8228198229658285039782),(390,9408911461311678251198),(394,5172586445541567549735895783719047),(395,117109263351848),(397,35667591764654508688728102),(399,9408708775686329204896),(400,495452587550908438),(401,609133602644027140251121541158),(403,1031427678694064180),(408,15089999660526313381934),(411,563013731270221853),(415,2150158270771006118245676462899229),(418,262463237855265752723526688774),(421,68725651120157),(422,8523538461),(425,106115557187636),(426,9445881510652762874046),(427,30240126918697),(428,9002853371271070253108),(429,139100906020916),(430,418865005472260125),(431,106115557072948),(432,106115556941876),(433,77078356151937573277827124),(437,47832447131655),(438,139100905906228),(439,139100905775156),(441,9408969986661927780404),(442,6912598057),(447,2251609940124150302693580440264748),(462,5172544345605708310158240721051668),(466,1135023662652170269),(468,7785390790849267400756),(469,9076901588234025877654),(470,753729),(476,14295523380),(478,35667222843290432328351748),(481,10470162524),(482,9408807865323961368719),(484,463901001410486280),(486,69826370822199),(490,1319004),(494,9445602264933595349100),(497,67625804152854),(498,666601471106318388),(499,314472437570264761729487978532),(501,139103523487844),(502,59380406648917),(503,157908632550711027001425776087035896201237),(504,1148524020133584948),(505,38387674894821720653463558),(513,4280099535395781509125),(514,11953940565911115702276),(515,6912925751),(516,1031444175261311109),(518,116561924366468),(519,68727664902236),(525,20771662155538044358540889757403488302),(527,64878098964559),(528,1144052852273684565),(529,12027736550504854511622),(532,9076838540037728886919),(534,68726255222820),(535,69218124440399974285623348),(536,126457663250566),(537,16913375373),(538,631425893596650097140116676770),(543,4686035992508295880713),(544,15053020595190753755202),(545,2576128491365168193177187795787820),(546,15089756444153048276996),(548,4353823459645763911687),(549,860288146155643045),(551,69826371084375),(552,722987209224391705216009207848),(553,5132053815797784654234915712122974),(554,14966300757),(561,16040730765),(563,9408911456361728368806),(566,76472675419214035996016692),(569,7859069627970047344680),(571,8523538511),(573,9076838540034976546864),(574,495452590168465422),(575,262463237633904823839481896966),(576,9408839394919601070248),(577,106114147401768),(579,8388976681),(581,117110270623796),(583,73752887513523092854964276),(584,531476989006503989),(587,1459221260487196742),(593,454910295165706260),(594,2576175536713586101950408066261045),(595,86321663099012),(598,314474553006017673191443873838),(599,6174466101),(603,69826907979823),(610,968374536339898420),(615,1098984423897145396),(616,118209782145156),(617,64080337249461892902092932),(618,100615448477828),(620,51682885550102),(623,572025879400980509),(625,5172618633494152180603390147264674),(627,9408965508355027689662),(628,69826371108911),(630,95118292983860),(632,106114147147816),(638,563000536660934676),(639,118209782268051),(641,15436791927),(642,121508518387858),(643,1107989974219931700),(644,122608030015634),(645,140200686117036),(647,262473514979264217364967243842),(652,270246217769000979),(660,1040449),(662,16980549684),(663,2515281262251981731506388558430236),(664,139103053717710),(665,4482939943200919493154118489407621),(668,604179726055337324572214214708),(671,138553297895631),(673,32040039506521932654108701),(675,64877293658134),(684,16443416628),(689,14967029965),(690,139652204838999),(698,139652339761278),(700,15436906723),(709,6308929565),(711,990898031430942772),(712,139102516387892),(715,1062977070777794724),(718,21103644531929143198848045331077283846),(721,139101174259764),(722,562996686692261908),(724,10940031028),(728,137999716352052),(729,1062977070776754213),(730,117661972529180),(731,8523849813),(732,58337054090517623159799948),(733,5071206587893929989214439466221718),(734,118207634620548),(737,77078245372369198797570159),(739,959372835784204340),(743,8523522077),(746,9076798001593164652694),(749,7181492262),(751,6752310062980900307046),(752,307041168638452088749129302044),(753,1382790495990665293686189290620779661417922566),(754,8194355953691415560143200380420102),(761,980486898419909052674674737193),(762,1157564209300668468),(764,13429788191944442740780),(767,572025875709927444),(768,9076870067981147463751),(769,463021614547717266309927780396),(770,4686036009553142407215),(778,116558702551133),(779,13503584176538181550126),(784,131407076245678),(785,139654017433791),(788,68726859538480),(791,55531511914532),(792,68726725247036),(793,753693),(794,172883715516359264338759220476671924060204),(795,68726725247027),(796,100615448461398),(811,626473226154803001119393161364),(812,124807321936022),(813,1040432129236451380),(815,77078097897519442973646900),(822,17614096554156082120668581585479909408),(831,68726255165485),(835,16443547700),(837,8560158540048412770356),(838,1098981675453677620),(839,3394583752918373408805),(849,631425893596569014752557375636),(864,35062759892945772688343046),(867,1148557006153785396),(870,122407650351096630683951170),(875,572025876515356727),(877,8523472958),(878,309516143055698322804120551453),(879,636377653827673173427274530994),(880,7637744768020833730696),(881,1148557007093506231),(882,563000534983155748),(885,2515288693821337065024921461604380),(888,68725181440053),(890,15053034108739421585474),(892,309517956960900548364993863684),(893,92367298945064),(894,454892702644117521),(895,572025880072347695),(896,427876053151957025),(898,1040437629077045423),(900,69826371108926),(901,572008834085085206),(904,117110606028852),(907,42373828166831607140664230245180039318),(909,1153061708313116862),(910,1135032458745126981),(916,1751936540138848260),(917,46734747344916),(918,1751958533056086060),(919,1787965337157812228),(920,4612235508165166768157),(921,1823994134176776196),(922,1842008532686258180),(923,547226323740569426758552666252),(925,116557896990804),(927,869289845570257029),(930,3219749),(933,6936430685860395515956),(934,3350821),(935,262474118076930293647676858374),(936,3252519),(937,4353909038487131578372),(938,572022030170775574),(939,117110606282804),(940,14352044320389790793794),(941,1783483730447679532),(942,14499618272979467206722),(943,1819512527466643500),(944,1842030525603495980),(945,963850594338021462),(946,563017031415865413),(948,139645896450142),(949,68726255427636),(950,8412706195643724701748),(952,3350845),(953,2150158270771006118245676328681501),(954,3350847),(955,55531042127892),(956,262473514794783262530454732866),(957,3252549),(959,3318085),(961,3252551),(963,116004785676310),(964,14942340130748496445506),(965,14610298737421724516418),(967,8523726903),(968,1148524020133707828),(969,69827377405981),(970,9298028311244071764017),(971,753743),(973,7933050303584452771880),(974,666601471106261044),(975,954843394345042004),(976,864771401797632064),(978,307042076661112988414421516332),(980,522476937180946437),(981,8523669591),(982,626463553899457148871869874316),(984,35738289086493),(985,1143994578694602878),(986,963850593599782998),(987,819735405523927094),(989,77380587431177754084917405),(990,76775866388575340004491462),(992,954855486757838888),(995,1153060604707446836),(1000,139100503121972),(1003,382843355748802580),(1004,69827377799260),(1006,66801047699485813583093813),(1009,77378373722796522057474193),(1015,563013732344012859),(1018,563000536661000252),(1020,4353918041838095843407),(1021,9298023796647515316264),(1022,9445602263833949544608),(1023,140198672515126),(1024,7859114711802325475380),(1025,1130524467044843668),(1026,77380661434359820211380431),(1027,8781690635959162945719),(1028,571986635831251618216702820497),(1029,68725651431484),(1031,77380661434351023514378446),(1033,16913301571),(1034,8389353559),(1035,10470162465),(1036,139648446742620),(1037,9445881510650816422063),(1038,562985691106353184),(1039,110016824827864933414264873),(1040,495452589698629654),(1041,9408965512751395602480),(1042,311994441502579288907440308268),(1044,262474118076943804446558969862),(1048,1148557006153900192),(1054,262472003194750851079660224556),(1057,139103053660317),(1058,17614339910880350967769306588158156806),(1059,9445602263832808628369),(1060,2150183033198864486649485104529412),(1061,1459235006060331078),(1062,9003042538399747907636),(1063,2393611567360346008719756267520006),(1064,11274616861),(1065,1148524020133707923),(1066,7181180969),(1067,7121199885912319000605),(1068,1098981675117879348),(1070,9335178535360133562400),(1076,7084108205846258155548),(1079,671095724884533289),(1080,77078245480477031538720816),(1086,262474118076966323544475885574),(1090,864791743903596608),(1092,8560329707622524969126),(1093,68726255132717),(1094,423386197419933718),(1095,454900949786730537),(1096,46733606690845),(1097,19275956037725488262696618093675855876),(1098,86811188830178432389065979970787501639057199601958918),(1099,68725785714720),(1100,631419243840446821342454792354),(1102,292763116058705949),(1107,4094033965),(1113,1130533264211607716),(1118,1148524020133937302),(1122,696349),(1126,1787993929561071620),(1128,990895282651799685),(1130,35738154885149),(1132,69827176611887),(1133,572025880072405054),(1134,69827377741879),(1135,68726255484964),(1136,6383316631413488566420),(1137,68176902283348),(1138,1148524020670759074),(1139,69825297276990),(1140,103363288014900),(1141,4353895510643671613462),(1142,56631157776406),(1143,8523849783),(1144,1071984270166614182),(1145,69827176489022),(1146,116558702215201),(1147,108310284771364),(1148,954863185084211284),(1149,531458844581601302),(1150,47832917008437),(1151,9445881522748330311893),(1152,98412129689655),(1153,633902378470167533839113682996),(1154,5704515613),(1155,9408979022452780179644),(1156,13540387581146570522690),(1157,1148557007965921332),(1158,100066027552801),(1159,572025880072536158),(1160,30240126828564),(1161,77078319285472674836906174),(1162,3099179117818564100100),(1163,50583239688212),(1164,135255298482193),(1165,9261089766205899587678),(1166,118210252169382),(1167,69827377815614),(1168,17047142519),(1169,81919253839900),(1170,135802303709236),(1171,869296994543542434),(1172,30240126607365),(1173,9335178535359059820653),(1174,9335178535356911190048),(1175,712721),(1176,9076667379610442629270),(1178,262470492037476332793191841836),(1179,5172623582532897679568312717508646),(1180,454892702644117542),(1181,51682885427219),(1182,1098976177224319028),(1183,1148522370866495638),(1184,563017031415865352),(1185,35737819283485),(1186,22542538678277),(1187,103365099954228),(1188,9003074083389556719780),(1189,1139514621251829812),(1190,105015844151461),(1191,571992890495279136),(1192,77380661294669605875671081),(1193,26391030702085),(1194,69827377872983),(1195,1148522920622260386),(1196,522474188402360356),(1197,77380587498685011130130452),(1198,134155786854417),(1199,116010759012502),(1200,9297839136966555172918),(1201,8412679137759190548566),(1202,69825901346878),(1203,51679261335573),(1204,32989040254996),(1205,77380661434328480908329012),(1206,32946955232168386186657838),(1207,9408663730892552978484),(1208,14429905059),(1209,292768064733552672),(1210,824241203704553566),(1211,454893802491289620),(1212,68726724976693),(1214,753727),(1215,571992890495352870),(1216,385063),(1218,414377898989232148),(1219,1031422181135917108),(1220,1613894),(1221,8523358256),(1222,9445881522749001547998),(1223,32039670540121858879045636),(1224,2150190453584585897409895756611588),(1225,77378373754321719448969268),(1226,124807187562548),(1227,522450545815232548),(1228,11990861078954968186946),(1229,69825297277007),(1230,1099004214434406417),(1231,147019596606394617515531588466715016896549),(1232,124805576818740),(1233,9335097462319832735908),(1234,531458844581601318),(1235,571992890495377446),(1236,1139514621251829917),(1237,1040416),(1238,968378385771446324),(1239,15053020596840490975298),(1240,1139516820878950452),(1241,9003074085041039228997),(1242,138546250604636),(1243,69827377856604),(1244,69825297080375),(1245,46734747541533),(1246,743157713747722260),(1247,454917442998018089),(1248,463926292661051433),(1249,1026926273861558336),(1250,1026920778988101686),(1251,1139542110049198132),(1252,1148555905367113890),(1253,563017031415767085),(1255,55531511914578),(1256,414377898519330836),(1257,74357940935341591244529842),(1259,4612100396326712680468),(1260,1026920776303419446),(1261,918828893057712269),(1262,563005482785480745),(1263,77378373745313420347080756),(1264,118207835955252),(1265,1130528863346294836),(1266,56628540219439),(1267,9408965512754617892927),(1268,9445881489758954471581),(1269,117109935079476),(1270,9335178527112722612397),(1271,68725181423645),(1272,77380586962747861326274601),(1273,6778691654),(1274,382843355278901268),(1276,1031424930988851252),(1277,68726725238869),(1278,563005484933226548),(1279,69825297104947),(1280,63777379336269),(1281,135802303840308),(1282,1107986125392363572),(1283,51682751021085),(1284,55529699614728),(1285,77380661434359820144066734),(1287,391843407506776071),(1288,59380540940373),(1289,68727664844892),(1290,454892702174330888),(1291,125906363392052),(1292,262470492369517728868474404903),(1293,4989925893891687546412296248229908),(1294,9371765736939972976680),(1295,75566940623001156706558099),(1296,7600851278224147202184),(1297,756690505009791008),(1298,1148518521434718260),(1299,463904850171043881),(1300,7600851279873414643848),(1301,37480722248663321169739820),(1302,1122374),(1303,531460493849042982),(1304,824228557710147671),(1305,68727664451629),(1306,87970997764105),(1307,15089914069593136472110),(1308,631423777755100320911433457798),(1309,7084252354570109820981),(1310,76775866442592142153121844),(1311,7248125993),(1312,1031430429486587956),(1313,131407076188334),(1314,7121226928957875716148),(1316,71637267518359673010102420),(1317,1031427681043161140),(1318,5839003703),(1320,69827176489054),(1321,85771571413084),(1322,66497856833787026402869393),(1323,37480759142159166512660546),(1324,77380661164101506740518964),(1325,631425893006340742994898092084),(1326,869298643609600157),(1327,9003042556540749717573),(1328,89620130594868),(1329,13355491413),(1330,8523538487),(1331,1139536062601035828),(1332,783716505988866100),(1333,139099228053556),(1334,562979093835259945),(1335,314470321470415540720478142508),(1337,633901773084911518938060529812),(1338,68725181661204),(1339,69827377684535),(1340,77378373722804218773110941),(1341,139104798089268),(1342,73751042600378757529706548),(1343,864759856120029237),(1344,846732261457567796),(1345,68726255288356),(1346,9445881489759759859872),(1347,77380661294731186580938902),(1348,4563738641),(1349,8389435477),(1351,81919790981197),(1352,170160459416571331915639823947248097624068),(1353,69827377725500),(1354,262463237929061735117369688068),(1355,46733271146501),(1356,633902378470275654318923940002),(1357,4990022472863264745535177384280102),(1358,74357719596934541949083656),(1359,69827377741886),(1360,69827377684542),(1361,1148524020133937318),(1362,134702926586022),(1363,1139544858089988148),(1365,609136020754357694537386868870),(1366,16913170549),(1367,125355601207437),(1368,1035944471051493460),(1369,56630687973398),(1370,9076843046387410083975),(1371,69827377815646),(1372,9408708772934126846004),(1373,166077403523367881697326399971855178416178),(1374,1024029),(1377,77380661420849018577494191),(1378,869299194305044625),(1379,463924641380319239),(1380,2751758353),(1381,1026884493895966761),(1383,1144019871287713966),(1385,1108016912255041711),(1388,69822218338743175975985174),(1390,117659959222405),(1391,113262516625542),(1392,77078356084376432981581986),(1393,55531914567716),(1395,4353895502397200211990),(1397,56631627399206),(1398,571992890830938141),(1399,626471412470813050467670409310),(1401,1134986279256465449),(1402,954842291477291049),(1403,6494006103054195196039),(1404,1026899886588960809),(1405,8389378139),(1406,1139516821281816738),(1407,631425893818038048723517841570),(1408,35062575393970490674806804),(1411,9297978754048064987190),(1412,9298194926832661831741),(1413,77380661402821421431185430),(1415,56631157776466),(1416,69825297047574),(1418,68727664713788),(1419,77078097640790622163222690),(1420,69824827285557),(1421,4279937389316521959444),(1422,761196308023378055),(1423,9408663734191759048854),(1424,531458295094239270),(1425,8389435440),(1427,15302557813),(1428,19275854704914700384683229046326542372),(1430,140200551833772),(1433,1144039658134085701),(1434,139650191073343),(1436,7248404551),(1438,7449731140),(1439,2576128491667288936085707345477676),(1442,572024230804840516),(1444,4686004471159463534630),(1445,454896551270432809),(1447,532369531816794499237045960839),(1448,7047444454062500708488),(1454,9076766473646993752159),(1455,1468229559387799620),(1456,9445881522749001294014),(1457,869296994543485073),(1458,8523579424),(1459,7181475925),(1460,69826907979835),(1461,69825297104943),(1462,69826907955262),(1463,7382802509),(1464,6174760992),(1465,6107168797),(1466,35738154770464),(1468,604181237950323951777996267590),(1469,14905536726140107472942),(1471,6107602976),(1472,63777782014020),(1473,69825095532573),(1474,9445881522747390746814),(1475,30240126844950),(1476,130307430523052),(1478,75319768064036),(1479,2535603292888213969855054428454958),(1480,307041168527758110209454997532),(1481,5704884256),(1482,2150098843603716459575852614696964),(1483,463924642386993193),(1484,8523579471),(1485,77380661434362020106969276),(1486,981897982156210240),(1487,77078356151936474907336882),(1490,563013731471810620),(1491,9408979023552426025150),(1492,1753173),(1494,6308749335),(1495,8523792443),(1496,107),(1497,954863736451006548),(1500,59380406452260),(1501,544759510679549847462585974924),(1502,105016045478050),(1503,8389304352),(1504,138546250604604),(1505,69827377799228),(1507,9298028311244071895200),(1509,1630345),(1510,647200),(1512,572022030170824763),(1513,15302434957),(1514,4501284810151336230941),(1517,563013731270230075),(1518,9408965508355497582782),(1521,9408979022453853921468),(1522,4280131069388460826629),(1524,74356059173768746019111074),(1528,117661972824128),(1529,563013731270139949),(1531,563013731270271035),(1532,531481387455406087),(1533,531481387656945711),(1534,77078245480472634096861318),(1535,531481387455995983),(1538,860252403705200678),(1541,522473088353935396),(1543,531458295094239254),(1544,69825297129531),(1545,9408979022450967986333),(1547,9408979018054733668509),(1548,139103657705574),(1549,68723839295520),(1550,16039550993),(1551,54432000286740),(1552,8389304385),(1553,37480759142151468588843052),(1554,8523849790),(1556,69827377619015),(1558,9408695262138332397718),(1559,139652204585044),(1560,9408947493956987895931),(1561,1139528366354497600),(1562,572022031244574779),(1564,14905446628855839596585),(1565,138552828133500),(1566,522468140417458244),(1567,74357719596934553157623974),(1570,32989040255012),(1571,139654889177183),(1574,14942434715137905098818),(1575,14610393321811133169730),(1577,1472713363241877508),(1578,60477502103585),(1581,9076798001593969721415),(1583,1135007167897313334),(1585,68726255427652),(1586,1134987380178100348),(1587,1135025313731870844),(1593,76473782561661418051313829),(1595,1144032512986611838),(1596,66498484090639526938181777),(1600,5302157344),(1601,522473088689479748),(1602,68726255534157),(1603,531481387455864864),(1604,463906499438460975),(1606,9334903781686459678748),(1609,722992045518114597826852093956),(1610,6778675277),(1614,119859250946199),(1617,9335047910077265846336),(1620,1148538315932745878),(1621,55531042029576),(1624,8523849757),(1626,9408979023553499766974),(1628,64878099054671),(1630,8523669569),(1631,5839167543),(1632,1148522920622260288),(1633,69824692879389),(1635,6912925764),(1636,51682885648406),(1638,76473782561666368001245357),(1642,1040413),(1646,756691059061342248),(1647,712736),(1648,712769),(1649,720662262109577349),(1651,1148557007496159389),(1652,1022438075987951764),(1657,55531511914516),(1658,522469789684899860),(1659,531454995149799443),(1661,34088551882774),(1662,631424986976139899957829845014),(1665,770065),(1667,8389320733),(1668,67),(1669,35737819324438),(1670,83017490423861),(1673,35667591764654508822978615),(1674,4362526737),(1675,9076870068535266394247),(1678,382841706145816605),(1679,9408884439714182652111),(1681,9335151509363249119420),(1682,13429788191944442880044),(1683,77075773310498890396647488),(1685,572025877991792695),(1687,4362584112),(1688,4362526768),(1690,562982942461566996),(1694,8388845585),(1697,571992890830938160),(1698,7382507537),(1699,138554371571901),(1700,7382507561),(1703,35737685008413),(1704,35738289143837),(1705,8818336396986193051784),(1706,4362584124),(1707,12818325564),(1708,9076622340864584368191),(1709,4362584081),(1710,770113),(1711,1107986124788383891),(1712,1736791),(1713,76473782561661409796005921),(1715,752166015869927494),(1716,1148524020133838998),(1720,563013729055580196),(1721,9335178535360133562461),(1724,116560447070262),(1727,4362567721),(1730,14362787959),(1732,139654017433777),(1733,712789),(1734,1040435979809603750),(1735,1134992877668769808),(1739,15089819494550180372486),(1741,37386147127333),(1743,117661972742198),(1744,122610379309262),(1746,68725181546556),(1748,423386197889835030),(1749,252559716987521837668862312452),(1751,382836208453361669),(1755,563000534513369133),(1756,16040902799),(1757,34088551882790),(1758,69824827367446),(1760,1319006),(1763,1062977070777532485),(1764,770077),(1765,1139548161053302801),(1766,6174547997),(1769,572024229798092855),(1770,73753035317191154599231637),(1772,139102583783488),(1773,1144000075648450622),(1775,73753182904656193365115084),(1776,17047404639),(1778,531481387455528967),(1779,8389378133),(1780,1044962119425319062),(1782,8412679160296561352741),(1785,2150158272886700134584118252052486),(1789,5839118404),(1791,454892702778335252),(1792,17047535735),(1794,118211661512887),(1795,6715317451105015078933),(1797,8523710543),(1798,8560329705974398263431),(1799,1918587497101152796676),(1802,77078245444448234050519202),(1803,32039855016569794759639046),(1804,68725785665601),(1806,74357129229051205103435926),(1807,1108003718115508390),(1808,1148557008100139191),(1809,77078356079876674463203382),(1811,37782953658532082238308398),(1813,238715522013962260),(1814,9445881521098123124919),(1815,1040476),(1816,4362567735),(1817,8389238816),(1819,292188910518474554870438731817),(1820,126457663250599),(1823,4612240021110173220910),(1824,495452588557656105),(1825,454892702644117512),(1827,563013731203326020),(1829,522473088689479712),(1830,309520072691855418098375311389),(1831,572022031244599355),(1832,7248289833),(1833,720662262109503621),(1834,2576128490155799620174094440710188),(1835,32644797564239924219559980),(1837,13503584174888914108457),(1838,77378373754328316653076637),(1839,35738289143849),(1840,463922444504588329),(1846,901165),(1848,4501284810151336255514),(1849,2150158270771006118245676664365100),(1850,2150158270771006118245676865724465),(1853,8389509197),(1854,6375989316),(1857,8523358249),(1858,14905446628856175190060),(1859,51682885427238),(1860,5704785949),(1862,8486204891529061244949),(1863,2150158270771006118244576951386156),(1864,981897982156128310),(1867,69826236653615),(1869,2150158270771006118245676999884844),(1872,563009333223759925),(1875,14905446628856040955950),(1882,1958065),(1883,4280108551390592573478),(1884,562985691710447648),(1887,6241755206),(1892,544759510679549847462585999500),(1893,869299743725289634),(1894,1144000075715551317),(1896,35737819275296),(1900,792729753027379335),(1903,9408915964910768808070),(1904,3221594149),(1906,76775866388575340004229286),(1913,9076843046385531273315),(1915,7121298999746992775313),(1921,1324114368224616454),(1923,563000536661114948),(1924,1958125),(1926,30830043550556200395390980),(1927,1004424227167240348),(1931,74356280534697629862477956),(1934,9445602257236074447005),(1935,1315888263552679600365969981277125010969133079),(1938,2400521),(1939,7248289809),(1940,69825901346881),(1941,307041168638452088749129244700),(1942,9371648620261259255829),(1943,633901773675207332047424340128),(1944,56825601668094157741260933),(1945,9408979014204631015586),(1947,9408979022452780179613),(1949,4697956369),(1951,1076464776828543126),(1952,19275956037725488262696616445012508678),(1953,68727664771132),(1954,131407076245671),(1956,9408979015304142626978),(1959,9335151509363181977757),(1960,2150098845719558045365482201071620),(1961,9445872513899338244253),(1964,707147614802550920),(1965,4697956359),(1966,14905446628856108064800),(1967,9408884439714383716527),(1969,69827377872990),(1970,1040401),(1971,572008833883758630),(1973,8412417914134711410709),(1974,1783520567308533806),(1975,1842030526073356337),(1978,77078356151939224357576866),(1980,522449995925061652),(1983,727939572700690847966047551493),(1984,572022029969711126),(1986,368677),(1992,522450546083667988),(1998,3099179116718851145732),(2001,4686004449718382747689),(2002,4990044759106894469259077324824638),(2005,8523265057398753345686),(2008,454896551404675113),(2010,116011228913830),(2011,77380587498711402630520873),(2013,105565935550637),(2017,522473088689184773),(2023,139648446742561),(2024,105563585773601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bec41688ef0905 0x11ce2398a4d08e6 0x20ac3df87230fc5 0x5d437b88ef1a06) (w 0x1544670882d0906 0xb437d87f70fb6 0x128442b825c8943 0xc5c37d802d08e6)) (q (w 0xc5e304862684bb 0xadc1b489bb0fb5 0x190418b85e70de6 0x9744198a510d62) (w 0xc5c794882c862f 0xc5e55b883f0d06 0xc5c241816b1059 0x14ac39843178ada))) (q (q (w 0x12861c38b6a88e7 0x3b604080ed0295 0x130e12e8de71065 0x114c358860f1575) (w 0x90c4cb44538de6 0x82449a82450487 0x179c313862d0c1e 0x1f6c289836908a6)) (q (w 0x26e450089bb0ad2 0x19cc417883b0906 0xaec34b825d1066 0x1d3c0538b1a88a7) (w 0x30441c1804d112a 0xaec385897f0942 0xfbc14d8ee0898f 0x15b46b18969132e)))) (q (q (q (w 0x20ec26388410d7a 0x20cc339857b105e 0x130c41f868304ba 0x9243eb43ef862e) (w 0x12cc25a84431222 0x114c24c85690a3a 0x20ec1f7882d0906 0x974419857b105e)) (q (w 0x130c41f8683062e 0x163421487bc87df 0x6cc379842b047e 0x29ac2fa8327058e) (w 0x14843ed80e3099e 0x15b40af85691e5e 0x15dc3fb8f75056e 0x97441980b30d56))) (q (q (w 0x20fc34183171072 0x357441644298986 0xfbe1f784290887 0x3eac48d83671999) (w 0x43c22184830d22 0x20fc34183ef1056 0x9743fb80b30986 0x369218bc3171072)) (q (w 0x189c1db85e71366 0x514343862b0ade 0x20cc41f851f0aee 0x1a1dbc60704ba) (w 0x371c25d43ef828a 0x20cc1f7883e8853 0x21021f7c82d04ba 0x19cc4db86d51862))))) (q (q (q (q (w 0x164a221c25d1066 0x1a1c22185e71312 0xfbc0f5827d028a 0xedc2df85c10822) (w 0x15dc18b8545105a 0x20cc41f851f0d56 0x51618b84f104ba 0x295c2f384571bbd)) (q (w 0x120c2a485530c4e 0x97418b857b105e 0xc5a1dbc6830d92 0x3bc4a543ef8aae) (w 0x2a6431385e71a46 0xedc1f788410c36 0xc5c2a287f70c0e 0x51434186ab0aee))) (q (q (w 0x17f40778d22876f 0x9f40f5823f000e 0x120c54c8a39061a 0xc5c2a287f71082) (w 0x15dc2e08d170d06 0xc5c0a283b70aae 0x308451540ef8d56 0x117c05b823f061e)) (q (w 0x15ec3fb849308ae 0x120c416825d1066 0x21c36487fa816f 0x1e8c500846f0bf2) (w 0x1cb44e984950022 0x8fc18782c70cbe 0x15ec41d859b0366 0xa4c05b85e70ce6)))) (q (q (q (w 0x1efc313862b0536 0x120c41686071a8a 0x186c30c825d1066 0x1fdc2bb86ab1082) (w 0xfd40c084d28023 0x1efc315828b0022 0x974241882d1a8a 0xec05140118c0e)) (q (w 0x440db807b0b36 0xa4c05b85e70516 0x1efc313862b0536 0x120c41686071a8a) (w 0x210430d861904ba 0x5cc51140118aee 0x35143df801102be 0x20b412e88330c0e))) (q (q (w 0x150a008c82b0906 0x57c0b987db16fe 0x974419882f1076 0x38c2c682e4816f) (w 0x20fc3ed86bd0de6 0xeec28f85210656 0x120c41688410ade 0xddc077825d1066)) (q (w 0x21042a2830d02d6 0x4418b8483105a 0x120c68a882c8023 0x189c23c866c81df) (w 0x358c50085e71da2 0x20fc33084950de6 0x10ac195833d09e6 0x45c66e8cf512d2)))))) (q (q (q (q (q (w 0x1514417883b0186 0x34743ed86730d56 0x48a08bc25d1066 0x13ca0a2c075021a) (w 0x48c5e58ce30f36 0x2dc08b81451a1a 0x34743ed86ab0a8a 0x3bc3df825d1066)) (q (w 0x120c41683170022 0x355c48940119056 0x1a1c341883f067a 0xc5c2a280110c9e) (w 0x46241882d1082 0x35545c98e75077d 0x2de2a5855502d6 0xddc52b86070619))) (q (q (w 0x15540b580b71726 0x15ec417883b0a96 0x20b400383170a8a 0x44610825d1066) (w 0x20cc4208483105a 0x2d7a008c3ef04ba 0xfdc21b40ef8f02 0x7ae4b983ba822f)) (q (w 0x120c4168c21107d 0xede12e883307de 0xfbc24183ad1059 0x3fc2d3818c8887) (w 0x20ac17c82f701f2 0x2dc1a887d10626 0x1c7c1bb83bb03d6 0x295c3ed87710c0e)))) (q (q (q (w 0x159c28e8521135e 0x1af434984430a26 0x20bc41d83b70d92 0x20e418b85450af6) (w 0x20b442086a70022 0x97441983ef0906 0x20cc01f83170aaa 0x444279401184ba)) (q (w 0x23ea01fc6af0956 0x582026c9a5009a 0x1cb43ac85690526 0x1b9450081a10e86) (w 0x2c5432086b50d6e 0x34419e86790af6 0x190c6db40b793ae 0x2de19e8b15016e))) (q (q (w 0x120c41685110759 0x314a0c6c0110dee 0x2d7c24d804b01a2 0x280408b8917087a) (w 0x38ba08bc68107ee 0x440c688410a22 0x1a0401b86c08023 0x36942c086e4831b)) (q (w 0xc4e28f833d1d42 0x1fbc74b8e0b04e9 0x19f42f486b31396 0x3be3ae80ee84eb) (w 0x1d6c3bb80370fa1 0x12844cd8a1d0096 0x393c384843d086e 0x1bdc3e0860f1cfa))))) (q (q (q (q (w 0x20dc3488275107e 0x20bc12e88330022 0x13e438143179076 0xa4c4b686b9187a) (w 0x19f472786270c56 0x324c0648734876f 0x2b8c2c18023044e 0x1e142df87450ae2)) (q (w 0x20e45af86ab0f02 0x10441db86070c12 0x20ec21e84370096 0x974419867d105e) (w 0xc5c0088837099a 0x20dc12e85d30f82 0x29aa18bc6910022 0x17b42c4818f0336))) (q (q (w 0x20ec13a883f062e 0x20cc3e0867d105e 0x9d6008883704ba 0x10da18bc0110ed9) (w 0x32421e89af088a 0x382c3bb8027062e 0xfb42c486450a22 0x19f4417883b0b06)) (q (w 0x20dc12e88330f82 0xc5e13a882d0022 0x154c6278037044d 0x20ec2bf80230276) (w 0x17ac12e8833105e 0x1e2a09dc011106e 0x161c01b863f168a 0x20bc41d813b1602)))) (q (q (q (w 0x19f45c085eb0d22 0x1f0421b843d0096 0x9744198011106e 0x18bc288876c8277) (w 0x9744198011106e 0x63c07182e4876f 0x20fc1b4813b076e 0x9d441683170bd2)) (q (w 0x34a09dc011106e 0x10dc02580270936 0x10f467989cf0c5e 0xdbc29686f30a22) (w 0x9743e081371066 0x1ca13ac011106e 0x1e2c39c8e7d02e2 0x5c606480370012))) (q (q (w 0x1f5c23a8c551901 0x2e040b88437044e 0x10dc02585eb0cfa 0xede0688402862f) (w 0x1af413a843d062e 0x20ec2f385e9107e 0x20cc3e0867d105e 0x2104008883704ba)) (q (w 0x9d609d8483105a 0x147421b804b02e1 0x20bc41d8b81087a 0xfb409d8483105a) (w 0x160c3228777004e 0x1f0433e82750b12 0x4441b825d1066 0x1efc0b98a5a82e3))))))) (q (q (q (q (q (q (w 0x5c45458f27107e 0x191428887770186 0x20b413a858307da 0x19f409d88410906) (w 0x20dc12e87c11066 0x1a3c31740118022 0x8c2118caa8277 0x1d343c08c930002)) (q (w 0x126433e84410eba 0x2ca0b8c64515c6 0x1f6a008c25d0022 0x22ea008c01110a2) (w 0x6ac17240b396ce 0x9d61c588fc84bb 0xfbe3768b890ddd 0x7c44ce864d1231))) (q (q (w 0x393c1c38b3e8807 0x182448f8ab71cf6 0x421c3c6b31396 0xcac4ca44239496) (w 0x15b45e6883c8887 0xa744c88de488a7 0x191c15e82bf032a 0xa7616c82d50c7a)) (q (w 0x10f421b80210889 0x11164e488228043 0x16d222fc4ef1859 0x317c42f446f86de) (w 0x18541d287f088f3 0x120e4bc875e874b 0x171217ec2fd10bd 0x103a261c5c11dbe)))) (q (q (q (w 0x3682263cf070c82 0x1c8435e8e2d0dc6 0x3140a781e2899f 0xaec4b481c7144e) (w 0x221c45884cf10c2 0x30641b487e70656 0x15b2062c8111e92 0x181c38d854512ce)) (q (w 0x4e20f1c7e70c4e 0x21840e485ab0c0e 0xb644b48f410c8e 0x98419588871162) (w 0x30641b487e715fa 0x19d44088f490a06 0x23fc2f381e28393 0x3140e480cf113e))) (q (q (w 0x3d2447287e70a06 0x1c84408836706d2 0x3ccc1ea83dc818b 0x2f8c2f387211022) (w 0x72634289070a22 0x37b40dd814f08fd 0x7c444388b10392 0x218415d8ce70fce)) (q (w 0x241c29886e31b0a 0x16aa0e4c0c50d0a 0x181c4308c19172a 0x150438d8e2106aa) (w 0x2f8c48384691e1e 0x37b419986831e66 0x18ec322849b032a 0x1cac71589d1130a))))) (q (q (q (q (w 0x221c45887e70a42 0x31439081f11022 0x17820f1c1c9113e 0x30640e181c71642) (w 0x12f45b086450d4a 0x1a0c48385111086 0x24441ce83eb0322 0x7c4458897712d2)) (q (w 0x31439086c90cea 0x4dc1d881c9113e 0x1a0c1f540c583c6 0x70e3908f3712b6) (w 0x1b8c31d80c510c1 0x70c2888843097a 0x72444f867503c6 0x70e0b487ca818b))) (q (q (w 0x5d4418805f10c1 0x227c06280cf0fce 0x2c8a062c6f70392 0xd8c00888b50542) (w 0x22b42ac80eb0116 0x241444f41c981aa 0x5e43f387cb0392 0x21d445b815f02ea)) (q (w 0x227c2e387e68393 0x39c1f2851f0a4e 0x21844188ab9116a 0x35445686f700be) (w 0x72645b81c910ea 0xec40e480d512c5 0x149c3b687e683c7 0x227c04580d50a22)))) (q (q (q (w 0x78c1d881c90b6e 0xec466a81c883c7 0x63c1ca83e686ab 0x1f9c3e88a6b10c2) (w 0x7243488d0906aa 0x35445686710762 0x1bdc6f081e3116a 0xd8a0f1c3b10392)) (q (w 0x87c00843558a5a 0xd9e599843c843f 0xe7629682b705d1 0xadc485846917c5) (w 0x199c17443dd8a5a 0xd2c3af43e78ca2 0x31e0638733066e 0x1fca19bc1ad0021))) (q (q (w 0x2a4c1a5c7d51a7a 0x1ec19583610c2a 0x33454843eb91d2 0xcac12385a504c2) (w 0x1a1c52082e90fe6 0x147c3b58bf31182 0x233c41380a50592 0x19bc68487b31156)) (q (w 0x47c03388ef08d3 0x17521f5c4f507d6 0x15a452085450cba 0x147c69e83670fe6) (w 0x15c47788ab0faa 0x13d408d83eb00ea 0x12ac5ae436780ce 0x8ac2b484110212)))))) (q (q (q (q (q (w 0x1d403d83eb8876 0x133e1e186a700ce 0x1b2426784f50749 0x14fc0098aaa899f) (w 0x16e405f81bf0b82 0x23840ff85d30eda 0x13d408d81b304ae 0x142c387870d031e)) (q (w 0x27a41f383d705ca 0x133c2d480e306c2 0x1b241b386a70242 0x78c145801100ce) (w 0x66427e88a0817f 0x1adc1258b9512a6 0x2f0430a86d90c62 0xbac19583610d0e))) (q (q (w 0x36416484f505ca 0x19bc3648d09014a 0x1adc37c4199831e 0x2f0430a86d90c62) (w 0x23a4195836109ea 0x7fe33786c9003e 0x7040ff81990455 0x4403382030402)) (q (w 0x38c1b082e48333 0x1d430a83c283ff 0x63c0ff819909ea 0x2fc03380110406) (w 0xb2417540bf83c6 0x34f43ef419981b2 0xcc03d81ff0f86 0x21b435383ea8067)))) (q (q (q (w 0x218c193832b1526 0x11e442f80d91516 0x1b2401984f50f6e 0x3094234403380ce) (w 0x47c522818f03fa 0xddc1af88e90eae 0x3b2c1cf83a1037e 0xb1408784c5135a)) (q (w 0x19c008803312e2 0x47e4fe88628067 0x15a4492866916b9 0x34f43ef80e31482) (w 0x34f41b087de83fb 0x217c3e1811f03fa 0x15402b84c508f2 0xcc08684f500ea))) (q (q (w 0xce0f180bf0d92 0x1b0202ac35f0361 0x175c0228de70aaa 0x30c07e866f0456) (w 0x3ac30a80d901ce 0x185431940bf81c6 0x2fc075892301c6 0xddc61288aa817f)) (q (w 0x217c08789ad0742 0x25f400b40fd89ea 0x424086879f003e 0x1a5c1ea812301ee) (w 0x2e43cf4017914a 0x1db409181b7021a 0xe942c7817503fe 0x3f427a80170a22))))) (q (q (q (q (w 0x208a00bc6c90022 0x50c0a5850513c6 0xf5c01c81b70516 0x2984472836103fe) (w 0x18cc3f440fd80aa 0xfd42f38948823f 0xb9419587f50c62 0x3f408f8687036e)) (q (w 0xd2a0d8c76b0a3e 0xbe454983771326 0x261c17282b90656 0x298428f811f036e) (w 0x1b2439186970ed6 0x7fc4ef8f30823f 0x1b24391811f06c2 0x424086822b0362))) (q (q (w 0x5c09180f709d6 0x47e00b851f07aa 0x59454580fd0fbd 0x1204084810d0f6e) (w 0x15a40af85450246 0x5c353851f0ade 0x16dc43640fd823e 0x5e42db834a8363)) (q (w 0x6c4087812302ea 0x2fc00b811f01fa 0x1ee200bc1e30066 0xfec3a58a890a42) (w 0x23042e787e88067 0x27c15b80110066 0x2abc39b4033802e 0x5d406e8a6b0eda)))) (q (q (q (w 0xadc533803301c6 0x222019c017013e 0x1444379814b0bf6 0x15c27985450ad2) (w 0x6cc115810d0246 0xbbc2fa8669036e 0x3745538a6b14f6 0xadc29680e302ea)) (q (w 0x24643dc40bf8b46 0x13cc2a285690a42 0x8ac086812300ae 0x249433482c9036e) (w 0x2fc15b839d05ca 0x148420187b880af 0x2fc00885450ad2 0x78c00b809f0066))) (q (q (w 0x47e56487b881fb 0x1b040b68b990fa9 0x2ec408f85210ade 0x13ca0d8c673031e) (w 0x19a42e8842b01fa 0x265450182e71baa 0x8ac022810d0362 0x4406180e701b2)) (q (w 0x2fc25882b70a5a 0x78c00b809f0066 0x57c482811e81fb 0x3f41728057031e) (w 0xcc05f82b70022 0xce0f18017013e 0x15bc2b485571f9d 0x364164839c80af)))))))) (q (q (q (q (q (q (q (w 0x3f60db8946817f 0x239c3aa860f0251 0x1fcc2ab878f072a 0x144c29082fd0fda) (w 0x19cc258892100ae 0x8ac0a280c3008a 0x27c05f82b701fa 0xcc0bc81e3002e)) (q (w 0x4a40c489ac8253 0x78c07e822b021a 0x27c2d180bf056e 0x2d3c24740fd802e) (w 0xb143468859155e 0xebc047808c8253 0x1d60bc800b00ea 0xe4046cb51047d))) (q (q (w 0x8ac4748055128e 0x2d8c1eb812900ea 0x14b40f180fd14ce 0xcc0bc80bf056e) (w 0x1d600b809f0b46 0x15401c808d07ad 0xb1c1158b6311d2 0x38c5538a6b028a)) (q (w 0x78c019817900ea 0x2fc2d182b70a5a 0x1db2019c017013e 0x1e7c19380390e6e) (w 0x2e3203ac17501c6 0x4340a2812315ea 0x29ac163818f00ea 0x16440718175154e)))) (q (q (q (w 0x2fc15b852d0022 0x23666a87e480eb 0x1d427a88ab09ea 0x78c00b809f0066) (w 0xd5408e82288067 0xf746098f0f15fe 0xcc390890b0d7a 0x14b415b85a309ea)) (q (w 0x5e0f18017013e 0xca409180b90b79 0x249c10782c70d8a 0x9740d288e507ae) (w 0x38c1b0817503fe 0x354c38f4033802a 0x16c4272824707a2 0x6ac03e825d11ca))) (q (q (w 0x424086822b00aa 0x15600a8a590d4e 0x13cc30d861f0861 0x294a03ac6a70e3e) (w 0x1434099408f8a8a 0x91c1e3808f00ea 0x2784255801506a6 0x23941eb40758456)) (q (w 0x1d417281a5041e 0x48c03c807d00fe 0x27c019861500aa 0x22c00a8a590d8e) (w 0x197c2dd857880ab 0x1d636282c70d4e 0x13847068db900c9 0x1a9c38f80750cca))))) (q (q (q (q (w 0x157c09840658d8a 0x814108806480eb 0x1882032c2c705ce 0x194c27984270856) (w 0xca403a871f00ca 0xa9c15482c70d8a 0x5435383d7124e 0x1a1c334884c80cb)) (q (w 0x78403185cd09e6 0xf2c0d2868b042e 0x18e353850b0e1e 0x91c17183d11db1) (w 0x43403c806300ca 0x15407380d90456 0xf54019801514b2 0x1b1c04f80330c2a))) (q (q (w 0xce00b81e30116 0x202c46089cf1155 0x277c2c740559526 0xe94071836102ea) (w 0x11b2031c5110e46 0x43458e406581c6 0x2fc15b825d0456 0x23604688aa80eb)) (q (w 0x1fac3bb80030fd1 0x155c1ca896511ce 0xadc04685210fe6 0x8ac086853905fa) (w 0x19403a80c301ce 0x2fc2968511002a 0x1fca001c08b00c6 0x22c04685211356)))) (q (q (q (w 0xe001817502be 0x38c02b406387aa 0x22ac558862a80af 0x18c02b8074811b) (w 0x16dc46040578006 0x3b92031c08d13fa 0x7fc1f382050422 0x1aac2b7881701c6)) (q (w 0xd4c15382b30006 0xaa40318015124e 0xc00a828b124e 0x18e0458057013e) (w 0x5d40bc8b650695 0x15419583e102be 0xf541f040558116 0x17c47e7845280eb))) (q (q (w 0x1b6431886b70bde 0x98433789b51526 0x7fc03a832b048e 0x34240318055035a) (w 0x27c3918003002a 0x78c00b803300ae 0xf6c163894c8007 0x5d40ff8a4107c2)) (q (w 0xce06c8124802f 0x51202ac10f1409 0xea4279405781c6 0x4c11d82c51e2e) (w 0x31a031c10d0016 0x198c17440758cf2 0xe941f2408b8c9e 0xa046cd8b1142)))))) (q (q (q (q (q (w 0x2e63ab808f9ac2 0x239411f8ac307b1 0x31e68387e8817f 0x3f628888f70995) (w 0x3f446f411d87ca 0x63c0d980c7011a 0x205c2b640fd8d92 0x142c11f8ac5024b)) (q (w 0xc32a866901fa 0xb940c380b9058e 0x142c38f85450253 0x22c492800301fa) (w 0x2e4334865505ca 0x23845b189da8263 0x158c28483d70286 0x6263fe81870e1e))) (q (q (w 0x1c7c28582570b71 0xc26681750312 0xb1c172808b124a 0x32d20c4c0b90592) (w 0x4c20d6c3631e66 0x19540d6809f0312 0x249417281870172 0x62617087c28263)) (q (w 0x27c0ba85510251 0x2fc13d872107ae 0x61c0458925047e 0x2e4163800305ca) (w 0x5d407e40bf8262 0x93c1aa83d7013e 0xb9400180bf0366 0x2fe05c86690caa)))) (q (q (q (w 0x3c741aa80fd013d 0xe8c4a6870d0366 0xb1c09880bf0a16 0xc05c86550cd2) (w 0x1f9205cc2e5030e 0x2f4001802d069a 0xb94001809f1b16 0x47406340bf8172)) (q (w 0x2342ac87570cd2 0x2fc36482e5031e 0x153c092408d8006 0x1ff46c58179017a) (w 0x23434382e9058e 0xc05f86c90e46 0x222046c0b905ca 0xe4557846b108e))) (q (q (w 0x277c118858f0286 0x5d417280170ffa 0x5c05c8722802f 0x23e405e4017811a) (w 0x5c6c589b10b22 0x2e41728003011a 0xe66c58002802f 0x363a044c3b91019)) (q (w 0xd842a8856b125e 0xf7c0af8179056e 0xe41af808911ca 0x3932046c003002e) (w 0x2e62938631007a 0xc3378d09023e 0xadc04f83610656 0x5c044824704c2))))) (q (q (q (q (w 0xf3c093818f0022 0x2341a9892716c6 0xd7c01c808911ca 0x34f404f4039802e) (w 0x2a4c3ea408d856e 0x27c1958527011a 0x12b40e6408d856e 0x2a84487838d15f6)) (q (w 0x2343f987df0a9e 0xc2668d091b0a 0xadc04f83610656 0xe400a824704c2) (w 0xd846ed408d802e 0x264c1bb82b7013e 0x133400a8de102f2 0xe400b808d0006))) (q (q (w 0xe2c3208b8e8073 0x36a402384db0a8e 0x2e43ef85510206 0xd84195866f1a12) (w 0x36141e982b7013e 0x91c1308003099a 0xe600b8039002a 0x91c130866f0171)) (q (w 0xcac68480890fca 0xd8415b809f0006 0x11e0018d8b002e 0x1aa407b8ad319f9) (w 0x1b6405e86b10f22 0x19bc1628a931016 0x107c20c87788113 0x148c28a87eb085a)))) (q (q (q (w 0x34245e080890a4e 0x3b2c25883610656 0x1a54245818f06be 0xadc04f866f0006) (w 0x11c1dc82470e0a 0xe01c82c5002e 0xe00180eb011d 0x96a00bc0790021)) (q (w 0x12140494039858a 0x8b4158873f0146 0x1fc2023c07b02f2 0x149c3184079819e) (w 0x340c3dc407b8692 0x23610d80108113 0x12047cd030f9d 0xcd424f819506ae))) (q (q (w 0x250436684388173 0x3e743af806f0052 0xcd405c89110376 0x190424f849d027e) (w 0x29b450786751a12 0x30d205cc2bb0d2e 0x4ec44740bf8622 0x27c41fd84a3096a)) (q (w 0x3f6087896e818f 0x2e6a08ec0271229 0x1514438411f8d7a 0xed435e85e70ada) (w 0x2cd41bb86a70766 0x21840168d9e824b 0xcac35e885c824f 0x157c2b0801a8253))))))) (q (q (q (q (q (q (w 0xe0409281268263 0x4ee5e68934824b 0x4a209fc16b0672 0x144c09f852d024a) (w 0xe14684856f0a3a 0xe040b5886706f6 0xa6c09d4125966a 0x342428e85130782)) (q (w 0x494433837b070a 0x4a61c0816b10be 0x443e1817300c9 0x348c2f38e511e4e) (w 0xc296836f10b6 0x365c2f2845080cb 0x26bc3c489350e9a 0x10f421b804b1672))) (q (q (w 0x189c13385130a3a 0x114209dc62d0536 0x14744d789350e9a 0x111c3d641878a26) (w 0x14f429a8e90835b 0x6de294885a8363 0x35620e6cba5112d 0x89c50841e38d5e)) (q (w 0x16602c8ade83fb 0x21a20ffcd8b11c5 0x1a747d142038006 0x83e32e82fe840b) (w 0x338a108c5dd14fd 0x1a9c007421b82e6 0x89e00183a8801f 0x2012114c67b1ae1)))) (q (q (q (w 0x19e4723423b8d4a 0x9762968aa68497 0x2bfa13dc1770fc5 0x1a6c30242a98d7a) (w 0xb8e1628be8856f 0x2092177c69b0dfd 0x1a5c02642ff8bb2 0x2e0058046809b)) (q (w 0x3d2023c33d14f9 0x1a8447540f587d2 0xca60408532864f 0xdfa1a5c681076d) (w 0x1a7c20f434d8bb2 0xd5635284c286a7 0x2b20c5c6790315 0xb3c06040ad8d4a))) (q (q (w 0x160ca80048183 0x2a52135c69904d5 0x18ec19142cf9a12 0xbc43ff8b1e8647) (w 0x421b1c2c506c3 0xabc00842ad855a 0x69e0d38010855f 0x420d2c1a50021)) (q (w 0xacc00842a7854e 0xd9e2e580108567 0x4203fc07f0021 0x1dc008407d80fa) (w 0x6ae0d5801080ef 0x42106c20d0021 0x76400841d783ae 0x76e0ed801083b3))))) (q (q (q (q (w 0x420f0c1e10021 0x6a400841df83be 0x6be0d780108353 0x42109c2130021) (w 0x7740084207840e 0x86610c801083bb 0x4210bc2170021 0x7c40f64011843a)) (q (w 0x6e60f881b883db 0x174210ec1f10ba5 0x4c5dd41f183e2 0xdfe34c83868027) (w 0x2e1c0aa815d0ad9 0x2dc21c3c1c7144e 0x9640dc439d8a2a 0x17120dcc5990b26))) (q (q (w 0x1aa405e43a983be 0xede1628756875f 0x166a1d4c6ad0751 0x352443f43b98d12) (w 0x1f427f822a8787 0xf3e3578e1e878f 0x2b21e9c1dd0455 0x38146b488bd0cc6)) (q (w 0xf7646c8934815b 0xf7e35985230aa6 0x9de0eb82770605 0x5c1068d5f0455) (w 0x77c551420d80fa 0x2a4c28d8e2687cb 0x42c11543e989be 0x107e67483b887d7)))) (q (q (q (w 0x10e6000843f1efd 0xc241bb86671f49 0x77c56c80f70606 0x1574348843f8d5a) (w 0x1ccc037820088a3 0x404753833910fa 0x128414f8e5f01f6 0x3ee2ae83891b7a)) (q (w 0x1d6c3a884391199 0x21fc35982b71466 0x2da43b480fb1bb2 0x1a4426686f70aba) (w 0x40378f7e81f7 0x3db2000c751119a 0x3e0407b8fab0c22 0x1da400085f3089e))) (q (q (w 0x5437b855d16d2 0xbc422880fb05e2 0x3ee34884771a12 0x15743488bad1f01) (w 0x40411187888203 0xadc3598a330ebe 0x1da4093886b1542 0x3ec2ae8b1916d2)) (q (w 0x3424266869108ee 0xd241f440fb8dee 0x1c8c13d808e8203 0x5437b81010fd6) (w 0xe3c1cb84771a12 0x157454f838910f2 0x30644638a7710ca 0x23e3d580fb099a)))))) (q (q (q (q (q (w 0x862013c0270341 0x69c10b40fb835e 0x77408983028203 0xade0688daa8343) (w 0xf3a1c4c10b09a9 0x30145ee438f83be 0x39045cb86070c8e 0x122a1cbc1c70d42)) (q (w 0x7746b443e98356 0x3e47a844398216 0x39c0d582e4889f 0xf1e0ef83c688a3) (w 0x232234c5591479 0x420f7c21f03de 0x112e18183090896 0xb2c18181d7047d))) (q (q (w 0x27e2235cb1f12ae 0x1fc091446d866e 0x18a4136893888ef 0x20c00544818522) (w 0xab403e81008017 0x19a416684e30456 0x10e40ef86550cce 0xa4488410187ca)) (q (w 0xcd400240298056 0x3e42015c9111a6a 0xbfc3134485866a 0x2ff444c42ff890e) (w 0x8b411b86630cce 0x4041f2843903be 0x103a080c3a10d4a 0x214a11bc5ef1d7e)))) (q (q (q (w 0x664115440f820e 0x84e00b807d0426 0x2222247c6a9162d 0x2dd224ec1df06ce) (w 0x11e0b582c5008e 0x161224fc44b0119 0x66e33d85f70336 0xb3c0ca89451221)) (q (w 0x91c0eb82e2832b 0x42465442cf86be 0x270c48b42e38862 0x33c29089d086bf) (w 0x1c4c08c4431832e 0x46635383d907c2 0xf8645c8a271c45 0x3a1a256c3a10341))) (q (q (w 0xb8c09744b58aa2 0x1134254855f0d86 0x114401987a0825f 0x284231809885c7) (w 0x181c6dc862b0516 0x1e240ae8f5c8143 0x2f345c98b7f0ada 0x26a43f0446382d6)) (q (w 0x130e28885210de6 0x1444379832b1435 0x132e0b586750ade 0x3d72267c6bd0d4e) (w 0x15b43c4854513ce 0x5ac5c98b7f179a 0x1f0c03f80a109ab 0x1a9c42d885f1b96))))) (q (q (q (q (w 0x1c9c34186bd1762 0x137602e84f289af 0x151424a82af0fc2 0x15a425e87c502ca) (w 0x21cc26182e10ade 0x8b435e86a7099e 0x30c33a801508d6 0x11ac10681230bfa)) (q (w 0x1a9c00a84d7021e 0x125639385cd0d06 0x216c17e8dcd0fbd 0x108c502894a897b) (w 0xcdc53584bd021e 0x1a9c00a85cd092a 0xc5c21e44958e4e 0x276443180f10696))) (q (q (w 0x2ec442d885f09ae 0x1c3c0df8a9a81e3 0x19942b88659079e 0x43c34986a70cce) (w 0x17f40d48594899f 0x12ac5cf44d78d06 0x1f411544df859a 0x96410f44e1802e)) (q (w 0x30c265825384a6 0x1a9c26f84e10246 0x54087846b0d7a 0x11c40c388a08997) (w 0x38e40df8aeb0346 0x195427983cf0822 0x15b42a284cb0ca6 0x904353816b0ade)))) (q (q (q (w 0x54087846b09ae 0x6746cb81fc830f 0x2564640841d0dea 0x28440b48d0305c2) (w 0x21dc3e289c313e6 0x11ac26b818710e6 0x61e33a8015021e 0x95c370805b0131)) (q (w 0x1fc157821f0022 0x43c23581870133 0x307426a4187802a 0x12f40b987c3033b) (w 0x216c42f886501e2 0x1a9c68487270d7a 0x12540c340f19762 0x2ec46848727099e))) (q (q (w 0x1604594418781e2 0xe141bd8b5f0afa 0x1e04313862b14ae 0x1e243ae86071eba) (w 0x13e428e855509aa 0x228c0b5856f0ada 0x1af4364818710f2 0x1a9c33a8d090e4e)) (q (w 0x35ca0c3c4cd1762 0x57c0bd856f06e2 0x2720bdc5fd0d06 0x15841e2820f046a) (w 0x4bc1bb8409127e 0xcac374822b0776 0x5cc10b825f03ba 0x8c435e817b055e))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c2fe812102be 0x54087846b0352 0x130c2b7403b8076 0xec04ec01510e6) (w 0x1a0c0af822d0d7a 0x54087846b0bfa 0x6a426f859b0e4e 0x1c9c2e686830bfa)) (q (w 0x133c00a810f08d6 0x112c0d383d28077 0x87c128885c825f 0x1a9c35e84df025e) (w 0x4be00a846b04a6 0x104457584d51141 0x6fc387870d09e6 0x194c32a83cf060e))) (q (q (w 0x1a9c68486bd025e 0x54087846b09ae 0x15143298c5a825f 0x21dc2b6809d13e6) (w 0x1a9c35e812f10e6 0x1c9c26784d7045a 0x54087846b04a6 0xee090815f0076)) (q (w 0x1fac0b9819d0f9d 0x21e4451856f0a42 0x3c40c3815f0076 0x1c9c35e86a71762) (w 0x218a01dc4f71a12 0x19419b85111502 0x217c25e836f14d6 0x2760d2868c80cb)))) (q (q (q (w 0x43c50283631296 0x62078c52d0d4e 0xf4a083c10701b2 0x41c00c8a2501ce) (w 0x3c427b40e78d52 0x1c9c00a803b00ca 0x77403b82168077 0x77408984c480ef)) (q (w 0x14b41b6809c8227 0x2e141bb8f5c813b 0x2e4c5bf85450f12 0x217c0b58bcd0ada) (w 0x2ec4684803b10b6 0x2a6424483aa8243 0x1514288898d101e 0x1a9c00a856d0ade))) (q (q (w 0x2143708b9c825f 0x1f143dd807f055e 0x57c0b281690fc2 0x8b40078015025e) (w 0x2dfc09f412f8462 0xefc1968b930526 0x282c1bb8d090776 0x1b820bdc6a7045a)) (q (w 0x6c03f8173010a 0x1f946ad87bb0f92 0xefc0bd833b0516 0xddc097816b0776) (w 0x11ac11682311416 0x1a9c00a8121021e 0x13dc5d8803b001e 0x2a2c05b88628243))))) (q (q (q (q (w 0x216c42f886b08f2 0x2f343c48f5c825f 0x151427c8a8706ee 0x5ac5c9856d0ade) (w 0x39ca0bdc10f1a12 0xf040e68c1b1c66 0x22a419e816b179a 0x90433a8d0902f6)) (q (w 0x5ee00a810f08d6 0x17401f80770f41 0x1f142a282af0436 0x5940b48de70fc2) (w 0x21dc2b781a902be 0x21fc439851f1516 0x4bc087846b02f6 0x484684803b002a))) (q (q (w 0x30c23b405d9762 0xc4c05b88ac825f 0x227a05bcd8b0a3e 0x342405b817b99c2) (w 0x1745f88c3b0422 0x108c1f7405d8242 0x14b4032896b013a 0x17401d80150d7a)) (q (w 0x216c23c83ac80cb 0x94410f40b780ca 0x2784115807d08a2 0x1a1c53485cd0266) (w 0x44c0738231034a 0x5408780fd00aa 0xec00780b70d4e 0x337c44f403b80ba)))) (q (q (q (w 0x2fc405bc16b177e 0x174032809f0076 0x1767b784408077 0x2ec468484631a15) (w 0x14bc2d38ebe80cb 0x28dc37a854b0c4e 0x2f342b6856f0676 0x1a5c517816b1c62)) (q (w 0x228c15d8c891a12 0x39e3648bb100ca 0x8606484b90041 0x385c07ec0230879) (w 0x3fc07c81218e6a 0x844b4891104e6 0x2dfc5e68521135e 0xaec68486970ade))) (q (q (w 0x39b430584408267 0x9a4289851d0042 0x34240aa838b12fa 0x61e4b480c9152e) (w 0x26bc0cec60b08f9 0x54c0ab8d970ad2 0x25a40c38cfb009a 0x91445341879a12)) (q (w 0xe2c1c885e08347 0x144c09089ae8353 0x48401089f48243 0x144c0ce89af1c2e) (w 0x54c0ab80f90ad2 0x68c0d48cfb009a 0x34240998165030e 0x39c439887902a7)))))) (q (q (q (q (q (w 0x39e01d8bb10d92 0x22a40c3c33d1c61 0x1a5c248406580ca 0x21fc3788872839b) (w 0x19601d80e700ca 0x34401480fd1221 0x4419b85cc81a3 0x148425d40e7842e)) (q (w 0x3e432483511c2e 0x6fc17a82f71642 0x8ac022801701ce 0x1e2422880330ede) (w 0x2f340f5828b0656 0x38c41c08b9316fe 0x342434b816b1a62 0x27c29686731762))) (q (q (w 0x7f62d8871481fb 0x24d207ecc2101f9 0x148c5c84211990e 0x6fc59089350a4a) (w 0x13e43e4807f01ce 0xa2c14d82930546 0x38c45e6856d0ade 0x342434b816b1a62)) (q (w 0xec03280fd1762 0xcdc50888768077 0x1f843798a6b0bce 0x14b42888521047a) (w 0x1f8402b82e281cf 0x57c0b287c5047a 0x14b4073856f05c2 0x38c0fe40578d7a)))) (q (q (q (w 0xcdc3f0807f0142 0x15140af81650f8a 0x379c2b782e110ee 0x1c9c04f851f0ed6) (w 0x2fc4353887900ae 0xee032803b10e6 0xe6202bc6150add 0x2b1c03a406583ce)) (q (w 0x334321863f1912 0x39e06a88ac819b 0xda40ba82ad1509 0x1f7a07ec72113d2) (w 0x24720f3c2fd0c66 0x4e41d086210502 0x3f40f381fd8dc6 0x151411741e7802a))) (q (q (w 0x87c00587d31a06 0x24fc0d382ad0cc6 0x381411584e108d6 0xe84256840f021e) (w 0x5435381e710d6 0x1fb40a9422f8076 0xab40df8218846b 0xddc28585cd1b76)) (q (w 0x543538ba70552 0x15142c542198006 0x33c488818f0432 0x3f400183b1046a) (w 0x8d601d822f002a 0x230c3f581650265 0x541d880fd046a 0x8d6117803b0006))))) (q (q (q (q (w 0x8d44658153118d 0xec00183b1045e 0x8ac2708e52845f 0x12b42078235821e) (w 0xcd43b0424582ea 0x18fc30686d91b6e 0x1242d685af0c8e 0x11040c6841d0876)) (q (w 0x62c3cb854b0f16 0x19cc349851f1bce 0x1265d880031a12 0x12443282450fd5) (w 0xc9a024c00313de 0x73e20e80ff039e 0xa2c15682a70889 0x1bc4024425187ae))) (q (q (w 0x12601d8003045e 0x24da117c2ad0a15 0xe940df8349005e 0x91448e88a90fca) (w 0x1a9c42f81e70742 0x194c08c402f9146 0x142c12782550912 0x8644c6880f1532)) (q (w 0x15bc2a285110e32 0x3f43f281650ada 0x203435387210d7a 0x2f7208cc03b0092) (w 0x18ac4e481e78c0e 0xf5c14582ad054e 0xa4494843c8433 0x6fc27082168053)))) (q (q (q (w 0x4747ce8b87014a 0xf446228969031e 0x12143ad42458656 0x3e40e5872f1f3a) (w 0x142c67d89a50482 0x72e33a869306ee 0x86415985450e75 0x73c12281cb07ae)) (q (w 0x2294406813702ea 0xa408c88a91106 0x124451803b005e 0x1f941d286dc8433) (w 0x3972122c8a91106 0x27a40e782a70396 0x91409b81750432 0xbc08c88a90052))) (q (q (w 0x220c452880d0076 0x395a017c0491146 0x12628a85230da6 0x13dc01d802f0005) (w 0xee09283be805f 0xdec09f805d0781 0x2f343c48f5d070a 0x4665bf8d091726)) (q (w 0x4fe458812582d6 0x21cc3f2816f00ad 0xeec09483ac80af 0x72e2af801a8253) (w 0x169210cc4011905 0x14ac2398343019a 0xc045de8216819b 0x94e526889e848b))))))) (q (q (q (q (q (q (w 0x5e43f381670f95 0x3c7a9801a82cf 0x5439086bd15c2 0x3c08f801a84ab) (w 0x543908ae10d06 0x95e1598ef6801f 0x9a6349869710c9 0x1e2c19985190e5d)) (q (w 0x4f45b98273926a 0x1ea140c165179a 0x4ec1f642a38bd2 0x27641a5843d062e) (w 0x3424433885b10c6 0x2cc08c81328277 0xc06059812485c7 0x32424d80f90161))) (q (q (w 0x12c03987390012 0x10dc21e814d02d2 0xb8c18089c301a2 0xd7a004c2bb0d2e) (w 0x2c606788910a42 0x1b8412f84610925 0x22051c0850146 0x4ec1b380098de2)) (q (w 0x216a09dcd0906ce 0x4920a6c867024a 0x10ac05a42e39762 0x2d602d85c10b8a) (w 0x1f14180c07f1441 0x4cc0b281690fc2 0xc4e5d882e30de2 0x1af434181db0985)))) (q (q (q (w 0x181c43f85e70b82 0x18ac37884af0c5a 0x2d4189828b05c6 0xc4e2bb8d1f0d4a) (w 0x53218bc1170f49 0xbc00a813b0626 0x1340f588448277 0xe046988e3104c6)) (q (w 0x98e34b8a2f02d6 0x534684813b0011 0x4ee6c5813e8013 0x260048bf10012) (w 0x77c08783c7093d 0x4fe1b385770176 0x199c43b8a630e2d 0xf3c09f830312be))) (q (q (w 0x77c35282e3021e 0x117a004c02f0012 0x135c59684e30cd2 0x22247af85770d06) (w 0x127a189c1df06ce 0x22241aa8ab500c2 0x77c352857706ce 0x2409d8bf080c3)) (q (w 0x77c47883ce8013 0x381c17e84c08277 0x544ec886b01fa 0xf62193c0090ce6) (w 0x3d240c2c1851d6a 0xc9c3908f330687 0x24017801510d6 0xe840ef891c864f))))) (q (q (q (q (w 0x2401783270697 0x27141f68862864f 0x272427343518a3e 0x6221aac3d7055a) (w 0x5d428f850b0132 0xd5204cc02f06ce 0x17042df81db14ba 0x9420c4c1750d4a)) (q (w 0x2640c4861b14ba 0x5d41a8857706ce 0x1a9400a89ef0fbe 0xc9c28f8009005e) (w 0x266004802f0696 0xf5a0c4c7210685 0x18bc19583a502ea 0x94610b818f132e))) (q (q (w 0x11d42f585ed0c05 0x18ac316823f0412 0x94414582ad054e 0x10dc5c0843d00ce) (w 0x540c488bf0e3a 0x246848673005e 0x34240148f0c84a3 0x36ec0aa8132864f)) (q (w 0xd0e15d869705f6 0xd9c1d88251037e 0xc9a1a5c009005e 0x134193ccfb01f2) (w 0xd2c1a8c3771b76 0x2645d8802f0b3e 0x167c1a881888697 0x1f4c15983008313)))) (q (q (q (w 0x4cc2578169074a 0x347c5d883b1016a 0x6241a586a50aee 0x5401780090132) (w 0xd461d883428603 0x6fc128822f0021 0x1c7421e806706a2 0x545d881890602)) (q (w 0x241a58099005e 0x157c42185408313 0x1a0c1548f75023e 0x1c8411d80151e92) (w 0x6163908184823f 0x2660c486f10131 0x3ed4333815b09c5 0x77c1f2881b154a))) (q (q (w 0x17a0adc7210742 0x218437b80fd02ce 0x546c58c3b02b6 0x59e04c8009005e) (w 0xbc00a81011b3d 0xb420c4c0990012 0x32fc15d805f02ea 0x2640b381890d92)) (q (w 0x8aa004c0090dee 0xb1c0d28207062a 0x374535845107ce 0x2661b780e304ba) (w 0x54078802f097a 0x1b9c17241678012 0x15dc19b85951baa 0x186c68b41898a5a)))))) (q (q (q (q (q (w 0xb1c0d2822b047e 0x374535845107ce 0x1a941b780e304ba 0x3c40b384bd01bb) (w 0x240178015013e 0x8be3b5886282cf 0xb92128c2c5071d 0x16646ea84651a8e)) (q (w 0xd9c19b86870b2a 0x94411782d18aee 0x2a2c43b422f8d92 0x24117802e84a3) (w 0xfd4263416782ce 0x1a1c2ca85990bce 0x240a117c577066e 0x347c6ea89a30396))) (q (q (w 0x15dc1b383370312 0x3a243f441898a5a 0x22641ad8d228397 0x27cc2c484110bce) (w 0x14b400a851107f6 0x63c0d282070c5e 0x19cc00a80990396 0x59c178809f0312)) (q (w 0x11ea103c02f0012 0xb1c173430187f6 0x85c1458300858f 0x8ac4a58450862b) (w 0x66418a81e103b6 0x14b410986a5040e 0x62400a80990396 0x240b382f1013e)))) (q (q (q (w 0xfec0b84207805e 0x4a40f589351a26 0x3b441c08b7f179a 0x81c2b8821902d6) (w 0x3424266859f0396 0x62434b86730166 0x27c04c816705e2 0x81e00a802f0012)) (q (w 0x26410388c50fc1 0x540178009013e 0x67c79280728133 0x105c23a85ed1a8a) (w 0x10f401189f31672 0xcc115402387f6 0x17140f089c708a2 0x4a2039c52d0b7e))) (q (q (w 0x2b8c0b5818f0886 0x27cc20880730ae2 0x72c01780090d4a 0x2406e82f10312) (w 0x5c2039c015005e 0x273c2b48c951cfa 0x21dc4e187e10a42 0x3424266859f00e6)) (q (w 0x37417881890166 0x26400a802f0012 0x1ce0b38009013e 0x2ce414989090c2d) (w 0x348c2f3862d0c4e 0x5c204cc5110a3a 0x273c3178c950046 0xd9c117402387f6))))) (q (q (q (q (w 0x147c545887701bb 0x1cc004802f1842 0x2745968d8c80e7 0x26204ec2c503be) (w 0x27cc289852108de 0x14b445888870046 0x362c61d80e710ea 0x24017859f0dee)) (q (w 0x8c456409980e6 0x342406e8d8b0166 0x26428f859f17e2 0x8e0398009005e) (w 0x8a039c2c507c9 0x217a004c0090006 0x54189802384c6 0x21cc452802f0b3e))) (q (q (w 0x1f9204cc0091152 0x1ec415780931442 0xe9c3e484250856 0x13846e5871706ee) (w 0x199c334830308d6 0xf3c08784ff0caa 0x77c00486bd002a 0x181c3004093805e)) (q (w 0x2ce5b78ebf1c96 0x8c00480931151 0x264452802f0b3e 0x172011c00910e6) (w 0xdec27c85550a46 0x35542b6856f0782 0x220c452809382d6 0x240118873067a)))) (q (q (q (w 0x8c0bd88728047 0x1d4478140238012 0x145c3c58dbb009a 0x12bc5e68377027a) (w 0x22942cf818502ca 0x3f43f28f491106 0xbc011815b10be 0x40204cc009002a)) (q (w 0x3761d081df123a 0x19fc4bc82951269 0x2d7c20285e91646 0x14543c5877b0f06) (w 0x5a42578bcd1c66 0x99c15240e78052 0x17a4591867f0c4e 0x1e0c3b38b5f080a))) (q (q (w 0x3f63c587890ef6 0xcac091805904ad 0x63c4888c450186 0x11c4510805b042e) (w 0x1f24159807f01fa 0x12bc07385150a46 0x220c452859f02ea 0x133404c88a90762)) (q (w 0x8c06e885f0052 0x1660048015005e 0x26402c83a5095d 0xbc01180dd10be) (w 0x36aa02cc009002a 0x3a1c1c881051276 0x16e01488fd0aa2 0x37442f88830b3e)))))))) (q (q (q (q (q (w 0x227c0048015005e 0x8e011800900b2 0x255c26884ed00ad 0x3c46c683091152) (w 0x1a9400a82c503be 0x15e0118009005e 0x784059833f0a5d 0x13e401984510456)) (q (w 0x15b42b78bcd0656 0x2c9c450816b1c62 0x1a94364852d0312 0xbc0118883114a) (w 0x241d8805710be 0x38cc1a0845280b3 0x5ac7188ed11836 0x229402c809f0133))) (q (q (w 0x15c42f80231106 0x21ca02bc0090762 0x8c02b80598006 0x293402c40578012) (w 0xbc011809d10be 0x15c004889f0012 0x1cc05b8872813b 0x22a402b8023005e)) (q (w 0x94a039c009013a 0x24039885f00ae 0x26011800900b2 0x3852011c4651a8d) (w 0x15e11683a71e7e 0x24fc5ee8a43041d 0x93c26e40598606 0x10340dc85970cca)))) (q (q (q (w 0x255c2fe86f30a7a 0x5402b89a900b2 0x1ce34186a70d7a 0x49202bc05700b1) (w 0xb6204ec00910aa 0xc443d380b78042 0x25f40328d25057a 0x27043138e6d06ea)) (q (w 0x19cc37b871f0c0e 0x2ec468486bd0d92 0x270443140f186ee 0x216c646800f01fb) (w 0xaf418880b6801f 0x25f40ce8065135e 0x19cc2b6815906ea 0x3d146b440659a12))) (q (q (w 0x1dd44d740b78272 0x8844be819d0732 0x15b40328159044a 0x342437b80f10a8a) (w 0x189a032c6a71762 0x1af42f385fd0b86 0x28425c818081e3 0x8b41958e1505b2)) (q (w 0x19cc28884c31a46 0x190421441058d7a 0xaf416b831d031e 0xb6c2d989168253) (w 0x1c7c30f80588273 0x1ca02cc10f0d4e 0x2140a18505001a 0x4e4061805912ae))))) (q (q (q (q (w 0x4a419586f31086 0x4142b7856902a2 0x7c435e830f057a 0x540788683021e) (w 0x21dc48c87c502e6 0x1a9c33980091382 0x10747ad400d85c6 0x33c1998f4080b3)) (q (w 0x3424339800d0fc2 0x24171805906ea 0xa7446285e0801b 0x164006875b006e) (w 0x1b24339885b06ea 0xb8c0328bb11a12 0x31c1f0400d8012 0x2400a87210552))) (q (q (w 0x9042e18e6c80e7 0x54039885b001a 0x2417180650d7a 0x1e9c40f8436801b) (w 0x32401084b90242 0x89415e829d05ae 0x82c611406580b2 0x182c01089ae80e7)) (q (w 0x1cc0c88e6d05aa 0x17ec691832b00ca 0x15a443b85130d06 0x1f844e08ca306ea) (w 0x3c22b810f016e 0x15842af858b0036 0xb8c339800d0a8a 0x2ec40048d090d92)))) (w 0x1b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,982960058267829747064659943465),(1,1581108),(2,2150150837085366486082543937691666),(3,127008962437172),(4,17114497064),(5,106114483101829),(6,5172640916112222043138272243662901),(8,1044931881714384936),(9,544759510679549847462585925767),(10,163),(11,9195020328),(12,74357940782199408342237236),(13,14631420108),(14,68726725320795),(16,15089855533793432477717),(17,138554371514557),(19,10773348923201055662101),(20,3691421701),(21,2535563670040953260794049395326994),(22,16980287575),(23,140203169316904),(24,954846144130785364),(25,134153036259380),(26,33249371037408193805615120),(27,14647097636781151133702),(28,127005875036212),(29,76471273088309832125382688),(30,6174728271),(31,999917328065290387),(35,73751227067819494625148969),(36,37782732311107399200489516),(38,34088551882759),(42,1108003718115483700),(43,5172633488472244598832288998113430),(44,6912548871),(45,3763527640491904901160),(46,262470492037476332793661702193),(47,7896075746245157240887),(48,9408879935014238085160),(49,609133602644360450608374800436),(52,11953976603504764641356),(58,20771337597363956928541104433765859332),(59,6752301054681798467624),(60,9297861642866909421589),(61,68726724927517),(62,9195003944),(63,9731907624),(68,85771571413020),(69,138001326964788),(70,1044926384022028328),(71,8523538485),(72,100613837611095),(73,563008231967301692),(76,563008231967301687),(77,990878239416189061),(78,1148534458916806709),(79,16912449588),(80,1076486765517349000),(81,465518653890678154859618902152),(84,67627750432845),(85,11953940565911115202564),(86,631419243692949433795942473878),(87,563006585048571945),(88,1026926273861427229),(89,609136320919331345645133471776),(90,74357498236005668642996367),(92,2535563670042023307063261978239004),(93,8560329705974398378119),(94,139649050722388),(95,572022031244566587),(96,5152252032179510928849073786224787),(98,77078356016810335821799465),(99,9445872431976057053225),(101,69218862224589580804358277),(102,309517050155976977838651138077),(104,46732935602181),(105,1918587496001439842308),(106,125908443381812),(108,10000425012),(110,9408879915220948238376),(111,117107988783156),(113,10537312308),(115,2535563674575568922104063297232913),(117,14295408692),(118,66497856775238581174181940),(119,262474119257702077044296810562),(120,77078356120412927588491426),(121,117107988668468),(122,262472003489934794403223273493),(125,8560320671284064198696),(126,68915486796794187722694697),(128,77077544360071099111981096),(131,9076897068139576188980),(137,968374534258720808),(138,14647106643980540108804),(139,252567576481291542082930360373),(140,477428294107963424),(142,3099219652964123844614),(143,77078356093391329354744001),(146,58279821058101),(147,139102583701558),(149,75566055071188231870718099),(150,9076829513045653504052),(151,720658413482475541),(152,140202699579596),(153,37480611500638287230836768),(154,531481385576570927),(157,8781695141207319437352),(158,5167644701),(159,9076838541687533264936),(162,968361890748178567),(166,864791189717958709),(167,531454995955261447),(169,37480611581714625999593525),(176,6375989296),(190,37936372719621),(191,1826848),(193,222108194734179),(195,68723839262773),(197,8389304397),(198,982956431121395484359301439494),(202,2150091415056712595606936433606662),(204,134151425646644),(205,563005485335617581),(208,968378385771323432),(209,499757),(210,95118829191208),(211,95118829854760),(212,307041168638461097598255464476),(213,90718635196456),(214,76472121976357778191696012),(215,125905155432488),(216,9335047910076594757686),(217,125905692565556),(218,604183958513249633632395526277),(219,105565331120182),(220,604184865318429929678664278057),(221,4353679326865904705572),(222,1026915284114505781),(225,117657408552993),(226,923326994590113926),(228,963839595261722676),(230,52232976785461),(231,6912663559),(232,262460819745340580137078677510),(233,138551351042172),(234,88859811120687052333850660),(235,100617059360808),(236,96218475716648),(237,127005338427432),(238,100616522227752),(239,127005875298344),(241,7932924208294592167999),(243,9408965499558934593647),(245,35738289020960),(246,1035923583015108649),(247,70126183859667699789512744),(248,15638249513),(254,9408979014755863240887),(255,8322375767),(257,558481541790335004),(258,571987392802971689),(260,61026586763311),(261,33551491928950896100589612),(262,9076847523593658114088),(264,160630891546957957517485922049615034941472),(266,963883583311110295),(267,792724804889280552),(269,86321730297989),(270,15638233129),(271,1044931881580167208),(273,8389378125),(275,950360136756658228),(276,68723436593188),(277,9798992004),(281,172883050658960077236609901202725342232629),(282,64986515033279557677400104),(283,68727664648262),(284,572025877991931983),(285,9445881522747994726607),(286,1139514613868953628),(287,102266259734690),(289,4279914871318385139757),(290,472950223504239066627131375656),(291,869298643609600052),(293,68725584339012),(296,1026926276546043968),(298,77078356088887729727217821),(299,7121298999745717608488),(301,127005875388551),(302,139100167577652),(305,3911169146526236057640),(308,15436529783),(309,572013781216280623),(311,77075773310486788989911072),(313,1182062010135729149805757042325336450314321924),(314,47832715681845),(315,824256050333138984),(316,572025880072405071),(317,9445602261083559796881),(319,9408884439713444389047),(320,2150098842696948316897433746456580),(322,105562780344361),(323,138552827576444),(324,74357129229024811320778772),(331,562985690569449504),(334,2353021988444197365335708326502420),(337,68726255165469),(339,106114751782952),(340,77078356084380281809150114),(342,106114751766568),(343,97318390079528),(345,106114751537192),(346,6778331141),(347,16949381114498092921570285866442702854),(352,309517956370694817696021110830),(353,292185888093213519860820262916),(354,12282388532),(355,1098981675722113076),(356,12013690932),(359,74356059200793091890380840),(360,9298199470571845484584),(361,314474249889006449711018057769),(362,32988905898004),(366,6087947994869833023508),(367,463918594066284560),(368,753681),(369,5704785973),(370,103365100077108),(371,1098981675118133300),(372,1098981675118002228),(373,1098976176620339252),(374,9002857882567748780084),(375,69827377684527),(378,34088551759894),(382,954863187030417462),(383,311998672816734916404389986345),(384,74357461319966530086805552),(389,8228198229658285039782),(390,9408911461311678251198),(395,1382794582370561578971498343473102677636194348),(397,35667591764654508688728102),(399,9408708775686329204896),(400,495452587550908438),(401,74357129228998971589320742),(403,30829896044165303187595270),(404,547233879785268492816664821893),(408,15089999660526313381934),(411,125905154768936),(415,2150158270771006118245676462899229),(417,37480611500638287230836774),(418,262463237855265752723526688774),(422,274853519207739438184538759212),(425,6912925775),(427,30240126918697),(428,9002853371271070253108),(430,418865005472260125),(432,1148518522240204950),(435,128108608659496),(437,47832447131655),(439,139100905775156),(441,9408969986661927780404),(442,6912598057),(447,314474553190471610277892210753),(451,56628540252201),(452,12282159236),(459,631424986090592553798444965929),(462,8389353504),(466,138552693456989),(468,8560329705973257527336),(471,1112489724348448852),(475,117110606323764),(476,8707894651364685938852),(478,35667222843290432328351748),(481,1135012667536031785),(484,463901001410486280),(486,69826370822199),(487,118209782366374),(490,1319004),(494,21103969179243074112474447020456099884),(495,21104030026471885252020721290297425964),(497,67625804152854),(500,959367334869762088),(501,100615448576132),(504,1148524020133584948),(505,38387674894821720653463558),(513,15368265745),(514,11953940565911115702276),(515,6912925751),(518,116561924366468),(519,140200686051475),(525,20771662155538044358540889757403488302),(527,71335072956957909446852756),(528,1144052852273684565),(529,1031427681042202664),(534,68726255222820),(535,69218124440399974285623348),(536,454910295165706269),(537,16913375373),(538,631425893596650097140116676770),(540,1148524020133584936),(543,69822218163097842706210856),(544,15053020595190753755202),(548,4353823459645763911687),(551,17613609744134619581452547077712166916),(552,103363018915880),(553,32039338422156341312585760),(554,14966300757),(563,9408911456361728368806),(564,76775866302980553704636468),(565,9408663730892552978472),(566,1031424929914322984),(572,1135023666544484406),(573,9076838540034976546864),(575,262463237633904823839481896966),(576,563005482315669545),(577,122106119953543011462660140),(578,563013729055580180),(579,8388976681),(581,117110270623796),(583,9408681751339047633058),(587,1459221260487196742),(590,1040457421293019176),(592,69825297129519),(593,454910295165706260),(594,2576175536713586101950408066261045),(595,86321663099012),(599,6174466101),(602,5838921766),(603,69826907979823),(609,42041906573284950277145162072581644352),(617,64080337249461892902092932),(620,51682885550102),(624,9799016488),(625,5172618633494152180603390147264674),(628,69826371108911),(639,118209782268051),(641,15436791927),(643,1107989974219931700),(644,122608030015634),(645,140200686117036),(647,262473514979264217364967243842),(660,1040449),(662,16980549684),(663,2515281262251981731506388558430236),(675,64877293658134),(684,16443416628),(690,139652204838999),(698,139652339761278),(700,15436906723),(709,6308929565),(712,139102516387892),(718,21103644531929143198848045331077283846),(731,8523849813),(734,118207634620548),(749,7181492262),(751,6752310062980900307046),(752,307041168638452088749129302044),(753,1382790495990665293686189290620779661417922566),(761,980486898419909052674674737193),(767,572025875709927444),(778,116558702551133),(779,13503584176538181550126),(785,139654017433791),(791,55531511914532),(792,68726725247036),(794,172883715516359264338759220476671924060204),(795,68726725247027),(796,100615448461398),(811,626473226154803001119393161364),(812,124807321936022),(813,1040432129236451380),(835,16443547700),(838,1098981675453677620),(849,631425893596569014752557375636),(864,35062759892945772688343046),(875,572025876515356727),(877,8523472958),(879,636377653827673173427274530994),(882,563000534983155748),(885,2515288693821337065024921461604380),(888,68725181440053),(894,454892702644117521),(896,427876053151957025),(900,69826371108926),(904,117110606028852),(910,1135032458745126981),(916,1751936540138848260),(918,1751958533056086060),(919,1787965337157812228),(921,1823994134176776196),(925,116557896990804),(933,6936430685860395515956),(935,262474118076930293647676858374),(936,3252519),(937,4353909038487131578372),(939,117110606282804),(941,1783483730447679532),(943,1819512527466643500),(944,1842030525603495980),(945,963850594338021462),(946,563017031415865413),(948,139645896450142),(952,3350845),(953,2150158270771006118245676328681501),(957,3252549),(959,3318085),(961,3252551),(963,116004785676310),(964,14942340130748496445506),(965,14610298737421724516418),(967,8523726903),(969,69827377405981),(970,9298028311244071764017),(971,753743),(974,666601471106261044),(978,307042076661112988414421516332),(980,522476937180946437),(985,1143994578694602878),(986,963850593599782998),(995,1153060604707446836),(1004,69827377799260),(1006,66801047699485813583093813),(1020,4353918041838095843407),(1024,7859114711802325475380),(1025,1130524467044843668),(1027,8781690635959162945719),(1028,571986635831251618216702820497),(1029,68725651431484),(1033,16913301571),(1034,8389353559),(1036,139648446742620),(1038,562985691106353184),(1039,110016824827864933414264873),(1040,495452589698629654),(1041,9408965512751395602480),(1044,262474118076943804446558969862),(1048,1148557006153900192),(1057,139103053660317),(1060,2150183033198864486649485104529412),(1061,1459235006060331078),(1063,2393611567360346008719756267520006),(1066,7181180969),(1079,671095724884533289),(1086,262474118076966323544475885574),(1090,864791743903596608),(1093,68726255132717),(1094,423386197419933718),(1095,454900949786730537),(1097,19275956037725488262696618093675855876),(1102,292763116058705949),(1113,1130533264211607716),(1118,1148524020133937302),(1122,696349),(1128,990895282651799685),(1130,35738154885149),(1133,572025880072405054),(1134,69827377741879),(1135,68726255484964),(1142,56631157776406),(1143,8523849783),(1145,69827176489022),(1146,116558702215201),(1150,47832917008437),(1152,98412129689655),(1156,13540387581146570522690),(1158,100066027552801),(1160,30240126828564),(1163,50583239688212),(1164,135255298482193),(1165,9261089766205899587678),(1166,118210252169382),(1168,17047142519),(1173,9335178535359059820653),(1174,9335178535356911190048),(1175,712721),(1176,9076667379610442629270),(1178,262470492037476332793191841836),(1180,454892702644117542),(1181,51682885427219),(1182,1098976177224319028),(1185,35737819283485),(1186,22542538678277),(1189,1139514621251829812),(1191,571992890495279136),(1192,77380661294669605875671081),(1193,26391030702085),(1194,69827377872983),(1198,134155786854417),(1199,116010759012502),(1200,9297839136966555172918),(1202,69825901346878),(1204,32989040254996),(1206,32946955232168386186657838),(1210,824241203704553566),(1211,454893802491289620),(1212,68726724976693),(1214,753727),(1215,571992890495352870),(1216,385063),(1218,414377898989232148),(1221,8523358256),(1222,9445881522749001547998),(1223,32039670540121858879045636),(1227,522450545815232548),(1228,11990861078954968186946),(1229,69825297277007),(1231,147019596606394617515531588466715016896549),(1232,124805576818740),(1233,9335097462319832735908),(1234,531458844581601318),(1235,571992890495377446),(1236,1139514621251829917),(1237,1040416),(1239,15053020596840490975298),(1244,69825297080375),(1245,46734747541533),(1246,743157713747722260),(1247,454917442998018089),(1248,463926292661051433),(1249,1026926273861558336),(1252,1148555905367113890),(1256,414377898519330836),(1260,1026920776303419446),(1262,563005482785480745),(1264,118207835955252),(1266,56628540219439),(1269,117109935079476),(1270,9335178527112722612397),(1273,6778691654),(1274,382843355278901268),(1277,68726725238869),(1279,69825297104947),(1280,63777379336269),(1283,51682751021085),(1284,55529699614728),(1287,391843407506776071),(1289,68727664844892),(1290,454892702174330888),(1291,125906363392052),(1292,262470492369517728868474404903),(1295,75566940623001156706558099),(1296,7600851278224147202184),(1298,1148518521434718260),(1299,463904850171043881),(1300,7600851279873414643848),(1301,37480722248663321169739820),(1302,1122374),(1303,531460493849042982),(1304,824228557710147671),(1305,68727664451629),(1306,87970997764105),(1309,7084252354570109820981),(1311,7248125993),(1316,71637267518359673010102420),(1318,5839003703),(1322,66497856833787026402869393),(1323,37480759142159166512660546),(1326,869298643609600157),(1327,9003042556540749717573),(1330,8523538487),(1332,783716505988866100),(1333,139099228053556),(1334,562979093835259945),(1335,314470321470415540720478142508),(1337,633901773084911518938060529812),(1338,68725181661204),(1340,77378373722804218773110941),(1345,68726255288356),(1348,4563738641),(1349,8389435477),(1351,81919790981197),(1353,69827377725500),(1355,46733271146501),(1358,74357719596934541949083656),(1359,69827377741886),(1360,69827377684542),(1366,16913170549),(1368,1035944471051493460),(1369,56630687973398),(1371,69827377815646),(1374,1024029),(1378,869299194305044625),(1381,1026884493895966761),(1383,1144019871287713966),(1390,117659959222405),(1393,55531914567716),(1395,4353895502397200211990),(1398,571992890830938141),(1399,626471412470813050467670409310),(1401,1134986279256465449),(1403,6494006103054195196039),(1404,1026899886588960809),(1411,9297978754048064987190),(1412,9298194926832661831741),(1413,77380661402821421431185430),(1415,56631157776466),(1416,69825297047574),(1425,8389435440),(1430,140200551833772),(1433,1144039658134085701),(1436,7248404551),(1438,7449731140),(1442,572024230804840516),(1444,4686004471159463534630),(1445,454896551270432809),(1455,1468229559387799620),(1457,869296994543485073),(1462,69826907955262),(1463,7382802509),(1466,35738154770464),(1468,604181237950323951777996267590),(1469,14905536726140107472942),(1471,6107602976),(1472,63777782014020),(1473,69825095532573),(1475,30240126844950),(1480,307041168527758110209454997532),(1481,5704884256),(1482,2150098843603716459575852614696964),(1483,463924642386993193),(1484,8523579471),(1487,77078356151936474907336882),(1491,9408979023552426025150),(1492,1753173),(1495,8523792443),(1496,107),(1497,954863736451006548),(1500,59380406452260),(1503,8389304352),(1504,138546250604604),(1505,69827377799228),(1507,9298028311244071895200),(1510,647200),(1512,572022030170824763),(1513,15302434957),(1514,4501284810151336230941),(1517,563013731270230075),(1518,9408965508355497582782),(1522,4280131069388460826629),(1528,117661972824128),(1529,563013731270139949),(1531,563013731270271035),(1532,531481387455406087),(1533,531481387656945711),(1535,531481387455995983),(1541,522473088353935396),(1543,531458295094239254),(1547,9408979018054733668509),(1548,139103657705574),(1549,68723839295520),(1551,54432000286740),(1552,8389304385),(1553,37480759142151468588843052),(1556,69827377619015),(1559,139652204585044),(1561,1139528366354497600),(1562,572022031244574779),(1564,14905446628855839596585),(1565,138552828133500),(1567,74357719596934553157623974),(1570,32989040255012),(1571,139654889177183),(1574,14942434715137905098818),(1585,68726255427652),(1586,1134987380178100348),(1587,1135025313731870844),(1593,76473782561661418051313829),(1595,1144032512986611838),(1596,66498484090639526938181777),(1602,68726255534157),(1604,463906499438460975),(1606,9334903781686459678748),(1610,6778675277),(1614,119859250946199),(1617,9335047910077265846336),(1620,1148538315932745878),(1624,8523849757),(1628,64878099054671),(1630,8523669569),(1632,1148522920622260288),(1633,69824692879389),(1635,6912925764),(1636,51682885648406),(1642,1040413),(1648,712769),(1652,1022438075987951764),(1659,531454995149799443),(1661,34088551882774),(1665,770065),(1667,8389320733),(1668,67),(1673,35667591764654508822978615),(1674,4362526737),(1675,9076870068535266394247),(1679,9408884439714182652111),(1681,9335151509363249119420),(1683,77075773310498890396647488),(1685,572025877991792695),(1687,4362584112),(1688,4362526768),(1694,8388845585),(1697,571992890830938160),(1700,7382507561),(1703,35737685008413),(1704,35738289143837),(1706,4362584124),(1715,752166015869927494),(1716,1148524020133838998),(1724,116560447070262),(1727,4362567721),(1730,14362787959),(1732,139654017433777),(1733,712789),(1734,1040435979809603750),(1739,15089819494550180372486),(1741,37386147127333),(1743,117661972742198),(1748,423386197889835030),(1751,382836208453361669),(1757,34088551882790),(1760,1319006),(1764,770077),(1765,1139548161053302801),(1766,6174547997),(1769,572024229798092855),(1770,73753035317191154599231637),(1776,17047404639),(1779,8389378133),(1780,1044962119425319062),(1785,2150158272886700134584118252052486),(1789,5839118404),(1791,454892702778335252),(1792,17047535735),(1797,8523710543),(1799,1918587497101152796676),(1802,77078245444448234050519202),(1804,68725785665601),(1806,74357129229051205103435926),(1808,1148557008100139191),(1811,37782953658532082238308398),(1813,238715522013962260),(1815,1040476),(1816,4362567735),(1817,8389238816),(1819,292188910518474554870438731817),(1820,126457663250599),(1823,4612240021110173220910),(1825,454892702644117512),(1829,522473088689479712),(1832,7248289833),(1834,2576128490155799620174094440710188),(1837,13503584174888914108457),(1839,35738289143849),(1840,463922444504588329),(1846,901165),(1848,4501284810151336255514),(1857,8523358249),(1858,14905446628856175190060),(1860,5704785949),(1862,8486204891529061244949),(1863,2150158270771006118244576951386156),(1869,2150158270771006118245676999884844),(1883,4280108551390592573478),(1884,562985691710447648),(1892,544759510679549847462585999500),(1893,869299743725289634),(1894,1144000075715551317),(1906,76775866388575340004229286),(1913,9076843046385531273315),(1924,1958125),(1935,1315888263552679600365969981277125010969133079),(1941,307041168638452088749129244700),(1942,9371648620261259255829),(1949,4697956369),(1953,68727664771132),(1956,9408979015304142626978),(1959,9335151509363181977757),(1960,2150098845719558045365482201071620),(1961,9445872513899338244253),(1964,707147614802550920),(1969,69827377872990),(1970,1040401),(1971,572008833883758630),(1973,8412417914134711410709),(1978,77078356151939224357576866),(1980,522449995925061652),(1986,368677),(1998,3099179116718851145732),(2005,8523265057398753345686),(2008,454896551404675113),(2011,77380587498711402630520873),(2013,105565935550637),(2017,522473088689184773),(2023,139648446742561),(2024,105563585773601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3443281fd10f1 0x31443a400d85c6 0x21ec3648152801f 0x362c007800d10f2) (w 0x54a032c00905c6 0x1ce36481c70bb6 0x59445c82550fd5 0x1c843648133018e)) (q (w 0x362c00780731186 0x362c007800d00ca 0x1e2a006c00905c6 0x1643cb854b031a) (w 0x147c6848de70316 0xb8c43c887f00cb 0x1ce0048bb1001a 0x48c06189bd1ba9))) (q (q (w 0x319415c865502f2 0x103c45e87d30cb2 0x21ac48c83a1021e 0x19cc4e08065117e) (w 0x7c435380091762 0x2de0398009001a 0x2dc61d80650011 0x15a05bcbb1001a)) (q (w 0x43c45e866308aa 0x219445788c70742 0x3400a8073016e 0x64448840739b16) (w 0x15ac4d789351b2e 0x5745e68b9316fe 0x176c1c5839102aa 0x34240e38a2715ce)))) (q (q (q (w 0x2de34b82bb029e 0x3405b86f1118d 0x29ca006c0730012 0x1f7c0ba81b11f6e) (w 0x1c84431823b0862 0x540a68f49023e 0x39c2039c009001a 0xa447138e3f066a)) (q (w 0x1ac21d80510402 0x1e2c3d7818d1cb6 0x25f42a581510f12 0x379c0c58d090f2e) (w 0x167c37b80b78ade 0x21ac00684791762 0x223a039c00900e6 0xc5a064c8771386))) (q (q (w 0x130c2b487970a96 0x179c684857b0d06 0x6fc2b88300820b 0x21dc0cb893915c6) (w 0x38541d38241020a 0x18ac3168607061a 0x388435e86a50b3e 0x186c08286268243)) (q (w 0x4a635e859f0c0e 0x185c2a581171211 0x130c31385690f2e 0x4a418683a7020a) (w 0x167c37b868301e2 0x3c671086bd1a12 0x15c403380b51441 0x2b8c13f843d0fc2))))) (q (q (q (q (w 0x8744e180b1032e 0xa1414c80f110ee 0x54090828b0522 0x2ec4004800d0d4a) (w 0xb8c0398e21099a 0xb6406181ac8163 0x31e205ac2b9059a 0x79418540f182e6)) (q (w 0x15a45cf84350986 0x3242bb86830bf6 0x21c05a85450d7a 0x370442188310f8a) (w 0x15842af801b0a8a 0x3260bc8830816b 0x349a082c7e10f72 0x7a428482310596))) (q (q (w 0x21c06b81c50292 0x20c419587c501e2 0x4146e08843016a 0x19cc00a8d030b16) (w 0x15140878009001a 0xb8c2b0855f0036 0x2b2058c0730162 0x49443f80ad8742)) (q (w 0x7a411540b5821e 0x1fc42078d690436 0x340c2c5887f0fa6 0x2c405a8545024a) (w 0x1cc0878bb1001a 0x2c628f80b680e7 0x2c2056c10f0159 0x224a05ac59f0dee)))) (q (q (q (w 0x105c21d4037806e 0x24d401bc03700d6 0x2ec405a8072816f 0x366a039c009001a) (w 0x19cc4b482d70972 0x10ac11541058576 0x48600d812b1952 0x111c0438ec901e1)) (q (w 0x1f1410d81210253 0x305c784898c8273 0x1af435281390e42 0x1c8406387e88273) (w 0x2400687e1023e 0x47c07b8138823f 0x3e4397878b08e2 0x68c2f0830f181e))) (q (q (w 0x144c28e81050656 0x5a425783570a22 0x344099834302be 0x274684800d1762) (w 0x1a5c00482bb029e 0x1484257411f80e6 0x6c36181208273 0x1e2c23881290243)) (q (w 0xc3c63380f90e5e 0x6a42f088d119f6 0x1474082832b0346 0xd5c3e985110a26) (w 0x4cc1a18169095e 0xaec0a78d0901a2 0x1fc40ba88cb0d2e 0x4e408f887f0272)))))) (q (q (q (q (q (w 0x274039800d0012 0x10da068c0730de2 0x60c40f8d130966 0x2b8c2088ef2823f) (w 0x15ec0cb89f3043a 0x1ccc3d1878b023e 0x303c07c87290e5e 0x41428981a30bc2)) (q (w 0x2ec41a184af037e 0x36bc684859f0ce6 0x4e434b82bb029e 0x34352810586ae) (w 0x115c04e80730012 0x3442b0855f0036 0x38da039c0730de2 0xe040e08cfb089e))) (q (q (w 0x1a5c15d814f145e 0x22c4092800e813b 0x3460048d8b00e6 0x246c588b10169) (w 0x1cc00680d11876 0x5ac01d8b74801b 0x24006809f053e 0x5ac087826e8077)) (q (w 0xa7c6984073858a 0xa7c039803a816b 0xd6201dc00d0012 0x9f411f81fb031e) (w 0x231410140d1837e 0x3b42de8ca8823f 0x1af4651801b0256 0x1f8407181730d46)))) (q (q (q (w 0x4a611e852d0006 0x1a9c279866904b9 0x4ae35e83970822 0xbd4190837703cd) (w 0x4ac3f04139838e 0x21e435e813901ee 0x1a8a095c8c50006 0x8f43f080e31b82)) (q (w 0x4c42c5852d0006 0x47c09581398a8a 0x3401d8009013e 0x43c32d8018823f) (w 0x2dea095c003099a 0x24b43c48a570522 0x5265e68b9316fe 0x3eec0688c3f1085))) (q (q (w 0x181c2f3830d0de6 0x1af4353862b0c5a 0x181c61140d18a5a 0xe2c4be8bdd0a3a) (w 0x3b4090414d86ee 0x3b63f0823d1946 0x16340ab84c30ad1 0x6fc13e82ed05ea)) (q (w 0xc3427985c90cd2 0x3b430c84251a3e 0x3441488299029a 0x1f140b986a30292) (w 0x1bdc2bd857712ba 0x2435e8d09002a 0x4ac42d859f10f6 0x8f4353852d023e))))) (q (q (q (q (w 0xec3f080e3013e 0x347a076c00d0006 0x1f1427981290cca 0x270c4f98a890822) (w 0x1a9c0768877043a 0xec08f8009013e 0xb0a076c00d0006 0x3441488299029a)) (q (w 0x1af400a857b0aee 0x216c34b887b0012 0x1a9c296811f0256 0x1f84071809f047a) (w 0x3dc00680030076 0x424086822b003e 0xc9464e40d181da 0x113430c8143061a))) (q (q (w 0x1f1409481730102 0x270c4f98a890822 0x43411580d110ee 0x47c00480ed0212) (w 0x1f84071809f047a 0x2314006803b0006 0x3404f803b0272 0x18a040cc210077)) (q (w 0x5940f687e101c6 0x216c02a810f144a 0x33da031c0030d4e 0x342403a80d31c1e) (w 0xf24312863680eb 0x13c025832105f6 0xc8c53a894500ea 0xdd403181c712a2)))) (q (q (q (w 0x1c9c43d86930ade 0x1a9c006800310f2 0xec28f86c90012 0x25f4380404b8102) (w 0x1154025404f8ad2 0x1c128404b8076 0x2efc01d40638006 0x5ac031885a80eb)) (q (w 0xb0436a40638006 0x155458582f91302 0x55c2a5804f12fa 0x27ea027c5690d2e) (w 0x13a040c24b14be 0x147c3398d090d4e 0x34001872700c6 0x1d4025803b0d92))) (q (q (w 0x1d6a01dc03b08aa 0x12e161838b0722 0x2dfc1c28eb71269 0xc1445681bf179a) (w 0x1aa44588887025a 0x2dd41888b93058a 0xa7c1df837702d6 0x19cc430816b115e)) (q (w 0x722027c0091b16 0x30ea031cd8b0dee 0x196c3ce82e90a5a 0xf04003832b115a) (w 0x18c14f816b009e 0xec0068861058a 0x2405a80091b16 0xec00686f70392))))))) (q (q (q (q (q (q (w 0x35fc004400d9b16 0x13e72880088077 0x15bc0b084f90dd5 0xa7c19d83b50ada) (w 0x2444188a5009e 0x2414f8d2f001a 0xa7c42f80730076 0x114a01dc00d0012)) (q (w 0xcf4039404f9c66 0x5ac004829f16ea 0xee006885f0076 0x3468180c90f91) (w 0x15a031ce210a8a 0x22f433183a1015a 0x2bdc1154057821e 0x1cec043821b16c6))) (q (q (w 0x15b42b4815f0c2a 0xb2c02b85450262 0x103c48e810f117a 0x18c45483a1002a) (w 0x217c01d8873001a 0x2d4004403b801a 0xa47ce40578076 0x37fc0e080f908fe)) (q (w 0x22844d28cfb032e 0x545d382a906ee 0x53c3538883114a 0xc15d80090d2e) (w 0xec006805710e6 0x292443788a080c7 0x305c1b48f530bce 0x12bc0b285110fca)))) (q (q (q (w 0x3439086bd0ada 0x340c3e481790012 0x3402b88730006 0x18c09885450076) (w 0xaec0dd847e80c7 0x7d45c340738d2e 0x2a744b48997023a 0x18ac31686070da6)) (q (w 0x1214369899e80eb 0xaec53689691222 0x2aa043c5230a2a 0x2e1c02581f70ef6) (w 0x1d40438f9d01f2 0xa4140857b0aee 0xd5c15d8a6d029e 0x1d634b84af0a46))) (q (q (w 0x15c40528d170455 0x16147ce88d10c0e 0x65c6ff832b0c4e 0x228410e8fb10bd2) (w 0x1f24288861500ea 0x39c25788a30502 0x220c45283870052 0x1a5c15d814f14da)) (q (w 0x22a435384cd06ae 0xec0048063155a 0x3402b88730006 0x71c07c81948013) (w 0x1a5c0a78a2715ce 0x2ce420d400d8576 0x13da01dc4810bd2 0x205450c40578012))))) (q (q (q (q (w 0x2e426d40639302 0x1a5408185511a0e 0x21e001885a80eb 0x21fa052c10f0a0d) (w 0x29b2055c86b0742 0x93436a40ad8576 0xc43b40b99e86 0x34619a8bda8193)) (q (w 0x36bc3398d090139 0x2074132804e81a7 0x5ac6aa837b0782 0x13a076c33d01cf) (w 0x34c460d8297051a 0x13d402b404f82d6 0x4360bb8a288213 0x10ea065c1af0195))) (q (q (w 0xe14198411f83ee 0x1e2461c83c1077e 0xe7460d8bcd0882 0x3a411541219c66) (w 0x121c024829c8253 0xcf451d4049890a 0x4b60b58fd08257 0x22aa098c5571101)) (q (w 0x4242b685570232 0x2ec4084856d0262 0x23044f68eca8233 0x8471c8289123a) (w 0x1abc08789af09e6 0x1134455886d179a 0x1afc2b785110952 0x15141b48557002a)))) (q (q (q (w 0x464084856d188e 0x54c46441319762 0x15b42ab81399156 0x4641d881310212) (w 0x147c61741319762 0x424098856d0ade 0x138463982168263 0x13fc15681438caa)) (q (w 0x43c0ef8fab079e 0x210c1b4813310da 0x234c46788ab0d7e 0x541d8844d0212) (w 0x46609881191356 0x4c60848bbf1155 0x22aa08cc1191356 0x4242b781499d9a))) (q (q (w 0x342408c814d9356 0x109c0ee8e1c8233 0x3843d941518d5e 0x104401f40d781ae) (w 0xfe03384e10876 0xfc091815101ad 0x54c0ba886d021e 0x232428f81251102)) (q (w 0x155c08485451156 0x3862b6856f1762 0x4cc599813f10d9 0x1e2c3c1812516be) (w 0x15b42b784f90a3a 0x233c355859f099a 0x12342e441518212 0xf3c4af866709e6)))))) (q (q (q (q (q (w 0x1094355810f03be 0x22ac098815082ab 0x3842b685570212 0x6c0a684711a12) (w 0x198c1e7401b8232 0x1a0c2fd81dd0de6 0xa2409188c1038a 0x21b4357810f007e)) (q (w 0x4cc010817506d2 0x2f3409289af1102 0x147c4698511119e 0x151400a81090ade) (w 0x6c08488ab0ada 0x6e0a689ab1a12 0x63402280d70245 0x386467854b0f16))) (q (q (w 0x25a208cc10f0245 0x382098c9111e56 0x43c01f8119151e 0x151408481cd10da) (w 0x159c0af87971a12 0x4c32a8f4e807f 0x1dc0428259079e 0xacc765839b03ba)) (q (w 0x4e00a836904ae 0x21b41a18153064d 0x48c06b80450026 0x234412b8c7706ee) (w 0x57c0b487d500fe 0x234c1b48511119e 0x15a408488810a3e 0x462009c03f02d6)))) (q (q (q (w 0xfe03f821b094e 0x68418382cd0469 0xfc3e740778d5e 0x6a01fc1df03ba) (w 0x68c16e40e182d6 0x24d41b380210b32 0x21944d786830aee 0x259436d88630c22)) (q (w 0xddc4ff82330e12 0xacc468825709a6 0x3d945d787c300fe 0x19d442d886b191a) (w 0x147c2888691026e 0x21da08cc51d0a26 0x25d41198879027e 0x43c35781090ed2))) (q (q (w 0x4ce34887070d76 0xfc1e784ff0285 0xab41b28a6f178e 0x5a40998ecb0482) (w 0x246c28e85130a22 0xddc38386bb0e12 0x159c0af810f00ee 0x57c08c80150d22)) (q (w 0x42400d85670ed2 0x4c0708d090d22 0xe5436d403f8036 0x2444124834e8233) (w 0x4ce3b8802112d2 0x26e40998119135d 0x46609b851f0ace 0x50e1c982090e11))))) (q (q (q (q (w 0x3846848119007d 0x1a4408485670ed2 0x4c201fc01b0026 0x3d9c02680f9056e) (w 0xe5458882090c26 0x4cc4d789b90f1e 0x38bc00941199372 0x2db40268df28027)) (q (w 0x1a442db83950262 0x6c01f80128267 0x302c0c780a28027 0x2284297820d0f92) (w 0x27b436d813b02d2 0x3b2c1b48ab1055a 0x22a4303816b10e6 0x159c46d891b0e12))) (q (q (w 0x229409b815f0a22 0x2db408786af1106 0x1dc717801506ee 0x4ba01fc15f021e) (w 0x2c4409887c901ee 0x22940af88dd02d2 0x5ac2ab81431372 0x4dc00d803f10be)) (q (w 0x42400988ab0d22 0x4247e740138cea 0x6c0098557007f 0x2ebc1bb823280ef) (w 0x77c09f891d0fd2 0x148408789750fd6 0x1abc3488d090a26 0x1dc4868bb10ad2)))) (q (q (q (w 0x28e00d8013007e 0x159c30a87ed0231 0xfc0708d0906ba 0xfe00d80130146) (w 0x23d401f80770ad1 0x12fa009c01b0026 0x263c22084bb0042 0x10f422b841500de)) (q (w 0xfd42068b81086e 0x21457b81ec8037 0x24c4184839f0796 0x6e401fc6670cb2) (w 0x43c13d821b0036 0x342400a81770d5e 0x1f54464805903e2 0x220435786751232))) (q (q (w 0x4c5d8886d024a 0x19446940778212 0x4c46480770d06 0x14a4032c1091762) (w 0x164c020801a80ef 0x144c280401b8b2a 0x1aec61a83190a92 0xff451587a5131e)) (q (w 0x16ac0fb843d07ee 0x179c00d85711972 0xdd431586271cda 0x342433a80590c12) (w 0x30c4fa401b8af6 0x14f44d180f1031e 0x1a0c0dc83f5081a 0x5cc13d821b007e)))))))) (q (q (q (q (q (q (q (w 0x543578369021e 0x6c3e7887910ca 0x38045d8801312ba 0x4c0f886830212) (w 0x1f4a01fc07700ca 0x182448c83c304f6 0x21ac39188c70d5e 0x1940098109007e)) (q (w 0xfe03285b7002a 0x10646489c11181 0x25d2032c0fd10c9 0x178203bc10f0aae) (w 0x5d451a40a3817e 0x1c9421e80c3021e 0x22e406383fb0946 0x22fa03bc10900ee))) (q (q (w 0x1dc2db88c71382 0x4c01f804100ca 0x164427403f8212 0x52479688c9183e) (w 0x6a020ce010cea 0x1b0200dc6c90d06 0xe945cc85b700f2 0x6e33a80590036)) (q (w 0x126419983f707b9 0x261448b8b990c82 0x3a342908e2b1376 0x3804684801b0fd6) (w 0x2ec401f804103e2 0xfca00dc1090026 0x27043f48f6b0a42 0x10c445c405980b2)))) (q (q (q (w 0x10400d80590fd6 0x4c33a8109007e 0x494440401b9762 0x96c06b403f8212) (w 0xb6c28882b90296 0x21412f818f13a2 0xda47d582b10bfa 0x5cc0878675007e)) (q (w 0x424341895d0faa 0xb3436f4041802a 0x2143d9814b0956 0x3eac13d821b028a) (w 0x104061803f06d2 0x15dc355810f02e6 0x424341895d0faa 0x4244368bb1002a))) (q (q (w 0x4c05888d2807f 0x42400d859f1762 0x19c0878f588083 0x10f406187d500b3) (w 0x230459984a31512 0x4244368041007e 0x2bba01fc01b0026 0x6440ea40418d22)) (q (w 0x17cc49a87510532 0x144c28e80410c1e 0x2ebc2b484b70a22 0xda4020c6910aae) (w 0x2ec40098d09036e 0x19601f801b0b3e 0x19e15c81e313fd 0xb5c0c880b70eb5))))) (q (q (q (q (w 0x147454b81e500ce 0x12dc19589a90a26 0x155c5d780410ad2 0x1a442cf8bb10cea) (w 0x194684810f002a 0x6c009803f0d06 0x1f4c13d81d28083 0x16dc43580150806)) (q (w 0x4c08480410e46 0x2d144d74041807e 0x26fc31780210c7e 0x2764010c1970946) (w 0x14a443b406590c6 0x19e0848725018e 0x1d6c54b8037135d 0x15a425b85e10ec2))) (q (q (w 0x90401bc557175e 0xec409b810f1f56 0x19d43648067002a 0x2ec401f869100ca) (w 0x4c00d80411a12 0x22fc38e802080cb 0x4c68480650b6e 0x10401f86911762)) (q (w 0xfe0a488188043 0x126408b833307b9 0x26ec5cc89850c82 0x10629080cf1c56) (w 0x1a4402085290fc1 0x1962668bb10b3e 0x3eac12083b1006d 0x13342cf8041021e)))) (q (q (q (w 0x1f7c33a8065002a 0x16dc2cf86910082 0x2ec400d8021007e 0x4240098d09099a) (w 0x424467809c8037 0x6c6d78d090cea 0x412010c5290026 0x2ec400d81390d56)) (q (w 0x147428f81090026 0x12e459e40378042 0x1e3c5d781310266 0x81428e851f0d2e) (w 0x34245d88037007f 0x8409b801b0026 0x3d42010c01b095e 0x19d41c18e37009a))) (q (q (w 0x34a01bc2050d2e 0x1fb401f85210fda 0x342408481490a42 0x12bc01080130036) (w 0x14a4455401b8036 0x228a010c1090036 0x57c087880912ea 0x155c681856d0f92)) (q (w 0x18aa01fc1091156 0xfa020c6110522 0x21cc01fc85f06ee 0x3de42f040658036) (w 0x1ac037889303f2 0x117421e8a3f0c5a 0x2db436d852f08b2 0x19d4364836900ca)))))) (q (q (q (q (q (w 0x4dc34888a51a12 0x22ac020802110e6 0x19600981090036 0xf7c033c2791269) (w 0x17fc2918515090a 0x342433a80651152 0x22ac0208691114a 0x19600981090036)) (q (w 0x6c4398369007d 0x10f402c87c8807f 0x1b6c29740599512 0x3424364803f16da) (w 0x4244558691114a 0x30c02c8459026e 0x6c42f802100ca 0x2ebc03340218026))) (q (q (w 0x22a428a84870aae 0x30c02c84590042 0x4c684804100ca 0x4244558691114a) (w 0x1652010c01b10be 0x1084455403f86ce 0x8ac6c480fa8083 0x2ec27f85c1084a)) (q (w 0x1abc2bb81df0752 0xab4765405986ce 0x1d6a032c01514f2 0x8fa033c335068e) (w 0x544e44077802a 0x27600a824680f3 0x29e2058c01514b9 0x544a540b7802a)))) (q (q (q (w 0x2fe00a8b628177 0x3852063c0151001 0x5476540cf802a 0x35e00a8a6881a7) (w 0x3eaa070c0151ee9 0x5413d40f1802a 0x3f600a84e281f7 0x402082c015085d)) (q (w 0x541224101802a 0x46600a82ce822f 0x123a092c01508d5 0x5406e412f802a) (w 0x3fc07c872e802b 0x4ce19d8aec81bb 0x18d209bc16b129d 0x1acc2a785150a46))) (q (q (w 0x15dc344803e8273 0x77c1b385c0807f 0x182c4cc413b8aee 0x50e316862b1096) (w 0x6f20a6ca550a15 0x76c10b801106ce 0xacc12b80b106ca 0xa0c226810c8023)) (q (w 0x48c1928077193a 0x1fc1598257010a 0x1941ed410d82ea 0x34c1eb40658e46) (w 0x36c0944085810a 0x77c20585cc81a7 0x20c10b821f0086 0xabc03f80e9034e))))) (q (q (q (q (w 0x36e08a82c28107 0xb6a074c4330771 0x1e2208ac2d7068a 0x1d7c29185151c16) (w 0x4a619a87d90bd2 0x18aa0a8c04d0e9d 0x4ea0a9c20913ca 0x6c455413b8d5a)) (q (w 0x56660c88c682af 0x56e3f8802d0fcd 0x120a0aec413092d 0x1dec5fd884b1116) (w 0x1e2c3c481431092 0x7420a1c43b004a 0x75c182416185be 0x22ac00d88b682cf))) (q (q (w 0x424436417180ae 0x424457417790c2 0x42445a417b9192 0x19d4565418191a6) (w 0x61600d885e8307 0x21d20c4c5d912a9 0x233a0c5c8810212 0x21aa0c6c8b10212)) (q (w 0x30cc43f4127824e 0x4f4626856c8323 0x19d41218d42832b 0x13408e419d8672) (w 0xaec1c6822905f2 0x10dc22d8630833f 0x9c4b441a18a46 0x155c2744027988a)))) (q (q (q (w 0x6b64b686268353 0x1ae438180f50c95 0x3d63488675035a 0x5461c18151134d) (w 0x6b646081091159 0x1f9a0d8c1ff1161 0x22aa0dbc7f30212 0x120409441b980ae)) (q (w 0x4a63598a3313ba 0x14440c785e7083d 0x19d4068822912f2 0x156c4cd823881a3) (w 0x29b43218a328377 0x1cb43a18026837b 0x9e1e686910146 0x85c21581a70455))) (q (q (w 0x188c27082ad100e 0x247427f80f10cce 0x77c0878155079e 0x8546f440a38212) (w 0x4ec24e8ee50c3a 0x15dc1b386ad03be 0x3424076406180c2 0x2cc3b9852e81db)) (q (w 0x2f342b6856f0a96 0x342433a80ed02d6 0x12c40ef86ad035a 0x2ce5d8852902ee) (w 0x5dc356813f00c1 0x18667080b30a52 0x63413140b3949a 0x2ce030859f0166))))))) (q (q (q (q (q (q (w 0x19d416b811d05b1 0x1c2427a8de081db 0x3b4196815104da 0x6744bf804d1762) (w 0x12c42cf8cfb0266 0x1841c186f70576 0x14441ea404d8166 0x13d445b805f01c2)) (q (w 0x186026818b0d0a 0x63c01f85e90359 0xd2403d86e50bce 0x18603081810a4e) (w 0x2ce0ba84f500bd 0x62c0598061036d 0x342402d4061809a 0x186030859f00b7))) (q (q (w 0x5d40bc85510111 0x48c04d88848113 0x1fc2b480e50a22 0x15b43e2815f025a) (w 0x18442d8551125e 0x53412b40e1809a 0x340c2b487c30a22 0x15440ba84cd0202)) (q (w 0x196032886c81e3 0x184072817501e2 0x1fca078c0e1005a 0x48a08ec7df0202) (w 0x1f0c03f801115ba 0x4041d185511a06 0x460ba80e5099a 0x444368723016d)))) (q (q (q (w 0x5d407880b1054e 0x46070802d00c2 0x3840088abd0239 0x21fa008c4cd00c2) (w 0x44469886b0202 0x18402684cd005a 0x22dc02c80a28023 0x440bb818b002a)) (q (w 0x23c008c04d00c2 0x1664778010802b 0x134030c4f510e9 0x4343e540a3802a) (w 0x52c0a385571a06 0x4445a853b06d2 0x5d40728059002a 0x56a051c4f50146))) (q (q (w 0x16602c80a309ea 0x16602c8cd50021 0x1c8c2b680fb0385 0x21846f08cb10fce) (w 0x16403080110dee 0x13d4364804d002a 0x52c086814680b3 0x39429d83690f96)) (q (w 0x15b40ad815f02d2 0x1bdc45a8de119aa 0x13400a80610022 0x21ca008c4f500b2) (w 0x13da00acd2b1b16 0x4600880130022 0x33ea026c40700b5 0xa431683b301ba))))) (q (q (q (q (w 0x1f743ad86f30bce 0x22c4684832b065a 0x1af434282bb1912 0x61c45a8e31116e) (w 0x166026801102f6 0x21d402c83391c61 0x3e1423f4059809a 0x4f42aa81cf04e6)) (q (w 0x15b4014854b02a6 0x2cc02f87e702be 0x134458817b00b2 0x1f12026c0111a12) (w 0x23b468180f71eb2 0x4443c80e50aa2 0x2acc31f8f1e80b3 0x68440586d9161e))) (q (q (w 0x1643f0812b0a4e 0x106443d8d09145a 0x140c33a801110f2 0x166670804d0022) (w 0xb402c8ce110fd 0x16b45fc816080b3 0x18fc1f18095026a 0x8dc4bc862d17e6)) (q (w 0x10ec22d85231c66 0x20541a984370286 0x219420c88671a12 0x4428186750022) (w 0x1f3a02dc04d0962 0x1faa02fc7eb1a7a 0x1f3c0b288b90196 0x1544497856d077a)))) (q (q (q (w 0x7e00f801101ee 0x48c041817500bd 0x2ec4008801f024a 0x103c11584e101a6) (w 0x359c233401f8872 0x20842a286450c0e 0x17e20c88ed1566 0x17a04ac3290135)) (q (w 0x7e00f83a101ee 0x87c2e6840b0369 0x196432a82ad034e 0x8ac00f88bd024a) (w 0x103c1d080d309c2 0x1fca00fc0110872 0x57c03d832b00ca 0x50c71985ef0342))) (q (q (w 0x106440a8353086e 0x34245d8801f1192 0x13425880110a06 0x7e02c805b005a) (w 0x3dc0918179050d 0x103c02f80d309c2 0x49c46984390156 0x44281801f02b2)) (q (w 0x1641d8802d009a 0x22c468480e6803f 0x18e202cc33d003e 0x14ec0b981230136) (w 0x2f3474d405b81ca 0x15bc14d829309f2 0x22746a8813d0ada 0x16c3f3816f0676)))))) (q (q (q (q (q (w 0x34246e587cb00fe 0x1a1402688611162 0x21d402c88b50d7a 0x25202cc01f116e) (w 0x33a407440658566 0x10e0d7840b0086 0x2fec4bc819b08a5 0x6b42b98b230bd2)) (q (w 0xb8471985110086 0x342403287cb02d2 0x10e43da80d31162 0x218445b840f09c2) (w 0x5ec02c8503009a 0x10e3648011003e 0x102c4598545019d 0x15a404180a1035e))) (q (q (w 0x1f2c0d685e707aa 0x34f4151807b0a4e 0x10e43da80430fce 0x218445b840f09c2) (w 0x4400f8059009a 0x38840af817e8087 0x22dc02188b51062 0x7c02c804d10c2)) (q (w 0x2ada021c08f003f 0x22bc00f86f71bc2 0x21d2026c0430022 0x10c00f80598a52) (w 0x2dbc65c80f480cb 0x342401381310ae6 0x18241e682bb04d6 0x9c0b68194804f)))) (q (q (q (w 0xf34736875f006a 0xaec1358d090c12 0x12c428180650762 0x4445788b1003e) (w 0x1f9a013c043009a 0x1fc02d806599aa 0x1bdc6f08d030f96 0x49c02188b5003e)) (q (w 0x15d200fc04d004e 0x9e008801f005e 0x9c00f8a651b3d 0x7c0178564804f) (w 0x16dc45140438022 0x136021801f0022 0x1340218091004d 0x1340488158809b))) (q (q (w 0x9e00880270086 0x22da021c5b7116d 0x7c01780270a52 0x6a401a404d8022) (w 0x37845d786091a06 0x22c401788b70a06 0x9c0268011115e 0x4c27a8011803e)) (q (w 0x14a443940118022 0x13d40b8801b0027 0xccc5ea401f899a 0x1cc07c859d0d76) (w 0xaec1ca814f05f2 0x9e00886911a12 0x3b2017c4f50309 0x4c467d80f90bc6))))) (q (q (q (q (w 0xe540a788ef175e 0x4410282bb004e 0x55c00d88a5006b 0x424490801f0762) (w 0x1f9200fc02f09ea 0x155c66a85690042 0x42427a81570036 0xd200dc01f05e2)) (q (w 0x2d4008401f8a52 0x8400d81908043 0xbe00d81270962 0x6c0d884b1003d) (w 0x244408a85e2803f 0xe4449d8005188a 0x19d447e82750aa2 0x6c0d880111a12))) (q (q (w 0x3c45b40358576 0x53c00f8035116a 0xaec25880110036 0xb4c008401f8762) (w 0x49c00f802e806b 0x3e7200fc01b1b0a 0x192415f83ff0892 0x65c5a5888f05aa)) (q (w 0x1dec034402f8022 0xcd403386d3126a 0x101423d404d9a12 0x12c0df81f30ef6) (w 0x1344cb80ed170e 0xa425785230a2a 0x12c4456857706ae 0x5ec35282bb029e)))) (q (q (q (w 0x22dc45880ad001a 0x6c008867511de 0x18b408f8b86801b 0x2f943b280dd0076) (w 0x237c03386cf003a 0x25dc2f484811506 0x19d468481971f62 0xa600d88b10022)) (q (w 0xa40068527095d 0x19d40cf8484801b 0x136461484a48053 0x1cbc4a282f30a8e) (w 0xa449d875b0056 0x1e4c550854f0312 0x283c0568d09040a 0x42014c0110576))) (q (q (w 0x2ec4258800d00ea 0x3600f801b1b0a 0x106420980010f15 0x15a4288852316f2) (w 0x218c34488150057 0x219c0088d851a12 0x341c3ef80e50aa2 0x3400d8861003e)) (q (w 0x120400080668077 0x154401d80af13ba 0x219c00f80111b0a 0x600d800d10c2) (w 0x16745ca81a31889 0x36ec67d8131014e 0x841ca8027175e 0x22c415d8d09029e))))))))) (q (q (q (q (q (q (q (w 0x22dc102889f1b5e 0x36140008d9f00ae 0x22dc2db80110036 0x6c0008057113e) (w 0xdc4a98910801b 0x24ec01a8005053e 0x8142a780291372 0x346c588ab114a)) (q (w 0x15c0088d851a12 0x600d80011b3e 0x16c0a580970109 0x5cc294887506d2) (w 0x1a14000895d0f96 0x22d429d80e50022 0x2f4c40140058036 0x5d41b486570296))) (q (q (w 0x14ec002852910ea 0x19400d88b501ca 0xcac6bf40058036 0x31472885e71a46) (w 0x22dc00786850a76 0x6c00888b5000a 0x353c00d889f02b6 0x4400288b7001e)) (q (w 0x2ea400d889f116a 0x342409040058036 0x5ac00d88b10022 0x1e4411400d800a) (w 0x26c14582ab0a22 0x48c31c800b012a 0x1aa420783a10ec6 0x1436480fb0e46)))) (q (q (q (w 0x6c000817501ca 0x144068887c8017 0xfd42d388ad04da 0x3cec591862b0402) (w 0x1f2c15080711512 0x3443a81bd0016 0x4178801101ca 0x6c3f380051162)) (q (w 0x15c021889e8017 0x2af400d80050016 0x2e6708005800a 0xac407b878701f9) (w 0x1418f8809158a 0x1f4a006c0010742 0x14016801112ba 0x1544015400f8d12))) (q (q (w 0x205400082f11a12 0x7e00280110d2a 0x2ec434480e5001e 0xf442bb800c801f) (w 0x17c04a81590aa2 0x319409180f712c2 0x3ec39180ab081e 0x1a5400082f110fe)) (q (w 0x394002801b005a 0x3c00f81730d12 0x39400586891762 0x10ec1478a18801b) (w 0xfe440a8e43142a 0x1f1443b8a8900e2 0x140c1800105e2 0x6fc097400f8022))))) (q (q (q (q (w 0x3e007887e8043 0x2bcc3e986fd117d 0x18c10040278022 0x18b479d80710bde) (w 0x417887cd15f2 0xa600880050306 0x2774591832b0f29 0x3c04480270052)) (q (w 0x3e00880050002 0x2fc15880211271 0x1c8c1958bc70516 0x21fc45f80fb005e) (w 0x4434a8d8b0002 0x1fe2010c173000a 0x161417f86450a9a 0x17a424080af0452))) (q (q (w 0x1a5468481970252 0x9e00280110cea 0x42c08d809b0455 0x103c32a84c9117a) (w 0x21dc07d8723003e 0x60c0078021004e 0x4400080e5001a 0x36002800b005a)) (q (w 0x153c0dd82231ca9 0x6f468482ef1542 0x3e0088005102a 0x42c3f581e91ad1) (w 0x15a406180d30092 0x46848551003e 0x1f8400280110cea 0x1fb4344800f0fe6)))) (q (q (q (w 0x34005801b02b6 0x401387e88003 0x6c006815b0fda 0x600285511b92) (w 0x402b808f1155 0x11a2000c0051b16 0x2d46194005821e 0xb406a400b8962)) (q (w 0x3600084f5013e 0x352007c001013d 0x6e27a80118002 0x4001401f94ca) (w 0xfc01185988043 0x34364868706ce 0x2122011c001066e 0xb7c0d0843b00da))) (q (q (w 0x342420c8353198e 0x9c0498878804f 0x15ec3378bc1102a 0xcac06a8d090962) (w 0x1b24001802309ea 0xcdc4d082e5001a 0x13a013c00101d6 0xc0c5818d1a12)) (q (w 0x36a014c001001a 0x1e2c3c4806f1d0a 0xae6848dfb087a 0x70429184131d1d) (w 0x22342b484d91b52 0x205468481030aa2 0xa40068bb1090e 0x1d9200fc01f004e)))))) (q (q (q (q (q (w 0x331c5cb850f0c7e 0x9e68484191cc2 0xd342f7877f02b9 0x121c6a48e511d0a) (w 0x37c175402986f2 0x2122017c0010592 0x10ec66381a1004a 0x21941a988150832)) (q (w 0x268419588670046 0x15ec075848b05ca 0x419b800d0962 0x8e27a80111a12) (w 0x435780eb0009 0x34240b58120800b 0x7c011808710ce 0x21e2012c001001a))) (q (q (w 0xc2588091008e 0x41c1f540358002 0xd405e86a906c2 0xc2458a170366) (w 0x1c00684b10d0e 0x940118001058a 0x7ba006c01b003e 0x1da00dc22b00fa)) (q (w 0x1f1c0ec80bb058e 0x400b821f011a 0x2340ed80ba803f 0x8ac00d807d08a2) (w 0x6e0008199003e 0x1524292832f00b9 0x1b6c2b7862b0776 0x2ac41c1816f0e12)))) (q (q (q (w 0x3424452885f0fca 0x23cc0548a56803f 0x1faa011c6db0c12 0xe0c5b680231d12) (w 0x4f452b40238ce6 0x2e64304816f1706 0x8c17e88650fbe 0x3424006857b003e)) (q (w 0x1fcc0a48dcc8047 0xd9c00689210046 0x1a1c04f8a6b0036 0x41d88725066e) (w 0x5ec06687f28047 0x1b5c23c402582ee 0x2ffa01ac6c91526 0x18c42b48e270c7e))) (q (q (w 0x5ec0408bf70db2 0xcac01a88ab0082 0x35c4d082e504c2 0x3424006868701c6) (w 0x4490866f0d92 0x2c1c6e98b08806b 0xde36486b31526 0x185401b80251155)) (q (w 0x34240068bb1006a 0x3401186c905a2 0x340048001066e 0x14a40bb40098022) (w 0x8c05a80088047 0x4001818a8013 0x400188748047 0x21cc2db809e804b))))) (q (q (q (q (w 0x22a01ac0010046 0x8f43f086ef01c6 0x21cc34385110a42 0x3402b80030e4a) (w 0xc01a8e2f0002 0x4004800d0046 0x29ac1b3801e8013 0x1a1c61d8d8b0036)) (q (w 0x419b84cd001a 0x6c6958d9e8037 0x15c2b284cd001a 0x68c5c8401b801a) (w 0x7040b78d431372 0x7fc14f8b49077e 0x42a78d2b0706 0x1c9400d8d790aca))) (q (q (w 0xec400484cd1b0a 0x2fc200dc00d00ae 0x400684cd0006 0x2600d80090007) (w 0xbaa00dc00105cd 0x4172401f8002 0xde00080d8806b 0x3ca01dc00101bd)) (q (w 0x4296403f8002 0x10e00085588083 0xb12024c0010d0d 0x41b7404b8002) (w 0x13e000868c809b 0x24f2028c0010139 0x405d405b8002 0x17e000874a80bb)))) (q (q (q (w 0x31a031c00106e5 0x44f040658002 0x1a600089ea80cf 0x80a036c001142d) (w 0x4535406f8002 0x1ce000875680e3 0xfc203ac0010e21 0x400c40798002)) (q (w 0x1ee00080ea8033 0x122a003c001000d 0x411340818002 0x21600085908107) (w 0x412044c00101c5 0x419b408d8002 0xce0008032811f 0xe2045c0010115))) (q (q (w 0x40d540398002 0x24e00081a48123 0x66202ac00100a9 0x421140958002) (w 0x26e000846c812f 0x114204ec001076d 0x4023409f8002 0x2860008106808f)) (q (w 0x462051c0010225 0x41f440a78002 0x2ae00080c88153 0x292043c001010d) (w 0x362c00840018002 0x2b60108872814b 0x15c45b40af801a 0x1b404a822a8163))))))) (q (q (q (q (q (q (w 0x256004808f0092 0x294059c0090146 0x5c13b8216814b 0x3403680951766) (w 0x17400481d7011e 0xdfa00bc009012e 0x220c45281b9155a 0x1c45180b3113e)) (q (w 0x3400b88a90012 0xc40464007814a 0x14415381d7042e 0x25c047800d10e6) (w 0x29400380090136 0xefc1bb8000800f 0xa7c00486af02d6 0x362c0dc4017800e))) (q (q (w 0x1a006c00d0063 0x3400840079d06 0x2bc003c007002e 0x1bc0968a06801b) (w 0x642ab85b70112 0x124010806d110a 0x34003800905e2 0x2600880090d5e)) (q (w 0x8a001c0070005 0xc0048003000e 0xfc048801e8007 0x44400c40078086) (w 0x28c003822b0076 0x2635780430096 0x128414d80ff0e9d 0x2c445d78cbd1692)))) (q (q (q (w 0xe0c2ab81371316 0x13d4452885f001b 0x22c400640118d22 0x36348801110c2) (w 0x36006806110e5 0x4c00686f70009 0x24ac5dc400580b2 0x17c045818f0a22)) (q (w 0x104044804d00e2 0x270c545800f001b 0x14a4002800310ee 0x1f840968cc28023) (w 0x1600285290022 0xd4192809300ed 0x27c115803700ce 0x514060822a8023))) (q (q (w 0x2240b9821b0106 0x1abc02a8001021e 0x8ac0488034802f 0x280200fc07500f6) (w 0x840024023992a 0x2a4050822a800b 0x22e443180390d5a 0x3a01ac0030086)) (q (w 0x21fa01bc005005a 0xdc0094039805a 0x23bc009c0051b16 0xd45188862806f) (w 0x24d201ac0030a9e 0x745e882230346 0x3d8c13885d91786 0x153c34d8e0b153e))))) (q (q (q (q (w 0xd400ec5e91a12 0xd601b8013000a 0xc43b804710c5 0x10c258801d0077) (w 0x4c0028035006e 0x3d8c21f8ab0803b 0x1a6c2668d8b1b3e 0x228200ac0150a9e)) (q (w 0xc2a788771c32 0xdf409c8a12806b 0x54452816b052e 0x382c6c58bf1153e) (w 0x7401a85e91026 0x133400986c90d66 0xc002854f0d36 0x302c05c40058042))) (q (q (w 0x19dc3ad878b0326 0x15456780108027 0x8405186af0002 0x46010887a8003) (w 0x560c985ed1771 0x7625d8141097d 0x2b201ac091022d 0x29c00f4037813a)) (q (w 0xc52681ac807f 0x11e0018863000a 0x32e42b784f9067d 0x15cc684856d1c96) (w 0x167c1348671031a 0x58c0028177008e 0xb40028085036e 0xa2c4a14049801e)))) (q (q (q (w 0x340c781b7043e 0x1fc2e68b3315c6 0x3c2b98d150faa 0x6e46c5817700ae) (w 0x14024859f008e 0x279410840498006 0x5ac1ce8eb903d6 0x342464283811a62)) (q (w 0x5dc0c680490ae6 0x14023859f04d2 0x18e4092404799c2 0x1ec003805b116e) (w 0x1402580430012 0x15c00080b08013 0x600283b10012 0x261158063143d))) (q (q (w 0x2041c483af0031 0x12c4021800700f6 0xc400cc0050096 0x1402383b10002) (w 0x12c1d381668003 0x34c00440318d52 0x13a004c6a90086 0x14c5968093022e)) (q (w 0x240ee8309060a 0x12c021800700ca 0x6e2004c0310d52 0xc600288b709ea) (w 0x11617b80451051 0x7401986490456 0x250c0f5832b065e 0x761c0816311aa)))))) (q (q (q (q (q (w 0x235400e832b013d 0xc4599800d036e 0x19c400088cf0082 0x1443689211182) (w 0x2a2c0dc400d8006 0x230400688d309ea 0x360018005116e 0x6e405e890100d1)) (q (w 0x21b40068d8b000a 0xae4022400d800a 0xcac1978073003e 0xe0446a8d3103d6) (w 0x361404281b702de 0x424000818d10c2 0x76002800d00ae 0x22d4002818d0131))) (q (q (w 0x4246848861003a 0x15a006cce1001a 0x6600288c90032 0xe2403e8035013d) (w 0x640ef85df1b1a 0xec400080050096 0x14c08b4001801a 0x10c017801b0456)) (q (w 0x84440400d8096 0x6e00280010033 0x19c41ff87a90879 0x21dc43d85e90ea6) (w 0x4084887510b6 0x443a80390006 0x6c0848d850372 0x3200ec021000a)))) (q (q (q (w 0x36341848cc10126 0x1c354800103be 0x1e401f40018096 0x1aa400085790012) (w 0xc00d81b9003a 0x12c402b4001800a 0x1cba000c01b0002 0x190432280131f86)) (q (w 0x332449d838b0826 0x7042a38da909b2 0x19c425a81030aa2 0x62003c00106d6) (w 0xcac04e4009800a 0x40b5829f0782 0x21b427a800a801b 0x4e00280010762))) (q (q (w 0x6600280030359 0xec400081090015 0xb40028177001e 0x2e006800f0026) (w 0x414f8b230031 0x1b4c01e8848801b 0xa40158e5f02fa 0x18b443180270bde)) (q (w 0x205442a84871646 0xc000829f0cde 0x342400684cd1b0a 0x2c8c01d400d8016) (w 0xbc4000829f0762 0x6e40058043001a 0x63c040400b800a 0x3c34a8006801b))))) (q (q (q (w 0x4405581b9005a 0x34240048109004a 0x1e00180050016 0xdc195800d0859) (w 0x21c001800b0156 0x94016800f000e 0x2c0dc80090212 0x262588007800a)) (q (w 0x15cc0e3831b0415 0x1ac23a80ef131e 0xad421b80150c56 0x248414f8a090046) (w 0x362c44d88cf02ee 0x19f44408b331702 0x1400380011182 0x17402f400b8006))) (q (w 0x5c6318149001e 0x1f5400586af00aa 0x362c0588b331512 0x1400480071182) (w 0x2402b80030002 0x42 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h48 h56 h60 h64 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u52 := (R u60 (R u56 (R u36 Z2664 36) 56) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3987,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1729,Z2799⟩,⟨⟨Z284,Z4078,Z284,Z284⟩,(R u85 Z1168 85),(R u101 Z1986 101),(R u57 Z2956 57)⟩,⟨(R u15 Z530 15),Z1384,(R Z2299 u173 173),Z3231⟩,⟨(R u21 (R u1 Z842 1) 21),(R u15 Z1559 15),Z2560,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4013,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),Z1785,(R Z2855 u120 120)⟩,⟨⟨Z404,Z4116,Z404,Z404⟩,(R u56 Z1201 56),Z2086,(R u57 Z3014 57)⟩,⟨(R u108 (R u76 Z609 76) 108),(R u85 Z1481 85),(R u48 Z2342 48),Z3294⟩,⟨Z906,Z1586,Z2606,Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4033,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,(R u57 Z1248 57),(R (R Z2143 u44 44) u170 170),(R u121 Z3138 121)⟩,⟨Z690,Z1515,(R Z2377 u112 112),Z3417⟩,⟨Z941,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2642,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u101 Z1934 101),(R u121 Z2940 121)⟩,⟨(R u76 Z496 76),Z1319,(R u108 Z2198 108),Z3188⟩,⟨(R u15 Z779 15),Z1538,Z2425,Z3525⟩,⟨Z972,(R Z1658 u92 92),(R u101 (R u85 Z2742 85) 101),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,Z1757,(R u56 Z2811 56)⟩,⟨⟨(R Z296 u69 69),Z4084,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,(R u101 Z1996 101),(R u121 Z2980 121)⟩,⟨(R u76 Z542 76),(R Z1391 u92 92),(R u101 Z2317 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u15 Z1563 15),(R (R Z2567 u52 52) u178 178),Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1053 21),Z1810,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u1 Z414 1),Z4122,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1214,(R u121 Z2102 121),(R u121 Z3038 121)⟩,⟨Z650,Z1496,Z2346,Z3317⟩,⟨Z922,(R Z1600 u79 79),(R (R Z2615 u52 52) u179 179),Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨⟨Z469,Z4153,Z469,Z469⟩,(R u121 Z1271 121),(R u108 Z2155 108),Z3158⟩,⟨Z721,Z1519,(R u48 Z2385 48),Z3493⟩,⟨Z946,Z1640,Z2646,Z3907⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4060,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨(R u76 Z500 76),(R Z1337 u92 92),(R u108 Z2205 108),Z3200⟩,⟨(R u48 (R u15 Z786 15) 48),Z1542,(R (R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64) u176 176),Z3598⟩,⟨Z982,(R u37 (R u1 Z1677 1) 37),(R u56 Z2764 56),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1028,Z1765,(R u56 Z2815 56)⟩,⟨⟨Z336,Z4092,Z336,Z336⟩,(R u56 Z1189 56),(R u101 Z2000 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z554,(R u21 Z1449 21),Z2329,Z3252⟩,⟨Z894,(R u15 Z1570 15),Z2586,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4021,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R Z1814 u100 100),(R u57 Z2915 57)⟩,⟨⟨(R Z429 u137 137),Z4127,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1222,Z2117,Z3105⟩,⟨(R (R Z666 u69 69) u79 79),Z1504,Z2361,Z3322⟩,⟨Z926,Z1606,Z2621,Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u101 Z1898 101),(R u121 Z2932 121)⟩,⟨⟨Z479,Z4161,Z479,Z479⟩,Z1288,Z2183,Z3176⟩,⟨(R u15 Z728 15),Z1525,(R u48 (R u15 Z2389 15) 48),Z3501⟩,⟨Z957,Z1647,(R (R (R Z2698 u100 100) u120 120) u124 124),Z3913⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4066,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1144 21),Z1958,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z504,Z1341,Z2214,Z3208⟩,⟨(R u48 Z797 48),Z1546,Z2488,Z3604⟩,⟨Z989,(R u101 (R u65 Z1703 65) 101),(R u56 Z2768 56),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1037 u92 92),(R u36 Z1773 36),Z2849⟩,⟨⟨Z400,Z4100,Z400,Z400⟩,(R u56 Z1195 56),(R u57 Z2070 57),(R u57 Z3010 57)⟩,⟨(R u108 (R u76 Z598 76) 108),(R u21 Z1461 21),Z2335,Z3260⟩,⟨Z899,Z1575,Z2591,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4027,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z443 65),Z4141,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,Z2135,(R u57 Z3117 57)⟩,⟨Z683,Z1511,Z2373,Z3352⟩,⟨Z930,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2630,Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4049,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1109 85),(R u37 Z1910 37),(R u121 Z2936 121)⟩,⟨(R u76 Z488 76),(R (R Z1311 u28 28) u154 154),(R (R Z2192 u44 44) u171 171),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u15 Z732 15),Z1532,Z2394,Z3519⟩,⟨Z968,(R Z1654 u92 92),(R u37 (R u21 Z2716 21) 37),Z3942⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4072,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1158 85),(R u37 Z1972 37),(R u57 Z2952 57)⟩,⟨(R u15 Z524 15),(R (R Z1364 u28 28) u155 155),(R u37 Z2278 37),Z3225⟩,⟨(R u76 Z820 76),Z1554,Z2537,Z3632⟩,⟨Z1001,(R u36 Z1724 36),Z2778,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3988,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1732,(R Z2802 u120 120)⟩,⟨⟨Z285,Z4081,Z285,Z285⟩,(R u85 Z1169 85),(R u101 Z1987 101),(R u121 Z2977 121)⟩,⟨(R u15 Z531 15),(R Z1388 u92 92),(R u101 Z2304 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1560,(R (R Z2562 u52 52) u178 178),Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4014,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1045 21),Z1791,(R Z2856 u120 120)⟩,⟨⟨Z405,Z4117,Z405,Z405⟩,(R u56 Z1202 56),(R u121 Z2093 121),(R u57 Z3015 57)⟩,⟨(R (R u76 Z612 76) u92 92),(R u85 Z1482 85),(R u48 Z2343 48),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨Z908,Z1588,Z2607,Z3810⟩⟩,⟨⟨⟨Z87,Z4034,Z87,Z87⟩,(R u21 Z1077 21),(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,(R u57 Z1251 57),(R u108 Z2147 108),(R u121 Z3143 121)⟩,⟨Z718,Z1516,(R Z2379 u112 112),Z3488⟩,⟨Z943,Z1634,Z2643,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u101 Z1935 101),(R u121 Z2941 121)⟩,⟨(R u76 Z497 76),Z1331,(R u108 Z2201 108),Z3193⟩,⟨(R u15 Z780 15),Z1539,(R (R Z2430 u79 79) u112 112),Z3545⟩,⟨Z979,Z1659,(R u101 (R u85 Z2745 85) 101),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3995,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,Z1758,(R u56 Z2812 56)⟩,⟨⟨(R Z297 u69 69),Z4087,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1182,(R u101 Z1997 101),(R u121 Z2981 121)⟩,⟨(R u76 Z546 76),(R Z1392 u92 92),(R u101 Z2320 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u15 Z1565 15),Z2571,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4018,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1811,(R (R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u1 Z415 1),Z4123,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1216,(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨Z651,Z1500,Z2348,Z3318⟩,⟨Z923,Z1601,(R (R Z2616 u52 52) u179 179),Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4039,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R u101 Z1894 101),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z476,Z4158,Z476,Z476⟩,(R u121 Z1274 121),Z2168,Z3166⟩,⟨Z723,Z1520,(R u48 (R u15 Z2386 15) 48),Z3495⟩,⟨Z954,Z1641,Z2677,Z3908⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4063,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1141 21),(R u101 Z1940 101),(R u121 Z2945 121)⟩,⟨(R u76 Z501 76),(R Z1338 u92 92),(R u108 Z2206 108),Z3205⟩,⟨(R u48 (R u15 Z787 15) 48),Z1543,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3601⟩,⟨Z983,(R u37 (R u1 Z1678 1) 37),(R u56 Z2765 56),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1031,(R u36 Z1770 36),Z2823⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4093,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u56 Z1191 56),(R (R (R Z2058 u100 100) u112 112) u120 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z558,(R u21 Z1452 21),(R u48 Z2330 48),Z3257⟩,⟨Z896,Z1571,Z2588,Z3697⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4023,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),(R Z1815 u100 100),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1225,Z2122,(R u57 Z3106 57)⟩,⟨(R (R Z668 u69 69) u79 79),Z1506,Z2362,Z3325⟩,⟨Z927,Z1608,Z2626,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u101 Z1901 101),(R u121 Z2933 121)⟩,⟨⟨(R Z480 u12 12),Z4167,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1305,Z2185,Z3178⟩,⟨(R u15 Z729 15),Z1527,(R u48 Z2390 48),Z3505⟩,⟨Z959,Z1648,(R (R (R Z2699 u100 100) u120 120) u124 124),Z3916⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4068,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1154 u151 151),(R u37 Z1969 37),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z505,Z1358,Z2222,Z3209⟩,⟨(R u76 Z814 76),Z1550,(R u57 Z2490 57),Z3610⟩,⟨Z990,(R u101 (R u65 Z1704 65) 101),(R u56 Z2769 56),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1039 u92 92),(R u36 Z1774 36),Z2850⟩,⟨⟨Z401,Z4101,Z401,Z401⟩,(R u56 Z1197 56),(R u57 Z2074 57),(R u57 Z3011 57)⟩,⟨(R u108 (R u76 Z600 76) 108),(R u21 Z1462 21),Z2339,Z3261⟩,⟨Z901,Z1580,Z2592,Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1069 85),(R (R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52) u164 164),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z447 65),Z4142,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1239 57),(R (R Z2138 u44 44) u170 170),(R u57 Z3118 57)⟩,⟨Z684,Z1512,Z2374,Z3359⟩,⟨Z932,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2632,Z3898⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4050,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨(R u76 Z489 76),(R (R Z1312 u28 28) u154 154),(R (R Z2193 u44 44) u171 171),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u15 Z734 15),Z1533,Z2399,Z3521⟩,⟨Z969,(R Z1655 u92 92),(R u37 (R u21 Z2719 21) 37),Z3943⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4073,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1159 85),(R u37 Z1974 37),(R u57 Z2953 57)⟩,⟨(R u15 Z525 15),(R (R Z1365 u28 28) u155 155),(R u37 Z2281 37),Z3226⟩,⟨(R (R Z827 u79 79) u112 112),(R u15 Z1556 15),Z2541,Z3635⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u36 Z1726 36),Z2796,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3990,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1016,Z1737,(R Z2803 u120 120)⟩,⟨⟨Z287,Z4082,Z287,Z287⟩,(R u85 Z1170 85),(R u101 Z1988 101),(R u121 Z2978 121)⟩,⟨Z532,(R Z1389 u92 92),(R u101 Z2311 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u15 Z1561 15),(R (R Z2563 u52 52) u178 178),Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4015,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1046 21),Z1808,(R u56 Z2863 56)⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,Z1203,(R u121 Z2096 121),(R u121 Z3036 121)⟩,⟨Z618,(R u85 Z1487 85),(R u48 Z2344 48),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨Z920,Z1592,Z2610,Z3816⟩⟩,⟨⟨⟨Z88,Z4035,Z88,Z88⟩,(R u21 Z1078 21),(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨Z465,Z4149,Z465,Z465⟩,(R u121 Z1265 121),Z2152,(R u121 Z3144 121)⟩,⟨Z719,Z1517,Z2382,Z3489⟩,⟨Z944,Z1635,Z2644,Z3903⟩⟩,⟨⟨⟨Z139,Z4058,Z139,Z139⟩,(R u21 Z1131 21),(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨(R u76 Z498 76),(R Z1335 u92 92),(R u108 Z2203 108),Z3197⟩,⟨(R u48 (R u15 Z781 15) 48),Z1540,(R (R Z2432 u79 79) u112 112),Z3546⟩,⟨Z980,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3996,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1025,(R Z1760 u100 100),(R u56 Z2813 56)⟩,⟨⟨(R Z298 u69 69),Z4088,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1187,(R u101 Z1998 101),(R u121 Z2982 121)⟩,⟨(R u76 Z547 76),Z1393,(R u101 Z2322 101),Z3246⟩,⟨(R u85 (R u65 Z875 65) 85),Z1566,Z2580,Z3666⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4019,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1060 85),(R Z1812 u100 100),(R (R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1219,(R u121 Z2109 121),(R u121 Z3040 121)⟩,⟨Z654,Z1501,Z2349,Z3319⟩,⟨Z924,(R Z1603 u79 79),(R (R Z2618 u52 52) u179 179),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4040,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u101 Z1895 101),(R u121 Z2930 121)⟩,⟨⟨Z477,Z4159,Z477,Z477⟩,(R u121 Z1277 121),Z2170,Z3167⟩,⟨(R u15 Z725 15),Z1521,(R u48 Z2387 48),Z3496⟩,⟨Z955,Z1642,(R (R (R Z2694 u100 100) u120 120) u124 124),Z3910⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4064,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1142 21),(R u101 Z1941 101),Z2946⟩,⟨Z502,Z1339,Z2209,Z3206⟩,⟨(R u48 Z792 48),Z1544,(R (R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64) u176 176),Z3602⟩,⟨Z985,(R u101 (R u65 Z1692 65) 101),(R u56 Z2766 56),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1034,(R u36 Z1771 36),Z2824⟩,⟨⟨Z370,Z4094,Z370,Z370⟩,(R u56 Z1192 56),Z2064,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z564 u79 79),(R u21 Z1456 21),(R u48 Z2332 48),Z3258⟩,⟨Z897,(R u15 Z1572 15),Z2589,Z3703⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),(R u36 Z1822 36),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1230 u120 120),Z2124,(R u57 Z3111 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1507,Z2365,Z3327⟩,⟨Z928,Z1609,Z2627,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2934 121)⟩,⟨(R Z481 u12 12),(R (R Z1309 u28 28) u154 154),Z2188,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u15 Z730 15),Z1529,(R u48 (R u15 Z2391 15) 48),Z3506⟩,⟨Z962,Z1652,Z2700,Z3917⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4069,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1156 85),(R u37 Z1970 37),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z510,(R (R Z1362 u28 28) u155 155),(R u108 (R u76 Z2253 76) 108),Z3210⟩,⟨(R u76 Z815 76),Z1551,Z2511,Z3612⟩,⟨Z992,Z1712,Z2770,Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4007,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1040 u92 92),(R u36 Z1775 36),Z2851⟩,⟨⟨Z402,Z4102,Z402,Z402⟩,Z1199,(R u57 Z2076 57),(R u57 Z3012 57)⟩,⟨(R u108 (R u76 Z604 76) 108),(R Z1470 u157 157),(R u48 Z2340 48),Z3262⟩,⟨Z903,Z1583,Z2593,Z3769⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4029,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),(R (R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52) u164 164),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z449 65),Z4143,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1242 57),(R (R Z2140 u44 44) u170 170),(R u121 Z3132 121)⟩,⟨Z686,Z1513,Z2375,Z3412⟩,⟨Z934,(R (R Z1630 u64 64) u160 160),Z2639,Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4052,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),(R u37 Z1913 37),(R u121 Z2938 121)⟩,⟨Z491,(R Z1313 u154 154),(R (R Z2194 u44 44) u171 171),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u15 Z743 15),Z1536,(R u15 Z2401 15),Z3522⟩,⟨Z970,Z1656,(R u37 (R u21 Z2720 21) 37),Z3944⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4074,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1166 85),(R (R Z1983 u40 40) u167 167),(R u57 Z2954 57)⟩,⟨Z528,(R (R Z1366 u28 28) u155 155),(R u37 Z2284 37),Z3227⟩,⟨Z830,Z1557,Z2547,Z3637⟩,⟨(R (R Z1012 u52 52) u148 148),(R u36 Z1727 36),Z2797,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3991,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,Z1755,Z2806⟩,⟨⟨Z288,Z4083,Z288,Z288⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R u121 Z2979 121)⟩,⟨(R u76 Z541 76),(R Z1390 u92 92),(R u101 Z2313 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1562,(R (R Z2565 u52 52) u178 178),Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4016,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1050 21),Z1809,(R (R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u1 Z408 1),Z4119,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1213,(R u121 Z2100 121),(R u121 Z3037 121)⟩,⟨(R u15 Z621 15),(R u85 Z1488 85),(R u48 Z2345 48),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨Z921,Z1597,Z2613,Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4036,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨Z466,Z4152,Z466,Z466⟩,(R u121 Z1268 121),(R u108 Z2154 108),(R u121 Z3150 121)⟩,⟨Z720,Z1518,(R u48 Z2383 48),Z3491⟩,⟨Z945,Z1636,Z2645,Z3905⟩⟩,⟨⟨⟨Z141,Z4059,Z141,Z141⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨(R u76 Z499 76),(R Z1336 u92 92),(R u108 Z2204 108),Z3199⟩,⟨(R u15 Z785 15),Z1541,(R u48 Z2439 48),Z3550⟩,⟨Z981,(R u37 (R u1 Z1672 1) 37),Z2753,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1027,(R Z1761 u100 100),(R u56 Z2814 56)⟩,⟨⟨Z332,Z4090,Z332,Z332⟩,Z1188,(R u101 Z1999 101),Z2999⟩,⟨(R u76 Z548 76),Z1447,Z2325,Z3247⟩,⟨Z883,(R u15 Z1569 15),Z2583,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1061 85),(R Z1813 u100 100),(R u57 Z2914 57)⟩,⟨⟨(R u1 Z421 1),Z4126,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1220,Z2112,(R u121 Z3041 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1503,Z2354,Z3321⟩,⟨Z925,(R Z1605 u79 79),(R (R Z2619 u52 52) u179 179),Z3824⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u101 Z1896 101),(R u121 Z2931 121)⟩,⟨⟨Z478,Z4160,Z478,Z478⟩,(R u121 Z1280 121),Z2181,Z3168⟩,⟨(R u15 Z727 15),Z1524,(R u48 Z2388 48),Z3500⟩,⟨Z956,Z1646,(R (R Z2695 u120 120) u124 124),Z3911⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4065,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1143 21),Z1957,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z503,(R Z1340 u92 92),Z2211,Z3207⟩,⟨(R u48 Z793 48),Z1545,(R (R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64) u176 176),Z3603⟩,⟨Z988,(R u101 (R u65 Z1698 65) 101),(R u56 Z2767 56),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4003,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1036 u92 92),(R u36 Z1772 36),Z2832⟩,⟨⟨Z391,Z4099,Z391,Z391⟩,Z1193,(R u57 Z2067 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u108 (R u76 Z595 76) 108),(R u21 Z1458 21),(R u48 Z2333 48),Z3259⟩,⟨Z898,(R u15 Z1573 15),Z2590,Z3746⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4026,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1066 85),(R (R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52) u164 164),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1231 u120 120),Z2126,(R u57 Z3112 57)⟩,⟨Z671,Z1510,Z2372,Z3328⟩,⟨Z929,Z1620,Z2629,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),Z1905,(R u121 Z2935 121)⟩,⟨(R u76 Z486 76),(R (R Z1310 u28 28) u154 154),(R (R Z2191 u44 44) u171 171),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u15 Z731 15),Z1530,(R u48 (R u15 Z2392 15) 48),Z3517⟩,⟨Z967,(R Z1653 u92 92),(R u37 (R u21 Z2710 21) 37),Z3941⟩⟩,⟨⟨⟨Z173,Z4071,Z173,Z173⟩,(R u85 Z1157 85),(R u37 Z1971 37),(R u57 Z2951 57)⟩,⟨Z512,(R (R Z1363 u28 28) u155 155),(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),Z3211⟩,⟨Z817,Z1553,(R u121 Z2516 121),Z3613⟩,⟨Z995,(R u36 Z1723 36),Z2771,Z3982⟩⟩⟩,⟨⟨⟨⟨Z35,Z4008,Z35,Z35⟩,(R Z1041 u92 92),Z1782,Z2852⟩,⟨⟨Z403,Z4114,Z403,Z403⟩,(R u56 Z1200 56),(R u57 Z2080 57),(R u57 Z3013 57)⟩,⟨(R u108 (R u76 Z606 76) 108),(R u85 Z1475 85),(R u48 Z2341 48),Z3263⟩,⟨Z904,Z1584,Z2594,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1885 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1245 57),(R (R Z2141 u44 44) u170 170),(R u121 Z3137 121)⟩,⟨Z687,Z1514,(R Z2376 u112 112),Z3415⟩,⟨Z936,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2641,Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨Z495,(R (R Z1314 u28 28) u154 154),(R (R Z2195 u44 44) u171 171),Z3187⟩,⟨Z777,Z1537,Z2420,Z3524⟩,⟨Z971,(R Z1657 u92 92),(R u101 (R u85 Z2736 85) 101),Z3945⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4077,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1167 85),(R u101 Z1985 101),(R u57 Z2955 57)⟩,⟨(R u15 Z529 15),Z1381,(R u37 Z2287 37),Z3228⟩,⟨(R u21 (R u1 Z836 1) 21),Z1558,Z2548,Z3639⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z1728 36),Z2798,Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
