import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452263) (lf 15101206729) (lf 17114783975)) (node (lf 2951695242168969052172) (lf 12819325083) (lf 123709890863261) (lf 3227943)) (node (lf 4362346525) (lf 811075) (lf 9003074085041039229092) (lf 116557896908816)) (node (lf 468396903785332744) (lf 1695949) (lf 13503516619794991923246) (lf 123158187999296))) (node (node (lf 10000343173) (lf 12953460911) (lf 46734747664404) (lf 8188166204)) (node (lf 46732801187861) (lf 95507501207548606221221916) (lf 6376087639) (lf 3195197)) (node (lf 12953329809) (lf 97926681115943859833552900) (lf 8781695141208057757862) (lf 123155772080156)) (node (lf 368675) (lf 7315628109) (lf 17248919761) (lf 1925187))) (node (node (lf 40134925950981) (lf 11289668610479358230546) (lf 14564368585) (lf 9408965512754617893054)) (node (lf 1777813) (lf 8523358271) (lf 53332488618016) (lf 3293515)) (node (lf 88253503491431971867082756) (lf 56630687899719) (lf 128108608659657) (lf 1925155)) (node (lf 3288703013) (lf 6375989319) (lf 1007715) (lf 126458065109076))) (node (node (lf 86321394720901) (lf 1098981675319574676) (lf 6241869909) (lf 3326217)) (node (lf 51131384602653) (lf 35738289045536) (lf 6913040483) (lf 3162479)) (node (lf 1368103) (lf 468418346611163144) (lf 1958123) (lf 12080144436)) (node (lf 3288719399) (lf 44535523123217) (lf 2056419) (lf 15301697636)))) (node (node (node (lf 286739) (lf 26941189333009) (lf 8265082710607389065360) (lf 1040507)) (node (lf 7674638256168252850312) (lf 4094124085) (lf 995415378645057692) (lf 3162411)) (node (lf 6510092321) (lf 1859779) (lf 9003074085041038983332) (lf 126453501706256)) (node (lf 92919941079177) (lf 1695939) (lf 16040911023) (lf 15772155968))) (node (node (lf 13221601413) (lf 106114751766673) (lf 9003002018649834406036) (lf 2089087)) (node (lf 10182981059645083369476) (lf 106115557138605) (lf 8523604055) (lf 3195205)) (node (lf 303139) (lf 125908377215173) (lf 1908841) (lf 15771861020)) (node (lf 483375) (lf 14832738501) (lf 17248886961) (lf 17047249022))) (node (node (lf 92918464454789) (lf 1482805) (lf 6376104027) (lf 17248821441)) (node (lf 10805747849) (lf 140200686117051) (lf 123710025113761) (lf 3293521)) (node (lf 95119098552453) (lf 47834057990151) (lf 128108608430249) (lf 11274838056)) (node (lf 7315234853) (lf 7449731087) (lf 811059) (lf 15033172054))) (node (node (lf 918828891648401540) (lf 1564839) (lf 6510321741) (lf 3227925)) (node (lf 6936696433977169445004) (lf 141300197728433) (lf 59930162520133) (lf 3309935)) (node (lf 10846892702916925472774) (lf 114912455598217) (lf 7315693645) (lf 12080300084)) (node (lf 4228243495) (lf 53331750363153) (lf 1859763) (lf 15772467302)))) (node (node (node (lf 1089541) (lf 35737416605713) (lf 6107619411) (lf 8523833403)) (node (lf 5570207763) (lf 4362575925) (lf 6510338139) (lf 3326251)) (node (lf 53330676293649) (lf 42336097181701) (lf 61029808136231) (lf 10469269532)) (node (lf 128104984289445) (lf 1925339) (lf 140203773452463) (lf 14227767363))) (node (node (lf 2617319431) (lf 12953460905) (lf 52232641470535) (lf 572024230804963390)) (node (lf 12147925125) (lf 864795044787683500) (lf 140202833862863) (lf 3342661)) (node (lf 1351717) (lf 117111747289221) (lf 7047274569) (lf 12885426211)) (node (lf 1433773) (lf 14832738445) (lf 1153052362330144944) (lf 125357748158536))) (node (node (lf 11342585993) (lf 33538661720085) (lf 14967087323) (lf 3227907)) (node (lf 6107144219) (lf 17114325179) (lf 141302345474209) (lf 3162467)) (node (lf 125905424130181) (lf 127007486189767) (lf 15638012073) (lf 11274993704)) (node (lf 15906250925) (lf 16040730831) (lf 2056437) (lf 1925206))) (node (node (lf 9961593105863934074886) (lf 4094124083) (lf 6241820701) (lf 3326235)) (node (lf 4228128795) (lf 1153027620231151776) (lf 59930162274341) (lf 3219847)) (node (lf 15503532199) (lf 8560262138234951729288) (lf 15906676941) (lf 12080472116)) (node (lf 7449468943) (lf 14027448521) (lf 16443547829) (lf 7449468943)))) (node (node (node (lf 2483200005) (lf 106114751783081) (lf 1744981) (lf 8255283261)) (node (lf 46731190509587) (lf 33538661785629) (lf 69825498701903) (lf 3277107)) (node (lf 15100813469) (lf 55531042086981) (lf 4353927054535982366758) (lf 13087506460)) (node (lf 1044928033423917192) (lf 6241787981) (lf 16040927441) (lf 15033172035))) (node (node (lf 1122313) (lf 1466419) (lf 64877025181766) (lf 9445881521099734106302)) (node (lf 117108525670533) (lf 4362592315) (lf 53332690051153) (lf 3342663)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 7047258153) (lf 704547)) (node (lf 1925295) (lf 5436465223) (lf 1153051262549885104) (lf 139651399532616))) (node (node (lf 1155085) (lf 270245118056103956) (lf 14967070875) (lf 3350935)) (node (lf 33537319477275) (lf 35738221944865) (lf 9445746397716005126304) (lf 3178861)) (node (lf 810742502202318980) (lf 57729259987013) (lf 909419) (lf 11275165736)) (node (lf 15906349229) (lf 13893165199) (lf 2056439) (lf 15033262176))) (node (node (lf 44532435656713) (lf 12819341499) (lf 123709890977949) (lf 3227941)) (node (lf 34087008157710) (lf 1597507) (lf 486444291670442020) (lf 98965710602256)) (node (lf 26940786663461) (lf 745549) (lf 1957999) (lf 13087801408)) (node (lf 11879702671) (lf 123709085556937) (lf 974935) (lf 11879702671))))) (node (node (node (node (lf 286725) (lf 16040583343) (lf 123709085524113) (lf 2089207)) (node (lf 6493974569610265067656) (lf 9224227824150620029082) (lf 121510330736797) (lf 3260711)) (node (lf 6509830173) (lf 1614019) (lf 8707908163813707907236) (lf 9664380944)) (node (lf 468400752277372936) (lf 1679555) (lf 13503584176538449985582) (lf 125357211287616))) (node (node (lf 11074084997) (lf 106114751766697) (lf 50583239688212) (lf 8188035132)) (node (lf 46732801122309) (lf 106115557187765) (lf 8523604059) (lf 3326269)) (node (lf 15100813457) (lf 117111747322053) (lf 9076843046387410583718) (lf 125354795368476)) (node (lf 483373) (lf 3984911095072614285324) (lf 17248919729) (lf 1597547))) (node (node (lf 40134926016521) (lf 1482931) (lf 15101272265) (lf 17249067233)) (node (lf 1319049) (lf 8523341883) (lf 123710025212065) (lf 3342667)) (node (lf 88255274378863047984037892) (lf 47833655336967) (lf 128108608659625) (lf 17046683683)) (node (lf 4094042157) (lf 7449731143) (lf 1007699) (lf 14227955796))) (node (node (lf 95118293082253) (lf 1098977826827436180) (lf 6241869853) (lf 3326221)) (node (lf 2213753419977885646860) (lf 35738154827808) (lf 106993846205060452603936802) (lf 3211631)) (node (lf 25841275035655) (lf 468418346611146760) (lf 1925347) (lf 13087703092)) (node (lf 4228259887) (lf 53331750412305) (lf 2056403) (lf 15772450916)))) (node (node (node (lf 9518817198302440767492) (lf 35737416622097) (lf 1728595) (lf 1007707)) (node (lf 7674638256168252833928) (lf 4094124061) (lf 1826911) (lf 3195179)) (node (lf 35736342732817) (lf 1613893) (lf 1892455) (lf 9664552976)) (node (lf 128104447402149) (lf 1794255) (lf 17114718415) (lf 139650862661696))) (node (node (lf 11074183301) (lf 12953460909) (lf 9002984002601856041108) (lf 69826438225983)) (node (lf 10537312389) (lf 106115557138589) (lf 8523604047) (lf 3227973)) (node (lf 319523) (lf 117111478853765) (lf 7047274597) (lf 139648446742556)) (node (lf 876591) (lf 15906480325) (lf 15638077617) (lf 116561655005256))) (node (node (lf 110510650499205) (lf 33538661834789) (lf 6376087635) (lf 141304291655872)) (node (lf 14563942537) (lf 12953575599) (lf 123709890961617) (lf 3178845)) (node (lf 125905692598437) (lf 56630151012359) (lf 15638241481) (lf 13087604776)) (node (lf 7315365933) (lf 4058707078566841466894) (lf 679987) (lf 15301640278))) (node (node (lf 918828892453707908) (lf 2023591) (lf 53332555702301) (lf 3277077)) (node (lf 8117288054694580748428) (lf 141300197728417) (lf 59930162520101) (lf 3342703)) (node (lf 10847144907794593103878) (lf 8560262142083443769540) (lf 7315693613) (lf 123157382692916)) (node (lf 3154436111) (lf 12396644407632502292552) (lf 1728691) (lf 139653412798566)))) (node (node (node (lf 1409359877) (lf 35737416572945) (lf 5839151123) (lf 17114816731)) (node (lf 369322658980069395) (lf 35738221912093) (lf 53332690001999) (lf 3178801)) (node (lf 10625756967207516209168) (lf 55531042054213) (lf 4353927054535982596166) (lf 92369446043676)) (node (lf 792726454291169416) (lf 1053962173398220994) (lf 9372022478413690945710) (lf 14228676692))) (node (node (lf 4764803079) (lf 11879653521) (lf 531476438915366982) (lf 572024230268092478)) (node (lf 14295408773) (lf 864795044787617948) (lf 123160269373646) (lf 3211591)) (node (lf 29140078370853) (lf 125908377182341) (lf 7047274537) (lf 1597475)) (node (lf 1532077) (lf 15906480269) (lf 1071986469257216176) (lf 126457259802696))) (node (node (lf 13490069641) (lf 32988906012708) (lf 16846135515) (lf 3252619)) (node (lf 10404369013426366930962) (lf 17114325167) (lf 9445746397716005191888) (lf 3195235)) (node (lf 99517413499013) (lf 113263121064130) (lf 1049465172316979368) (lf 123156577386536)) (node (lf 12684992677) (lf 14027448463) (lf 2007267) (lf 17046683734))) (node (node (lf 13825851535) (lf 4094124059) (lf 6241755165) (lf 3326241)) (node (lf 6375612443) (lf 9445602264933595480224) (lf 486445941139456068) (lf 85771570872336)) (node (lf 15503581351) (lf 8560262142083443769480) (lf 15906676909) (lf 15772057652)) (node (lf 4058562945784431820814) (lf 114912858284177) (lf 16443416757) (lf 4058562945784431820814)))) (node (node (node (lf 4630683653) (lf 97318524493969) (lf 51132995510293) (lf 8255152189)) (node (lf 46732801122323) (lf 4094074925) (lf 6510338127) (lf 3309875)) (node (lf 106113677893777) (lf 55531042021381) (lf 131407277777063) (lf 109961632350236)) (node (lf 1044931881915957384) (lf 7315529805) (lf 16040927409) (lf 15033983072))) (node (node (lf 40133315338247) (lf 3959857203) (lf 64877494984774) (lf 9445881521099733975230)) (node (lf 117110136348821) (lf 69823350956091) (lf 53332622934096) (lf 3162443)) (node (lf 55528088969221) (lf 1630279) (lf 57731139051561) (lf 15033172003)) (node (lf 1925307) (lf 6376005711) (lf 1007735) (lf 14227783764))) (node (node (lf 15944059559941) (lf 32988905898004) (lf 1810525) (lf 3178761)) (node (lf 33537051025429) (lf 35738289143856) (lf 9445746397715736690848) (lf 3244397)) (node (lf 1026915284316102788) (lf 40136939708425) (lf 876643) (lf 15771959336)) (node (lf 15906218125) (lf 14966972559) (lf 2023651) (lf 15772418144))) (node (node (lf 44533509398537) (lf 12685107379) (lf 121510733455517) (lf 3260709)) (node (lf 51681207517198) (lf 565315) (lf 486445941139210276) (lf 105562780467216)) (node (lf 22542605918217) (lf 745551) (lf 69826438291535) (lf 109964048269376)) (node (lf 16040468655) (lf 14027432137) (lf 8523800679) (lf 16040468655))))) (node (node (node (node (lf 155655) (lf 1450033) (lf 14027399313) (lf 2023655)) (node (lf 7674566190327676371080) (lf 1548349) (lf 1008927827197329612) (lf 3309863)) (node (lf 4362346513) (lf 1630403) (lf 9003056068993060733092) (lf 123154966773776)) (node (lf 468400752277356552) (lf 1794253) (lf 17114718439) (lf 126456722931776))) (node (node (lf 13221568645) (lf 97318390276241) (lf 9003002018649834406084) (lf 67077457805372)) (node (lf 10182836931262867980292) (lf 106115557187741) (lf 69825364418639) (lf 3350935)) (node (lf 15101075617) (lf 125907840344261) (lf 9076870068535266164902) (lf 126454307012636)) (node (lf 876589) (lf 14832771277) (lf 15906513073) (lf 1925315))) (node (node (lf 9740205138888510980100) (lf 12550840499) (lf 123159866671304) (lf 17249067201)) (node (lf 1777825) (lf 8523341871) (lf 123710025179345) (lf 3178833)) (node (lf 88255274414894044026257412) (lf 56629748359175) (lf 15638257865) (lf 98967321215016)) (node (lf 7315267629) (lf 5302181903) (lf 1007667) (lf 15772319828))) (node (node (lf 112710479126669) (lf 9002857884217955877012) (lf 6510321749) (lf 3326223)) (node (lf 88521223348365) (lf 106115691421857) (lf 15504023779) (lf 3244399)) (node (lf 56628003282983) (lf 119311039013063) (lf 2056427) (lf 109963242962996)) (node (lf 3288719375) (lf 53331750395977) (lf 2056371) (lf 139653278580836)))) (node (node (node (lf 1597573) (lf 35737416605737) (lf 5839167571) (lf 1007675)) (node (lf 1812111379) (lf 35738221977645) (lf 53332690034775) (lf 3244331)) (node (lf 53328528777233) (lf 46734412161093) (lf 61029942616135) (lf 15771762704)) (node (lf 97318121824393) (lf 1925327) (lf 17114718383) (lf 13422362691))) (node (node (lf 13221666949) (lf 11879686289) (lf 9003002017000365523092) (lf 572024230805094494)) (node (lf 12147990677) (lf 106115557073053) (lf 105785658228184424664186958) (lf 3260741)) (node (lf 417827) (lf 125907571875973) (lf 57731273498697) (lf 11274616867)) (node (lf 876603) (lf 13758931085) (lf 17248690353) (lf 13422477384))) (node (node (lf 11342520453) (lf 33538661834773) (lf 8255168603) (lf 3162371)) (node (lf 118757994430600) (lf 17114341567) (lf 141302345474257) (lf 3318163)) (node (lf 99517145063557) (lf 56630687883271) (lf 15638241449) (lf 109962437656616)) (node (lf 11879686309) (lf 14027448519) (lf 549504032302579762) (lf 15435874390))) (node (node (lf 5301739535) (lf 135252682358950) (lf 6510321693) (lf 3293461)) (node (lf 8117414157133615939732) (lf 869299194305052832) (lf 55531981545509) (lf 3252619)) (node (lf 11745435815) (lf 7969930299079227113608) (lf 7315497005) (lf 125356405981236)) (node (lf 7449468967) (lf 12396576851988690042896) (lf 9224480056518695862450) (lf 17046683755)))) (node (node (node (lf 2483101701) (lf 11215841098488869093392) (lf 14698586323) (lf 17114816699)) (node (lf 1220629) (lf 4362575917) (lf 69825498701911) (lf 3260721)) (node (lf 10805813393) (lf 46734143692805) (lf 4353927054535982596134) (lf 98966515908636)) (node (lf 1044931881915957412) (lf 1679437) (lf 16040960233) (lf 704579))) (node (node (lf 4764852231) (lf 12953460881) (lf 51682885648454) (lf 572022031244836926)) (node (lf 14295670933) (lf 851282596235411612) (lf 139652943790286) (lf 3227975)) (node (lf 55528357437477) (lf 7822338331541218279556) (lf 57731273269289) (lf 13422362659)) (node (lf 1925293) (lf 8707854109071898083468) (lf 1153052362329948336) (lf 13422649416))) (node (node (lf 110512261177481) (lf 32988906012692) (lf 14832853147) (lf 3293443)) (node (lf 14631256219) (lf 1144019871287689390) (lf 8302034753247350751392) (lf 3228003)) (node (lf 125906229502117) (lf 126457663250626) (lf 1925227) (lf 125355600674856)) (node (lf 11611185293) (lf 14966972615) (lf 2007251) (lf 125359358771296))) (node (node (lf 1187857) (lf 8254890043) (lf 105180088500219139439820828) (lf 3178789)) (node (lf 6375612431) (lf 1153027620231053472) (lf 486445941139456036) (lf 9663963152)) (node (lf 126455515512999) (lf 8560262142083443753096) (lf 15906480301) (lf 139650057355316)) (node (lf 11879702695) (lf 15101206735) (lf 1040503) (lf 11879702695)))) (node (node (node (lf 4630814725) (lf 11879702697) (lf 50583239802948) (lf 7315628093)) (node (lf 29139004465157) (lf 4094074909) (lf 8523620447) (lf 3326259)) (node (lf 123705863938193) (lf 97926090784102505085681668) (lf 9076870068535266394310) (lf 116558702215196)) (node (lf 1044931881915941000) (lf 6241755205) (lf 16040730801) (lf 15302418532))) (node (node (lf 40134925950983) (lf 3557187603) (lf 123709622493385) (lf 9445881521099197104318)) (node (lf 117110136283269) (lf 4362592303) (lf 53332622934048) (lf 3195211)) (node (lf 55528894341157) (lf 47834058006599) (lf 7047028777) (lf 15301640227)) (node (lf 128655344124076) (lf 7449747535) (lf 974931) (lf 123159530176596))) (node (node (lf 42333143965709) (lf 846776247694688404) (lf 6510321755) (lf 3211529)) (node (lf 33537319477269) (lf 35738289143840) (lf 9445746396616225063072) (lf 3309933)) (node (lf 1026919682362613892) (lf 468418346611163204) (lf 1007723) (lf 139649252048936)) (node (lf 8707709976289488437388) (lf 1712209) (lf 2023635) (lf 139653010145376))) (node (node (lf 44533509529617) (lf 12685107355) (lf 123709890928845) (lf 3309861)) (node (lf 1318945) (lf 581699) (lf 130307497435301) (lf 13087408144)) (node (lf 26940786647049) (lf 876623) (lf 69826438291503) (lf 116561118134336)) (node (lf 12819226791) (lf 15101206733) (lf 8523800663) (lf 12819226791))))) (node (node (node (node (lf 286727) (lf 35737416622121) (lf 15101206673) (lf 2056315)) (node (lf 7674638256168252850316) (lf 4362575931) (lf 1008927827197264028) (lf 3326247)) (node (lf 6509830161) (lf 1728707) (lf 9003074083391570215076) (lf 125353990062096)) (node (lf 97318121824421) (lf 1925325) (lf 16040911055) (lf 12885778496))) (node (node (lf 11074117765) (lf 11879686313) (lf 8117540287063797563540) (lf 7248511036)) (node (lf 10182981046450943836164) (lf 103916399665309) (lf 6376054863) (lf 3178821)) (node (lf 1008911880453062800) (lf 112713432342661) (lf 9076870067985174806694) (lf 10469859356)) (node (lf 385059) (lf 15906513101) (lf 17248886993) (lf 17046683715))) (node (node (lf 9731907717) (lf 1532083) (lf 1794139) (lf 141304358772929)) (node (lf 1777801) (lf 12953575611) (lf 141302345490649) (lf 3211601)) (node (lf 99517413531813) (lf 56630687948871) (lf 15638257833) (lf 105564391079976)) (node (lf 4094009381) (lf 7449862223) (lf 811091) (lf 139652204838996))) (node (node (lf 112710479093893) (lf 1098981675319459988) (lf 53332555767837) (lf 3178773)) (node (lf 121508719763613) (lf 106115557105825) (lf 1876069) (lf 3285391)) (node (lf 56627600613383) (lf 119311039013061) (lf 1941613) (lf 116560312827956)) (node (lf 7449485359) (lf 44535388905489) (lf 1859795) (lf 15435915366)))) (node (node (node (lf 1589380) (lf 26941055115281) (lf 6107603027) (lf 8523833435)) (node (lf 3422724115) (lf 35738221977629) (lf 69825498701915) (lf 3309867)) (node (lf 53330676293661) (lf 55530505183301) (lf 56631493189671) (lf 139647641436176)) (node (lf 128104984289447) (lf 1794243) (lf 140203773452495) (lf 13423370312))) (node (node (lf 13221798021) (lf 106114751733905) (lf 9003002018649834291348) (lf 572024230805094462)) (node (lf 14295474325) (lf 103915996946589) (lf 140202833862875) (lf 3293509)) (node (lf 811043) (lf 125908377247941) (lf 57731273498665) (lf 12080021539)) (node (lf 10994736881380318609442) (lf 15906611405) (lf 1153052362330144976) (lf 123158724870216))) (node (node (lf 13490004101) (lf 29140480991253) (lf 4501428942933745877018) (lf 3187075)) (node (lf 3959660571) (lf 140200686117039) (lf 123709890896033) (lf 3342687)) (node (lf 125906229469349) (lf 98531217785703672605851654) (lf 128108474212521) (lf 116559507521576)) (node (lf 12685025453) (lf 14966989007) (lf 2023669) (lf 876630))) (node (node (lf 3154239495) (lf 4228358203) (lf 6241820749) (lf 3326229)) (node (lf 8117414157133615890572) (lf 1153027620231151792) (lf 59930430971973) (lf 3187075)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 13429720636300764741676) (lf 126455917625396)) (node (lf 7449600047) (lf 12396644407632502292496) (lf 16443547861) (lf 17047576702)))) (node (node (node (lf 4630585349) (lf 11215908654132681342992) (lf 119860996235458) (lf 8255283293)) (node (lf 29139004465171) (lf 4362575901) (lf 6510338135) (lf 3326257)) (node (lf 12953329821) (lf 55530236715013) (lf 4353900032388126785574) (lf 105563585773596)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 16040960209) (lf 1597526))) (node (node (lf 4765048839) (lf 7084346957107568115856) (lf 64877494984786) (lf 9445881521099734106334)) (node (lf 99516339626117) (lf 1564735) (lf 1843297) (lf 3260743)) (node (lf 29139809902597) (lf 8412634141899923931268) (lf 7047258185) (lf 14227767331)) (node (lf 1532079) (lf 1695823) (lf 1153052362061512880) (lf 15772221512))) (node (node (lf 13490266249) (lf 29140413874196) (lf 16846151899) (lf 3326211)) (node (lf 1286173) (lf 1581121) (lf 9445746397716005191840) (lf 3309923)) (node (lf 125906229436549) (lf 1646665) (lf 893035) (lf 126455112319016)) (node (lf 15906218149) (lf 16040714439) (lf 2007219) (lf 126458870415456))) (node (node (lf 44533509398543) (lf 4501284810151336230938) (lf 123709890978005) (lf 3195173)) (node (lf 6375858209) (lf 1153027620096835744) (lf 468429893160960036) (lf 92368640737296)) (node (lf 1384489) (lf 647245) (lf 1067481769849749676) (lf 12885450816)) (node (lf 12819243183) (lf 14027448465) (lf 974951) (lf 12819243183)))) (node (node (node (lf 9463472261) (lf 106114751783057) (lf 50583239802900) (lf 8188166236)) (node (lf 46731190509573) (lf 4094009373) (lf 69825364451415) (lf 3178813)) (node (lf 123708011454621) (lf 97926681079912863791333380) (lf 9076870068535266394278) (lf 10469687324)) (node (lf 385069) (lf 7315497029) (lf 17248919785) (lf 15436636262))) (node (node (lf 40133315338245) (lf 3959840787) (lf 15101272277) (lf 9445881518900173848766)) (node (lf 1319061) (lf 69823350956079) (lf 53332622835744) (lf 3244363)) (node (lf 55528894275589) (lf 56630151028807) (lf 15638257893) (lf 15435874339)) (node (lf 1417261) (lf 5436465167) (lf 974899) (lf 125358553464916))) (node (node (lf 9887797121271134789636) (lf 1098981675319574692) (lf 53332555816989) (lf 3227913)) (node (lf 51129505521685) (lf 292768064666468384) (lf 1859683) (lf 3342701)) (node (lf 1026919682631049348) (lf 468414498119122952) (lf 1941739) (lf 105565196386356)) (node (lf 1433647) (lf 53331750412361) (lf 2023603) (lf 126459138850916))) (node (node (lf 2951623176328392572936) (lf 16845873339) (lf 123709890928797) (lf 3211559)) (node (lf 2214830097) (lf 680003) (lf 9003074085041039229124) (lf 109960827043856)) (node (lf 468400752277372964) (lf 12175328519692063703106) (lf 13503584176538450182222) (lf 12885606464)) (node (lf 11745419407) (lf 123709085556881) (lf 7986798679) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ca3f8c3410865 0x99a3f9c3470926 0xabc12ec25d0bae 0x972133c0b702a6) (w 0x18c23fac0b7029a 0x103421b47f78c12 0x187c2e1841c8ff3 0xb2416781bc8ff7)) (q (w 0x16f42e186308593 0x10ec2de84348ffb 0x10ee1558260886b 0x14223ffc3410869) (w 0x147a281c5030ba6 0x18da284c5df0bd2 0x178c31b48018c06 0x9f406a48038bba))) (q (q (w 0x201e07580ef100b 0x16fe2df85cb086d 0x109e21785d5084d 0x107a217c5e30851) (w 0x18243114809881a 0x2f4195842a9017 0x203e2f185d1101b 0x144a341c6e70d05)) (q (w 0x11043b3481189c2 0x2d421448138eca 0x205e37886bc902b 0x20663a7843f0ea5) (w 0x1ef240dc64709ad 0x1eaa40ec7af0882 0x207640e8443087e 0x207e3e484430f59)))) (q (q (q (w 0x1df2410c5c709ed 0x13fa411c77b0882 0x182431648258a9e 0x20a62e1862c904f) (w 0x110c3c0482b8866 0x110c3ee482d8ef6 0x17cc40a482f8f72 0x53c3f181bc902b)) (q (w 0x14ac3ea4831828e 0x20d62fa862e9067 0x20de38a80b50e39 0x109a41cc2230379) (w 0x8c417b483b8646 0x20fe20084dc907b 0x21063ba80b50f8d 0x1b02421c5f50c61))) (q (q (w 0x6bc1bf868f0d9a 0xf141e4882a908b 0xf2611882ee878b 0x1a42415c14704b9) (w 0x1082348c1af0cb2 0x172427b4847881a 0x2b405787669093 0x90c1304837906e)) (q (w 0x21360e681bc9097 0x1d7a427c2d10379 0x1df2428c76b024a 0x1dfa429c7bd024a) (w 0x13da42ac7c9024a 0x45c3c0485789c2 0x183c31848598232 0x21762e5842090b7))))) (q (q (q (q (w 0x16ba347c68f035d 0xea41c9485f8756 0x136c26e83d508a2 0x218e11882f490c3) (w 0x219608b80ad0199 0x219e2a882310335 0x188a3d4c7a9001d 0x188a434c46d053a)) (q (w 0xe4066486b88da 0x116c311486d81fa 0x21c605580cc90df 0x1b8a439c3290a09) (w 0x160440bc37f102e 0x21de098817e90eb 0x42443cc2c105c1 0x1a34376865090f7))) (q (q (w 0x116c216487d8016 0x22060a9826290ff 0x13d2441c6ed0d7d 0xa1431048858b82) (w 0x17f424a8432910f 0x222e08884c09113 0x195a446c28504c1 0x171c27946578cb2)) (q (w 0x91c2f64659883a 0x224609c817e911f 0xbc2449c6090c3d 0xc4c3bd4895858e) (w 0x15d41c948978f06 0xc142db85b1079a 0x16dc0e885ae9133 0x226e2d7857703a3)))) (q (q (q (w 0xb8a44ec6150379 0x814171489f8522 0x228e03980889143 0x187a452c3130839) (w 0x194400548a78ace 0x7d417746518ca6 0xc4c3b641fd83fa 0xa4431146538eca)) (q (w 0x22ae1cf861e9153 0x6f2456c24304bd 0x21f40d748af82de 0x22c60aa88ac90fb) (w 0x22a414885c504a9 0x1a3634681ae9153 0xdfa459c5c109e5 0xa8c0de46bf8d7e))) (q (q (w 0xabc15381bc916b 0x22de3c48717054f 0x107445cc5c30c45 0x22f642e82569177) (w 0x3ba45fc1d304c1 0xc2c21048c180c2 0x193c326800a9187 0x193e14282ec8c9b)) (q (w 0x2272462c2cd0c71 0x122c25e489d8aca 0x23261998504918f 0x232e09c853b0301) (w 0x954466c5c50c45 0x23461168086919f 0x212469c333084d 0x25420f48d5808e)))))) (q (q (q (q (q (w 0x236608184bc91af 0x235246dc1ff0105 0x9f415848d580c2 0x1854168864091bb) (w 0x238602b80cc91bf 0x1c5a471c21305c5 0x170c21948e5853a 0x23a615488b491cf)) (q (w 0xaca475c17304c2 0xc2c21348ed83a6 0x12a4160863091df 0x23ce238862291e3) (w 0x23d612b85c909e9 0x28447bc4711011 0x16dc1d385b091f3 0x23f60ff807291f7))) (q (q (w 0x220613088811169 0x22d621c85c70a25 0x211247fc471083d 0x6f2067c0cf01a2) (w 0x73412e40d18b22 0xab40de490185ee 0xc2c28342a5854a 0x241627085149207)) (q (w 0x23ca354c6f10d51 0x47c17b48f38c12 0x15ec2be8844920f 0x242e2e385169213) (w 0x98a486c4e50a3d 0x243e05880cd0046 0xa92488c22105e9 0x244e17a82f70596)))) (q (q (q (w 0x8840de82a51129 0x189244ac9130456 0x122c26d49158ad6 0x24661fa84da922f) (w 0x5d248ac29f1229 0x2476136891b83ea 0x149a48fc04f10e1 0x9b2490c5790676)) (q (w 0x248e16686390a36 0x98c130827911d9 0x2496056825c91db 0x6f2493c1f505e9) (w 0xbdc16382cb0456 0x5cc136492985e2 0x24b61a085169257 0x242c21c492f89c2))) (q (q (w 0x116c40549318682 0x24d616381bc9267 0x12a449bc5f50fed 0x180c166826c9273) (w 0x24f618584f69277 0x10ca49fc5790a39 0x1eca485c3411216 0x10e24a0c53d0a66)) (q (w 0x7dc42649438682 0x1fe62fc87f8909b 0x1fe24a2c0b50855 0x17a413149478952) (w 0x7ec31c49498ba6 0x2a4a5c2c905ea 0x10c1b146578cae 0x253e11088e8929b))))) (q (q (q (q (w 0x249e165892704d9 0x23162e885cf1189 0x24e24a8c9470fa1 0xb2c4744953856e) (w 0x14624aac2f705ea 0x17f447849578682 0x16342c2817492b3 0x256e301863904da)) (q (w 0xaca427c2d3109d 0x55c131495d836e 0x804136495f8be2 0x24ae302892a92c3) (w 0x190245fc8bf04c5 0x9fc2f649638af2 0x259e203808a92cb 0x23c24b4c4e10a2d))) (q (q (w 0x24ba478c5fd0c12 0x12a43fb492f8bfe 0x25b644e863892d7 0x23fa49fc33b127d) (w 0x6dc15a496f8142 0x179431c49718362 0x25d6012842a92e7 0x17742e780b3019a)) (q (w 0x18ec2c6889c92ef 0xa5c39249798c7e 0xdfc44186aa92f7 0x253c4944883863e) (w 0x8ac17b494f92aa 0x176431f49558552 0x7540ad45d98c7a 0x15842c9463d804e)))) (q (q (q (w 0xd5618283548b27 0x105a1a9c30506a5 0xc0c19c4417860e 0xcd618183348673) (w 0x15da19bc303066d 0x2b421d45778abe 0x15be2ab856e8877 0x5aa0b4c12b02d1)) (q (w 0x4b4120416b8256 0xc8617d83208483 0xd3a18fc2fb063d 0x4a40a0434f85fa) (w 0x160e2ac85828283 0x15fa18ec2fb0639 0x15642c0457f8ab2 0x138e2ad84e28b03))) (q (q (w 0x5120a1c1290285 0x17bc43941458252 0x21ce08a88d48c7f 0x2512464c5ef1191) (w 0x14b449748d58be6 0x1fc62ff87f0925f 0x21823f9c5ff0fe5 0x6d444c48618606)) (q (w 0xf1625283c49133 0x248a4a2c46d11b1 0x156448449238c06 0x250e2ff89429213) (w 0x6ba005c6550015 0x1a2c0d746558d12 0x1a2634c8240835f 0x902345c69b0481))))))) (q (q (q (q (q (q (w 0x1aec1bf42418d3a 0x1a6e35e837e8d33 0xdfa34ec6c106fd 0x1b54271437f8d86) (w 0x1af636984e28d77 0x138a360c6d709c5 0x1bbc37044e38da2 0x195637786548d87)) (q (w 0x138a34cc6ef0d31 0x1bc433b44e38dde 0x1a8637886a08cef 0x1a6a0d7c6f1035d) (w 0x1bc435e469b8de2 0x197e376865e8d7b 0x19e2334c6ed0cd1 0x1bb434046798dda))) (q (q (w 0x1aae37686aa8d03 0x1aea35ac6ed0d69 0x1b9c33d46bb8dda 0x1ab637386ac8cf7) (w 0x1ada34ac6e70d29 0x1b3433646b78dce 0x1abe36686ae8cdb 0x2a364c6cd0d91)) (q (w 0x1b3434e400b8d9a 0x199635286648d3b 0x1a1a338c6a50ce1 0x1a9433046878d4a) (w 0x19be352866e8cc3 0x198a351c6a50d45 0x1a9433946638d4a 0x1a5e35286968ce7)))) (q (q (q (w 0x3a120c6a50481 0xe2400746a58f4a 0xc1e183800e8713 0x3a181c303001d) (w 0x1e8c00746cd8e66 0xbe617c800e8da3 0x3a182c305001d 0xe0c00743098612)) (q (w 0xe3e1c7800e8707 0x3a369c74b001d 0x1e3c00746d58f3a 0x1b863c9800e8daf) (w 0x3a373c779001d 0x1e7c00746ed8f2e 0x1bc63cd800e8ddf 0x3a399c763001d))) (q (q (w 0x1c6400746fd8dfa 0x360068392801f 0x138a1c9c12f0d81 0x4bc35e44e3825e) (w 0x1aee09786ba8d7b 0x23d21e2c5fd0789 0x159c28346c18272 0x116c2f387198c4e)) (q (w 0x1d2e2f784270856 0x94a3b1c13909f5 0x1ec23bcc1391092 0x21f23c7c53d0a72) (w 0xdd23c9c23d0476 0x10043cbc54b0652 0x100419683748f37 0xa3c171479d8a96))))) (q (q (q (q (w 0x1e8e30285228f3f 0xff42d747a582e2 0xacc13048f58ae2 0x25f62f28615117e) (w 0xdca4bfc2c105b9 0x25fa4c0c4010aa2 0xd043b74983851e 0x16142d849858eca)) (q (w 0xd0c32849878a8e 0x262621b84350826 0xc3c02e83e70745 0x1a724c5c56908e6) (w 0x1ee24c6c4a70942 0xdc24c7c7e50626 0x98a4c8c303060a 0x26561218993829a))) (q (q (w 0x265e3dc85370fc9 0x1c524bec5d112f9 0x134a4ccc291052e 0x1db24cdc4b107ea) (w 0x21324cec7650a6e 0x66c0cc826d05a2 0x180c2c285470a12 0x5bc44e484d82e2)) (q (w 0x261c31c851f0ae6 0x153427286010b0a 0x26860b8851e933f 0x153427289a38b0a) (w 0x4e412949a58c06 0x87c1148934934f 0x10b2114c2f705e2 0xac12f49358616)))) (q (q (q (w 0x97431e80ee9353 0x13d42e0861e9357 0x97409884f6935b 0x108c20e80950b8e) (w 0x26c642e8254935f 0x21f60b2816710f9 0x22a4d9c16102fd 0x127425e49b58072)) (q (w 0x26e615b82ec936f 0x113a42dc48f10b5 0x124425e49bb8c1e 0x15e42458636937b) (w 0x4ac094817e937f 0x270e0b5817e9383 0xb8a4e2c3ad00d5 0x2f421442938526))) (q (q (w 0x1fbc00687a8938f 0x272e16186309393 0x21fa4e6c611093a 0x1574310487f812a) (w 0x1a7c15049cf8aae 0x274624d84be8d3f 0xcda4e9c2cd0c81 0x187a1d6c3ad0052)) (q (w 0xaf417049d58aba 0x2766306862293af 0x17cc40649db8516 0x78c0f3862e901b) (w 0xbfc17d841c93bb 0x78c0f3863493bf 0x278e098818093c3 0x279610b86550d25)))))) (q (q (q (q (q (w 0x1b124f3c01b09f5 0x27ae1f689e98d32 0x6c18e86570d61 0x156c27a49ed85f6) (w 0xbbc154897893df 0x17324f8c645059a 0x155c4ea49f384e2 0x27d627085cc93ab)) (q (w 0x27de09581290301 0x19624fcc1c30c4d 0x276232cc5690632 0x22cc30f49fb850e) (w 0x24124fec569072e 0x13d24ffc1e703c2 0xf1c2894a0189c2 0x16da502c3c11407))) (q (q (w 0x13842794a078b0a 0x279e09d89e69413 0x282e1ce83a109f5 0x28362ae85590c59) (w 0x283e15d86111085 0x16ca508c5850bb1 0x10141b74a13880a 0x25a62fb8968942b)) (q (w 0x126425f83bd0c59 0x27be2ab89ee942f 0x28662b581c30c41 0x173250dc2bb05b9) (w 0x1882275c61709d6 0xbc18148b39166 0x287e30e84fa943b 0x288614382b905b9)))) (q (q (q (w 0x7960f181e501f1 0x28662b588851431 0x1b52511c0190301 0x7144fc4a25801a) (w 0x289e2c2864093f3 0x24da514c5f71209 0x5840c14a2b893a 0x28be24e8630945b)) (q (w 0x121a518c2350e1d 0x1caa519c42b0752 0xe6c3fd4a358c8a 0x11b44db4397872e) (w 0x1a7436e856e946f 0x28ee37585809473 0x12f251ec5670b71 0xb2431c4a3f88ca))) (q (q (w 0x290e30586229483 0x29162a285850a3d 0x1a3a50dc2871435 0x147a523c207041a) (w 0x25e2524c58902e6 0x180c16689f10456 0x343764a4b8c8a 0x17ec2c04a4d8fa2)) (q (w 0xaec30886310c66 0x293e34d88450dc6 0x18ca528c40f0839 0x25b2319c6350b76) (w 0x191411582210592 0xaac05d884a8c6b 0x161447d496d8be6 0x19142c286350a8a))))) (q (q (q (q (w 0x29560b1818294a7 0x12f252bc46d0979 0x116c25e4a598c3a 0x29761eb864094b7) (w 0x88611582210379 0x15842b286370fdd 0x29861f4870094bf 0x18e2531c5e504c5)) (q (w 0xa1445d4a658c0e 0x2f40074a67935e 0x182c30f4a698176 0x29b614a82e294d7) (w 0x29be1b9802506d5 0x226a4d4c9a904c1 0x1940774a718b16 0x2ec153826094e7))) (q (q (w 0x275e10589d694eb 0x280a53bc9ff05c1 0x15a42794a03867e 0xf7c4e84a79861e) (w 0x281650284be93a3 0x15bc18f86af0db9 0x107c0e5801b14f7 0x15a418c87fa94fb)) (q (w 0xef41dc85128ff7 0x160a502ca0514ff 0xaf453b4a818dc6 0x22400f808694ef) (w 0x21e0b6826c803f 0x1472541c1c90281 0x268a542c5850a8a 0x15e428a49a38a8e)))) (q (q (q (w 0x188c30385c10c82 0xa443104a878bee 0x2a2e1ea83529513 0x15ba546c4970979) (w 0x1ac0454a8f8db2 0x2a46056826080d7 0x332549c3d506a9 0x240254ac04f0162)) (q (w 0x240632382c90552 0x299a54bc48b0865 0x15cc1644a678626 0x18042c286349533) (w 0x2a76189835e9537 0x10da54fc5710b71 0x12744a24aa1892e 0x2a9602380cc9547))) (q (q (w 0x252e156894b0549 0x2a9e4aa82c905e1 0x1d5a554c4970ff1 0x10da555c74d0a62) (w 0xf741b74aad8bf2 0x1934353831e955f 0x2ace45f815a9563 0x12ea55ac4150859)) (q (w 0x17cc1304ab7892e 0x2aee142880a9573 0x2aea55ec4651015 0x125c25f4abb88da) (w 0x13942804abf8212 0x299e29b8a669583 0x19be1ef866f06fd 0x2582561c5fd0fed)))))))) (q (q (q (q (q (q (q (w 0x58449742038406 0x25cc49d496184da 0x2b160b9859112e7 0x22721e2c3c50795) (w 0x213c2ec863b0406 0x2b1e18984f68797 0x2b2621e83290849 0x22c2565c4010b71)) (q (w 0x2dc4af4acd855e 0x2b3e1898422816f 0x2b4622e848d0979 0x2b4e14a89f905c5) (w 0x136a41ac6091069 0x112c20f4ad58802 0x13942f6444b8892 0x2b6630485cc95af))) (q (q (w 0x2b6e212802d0851 0x277a56ec04d10e1 0x287412e4adf88ca 0x2b8e24b88d895c3) (w 0x10fc40a4ae588da 0x2e41958426902b 0x2ba620384d895cf 0x163c575c3510a39)) (q (w 0x53c12e4aed8c02 0x2bc62c2863695df 0x19c4034af38c02 0x2bd625885d880cf) (w 0xa3c12a4af78b16 0x2bee01c835e95f3 0x1d2a57ec1d702b1 0xca42154aff8652)))) (q (q (q (w 0x2c0e09282f09603 0x12f2519ca330851 0x84c1704b058212 0x2c2608482e0960f) (w 0x1d2a585c32909fd 0x94c12a8131012a 0x2c062f78b00961b 0x2c3e05a8329084d)) (q (w 0x16d2588c10b05c5 0x13c3ce4b1383ee 0xf3c1e885d88f3b 0x2c5e027836c962b) (w 0x94a58cc12509b5 0xfc42db4b1b8522 0x2c7e0988502963b 0x2c3a590c1770aa5))) (q (q (w 0x119420e4b0f8882 0x2c9608482dc9647 0x2bf427f4b27856e 0x17562ea85e70a0a) (w 0x10ca57ec40106e9 0xa4416e4b29892e 0x2cb60b881989657 0xbf43ca85f90871)) (q (w 0x15cc2814b2f85fe 0x2cce0f685829663 0x2cd605a85f304c5 0xb6a59bc2130f3d) (w 0x260a59cc2b7040a 0x17e421949838202 0x90c2f882629677 0x2cfe08482e2967b))))) (q (q (q (q (w 0x2cf25a0c1d502b1 0x12c1b64b43829e 0x29bc1d583388097 0xfd4538433986d6) (w 0x1b82537c6430702 0x1b82538c7c5001a 0x1940754b458162 0x21b41714b478902)) (q (w 0x91412f486d8306 0x86441c4245829e 0x5bc10e819a84bf 0x20e6302826c82df) (w 0xd525a4c40d0871 0x14725a5c36b07ae 0x11241bf4b4d8c02 0x18144474b4f8742))) (q (q (w 0x16143008524911f 0x2d4e017815896a3 0x144c28b81ed02d1 0x2d5e27287a496ab) (w 0x2d6604d80a30cad 0x9525adc4651175 0x182443447938f26 0x2d7e14d862296bb)) (q (w 0x15c5b0c4410199 0xfa408384be96c7 0x2d9e05888be96cb 0x189a5abc54316ad) (w 0x2da614d82530392 0xa944a585e5124d 0x180c166864705e2 0x4a40968b1a924f)))) (q (q (q (w 0x9b25b5c72f1297 0x1d0412185f311d6 0x2c44af48eb8c0a 0x2dbe12186cd16db) (w 0x21a5b8c1cf0325 0x17fc49640878596 0x1ce2496c12f0256 0x10b25b9c737081a)) (q (w 0x2d413082851266 0xc2c5b98b758be6 0x102c5b7873d09ee 0x4bc094812d0b9a) (w 0x18242fa85290486 0x17cc05e899296e7 0x62c427826c96ef 0x90c3a08263117e))) (q (q (w 0x40416e4b798c06 0x18e25bec29716f7 0x180c44082030c8a 0x17cc05e88bf109e) (w 0x1972440c7410486 0x15a4022831d0d52 0x26b4109818109ee 0x116c440873110da)) (q (w 0xc0958427101e 0x14a40978129000e 0x2dcc3a18b790e5a 0x26a4142832b06ae) (w 0x90c4af873d0be6 0x11043668737017a 0x43c52b465d8e6e 0x122c321873b0d53)))))) (q (q (q (q (q (w 0x227438888df12b6 0x5cc3988a75037a 0x154c136851b11d6 0x1d0445f895f109e) (w 0x2f45bc86030486 0x1d0c39b85f30d9a 0x196a28dc65d16e6 0xf0c02285830d86)) (q (w 0x197628a85170426 0x1cfc2fb89c10302 0x1c001812b0a8a 0x14a40d3812f0252) (w 0x1cb2361cb7306ae 0x1cf2361c6c30aa2 0x4bc0948b6f158e 0x146c36187350a52))) (q (q (w 0x203e4d486cc8d87 0x3f409284bd0e75 0x27c4322894f0916 0x23a438881f508e2) (w 0x146c30187410556 0x1b0c39882431276 0x2c0a28dcb730e86 0x1ce4554873b0c8e)) (q (w 0x248c0ba486d859a 0x1744322893b03fa 0x1cc4121851b101e 0x146e5b987430d86) (w 0x63c474864505dd 0xb3449d851b02da 0x2dcc3a186c30e62 0x264a28dc2430e82)))) (q (q (q (w 0x90c2e786cd0162 0x1fe42458a868d87 0x251c388874308e2 0x9a40b6852b054e) (w 0x2cb40cc82850e7e 0x534026873704ba 0x1b3439c8b770162 0x146c12187410256)) (q (w 0x1b0e3618b6f0e7a 0xb72407c0b10d99 0x840cc4881852e 0x103456c48df829a) (w 0x4bc09685f30e6e 0x264e50e8b7491d7 0xaac38888f30e6e 0x180c3a182630bba))) (q (q (w 0x90c2e78261050a 0x42440e890e93e3 0x25fc3ff87f901fa 0x1cc412186cd0952) (w 0x1ce4301874313e2 0x90c2e78261050a 0x1d0a4f8c6050e7e 0x17e415b82d312d6)) (q (w 0x2036220880c950f 0x24bc39a89470e6e 0x1fe439b4ac78256 0x4ac4978735101a) (w 0x9b40b9873f0d9a 0x1ce45b7873d150e 0x191c39d4ad98486 0x2b6424584970bb2))))) (q (q (q (q (w 0x1cfc56387430406 0x90c543826d02e6 0x1b345b7873d0e72 0x24b432e4ad993e2) (w 0x2b6439889c10302 0x1c001812b158e 0x1b340d3812f0252 0x9b40b9873f0bf2)) (q (w 0x2dbc39e8539150e 0x90c361872d0e72 0x122c21b400793e2 0x10da32ec5f90c82) (w 0x19743a18ac78952 0x2a1c00385e30816 0x1ce42fc82430406 0x5cc486400793e2))) (q (q (w 0x1e4078006921b 0x1ce24f8ca130e69 0x116c4534a138bf2 0x1cec1948ac909fe) (w 0x102c20684950e6e 0x1d0c30485cd0c5a 0x4bc09685790b0a 0x55c3664a8789ca)) (q (w 0x173420687370c7e 0x284c097812d0c0e 0x146c29c873d09ca 0x14cc39f853d0e6a) (w 0x1cea564c6c30e5a 0x1d0c4018643092e 0x173421986090916 0xcec56485ed0816)))) (q (q (q (w 0x4bc0968a870a3a 0x1cfc2728a130c0a 0x1ce429e87350a66 0x1cb429c873d0be2) (w 0x200e121851b0d86 0x22246cc46711b1 0x27c2509c4070246 0x4ac28a892d0af2)) (q (w 0x2afc39d412b825e 0x16c42d9864307ba 0x1d0c095873f0b0a 0x81410988f10dea) (w 0x21b43a1412b8bf2 0x212c2f988eb0e6e 0x159c095873111d2 0x203c39c84f50bf2))) (q (q (w 0x4a43a08b6f0e7a 0x2704003851b025e 0x1e361872d1006 0x1b32095c829086d) (w 0x17ac131451b801a 0x1bd61cf835c8d87 0x652401c9c10e59 0x122c2ec480f828e)) (q (w 0xeac19a48298af2 0x4b420685cc90db 0x125431648eb825e 0x15bc310492d8c12) (w 0x17c4151824493e3 0x23a41648910848b 0x1c42488caa712aa 0x2540578259053a))))))) (q (q (q (q (q (q (w 0x1c3978129025a 0x13d42b4831c92ab 0x4bc094800309ee 0x14e45b1872c950f) (w 0x29c33586ad150e 0x1cc4388811704ae 0xc0968291053a 0x1c39781290012)) (q (w 0x94c39a873712aa 0x1cd42208b010e7a 0x1c3978129025a 0x218a356c73712aa) (w 0xf5c1a94a87859a 0x66a564c51f154f 0x1cfc0b882310a8e 0x1b3402684970ffe))) (q (q (w 0x134066843f0e76 0x270402182168e77 0x69c0d0853d13ee 0x68439d872c8343) (w 0x68639881170d9a 0x1c44053866b0d2a 0x252c12b8253053a 0x2400189550d5a)) (q (w 0x173420587370252 0x4b409780070e5e 0x1ab60038b6a834f 0x1d04241847b0a35) (w 0x252e56487a48e77 0x25564cf8a99130d 0xfc427c873b11dd 0x16144c385b70ace)))) (q (q (q (w 0x2c0439e852b0e7e 0x1104294812f0252 0x18243a182310c8a 0x4b4129829d0e22) (w 0x1cc4003872f0252 0x162c58e412f8d5a 0x18fc0a886cc89f3 0x161439f852b0e7a)) (q (w 0x18fe29485e70b6e 0x13e431f83fb0a35 0x14a43a082310c8a 0x25412b451b882a) (w 0x1ab4398851b025e 0x1c3978129025a 0x2902097c6090e86 0x139427f85730c8a))) (q (q (w 0x18042c285ef0652 0x14cc29c873f0e7a 0x4bc39686ad0e62 0x18243a186070e82) (w 0x19144aa412f8a52 0x1cb439e87311536 0x14f429b86ad0e7e 0x4bc39a87410a62)) (q (w 0x200a097c6090e86 0xbb439a820516c6 0x19ac34a82cd0342 0x2400180a7022e) (w 0x1ab439886090e86 0x1c441428257012a 0x4b40948253053a 0x69c09780070e5e))))) (q (q (q (q (w 0x24e43a140038e6e 0x9b2004c2b7059a 0x1914178412f848e 0x23ac30480090e86) (w 0x2841428711022e 0x1ab412b82530e62 0x1c3978129025a 0xcec5ab40038006)) (q (w 0x26221883e800f 0x23ba094c44311c1 0xf3c26e412d812a 0x69e24a84bc8343) (w 0x146e200843d09b9 0x285c1dc85c31111 0x1a56302890c8c7f 0x17a421a89210255))) (q (q (w 0x1ab624a860504da 0xbda001c5f90005 0x14ac4b446cd8242 0xe00187388e23) (w 0x136a396c02f0669 0xe4a397c123080e 0xc0435d43938602 0x138e18084e28d77)) (q (w 0x2d12180c3010d79 0x10f43cd46bd816a 0x1cd6321899a8e63 0x268a39bc52b1451) (w 0x17c456647398c02 0x1cf6221879c8e77 0x5ba39fc5f3138d 0x4745a3416f8a8e)))) (q (q (q (w 0x1d0e2ab8b4e8e83 0x1fea3cdc52b1401 0x4144eb479d88de 0x200e1c68a6e8ff7) (w 0x29d241fc60114a5 0x191448848e18be6 0x23be3028ac491d7 0x249a45ac5ff1169)) (q (w 0x17e45a4490d822e 0x24860e08a189223 0x4aa1e5c6030795 0x1804513412b8bfa) (w 0x1ab62fc86ac924f 0x148629085db0a49 0x20fa292c5fd1259 0x11bc32c483f870e))) (q (q (w 0x23be16988ee8cb3 0xe5a496c39913f9 0x14e43ef439788de 0x4e427b49558a66) (w 0x2504555496989c2 0x25a62958968930f 0x95a4cdc9ff02fd 0xc558499f827e)) (q (w 0x27063218ae89347 0x144a4e3c6c90db9 0x27de27089d78682 0x10cc1ae840b1269) (w 0x27f63f18a24926b 0x2866200843d09a5 0x10f423f811f09b9 0x1d72512c6490802)))))) (q (q (q (q (q (w 0x22ac20e4a278a72 0x199c0524a2988de 0x512520c0030c9a 0x83c1f74a538382) (w 0x29d60588aa494df 0x2d42f98ab31669 0x10fc09280cc9533 0x2aae1218b76954b)) (q (w 0x28de38d8a370f71 0x1302558c92f0e49 0x11b41f48ab3821a 0xc0c243842c958b) (w 0x1f4a564c383071e 0x28da566c49d092e 0x1edc38d88eb0206 0x1f444754a378556))) (q (q (w 0x1c9256ccacd092e 0x1c7c47487ff02de 0x2b644a282ab0e52 0x31c0628441146e) (w 0x28de52b872882df 0x17cc05a816f1095 0x2b6656684bc82df 0x5be0b78aab0de1)) (q (w 0x10aa564c3071591 0x17cc13085eb0606 0x5be0b78aab016a 0x2b22574ca570e3d) (w 0x17cc555816f0556 0x41c379416f816a 0x15840684ac98206 0x1bf2068c6010a4e)))) (q (q (q (w 0x135a581c70d001a 0x120426c41a18342 0xcac0254b1d87fa 0x183c24f862c8097) (w 0x2cb635c834e8c1f 0x2d1625f83990979 0x2422067c003019d 0xc43e49098006)) (q (w 0x1936001864c90fb 0x194232bc0030cad 0xc00546518006 0x1a3e001868e8017) (w 0x1a32348c0030d21 0xc32a468d8006 0x6be00181ae8cab 0x293a4c4c0031311))) (q (q (w 0xc4224a4f8006 0x291e0018a46908b 0x27b24f2c00313c9 0xc3c949ed8006) (w 0xe0018b588f27 0x21125a3c4510965 0xc3c2794b4987be 0xb045924b4f908a)) (q (w 0x2dae005868e96b3 0x21125b7c3450a2d 0x2d145b9c9eb0422 0x150c28f4b79897e) (w 0x1d425bfc4e502e2 0x16ca5c0c7cb0272 0x196a5c1c1d7039a 0x1a040b4465b8c9a))))) (q (q (q (q (w 0x343784b858d1a 0x195c1bf4b878fb6 0x241e15289069713 0x2e2e2fa85f70fd5) (w 0x11d634c86cb08e9 0x171430482550ee9 0xcf421946cb8c46 0x1afa5c6c5f5094a)) (q (w 0x216a5c7c493091a 0x79c2c04b918bfa 0x11c405088ce9727 0x2e5e4278640972b) (w 0xcd4012802d0199 0x2e6e2328b049733 0xcac0598441084d 0x109c010836c973b))) (q (q (w 0x2f42164b9f8656 0x8c43ad4ba18be6 0x16ba5d2c5391747 0x2e9e2af85610802) (w 0xe1c27f872d0a01 0x2e8a396c5630abe 0x18145bf4ba98a7a 0x2eae232841e96ff)) (q (w 0x157c2f785411615 0x2b345614b0b8ac6 0x2eb615b82cd0fde 0x1fba5d7c4951585) (w 0x1f4415b82cd1272 0x13fc1188b529763 0x157c0da85ef0a02 0x2e943f185290ac6)))) (q (q (q (w 0x2ed628187e29767 0x6124d0c6051341 0x14fc28f4bb78086 0x2eee09c81849773) (w 0x98457085eb11a9 0x1ca25dec5f3016a 0x2f0647b8bbf815a 0x2f0e35f86b5069d)) (q (w 0x26a25e0c0951781 0x1f124d4c5cf0bbe 0x2e8a5e0c0b51782 0x17bc27f4ba38a66) (w 0x2f162b1855f0652 0x2c0c1028bb70f6d 0xe1c1c8838d046a 0x157c2b185010262))) (q (q (w 0x43423384c0976f 0xe345c38729178f 0x21943e28391070e 0x2e9c5e2836706d2) (w 0x16bc5a983dd176e 0x15840da84ff0a02 0x2c0c3ad85630abe 0xe1c1c8838d046a)) (q (w 0xd8c098890286d3 0xfa42b1855f030a 0xd0452648658086 0x4c4283830b06be) (w 0xe441c68387030a 0x1edc02185630abe 0x1d6c10283690a96 0xe441c682351606))))))))) (q (q (q (q (q (q (q (q (w 0x1eda1b4cba3070e 0x212a432c32910ca 0x1f142328423012a 0x14041858b5310ca) (w 0x16a41748b8709fe 0x6d410283690c92 0x2c0c3ad85630abe 0xe1c1c8838d046a)) (q (w 0x127425d42e99746 0x2e9c1ee8b8708ca 0xe1c2b0854b0b5e 0xda62af8391071a) (w 0x60c432c16104d9 0x1fbc1b487b70086 0xda62b085650c72 0x944281830b0845))) (q (q (w 0x202c432817f0262 0x16a45c387ef08ca 0x1f141b486490c8a 0x175c2f885ef0ee6) (w 0x2c0c5d182e90b9e 0xe341c38205046a 0x1d6c5d8855f0722 0x180c31c42e98fc6)) (q (w 0x15942b08bb106d3 0x2932432c6450847 0x240e1c3838d0722 0x9b2557c33b155d) (w 0x2f041314ba382ea 0x2dd43e24ba78486 0xbc4d4828511e6 0x10ec3948ba702b6)))) (q (q (q (w 0x90c48e85cf0bba 0x139c2858bb1036a 0x240c43287ef05d2 0x26a64068a9891e7) (w 0xd0412b841313d9 0x1fe421a85bf086e 0xe7c0bf81670952 0x14bc10289690f36)) (q (w 0x240c43287ef0bf6 0x1dcc3ad82e90272 0x2cc55242e991e6 0xba611882e890cb) (w 0x332479c4b30c81 0x180431c49038166 0x2cb632b8b2c974f 0x149c5dbc33b0869))) (q (q (w 0x10c5dd4bc98c0a 0x151429f87b713fa 0xe441c683870a52 0x1f8c2e785009777) (w 0x58409881390a3e 0x2ea40218183030a 0x8d4581855f040a 0xba43f482310eb6)) (q (w 0xe1c1c683910ac6 0x2d4c27f4ba98ac2 0x157c0da8b538a02 0x181428f4bcb8ac6) (w 0xba43f485610ac6 0x140c19686a4979b 0x5fc09881390fc6 0x157c1028bcd02c2))))) (q (q (q (q (w 0x2ea43db82310eb6 0x2f3619d89109753 0x1f145e585cf0a3a 0x2ea45d28bb30fc6) (w 0x1fa412482310fa2 0x2e962b0856305d2 0x2c0a5d4c4130b99 0xe1c10282351776)) (q (w 0xba43f48391071a 0x1fba5d2c75b174a 0x10d424584a90c82 0x2e961188ba49767) (w 0x8d458180430305 0xe341c382050f6e 0x14a43ad81610722 0x1dcc121883902e2))) (q (q (w 0xba43f48bb1174a 0xe1e17487e90a8a 0xe1c28e833b1765 0x15842b286050fa2) (w 0xba43f48bb10ac6 0xe1e16082da85d3 0x10342f685f30f89 0x17b62b185650816)) (q (w 0x2c0e3c488f10fa1 0x101c2d786430fde 0xba411b85610abe 0x14725d2c1b9036a) (w 0x2ec62b085630c0a 0x157c18583131769 0x2ed615b8b089767 0x17b25ddc38d06a5)))) (q (q (q (w 0x21ea5e5c7730486 0x1e245d287db040a 0x2f2a5e7c7ef05d2 0x1f8c29c817f0272) (w 0x10cc20687c51616 0xe342fc849706a6 0x180428f81610676 0xb8a5e5c5610ac6)) (q (w 0x2f2c3e84bd1852e 0x2e943ed8bb1179e 0x2f425d2c75b040a 0x4041748789040a) (w 0x2a661218a989763 0x22cc520808f09d5 0x25412e828508e2 0x1f141898421083a))) (q (q (w 0x1dcc12185ed166a 0x4c400a8139007a 0x149c0b0817f0306 0x18143e885f91776) (w 0x8143d085630ac2 0x15143db85290eb6 0x2e965d2853f0fc6 0x20c42804bbb8a8e)) (q (w 0x157c0dd81b90fc6 0x15844d048318ac6 0x2efc12e49a18ac6 0x2eec4d04bbf8ee6) (w 0x8cc3864ba5974a 0x2a4414887729777 0x177c2e7810b0e52 0x1e2410282e1050a)))))) (q (q (q (q (q (w 0x8145dd82db05d2 0x1e2416082e90f12 0x24f42164a9185d2 0x2eee22d841c927b) (w 0x2a4654886030fdd 0x2f2e17482910f11 0x16bc38683dd1115 0x1e242af85610466)) (q (w 0xb043c4488b85d2 0x190c31c4bcf85d2 0x159415b8bcf0fde 0xa4416d4bd18ac2) (w 0xba43c4820517a2 0x1e241028b0897a3 0x2c265e887db05d2 0xadc5e788f30fdd))) (q (q (w 0x15842b28bd11612 0x2c265488391071a 0x2ce61748b390f11 0x2ce45e7c24304d9) (w 0x2a4658487731522 0x20c63f185f11061 0xa5c39487f50d49 0xa143b982e90f12)) (q (w 0x13d2548cb091522 0x1eda584c1c70396 0x14ac29887e3178a 0x2f162eb826c9673) (w 0x2f4611d823d10f9 0x2ed25e9c2e91605 0x2ed61748789040a 0x19041c8838d0965)))) (q (q (q (w 0x15842b284b7176a 0x2f4c3f78bb58c06 0x2f5e32185ae97ab 0x2f662af8561080e) (w 0x1fbc5ec8bd50fb5 0x6d4548823717a6 0x112548c2e90372 0x118430f465b8cb6)) (q (w 0x16a45484bd58c16 0xa4414b8bbe97b3 0x2efe10282db050a 0x15842b282b706d1) (w 0x18dc245843486d3 0xd042b085650c06 0x1edc5d287e90fa2 0x2f6e5ec8a910a96))) (q (q (w 0x1f1423f8bb10e51 0x24397848b0ff2 0xba43c481230886 0x6d411b85530fa2) (w 0x8de1748ba50372 0xba43c48369177d 0x2a4411b81911763 0x2f6c5da87db17b2)) (q (w 0x8de16a826c8323 0x1ca43e280e11011 0x98404a80ad016a 0x81417082db050a) (w 0xb043e882e90f12 0x1fbc17487890b9e 0x6ec0dc82370322 0xe1a070c19105d2))))) (q (q (q (q (w 0xba43c482050522 0x3843b981910fde 0x146431587fe81c3 0xc2c1a0835f02f6) (w 0x1f8c2a585070f6e 0x94c16d81310272 0x1d6c12187730522 0x14a410285630abe)) (q (w 0x2e943f485fb1522 0x6443f782e90f12 0x3842eb82390fa2 0x8de08282e28323) (w 0x1c341748789040a 0x1dca0c8c1910466 0x3840c882910486 0x5d2070c2e90f12))) (q (q (w 0x61c280418d831a 0x125c4854191831e 0x14c42fb80e102c2 0x64216acba50fd2) (w 0x64607085630abe 0xe1e24586431001 0x159428b85c70866 0x17dc07081610ac2)) (q (w 0x2e943f483410a62 0x1edc3e882d50fb6 0x145c2e0895885ab 0x17dc07081610682) (w 0xba43c482d50fde 0x2e943f487b70a62 0x20062f7819085ab 0x38216ac2d50fa1)))) (q (q (q (w 0x2a460dc8ba502ea 0x10f4388833b1301 0xb540dc818d02c2 0x1f8c5d287e901c2) (w 0x1baa5daca911002 0x2f662c18bbf8d22 0xb841378b0903de 0x1554386811105c6)) (q (w 0x24141e184e1040a 0x2ed43ed87110bee 0x63c59c82e90f12 0x1fa454888010fc6) (w 0x2ed60708161174a 0x2ed25edc44105a9 0xb7a5daca910466 0xe843158909050e))) (q (q (w 0x130425f81c90892 0xc2c1ee84f709e6 0x2f6c088837106e6 0x6e40c682050f42) (w 0x1c4419d84e105aa 0x1e2448282330e1a 0x63c59c85f705d2 0x20043f180e102c2)) (q (w 0x2a445d287e9176a 0x1f6c21e89808c57 0x1f8c388833b0c56 0x58416a8a911002) (w 0x1fa40dc80e1031a 0x26040ba42d5974a 0x5843f487110676 0x6e45d280e1031a))))))) (q (q (q (q (q (q (w 0x63c0c385028c57 0x1f441a087b69003 0x2ec25dac4431523 0x14cc0bf81310c86) (w 0x1fbc0708161040a 0x2ec65d287e917a6 0xda406684c70c81 0xb6c04a80fd056e)) (q (w 0x1034148842105c6 0x1e2410285610aca 0x1fbc0dc818d05d2 0xb543e28ba517a6) (w 0x200418581910b9e 0x157c0708bb10eb6 0x63c41887730fa2 0x1f8c0708bb10eb6))) (q (q (w 0x2ed43158a908323 0x3840b081910e22 0x6463ed8ba50fd2 0x3840dc818f02e9) (w 0x4c412944c7974a 0x188c5ad85c51766 0x17c43b984650522 0x1f143db84c70e5a)) (q (w 0xba43c4819105aa 0x145c1a58882898f 0xe7c2e0860b1346 0x188c313801b0136) (w 0x155414888cf16b6 0x17dc07081610f42 0xd5c2738ba50fd2 0x11941748789098e)))) (q (q (q (w 0xd2e0c882d50f8a 0x17c43ad88770a01 0x8142b1855f1062 0x18ae27380e102c2) (w 0x152c315834b0ee5 0xa445ad434b898e 0x20c440087730616 0x152c1a585330eb6)) (q (w 0x3842af84e7098e 0xb543e28ba50fd2 0xd2e17487890322 0x1f142d684651115) (w 0xc2c1b7819105aa 0x8145e58b3e898f 0x16b617487890322 0xba43c481090321))) (q (q (w 0x6e40c684c68c57 0xd2c3f187110676 0x63c0b08ba50fd2 0x211c3e8418d81c2) (w 0x25416a87c5031a 0x61c2d6877304ba 0x1194567418d81c2 0x97404a818d0f6e)) (q (w 0xd2c3f182d50f8a 0x61c2d687730322 0x18ac171418d81c2 0x1e24102818d050a) (w 0x2e940dc817505d2 0x182431040e181c2 0x63e22e8908831b 0x1ca20c8c3370849))))) (q (q (q (q (w 0x125425d42d588da 0xcde15b8a2a85d3 0x1ffa1a5c46514cd 0x2a0c27944c7892a) (w 0xb5440545ad89ee 0x94a16ac2850556 0x17b421b462b8476 0x18b2396c2430c0a)) (q (w 0x2942400c4990af6 0x1b62418c31308c2 0x21f428b48778caa 0x268e4f483ee9117) (w 0x27a609d831b09ed 0x2a0e0b3834d0e21 0x1352548cb0b0fc5 0x112430f44038806))) (q (q (w 0xa243104b0b8c16 0x191c2114b3f8c1a 0xeec1e0835c8847 0xafc15d868e974b) (w 0x159430189d29763 0x2a443db49d38ac2 0x28a62068a289523 0x494070864905e9)) (q (w 0x254e58187d112a6 0x1f6a581c025084d 0x2ddc3e2495392a6 0x254612189510d4a) (w 0xd4c3f4826901a1 0x6d430189430cba 0xe340dd85610aca 0x110c3db87ef0ac6)))) (q (q (q (w 0x34621f87c5081a 0x15842b283870ff1 0x243c08c82b2870f 0xe1c3e285f304c2) (w 0x2f040dd81b50d4a 0x1fbc3ed80d10486 0x1fbc3ed842312a6 0x13142da40d192a6)) (q (w 0x157c2b0864314be 0x1fbc30187ef01c2 0x16d2159c7db12a6 0x84c3868643080e) (w 0xe1e070855f0ac2 0xb6c1b4c64306d1 0xb721c3c291070e 0x2b7435244c5820a))) (q (q (w 0xda416e4a5f8232 0x1d6c52f87290202 0x1dcc3c48291070e 0x3444a987ef0fb6) (w 0x1fbc3ed84230566 0x1c32068c7d112a6 0xf7420284bf0222 0x81c5bc42b381a2)) (q (w 0x21ec0848a051722 0x17e43d085550582 0x1f8c2708357141e 0x16cc2a287e90a96) (w 0x38406884950566 0xda63ad855f0ac2 0x8341038b451691 0x21ec0848abf1722)))))) (q (q (q (q (q (w 0x283c3d085550582 0xda43db80d1092a 0x2e8a1b4c75b0fde 0xb54396884b0b9e) (w 0x6e41218bad1782 0x1e2406884950bf2 0x16ca0dcc7ef06d2 0x25443f742b38566)) (q (w 0x170428a41b98372 0x15842a882b285ab 0x2112159c0e10abe 0x27845a28369877a) (w 0x2afc3198b91051a 0xb045ac887b0212 0x17e43d08555141e 0x1dcc06887ef092a))) (q (q (w 0x2e7435243878372 0x202c22d84650f8a 0x34407082ed050a 0x3f408b8a368847) (w 0x108e06887ef0846 0x2bc3528061100d 0x202c232845b0f8a 0x4841768285056a)) (q (w 0x108c3db8b650e1a 0x3841c881bb036a 0x6e43f780d1092a 0x3445d683870f12) (w 0x23ca070c3870f12 0xe342b08565056e 0x12dc07086030722 0x117442241b581a2)))) (q (q (q (w 0x2d1410682071442 0x2afc1dc82e1097a 0x90c2f684330212 0x180c2fc87a10aaa) (w 0x2caa0dcc0d1092e 0x6e40ddc7730212 0x1e2406880e10eb6 0xacc3db41b9836a)) (q (w 0x17b439c87e90fe2 0x125c30185630486 0x6e43c480d101c2 0x3443c481b50376) (w 0x6d425989d2836b 0x34425b8391071a 0x7bc28a40e181c2 0x59c5b741b583d2))) (q (q (w 0x6ee1f188448373 0x17c442542b38ff6 0xe361ee836c870f 0x2c1a1c8c3131041) (w 0x3843e844238222 0x1556051865081c3 0x3463e88aa901a1 0x1fa429c853d1521)) (q (w 0x14a406887c51672 0x26843ad455f81c2 0x1f1459c87e90abe 0x346070852901a2) (w 0xd3c01980370305 0x1afc35a891101c3 0x740c2455f965e 0xb8406e82da8ac3))))) (q (q (q (q (w 0x6b434485cc8ac7 0xf0c41345658aba 0x15922f6c4a50866 0x118452145658ab6) (w 0xdfc418834e8d13 0x15ac31046a58d72 0x6140f0816a8e1b 0xdc0c047298302)) (q (w 0x1d6e24b87528e5b 0x27c2307c5f90c1d 0x1a6442286d90c1a 0x1834310477388c2) (w 0x60c0cf816a8f13 0x1e863948a53028a 0xae416e827301f1 0x9ce1038a4700e2))) (q (q (w 0x1ede0c08a530305 0xdfa005c00b0d15 0x127c25286091452 0x19fc28987288d17) (w 0x78442281af078e 0x1c3233fc181030a 0x10041b547c5852a 0x263c3f587d18a8a)) (q (w 0xc4c273830b105e 0x1f8e15789aa8fb7 0x1fa605682ab1355 0x118442282870ee5) (w 0x208614387888fdf 0x21ee18a833d1711 0x2112479c0ad1119 0x15824a8c34702ca)))) (q (q (q (w 0x15041b74561802e 0x1c3c3f58053080a 0x1fa24a9c7e50f72 0x4c51147e9822e) (w 0x4c00c81849343 0xcf44d1836293a7 0x15742ad85cc93e3 0x288e104868c941f)) (q (w 0x28de099828d04b5 0x6124e5c6111395 0x152c1b54a43838a 0x24a2529c4430802) (w 0x1a04394492981a2 0x297e0c0868d12a2 0x1846308826f0c61 0x2d32548c40d1755))) (q (q (w 0x2cae29f858509ca 0xe4a59cc2bd05b5 0x2dbe19e83410d3a 0x220c353834709c5) (w 0x186c2e68b6f063e 0xa444e744e3873a 0x34442746a78f0e 0x11bc23086be909f)) (q (w 0x83e1078a2296df 0x1fb4393890d0f0d 0x1e0a511c0d10fb2 0x3443ea8723121a) (w 0x78432d818096ef 0x2cbc328868d041e 0x18ae144862a841f 0x6a413a89f502d5)))))))) (q (q (q (q (q (q (q (w 0xae415e868c84eb 0x183414586248cb7 0x1e1441687d093eb 0x5fa5bcc7810ef6) (w 0x2e46597887d041e 0xa4a5d5c2510c4d 0x1a1c0b54293841a 0x2eb619e834106fe)) (q (w 0x21ea5d9c39f0c4d 0x10e443dc30d0686 0x2b525dac09b081a 0x12845da4bc18886) (w 0x10e4019872c976b 0x12841bf80030e5b 0x2d025e5c40d094e 0x21f428a4b41804e))) (q (q (w 0x2dde5bb87e497a7 0xa66099829904b5 0x1d0c5edc23d0cad 0x108436082570636) (w 0x10342538139083e 0x16145d34743965e 0x28dc3268a8e97bb 0x95411e825b026e)) (q (w 0xf45238a54951f 0x2956441869d108a 0x29545efc3c10871 0x171411d8621151e) (w 0x96c12a89cf026e 0x29562fc8291146e 0xdfa547c4a91445 0x195c5478be1894e)))) (q (q (q (w 0x7ca547cb2f047a 0x10e20bdc17d02f6 0x7ce507825509c6 0x11944b785f9151e) (w 0x112c20f846f14aa 0x138e2068b2f0842 0xd840c1820907dd 0xd0c01e86c702c6)) (q (w 0x2f7c441869b108a 0x2cbc11d824b139e 0x7cc2fc872d0266 0x11bc23285f909c6) (w 0x2cbc210844b083e 0x26e441a4163881a 0x1f643c38a23024a 0x297c33f41f38ab2))) (q (q (w 0xa6c10281e103e6 0x6142e4823b050a 0x5c12b825b0302 0x29540b18001026e) (w 0x1084225846508de 0x25bc59785f9083e 0xe7c5e54163881a 0x171420d86250aae)) (q (w 0x7ce597824f049a 0x92e2378b2f1795 0x9340f9841d139e 0x58c20685f9049e) (w 0x283c5978bb483e7 0x16145dc424d881a 0x18ea271c60109ca 0x10e233fc603059a))))) (q (q (q (q (w 0xa2414d8b91069e 0xe7c2fc8bab04a6 0x1ae4126831f06ee 0x28c59780030d62) (w 0x10340f98a0f0136 0x9360b1841b0bf2 0x2f7c0518bb51105 0x10345078b2f063f)) (q (w 0x1cb412886891766 0x10340f9841b049a 0x9363fc81630bf2 0x1b1e597800317c1) (w 0x29561a1803d06bd 0x1dce23782070ee5 0x297e16d80f705c5 0x1aec36d47738ee6))) (q (q (w 0x1dca36dc5cd0ade 0x10345078b2f094e 0x44c07c4a8f8bf2 0x2114069820903c6) (w 0x60c35d85cd0c1a 0xcc01b834d006a 0xdfc33986710872 0x2cbc5b78a0f165e)) (q (w 0x11942fc840d141e 0x2a3c253846f0892 0x92c09982510d8e 0x93420e844908de) (w 0x58c04d81f3141e 0x10344b787f90bf2 0x1cb45e5874281a7 0x34c09c865913de)))) (q (q (q (w 0x1fe4597840d0bf2 0x58e2538b6e81a7 0x10e44a1835b0f41 0x8261a1843883e7) (w 0x936000824b9106 0x92e0008bdf0495 0x220c33e868503e5 0x6c4c6824b03e7)) (q (w 0x1cb2128c4a1094e 0x23c0058b3d0262 0x2cbc0d68a0f0fc2 0x14fc27f41ad812a) (w 0x6c43d8b2c86b7 0x49448082f08ce3 0x13941ad46bb81a2 0xb2606882c886b7))) (q (q (w 0x21820dec0d10379 0x344153474381a2 0x218606888e8854f 0x226a152c0d10549) (w 0x344489487b81a2 0x23a6068894e9137 0x32426c0d11099 0x344114400d81a2)) (q (w 0x18d606886348453 0x2402470c0d111c1 0x344110490181a2 0x23ae06888ea8443) (w 0x2252489c0d11535 0x3441e5489581a2 0x2436068890c8797 0x241a12fc0d104bd)))))) (q (q (q (q (q (w 0x3445cb490781a2 0x34606888ae929f 0x67c4fc81c71385 0x1ae435086870542) (w 0x67e21c834f0d66 0x71e335867b0289 0x3e20d6c1ad0ee1 0x189c06dc0db01ba)) (q (w 0x2944fa865503c6 0x19d433e81c10cda 0xd401b87b70306 0x1439684390066) (w 0x18340cf8626806b 0x23c35983010b9a 0x10e4338834f0132 0x944186839f006a))) (q (q (w 0x6c0d684a70942 0x2cbc2fc840d0836 0x1a6201ac0d30ff2 0x6b406ec66717be) (w 0x2cbc0028001014a 0x90c05b86e6833f 0x10ec39540b78e2e 0x2ddc2f882431496)) (q (w 0x1be2180cb77016e 0x1dac42887751382 0x10e45e180430602 0x2cbc511845b0f42) (w 0x4c00c87288cd7 0x2dbc33c86810cd6 0x67c25484a71446 0x1074238844908de)))) (q (q (q (w 0x34c2fc840d006a 0x2aa43fc848b165e 0xbd40fd8860806b 0x176432381250d76) (w 0x2232335c64703f7 0x1894338c2390be2 0x15743b88a0f0fc2 0x10ec39346258aae)) (q (w 0x19d611c85f108e2 0x6c59789431105 0x2de05b87828cfb 0x1e0c1218b6d0dcd) (w 0x49454a87a88d43 0x292c3ee882f0f72 0x190c5e046a18d42 0x21443ba87650f6f))) (q (q (w 0x94418686a10ed6 0x122c59780d30bf2 0x11c420e8aa90ff2 0x1a863fc84a9081a) (w 0x1cac446c2ab1095 0x45c0928720915f 0x2236446872093eb 0x27d40fdc90103f5)) (q (w 0x17c4457888d0c8e 0x2472446cb77016e 0xb3433f82f50bca 0x21443ba86470c06) (w 0x2236446876b0ebe 0x22324fcc64911d1 0x122c06986a10952 0x142c04a81770ff2))))) (q (q (q (q (w 0x20b201acaa9006a 0x1892350c0cd1286 0x283c3f087870cea 0x17e420680350ee2) (w 0x2da01ac09501a6 0x1d7c01a840d11fe 0x10ec39040b781a6 0x1dac2f8824311ee)) (q (w 0x2a4405b80d30faa 0x2c40074625806a 0x1dd448687148ceb 0x34c31288f70602) (w 0x2a4405b87f90916 0x343994035806a 0xc062f8843a816f 0xd63fc84a90069))) (q (q (w 0x1074313839f04a1 0x27c2388297035a 0x34c3fc85f9081a 0x2eca0d6c035165e) (w 0x17c41308251050a 0x25459787230486 0x22361c387d48c4b 0x19843d087fb0089)) (q (w 0x1ae433b81af0d0e 0x292330c34f0d66 0x71e002872d038e 0x1ec4221891f0da9) (w 0x18944468119070e 0x294c3b64387812a 0x142c1c389850ed6 0x10e419d81c70cc2)))) (q (q (q (w 0xe7c3138285052a 0x1fe42fc8251061a 0x6b45548b2f01a6 0x107400d830b13f6) (w 0x1fe4253840d006a 0x90c5b6800e838f 0x83452f42518e46 0x143c1c943878ee6)) (q (w 0x291c0a285cd02fe 0xe1c14382950c36 0xf045b7869d0cf2 0x1034520808f0872) (w 0xd459780d30bf2 0x51623787f90892 0x81c10684a70fdd 0x67c0a289d3070f))) (q (q (w 0x10340e3844908de 0x2cbc06987f90bf2 0x273a0a2c1ad006a 0x1dc450787e10ce2) (w 0x34c2fc840d028a 0x26340f94145812a 0x17e4597824b094e 0x1fe4225842101a6)) (q (w 0x10340a2841f08de 0x5c1c38184833f 0x107c2378421003a 0x2cbc3fc8035028a) (w 0x23ca01ac19f081a 0x273c39382390be2 0xd43b88a0f0fc2 0x23dc06985f9081a))))))) (q (q (q (q (q (q (w 0x16145a64035828a 0x10e40f180e0828b 0x19440378a8301b6 0x17e435f88450d6a) (w 0x1cb400585cc80df 0x113458584f109d2 0x13c403786268017 0x1afc328872d026a)) (q (w 0x2c25385f913b6 0x2643fc8b2f01a6 0xd44528659013e 0x17e44ed840d083a) (w 0x194c4288bc08017 0x36e58482a080df 0x21120cfc1170e55 0x266a0d6c9511336))) (q (q (w 0x6b45e141c792a2 0x15ac39684390782 0x188c313860d09e2 0x196459787f90d12) (w 0x10342fc841d114a 0x183406d41ad806a 0x23c5e184e10b9a 0x1a8c21c80a5000a)) (q (w 0x2cbc35f837f0cd2 0x17340478a4083e7 0x2c2c27884e90e5a 0x7ca125cb2f089a) (w 0x34c0d6824b094e 0x229432c800b0ff2 0x10342fc841d0636 0x1c82005c809006a)))) (q (q (q (w 0x7ce3b587810fd2 0x5fc0f581e901f1 0x85c4e141e583ca 0x2f0c021811303ca) (w 0x173427584e10e52 0x294002808f011a 0x1a0433986970872 0x2cbc35f837f0cd2)) (q (w 0x129c2b586170892 0x1ca44c6868483cb 0x4c00c89e909c2 0x103445981e50002) (w 0x11bc3fc8b2f0bf2 0x34c01a846508e2 0x3e20f2c00b0836 0x3e2038c11300e2))) (q (q (w 0x10c0c1807700fa 0x9bc13a8071129a 0x1a8c33982a10352 0x1a945e186650d0e) (w 0x1404684390782 0x112459785f9081a 0x13842e4846f0ff2 0x187427d813509e6)) (q (w 0x2c23284710836 0x1a62038c03501a6 0x1c40528667094e 0x2cbc0f2861d13ce) (w 0x11c423787f90892 0x1c600580d3006a 0x1de0f681e91069 0x644f484e10e51))))) (q (q (q (q (w 0x1f605280010026 0x173411f81c70d1d 0x138427a86170ad6 0x24c079808081f3) (w 0x1140f885c507d6 0x36c0c189050c42 0x140d489ff02ca 0x27cc3c4408189c2)) (q (w 0x17c04088450c1a 0x138407c813509e2 0x198c36284391786 0x1a7434c865f0d46) (w 0x112459786bf06fe 0x195434f405f800a 0x1d7c324806e8103 0x17e4253805e80df))) (q (q (w 0xc4c18d846f0ff2 0x11c420680710842 0xd4069800b08ca 0x2f043f4871a80bf) (w 0x2de4037864313ea 0xc2c27381f30fb6 0x2a0c21c833b0626 0x17e420686bf0ca2)) (q (w 0x34c3fc848b165e 0x129c01a831b02ee 0x11bc3fc844900be 0x11c420680710842) (w 0x17e005845b08ca 0x10e431084f101f1 0x13842e6823f01b6 0x24c5e184388127)))) (q (q (q (w 0x1a7430485f9000a 0x9c41204093965e 0x13b427885cd0c42 0x1a8c04986570e5a) (w 0x17c25286090d16 0x1c4210831b0626 0x2c224847108de 0x34c3fc85f9081a)) (q (w 0x27ba005c035165e 0x2b4155825d0262 0x1c9c23889d480bf 0x2c3b8878700be) (w 0x112005c03501a6 0x24140c181ef0846 0x157c348800502ca 0x19a45238295014a))) (q (q (w 0x27ec18d81ad0cbe 0x2e3c1bf869d114a 0x12342328b231522 0x1fe42fc840d0926) (w 0xd432c8b2f01a6 0x1fec022818280bf 0x1a74422865f148e 0x1165e189510d7e)) (q (w 0x2cbc00284390782 0x2cbc06e80a480e3 0xc6c14a824b00e2 0x229420e89fb035a) (w 0x1fe42fc840d1012 0x1c601a865901a6 0xabc1538203129d 0x2b4131825d0ba2)))))) (q (q (q (q (q (w 0x1f7439086030486 0x2cbc02240938ed6 0x3e409a84f11042 0x2cbc34e84391786) (w 0x103425380050892 0x1c432c87f90bf2 0xd4189831b0016 0x3844108a46808b)) (q (w 0x2a0c396843909e2 0x1afc34e86b50ca2 0xc4c02284a70bf2 0x1964597840d0636) (w 0x2c0388449006a 0x13ac27940458ff2 0x2eb206dc4e101f2 0x3760bf82db03d2))) (q (q (w 0x9cc52380f704ed 0x185c30e804301ba 0x1a0434e84fb0e52 0x2f0c1bf86650d7e) (w 0x5ea06ec4490782 0xb8407a89f10afe 0x211452382bd0ff6 0x4d427588b3050e)) (q (w 0x1ba406d8bc301ba 0x23421c83c10d3a 0x11242fc8005011e 0x19a4340807c811b) (w 0x114210808d02c6 0x196459780d3081a 0x2c038805f006a 0x1163fc84a90ff2)))) (q (q (q (w 0x158c0bf81e90d19 0x15ac396820f0ca2 0x189c04c809f09e2 0x276c47b88a5083a) (w 0x10340228471052e 0x2c01a8b2f0bf2 0xa1449287268017 0x27544e7813108e2)) (q (w 0x34c005877113de 0x1714310400b806a 0x1162388626806b 0x22b202fc00d0ddd) (w 0x19fc0a382a90ba2 0x1942038c2430796 0x10e404f8099069a 0x103432c841f0d7e))) (q (q (w 0x151c5a8407d8bf2 0x1d4c480866a811b 0x4a445287b8813f 0x2c3ae840d012a) (w 0x235c04f40d39012 0x2c2068753024a 0x1c63228071013f 0x1d144b7890d0e25)) (q (w 0x36e005840d0ea6 0x125c42888f913e9 0xbdc15682c881bb 0x3d611880e185ea) (w 0x28439080f78c8a 0x107207cc76b1012 0x1c6a037c40d00de 0x241c03780a1114a))))) (q (q (w 0x8c432384e7081a 0x191c11882f5059e 0x3e404a812901f2 0x125c24580dd1012) (w 0x125c245807101b6 0x1f7409280d280df 0x2bf2037c49700de 0xc2c038c0570aa2)) (w 0x229420e877b105a 0xd38f02 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,127008962322503),(4,1153045214430568608),(5,57180443811881),(6,119860593524869),(7,10470064156),(15,7674638256168252850309),(26,7248248883),(34,59379332644893),(37,65289853509024612403519621),(47,1035947774888738918),(51,66498963782546637051822213),(53,4219246330294658346999938901147780),(55,3914817045830470287826889923534912),(56,1013428676904648873),(59,8523210791),(62,144297005627761393287490940454590669668381),(64,262462633392378466706752110620),(67,1107991623152033961),(70,1148544911861424294),(73,67708036991447575388651548),(79,42373645538475769375711750327827619925),(91,981897982156111924),(103,262466865186185465618499870747),(104,1040433780048076967),(105,475420055928139442680691834944),(112,9445881489758954455197),(122,9445881489758484693149),(123,1148524019194265757),(148,1013420428419661972),(149,69826371108951),(150,990910679572062229),(151,135252682432678),(160,10773132750418941878276),(161,10773348923201055662084),(162,1148545463832297670),(180,1324083581899038726),(181,1324114368627269638),(183,1008923427472842921),(198,8523710524),(199,2576140873485902440565880637571116),(200,4949472510447811748475113492250756),(207,1144020419029745692),(208,9445746396616225054880),(211,572010485164728352),(215,1769972931565568044),(218,4353900032388126728239),(220,35667149065323534828773383),(221,17614238560735380151424580822902341649),(222,12483674284),(232,1153052362061512877),(253,633902377437149871759833694356),(254,1153027620096827559),(257,135255970693295),(260,531472590289051655),(272,12953534641),(276,1153027620096704657),(283,35738154827793),(290,1031430430090764457),(294,160630891486090920759429394964380205465607),(296,99516272115740),(302,103366241058964),(303,106115355779241),(307,99517413433477),(329,292758717542432797),(332,238715522013962260),(338,106115557081245),(339,103915996954781),(345,17614238560735380151424584671998345233),(356,140200686117036),(362,4538430527368699109414),(372,572010485164728400),(380,1081411),(384,1031430429688086685),(385,1613956),(386,1630340),(387,1728644),(388,1859716),(398,11953868503918762827780),(399,10779756650939664321236299883876882788223086403605),(400,11953940565911115702276),(410,954875284611965060),(411,12818833505),(412,586853704731496090487578239174),(421,815207064401518665),(423,12027736546106405347334),(425,13826064583),(426,15436726471),(429,1099008066954502340),(436,2251609936497483573855380341899308),(447,15053020595190753755202),(449,1679492),(452,1695876),(454,7969898772232433369169),(455,1794180),(456,3837377677628765970468),(459,5704917069),(470,125357748953229),(482,38387453479846891496267846),(484,1153027620231151785),(485,1153061707239014572),(513,68010268698602296885641361),(523,14631469267),(529,436884902143926289),(531,990910679573102740),(535,9261364524272049627284),(538,6308945990),(541,1098984424098644125),(570,2150173130585465956269840052797468),(610,35738289143825),(611,572013784035156041),(625,140203236565158),(636,9445881511201511907504),(641,1062977070777794724),(644,1071984270166614182),(653,9445746396616023679136),(656,1071984270166769830),(658,69826371133527),(682,119989023840511190087385094),(688,468412297619251205),(690,14757926742553046450194),(695,1639370194458083372),(699,130307430383788),(704,1648378493358686254),(705,1648386740299874350),(713,1144045712428351662),(726,722988418740655753939327975428),(735,6308945971),(746,70126147096801536703266948),(748,1153061708313116862),(758,572022029701234767),(775,69826371084375),(776,572022030170824763),(789,3959857188),(793,69826371108926),(794,1148553160883183793),(798,125355601207437),(799,38387748641262869798314016),(806,1751936540138848260),(807,869299193499615293),(808,1787965337157812228),(809,8412616116498780954676),(810,1751958533056086060),(811,1842008532686258180),(813,1783483730917580844),(814,77078245480485827631571026),(822,3318037),(823,685850821877394178768682688578),(826,99516272517148),(827,3219749),(828,3252517),(829,3285285),(830,17614360279954523336149301132813443093),(831,1153061709118423233),(832,3252519),(833,3285287),(836,6107603004),(838,1783483730447679532),(839,1819512527466643500),(840,1842030525603495980),(842,1071984270167023791),(844,14352044320389790793794),(845,14499618272979467206722),(846,14942340130748496445506),(848,3894618829448965347138712445272128),(851,12885778485),(852,53332622712861),(853,3252549),(854,8523251537251001966679),(855,3318085),(859,3285319),(861,77380661308229890700910740),(862,12147925076),(863,14610298737421724516418),(864,3984965149811403989012),(865,1098994319703179412),(867,2150170653798582344836374688079878),(868,3318097),(869,1144013267573112852),(870,1153027620096835729),(872,1081451),(873,11275370536),(874,15301902436),(875,13422854216),(877,2474746158441767312161170423955500),(880,14228160596),(883,12885983296),(886,1081430),(887,15436120166),(888,15033466976),(890,4021858626415561875526),(894,9664757776),(902,67076987781165),(904,56631627399206),(908,73752924623199417563578428),(916,88859885123832280323784710),(918,35667148993257142550298631),(919,1153045214564909201),(920,1031448024021803144),(921,12080676916),(922,1148541614803321039),(923,60480052568102),(924,140203236540585),(925,125906229502109),(926,125909182521477),(927,8117540287063797440645),(928,8301958157414907936913),(929,77379554463061318557016224),(933,69218973125751846554730556),(941,1008898681883779112),(945,3984965149812410720297),(956,3837377668281373466665),(967,125357748199465),(969,2150098844208105591415719610859524),(971,8449581680390435315848),(973,59380540940324),(974,6778691661),(975,292763116058705949),(977,1044962122311188646),(978,1044962122311188649),(980,17046732926),(987,1148541614937415840),(994,67076987822125),(1000,8523409190730717511876),(1009,564567155512712779746717704340),(1012,8412706195644597207197),(1016,463922444504809545),(1017,463924093772251215),(1018,846776247090651269),(1019,69826907979838),(1020,6308946005),(1021,4362461201),(1022,69825297276990),(1023,56631157776457),(1024,4686022498754864357455),(1025,1148545463630962895),(1026,14631280795),(1027,8117549265122437005452),(1028,50583374045204),(1029,8523579452),(1030,959382182841196677),(1031,8560104498502420471974),(1032,4353927054535982620742),(1033,977380080823631924),(1034,1013430876733325493),(1035,13540387581146570522690),(1036,977373484559269928),(1037,77077323035185857238147232),(1038,119303454752840),(1039,119303454769224),(1040,7248289851),(1041,977386677893398592),(1042,73753182891143743537709225),(1043,69826908110942),(1044,1153061705090981983),(1045,846776247359185044),(1047,1144033610820223048),(1048,55531444805705),(1049,1026943867390058592),(1050,8523726910),(1051,81919253839900),(1052,127006345150630),(1053,8117540287063462060180),(1054,1153027620096778400),(1055,1148544912331448513),(1056,1143996227424780340),(1057,69827176415294),(1058,262470492037476332793191841836),(1059,47834460618772),(1060,468429891147554852),(1061,134153036538004),(1062,140203236073608),(1063,17114325164),(1064,810736450055700532),(1065,954851638131720256),(1066,88517129191488),(1067,468430992873914404),(1068,88521222914112),(1069,572022030372397118),(1070,46733808001044),(1071,9445804950007913750725),(1072,106115557138606),(1073,1153027620230996128),(1074,1013427027099844741),(1075,905329639316308104),(1076,67076719288349),(1077,67076719345693),(1078,1067469673342738564),(1079,14832058428),(1080,972865490979455109),(1081,936835043887792261),(1082,274854729019115366590001463342),(1083,1643872141999194156),(1084,69823350833184),(1085,9445804950009255952588),(1086,2150190453584585897409895756611588),(1087,9002970490152766119957),(1088,35738288914461),(1089,2150183033198643116711202311913476),(1090,554002134774620196),(1091,12684574828),(1092,572010484829143110),(1093,1315888263718934519309604655732203339942871044),(1094,8264988121267560022112),(1095,9224471042172615540923),(1096,3837377660034230853670),(1097,8523710556),(1098,140750441676957),(1099,8412616123095850721344),(1100,77380034150470326601253037),(1101,1153027619291398301),(1102,140204578291884),(1103,35737685065760),(1104,97311141625888),(1105,62871743471248288087416968),(1106,454914145604223049),(1107,15905800284),(1108,50581897388052),(1109,67076383940677),(1110,134153036538020),(1111,76775792425931166672994332),(1112,1099004215777730733),(1114,495453140528324678),(1115,7084401004151520624668),(1116,6174695484),(1117,50583239688252),(1118,382843355278901268),(1119,1098977826827509908),(1120,66497856775238581375606917),(1121,108307600261140),(1122,1153061708783009985),(1123,122602056810528),(1124,8560320698775009263749),(1125,3726571094801937383432),(1126,6174507059),(1127,50581561843732),(1128,7674624745369370738828),(1129,8449599696438547349637),(1130,972894631594852533),(1132,53332622876701),(1133,53199193175658590463164552),(1134,864795044384964763),(1135,8560104494653659848837),(1136,959366238379032733),(1137,292766963879641105),(1138,864776894657568821),(1139,554007631661555782),(1140,140750441848992),(1141,140200686035104),(1142,73751559406503730701631636),(1143,1153061707843117231),(1144,8523538497),(1146,9445804950009323200717),(1147,47834460299284),(1149,1153052362061488304),(1150,13825794191),(1151,46734747344916),(1153,972894628238917765),(1154,4353927054535982620710),(1156,314470321470415540720478142508),(1157,35667149065321336745304102),(1158,140202833617053),(1159,9002983985007522218117),(1160,5839167558),(1161,140203236270257),(1162,549494686050787357),(1163,9445746394416664543327),(1164,9445746397715736682656),(1165,126455716839591),(1166,9076834016644946075816),(1167,972888031169323141),(1168,57181383041069),(1169,77380661420841874503508146),(1171,1148555359436914878),(1172,140750441906336),(1173,127006345150639),(1174,57181383303245),(1175,463926292795432998),(1176,4353900032387388612646),(1177,14832099388),(1178,332152148205239737023341769194789487059014),(1179,8523595838),(1180,8523538494),(1181,140200686010534),(1182,4949452701291341344343972727504932),(1183,9076843046387409870919),(1184,126457259827241),(1185,56630687973449),(1186,6510329885),(1187,8523538517),(1188,124806717800596),(1189,74357498236005667636060326),(1190,3837283095438514528273),(1191,9408965512754617893036),(1193,628933389016735290321900470288),(1194,126459138875433),(1195,35667370430758768689618982),(1196,69827176357953),(1197,9445881521095975518376),(1198,864795044049420444),(1199,1031423832416747653),(1200,74355948470745069173530697),(1201,9408965512753543889007),(1202,74357940935336641697374386),(1203,8301827554674377588872),(1204,463926291520200745),(1205,69826907922494),(1206,117110941851805),(1207,46734747541533),(1208,103915929854108),(1209,77380661402830222222934182),(1210,73752444949314401467441285),(1211,1112507869511811205),(1212,9445881518899099844780),(1213,1035913683047817277),(1214,9408969986663605567636),(1215,69823350931488),(1216,8302007721203017785480),(1217,69823350874141),(1218,8486403092793753395252),(1219,126457260343401),(1220,119990241451739539671891972),(1221,454905898461274129),(1222,14942340133497879494722),(1223,9371972920119111884869),(1224,1044953874295750788),(1225,7859258830839765835903),(1226,1098977826223325317),(1227,1144039663100477545),(1228,98966516015165),(1230,1026930678283706420),(1231,454892702778163205),(1232,468396903785209861),(1233,262472305868950137102397882384),(1234,140203236565161),(1235,454896551270432809),(1236,68916630976875698041798824),(1237,564567155771003225575670390932),(1238,486445941139406884),(1239,56826191711672146827321412),(1240,382843355748802580),(1241,752158315597078564),(1242,7674638256168252833801),(1243,69825498677280),(1244,869298093987987519),(1245,4685896383670841393178),(1246,53332488708128),(1247,9445881521099733065823),(1248,9408852909568585629841),(1250,887303695062114436),(1251,2990417),(1252,1144034165945630846),(1253,69826907979835),(1254,69826908004411),(1255,876604),(1256,53331616145440),(1258,876636),(1259,35667370430758769427931209),(1260,6174507067),(1261,6174498845),(1262,572024230804594735),(1263,6174711875),(1264,572022030170726447),(1265,743151115872550920),(1266,32038895664264827462058000),(1269,262470492148165809933201719312),(1270,25390246441303524251942918),(1271,58830852235300),(1274,106113677393948),(1275,35667370430758769629257801),(1276,123708011618464),(1277,6174548027),(1278,1026940575633997924),(1279,4353900032388327940143),(1280,486445941273698340),(1281,35667149065323536305479753),(1282,35667149065323536439697440),(1283,9445881511203122577584),(1284,486445941273698372),(1285,468429892825489444),(1286,69826908086366),(1288,1153061707843354814),(1289,1013406682913554568),(1290,8560194582591139094664),(1291,4686022498754461556768),(1292,9445746397716005167305),(1293,69823350923296),(1294,1613989),(1295,3837377682025805750308),(1296,4362559520),(1298,1013427027637182621),(1299,1144006672785416293),(1300,67076048461901),(1301,8523620414),(1302,752158315597078536),(1303,572024230804987966),(1304,1144020420103487504),(1305,604182447060917304153515196564),(1306,1157531217576312860),(1307,292763115857453076),(1308,269902968788186869195566759980),(1309,1837529677708247086),(1310,1153049061915754605),(1311,53332622876704),(1312,19949194611137382822494212),(1313,4021858607171692167176),(1314,9408947490108965724326),(1315,14905446628855839596585),(1316,1108013067185963183),(1317,140202632290485),(1318,119860593524822),(1319,21103644601263457654040081686669410348),(1320,50583642480708),(1321,1031448023216472260),(1322,3837314620635906121735),(1323,53332622442525),(1324,490945692006064160),(1325,121502545199136),(1326,77078245480477032680317118),(1328,7822068058931142991945),(1329,1130537659036631188),(1330,9445881518900173586555),(1331,815207064065974345),(1332,117110136283164),(1333,7248511067),(1334,35737349496864),(1335,831924723608170158329017245737),(1336,981901280825409620),(1337,66498484090639526938181777),(1338,972877036052947077),(1339,35667149065325183559393312),(1340,468429893161033801),(1341,32946918275626545650696196),(1342,2211030262614319319231187575676989),(1343,4353900032388126875727),(1344,1765480330611507246),(1345,463926292795170823),(1346,9408947490108965724358),(1347,1153061705292783776),(1348,67077457584181),(1349,14966915271),(1350,53332488675360),(1352,53332153114644),(1353,15436865735),(1354,972888032578633861),(1355,1004367593928802374),(1356,1026937825176912004),(1358,3837377677628094857224),(1359,9445777926760882086064),(1360,64877696311378),(1361,8523620381),(1362,1013427027099943048),(1363,16040657095),(1364,6510272597),(1365,117110136447109),(1366,6308946002),(1367,8560194581487600410695),(1368,69518990466903570945196060),(1369,436899746758762513),(1370,9003002020299101733012),(1371,53332488675408),(1372,959370086871089300),(1373,103912372445213),(1374,69825498619964),(1375,53332153073729),(1376,9003074085041173471396),(1377,69825297309758),(1378,53331213131793),(1379,69826907922514),(1380,85771571437601),(1381,9445795942809799827632),(1382,17046446175),(1383,454914145604149268),(1384,53332421566496),(1385,50581897322528),(1386,9445746397715736633504),(1387,75566940623003906559590578),(1388,139644487041056),(1389,9003002018649834406021),(1390,972870438983278725),(1391,6510256195),(1392,108314513285268),(1393,53332488675357),(1394,6510272541),(1395,8117540287063193264261),(1396,702614874492682272),(1397,74357719601440902302261449),(1398,9408884439714182586569),(1399,1031427680908943508),(1400,9445881521099734048990),(1401,1153061709118496990),(1402,9445881514501254799550),(1403,1153061707440578750),(1404,292763116192899092),(1405,617050328453922884),(1406,8560302678878136598664),(1407,69218973125754595333799996),(1408,8449581680390569533588),(1409,8117540287059636330629),(1410,53332622934081),(1411,292768063391268881),(1412,468429893160902701),(1413,7248535643),(1414,69218973125751839574630450),(1415,1031445275242733749),(1416,292766964349378577),(1417,9445804952206936891567),(1418,1153061706366836926),(1419,7969930299079227113605),(1420,9445746397715736690881),(1421,35737685082148),(1422,9445746397714998100125),(1423,1062977070777794597),(1424,1049465172316979241),(1425,53332018872388),(1426,53330676531260),(1427,105009870544956),(1428,531478088182808646),(1429,140203236565190),(1431,67),(1432,1044961020786090148),(1433,1648386740299874343),(1434,117110136520868),(1435,2398315442904628437009),(1436,35738154827823),(1437,51682885648454),(1438,125906229428372),(1439,7248240693),(1440,98967322140813),(1441,125906229469332),(1442,53332622811168),(1443,123160269398222),(1444,17614238560735380151456110419145769004),(1445,72241878047170969931948228),(1446,9408911461862038323398),(1447,1204384537726240838788763832915610642992709676),(1448,1148545463832068262),(1449,604186074354943536044875022504),(1450,727944410248868925175312482310),(1451,127008962560169),(1452,69825498456124),(1453,53332018757692),(1454,69825498357789),(1455,67076383744045),(1456,959377232287137928),(1457,959377232891216020),(1458,53332622778385),(1459,1098977826827509893),(1460,50581092057133),(1461,262463237744553761983627837444),(1462,125906229543045),(1463,14610298739071461736514),(1464,6973648475517619568776),(1465,144294679032498808326202026140991415001134),(1466,7859258839086304477311),(1469,35738289143837),(1470,4362584093),(1471,130857387729065),(1472,1026913079789002789),(1473,1071984268623061157),(1474,32038674249289998237229062),(1475,1008926177124515936),(1476,262470492037476332790507159556),(1477,17047535735),(1478,572004986935435337),(1480,144297005627689582487645614026992335765508),(1481,1648378493358686257),(1482,46733271146525),(1484,7969948315127138263200),(1485,53332622876737),(1486,120960574890117),(1487,66498890031625530464845957),(1488,8117526774614708363397),(1489,9076834016644946051240),(1490,468426593351049284),(1491,9445881521099197178046),(1492,4501537032623068954643),(1494,17614096576439003086086871210206224390),(1495,69825498636350),(1496,14905541226988472623148),(1498,19608263108480400939470256204157460501),(1499,13355434071),(1501,121501739794500),(1502,118761551528117),(1503,1652879341253935148),(1504,1153045214564786336),(1506,135256373444774),(1507,436895898468065297),(1508,8781690634855623934039),(1510,13355376725),(1511,135252682383526),(1512,2150190453584401461496005454520324),(1513,1315893708569132548068715563213403113769811972),(1514,7248502869),(1515,9408911464061128679632),(1516,38085258972469627871150124),(1517,15089733919010300411908),(1518,1153061709118496958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c4c0833b0871 0x103406940db8886 0x125c037800b0e8e 0x34e0b6886080df) (w 0x27e2458497013d 0x2ed43a98bc10e99 0x2cbc2458645092e 0x1d140508713022e)) (q (w 0x1d7420f841d013e 0x27e00585f9081a 0x376323812503f5 0xa1420e830b0e31) (w 0x53c2f88aef1292 0x37420684970faa 0x27d206ec48b012a 0xbd207cc8510142))) (q (q (w 0x8c424b80f9059a 0x1bc04f80dd0c8a 0x15340a58b3081bb 0x2524142871881f3) (w 0x44e0a785f115de 0x1ee40898bb50ee9 0x125c3ee81250252 0x3743f2841d0616)) (q (w 0x1bc2fc840d012a 0x27e404809f165e 0x25e206ecbb50ef5 0x3720b1c603109e) (w 0x21643c087770252 0x44c3af80a10e2e 0x17e4206841d0616 0x2c3a38783012a)))) (q (q (q (w 0x2024037809f092e 0x17602e83a280df 0x1a3a04fc00d0da5 0xb7206ec9fb15a6) (w 0x37606e82e303c6 0x94a089c2910c4d 0x161443d417b8b8a 0x22943db874c8353)) (q (w 0x71e14b8712835b 0x37607e811901ba 0x6b43aa895f0da5 0x1d743a9898d01ba) (w 0x125c245800b081a 0x1bc4ef8809012a 0x5341c740dd8486 0x1f5c5c3807d0126))) (q (q (w 0xdbc42683fb07e2 0x277c3d780570aa2 0x2294124841d0616 0x36a0d6c33b081a) (w 0xf2a0f2c40d0bf2 0x90c38d86d704ce 0x25f457887b283d7 0x190c0f580d700fa)) (q (w 0x122c1e081ad03ca 0x3744ef849705ae 0x202404a840d114a 0x103421c860300de) (w 0x36c3dc407d8bf2 0x1034452807d0fba 0x1f606e85f9092e 0x1b541368267109d))))) (q (q (q (q (w 0x94433e87df02e2 0x1afc12686510132 0x1f43f28603094e 0x277c04a80dd1686) (w 0x10342fc841d0036 0x4a203ec2431012 0x1d543d887230232 0xa5c44682610be2)) (q (w 0xc341cf8627050a 0x125c005807d0632 0x1bc20e8809012a 0x1f62508243081a) (w 0x13c404cc17b0c45 0x6b6089829101bb 0x36c32941eb8e8a 0x139c2fc840d0ed6))) (q (q (w 0xc7a06dc1eb035a 0x44c148839f0d12 0x36c4ef8745035b 0x17e4206841d00fa) (w 0x2c03784971012 0x10e4003876e83d7 0x1db42fc840d0cfa 0x4a408c8998800f)) (q (w 0xc341cf87650c4e 0x1dac25384a1000e 0x103420e807d01b6 0x1bc24b8809012a) (w 0x36c0d681eb0016 0x202420e89df00fa 0x1bc00585f9081a 0x190c1e54007892e)))) (q (q (q (w 0x110c02b898080df 0x1c6221807080fb 0x1bfa06dc5511595 0x53437841ad9382) (w 0x7ac238809283d7 0x1c245800b0ea6 0x1cec3f14093892e 0x1c4c056811900de)) (q (w 0x20aa037c2430016 0x7ae169884f054e 0x1fd436b83410ddd 0x5b40b88439054e) (w 0x180c12181eb04da 0x2b408c8129015a 0x9720f8c5f9081a 0x213c0a381f396e2))) (q (q (w 0x180c121826d0186 0x15e4134864083f7 0x5840b88725120a 0x2d0c4be872303f6) (w 0x49405f86030bf2 0x51c02681f283f7 0x90c136884f001e 0x5c455841f38c06)) (q (w 0x1c8c38d81f302c2 0x7ec33a8b430252 0x122c238806f03e2 0x1be049800708b6) (w 0x1daa049c64701e9 0xe442640f5892e 0xf741ae8363130a 0x4a43b2864309b2)))))) (q (q (q (q (q (w 0x2d5c4c241f18e8a 0x7c432984390676 0x116c245840d0252 0x1c5408c800b0e8a) (w 0x125c2fc876b08e2 0x1cca0f8c06f000e 0x11c438a81f10156 0x2112037c06f000e)) (q (w 0xb7410582110572 0x1c140f8c29105c6 0x3f408a8859094e 0x1bc23780f70f32) (w 0x1c8400587530892 0x3de003846508e2 0x1f5c0f9c0571099 0x10e41a1834d0f5e))) (q (q (w 0x1e642fc840d0006 0x7ee00584650ea6 0x188432884f10499 0x96c2e2823d003a) (w 0xdfc0fd842104aa 0x11bc224840d16de 0x3dc3c082910f32 0x17e4037800708ca)) (q (w 0x87411381bc81ef 0x3de25380f683f7 0x83e389890d0e8d 0x85e09281190e2d) (w 0xc09482090ef5 0x2cbc2fc840d012a 0x1e145ab8896847f 0x13405586a10252)))) (q (q (q (w 0xcec37384b7081a 0x24c11f88470872 0x2c10785f9081a 0x88c44e4093842e) (w 0x20f433f82f512e2 0x24c38b8647059a 0x1c224846f06fe 0x129c597806f0492)) (q (w 0x85c005820f0916 0x11bc0f8409381ee 0x48c37984a703e3 0x2cbc22480fd0232) (w 0x7c608281f0841f 0x2f6a11fc4430805 0x1b1c2108255062a 0xdfc2fc840d0412))) (q (q (w 0x1d32120cb2f094e 0x6b211fc6f7047e 0x90411f80950252 0x129c0f8846f0522) (w 0x122c22d8449165e 0x13c444141ad8016 0x96c2e2801d0c42 0x9040d6842104aa)) (q (w 0x10342378291094e 0x24c1078b2f0892 0x11c4003806f01ee 0x53c456406f800e) (w 0x7dc15340938be2 0x1340a687f50326 0x18140b8826d0f52 0x13845aa40f78486))))) (q (q (q (q (w 0x82407b87eb0682 0x4a45a187b90fca 0x2dbc3408119015a 0x17e42068775094e) (w 0x1f743d3800b0eba 0x1c238872b08ca 0x2b743d440f780de 0x2d5c3f54129905e)) (q (w 0x263c21c89430676 0x6b620685f906ae 0x6b410486c70841 0x17e4206811f0252) (w 0x11bc005875d0892 0x11c439584650fba 0x6b607b806f000e 0xa4408c82410251))) (q (q (w 0x112407b81ad0f16 0x1f74237800b0eba 0x1c238872b08ca 0xf5c31b400780de) (w 0x1fe2037c35507aa 0x15e44084007800e 0x4a60e8884e81ef 0x113a0d6c9ff05bd)) (q (w 0xf741b141f18c16 0x10042a885b68413 0x46409186f2841f 0x90616381bc847f) (w 0x1e3fc84a9000d 0x83a125c1711071 0x83e11885511696 0x25fa120c2cb0481)))) (q (q (q (w 0x704171424d81fa 0x9c60e4825284a3 0x9ce3178b9305b5 0xb6a13ac6491129) (w 0xe641ae42a193ba 0xa143fa86d0855b 0x155c23886210e4e 0x1f9a167c7710aba)) (q (w 0xcec1a687e116ae 0x13ca186c43913de 0x1f9c5ab87e10626 0x15642ab85f913ae) (w 0x2c00387590ab6 0x5a428a834e862b 0x20220b4c6830d6e 0x5a42b2808f059e))) (q (q (w 0x173421c833b062a 0xdf42ae85f9081a 0x1d642ad85590356 0xc32047c0070016) (w 0x42b2867b0282 0x17e4206808f000a 0x1c0058759034a 0x23e08f82748017)) (q (w 0xa4423287870fb2 0x25bc310861f0e4e 0x1034005855d0aae 0x73c4274007800e) (w 0x2e301826d0326 0x5061fc832706d9 0x7bc040c1cb0101 0x21e043886082d3))))))) (q (q (q (q (q (q (w 0x21a0d2c347019d 0x125c58240878486 0x2b4153825c84eb 0x1404016886c859f) (w 0xd1c1bf402d8a0a 0x15c41928502861b 0xa8615f82a0862b 0xdc41ba83cd06a9)) (q (w 0x54419685028633 0x744d8431f8a9e 0x173c2ed8504803b 0xdf608883ec869f) (w 0x26e21c3c3d906d9 0x21dc2b74393850a 0x1f43a180708747 0xff426e43cb8802))) (q (q (w 0xfae1fd85b887af 0xfe608b82a505ed 0xd361a683471711 0x2532201c0a10e55) (w 0x7f45d1442187d2 0x17fc4eb41fd84da 0xcb40ab85048897 0x13a62e9851c889b)) (q (w 0x13ae3a985390fa9 0x66a276c2471071 0x289c3f244f384be 0x143e2c8851e89f7) (w 0x156e3b685390e89 0x1b5a2aec0951185 0x344287455f801a 0x2baa068c601037a)))) (q (q (q (w 0x7d42d8450f8b0e 0x15961f880b68ac7 0x158a297c52f1401 0x73428045638402) (w 0x8ec445457f96a6 0x24222d8c5c9047a 0x1736318862d0576 0x2ec2306c53f1581)) (q (w 0x8ec422461b8d3a 0x16462c886948c4b 0x2302329c13304a5 0xa44e246598156) (w 0x197e1218b6c8053 0x209a18ac54b0629 0x17c422646618bea 0x198e3028a48889b))) (q (q (w 0x2902287c5450a1d 0x17fc4fb4665965e 0x19ae301894e8cd3 0x2a1a338c5fb1001) (w 0x110c1e546738c8a 0x19d62ff890a8797 0x1aea17dc2fb1105 0xbf41a6467b8c8e)) (q (w 0x19f61a18bac869b 0x19a22e6c5fb0b99 0xa745ca46698a5a 0x19f617e867c8d07) (w 0x1a165bf8aa716ad 0x2da343c4030ee9 0x1d32345c4b1095e 0x14ac3ab46978f1e))))) (q (q (q (q (w 0x1f5a34fc9550eaa 0x1d52350c7530a66 0x1a5e3c786970a6e 0x1a8e3ae85330fd5) (w 0x342319c2c10c65 0x2d42068c1fb1132 0x14ac3f541fb82e2 0x14ac3b746a58fca)) (q (w 0x20cc3eb46b38eda 0x143628684328d6b 0x1eca35bc52b0e45 0x1f7a35cc5370a56) (w 0x1ae635c87b10a62 0x5aa35dc33b1651 0xac21340318062 0x5ae09b87288057))) (q (q (w 0x2e603080b901dd 0x252a363c1f70379 0x1e9238cc1710c0a 0x26ea394c309060a) (w 0x212239dc49f0822 0x4fe09f899f062e 0x20e23b9c23b04a9 0x15e415b85270bd2)) (q (w 0x10d409587fd0676 0x96a3bbc605086e 0xc0a128c28d04a2 0x104421b47898666) (w 0x193433380a68f43 0x4b412d464d965e 0x28ea096c1390ef2 0x177c4d447a58d22)))) (q (q (q (w 0x8f44f647b78bba 0x15c43347db84b6 0x17742f5826c8fc7 0x102c2e3893c8bbb) (w 0x1fd60f089e48fdf 0x2bca3b1c30b0ec5 0xc5c27b47f9895e 0x22d229dc53b0276)) (q (w 0x4940d047fd9052 0x4941e54801887e 0xf9423584c08797 0x202610382e088d7) (w 0x18fa415cb9d1531 0x404390463f8bf2 0x2261028088905b 0x1092417cae30e2d))) (q (q (w 0xbfc21948338882 0x14c1ba42fd85fa 0x48417a42ff8882 0x21262058436907b) (w 0x2c02419c3291065 0x2d421648678882 0x21de080879e90db 0x4e44d387db0ef1)) (q (w 0x18fe31f84be8fb7 0x18fa441ca0d0fd9 0x7bc2c0463f892a 0x2bc392488b8c5a) (w 0x225e0578426911b 0x117e246845f0979 0x109a09fc09d027d 0x19a43f348b38606)))))) (q (q (q (q (q (w 0x7b454048c18ab2 0x2304334892f0d36 0xd7400b83209183 0x10c428948c386c2) (w 0x14ac3c144318b8e 0x14c43bd48d78f0a 0x14c43dc48f38f0a 0x14c43b248f98fd6)) (q (w 0xb1c27649018ede 0x110444b44ed89e6 0x175605985d489e7 0x1ffa44bc28f16f5) (w 0xfec00649058916 0x1704225490787e2 0x24361a9851c9217 0x2f3a15fc2bf05b5))) (q (q (w 0x332492c1710c0a 0x236c0c9493d906e 0x1840a682cf0436 0x6f210dc051022a) (w 0x1854331851d1132 0x244c5d385e10c26 0x226616686450b0a 0x25263f0813913dd)) (q (w 0x188a4a5c5330a25 0x444471494d88ca 0x25462b38a88929f 0x1afc5b784630c99) (w 0x10924afcb2f0ca2 0x15ba2eac4270baa 0x171c219496f873e 0x1c024bcca7f0776)))) (q (q (q (w 0x42c59b497d8086 0x263e2e78bc49303 0x28224cdc4af0cfd 0x17d43e949a98626) (w 0x26e61fe80b69363 0x26ee194854f0a05 0x190c5958a8b0bb1 0x2b4c4fd868c9387)) (q (w 0x1be40298764938b 0x194e14d865293a7 0x27aa086c10d14ad 0x1c3bf49d78416) (w 0xa5c41b826093bf 0x248a4f2c249050a 0x73c0de889d04f6 0xb3447782f505e2))) (q (q (w 0x279e1488b589247 0x1c024f4c2470441 0x26fc21a49ed822a 0x127c3f849bf916a) (w 0x13439449ef8822 0x2112394c1710332 0x112459d49f183c6 0xe7415649f38822)) (q (w 0x109c22d8626855b 0xd72278c30b09e2 0x1bf24faca7f067e 0xa4455e49f7820a) (w 0x28061e0884493ff 0xd822aac09b0aa9 0xa144994a0d8a62 0x288e14288b8941f))))) (q (q (q (q (w 0x109a513c45d14d5 0x10fc26e4a3b88fe 0x292622d88cc9483 0x10b252fc5f30849) (w 0x17cc22d846d14d2 0x1044585843294d3 0x28ee21f8a3a94d7 0x206a436c5f310d9)) (q (w 0x3445a6481b824a 0x151c2f086130c2a 0x3463218af30b0a 0x10e62dd85c30871) (w 0x10aa30ac5f31569 0x2c43764a818166 0x2a3e05a8ab8950f 0x6b254dc47114cd))) (q (q (w 0x9620d6c4e1036a 0x23344d34259919a 0x8de1098236919b 0x2a9e07e8acd14ad) (w 0x1fac4dd89430f71 0x17bc2b3860c9377 0x1ee42208afe9563 0x1a8c43e85170682)) (q (w 0x4e43f28ab10fd6 0x17e43d387ed0eba 0x72409886230b82 0x2b342194ab18c4e) (w 0x26ec3f28569069a 0x170c2fc87ed0fd6 0x159c09886230c16 0x27404b8ab10c4e)))) (q (q (q (w 0x26412486cb012a 0xa744ed86830f8e 0x151c39449bb88da 0x25c55889bb0262) (w 0x2643658095013a 0x1a0c14e89db0f8e 0x1072365c24908da 0x11a426043918722)) (q (w 0xbc01549bb87ca 0x22c1e980828057 0x87e10f82a487a7 0x4c4015845b0131) (w 0x11ec0064ab1887e 0x11dc0064ab58906 0x2f6255cc02b08fa 0x138428b881103da))) (q (q (w 0xf5e23e83d69583 0x2b760e581c505c5 0x3523d1c4e50f45 0x2bbe0778aeb88aa) (w 0x130425e83bb07d9 0x2bfe21e84d495e3 0x21144c683470865 0x7141d084630d1e)) (q (w 0x92c31086230fd6 0x1fb411c85c50b96 0x1ea2125c5f90f4e 0x92c58d8775029a) (w 0x78c15b81311442 0x1f4c14b82e305ba 0x25412d88408497 0x1cf43d44b298262)))))))) (q (q (q (q (q (q (q (w 0x48c029808a8e7b 0xb8c10282130e1e 0x1d74200873d0c7a 0x124c1cd89ea965b) (w 0x182c31386a90982 0x11b417186230426 0x1fb41ab8b2d0fba 0x2cb614b875d0f4e)) (q (w 0x1aa44fd83bb1089 0x11b4260846b08be 0xee41dd8b3a9663 0x26d21f7c39b07de) (w 0xcf427383610c7a 0x1a4436f88450ade 0x55401c806a936b 0xe7c3f2836302ae))) (q (q (w 0xfbc4da839514f2 0x182c3ba8a470d92 0x22e44fd86270b82 0x1e9c3f686230132) (w 0x81c102853d0262 0x1d74109870f041a 0xa60ea802880d7 0xe40c0867d06bd)) (q (w 0x109c18580290116 0x1ac22d847308c6 0x1f7421f8123080e 0x8343878b291662) (w 0xb8c1028213040e 0x1d7459687b90a7a 0x1fb406b82970496 0x1f1c3e981310f4e)))) (q (q (q (w 0x1ae01187a88053 0x2c6c2e58acd086d 0x1dd41488ab10fba 0x1f4c2fc8131029a) (w 0x6ea0aac7a90f8e 0x2d143fd829508ba 0x8dc5108275157e 0x4543ee8acd0e1e)) (q (w 0x1f4c3d387ed0232 0x74c30a82b08377 0x3ac077880704fa 0xbc16b827508b6) (w 0x11fc015424b804e 0x1ea412587dd087e 0x2bc0aa875d0376 0x1f1c3e980290e56))) (q (q (w 0x55608487dc8053 0x5520ddc02b087e 0x1f1c3d481bb08fe 0x40439541558052) (w 0x3ba014c02902aa 0x67a075c0eb11ba 0x1043264155954e 0x2bc365872a833f)) (q (w 0x6ee3e387d31082 0x95c1a184130c99 0x16fc21a84370f72 0x8c0668acd0882) (w 0x4c436587a90022 0x1f1c3e981bb0bf2 0x11b451184368497 0x17e44578acd1096))))) (q (q (q (q (w 0x1dd42f987dd0fa6 0x1f1c014878b0496 0x1f740aa87dd0376 0x2a920aac0290f16) (w 0x5543e3884100d6 0x2ac2014c0290f16 0xac23f872b053a 0x554014843f0f52)) (q (w 0xa5c58840298f8e 0x55614b823680d7 0x28ea0ddc32b1501 0x11fc57f424b815e) (w 0xac60828b0684fb 0x13021f7c643140d 0xfaa30ac465072e 0x11f407a43eb8aea))) (q (q (w 0x15342cc8b41076a 0x17bc59d850709fe 0x1db42e384df0ae2 0x3d62bc86690896) (w 0x16662b8854d0b71 0x16644c288110ed9 0x14a42da857901b6 0x1dbc2ff83fd0b72)) (q (w 0x154c3c480f481b7 0x16143b78765130a 0x3d629480070ece 0x36c07a81250a35) (w 0x14a4003876708fa 0xff42da85850b72 0x38c0d681a48d97 0x1c544cc894b0526)))) (q (q (q (w 0x16404a80e509c2 0xed421380fd0eda 0x10f4191851b0a96 0x1d1407a875f08fa) (w 0x1c06d86cb0ece 0xe543b887610bfe 0x1dbc2dc85290af2 0x1661fe85b50b0a)) (q (w 0x36e1c0838b090d 0x11441e783a5016d 0xe14240806681c7 0xfcc1c3887280cf) (w 0xfd44dc40e5809e 0x15e4200887a81eb 0x1dbc3888737130a 0x122c56a41a58eda))) (q (q (w 0x14cc22586610eca 0x10c50641ad8e8a 0x101c3b283878df2 0x144443d83dd0802) (w 0xf5c0d281ad0af2 0x1d1429980070ece 0x10fc3b7876d09c2 0x1d1429980070ece)) (q (w 0x26141c341a58ede 0xf7420084070eca 0x112c3b241ad8ede 0x198424584db087a) (w 0x137c2bc80070ece 0x17bc2dc85af0afe 0x1d1429980070ece 0x224c22d8a40870f)))))) (q (q (q (q (q (w 0x6940d683870ace 0x14cc0038767024a 0xbca0d2c76f0e8a 0x182441a82b7110e) (w 0x16e42db85670af2 0x1cca0d2c1a50462 0xe43b38aa50166 0x24044c28a0d000e)) (q (w 0x6941ee84010eca 0x12a441341a58ede 0x192409281a4835b 0xbce58a84da834b) (w 0x3821c3c9e905dd 0x87c11440e1822e 0x24fc219421f9136 0x8a625485f90cc2))) (q (q (w 0x1be21f9c3fb153d 0x10044804487958a 0x1da400387668aff 0x1be2420c43f0d97) (w 0x1d12443c4051566 0x24044ce853d134a 0x165c18f489b8eca 0x1d1407c87330cd6)) (q (w 0xd9c595876f0a66 0x7ec2ad431f86ca 0x14a41b2831f0d66 0x1acc0f9855a83f7) (w 0x226413a875e83e7 0x180c3b5852908b6 0x1ccc1968318863f 0x1dbc299874500ae)))) (q (q (q (w 0x1da40fd81f3063e 0x7ce29480e31136 0x7cc3ba82e90ed1 0x114c3b5845b07ba) (w 0x2caa0f9c3a5090a 0x24044ce81fb86a6 0xcb620081f2863f 0x11e43ba89991015)) (q (w 0x14f43a280f501a2 0x38c22d832d0eca 0xad2068c1f30afe 0x2e6417a827901f2) (w 0x1d7c3a2823105ee 0x267429e80f508f2 0x132c26683a50eca 0x100406881f3099e))) (q (q (w 0x11dc07a40d183e6 0x2dfa0f9c0d101c7 0x1d141d280b707a2 0x267448087650a7a) (w 0xc7c1748774865b 0x116c1ee832d0716 0xc7e3b481f30ed6 0x1dac22d83dd110d)) (q (w 0x11ec38a831f03e6 0xe9418f856501a2 0x38c55b876a81a3 0x1c3b3845b07ba) (w 0xd6a068c0d10ed2 0x1aac46140e38ae6 0xc7e24e863283e7 0x107c196c01b05f5))))) (q (q (q (q (w 0x13c183435b883a 0xd9e445863086cb 0xf7c31683c306b9 0xf7c25d43d18932) (w 0x5a433044538932 0x24dc405826f0c3e 0x20dc5b141698c12 0x34426b44998ece)) (q (w 0x19142c944cb89b6 0xd6a266c5b30b72 0x25d21adc40d091a 0x2cc58145658166) (w 0x48424388508aff 0x124442244878ebe 0x164e23e80b68923 0x1c42316c1b50c5d))) (q (q (w 0x19241eb463182c2 0x1ace15282ec8c67 0x164a443c6451421 0x2ac033459388ee) (w 0x179413640ab8232 0x25e2445c6030c82 0x73c363489b8772 0x173c52241cf84f2)) (q (w 0x2a2c29046c78ba6 0x26c2290c54702e2 0x142c46048af8bf2 0x18440f78bbe9183) (w 0x127c3078ac306ce 0xc721b3c5fd0c12 0xf5452e449f802e 0xae432a460f86a6)))) (q (q (q (w 0xa5c38e48dd857a 0x105c4b2493f8efa 0x15cc1c58265037a 0x11342808353005a) (w 0x1a5418285f102ae 0x90c27286050a3a 0x6b2132c585005b 0x15e437687a90bfa)) (q (w 0xb632f8265005a 0xc0a0d6c58706a5 0xa2132c5051192 0xc1c2c284191326) (w 0x17c4121826502ae 0x9921a9c02d09ca 0x139428e830502ae 0xd4c302802d0be2))) (q (q (w 0x2184458402d8a7e 0xbb2132c5f10482 0x4143824353859a 0x17bc3c484fe882f) (w 0xed65a083b4889b 0x7c6207846103e1 0x79c1e3844910e9 0x17d416d88430c5e)) (q (w 0x182454483a1139e 0xe22207c2911016 0x11f404f45878166 0xca4071469588ee) (w 0x15141b840e38bde 0x2112421c3050606 0xb7431381e30736 0x22c656989fb05c6))))))) (q (q (q (q (q (q (w 0x205a040c26f0101 0x202c31082730742 0x188c22486090bea 0x20d449b83c70c12) (w 0x1c44599881084df 0x4744e042738bee 0x2bcc0fb889c902f 0x17bc56b41f787de)) (q (w 0x12fc22e8b489193 0x1da24a5cb45097a 0x714310496591e2 0x1bd24bac29505b6) (w 0x1bd615688930736 0x25e656181ef104d 0xf2a32cc1150cb1 0x17bc41943cb8c92))) (q (q (w 0x264e309899a9067 0x9921f9c54b07e5 0x2c3c41542658596 0x10c62de84309057) (w 0x22622dec5371539 0x155c04048998c06 0x1e962ac87a48103 0xe4244dc5ff1135)) (q (w 0xbf44c443918626 0x17562f785d485fb 0x1dda0d5c1ab13ad 0x6ac5b947778bfa) (w 0x26264ea89c48357 0x1ca458c9d51161 0x1ce045808503f2 0xb1c120825f101d)))) (q (q (q (w 0x1a92042c171124a 0x14a404282cd04ca 0xb1e20083ee83f3 0x44c04c8567163d) (w 0x203e148830b0836 0x1ca600385290e51 0x54422180571085 0xed418a47298e52)) (q (w 0x4945e043b58ae2 0x275419648438c92 0x8a2196c41d083e 0x1c294840d0c0a) (w 0x29f4528422989ca 0xde4230868917aa 0xc14595499b881a 0x107a4cec9c9001a))) (q (q (w 0x16145eb441f8d0e 0xed422d8481083e 0x143c4ce83250ae2 0x14a4206802d0c0a) (w 0x1ca42728401000e 0x184c3fc43b58452 0xed439e841f8c86 0x114400442298452)) (q (w 0xed632481251086 0x114651485ed0659 0x1c2408c81550e49 0x14cc221872f1782) (w 0x3f45dd84d882ab 0x14cc3a3468785c2 0xc2c34387298f0a 0x81411381cd0a06))))) (q (q (q (q (w 0xadc42785731596 0x264c30984af0c76 0x100429486430c06 0xe2c1aa807c839b) (w 0x23c439446878452 0xcb42388713011e 0x1a8c3048a290bda 0x139c1ab85330d0e)) (q (w 0x17e420681cd088e 0x1faa196c0070452 0x17e40e6832d158e 0x736114840d000e) (w 0x53c5a1855d0a05 0xa142b3818c865b 0xcb6049832d088f 0x12a4286c50d104d))) (q (q (w 0x4ba343c5f90abb 0xc2c529412f909e 0x116c219841d0676 0x49442180090916) (w 0x1cd2394c40d0c92 0xc9420e809f08b6 0x1f452986a30616 0x1034219850d0676)) (q (w 0x14cc22181cd0452 0x1caa03ec5f9000e 0x135432181190952 0x100422d847109a6) (w 0x294a0e6c48b0886 0x73420e830b179a 0x114203ec40d00fa 0x55432186a30c12)))) (q (q (q (w 0x1034003848b039a 0x8a403e81e50eae 0x17e41ab84e71336 0x55620685f9086e) (w 0x1f40aa87290f09 0x294203ec5f90452 0x11845ea899b09de 0x79434f4155800e)) (q (w 0x134a0e6c00700fa 0xce41d7833b152e 0x1614321887b0b5e 0x794221894709f6) (w 0x14a420684190bf2 0x73403e8401000e 0x73642f887a80fb 0x147a0f2c91307dd))) (q (q (w 0x18042f0889d03ea 0x267429b89fc83eb 0x7441fa83fd0abe 0x18a42948585083e) (w 0x940ce42298c86 0x52c2dc83fd066a 0x1ae4113857301f2 0x190c2948229130e)) (q (w 0xa44049890081f3 0x1c2408282e3050a 0x81411882330f0a 0x1ae402f83fd0b32) (w 0x270c34b405f930e 0x1d92114c5850a42 0xb8c14282910126 0x8cc3bd86ff020a)))))) (q (q (q (q (q (w 0xff42cc82050462 0x1ae402f85310abe 0x12c42578229130e 0x3e43218163109e) (w 0x17e20c800700fa 0x3e638d85310e49 0x1d12114c02d0ec9 0x8a6114853d005a)) (q (w 0x1c02f8ac7132d 0xcd62fc840d00fa 0x1b7c4498b5f0add 0x28c04d800312be) (w 0xd6448843398c12 0x24421acc007108e 0x2b1c3dc43438686 0x10342fc8343083b))) (q (q (w 0x1d621a1c07d00be 0x1c643ae44518e32 0x17c19a84e50a52 0x13be003853d00fa) (w 0xd6419c87190451 0x1394273852908a2 0x17b4003853d165e 0x17e43048a29081a)) (q (w 0x1f419a834309de 0x17c20685f9083a 0x23c43c2433580fa 0x24043418725011e) (w 0x14a435c8987065a 0x17c03e88f9081a 0xcb619a80070a62 0x23e4196855d0f65)))) (q (q (q (w 0x103403e805f066a 0x1eba02fc5f9000e 0x257203ec7b9157a 0x1124311432d8362) (w 0x90413643358c16 0x1df402f877e8673 0x7bc1de87a48687 0x24dc33084bb1212)) (q (w 0x1076058825c86b3 0x114623b847d0abd 0xf061e083c30cc1 0xef61de83bb0cc1) (w 0x2d82262c2910989 0x28fa277c053016a 0x7bc28c4521892a 0xec4045455d83d2))) (q (q (w 0x16664d9826c8763 0x2b9a2d7c74315f9 0x97c0ca45ed88fe 0x1fba122c14f048a) (w 0x45c44a425f88b6 0x1aee35d8b2a8e33 0x243a394c54506a9 0x20522b2c5650bd6)) (q (w 0x1a7239ec41508ee 0x1744531449b8936 0x1fbe2958a088e87 0x1fe6230846f1345) (w 0x29b2276c17109d9 0x20dc4594815841a 0x1d9c22d846d173a 0x13c399484784ea))))) (q (q (q (q (w 0x2bc066485f8eca 0x76c1d985769223 0x2424067873a83b7 0x19844bc89150ad2) (w 0x12c43ba86091126 0x164c24589db076e 0x146c265871508b6 0x1b2c092843d144a)) (q (w 0x1d843b886490ed2 0x15143b785f70a52 0x12f408181688767 0x15ac584818c922b) (w 0x202c06c8168928f 0x125422e873b097a 0x1cee24a897881b3 0x12ec49a846d106d))) (q (q (w 0x1ba4263858292bb 0x257444d83e50d3a 0x171c208844b03da 0x1d843b887f10cea) (w 0x17fe2ff83410ece 0x190c1eb868b0995 0x1a2e45085b48997 0x15d4310884f14c9)) (q (w 0x1dbc2c2868b0ace 0x122c07e86430ffe 0x12c425780b70992 0x46430189990ed2) (w 0x1d12264c8510ed6 0xc8c038868b91c6 0x266426487670eca 0x12c43b480b700be)))) (q (q (q (w 0x214408c80fd095e 0x1c63b581230df2 0x176407a81d103ed 0x3d63218585083e) (w 0x7de3b3885f0e61 0x1d9a191c6431431 0x132622d846509e6 0x26da198c331084d)) (q (w 0xe2c24246e98212 0xf7c25f47318702 0xdfc2b78bd49143 0x204311495d8dbe) (w 0x1832040c6091126 0x18c468495f8bde 0xccc424842a91a3 0x17bc25487330166))) (q (q (w 0x1da402f8767087e 0x21263ba876b0bea 0x116c399857f10c9 0x192449482850c46) (w 0x1dac478875f10a2 0x15fe3b487750c12 0x92c21389991265 0x156c420857e90a3)) (q (w 0x1b2c3b581771092 0x15fe0bb88490ab6 0x1dd43b384650dd1 0x156c36546e98afe) (w 0x41c290484982ee 0x266e3b487750df2 0x48411a80531145 0x143c331899b080a))))))))) (q (q (q (q (q (q (q (q (w 0x1d7c3b3857f0c0a 0x21242a084e50dd2 0x198c11486ca8cc7 0x1e92331c1771092) (w 0x194421a85250692 0xb0c16284130d1a 0x1d843b88937155a 0x116c48a4349892a)) (q (w 0x1dc4556840b085a 0x1da42f78333092a 0x171c27a46518166 0x2ab42b581350dd3) (w 0x19443b6855b0692 0x142c16b87330022 0x15fc3b4849502ee 0x1d7a09ac6630eea))) (q (q (w 0x1da4304813512b2 0xadc56141358eea 0x5c43b484950d5a 0xd263ba81350e8a) (w 0x2a942adc8f10ebd 0x1b2c399804d0166 0x1dd41a4876b0ed2 0x156a1a4c1350e8a)) (q (w 0x1ccc3b4804d09da 0x1d141a485290eea 0xd264268135826a 0xd261a4804d0e65) (w 0xf742008abf0ed5 0xdd4195873289db 0x1514220885f09da 0x1d1429c86cb06ae)))) (q (q (q (w 0x19021bac3490ed2 0x13b62f1840b152e 0x190c26580710bb1 0x287a2adc76b1082) (w 0xbf4171813b062e 0xf7c34e86bf148e 0x2afc5108b4508ba 0x17e424b810904ea)) (q (w 0x1dc41ba87650a72 0x16142ad87690ec2 0xd243a285390d96 0x121c38a4375826a) (w 0x1d7c09a892301c2 0x226431a85450eca 0x16141ba875f0c8a 0x22621bac1350c0a))) (q (q (w 0x191c4c944878a7e 0x190c47a80b68ab7 0x223a2bfc585083e 0x38c328c1bd113a) (w 0x15042c884e50bde 0xd6c3038a2881c7 0x10cc24584930c82 0x38c3b3840d08ca)) (q (w 0x15fc19d876b09da 0x150457685851656 0x4d4302877106ae 0x1db427287690bf2) (w 0x2e0c28040e386ea 0x183c1e6889d0ae6 0x14fc59581fb02e6 0x4d4272860509c6))))) (q (q (q (q (w 0x38c11486cb0bde 0x16141ba876d0692 0x210439740e3826a 0x3d429482b10df2) (w 0xac437c40f58c86 0x2dc2ba8059045a 0x107c32180f50962 0xefc07d40598ed2)) (q (w 0x2d144a5845d13d6 0x81c51084bd157e 0x42424b82e10426 0x1dc43b480590ed6) (w 0x1d7c3a281bf0ec2 0x38c15b884f059a 0x73202cc1350692 0x187a05bc33b01ee))) (q (q (w 0x15bc0f081e705aa 0x211415e8a7705c2 0x1b742fb8a2115a6 0x119413a40e38d3a) (w 0x1da402f876b01eb 0x17fc2f7876c81ef 0x1d841ef84b91182 0x1174234845b0ed2)) (q (w 0x14c413a8abf0ece 0x204c42340fb8ed2 0x1dbc3b480fb0eca 0x3ee4b280f700b2) (w 0x130209ac89b06fd 0x11b414b81cd9162 0x3ee07d876a8453 0x1db415b89630cd1)))) (q (q (q (w 0x1c542e885ef1102 0x1da422d824b084a 0x1ec37c4349887e 0x135414b812305c6) (w 0x2e941af83dd08ea 0x10fc1a4830b06ba 0x1dd430187610ee2 0x122c07d84b712ca)) (q (w 0xd04156844908b6 0x14c407b87670ed2 0x132a03dc0590ede 0x1ec07e83499082) (w 0x25943ba80f70ece 0x1643b7853101f6 0x1d9c21f84ca80f7 0x3ec4b2877501ee))) (q (q (w 0x26143b4435b81fa 0x7840f3851886eb 0x13845018272877f 0x38a139c5310bee) (w 0x15bc4618b0b0776 0x1a4437582730dbe 0x262435589fb15a6 0x22d425640e38a62)) (q (w 0x38c1bb83790b06 0x1dc434886cf0dd6 0x2b4c4fd84b70ec2 0xefc17040e38a62) (w 0x38c139c5f70aba 0x1ec3b7835b0a62 0x259407d835706ea 0x18ea03dc05901ee)))))) (q (q (q (q (q (w 0x181c16e82b70c86 0x1c544cc86230202 0x1d94191845b08fe 0x180c07d848b00f6) (w 0x3dc3b389650eea 0x200c2a8868a80f7 0x46437c85931332 0x1cbc0fb832301fa)) (q (w 0x1d943b386430996 0x12dc03884ca81c7 0x3ec4b28775087e 0x38a038c0f70ece) (w 0x1643b780710ffe 0x10fc03d89650eea 0x3dc3b3876901f6 0xcac068836c80e3))) (q (q (w 0x21443ba407b973a 0x10fc06180250996 0x38c3ba40d18166 0x116c4cc8a931016) (w 0x1d945ce85ed00f6 0x10fc39980d11286 0x1da420580590ede 0x1c607b876700e2)) (q (w 0x1643b785f71541 0x1c603880fa80f7 0x1044209834d0869 0x215c2b4813b00f6) (w 0xc2c194876d0fde 0x14cc36584970ee2 0x187a03dc0590ede 0x34623484bb0736)))) (q (q (q (w 0x40c40989d31279 0x125c25e80fd020e 0x11b4264871481c7 0x1c1ab807b01c6) (w 0x1ee02c876f0a66 0x1ec07bc7ff0ec9 0x1ee24b80590ede 0x3de02c80f70edd)) (q (w 0x41c0aa839713d5 0x103451f84bb0fe6 0x1d843b8876708ca 0x45c24c40fb892e) (w 0x1064071846d0e2a 0x1d1407b835701f6 0x1d7c02c876f00f6 0x1ee3b4849700e2))) (q (q (w 0x1c43af83cb1201 0x1643b785330e8a 0x3de25487fe81c7 0x38c09283490d95) (w 0x1ec3b580710ebe 0xecc2a5876c81c7 0x3ec07b876481f7 0x1dbc0718775034a)) (q (w 0x1dac038875f00b2 0x2d9202cc76900f6 0x11a455b4071893a 0x38e1e0887480f7) (w 0x38a07dc10f0451 0x236438f40e38822 0x7de56687f6834b 0x18243dd894d0f91))))) (q (q (q (q (w 0xd6e32f86ec8693 0x2d1425f81c306d1 0xc7c4f0885b1396 0xb0408482e112fe) (w 0xc7e25889188387 0xbd431a859b1695 0x1621b4c2cd0c06 0x27a448e436d91d6)) (q (w 0x12bc40d437585ea 0x218402c437988ee 0x10042a281e48767 0x83e200820e83cb) (w 0x29321cec39d1155 0x29321dfc4af0962 0x135c26d847707ea 0x119438e43cb87ae))) (q (q (w 0x9fc0de440b88da 0xcc623e833084ff 0x17cc06380c30ac9 0x10961218b348187) (w 0x2e8a224c495086d 0x102c0d34475859a 0xa244ec44998556 0x12e622d88cc895b)) (q (w 0x109a1cfc39f14f5 0x132622d861d0ec6 0x91223ec47d1075 0x8f45d440d381a6) (w 0x7f61c381fc848b 0x6321c3c3af0aed 0x17dc3e643af853a 0x8ac1f544cb8bf2)))) (q (q (q (w 0x2bf4394814087d7 0xc9c1c08443009e 0x842a28afc8283 0x11dc5cf842706aa) (w 0xcac21e8401001a 0xc9e1a887d08043 0x841938a931085 0xcac58b843d0656)) (q (w 0x1222010c401087a 0xed409284dd011e 0x1f1a193c4010c92 0xc9a1dac7d300be) (w 0x50401083278886 0x1c7c02f871c8043 0x293402f8a708283 0x83c09283748913))) (q (q (w 0x180c16681e50606 0xa1417841e58c92 0x182449b82b70c46 0x146c26d845b0916) (w 0x100432487a9024a 0xc9c21e81e5087a 0x10f423e40218042 0x1f3402f87c083cb)) (q (w 0xea441f8368841f 0x110c4218009096a 0xe042008649024a 0xf5a010c021070a) (w 0xbc63248125087e 0xadc166896b0f71 0x2bdc2af43278bf2 0x6421b4c6491326))))))) (q (q (q (q (q (q (w 0x173c2ed897716a6 0x2a2c2748ada8323 0x10540c883750dae 0x157c2ce85ab0b4a) (w 0x207440084dd09ae 0x218c47484b70832 0x21bc32482f50456 0xc9c1b487b90c12)) (q (w 0xbc40928929050a 0xc9e01086490f5a 0xc9c3d5805f0f59 0x2b8c3d643698042) (w 0x7c21c2c71b08ce 0x12f4068835901e2 0x182424e89370c22 0x11942fa88930396))) (q (q (w 0x1ee43c6807d0753 0xe1408b88950c8a 0x3a203ec3690f5e 0x38c21b438595de) (w 0x1cec292843501a2 0x1ed43c687ad159a 0x17d41b487af0a16 0x1c6a071c7b90c12)) (q (w 0x1914071443d9546 0x119e491889881c7 0x11b4233880b0f71 0x2254494871b050a) (w 0x38e1b487af01c6 0x43221ec1170879 0x1ee416688870916 0x1bfc08b871b087a)))) (q (q (q (w 0xda43d780e30242 0x1ebc57287ac81c7 0x1c6a21ec1170e36 0x25b454787b91576) (w 0x1ebc02c824311d6 0x180c23a447d8f56 0x35c5ae89710f72 0x104c1a644758492)) (q (w 0x1eb45668435086e 0x11743da86d70022 0x13562fb880b08d2 0x1ebc07187b90f66) (w 0x225432284e986d2 0x11f414284750e36 0xda43d7807d087a 0x158443e447581c6))) (q (q (w 0x13844b48891048a 0x176c5a987ad0f62 0x24742d485a30b9e 0xa2414d82050456) (w 0x1ed43c684e905da 0x1ee4304874d0492 0x11f423a89290c8a 0x10f43d985f7130e)) (q (w 0xcdc03e836901c6 0x11d449486450f72 0x1f61b4843d0f5e 0x1ee419b864f09d1) (w 0x8841b487af087a 0xbd219bc07d048e 0xcdc23ac2cd0c8a 0x10f403e82470442))))) (q (q (q (q (w 0x13543dc407d86d2 0x8c43d982ed050a 0xadc51743378ce6 0x19cc3dc8609066e) (w 0x1ecc2fb843d00fa 0x1f61b487af01c6 0x96a071c96d00b1 0xa6c0c681c98392)) (q (w 0x34e0698092866f 0xe6c1f689c70add 0x10a401583068737 0x3441ac43ed8be6) (w 0x202c14f828b01b2 0x202a06cc46d0c12 0x2642145c9370726 0x21840a682ed018a))) (q (q (w 0x15c0b6819d04d2 0xa7e11885510fc6 0x1b84007846515c5 0x102c25e43598dda) (w 0x2b341218a8f087b 0x241c2da447d8c52 0x20341c3841509ab 0x1bb41ad83491056)) (q (w 0x126422d882a89d3 0x80c2744499834e 0x9b4430824304d6 0xb9432f83490f6e) (w 0xbac24c82e70dda 0x45c23e82850552 0x1c7a135c24301fa 0x202a172c2ab128a)))) (q (q (q (w 0x126456484ef0816 0x2b3414282ab05ca 0x8d456442e58c52 0x54c120847d05da) (w 0x90c5478359083a 0x10d43e7816882a7 0x13c2a2836f0676 0xce40ad817507f6)) (q (w 0x11540d981b7090a 0x116c31e80e915d6 0x1fa457085cf04ba 0x35c180843b015a) (w 0x9ac1728a8f02a6 0xda416b8acd053e 0x18a402c824300fa 0x1ef435a800682a7))) (q (q (w 0xe1c10184d482d3 0xbac1738861082a 0x1edc4068a9516ce 0x20742f98a8f1056) (w 0x197c27580070f7a 0x90c14f87c90de2 0x16403e836902a6 0xf24489891a80fb)) (q (w 0x1c3de415385de 0x2fc0628a330f92 0x231435085e308ae 0x21c2c688ef12b6) (w 0x24ec0a982ab10c2 0xb3432288eb1496 0x6de12187dd0c06 0x2fc0628a330879)))))) (q (q (q (q (q (w 0x122c2f1845701fa 0x23ac525895b118a 0x90415582430c8a 0x2184100816d0552) (w 0x1a6c2b681ae8403 0x145c1e185830dc6 0x276c2e0860b0a2a 0x2e2c23686270c46)) (q (w 0x1e9c351872b0fd6 0x24ac0b682010fda 0x584430824103be 0xaac14281b70486) (w 0x2b8c3e942018552 0x80449d872b08da 0x6de0db82430556 0x7e613281f909f5))) (q (q (w 0x1f1c01485f31159 0x1a9406986a28403 0xb427d42658a52 0x7e60fc8265124a) (w 0x8040fc80070fa5 0x24ea0fcc369036e 0xb34322815382a6 0xda403e81b703f2)) (q (w 0x63a03ec0590486 0x1714544418f88d2 0x1b0404a84c8836f 0x13720fcc139135a) (w 0xa54348420187fe 0x9ae0db825484cb 0x24aa14fc4b90259 0xb2c49542e585a6)))) (q (q (q (w 0x834103894a8597 0x125c0848a2105c6 0x4e426489ac85d7 0xd2620085ae8603) (w 0x15da114c3350451 0x12343d041d983b2 0xe1e236862686b3 0x2d3a1fdc58f15e9)) (q (w 0x221454443ff9612 0x26bc1428b5a883b 0x34183443b88ca 0x2f401586c288ab) (w 0x71c3a3447d8e7e 0x1dfc14b871e838f 0x80608e8200890b 0x9c614d82710c41))) (q (q (w 0x2c8a246c5fb0a19 0x12041004499881a 0xc6619583188403 0x162155c2ab00b1) (w 0x181c45344b9977a 0x162264c6370b6a 0x125c3a844d594d2 0x191411a883c89d3)) (q (w 0x13a41668b650dee 0x2e7436944e98e9a 0x13a4232874f09db 0x1d4457184e988b6) (w 0x13ee554875089df 0x33417e84410e99 0x1bdc06880470d7e 0x10d408385c30772))))) (q (q (q (q (w 0x125c25e84bb086e 0x1d2436983590022 0x45c05785f90eb2 0x13bc389875109d2) (w 0x13a63ae84fb0e9e 0x136c26e84b10d29 0x1064274881889b7 0x27c25784d689df)) (q (w 0xf5c26d83f50d2a 0x191c277812509b7 0x13be3ae84e90ea6 0x13ee3a7805f0ea1) (w 0x13a6274875309de 0xea623283a91015 0x13b63a7845b09d9 0x1bdc05780530199))) (q (q (w 0x3f408181070e26 0x1d3c22084ed097a 0x13a40108753093a 0xef40f888448207) (w 0x3440e582c501e2 0x1fdc31184bd0976 0x272c23286091126 0x40c078c5f5093a)) (q (w 0x843a987590e92 0x2d74274402189d2 0x17d424e81c28207 0x110419485d48387) (w 0x7c62a282c68397 0x71c14880bb00b1 0x2c4c31c40bb8e8e 0x124c45042c78b1a)))) (q (q (q (w 0x2b6056805889db 0x78c128862504a9 0x12f2128c2dd05c6 0x172c13844ef88ba) (w 0x10fc05983308a03 0x5ea198c74f0da6 0x2b741718a890382 0xabc02c417b851a)) (q (w 0x51e0a380588383 0x162131c26300b1 0x98402c426784ce 0xa36151805884c3) (w 0x162151c2a900b1 0x97402c40b5816a 0x2c6058805884bb 0x16205ec0bd00b1))) (q (q (w 0x17c402c42a98be6 0x5360a68058855f 0xad2121c24300b1 0x53c02c42b58492) (w 0x55e0ab8058829f 0x5720acc24902b1 0x9240af415d8492 0x143645b805882bf)) (q (w 0x162153c2a700b1 0x22fc02c451b91aa 0x157647680588a83 0x25c22afc90f00b1) (w 0x212c02c45658492 0x15fe47080588adb 0x1622c7c9ab00b1 0x2c3c02c4591952a)))))))) (q (q (q (q (q (q (q (w 0x166e35e80588b27 0x1622cec8df00b1 0x2cd402c45a396ea 0x16a65a180588b4b) (w 0x1622d7cb3d00b1 0x29d402c416f82de 0x176e53380588bab 0x1622f6caab00b1)) (q (w 0x2a6402c45f19742 0x17fe32f80588be7 0x1621a5c34b00b1 0x1fa402c46118cf6) (w 0x21e04380588c3f 0x162049c09300b1 0x7ac02c462593f2 0xb3e167805883d7))) (q (q (w 0x162320ca8f00b1 0x86c02c464f924a 0x197e4f280588437 0x162075c24901d5) (w 0x21b402c466394be 0x21604280588cf7 0x162016c02d00b1 0x1d0c02c468b8e7a)) (q (w 0x1af64ca80588d47 0x162360ca9b00b1 0x109402c435b86b6 0x34e0698058884b) (w 0x162361ca8700b1 0xfb402c40c38186 0x646124819087db 0x16221dc43b00b1)))) (q (q (q (w 0x9240e5405988fa 0xc6c42e899e8397 0x28c00e825a8493 0x1a0c0478140803b) (w 0x1eec18dc1250c4a 0x247446487ca88fb 0x1d440c8827b025a 0x218c11582210b56)) (q (w 0x115c49b82b705ea 0x10fc49483cb0916 0x11dc20a8357024a 0xa740c6856708fa) (w 0xfd452689930fa6 0x202c3e9412d8c92 0xf2c26e83bf08b6 0x192423e8125087e))) (q (q (w 0xbc438f829d025a 0x4b623e8327011e 0x1f343a886850f95 0xd5c298853d0a6e) (w 0x4b623e8327025a 0x4b413dc1250c49 0xb3432382f2825b 0x4b43e442f18962)) (q (w 0xbce098825c825b 0xb520f5c1eb0c9d 0xa1c13242d58b76 0xc9e05988d284cb) (w 0x1e921e5c29d119d 0x16fc09583c104e2 0x972095c609086a 0x24fc47142718162))))) (q (q (q (q (w 0xa7404c44578efa 0x2b1403e84568c9f 0x7140c644578e3a 0x716099829b02fe) (w 0x177e2e785df04c5 0x13fa342c1331485 0xc9619285710a96 0x15ba365c91f0dd9)) (q (w 0x188c544856f8742 0x2b1438f46cf8522 0x1b7e3bf811710aa 0x22a4148880f16b5) (w 0xa142b646f988ca 0x2cfc09c856e8e2b 0x2ba22b7c1a30c56 0x119c24580fd022e))) (q (q (w 0xb340968645110e 0x152c5c0864e88cf 0x231c09647338aa2 0x184c1f58a4c8e7b) (w 0x13e439e867f02c6 0x11b43d6807d0e66 0x4b432282e70dbe 0x1c0c08b871f01fa)) (q (w 0x7f2173c77f0242 0x119c17381fd8792 0x1dfc32282cd0c06 0xb9c339837485cf) (w 0x1914166860308ce 0xa741c342e78efe 0xe1e057886686eb 0x1c4c25e84930451)))) (q (q (q (w 0x8a63a88753038e 0xfae1b284410f2d 0xe961d283f108a9 0x72a1f8c41507d6) (w 0x11520e5c3f10a96 0x20941b883a7079a 0x110419485ef0a9e 0xfac1b284150bce)) (q (w 0xe942c941cb8396 0x72e20a83eb0396 0xdaa1b2c0fd1519 0x2b24260436b860a) (w 0xe941e58720874b 0x116c5808095070e 0x1014200883307ba 0x17bc0dd854b06d6))) (q (q (w 0xca422081cb0a36 0x191416683c88397 0xe1e20a84548653 0x17843098325170d) (w 0x9040fb878a864b 0x7dc01443a5856e 0x18e20fbc2b7109e 0xb2431c43a7909e)) (q (w 0x43c3a482288593 0x11b43a987470e26 0x362114c4b701ae 0x100413e43c9892a) (w 0x1a7c0e5898684fb 0x2e8c285812a8797 0x13741c385ab0322 0x91c2b3845b1002)))))) (q (q (q (q (q (w 0x8ac110818d0c46 0x24a417a829d0aca 0x192431989cb0c4a 0x25e4389843f024a) (w 0x13a456182b70c12 0x362095c5f90e8e 0x13a4095875316ba 0x1c4c3a487590e8e)) (q (w 0x1b41f0807e81b3 0xd8c20f898680db 0xe5418883e7013e 0x113a03fc74d007e) (w 0x33c208860b08c6 0x16c036807f108a 0x1a3457b82fd007e 0x78c10882b71442))) (q (q (w 0x48c17182dd0dee 0x1d7432184db01fa 0x1aa43a9881911e2 0x1d642fc80d9052e) (w 0x1c4c3a684190e92 0x48c2c380cc807f 0x16c02386d280b7 0x1b63218af680b7)) (q (w 0x202c23984630c35 0x84415b806d0eba 0x71c085806b05ba 0xedc3a487590e8e) (w 0x245c01f407f8e26 0x843a883f50c92 0x16c37b807f024a 0x47c32481a080b7)))) (q (q (q (w 0x1d1a03fc05b08fe 0x1cd43ae40cf91e2 0x16c23f807f019e 0x23c01f405b8ea2) (w 0x1d4401084e90952 0x1fc4ac874680ff 0x1e4a067c7510c12 0x198c04a80bb02f6)) (q (w 0xc2c00b803b084e 0xd041ae836104e6 0x1bdc20f87570796 0xff4203809f070e) (w 0x1a543a4875907ba 0x3f403f874700b6 0x33c3ae864309b6 0x46401f40178ea2))) (q (q (w 0x1d3400b84d30916 0x136c02d86950ea2 0x5e067875d0c86 0xc8c2578331013d) (w 0x1064067875d002e 0x5e21f805b0d2a 0x2ab201dc0330cad 0x1a7c24b8b0504be)) (q (w 0x24ac36985ff0eaa 0xb5c11487130afe 0x90c2a081f70262 0x10942fc80b50552) (w 0xfe20c80170ea6 0x38c304886b0e25 0xa1401f874709d2 0x5c3a982430c82))))) (q (q (q (q (w 0x21141f18214807f 0x288446e81e30d26 0x227c16e8b4509de 0x42402dcabf02f6) (w 0x1aca03fc4970522 0x1d5c356823502e6 0x2d9415b86f7098e 0x13a408b874d1272)) (q (w 0x125c03f87470042 0x1d4c3a487590e26 0x8a2010c03f002e 0x1d4c01f80210206) (w 0x13ba00bc751002e 0xeec3544021891e 0x188c30584c101f6 0xdc5c2403f88da))) (q (q (w 0x1d243ac80f0806f 0x1fe3a980170e9e 0x1fc04fc01709f5 0x5c5cd874e80ff) (w 0x13a404f87470ea6 0x1be4016407f80fe 0x128c255837e813f 0x27740f082d48177)) (q (w 0x17c3ad40cf8bf6 0x5c3a7875100fe 0x1fe2e28b68802f 0xa4408980dd16b5) (w 0x28c12440d988ca 0xd8c1dc85bc81bb 0x40e0a6825c81f7 0x109405a802b1165)))) (q (q (q (w 0x1afc4d181f28217 0x15ec25283c4823f 0x2cbc078412b877a 0x24e04980168323) (w 0xa1c4fd841b0ee5 0x71e22d84c88343 0x7ce4a589d10921 0xea0fbc52d1351)) (q (w 0xee1b1835d0026 0xd7400980330cc9 0xb9c3e9403386c6 0x92659783a88453) (w 0x2d415487151015 0xb5c11482490f76 0x11b430f871e8623 0x1eec0b7835b08b6))) (q (q (w 0x12dc16b82290492 0x5a188c12d0622 0x8c400b4323833a 0x53e0a780168463) (w 0x1f2198c11706d9 0xd5c03e435d8a7a 0x48453084c086c7 0xea437043c581fa)) (q (w 0x14e400343cb8f52 0x9821f0c6d50dc2 0xdb21f3c5d10bca 0xfae205831106ca) (w 0x1ef4003832909d5 0x1844198831107d6 0x90c13082af0c82 0xcc624b87bc8653))))))) (q (q (q (q (w 0x12e41e5c3cb0de1 0x8c1948b2f018e 0xaa42b6402384ba 0x8e01180cd088a) (w 0x1c380845710a5 0xf2c08180170d2e 0x90c3208261055e 0x45c07e8b2f05ae)) (q (w 0xc4419480230242 0x1f1a011c27b06c6 0x3fc382410386da 0x24d207fcac90e42) (w 0x1ad2194c4a5077a 0x1c29486a101a6 0xc443de83b30596 0x1ae2069c2430046))) (q (q (w 0x216294808506c6 0x202c3e38603010d 0xc442d48085000e 0x40a042c023050a) (w 0xa1403e880b078a 0x21e01182ab0816 0x5c043835d000d 0xc44069840b010a)) (q (w 0x1972042c0230556 0xa430386030406 0x90c40588b90c46 0x17742d187dc810f) (w 0x21415182411276 0xbc31882430046 0x5bc21285f30faa 0xecc16587d70682)))) (q (q (q (w 0x1f41218023010a 0x17fc37840d38622 0xfb2069c0d30207 0x131c014836d018a) (w 0x21c22d846d0e4a 0xa14188807d01a6 0x90421284190556 0x2141d982cb0546)) (q (w 0x8e13d82430046 0x1a042c533000d 0x23fc390408791f2 0x8c05680951522) (w 0x166c188805f081a 0x15cc2da40238046 0x5be5b286f281a7 0x16da0ccc199002d))) (q (q (w 0x16140fd8913079a 0x80e29f86451656 0x14fc1018aed0649 0xb3431c85e10ba2) (w 0x9ee32285850c02 0xf3c2da81d905dd 0xb3444389130702 0x12cc13d86450b0a)) (w 0xb3431c8613110e 0x76632285850c02 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(3,6980034645),(4,1153045214430568608),(5,77075994671426125643939976),(6,119860593524869),(7,10470064156),(11,1376296),(14,46733271146501),(15,7674638256168252850309),(16,69825498669088),(17,1581108),(20,139649050722388),(21,990910679572848773),(22,15504023604),(24,1324114368627269641),(25,257515709381282297887949234194),(26,7248248883),(27,32039153918680209994088487),(29,1012666387158558897180176982034),(31,3578965623613214162973),(34,59379332644893),(37,65289853509024612403519621),(44,9003002018649833775156),(45,17614238570640713485497660992020348960),(46,32644391690834856225513489),(47,15100207189),(51,8301958159064376705157),(53,35737349365777),(54,140202833731774),(55,9445881521099734040775),(56,69825498521617),(57,7674773364157073948808),(59,8523210791),(61,53332153073741),(62,12952600628),(63,67626139557933),(64,38386789261939053112442908),(66,56630687997993),(67,9371981927318366642261),(68,7674566190327676338225),(70,1148544911861424294),(71,15101075613),(73,125906698272808),(76,50581561843748),(79,8560329707615746170945),(85,123708816728197),(86,10537312308),(88,10000310324),(90,14295408692),(91,42540001948708884519904963103514484837),(92,66498779238544706290983045),(93,15053115179580162408514),(94,117107988668468),(97,117107183362100),(103,4685968447862754123823),(104,67076719624269),(105,9445804948358646071469),(108,454916894383153205),(109,123160135065756),(110,55531041890309),(112,1153061705292841117),(113,117110941655092),(114,65289632116567778966773893),(117,544751652071309446774061629493),(120,572015433302581314),(122,53332153114689),(123,69825901289545),(124,1035937875927834652),(125,31435797935132651807080456),(127,123155772473377),(129,125909114552372),(133,120960776314932),(134,53332622417937),(137,59379802447925),(143,1182081069604059418390190195560087866774667280),(148,9445881514501724569791),(149,572013783364001862),(150,12952797270),(151,1148553157460459686),(154,8275485593014081778220100504617026),(159,3837377671029682577413),(160,123709286481948),(161,10773348923201055662084),(162,1148545463832297670),(163,95119098552372),(166,92919806599220),(167,125905154768936),(169,9445881489759894208690),(170,50033618231368),(171,125905155432500),(172,774711505958502453),(174,1026913085091250229),(175,1026915284114505781),(177,140754602934444),(180,8486529217780964393047),(181,727940178934488086356751859717),(183,5756032722676344234012),(189,35737685041184),(198,8523710524),(199,314470321470447075263718572076),(200,69826102698069),(204,1044926384022028328),(207,207995991008910979545320988678),(208,382843905840209973),(210,702614874492682325),(211,572010485164728352),(212,77380661339775981498007756),(213,17614096561584327188257083269163991089),(214,131407143305415),(215,1769972931565568044),(218,4353900032388126728239),(219,59377990410291),(220,35667149065323534828773383),(221,9002984002601856082053),(222,12483674284),(224,103915459944500),(225,572015433302425665),(226,4685941398223551012902),(227,633902378211985196395276140720),(228,490925348289355796),(229,15369674953),(230,240188176235980160128348815392),(231,12819341489),(232,1153052362061512877),(236,1148544913606451296),(237,15906668685),(242,1013427027905683604),(245,9408879902025063759924),(248,1148544913673625776),(249,2150175601326982523293919311396896),(250,77078282337941882249027756),(251,486445391383535689),(252,534854476256143907571915726889),(253,1148544913942102216),(254,9445840977704414331068),(256,9445746394416463192209),(257,1148544913942053057),(260,941309501624582152),(263,126458938425446),(267,123705863176220),(269,761194658420269108),(271,1153027618217631889),(272,12953534641),(276,8456421440),(280,12953460776),(283,35738154770449),(287,123705862881296),(288,12953575596),(289,1466420),(290,4501537032623068979219),(292,8523620437),(293,123709353918621),(294,88519209394236),(296,17614096554156082120668584334258864148),(300,414364154623983636),(302,103365100077108),(303,604179119931864728865178542116),(304,1098981675118002228),(305,1098976176620339252),(306,1842030526073380910),(307,95118292983860),(309,486424497910882324),(311,38387305941911552959955004),(312,103365099954228),(313,3837386676580475330592),(314,53332488675393),(318,8302034749398053027997),(319,138001394286764),(325,7121235933955757949020),(326,106115557187636),(329,292758717542432797),(332,238715522013962260),(335,65289853040595266313822249),(336,4686022498752313917487),(337,106115557072948),(338,106115557081245),(339,103915527053364),(340,16443416628),(342,468425493705203782),(343,16443547700),(344,35738288988177),(345,17614238560735380151424584671998345233),(346,851282595698409525),(351,571992890830880815),(355,77380661420849021664755887),(356,77380661420849021798850732),(357,127006546477231),(359,95668518756404),(362,554003234286264358),(370,140203236147375),(371,17113464896),(372,572010485164728400),(373,262472607989688540922607271977),(376,9408852906269178601632),(377,103364025548837),(380,1081411),(381,262473514794756239832910438404),(382,14647246270964299276292),(383,8560248631284561641617),(384,4381527881579736674460804709785641),(385,1613956),(386,1630340),(387,1728644),(388,1859716),(390,1010191112391524742975302721602),(394,125907840344228),(396,70126184012817029517082757),(397,123709286785109),(398,11953868503918762827780),(399,9445881507353825239200),(400,11953940565911115702276),(401,1044931881580167208),(403,1031445275444158597),(404,332152148205239739743941417197765204189254),(406,105565801275548),(408,1008922871139590228),(410,6376087612),(411,69822545502228),(412,1107991623152009382),(417,123709286776896),(420,633895426113660070443569381512),(421,454916894383218740),(422,262474421489161483201370275844),(423,1112516666678870180),(425,1148524020469465248),(426,15436726471),(428,64877696344151),(429,15368634420),(434,88517196349527),(435,314468810276252043934337310764),(436,15101075528),(437,8560262142083443753092),(442,59380137893917),(444,9408852907919050186945),(446,831925025839625061987854589985),(447,15053020595190753755202),(449,1679492),(450,6936813529216949846156),(451,117112150016204),(452,1695876),(454,7969898772232433369169),(455,1794180),(456,3837377681477190885412),(457,869291495843684413),(459,5704917069),(461,32946918298147842523758608),(462,8187912261),(463,4021840607618468773892),(465,32947139744644019507281964),(466,9371806271539199615040),(467,9445881521099734106284),(468,69825498619970),(470,125357748953229),(471,69826236555293),(472,66800826302577616448790664),(473,106115557081140),(474,139653077958782),(479,1148541615004549206),(480,8523472967),(484,314468810091766577252920623133),(488,314473646569884865102522949700),(489,7637744768020833730696),(491,9445746394417000456352),(496,1026937272132100137),(499,138001326964788),(503,9408884439714115485872),(505,1153047412447191216),(508,1153027619291512989),(509,9445881510652964102334),(511,1204384537726240838788763832915610643194134574),(513,9371648620261259255829),(517,116558702321757),(519,4685932398172464201781),(523,1008885487811174433),(526,3984965149812209393700),(527,140203236532443),(528,3837359656632179826705),(529,436884902143926289),(530,14295531572),(531,990910679573102740),(535,9261364524272049627284),(536,4058752127208572772435),(538,6308945990),(540,8255103046),(541,3837377684225969913908),(542,954848889419841568),(547,15906349183),(548,572022030372364370),(549,4058752127208774099017),(550,1062977070778040533),(552,8302030245798761529416),(553,572010485164662857),(559,436899197472735261),(565,436891499951816733),(570,140200685994144),(574,123709286785110),(578,105563585953853),(579,140203236565185),(580,1013429777154556108),(582,4685945929314257789010),(588,53332153114692),(589,122407650382626227061620802),(591,11953868503918762827785),(598,6174498869),(610,35738289086481),(611,572013784035156041),(613,1884279),(614,584377824726676274136057512110),(618,7859258839080666636340),(625,140203236565158),(630,436896997912944672),(631,53332622925856),(632,65289853238753650522161189),(633,990909029500354717),(636,9445881511201511907504),(640,67075779764269),(641,1062977070777794724),(644,1071984270166614182),(646,7084401000295847854108),(647,1108012517094449353),(653,972894631594852404),(656,572010484829167648),(658,69826371133527),(663,486445391383175204),(669,454917443333464069),(672,1098976177224319028),(682,14647097636781151133702),(685,140202833830081),(686,73751559406502079957729332),(687,9002983983357046595636),(688,468412297619251205),(689,1153051262549614759),(690,103915594154037),(695,1639361395613409321),(699,130307430383788),(703,959364588843016244),(704,1648378493358686254),(705,1648386740299874350),(711,564567155770944674382266662964),(712,972888031169126452),(716,74355948470745615372197924),(717,9999908916),(718,8560050449807722979380),(722,117109935079476),(726,722988418740655753939327975428),(727,125905088446516),(728,160630891567252740476532354771047632150532),(735,6308945971),(742,2576168108166656024956687278940204),(746,972865490174124084),(748,1153061708313116862),(749,454914145604149300),(750,14161526950),(751,135800693096500),(758,117109330845748),(760,8117526774614707970100),(767,15369019444),(774,1099008066954502308),(775,9408965512752067567806),(778,53332018831392),(789,3959857188),(790,314473646569911890550188687407),(794,1148553160883183793),(798,125355601207437),(799,572010484829118496),(800,117110606282804),(806,3099179116718851145732),(807,50581091942429),(808,77078024051996352979517612),(809,29140413947945),(810,1751958533056086060),(811,1842008532686258180),(812,990895282651799685),(813,1783483730917580844),(814,77078245480485827631571026),(815,9002812794887784079412),(816,8523726942),(820,495452590638293065),(821,1148555359906676908),(822,3318037),(823,685850821877394178768682688578),(824,572024229798355023),(826,3837386689776091471910),(827,3219749),(828,3252517),(829,990909030104334388),(830,262470492369517729969126883367),(832,3252519),(833,5704687645),(834,4021858611570007154696),(835,572014883949437010),(836,6107603004),(837,123709756710964),(838,1783483730447679532),(839,1819512527466643500),(840,1842030525603495980),(844,14352044320389790793794),(845,14499618272979467206722),(846,14942340130748496445506),(849,137999716352052),(850,1144040764491153513),(851,12885778485),(852,53332622712861),(853,3252549),(855,3318085),(857,7121298993149788815517),(858,1035953273654026336),(859,1026906483994714140),(860,126459139653737),(861,77077544427583856064520274),(862,1098971227744149556),(863,14610298737421724516418),(864,454910296507973661),(865,9999925300),(867,1148552610657673382),(868,3318097),(869,972888031169323094),(870,1153027620096835729),(871,13429779179795036676140),(872,1081451),(874,15301902436),(875,13422854216),(877,2474746158441767312161170423955500),(880,14228160596),(883,12885983296),(884,486445941139333156),(886,1081430),(887,15436120166),(888,15033466976),(890,572014332448677958),(892,8560320627847918526517),(894,9664757776),(902,67076987781165),(904,56631627399206),(908,17181450397),(916,128106930708679),(918,35667148993257142550298631),(919,1153045214564909201),(920,123160135106767),(923,60480052568102),(924,140203236540585),(925,572022030372364335),(928,8301958157414907936913),(933,69218973125751846554730556),(953,32989308690452),(955,1040422781911285847),(956,3837377668281373466665),(964,15369674949),(967,125357748199465),(969,2150098844208105591415719610859524),(973,59380540940324),(974,6778691661),(975,292763116058705949),(977,1044962122512515238),(978,4095636594410358423596),(980,17046732926),(994,67076987822125),(1005,2109620688057955812204622354128902),(1015,59380540940356),(1016,463922444504809545),(1017,463924093772251215),(1018,32038895664264827327799312),(1020,262472305979648617592566333456),(1021,4362461201),(1022,633902376145346312360340152390),(1023,56631157776457),(1026,14631280795),(1027,8117549265122437005452),(1028,292768063793995808),(1029,8523579452),(1031,70126146529278156947759125),(1032,4353927054535982620742),(1034,35737148137504),(1035,9408852909568585605265),(1038,119303454752840),(1039,119303454769224),(1040,7248289851),(1041,977386677893398592),(1043,69826908110942),(1044,1153061705090981983),(1046,1008892084880941089),(1047,7084252339178826293312),(1048,55531444805705),(1050,8523726910),(1051,81919253839900),(1052,127006345150630),(1054,1153027620231053457),(1058,262470492037476332793191841836),(1063,17114325164),(1065,954851638131720256),(1067,468430992873914404),(1068,88521222914112),(1069,572022030372397118),(1074,1013427027099844741),(1076,67076719288349),(1080,972865490979455109),(1081,936835043887792261),(1082,274854729019115366590001463342),(1083,35737685065757),(1084,69823350833184),(1085,9445804950009255952588),(1086,2150190453584585897409895756611588),(1087,9002970490152766119957),(1089,139645896450142),(1091,1148544913472233662),(1092,572010484829143110),(1093,1148548761762906278),(1094,1035945022283628572),(1096,3837377660034230853670),(1097,8523710556),(1098,140750441676957),(1099,35738289086493),(1100,140203303690433),(1101,468430991934496847),(1102,140204578291884),(1103,35737685065760),(1106,454914145604223049),(1111,2080887),(1113,990910679572709508),(1114,495453140528324678),(1116,6174695484),(1117,50583239688252),(1118,382843355278901268),(1120,2555838656236901012812690897838146),(1121,802216581217963559589350285382),(1125,3726571094801937383432),(1126,454914143926263849),(1127,50581561843732),(1128,7674624745370176069774),(1131,1035953271506542656),(1133,53199193175658590463164552),(1134,1751958533525987372),(1138,864776894657568821),(1139,554007631661555782),(1144,8523538497),(1145,1035937878343753792),(1146,9445804950009323200717),(1147,47834460299284),(1148,1144040762612105321),(1149,1153052362061488304),(1150,13825794191),(1153,972894628238917765),(1154,122602459422793),(1156,314470321470415540720478142508),(1157,4538394495273078022217),(1158,74357719601440902302253256),(1160,972894628239089800),(1161,140203236270257),(1166,9076834016644946075816),(1167,972888031169323141),(1168,57181383041069),(1171,1148555359436914878),(1172,140750441906336),(1173,127006345150639),(1174,57181383303245),(1175,463926292795432998),(1176,4353900032387388612646),(1177,14832099388),(1179,8523595838),(1180,8523538494),(1181,140200686010534),(1183,954868684588482621),(1184,126457259827241),(1185,56630687973449),(1186,6510329885),(1187,572014334059495469),(1188,1026879545892315177),(1190,67076719550524),(1191,436884902009708561),(1192,130300315705397),(1193,628933389016735290321900470288),(1194,126459138875433),(1195,35667370430758768689618982),(1198,1010191112280821755587106193452),(1199,1062976521022120100),(1200,74355948470745069173530697),(1203,8301827554674377588872),(1204,463926291520200745),(1207,1639370194458026028),(1209,77380661402830222222934182),(1210,67074571878445),(1212,572022030171037743),(1213,1035913683047817277),(1214,7822068051783578886153),(1215,69823350931488),(1216,292763115588919313),(1217,69823350874141),(1221,454905898461274129),(1222,14942340133497879494722),(1223,16443228326),(1224,1044953874295750788),(1227,1144039663100477545),(1232,468396903785209861),(1235,454896551270432809),(1238,486445941139406884),(1245,53331481927712),(1246,53332488708128),(1247,633902378359595112902865641542),(1248,9408852909568585629841),(1253,69826907979835),(1254,69826908004411),(1255,876604),(1256,53331616145440),(1262,572024230804594735),(1263,105560096284736),(1265,743151115872550920),(1267,69825498456117),(1269,262470492148165809933201719312),(1270,954851642225360912),(1271,572013783632502857),(1272,2150158270771006118244577152737324),(1273,51133398310982),(1274,35667149065323535231688772),(1275,79173696102433),(1277,6174548027),(1279,572010484694786101),(1280,2150170653798176453410861072367660),(1282,35667149065323536439697440),(1285,468429892825489444),(1287,14832607359),(1289,1013406682913554568),(1290,8560194582591139094664),(1291,4686022498754461556768),(1293,69823350923296),(1294,1613989),(1296,4362559520),(1299,7248552027),(1301,8523620414),(1302,752158315597078536),(1304,1144020420103487504),(1305,604182447060917304153515196564),(1306,1157531217576312860),(1307,292763115857453076),(1308,269902968788186869195566759980),(1310,1153049061915754605),(1311,53332622876704),(1315,14905446628855839596585),(1316,14831550515),(1319,21103644601263457654040081686669410348),(1321,1031448023216472260),(1322,3837314620635906121735),(1323,53332622442525),(1324,490945692006064160),(1325,121502545199136),(1333,531484135765237830),(1335,831924723608170158329017245737),(1337,66498484090639526938181777),(1340,468429893161033801),(1343,4353900032388126875727),(1345,463926292795170823),(1346,9408947490108965724358),(1348,67077457584181),(1352,53332153114644),(1364,6510272597),(1367,8560194581487600410695),(1370,995412629462950021),(1371,53332488675408),(1372,8302007727800624390277),(1375,53332153073729),(1376,20937734520420380095639771244407504940),(1377,69825297309758),(1378,53331213131793),(1382,17046446175),(1383,454914145604149268),(1384,53332421566496),(1385,50581897322528),(1388,139644487041056),(1391,6510256195),(1395,8117540287063193264261),(1397,14832582811),(1400,101553347930352102320373776),(1401,1153061709118496990),(1404,292763116192899092),(1405,617050328453922884),(1406,8560302678878136598664),(1414,69218973125751839574630450),(1416,292766964349378577),(1420,9445746397715736690881),(1421,35737685082148),(1422,9445746397714998100125),(1424,1049465172316979241),(1426,53330676531260),(1427,105009870544956),(1429,140203236565190),(1431,67),(1436,35738154827823),(1439,7248240693),(1442,53332622811168),(1443,123160269398222),(1448,1148545463832068262),(1453,53332018757692),(1454,69825498357789),(1455,67076383744045),(1458,53332622778385),(1461,262463237744553761983627837444),(1463,14610298739071461736514),(1470,4362584093),(1478,572004986935435337),(1480,144297005627689582487645614026992335765508),(1482,46733271146525),(1485,53332622876737),(1486,120960574890117),(1489,9076834016644946051240),(1491,9445881521099197178046),(1495,69825498636350),(1496,14905541226988472623148),(1499,13355434071),(1504,1153045214564786336),(1507,436895898468065297),(1508,8781690634855623934039),(1512,2150190453584401461496005454520324),(1513,1315893708569132548068715563213403113769811972),(1514,7248502869),(1518,1153061709118496958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77213dc1390839 0xf1c3d241dd8456 0x9b40b682a68557 0xccc3a542ef8486) (w 0x70403183848623 0x1c38f41c18366 0xb3c29481010e3a 0x8940a3819d0b4a)) (q (w 0x67602882430362 0x86e10d81410e41 0xe2411988fd1425 0x86a112c0510de2) (w 0x9b408082250bda 0x180c121819d109e 0x50407f419d8212 0x9c4005826905de))) (q (q (w 0x90c0a685ed009a 0x67408089f70c06 0xc0c12586e08017 0x30c38040ff801e) (w 0x20dc06680ff0baa 0x1c0c2ea86ec833b 0x158a0cec19d00be 0x15dc1368ba30c86)) (q (w 0x7042a98067109e 0x90c381835b0dda 0x50422180c10c06 0x2c082819d087e) (w 0x2582033c10101fa 0x17fc13387bf109e 0x83c02f881d01fe 0x10fc0a086030486)))) (q (q (q (w 0x404082819d00ce 0x2e8a033c0fd0212 0x213c48e826d11b6 0x2b403081c1008e) (w 0x19c39087050de2 0x40408286030486 0x2e07e81090016 0xf9c06a81b3074d)) (q (w 0xb3c153863d01d2 0x180c12180ad05ca 0x161420f8643005a 0x1af2033c00b01fa) (w 0x151c2e983050b3a 0x19c0b88739011a 0x10fc0ce40678016 0x3f408081050282))) (q (q (w 0x2baa033c067011b 0x2d1c074892705a2 0xf9c2c787310c7a 0x7ac153857f059e) (w 0x3f412180ad05ca 0x676033800b005a 0x20b20d9c3e10dd9 0x19e0ce80670212)) (q (w 0x1c020cec109082d 0x4140e0c70300be 0x86e02f80fe83d7 0x1bb2112c5ff06b6) (w 0x30c0f5421b8436 0x23406b821b008e 0x101c1c58072808f 0x70422d8061100e))))) (q (q (q (q (w 0x1eec40f81050bb6 0x86c1da88f10f96 0x35c11284b700ce 0x3f402380cd087e) (w 0x1f22023c08d015a 0x19c08487dd11e2 0xe743f74047808e 0xcd427740678ad2)) (q (w 0x285c0108a4e80e7 0x2362a880168043 0x6ea02cc2a900b1 0x46c10f41bb8882) (w 0x87e2fe897883d7 0x1cea112c2430671 0x180c1d342678bfa 0xbbe2ab83a284e3))) (q (q (w 0x21d2192c2910cbd 0x155c51c43398ab2 0x33e0f380ce86bb 0x1fe2135c29104d5) (w 0x1824150436388ca 0x3ee29b80fa8543 0xd9a095c3470255 0x7e414f436786f6)) (q (w 0x150413f83e683f3 0x5a13fc5e50ba2 0x89c00b42238446 0x5260a48016844f) (w 0x5a0a3c147002d 0x8bc00b42198432 0xdb62a68016845f 0x5a1bdc543002d)))) (q (q (q (w 0x151c00b43818a9e 0xe2e2a48016870b 0x5a119c233002d 0x87400b4187830e) (w 0x1460288016843b 0x5a02ac055002d 0x13400b405780ae 0x1260248016809b)) (q (w 0x5a0a6c14d002d 0x5c400b416d82da 0x52e0a5801682e3 0x5a0a8c151002d) (w 0x62c00b41898312 0x6560ca80168317 0x5a0c9c193002d 0x65c00b419b8336))) (q (q (w 0x5d60bb8174802f 0x5620adc17702b5 0x5dc0ae415982ee 0x5de42783a482bb) (w 0x11220cbc5f90651 0x224c3d443298bfa 0xa6c342818c873b 0xe9622e89bc8747)) (q (w 0xe9e157814f0a09 0x141427f81d702b1 0xef60b8852282b3 0x1b9a1e2c2310335) (w 0x15450a43cb8df2 0x15f43164055811a 0x72c3be43cd8bea 0x109a1e7c7830ef6)))))) (q (q (q (q (q (w 0xa4404c845b018a 0x24bc1b686d487c3 0x32c37686d70646 0x182c18640cb8882) (w 0x189c38885690d22 0x116c36a89fb0c46 0x32c213874b0dda 0x8140f183e10262)) (q (w 0x3f444f82dd02f6 0xc0c3688161165e 0x32e0b886ef0522 0xc3602b808d06e1) (w 0xf861b685ef0a09 0x1aca064c0c90645 0xf2c1f3c1170482 0x52c5e3800f02da))) (q (q (w 0x66c1ee86f10dfa 0xdbc52980550646 0x1b5436b83a700ae 0xc0c294852b0a62) (w 0xf2e37083050612 0xf2c1f5c0070dd9 0x90c2bf83ed8dc2 0x5c4377816d02be)) (q (w 0x5c41f686ee87e3 0x116c06580ee87db 0xa441f680af0132 0xfc40e9814703aa) (w 0x10fc37840cb8262 0x116c2368095084e 0xa44007809904b6 0x61c09883030196)))) (q (q (q (w 0x191401440cb828e 0x102437884c70d9a 0x110421f86ed0dae 0x51e20c83890706) (w 0xfb636b892f0dd9 0x1b9c2668147061a 0x6c40eb81d30196 0xe2418286d50606)) (q (w 0x142c0c3818b02c2 0x146c22083ec8197 0x1b5418180cb02be 0xdc2065c161060e) (w 0x5c437741478882 0x2c6a0d8c14b0196 0x227413841b7836e 0x146401485790c8a))) (q (q (w 0x3c14e85f7031a 0x159c0db86e707ce 0x1bb422683a70682 0x5b437780cb0a62) (w 0x4c418481b102e2 0x1b5c0c381610832 0xc140c4818b028e 0x180454240cb8606)) (q (w 0x146c0ae830c828f 0xfaa0aec1cb0882 0xf2a0c4c6d50a56 0x14cc37c86e70462) (w 0x6242a586ed000e 0xc1c182815d0dc2 0x214376418b8606 0x1b840c58189029e))))) (q (q (q (q (w 0x1bbc183830302ba 0x2161848305028e 0x14ac29983a70da9 0x1bbc18183eb0a52) (w 0x5761848305028e 0x15cc2d085970591 0xd3c1b786e70ba2 0x15c37c85050a06)) (q (w 0x14a429585330daa 0xc140a386ef0606 0xfac0ae80850612 0xb3432281fc810b) (w 0xa1414886e70c06 0xc34295829f02bb 0x72c22086d50a36 0x51c37780850dc2))) (q (q (w 0xc1418383090606 0x94c30c8244810b 0x1bb44978bd110fa 0x14ec3cd862b0ad6) (w 0x1b5c36882f90272 0x7f20a3c4e10bee 0xb344b94189859a 0x222a0c5c6030c8a)) (q (w 0x62c3738b270966 0x24bc2bc816102ba 0xe241c786ed0cd2 0x1bc404286d70a16) (w 0x191411880e08363 0x7f6236864c83a7 0xb2637382750dd9 0xc0c0d884d50046)))) (q (q (q (w 0x18820d8c6f1060e 0xdb422685670872 0x21fc12d434f8612 0x181c13843718132) (w 0x167c2ca85730c42 0xdc409885070ace 0x1bb41a0834f02b2 0x57436a86d70bde)) (q (w 0xc2418181b1010a 0x576183850b096e 0x10b42f781470da9 0x2bc183830309e6) (w 0x1bf4021849e828f 0xbb41028235030a 0x1a3c42d86af056e 0x4e44b483cd108a))) (q (q (w 0x1b4417c84e100ce 0x18242fb85330ce2 0xfb626386ec869f 0xd3c36a81cb0dae) (w 0xa4414486e7022e 0x116c3118b5f050a 0x10645ae800f028e 0x51e0ae87a90c12)) (q (w 0xbdc17a82790569 0x57612581250c92 0xbb4074828101a9 0x10b422d8627050a) (w 0xdd400780af022e 0x144034815d0de2 0x6dc37382310336 0x159c2b88307071e))))))) (q (q (q (q (q (q (w 0x13fc09880cb0296 0xc0c2f7836d07c2 0x51437740698612 0x32e18283090362) (w 0x10b4376845b05d1 0x1bb206ac3030b9e 0x35428e85790a4a 0x35618283070612)) (q (w 0x1b542bc86690dd9 0xffc0c640e98dde 0x16cc2b38a27167e 0x3a443d864b0462) (w 0x1bbc2708671079a 0x2b1400780af01aa 0xbe406587a90c12 0x1a436a85370da2))) (q (q (w 0xe2425b83830812 0x3a637e83e906ae 0x1bbc0d883ed0f51 0x51603486d5096e) (w 0x22c031815f0645 0x2bc08a80d507ba 0x8cc0288b5d001e 0xe1406580e90f52)) (q (w 0x12dc03486d5028a 0x356220830c8197 0x8cc3738b110df9 0x3c14e82050462) (w 0x1b5c06586f10496 0x3a6181830501aa 0x1720a2c5f90dd9 0x15a4187892d08e6)))) (q (q (q (w 0xbf4349898d042a 0x5ec347868d0caa 0x40415e82b905c6 0xbe409f86ed16fa) (w 0x1a436a85370da2 0x514125800f053a 0x35436b80cb0de2 0x1ea202ec303060a)) (q (w 0x1bb415b82cd1272 0x1b9c092864905ea 0x32c37880e900ba 0xc0c18280d50dae) (w 0x1b540e586d680bb 0x1bc2034c5390a7a 0x10fc00d872d03fa 0x233412d85cb047a))) (q (q (w 0x4e44d3829f0ef2 0x21fc13540cb8832 0x4c428385670226 0x32c36a85ef06e2) (w 0xc0c3738291060e 0x17e402e80690612 0x51c37740d58dda 0xc0c2f781590a7e)) (q (w 0x16c2074c05d0612 0x96c12a8299026e 0x3c215829d012a 0x3a4378824b087e) (w 0x14fc37783070682 0x72c2f786d702b2 0xc2418186d105f2 0x1bb42fc805d00d2))))) (q (q (q (q (w 0x174034829e81d3 0xa7421f80e90daa 0x516181824b001e 0x1740a281470de1) (w 0x1ea41ee82e8828f 0x1514042836b02b3 0xc0c22084f308b6 0x1ea4489835282bb)) (q (w 0x15a4229833882bf 0x1ba45c641b1935a 0xd9c0d887a50c3a 0x1b5c0af82670a4a) (w 0x45c0a386ef02ba 0xa1414e829b001e 0x51437880cb0c56 0x17e403486d105f2))) (q (q (w 0x1b5409c80d50dda 0x1902007c05d01d2 0x116c164405d8486 0x10ac21f867b0de2) (w 0x2d41548023060e 0x69a007c303001e 0x1bf43d486ed0222 0x1b9c1818055010a)) (q (w 0xdb41d34055860a 0x1541a586d680d3 0x8c00786e10de2 0xc0c18480690daa) (w 0xe3c1c1800f0912 0x122437840558712 0x1b8402a846500d3 0xe241c78383001e)))) (q (q (q (w 0x294337803280ab 0x2d6c09d8091052e 0xe444188acf114a 0xce3ce84650626) (w 0x15400784e70365 0x159c595839c8123 0x14a429984ff0dde 0x1bb4378800708ca)) (q (w 0x24436a82af0912 0xe0c1c7838900aa 0x1b841848303060a 0x2143d44055801e) (w 0xbe429e86d701e2 0xfac00786e10da2 0x1bb2048c00f0dc2 0x1b8404886f100be))) (q (q (w 0x5641b74091801e 0x14dc36b8057010a 0x14a423283050606 0x1b8404886ed000e) (w 0x18141de4085801e 0x1b9c11883cb0dde 0x14a404286d50df2 0x1b8418486ed000e)) (q (w 0x2441828055001e 0xe0c1c7838900d2 0x187427a400f801e 0x15612b825b0b92) (w 0x6140c089210fe9 0x1f6c2e5872c80d3 0xcd40e6408584a6 0x12f4048c4c10776)))))) (q (q (q (q (q (w 0x32e08e8966814b 0x15c0cd40d58466 0x89c10e81bc81d3 0x4460b8819a81e3) (w 0xdca08ec4410631 0x24ea0a2c057011a 0xcbc281414782e2 0x263434741598ae2)) (q (w 0x57e0c687d282bb 0x86a0d3c04d10c9 0x92c05780cd004a 0x1dda012c43f024a) (w 0x6c625480cd82e2 0xbf4000804102d5 0x640a140018d02 0x8ec315801984aa))) (q (q (w 0x50e33b81af0512 0x103a0a4c1490325 0x2ad4573416b8582 0xa4442c80ec83fb) (w 0xa4414f40ed850a 0x2fc51942578a72 0x9e62e885e30c26 0x1574196817504d9)) (q (w 0x8c301824300ba 0x2e52140c2a9016a 0x5342124299851e 0x47608e8990856b) (w 0x240c00742c9811a 0x2c40a6825c85d3 0x207402b82c88163 0x1ef428580f70f5e)))) (q (q (q (w 0x44007425d800e 0x251c122862b1722 0x1f542708a830272 0x18243ec87af0396) (w 0x9742fc80070f7a 0x91647887810046 0x27bc35f84a905f9 0x4ac12283410dea)) (q (w 0xbde3ec87990bf2 0x6140b28a6f1089 0x104315818106c2 0x1f6434c86c5026e) (w 0x27bc37a82f70f32 0x97409582450682 0x60647887810046 0x72c3de840d0d0d))) (q (q (w 0x142c35a85310f5e 0x53c2d741818302 0x9760a8800e848b 0x6c60c081b10fad) (w 0x1e0217bc04d001d 0x1e9217cc02311e2 0x16fc21a86530786 0x272c10f882705f2)) (q (w 0x17e40c081b10952 0x1ebc0b886c68303 0x1f5435a85370a72 0x9843de82af000e) (w 0x6043ee824300ba 0x1ef447b87208363 0x2d604a80b5015a 0x1f5c1c280510221))))) (q (q (q (q (w 0x78410587370e0a 0x1f5416f820503ce 0x2d40d88285048a 0xaf440482bd008e) (w 0xe140cd4111808e 0x54437841b182e2 0x1f541b682618646 0x1440d887d70e6e)) (q (w 0x79c0f0820b0e0a 0x7861488b39040a 0xa440f082071671 0x1f72088c7810222) (w 0x4440f0c18103b2 0x1f540e587ae83cf 0x1ef42fc873712ae 0x11c412c420b800e))) (q (q (w 0x62a16fc29d0142 0x14cc105857902ea 0x1f740f387d702ca 0x5d608881df0302) (w 0xbd40c5c0c504f1 0x1914118863907f2 0x79e30181df0af2 0x3c1a081bb0f5d)) (q (w 0x5842ee898f116a 0x1c3de81e70416 0x5d408881810fba 0x15c118826083cf) (w 0x14a429886b50f5e 0x1f5c088817503ce 0x4440c087dd059a 0x15c22082c883cf)))) (q (q (q (w 0x88c026814884c3 0x17a42f58651001e 0x79c0a381710bae 0x1f740ef811102ea) (w 0xa243b941118302 0xbd4070818a828f 0x15e432286350c72 0x14cc00387bd0416)) (q (w 0x6043ee82cd0c06 0x222a0a4c1e10fae 0x10d445a848b0af2 0x6ec0bac7af0682) (w 0x5240b085dd131e 0x1c3de82cd0de2 0x1f5c0c087dd0a66 0x2414445414983c2))) (q (q (w 0xb3413081748317 0x7843eb81810fba 0x58400387bd0292 0x6ee02b83c482eb) (w 0x5d429485310f5e 0x5240f087d702c2 0x1c8409882de82eb 0x8c43de80e10646)) (q (w 0x14a435a86450396 0x78401181810fba 0x1ef20f3c14900ae 0x1ebc0f3800704c2) (w 0x250a0a4c14903c2 0x5d42fc85170b8e 0x1f5c0a483410a62 0x24c43eb414983c2)))))))) (q (q (q (q (q (q (q (w 0x5d62fc816102e2 0x1a6c0d782ad13f5 0x160c42786e3037e 0x15e420883c70316) (w 0xd0445a89430ffe 0x2d4402683048317 0x62c3eb83850362 0x4443ec879902ea)) (q (w 0x6043ee81490f02 0x2340d8811c82eb 0x5d43d7881d00ae 0xc8a08ec0070f7a) (w 0x1ebc02b817584ba 0x5c43eb86b50a62 0xbdc0cd41af8a52 0x47608e8529035e))) (q (q (w 0x227c15a85ff02d1 0x1e040b8800f033a 0x4ba0b4c2050292 0x6043ee812f8c06) (w 0x89c078823302d2 0x2274307411d823a 0x5cc4af8b2b0ae6 0x180c4a187d709c6)) (q (w 0x72c3d781810fba 0x66e4a187d682d3 0x8f418b856b16d5 0x9ec40e872d0c56) (w 0x95c09c89a70ef2 0x4443ec87990a72 0x5243c082910bf2 0x213c2cc419d8f7a)))) (q (q (q (w 0xe8417781bf041a 0x2c6c04c862b0472 0x66a04cc6030522 0x264098819b92be) (w 0x4440c087dd0ace 0x1ebc29e81490f02 0x26608e87d50396 0x5a442785730335)) (q (w 0x1ebc04c81b70262 0x1f740ce87d50396 0x5243c0811d0302 0xd1c46140998f7a) (w 0x1ebc3eb894114fe 0x72c4af869d0d5e 0x1f542b383a10dba 0x2a2431186cf0262))) (q (q (w 0x104458d8653134e 0x2642e585c30b8e 0x4743ec87990f7a 0x5243c082910bf2) (w 0x4cc12786da8133 0x66e44e866a82d3 0x18ac1778173037e 0x5a63eb861702d2)) (q (w 0x6dc410813302b9 0x11bc219848b02d2 0x138c59588bb0676 0x1f543eb880f0b0a) (w 0x103429485390a66 0x1e641488099000e 0x4440c087dd0fb2 0x5243c085f9023a))))) (q (q (q (q (w 0x1f5401687d68133 0x474099c5390a66 0x40e04c810282d3 0x57435787ff0639) (w 0x83452380110ad2 0xb8c0ad852f10ae 0x288419285410262 0x1e640238243084a)) (q (w 0x5243c081110fb2 0x1f5400387bd0552 0x5a404a811d033b 0x1eba0d7c1030132) (w 0x147c19d854506be 0x58427b84df0a4e 0x4ec4d0801b0026 0x19b420980a88027))) (q (q (w 0x213c13f8a470cba 0xc942a082e505c6 0x4c02382431442 0x6bc3eb86010b0a) (w 0x1ef415481030faa 0x25404c8169000e 0x4740c087dd0fb2 0x22e2009c1490f02)) (q (w 0xb9413f865d04be 0x1f540ce87d70b0a 0x4c442786f102ae 0x90c21283250a82) (w 0x4740c087dd0c06 0xaa40a48781016a 0x2660b480070f7a 0x14fc0b089e30a09)))) (q (q (q (w 0xbba054c4e309ca 0x233c0a381390742 0xa4412d8a3704d6 0x44408e80130132) (w 0x1e8a009c1490f02 0x65204cc17106f6 0x280205ac26d039e 0x18bc4088827036a)) (q (w 0x18242fd84e11212 0x15ac09e84f48207 0xb3412181528223 0xecc0b682248277) (w 0x34007413d8546 0x15cc11385b8801b 0x14fc47a414986da 0x55e0e881f482a7))) (q (q (w 0x162c2db80d31641 0xde400640d387ea 0x5a621f812507ae 0x65623b84af09b1) (w 0x16d20cec3f50019 0x2c620d7c3fd0aea 0x15c459041b5887e 0x8842c688fb0b6a)) (q (w 0x4ec146813d0766 0x11dc006413b8c06 0x6d41eb84d707ea 0x3a09ec43f024a) (w 0x28b441c41a7834e 0x88443282470072 0x49417a800f040a 0x90c2af800e836b)))))) (q (q (q (q (q (w 0x7464ef877c836f 0xea0f0c0130f91 0x29201dc09b0836 0x2cbc04dc29108ca) (w 0xa14058800e83cf 0x79c23284bd0122 0x6da0f3c109165e 0xabc12280c1017e)) (q (w 0x6de17b83228183 0x1e44205893f0149 0x1eec19887fe814b 0x79c0fac7ab0f82) (w 0x1e1429881d083cf 0x1f220f3c1e70ef6 0x1f5c298820b800e 0x79e0f387bd0f5e))) (q (q (w 0x1222110c35b0f95 0x190c036863b0c26 0x14403180d4844b 0x89415b84c50382) (w 0x180c3218b1d02c6 0x2ac10d40d58232 0x1a0c0a080d5077e 0x82206ac1e700be)) (q (w 0x1a8c2d682c7002a 0x2b433c82cf0bbe 0x159c0a08b6f0262 0x1b042ed885713ea) (w 0x1f2c18984e103ee 0x1e543e7864306b6 0x83c3d6805f0a62 0x79c02f80d50996)))) (q (q (q (w 0x128425388c0802b 0x5840f6818a81ab 0x250c2e3844b0a2e 0x14c43c887c30c52) (w 0x1f043dd83410bee 0x79a00ac0150f56 0x6da00ac0150686 0x28414e82590262)) (q (w 0x474070846501f2 0x1c29486450462 0x7d400a82d705ce 0x38644e89be8143) (w 0xb3417a82230432 0x14c432381250c06 0x83c02f87ab0682 0x8c00a80a108fa))) (q (q (w 0xbbc1354015802a 0x42404d40a1828e 0x50204dc1e1165e 0x247c00740f98232) (w 0x51e2218119023b 0x5141a4829901f1 0x234200844300ae 0x26e04d80150c86)) (q (w 0x6c17d8397156d 0x55424c8a910fe6 0x1194206878706ae 0x7443bf87810a56) (w 0x5404d87850686 0x1c7408780a48137 0x226c4f840a58efa 0x227c2778a2105ba))))) (q (q (q (q (w 0x42455f8b4502f6 0x1ef43c887c30662 0x1df43dd87c10522 0x13f42bb40f98136) (w 0x16e419181d70756 0x2bf4080879f040a 0x504200808d0c86 0x5402b8443028e)) (q (w 0x3e607c809b0efa 0xf8c0aac6930429 0xb740d588dd03c6 0x13bc0bd889f1442) (w 0xcc40848abf168a 0xa443de87910f86 0x62e3be87bb06ae 0xc540788187025d))) (q (q (w 0x1b4257848907e6 0x190c0a4884f02c6 0x14ac3df818b0802 0x5404d87c101f2) (w 0xc2c5578ac08137 0x10ec4fd84c115a6 0x13840848a0508ca 0x18a402b835b0f96)) (q (w 0x1f243e787cd0136 0x1c04684cb03a2 0x121402240f9802a 0x2dc1b940458282) (w 0x234200864315fa 0x110c02b835b0f96 0x5b415340b7800e 0xe040a78093016a)))) (q (q (q (w 0x2dc3e640938486 0x5400380f90996 0x180c04940b58136 0xb3c10e83228127) (w 0x5402b800f029a 0x2de05a85290136 0x24414b86b712f5 0x1ad42058adf147e)) (q (w 0x26c05b80470182 0x24c4174091816a 0x1dfc3c088d708ca 0x2d404d80150122) (w 0x83c29582208123 0x26c05a809100be 0x24e087845e8123 0x64a05ac14d0dc1))) (q (q (w 0x10f205bc269039e 0x3063dd87bd0662 0x190c221806f0289 0xb3c13f80c10802) (w 0x2d4191821d0b36 0x26c02b8603008e 0x5404680910efa 0x2874062830c80df)) (q (w 0xbd404680570646 0xd541188645059a 0x54046823109f2 0x6c200ac06f0c8a) (w 0x20e416882f701e2 0x16141c281710a12 0x6ba048c01500df 0x18dc13883bf044e))))))) (q (q (q (q (q (q (w 0x18040b8851f0bc2 0x26e32183850b0a 0x1e4a05ac11514e5 0xbcc0bf40c18aaa) (w 0x90c13681610d86 0x3c64dd81f2818b 0xd3207cc109113d 0x442e1841301a2)) (q (w 0x1b841ac8437086a 0xb3441e40118f86 0x28c2b088bc825f 0x30432d4145826e) (w 0x3e40f0414f857a 0x2e6c1d2849a81f3 0xa543478adf0c2a 0x9d43e7810905c6))) (q (q (w 0x5fe23282b9057a 0x3e40bf81330415 0x191438c40f98122 0xc2099c7850e4a) (w 0x4e4448818503d2 0x3e455482e68063 0x1f5c299820a82ff 0x3e40bf878103b2)) (q (w 0x25bc31340f98122 0xbba0bfc46516b6 0x616311862108de 0x14107857917a5) (w 0x5140608bdd0c72 0x11c30385bb0b82 0x190c15b82e3030a 0x3e4301805f0f2a)))) (q (q (q (w 0x196c15e82b90122 0xa1414880c4800b 0x17c15b8005018b 0x1604880f90c06) (w 0x53a062c2b70189 0x374448803102ce 0x1a0406282e3008e 0x2443ca87cf0cb6)) (q (w 0x17c3e780050c06 0x15140ab400581f2 0x190c2c28bdd03e2 0x17c17340318802) (w 0x1eb2002c0f9000a 0x14cc29e820f0062 0x25407540318122 0x50451b848100ca))) (q (q (w 0x3f408080470382 0x24414a82e3046e 0x58c1df831b05ce 0xc400281bf0c86) (w 0x1615b80f900be 0xb8416d8291008d 0x1c1738005800a 0x1f4341813280cb)) (q (w 0x24429e85330f0a 0x1e0435d878280fb 0x24429c85291132 0x1f4173840d0bf2) (w 0x160328005018b 0x83a06ec0230f05 0x1403280910a66 0x1eb4200812881d7))))) (q (q (q (q (w 0x14f429480eb0b0a 0x17c01886430122 0xd7a002c00500ca 0xe841ae817d067e) (w 0x20844fd81a10c56 0xa443448b2f041a 0x3042e081b88063 0x81c018868d030a)) (q (w 0xa4400e8b2f041a 0x2bc41ef895c803b 0x5fc16c86150982 0x195434886c90db2) (w 0x2b7c23289fb0d1e 0x1b240848af08063 0x3643ce8033148e 0x119456f803113f6))) (q (q (w 0x81c10980070f9e 0xcc5784065841a 0x1e74523800b0d92 0x119401889fb01b2) (w 0x1e541098207041a 0x1c3e782e70f92 0xc2019c0050122 0xc61098207041a)) (q (w 0x14e403e87d70fce 0x1404880330a66 0x24403282e68067 0x1c3e48007000a) (w 0x14a404f803280cb 0x1f84018403380ca 0x1403285390066 0x78403280c50122)))) (q (q (q (w 0x7dc5908a3c8063 0xd6a019c4e706ae 0x81401987cb003a 0xefa00ec4cb0f9e) (w 0x245e080530762 0x814091801d0f5a 0x704203864300be 0x83c00280910426)) (q (w 0xe407d40098062 0x32c3ce8313108a 0x1f2c0228bd51042 0x1eb429f856703b6) (w 0x16140f883ef0b6a 0xb5c32182050012 0x1e543e7820d040e 0x84c0e0840700be))) (q (q (w 0x2601880050122 0x14a429983ef041d 0x84c0e084070012 0xc400282050122) (w 0x16018805f05ce 0xb8c0bd81e301e1 0x260848b250572 0x17dc3de83310021)) (q (w 0x7600287bb0f82 0x1eea018c2b903e5 0x4e40424033800a 0xbac5a282ef008b) (w 0x181c1988a890572 0xb7410382b7124e 0x1e443e1817b113e 0x7414880330bf2)))))) (q (q (q (q (q (w 0x42400280910f7a 0x3ba032c0050f7a 0xadc0ea842313da 0xa9c13f89270cd6) (w 0x116c05682e5059e 0x2443de858504ea 0xcc0328243000a 0x143de801d014a)) (q (w 0x239c367403385ae 0x211402286d90772 0x12fc51082eb11ba 0x81c1488073168a) (w 0x1f0c0bd82dd05c6 0x244148848b0f22 0x1eec08485f9000a 0x19600280330f7a))) (q (q (w 0xacc38086590365 0x1f0c51082e5054e 0x90c01680910f22 0x205400287bd008e) (w 0x12fc5a2845b08ba 0x122c0328047097a 0x24416b80a50066 0xce002801d0f7a)) (q (w 0x207422d88b91285 0x12dc091872f1382 0x8dc38080330c86 0x1efa032c0050122) (w 0x1ffc3d5804507e6 0xa442fb889f040a 0x1ffc40e4073872a 0x1cc080871d0402)))) (q (q (q (w 0x122c25884af0912 0x12dc11b870100ca 0xa4404880330c86 0x143e080050f76) (w 0x46458e822480e7 0x8dc158893f056e 0xcc32182d7000a 0x2c74244407d8122)) (q (w 0x2f0449f847901a6 0x24409180651382 0x1f04019864305ae 0x1c0411680050f76) (w 0x190c0b1800500fa 0x3fa032c0330c06 0x8dc035893f0156 0x2d2035c2d70426))) (q (q (w 0x12040568741100a 0x1b8447e801e80fb 0xb8c15b820504da 0x1f438e893f16fa) (w 0x1c0412182d70246 0x7e24483fd00d6 0x2c03284b1095e 0x244019800500e6)) (q (w 0x25442da400b8c06 0x58c579822d0c0e 0x225c32640658b0a 0x172c11e865b0e5a) (w 0x1542b58001062e 0x1143bc89a7119a 0x17e43df813904f6 0x343dd839502a6))))) (q (q (q (q (w 0x101c032848b0962 0x1f0c14882370e02 0x161428580910c86 0x14019800b083e) (w 0x101c0e3881680ab 0xb84380893f040a 0x176415b82b105ba 0x180c048864305ae)) (q (w 0x11c019800b0b0a 0x7a032c00500aa 0x15402380650962 0x14301800b083e) (w 0x227a005c0910066 0x45408488fd0112 0x2cac1a884e300a6 0x1c0420282d7014a))) (q (q (w 0x1efc0168291129e 0x1eac29987c10a72 0x14048800b0a7a 0x107c0a9800c803f) (w 0x1ef2016c5850c86 0x2cac1a8802d003e 0x14e43e087ab0f7e 0x24400585330a7a)) (q (w 0x25f4465400b800a 0x2f240b08023025e 0x151424585e10f56 0x22644438ba70f7e) (w 0x244c3dd82cd090e 0x1df4322801d0b0a 0x7604880050016 0x1eec115834101c1)))) (q (q (q (w 0x23c0c4856505ea 0x1f0425b864510a6 0x4ec3be82cd0c06 0xd5c036800d07fa) (w 0x14cc1b482cd0ab6 0x2443be86450f82 0x7e002800b003a 0x6bc5e481731139)) (q (w 0x2e9c006848b0bc2 0x1eec166806d110e 0x7c2c28913083e 0x2c3be8645003a) (w 0x1abc4614005800a 0x764dd80308017 0x7e0878297007d 0xb60d1835d167d))) (q (q (w 0xb8c17082bd04c9 0x27441bf869d148e 0xc64dd83a51442 0x4ba019c0b3001d) (w 0xa44472403f846a 0x1560a5832280a7 0x70a032c11705d9 0x269c177406b965e)) (q (w 0xc841e840738ca6 0x1b7409b835d0d5e 0xa242b7862b134e 0x18240d1823b167e) (w 0x5a03ec45d08d2 0x11943e3401782a2 0x5b42d383c4810b 0x18402482a50116))))))))) (q (q (q (q (q (q (q (q (w 0x8c408d81eb0172 0x120c23d800c8093 0xa2414d868c80c3 0x22e2b981dc8113) (w 0x60a02ac38100a9 0x10ba047c165019e 0xdec28f40918ba2 0xbb204fc4e502e2)) (q (w 0x142416540a5846a 0x2ae152858902e6 0x2734484829b0e19 0x902056c6090a4a) (w 0x110448840b38ae6 0x2e629a8674816b 0x8d4031824105d9 0x5e1b680168183))) (q (q (w 0x12c06d872905fd 0x10142208b9d0656 0x31617b82e88097 0xe1c21440cb8232) (w 0x48c02882e8819f 0x1ee40e587e481a7 0x1b42c5812881b3 0x3ae1be84ba81c3)) (q (w 0x1ffa04fc605013d 0x9da078c3410ffa 0x8ec4e582c301e6 0x3ce30485f50512) (w 0xde28980370a29 0x63201ac03504a9 0x60a07cc29b0ad6 0x18242fa89dd00ee)))) (q (q (q (w 0x156429287d880ef 0x3fe1fe819c81f7 0xd614d81c90069 0x44208dcb2f02d5) (w 0x1404444411189c2 0x1dc32a41298c12 0x1934053803d0cce 0x96c3bc823d0036)) (q (w 0x14f409c862b04a6 0x1de160826e8037 0x14f42fa807d0959 0x1e941e0843480fb) (w 0x99c24a852500fa 0x29e29e8007165e 0x7ec29f83f501c1 0x1f434741378c86))) (q (q (w 0x4ee29e800704ce 0xb4021808f1089 0xb629e86f5023e 0xb409c862b0205) (w 0x4ac37a869d0276 0xd0429e800713de 0x230c5358134805b 0xd0400385f905de)) (q (w 0x1ea047c6910d62 0x14f4597808f07ca 0x255c41480b880f7 0x1b7444d800a8173) (w 0xab44f9856f06ba 0x14f400384ad167e 0x10c08f400b8682 0xb408883a30252))))) (q (q (q (q (w 0x1c4f7812b0dea 0x242a016c3410a7a 0xab437586230b06 0x2c047869106ee) (w 0x2e01683410a7a 0x24bc4d3831717a1 0x1f1a005c00b12d2 0x1fc5af4103800a)) (q (w 0x44623e877e80ff 0x11201ac0350141 0x14e413d88cd0742 0x112050c2910bf2) (w 0x4e42fc88cd1416 0x103424640458a72 0x1f4a095c007023f 0x1f3c597809b00ee))) (q (q (w 0x44203bc2910f9a 0x78403b877f034e 0x1bb4026887080ef 0x4d647880768137) (w 0x216401580531265 0x1b9c02682e90332 0x4c21f8171034e 0xbdc1e2402b870a)) (q (w 0xac1a1838502e2 0xae03b8013026a 0x1bc01482f70331 0xac037c38502e2) (w 0xae03b801300be 0xd5209ac3ad01dd 0x234321837301c2 0x38602b843f0802)))) (q (q (q (w 0x4c10788f10fd6 0xbf209dc0770056 0x2cbc09f898b02ba 0x32c392413f8bf2) (w 0x28840bd865b027e 0x1c2408284c50ff6 0x83c21f87e701a6 0x4ec3d986b90026)) (q (w 0x32e01587df00ee 0x1b3c2e280191635 0x196c46e86790db2 0x1c2408284c502f6) (w 0xa4421f87e701a6 0x4c10780cb09ce 0x1e1200cc0770056 0xac1078019034e))) (q (q (w 0x1ba009c0770026 0x2cbc0e180198832 0xb5c28580130d4e 0x1be24a80cc8057) (w 0x6628580130032 0x16a03bc8dd02a9 0x5ba02dc109092e 0x32e08b8121092e)) (q (w 0x2d2082c0290645 0x13437640b5822e 0x643bf8385078a 0x1dfa00cc1710056) (w 0x1bc009402b8236 0x3d43e941218a16 0x4c00287c70f16 0x48407ac0190a16)))))) (q (q (q (q (q (w 0xae07a850b0056 0x265c04c81ad013d 0x1c0b885290376 0x6400287c70fa6) (w 0x142c009806f0056 0x15c0b883c480df 0x45c04d40998716 0x2645668445034a)) (q (w 0x12dc015806f0f76 0x64002850b0026 0xae16b82288033 0x643c284970ffd) (w 0x13c457d819280df 0x95412980950262 0x2cbc06a87fe8133 0xc4204dc4e114f2))) (q (q (w 0x1e0c37380bf02a2 0x31442c80530136 0x1dec03781e1087e 0x1be00c878511e6) (w 0x1f9c00980090f65 0x26e1488019165e 0xa4459786a700b5 0x172c4a1405b80de)) (q (w 0x3f444f82050132 0xa444978161018a 0x23a04cc341087e 0x78c45c817b08e6) (w 0x225c4a181011442 0x23e1488b2f10ee 0x250c25385830861 0x9cc0a186e30ffe)))) (q (q (q (w 0x26406280fd02f6 0x266353843f0682 0x180c31c80330121 0x170427086ce8123) (w 0x24401bc579006e 0x190c03686d908a2 0xb8c15b821111ba 0x3f43fd8a2105ba)) (q (w 0x1ee406980c50dfe 0x10fc14886a70132 0x114419386d68133 0x33a04fc43f00da) (w 0x56406484cf07ea 0x213c0a582270292 0x17bc32180c5013e 0x14a435c853111f2))) (q (q (w 0x16c0f0843f0132 0x64265806f0136 0x2bc5ce88b280b7 0x295c25e871708b6) (w 0x110417480fd092e 0x1bc07081e080df 0x16c02b80190f16 0x94404a88b280df)) (q (w 0x73422d8469173a 0x2661488441165e 0x124c25f83e300ed 0x5ec35381e30132) (w 0xa44568889f05ba 0x1de22080c501fa 0x106404680e10209 0xa44171820500ae))))) (q (q (q (q (w 0x78422080c501fa 0x6402d806f00ee 0x1c94562870880b7 0x125c52b406f8f66) (w 0x3f403780f10e36 0x74c3228475107a 0x1be1188019059a 0x69c0f08acd0ffd)) (q (w 0x1ee400c87eb00b6 0x16c0d381e100de 0x8c417b817480df 0x6403785290d72) (w 0xd541c6406f80b6 0x2e7422d80db0982 0x2d400c800f0656 0x3f40d381e100ae))) (q (q (w 0x16c0378441018a 0x1f3c597800880b7 0x26148805b0f5a 0x10fc2ec84c30121) (w 0x237432186d9006e 0xb7417182b70422 0x1c0c07e87fb1442 0x1f2421f80d3018a)) (q (w 0x1f3c3e982910012 0x16c3e687ad0a62 0x16c3bf80190996 0x16c015801904c2) (w 0x6404d87848013 0x23c407b877a8057 0x982015c0090056 0x65a015c02b0032)))) (q (q (q (w 0xce40b6833d131e 0xbb422d845d054a 0x223439282310516 0x7bc5ae80d10196) (w 0x2cbc5d78661056e 0x643d984950c12 0x1445b28708806f 0x8c40ba84950032)) (q (w 0x1ecc01b85290d72 0x5c36b40378032 0x5b405687b1018e 0x31414582a508ba) (w 0x34438d811700ca 0x2cbc5d782b716ba 0x131c24a82310c12 0x69c0f08261006e))) (q (q (w 0x2400c84cb0056 0xae3e7806a802f 0x31201bc0170012 0xdc3e4843f049a) (w 0xde00b80090522 0xa2c376845b0091 0x2b345b28703045e 0x1eb45ae871f022e)) (q (w 0x1dfc09680090c52 0x1c7a024c017006e 0x12402b80b516ba 0x2401b877f025a) (w 0x21c3e34009802e 0x1cac14e8258802f 0xc8c1f381310806 0xf14118816d00aa))))))) (q (q (q (q (q (q (w 0x1a9404286f90f16 0x1c0f080570a52 0x543e383b5002e 0x1f0200bc0190012) (w 0x1263f380378322 0x12543be811f03a1 0x2400c804913ce 0x23c41a14049802e)) (q (w 0x5c004804903c2 0x1f9c01b80128093 0x4e00b80090032 0x2400c84cb0021) (w 0x4ac0098017092a 0x460098017092a 0xda400980f7002d 0x4600881e10092))) (q (q (w 0x2ec07989750d21 0x182459782c112fe 0x11bc3e780138522 0x1eec14882a10c46) (w 0x2400a87d30c12 0x5e00c80110996 0xd141b1807906bd 0xdfc001841b0076)) (q (w 0x17342bd817b066e 0x1eb429880170cc2 0x11bc230871f028e 0x1f3c59786230d06) (w 0xa444a687c90f9a 0x543e986090f76 0xe00880190012 0x5e0f082490fa5)))) (q (q (q (w 0x1eec00a80030222 0xe00c80110012 0xe841608013126d 0x18241488a891016) (w 0xc10382be8013 0x8dc00140118012 0x4614880108027 0x193200ac9810005)) (q (w 0x172c11e83170e5a 0x4e44d3877904b6 0x117433e40198006 0x29c09481c516be) (w 0x18240018b2f005a 0x172c5c6403784ce 0x1b9434685810ca6 0x87c597802d0002))) (q (q (w 0xc56182c30cc2 0xae01581e0805b 0xee148894f0005 0xc59780310f59) (w 0x7f2018c1090f9e 0x1bb4024c32b01ca 0xec38180310882 0x27fc3e940318e3e)) (q (w 0xc601880050f76 0x67a01dc0710451 0xcdc1d1823d007a 0xa140af82ef00e6) (w 0x34415b82c505da 0x1c7c08b849d1456 0x8a403e82e70c12 0x1c0c11a8b2f0006))))) (q (q (q (q (w 0x1eb4018877f0076 0xee20c84e70396 0xf608b84410d95 0x2d9415b80a50e05) (w 0x6c24e8a2b050a 0x1f2c07c803d0f5a 0x8a43e784190076 0xc438f877f022e)) (q (w 0x5c3dd401b8006 0x78401882e70036 0x1eec1d487d2802f 0x92c19986ec8037) (w 0xee12b80028063 0x10fc01d80310f95 0x12dc096877f0e3e 0xa840044031802e))) (q (q (w 0xc400283b5115e 0x12dc096877f0522 0x7a004c7cf002e 0xc60048017965e) (w 0xf5a01dc9830011 0x190c39783bf0246 0x54381803b0fa6 0xc40f0843f0012)) (q (w 0x245ae82288063 0xc6018877f025a 0xa740188b950f75 0x28438340098012) (w 0x253c00383570396 0xc600180090522 0x2cbc01882eb0dfd 0x1a9c0f08291129e)))) (q (q (q (w 0xc6001800905ae 0xedc44d81fb0f65 0x9d41cc8ad113d6 0x253c5978abf0212) (w 0x2403587b90522 0x72c16b86a70006 0xf64468819a8077 0x2cac1fb817307aa)) (q (w 0xf62c281fb09c6 0xa4459782eb0075 0x2416b86a703c2 0x12436a403b8006) (w 0xc05087b10882 0xec1758009000e 0x1a9c0f08291165e 0xc4001800905ae))) (q (q (w 0xc00c80a08063 0xa4400480070bf2 0xc401d872280a3 0x1e24125403180a2) (w 0xa44009403b8062 0xf5c0ca800c8027 0x1caa028c643063e 0x1bcc20380510022)) (q (w 0x1a9c01d8013047e 0x46018843f05ae 0x4414882370e0d 0xc4001843f04ae) (w 0x14447887e48027 0x1c8c08c8013080e 0xc421f82570022 0x86a008c0030012)))))) (q (q (q (q (q (w 0x712009c24b0666 0x211419c81290a22 0x41c4e683a50c7e 0x3442928267165e) (w 0x182400185f9092a 0xee3dc80318012 0x1bfc08b88950c8a 0x1560e5877b0f6a)) (q (w 0x1c3c02dc6451129 0x1c2c37d802d0196 0x242fc849716ca 0x1254068803680cb) (w 0x4ca01bc0090c12 0xc2c1b080a90682 0xc21083e90086 0x19402a406b8012))) (q (q (w 0xca202ac1e10022 0x34413380730b96 0x63400484950c12 0xbb414282c30006) (w 0x19143dc8baf056e 0x7843bd8895046a 0x1be08a81cb0012 0xbb4060808b0481)) (q (w 0x1fc42e5865280e3 0xc0048b2f0016 0x1fac29f80aa8017 0xa1415281df0016) (w 0x1e2c0148a3100e2 0x45403a8009000e 0x1ffc004400b806e 0x2c01e813280e3)))) (q (q (q (w 0x220a005c071022a 0x17e4005878700b6 0x1bc24b81150012 0x784008800900aa) (w 0x2964180400b8396 0x1bec4118045020e 0x125c0018007079e 0x110408e40558012)) (q (w 0xec37f405b822e 0x45c44a864500b6 0xc4a480af00aa 0x1b9a01dc01100ca) (w 0x1263bd88230092 0x1ee40228393175d 0x8d402d86450f62 0x1c001804903d6))) (q (q (w 0x24ba024c1150012 0xf4c030405582ca 0x186031822d01de 0xfdc1ed8873001d) (w 0xa0c49384590966 0x4cc0de889d048e 0xbf404481df00aa 0x1c00c8285092e)) (q (w 0xc00485f902ee 0xe4020806103c2 0x1e2c315828500d2 0x1e0c01b81390032) (w 0x17e44a480af000e 0x45403a80030012 0x784005803b0092 0x18412040418022))))) (q (q (q (q (w 0xa1403482ed0072 0x1f9409c80190c56 0x4400382350c8a 0x242fc8949015e) (w 0x7ac08a80750006 0xec0248041006e 0x2c4a481e10022 0x13c007400b8006)) (q (w 0xd9401dc44105d2 0x1c8c02281f90c3a 0x1c38d84410396 0x2c00481e10006) (w 0xdc035872a8083 0x191409740498e4e 0x1c5c01b82350e56 0x17bc02486f30e4e))) (q (q (w 0x2c00881e10082 0xdc51a89288093 0x1243918019050a 0x1c5c39380410196) (w 0x17e400381e10016 0x12d2005c0110012 0x1814287805108b2 0x1e1426f840104fa)) (q (w 0xa7c4b484f701da 0x1c1e7877b0272 0x85c21f84b70006 0x92c185847f015e) (w 0x24008800b004a 0x4e009800a806f 0x1e0c00c82850269 0x241ab80070bf2)))) (q (q (q (w 0x11fc01280370026 0x2c10b80af0496 0xbc40b440138022 0x122c016872b0033) (w 0x242fc8649027a 0xec38d8727087e 0x4400582170e2e 0x4600b800b8026)) (q (w 0x12ec384889b0735 0x18ec5ee848b021a 0x180c32282cd007e 0x1fc06c8607079e) (w 0xdd45ae8869008a 0xc003829d08da 0x78400880090016 0x269c1908a548023))) (q (q (w 0x27404b823b0cae 0x1afc12888450d56 0xa4c276820706fe 0x43c353879f08d6) (w 0x2cbc16b8093051e 0x7840058003000e 0x145a009c0110012 0x5e1a0807b02ca)) (q (w 0x1a9c008895f0f0a 0xdd42b384ad00fe 0x193c09888690b82 0x78423688cd0f06) (w 0x17e400580d700a6 0x4e00980090006 0x1c2405c816500f5 0x17bc3068645059a)))))))) (q (q (q (q (q (w 0x2d7400987070e1e 0x23344e78011158a 0x159c256807f053a 0x11b4327813106ea) (w 0x17e4005800303c2 0x17e400b40258012 0x1faa00bc0030012 0xfa01bc7e512be)) (q (w 0x4c01280370c8a 0x4c41ba856716ba 0x21a42e080170c9e 0x11b4466807f095a) (w 0xc005829d139e 0xbba008c1e10022 0xd406f82931436 0xebc40582a108e6))) (q (q (w 0xa7400180090bf2 0xb540f287b28027 0x5e42578579001a 0x2f7431d8639012a) (w 0x17143038af904a6 0x195403686d90d9e 0xae415b82bd041a 0x1a9c3218b7d10ee)) (q (w 0xf3c00980d90c06 0x10fc14f800706d2 0x24005829d0022 0x11cc4c6400d8006) (w 0x159c34681130002 0xdc15e820d148e 0x23c5be88770572 0x10fc14f800d165e)))) (q (q (q (w 0x2c14e89cf0022 0x1c01480030bf2 0x10fc14f80130012 0x2c001829d0022) (w 0x3404787088003 0x273c008843f053e 0x2400a8003053a 0x101c02840138016)) (q (w 0x4a00bc43f0246 0x400b8707026e 0xa7c0068357002a 0x2c14e8011087e) (w 0x12a401640018006 0x34009c0090bf2 0x56005829d139e 0xd7c2e5830b1619))) (q (q (w 0x4421f83410fe2 0x2c14e8009001a 0xdc05981b4804b 0xe424580250fd6) (w 0x192409282e9027a 0x1c00a878b0052 0xa74008843f053e 0x400180090016)) (q (w 0x5400987e4802b 0x4421f829f001a 0xc005829d139e 0x2c3452484d2802b) (w 0x9418583dd0916 0xd04021835f06c2 0x10fc00187850df6 0xa74004800d0022))))) (q (q (q (w 0x49400c40258016 0x9200cc643087e 0x5c00c8783026e 0xd5c00080150c86) (w 0x4421f829f001a 0x6001800b053a 0x2e33489ef1211 0x400288f10f8d)) (q (w 0x16ca006c009000e 0x8d420282ed088e 0x2400380050f8e 0x46000800d03a2) (w 0x45c00880310e01 0x149438e82b70af2 0x152c0f08b5d175e 0x143e387ab06d2))) (w 0x400681d10f86 0x1f1a008c009000e 0x43e180050026 0x9c009000e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14295040053),(1,434216),(2,2089172),(3,6980034645),(4,6980026421),(5,2576121065840441953229850540458028),(6,6979854389),(7,132),(8,125901061292085),(9,6979919925),(13,1144030860094914626),(14,2150175600420029899665064648343584),(15,53330743664669),(16,1416263397510015100891964621844779838797611040),(17,1581108),(20,139649050722388),(21,123153825841217),(24,4685950433463842021393),(25,1745045),(30,77077544427628940269691025),(34,30528587057080167267999785),(35,4362502177),(37,8265100722253897801861),(38,9195003944),(40,9408852906269581377696),(43,13490004008),(44,990910679572586548),(45,117111478821021),(46,14295728180),(47,15100207189),(51,67077122334797),(63,6174449709),(64,38386789261939053112442908),(70,15638011944),(82,869299194304921745),(88,103363018915880),(91,860291443683557416),(94,117107988668468),(97,117107183362100),(102,1040401339219894312),(104,67076719624269),(108,1144031411797000264),(110,125351036977204),(113,117110941655092),(116,1044945626281066536),(117,6815129815607733939395512234418209),(125,123153826013271),(127,15101280465),(129,14228111444),(133,120960776314932),(141,69825834000437),(148,4685909891719534911533),(153,1148544355662299164),(155,1148544913942257864),(166,90718635196456),(173,1026915284114505769),(177,140754602934444),(182,11745419304),(184,15503515688),(192,123153825923159),(198,8523710524),(199,314470321470447075263718572076),(200,69826102698069),(212,77380661339775981498007756),(229,15369674953),(232,116561118298176),(240,1835104),(242,1013427027905683604),(257,1148544913942053057),(270,11879702568),(276,8456421440),(289,1466420),(305,1098976176620339252),(307,69825498636335),(311,38387305941911552959955004),(320,9408875422614624305193),(340,16443416628),(341,4095636603756207259692),(346,117106914263080),(370,140203236147375),(383,8560248631284561641617),(385,1613956),(412,33551455035463848864268334),(417,123709286776896),(436,15101075528),(463,4021840607618468773892),(474,139653077958782),(484,314468810091766577252920623133),(487,864746109674258496),(509,9445881510652964102334),(530,14295531572),(588,53332153114692),(611,572013784035156041),(630,436896997912944672),(646,7084401000295847854108),(656,572010484829167648),(658,69826371133527),(672,1098976177224319028),(686,73751559406502079957729332),(687,9002983983357046595636),(689,1153051262549614759),(703,959364588843016244),(712,972888031169126452),(750,14161526950),(760,8117526774614707970100),(767,15369019444),(816,8523726942),(837,123709756710964),(850,1144040764491153513),(852,53332622712861),(868,3318097),(875,13422854216),(883,12885983296),(886,1081430),(967,125357748199465),(978,4095636594410358423596),(994,67076987822125),(1023,56631157776457),(1034,35737148137504),(1038,119303454752840),(1041,977386677893398592),(1050,8523726910),(1052,127006345150630),(1058,262470492037476332793191841836),(1063,17114325164),(1084,69823350833184),(1097,8523710556),(1100,140203303690433),(1111,2080887),(1144,8523538497),(1158,74357719601440902302253256),(1167,972888031169323141),(1173,127006345150639),(1179,8523595838),(1184,126457259827241),(1186,6510329885),(1187,572014334059495469),(1191,436884902009708561),(1193,628933389016735290321900470288),(1194,126459138875433),(1200,74355948470745069173530697),(1224,1044953874295750788),(1253,69826907979835),(1255,876604),(1262,572024230804594735),(1287,14832607359),(1293,69823350923296),(1311,53332622876704),(1325,121502545199136),(1352,53332153114644),(1372,8302007727800624390277),(1382,17046446175),(1388,139644487041056),(1424,1049465172316979241),(1431,67),(1454,69825498357789),(1486,120960574890117),(1495,69825498636350),(1496,14905541226988472623148),(1499,13355434071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xa1408b80a50e01 0x11438e82b70062 0x7843df8b5d175e 0xc00983690022) (w 0x1c3e180050f8e 0x400681d10012 0x1eb40e587ca8003 0xc00085390a7a)) (q (w 0xedc09487a48013 0x181428e890d0676 0x17e429985291396 0x12540e5894109ca) (w 0x24292857904ce 0xf2006c0030002 0x253c38d86ff022a 0x80c1e78291003e))) (q (q (w 0x72c4a0800d01b2 0x14e429e8419165e 0xf3a006c0030002 0x2d74391805b11e2) (w 0x14e429e80090832 0x4001800d0f1e 0xbfc19583028023 0xa444a78707080a)) (q (w 0x4406c8899079e 0x14a4006878f12aa 0x429c853d0832 0x190c0d4400d8006) (w 0xf3c47880088023 0x4dc06c841906d2 0x340f081cb1282 0xc000853d0a72)))) (q (q (q (w 0x4447880d88027 0x2554200803303ca 0xda41e780130f1e 0x1064004800d03c2) (w 0x429c853d0a52 0x2cbc00d40098006 0x1472006c009000a 0x13943028579176e)) (q (w 0x1f1c3e084950a4a 0xc00085330a52 0x460068009000a 0x41c219833b12a5) (w 0xe7c4498acd15b2 0x126403f80a30616 0x4420684651522 0x14cc29c853d001a))) (q (q (w 0x1445780030002 0x46c1da400d8012 0x14f41b48343000a 0x14cc004800d03c2) (w 0x782006c0010006 0x1f2c3f2805f0322 0x1400687bf0fc2 0xc00085390012)) (q (w 0x8a001c3c90003 0x1ffc19c40098002 0x12f4276826708ba 0x182424a852501a2) (w 0x42ff800e801b 0x1e3400f871a8023 0x4011877e8027 0x5e0008262802b))))) (q (q (q (q (w 0xaa200cc0010179 0x4121401b8002 0x8e000850c803f 0x1572012c0010a81) (w 0x42af402d8002 0xd6000857e8063 0x17c201bc0010b21 0x404040398002)) (q (w 0xf600084248077 0x38a01fc0010185 0x434540418002 0x11600080588087) (w 0x11a024c0010299 0x408540478002 0x14e000805c809f 0xa0202ac0010161))) (q (q (w 0x415a40598002 0x600080dc80b7 0x20d414382950555 0x1df202ec26f126e) (w 0x143e9405f8012 0x64024801680c3 0xac3bf40198036 0x234074402b8012)) (q (w 0x1ec40b6821d00c7 0x4400f84c7006a 0x1b2407584bc80cb 0x3445d8818f0016) (w 0xaec2ac857b128e 0x14ac27089370cc2 0x1efa005c609092a 0x1c8c023852100ca)))) (q (q (q (w 0x12543548b2f0016 0x3436b400b8022 0xd40b6821d00c6 0x3600f804700b6) (w 0x7c0b8802d1071 0x6c019800d0e4a 0x1f02006c4950d52 0x11c0668495147e)) (q (w 0x2cbc005800d092a 0x23402b89908017 0x7443bd882300b6 0x1e0c29584c7000e) (w 0x3343c2400d8022 0xac24a800b001a 0x3652d8b9c8017 0xb648f80e70089))) (q (q (w 0x99c2fe88150041 0x11c24a860901a2 0x86597802b01f6 0x2c842b385630bb9) (w 0x6340178b9d0072 0xd4142815b1256 0x7c029803d004a 0x7bc38b803b08b6)) (q (w 0x24dc0018661056e 0x2cbc01087870066 0x192c015800b092a 0xe008801b0c52) (w 0x443c1853903a1 0x2c0018021005f 0x2e012815a8007 0xaa001c0090005)))))) (q (q (q (q (q (w 0x1f2a001c0030302 0x23c400040218022 0x2112010c0210022 0xf1c251805d00ce) (w 0x21e441a893713ba 0x17d43e28a1b0582 0x11c3e780210c12 0x14a00ac015165e)) (q (w 0xc21f804f141e 0x5647880148043 0x241a1805b0dcd 0x1c5a001c0150006) (w 0x24017402b8012 0xe00a80030042 0x2e008800b002d 0x17a00ac049016d))) (q (q (w 0x64376401780a6 0x860018061003e 0x6600f8019001d 0x40c00286a5000d) (w 0x4428580210032 0x6400240218006 0x15200cc0030fd6 0x20e4007804d002a)) (q (w 0x8400f801902e2 0x56014803c801f 0x40a00cc0030f8e 0x4c3bd40218006) (w 0x39c02581268027 0x110401b8029973a 0xcc029800b0f5a 0x3c00f801b0012)))) (q (q (q (w 0xb6220802c805f 0xb437f81150105 0x6c005803503fe 0x32016c00f0066) (w 0x84c0168013092e 0x2402382e3040a 0x2c0138053050a 0xf400f80330036)) (q (w 0xa4018400d801e 0x78400688230ef6 0x2c01f8053005e 0x94427826d0012) (w 0x180c01080330036 0x26007801f0032 0x142006c0030029 0x4e021811901fe))) (q (q (w 0x213c02c84d107f5 0x2c0128ab90062 0x6c00f803d009e 0x12dc40e80130066) (w 0x840078009001a 0x81c4e7801c8013 0xa1417182dd041a 0x3c0238b2f00a6)) (q (w 0x4ca005c00903c2 0x8c16982e512c2 0x7c06b8041002e 0x600880010c06) (w 0x125c00089450055 0x2c00681e10452 0xc08180030012 0x58c26180508003))))) (q (q (w 0x10fc01280ff009e 0x190c00f80330086 0x400c80210036 0x182004c4190003) (w 0x43f28539000e 0x4400780030012 0x9000a 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h15 h28 h44 h60 h62 h64 h75 h76 h81 h91 h92 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1168 85),(R u120 Z2054 120),(R u121 Z3036 121)⟩,⟨(R Z377 u136 136),(R u85 Z1487 85),Z2370,Z3501⟩,⟨(R u15 Z780 15),(R u37 (R u1 Z1678 1) 37),Z2589,Z3907⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1889 101),(R Z2829 u56 56),Z4070⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1217 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z478,Z1521,(R u15 Z2395 15),Z3599⟩,⟨(R u76 Z820 76),Z1737,Z2643,Z3952⟩,⟨(R u21 Z1045 21),(R u37 Z1913 37),(R u120 Z2899 120),Z4092⟩⟩,⟨⟨Z157,(R Z1256 u27 27),(R u76 Z2264 76),Z3263⟩,⟨(R u76 (R u75 Z595 75) 76),(R u15 Z1563 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨Z904,Z1773,Z2676,Z4006⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),(R u57 Z2923 57),Z4117⟩⟩,⟨⟨Z284,(R Z1337 u92 92),(R u62 Z2335 62),Z3359⟩,⟨Z687,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3818⟩,⟨Z936,(R (R Z1843 u44 44) u164 164),(R u101 (R u85 Z2742 85) 101),Z4036⟩,⟨(R u21 Z1130 21),Z2018,(R u121 Z2939 121),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1188,Z2059,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z404,(R u62 Z1507 62),(R Z2380 u126 126),Z3517⟩,⟨(R u15 Z787 15),(R u101 (R u65 Z1704 65) 101),Z2593,Z3911⟩,⟨Z1018,(R u101 Z1894 101),(R u120 Z2839 120),Z4074⟩⟩,⟨⟨(R u65 Z68 65),Z1222,Z2166,Z3211⟩,⟨(R Z483 u12 12),Z1537,(R u15 Z2401 15),Z3633⟩,⟨(R u21 (R u1 Z836 1) 21),Z1752,Z2647,Z3956⟩,⟨(R u21 Z1050 21),(R u101 Z1936 101),(R u120 Z2903 120),Z4102⟩⟩,⟨⟨Z179,Z1288,(R u37 Z2278 37),(R u120 Z3310 120)⟩,⟨(R u76 Z602 76),Z1583,Z2470,Z3694⟩,⟨Z921,Z1783,Z2683,Z4020⟩,⟨(R u21 Z1083 21),(R u37 Z1974 37),(R u57 Z2927 57),(R Z4124 u107 107)⟩⟩,⟨⟨(R Z296 u69 69),(R u91 (R u75 Z1384 75) 91),(R u62 Z2343 62),Z3415⟩,⟨Z718,Z1647,Z2547,Z3824⟩,⟨(R Z957 u27 27),Z1857,(R u62 Z2770 62),(R Z4040 u107 107)⟩,⟨(R u21 Z1140 21),Z2029,(R u121 Z2943 121),Z4149⟩⟩⟩,⟨⟨⟨Z35,Z1196,(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨(R u1 Z415 1),(R u62 Z1513 62),(R u15 Z2386 15),Z3525⟩,⟨Z797,Z1725,Z2613,Z3941⟩,⟨Z1028,(R u101 Z1901 101),Z2850,Z4081⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1226 120),Z2181,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u76 Z499 76),(R Z1548 u126 126),Z2416,Z3641⟩,⟨Z883,Z1756,(R u60 Z2655 60),Z3987⟩,⟨(R u85 Z1060 85),(R u101 Z1940 101),(R u120 Z2907 120),Z4106⟩⟩,⟨⟨(R u76 Z184 76),Z1305,(R u101 Z2304 101),Z3321⟩,⟨(R u15 Z622 15),(R u91 Z1592 91),Z2477,Z3765⟩,⟨Z925,Z1797,(R u120 Z2692 120),(R Z4024 u107 107)⟩,⟨(R u85 Z1106 85),(R u101 Z1987 101),(R u121 Z2931 121),(R Z4128 u107 107)⟩⟩,⟨⟨(R Z323 u5 5),(R u21 Z1452 21),(R u62 Z2348 62),Z3449⟩,⟨(R u15 Z727 15),(R Z1655 u92 92),Z2560,Z3868⟩,⟨(R u91 Z971 91),Z1868,(R u120 Z2791 120),Z4044⟩,⟨(R u21 Z1145 21),(R u120 Z2043 120),(R u121 Z2981 121),(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1213,Z2117,(R u62 Z3167 62)⟩,⟨Z466,Z1517,Z2390,Z3559⟩,⟨(R u76 Z816 76),Z1729,(R Z2619 u179 179),Z3948⟩,⟨(R Z1039 u92 92),(R u37 Z1907 37),(R u120 Z2891 120),Z4085⟩⟩,⟨⟨Z141,Z1235,(R (R (R Z2194 u11 11) u44 44) u171 171),Z3259⟩,⟨Z503,(R u15 Z1556 15),Z2437,Z3651⟩,⟨Z898,Z1763,(R u60 Z2662 60),(R Z3997 u107 107)⟩,⟨(R u85 Z1068 85),(R u37 Z1959 37),(R u120 Z2911 120),Z4113⟩⟩,⟨⟨Z247,(R (R Z1313 u58 58) u154 154),(R u101 Z2317 101),Z3328⟩,⟨Z674,Z1620,Z2485,Z3810⟩,⟨(R Z930 u81 81),Z1821,(R u37 (R u21 Z2716 21) 37),Z4028⟩,⟨(R u85 Z1111 85),(R u101 Z1997 101),(R u121 Z2935 121),Z4135⟩⟩,⟨⟨Z371,(R u85 Z1475 85),Z2359,Z3491⟩,⟨(R (R u15 (R Z745 u11 11) 15) u143 143),Z1659,(R (R Z2566 u58 58) u178 178),Z3901⟩,⟨Z990,(R u37 Z1875 37),Z2806,Z4066⟩,⟨(R u85 Z1158 85),Z2048,(R u60 (R u57 Z3002 57) 60),(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1170 85),Z2055,(R u121 (R u91 Z3038 91) 121)⟩,⟨Z400,Z1496,Z2373,Z3503⟩,⟨(R u15 Z781 15),(R u101 (R u65 Z1692 65) 101),Z2590,(R Z3908 u107 107)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1890 101),(R Z2830 u56 56),Z4071⟩⟩,⟨⟨(R u65 Z64 65),Z1219,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z479,Z1527,(R u15 Z2398 15),Z3604⟩,⟨(R u76 Z821 76),Z1749,Z2644,Z3953⟩,⟨(R u21 Z1046 21),(R Z1931 u166 166),(R u120 Z2900 120),Z4093⟩⟩,⟨⟨Z160,(R u121 (R u91 Z1265 91) 121),(R u76 Z2267 76),(R u120 Z3298 120)⟩,⟨(R u76 (R u75 Z596 75) 76),(R u15 Z1569 15),Z2465,Z3670⟩,⟨Z906,Z1774,Z2677,Z4015⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),(R u57 Z2924 57),Z4118⟩⟩,⟨⟨Z287,(R Z1338 u92 92),(R u62 Z2339 62),Z3380⟩,⟨(R Z692 u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2511,Z3820⟩,⟨Z942,(R (R Z1844 u44 44) u164 164),(R u101 (R u85 Z2745 85) 101),Z4037⟩,⟨(R u21 Z1131 21),Z2020,(R u121 Z2940 121),Z4143⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1190,Z2064,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z405,(R u62 Z1510 62),Z2382,Z3519⟩,⟨Z791,Z1712,Z2594,Z3912⟩,⟨Z1019,(R u101 Z1895 101),(R u120 Z2840 120),Z4078⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1223 120),Z2167,Z3231⟩,⟨(R u76 Z496 76),Z1538,(R u15 Z2402 15),Z3635⟩,⟨(R u21 (R u1 Z842 1) 21),Z1753,(R u60 Z2649 60),Z3960⟩,⟨(R u21 Z1052 21),(R u101 Z1937 101),(R u120 Z2904 120),Z4103⟩⟩,⟨⟨Z180,Z1293,(R u37 Z2287 37),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u76 Z609 76),(R u91 Z1584 91),Z2472,Z3742⟩,⟨Z922,Z1784,(R u120 Z2685 120),Z4021⟩,⟨(R u21 Z1085 21),(R Z1983 u167 167),(R u57 Z2928 57),(R Z4125 u107 107)⟩⟩,⟨⟨(R Z298 u69 69),(R u91 (R u75 Z1387 75) 91),Z2344,Z3417⟩,⟨Z719,Z1648,Z2548,Z3825⟩,⟨(R Z962 u27 27),Z1865,(R u62 Z2771 62),Z4041⟩,⟨(R u21 Z1141 21),(R Z2032 u56 56),(R u121 Z2944 121),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1199,(R u57 Z2080 57),(R u121 Z3143 121)⟩,⟨(R (R Z429 u11 11) u137 137),Z1514,Z2387,Z3545⟩,⟨(R Z803 u12 12),Z1726,(R Z2615 u179 179),Z3943⟩,⟨(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),Z2858,Z4082⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1227 120),(R (R Z2191 u44 44) u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u76 Z500 76),(R Z1550 u126 126),(R (R Z2430 u79 79) u107 107),Z3644⟩,⟨Z894,Z1758,(R u60 Z2656 60),Z3990⟩,⟨(R u85 Z1062 85),(R u101 Z1941 101),(R u120 Z2908 120),Z4107⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3322⟩,⟨(R Z643 u5 5),(R u91 Z1597 91),Z2482,Z3767⟩,⟨Z926,(R (R Z1813 u67 67) u107 107),(R Z2697 u124 124),Z4025⟩,⟨(R u85 Z1107 85),(R u101 Z1988 101),(R u121 Z2932 121),(R Z4132 u107 107)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),(R u21 Z1455 21),(R u62 Z2349 62),Z3475⟩,⟨(R u15 Z728 15),Z1656,(R (R Z2562 u58 58) u178 178),Z3896⟩,⟨(R u91 Z980 91),Z1869,(R u120 Z2792 120),Z4045⟩,⟨(R Z1154 u151 151),Z2044,(R u121 Z2982 121),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1214,Z2135,(R u62 Z3168 62)⟩,⟨Z469,(R u62 Z1518 62),(R u15 Z2391 15),Z3560⟩,⟨Z817,Z1732,Z2627,Z3949⟩,⟨(R Z1040 u92 92),(R u37 Z1908 37),(R u120 Z2892 120),Z4086⟩⟩,⟨⟨Z148,(R u57 Z1242 57),(R (R (R Z2195 u11 11) u44 44) u171 171),Z3260⟩,⟨Z504,Z1557,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3661⟩,⟨Z899,Z1765,Z2663,Z3999⟩,⟨(R u85 Z1073 85),(R u37 Z1960 37),(R u57 Z2919 57),(R Z4114 u107 107)⟩⟩,⟨⟨Z258,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2329,Z3351⟩,⟨Z677,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2486,Z3813⟩,⟨(R Z932 u81 81),Z1822,(R u37 (R u21 Z2719 21) 37),Z4029⟩,⟨(R u85 Z1112 85),(R u101 Z1999 101),(R u121 Z2936 121),Z4136⟩⟩,⟨⟨Z372,(R u85 Z1478 85),Z2362,Z3493⟩,⟨(R (R u15 (R Z749 u11 11) 15) u143 143),(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u58 58) u178 178),Z3903⟩,⟨Z992,(R u37 Z1879 37),Z2823,Z4067⟩,⟨(R u85 Z1159 85),(R u120 Z2049 120),(R u57 Z3010 57),(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1182,(R u120 Z2056 120),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z401,Z1500,(R Z2376 u126 126),Z3505⟩,⟨(R u15 Z785 15),(R u101 (R u65 Z1698 65) 101),Z2591,Z3909⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1891 101),(R u120 Z2837 120),Z4072⟩⟩,⟨⟨(R u65 Z65 65),Z1220,Z2164,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R Z480 u12 12),Z1529,Z2399,Z3613⟩,⟨(R u76 Z822 76),Z1750,Z2645,Z3954⟩,⟨(R u21 Z1048 21),(R u101 Z1933 101),(R u120 Z2901 120),Z4094⟩⟩,⟨⟨(R Z163 u12 12),(R u121 Z1268 121),(R (R Z2270 u107 107) u124 124),(R u120 Z3299 120)⟩,⟨(R u76 (R u75 Z598 75) 76),(R u15 Z1573 15),Z2466,Z3689⟩,⟨Z908,Z1775,(R u120 Z2679 120),Z4017⟩,⟨(R u21 Z1080 21),(R u37 Z1971 37),(R u57 Z2925 57),Z4119⟩⟩,⟨⟨Z288,Z1339,(R u62 Z2341 62),Z3390⟩,⟨Z708,Z1635,(R u121 Z2516 121),Z3821⟩,⟨Z943,Z1849,(R u101 (R u85 Z2746 85) 101),Z4038⟩,⟨(R u21 Z1132 21),Z2022,(R u121 Z2941 121),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1193,(R u57 Z2067 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u1 Z411 1),Z1511,Z2383,Z3521⟩,⟨Z792,Z1723,Z2600,Z3913⟩,⟨Z1021,(R u101 Z1896 101),(R u120 Z2841 120),Z4079⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1224 120),Z2168,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u76 Z497 76),Z1540,Z2403,Z3637⟩,⟨(R u21 (R u1 Z847 1) 21),Z1754,Z2650,Z3981⟩,⟨(R u21 Z1057 21),(R u101 Z1938 101),(R u120 Z2905 120),(R Z4104 u107 107)⟩⟩,⟨⟨(R u76 Z181 76),Z1294,(R u37 Z2290 37),Z3317⟩,⟨(R (R u76 Z617 76) u92 92),(R u91 Z1586 91),Z2475,Z3756⟩,⟨Z923,Z1785,(R u120 Z2686 120),Z4022⟩,⟨(R u85 Z1103 85),(R u101 Z1985 101),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4126 u107 107)⟩⟩,⟨⟨(R u15 Z309 15),(R (R u91 Z1389 91) u92 92),(R u62 Z2345 62),Z3418⟩,⟨Z720,(R Z1653 u92 92),Z2551,Z3854⟩,⟨(R u91 Z967 91),Z1866,(R u62 Z2773 62),Z4042⟩,⟨(R u21 Z1142 21),(R Z2034 u56 56),(R u121 Z2945 121),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1205 u56 56),(R u121 Z2096 121),(R u121 Z3144 121)⟩,⟨Z459,(R u62 Z1515 62),Z2388,Z3548⟩,⟨(R u76 Z814 76),Z1727,(R Z2616 u179 179),Z3944⟩,⟨(R Z1037 u92 92),Z1905,(R u120 Z2886 120),(R Z4083 u107 107)⟩⟩,⟨⟨(R u1 Z101 1),(R u120 Z1228 120),(R (R (R Z2192 u11 11) u44 44) u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u76 Z501 76),(R Z1551 u126 126),(R (R Z2434 u79 79) u107 107),Z3645⟩,⟨Z896,Z1760,Z2657,Z3993⟩,⟨(R u85 Z1064 85),Z1957,(R u120 Z2909 120),Z4108⟩⟩,⟨⟨Z186,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3325⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R Z1603 u79 79),Z2483,Z3769⟩,⟨Z927,(R (R Z1817 u67 67) u107 107),Z2700,Z4026⟩,⟨(R u85 Z1108 85),(R u101 Z1995 101),(R u121 Z2933 121),Z4133⟩⟩,⟨⟨Z353,(R u21 Z1456 21),Z2351,Z3488⟩,⟨(R u15 Z733 15),(R Z1657 u92 92),(R (R Z2563 u58 58) u178 178),Z3898⟩,⟨(R (R Z985 u67 67) u81 81),Z1870,(R u120 Z2795 120),Z4049⟩,⟨(R u85 Z1156 85),(R u120 Z2045 120),(R u60 (R u57 Z3000 57) 60),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z1215 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u62 Z3178 62)⟩,⟨Z476,(R u62 Z1519 62),(R u15 Z2392 15),Z3561⟩,⟨Z818,Z1734,Z2641,Z3950⟩,⟨(R Z1041 u92 92),(R u37 Z1910 37),(R u120 Z2895 120),Z4088⟩⟩,⟨⟨Z151,(R u57 Z1245 57),Z2260,Z3261⟩,⟨Z505,(R u15 Z1561 15),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663⟩,⟨Z901,Z1770,(R u60 Z2667 60),Z4001⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1961 37),(R u57 Z2921 57),Z4115⟩⟩,⟨⟨Z262,(R Z1335 u92 92),(R u62 Z2332 62),Z3352⟩,⟨Z683,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2487,Z3816⟩,⟨(R Z933 u81 81),(R (R Z1839 u44 44) u164 164),(R u37 (R u21 Z2720 21) 37),Z4033⟩,⟨Z1128,Z2011,(R u121 Z2937 121),Z4140⟩⟩,⟨⟨Z373,(R u85 Z1481 85),Z2366,Z3495⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),Z2586,Z3905⟩,⟨Z1001,(R u37 Z1880 37),Z2824,Z4068⟩,⟨(R u85 Z1166 85),(R u120 Z2051 120),(R u57 Z3011 57),(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1187,(R u120 Z2057 120),Z3105⟩,⟨Z403,(R u62 Z1504 62),(R Z2379 u126 126),Z3506⟩,⟨(R u15 Z786 15),(R u101 (R u65 Z1703 65) 101),Z2592,Z3910⟩,⟨Z1016,(R u101 Z1892 101),(R u120 Z2838 120),Z4073⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1221 120),Z2165,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z481 u12 12),Z1532,(R u15 Z2400 15),Z3632⟩,⟨(R Z827 u79 79),Z1751,Z2646,Z3955⟩,⟨(R u21 Z1049 21),(R u101 Z1934 101),(R u120 Z2902 120),Z4101⟩⟩,⟨⟨(R u76 Z178 76),(R u121 (R u91 Z1274 91) 121),Z2276,Z3300⟩,⟨(R u76 (R u75 Z600 75) 76),(R u91 Z1580 91),Z2467,Z3690⟩,⟨Z920,Z1782,(R u120 Z2680 120),Z4019⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),(R u57 Z2926 57),Z4123⟩⟩,⟨⟨Z291,(R Z1340 u92 92),Z2342,Z3412⟩,⟨Z713,Z1646,Z2541,Z3823⟩,⟨Z946,Z1855,Z2753,Z4039⟩,⟨(R u21 Z1133 21),Z2024,(R u121 Z2942 121),Z4148⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z1194,(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨(R u1 Z414 1),Z1512,Z2385,Z3524⟩,⟨Z793,Z1724,Z2610,Z3917⟩,⟨Z1022,(R u101 Z1898 101),Z2849,Z4080⟩⟩,⟨⟨(R u65 Z71 65),Z1225,Z2169,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u76 Z498 76),Z1543,Z2411,Z3639⟩,⟨(R u21 (R u1 Z849 1) 21),Z1755,Z2651,Z3983⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R u120 Z2906 120),Z4105⟩⟩,⟨⟨(R u76 Z182 76),Z1296,(R Z2299 u173 173),Z3318⟩,⟨(R u15 Z621 15),Z1588,Z2476,Z3757⟩,⟨Z924,Z1788,Z2689,Z4023⟩,⟨(R u85 Z1104 85),(R u101 Z1986 101),(R u121 Z2930 121),(R Z4127 u107 107)⟩⟩,⟨⟨(R u15 Z317 15),(R u21 Z1449 21),(R u62 Z2346 62),Z3420⟩,⟨Z723,(R Z1654 u92 92),Z2553,Z3866⟩,⟨Z969,Z1867,(R Z2776 u56 56),Z4043⟩,⟨(R u21 Z1144 21),(R Z2035 u56 56),(R u121 Z2980 121),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1206 u56 56),(R (R Z2112 u73 73) u107 107),(R u62 Z3166 62)⟩,⟨Z465,(R u62 Z1516 62),(R u15 Z2389 15),Z3551⟩,⟨(R u76 Z815 76),Z1728,(R Z2618 u179 179),Z3946⟩,⟨Z1038,(R u37 Z1906 37),(R u120 Z2888 120),(R Z4084 u107 107)⟩⟩,⟨⟨(R u1 Z104 1),Z1229,(R (R (R Z2193 u11 11) u44 44) u171 171),Z3258⟩,⟨Z502,Z1553,Z2435,Z3647⟩,⟨Z897,Z1761,(R u60 Z2661 60),Z3995⟩,⟨(R u85 Z1066 85),Z1958,(R u120 Z2910 120),Z4109⟩⟩,⟨⟨(R u76 Z187 76),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3327⟩,⟨Z671,Z1606,Z2484,Z3773⟩,⟨Z929,Z1818,(R u37 (R u21 Z2710 21) 37),Z4027⟩,⟨(R u85 Z1109 85),(R u101 Z1996 101),(R u121 Z2934 121),Z4134⟩⟩,⟨⟨Z363,(R Z1470 u157 157),Z2356,Z3489⟩,⟨(R u15 Z734 15),(R Z1658 u92 92),(R (R Z2565 u58 58) u178 178),Z3900⟩,⟨Z989,(R u37 Z1873 37),(R Z2804 u126 126),Z4065⟩,⟨(R u85 Z1157 85),(R u120 Z2047 120),(R u60 (R u57 Z3001 57) 60),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1216,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z477,(R u62 Z1520 62),Z2394,Z3598⟩,⟨Z819,Z1735,Z2642,(R Z3951 u107 107)⟩,⟨(R u21 Z1044 21),(R u37 Z1911 37),(R u120 Z2896 120),Z4090⟩⟩,⟨⟨Z154,(R u57 Z1254 57),(R u76 Z2262 76),Z3262⟩,⟨(R u76 (R u75 Z592 75) 76),Z1562,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩,⟨Z903,Z1771,(R u120 Z2674 120),Z4003⟩,⟨Z1076,(R u37 Z1962 37),(R u57 Z2922 57),Z4116⟩⟩,⟨⟨(R Z272 u5 5),(R Z1336 u92 92),Z2333,Z3353⟩,⟨Z684,(R (R Z1630 u64 64) u160 160),Z2488,Z3817⟩,⟨(R Z934 u81 81),(R (R Z1842 u44 44) u164 164),(R u101 (R u85 Z2736 85) 101),Z4035⟩,⟨Z1129,Z2016,(R u121 Z2938 121),Z4141⟩⟩,⟨⟨(R Z375 u136 136),(R u85 Z1482 85),Z2368,Z3500⟩,⟨(R u15 Z779 15),(R u37 (R u1 Z1677 1) 37),Z2588,Z3906⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),(R Z2827 u56 56),(R Z4069 u107 107)⟩,⟨(R u85 Z1167 85),Z2052,(R u57 Z3013 57),(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
