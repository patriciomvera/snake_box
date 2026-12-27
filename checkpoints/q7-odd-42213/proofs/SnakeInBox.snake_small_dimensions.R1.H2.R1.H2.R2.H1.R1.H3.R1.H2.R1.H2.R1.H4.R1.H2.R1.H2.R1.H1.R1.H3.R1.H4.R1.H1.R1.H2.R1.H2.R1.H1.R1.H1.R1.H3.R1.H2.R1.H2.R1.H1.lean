import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2755770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369446043676) (lf 57349) (lf 57349)) (lf 1433647) (lf 14027432081) (lf 2007251)) (node (node (lf 24740957921293) (lf 15772057652) (lf 24740957921293) (lf 24740957921293)) (lf 171531867422760) (lf 119311307448473) (lf 70927023808609)) (node (node (lf 1677893641) (lf 139654620758136) (lf 1677893641) (lf 1677893641)) (lf 55531042021381) (lf 123710025162911) (lf 3211583)) (node (lf 99517145063557) (lf 647245) (lf 1071983720075411622) (lf 3244399))) (node (node (node (lf 2483134469) (lf 98966650126366) (lf 2483134469) (lf 2483134469)) (lf 1369121227842879528) (lf 14430134419) (lf 8121147495)) (node (node (lf 12013707411) (lf 1925187) (lf 12013707411) (lf 12013707411)) (lf 4094009373) (lf 16846135515) (lf 3522833)) (node (lf 33537051025429) (lf 8412670172895966150788) (lf 1585320401457348688) (lf 3260747)) (node (lf 11745435815) (lf 5436448781) (lf 1958123) (lf 3539321))) (node (node (node (lf 2617434119) (lf 13422362659) (lf 2617434119) (lf 2617434119)) (lf 12148170899) (lf 8117540287063797563540) (lf 1007675)) (node (node (lf 83418980732527781374738436) (lf 123159530176596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1564859) (lf 6510321741) (lf 3260709)) (node (lf 14966841503) (lf 127007083520135) (lf 59930162520133) (lf 3490135)) (node (lf 89464347790445215167578120) (lf 6376005711) (lf 13503584176538450182222) (lf 85771570872336))) (node (node (node (lf 92919001325703) (lf 123156577386536) (lf 92919001325703) (lf 92919001325703)) (lf 1098981675319574692) (lf 122060287959238) (lf 1711438234393477180)) (node (node (lf 117110136348821) (lf 15033262176) (lf 117110136348821) (lf 117110136348821)) (lf 1597507) (lf 53332690001951) (lf 3211569)) (node (lf 1843345) (lf 12101532530700077023240) (lf 9003074083391570215076) (lf 3391845)) (node (lf 1532079) (lf 1712209) (lf 130857723101360) (lf 92369177608216)))) (node (node (node (node (lf 286739) (lf 109961632350236) (lf 286739) (lf 286739)) (lf 7449600047) (lf 8265082710607389065360) (lf 2056371)) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (lf 94905178124558541550665754) (lf 136904298930329) (lf 3195139)) (node (lf 14563877001) (lf 125907840344261) (lf 122610245099679) (lf 3178821)) (node (lf 125906229502117) (lf 1679555) (lf 66527500755017) (lf 3342703))) (node (node (node (lf 10000343173) (lf 116558836432926) (lf 10000343173) (lf 10000343173)) (lf 11879686313) (lf 1531274456545771588) (lf 7986798679)) (node (node (lf 46730922074131) (lf 17046683715) (lf 46730922074131) (lf 46730922074131)) (lf 103916399665309) (lf 14967070875) (lf 3326229)) (node (lf 10478164998020038606868) (lf 56630687899719) (lf 1585337444088905808) (lf 3178833)) (node (lf 15503532199) (lf 7315496973) (lf 7315693645) (lf 3391869))) (node (node (node (lf 11208351879) (lf 15301640227) (lf 11208351879) (lf 11208351879)) (lf 4094074931) (lf 9003002018649834291348) (lf 17114816699)) (node (node (lf 117108257235091) (lf 15772319828) (lf 117108257235091) (lf 117108257235091)) (lf 2089151) (lf 6241820701) (lf 3309863)) (node (lf 10671562897) (lf 7896134315035445444742) (lf 59930162274341) (lf 3490139)) (node (lf 96768366002340) (lf 7449731143) (lf 16040911055) (lf 9664225296))) (node (node (node (lf 92918464454789) (lf 15771959336) (lf 92918464454789) (lf 92918464454789)) (lf 1098981675319459988) (lf 136903762043093) (lf 115457138711704186634616894)) (node (node (lf 7822230220957683957892) (lf 126459138850916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 811075) (lf 69825364451415) (lf 3391797)) (node (lf 417827) (lf 119311039013063) (lf 61029808365639) (lf 3539301)) (node (lf 7315234853) (lf 53331750395977) (lf 1007735) (lf 109961363914776)))) (node (node (node (node (lf 1204357) (lf 125354795368476) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 5704933395) (lf 1126034062429536434)) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (lf 16845856923) (lf 9150593986187843240088) (lf 3326211)) (node (lf 32437673631771) (lf 125907571875973) (lf 140202699579551) (lf 3375433)) (node (lf 1026915284316102788) (lf 1925327) (lf 66527500738601) (lf 3506547))) (node (node (node (lf 11074183301) (lf 126454441230366) (lf 11074183301) (lf 11074183301)) (lf 11879653521) (lf 12544200348022960848916) (lf 16712106200)) (node (node (lf 46731190542357) (lf 123158724870216) (lf 46731190542357) (lf 46731190542357)) (lf 103915996946589) (lf 53332555817045) (lf 3473689)) (node (lf 34636696870935) (lf 56630687883271) (lf 15101305049) (lf 3424597)) (node (lf 1035923583082487942) (lf 14832738501) (lf 15906676941) (lf 3539325))) (node (node (node (lf 40133852209159) (lf 16643981347) (lf 40133852209159) (lf 40133852209159)) (lf 4094074901) (lf 12618104422856248672278) (lf 8255283293)) (node (node (lf 86321931657349) (lf 125358687682646) (lf 86321931657349) (lf 86321931657349)) (lf 140200551866527) (lf 121510330736797) (lf 3506473)) (node (lf 1843359) (lf 44535120453701) (lf 13134568224772871192612) (lf 3408225)) (node (lf 368675) (lf 100949364644900102929432590) (lf 140203773452495) (lf 123154966773776))) (node (node (node (lf 92919001391241) (lf 13087703092) (lf 92919001391241) (lf 92919001391241)) (lf 1458342) (lf 123709622509721) (lf 140204578693311)) (node (node (lf 47830836387863) (lf 139653278580836) (lf 47830836387863) (lf 47830836387863)) (lf 1859779) (lf 52232641437727) (lf 3522869)) (node (lf 55528894308389) (lf 119310502109321) (lf 108203214782563847118569510) (lf 3457383)) (node (lf 15906250925) (lf 12396576851988690042896) (lf 1007699) (lf 125354526933016)))) (node (node (node (node (lf 1597587) (lf 136349911810076) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 14430150867) (lf 16443547861)) (node (node (lf 7674638247921714299016) (lf 15302418532) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094124085) (lf 6241869851) (lf 3514795)) (node (lf 981886983952629915) (lf 125908377182341) (lf 1843297) (lf 3490121)) (node (lf 25841275035655) (lf 1679437) (lf 909419) (lf 3424633))) (node (node (node (lf 1543577607) (lf 11274616867) (lf 1543577607) (lf 1543577607)) (lf 3557187603) (lf 119311307415701) (lf 2040024)) (node (node (lf 46731190509573) (lf 15772221512) (lf 46731190509573) (lf 46731190509573)) (lf 69823216607263) (lf 51133398294557) (lf 3522845)) (node (lf 10551960982613777399822) (lf 127007486189767) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 2751782921) (lf 15906480269) (lf 1957999) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 13087604776) (lf 22541666230281) (lf 22541666230281)) (lf 103915996995749) (lf 122609976631495) (lf 1711438235333132380)) (node (node (lf 117108257235077) (lf 136353804124246) (lf 117108257235077) (lf 117108257235077)) (lf 1564861) (lf 69825498701915) (lf 3244331)) (node (lf 1286289) (lf 57729796874309) (lf 1099008066820260036) (lf 3514795)) (node (lf 876603) (lf 14966972615) (lf 16040960209) (lf 139647641436176))) (node (node (node (lf 7379382255801213173892) (lf 123157382692916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8120606761) (lf 123709622493385) (lf 140203706269886)) (node (node (lf 10256524826167014998022) (lf 16643981419) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 55531042054213) (lf 123710025195735) (lf 3359035)) (node (lf 88253503491431971867082756) (lf 936859236700815496) (lf 130857387704518) (lf 3260781)) (node (lf 12684992653) (lf 15101206735) (lf 679987) (lf 136349643374616))))) (node (node (node (node (node (lf 286725) (lf 98966515908636) (lf 286725) (lf 286725)) (lf 7449485359) (lf 15101206729) (lf 2007219)) (node (node (lf 42333143965709) (lf 136351522422836) (lf 42333143965709) (lf 42333143965709)) (lf 4228358203) (lf 136903762026649) (lf 8658034785)) (node (lf 1261021641035644936) (lf 97926090784102505085681668) (lf 140202833862863) (lf 3326271)) (node (lf 125906229469349) (lf 647235) (lf 66527500755045) (lf 3260783))) (node (node (node (lf 2483200005) (lf 10603749406) (lf 2483200005) (lf 2483200005)) (lf 11879702697) (lf 14698569875) (lf 8121147479)) (node (node (lf 14161191059) (lf 1597547) (lf 14161191059) (lf 14161191059)) (lf 11658617006051033448476) (lf 14832853147) (lf 3178773)) (node (lf 51131384569883) (lf 1630279) (lf 1585337444088922204) (lf 3293515)) (node (lf 96218610196615) (lf 6241755205) (lf 1925347) (lf 3187075))) (node (node (node (lf 4764917767) (lf 14227767331) (lf 4764917767) (lf 4764917767)) (lf 1532083) (lf 9003002018649834406036) (lf 8523833435)) (node (node (lf 83418980840616371454885892) (lf 125358553464916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 17114325179) (lf 6510321693) (lf 3211559)) (node (lf 999903581552459918) (lf 127008023109831) (lf 59930162520101) (lf 3539287)) (node (lf 97318121824421) (lf 7449747535) (lf 13503516619794991923246) (lf 86871082516496))) (node (node (node (lf 110511187370119) (lf 125355600674856) (lf 110511187370119) (lf 110511187370119)) (lf 1098981675319574676) (lf 122060220809414) (lf 2089087)) (node (node (lf 117110136283269) (lf 15772418144) (lf 117110136283269) (lf 117110136283269)) (lf 565315) (lf 69825498701903) (lf 3277107)) (node (lf 1008893188419813520) (lf 12101532530700077006856) (lf 1099008066820014244) (lf 3424613)) (node (lf 128655344124076) (lf 53331750412361) (lf 130857723101360) (lf 98966247473176)))) (node (node (node (node (lf 548883) (lf 116558702215196) (lf 548883) (lf 548883)) (lf 91277957943850287122137102) (lf 1728595) (lf 1859795)) (node (node (lf 43432789811215) (lf 14227767363) (lf 43432789811215) (lf 43432789811215)) (lf 12819341499) (lf 136903761928345) (lf 3227907)) (node (lf 118757524668552) (lf 112713432342661) (lf 140202699612319) (lf 3227973)) (node (lf 125905692565637) (lf 1794253) (lf 66527500754985) (lf 3482023))) (node (node (node (lf 11074084997) (lf 117658348077086) (lf 11074084997) (lf 11074084997)) (lf 1450157) (lf 12544200348022960848916) (lf 2039929)) (node (node (lf 46731190509587) (lf 17047249022) (lf 46731190509587) (lf 46731190509587)) (lf 12685058221) (lf 16846119067) (lf 3277079)) (node (lf 10478164998020038557708) (lf 47833655336967) (lf 15101321437) (lf 3277139)) (node (lf 127004935774343) (lf 14027432133) (lf 7315693613) (lf 3416479))) (node (node (node (lf 13355835527) (lf 15435874339) (lf 13355835527) (lf 13355835527)) (lf 33538661834773) (lf 1761367) (lf 16846119099)) (node (node (lf 99516339626131) (lf 136353669906516) (lf 99516339626131) (lf 99516339626131)) (lf 17114325167) (lf 123709890978005) (lf 3326247)) (node (lf 1302681) (lf 8486430125394151096454) (lf 13134568226422340206660) (lf 3211615)) (node (lf 92919873962120) (lf 5302181903) (lf 16040911023) (lf 13087408144))) (node (node (node (lf 92919001325701) (lf 136350717116456) (lf 92919001325701) (lf 92919001325701)) (lf 12819259559) (lf 119311441764505) (lf 115457138711704186097745982)) (node (node (lf 17044108140563) (lf 15301697636) (lf 17044108140563) (lf 17044108140563)) (lf 1614019) (lf 52232909938719) (lf 3424565)) (node (lf 811043) (lf 114912455614601) (lf 108203214782563847118798918) (lf 3359079)) (node (lf 7315365933) (lf 44535388905489) (lf 974931) (lf 116558433779736)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 6107619411) (lf 16712114405)) (node (node (lf 44531361898505) (lf 15033172035) (lf 44531361898505) (lf 44531361898505)) (lf 9224227824150620029082) (lf 9150593986187843141784) (lf 3350935)) (node (lf 50029859676187) (lf 125908377247941) (lf 140202699514015) (lf 3408201)) (node (lf 1026919682362613892) (lf 1794243) (lf 57731139051561) (lf 3252619))) (node (node (node (lf 13221666949) (lf 10604077086) (lf 13221666949) (lf 13221666949)) (lf 1450129) (lf 1531274456545656852) (lf 2040052)) (node (node (lf 29138736029701) (lf 125357748158536) (lf 29138736029701) (lf 29138736029701)) (lf 851282596235411612) (lf 6510321755) (lf 3522841)) (node (lf 52228882915351) (lf 98530627489893313900199942) (lf 15101272273) (lf 3473749)) (node (lf 1384489) (lf 15906480325) (lf 15906676909) (lf 3359103))) (node (node (node (lf 40134925950983) (lf 17046683683) (lf 40134925950983) (lf 40134925950983)) (lf 3557072917) (lf 12618104419007622332438) (lf 8255283261)) (node (node (lf 99516339658901) (lf 126458199326806) (lf 99516339658901) (lf 99516339658901)) (lf 17114325167) (lf 1008927827197264028) (lf 3522857)) (node (lf 10537345169) (lf 57729259987013) (lf 13134568226422339960868) (lf 3440993)) (node (lf 876589) (lf 14027448519) (lf 140203773452463) (lf 125353990062096))) (node (node (node (lf 110512261177481) (lf 109963242962996) (lf 110512261177481) (lf 110512261177481)) (lf 1556646) (lf 136903762043081) (lf 140204511707358)) (node (node (lf 47830433718279) (lf 15435915366) (lf 47830433718279) (lf 47830433718279)) (lf 1613893) (lf 69825364418591) (lf 3211577)) (node (lf 55528088969221) (lf 119311039013001) (lf 108203214782563297027211302) (lf 3506535)) (node (lf 12684992677) (lf 12396644407632502292496) (lf 1007667) (lf 126454038577176)))) (node (node (node (node (lf 106662426886276) (lf 139648446742556) (lf 106662426886276) (lf 106662426886276)) (lf 1450033) (lf 14698586323) (lf 16443547829)) (node (node (lf 1204243) (lf 15435874371) (lf 1204243) (lf 1204243)) (lf 4094124061) (lf 6376087579) (lf 3547567)) (node (lf 981886983818403986) (lf 7822338331541218279556) (lf 53332690051153) (lf 3162443)) (node (lf 56628003282983) (lf 5436448837) (lf 876643) (lf 3449251))) (node (node (node (lf 4764803079) (lf 12080021539) (lf 4764803079) (lf 4764803079)) (lf 11289668610479358230546) (lf 134705007206597) (lf 2056315)) (node (node (lf 46732801187861) (lf 136352864600136) (lf 46732801187861) (lf 46732801187861)) (lf 1432179320012783646) (lf 53332555767885) (lf 3440927)) (node (lf 10551960982613777367054) (lf 113812943986823) (lf 15504023779) (lf 3408215)) (node (lf 3288670245) (lf 8707854109071898083468) (lf 69826438291535) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 109962437656616) (lf 40133852274697) (lf 40133852274697)) (lf 103915996881045) (lf 999917878962176198) (lf 1711438235333132348)) (node (node (lf 117110136316053) (lf 139652339056726) (lf 117110136316053) (lf 117110136316053)) (lf 1564849) (lf 53332690034719) (lf 3309867)) (node (lf 1843357) (lf 12101532530700077023300) (lf 1099008066820260004) (lf 3539297)) (node (lf 10994736881380318609442) (lf 16040714439) (lf 15906513073) (lf 85772107743256))) (node (node (node (lf 7379454313395251101828) (lf 125356405981236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8120606745) (lf 136904298930389) (lf 1148555359906676926)) (node (node (lf 1253401) (lf 16644923512) (lf 1253401) (lf 1253401)) (lf 46734143692805) (lf 140202833862875) (lf 3522875)) (node (lf 99517413531813) (lf 972888033719779464) (lf 130857387704486) (lf 3309933)) (node (lf 15906349229) (lf 123709085556937) (lf 13651140118577370775602) (lf 139648178307096))))) (node (node (node (node (node (lf 155655) (lf 10469531676) (lf 155655) (lf 155655)) (lf 4228243495) (lf 123709085524113) (lf 2056419)) (node (node (lf 9887797121270329483268) (lf 139650057355316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094124059) (lf 136904298930377) (lf 3162371)) (node (lf 10268876937) (lf 97926681079912863791333380) (lf 140202833862815) (lf 3350935)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 57731273498697) (lf 3285391))) (node (node (node (lf 4630683653) (lf 13087522846) (lf 4630683653) (lf 4630683653)) (lf 1450159) (lf 1744981) (lf 8523800679)) (node (node (lf 945853788618653843) (lf 16643981379) (lf 945853788618653843) (lf 945853788618653843)) (lf 12685107381) (lf 14967070931) (lf 3227925)) (node (lf 10478020865789331144716) (lf 47834058006599) (lf 12987084341976450695248) (lf 3342667)) (node (lf 127005338443943) (lf 7315497029) (lf 2056427) (lf 3219847))) (node (node (node (lf 11208302727) (lf 14362001443) (lf 11208302727) (lf 11208302727)) (lf 1466515) (lf 9002984002601856041108) (lf 8523833403)) (node (node (lf 86321931657363) (lf 126458065109076) (lf 86321931657363) (lf 86321931657363)) (lf 1564847) (lf 6241820749) (lf 3227943)) (node (lf 10671595673) (lf 118211393151111) (lf 59930430971973) (lf 3359067)) (node (lf 92919941079177) (lf 5436465167) (lf 13503584176538449985582) (lf 92368640737296))) (node (node (node (lf 110512261111943) (lf 126455112319016) (lf 110512261111943) (lf 110512261111943)) (lf 1098977826827436180) (lf 123709622509781) (lf 115457138711704186634747998)) (node (node (lf 6641530511650192507012) (lf 136354475212896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 581699) (lf 53332689936415) (lf 3309875)) (node (lf 303139) (lf 119310502125765) (lf 1892455) (lf 3457381)) (node (lf 1417261) (lf 44535523123217) (lf 15973613744) (lf 10201096216)))) (node (node (node (node (lf 9518817198302440767492) (lf 117658213859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 5839167571) (lf 1859763)) (node (node (lf 927837190414786694) (lf 14228676692) (lf 927837190414786694) (lf 927837190414786694)) (lf 16845889723) (lf 9150593986187843240136) (lf 3252619)) (node (lf 1269787) (lf 125908377215173) (lf 140202699579599) (lf 3342661)) (node (lf 125906229436549) (lf 1695939) (lf 57731273269289) (lf 3359091))) (node (node (node (lf 13221568645) (lf 123155906297886) (lf 13221568645) (lf 13221568645)) (lf 11879653521) (lf 1531274456545771540) (lf 8658034793)) (node (node (lf 46732801122323) (lf 116561655005256) (lf 46732801122323) (lf 46732801122323)) (lf 12685058205) (lf 9224371956933029675162) (lf 3375385)) (node (lf 8117414155484147122316) (lf 56629748359175) (lf 15101321433) (lf 3375445)) (node (lf 15503581351) (lf 14832771277) (lf 7315497005) (lf 3441021))) (node (node (node (lf 13356032135) (lf 876579) (lf 13356032135) (lf 13356032135)) (lf 29140480991253) (lf 12618104422856248672326) (lf 1144052309766652090)) (node (node (lf 117108525670547) (lf 139652204838996) (lf 117108525670547) (lf 117108525670547)) (lf 17114325151) (lf 121510733455517) (lf 3408169)) (node (lf 15100797081) (lf 8486466157489704943750) (lf 13134568226422340206628) (lf 3318163)) (node (lf 96768366002312) (lf 7449862223) (lf 17114718415) (lf 116557896908816))) (node (node (node (lf 110511187370117) (lf 139649252048936) (lf 110511187370117) (lf 110511187370117)) (lf 12752142502) (lf 123709622509769) (lf 115457138711701987074490430)) (node (node (lf 47830433718291) (lf 15772450916) (lf 47830433718291) (lf 47830433718291)) (lf 1630403) (lf 69825364451359) (lf 3473717)) (node (lf 1351717) (lf 119310502125705) (lf 108203214782563847118798886) (lf 3408231)) (node (lf 11879686309) (lf 53331750395921) (lf 974899) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 10469859356) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 5839151123) (lf 16712114389)) (node (node (lf 10035389090457605750796) (lf 15033983072) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1548349) (lf 9150593986187708924056) (lf 3416479)) (node (lf 87421711769747) (lf 117111747289221) (lf 8265145767599913156766) (lf 3424585)) (node (lf 1026919682631049348) (lf 1925339) (lf 66527500509225) (lf 3375481))) (node (node (node (lf 13221798021) (lf 136350046027806) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 117112149942421) (lf 16712106200)) (node (node (lf 46730922074117) (lf 126457259802696) (lf 46730922074117) (lf 46730922074117)) (lf 1564735) (lf 53332555816989) (lf 3391773)) (node (lf 34636696870927) (lf 98531217785703672605851654) (lf 1013431976714764496) (lf 3490133)) (node (lf 2751782949) (lf 13758931085) (lf 15906480301) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 98967321215016) (lf 13745036271621) (lf 13745036271621)) (lf 33538661720085) (lf 12618104422856248573974) (lf 8657936445)) (node (node (lf 117108525703317) (lf 14362173526) (lf 117108525703317) (lf 117108525703317)) (lf 17114325151) (lf 1826911) (lf 3162411)) (node (lf 1286297) (lf 57729796874311) (lf 130307497681093) (lf 3473761)) (node (lf 483375) (lf 14966989007) (lf 140203773255855) (lf 126453501706256))) (node (node (node (lf 110512261243017) (lf 116560312827956) (lf 110512261243017) (lf 110512261243017)) (lf 12752142502) (lf 119311441666201) (lf 140204511707326)) (node (node (lf 47830836371475) (lf 136354877866086) (lf 47830836371475) (lf 47830836371475)) (lf 46734412161093) (lf 69825364353055) (lf 3309881)) (node (lf 55528894341157) (lf 972891882211819716) (lf 127008828350631) (lf 3539303)) (node (lf 11611185293) (lf 123709085573321) (lf 811091) (lf 10201423896)))) (node (node (node (node (lf 1089541) (lf 10603487262) (lf 1089541) (lf 1089541)) (lf 26941189333009) (lf 14295916691) (lf 16443416757)) (node (node (lf 1543675923) (lf 15436636262) (lf 1543675923) (lf 1543675923)) (lf 4094074925) (lf 104576584825608357357961242) (lf 3383707)) (node (lf 981886983952621714) (lf 8412634141899923931268) (lf 70925010329681) (lf 3195211)) (node (lf 56627600613383) (lf 6241787981) (lf 1007723) (lf 3473785))) (node (node (node (lf 1543626759) (lf 548899) (lf 1543626759) (lf 1543626759)) (lf 1482931) (lf 134704470204565) (lf 1040507)) (node (node (lf 46732801122309) (lf 139651399532616) (lf 46732801122309) (lf 46732801122309)) (lf 1432213954964701214) (lf 6510321749) (lf 3522847)) (node (lf 14966579355) (lf 127008023060679) (lf 1053968771944571074) (lf 3424599)) (node (lf 3288670217) (lf 1695823) (lf 69826438291503) (lf 3539327))) (node (node (node (lf 40134926016521) (lf 116559507521576) (lf 40134926016521) (lf 40134926016521)) (lf 134702322458773) (lf 122060287959250) (lf 1711438235333001276)) (node (node (lf 99516339626117) (lf 125359358771296) (lf 99516339626117) (lf 99516339626117)) (lf 1548465) (lf 53332690001999) (lf 3326251)) (node (lf 1253521) (lf 12101424440460528091144) (lf 1062975421309026468) (lf 3309923)) (node (lf 1433773) (lf 13893165199) (lf 15973843152) (lf 86871619387416))) (node (node (node (lf 1155085) (lf 126455917625396) (lf 1155085) (lf 1155085)) (lf 8120508441) (lf 123709622493337) (lf 8658083961)) (node (node (lf 1677910037) (lf 17046683755) (lf 1677910037) (lf 1677910037)) (lf 55530236715013) (lf 123710025162959) (lf 3178813)) (node (lf 95119098552453) (lf 972891882211819656) (lf 127008761233574) (lf 3342701)) (node (lf 15906218125) (lf 14027432137) (lf 2056437) (lf 86871887822876))))) (node (node (node (node (node (lf 548871) (lf 13087506460) (lf 548871) (lf 548871)) (lf 7449468967) (lf 14027399313) (lf 2056403)) (node (node (lf 95118293049477) (lf 13422362691) (lf 95118293049477) (lf 95118293049477)) (lf 4228341787) (lf 123709622395033) (lf 3187075)) (node (lf 14563877013) (lf 117111747322053) (lf 140202699612375) (lf 3547567)) (node (lf 99517413499013) (lf 1695949) (lf 57731273498665) (lf 3309935))) (node (node (node (lf 9463472261) (lf 109961766567966) (lf 9463472261) (lf 9463472261)) (lf 11879686313) (lf 51132995510293) (lf 8523800663)) (node (node (lf 1220629) (lf 16644595832) (lf 1220629) (lf 1220629)) (lf 12685107357) (lf 16846151899) (lf 3277077)) (node (lf 10478164980977407000588) (lf 56630151028807) (lf 1585337444088922192) (lf 3359055)) (node (lf 11342766215) (lf 7315628109) (lf 1941613) (lf 3375485))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (lf 1482805) (lf 9003002017000365523092) (lf 17114816731)) (node (node (lf 99516071190675) (lf 14227955796) (lf 99516071190675) (lf 99516071190675)) (lf 1564831) (lf 51132995575837) (lf 3260711)) (node (lf 1302685) (lf 127008023044231) (lf 59930430971941) (lf 3391835)) (node (lf 792726454291169416) (lf 6375989319) (lf 17114718439) (lf 98965710602256))) (node (node (node (lf 84122371432581) (lf 11275165736) (lf 84122371432581) (lf 84122371432581)) (lf 9002857884217955877012) (lf 119311441764553) (lf 115457138711704186634747966)) (node (node (lf 7822122132367603810436) (lf 139653010145376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 680003) (lf 69825498701855) (lf 3326259)) (node (lf 319523) (lf 110514274869385) (lf 61029942616135) (lf 3506533)) (node (lf 4094009381) (lf 53331750412305) (lf 15839396016) (lf 13087473688)))) (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 6107603027) (lf 1728691)) (node (node (lf 927837191354310790) (lf 14362001475) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550824091) (lf 8265118743802991411352) (lf 3293443)) (node (lf 17044376608787) (lf 117111478853765) (lf 122609976598687) (lf 3227975)) (node (lf 810742502202318980) (lf 1794255) (lf 66527500738633) (lf 3391859))) (node (node (node (lf 13221601413) (lf 125354929586206) (lf 13221601413) (lf 13221601413)) (lf 1450153) (lf 1531270608053633044) (lf 1693423836756623464)) (node (node (lf 29139004497941) (lf 117661166649416) (lf 29139004497941) (lf 29139004497941)) (lf 12684992669) (lf 1810525) (lf 3408153)) (node (lf 1302559) (lf 56630687948871) (lf 15101321425) (lf 3391829)) (node (lf 15503515783) (lf 15906513101) (lf 13429720636300764741676) (lf 3506557))) (node (node (node (lf 1122313) (lf 1925155) (lf 1122313) (lf 1122313)) (lf 4094074917) (lf 12617996332616565440534) (lf 8658051133)) (node (node (lf 117110136283283) (lf 123159664394326) (lf 117110136283283) (lf 117110136283283)) (lf 17114325179) (lf 123709890928845) (lf 3457321)) (node (lf 1302673) (lf 1646665) (lf 13134550210374361710628) (lf 3375457)) (node (lf 96768365985928) (lf 7449731087) (lf 17114718383) (lf 117657408552976))) (node (node (node (lf 110512261111941) (lf 12080144436) (lf 110512261111941) (lf 110512261111941)) (lf 1556658) (lf 136904298930391) (lf 115457101795695841518534718)) (node (node (lf 17044108140551) (lf 136354743648356) (lf 17044108140551) (lf 17044108140551)) (lf 1728707) (lf 69825364418639) (lf 3506485)) (node (lf 29139809902597) (lf 114912455598217) (lf 108203214755541699262988326) (lf 3424615)) (node (lf 12685025453) (lf 53331750363153) (lf 1007715) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 15771861020) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 102157552558725185994768402) (lf 16712114357)) (node (node (lf 10035389090457605750792) (lf 15301640259) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 33539064504349) (lf 1794139) (lf 3449251)) (node (lf 120407060603027) (lf 125907840311429) (lf 9371954918371161129118) (lf 3457353)) (node (lf 1368103) (lf 1053962173398220994) (lf 893035) (lf 3408249))) (node (node (node (lf 1105927) (lf 139648580960286) (lf 1105927) (lf 1105927)) (lf 3959857203) (lf 134704738771141) (lf 16712106200)) (node (node (lf 46732801155093) (lf 13422649416) (lf 46732801155093) (lf 46732801155093)) (lf 69823216705567) (lf 6241869909) (lf 3440925)) (node (lf 10551960982613777399830) (lf 118211393167559) (lf 6913040483) (lf 3539285)) (node (lf 22542605918217) (lf 15906611405) (lf 1067481769849749676) (lf 3408255))) (node (node (node (lf 40133852209157) (lf 11274838056) (lf 40133852209157) (lf 40133852209157)) (lf 11363464594523139899412) (lf 122610110881991) (lf 7315628093)) (node (node (lf 99516071190661) (lf 15772336214) (lf 99516071190661) (lf 99516071190661)) (lf 140200551768223) (lf 53332690034775) (lf 3195179)) (node (lf 15100780697) (lf 44535120453641) (lf 125909316706469) (lf 3490145)) (node (lf 876591) (lf 16040730831) (lf 9372022478413690945710) (lf 136349106503696))) (node (node (node (lf 6198790635083801870468) (lf 117659824472116) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3557105689) (lf 136903762043033) (lf 140204511576254)) (node (node (lf 47830836371463) (lf 139653412798566) (lf 47830836371463) (lf 47830836371463)) (lf 55530505183301) (lf 105784551419033653416149022) (lf 3326265)) (node (lf 55528894275589) (lf 7969930299079227113608) (lf 131407143297191) (lf 3178861)) (node (lf 15906218149) (lf 14027448521) (lf 811059) (lf 15771828248)))) (node (node (node (node (lf 2483101701) (lf 92369580261406) (lf 2483101701) (lf 2483101701)) (lf 26941055115281) (lf 14698602707) (lf 8523817079)) (node (node (lf 3422724115) (lf 876611) (lf 3422724115) (lf 3422724115)) (lf 4094074909) (lf 14967087323) (lf 3178765)) (node (lf 1286173) (lf 8412670170696942895236) (lf 12987084341976450695248) (lf 3244363)) (node (lf 10846892702916925472774) (lf 7315529805) (lf 1941739) (lf 3506553))) (node (node (node (lf 4764852231) (lf 1597475) (lf 4764852231) (lf 4764852231)) (lf 12550840499) (lf 9003002018649834406084) (lf 1007707)) (node (node (lf 83417800140907063963435012) (lf 117661971955796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1432213954964602910) (lf 53332555767837) (lf 3227941)) (node (lf 14966579343) (lf 118210990497927) (lf 1876069) (lf 3473751)) (node (lf 7046832169) (lf 5436465223) (lf 69826438094895) (lf 83572547584016))) (node (node (node (lf 40134926082057) (lf 117659019165736) (lf 40134926082057) (lf 40134926082057)) (lf 846776247694688404) (lf 118761685926086) (lf 1711434935858593852)) (node (node (lf 117108525670533) (lf 126458870415456) (lf 117108525670533) (lf 117108525670533)) (lf 12752224432) (lf 69825498701911) (lf 3522863)) (node (lf 1843353) (lf 12101532526851584983048) (lf 1099004218327990436) (lf 3375461)) (node (lf 1532077) (lf 16040845519) (lf 15973843120) (lf 10200834072))) (node (node (node (lf 15944059559941) (lf 12080472116) (lf 15944059559941) (lf 15944059559941)) (lf 171527303921688) (lf 136903762026697) (lf 8658083937)) (node (node (lf 1677910025) (lf 17047576702) (lf 1677910025) (lf 1677910025)) (lf 55531042086981) (lf 140202833862871) (lf 3326269)) (node (lf 125905692598437) (lf 972891882211803272) (lf 130857387475110) (lf 3211631)) (node (lf 8707709976289488437388) (lf 15101206733) (lf 2007267) (lf 10469269532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1132481c3290899 0x9a2482c32f09ba 0xac412fc25f0c06 0x9ba134c0dd030e) (w 0x60412f4907847a 0x18f4334490981ba 0x243620684509217 0x243e32c85f10851)) (q (w 0x244616182cb03c5 0x244e2f585f10cd1 0x113a48ac7ab0ec1 0x1384227c4550bd6) (w 0x245e156826288ab 0x1ce248cc50d08b5 0x1eac3d4491b8f6a 0x196448fc751123b))) (q (q (w 0x1304491c5231243 0x85c13a49258b52 0x15742ff8562924f 0x158e306857a8abb) (w 0x24a62f685f908a1 0x110622486010881 0x1eca224c40d0859 0x24b63d3892b8f6a)) (q (w 0x24be27e833708c1 0x24c6071830f0889 0x1b1a22ac0f108a9 0x14dc2b546c78f0a) (w 0x120c24588ac9267 0x22ec24088ca926b 0x11fc3f54937926a 0x24e649b87f90fd2)))) (q (q (q (w 0x24ee24584891161 0x24ec47284871175 0x1fa424287ee9277 0x1ad249ec93b0ff2) (w 0x1ed43ca46b58f56 0x36c221493f8f66 0x1ce43da872c9283 0x2516226842b1287)) (q (w 0x251e47281511069 0x1c724a2c40d1289 0x1e143bc49498f4a 0x57c0a5882c8ef3) (w 0x25363da874e9297 0x2546293894f8f66 0x11344a9c943085d 0x1e342fd4955881a))) (q (q (w 0x185431b478d8d3a 0x22c424088c092af 0x121c23e88ac92b3 0x144422e495992b2) (w 0x22c423a88ce92b7 0x11c424388ae92bb 0x1e2c39f495d92ba 0x171c33a495f8ee2)) (q (w 0x9ca4b1c2c912c3 0x17d42a7496585aa 0x25a616a826e92cf 0x1d444b5c7ab0e5d) (w 0x1034290842b12db 0x25364a687388857 0x2534226496f8a42 0x25ce0d4857c92e3))))) (q (q (q (q (w 0x117a3abc7590ead 0x1e6c3984975867a 0x4ac21886b712ef 0x25ee2f8866492f3) (w 0x25b4290497d889a 0x10fa4c0c43312ff 0xcfc2304983860e 0x250630e8940930b)) (q (w 0x23724aac62312a9 0x5543fe49878b06 0x262e3da87a69313 0x126624d84990a41) (w 0x126e40180db1015 0x11024c6c22703c5 0x36c439498f860e 0x36c4654991915a))) (q (q (w 0x36c46649939106 0x1d343914995910a 0x265e0ed83850db6 0x26662d085cf03c5) (w 0x21ca4cdc1a704e1 0x98a4cec8bb0c2e 0x2686067899f8482 0x25f24d1c0cf0035)) (q (w 0xb7a1e5c3cb079e 0xcfc00d43cf845e 0x26960bd825e92fb 0x1b724d3c2b504dd) (w 0x110a36ec1db0d26 0xb2413749a98832 0x26b60d382729357 0x91413749af858e)))) (q (q (q (w 0x26ce31389009363 0x126c06980d510e9 0x26d630182708937 0xdf24dbc23d04c5) (w 0x78a4dcc37b0756 0x1eac37449bb83da 0x26f6453801a8dd3 0x23624dfc6250ae5)) (q (w 0x22ba4e0c4750916 0x27064e088bb08ee 0x270e3b2878b0e65 0x11024e2c96d0a51) (w 0x271e18384d1019a 0x6a4e4c4a90a2d 0x68413949cb848a 0x95c2fc8430939b))) (q (q (w 0x27164e28432939f 0x21e24e8c7590e69 0xbb44be49d382be 0x27560af88c092fb) (w 0x73a4ebc15f119d 0x1e6c3cc49d9845e 0x27764b5879693b7 0x9c24efc7b50ed5)) (q (w 0x1b6c0ed49e18c1e 0x278e0d581cc8db7 0x9c24f2c3db0bad 0x272e0d483411396) (w 0x12b621181170959 0x73a4f3c9dd0c5d 0x5ec0e749e98452 0x17f433b49eb844e)))))) (q (q (q (q (q (w 0x2096412801a93db 0x73c4f7c1f70bbd 0x27ce11781cc93e3 0x268a4fac79b0f59) (w 0x130c32e49a381c6 0x27e6268898e93ef 0x42a4fdc5e90cb9 0xc342af49fd814e)) (q (w 0x192e325861093ff 0xc1c500c3fd06fd 0x185423f86369407 0xe144a4877e940b) (w 0x1e6c39e4a078b86 0x1c52505c7b91413 0x283e3a98a0d8f36 0x284e2938a1186c2))) (q (q (w 0x3436c87930d15 0x9bc146864c942b 0x18ca50bc2450c22 0x248428f4a198c2a) (w 0x286e304867a9243 0x287634a87a90cb9 0x14a450fc91f0cb9 0x288e3c9871e9443)) (q (w 0x1132512c23d04c9 0x28a63138a2789be 0x28ae39787ab0e25 0x153a516c069039d) (w 0x253c3344a2f82e2 0x1a4634986909463 0x152a349c2410149 0x1cbc3b084290bea)))) (q (q (q (w 0x1d643a04a338d2a 0x267e065899e946b 0x10b251bc24303c5 0x177251cc4bf0176) (w 0x15042fd4a3b8b4e 0x196421684290496 0x19fc25e863d0cba 0x1cb431986130fe2)) (q (w 0x1e3c39c869d0f4e 0x189c226873b0d2a 0x1fac206832309be 0x185c319469d9432) (w 0x1a7634e87e3147b 0x14a251fc3e10bc9 0x164c2a74a41923e 0xf8451d4a4382e2))) (q (q (w 0x1eb451dc5290cb2 0x1cc434a86970ea2 0x290c3f04a458e5e 0x1d4434a81a90ec2) (w 0x1efc27383ef0a4e 0x1f6c0a381590fba 0x10cc21480bb0bea 0x12f431e82f9148a)) (q (w 0x184c3f187f10cfe 0xcf43f486330c2e 0x15dc3fd869d0fda 0x18e234eca190fd6) (w 0x18cc2fe867308ae 0x17f41648674948f 0x1a74524c5770c66 0x25c64b885228d3b))))) (q (q (q (q (w 0x1562525c96d0a45 0x17f43194a4d8b62 0x1772528c675149f 0x287c2914a538b6a) (w 0x17940f885dc943f 0x295e4a6852294ab 0xda41ca8a5503c5 0xb3c16a848f0a2a)) (q (w 0x19cc33a83d908ae 0x6b431986390bfa 0x29662bb8519084a 0x18c630a84690c61) (w 0x296e2ee8a550b6d 0x18cc31c861306d2 0x14541a4838b072a 0x134176867307b2))) (q (q (w 0x294c1cb4a5d949e 0x18541b488c903c6 0x142c1a486330c72 0xb44527867307b2) (w 0x1464176821314ba 0x15dc528844b009a 0x185445f436994b2 0x78a527c633148e)) (q (w 0xda45274a518c92 0x17921b4c57714b2 0x1d6438c4a4f87a6 0x1aca52cc6d114a7) (w 0x6a442e46b38d36 0x185c30a887504ee 0x10a252ec69d0c66 0x2c44014a5f85f2)))) (q (q (q (w 0x298e1f0852894c3 0x10b24bbc9770f59 0x1cd4532c65d0be2 0x1bbc34b86990f5a) (w 0x1a2c00646998dd6 0x184c2ac468b8d1a 0x6a413b886c8d1b 0x289a375c69d06d2)) (q (w 0x1034313842d1286 0x84c10682de94cf 0x29ae13b869c94d3 0x10ca536c3e10bb9) (w 0x2dc25e82f9148a 0x29be3098632948b 0x216c5228a7190c6 0x299c535885f067a))) (q (q (w 0x2dc375867f0c7a 0x6a425e85770646 0x16da375c69d14ba 0x29162ef85e5075e) (w 0xd7a535ca3d1109 0x1d4c51d4a738b26 0x1c5434a86970f52 0x18f417c835f0e26)) (q (w 0x21ec02f85930cfe 0x185c3098855110a 0x12f42bb83230c66 0x1a741b48a5d0352) (w 0x1d3c29146978dd6 0x137c52b8a268d3b 0x21dc20687158c4e 0x2674442833d0cfe))))))) (q (q (q (q (q (q (w 0x12f4191862b0c2e 0x297437586970c66 0x107c325436986d2 0x1a5e02f8a728c97) (w 0x1bae43982f910f5 0x1962513c6dd0f11 0x28dc1374a3b874a 0xd418f4a5d835a)) (q (w 0x29d611e826094e7 0x184253bc3ef0f8d 0x29741218a79851a 0x1b4a53dc1ad03c6) (w 0x6940f146d38d36 0x29f615a8666834b 0x76a34dc69b0de1 0x62453a46f1942a))) (q (q (w 0x29fe5078528942b 0x10b236cc6d903b5 0x2a0e32c8a8192ee 0x1962542c5e90bd6) (w 0x1cb43d3842d0be2 0x1c7e38f8384950f 0x97a544c2a503c5 0x2a362a78a8b82da)) (q (w 0xaa615882a903c5 0x1ea421485f10cb9 0x2a32158c6950e5e 0x245438947a98bea) (w 0x2a3e0188262951b 0x1c5a548c1f304c5 0x1ac63588a938f16 0x10ca530c0b714c1)))) (q (q (q (w 0x19a234ac6950e5e 0x25ac3574a958be6 0x1a1c342800c952f 0x1a1e25f842c8d0b) (w 0x241a54cc4bf0a45 0x16945284a9b856a 0x2a5e54b842c94a3 0x241a54ec4d50a45)) (q (w 0x2a8640f8a9f85aa 0x157a551c40d1451 0x180c1374aa58632 0x2aa626a845c954f) (w 0x2aae227894d0a4d 0x21b2556c3190881 0x1842557c85f09be 0x292558c41d048a))) (q (q (w 0x107412280cd022a 0x2ec25f8a66822b 0x2ad624189569567 0x287a55bc69904ad) (w 0x5ac5134ab9853e 0xf0c10485fb0b86 0x165c0f582990496 0x197428f86651216)) (q (w 0x1d3c3dc87910cb2 0x1ed43cd87590f4e 0x299c39c873d0e82 0x18f4313840d1546) (w 0x106422e424b897a 0xa4414786108e83 0x92e26f824a851f 0x1d2a148c3e90a3d))))) (q (q (q (q (w 0x25a23a5c3851292 0x18da3c8c2d51436 0xaac54449498c2e 0xe1c1e98a5a9437) (w 0x11dc24583490722 0xbb431986390c26 0xda61b48577009a 0x239c1c8c4890c71)) (q (w 0x19cc1ec8348944f 0x18e452385fd0916 0x13451382ed0c66 0x21b413b8a6a948f) (w 0x291c52487fb0352 0xd7a523c3690aee 0x10642224a4994b2 0x296e3da875e94b3))) (q (q (w 0x1124535c9770cb9 0x2a2614f80bb0992 0x2aee2f283af0bbd 0x18e255ec215011d) (w 0x56c0734485890a 0xca4279844e957f 0x114c2fa856a9583 0x2b1611e82709587)) (q (w 0x11224dac9b50c65 0x2b260588ac78992 0x9b2565c46f0c69 0x13242164acd847a) (w 0x56c40c80b1159f 0x1f5c202809895a3 0x17c02c80891176 0x1aec081813b009e)))) (q (q (q (w 0x1cf43da879b0d5a 0x100c2f140898e72 0x1aee2f8866f0b72 0xbcc3eb840506ed) (w 0x40c2a7804f00b2 0x1ecc3da86ad0ebe 0x114445d84790d76 0x3c431480891582)) (q (w 0x10162c3853709e6 0x1aee0888113132d 0x6240fa840511dd 0x78c48081f703da) (w 0xad416082c50592 0x29d40b688f511f6 0x187411e8263014e 0x1cf613e82771106))) (q (q (w 0x26d413b8ac51105 0x224486475f84fa 0x185423d86348113 0x26d6301826c8f67) (w 0x1d8a569ca2b06c5 0x2b5e32d8ad593ea 0x185c43b846f08bd 0x2b2c43b4ad98c02)) (q (w 0x2a3e5478a7495b7 0x2b6613b8ad90c65 0x2b7650d821304dd 0x2b7e11e88fb04c6) (w 0xe5c20f84f908b5 0x11b41bb83f507f6 0xc456e8a7487eb 0x220c56f823d11f6)))))) (q (q (q (q (q (w 0x2b86210845e95bb 0xfd422f8435157d 0x11b457089bd008a 0x2afa1fac8a711f6) (w 0x10d6570845f0832 0x2b8e17c8967085d 0x1d8421a84651196 0x1b343c587ab0e66)) (q (w 0x23bc2c981c10d9e 0x78c53a818902da 0x241c10982c11436 0x22ec05388fb032e) (w 0xfd445d805f07ea 0x220c07d8adf15ba 0x118c296845e8d9b 0x206256fc60115bb))) (q (q (w 0x10bc0588ae582b6 0x9ba573c54f0bea 0x179c11581e30582 0x2ba647d85a714d2) (w 0x2bae16484ff0ced 0x2b6446c8adf0d99 0x1b363af827d04ee 0x1ce43da872d15a1)) (q (w 0x2b66206890d15a3 0x2bb6313861d1196 0x229c39e81af1345 0x3c42798aed04c6) (w 0xb2448082c7106a 0x220c1098a1b047a 0x1cf613e88fb04ee 0x29c39e80891195)))) (q (q (q (w 0x29d413181f503da 0x3c431384f315da 0x286c41a890103c6 0x84c16382c90582) (w 0x220c11e88fb056a 0x10b2044c27d04ee 0x241a39ec90d1286 0x9f413b88830112)) (q (w 0x20a2044c6cd0ebe 0x1d643b9475f81e2 0x1ed4396842c95df 0x243453087390992) (w 0x200c30a8875081a 0xa9c15781e295e3 0x2bce2828676854f 0x40a57ac6030c65))) (q (q (w 0x2a5c0814af78d66 0x13242068a61152f 0x164319861510ea 0x200c41087c701e2) (w 0x2be60ad815102c2 0x1daa57dc277147a 0x2a0432e476b9316 0x2a0657787189317)) (q (w 0x2263668afb0111 0x77c11f819104c1 0x2bbe16489068d9b 0x17f45754afd9202) (w 0x221457d887715b6 0x2b6e13e82771106 0x9f456d8a3d15f9 0xd84358810295b7))))) (q (q (q (q (w 0x2bfe4d182628d63 0x164c17c8a490381 0x78c465818911de 0x98c160816d1346) (w 0x6b450d890704c2 0xc8c5628197009a 0x28f447d823d05da 0x3744de4a4980be)) (q (w 0x10cc26488190196 0x5b45734b01814e 0x2c0e026827095cf 0xb1450d8ae704bd) (w 0x286c5454b0591f6 0x9b40cb81ad0382 0x1d9c3998b01160a 0x1c5c3ac878b0da2))) (q (q (w 0x164c17c835f0e32 0x186c30e88ef1196 0x28f447d83231492 0x1b4602f823d1606) (w 0x6c4524c2c5120d 0x8f45818ac51517 0xd7a368c1b30da2 0x9f43684a8d951a)) (q (w 0x2bb62798aec8da3 0x2c162dd85bd132d 0x20d40788ad108a5 0x189c483840d058e) (w 0x232c30e8afe95a3 0xcf450d88d915a2 0x23ec1768323035a 0x15ba568c23d1606)))) (q (q (q (w 0x100c1bf4aff8bea 0x6cc5688a8a960f 0x1b4445d823d1606 0x2b6c562827d147a) (w 0x11bc31c40898112 0x2bec545c8770da3 0x9f413b80891106 0x2b4610981b08113)) (q (w 0x2b6e30789e104de 0x9c41378b0315a1 0x55c0744ad188be 0x5400780450216) (w 0x9c413782130362 0x11244a1845281d3 0x2bee20686290652 0x1db41af81b90add))) (q (q (w 0x290c3b087ab0e26 0x1fc43f1853705f2 0x18a431986130c2e 0x1fb43f5858d0652) (w 0x1224237847b127a 0x6e631585190c72 0x2ec14f84c9139d 0x2c260ad87da939f)) (q (w 0x10c4585c9770cbd 0x1d8e3cd8762961b 0x4a2587c9c30a95 0x1e2c3b84b118226) (w 0x180c0d980e88ee3 0x122431a86170c2a 0x6e604481b881d3 0x18d2589c9430851)))))))) (q (q (q (q (q (q (q (w 0x3a43f94b15954e 0x1602074c0890372 0x273a0dcc5b90646 0x1d92376c7330dda) (w 0x12bc22049cf8f16 0x2c663098636962f 0xd7c0cb83230af9 0x1e2c36787170382)) (q (w 0x1f6c3df86ed00ba 0x164c17c815b02c2 0x1fac0b88639127a 0x17fc30986150fe2) (w 0x1f8c31585190c66 0x1bbc12b46cf947a 0x1cd452187590bee 0x2ec3c584290eca))) (q (q (w 0x5c417c86ed0992 0x1bbe0d6826c8ddb 0x22407483910d9d 0x1b3e4fa879881d3) (w 0x1e6631787658cba 0x19e24fac63d0cfa 0xb1413682170a5a 0x2c6e5248a1a9487)) (q (w 0x9e43f18b1d8fee 0x246c3ca4b1f8ff2 0xca4317844f1643 0x24fe49f862e9647) (w 0x2c863178b2108a1 0x29a41364b25881a 0x9e43f1823d058a 0x2ca616081e2964f)))) (q (q (q (w 0x2b143f14b2b8312 0xb241364b2d84f2 0x19f449f890a965f 0x5843df4b318c3e) (w 0x1d6438c835f00ba 0x18bc3f4879f05f2 0x11b4191867d0b22 0x117423187f10fd6)) (q (w 0x187c300861b0c3a 0x1fec27987ed09aa 0x2cce16387dd0592 0x108423185770bbd) (w 0x2cd63f381b10036 0x2cd455fc015157d 0x13cc3f684d50366 0xb1c3ee82c90ff6))) (q (q (w 0x7dc0f6823d04c6 0x2cb45998a75030e 0x2c9c3fb82c103c6 0x2cb621282790fc6) (w 0x1fac59ac4650e81 0x135427987ed165a 0xb243fd82c70fba 0x28c581801a965b)) (q (w 0x153a59bc45d08c2 0x15d450b4b3985e6 0x11640d8801b0aeb 0x10d459b8b0309f2) (w 0x2cc43fd44358fda 0x29d40c487f10b22 0x11663fc87f703c6 0x285e581833d0361))))) (q (q (q (q (w 0x186c3f885911661 0xb043fd8b2d08b2 0x9e43f182b50592 0x11663fc8b1f164e) (w 0x2c7e014802b04bd 0x1fe413c89070fc5 0x226074808908b2 0x3a631789dd0859)) (q (w 0x11662ca858b1169 0x2776462840d11a5 0x114c2a78a5b0e71 0x1ce629b832905f2) (w 0x15f2107c20f1375 0x1cbc56749bb808e 0x13cc3cb87fd0f56 0x188c2068b310c5e))) (q (q (w 0x188c5924a5b8cfa 0x2c9e06d8444964b 0x992596c5c70ce5 0x2c9a59bc5ff0c1a) (w 0x179259dc61d0832 0x1a440064b3d8806 0x4ac04086ba8d23 0x13fc2304b3f8252)) (q (w 0x2d0e29d857c9683 0x9c25a2c05d06c5 0x6bc1384b47808a 0x2d2e19485709693) (w 0x1adc22681330251 0x1cc43d5879b0e76 0xac0c846b78e5e 0x2d36264865c8e63)))) (q (q (q (w 0x2d3e30d818d04c9 0x2b3a5a8c5370ad9 0x9925a9c40d13ce 0x13ec5964a919522) (w 0x2d5e27f845c96ab 0x2d660cb82b504e5 0x241a5a9c62316a5 0x14dc2b74b5b9222)) (q (w 0x2d7e314832916bb 0x1fdc5b0cb1b04c5 0x2ccc5984b63847a 0x2cc25b2c907056a) (w 0x9840c3843509e6 0xb0450d87dd03c6 0x9c452482b5058e 0x8f43fb87e7120e))) (q (q (w 0xb7a21acb630cc6 0x2d9421a4b638436 0x2bbc3fd44358366 0x286c16f4435886a) (w 0x290e11e82c91486 0x29c0c48ae30fe1 0x1fac5998a9104c2 0x1fb423684650fd2)) (q (w 0x2cc43ee81e309e6 0xad416382c1058a 0x1cbc3b08b1d16c6 0x19f431787970f56) (w 0x10d452187fb0c3e 0x86c13e87f7047a 0x57c04481bf0376 0x1d865288674886b)))))) (q (q (q (q (q (w 0x994222830d0321 0x2c76201837c9487 0x2b62599c8fb1635 0x2b6607884f30c4e) (w 0x2c0c0d7840511e9 0x23bc56c88cb1346 0x29c0fa81f70312 0x3c4576826304c2)) (q (w 0xad4453823d0436 0xb040f182c7106a 0x7d647d8b63058a 0x98c130803107e9) (w 0x11b450b845f0c02 0x2ba210dc23d04e2 0x1d9c1b1855307c2 0x1cd43d587590e26))) (q (q (w 0xbe411e8b010e5e 0xc40c488ef157e 0xb040f1826304c2 0x22ec11e827111f6) (w 0x6cc5b182c50436 0x1ccc57343f5884a 0x1c5c3ac878b0ece 0x2b7c191835f0e32)) (q (w 0x186c47782f90ff2 0xd7c5158b00880b 0x2b7411e83231606 0x23bc17c840504be) (w 0x22ec1fa86010c36 0x6cc5b182c50436 0x117c58189a28437 0x1874232841904c6)))) (q (q (q (w 0x7d446c821b1196 0x229c3fc823d04e2 0x28f457789011666 0x2240df81bb037a) (w 0x1dba044c43502be 0x160447a41bb8f36 0x6fe05d8ace837b 0x7860ee81e10565)) (q (w 0x15e20fac6090ce9 0x103439e421b8a76 0xfd601684448567 0x1bb2202c2c704e5) (w 0x1c1c35e4435853e 0x1bb631e86668d7b 0x1c5e3f1827d1105 0x1c6613c82770ff1))) (q (q (w 0x2be43f147178e2e 0x2a2c044815f0e2e 0x1cbe044815f0e2e 0x57c04486330e2d) (w 0x184c21a87f08e6b 0x1f6c24287e90e6a 0x1ecc3f5840d02b6 0x1cbc13b80890e2e)) (q (w 0x1b443f6473582be 0x1c5c39782770e6a 0x26ca044c08902be 0xd0458e472f8c46) (w 0x19dc2e78a508e6b 0x288c385473d8cf2 0x19da385c305070a 0xb4652881e305a2))))) (q (q (q (q (w 0x2af23b7c4f31215 0x169432640498092 0x175e2d085d68c9b 0xd2a1a6c2ed0699) (w 0xbc429e434b85da 0xd2617683488a7b 0xc6a190c2eb0641 0xbac18e431b85d6)) (q (w 0xc7e175831e863b 0x16da3c5c46d125d 0x16844f245b78b3e 0x229e30b8a748f37) (w 0x2892497c2eb14e5 0x11ac59d49a38c2e 0x245e06989169367 0x67a2d7c5970b5d))) (q (q (w 0x5a411d419f82ce 0x105e17384168477 0xcca182c2e30609 0xb9419a433385ca) (w 0x5e60b28178866b 0xc0a2e2c5990b89 0x16642e0430385c6 0x170e2cc85c28b83)) (q (w 0x278a29cc59b0a71 0x18644ff49e380ca 0x27fe30c8aa493cb 0x2d7a50bc61d164d) (w 0x18a44814a238b0a 0x241631489049207 0x27d2512c0f11581 0x189c3b749f58c3e)))) (q (q (q (w 0x27c611489f08edf 0xf2a4e5c2ed1395 0x130c55c43cb89de 0x29ce3148b229457) (w 0x2bc2545c5991609 0x18a439c4aa58c2e 0x1a3e347800c8e73 0x76a006c6890019)) (q (w 0x1b5c0ed46898daa 0x82e36f820a83b7 0x8ea36ac6e30475 0x1b9c11d46d78dca) (w 0x1b7e37c82888477 0xe12144c6fb0511 0x1c741c246e38e36 0x1b9e39083848dcb))) (q (q (w 0xe1237cc7230709 0x1c9c1e843858e4a 0x105e395841687a3 0x127237dc7450939) (w 0x1d2424e471b8e8e 0x14e63ae8538893b 0x1b7a2fdc78f0bf5 0x1ed41e846df8f6a)) (q (w 0x1bee3da86fa87a3 0x17ea38dc7ab0e35 0x1d6424e45fb8f56 0x1ae638386b8893b) (w 0x82a350c7070d41 0x1c1c144420b8e0e 0x1a263d186888513 0x32371c7a30dc5))))))) (q (q (q (q (q (q (w 0x1e940ed400d8f4a 0x1b963d286e483b7 0x1afa352c7930d49 0x1e4c36246bf8f26) (w 0x1c1e3c9870e8d8b 0x1e0a360c7850d81 0x1e14373470f8f0a 0x1a3e3a6868e8dcf)) (q (w 0x1c0a37cc74d0df1 0x1c1436547038e0a 0x1aa638286a88d97 0x1bda37fc7050dfd) (w 0x1c1411d46f78e0a 0xe361c6801a8477 0x6a177c2ef0035 0x20fc00d42eb85d6))) (q (q (w 0x1c76451801a8e0b 0x6a170c2e10035 0xbc400d42ed85da 0xe261c4801a85e3) (w 0x6a1c9c3930035 0x226400d472190b2 0x1c96444801a8e47 0x6a393c88d0035)) (q (w 0x224400d472b9156 0x1d1e44e801a8e8b 0x6a3a4c7e70035 0x21c400d474d912a) (w 0x1d763e5801a8eb3 0xe5a00dc8070035 0x4c1cb40198032 0x5e00b83968027)))) (q (q (q (w 0x9ca1cbc16b0a71 0x189c1e5453994ba 0x92e33f824a8797 0x1ce23c1c58914e5) (w 0x18c39a47398b0a 0x16542c888b28e6b 0x1e3e186837e8f0b 0x2a4439847938806)) (q (w 0x644de473184ca 0x1e8e47d8013002e 0xa7c0df86b715f5 0x1324194840d0176) (w 0x16c41ff85dc8d6f 0x60c12082648bbb 0x1eae488826e8f4b 0x1ed6439832910f9))) (q (q (w 0x1a2a3e5c5c70bbd 0x114422784150656 0x23c417c88bc8fcf 0x20fe0c08264900f) (w 0x216645e858f11e1 0x21c6417858f104d 0x2226461858f1159 0xbba446c6231219)) (q (w 0x14d2448c9e1034e 0x163c43d489587f2 0x1fc4bc489990e6 0xb3c107489d8602) (w 0x158c0e681cb04da 0x1ada451c1a90b8e 0x6a42bd46b78c52 0x111a4bcc5c71157))))) (q (q (q (q (w 0xc41304a5d85e6 0x1962366c6cd047e 0x245448e854d0bde 0x2af6058843294e7) (w 0x2afe25f80b11389 0x1ea2560ca7f06c5 0x24542198429014e 0x135423147a992d6)) (q (w 0x66c0ce86f095b3 0x8fc36682628de3 0x2b7e06587268d9b 0x2b9e2dc84d50ce5) (w 0x2ba612084210149 0x9ba576c94f0a45 0x2be611e8af1858e 0x12c42144afb906a))) (q (q (w 0x2c1626c85229603 0x75415f44b18962 0xb2441b41d5857a 0x244c21642bd858e) (w 0x1d443a7896b1256 0x141c3d142bf8a46 0x2c8e2a0878c963b 0x2462582c4b51609)) (q (w 0x5c3954919866e 0x19a2593c8ff0026 0x24ac3564b33856e 0x1ef435e81369677) (w 0x2d8e25e852896bf 0x19625b2c6fd0545 0x190432e4b678b3a 0x18744984b698536)))) (q (q (q (w 0xb9c17184289263 0x199c2dc85e296d7 0x2dbe37c877a96db 0xfc4394c6e30e51) (w 0x2dc619e845a87e3 0x9418186910e19 0x119c22e430385c6 0x166c2a6470d8832)) (q (w 0xb7c155873c96e7 0x2d9a5bbc2c916eb 0xbfc5194b678b2e 0x10c2b74b798b52) (w 0x2df64e7879c96f7 0x2dfe1e383cd0ad5 0x17925bdc04116f5 0x14dc2a54b818b8e))) (q (q (w 0x2e1616482de9707 0x2e1e2ce85990cc9 0x19e2181c4270605 0x14dc5bd4b898b8e) (w 0x2e3620c84469717 0x2d725c7c40706f1 0xf0c3324b5d8c42 0x2dca5c8c4e30a4e)) (q (w 0xd41754b738b2e 0x2e561f783629727 0x2e5e20c846712e9 0x1e7a5ccc62116a1) (w 0x171c2bf4b9b94a6 0x10640708446973b 0x2e8615a8668973f 0x2e8e2cb859b0a95)))))) (q (q (q (q (q (w 0x2e9622283b109a5 0x29f23cec7710f39 0x641764a7d8b72 0xe6c1cf890e974f) (w 0x1be43bd85ae9753 0x2eae3c485c28ef7 0x15ea5d6c3e106f9 0x1cf25d7c5cb035a)) (q (w 0x2dde1648b770456 0x6400980170e89 0xb1416f48d791ae 0x2ece16382de9763) (w 0x149c5daca0f06c5 0x118c3058578976f 0x290a5dcc33d0b8e 0x187412080cf1522))) (q (q (w 0xcfc22f4a439262 0x2ef620784289777 0x19ae33685e90cd5 0x1d82336c9110e79) (w 0x2efe11582251222 0x26da5e0c2fd06bd 0x18745e1c2ad01c2 0x196456a854a978b)) (q (w 0x2dc25e3c5a90736 0xb7a5b8c4670832 0x2f2e14a8bc9856a 0x1e8a5e6c33d06f9) (w 0x11725e7c3f707fa 0xc725e8c41908d2 0x2f4e22184450762 0x19625eac011019e)))) (q (q (q (w 0x242a5ebc4290a8a 0xbcc1af4bd995da 0x2f7631e8a1e97b7 0x2e4a5efc4e70cfe) (w 0xb5c39e4be1802e 0x12fc05882be85af 0x2c062078b0097c7 0x2c9e47f8019164d)) (q (w 0x110a507ca0f0a41 0x14825f2c41908d2 0x12f42914be78eaa 0x2fae15682de97d3) (w 0x2fb6115822503c5 0x1f325dbc3ef176d 0x18241324bef87de 0x2fce191846297e3))) (q (q (w 0x14825fac34708bd 0x2ed428f4bf78ea2 0x1ea414a82b0976b 0x384071801a97f3) (w 0xcdc19f8ba697f7 0x2ff60fb85b6974f 0x24c25ffc0cf05d9 0xc2c1bf4c018832)) (q (w 0x26e4190837a9807 0x2fee0678bfa9373 0xdd229ec5a30a79 0x11122d1c37d005a) (w 0x25b42164c05819e 0x24ac333496d8a46 0x30262dc8b50980f 0x287a605c42105dd))))) (q (q (q (q (w 0x1acc3ba4c0d852a 0x148c4a78664981f 0x304e31e86649823 0x2e5260ac5cf0ce9) (w 0x16a42a54b9580b6 0x2dac44542f785ee 0x3066191835c982f 0x243a5bfcb7f0a4d)) (q (w 0x24744b585a905fe 0xf0c1df856a921f 0x17125bfcb7f1837 0xd6c4434c1d8efe) (w 0x149a60fc2e505c6 0x6841364c2189ca 0x30962d386609847 0x5e2613c50708b5))) (q (q (w 0x171c2bc41e983d2 0xc0405a84329853 0x17ac2f887989857 0x30b64ed862e8f33) (w 0x148c50f87530bd2 0x15e4523857a985f 0x11dc31a4a478cc6 0x30ce3ab879e9863)) (q (w 0xfbc2934c358a46 0x30e630a8444986f 0x2b82074c40d01d1 0x25d45684c3b867a) (w 0x30fe2c4862e987b 0x274431787af13f5 0x2c324fdc96b0f2e 0x10c2586c5ef0bea)))) (q (q (q (w 0x152c2f8876713a2 0x2efa620cb0d0cbe 0x11c1a54bbf8b8e 0x310e22e845f09fa) (w 0x179a4ddc0451375 0x1a6c12b4c458b62 0x247e48f8524988f 0x312613880450215)) (q (w 0x2536291894d08a1 0x276c31785e91455 0x217a625c5230ea6 0x313626a84e108ba) (w 0x148a625c4c31895 0x31463ab8c4f8986 0x21b2629c60f04dd 0x9bc15a82c90ede))) (q (q (w 0x200462887bb0c1e 0x106442f84e102aa 0x21b2628c14b103e 0x183c62886811356) (w 0x5b4053825698a3 0x218c186855d088a 0x21942c4858310b6 0x19d433085c70b4e)) (q (w 0x17cc31d869b123a 0x287c625875b0ea2 0x3134261829f0a46 0x18f45154c55954e) (w 0x31544368c5789ce 0x207c0aa880118a2 0x28743db4c518296 0x130c14f890b0c7a))))))))) (q (q (q (q (q (q (q (q (w 0x21b430f84e7143b 0x1a0c62882b50592 0x554400814b103e 0x57c430895710d6) (w 0x3156619862e98a3 0x20040df85f11455 0x17c450f4c5982aa 0x1d444b581bf053e)) (q (w 0x316262dc4bd0a46 0x148c3a88c5992d6 0x102c6264c5d897a 0x52c400881f037e) (w 0x2ee456d4c5f82aa 0x21b442f8c4d130a 0x200440f8c5709c2 0x216c26a81550296))) (q (q (w 0x25ac3a8852907de 0x218425e8c5d18be 0x2ee6628885d02be 0x13410b85770361) (w 0x317e0ae87c498bb 0x57c43086831772 0x2ee458a886a9773 0x287c12882be962b)) (q (w 0x217431e867f097a 0x207c27382b518a2 0x21b40af8861058e 0x117a58acb150592) (w 0x18c1774bb993c2 0x31861ec834a98a3 0x1a0c4354c6388ba 0x315454c4c659292)))) (q (q (q (w 0x19642f4862e98cf 0x1d443a9891d13b6 0x31ae577885498d3 0xa546124c6d962a) (w 0x634306825f0ab6 0x2192637c61b169e 0x207a638c85b0b12 0x35c6374c738296)) (q (w 0x31d62738c7298df 0x1d3c4958a9b1215 0x187c6328c751532 0x200442e8c6d10da) (w 0x218458a885502aa 0x25244354c6582be 0x319658a885518ca 0x31b630e80db136d))) (q (q (w 0x31de58a885518ca 0x10741328c491725 0x25064a084410c1e 0x2a4430885570321) (w 0x17c44a6455784ca 0x2b9c2b54c79943e 0x207a573c3291206 0x1064617895b189a)) (q (w 0x18ec2f78ae710be 0x247448d89df0cba 0x1e6431787970f2a 0x1a0c43286210b12) (w 0x2b9e30e863510d6 0x155c2d382590ab5 0x2474637853b0cc2 0x163c3a8863b10c6))))) (q (q (q (q (w 0x1a0c6178523143e 0x256c40f8c4d052a 0x21ac06d84191366 0xa54573861d0c6a) (w 0x218458a885518ca 0x1384550425982be 0x2c5442a815f10c2 0x14ec19185788aaf)) (q (w 0x218c48d844d0b8e 0x287c2c7874f0be2 0x188c2ab8c2f0a46 0x1a0c573825910be) (w 0x319430e863510d6 0x57c4308b1510aa 0x139c50f4259852a 0xfbc29445578c7a))) (q (q (w 0x155c40f81490f8a 0x18f432e87af0eae 0x1a0c14a825910da 0x319430e863510d6) (w 0x57c4308b1510aa 0x36c257894084b3 0x2c5442a8c650c3a 0x155c12c8c768aaf)) (q (w 0x155e031810a84b3 0x36c4988a430e42 0x216c58a885518ca 0xac085494184b2) (w 0x107413285570e42 0x96442d89410c1e 0x215463280db0c3a 0x2cdc2af4259962a)))) (q (q (q (w 0x250625e885c8aaf 0x57c43082590902 0x1a14384830492b7 0x1c265208660860b) (w 0x994520ca910321 0x10b4012800c9487 0x9fc4b586f30852 0x148c07a80f70ea2)) (q (w 0x52c40f84e1129a 0x103407d88571072 0x217c311848110ba 0x21ac341824708ea) (w 0x57c43082590916 0x138463940f792b6 0x11d442f886104ff 0x1d444b58a3892b7))) (q (q (w 0x256c0aa85231002 0x11d442f840d10c2 0x12f442a848110ba 0x217443580f70d06) (w 0x57c43084810916 0x10b442e40f784b2 0x10a417c8a7092b7 0x12f428f875112d6)) (q (w 0x9fc42f4aa1881a 0xbe4589890284ff 0x2c4e553863295cf 0xfbc62f4b158592) (w 0x21b433f8aa1166f 0x217c42e827f162a 0x258a13fc4770906 0x315c515886d0c76)))))) (q (q (q (q (q (w 0x215411e8b6092c7 0x218c432861912c6 0x276c317858f0b12 0x149c400881f0ea6) (w 0x21a408381550296 0x2cdc13f886b0d06 0x21ac42f8623091a 0x96407b885b04fe)) (q (w 0x98a4b1c15f10c2 0x158c1364aa18c3a 0x2bfe57f8902966f 0x9cc48d89df032e) (w 0x2cc431782b50f2a 0x2d8619485890c46 0x90c5f68c0d05bd 0x2ef45b74c0d84de))) (q (q (w 0xe7c1f183590b5e 0x24743ab86590a3e 0x1edc3dd81e512d6 0x2cc448581e30b1e) (w 0x12f415a82c50582 0x62c2ad4b6f8c7a 0x14e40d785b30e42 0x163c2c4886310ca)) (q (w 0x1e5a626c27310d2 0x2154626862f18b2 0x241c301860d048a 0x215c4348b6f04de) (w 0x11ac42e868310ce 0x30ba5b7c27f10d6 0x313425e82df052a 0x1834121824517da)))) (q (q (q (w 0x21a4164826f154e 0x187c5b74aa78d06 0x11ac42e8aa710da 0x216c13f886b12c6) (w 0x57c430825901ee 0x966304826e81ef 0x21b413fc2c90cee 0x218407b84d518ea)) (q (w 0x6242ad40f782be 0x2ec15949638b66 0x16bc1c085c2954f 0x10bc129854e8703) (w 0x15e41b4857a96df 0x25ac48a8b6e989b 0x31663ca862e96df 0x1a3262fcc350c5d))) (q (q (w 0x189c4854c658a76 0x249e10c892698df 0x243263ac41908bd 0x33c3904c778c52) (w 0x2640b14c7b81c6 0x169c1f085e298fb 0x3206318885e98ff 0x113a55ec2f91579)) (q (w 0x2f1442a4c838652 0x321607b87e104f6 0x174c0fac1f5165d 0x9ec6354c87835a) (w 0x3dc3f08b1510d6 0x3206640885c98d7 0x130c42e8c851001 0x28c42914c85897a))))) (q (q (q (q (w 0x322e15a8bd89913 0x21b43408c8515d9 0x160c2e14c8d98d6 0xf9e1f683e70b5e) (w 0x1b3455f861d10b9 0x3dc3f0853f0a8a 0x29c09a812687db 0x186c1d489b7012a)) (q (w 0xf9c1f688630b5e 0x21a41198bed0f8a 0x3dc3f0827b10aa 0x16241c040958412) (w 0x58c203885b0b1e 0x47c11080950bc2 0x18bc15d82a3025e 0x1c043bf86fd0eee))) (q (q (w 0x1ae435089db0dc2 0x1d6c3a981db0d12 0x148c2d381eb0506 0x8242dc8923143e) (w 0x3214646890b0cca 0x146443388390c7a 0x21b4340861f04f6 0x3dc3f0886b18d6)) (q (w 0x18f46428a1e812b 0x21ac3408095052a 0xa0204acc6b10da 0x242c10481db0de6) (w 0x18ac43388391822 0x7ac291874f1256 0x21b431e8a1f1246 0x2172093c09518d6)))) (q (q (q (w 0x26dc0538acf0c62 0x49c2f5862710be 0x148c3a8896b0536 0x21b431e8a1f052a) (w 0x25442a861718d6 0x2f0c053895a826b 0x49a110c5eb136e 0x2004110890b0506)) (q (w 0x25442a8617026a 0x1d3c495875112d6 0x18f450f82950a46 0x3032093cc6b10da) (w 0x21b4645863d10d2 0x10b4640413598d6 0x94409a85eb0c4e 0x25ac04a8a1f024e))) (q (q (w 0x21b431e85230ea2 0xb140f1412798d6 0x8861e583d0826b 0x18cc31c8615091d) (w 0x25428c80f70703 0x15aa1d4c44b069e 0x25021e5c44f12be 0x2541d4885f0c62)) (q (w 0x281442e43a9824e 0x216c0938095097a 0x1afc38f40958752 0x21b433f8094824f) (w 0x106421f409598d6 0xf4631382b28753 0x29421f3c6091355 0x244433c8677124e))))))) (q (q (q (q (q (q (w 0x1afe11282de87db 0x21b42738af9103d 0x2b0408089c48d9b 0x118c33b8aae8dc3) (w 0x9cc304860f009a 0x207a37ec4d504de 0xb24163886d09ce 0x50c0a3811a8f8b)) (q (w 0xd2c10a838f1283 0x11741b484730362 0x183c121824508c6 0x18ca10ac26f04e6) (w 0x85440f495b93da 0x256c4368aaf09ce 0x25426a87c50dfa 0x21545bb86cc842b))) (q (q (w 0x135410a886b04f6 0x25607b87e1012a 0x9bc15a82db16d9 0x196442d85a70806) (w 0x25ac48e892b157a 0x218c30187970f2a 0x56c40084c90c36 0x187c33e861d10ba)) (q (w 0x2184575886d0c7a 0x185c43585fd012a 0x1da10ac0f70fc2 0xcf45e68bbb0b46) (w 0x216c432840308da 0x854317858f0b06 0x2bac436867d0c3e 0x186c43186010bfa)))) (q (q (q (w 0x3dc30b886b02c2 0x21b210ac09510c2 0xacc26a84f316ee 0x85442f862301e2) (w 0x200440f84c90162 0x254430815b02a2 0x185c435861d10ba 0x10fa10ac0f70fc2)) (q (w 0x2c6a37ec479061a 0x277c56147c590d2 0x11ec4a448659236 0x78c0fb85e692b7) (w 0x241c52482c105b6 0x8543e2853314ea 0x14ce04a886110d2 0x257e07884f30565))) (q (q (w 0x13e42ba49ed90be 0x2b84138845d0362 0x21a426489ed002a 0x25443080f70fc2) (w 0x200407380a310da 0xb14163881f02b6 0x26dc053823d151e 0x217407b87c5042a)) (q (w 0x21844a4886b0c3e 0x2bbc4368533012a 0x121442d40e7920e 0x15d638883608a67) (w 0x216c4f6c4030bcd 0x2c0c22d4aaf8b1e 0x13cc42f84650832 0x2b0e04a886109aa))))) (q (q (q (q (w 0x2cc25b6c4191775 0x256c4358aaf1586 0x78c0c481f710c6 0x26dc16282c118f6) (w 0xad416d823d14ea 0x21b43e2821510d2 0x54440f80e715de 0x39e483809510c2)) (q (w 0x177a091c123026d 0x19bc32f85b90b4e 0x274449587af17da 0x132414f8abd0e5a) (w 0x200210ac63d10d2 0x1ecc42e821502b6 0x9ec435809510c2 0xb04164886d056a))) (q (q (w 0x3dc3f080e710aa 0x21ac04a88610a66 0x1f84073885504f6 0x9ec4358a7101ee) (w 0x3dc3f080e710aa 0x14ce300845c842b 0x13cc42f846f1596 0x254430821509aa)) (q (w 0xb24436827b10d6 0x39c42a82c7103e 0x10ba10ac0f70fc2 0x1b4442f47c5961e) (w 0xb2443682150c4e 0x9ec435809510c2 0x39c42a80f70fc2 0xd7c07f8452812b)))) (q (q (q (w 0x21ac04a8b1281ff 0x1f84073885504f6 0x2a4c07f409581ee 0x10bc39687331236) (w 0x132455e40e7881a 0x3fe17c843281ef 0x135c10ac4131299 0x56c402495b8966)) (q (w 0x29c625e84c91126 0x226c557c1a904e1 0x18bc13e80950b06 0x29c4214896b0f2e) (w 0x225c17182e7047a 0x7240d08a1a94e3 0x254117818314ea 0x2284538861b04fa))) (q (q (w 0x1842538c27b10de 0xcc2214ac38a76 0x8b43e44acb887e 0x303625e8b6a9787) (w 0x97c13182411725 0x2c425f843298d7 0x37c187844098f7 0x21634f80849903)) (q (w 0x97a34fc3390af1 0x2e6c1af4c858306 0x173428186789737 0x6400982e09917) (w 0x323e1f78ac0991b 0x12320c7c1f7031d 0x42a648c62b02be 0x12fc60b4c9380ea)))))) (q (q (q (q (q (w 0x5544498805182f 0x255264ac88b02be 0xc342224c97814e 0xcf420185a29933) (w 0x32765ae889a9937 0x327e2e685130cf1 0x328644d8975110d 0x223c396891b1545)) (q (w 0xb9c17284770852 0xb8c5174ca385c6 0xf6422f4ca585d2 0xec42224ca788ba) (w 0x2e942214ca98886 0x32ae2e68678974b 0x98a656c30b1401 0x22442b4caf8c2e))) (q (q (w 0x291e2e38a469963 0x225a659c6330bfe 0x32d62c286330c26 0x73265bc48b0c6d) (w 0x186464c4cb980c2 0x32ee1fb837e9933 0x117265ec34106f5 0x6ac5a14cbf8c0e)) (q (w 0xc342204cc1868e 0x31c5744cc381b6 0x331620e844295d3 0x323645080171919) (w 0x3232663c41d1931 0x22a2664c4f909fa 0xf5c33c4ccb8cfa 0x107c22e4ccd87aa)))) (q (q (q (w 0x334606482e0999f 0x33424a8c9510cd5 0xfdc2f24cd181b2 0xfdc186837499a7) (w 0x18c1c64cd5866e 0x18403582e099af 0x336e270852299b3 0x10a2661c4811985)) (q (w 0x305c44549e793ce 0x36c23589a8982f 0xea618683a89353 0x32345708cd706f5) (w 0x2b4266bc8a1174e 0x337e4ba8cdd80ea 0xdfc1f0867f0a49 0x10c44b5875119be))) (q (q (w 0x324402888b097e 0x91405280a7018a 0x141c17088931152 0x2eec26a84a91992) (w 0xb9c66b841f08ba 0x30f2218ca0105c6 0x18c17082450842 0x333a218c43100ea)) (q (w 0xfee1fd8c8d1992 0x260464684d5199d 0x222c2ae84bf075e 0x34406c8031100a) (w 0xfec449810b014e 0xdfc1bd83e107a6 0x346171843100da 0x157c170818515b5))))) (q (q (q (q (w 0x182c21083450686 0xd1622e84610c02 0x1e5c1fdc96b1819 0x1624292c62f0863) (w 0x10642bc888b1136 0x117c340861f0c16 0xf7c1ec88931152 0x22941a28cc90a1a)) (q (w 0xd1606888871632 0xfbc40281530f91 0x294c3ab835b1532 0xb8c172862f0f3e) (w 0x9cc121820e9303 0x28060e581cd04e2 0x165444d88570352 0x10fa56dc8a10b12))) (q (q (w 0x187c4c0888b0c32 0x141c44988a90d02 0x117426a8cc9093e 0x2b6c1a28c8d083e) (w 0x2c6445280d1110e 0x30f63418c4a868b 0x201426a84cf1126 0x35422e886f087e)) (q (w 0x10644d98619088a 0x180430585589993 0x260426a845d0b62 0x2b6c1a28cc91116) (w 0x3444438b19114a 0x335e58c88a50d06 0x14ec1088b570bad 0x17742ac85e70c16)))) (q (q (q (w 0x8461c385b107fe 0x8443008b571995 0x25ac4fe842e8423 0x224c108862f0f2e) (w 0x222c17182e719ae 0x229456d83451992 0x84606888871632 0xd145ab86011499)) (q (w 0x226c29d861f1152 0x2c6445282110c42 0x1f241f7835a8423 0x10bc399815d1526) (w 0xb9c172810b014e 0x224c2eec88b05c6 0x2b6c1a28cc90422 0x3444438b19114a))) (q (q (w 0x9e466c88568423 0x9bc4378245068b 0x5fc42b4cc9920e 0x139c598855d0b2a) (w 0x208c0f188a90b66 0xb1c16282c10592 0xb82665c8a1056a 0x914022855f0056)) (q (w 0x9bc13986030c1a 0x31c3d24ccb9996 0x91413847a58c36 0x215c0d48cd919af) (w 0x337e2c485951136 0x108413881a91885 0x224c6588cd9048a 0x34444382111996)))))))) (q (q (q (q (q (q (q (w 0x1562068cb19114a 0x1804305855f031e 0x22a454f88228423 0x134a670c4df09c2) (w 0x106c2208559076e 0x245c50b80db0c16 0x25ac60b861b047a 0x3384402844d0e76)) (q (w 0xb9411e861b122e 0x224c068888f05ce 0x13840a58822876f 0xb9405d8955122f) (w 0x2556068888f05c6 0x245e0688917111d 0x255460bc1551009 0x224c31183b710de))) (q (q (w 0x25c24aac0d1111e 0xb9422084af0d06 0x344447862305ce 0x338e13c885699c3) (w 0x21bc67080c90689 0x3444478623076e 0x25544458893122e 0xfbc1bf8886868b)) (q (w 0x5743e4852707c2 0x246c3a783450d06 0xb944498917089a 0x344447862305ce) (w 0x6a40e540d182be 0x215c44d8185068b 0x331a1dbc5950b12 0x2c6445249178192)))) (q (q (q (w 0x29fc60f40d181a2 0x29fe044889292ab 0x244429c4cc78d06 0x9e44374ce19142) (w 0x5fc0c4885719cb 0x33a62d9855c99cf 0x22a4673cce119ce 0x2294310889b0c3e)) (q (w 0x7dc2af4ceb94de 0x22943098c6519c2 0x31ba632c53b19ce 0x28a426f8a350f76) (w 0x1492670c2e705ca 0x14964438ccb15b6 0x223c23584751116 0x33ac068868319c2))) (q (q (w 0x29bc4528c651152 0x13cc0a688229997 0x337c56d4ce19662 0x223c4438ce115b7) (w 0x332c4498471090e 0x3444508539056a 0x29bc4528c651152 0x14ec2ac855f03ee)) (q (w 0x11d429288929997 0x222c67580d108e2 0x2294665867d0c32 0x149663288a914de) (w 0x224c54481571009 0x18f4292888f0496 0x186c445886f0cfa 0x15941728ccb0c32))))) (q (q (q (q (w 0x29bc4528c651152 0x31964b58c948a4b 0x1a0c665c15f1125 0x224c2388c9099bf) (w 0x18bc3cb896b181a 0x16241a7842519be 0x316648d8c589923 0x15ac670c2070b89)) (q (w 0x1c3c3ca89df0ade 0x138407c86ab0c5e 0xb9462c8453089a 0x2c00382e70706) (w 0x1e2c480fb05d2 0x1a0c0038c591451 0x11f42358893111e 0xb942c48c911116))) (q (q (w 0x182433b400785ce 0x208c005c2d512d2 0x113445484d509c2 0x3e617382e51452) (w 0x223c07c8c650e75 0x121c23a84811126 0x33ac0688007110e 0x2292003c5251136)) (q (w 0x3272003c00714de 0x1e42068c1970352 0x138445488230b8e 0x9c207cc4d509be) (w 0x1d450043838486 0x164444388570352 0x1e54341862f0b1e 0x226c07c844d1236)))) (q (q (q (w 0x188c17388a105ca 0x65c4b2882281f3 0x2d74292c8a909c2 0x246c4ef8a29089a) (w 0x160c31182e705ca 0x1c3e341862e8d57 0x3e42c186ab0f2a 0x303444540f98c46)) (q (w 0x1e463968ab50d57 0x9ba126c24d0bf5 0x15ba500c5fb046a 0x277c514844d0a4a) (w 0xb9c17287911236 0x18e2292c62905d2 0x161444387918916 0x32cc45445258a4a))) (q (q (w 0x222c31c84bd1946 0x2294292889b156a 0x3166003889701f2 0x1114085860319b9) (w 0x11ac5dd897519a2 0x324662c888f0832 0x1a0c62584d11009 0x21bc220849f191a)) (q (w 0x117c1ec84d51366 0x223c235841908ba 0x3244443858f18b2 0x145a646c007112e) (w 0x10fc0a0849f0592 0x2c0c026860304e6 0x117c1ec8c8d19a2 0x1464235841908ba)))))) (q (q (q (q (q (w 0x9ca0a0cc59111e 0x32460d48c8d8592 0x187c31088a91136 0x160c6504c9d8c5e) (w 0x33242ee4ca18b1e 0x226c19e88870592 0x18bc30f86211152 0x32544b587970d06)) (q (w 0x222a2eec45f1942 0xb2445443fb87f6 0x328e317861f192b 0x215a664c3fb0f2e) (w 0x160c2c8889b0352 0x33443418cc899a3 0x177430789e104de 0x10c62188ca28bbb))) (q (q (w 0x3252651c58f1991 0x1e5a651cca30d02 0x1a0c6718c9d07f6 0xfee651890710de) (w 0x177423a88870b1e 0x225c62c888f0282 0x180c31b4007800e 0x327623b86388283)) (q (w 0x31644478007114a 0x314c5ab40079996 0x18741324c598592 0xcc0854ca381b6) (w 0x11c5dc4cc9805a 0xe2c28b4cd1808a 0x34617280d099bb 0x2012671c60d04e1)))) (q (q (q (w 0x36c06a886f1896 0x221c5db87c89897 0x42c027807500e2 0x117465084d51896) (w 0x3e4447846b0832 0x2ad4452815f1126 0x3e44474bb785c6 0x11f423588931897)) (q (w 0xd9c0ae807a9943 0x339e664810b19a2 0x215c67380db19c9 0x106422f8007176e) (w 0x229407c888f1942 0x3e60af8ab51126 0x2ede55a8cdf1149 0xfbc4aa40f981f2))) (q (q (w 0x224c40287c90986 0x221c0af815502ba 0x3e444b8007061a 0x2ad44528adb176e) (w 0x3e444b830d110e 0x2c6418f40f9800e 0x3e400387c99992 0x1224606889292ab)) (q (w 0x3e444589d112aa 0x226c45188569633 0x268c4378525194a 0xc7c497802d0066) (w 0x3e400388a1112e 0xb9451488a914de 0x149658c876705ce 0x1226449848912a9))))) (q (q (q (q (w 0x3e435545258a4a 0x149439d896b0912 0x223c23b87c88913 0x1e4407c80070912) (w 0xb41a288568913 0x225c18f892f0b26 0x221c65a889b000e 0x3e424486390916)) (q (w 0x90c10c81e28913 0x6a40bf827104e6 0x29bc24445259142 0x307c28d89808913) (w 0x1e7c4b58a530852 0xb8c173862f0f2e 0x221c56d80f91116 0x241a355c489114a))) (q (q (w 0x9e443785cb1656 0x1f2624488a51142 0x223c08584df192d 0x1aac1b2833d06ce) (w 0x1c17182e50c3e 0x122445280f91116 0xb84122826f192a 0x1f242bc857b035e)) (q (w 0x14ec24488a50d06 0x2c6c53a436594fe 0xd9413c886f0c36 0xd9624488a51142) (w 0x14941228cd90395 0x215c0d4857b04e2 0x78a1b2c53b06ca 0x90c10c855b0b66)))) (q (q (q (w 0x15ec13882730c06 0xd9401a853b1142 0x16cc53d4525800e 0x2284301860f0ab6) (w 0x1c1b280350a76 0xd1465845258a4a 0x1c1b2802d006a 0x224c3418430868b)) (q (w 0x222c292826f068a 0xc4444383b701f2 0xd940168489114a 0x186c1324345800e) (w 0x331c3174365847a 0xedc6328796876f 0x229431080f90b16 0x31c13243b78912))) (q (q (w 0x305a218c61b0306 0x5fc3d588a91566 0x10c4437822f039e 0x27cc0d382e1048a) (w 0x3e444588a105ca 0x1aac03a80070622 0x122445286210d06 0xd1444d83b710ae)) (q (w 0x201426a8a988863 0xb8421080c508ba 0x25ac3a889f3034e 0x11d408580a7085e) (w 0xc4403a8431111e 0xb8c17386830d56 0x188407c888b000e 0xedc42b8489114a))))))) (q (q (q (q (q (q (w 0x31666583451136 0x332423883fb1125 0x1c1a7858f063e 0x223c062889701f2) (w 0xd1624488a50c46 0xcf42ee8b411125 0x226c1a2888708ea 0x187c310888f1152)) (q (w 0x122445280f90c46 0x17721a2c0c5112e 0x122445280f908ea 0x229462580c5112e) (w 0x332c06288970912 0x71c1f78bc2876f 0x277c52980d1183e 0x221c2c787950f3e))) (q (q (w 0xd1413c88570e1e 0x2294443858f125e 0xc7c01688970912 0x1c07c80c5076e) (w 0x27ea068c15f1126 0xa5460684bd0d06 0x224c068886f04be 0x24bc2c7803302be)) (q (w 0x225c1db8887063e 0x1c24488a5018a 0x292003c0f91116 0x15ca062c423022e) (w 0x16cc2ad40d1832e 0x45e0c1836481f3 0xc7e0038a710fc9 0x9662e382590ce9)))) (q (q (q (w 0xd16468862911d1 0x5c00980190e4d 0x35c39343b79192 0xd1c60543fb818e) (w 0x982211c46108ba 0x2632218c183047e 0x11c1a644898446 0x14961ba837f07b6)) (q (w 0x177625f8a4b1471 0x288c19481b706bd 0x12f431e8922836f 0x19fc5f446ab8cfe) (w 0x1f2602781028e1f 0x15ac2b78207033d 0x221e29d897290af 0x223e25e863d1821))) (q (q (w 0x1d22158c4bd0561 0x1fdc00980170032 0x107406786928fef 0xc401481c68d27) (w 0xea630c83a89137 0x27da450c41f184d 0x1972451c63d053e 0x133c4c148c9853a)) (q (w 0x25561df8334925f 0x9b239cc40d0e71 0xb1461149818352 0x263627385229307) (w 0xa5422384af13e9 0x27de30e80db04c6 0x20fe30e80e3107d 0x153a525c4671801))))) (q (q (q (q (w 0x286c12f4a7185f2 0x2ca253fca49109e 0x29244278a7f02f6 0x35c3824a7f920e) (w 0x69c53f8ab3818e 0x29e253fc23d04e2 0x5ec0c181e30a7a 0x210212ec84f04ba)) (q (w 0x211c236896b157a 0x139c422879708ba 0x2cc452d862f09aa 0x2bbc40e88530cfa) (w 0x21242c184c9058e 0x1ffc31082b50c36 0x98252dca3d10a2 0x210c12e8a5b1436))) (q (q (w 0x213c06780a30196 0x29240538a7f0fbe 0x9c40d4884b120e 0x180452d425d847a) (w 0xb040f181ef151e 0x3740148843039e 0x974382883f0302 0x241c0d381a91096)) (q (w 0x8f442782711492 0x7be0538a7f0fbe 0x241a12ec2c51399 0x97c0bd81e30582) (w 0x260c0f7884f1436 0x135422841ef847a 0x1e06383878094b7 0x26dc13881af1565)))) (q (q (q (w 0x186c13e87df1436 0x162c2c8884b1092 0x28f4428823d109e 0x29e652481ef1072) (w 0x207453fc4e71661 0x214c48382b5058e 0x2144044884715de 0x29e40f78839147a)) (q (w 0x25ee4bd845083df 0x326253cc60f04c9 0xd6a559c41908ce 0x185c61843a5874a) (w 0x2c661d9831a95b7 0x199256cc32315b1 0x112258dc63d09be 0x1e5c3174449897a))) (q (q (w 0x2ca617c858f17f2 0x10c2595c5c71489 0x1ffa218c61b054a 0x29c06a8257053e) (w 0x7bc41d816502d2 0x164455a88509683 0x12045a08c92976f 0x2edc59c4bc38dd2)) (q (w 0x20e413c88511872 0x120464c88491786 0x20ec0b581651082 0x1ba45a0891503de) (w 0x1a0c4234b399086 0x12bc32e8bb782be 0x153a5e1c6190886 0xbcc5e188490b1e)))))) (q (q (q (q (w 0x247448a816b02ca 0x2d0422086e91682 0x1d5c2934b418dd2 0x16ba5e1c62f0f3e) (w 0xf8c26e8bc30b1e 0x1a8c35386e30ef2 0x11f442384c30182 0x197425783a71682)) (q (w 0x2ad44288bb70cb6 0x594004800304ae 0x210c426883d03a2 0x3ec209891d0dd2) (w 0x20ec2fd840b1672 0xe0b4816b03de 0x262bd83db0691 0xc14f81550ffd))) (q (q (w 0x111a001c1ef1076 0x2142060c619061a 0x210c50c81d184f6 0xc3ef81ef1076) (w 0xe9e2e68cd28007 0x1f7a353c27b0fbd 0x5f40e7477984ee 0x78c426c06b107b)) (q (w 0x69c0d084890e0a 0x9bc13982450486 0x1f7c427c2c9109e 0x20ec13c827b1072) (w 0x214431e885303de 0xe42180031432 0xb1c429876f1039 0x1ffa59cc2b50592)))) (w 0x554423881d18ae 0x7bc41d815f0296 0x9ec3ef862d1683 0x5e1c1ef1076))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1878065921638694947),(3,1253443),(4,69823804974946436332699782),(5,17114579103),(6,14499438098204019703812),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(36,113260906135695),(66,14315015698960621871108),(68,1843241),(74,1376296),(96,8449599694789079015572),(98,986386185466314899),(104,108205022599515166208704582),(115,2393581851056341321034930111848468),(116,316949224417000719246785421332),(123,12544240880419002884121),(124,1099004218327802020),(127,12544240884268099248148),(138,117108659953811),(139,125906229469332),(145,708130115659372115451963482134),(147,10810269458237556883522),(154,128655679766700),(160,16711876787),(188,10773132750418941878276),(199,1067452079008948356),(207,1324083581899038726),(210,8634116660276118233255),(219,59489605699247644798192750719882567717),(220,1040455769877504071),(221,3449191),(222,74962182484208473156288614),(223,1531270608053510173),(232,136342998900761),(234,174830805049374),(237,14499618255385133416482),(240,103915929854108),(244,10773389459995748507652),(247,1482787),(250,140203706007718),(261,130870278536229392593764366),(263,1053947328648847525),(264,8449559153044570308740),(266,316948316947827721183097970710),(269,130857387729094),(272,562209947727090106860807830451635083665478),(285,1842004136921817106),(293,38387158345452511361024053),(294,1032478869355378394698168442901),(300,17114652862),(302,1433769),(303,103366241058964),(308,99517413433477),(319,2089182),(324,130870721258093759498174490),(327,1099002567986733211),(328,106390194929471084095447113),(339,128655545450653),(340,1053946228801650845),(344,15385161071558088228924),(345,35666780080896418227863572),(350,12818825246),(351,316951037030921854098338201620),(360,9408893441962145054879),(363,1148539962515619999),(368,80273342496835),(373,108311694327940),(374,109411205955716),(375,116008275722372),(376,124804368744580),(379,13134550210374361784393),(385,230279819554295322767127625734),(386,2028429149014349121198275170451460),(397,954875284611965060),(398,1026932878649892996),(399,576527280676446275),(400,1026937276964839556),(409,12027664488512367419398),(410,12027736546106405347334),(418,1035953272983052388),(420,963883583378350214),(421,1035941177416278150),(422,1035945575865442438),(434,125906229428372),(436,1121523314164293729),(448,1121519466880499864),(449,1532070),(450,15053020595190753755202),(452,112709740839044),(454,113809252466820),(456,16711950489),(457,120406322233476),(459,1819510331262394434),(466,99135939067026007887781958),(467,140201625723056),(468,8449599696438682099913),(475,981901280825409620),(485,2393596711475411674350242536931350),(487,12752224425),(488,38386863175029333870952468),(499,2089211),(502,1148546562739552428),(504,262470492148165809933201719312),(506,73752444949314401467441285),(509,7822234722908043788372),(514,1360031),(523,14757800630218742456338),(529,1040453574210543748),(533,240188780772717486580787871764),(536,125906632220841),(538,30528513261097222461005853),(544,990910679573102740),(548,1531277205459083284),(551,1540282755446259734),(554,12618009843414641926169),(556,1035937873579024425),(578,16711950537),(580,128655344148649),(588,1585320401255923739),(589,689132662241525788),(590,129661795582611912733114394),(598,9224371956933029240979),(600,12987084358469326430293),(658,72241804197143180798927044),(665,134705074340055),(668,128658364154028),(670,15436906723),(683,9003042540049216602260),(686,129757741613220),(689,130857387319462),(698,15200585535083281694728),(721,972891882211819653),(727,1639370194458083372),(731,130307430383788),(736,1648386740300070990),(737,1648378493358686254),(738,1648386740299874350),(747,1144045712428351662),(750,38689205319403532963979293),(765,15385134061506068627506),(792,16711868629),(805,9003029041897000100018),(806,139654822838458),(821,14093889002892771967038),(822,140203437834412),(834,14351864145614343290884),(835,12544222866021097381908),(836,14352044302795457003554),(837,14647012050793696116740),(838,1121526064957112516),(839,14942159955973048942596),(840,15089733908562725355524),(841,117110136324243),(842,1878051627853185044),(843,99135643779503741924089881),(844,11400664348888045944852),(845,3547445),(846,1855553421731151964),(847,1071983720075485385),(848,3547409),(850,3252501),(851,83571004317731),(852,3350805),(853,572016532814282837),(856,257515709381291290243394338824),(857,3547417),(858,3416349),(859,31133049971391630768594973),(860,3547421),(861,17613853160286055090968586459025743899),(862,3547423),(863,12752224431),(864,3285285),(866,3252519),(867,3285287),(869,3350823),(870,9371761233342493351976),(871,3121529),(872,16711950551),(873,3547433),(874,1801471740275482642),(875,1819486138784964626),(876,14610298719827390726178),(877,14905446625006743552034),(878,15089914065743839068194),(879,124826092160020613624643610),(880,2596405950115430882776700917678105),(881,14352044320389790793794),(882,14499618272979467206722),(883,14794766178158820032578),(884,3416373),(885,8412616116498780954676),(886,14093889002893308969022),(887,127006345150639),(888,17614360195764927671581866039235985412),(891,3350841),(892,14942340130748496445506),(893,124826092304153396034289690),(894,73752924618709015365042377),(895,3350845),(897,3350847),(898,80273342496803),(899,3252551),(900,4722852924961889845308),(901,2150183033198643116711202311913476),(902,122060220833993),(903,1585336894333108309),(906,38690312137562603045666886),(907,136351522684969),(908,136349642825769),(909,126035018123768025208995866),(910,80273342496875),(911,14610298737421724516418),(912,756685010740740136),(913,1026900988382969956),(914,900800198816596040),(915,954843394345042004),(916,12433582936723997425730),(917,1143994578694602878),(919,139654620700759),(920,73752887527039391577047177),(922,8523409190730717143175),(924,31133566489239492302766102),(926,140202632265900),(928,122060287959253),(930,963850593599782998),(931,1035908187637710950),(932,684627416702812184),(933,12950091770787864870978),(934,1008886589873487968),(939,3514721),(940,810728206269186100),(942,657604719426961424),(943,7822131103828367581207),(944,1148548759615291564),(945,3449189),(946,1697927436450889788),(949,3121511),(951,14093889002891228200991),(952,3481959),(956,83566440816675),(957,269902968788186869195566759980),(960,3006791),(961,38690090803656415806824470),(962,1026930674324283433),(965,123709488226505),(966,15237560108916392214578),(967,8449581680390435315848),(968,16711753881),(969,8449622214436684636296),(972,4722911475605336383548),(973,1144045712428294318),(974,3088743),(977,1117012568181407864),(978,1031423831812808851),(980,1032498818955718821412696924228),(981,140203437473964),(985,16711950549),(986,8486403092793753395252),(994,267426484283635822124312592404),(996,1261083213888143380),(997,140203572125872),(1011,65969876167093161302309371872576454660),(1019,981897982155882520),(1027,9371972920119111884869),(1042,711649014467035166),(1054,792728653515522181),(1055,959366238378991749),(1062,792728653515661445),(1063,140199075192867),(1067,7261830582517546880698291272876038),(1068,9371972920119112179817),(1074,1022574139820154865835366203414),(1080,8412616104406569263134),(1091,127008962560169),(1092,8412670170691841892436),(1094,12618117933655130808342),(1095,38690312232148091496284245),(1096,116009819324548),(1098,1013431976714764495),(1100,8412616116501197168692),(1101,792726454291046533),(1102,2048751176628746425860134050865157),(1104,1148538315999994054),(1105,14020102026597061009437),(1107,136901815607460),(1109,130857387704489),(1124,14020102023847946395693),(1131,981902380337037398),(1153,12618036868861838114889),(1154,12618036870511105556559),(1155,1556661),(1156,846776247090651269),(1157,14093889002893308837950),(1158,12618104422856248696854),(1159,15385161073757581385805),(1160,140203437580460),(1161,14093889002891698135102),(1162,3416421),(1163,8449581680389965160595),(1164,9408812373322977894601),(1165,3383639),(1166,3416445),(1167,14056995498251604688976),(1168,38690127719664211100139600),(1169,4722915981404322644060),(1170,4722915977556031946829),(1171,16040476847),(1172,1540282755446104086),(1173,3383679),(1174,3137917),(1175,73752777004220180550230217),(1176,7969952822025367494789),(1177,108203214782563847118823494),(1178,1121515614495211592),(1179,977365239832674376),(1180,977347095474798616),(1181,977365239832772680),(1182,977347096280104984),(1183,1724949034148216936),(1184,67103426624814251013980302),(1185,2810197),(1186,292182262422703458125880000532),(1187,136347495694366),(1188,16711876789),(1189,10268442654),(1190,316948316947827721182829494294),(1191,3137889),(1192,38690312196112147450298430),(1193,1544781406935744532),(1194,12027736547755672788998),(1195,16711876821),(1196,977365238222061640),(1197,4722897960958096498710),(1198,977365238222078024),(1199,314472436684757990846494875668),(1200,140204511649982),(1201,1099004218327867565),(1202,17114120351),(1203,13134550210373355077668),(1204,17114218655),(1205,3416405),(1206,38689205319407381456240660),(1207,1544788004811014224),(1208,316948316947827721182829494342),(1209,127008761233577),(1210,1040450275608510665),(1211,3121493),(1212,140203236540585),(1213,7748727258272121534203972287127574),(1214,968384434159108228),(1215,1535780805556273232),(1216,127006345150633),(1217,11946811561),(1218,999917878962102407),(1219,8412724170455587283040),(1220,86871686496284),(1221,38690127647600019186876436),(1222,12987084358469326438431),(1223,8117540287063462060180),(1224,7379386762146062336052),(1225,9150274193224595308596),(1226,9371635122109512581172),(1227,2150158270771006118241827568320546),(1228,140203773083820),(1229,11946762375),(1230,1103491867922202676),(1231,1098981675319402643),(1232,1098995419684708499),(1233,136901345706132),(1234,846776247359185044),(1235,1458239),(1236,9003002018100078354585),(1237,2089138),(1238,12752068743),(1239,11342700679),(1240,1556627),(1241,968391031027835033),(1242,16443228326),(1243,134153036538004),(1244,68916741666347340694356100),(1245,127008760733831),(1246,1116972980930379896),(1247,108203546823956623799140390),(1248,977365239832690760),(1249,2924885),(1250,38689205310396333575143444),(1251,7969952819276588228755),(1252,9371954918370355429531),(1253,1040442028197224580),(1254,12752117929),(1255,3481957),(1256,3514709),(1257,98966314942516),(1258,116558500986964),(1259,117658012614742),(1260,11342741640),(1261,3449209),(1262,1035945576267300947),(1263,3383655),(1264,1728678),(1265,1040442026653720711),(1266,1031448573777617060),(1267,316949224417000719246651179076),(1268,95119098544264),(1269,99517413531784),(1270,129757473218736),(1271,130853696282789),(1272,130853494923400),(1273,11342758024),(1274,572023680109609020),(1275,4320673239638349344212589409673320),(1276,7969952819276588228756),(1277,12581255985549651181628),(1278,118757524570133),(1279,1031448573777313925),(1280,15385440308481095385170),(1281,972894631259349128),(1282,16711852233),(1283,274854729019115366590001463342),(1284,3449175),(1285,3137879),(1286,3449161),(1287,1481737610027827280),(1288,13023869734385554604040),(1289,316944085707459063382708633608),(1290,1099004215777730733),(1291,7969952822025031950489),(1292,2040021),(1293,128655545508014),(1294,316951037805698617090989531165),(1295,4722915975356807348284),(1296,4722915975356673032252),(1297,13208332683068834390054),(1298,103367843513964111937658905),(1299,1144051204818452576),(1300,12618144956902162448454),(1301,4722915975356807028765),(1302,792726454156796037),(1303,107598235323386771133603881),(1304,106692426519498125117997118),(1305,126034501659974905484714052),(1306,3514711),(1307,128654874362028),(1308,12544222866021097578525),(1309,14020102023847946592325),(1310,2039989),(1311,15973351505),(1312,604183654621506695800311414916),(1313,73752887527039391577047172),(1314,1071985369476890796),(1315,140204444541154),(1316,1482927),(1317,968391031363379333),(1318,1099004218328064196),(1319,130855776870576),(1320,140204578291884),(1321,3514697),(1322,15973613741),(1323,1544805047442587740),(1324,9002984003701568995476),(1325,12618577314011262107670),(1326,9003002017000365129797),(1327,12544240884268099321929),(1328,810733700538114069),(1329,1585381976390246492),(1330,114860497225871229635231764),(1331,38386973855493776128655380),(1332,12617900199),(1333,1535797849865551932),(1334,15973843025),(1335,2040037),(1336,107598235323386772274618404),(1337,126035239547753902247739428),(1338,134153036538020),(1339,6641476438213530296372),(1340,1098994319703179412),(1341,73753109113174648558026919),(1342,115461234177122225445879926),(1343,4686017987458252652575),(1344,2941257),(1345,38690127719661461717008404),(1346,4722902470605104914452),(1347,15200693636868776566804),(1348,4722915969858644910109),(1349,2576140873485644109582156943425570),(1350,13171443683126738976776),(1351,1098981675319574661),(1352,1098977826827509908),(1353,3481929),(1354,115457138711701986000486451),(1355,27808430166937916458303496),(1356,12987084341976450637853),(1357,1482815),(1358,1585389672971640924),(1359,17114243231),(1360,959370086871089300),(1361,12618144956902162473030),(1362,5050926629080976591855696627310614),(1363,292182262422703458124738830358),(1364,118761685925983),(1365,38689205319404632341528598),(1366,8449599696438547349637),(1367,15503605929),(1368,1126034062429560979),(1369,1031442526463664276),(1370,16711852185),(1371,316940458487125224493873922068),(1372,38690127670122965797085213),(1373,15973589168),(1374,102762421323924269040902169),(1375,38689205278868386598854681),(1376,316944085707450056183453876232),(1377,9224471042172816867506),(1378,1482918),(1379,1531271707766267924),(1380,1531271707766267929),(1381,9003002018649834406021),(1382,12752167078),(1383,1531270608053313556),(1384,8486475169637500076200),(1385,12581147876616525348872),(1386,3121509),(1387,1607855443903610940),(1388,118211593625671),(1389,136903627546777),(1390,123709488251078),(1391,64079746868077093224218708),(1392,118761685827731),(1393,881516070503235676836121051156),(1394,136354542321692),(1395,255046176938135870873455444041),(1396,968373436022988947),(1397,140204511600855),(1398,1724949032537407580),(1399,2089141),(1400,1458335),(1401,1148555359033999519),(1402,2039987),(1403,1950072384023330824),(1404,1482911),(1405,136351589531678),(1406,136351589580920),(1407,59489889687644719326842746525016703014),(1408,1531277205727518788),(1409,13356122247),(1410,12987084358469326430237),(1411,1013428676904648840),(1412,123705258901528),(1413,1535794550391144508),(1414,32644649999299481734447124),(1415,12581165904211053658180),(1416,85837127803408787481796628),(1417,2039998),(1418,2089209),(1419,972894630654935133),(1420,1067469673342738564),(1421,115457138711701987074515031),(1422,77078171589914098054824056),(1423,103366240837765),(1424,316949224417000720346297024534),(1425,1022575349041144902542183407666),(1426,38690090808160015434293270),(1427,1144034165945630846),(1428,448172984312178873772326690889),(1429,9408893446913571291308),(1430,140204511650014),(1431,17114218662),(1432,572023680109625406),(1433,945824880326280696910781571103),(1434,123709958054101),(1435,130857387409574),(1436,1720480069606629411),(1437,3137817),(1438,130856984846512),(1439,25942836127355921462632720756362311845709443399697),(1440,84121230499875),(1441,127008962560166),(1442,99135754491495030840434705),(1443,11946500231),(1444,15503605895),(1445,886400735498763035596462563366),(1446,14020102023847476690973),(1447,1031423832416747653),(1448,108203214782563847118823462),(1449,38690090808156167008919572),(1450,1148555359436939483),(1451,1148541614534877394),(1452,516135),(1453,140203437498540),(1454,108203325436006141721624614),(1455,14130629332913430413334),(1456,38690312245655041886314569),(1457,1585337444088848464),(1458,14314948152665208881180),(1459,208915800088668),(1460,1711438233319464989),(1461,186923151433795),(1462,972895731307847815),(1463,1032473428562000832011971362869),(1464,1040453574143418569),(1465,1603340298196131876),(1466,1148539963522326704),(1467,17114579125),(1468,15385052987366524493901),(1469,108203214755541699262603271),(1470,3088741),(1471,7261974186584935047187166661451855),(1472,140203236393136),(1473,13134568226422474448964),(1474,17114300592),(1475,14093889002893308944478),(1476,140203236507838),(1477,108203214755541699463929863),(1478,9003002018100078477460),(1479,905332389907144840),(1480,945892580209095124490755252303),(1481,108312969494662),(1482,99135754568056224505602065),(1483,127008023158985),(1484,108203325463028289376133158),(1485,13909313446075121041416),(1486,140203236311206),(1487,73752592532275842887622813),(1488,115459463005963822713192542),(1489,1603340298196131908),(1490,604182447060917304153515196564),(1491,70730204196258027646017668),(1492,114860497225871229635403853),(1493,1837529677708247086),(1494,972888033719287889),(1495,15503999151),(1496,12617908399),(1497,12617908383),(1498,2596405950115504701278193147478024),(1499,84121297559587),(1500,118761685827750),(1501,972895731106521223),(1502,1531274456948449348),(1503,140203437908145),(1504,99135754586070623149162501),(1505,69827109396515),(1506,14295670941),(1507,316949526131933281340199936077),(1508,12617908287),(1509,11811676221),(1510,8523368657784785150088),(1511,1117012568382709880),(1512,136904097587413),(1513,604183655912936430039030988932),(1514,604183655912936430039031259283),(1515,7708157487304476525842498000166994),(1516,38690312232140944469360702),(1517,12101951378659562012680),(1518,4722938493354944200764),(1519,572010485164507167),(1520,70730204155725630730969234),(1521,316951037030921850248503730201),(1522,9187577547977144311956),(1523,1909579574628024400),(1524,1585337444088922197),(1525,104465752785053),(1526,15704998065),(1527,7822068058931142991945),(1528,1130537659036631188),(1529,122060220809287),(1530,1040450275608510599),(1531,1873550777609060432),(1533,959366236432547868),(1534,130307430383781),(1535,7859209291241918349444),(1537,7969930301278451204229),(1538,73752444949314404689027219),(1539,124826313813717562738720830),(1540,108207678930658481849278502),(1543,2941209),(1544,316951037953367154071282892892),(1545,14093889002893308969054),(1546,140204511314095),(1548,12101960372664677203976),(1549,108203214755541699263078479),(1550,1765480330611507246),(1552,12987084341975511064607),(1554,1711498159119368252),(1556,140203236540614),(1557,12544240884268098854917),(1558,1896085819988295784),(1559,38690090808161665171554364),(1560,136905573982361),(1561,3088737),(1562,1697927434773184604),(1563,12987084341976450539537),(1564,9187451443338951557268),(1565,1040450275608436883),(1566,4464580493531580637213),(1567,13872528070710259408969),(1568,7707583075871918369900481097465876),(1569,69521536635570077950345353),(1570,125908041703600),(1571,15975150612950527803412),(1572,972875386315767943),(1574,1121527164602957921),(1575,1585337444088922141),(1576,7785431306752970793092),(1577,1728702),(1578,1589841045327102056),(1579,4722938493352192237597),(1580,140202833805527),(1581,4722803383716251344925),(1582,131404995559591),(1583,38690090871215908446781532),(1584,1035950523265114246),(1585,69521204589670402100879494),(1587,316949224417000721996034252829),(1588,13023977843318948954204),(1589,9002898420463094104198),(1590,117110606307481),(1591,14093889002891698167870),(1592,8486403086198965608488),(1593,92369244717086),(1594,118761685950662),(1595,12618036868861838139414),(1596,316948316947827721182829314070),(1597,12544222866020157857817),(1598,4543774787472882829974632513241224),(1599,130853695758417),(1600,8117540287063193264261),(1601,12618036868861838041110),(1602,1031427680908943508),(1603,140203236245679),(1604,316951037953367146924255969342),(1605,140202833731774),(1606,2089126),(1607,316944085707450052334827216904),(1608,17114652841),(1609,972888031773270164),(1612,8449581680390569533588),(1613,8523409190731657060485),(1614,16711868569),(1615,140201625632927),(1617,959366238378950809),(1619,118761685926095),(1620,9002984002601856114836),(1621,140202632405182),(1622,972890232943870085),(1623,1121499673456427156),(1625,17114800359),(1627,136905573867673),(1628,792726454291079303),(1629,972891332455989384),(1630,8523368650087397916807),(1631,138003609223383),(1632,1040457422433755271),(1633,8449599694788474871961),(1634,9003002018649833898131),(1638,140201759989950),(1639,122060489294039),(1640,118761685328007),(1642,8449581681490282537161),(1643,1360019),(1645,12987084341976316436511),(1646,9371954918370355814558),(1648,1648386740299874343),(1649,1859750),(1652,125907236135076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755770,get4 s2755770 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755770 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7c5e1884f10a5 0x20ec13c827b1072 0x2edc317484f83de 0x7bc41d827b0fbe) (w 0xe42780030f2e 0x210c0018a1910a1 0x212c52388528007 0x277c3c68a230c7a)) (q (w 0x21244208a5f0e5a 0x18e42ff86130916 0x5ac0b481670c66 0x59e00184bd081a) (w 0x20743ff84e118b5 0x57c0a58155108e 0xc0f7883b176e 0x2ec2648ab6903b))) (q (q (w 0x20ec0b28169053e 0x59c423484f83de 0x59e40e88510722 0x273c12b86530aa1) (w 0x1cb4399869b0f1a 0x5940b4842f0e6e 0x194e0f7883b02d6 0x1e343278b3904dd)) (q (w 0x10340b581691256 0x95c31986030006 0x10b439b872d0d36 0x21042428847097a) (w 0x29bc424865305f2 0x2dc206816502d2 0x59c3ef81ef1076 0x59c3ef81d10006)))) (q (q (q (w 0xb7a001c1ef1076 0x32cc4254167852a 0x214431388530c52 0x2712001c0030c46) (w 0x169c32a85e707c2 0x1a6c4e782570aa2 0x2dc07f87370e66 0x1f7c42084bd05f2)) (q (w 0x11dc2398849108e 0x18e4421861308de 0x5a411786310c66 0x7bc41d816b02ca) (w 0x1de20b2c003108a 0xc422863908ee 0x7bc41d81651072 0x18043018ad082cb))) (q (q (w 0x175a0b4c4771862 0x177c2f3816b87ae 0xf5e23a897483a3 0x20ec13d8b410fbd) (w 0x594428867d03de 0x1c1406c8ba48aa3 0x180c1228507009a 0x9cc137845d08be)) (q (w 0x211423584190592 0x1ffc42788430006 0x1544429815f02aa 0x1a9c0b28851176e) (w 0x7bc41d816510a2 0x1e00387e48007 0x2f920b2c2e9072d 0x36c1fd41ef8c2a))))) (q (q (q (q (w 0xe5e23383a885d3 0x26a21d4c481122d 0x11d461d43fb8c3a 0x193e23c87928aa3) (w 0x2e7a329c4870e69 0x160c5ae46a78c3a 0x1cd62c18b988e0b 0x1bf23bcc27b000d)) (q (w 0x119c66a46fd8c32 0x1f7e30e8bd48f27 0x315a3f2c4c5121d 0x19fc58d47ff8cfe) (w 0x20e61ce8bc6903b 0xaca074c62301d1 0x18a4432483b8c46 0x210e05c889c9083))) (q (q (w 0x25ea422c67f1439 0x10743ef48478c4e 0x212633f88a28fbf 0x2de240ec6271039) (w 0xb4c643484b898a 0x21462628ba8909f 0x2d82429c683185d 0x1944de48658d06)) (q (w 0x14dc517489d90d6 0x243e00c8be09147 0x10ba22cc45918e1 0x2b4c2144917849a) (w 0x26a620682f912f7 0x153a182c0030609 0x277c54989cf036e 0x103452f872d0e66)))) (q (q (q (w 0x16e451f4a1d8a6e 0x10540768452945f 0xbba51fc6290652 0x183c015873100c2) (w 0x188c31488f48e63 0x15ae194856a956f 0x102c52e4b1b8a6e 0x1e5448d844d06b6)) (q (w 0x14d252ec79f14a6 0x114259cc40308f2 0x69c0e54b4181da 0xf644e44b5d80c2) (w 0x21b24e4c45f08ba 0x30cc2944b618b22 0xca42294b798c5e 0x38c5ff4b998c52))) (q (q (w 0x131451d8428973f 0x2fa5d4c91d12d6 0x1a1600186850d46 0x36c30e8a411945) (w 0x20fe11e883e8d47 0x111a520c3ef16f1 0xe241c982eb09a6 0x2f0e18e8446976f)) (q (w 0x2f1e27384e111b5 0x2f1c41584df106d 0x18416e81ce978f 0x60c132860f176e) (w 0x20fc06d861d0f4a 0xb6433a4bd5855a 0x163c26189f511fe 0x23b445c881711f6)))))) (q (q (q (q (q (w 0x120c24085a50b42 0x9ca2d2c2ad052a 0x18744488bb70346 0x20fc2d28a1b055a) (w 0x169606d82d917aa 0x4641c584a31785 0x52c2d2841d0d26 0x120441f80db0c3a)) (q (w 0x16965ea82ad054a 0x36c30e8731176d 0x18742d289b68d27 0x68c0e345a581b6) (w 0x31b412e8a1a8e63 0x1a4a2d2c5a511c6 0xab441f81cd1972 0x1d43ef46938306))) (q (q (w 0xb740c181cd0d26 0x1cc40f146938b4a 0x2edc1ca80610912 0xab43078241174a) (w 0x97c13282ab054a 0x169441f80db0c3a 0xe540e2810a872b 0x27ca398c5a501b6)) (q (w 0x90422282eb00c2 0x36c30e82630c1e 0x1a4c39885a5107e 0x2aba1cac3950e62) (w 0x6a459745a58c06 0x1cc602384608d27 0x205e07884f3108d 0x224607884eb08a1)))) (q (q (q (w 0x22e6293839d0a45 0x2cfa35dc0030d75 0xc54548ed8006 0x1bc600186f091ff) (w 0x1a42006c0030019 0xc34546918006 0x1a3e001868e8d17 0x1b7236dc0030db5)) (q (w 0xc36c46dd8006 0x1a2600186888db3 0x1f9a0edc00303b5 0xc4cb47e78006) (w 0xe0018302932f 0x179a181c49f0a29 0xf8c4cb4a8b87c2 0x2a562f68a94967f))) (q (q (w 0x2ede3fc846b11b1 0x2edc23484830fd9 0x1840d381cc8907 0x22fc23b87ea976f) (w 0x2f562b182709787 0x1b6a5f0c49f0a2d 0x120c5e146db8d1e 0x14ec4554bc38c56)) (q (w 0x153c1a8856e9157 0x1edc48a85850a6e 0x17825f2c7b90376 0x1db25fcc1f703da) (w 0x5c3a64b6f96de 0x238e47180190026 0x2ffe31384df111d 0xefc600c6910709))))) (q (q (q (q (w 0x9417f809d0086 0x10a4226890d0a3e 0x25ac5048757085a 0x10343db87b90f76) (w 0x1d22605c62709be 0x30361308b1f0482 0x17dc12b85431619 0x17de210845c8a87)) (q (w 0x1d2209ec13d0259 0x278e4f181cd00de 0x2c360e6802b0391 0x23da60bc7170129) (w 0x202a60fc61f0c42 0x152a611c0b7015e 0xd1c2be4a8d951a 0x2743424c278356))) (q (q (w 0x137426b871e985f 0x28de0d08a369867 0x1eaa61dc27304de 0x300251bc273146e) (w 0x12042204c4b85ea 0x114262bc30f01b2 0x319631384f301e2 0xd22434c27910d1)) (q (w 0x1c1c19a4c6d808e 0x1a0c0744c718e3e 0x325633f890a990f 0x199c48584ed11fd) (w 0x32863418b78992f 0x328e34184bd16f1 0x2202652c2db120d 0x23ea434cca510d2)))) (q (q (q (w 0x21a616d88691626 0x21a2440c15f0729 0x19f432c4869845e 0x1b745d548fb8c7a) (w 0x2eae04480949627 0x1a8a652c0c90215 0x278422e46a3847a 0x79c0f5854c93c3)) (q (w 0x32d610489969963 0x2bfa451c2f91145 0x12dc32c4aff8652 0x13422f4cb98c7e) (w 0x33261a5845e998f 0x2bfe48d89df15fd 0x2872665c04d0695 0x18f432d4a1d8b1a))) (q (q (w 0x167c2d085de99a7 0x5b40e7459f90d2 0x215c34786c88b43 0x240c2fa856a8d93) (w 0x20743dc8a090376 0x10222b5c62509be 0xbe4073486982ba 0x335626f851e81cf)) (q (w 0x25de32c897714bd 0x2c5e05382f3162d 0x2ca2025c04b0695 0x137c4324cd9897a) (w 0x153c02785a090cb 0x7a42a54cdf86c6 0x16ec33241e98a9e 0x12dc5de4ce589c6))))))) (q (q (q (q (q (q (w 0x1a243bb4bbd85f2 0xfce39483f28eef 0x6760ce83310e09 0x1a42394c4150d15) (w 0x9ca673c0ed01e6 0x12ec2944ceb8352 0x33b62068ba88977 0x2ab2677c02d0881)) (q (w 0xd9c2ae4aad81be 0x33ce02e836099e3 0x81610282090ad9 0xc6a67ac0d90215) (w 0x11d46494cf7805a 0x16862d0825699f3 0x259a67dc06b039d 0x11ac3a0496785f2))) (q (q (w 0x30be0218c2e99fb 0x339c348833108a5 0x76436a878c99ff 0xf2460946d58b3a) (w 0x1b52680c4ef089a 0x16ac32d46d58b36 0x3416577881a9a07 0x252683c67d1825)) (q (w 0x56c4164d0984fa 0x2ddc40d4d0b828e 0x20844b488849a1b 0x1a3e34786d69a1f) (w 0x13bc31e8ced0709 0xc941c246d789d2 0x3cc0768ce7060a 0x167c5ad40ed85ca)))) (q (q (q (w 0xbec1928c00860b 0xcbc0cd899696b7 0x554264880e8337 0x239a688cd090fde) (w 0x3a45778d138cfa 0x12f4688c8791a22 0x2246888c870112 0x34560d7857c9a23)) (q (w 0x2e8631d8ba104dd 0x167c13782c10269 0x12e42638c00826b 0xbd41c244c78172) (w 0x346610e86d89a2f 0x2cc268dc59711f5 0x19145994d1d9536 0x121c20183749667))) (q (q (w 0x22413c8878890f 0xa0c3344d1f9a3a 0x12f421446458c8a 0x2a6404e8685004a) (w 0x113402182791a22 0x1e7c4b5891b0eae 0x18bc59287970f2a 0x10343118d1f0d02)) (q (w 0x86a342cd09000e 0x1be40b24d1f8b8e 0x24420b2c3250652 0x12dc38f49118b3e) (w 0x87c68c4d21898a 0x239c5778878843f 0x1a1413c80891a33 0x345e68b84288d0b))))) (q (q (q (q (w 0x30ba682cd051005 0x246c214844d004a 0x2c943cb879512d6 0x1c20686230c5e) (w 0x2a663ab8a98985f 0x206a691c62318cd 0x30ba692c7fb02aa 0x344425e86831a46)) (q (w 0x1a16684868504f2 0x2d6e17a832b16b5 0x15ea2b0c5b30ac1 0x19da617c53b0b8e) (w 0x2ac2634d118592 0x349e29d8558898f 0x14e20f1c59f03c5 0x167c53d45398b3e))) (q (q (w 0x29162cf8a4494f7 0x286a154c59f0551 0x167c1534a1b8b3e 0x83e2cf820e854f) (w 0x1eaa168c59f05a1 0x167c00947ab8b3e 0x5e2cf80168027 0x19b200cc59f0031)) (q (w 0x167c5f6466d8b3e 0x2efe2cf8bbe97db 0xfb25d3c59f174d 0x167c24443ed8b3e) (w 0x243e2cf890e8913 0x30ea595c59f1655 0x167c0d24c3b8b3e 0x167e2cf8a36834b)))) (q (q (q (w 0x14a251bc68316cd 0x1e7c3ab84270736 0xe6e31186830c5e 0x27422983510a51) (w 0x1e5448d840d0d22 0x94385879f0eae 0x247451b839b070a 0x188c341862f0f2e)) (q (w 0x1a1426e84d7084e 0xd460d98d09000e 0x1f8c5b3c15d0f8d 0x34ae15e89069a53) (w 0x14c1b083ef1a52 0xe6c38583510656 0x1e7c48e8a53146e 0x94341862f0f2e))) (q (q (w 0x1c13c8623084e 0x137c26e84e11a12 0x14e0d9868509ae 0xcae25e868313cd) (w 0x14e311840d00a6 0x186c1a8ca910269 0x22446e8879047a 0x109e50d825e8737)) (q (w 0x14c05382790735 0xe6e57788e680a7 0x252c3f781510fb9 0x206c15689b68e17) (w 0x5540af880e93cf 0x321e25e8c869a53 0x34b643c8b7711cd 0x6cc34284d504f2)))))) (q (q (q (q (q (w 0x6cc5d58053190e 0x34be009875880a7 0x13cc26f8d090e15 0x14e0d9868500a6) (w 0x208210ec21d07e1 0x97c3f18d318296 0xe4699c1c102da 0xec69940398da6)) (q (w 0x66410e803908a6 0xa5415089970a52 0xe636980a7000e 0x82c10ec21d0a51) (w 0xe1438181d5007a 0x1c37c87870b82 0x3444442403d8332 0xec10e81c083ab))) (q (q (w 0x265c0cc803d08a6 0xe433085490b56 0x6745b486d3000e 0x137426b8c330d16) (w 0x246c3d0800709c2 0x1e7c3ab879513be 0x188c3178797123a 0xee0448d2c8073)) (q (w 0x135468482790072 0x2e405581b30d0a 0x10a40298a5f1096 0x18bc3cb840d12d6) (w 0x8ec59140398c46 0xe431e86d711f6 0x25ac48e842916d2 0x103431787970f2a)))) (q (q (q (w 0x1c13c86850c46 0x2ac02981b31a12 0x19f45d58d2c8073 0x9e401c8683007b) (w 0xe60d9868509aa 0x34920ccccb10545 0x16e426a82bd0cf2 0x19842d5819b16a2)) (q (w 0x14dc3c686410332 0x27404f845318e2 0x1a9437f80bf000a 0x245448e891b13be) (w 0x1e5c3ca8c33070a 0x18bc18082f905fe 0x137c26b86830656 0x188c20684e109ba))) (q (q (w 0x1a14684800704f2 0x27601c80530366 0x1a1426a82790075 0x1e3201dc09d0366) (w 0x1aa42a080bf013e 0xec31e86d711f6 0x25ac48e84290602 0x103431787970f2a)) (q (w 0x1c13c86850c46 0xe402981b31a12 0x135413c809d007a 0x3a201cc1b30d0a) (w 0x9e401c8c87007a 0xe60d9868509aa 0x1fbc01dc155101d 0x14e3448b64807b))))) (q (q (q (q (w 0x12f42648bab0079 0xe60d98d090072 0x137c4198a9f11f9 0x2eac470409d89c2) (w 0x9e401c887f013a 0x1f8201cc1b30d0a 0xe1204ec0391a12 0x2dac05482ff19fe)) (q (w 0x1034615842d0852 0x8f4349409f8c46 0x66626a8b76817f 0x25ac48d809f11ed) (w 0x9b43cb87950352 0x1a0c11e82c70c5e 0x112c57787fb178e 0x135c26e809d0c46))) (q (q (w 0x239c0a88836813f 0x29d204fc09f0332 0x34440bd82ab0bfa 0x16da0cdc23d07da) (w 0x179c1bc89eb0766 0x114a0cec22f0806 0x22f448d819d0646 0x10b4027805b0e5a)) (q (w 0x5840588a970fb2 0x188c206815b1a1a 0x1fec47380f10ff6 0x135404f84e10332) (w 0x1f6a04fc09d0a7e 0x321c05d8199828e 0x20820cec7dd0fc6 0x321c05b8a61028e)))) (q (q (q (w 0x21e20cec09f033a 0x9ec105c82102a2 0x6760ce809f0e16 0x221410ec27b0ff5) (w 0x1db44b581be8477 0x65c0ad8b510fb6 0x16e43498b2f0fe6 0xb2468886790c12)) (q (w 0x188c04e87ef0fc6 0x56c43c42ff881a 0x150605b8a6107db 0x2cbc43e819716a1) (w 0x19e430485c70b72 0x277c13d82c91a22 0xbfc2a0842d0e5a 0x27c11d819d09c2))) (q (q (w 0x27e26a8623081a 0x20c20cec03918e5 0x2cac0cb8a451812 0x209c03a89f313d6) (w 0x1e544ef822f0296 0x188c341862f19b2 0x252c04f819d0a7e 0x2ec4c4419d813e)) (q (w 0x27c0a582ff9042 0x297a0cecc87033a 0x674385454192d6 0x20da0cec09f01f6) (w 0x27c0ce85c18296 0x190601c8094833b 0x1a16123815f1a59 0x1a444bc833111bd)))))))) (q (q (q (q (q (q (q (w 0x344422983850c0a 0x4ac099810f0106 0x210c35c891b0252 0xa7c3e887370e5a) (w 0x34a40ae80bb037e 0x188c20689d302be 0x138407d800709aa 0x2e62344c4eb09e2)) (q (w 0x1a2432046939286 0x67427084d50d0a 0x57c4734685813e 0x138404f86850d13) (w 0x186c2ab409f833a 0x5443fe419d8306 0x19b22abcd0b101e 0x286a342cc850556))) (q (q (w 0x72453a86a98342 0x10c40c1861b0912 0x13540cd88f10e07 0x34ba421c09d013e) (w 0x3e24a1c019002e 0x19b42fe860503e6 0x8bc1648d1105be 0x2a7e04e87f112f3)) (q (w 0x21ea07cc17f01f1 0x8ec54f827b12f2 0x27c26a809d1086 0xcac179819c9087) (w 0x188c20684e1105e 0x57c34288dc833b 0xcac0a5819c8657 0xbfa0cec0a709aa)))) (q (q (q (w 0x34a217fc14b09c2 0xbfc4e986858176 0x27c4218641033a 0xbfe0bf8ce8833b) (w 0x1a24225814b178d 0x73a0cec843033a 0x8bc1958183020a 0xcae4e9815f11ba)) (q (w 0x20c040877b0cbd 0x13c427587d10c76 0x574688829f0256 0x13540af8d291296) (w 0x1cdc35c80fb000e 0x321c19589d10f5e 0xcae206842d09aa 0x6741958c870d11))) (q (q (w 0x27e04f88430c82 0x26220ceccfb0635 0x6140e5432b8296 0x8fc4cc867a89d7) (w 0x2dec42b44f18c12 0x1fbc05b88788d13 0x24cc67087049087 0x25e629b854e90af)) (q (w 0x29843ed80bb0fc5 0x5140a487c09313 0x1ff40a987c28293 0x12f404f41498292) (w 0x266426a8d2c9333 0x2740ab880094c3 0x24442cf4a9f8072 0x13240cd8a9e9647))))) (q (q (q (q (w 0x66e26a809f14c2 0xb4c48882a91349 0x200c4cc83ec85a7 0x66e0cd809f0992) (w 0x66c4ccc27b0fdd 0x203c0aa809f097a 0x269604f84bd0992 0x66a530c6091a21)) (q (w 0x13244d28b0904f6 0x66e4d2815f013e 0x269630d818314e9 0x206c25e815b11cd) (w 0x27e0cd809f0992 0x66e12f817b0269 0x23da54fc23d155d 0x31545f44b65910e))) (q (q (w 0x27c5b5c6230d06 0xb7c113859e96f7 0x1aa4597459f8592 0x8f4164822f05be) (w 0x2faa615c9891813 0x21e41698beb845e 0x2dec61580a702b6 0xb4e04f883b013a)) (q (w 0x2bca41dcaef07d9 0xb2468788210c12 0x2bbc3f1887901e2 0x200a169cb7b05a6) (w 0x3412579c989158e 0x2dec169883b0992 0xb4c57789d285a7 0x18fc38d42d396f6)))) (q (q (q (w 0x30ae1f083629077 0x30ce5bd899905a5 0x89c122884d0e99 0xb2459189ad1356) (w 0x2dec619803910c2 0x1fa418583ba96f7 0x13ec29583290fee 0x7ec0fc852f0a06)) (q (w 0xb7c68887490fe6 0x182412281a70352 0x2c8c1378273044e 0x9ba619c27b0592) (w 0x272639c0f1057a 0x2761698b7b1866 0x25ac13d81bf1611 0x103404e844d0e76))) (q (q (w 0x2dec169809f0c46 0xb4e1228aae813b 0x27604e815f16f5 0x2c262e382290bbd) (w 0x2ec45bdc2c103c5 0x2dac4734c3385be 0x206a642c09d013e 0x1cec4b5815b1592)) (q (w 0x321e3fd8623121a 0x221464380f11a55 0x1fec642827b0ff6 0x25ca04ec09d013e) (w 0x321204fcaaf0c1a 0x2daa04ec09d02be 0xefc1c24b6b89be 0x149c25888b919ce)))))) (q (q (q (q (q (w 0x12c617284df016a 0x66a5b5cb6b0139 0x26020cdc23d055a 0x66c3fe8813058e) (w 0xb9436b8cff047a 0x29c3ca891b081a 0x1c2c56480b50152 0x18bc3cb896b0c82)) (q (w 0x13cc5b586230cfa 0x339c36b419b813a 0x66c229831f0cfa 0x2dac206870b016a) (w 0x1e5448d879709e6 0x188c04e867d0c5e 0x13cc5b58556816b 0x27433e80b516a6))) (q (q (w 0x66e306826c816b 0x82a320c1511041 0x2742798b6b016a 0x82e11e8134816b) (w 0x2cf236bc25f02f6 0x272564c22f0a4a 0x1944f94b539a3a 0x2d4e05a8b52990b)) (q (w 0x1902643c4890399 0x1f8c33e8b2501e2 0x2dac05a8b5310f2 0x13cc4a54641813a) (w 0x2dae04e84df1297 0x131e26386911a2d 0x73a0b2c1650f19 0x33860c184310912)))) (q (q (q (w 0x2ae05c80ab098d 0x2dea05cc1a713e5 0x1a0469144c7858a 0x339e2d38a8c96f7) (w 0x274c0aa8b7b1005 0x2d4c04e8641016a 0x190617d8c4a816b 0x5925a9c2090b85)) (q (w 0x188c206863d096e 0x6a4202416585ca 0xdb41218c8696f7 0x312e0d4809f155e) (w 0xb8c5ad823902c9 0x9ec05a416585f2 0x1e5c4b581bf0332 0x188c04e867d0c5e))) (q (q (w 0x1d2211cc40d016a 0x2dac11c4b5b84f6 0x8e40ad87fc8473 0x10344b581bf09e6) (w 0x19f4311862f0f2e 0x137c4cc80b5013a 0x8e604e80b516d6 0x2b405e868b1a41)) (q (w 0x28025b5c42f0852 0x59438383350ad2 0x33b415a84b71a42 0x341c1e48b6b0c7a) (w 0x246c22680431256 0x188c33e877912d6 0x2f436d4165881a 0x10b44648645015a))))) (q (q (q (q (w 0x10c104816513ea 0x246c495844d1a0e 0x1e5c3ca896b123a 0x2cc43178779164a) (w 0x188c206867d0c7a 0x27611c80b5013a 0x65c0d487350fe5 0x2c340ca81c8816b)) (q (w 0x8e64e5809e82cb 0x175a19ac6c50e3d 0xe741ad456987ee 0x152c180868e873b) (w 0x269438e88eb0136 0x196c40a82951212 0x7642ce85970992 0x76643f889f0b36))) (q (q (w 0x67c2b68a9f11e5 0x16640eb86d50d8e 0x277c43f88670b36 0x23ac44388f2833f) (w 0x114c5b983230662 0x1b0400080f302f2 0x219c0e986d5033e 0x76407440019236)) (q (w 0x1fd400080050152 0x238441989ad029a 0x199c26f84f3056a 0x24742fd892b0cca) (w 0x18bc3cb8795122a 0x16642ce8623081a 0x27401c88670b36 0x15b447940018cfa)))) (q (q (q (w 0x166c2cc81970352 0x2a6577887e800b 0x604e800111fa 0x17ec002823504e1) (w 0x166c206859d0f2e 0x219c317879513be 0x16311809d0072 0x2c2a01cc27b0fe9)) (q (w 0x3a60df84c9053e 0x165c470815b102a 0x274000840d0b3a 0x15f2000c0050d06) (w 0x2c43fc40058012 0x2c0c2be40099032 0x12c4226409d800a 0x103451a8757121a))) (q (q (w 0x32cc43e414d8c4e 0x21f4191897282f3 0x343a0cfcc77089e 0x1d3c48d819f01e2) (w 0x67e2ff860317d2 0x4d4524817b084d 0xd420e9c0a7047a 0x76630b81d7847a)) (q (w 0xc0626f84f31a15 0x8241a8c1eb00a5 0x197432c82830963 0x18f425e890b1826) (w 0x5343d787bb0d1f 0x5543f1815b10f2 0x536313811f0602 0x2c12360c4df13a5))))))) (q (q (q (q (q (q (w 0x31bc3dd8c0b0eae 0x184c137887b056a 0x1b1625f886f0c06 0xc944b5883b0155) (w 0x25343a881210086 0x18f42918a1f12e2 0x103431384bf10de 0x21e43628cb710e6)) (q (w 0x200c4c486c102be 0x2ae0e98883029a 0x185c13189831435 0x486053823d15fa) (w 0x2084270819f0c65 0xfb40aa81470fc6 0x67e58a8884829b 0x405581211106))) (q (q (w 0x4864cd89bc8157 0x74e13682b50edd 0x4821f6c17b098d 0xab448486d70196) (w 0x229a090c23d0002 0x241c52482a907da 0x131c4e641218242 0x1dba154c2ab1436)) (q (w 0xb1c39688351256 0x10344838acf056a 0x440c8aef1202 0x4d40bd88a687db) (w 0x8f409083ed0552 0x12f415941218156 0x1b0663681cc87db 0xf6c0f182291896)))) (q (q (q (w 0x158c4b986370432 0x9c4121860d04e6 0x24ac3d7868e8d8b 0x12f4216872d13a2) (w 0x56c313830110f2 0x536206811f029a 0xc0616f8a7d0bbd 0x197414a868f845e)) (q (w 0x2a0c49587af0b4e 0x2b3c31e872d13a2 0x67c20686270992 0x484441814d1006) (w 0xde2055c0010156 0x172c2bd4121869a 0x172e1178b74829b 0x1e8a363c0611379))) (q (q (w 0x1a4c52f46d58a16 0x16e45364693881a 0x1b5e1948b1b06b6 0x157c2ad80331631) (w 0x1400781948ef3 0x17fc0e581cd03da 0x229e5878428913f 0x272e41082cd0ced)) (q (w 0xb424e6c4e11299 0x57c47242d185ae 0x4500c7f905af 0x13245724a6d947a) (w 0xf42541c00114fb 0x244a380f109e6 0x251e47280fb02b6 0x251c57ecc091201))))) (q (q (q (q (w 0x28f400088e51506 0x19fc57e494794da 0x2ac4a38a3d0002 0x1b5c2d388a6928f) (w 0x1cb44ef82f90a6e 0x103452f87331526 0x16c4184855c914f 0x144e28986d494db)) (q (w 0x229c43e81a90139 0x184c401887b0992 0x18cc0ad85ff0c06 0x220c24288730896) (w 0x189c33f88790002 0xabc2e78a44813b 0x13844e546d5854e 0x2740cf49cb89aa))) (q (q (w 0x44a388830156 0x1cec4b58916813b 0xbe42068b990e72 0x122436040ab8a6e) (w 0x27c121856307b6 0xd320cfc1a9155e 0x1b061bd837f07a6 0x1b162d281a90d89)) (q (w 0x1ce60c283110ab9 0x287a002c1a90009 0x2c0c17649178bd2 0x2a0e2068ae6928f) (w 0x1532573c1a9166d 0x1ddc2d7425384a6 0x1a4c328854a8eef 0x245429b82f90156)))) (q (q (q (w 0x2ae2068b990e76 0x31b2282c5050015 0x57c3fc43db87b6 0x55440c454b8002) (w 0x28e41f7897e95fb 0x5540ae88190fae 0x12f40a5883509c2 0x1fe4206854b11ca)) (q (w 0x1ffc57e454b8002 0x1fe40a5883512ff 0xb7c0f98b22960b 0x2c14480822f0592) (w 0x22ec03a81cf1402 0x43fc822f0a96 0x16c54b454b813a 0x58440c87d70992))) (q (q (w 0x54441a80f102b6 0x280605b8001081a 0x196428f85b918fd 0x19fc31e84df103a) (w 0x26a40768360960b 0x20c03f84990206 0x4a402d83ef172a 0x20643eb829f0256)) (q (w 0x1ae43598147029e 0x1d443998a930e6e 0x103405b842d12d6 0x27450088e5097a) (w 0xd5c29040ed8002 0x3c42708455152e 0x246c3a880ed106a 0x12f4216872d12d6)))))) (q (q (q (q (q (w 0x42068a0111ca 0x2b92076c09d016e 0x1034480863d01d2 0x135468843578b4e) (w 0x132407482b30c76 0x20d4078815b1032 0xd5c2e38ab702a2 0x103459e89ed0b4e)) (q (w 0x179a1abc22f016e 0x7ec289849987fa 0x7840468b230286 0x4a44d7810d05be) (w 0x51c0a78819053e 0x1cdc35c8247059a 0x1ebc5828901074e 0x24ac4b5875113a2))) (q (q (w 0x103405b842d0e5a 0x8bc1ab88e5097a 0xc8c0278bac811b 0x138422a8a970a42) (w 0x1d44046883501e2 0x10b4396896b1236 0xd5c4728491097a 0x112c21280ed1176)) (q (w 0x2dc07d8001081a 0x1f12046c09d0a96 0x3b629b86d70b4e 0x6a400289bb113d) (w 0xd5e53786330bfe 0x135c34482f70669 0x16cc2f3433589ba 0x237c1c887f28923)))) (q (q (q (w 0x152e26488a68a27 0x1b5e1c8815b0fb6 0x1b5c3f7854b1a51 0x1b5e49e86388a97) (w 0xd3c2a583570a25 0x91c000844b0dae 0x18e41a7893c8a97 0x152c314851306ae)) (q (w 0x27412380010896 0x26ac47b4513811a 0x8bc3198b050c06 0x2a2a2a5c44b06ae) (w 0x1f1666f86d78b4e 0x1d444e887af0a95 0x297c396892b12d6 0x103412384bd069e))) (q (q (w 0x152e289808d013a 0xca405583351505 0x2740d986290a6e 0x1ccc4e7872d13be) (w 0x152c25e840d14be 0x2ffa055c513000e 0x55440443358cfe 0x26ac45e454b8ffe)) (q (w 0x180c413854b113f 0x152e3c886330296 0x1794522837313e1 0x26a658a87fa914f) (w 0x8bc45385b9066a 0x152c3f486390a7e 0x234055809d0a26 0x3a42a187c48157))))) (q (q (q (q (w 0x1cdc34d84c9053e 0x10bc39989cf1526 0x56c409433585f2 0x18f419a851386ae) (w 0x8bc05b840d048e 0x10942258639091e 0x24322a1c0fb069e 0x31cc68885e909aa)) (q (w 0xd5c28988f7066a 0x10bc396891b048e 0x8bc05b840d05f2 0x123c31986030bfa) (w 0xd3c212844b0c72 0x3b219ac54301f6 0x1cb44ef83350c52 0xbe421787331526))) (q (q (w 0x2ac04680b7081a 0xfe42eb40ed813a 0x177c2f38927066b 0x18f407485a70a27) (w 0x135463b45438cc6 0x150c45e8c731a22 0x18cc45a85fd0c06 0x6fc396891b06ae)) (q (w 0x112c458815b1012 0x152e1178247081a 0x6a44b9836d0399 0x18cc500c5ff0f8b) (w 0x40a545c22f0c72 0x65c0788b51181e 0x73c0e48d0b009e 0x16dc07481f7101e)))) (q (q (q (w 0xe1c1fb85e70b4e 0x1034331863d0bae 0x16e411780b70a7e 0x239a54bc8df0c52) (w 0x180c4938a971356 0x18e44538a8b0c66 0x152c242853f045e 0x3b404e80ab011a)) (q (w 0x179c5fe81c881db 0x15b41c383f7032e 0x26ac47b85d70a6e 0x249c2dc822f0a7e) (w 0xa5402785a08a97 0x23dc639859f0206 0x1f142a585ed0c52 0x277c39b869b0d66))) (q (q (w 0x103405b842d0e5a 0x180c29f822f114e 0x18e4319848f0bfe 0x112c212822f160a) (w 0x24ac28c80fb011a 0x1ebc4b587510e5a 0x3b425e842d13a2 0x27420680ab016e)) (q (w 0x23741c887f08157 0x55440840ed94de 0x1cec4b581bf0a97 0x20bc47484e11206) (w 0x1e440a588b306ae 0x10342258a6f0fe2 0x23404e80ed048e 0x180c2a140ed8156))))))))) (q (q (q (q (q (q (q (q (w 0x56c408822f0c66 0x91c206844b06ae 0x234537834f11ba 0x22ca2a1c09d0156) (w 0x168653788dd090a 0x150e055808d0a86 0x113463984d514c1 0xd1447483291732)) (q (w 0x6fc396891b06ae 0x2374478815b1022 0xd3c123840d0896 0x2742a185a114de) (w 0xd1607680ab011a 0x1cb4495822f1609 0x27443d7896b0ea2 0x103405b84bd085a))) (q (q (w 0x184c4d588f08a87 0xd142a186330c06 0x23404e80ab01da 0xcc41978c00811b) (w 0x7e00f835e8157 0x73a076c3830911 0x2ec40d434580e6 0x150e1f78b448707)) (q (w 0x19022d0c2770129 0x6cc2d042e385c6 0x1f1626385388c83 0x157a453c07513d5) (w 0x278a188c311031a 0x164446e492785a6 0x9e404a49e390c2 0x73403a819e94c3)))) (q (q (q (w 0x2d844784a8b8352 0x2c162c887f0952f 0x2c2e43d859110a9 0x1d4587c1a913e5) (w 0x4ac04188ec9633 0x2c965d588e491db 0x20d25b0c5890001 0x9b25b5cbb301e2)) (q (w 0x12a41494b73898e 0x5960d0816496eb 0x2c9a4f4c17f13d1 0x1a7a5d6c5c70b92) (w 0x2ebc0f1469f8b92 0x476254811c9767 0x3292001c3a30005 0x187c6834bfd88d6))) (q (q (w 0xc4630d831097ff 0x2c6a448c4131121 0x164c4514b1b8c52 0x30263128ce49147) (w 0x31c257fc62915fd 0xb940554c0b85ca 0x223e33f888e8157 0x2c821e5c6290795)) (q (w 0x1a0c66c4b218c46 0x2e863048ba0981f 0x33fa0dbc585036d 0x161458d4c4b8c52) (w 0x287617c8a1c9637 0x2732636c66318e5 0xbe421749cd81e2 0x31ce34a876c98e3))))) (q (q (q (q (w 0x23ba63fc0890fdd 0xc12643c8f50b0a 0x21ca548c23d1522 0x67a652c8090176) (w 0x32de47a834f0896 0x20ba66cc78510b5 0x1fca66fc81f0b22 0x1f82672c7e10b16)) (q (w 0x163c4314b05960a 0x23da3c2c78519b2 0x9ba431c86d0b16 0xd041764cd98c1a) (w 0x23c42c188f699d3 0x21ec2c1887c99db 0x261e4c388de99f7 0x16e413a82b50cd5))) (q (q (w 0xc8c2be857f0c1a 0x137c48d892b1452 0x27a64f48b229453 0x1132531ca630bcd) (w 0x160c3f945678ace 0x160c45a4cff8fe2 0x16244744d058b1e 0x2152459cd051166)) (q (w 0xc42204d0580be 0x32d2683c31913fe 0x14ec4f24cb58792 0x2c340fb81949a17) (w 0x6144ff4d0d8392 0x16e459b4d0f8a76 0x17c44898665056a 0x28a649584df1452)))) (q (q (q (w 0x25ce17882ed12e5 0x16e415a819b0b01 0x113c42389130646 0x160648d892b08a2) (w 0xbaa59bc0cd0eb1 0xc6418980170032 0xe1c1c585149a2f 0x348e20984509a43)) (q (w 0x6e42264d2b89d2 0x1d320dcc9130cd6 0x1b1a696c0c901b2 0x8bc54546c780d6) (w 0x34be1238c169517 0xfbc45a4b7b96f6 0x5ec13047d58faa 0x1f5c02d88ba9a67))) (q (q (w 0x34de53088849a6b 0x5ce0b982fd0a9d 0x178a64fc2cd193d 0x9ec3f54d3987fe) (w 0x34f662b86a29a77 0xb7c29182b51461 0xb94173844c9463 0xc34240843e85cb)) (q (w 0x34fe2408c9885cf 0x19926a0cb8711f9 0x244c4814b5396a6 0x350e15c866a9227) (w 0x2d6448d892b1225 0x1204649491395fe 0x166458d88f296b3 0x1b941038c1c9927)))))) (q (q (q (q (q (w 0x30766498b1b1446 0x2d96191832916c9 0xdea6a2c30d06f1 0x1d41d4830d19d2) (w 0x22f2674cd0f0902 0x21ca6a3c8f70b12 0x1fa26a4c87d0b12 0xdd26a5c7f30b12)) (q (w 0x1fea6a6c37f008e 0x38c3a44d4f932a 0xfdc1fe80129aa3 0x2f0602b8bc09aa7) (w 0x3ce0798331089d 0x1b22198c4151681 0x2b32364c329147e 0x1843a64acd8352))) (q (q (w 0x246c4ef86c89683 0x96616482588d93 0x35560548c9114c1 0x23ca6abc2a705bd) (w 0x23f26aac8fd1aaa 0x355447c88f31966 0x5060a089aa9aab 0x21fa67ac06d19e9)) (q (w 0x23f45778d5984f6 0x3fc4e18b829ab7 0x12f453788eb05f2 0x23aa4e1c0b70b2e) (w 0x22dc2c286330c26 0x22da6aec14108e6 0x231c0a084731386 0x270e47e8d5d0c62)))) (q (q (q (w 0x11bc27f85330c69 0x23844e180a89abb 0x23546ad88f91aba 0x1c72054cd5511fa) (w 0x270e00b80130032 0x356e20c846508b5 0x3162054c0a90fe9 0x1dac51b4c5988e2)) (q (w 0xc8c0cb84bd0ae6 0x33f423089e1118e 0x1dae310859b0b32 0x28ac4f0c1551029) (w 0x1354164890710fe 0x23842ce86830ed6 0x50447c4d5d98b2 0x1b3c51b41419aba))) (q (q (w 0x12f431086830c5e 0x22dc46388f90b12 0x50423a846b08ee 0x35540548c5911c2) (w 0x22da054c8d511fa 0x13542c4876b08ea 0x24ac4ed8b870c5e 0x19f430f87a70f5a)) (q (w 0x346c26189e08283 0x29820a0c1410d9f 0x241c139887f0352 0x1e9c4958667056a) (w 0x1b3c30f85990b3a 0x50633e814111e6 0x5060a0815f11c1 0x23e2367cc5308b9))))) (q (q (q (q (w 0x23820a0cc9d0282 0x23e23b5c67f0da2 0x2e8a3b5c76b0cfa 0x172410d49e185f2) (w 0x18bc2c188f28437 0x1eb445b89db067a 0x132422d88fb1652 0x2a3c40a88c70c02)) (q (w 0x23ac38e8909107e 0x8f415489a51336 0x17dc13d8bab10fe 0x1b4447c861f0b2e) (w 0x18bc5be89e08e3b 0xaa44d288eb0b1e 0x22dc13d8bab10fe 0x1c74232846d118e))) (q (q (w 0x1fd436888f90c3e 0x235405481410ed6 0x20fe0e182de8e3b 0x2b842d1c5a305d5) (w 0x23cc19e83fd06ea 0x18bc2c78583116e 0x2eac4d2899b11d6 0x196c14a8d59047a)) (q (w 0x1edc3dc891d13b6 0x18e447c861f17fe 0x1fd42cc859d0b2e 0x13e429689c30ed6) (w 0x50438e84d509fa 0x23ca38ec8d50152 0x276c3178583155e 0x139c4758b870f72)))) (q (q (q (w 0x2be41548833134a 0x8f430f827d10ce 0x219c51e88f890cf 0x270e25f88c690cf) (w 0x23543b588670fe9 0xe443f486791c2 0x23540a0871d10ce 0x168443f40398152)) (q (w 0x11a44e18c10946f 0x118c22f862509aa 0x20540d4860f11e6 0x16740a3840515e2) (w 0x1aac463459d8b32 0x20cc27388158c62 0x23e42cb8a370b3a 0xda42b988f28b3b))) (q (q (w 0x277c1638273032e 0x165c25e8a85150e 0x2dc191859b0b32 0x139c4198bd1118e) (w 0x20521b4c87f09aa 0x23e42ce83690b2e 0x15ce239863886d3 0x2384433803906d1)) (q (w 0x5043fa876b0e3a 0x1a2a01cc8d50152 0x24c38f81030166 0xcc429383c5007e) (w 0x28243ab813b08aa 0x1eec3e686b30d7a 0x256c0ac87bd0f72 0x18f4492880b0cd2))))))) (q (q (q (q (q (q (w 0x3c43ff86270cfe 0xb244148bc7119a 0x231c1378af1056a 0x355a049c8bf1116) (w 0x230a054c1a1045e 0x21d430186130126 0x18cc23989391182 0x18ac31c8485147a)) (q (w 0x175c5fc4141869e 0xda60ee838707fa 0x306c1e085f50899 0x16761c888d88b37) (w 0xe1407580ef0d21 0x1dae5868baa8e3b 0x20563f6827b11b1 0x22b227dc4fb1a21))) (q (q (w 0x732433c7cd00b6 0x2e0a479cb0d00f2 0x205443b49c385f2 0x2a1630f88da946f) (w 0x217c46c859111a1 0xf4c00b834a950f 0x2e1e1ff894296fb 0x118422f84a50a2d)) (q (w 0x2e8e186855c894b 0x17462e883430af1 0x30ba5fcc62f1271 0x10fa617cd1f009a) (w 0x346e68b8c59899e 0x3556301860f1951 0x2926abc4b30709 0x116a6acc421048a)))) (q (q (q (w 0x6a6aec2ed05de 0x12f426187270d4e 0x24443b046a7895e 0x357e08381d68ec3) (w 0x23326b0c6171292 0x17b46234d639966 0x26ee67189ba9acb 0x6b429c821917a9)) (q (w 0xad4422421983ba 0x180c0aa826f1016 0x189c6b088750c66 0x3ec31c8bc309be) (w 0x14e61c888c11ac6 0x15d2671c24317d9 0x1f3457f805d07de 0xb24139815d032e))) (q (q (w 0x55440587ff119a 0x16341948d6110ea 0x20a42708539118a 0x213439345398296) (w 0x9bc61d82450452 0x2c34393484d935a 0x90c1358489176e 0x1ffc466426b848a)) (q (w 0x2bc4164880b1052 0x2174426826b02aa 0x9ae6b088750a72 0x230413581411159) (w 0x2f0c31c41418722 0x71a0a0c0fb0282 0x219c57b426b82fa 0x288c05781610eea))))) (q (q (q (q (w 0x2cbc0ad81971016 0x1fac461834f15ea 0x28f443a45398282 0x141441445398a72) (w 0x5043f5853901e2 0x14e651e83568a0b 0x14162828cb31189 0x112c1a7848f0c71)) (q (w 0x18d2282c5050282 0x112c1a78519091e 0x24c43a484d8282 0x230c42686030c2e) (w 0x24e0a087eb0896 0x13a620984e91205 0x213604980891181 0x16e41178d0d0bbd))) (q (q (w 0x112c29c4af5832e 0x28940a888288a73 0x1dce4608773146a 0x1dcc5118af51635) (w 0x217451e8539118a 0x14144668093109a 0x230c1a781410fd6 0x2d7403589728127)) (q (w 0x141616981a90396 0x2eda29cc06b1681 0x1b043b9c9ad05b6 0x213603a830d19d2) (w 0x8f41548d33098d 0x141c4a14af5920e 0x331c2d14af78a1a 0xcf42a8847506ea)))) (q (q (q (w 0x157c0c7868c8b47 0x345c18e418f8c26 0xe761d1839c8d1b 0x117a27bc74b09ed) (w 0x11ac20c8cfd18c2 0x306c193835a8e97 0x2d761e389969683 0x118a5dbc34b1ab5)) (q (w 0x19e430385cd0696 0x1e642164c1b8cee 0x318627f8b348f33 0x2ede1c784f9176d) (w 0x33a617782ed08c5 0x29d261cc4691871 0x8f4154826d107e 0x3586232843e907f))) (q (q (w 0x1d626b1c61d087d 0x9f413d87210e06 0x35a611e86109acf 0x114a6b5c4f908b9) (w 0x1112229c5e90be2 0x11ac22e45e981b2 0x2a7c4694d6d8c16 0x35c3a24d6f8c42)) (q (w 0x36c5504d71818e 0x35ce0e282709543 0x262a6bac4c91651 0x1a6412b85f30bf2) (w 0x22f45b288588d33 0x17c44b88a6116b2 0x1a0c5e38c3d1456 0x130c315872f0896)))))) (q (q (q (q (q (w 0x1644317498b8296 0x24544b384288b23 0x18a4364496792d6 0x14a2364c05700a2) (w 0x86a5acc3e90982 0x7dc0e8421b8686 0x24020e8c1dd03da 0x1fea0f6c8cd1432)) (q (w 0xc341084b658b42 0x14246674d779932 0x35ee6a9837e9af3 0x35412b829f1035) (w 0x7440ca4d7d814e 0x13741f18aaa9aff 0x30e620c8c389557 0x360609a824303c5))) (q (q (w 0x165429d8c2710d9 0x2c9a6c1c8bd1a8e 0x13f427c8d1718b2 0x1caa593c6190832) (w 0x16546c1886d030a 0xa3413a4c59917a 0x91455881a903c6 0x2eec3954d83975e)) (q (w 0x233423384190752 0x22140c1886c9b0b 0x361e3fd827b04fa 0x7b455980311b0a) (w 0x361c0f64d85919a 0x362e61e88e69b13 0x11ac67e84d5164e 0x265406a8c591036)))) (q (q (q (w 0x7b44668d890192 0x2c9c67e49959b0a 0x2d0a593c8cd08d6 0x1d4c6a38a0d1832) (w 0x71434185291582 0x2f9a560c04f117a 0x2d143988a9309aa 0x2b04436807b0b2a)) (q (w 0x42c45e87d907de 0x110c25782f302ba 0x10642358445006a 0x23346c289950c32) (w 0x265659388e703da 0x117c24f83d91a2d 0x361a211c4190846 0x4a4cac1ed132a))) (q (q (w 0x1fea560c4d1099a 0x21b40c9827d0d46 0x1a8e46681ed132a 0x34dc13e89b30ff5) (w 0x7b443686a3006a 0x1e2c48746a3919a 0x2f9e20c8d6a964f 0x29408c81570439)) (q (w 0x42c3fd41578e56 0x77c0ab804704f6 0x117444281950a02 0xd4301861d08be) (w 0x2f4a0abcbe70832 0x2f9c0ab8ca9164e 0x117a0abc0350832 0x294395421d866e))))) (q (q (q (q (w 0x2c9e24f845c8a03 0x117419f84a90a01 0x2c9c221860308be 0x1064183821d121e) (w 0x30f440d421d806a 0x135428b81f3027a 0xed422e8885032a 0x187421d83870716)) (q (w 0x87442c8bd3063a 0xd420c815711ce 0x4fe09f8098827b 0x1fec13d81d71109) (w 0x4f609e846b086e 0x1cac5cf80c90475 0xd420c845f068e 0x35f20abc13d0872))) (q (q (w 0x324395899b046a 0xd40b687fb1a9e 0x7b44ca86a3027a 0x2bd44424035919a) (w 0x1da434d803504f6 0x23dc67685370a9e 0xbcc478816d02ae 0x2654351813d087a)) (q (w 0x33b201ac8cd03da 0x301209ec859172e 0x57c6c541578c3a 0x221426a81551036) (w 0x2bd210ec9b319fa 0x9ec442823b8c3a 0xd409e821d0ff6 0x7b446689950d46)))) (q (q (q (w 0x26840d3872a806b 0x8f430e82a904da 0x8765e38852827b 0x5ec0c084c70279) (w 0x9f413d886d110a 0x1f1209ec1ed119a 0x10de4318a970312 0x29020abc41d02ad)) (q (w 0x311c3ad44398986 0x28ac29180a70be6 0x206c14f84c31316 0x5b4270868302aa) (w 0x17041ca888511ce 0x236c0f688cd02be 0x10ee09e87fb006a 0x279c14a84c30439))) (q (q (w 0x221430e89b7086e 0x7b4466843b14c2 0x1a0c21c4035806a 0x298457c8884843b) (w 0x7b4473843b006a 0x7b413c8d4e806b 0xd421d886d027a 0x333a01ac43b1756)) (q (w 0x8bc0e4413d89f2 0x10de18785e883db 0xbb221cc4cd0885 0x1262018c0310142) (w 0x119c63a443b8b6a 0xe1c1c784d2887b 0x19fc26f8bdc8933 0x2e9c19b80128a03)))))))) (q (q (q (q (q (q (q (w 0xf541d689428b83 0x281443945e9893e 0x3c07245f390ea 0x1da627388208d47) (w 0x16342b78a810d2d 0xfe45c346978a6e 0x262e0448878921f 0x121404e858510e5)) (q (w 0x21ec30a887510fe 0x21dc43e8bab0c26 0x48a4cac6330da2 0x196c32c82951792) (w 0x1ef43db86bd123a 0x2cf42d385b917fe 0x1e0c439822f13da 0x200c41084f301e2))) (q (q (w 0x57c0ad81510fc6 0x19f431e887d1756 0x2652091c9951106 0x2eac31c846f06ae) (w 0x1d445314357869e 0x10a44bb896b0b4e 0x25de17c867f0c7a 0x1f8c0a78a77157d)) (q (w 0x21dc27384771042 0x25dc2f5840d1822 0x313443a82f90b72 0x29bc2ff861510f6) (w 0x8bc33f863d0c66 0x270a4cac4c30c72 0xf844e785e70b4e 0x1f8c63d86e10e66)))) (q (q (q (w 0xbe404e887708ee 0x185443d88750b0a 0x130c31c887f0c26 0x265443e863313cf) (w 0x8bc1ab88790cfe 0x1b84517888e932b 0x2a0c43b84770fc6 0x18e433f86250b0a)) (q (w 0x28be25e82f909ce 0x16e44bb85eb111d 0x12f4517887d189a 0x184c30a887b10ea) (w 0x208427386330bfe 0x8bc4ca8803028e 0x28b24bbc35710f2 0x25dc4414995845a))) (q (q (w 0x1f1c1f786e092ef 0x8bc4f3880302b2 0x1bac1ab8879097a 0x21dc23b87e3069e) (w 0x18cc30a8875013a 0x32cc43e858510fe 0x1b8631c8a6f10f6 0x27442b685eb14bd)) (q (w 0x28cc0cb87670eda 0x16e42d38d0d1386 0x14dc2c285e50bce 0x404507836293cf) (w 0xf845fb896b01fe 0x21dc23b87e313ce 0x161425e809d0dd6 0x32cc30a887d10ea))))) (q (q (q (q (w 0x21fc11786390c66 0x21ec1ab8879069e 0x1b545c249e794de 0x2af4401822f141f) (w 0x29bc25e887b12d6 0x273c0b68a70945b 0x40407f873313b2 0x28b43898363009e)) (q (w 0x12f443d85370b0a 0x29bc375835710f2 0x14cc6184a2d869e 0x21dc51687e308ee) (w 0x279c26a887f013a 0x5e4537887b0b0a 0x1b820bcca1910ea 0x22144f381790a3a))) (q (q (w 0x220c1ab887912ee 0x139c576866a82f3 0x19fc15a82c71042 0x185443a826f097a) (w 0x22141ab88790c06 0x147631985b9162a 0x169c3e382330bc5 0x2ed435583e107de)) (q (w 0x21d425e867f09ce 0x118c26a8a1e8a67 0x1a5c16f8323052a 0x183c121819717da) (w 0x20841638af104e6 0x5a43f1805f0a66 0x19fc31e887b0dd6 0x21e425e834f0a3a)))) (q (q (q (w 0x1894318887506ae 0x21f42c68b15110a 0x31320b4ca6f10aa 0x5a4299c6330bfe) (w 0x5a628e835710f2 0x1a72335c4bd1505 0x1914378469795fe 0x5cc32e85ab147e)) (q (w 0x2474539891b1256 0x148c3a8874f122a 0x21fc4378697036a 0x189c26f867f0c7a) (w 0x284a0b9c5370b1a 0x130c401815914ee 0x2ad43f1805f02e6 0x29bc43d866b10ea))) (q (q (w 0x2c5444284df0cfe 0xd3c0b488770f6a 0x1474299887d0b1a 0x5e442a835710f2) (w 0x1e4443941699106 0x5e6502887482e7 0x6d644181690be5 0x6d425e840d1299)) (q (w 0x121443c86270cfe 0x6d6441816910e6 0xd5e25e840d12d9 0x19fc0da80fd02f2) (w 0x121443c81730fc6 0x5ce441816910e6 0x5cc0bcc57310ed 0x5ce441816910e6)))))) (q (q (q (q (q (w 0x21e40b984df02f1 0x220c0b48873090a 0x2fb45ba851482e7 0x19dc16f85cd028e) (w 0x1b520bcc2c90cea 0x2a940bc82a7044a 0x21dc4e5862918da 0x21f423985fd0c06)) (q (w 0x32cc31c87e30c66 0x5cc442879114de 0x5a4439848510f2 0x10ec52841699106) (w 0xe9c2f289430b9e 0x5ce324864717da 0x25b20bccce305bd 0x26240dac9230be2))) (q (q (w 0x1b3a112c8030986 0x13542738821058e 0x147614a85008a2b 0x1932299c5b91825) (w 0xa3e14786110956 0x3112255c68317d1 0x346c4a145f387fa 0x129c308464d8c32)) (q (w 0x1112253c0a108ba 0x106425384430846 0x349a211c53b0c32 0x19ae68b84a78b62) (w 0x1d64211821b1286 0x14ec42a8c271a1e 0x18644398d490b2a 0xcf42f483748d2f)))) (q (q (q (w 0x17a4230469d96e2 0x176c0e746cf86ea 0x17dc1c981850e72 0x1e4c1fe836b1286) (w 0xc341cb86cf067e 0x1bc2fb875886d7 0x1b3c19f836b06fe 0x9c21b5c30d072e)) (q (w 0xdfc53681c50062 0xdac24f85e91286 0x1e4c42a86cf067e 0xe5c34e887d0b16) (w 0xdae34b830d1566 0xdac44c897519f5 0x3e46c1436b8832 0x18646138d0f0eb2))) (q (q (w 0x14ec439859510aa 0xdac23388991a92 0xe5e008842286d7 0x1172211cbf50eb1) (w 0x8743e345e995ee 0x1a762018d488d2f 0x11f443b800110e9 0x30bc1a446cf88e2)) (q (w 0x16cc69346e19a3e 0x1ce64fd87988de3 0x1426284850f1285 0x1a1a287c4e70a4d) (w 0x3142343c8031312 0xe1c66e479380da 0x25de2d385e68f33 0xd6a4e5cb530cd1))))) (q (q (q (q (w 0x138c1f186650792 0x297c2f5862e93cf 0x1d443a9896b13b6 0x147a4fdc58f0a46) (w 0x2ffa516c4e307c6 0x247449586590962 0x27d43cb87950506 0x187c31e862f1662)) (q (w 0x16e415a8ae68963 0x1d3c4958bff1216 0x32344424a2f8c3e 0x200a520c61f1467) (w 0x188c10e4a6382aa 0x29040b44a7390ee 0x35245a188989483 0x5a44f98065008e))) (q (q (w 0x18ac642849294ef 0x2a0628c877302d2 0x53c41084e71465 0x221415a8b309467) (w 0x2a960b48c8d04e6 0x21d2519ca771466 0x30dc5f4887308ce 0x294c5f983609567)) (q (w 0x119c43983ef00b6 0x1a0c317879f0832 0x3214559849509aa 0x1f1c317879f0eae) (w 0x5a431586831466 0x29dc28c87730fc6 0x20823b9ca811482 0x200a519c4e7135e)))) (q (q (q (w 0x148c0ac8a778986 0x1a045198c370f8e 0x28ce31580fb182e 0x2a06060854f10f5) (w 0x40c06680030046 0x2ac00e80550eb2 0x69c0d4887d01e6 0x113c43f809d10ea)) (q (w 0x2a02001c873095e 0x40c06680c3004a 0x13c032816d0eb2 0xc4f981c9161a) (w 0x12bc439871f0d4a 0x148c45c8c37077e 0x246c3ab844f0a4e 0x17d420a86b3122a))) (q (q (w 0x1e543cf88750816 0x27459087a10f2e 0x8bc43f886f0c5e 0x21e408f81690c46) (w 0x179a001c0f102b6 0x33406080239a1a 0x21cc0328759083a 0x148c61b83e1095e)) (q (w 0x7340ad88790a4e 0x3512012c22f161a 0x13aa060c0650676 0x335c3ac40c380de) (w 0x9443a40c38186 0x22142738a2f0956 0x51c4108cfb04b2 0x30a012c15b10f2))))))) (q (q (q (q (w 0x2732012c025190a 0x4d2061c4bd081a 0x5fc3ac80f3848a 0x179a20ac1a7030a) (w 0x4d417f85b306de 0x73c0378759048a 0x6a467d822f082a 0x23ca012c025034e)) (q (w 0x6a4117819f1982 0x18b40128d491132 0xdbe3158c170122 0x3c4341895b0005) (w 0xe43b862309c2 0x16ec48187290e3d 0x12a42e0441589be 0xc1c22f870d014a))) (q (q (w 0x119c22186030882 0x119c5b640a58832 0x3641fa44ab90e6 0x13ae06c8cee87eb) (w 0x2f4c62185a51755 0x133c27587590192 0x13f427c864d1286 0x1a96235841919fa)) (q (w 0x1a9635280611755 0xf5c3ac824515a1 0x21cc255807500da 0x145a394c46b0832) (w 0x2b841a1849f1356 0x11ac3a58cfd048a 0x1ca41a78519025e 0x23ce61b8b668a2f)))) (q (q (w 0x1a0c1af8a930eaa 0x117c22e832309aa 0x32428b844105e6 0x13c23584190eb2) (w 0x31d228bc72906d6 0x2a0623589cd808e 0xc8c26a86831425 0x1f1c1f7845f08ba)) (q (w 0x1ca4540851700ce 0xdac027846b0832 0x2b8426785c080cf 0x1d6406480a517ce) (w 0x21e4352806300da 0x33c46b00ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,291311617142344458095100313661471048540177),(2,8523413693230765908102),(3,548888),(4,9150287705672744869909),(5,17114579103),(6,1769950938648330244),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(15,99135754459968184181366789),(17,8412652145301907644582),(18,4077210039831037224996868427513873),(24,896314743211597958),(26,139649050722388),(28,876630),(29,123155570753564),(30,123151744991256),(36,113260906135695),(37,1035941177416278159),(41,32038784983802034472189980),(51,532378598834124989813269889055),(66,14315015698960621871108),(68,1843241),(70,761166618121920597),(73,9187505485976468881481),(74,1376296),(78,6235476935654773530676),(79,15503769769),(84,104464947404957),(85,262474421489161483201370275844),(90,886416151406108129200591118360),(92,11342512263),(95,140203236171945),(96,69218862422775455957721223),(97,38689980096166527360032793),(98,986386185466314899),(104,108205022599515166208704582),(115,2393581855287655530707271991631892),(116,4501491989479634149405),(118,11879653542),(121,1409171),(123,12544240880419002884121),(124,1099004218327802025),(127,12544240884268099248148),(138,117108659953811),(139,125906229469332),(142,1004404982089474194),(144,569517103277397695814928760966),(145,8486515682787122143284),(147,10810269458237556883522),(154,1458348),(158,123709756735703),(159,67405289081771194986889352),(160,136903425990740),(164,84114653020176),(166,127008761045158),(171,972894630655205523),(178,8412526042313250930857),(179,12752126013),(180,12080578612),(181,1144045712428376238),(185,9408969995461040963636),(188,12752224435),(199,75264081897717705106325636),(204,87421375184920),(205,15235268774),(206,524948239253386518023917306009),(207,127007955943593),(210,1040433780048076967),(218,38689611161288901929902100),(219,7261914757906635710466344683380773),(220,520008285837809994842040350235648829612094),(221,3449191),(222,74962182484208473156288614),(223,1531270608053510173),(232,139653413183653),(233,115458983561755242196033567),(234,1126021964713934900),(235,16376045716),(236,16711590036),(237,1769972931565568044),(240,103915929854108),(241,12483674284),(244,7221260807318735326679160785797124),(246,11342758052),(247,1121517267924459668),(250,140203706007718),(258,108203214755541699262930991),(261,1482924),(263,105015844151461),(264,8449559153044570308740),(266,316948316947827721183097970710),(268,1892527),(269,127008962699471),(270,36574359943371620448706577),(271,14610298719827592028177),(272,562209947727090106860807830451635083665478),(274,3651220011893461713237144421179444),(284,127007083274372),(285,14295670953),(293,38387158345452511361024053),(294,1032478869355378394698168442901),(297,107598382910851810972835861),(300,2089191),(302,1433769),(303,103366241058964),(308,99517413433477),(309,6494033129601170997381),(319,2089182),(324,130870721258093759498174490),(327,9372044992012438880411),(328,106390194929471084095447113),(339,12685000861),(340,12685058217),(344,15385161071558088228924),(345,35666780080896418227863572),(350,12818825246),(351,316951037030921854098338201620),(360,140202632118431),(361,15503532179),(363,136349710483552),(368,80273342496835),(369,262470492295739760873408970758),(370,1540295950055694403),(371,73752924596187168736092313),(372,815235655193903188),(373,108311694327940),(374,109411205955716),(375,116008275722372),(376,124804368744580),(379,13134550210374361784393),(383,125907236135081),(384,945857523574156268770715189366),(385,8265145769249180598430),(386,17114243244),(392,1031448572972146821),(397,954875284611965060),(398,1026932878649892996),(399,576527280676446275),(400,1026937276964839556),(405,10267901980),(408,12618104422856248205331),(409,12027664488512367419398),(410,9372022476214332170414),(418,905320293467455633),(420,963883583378350214),(421,1035941177416278150),(422,1035945575865442438),(424,32947139568993738032529436),(427,4722803383716385824788),(434,125906229428372),(436,9371981930072179581093),(437,7933059317379904643124),(439,54407454844911128521637905),(448,1121519466880499864),(449,9371648620261259255829),(450,15053020595190753755202),(452,112709740839044),(454,113809252466820),(456,16711950489),(457,120406322233476),(458,1008923426667438233),(459,69823915677937673894011027),(461,123157450047584),(462,12101532537847171063878),(466,99135939067026007887781958),(467,140201625723056),(468,1031441426146336915),(475,981901280825409620),(485,272378244514564324466885181462),(487,12752224425),(488,38386863175029333870952468),(491,1040449725517078681),(493,1076477972109123721),(499,2089211),(502,35666890770368059739914260),(504,262470492148165809933201719312),(505,262472305868950137102397882384),(506,73752444949314401802985605),(509,990910129817165977),(514,1360031),(522,31241013746371141844342455478259598410942477549572),(523,14757800630218742456338),(529,571993588077150683561529999412),(531,99517480599700),(533,240188780772717486580787871764),(536,125906632220841),(538,30528513261097222461005853),(539,73752444949314405024342149),(540,73752555643291296035217556),(541,112713432170669),(542,118211795820742),(544,990910679573102740),(548,1531277205459083284),(551,1540282755446259734),(553,1540298698364862486),(554,12618009843414641926169),(556,1035937876733272169),(577,977398225181523992),(578,16711950537),(579,1013420430366113945),(580,12483698857),(584,125908041466029),(588,123160135065756),(589,689132662241525788),(590,129661795582611912733114394),(594,76775054659769705311027358),(595,1099005318041018564),(597,7933059317380843896884),(598,9224371956933029240979),(600,2596462902611309522367275969445916),(605,12987084341975846617165),(611,1564844),(628,12618144960200965808201),(629,8117540287059971874949),(632,9408839381174900383916),(635,2150173131189928875084353894891550),(637,140204511600859),(640,572010485164728380),(642,127004935749785),(644,8228216242956611608628),(647,12987084358469326340127),(649,9372008965415449804976),(650,65289927169859428966719540),(654,851250155071701079),(658,72241804197143180798927044),(665,14094388903002306953310),(668,8264902537481343279200),(670,15436906723),(672,15385039471619370270793),(673,99135754568056224505733137),(677,125354594041884),(680,1040449724912705683),(683,6442696732),(686,129757741613220),(688,9003042556542897725604),(689,130857387319462),(691,846786654278528858547206938706),(692,9372022476213258363054),(693,38387453524891685003911241),(697,16711868617),(698,15200585535083281694728),(704,8377207144781434183289228743073814),(712,13872528070710259392553),(717,7261949424761318277198635013365830),(718,1013427574171172950),(719,17114300585),(720,11274723353),(721,69823399128566814393819289),(722,16443564201),(727,1639370194458083372),(731,130307430383788),(736,981902929958609095),(737,1648378493358686254),(738,1648386740299874350),(741,1148539963522326697),(744,1148544913740849359),(747,1144045712428351662),(750,38689205319403532963979293),(756,77076990962261834711072820),(761,125907840344240),(763,122060287959187),(765,15385134061506068627506),(792,16711868629),(800,3557105689),(802,115457138711701986000478267),(805,9003029041897000100018),(806,4645228938148338070026940874915892),(807,1031448024021803144),(809,1040455222470844551),(821,73752998423698609201070285),(822,17114579116),(834,689103525250506773),(835,841853634132009996717025542196),(836,7261830582517546880698291272876055),(837,1787965337157812228),(838,65894316409826377138217092),(839,945857523574124743573323595894),(840,1842008532686258180),(841,31133566511758590756855830),(842,1878051627853185044),(843,3651190291962974809201296628154397),(844,38689020811416653380485140),(845,3547445),(846,69521536604025633131798580),(847,127008761307337),(848,3547409),(849,6641530511650192507015),(851,532373460936253588940776022109),(852,103915996913831),(853,572016532814282837),(856,257515709381291290243394338824),(857,3547417),(858,3416349),(859,31133049971391630768594973),(860,3547421),(861,2150128559605231334346751075393563),(862,3547423),(863,12752224431),(864,69521204585161854402232454),(866,136904701558953),(867,9150346253019401756792),(868,68623504908040331697814292929934729225),(869,3350823),(870,9371761233342493351976),(871,68010084050982934709862452),(872,16711950551),(873,3547433),(874,1148543261990060189),(875,11812053073),(876,1783483730447679532),(877,262463237744553761983627837444),(878,1842030525603495980),(879,124826092160020613624643610),(880,9408879935014238273736),(881,14352044320389790793794),(882,14499618272979467206722),(883,14794766178158820032578),(884,3416373),(885,8412616116498780954676),(886,14093889002893308969022),(887,127006345150639),(888,1099005318040944813),(891,3350841),(892,14942340130748496445506),(893,124826092304153396034289690),(894,8449622216635707965641),(895,3350845),(897,15369412777),(898,13208413748962578186278),(899,3252551),(900,4722852924961889845308),(901,6442696728),(902,122060220833993),(903,1585336894333108309),(906,38690312137562603045666886),(907,136351522684969),(908,136349642825769),(909,126035018123768025208995866),(910,2150158270771006118226982751887364),(911,14610298737421724516418),(912,756685010740740136),(913,1026900988382969956),(914,900800198816596040),(915,954843394345042004),(917,1143994578694602878),(919,139654620700759),(920,999917878961578119),(922,13208413752811003355174),(924,38690090808158915788242964),(926,140202632265900),(928,122060287959253),(930,963850593599782998),(931,1035908187637710950),(932,684627416702812184),(933,8486470664937689784454),(934,1008886589873487968),(939,3514721),(940,810728206269186100),(942,657604719426961424),(943,7822131103828367581207),(944,140203705876652),(945,3449189),(946,1697927436450889788),(948,6641539505102061822004),(949,123706870644869),(951,14093889002891228200991),(952,3481959),(953,65590867303159773717602356),(955,32947139744644019507281964),(956,73752924623208216073109653),(957,269902968788186869195566759980),(960,3006791),(961,38690090803656415806824470),(962,1026930677478531177),(965,123709488226505),(966,15237560108916392214578),(967,8449581680390435315848),(968,16711753881),(969,950370032562618505),(972,1144037465621373086),(973,1144045712428294318),(974,3088743),(977,1117012568181407864),(978,1031423831812808851),(980,1032498818955718821412696924228),(981,17114218668),(985,16711950549),(986,8486403092793753395252),(994,1892524),(996,1261083213888143380),(997,140203572125872),(1002,8486403073003550941265),(1007,8412688192242479177875),(1010,1878071420136366157),(1011,8052963399303364416785811996065796),(1019,981897982155882520),(1023,572010482547023901),(1027,9371972920119111884869),(1034,1117010365533306933),(1035,945889557894546081318667804697),(1038,1720444884026662999),(1042,711649014467035166),(1052,38690127701652011882258509),(1053,15385007946422381330458),(1054,792728653515522181),(1055,134153170755753),(1056,124825649627337670324174870),(1057,8264952076524132671509),(1058,38387748641266716813729821),(1059,945889557894546081319138025494),(1060,1711437683899146269),(1061,1878058225996832845),(1062,69218973130264794514137241),(1063,17114652847),(1064,14021056790267014291533),(1065,4464580493531580956732),(1067,60819442221795472743220150319228502086),(1068,9371972920119112179817),(1073,9371981909726180876393),(1074,4686017986908497043529),(1075,7822320286348798533641),(1076,8265082710607389065369),(1080,8412616104406569263134),(1088,117110136447129),(1091,127008962560169),(1092,8412670170691841892436),(1094,12618117933655130808342),(1095,4686004479957905686613),(1096,12618104421206980812825),(1098,1013431976714764495),(1100,8412616116501197168692),(1101,792726454291046533),(1102,74960817064825511073480744),(1103,109963109187656),(1104,1148538315999994054),(1105,107598198429891477224464425),(1107,905323042515001497),(1109,130857387729065),(1113,1035953272043544681),(1116,1585337444088922189),(1124,14020102023847946395693),(1131,981902380337037398),(1137,1008926177124515936),(1142,386578382959305066761281567924922548912145),(1145,871564194964070572481894228020),(1149,1711437685510209628),(1151,314470321470415540720478142508),(1153,12618036868861838114889),(1154,12618036870511105556559),(1155,1556661),(1156,846776247090651269),(1157,14093889002893308837950),(1158,12618104422856248696854),(1159,1013429776953016372),(1160,17114325164),(1161,1022577162761893200914897625161),(1162,3416421),(1163,4722902464557925236796),(1164,9408812373322977894601),(1165,3383639),(1166,3416445),(1167,14056995498251604688976),(1168,38690127719664211100139600),(1169,4722915981404322644060),(1170,4722915977556031946829),(1171,69822882466588920370102296),(1172,1540282755446104086),(1173,3383679),(1174,3137917),(1175,73752777004220180550230217),(1176,7969952822025367494789),(1177,108203214782563847118823494),(1178,1121515614495211592),(1179,977365239832674376),(1180,977347095474798616),(1181,977365239832772680),(1182,977347096280104984),(1183,1724949034148216936),(1184,67103426624814251013980302),(1185,981897982156111924),(1186,292182262422703458125880000532),(1187,109413353537668),(1188,16711876789),(1189,689120568419278935),(1190,316948316947827721182829494294),(1191,3137889),(1192,38690312196112147450298430),(1193,1544781406935744532),(1194,12027736547755672788998),(1195,16711876821),(1196,977365238222061640),(1197,4722897960958096498710),(1198,977365238222078024),(1199,314472436684757990846494875668),(1200,140204511649982),(1201,1099004218327867565),(1202,17114120351),(1203,1032473428561973810413603160100),(1204,17114218655),(1205,3416405),(1206,38689205319407381456240660),(1207,1544788004811014224),(1208,316948316947827721182829494342),(1209,1040424432454123652),(1210,1040450275608510665),(1211,13960085613),(1212,13134550211474074664996),(1213,257519336601526065335468851208),(1214,968384434159108228),(1215,74959046091816693838290975),(1216,127006345150633),(1217,11946811561),(1218,999917878962102407),(1219,8486529217774857560160),(1220,810733705034899477),(1221,98962489376809),(1222,12987084358469326438431),(1223,8117540287063462060180),(1224,7379386762146062336052),(1225,9150274193224595308596),(1226,92919739588741),(1227,262470492037476332793191841836),(1228,1008889887535661109),(1229,11946762375),(1230,1103491867922202676),(1231,1098981675319402643),(1232,1098995419684708499),(1233,136901345706132),(1234,125906699329705),(1235,1458239),(1236,136899399237656),(1237,2089138),(1238,12752068743),(1239,11342700679),(1240,1556627),(1241,968391031027835033),(1242,16443228326),(1243,134153036538004),(1244,68916741666347340694356100),(1245,127004734201991),(1246,1116972980930379896),(1247,108203546823956623799140390),(1248,977365239832690760),(1249,107598382910852910686052425),(1250,38689205310396333575143444),(1251,7969952819276588228755),(1252,76775054659769705579135131),(1253,7748786679394007250475964538011726),(1254,972895731307323527),(1255,3481957),(1256,3514709),(1257,98966314942516),(1258,116558500986964),(1259,117658012614742),(1260,11342741640),(1261,3449209),(1262,1035945576267300947),(1263,3383655),(1264,13134563722822712729673),(1265,8412724196295184293984),(1266,1031448573777617060),(1267,520005957599484056636809155375564008792132),(1268,140203101855880),(1269,99517413531784),(1270,129757473218736),(1271,130853696282789),(1272,130853494923400),(1273,11342758024),(1274,572023680109609020),(1275,4320673239638349344212589409673320),(1276,7969952819276588228756),(1277,316949223789779896643116245065),(1278,118757524570133),(1279,1031448573777313925),(1280,9039945046942104813737),(1281,972894631259349128),(1282,16711852233),(1283,274854729019115366590001463342),(1284,3449175),(1285,3137879),(1286,3449161),(1287,140203034804381),(1288,13023869734385554604040),(1289,316944085707459063382708633608),(1290,1099004215777730733),(1291,7969952822025031950489),(1292,2040021),(1293,12685058222),(1294,31133566511758590756855849),(1295,4722915975356807348284),(1296,4722915975356673032252),(1297,13208332683068834390054),(1298,103367843513964111937658905),(1299,1144051204818452576),(1300,1022608294040702414952298455127),(1301,4722915975356807028765),(1302,106390195064580722184020041),(1303,106696226737931792774275166),(1304,3813528799070654743725735785775196),(1305,7139853879705463156105739134992409),(1306,3514711),(1307,1117010367412895830),(1308,12544222866021097578525),(1309,14020102023847946592325),(1310,2039989),(1311,12618036865012607426579),(1312,98967187546164),(1313,73752887527039391577047172),(1314,130857185968300),(1315,140204444541154),(1316,1482927),(1317,968391031363379333),(1318,1099004218328064196),(1319,130855776870576),(1320,140204578291884),(1321,3514697),(1322,15973613741),(1323,1544805047442587740),(1324,9002984003701568995476),(1325,12618577314011262107670),(1326,4204022622071227701916506236163410933364367430),(1327,12544240884268099321929),(1328,11275280437),(1329,98966314582044),(1330,114860497225871229635231764),(1331,38386973855493776128655380),(1332,12617900199),(1333,1535797849865551932),(1334,125907840344228),(1335,2040037),(1336,107598235323386772274618404),(1337,4340881350169443610622839100776465),(1338,134153036538020),(1339,810733701343977524),(1340,1098994319703179412),(1341,9003051563743091982503),(1342,1117016410699833429),(1343,4686017987458252652575),(1345,31133566520768538924982345),(1346,1144031961217425494),(1347,9150611998933997396054),(1348,4722915969858644910109),(1349,127007955689625),(1350,267426484283635815526437519368),(1351,1098981675319574661),(1352,140204108587156),(1353,3481929),(1354,14093889002891697963059),(1355,9371972902526926135401),(1356,15827882929327721586717),(1357,1482815),(1358,1585389672971640924),(1359,15503630505),(1360,959370086871089305),(1361,12618144956902162473030),(1362,810739199371886644),(1363,292182262422703458124738830358),(1364,118761685925983),(1365,38689205287875036433661974),(1366,8449599696438547423365),(1367,15503605929),(1368,1126034062429560979),(1370,16711852185),(1371,136354877857879),(1372,38690127670122965797085213),(1373,15973589168),(1374,102762421323924269040902169),(1376,995412629462950021),(1377,9224471042172816867506),(1378,1482918),(1379,1531271707766267924),(1380,569520428118585573870157725865),(1381,9003002018649834406021),(1382,127006345175209),(1383,1531270608053313556),(1385,12581147876616525348872),(1386,3121509),(1387,1607855443903610940),(1388,118211593625671),(1389,136903627546777),(1390,123709488251078),(1391,64079746868077093224218708),(1392,118761685827731),(1393,881516070503235676836121051156),(1394,136354542321692),(1396,968373436022988947),(1397,140204511600855),(1399,2089141),(1400,1458335),(1401,102765336197755125881282612),(1403,9408843898519966613556),(1404,1482911),(1405,136351589531678),(1406,136349710483484),(1407,124825428261900238379884582),(1408,1531277205727518788),(1409,13356122247),(1410,8412471985919958523928),(1411,1013428676904648840),(1412,1148547662855119017),(1413,8412526037911579992116),(1414,96768366002309),(1415,15503532168),(1416,85837127803408787481796628),(1417,33551602663459632861003820),(1418,2089209),(1419,972894623742074901),(1420,127007083274393),(1421,13208364209366677250121),(1422,77078171589914098054824056),(1423,103366240837765),(1425,17114169513),(1426,136350717116512),(1428,448172984312178873772326690889),(1429,1148544913874747564),(1430,140204511650014),(1431,17114218662),(1432,572023680109625406),(1433,115457138711701986000461855),(1434,123709958054101),(1435,64381941429492603098791988),(1436,1013431976714739913),(1437,3137817),(1438,130856984846512),(1439,17614238560735380151456110419145769004),(1440,7261914762440218286556985017573444),(1442,99135754491495030840434705),(1443,11946500231),(1444,15503605895),(1445,886400735498763035596462563366),(1446,14020102023847476690973),(1447,1031423832416747653),(1448,108203214782563847118823462),(1450,1148555359436939483),(1451,1148541614534877394),(1452,1585337444088782921),(1453,5608467797629438206005),(1454,2150170653798176453410861072367660),(1455,14130629332913430413334),(1456,544992185599828041),(1457,1585337444088848464),(1458,1144006674530418741),(1460,1711438233319464989),(1461,74960337584578234576740375),(1463,888872384004896720123672952885),(1465,11946786982),(1467,17114579125),(1468,38690090871215908446765136),(1469,1117019711852445749),(1470,8486484173537817460935),(1471,7261974186584935047187166661451855),(1472,140203236393136),(1473,13134568226422474448964),(1474,17114300592),(1476,140203236507838),(1477,108203214755541699463929863),(1478,9003002018100078477460),(1479,905332389907144840),(1480,945892580209095124490755252303),(1481,108312969494662),(1482,99135754568056224505602065),(1484,12618036865013211799574),(1485,13909313446075121041416),(1486,140203236311206),(1488,14094442946197835399262),(1489,1062975420436652196),(1490,604182447060917304153515196564),(1492,15385161085301983690829),(1493,1843368),(1494,1076487319165960318),(1495,15503999151),(1496,12617908399),(1497,127008761135276),(1499,69521536649080877033783430),(1500,118761685827750),(1501,972895731106521223),(1502,1531279404750774345),(1503,17114652849),(1504,99135754586070623149301765),(1505,1121515609998917656),(1506,14295670941),(1507,1144031963700273247),(1509,11811676221),(1510,8523368657784785150088),(1511,1117012568382709880),(1512,136904097587413),(1513,604183655912936430039030988932),(1514,15973802150),(1515,7708157487304476525842498000166994),(1516,38690312232140944469360702),(1517,12101951378659562012680),(1519,572010485164507167),(1520,9371954918371362455710),(1521,316951037030921850248503730201),(1522,948297737204764109415035224100),(1524,1585337444088922197),(1525,104465752727709),(1526,1523889),(1527,7822068058931142991945),(1528,1130537659036631188),(1529,122060220809287),(1530,1040450275608510599),(1531,1873550777609060432),(1532,930996498491218025162786537496),(1533,959366236432547868),(1534,968391028141875336),(1535,1720444884764967006),(1536,262470492037476332790507159556),(1537,7969930301278451204229),(1539,124826313813717562738720830),(1540,115457138711704185628008527),(1541,262474119257666047147497807878),(1542,604171565363247490315808981016),(1543,54708357981108095744122953),(1544,316951037953367154071282892892),(1545,14093889002893308969054),(1546,140204511314095),(1547,136351522816152),(1549,77077507502623844480827526),(1550,487322567291501352247799435107966036549698),(1551,139653412757623),(1552,12987084341975511064607),(1553,954848886466486293),(1554,1711498159119368252),(1556,140203236540614),(1557,12102005421855090442248),(1558,1896085819988295784),(1561,12617908396),(1562,1697927434773184604),(1563,12987084341976450539537),(1564,1121514519011033236),(1565,12752093353),(1566,4464580493531580637213),(1567,13872528070710259408969),(1568,7707583075871918369900481097465876),(1570,125908041703600),(1571,15975150612950527803412),(1572,972875386315767943),(1573,8296352310013454361379438493581316),(1574,1121527164602957921),(1575,1585337444088922141),(1577,1728702),(1578,1589841045327102056),(1579,990909029500002437),(1581,4722803383716251344925),(1582,131404995559591),(1583,38690090871215908446781532),(1584,140202833797333),(1585,69521204589670402100879494),(1586,12618144951404268347417),(1587,316949224417000721996034252829),(1588,13023977843318948954204),(1589,9002898420463094104198),(1590,1148515767353024535),(1591,14093889002891698167870),(1592,12544240880419607224340),(1593,1616842849465696276),(1594,118761685950662),(1595,12618036868861838139414),(1596,316948316947827721182829314070),(1597,12544222866020157857817),(1598,4543774787472882829974632513241224),(1599,83569326497816),(1600,8117540287063193264261),(1601,12618036868861838041110),(1603,9150621013826612305993),(1604,316951037953367146924255969342),(1605,140202833731774),(1606,2089126),(1607,316944085707450052334827216904),(1608,17114652841),(1609,13208904643520984965193),(1610,14093884494344469856318),(1611,4259616578595181719768782339421693205027323935),(1612,8449581680390569533588),(1613,8523409190731657060485),(1614,16711868569),(1615,17114456223),(1616,4464643547774856167504),(1617,4464643547774856110160),(1618,7379508363184359145493),(1619,118761685926095),(1620,9002984002601856114836),(1621,140202632405182),(1622,972890232943870085),(1623,1121499673456427156),(1624,13134550210374361653293),(1626,2251609936497299083896645445173292),(1627,9150346234874506698825),(1628,1711438234393469013),(1629,972891332455989384),(1630,8523368650087397916807),(1631,138003609223383),(1633,8449599694788474871961),(1634,9003002018649833898131),(1635,972895731106242695),(1636,69521204589670402503540870),(1637,1035941177416278183),(1638,140201759989950),(1639,122060489294039),(1640,118761685328007),(1641,1711438235668676668),(1642,106390195064580722184085584),(1643,1360019),(1644,1859774),(1645,12987084341976316436511),(1647,8412471989218493407262),(1648,125906229469320),(1650,8486258962214796730392),(1651,586815014419263926450411569160),(1652,999917324575228036),(1653,15503704233),(1654,9371981942711529709673),(1656,8707894637619850805385),(1657,99135754491495030974652433),(1658,972894630990520453),(1659,954875284611965065),(1660,968384432145899668),(1661,8486529193585601749044),(1662,122060220833945),(1663,8486529178192438960152),(1664,945889557894546085716714733647),(1665,14020102023848550432813),(1666,6641584511408501104649),(1667,8449626720235536687237),(1668,11275280409),(1669,1040457422299799716),(1670,8744783610621226983590),(1672,17114808542),(1673,1144037459312451680),(1674,127008761233543),(1675,1031444175731146949),(1676,123153758814260),(1678,815221359663448158),(1679,140203236565190),(1680,1008928926440464542),(1681,12618104422856517148694),(1682,139646432673816),(1684,10268442652),(1685,12618144968447303016470),(1686,8265100695865148883040),(1687,136350717378613),(1688,98966314582046),(1689,9002857884217955950761),(1690,9150485859658302169097),(1692,1071986468787429552),(1693,954846692007116853),(1694,68916889244803528857551001),(1695,8449568167941815607444),(1696,14094456456996113440862),(1697,115457138711697587953852447),(1698,8449568166842304348296),(1699,9371981927318366920809),(1700,8486403092796035375156),(1701,8486403077402872586264),(1702,972891882211803271),(1703,9371617095063800545304),(1704,64381978300462753186365464),(1705,119860794826885),(1706,972894631259168916),(1707,123314344747336098625716290),(1708,118207835963539),(1709,1013431976379195590),(1710,8191327264453851922564),(1711,134154982695065),(1712,73752777022235678772707524),(1713,8117540287063797563573),(1714,15975416329177034686484),(1715,8449266384980709154841),(1716,1126034062429536437),(1718,1022439175633936537),(1719,7896021707997095845974),(1720,7896021699202881994838),(1721,97867877621897),(1722,448172984312178873771856830493),(1723,567041827846181653771925487748),(1724,120411020517535),(1725,8043753304170949574789),(1727,9371981942715153948804),(1728,1425580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755770 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117c31783231735 0x29620c844105e6 0x1a32033c0671a61 0x30e4654849f06ce) (w 0x11c3ac80c903de 0x2f441fa845f194e 0x106403388830c2a 0x1a5c4e9406788d6)) (q (w 0x136c4cb41ef82ba 0x76c5b48a6286cf 0x12cc32e865903d6 0x17143bf86e50c7e) (w 0xe645bf887f10de 0x1e544ef8797123a 0x81c310879f0eae 0x188429b89330e0a))) (q (q (w 0x21e433185e906d6 0x11ac22f832316ae 0xfd63ca89df0832 0x21f419e88f310e5) (w 0x2d5c43c845f07ea 0x1064235845d09aa 0x148a1fac79f0eae 0x186468b843f095e)) (q (w 0x1e7c3ab83f510f6 0x13545ab8879194e 0x1064235845d0a0e 0x21f406c842287eb) (w 0x18bc3108bfd0216 0xdac033846b0832 0x7bc25543f587ea 0x42c06c849b05da)))) (q (q (q (w 0xdac033842517fa 0x187c20c846b08be 0x274a033c3f5110a 0x19e0b480670d06) (w 0x2cda0f7c62b02d1 0x1a0462f43f581be 0x7bc441861f06d6 0x250a211c4af09aa)) (q (w 0x21e427e8517899e 0x3412211c49f0846 0x9d40528ccb0352 0x21cc59882b508be) (w 0x13e427e8943060e 0x187c1b580670fc6 0x19f4301844109aa 0x220c20c84230886))) (q (q (w 0x8c442a45e983de 0x294027805f027e 0xc1c4398b950f8e 0xbcc3cc83ab076a) (w 0x18bc3cf8a530882 0xdac03387e310f2 0x196c0f38552814b 0x2e4425989970b56)) (q (w 0x208415b8523124a 0x304c10480a50a12 0x245448e892b0eae 0x2cc43cb87950f3e) (w 0x18f42f488790c5e 0x1864179887b0cfa 0x135421184430882 0x198c20c887f10de))))) (q (q (q (q (w 0x7bc441861f06d6 0x2aa429140a58e82 0x1a04317879f0eae 0x106425784cf10f2) (w 0x7bc441861f06d6 0x1a0430f8c5e827f 0xfd451984aa83cf 0x13540f384c31006)) (q (w 0x1d5c052841908ba 0x19c3f1862f0f3e 0xdac43c86810c3e 0x2b82118c1ef1106) (w 0x108e529835f0646 0x108c02d81610f8d 0x47c179803301ca 0x269c59844238fc6))) (q (q (w 0x10fc301845d09aa 0x220c1b580670846 0x8c409f80a503de 0x65c382413f8832) (w 0x242c3dc82710376 0x13544d3867d0c3e 0x180c43e832308ba 0x21ec4978975087a)) (q (w 0x10641c382310c9a 0xe2e0f788830716 0x4fc3cf867d0c5d 0x187c1b5838b10e6) (w 0x200a09fc1ef1106 0x4fe118813f02b6 0xdac118c4c303cd 0xe2e0f788830a2a)))) (q (q (q (w 0x200c1fa81a71549 0xdac60b85150716 0x7bc4418067014a 0xe2e00a86a2814b) (w 0x2cd427c84fd1285 0x29609f80a510f2 0x4fe0ac82311005 0x119443c84e706d6)) (q (w 0x208405284691106 0xfbc5f98a128847 0x139c21187c700b6 0x119c43984191042) (w 0x119443c868106d6 0x1f8c05284691106 0xf744a0442380ce 0x90c122834b071e))) (q (q (w 0xb1c4d78af10352 0x305c2118463080a 0x11a423380670832 0xdac62a4423814a) (w 0x119443c86810c3e 0x10f605284691106 0x1a0461b813f0f8d 0x108c26a843d1106)) (q (w 0x119443c888306d6 0x294234846710e6 0x4fe2328b56814b 0x108e0528c611109) (w 0x10f630c83191719 0x32aa0eac0a503a9 0x221432389430592 0x305a0eac1d5014a)))))) (q (q (q (q (q (w 0x1174231804d0ee6 0x5a4033862b0832 0x19c31587168887 0x16d4584455382d2) (w 0x22142a988550cda 0x6a45204553814a 0xe1c2a9834a8bd3 0x1c340ea844308c6)) (q (w 0x75621188790832 0x1d5c61b81590f8d 0x5a4341862f0f3e 0x18ac2f48c168887) (w 0x1354221862110fa 0x19c1b5842310f2 0xfd4220444382d2 0x21cc2558467060e))) (q (q (w 0x29dc0ea8af70886 0x294442842310f2 0x2fcc1af41d5895e 0x110e1f18c2087eb) (w 0x2ae2255c4cb0a2d 0x145e31e84c30cfe 0xc6a2a9c4570cf5 0x166a017c02f076a)) (q (w 0x160c317431b877e 0x2a121dac6211186 0x159460e43bf8e5e 0x104c5c584148b37) (w 0x153c481844f05fa 0x245450481bb05ee 0x137c31287b70f72 0x16142b583290a6e)))) (q (q (q (w 0x105417e801e8a9f 0x113c17b80410826 0x161451189031636 0x245426f83290a9e) (w 0x6ec5068a090f6e 0x2fe200fc5370f72 0x1d5c3dc89db17d2 0x12f45eb40418f76)) (q (w 0x1042c18939081a 0x189c26f867f0c7a 0x1063db891d12d6 0x15940208c93003d) (w 0x7e3dc81bb000e 0x1a22020c58f0c5d 0x246c227844d0bea 0x3bc34542fd93be))) (q (q (w 0xd0468a40eb81d6 0x8f41458262882b 0x28e30d80a3120e 0x28c308828d120d) (w 0x28e30d823d0a76 0x14ec0d6896303c5 0x28e56280a30c36 0x6242ad81fb04cd)) (q (w 0x1de45a742678c36 0xa2e30d818d0622 0x29d4177818914f5 0x2ebc2be8a1b035e) (w 0xa2c051861b128e 0xbaa145c53b047a 0x157c0198779082a 0x8f429d818904ce))))) (q (q (q (q (w 0x258a019c0a30c36 0x293400b41898c36 0xa34308841b1a2e 0x8f42bb834904ea) (w 0x2ebc0c481e30c36 0x99e2e4828b0a76 0x9d62af89ff05d5 0x27dc146c27d0e91)) (q (w 0x2e4c51e89bd0b2a 0x1c942e38425006a 0x63417788870e42 0x99c2be81af04ea) (w 0x14ec30d823d0146 0x63413a42678516 0x15ec2bc81af05da 0xa2c051861b0a76))) (q (q (w 0x26f4240828c8693 0x1c842ec8a3d06ea 0xc344b982ed0ab2 0xd2413384150622) (w 0x28c30d853b0516 0x28f413e89bc84cf 0x2e4c39089b30e92 0x28c13a8183031a)) (q (w 0x9d630d853b04ce 0x4a145c3471a29 0xd2617583170b92 0x23ec25e8bab0e99) (w 0x16543178797123a 0x153e33e861f0e42 0x153c39283d70519 0x1c845d68a3d137a)))) (q (q (q (w 0x169c393838905de 0xd242af8559031a 0x6b401981e30c96 0x8f42be88870af2) (w 0xa2c13a80a30c36 0x2eca0d6c53b04ce 0x157c18b80130c96 0x8f401982ed031a)) (q (w 0xa2c13a80a30c36 0x99c0d683430a76 0x131c50d8a148067 0x345c2ac40a38c36) (w 0x99e3678882835b 0x21d4441800110ed 0x6b630c81ac84eb 0xe2a146caf310e9))) (q (q (w 0x106c222843f099a 0x103c25b883a862f 0x83e121820e8687 0x33d21a4c0cf1aa1) (w 0xc3437844458902 0xa0c1a8454f8c32 0x15ae310885686a3 0x2cfa2bbc6191585)) (q (w 0x22e429185270966 0x17a601988308b93 0x18464cd8aaf1991 0xe7447d839f0749) (w 0x1e7c5298797123a 0xe7633e861f0c5e 0xe9663782091825 0x192e26584cf0f45))))))) (q (q (q (q (q (q (w 0x26821dfc62b077d 0x36c1a4464d8c3a 0x19ee1558d328693 0x13ea173c61905cd) (w 0x19f466944fb8c8e 0x28e16280a28d13 0x34f2133c39104cd 0x165c1a8468d9986)) (q (w 0x1a5e2cc8b1286a3 0x2a420b2c1dd02c9 0x18a418d46a38c36 0xc961928aaa8637) (w 0x1f9a352c2f912cd 0x120442642e585ca 0x1bc626a8ce88d9f 0x1b2238bc6271451))) (q (q (w 0x189c2c046c980be 0x1c86066898e8b03 0x1ca64188583105d 0x2ffa3a0c9e91109) (w 0x169c2dc88fb125a 0x132427989ed167a 0x163c3ed87dd0fd2 0x1fc40ad822f02a2)) (q (w 0x2cf43f447738002 0x69410b87f30b12 0x10c424482ab1436 0x1de40228c0c8ef3) (w 0x60c24481c9039e 0x43b984310c36 0x2846b347739756 0x186c12f8261163e)))) (q (q (q (w 0x7240e780450d52 0x2eac0c184310912 0x1dbc505888c8d53 0x1ca415a84f301e2) (w 0xaa454f8151079e 0x1aa4000862d1756 0x28c67646a98ee6 0x1aa43b9ca9f0592)) (q (w 0xf3a354cbab0002 0x1aa65d586a90552 0x9bc66c860301f1 0x19842a387f11646) (w 0xa7c4e886990f5e 0x1f6c1648acf0992 0x1fec3f1815b1312 0x4354862d081a))) (q (q (w 0x31144a147799756 0x352434e822f074e 0x221427d8c9119f6 0x2eac000877904f6) (w 0x169c074469d8d52 0x56c3f487db13da 0x1fcc31e8589045e 0x1aa4206812304f6)) (q (w 0x1de634e8bab0002 0x6fc264829f14d5 0x1f9e13d87db0c7a 0x20ee0a888171041) (w 0xa34396891b1256 0x10940ad87e70fc6 0x4354862d081a 0x1de445585b90d3a))))) (q (q (q (q (w 0x8bc011428d9756 0x8e5d588990806 0x6a4011815b0fcd 0x103434e8779051a) (w 0x1aa4000862d1756 0x5fc0ce82fe851b 0xa360af828c833b 0x60c21881a503d9)) (q (w 0x26020d2c53b0312 0xc242534431898e 0x1a763238b54894f 0x304a062c2450189) (w 0x8a44f645678ace 0x2efc5c042298b66 0x2944106857a8d53 0x1624409420d8c0a))) (q (q (w 0xcc439457b9012 0x165401988548ef3 0xbbc22f47798ef2 0xfa425d47e785da) (w 0x21362dc85de8977 0x23ec2d3868f1755 0x1e5c3ca891d1256 0x18f44fa862f052a)) (q (w 0x1e12347c67d0c3e 0x186c34788b3153e 0x8241e186968d1f 0x2cc45ff851f11fe) (w 0x35c12f47858d06 0x221e0668cc490af 0x2ffa446c4fd1129 0x2ffa1e3c3c70792)))) (q (q (q (w 0x78a1e0c3c30782 0xf0e306824301f2 0x1a5a1a2c22d0689 0x8241e481eb0506) (w 0x223c4918bdf1912 0x12f431e84df0c4e 0x1bfe37f8384912b 0x22ae20689531731)) (q (w 0x23ce4b5891515c5 0x132e20d84cb0df9 0x35fa37ec06f1079 0x8bc59781ed161a) (w 0x24b60c281ce907b 0x19da497c1e114d1 0x1482285c6470a16 0x246c3a88aa306aa))) (q (q (w 0x24e626f872d12d6 0xd4c1ac896f1545 0x137c20689390852 0xd66022827286a7) (w 0xdd4015847500ed 0xc241fe8a6d06f2 0x24e66a983768853 0x25065d2849f19f9)) (q (w 0x251a489c4df1225 0x254e11e80d7018e 0x29e24b1c5fd17e1 0x12a408c49678c02) (w 0x187c340862e92df 0x103c20882e292e7 0xfca171c433085a 0x9aa1f9c4b7098a)))))) (q (q (q (q (q (w 0x9ae16084c70912 0x16da25bcc5d0aa5 0x1a220fec1fd0772 0x247448a85ab1962) (w 0x1d5c25985228773 0xe92262c4df0f3e 0x8bc3e5455389be 0x18bc3108c1710fa)) (q (w 0x1d4c63489db0b4e 0x19723e5c1690c56 0x18bc3cb891d02ce 0x19dc43e863b0c42) (w 0x5a434182c91712 0xfbc3e381678466 0x2944428a9d06d6 0x5a40ea86830a52))) (q (q (w 0x263c3868872931f 0x5a434181d5153a 0x75403386830f96 0x294442816906d6) (w 0x7563138d0082d3 0x1d621b5c06f1805 0x1e4c19f85c1195a 0x11742308ccf0842)) (q (w 0x84401589e48f97 0x16bc65c498f8c16 0x1d622d7c77d070a 0x2c3c306800500de) (w 0x112c60b8981135a 0x200c410811503de 0x1625e88750986 0x7bc15a8ceb182d)))) (q (q (q (w 0xd54605411581f6 0x4ec22a83c5007e 0xb1c002403f81e2 0x1d5c293803f1042) (w 0x1ee43dd86bd1412 0x4543348b310f7a 0x187c2b284b30982 0x3ec26f867d0c7a)) (q (w 0x1643f81ef1106 0x142918a2f182d 0x7bc44180fb0cfa 0xd4432e400589be) (w 0xfe33e863d11f6 0xf0a002c0051109 0x186429d8431029a 0x18bc0f6802302fe))) (q (q (w 0x7bc441867d0c3e 0x16e441d40238352 0x246c0d4867d0ac6 0x21d401187951256) (w 0x4560f78883051a 0x4540a881d31041 0x6a401187951256 0x220c14688750cfa)) (q (w 0x1443c8bab03de 0xd1c04f4005910a 0x8bc66b8b0d0eb2 0x180c1e140238352) (w 0x140118876813f 0x160f780fb182e 0x1dfc0a787691395 0x28b42a186e50f8e))))) (q (q (q (q (w 0x21fc43986eb177a 0x1f9431e856510de 0x1e54495879712d6 0x16443cf875714a6) (w 0x12f4340861f10f6 0x2c2c442898b10ea 0x8e0d981ef1106 0x8c23a85150a45)) (q (w 0x9d43cf84bd0eae 0x187c43d8b0b0b22 0x262c44286810366 0x1f8c0f7888310ea) (w 0x14242524023800a 0xcf40ae87cb0852 0x262c28c81b308ea 0x1a7c20a80050fc6))) (q (q (w 0x1c5208ac0230a76 0x34c420684bd112a 0x7bc44188850d02 0x262c2b2811510ee) (w 0x45600287e310ea 0x220c34084bd0a3d 0x139c698413b83de 0x53600287e3110a)) (q (w 0x16cc11585330bc1 0x1f140a6813b07c2 0x1e543cf892b0eae 0x8c08a87790c5e) (w 0x1a040d9861f10ea 0x22140f788831316 0xc640c585608047 0x2ac413981af0eb2)))) (q (q (q (w 0x187c6378ba1056a 0x262c43b84df0d02 0x143f18067110a 0x186429d81ef1106) (w 0x153c3bc41158046 0x45209dc1ef1106 0x4ec31787951256 0x221434081b30c3e)) (q (w 0x7bc44180231316 0x27d43228696822b 0x4ee340861f145a 0x111c50382f313cd) (w 0x21cc09d84af0982 0x6bc3ac844501b2 0x154c301860f048a 0x1d5c1378273103a))) (q (q (w 0x1e7c15a892b14a6 0x16442628b310f2a 0x79408a887b1616 0x1594437887f0f8a) (w 0x137c34081b30c3e 0x19c31e898b10ee 0x22140f788830046 0x2f52011c0050fc6)) (q (w 0x9cc15a86670b72 0x18f431787951256 0x8c42a81a90c3e 0x7bc44188850d02) (w 0x1ac44d810a80cf 0x2ee407683470eb2 0x8c42a81a905a6 0x1f8c033887904ce)))))))) (q (q (q (q (q (q (q (w 0x2a2c3f14067800a 0x19c0118855000a 0x8641e1889880cf 0x19c58c85a5155e) (w 0x143f1802310aa 0x1612c81ef1106 0x13fc011c68310f1 0x19e0f788830cf2)) (q (w 0x149a076c621187d 0xfbc679411587c6 0x1ed46ad88768277 0xe7c32c414d8646) (w 0xfc20c5c4c10a3e 0x130c53141d390a2 0xa0f6c4e10a46 0x200c0ac87c7004a))) (q (q (w 0x336c3c184c310e6 0x7b43f18c1701e2 0x112c270800510fa 0x58a001c1ef1106) (w 0x1f1c0f7888306de 0x10342b38740804b 0x1884367807510ea 0x162c42a8cfb0896)) (q (w 0x7bc441800510fa 0x101c0398d4483db 0x115443a8323004a 0x21540f687e30186) (w 0x18bc439858b19f6 0x246c49589db187e 0x1384001874f0ea6 0x1464002887d0c42)))) (q (q (q (w 0xe09781ef1106 0x118c22e8609096d 0xb2462989ab191a 0x21cc20385e683db) (w 0x169c4ed8c3f0466 0x188429182250ea6 0x7bc441800510fa 0x56440184bf02ba)) (q (w 0xc43b816910ea 0x101c2488cfa8433 0x188431782330cda 0x7bc441800510fa) (w 0x1d5c0e98528844b 0x1e5c3cf896b123a 0x21bc43f8873044a 0x1f1c0ac8803097e))) (q (q (w 0xc43b816910ea 0x221426d84e509aa 0x16240b341d389ce 0x1354273888503a6) (w 0x7bc441800510fa 0x1f1c0ac8803097e 0xc43b816910ea 0x4d20b3c7c70432)) (q (w 0x9740e7809f02fe 0x9442a8075045e 0x18bc439858b19f6 0x1443e8621187e) (w 0x7bc441812f0a32 0x3442012c1670122 0x21cc048c88502e6 0xf841f784d509ce))))) (q (q (q (q (w 0x1d5c25e85290a46 0x21d40b380250f3e 0xe001887702d2 0x305c32c822f12ed) (w 0x5a443a86870be2 0xf843cb891d12d6 0x51c40184c30a52 0x1d5c00188210296)) (q (w 0x242012c1ef0f3e 0x1354012887709be 0x130c29483e10a46 0xc41081471006) (w 0x21d2012c79f0eae 0x29cc2948169097e 0x944398d4907de 0x53c0a387c71006))) (q (q (w 0x20840f78883000a 0x963cf87570006 0x24612e809f04dd 0x1d6204fc06f1259) (w 0xb1c117809f1362 0x26bc67d8c3f10e6 0x1884317858b10aa 0x220c002887d004a)) (q (w 0xe001882103de 0x8a4012c4c70121 0x162c42a8cfb1a92 0x7bc441800510fa) (w 0x5a616481f482cf 0x196c33685f114b5 0x179c07885a703f6 0xa5448e891b0fc6)))) (q (q (q (w 0x1e5c3ca815f121e 0x221431784fb170a 0x54411788210246 0x220c002887d0c42) (w 0x7bc001887902ce 0x48e00188791756 0xc020b9c6dd0b5d 0x197432c82950b4e)) (q (w 0x8bc0ad88030992 0x1443e86211756 0x21e431e81ef1106 0x21dc05288750006) (w 0x24ac3cb891d0246 0x21f4310862f0f2a 0x59c0f78883000a 0x179a052c00310f2))) (q (q (w 0x17344a181d38b6a 0x13fc33682c90cf2 0x21dc575864917da 0x221427d890f0246) (w 0xe0018879014a 0x9d2052c0f1089d 0x34442e684ab197e 0xb2429585310cf2)) (q (w 0xc33e888502ce 0x1cd2091c1ef1106 0x65c43d86eb18e6 0x14d459780f908da) (w 0x17f4302860914a2 0x19c57584ff0b72 0x21d413a89890992 0x59c164800510fa)))))) (q (q (q (q (q (w 0x57c09184fb121e 0x8bc5c281e11006 0x7bc441867d110a 0xeea033c15b0006) (w 0x21044a1871117b6 0x7e42dc85cd00b6 0x19e4439814d03f6 0x1443e8b390cda)) (q (w 0x13ec48781670592 0x8bc5c281610f8e 0x220c001867d110a 0x108c43b80f103de) (w 0x57c3f1812300ce 0x1492091c1511042 0x16e41e587b5060e 0x29420a6c87710fa))) (q (q (w 0x5342f186750b6a 0x250c622887b0a6e 0x48c26a85030a5a 0x19c211887701e2) (w 0x21f41178b8503c2 0x243c0b382c9000a 0xc33e888509f6 0x1f8c0ad81ef1106)) (q (w 0x2eac0a8882102be 0x7bc44180030046 0x161ee804a8007 0x8e4678a991019) (w 0x12e46d8bc717b1 0xad46b7868315de 0x55440689d70986 0x19c51e88d880cf)))) (q (q (q (w 0x3092033c3cf0296 0x135401185df0f5e 0x2f7c46d85cb0b9e 0xe542618683117e) (w 0x57c4eb82d91056 0x203414a822f0296 0x286c51e88d9055a 0x286c001402380ce)) (q (w 0x48e13d800280cf 0x2b220a6c4030d51 0xaa451b41678806 0x18ac5d5822f170a) (w 0x233c4eb867d11b6 0xe8c51d41ef8d06 0x8962868b1c8433 0x2882114c6230c5d))) (q (q (w 0x25ac14f8a390be2 0x99e25e85290ea2 0x329213ac7911179 0x55449a80a703b2) (w 0x185c6af41d98916 0x212458a827485a7 0x27443d782d30006 0x55440481d9085a)) (q (w 0x270425e848b081a 0x18e449a862b1276 0x9d625e842c83b3 0x25ac180c7511319) (w 0xe7e05b83d086df 0xcd62f383350bbd 0x22f427980f1073d 0x1b446888827115e))))) (q (q (q (q (w 0x17f431c852d02a2 0xe7e3198615115a 0xe8e4138bdf113d 0x13241cf88b115e2) (w 0x18cc3018615115a 0x139c15f439f853e 0xb7c45e82b50cfe 0x29bc0b282a7170a)) (q (w 0x91c45680b7097a 0x209c50c88b1045e 0xe7c404815b028e 0x2bc4414439f8b42) (w 0x137c1ab43c381e2 0x1f244ec43cb8cfe 0x131c3a181d10d66 0x3c427980a918ee))) (q (q (w 0xf2c46f8557101e 0x180c41e8663016e 0xf4653782470c66 0x115408180b30155) (w 0x1acc504809b009e 0x1ef43dc872713b2 0x131c3b786fd03a2 0x256c4928829056a)) (q (w 0x19fc26f81470152 0x2304462880b0786 0x189c1e888c3118e 0x198c502822f090a) (w 0x180c41e81a70c7a 0xf0e53782470c66 0x51c05482b50095 0x203433f84bd0c4a)))) (q (q (q (w 0xf0c45f88cf11a6 0x198c2b98a05090a 0x91c3198603107a 0x15a42ef404b94de) (w 0x27c42db40a98bce 0xf0e1fe83730bb2 0xb7c1a282c702c5 0xe1c2db81fb03a2)) (q (w 0x2a41e185e50bae 0x18e4242804b023e 0x91c11781650cc6 0x8bc3198a0114de) (w 0xe7c2d081d90c72 0x13c07881028097 0x74416f89d9057a 0x175c1c385b703f6))) (q (q (w 0x2abc05483c30bca 0x18cc301861302ca 0x2dc22487370d66 0x91c46d88cd11ce) (w 0x281431c822f090a 0x7ec61d40a98ae6 0x5961178b850592 0x354c153850b02c5)) (q (w 0x101c488819505be 0xd160f98b84857b 0xdcc2e789d9057a 0x29bc0b285e70bbe) (w 0x8bc31c804b0152 0x7641cf85a1090a 0x10c36d404b848e 0x322414e82990412))))))) (q (q (q (q (q (q (w 0x223c4a680ad017a 0x189c38a863d0a02 0x103433f84df0796 0x1fb44d480a9897a) (w 0x18e43f58473127a 0x1fd4003862b140a 0x12e0ec804b0fd2 0x12c056ca3d0005)) (q (w 0x2f614a8bde8097 0x191c28384ad12f9 0xaf619d837482cb 0xcee30e8c6b14b1) (w 0x33821b9c0c719f1 0x1141bb439f80ea 0x1bf42db4377809a 0x8bc4f6809f06d6))) (q (q (w 0x19b21b5c4031756 0x24bc6c043c389fe 0xf46263890704e6 0x1a220bcc17904dd) (w 0xdaa1eec7fb123a 0xa343af441588da 0x188c31088d28847 0x10c6115843a8853)) (q (w 0x3c0378b0f0241 0x1fb2090c30b070e 0x2eaa185c7eb051a 0x48620a84030242) (w 0x105646d828d1199 0x27b437e809f0b6d 0x27e0908bab045e 0x486406828d1015)))) (q (q (q (w 0xede46b828d076d 0x111e11e861d1485 0x2a7c2db830d02cd 0x27b411e861d0cf6) (w 0x1fda245c479045e 0x132c1ba85250672 0x1db2248c479061a 0x7ec05a8b8507ba)) (q (w 0x12442db8d0d0fe2 0xc13d87db053e 0x56c0af84030916 0x27b42d38b3d0b72) (w 0x22fa05acbab045e 0x40c47d84230992 0x1ef43db86b3123a 0xad431e867d0cce))) (q (q (w 0xf3c02780a7082a 0x7ec4f5825f170a 0x169c0a8822f03ee 0x2a7c214815b0242) (w 0xf3c38185b6879f 0x2d4185827b0006 0x57c59e89ed0b72 0xdd205acbab045e)) (q (w 0x170400b801905d6 0xc2e236878b027a 0x11b4570813d0b81 0x2d4201830a879f) (w 0x10c41e840b5813e 0xa1eec15b0617 0x2c8c2eb442396ee 0x8e412e8b3d0862))))) (q (q (q (q (w 0x2d45d58387045e 0x9ec3f4409f813e 0x2eac11d8122816b 0x8e604f815f0fd2) (w 0x19ea11dc2a90245 0x131c264823d0d1e 0xaa45c282df117a 0x20245d5822f0246)) (q (w 0x8e445687e902b6 0x2982091c15f013e 0xaac0f980030a0a 0x1a042738bd88917) (w 0xad416488bd0c3e 0x12fc0a582df104e 0xeac0ce44919012 0x1ce445985e705fe))) (q (q (w 0xc652868314c2 0xa5415581fb0916 0x12fc212822b0922 0x2c8c45e419d9012) (w 0x52c62d882709ce 0x674404800314c2 0x52c1d143ab8d06 0x202425f83ab047a)) (q (w 0x6742638179052a 0xe8e14f8738833b 0x18bc3cf87571319 0x6721d5c4bd0c3e) (w 0x67609188b102aa 0x20240a587ff104d 0x96445e448b82aa 0xb6437744918916)))) (q (q (q (w 0x12ae11e8aa11436 0x22c425584910005 0x12460ce88ad0246 0xb2445e84e71089) (w 0x52c41388b1056a 0x22ca255c1551012 0x138461e84590122 0x331c6464459915e)) (q (w 0x11ac20c874b095b 0x12ac24588bd08b2 0x209c45a86211162 0x11660aa88090296) (w 0x8f455082d9120d 0x124445684590006 0xa0cec123033a 0x202413d8459978a))) (q (q (w 0x322425e84c3115a 0x209c27382b50c7a 0x22f4340861f058e 0x18645c644918592) (w 0x2d60ce80b48957 0x12445f5827d10b5 0x139c11844b79162 0x2be438188271166)) (q (w 0x22f413e885b159a 0xc25b880915de 0x6743f48491016a 0x58a05ac1231162) (w 0x4bc11785e1080e 0x1c0413e82bb012a 0xa6c2d3820903b6 0x32242dc85990542)))))) (q (q (q (q (q (w 0x187c6088a1f1246 0x47c31e80fb0d02 0xad447f8c06833b 0x20e4150829b0f2a) (w 0x27d43178537120e 0x208c418882f16f2 0x2a7c3818af90e52 0x139c31e86810c3e)) (q (w 0x9f4366423189b2 0x48c0ce82310923 0x6763318003016a 0x118a118c6630921) (w 0x10844f5836d86da 0x241c41284c70bee 0x1ff44cd82ad1212 0x2be426a823d178e))) (q (q (w 0x198c05a84e70462 0x20442c181e68463 0x8241a844919026 0x2f7c60889231912) (w 0x20cc25843518c7a 0x1c0c24881470e52 0x1a041a88003153e 0x162c2f444918c3e)) (q (w 0xc40f81e719be 0x136e57c8002896f 0x1a0430f8351096e 0xc0ce82310922) (w 0x269413e885c833b 0x23142c18d1c8463 0x9f4461885d153e 0x20a42738231178a)))) (q (q (q (w 0x75a118cbc5055a 0xd462618bfb0c3a 0x9f440080650171 0x136c118880b06a2) (w 0x2d40ce84bd0986 0x2a7c67f40b98006 0x2be43ee419d960a 0x1a04258823189ce)) (q (w 0x2f143f584bd0fea 0x33921a8c0030fb6 0xd440ce8033134a 0xd4600187db055a) (w 0x24ac3ab818b0f09 0x1e543cf84c5123a 0x18bc150829b0f2e 0x18f4340861f13ea))) (q (q (w 0x28c48344918986 0x75a25bc0030963 0x10642338bbb0692 0x1fb463387eb0c3a) (w 0x8c425b819d0922 0x1a0430f800306a2 0x15440d8419d800e 0xba43f38cf903af)) (q (w 0x1e64190423188ea 0x11d4118898506ee 0xd2611e82711492 0x12920c3c18710ad) (w 0x8c41a4833f07ee 0x8f41388a4908ea 0x17dc4c28d5c8463 0x8c425e8c8909aa))))) (q (q (q (q (w 0xad40518aa1030e 0x29244838d811436 0x198c11e847515f2 0xd2631e86810c3e) (w 0x187c0018a9b1911 0x202a1a8c63d0d02 0x42c03a81550d1a 0x12bc25e84c30936)) (q (w 0x6741a48bc706a2 0x202a262c6630006 0x12f426184e582aa 0x131424083510a07) (w 0x6741a48663178e 0x2d40018af90006 0x130c405419d8246 0x2e40ce4349897a))) (q (q (w 0x36c22284468173 0x12c44f180011182 0x23044c38000833b 0x6744408a9f073e) (w 0x75e0eb87e6833b 0x1e641fb832106ed 0x75c19f8985094a 0x286c0c38aa1114e)) (q (w 0x2b145248d810146 0x233c4ae8af9120e 0x21820cec23d033a 0x2a7c4c3432184fa) (w 0x1874460800113c6 0xdb422e43518c36 0xd444678b3109aa 0x19ec4f589870c02)))) (q (q (q (w 0xad411e8135153e 0x1fbc19089070146 0x48c33180b9033a 0x76a05cc003016a) (w 0x17143bf86e50b5a 0x18fc2b6856f0792 0x198432e8b690bde 0x1e5c3ca891d13be)) (q (w 0x307c341862f0986 0x22a4431881b11ee 0x1bbc0d08aef11fa 0x65c50d84c70402) (w 0xab414a839b047a 0x8f41558b730556 0x28c3b98a96833b 0x61c23a81d68403))) (q (q (w 0x2d24436827d0ff6 0x8f460f83bf153e 0x2612190c2c5098e 0x8c40eb84bd153a) (w 0x9f43fd8aa108ea 0xb14163823d10da 0x18bc3cf87570146 0x75e34182010642)) (q (w 0x1c144668ad917d1 0x19ec47b86010c3a 0x8c6341823d153e 0x75c13e81870ff5) (w 0x131c0cb823110da 0x1e544ef80a311e2 0xc84317879f0eae 0x29d20ebc6830402))))))))) (q (q (q (q (q (q (q (q (w 0x8c646680350c3a 0xc86676870310c5 0xc845668033152d 0x75c48342018402) (w 0x8c4100800111b6 0x2d40ce839b158a 0xc05c8aef0246 0x76c38082ba816b)) (q (w 0x6760a087ea8173 0x22b20ebc0b70891 0x295c22740938126 0x6660cc87dc8463) (w 0x149c29484e10986 0xc8620684348577 0x55423b880f119e 0x185446086410fde))) (q (q (w 0x237431c804b0c66 0x1694319435194de 0x2b41a8886106db 0x24e04988be86a3) (w 0x18e423786c51755 0x27bc522435186a2 0xe6e1a7804a86ef 0xe7e1a885190702)) (q (w 0x103440885410f6d 0x19fc25e8a89103a 0x1ffc40644478c7a 0x21b2223c4471056) (w 0x23c469288db0642 0x12c5788155088e 0x29bc1cf80fb0282 0x180c1b68a3d0006)))) (q (q (q (w 0x17fc62685b9148e 0x148a190c61506a2 0x5c427386a50ea2 0x1f843f887dd0b26) (w 0x2bc42d0867f097a 0x6721cfcb650096 0x18e423b839f0b42 0x28f4001835114de)) (q (w 0x291c30a860306da 0xc8631983210bfe 0x1a5a1a8c60d1691 0x2a7c001436d8792) (w 0x202c06e8ade873f 0x12c60fd85b6888f 0xa262c4d71a45 0xcec00145059292))) (q (q (w 0x150c35287128677 0x10e620d84388a13 0x15fa28accaf0005 0x4c1774045808a) (w 0x12d410a4533802e 0x24ac2b3421589ae 0x1b0225ac6251236 0xab40014535861e)) (q (w 0x15062f88c10855b 0x153e26884670e41 0xeaa2abca8f0005 0xd0c4cb43ab8d02) (w 0x38607080028687 0x7a22b0c1110dbd 0x14441684127824e 0x45626e811483d3))))) (q (q (q (q (w 0xa069c0d30005 0x90400142d1920e 0x159e30c866a8483 0x1fba16ac2d50a15) (w 0x2eac46788c119fa 0x1ec453245698366 0x1ae4095456d8e6e 0x9aa2b6c4c90ada)) (q (w 0xa135cacd0352 0x984001417b82f6 0x996132800284c3 0xa134c2690005) (w 0xa94001426384c6 0xaae1558002854b 0xa06dc0db0005 0x2424001425f84be))) (q (q (w 0x39612380e48adf 0xa06ec0dd0005 0x31c00140cb8196 0x33e0678002818f) (w 0xa06bc0d70005 0x185c00140e381c6 0x15fe30e80028ae7 0xa2d2c61b0005)) (q (w 0x8f400141818302 0x8fe11f8002847b 0xa0c1c1830005 0x91c0c9418d831a) (w 0x65612381948327 0xa12dc25b0005 0x268c00145ad94ea 0x171657780028b5f)))) (q (q (q (w 0xa2e5cb1f0005 0x26cc00145e9942e 0xc1618280028bdf 0x7822ffca490005) (w 0x2bec00141e1848e 0x185e3d480028c27 0xa30dc9b70005 0x24c4001461d8fbe)) (q (w 0x19165fd80028c7f 0xa324cc6b0005 0x2b6c001465b95d2 0xba617480028cd7) (w 0xa108c2470421 0x45c00146879496 0xd961b28002822f 0xa1fdc3fb0005))) (q (q (w 0xe54001468d8f4a 0x1a3e5948002872b 0xa354cc0f0005 0x91c42146c1958a) (w 0x13c627880028d8b 0xa154c2a90005 0x2fc00146cd99c2 0x1b6e1238988817f)) (q (w 0xa213c4270005 0x267c00146dd934a 0x1a8e35180028dbf 0xa188c3110005) (w 0x19ec00146eb9542 0x1a9e35380028cf7 0xa0c7c247031d 0x35a400146ef9ac6)))))) (q (q (q (q (q (w 0x1c0641f80028dfb 0xa0abc1570005 0xcc001464d8c9a 0x28e05180028067) (w 0xa0d2c1a50005 0x91c18b41898312 0xe2e123838a862f 0x263a382c9630005)) (q (w 0x259c0014711848e 0x1c864a980028e2b 0xa394cd750005 0x35c400147038e06) (w 0x8e01180028e73 0xa100c2010005 0x111c0014187830e 0x82e1058002888f))) (q (q (w 0xa123c2471aed 0xb4c001437386e6 0xe135800285a7 0x9ae46583211189) (w 0xefa3a0c68f0245 0x1d0205fc429017e 0x2fc38188d10992 0x56c0908bab102a)) (q (w 0x22fc0f7862b02be 0xefe2c78122817f 0x13da1d1c4c90745 0x18f4333890b079a) (w 0xf041e383608e83 0x18ac0af88148eb3 0x19ec26387008ebf 0x57c3f6827d10be)))) (q (q (q (w 0x2fc3af857f047a 0x187c49f8c128cf7 0x128c08c47018cfa 0x130c48f88488233) (w 0x2b5462044a38cfe 0x119c48c475f9706 0xdac4de47698832 0x11b420c8bbb013e)) (q (w 0xf741e7409f8f66 0x18f464b409f813e 0xf760c0899486d7 0x1dce32385070ce5) (w 0xdc6678837108b5 0x20623bcc29f1699 0x67c40041218242 0x1714100477d8af6))) (q (q (w 0x420685dd06a6 0x80625e84e10d06 0x5543f0819f0fe5 0x30c100844b0efa) (w 0x16541a786230d06 0x237a100c0010b12 0xd3c1008861033e 0x16242ca828d0896)) (q (w 0x2bf43fc42018002 0x25ac38181d7037e 0x240c541873b11de 0x6fe65b84bd081a) (w 0xcc12c80a91201 0xce47a88a511f2 0x297c4b5875117d1 0xb7a1a9c4bd081a))))) (q (q (q (q (w 0xb24427843500ce 0x19fc0ac89011032 0x1f5c11988f506a6 0x297c3998a930a86) (w 0x164c17c84bd081a 0xcc47781bf10d6 0x169430d403389c2 0x1fe400481d7055a)) (q (w 0x2f44804233814e 0xd4e2d286a30c36 0x8cc1a980bb15f9 0x1cec4b58449014e) (w 0xcc50e890311de 0x138425e81bf10d6 0x56c4724033881a 0x8ce01982d6837f))) (q (q (w 0x23d21a9c4c915f9 0x56c0cf88190d6e 0xcc472844b069e 0x67c13b886a833f) (w 0x321a0cfc2330ff2 0x23e40468703073e 0xcc472819f1756 0x12f40df40338402)) (q (w 0x3dc40c82ad0c2e 0x164c17c86af12d6 0x12f4592408d91de 0x67e0ac87d681ef) (w 0xab430b87130a86 0x22447281030012 0x6cc07d82f901ee 0x234477859300be)))) (q (q (q (w 0x40c30b86ae80bf 0x23d42648585011b 0x15bc00188190012 0xe07d82f90b96) (w 0x32c40c84c90119 0x5ec2c2825f014e 0x26f41cf8d8111ea 0x260c4cd82f90006)) (q (w 0x26f2001c2a9047a 0x1bcc006809b07ba 0x15c0288d350502 0x17c435899b0006) (w 0x23bc11e88a5069e 0x13b437d4003896e 0x16f437c86bb081e 0x1bd45a88b4105ee))) (q (q (w 0xa04389876d139e 0x10cc30b872d0e66 0x161431e82f90992 0x26f2006c6250a6e) (w 0x3440c856f0196 0x5ec47a825f014e 0xe4435899b073e 0x65c25b88ef114a)) (q (w 0x4d415581e50d82 0x1714480823d0066 0x274407b8432801b 0x263202fc1b30ece) (w 0x3de25e808d8cfe 0x56c4b588e50ea2 0x17c53885f5085e 0x3f402fc59305f2))))))) (q (q (q (q (q (q (w 0x26f4065825f02da 0x342e289010556 0x4d413484b711de 0x12520dfc23d0006) (w 0x9843008cc702b6 0xd3c212805f02da 0x240409a82ab01f6 0x3f411e86c10b8a)) (q (w 0xc25b88ef037e 0xe006803311b2 0x1d445d580f711c9 0xc40c84c90c2e) (w 0x240400681b30b26 0x8f409a85c50556 0xe25b88ef05f2 0x185c3a8808d05ad))) (q (q (w 0x23bc17c859306a6 0x24042ff8067096e 0x8f400187f91356 0x26f40638426801b) (w 0x34435899b02f6 0x17fc09a8067030e 0xe11e80030ff2 0x2392006c7ff1031)) (q (w 0x26ac480815f12fe 0x158202fc9bd048a 0x25c10f82b7052e 0x104417d808b0d16) (w 0x10cc17185f90be2 0x1d3c350896b1472 0x139c290875b0ea2 0x17425f80bb07de)))) (q (q (q (w 0xd8419382e28117 0x1d4c2c6896b141a 0x6bc29088f50ea2 0x24040f68c8d09aa) (w 0x2294435805d0116 0x5743eb83ef006e 0x55440c84bf0176 0x240201bc15f11ca)) (q (w 0xdc0d38c8d0ffe 0x57c0aa88e51032 0x8ac16f403780be 0x20643ff89010592) (w 0x17e0af88e502aa 0x2444b580ff11dd 0x171c29081b10ea2 0x2404688867509aa))) (q (q (w 0x9bc13987ff0c12 0x3c0ee805f05b2 0x2ec0ae87d707de 0x23940aa8819097e) (w 0x19d4480405f82be 0x14841968a10812f 0x17404b84e70116 0x85c304886b0b1a)) (q (w 0x4d413988f504ba 0x17c26387c51b02 0x1f5c40c83ef097e 0x57c0ae815511ca) (w 0xcc46c88a5006e 0xc24526403791f2 0x12f405f88ce80bf 0x874406408b884a))))) (q (q (q (q (w 0x1ce204bc15513ae 0xaa430d823d1336 0x18cc46c40bf8ae6 0x6fe4e7897881ef) (w 0x21140eec1551019 0x236c5e382b50c4a 0xc8446989ab04de 0x2bc405f859d119e)) (q (w 0x2fe07b88d90c06 0x135415582d909e1 0x29c2b9861704ca 0x3fc451816d0a42) (w 0x25ac48a86a50eaa 0xbe45a287131526 0x12c468858d07de 0xd2419088d314de))) (q (q (w 0x57455a87cf117e 0x217c2ce88cf02aa 0x12a05fc8d9017e 0x20343e784a307de) (w 0x236c46c815502ba 0x233c09780bf178e 0xb4c28240bf8b3a 0x2fe46c80bf01ef)) (q (w 0x2fe05f814b1055 0x2fc4eb84d510a5 0x10c446b412f852a 0x4bc688866d0c8e) (w 0x25c26188af074e 0x96421489d705ba 0x1f3c0aa880d017e 0x244468409782ba)))) (q (q (q (w 0x25c2c5858310be 0x9640bc88d3017e 0x9f442f40918592 0x167a04bc0910fda) (w 0x2443f680970476 0x4be2968d10812f 0x18cc31c85fd0702 0x25c46c804b069e)) (q (w 0x35469f40918122 0x1e4c240878e812f 0xf4c29940d58752 0x18642ac837b075e) (w 0x106c3058481061a 0x35606a83a90f26 0xdfc1ba806305d9 0xdec03a818e83db))) (q (q (w 0xea417689bd05e2 0x35421b830d0bd2 0x18da0c7c6190902 0x2402100c4810c32) (w 0x20d427084a3191a 0x2fc0a5881911ca 0xdec19f804d0402 0x25c2f4818f00c6)) (q (w 0x10dc0f6840307c2 0xea4240861901aa 0xcfc367418f861a 0xc34240806306f6) (w 0x3542f4818f14c2 0x134a0c7c30d0902 0xeb4201818f0726 0x25c173843703da)))))) (q (q (q (q (q (w 0x18641d4848101aa 0xa7c3844097861a 0x35413d87da81ab 0x206426f851681ab) (w 0x17643398a051202 0x7b66b98ba2831f 0x18dc46c418f831e 0x18dc47242018c32)) (q (w 0x100c30c8201031e 0x3542d381ec831f 0x63c4cc80970d06 0x39403b80a108c2) (w 0x127c2508c990052 0x100c20384d30836 0xdec1ba83e1075a 0x2862578097061a))) (q (q (w 0x128464c80310aed 0xbfc01240318836 0x25c1868d2f004b 0xc3401240d58c56) (w 0x32640148076804b 0xc340b3871102c2 0x326203bc64f012e 0xc3403780290e22)) (q (w 0x198c1b4813482cf 0xbfc3d5418f94da 0x10940c780350b42 0x29b430c805f0c1a) (w 0xc3404f849f09a6 0xcf438686370ff2 0x35405080970c32 0xe1c253834c831f)))) (q (q (q (w 0xd3403b849883db 0x8060c780a100ef 0xce4325803109a5 0x186405081ed0402) (w 0x1da018c18f01aa 0x63c05080311a16 0x193c2694031940a 0x91c305806500be)) (q (w 0x3c1c583171932 0x25c18686190062 0x107468380e48063 0xc421f84410c16) (w 0xc604b830d0c32 0x17c0328cbb002d 0x182c20d821105de 0x186421f8aad110e))) (q (q (w 0x30202fc031061a 0x14cc10882ef07ee 0xaf203bc30d083a 0x26f2050c01707ee) (w 0x1d2450280c184f6 0x25c03b8c99019a 0x17c26884cd0142 0x35ea03bc30d0062)) (q (w 0x17c266807702ce 0xe32018c30d0062 0x182c29980a10622 0x3844fc8c990872) (w 0xc3401881570c32 0x1bbc20184d280bf 0xbb41c482ef06ea 0x17c186803102ae))))) (q (q (q (q (w 0x2841fe8d4c80bf 0xc44305863e80ef 0xc3403b805e8143 0x251a02fc0310142) (w 0xc40ab80a10c1a 0x33946504077861a 0x344a06ac4290fde 0x342406a41678d06)) (q (w 0x1dc5a3837a81ab 0x28402f83930c1a 0x1de186803102ae 0x19fc01a89110cf1) (w 0x1acc5b58102831f 0x1640c785290eb6 0x1cc41bd40598ff2 0x16446c418f867e))) (q (q (w 0x16647287d710d6 0x3541a080451979 0x1764502818f00b2 0x6240c1825b0bb6) (w 0x101c03b89e50ab2 0x12bc24f8d4d07c2 0xe4c64c86ef014e 0x28402f84cb0836)) (q (w 0x1864212803102ae 0x992018c097061a 0xa5430d4045819e 0x17e488867480b3) (w 0x11fc25b80971a5d 0x211a012c0250062 0xc6495891b09be 0x2cca03bc4df0921)))) (q (q (q (w 0xfa41ad40a189ce 0x13d41c240d585ea 0x320c46c418989da 0x13e43d1418f9176) (w 0x308c36d87ea83db 0x22dc4f088ea8403 0x85e33d88d88423 0xbe42c281bf0e65)) (q (w 0x13bc11041bf81fe 0x24ac48d83c10b76 0x355456580e4843f 0x1844301823d048a) (w 0x1fdc2678bab02b6 0x27c20c813d194e 0x10411c413d88ca 0x1fb43b787b913b6))) (q (q (w 0xb1c3ee82b5027a 0x1fec33e861f0fe2 0x249c3f4413d8592 0x1fc467f858f0352) (w 0x139c16084891662 0xb1c3ee813d0fde 0x88616487fb056a 0x276c11085910129)) (q (w 0x1fbc273890b0f72 0x1fe430f867d027a 0x1f7416487fb056a 0x325209ec7f1058e) (w 0x1fbc312801f09e6 0x18d43d987f30fda 0x4f419086150c62 0x1f7416487fb056a)))))))) (q (q (q (q (q (q (w 0x29fa00fc7f1058e 0x3e43f480950b2a 0x1fe429d8619004a 0x2eaa09ec7fb0642) (w 0x14ec09e87ef01f2 0x16cc19a40f98c32 0x1f7400f80f917da 0xb1416084c7058e)) (q (w 0x29fa09ec2c9056a 0x943fc87e90b12 0x1fcc09e87ef14de 0x131c15a801f01f2) (w 0xb1c3ee82c90ff6 0x1fe430f8c88803f 0x139c31e8a6f01f3 0xad43f584bd0cfe))) (q (q (w 0xb243fd82c70fba 0x1de43ed413d803e 0x199c3db891d02b6 0x213433e861f0c7a) (w 0x1fec0518bed0b66 0xad416084c70592 0x4f43f7801f0fd6 0x4f453787f8827b)) (q (w 0x13cc1948944827b 0x1fcc31286d10fda 0x132417c86db0642 0x12c0ad80ad0fb6) (w 0x1ca2110c7f10fd6 0x24740ad87db0ef2 0x48c2c7862f0f2e 0x1fe430f867d0fd6)))) (q (q (q (w 0x8863f8863d0442 0xc843f986251911 0x19fc25e80f909ce 0x4f411087ef09ce) (w 0x1f7431e801f0fd6 0xad416482c70ff6 0x3e636e8094803f 0x4f62e4844306cd)) (q (w 0x25b2110c5851385 0x2d7c33442338a82 0x8ee04888da8473 0x2fc3158023150d) (w 0x1aa405a4023896e 0x91e25b88d1017e 0x15fc011805913e9 0x187c12388bf01b6))) (q (q (w 0x772011c0bf0476 0x8e4eb80230986 0x554269849f0ad1 0xec421280fb02be) (w 0x16601183fb0bde 0xab415281190cb5 0xfec2bf864905d6 0x46606d814b0bde)) (q (w 0x11ac06d89cd0215 0x1641ca80948477 0x35c085405982be 0x96e0e78094848f) (w 0x239212ec59513e9 0x3322134c25d0b5e 0x244433a85d50ba6 0x203c264826911ce))))) (q (q (q (q (w 0xab415580671162 0x25438a8705052a 0x14e401585cb00da 0x230406b8011048e) (w 0x9a61558304848f 0x61e13481870609 0x63446e87290079 0xf606b80fb04be)) (q (w 0x6340358223039d 0x1ca412e88dd012a 0xab4033880f0992 0x187c0b3803d052a) (w 0x11dc472818711ce 0x8c460824712ba 0x1c8a01ec15f00b2 0x163c3a38095034a))) (q (q (w 0x97a0c3c5890b2a 0xb64168418d855a 0x1ca44ae89c8834b 0x1084331861f0cfa) (w 0x69413185a511ba 0x196c460814b1a52 0x57c3a680c70482 0x34640118059007a)) (q (w 0x19ac472403d82be 0xf6011815f007a 0x86c458868f11b9 0xd1c252860b0d3e) (w 0x19f430f866317ea 0x24745d48172848f 0x1e5c14d82a10412 0x16244fa87011662)))) (q (q (q (w 0x132430f868f01da 0xdf20b9c67d0c7a 0xf540b988b100c6 0x117c252840b077a) (w 0x237c47080fb000e 0x135446084c9048e 0xdf20b9c66308c2 0x91e031846107aa)) (q (w 0x23940a581731a51 0x13436041738cd6 0x8c01e8d1902e6 0x307c394404d80b2) (w 0x28c0d7816711ba 0x19ac47286c10b8a 0x34a401e80591182 0xb44026895d0046))) (q (q (w 0x1361178094807b 0xf202cc1830129 0x87440d403d82be 0x6320b9c8bd0fb2) (w 0x165405a425d81a6 0xa5e1a780b484d3 0x17ac31082751189 0x1d4c4b589db0c5e)) (q (w 0x148a152c6830ea2 0x2332154c4d50d06 0x276c317861f0b8a 0x22b42ca82a90ea6) (w 0x34c06d83490d06 0x9a431742a9807a 0x25ac4ed842d0bd6 0x1b0215ec7510ea6)))))) (q (q (q (w 0x171439541af835e 0xb4e06380d70583 0x135415482bd0a45 0xa5c0538683012a) (w 0xf406980db0692 0x1e5c4b582748553 0x307c231862f0816 0xb4416487211692)) (q (w 0x9d60538683047a 0xb4c26d83ab1049 0x9a413a80c701ae 0x23213ac03d0046) (w 0x2d244148d4f054a 0x8f426d82d10592 0x9d417488ad0b2a 0x34c06d83490552))) (w 0x25401e80fb014e 0x275852e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,9150125539249365614623),(2,126457260597391),(3,548888),(4,9150287705672744869909),(5,17114579103),(6,74959156772281136095600671),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(15,12819038232),(17,117658012532788),(18,15369674953),(23,116561655931021),(24,124826313813710964259479574),(25,1116940542048542751),(26,139649050722388),(27,74959046060272253382598687),(28,876630),(29,123155570753564),(30,84119082680372),(31,940872817716188205041167220764),(32,13872528070710259392585),(34,9002970472558433034292),(36,113260906135695),(37,2039880),(38,1450024),(41,32038784983802034472189980),(44,125905154768936),(47,140204511707308),(51,12685000756),(59,38387859353258007407902749),(66,14315015698960621871108),(68,1843241),(69,963836846952595541),(70,1585336894333091871),(72,17114513494),(73,9187505487084370067540),(74,1376296),(75,125908377215129),(78,6235476935654773530676),(79,123709488275657),(80,115457138711701986201788447),(81,15369494580),(82,12617996332615759814681),(84,38387305919405101037404213),(85,262474421489161483201370275844),(86,2039860),(90,8120762420),(92,3910993502291873857566),(94,851250155071701023),(95,117658012811350),(96,9150242659781671559193),(97,38689980096166527360032793),(98,120407060545683),(99,84122639949876),(101,86321663205428),(103,117107988783156),(104,108205022599515166208704582),(105,86321931657268),(106,99135754568062822179741766),(107,84122639835188),(109,117108257234996),(110,86321663090740),(112,117108525670452),(113,117107988668468),(114,5756068780064155664437),(115,2393581855287655530707271991631892),(116,4501491989479634149405),(117,14647012049144898576388),(118,1693423836756500553),(121,1409171),(123,16711360564),(124,125906698272808),(127,12544240884268099248148),(138,12987084341975980826697),(139,125905423990836),(140,7933059302537370304564),(142,1004404982089474194),(144,9150598488138068492316),(145,15100485704),(147,32519593511682360183514668226457758668103193264132),(151,140204511600857),(154,1458348),(157,99135754568056224639950865),(158,479138842422789516537380431470813438640159),(159,1148541614467752146),(160,136903425990740),(164,84114653020176),(166,140203236532425),(171,972894630654926900),(178,631415919036265033522105000068),(179,139653010169977),(180,17114710182),(181,1144045712428376238),(185,5152227262496658634576409062604897),(188,1556668),(189,95119098552372),(192,92919806599220),(193,125905424130100),(195,44130736737887397350023220),(196,123315119551120690450546719),(197,114860939947745492144472141),(198,90170490781748),(199,846825948168123464490605592598),(201,1026913085091250229),(202,1026915284114505781),(204,83564897206296),(205,15235268774),(206,136903425425432),(207,136349978918928),(210,1548340),(214,8707894651365021622478),(215,15503253556),(218,38689611161288901929902100),(219,7261914757906635710466344683380773),(220,520008285837809994842040350235648829612094),(221,3449191),(222,74962182484208473156288614),(223,31133566511757490439618580),(232,139653413183653),(233,114362968047789),(234,115465033922674080648675407),(235,12544222867120810532889),(236,16711360584),(237,1769972931565568044),(238,117658012532764),(240,103915594154037),(241,12483674284),(243,4686017987458252914780),(244,140202162356383),(246,74961702855361106359713912),(247,117656402206806),(250,140203706007718),(254,15906668685),(256,954848893110493205),(258,108203214755541699262930991),(261,1409076),(262,9408970011955728621740),(263,105015374389413),(264,13135108711154585501781),(266,38689980096168726517489686),(267,136354543091798),(268,1711438235332878405),(269,127008962699471),(270,36574359943371620448706577),(271,1022577162761969762108093096006),(272,13134568225872584286281),(274,9408956492909435781240),(276,1693423836756508759),(280,38689205319407381590360086),(281,2596462901704762700083696373506068),(284,2596462902913983654075109738758166),(285,968391028141776948),(286,1466420),(287,12550823988),(288,12013690932),(291,65289927291497307614421127),(293,38387158345452511361024053),(294,1032478869355378394698168442901),(297,107598382910851810972835861),(300,2089191),(301,96768030212136),(302,90170490822708),(303,103365100077108),(304,1098981675118133300),(305,1098981675118002228),(306,1098976176620339252),(307,4722803378768113475613),(308,66527500337193),(309,116556286443604),(314,6198795141431134175284),(319,2089182),(324,130870721258093759498174490),(325,127008761372807),(326,123703179010133),(327,9372044992012438880411),(328,106390194929471084095447113),(331,13489872948),(339,12685000861),(341,12684992564),(342,12684861492),(344,15385161071558088228924),(345,35666780080896418227863572),(349,106391080512799859534331928),(351,316951037030921854098338201620),(352,657599221734555700),(360,1556532),(362,17114554527),(368,80273342496835),(370,983027758704023976658423955460),(372,689132665597231156),(373,108311694327940),(374,109411205955716),(375,116008275722372),(376,124804368744580),(379,13134550210374361784393),(382,8377363110718388754013192211447848),(384,15348267599904149045279),(385,8265145769249180598430),(389,13758963868),(397,108211478896886720404004943),(398,1026932878649892996),(399,576527280676446275),(400,2040039),(402,4722803379867558158358),(405,10267901980),(408,12618104422856248205331),(409,12027664488512367419398),(413,65289927318511755197464628),(417,567608602201826483319018039991449652920346),(418,140199545118885),(420,116558702321757),(421,1035941177416278150),(422,1035945575865442438),(424,15504007303),(427,4722803383716385824788),(428,12751806599),(434,125905088446516),(437,519972726879284735471680412102452679376927),(438,4095636590562067726380),(439,12581255988847716302879),(440,4787215710103102958647505293967497),(441,7933005268139210072116),(443,130857185968293),(448,1121519466880499864),(449,9371648620261259255829),(450,15053020595190753755202),(452,112709740839044),(454,113809252466820),(456,16711950489),(457,120406322233476),(458,1008923425862000692),(459,69823915677937673894011027),(461,2040009),(462,4686017987456910565446),(465,38690090808155065349808148),(466,115457138711701986000691247),(467,140201625723056),(469,4686017987458252840991),(474,113647439713906251845656660),(475,68010121097625910757654649),(476,126035202712812549984501805),(479,123703179157605),(480,1720444884764729423),(481,140202833797292),(483,1720444884764713031),(485,572010484829167636),(487,1013428127350202515),(488,1409180),(491,1040449725517078681),(493,1076477972109123721),(499,2089211),(502,35666890770368059739914260),(504,262470492148165809933201719312),(505,262472305979648617592566333456),(506,812155769087243837049380831240),(509,990910129816936500),(514,1360031),(522,9371959417022582866041),(523,14757800630218742456338),(529,17114578996),(532,126458199482487),(533,240188780772717486580787871764),(536,13758963885),(541,112713432170669),(542,8449599695888791535749),(546,117111478493317),(547,7822090597270244720668),(548,1531277205459083284),(551,1540282755446259734),(553,1540298698364862486),(554,12618009843414641926169),(556,14295474228),(577,977398225181523992),(578,16711950537),(579,1013420430366113945),(581,7379386750052306845749),(589,689132662241525788),(590,129661795582611912733114394),(593,4685909895568496697373),(594,76775054659769705311027358),(597,8449599695888791928980),(598,1148536666665402503),(600,130307430383805),(602,1022577162761897704514524995666),(603,1876020),(605,12987084341975846592585),(610,12618104424505784590358),(611,1564844),(621,1302580),(626,116558500888604),(628,12618144960200965808201),(629,8117540287059971874949),(635,2150173131189928875084353894891550),(637,17114603739),(640,572010485164728380),(641,116558500995165),(642,16711876660),(644,17282012708762051217952512947041632273),(645,140202430939295),(647,12987084358469326340127),(649,9372008965415449804976),(650,1121499673254854708),(651,572010485298667549),(654,851250155071701079),(658,72241804197143180798927044),(666,569517707961699957207395778693),(670,15436906723),(677,125354594041884),(679,7933059331129169125523),(680,1040449724912705683),(681,115457138711701986202017839),(683,1098981675117879348),(686,129757741613220),(689,130857387319462),(691,8523427206229543993549),(693,7424248318090267605799171332358214),(694,4722749321825266860044),(698,15200585535083281694728),(701,8486403079601895841820),(703,16443416628),(704,1022608294040702414950687760406),(717,59485508650031222213458178638443257922),(719,17114300585),(721,69823399128566814393819289),(722,16443547700),(726,134153036398644),(731,130307430383788),(736,981902929958609095),(737,1648378493358686254),(738,2089012),(741,103363288014900),(744,1148544913740849359),(747,1144045712428351662),(756,7969952822025031721012),(761,125907840344240),(763,122060287959187),(765,15385134061506068627506),(777,136347495333918),(779,1032498816114906718314271637556),(781,134153036267572),(782,8412688192242478899252),(792,16711868629),(800,3557105689),(802,959348643239198748),(806,117110606028852),(809,1040455222470844551),(813,968358592548855860),(821,136903627317300),(822,17114579116),(834,689103525250506773),(835,968391031362986036),(836,1711437685510209596),(838,1031417233669251124),(839,316949224416987208447768993844),(840,1842008532686258180),(841,31133566511758590756855830),(842,1878051627853185044),(843,4095636594410358423596),(844,38689020811416653380485140),(845,3547445),(846,140203236532443),(847,127008761307337),(850,126034354072506568654004260),(851,532373459644927459483718492212),(852,36574359929860822372261940),(853,572016532814282837),(856,257515709381291290243394338824),(857,3547417),(858,3416349),(860,3547421),(862,3547423),(863,12752224431),(864,1359924),(866,8264825944947502260245),(867,9150346253019401756792),(868,8376892688969767052955846304800777),(869,3350823),(870,125905423892532),(872,16711950551),(873,3547433),(874,1148543261990060189),(875,11812053073),(876,1783483730447679532),(877,702645110458195989),(879,1098981673708707892),(880,9408879935014238273736),(881,14352044320389790793794),(882,14499618272979467206722),(883,14794766178158820032578),(884,3416373),(885,959370086669557812),(886,14093889002893308969022),(888,968354193227153503),(891,3350841),(892,14942340130748496445506),(893,124826092304153396034289690),(894,1126034062429536308),(895,11695713173775615361090),(899,3252551),(900,4722852924961889845308),(901,6442696728),(903,1585336894333108309),(907,124830114018640431512559703),(908,136349642825769),(909,126035018123768025208995866),(910,2150158270771006118226982751887364),(911,14610298737421724516418),(913,1026900988382969956),(914,900800198816596040),(915,954843394345042004),(916,316949224416987204598672818205),(917,1143994578694602878),(919,139654620700759),(922,13208413752811003355174),(926,140202632265900),(928,4259616578595100560417691686305458970920730654),(930,963850593599782998),(931,1035908187637710950),(932,684627416702812184),(933,8486470664937689784454),(934,1008886589873487968),(939,3514721),(940,945885326617256917072301596680),(942,657604719426961424),(943,2190757759856118276640972260999188),(944,140203705876652),(945,3449189),(946,1697927436450889788),(948,1148536116775346377),(949,123706870644869),(952,3481959),(953,140203706245335),(955,32947139744644019507281964),(956,14020102023847476633629),(957,269902968788186869195566759980),(960,3006791),(965,123709488226505),(966,15237560108916392214578),(968,16711753881),(969,950370032562618505),(972,1144037465621373086),(973,1144045712428294318),(974,3088743),(977,1117012568181407864),(981,17114218668),(994,1892524),(1002,8486403073003550941265),(1010,1878071420136366157),(1011,972895726811005060),(1023,572010482547023901),(1027,9371972920119111884869),(1035,945889557894546081318667804697),(1038,1720444884026662999),(1042,711649014467035166),(1058,38387748641266716813729821),(1060,1711437683899146269),(1061,1878058225996832845),(1065,4464580493531580956732),(1068,9371972920119112179817),(1074,4686017986908497043529),(1075,7822320286348798533641),(1076,8265082710607389065369),(1080,8412616104406569263134),(1092,8412670170691841892436),(1094,1013430876934693071),(1096,12618104421206980812825),(1102,74960817064825511073480744),(1104,1148538315999994054),(1109,31133049971391631775154196),(1113,1035953272043544681),(1116,1585337444088922189),(1124,14020102023847946395693),(1137,1008926177124515936),(1142,386578382959305066761281567924922548912145),(1145,126034354072502719557697556),(1149,1711437685510209628),(1151,314470321470415540720478142508),(1153,12618036868861838114889),(1154,12618036870511105556559),(1157,14093889002893308837950),(1158,12618104422856248696854),(1160,17114325164),(1161,1022577162761893200915098951753),(1162,3416421),(1163,4722902464557925236796),(1165,3383639),(1166,3416445),(1168,38690127719664211100139600),(1169,4722915981404322644060),(1170,4722915977556031946829),(1172,1540282755446104086),(1173,3383679),(1177,108203214782563847118823494),(1179,977365239832674376),(1180,65894427067769522454855813),(1184,40545997678425939389197684878613880980),(1187,109413353537668),(1189,689120568419278935),(1190,316948316947827721182829494294),(1191,3137889),(1192,38690312196112147450298430),(1194,12027736547755672788998),(1195,16711876821),(1196,977365238222061640),(1197,4722897960958096498710),(1199,314472436684757990846494875668),(1200,140204511649982),(1202,17114120351),(1204,17114218655),(1205,3416405),(1207,1004404982089482395),(1208,316948316947827721182829494342),(1209,1693423287000694881),(1210,1040450275608510665),(1212,13134550211474074664996),(1213,257519336601526065335468851208),(1214,968384434159108228),(1215,74959046091816693838290975),(1219,8486529217774857560160),(1222,12987084358469326438431),(1224,7379386762146062336052),(1225,9150274193224595308596),(1227,262470492037476332793191841836),(1228,1008889887535661109),(1230,1103491867922202676),(1235,1458239),(1237,2089138),(1242,16443228326),(1244,68916741666347340694356100),(1245,127004734201991),(1246,1116972980930379896),(1247,108203546823956623799140390),(1248,977365239832690760),(1249,107598382910852910686052425),(1250,38689205310396333575143444),(1251,7969952819276588228755),(1253,7748786679394007250475964538011726),(1255,3481957),(1256,3514709),(1258,116558500986964),(1259,117658012614742),(1260,11342741640),(1262,1035945576267300947),(1263,3383655),(1265,8412724196295184293984),(1270,129757473218736),(1273,11342758024),(1274,572023680109609020),(1277,316949223789779896643116245065),(1278,118757524570133),(1281,972894631259349128),(1283,274854729019115366590001463342),(1285,3137879),(1287,140203034804381),(1292,2040021),(1295,4722915975356807348284),(1296,4722915975356673032252),(1297,13208332683068834390054),(1298,103367843513964111937658905),(1299,1144051204818452576),(1301,4722915975356807028765),(1302,106390195064580722184020041),(1304,3813528799070654743725735785775196),(1306,3514711),(1308,12544222866021097578525),(1311,12618036865012607426579),(1319,130855776870576),(1321,3514697),(1322,15973613741),(1324,9002984003701568995476),(1326,4204022622071227701916506236163410933364367430),(1327,12544240884268099321929),(1331,38386973855493776128655380),(1335,2040037),(1342,1117016410699833429),(1343,4686017987458252652575),(1345,31133566520768538924982345),(1350,267426484283635815526437519368),(1353,3481929),(1354,14093889002891697963059),(1363,292182262422703458124738830358),(1370,16711852185),(1371,136354877857879),(1373,15973589168),(1374,102762421323924269040902169),(1376,995412629462950021),(1379,1531271707766267924),(1383,1531270608053313556),(1385,12581147876616525348872),(1387,1607855443903610940),(1390,123709488251078),(1392,118761685827731),(1394,136354542321692),(1397,140204511600855),(1400,1458335),(1406,136349710483484),(1407,124825428261900238379884582),(1408,1531277205727518788),(1409,13356122247),(1411,1013428676904648840),(1416,85837127803408787481796628),(1418,2089209),(1419,972894623742074901),(1421,13208364209366677250121),(1429,1148544913874747564),(1430,140204511650014),(1431,17114218662),(1432,572023680109625406),(1433,115457138711701986000461855),(1434,123709958054101),(1437,3137817),(1440,7261914762440218286556985017573444),(1444,15503605895),(1445,886400735498763035596462563366),(1448,108203214782563847118823462),(1451,1148541614534877394),(1452,1585337444088782921),(1453,5608467797629438206005),(1454,2150170653798176453410861072367660),(1456,544992185599828041),(1457,1585337444088848464),(1460,1711438233319464989),(1463,888872384004896720123672952885),(1465,11946786982),(1468,38690090871215908446765136),(1469,1117019711852445749),(1470,8486484173537817460935),(1472,140203236393136),(1473,13134568226422474448964),(1474,17114300592),(1476,140203236507838),(1479,905332389907144840),(1481,108312969494662),(1482,99135754568056224505602065),(1484,12618036865013211799574),(1486,140203236311206),(1496,12617908399),(1499,69521536649080877033783430),(1501,972895731106521223),(1502,1531279404750774345),(1503,17114652849),(1504,99135754586070623149301765),(1505,1121515609998917656),(1509,11811676221),(1510,8523368657784785150088),(1511,1117012568382709880),(1512,136904097587413),(1513,604183655912936430039030988932),(1514,15973802150),(1519,572010485164507167),(1520,9371954918371362455710),(1521,316951037030921850248503730201),(1522,948297737204764109415035224100),(1524,1585337444088922197),(1526,1523889),(1527,7822068058931142991945),(1530,1040450275608510599),(1531,1873550777609060432),(1534,968391028141875336),(1536,262470492037476332790507159556),(1540,115457138711704185628008527),(1544,316951037953367154071282892892),(1545,14093889002893308969054),(1546,140204511314095),(1549,77077507502623844480827526),(1551,139653412757623),(1556,140203236540614),(1557,12102005421855090442248),(1558,1896085819988295784),(1561,12617908396),(1562,1697927434773184604),(1563,12987084341976450539537),(1566,4464580493531580637213),(1571,15975150612950527803412),(1572,972875386315767943),(1573,8296352310013454361379438493581316),(1575,1585337444088922141),(1577,1728702),(1579,990909029500002437),(1585,69521204589670402100879494),(1586,12618144951404268347417),(1590,1148515767353024535),(1591,14093889002891698167870),(1592,12544240880419607224340),(1593,1616842849465696276),(1594,118761685950662),(1596,316948316947827721182829314070),(1597,12544222866020157857817),(1598,4543774787472882829974632513241224),(1599,83569326497816),(1600,8117540287063193264261),(1604,316951037953367146924255969342),(1605,140202833731774),(1606,2089126),(1607,316944085707450052334827216904),(1613,8523409190731657060485),(1614,16711868569),(1615,17114456223),(1617,4464643547774856110160),(1619,118761685926095),(1620,9002984002601856114836),(1626,2251609936497299083896645445173292),(1635,972895731106242695),(1637,1035941177416278183),(1638,140201759989950),(1640,118761685328007),(1642,106390195064580722184085584),(1643,1360019),(1651,586815014419263926450411569160),(1659,954875284611965065),(1662,122060220833945),(1663,8486529178192438960152),(1665,14020102023848550432813),(1672,17114808542),(1675,1031444175731146949),(1679,140203236565190),(1680,1008928926440464542),(1684,10268442652),(1685,12618144968447303016470),(1686,8265100695865148883040),(1690,9150485859658302169097),(1692,1071986468787429552),(1693,954846692007116853),(1696,14094456456996113440862),(1697,115457138711697587953852447),(1699,9371981927318366920809),(1701,8486403077402872586264),(1706,972894631259168916),(1707,123314344747336098625716290),(1708,118207835963539),(1710,8191327264453851922564),(1712,73752777022235678772707524),(1714,15975416329177034686484),(1715,8449266384980709154841),(1718,1022439175633936537),(1724,120411020517535),(1728,1425580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755770 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a415a8a7f1199 0xa9626d82d10592 0x11ac20c81551281 0x9a4152857f07f6) (w 0x2fbc5bc42a58a32 0x252154c68302ba 0x1744bd42a5854a 0x1f6440385eb07de)) (q (w 0x20ba15ec4bd02e6 0xaf430f83ab0d52 0x209c1d588bc857b 0x28c0aa815d057a) (w 0x9a42e2814b05a2 0x8c14b8275054a 0xcea051c095007a 0x9a606d846b0476))) (q (q (w 0x1b340c0897d1371 0xdcc23a807513b2 0xa964ec80a284eb 0x28c152817b0415) (w 0xfbc35287cc8417 0x163c0208b790f2e 0x2f42738a30854b 0x1ff410e87c2817b)) (q (w 0x18f405e8871104e 0x323c3ec40bd8c3e 0x233445e8859100e 0x4140b38117017a) (w 0x9d411781550296 0x1c40278519072a 0xf405185c50416 0x28c1ca85030046)))) (q (q (q (w 0x73a051c03d0a32 0x2f634681830d8e 0xe5446580030c25 0x9d405688bb0a32) (w 0x14641ca80a30046 0x185c5fb4105807a 0x45e2c983ef05f2 0x28c480867f0079)) (q (w 0x46611d8118839f 0x82e05184b711dd 0x22ec23a806d0215 0x232c0a588350006) (w 0x28c01181a504d2 0x25f422f400381ae 0x2712036c8bb1382 0x98211dc2f907de))) (q (q (w 0x8ec03686010c1e 0x206405380c7097e 0x232c01e825d04be 0x1b605180230232) (w 0x25f40a582470949 0x12fc11d88bb1382 0x34c0638819137a 0x232c01e8519014e)) (q (w 0xc3eb80230232 0x8ee10580a3039e 0x270440c84bf022d 0x20d4273810b02aa) (w 0x25401e823b0296 0x1f5c01181191196 0x41405189010006 0x12fc57e41178416))))) (q (q (q (q (w 0x164c17c85088477 0x52c4b7845c848f 0x5544de84210cb6 0x91c45d89c100c6) (w 0x5b40c881df022e 0x232c11d809500da 0x8c0e780030232 0xf4082820b0a7e)) (q (w 0x5740d280a30fae 0xe2e280230cd6 0x4c41e482090685 0x20d43a881eb056e) (w 0x25344b88501124a 0x2fa43558c891822 0x12f445288f90296 0x137c31e872f081a))) (q (q (w 0x137c59840239202 0x17f43048262807b 0x57415280b480db 0x1a0c001862302da) (w 0x20bc01980b48147 0xd2405188c30296 0x167c4f140338006 0xc01988c10002)) (q (w 0x145412f815f02aa 0xce13185a50dd6 0x1e8a051cbed1709 0x19d469084a907be) (w 0x77c16182930e7a 0x112c28a814b0146 0x8f40af806d0006 0x1b411e803280db)))) (q (q (q (w 0x23bc33f80228067 0x8e47289011196 0x8f4375848d0215 0x1ea036c0030896) (w 0x8f4624813502f6 0x1b4084825f0056 0x19fc644406d82ba 0x3dc03640a38c7a)) (q (w 0x1bac2d2802280db 0xd3c11e861b016a 0xcc03687910006 0x61c392402382be) (w 0x13bc1e08a5c8067 0x8a036c7951256 0xf2c4804023834a 0x2d447289930b8a))) (q (q (w 0x76401180a70006 0xd3c084c15f020b 0x171403b88cc822f 0x3ec00389930b12) (w 0x230408b89910936 0xc0af802301b6 0x45e01180db0282 0x240a08cc34914cd)) (q (w 0x351c00041919296 0x8bc05e41a59202 0x16242c2809511de 0x2f608480f70b1a) (w 0x40e7c14b1069 0x246c48184e1017a 0x8c05384490e5a 0x3dc0018117081a)))))) (q (q (q (q (q (w 0x2d8447240bd8212 0x45c07b8109017a 0x23a205ec00302be 0x27640e681830356) (w 0x25403080bd045e 0x35c2c78595030e 0x25207bc023018e 0x3dc082406180c2)) (q (w 0x41207bc003051a 0x2392082c519069e 0x35c4de81050ca6 0x3dc47a8023018e) (w 0xd5428f4105817a 0x42608c84df0cfe 0x239408482591201 0x2b1c4b5875102be))) (q (q (w 0x23d426481051176 0x34c05380f71032 0xc05e802301b6 0x2f40d788f481a7) (w 0x8c06380d7137a 0xe00180d30002 0xc17481af1189 0xe05e802301b6)) (q (w 0x8c00181070a09 0x10ac0ae87d48007 0xbe40a5883109c2 0xd3c1908a6f11d2) (w 0x8e00180bb0992 0x8c05ec39111bd 0x55440940238642 0x8e0ec83210046)))) (q (q (q (w 0x2a0c063c4d504fd 0x240a069ca6f0a96 0x2b3c396891b018e 0x12f406980c78176) (w 0x764011840d0006 0x1034063800281a7 0x34c69481d90046 0x2a0c53788108047)) (q (w 0x204c404881b09be 0x12f401181550642 0x642063c7911a52 0x246c51380bd081a) (w 0xc840ec8ac70e5a 0x31c00180bb0046 0x166c2d489c2817b 0x29bc26b88f10b0a))) (q (q (w 0x3ec00381d91206 0x241439989cf13be 0x27443d7884911ee 0x1cb448d80230642) (w 0x103400180c71472 0x139c2514023817a 0x31e0b88246817b 0x18ac0118c9d017d)) (q (w 0x1982011cab50282 0x1f9a069c29f0986 0x16cc2f140d7895a 0x131c16282db0f36) (w 0x102421f831d04e6 0x329c3cc897d17c2 0x35c22e8cc718ea 0x2ff43f3815f02ba))))) (q (q (q (q (w 0x251c63a40d78296 0x1f9c5fa80d70c06 0x30dc3e040d797fa 0x4160e5809481ef) (w 0x293a083c9f30129 0x347c2e386e1177e 0x17443028b2c8213 0x333447141178a1a)) (q (w 0x191c5df8abb1702 0x4662e382c90cea 0x1faa0a0c22b03fd 0x11d43f34183851a) (w 0x6ae32284468323 0x159a0d7c6850005 0xb2c35f41cb870e 0x7ae311804083b3))) (q (q (w 0x2eda105c2cb1829 0x189c1d2422b813e 0x8ee11e8b72845f 0x232123c6270aa5) (w 0x165c3bb408d8986 0x9a617586a684bb 0x1dea13ac599140d 0x160c2b542938b2e)) (q (w 0xaf625e83f2854b 0xbf210fc32f043d 0x1a0448942c38c52 0x884328824c8597) (w 0x27429b86290d26 0x1dc454981b7012a 0xd3c29f82110e7e 0x1cec48a89791156)))) (q (q (q (w 0xbe42c2840d1732 0x6de1138094813b 0x2520bec17d0129 0x88c04a417b82f6) (w 0x88e11680948423 0x2520e1c1c30129 0x1cc04a407180e2 0x1d603a809480e7)) (q (w 0x252035c06b0129 0x19404a406980d2 0x6060c0809480cb 0x2520d0c1a10129) (w 0x6a404a41a38346 0x5fe0bf80948353 0x2520c2c1850129 0x71404a406f80de))) (q (q (w 0x69e0d38094838b 0x2520e4c1c90129 0x73404a41c7838e 0x6c60d981b0812b) (w 0x1ea0c9c1b30325 0x18941b5407b8366 0x1b6311806c8367 0x157a0e6c4710fcd)) (q (w 0x1d22113c5a500b2 0x29bc4de422d9ace 0xb4e0d4857c849b 0xb4c3a38c3501d9) (w 0x238c26a84bd0d06 0x11c423187250e4e 0xbc43f3847508d6 0xe4c1c482ef05da))))))) (q (q (q (q (q (q (w 0xb5e126822d071a 0xb5c16dc2790005 0xdea116c24d045a 0xb5e23a824d80ea) (w 0x1d1a171c27b0169 0x1cc5c742e785a6 0xb5c171874885d3 0xb5e17682eb0e4a)) (q (w 0x3b617880ed05cd 0x6a17dc6190abd 0x1a0c13382fd82aa 0xde424383e10e9a) (w 0x1c8c392822700ea 0xbc417585830b12 0x21a217fc72705da 0xe341c4848108fa))) (q (q (w 0xc260af874c860b 0x1e540f5830d8d06 0x1c943a28a2313be 0x179c182824d0fce) (w 0xbb439182eb03ee 0x288a0e1c1c3032e 0x65400143058f3a 0x12041bd41c38386)) (q (w 0x70c0d487468623 0x16e43b0431782fe 0x277c3448571006a 0x18843cb8795123a) (w 0xc9c1868228864f 0x169c0aa801b053e 0x1d140d682270652 0x1d1c3a581c30b12)))) (q (q (q (w 0xbc418b81a90342 0x65c212838d0726 0xbb40e283110e4a 0x2ad44de41ad85d6) (w 0x28644de41ad835a 0x17a40c9824c8387 0x1d120e2c0970902 0x64c2c182d70002)) (q (w 0x162c17f41938e46 0x64c11687450002 0xbb40e28727069e 0x1d1c00182eb05de) (w 0x64e17882ed1852 0x17f42d985d900bd 0x1d42af855d06f2 0xbac2c1858b0e46))) (q (q (w 0xbc41768c290e8e 0x6443a2405f8326 0x93202fc05f0002 0x1c9c24085e904f2) (w 0xbb417782eb00be 0x646164817880bf 0x288c2dc819702d1 0x15943a587451636)) (q (w 0x1624317879513be 0x17c39286830c42 0x130c384405f8e9a 0x1a0c1f782fd053e) (w 0x1c43ae815f0e9a 0x6b42d3804d012a 0x186417d87250ab2 0x5a617882eb004a))))) (q (q (q (q (w 0xbc402f8c290e8d 0x1bc43a2419385da 0x15e42dc881d0cca 0x6b631e82ed05e2) (w 0x1cac432874b0e89 0xd3c28c874700be 0x6b202fc1690e46 0x187c02087951256)) (q (w 0x1c8c02f81930e56 0x17e341851902d2 0xc220b4c4810499 0xbb40b4872500be) (w 0x8743ae405f85d6 0x57c0ae801b0e9a 0x9e402f416982aa 0x7341db405f8006))) (q (q (w 0x95407f41938e9a 0x12f44b586a50562 0x1e5c07641ad85f2 0x8b4391858f035a) (w 0x3b634182ed05ae 0x1d1400082ff05cd 0x17c39382f101da 0x64c16d82ed0006)) (q (w 0x17c1c48393071a 0x35606a859a80bf 0x17e02f80231379 0x3b602f82770e91) (w 0xbc42e382ed0af1 0x17c5ad41938e56 0x169c61585e6838b 0x1d7c549804f039b)))) (q (q (q (w 0x5b4127873304b6 0x1d3425e81bf01fe 0x12c237858505f2 0x1d2405b8639009a) (w 0x3b4116872300be 0x7144de83210e8e 0x13c0e6822081db 0x1c9a0e6c25b139e)) (q (w 0x9ca076c0ed0c62 0x3b4060421d8352 0x70a060c05f0e92 0x3b602f874904f6) (w 0x29bc391858501cd 0x1d240768727016e 0x12c194862900be 0x3043a283210e8e))) (q (q (w 0x2b4060c1c5137a 0x14ac6ae40e7937a 0x15fc20c8465087e 0x2b72076c0c105d6) (w 0x2a4c1af832305de 0x2c426484330e66 0x56c3ae801b00b6 0xbe41a7803302c2)) (q (w 0x1c8c17180ed0e4e 0x1d24073827d044e 0xbac17880c100be 0xce06084da8037) (w 0x30ca076c63b0ec9 0x1342bf826102f6 0x108a0e1c0c1047a 0x2f7c429872b09aa)))))) (q (q (q (q (q (w 0x9f40c381c3052a 0x1c9c019882505c6 0x6c3a680c104d2 0xce02f874901ce) (w 0x188430f81930e8d 0x9f411387230d52 0x1d2417882eb05c6 0x1d3407380c100be)) (q (w 0xb4a00dc0330036 0x1e22019c2f105da 0x166c15284131896 0x246c51f832913be) (w 0x1d340a88824830f 0xc6c0c38865144a 0x294c17b83611782 0x245448d89df0d92))) (q (q (w 0xb843cb87950f3e 0xca439185370b1e 0xb8c13e80330e8e 0x1d14073805f0e92) (w 0x19f416040338036 0x1c8c171803303d6 0x39c060805f0e92 0x89a019c01b0e8a)) (q (w 0xbc4060803304fa 0x39c02f874905d6 0x61e19482c28067 0xac00dccd70035) (w 0x6e035801a8387 0x414136817d098d 0x89e0d38032838b 0x8b640c80091621)))) (q (q (q (w 0x93619080230fe5 0x78a127c1b704b5 0x14d212ac1b70422 0xca134c00f0902) (w 0xbe43af42a599ae 0xca405242b18992 0x7b2160c8bb11b2 0x6a459741ed89fa)) (q (w 0xb5e20c8d608587 0xffc2d8804d0bcd 0x636070818c85c3 0x9c415a860d0371) (w 0x24ac48d81a904e6 0x42c06c89d48373 0x18406b42e780d6 0xbb60d3827285d7))) (q (q (w 0x3202177c9d50fd5 0x13340b242f19582 0x5963b482f11142 0x239217dc95711c9) (w 0xbf600182790046 0x171c17fc1a917a9 0xc364be8c748613 0x3232111c22304b5)) (q (w 0xd140ca4311834e 0xc6e6318c74862f 0x106421282e701ad 0xc6618c8a5885cf) (w 0x10640078cd101ad 0x3c20c82ea81af 0x78c12181c485d7 0x4140db8211032a))))) (q (q (q (q (w 0x42a082c1a9012a 0x71608381a71a5a 0xc6a193c3d91995 0x6a400d431b8832) (w 0x9bc10981b0865b 0x252109c24519ae 0x83e1398271041e 0x90c13981a103c5)) (q (w 0x39a197c7ab1222 0x25a44b28245034e 0x1b2c4a58186866b 0xca4274839d070a) (w 0x87c48d88e11126 0x188c33e862f0f2a 0x71219cc02311ca 0xce4458895900ea))) (q (q (w 0x8c47280011182 0x57403d810a838b 0xc13c81c480f7 0xa0e2c02311ca) (w 0x2b1c4e887af0ef2 0x8c472863d0cfa 0x2ec02c83648673 0x25c4608339014e)) (q (w 0x15944c385891162 0x8c47281c50b16 0x6a4360403b8076 0x1f140db8094838b) (w 0xce601d88df0352 0xce4030806b0549 0xb6c01d88df0352 0x1b0201dc02311ca)))) (q (q (q (w 0x6a404a42a5834e 0xec08c88e685b7 0x96c03581688233 0xcbc4d581f3048a) (w 0x42a0b4c3110c46 0x5a4458895900ea 0xc4402681791a5a 0x261c00088c104f2)) (q (w 0xec473802311ca 0x5a40bc43398006 0x22c42c48279009a 0x239c01188e5012e) (w 0xce446f80030076 0x6bc264869882d3 0x230414a880f02da 0x1340bc815504b6))) (q (q (w 0x18b44588075012e 0xb2446f8589130e 0x5a446040978006 0xbf416480970002) (w 0x5a612289aa812f 0xec4738119012d 0x41a04bc02311ca 0x2d7208cc1a700ca)) (q (w 0x199c4998c13040a 0x18f4312853711fe 0x16ac0ba854c835f 0xa742d58ad702eb) (w 0x1d34035825a840b 0x78c0f982790622 0x1824121820b17da 0xbf600181691356)))))))) (q (q (q (q (q (q (q (w 0x9f40d043399332 0xce415580670476 0xbf60c882fd0fde 0xaac03381a10475) (w 0x59e17e81668477 0x82c33a85c70361 0xb2413989ab0c12 0x82e0bd81c88363)) (q (w 0x7d62e781a103e9 0xcba0ecc1e103b1 0x1a0c0b342ab83e6 0x2b8419385f682cf) (w 0x16cc0db85e6864f 0x16602c855c836f 0x4a40108113024d 0x25e45c186550256))) (q (q (w 0x277c54989cf1682 0x1cdc39687330d72 0xbda010c5370866 0x2af43998021139e) (w 0x162010c5370162 0x83202ccd170b62 0x49e2e38b8114aa 0x6400b80130065)) (q (w 0x2e0455d83f90027 0x2242e3869d009a 0x6613c804c802f 0x31ca106c15f02cd) (w 0x1f6c36d87350992 0x9ec3f587f30fe2 0x14c40cb83bb05e6 0x7e42dc8b5704da)))) (q (q (q (w 0x19e430386090b6a 0xffc27f8aeb0786 0x322c00982e1041a 0xbce0b384fb0592) (w 0xbcc0f7828d1a75 0x59c16482df02b6 0x6600c8279041a 0x39612280e51aa9)) (q (w 0x7e41dd831504de 0x56c1ff832f0b6a 0x133c0af827f0a5a 0x13ec1648c8b0026) (w 0x171400c82df02ce 0x9ec3f940198592 0x171413c801883df 0x64044804c8033))) (q (q (w 0x5e0b3801702ce 0x6600b867d1a8d 0x22f213fc67d1199 0x1fea179c0170cfa) (w 0x83413d82f78cfa 0x5ec263420d802e 0x13411d82df0b5a 0x23c44038020862b)) (q (w 0x132413e823b01f2 0xbdc00c8c1f04fe 0x23f445482f30006 0x20dc0ad881b11ee) (w 0x19f4106816702a2 0xd640e34019802e 0x9f401981a10043 0xb7403380e3019e))))) (q (q (q (q (w 0xd4130826505b2 0x19f400c84250afe 0x834001823d05ee 0x22410681c5002e) (w 0x48c0b3401782ce 0x30200bc017069e 0x96a00cc06100d6 0x89a030c1f103ee)) (q (w 0x62035c20f02fa 0x25c46740c1848a 0x33e0d5825e812f 0x59e00b80bb0745) (w 0x1ae197806b04b5 0xc0d5c1690032 0x7d415341c5809a 0x1f6c0e3c2c90322))) (q (q (w 0x16240b3827b03e3 0x7be0e285c503de 0x7140f782e30fd1 0x7be0b381f0838b) (w 0xd2413d82a90fd5 0xb240c881f5054e 0x22b446285890c42 0x642106c1c51182)) (q (w 0x34ea106c20d0476 0x7160e2820d02be 0x83610684ff0846 0x352a107c5891161) (w 0x169418a422784f6 0x83404880011166 0xc141da4261838a 0x2cbc07c81971186)))) (q (q (q (w 0x22fc00b823d0476 0x83413088ad118a 0x94422440f9838a 0x8360b387da838b) (w 0x16cc12d83710ab9 0x141c20f866d02fe 0x1341d385f30026 0x142c21d801284c3)) (q (w 0x7a61d382cd03d2 0x1ae03a816900d5 0x9840358cff03dd 0xaac12d41ef809a) (w 0x19b213fc04d00ea 0x99c26a83e1036e 0x7c467f87ef06ae 0x244000827f0db6))) (q (q (w 0xa9c07c801703de 0x246164819103ea 0x1cc04c81fd0bcd 0x9840478163080e) (w 0x6de02683a703d2 0xd3c091827b0121 0x9fc3f5409181f2 0x3e4048819104f6)) (q (w 0x1fba048c0f9052e 0xcb408340f9812e 0x7a629d828b0352 0x4a0f7c3090121) (w 0x181409385d107fe 0x49e34e84ff165a 0x171c3b981170025 0x1940378192822f)))))) (q (q (q (q (q (w 0x171c55d81168327 0x9541054117809a 0x6a413682cf1222 0x2d6409e41f5847a) (w 0x7bc13c82d0827b 0xc3f841ef8592 0x6c46298bba83fb 0x61412d420b8592)) (q (w 0x25f44e385c084ab 0x1da423382f102ca 0x50c00a811a82cb 0x89a002c0050696) (w 0x16cc0bf855b1ada 0x19b40f788b30c32 0x9413d8cfe802b 0x10f200ac01503de))) (q (q (w 0x130c07640df81be 0x7c43178d11053e 0x9ec00b87f30c42 0x45c17e81ef19fa) (w 0x7bc67e801481db 0x56211811701da 0x52034c0690131 0x560f78419027e)) (q (w 0x1204cc6190631 0x19b40ef8463028e 0x17345c48d110c8e 0x52002c2c90cf2) (w 0x17a00ac42304f2 0x13fc17e405f81b2 0xc243a540ed802a 0x7c46a58c3c8237)))) (q (q (q (w 0x45c08d80ed04f6 0x5426a81ef0622 0x36c65440ed869e 0x36e2bf841908d6) (w 0x14f437e867105a1 0x4c20c805903ea 0x15fc00a850d0a0e 0x171413c81ef01da)) (q (w 0x46c03a8a0280b3 0x4c0f7846b05d6 0x3b600a850d0a0e 0xdd4039816502c5) (w 0x119c18383fd1406 0x13fc0f780ed0fd2 0x143428380130a22 0x1ce13c8059002a))) (q (q (w 0x1a1c18381570619 0x1cc06d87e908ce 0x1434283801303de 0x2d413d8059002a) (w 0x2324149401580b2 0xb1c176405991f6 0x36e66b801880e7 0x307c076c1a9020e)) (q (w 0x1f6208dcca3002a 0x5408d83ef02a6 0xfbc1f182bc8237 0x1fea09fc5270a46) (w 0x46e00a88cd0236 0x5220a1c61f1945 0x139c08f814307de 0x5260a387dc8287))))) (q (q (q (q (w 0x50e08d84e70286 0x50c09fcd41027d 0x1e544958007002a 0x187c317879f0eae) (w 0x20a20a1c0170236 0x55e3f584e7028a 0x149c1f781530f99 0x1d5c0a187eb02ae)) (q (w 0x46c30f862f0f3e 0x209a08dc27b002e 0x5445e84e7028a 0x1e7c3ab8be90fd2) (w 0x22f400b861f0c5e 0x46c456827b002a 0x540b3881a8237 0x1d5c1a485288287))) (q (q (w 0x51600b89730f3e 0x1620a9c8490ff9 0x247400b863d035a 0x136427189730f2e) (w 0x12ec00381450a36 0x5c4b9879f0eae 0x1d5c09f811b0286 0x25cc3ca879f1256)) (q (w 0x5c00381430c3e 0x16613d811b002a 0x18bc3cb891d1091 0x5446680170c3e) (w 0x16608d80591016 0x16445681671011 0x5fc12d40598236 0x1fec0f488588237)))) (q (q (q (w 0x20c209fc0151a8e 0x209c2c4887103d2 0x504017855c8287 0x722017c5b302fe) (w 0x1340d482db0386 0x50600f8d4b05da 0x51613d805902aa 0x5b457880c104b5)) (q (w 0x1ffc14f86990286 0x5c2bd84bf0176 0x36c16d40c1809a 0x50402680c10352) (w 0x9ec02c8145027e 0x23140f48d3a8183 0x30445688890b12 0x19043df405980b2))) (q (q (w 0x23fc6a189968183 0x2e610480b881b7 0x4fe10d81cb0f45 0x12f40a0c6410fdd) (w 0x51613b8bc28287 0x18e40a084bd0896 0x4408e812c82af 0x96c03c8029004e)) (q (w 0x77c15781d1034e 0x460ac813504e2 0xc842578349028e 0x18cc301804d0cc6) (w 0x51c0268010804f 0x9c46084c9101e 0x11cc0ab86330c06 0xc84257863908d2))))))) (q (q (q (q (q (q (w 0x50c0a240118cc6 0x24ac05081ae804f 0x1f3461b874f13be 0x51c41484e702b2) (w 0x19fc2598537040a 0x18942c283490982 0x222c46088c30c7a 0x29bc025826b118e)) (q (w 0x4b638983f4823b 0x177c2f381a102d5 0x8840b685a70392 0x4b448a88f30287) (w 0x1340ac87d100b6 0x237c2c286330c02 0x29bc46e82f90642 0x1b14264880f0096))) (q (q (w 0x9c08e84bd0fde 0x112c0088bd10c72 0x12f446240118cc6 0x47625e87ea804f) (w 0x283a096c4bd1199 0xd240a2c04d14de 0x55e13b8631025a 0x440ab86310239)) (q (w 0x59623482fa82af 0x132440781410289 0x55c47381651182 0x8445d840118022) (w 0x335c037889c8283 0x55e0d48105028b 0x206427381471069 0x11c08341658986)))) (q (q (q (w 0x2df42f04047834e 0x3140d483130f36 0x12ac14781a10aaa 0x3341228cd71ab2) (w 0x13420c804701ce 0x131a0b5c0df0c32 0x69c17681c902fe 0xf7c1ea85e082ff)) (q (w 0x12ac14787a30aaa 0x3341228d59018a 0x118c3cc817f01ce 0x186401280df02d6) (w 0x37e02681470832 0x16145998205035d 0x277c31e86250a6e 0xac0e4416b9256))) (q (q (w 0x5ac47a81a905b6 0x5643eb8c370e9e 0x13433f88a511f2 0xcc023846282ff) (w 0x20d420c88bb02fe 0x25f422d4047828e 0x106402384671902 0x16e40b581bc808f)) (q (w 0xfbc61b89510e9e 0x10fc22b81590fae 0x9c415a86030c1a 0xcc18e81a705da) (w 0x229447c88bb02fe 0x51c41a867f0832 0xca0b5c8ef008e 0x5ac2338c810232))))) (q (q (q (q (w 0x51c33180470f32 0x26fa023c8ef11ca 0x2f9411b833311fe 0x105c38381770bf6) (w 0xe14373871f0d22 0x1d5c09c850f078a 0x1eec07786bd0376 0x8e43de87b70f72)) (q (w 0x23d431285371216 0x6a408681e5056a 0x356409a826f032e 0x26c066824519ae) (w 0x20d406f88ef008e 0x229447c844b028e 0x19fc31e86631196 0x1304257816511ca))) (q (q (w 0x12f426188190966 0x443fc871911ca 0x130c0e38818808f 0x44023890111ca) (w 0x232a008c0110e32 0x4440c84c9166a 0x2c0a023c01102b6 0xc6c63a800f01ca)) (q (w 0x232c232804703da 0xd3c00888190992 0x6a426389b4801f 0x179c2da83b305ae) (w 0x206426488cb001e 0x7b41ff804d095e 0x440ad8011008e 0x27c53e88ca801f)))) (q (q (q (w 0x22ec38c800e808f 0x443688011008e 0x462618afc801f 0x3a023c00f11ca) (w 0x3c011804702be 0x11e037825a801f 0xfbc37180850255 0x136427186b907d2)) (q (w 0x18f428b87b11442 0x21614f867f1092 0x21448085110009 0x229447c800f1176) (w 0x740be81e5008e 0x90c0d080e703c6 0x2bc4139860f048a 0x160268073058e))) (q (q (w 0x39c200808f00d1 0x9140fc82250a1a 0x58c137832f1836 0xc4416481d9036e) (w 0x20d43ff89010322 0x2bc472804d000a 0xfc2002c7f91032 0x302408983a111da)) (q (w 0x24ac15c81290256 0x1e9c25188450d72 0x18f431284e70f62 0x7614f867f1092) (w 0x70c12b82351691 0x6a416d81c902da 0xa7c42487b10d36 0x2bc00281171202)))))) (q (q (q (q (q (w 0x13447287f91032 0x21c0be81fe800b 0x6841228d810066 0x11e176827304de) (w 0x18942dc82ff11e9 0x11c15a80a312a2 0x2f7c49082950b4e 0x134273867f0c7a)) (q (w 0x1f5c1f78147106a 0x1a645d81c71202 0x16e424b8bcf0bc1 0x18946048c1101b6) (w 0x23bc0ab892511ea 0xa6402688a511f2 0x248c2d38bdf053a 0x139c007863d0cfe))) (q (q (w 0xafc15a804680e7 0x1a403980251196 0x26343a7892b009a 0x19fc49185a702b2) (w 0x2f7c14a84e70c7a 0x51c41a81c71202 0x3c5ef8251001e 0x71c4808147106a)) (q (w 0xe3c19b893880d3 0x1ce178806f061e 0x1647280690009 0x196420782f50525) (w 0x25ac48e842d0866 0x1638c800480d3 0x74a042c1a90ed5 0x11741e881ed0a5e)))) (q (q (q (w 0x56c026841908ca 0x33dc12d4087800a 0xbc2d981f30aba 0x56c02682e107a2) (w 0x17b42a38256805f 0x16fc1f2866f06c6 0x20c07586d90e3e 0x4c4099807f0102)) (q (w 0x4ac116865f0222 0x2a4c3d781030252 0x1acc34d86b91256 0x1cdc396873313a2) (w 0xbc4778abd05f2 0x54441a80871196 0x229447c800f0c7a 0x34d414f80af1176))) (q (q (w 0x56c40c81610fae 0x306a017c7f9000a 0x13fc09383110592 0xbe002802f1202) (w 0x1bc12d8b93160d 0xc2c1e740878066 0x11b40ad8119010e 0x1c64002804d005e)) (q (w 0xbe1cb80e6800b 0x4fc01780d90131 0x112c07d848317ea 0x35c3a5402f8832) (w 0x21e07d844b0906 0xde4658037039d 0x21e00288bb010e 0x23e11a89a71529))))) (q (q (q (q (w 0x52c0858be109d5 0x23c12b80a700f6 0x1ec43d3869b1256 0x2394480867f1092) (w 0x3ec2418ca701ae 0x33f426a84190896 0x5c40d8829f000a 0x120c06b802f11de)) (q (w 0x3b440c80fb0896 0x1401b8005010e 0xbe002815f1176 0x96c0d081d11b01) (w 0xde03a804d012a 0x1340358005005e 0x26f2035c005005e 0x11d406b84450426))) (q (q (w 0x2ec00e81ce80f7 0x3c480807b1196 0xd3c40c88f9114a 0x1ac47a8005005e) (w 0x11d4035820b11ca 0x2f32035c005005e 0x35e44ba8bcf0f26 0x1a7a03dc55108ea)) (q (w 0x11d41eb84a50c16 0xbc035807b067a 0x2f3c2d1407b800a 0x30a45ce88a10c16) (w 0x11d4035833d00f6 0x12017c005005e 0x28b2017c02f02be 0x12035cc09129e)))) (q (q (q (w 0x8ca002c02f02aa 0xa74034402f89ce 0x2714510875105f2 0x2b4c219407b96c6) (w 0x230436280fe810f 0x16f41f4825c811f 0x148204ac299053a 0xdbc41840998dae)) (q (w 0x180c05b8af101fe 0x19fc3188633118a 0x93445a88f711d2 0x2540da409b8642) (w 0xbc035807b17be 0x18f433f80b709ce 0x23c4461882f0c4a 0x28a017c7f1112e))) (q (q (w 0x1ae2738bdf1796 0x1ebc3e1815902a5 0x3fc38989d1172a 0x20a405b82f9035a) (w 0xc02035c67f00d6 0x1ac5e187dd035a 0x1ae2c286250cfe 0x1ccc0b68a930399)) (q (w 0x2dc17c80ff037e 0x161403587fb119a 0x18cc3018af1005e 0x13431c804b0c62) (w 0x14537809b0896 0x50c4bc402f801e 0x161417c8733139e 0x237446f88c1011e))))))))) (q (q (q (q (q (q (q (q (w 0x18e4025863108de 0x29bc0178321009a 0x1458a8005001e 0x1ae320824c805f) (w 0x1b6a03dc2770fe1 0x31c0df80c102b2 0x1ec0b882770fd6 0x3c3188a6f00d6)) (q (w 0x3e002804b005e 0xbc007827718fd 0x1401180050736 0x3e69a8102800b) (w 0xb0c12281930209 0x20c055402f8cc6 0x1ee0a3881880d7 0x236431e84df1456))) (q (q (w 0x5444724083800a 0x20e4808083011f 0x2404041867f011d 0x1374149865e8107) (w 0x13140c784530102 0x247448d85850256 0x1abc35686b10d6a 0x1f5c69a800f07de)) (q (w 0x22ec46c8329114a 0xe64002814f0986 0x2bc64f82d50f46 0x239403d829f0ff2) (w 0x23d455b808302a2 0xb4a03dc00511b2 0x1ea041c1a90336 0xa4127407b96f6)))) (q (q (q (w 0xcbc3d1817d1aaa 0x327c2858c6d066a 0xa7c26185011202 0x1ec16381471032) (w 0x236428c84930ff2 0x872014c719000a 0xa404740958e32 0x19dc3048c6c8053)) (q (w 0x240448d890309aa 0x12f40eb8a670e5a 0xca420687f9016e 0x23d4047800511b2) (w 0x232c03d82c71176 0xa616380950052 0x142c3d18431065d 0x130c2808901193e))) (q (q (w 0x1446c82df052a 0xa440c804d058e 0xa60478719028e 0x43c1d083e31801) (w 0x4a409585210226 0x14402b829f0986 0x23e445280af0206 0x20d427087f901e2)) (q (w 0x14600288d90052 0x40c2908b1706b9 0x22ec3eb8d3507de 0x1440ac881880af) (w 0x1d3c0eb88cb00ae 0x1acc35c896b1526 0x1d0c39d873f1236 0x3c447a83290582))))) (q (q (q (q (w 0xa441a84e10ff2 0x146424988bb11b2 0x282c4e54051800a 0x1c7c059878705ca) (w 0x1d3c0c581030df2 0xc944ad87a70d5a 0x13c31e867f0e2e 0xc2416d89010e5e)) (q (w 0x23e4452804d0352 0x20d427087f901e2 0x1442b288bb0052 0x14638c800511b2) (w 0x15e16f82c91201 0x26432f407b8cfe 0x15a047c29f0986 0x16e412b881d052a))) (q (q (w 0xf8405585e502ee 0x236447c85271172 0x1b544804057800a 0x15a04ac67f00f6) (w 0x2cc00288d909c2 0x206404a88b90156 0xcc422885f1011e 0x1d6c22a89291122)) (q (w 0x1ba448e891b1256 0x23e435786ad0d66 0x20d427087f901e2 0x236455b88f5009a) (w 0x15e47780050052 0x7cc174830f0329 0x1ec027825b02c6 0x20640578a2b0206)))) (q (q (q (w 0x20d427087f901e2 0xa428c804d11b2 0x1ee0288025000a 0x2cc0818055033d) (w 0x1ec04a89250156 0xcc422883230be2 0x3c447c84551122 0x13441a84e10ff2)) (q (w 0xa446c8ab711ea 0x9402b88ef000a 0x12463e405580a2 0xe9c03e83e1020e) (w 0x24040958521009e 0x145c14f84c30206 0x1fe40788819015e 0x13446c883509c2))) (q (q (w 0x14014851900a2 0x23fc14e8d028093 0x1ee31e881d0142 0x22e403d8a0f1201) (w 0x1eec024809512b6 0x28d435c891d0e9e 0x1543a1873b1236 0x229401288ef00ae)) (q (w 0x20d427087f901e2 0x236455b88f5009a 0x126002802900a2 0x12446580b707d9) (w 0x13843fc80f1156e 0x1446c8029106a 0x6a40a282da8093 0x1c64028804d0092)))))) (q (q (q (q (q (w 0x16e40688b2e8093 0xb2468886790c12 0x63c48085f509aa 0x246c4ef8a251732) (w 0x2064057800f0d5a 0x2adc194815b02c2 0xa441a80f111ea 0x23943fc800511b2)) (q (w 0x1e2007c8bb0092 0x5840e4802b1376 0x13400781a905b6 0x3e38c804911ca) (w 0x19ba015c40d01d1 0x13c15a81031676 0x16dc258806105be 0x9423c8525060e))) (q (q (w 0x18f4279802b1196 0x1446c8ab701e2 0x17942dc89ed0b4e 0x2bc026800f0806) (w 0x124472815b1032 0xa63fc8029106a 0xecc336852d06e9 0x6441a687a303f6)) (q (w 0xa448084fb074e 0x14026811913da 0x124472800f0806 0x7dc0ca40298e32) (w 0x6a404280250392 0x240431e802b1196 0x169c00288d9029a 0x3c014804d13da)))) (q (q (q (w 0x2394572804911ca 0x9d2007c7190092 0x34ac11783c90522 0xc43ab818f089e) (w 0x1e9c3d7891b1256 0x22ec45284c31092 0x240433f84df0e5e 0x3a014c00511b2)) (q (w 0xddc12d40318296 0x12602685c70212 0x14841f7815d0fad 0x23d40c7891b0e9e) (w 0x62024c8bb0092 0x130c014804902d2 0xc441a84e1001e 0x3c57e800511b2))) (q (q (w 0x55400689008053 0x36007814b106a 0x177a024c91718f1 0x1342e38b2b00c2) (w 0x13c1348316809f 0x1d412d8005004a 0xaca027c00f009a 0x28e405d87371aca)) (q (w 0x130c02788cb081a 0x138400681551032 0x96c0b6814b106a 0x2364026802900ea) (w 0x2402006c00f000a 0x236426a84df0016 0x130c024400b800a 0x138400781551032))))) (q (q (q (q (w 0x1446c8031106a 0x57409d87d68053 0x16340c7873f1526 0x236445d800f0652) (w 0x96447a404f800a 0xa433f8901009e 0x2364018883509c2 0x2bfc2ba404f800a)) (q (w 0x20d2028c3290b1a 0x1446c84e10016 0x29c62387748017 0x8d40cb810b16a2) (w 0x26f44d58c8d00c6 0x16e42e6830318ae 0x5c42c386750cee 0x24dc01288ef07ce))) (q (q (w 0x2adc47a834f1196 0x5a4164800511b2 0x130c5538055801e 0x19fc48085191032) (w 0x1446c8ab70052 0x554027800b0062 0x19fc4808259001e 0x3a005c00d0052)) (q (w 0x7cc12d400d92fe 0x340d589008053 0xc441a804d001e 0xc61f78050801b) (w 0x2bfa027c011001d 0xa1c0ed40518b1a 0x104c24e877f03ca 0x23d413a85c30f8a)))) (q (q (q (w 0xfa4139819700a2 0x8bc66a8a2d056a 0x24ac3ab8c6f1826 0x13c32e87a70f5e) (w 0x1cbc26f867f0c7a 0x22ec47c88a51202 0x13e006800511b2 0x135447a805d0061)) (q (w 0x65c33b89610fae 0x3234164815d0c12 0x236445d804f1356 0xc6006800f000a) (w 0x240400780110a01 0x1aa027c00511b2 0x95c095844d02de 0x1cb434d86b91236))) (q (q (w 0x103451c80bb0e6e 0x1e8c40c8055092e 0x173447a8ab702aa 0x19d44b087d71a42) (w 0x57411a86090cee 0x138407a89ab0592 0x13c008814b106a 0x23e4005800d0062)) (q (w 0x1464007800511b2 0x3c14f8afc8017 0x32402f400b8016 0x120403a810b0232) (w 0x23940af800e801b 0x8c3f8400b8016 0x4605f87ec801f 0x8e03780650065))))))) (q (q (q (q (q (q (w 0x1445f8a190015 0x16c36b80868063 0x161414f82b10992 0x234440687cf05f2) (w 0x123c537815b02c2 0x12c31c804d069e 0x1419088d301f6 0x2c01880b7084a)) (q (w 0xd3c1c0403184ee 0x12c00580fb000a 0x29bc049404f8016 0x1431c848508f6) (w 0x13e02780518016 0xbe42c2805b1519 0x20443e083290a6e 0x144c2d3802b1026))) (q (q (w 0x29bc0b086330c06 0xc84331863d02b6 0x18e4247804d0062 0xd3c002842501f6) (w 0x339a015c00b0096 0xca429b858500b6 0x23c440387d90a26 0x17f4301812f11ee)) (q (w 0xac53781610c66 0x18e4026834f091e 0x3ec19080050096 0x13c01884250016) (w 0x2ad41c0402b84ee 0x674002800b0a32 0xc6005834f0056 0x13e3f480250fe1)))) (q (q (q (w 0xc600580310095 0xac018805101f1 0x2a4c06a4031800a 0x1ccc26b84dd13be) (w 0x161452f8a830e5a 0x1c126800f0652 0x3a028c4bd081a 0x3e015800b14de)) (q (w 0x14fc54184df00a1 0x12f4005824d001e 0xc4002802b0022 0x146537800a801f) (w 0x9c40cb8b6f1445 0x14dc2c286330c06 0x1fcc02887f105f2 0xc420683210722))) (q (q (w 0xac00780f90022 0x2c025800b000a 0x237c02c88d2800b 0x16445f400b800a) (w 0xa2a007c0051182 0x41c0e481c306a2 0x6e2008c1a9009a 0xae416883109be)) (q (w 0xc62cc881d11c1 0x14612c801111b5 0x1202ac2b50365 0x443f9405784f6) (w 0xca02ec0570fda 0xf6c2b1405f8516 0x7c16d826d0106 0x1fcc225804d0352))))) (q (q (q (q (w 0x17602e834f00ae 0x28453f82b90279 0x21243ed81470fba 0x543fd87f5000e) (w 0x24ac3cb891d00ae 0x18bc3cf87570f2a 0x1743108589002e 0x175c69c4061800a)) (q (w 0x12bc2d3888d0026 0x27d434484650456 0xb7c14f87eb03c2 0x1fbc0ad87db041a) (w 0x18bc3cb891d00c2 0x18842c48565002e 0x1400a87fb00ba 0x15c00f82ed009a))) (q (q (w 0x812009c0570fda 0x18600280170a6e 0x169c3448c2d0f59 0x61412d802d0aba) (w 0x3cc01980610fe2 0x18f414e801f05da 0x18842c48017009a 0x1fb400a87fb00ba)) (q (w 0x4c0f28057000a 0xb2c279870a8027 0x13a437286c3030e 0x1fd4003821f073a) (w 0x8a43ca891b0652 0x5c02e85890026 0x2d2a016c057000a 0x18240cb86750b72)))) (q (q (q (w 0x1fec00f826f04e6 0x1e544ef8621005a 0x1742c480130452 0x9e402b8005002e) (w 0x139c6a14013800a 0x17638e84f6805b 0x1702030c1ef1199 0x355a031cae1018a)) (q (w 0x85c467406b8982 0x8642d48b8280df 0x20e02685e480fb 0x21600981230009) (w 0x35e40118a030b81 0x119c578824518ea 0x23e00980570fd2 0x2bc412d82450045))) (q (q (w 0x1fac100869902da 0x5c3ed84c3011e 0x15c00280130fd2 0x2143f78147009a) (w 0x169c129402380ae 0x33fc2f08537003a 0x304c00885b90fe6 0x1eb41f0892b0ec6)) (q (w 0x212426180bd0f4e 0x187c3fa8007002e 0x8c3ee84e7009a 0x543fd80850fde) (w 0x1fa4012804f000a 0x18a047c0570026 0x18e01980cd0a9e 0x23c3ed80731776)))))) (q (q (q (q (q (w 0x4c3f484670832 0x47450f408f80ae 0x8c3ee84e7011e 0x543fd863d002e) (w 0x15c04287ef000a 0x1cc08c80628047 0x1fb400987e908ce 0x18e02b829f0fb6)) (q (w 0x1fb4011829f0331 0x169c023407380ae 0x1cc273801f0d56 0x1f6c02680630fd6) (w 0x1fbc0118295053e 0x1fb400a87fb010a 0x1c5a011c057000a 0x169c06940478352))) (q (q (w 0x1b541f087db0bce 0x1fba031c1910576 0x1402b80130246 0x7c10e8cfe80e7) (w 0x1fea042c00500ae 0x940f787eb0152 0x1cc3fa8007010a 0x15c01180130fd2)) (q (w 0x11c3fd4085800a 0x5c3178795005e 0x1fac01280730c46 0x8c00280850002) (w 0xbe00980570fd2 0x1f6c259807b0291 0x18f442489f50316 0x1fac027800709be)))) (q (q (q (w 0x1e5c48e80130002 0x1e7c3ab87951256 0x188c00b80850c5e 0x1fcc011800500e6) (w 0x18a023c057005e 0x43f58025009a 0x247400980570fd2 0x18bc3cf87570f2e)) (q (w 0x1cc3118017010a 0x6ba012c023000a 0x92414c878d0826 0x137c31e80470316) (w 0x14dc0ba80250ff6 0x24ac3ab802f0fe6 0x13c48a891d13be 0x1fac3cb87950f3e))) (q (q (w 0x5c04280010c5e 0x188c3fa80070026 0x8c002807300ae 0x3b4009c00504f2) (w 0x8c0af88de8047 0x57c00940258026 0x11e0388222805f 0x5540ae84e101ed)) (q (w 0x1400b80130656 0x15e0e2865c809f 0x15a031c7a70e5a 0x1400b896b123a) (w 0x5540094057897a 0x1340148d8080e3 0xb240bc81690032 0x4c0aa81d90026))))) (q (q (q (q (w 0x4c02381728053 0xa401a8155000a 0x8c2148097084a 0xa6002801302be) (w 0x5a400c82550065 0x22cc6a3804d0622 0x4c01180050052 0x13a014c013001a)) (q (w 0x1e7c48e87571092 0x1400b862f0f2e 0x4a023c023116a 0x5542bd404f8296) (w 0x11c02788310ffe 0x11e00280130046 0x4c02388650915 0x57c04b800d000a))) (q (q (w 0xa400280230852 0x21240ee400d8026 0x16243178797123a 0x142148017115e) (w 0x275c01188d30052 0x72023c00d0026 0x203441584c313fa 0x120403a81550296)) (q (w 0x1c4eb8047069e 0x2354014801301f6 0x36011800d11a6 0x18a00ec1a51199) (w 0xa7c34c4029896a 0x5b41c1881b008f 0x4b4026825b02aa 0x105400e809700ea)))) (q (q (q (w 0x24400b862b119a 0x4c0028023001a 0x25543c089ca803b 0x33540ea804306aa) (w 0x1cec3a887b7121a 0x92c26f800100ae 0x9446289dd004e 0x140118429002e)) (q (w 0x9600e863d001a 0x1e5c48e884909c9 0x8c21480170c5e 0x740028013001a) (w 0x230c08d8d80804f 0x41c0d080270b06 0x13400688ad00ea 0x74002801310ca))) (q (q (w 0x12f40144027804a 0x137c013840d0002 0x7431e8005002e 0x57c04b401d804a) (w 0x203200ec013003a 0x22bc2c4807102ce 0x7401188d3117e 0x11a012c005001a)) (q (w 0x5b40aa880d0176 0x9403a804d04b6 0x1400b80130116 0x3600e800d117e) (w 0x140118015006d 0x1d2a00ec00d0026 0x7402c802585d6 0x340118013000a)))))))) (q (q (q (q (q (w 0xb9c0b382ee804f 0x14038880f01f6 0x6a014c00d0026 0xa46688019064e) (w 0x8c00a8027006e 0xbc0068013000a 0x1640b38d28802b 0x11ac2388475001e)) (q (w 0x3400a844b0026 0x11ac012400f800a 0x2c02c820e802b 0x4c002801d002a) (w 0x3c006844b0046 0x24ac3ac400b805e 0x363cf8a530f2a 0x1600282790015))) (q (q (w 0x1425b40038006 0x24ac1e3806c8017 0x12bc25982750f2a 0x62c3ed803f01c2) (w 0xf403b8247103a 0x247400b863d09be 0x1d5c3ca892b0f2e 0x112007c0050f3e)) (q (w 0x140c640138482 0x4e0028012802b 0x1b2c13a8589030d 0x91c018806b0966) (w 0x20740c58523022a 0x247400b851909be 0x1d5c3ca892b0f2e 0x33a00cc63d0f3e)))) (q (q (q (w 0x141a484c3055a 0x7600282648037 0x98a011c00505a1 0x1412f4025800a) (w 0xa600280e0804f 0xa8a017c00501c5 0x141404031800a 0xf6002857e806f)) (q (w 0x8fa01fc0050479 0x144ce4043800a 0x11e00285ac808b 0x2b2027c00500cd) (w 0x142e24057800a 0x18e00285ca80b3 0x1872033c0050c25 0x142ab406b800a))) (q (q (w 0x1c6002868e80db 0x14a039c0050d51 0x1436f4053800a 0x1de002864c80eb) (w 0x2d203dc0050e51 0x1422c4085800a 0x23e00280ca8117 0xab2048c00509b5)) (q (w 0x1406e4093800a 0x25e0028180812b 0xc5204cc00502f5 0x14152409b800a) (w 0x286002823a813f 0xca002c00503f9 0x24c0124095812a 0x103c089871a8153))))) (q (q (q (q (w 0x2ae32184ed0972 0x232a056c6d11195 0xa34473406180c2 0xad401140af83de) (w 0x1dc03680328167 0x25c00e406d807a 0x1d0200ec03d005e 0x2d64b58bbd0fca)) (q (w 0x41a05bc097004d 0x1b2032c0650346 0x2ee01f809f0142 0xbe019802f016d) (w 0x10c04c806503c5 0x25c0198029004a 0xf40498075002a 0x25c0798032804b))) (q (q (w 0x212021c09f0132 0x6c0f380658b1e 0x230c273809f0086 0x244414401b8016) (w 0x2a200dc0bb0036 0xba03ac03d0052 0x2ec460402f80ee 0x7c137401b8036)) (q (w 0xc13e8077807e 0x1a5200dc01b0133 0x148c49187510a8a 0xa84040856c8153) (w 0x6a467f83aa8103 0x24400f87dd04da 0x2de0058003007e 0x9c047c08f0129)))) (q (q (q (w 0x24e049809f0086 0x2560058073105d 0xae417a82a104b9 0x2da431e86590cba) (w 0x25ac48e8be318f6 0x26344fd87511022 0x24c1a4809509ce 0x109430f8017010a)) (q (w 0x6c048800b016e 0x203c03d80848123 0x2840218027011e 0x5c04888dd013e) (w 0x264005801b0c3e 0x6bc00888f48037 0x2ac4ef892b0536 0x2f7c2d580a91032))) (q (q (w 0x29c04787510e9e 0x249438784bd0d56 0x139c05088cb004e 0x19c04f80bb0086) (w 0x23bc31e88f9114a 0x24600588e50cfe 0xc401685bf0dfd 0x3f409b403180a6)) (w 0x139c15b8285057e 0x127 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,153),(2,15301640216),(3,548888),(4,9150287705672744869909),(5,229),(6,113945944516666256760840200),(7,34439353310469455270922708089991108152977785372696),(8,15503908904),(9,134154714120339),(10,14295531677),(11,1056889),(12,933445177480498454585458311208),(13,15033426041),(14,117109934825512),(15,12819038232),(16,7010555472814518886440),(17,190),(18,117111478525992),(19,12617810068),(20,14295474325),(21,68625938933375242639246314232162353182),(22,115457138711697588155179039),(23,117110605922344),(24,34894779011849069766391506975090199827823995379740),(25,9798992004),(26,139649050722388),(27,20938948648),(28,876630),(29,1008890437694128215),(30,2007253),(31,179),(32,13872528070710259392585),(33,1351720),(34,134703597158472),(35,16376103076),(36,38689205319407381590278166),(37,2039880),(38,1450024),(39,1548462),(40,127002049429544),(41,3910984495092619116572),(42,63474511055915067652409464947478986783),(43,249),(44,255),(46,144295676237479095047708894060146988343300),(47,1040455773166125188),(48,136353669955668),(49,12617588869),(50,8121032805),(51,16643981342),(52,567612258146759503172666322835607524835348),(53,1026939476592099475),(54,117110606282886),(55,136353803927638),(56,38690090871214258843721801),(57,4464643546125588668489),(58,14295646365),(59,1245208),(61,38690090871214258373861405),(62,940942028977750690125585358925),(64,4722749313578929651729),(65,15973613608),(66,991304),(67,257519336601517054287587475464),(68,1843241),(69,1745053),(70,1585336894332592157),(71,10537312390),(72,9150593985082492387368),(73,47522497312206099694321361304999419929),(75,11074052136),(77,1998888),(78,3800484190580992712726),(79,1105960),(80,1548328),(81,4686004472810878763070),(82,12617996332615759814681),(86,1013428127886409812),(87,7821987007332795211861),(89,63),(90,312071340355708947711950480635765285772270942240096286),(92,4095654600562530680862),(93,1744936),(97,38689980096166527360032793),(124,123159664394264),(140,13489987624),(144,9150598488138068492316),(145,15100485704),(160,12617900072),(193,8301989679861305368600),(196,123315119551120690450546719),(211,11208286248),(212,15503515688),(215,34897343598911519661801829756217134874072801820716),(220,1022608292638745356801332142120),(245,13872528070709118427209),(264,11879702568),(266,38689980096168726517489686),(279,14093889002891698167855),(280,38689205319407381590360086),(301,96768030212136),(324,130870721258093759498174490),(326,123703179010133),(351,316951037030921854098338201620),(374,12751790120),(399,576527280676446275),(400,2040039),(427,4722803383716385824788),(438,4095636590562067726380),(476,126035202712812549984501805),(479,123703179157605),(483,1720444884764713031),(514,1360031),(554,12618009843414641926169),(578,16711950537),(611,1564844),(640,572010485164728380),(654,851250155071701079),(704,1022608294040702414950687760406),(747,1144045712428351662),(843,4095636594410358423596),(853,572016532814282837),(857,3547417),(860,3547421),(862,3547423),(872,16711950551),(873,3547433),(886,14093889002893308969022),(891,3350841),(892,14942340130748496445506),(893,124826092304153396034289690),(903,1585336894333108309),(965,123709488226505),(1035,945889557894546081318667804697),(1061,1878058225996832845),(1074,4686017986908497043529),(1075,7822320286348798533641),(1080,8412616104406569263134),(1162,3416421),(1165,3383639),(1166,3416445),(1170,4722915977556031946829),(1173,3383679),(1199,314472436684757990846494875668),(1205,3416405),(1210,1040450275608510665),(1263,3383655),(1298,103367843513964111937658905),(1392,118761685827731),(1400,1458335),(1408,1531277205727518788),(1432,572023680109625406),(1433,115457138711701986000461855),(1444,15503605895),(1473,13134568226422474448964),(1502,1531279404750774345),(1513,604183655912936430039030988932),(1519,572010485164507167),(1521,316951037030921850248503730201),(1544,316951037953367154071282892892),(1551,139653412757623),(1575,1585337444088922141),(1586,12618144951404268347417),(1592,12544240880419607224340),(1613,8523409190731657060485),(1626,2251609936497299083896645445173292),(1690,9150485859658302169097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755770 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x15142a481010381 0x2c0415f8203040e 0x14c01882b9005a 0x1af44b5892b0126) (w 0x1d6c3a8874f0da6 0x1aac3878bdf0b56 0x47c04588cb097a 0x139c49288f9114a)) (q (w 0x19fc47780030ff2 0x23d2016c00b0c7a 0x22945a4802300aa 0x2cc5f14023807e) (w 0x24ac011806d1196 0x1d3c14a82a10536 0x2064261808d17be 0xfc2738925005a))) (q (q (w 0x18f433f809100ce 0x1fe446c88e511de 0x15c00580030036 0x189c00c80408047) (w 0xa0c1508cb48033 0x24940518c110462 0x189c26182150092 0x2f4a016c63d09be)) (q (w 0x3c02040318c1e 0x1404288650b1e 0xc31380070ff2 0x1e005803d0cfe) (w 0xba007c34f0109 0x206408c84c30a3a 0xc2012c025001e 0x540148075012e)))) (q (q (q (w 0x6200ac00b007a 0x660058811100a 0xac34b83c708a9 0xa0c150891b1256) (w 0x1404608874f0412 0x642618c4f0146 0x219431e84df0c4e 0x69c20280850046)) (q (w 0x6601f801d0066 0x28c01982b505d9 0x206401f84c3003a 0x124c03580150032) (w 0x189c2258007004a 0x8c33f800309be 0x8c003827d0016 0xa0c15080b8802b))) (q (q (w 0x140460880a301e2 0x22c40c84c3005a 0x5445288f911de 0x137c313863d000e) (w 0x1e00580230cfe 0x143f580650001 0x5600580030ff2 0x30c13682c710e1)) (q (w 0x23a446181a90002 0x1e5200cc00b007e 0x1cc02088c50372 0x219426f86270032) (w 0x3e007808504fa 0x20d40a3800906ad 0x5400788cb0186 0x137c313867f000e))))) (q (q (q (q (w 0x1da003c0030046 0x15c003400f8006 0x28942c088de800f 0x101441684f301e2) (w 0x3e400e8033034e 0xfc00380230896 0x1e54035827d1236 0x2141a781eb0926)) (q (w 0x112c07c88e5002e 0x1c46e80230076 0x2bc441640158016 0xfc22580f901e2) (w 0x5602b80148033 0x237c02580190139 0x8c00d88e50642 0x1c00a88c111ba))) (q (q (w 0x1b4447740078016 0x160058004802b 0x1324058808100d1 0x3404480bb1186) (w 0x18bc3e9879700b6 0x56c2c481611022 0x5c31e88970246 0x2c00380050c3e)) (q (w 0x23a40448010800b 0x2c4688007000a 0x2c00388d1002a 0xf4044809a800b) (w 0x1c14688c3001b 0x23ba002c00b000a 0x16005800500ae 0x562c1801700f9)))) (q (q (q (w 0x17a00cc4030105 0xcf44ba8ae10c16 0x175a00dc46d1936 0x1e2c05080190282) (w 0x66003801b0cc6 0x1fe200dc15b000d 0x28416f40238006 0x224001801f009a)) (q (w 0x1fc092401f800e 0x40c14d811100ba 0x219c2768015035e 0x20a444588c50f9a) (w 0x1acc00385191016 0x247448a87a10d72 0x1e5449589df0f2e 0x18f430f80170c5e))) (q (q (w 0xa240998102802b 0x17e40d7805b0cae 0x1c440987c11706 0x2ef463880b51096) (w 0x5418f807b05f2 0x18f459886ed079a 0x25ac48a89df1256 0x1e5c3ca81e50d66)) (q (w 0x29c15a84c70f42 0x58401382df0c5e 0x10c05080110032 0xe4091804d0176) (w 0x1428c80170c3e 0x1bea008c0070112 0x62437c8113081e 0x10cc1f583e50e5a)))))) (q (q (q (q (w 0xbe400484c9010e 0x1bd437b87d71a6a 0xdc0b08045015a 0x18f404d80bb0032) (w 0x23e445288351032 0x6c00f80fb0022 0x5440038089000a 0x1c28c806f000e)) (q (w 0xefc002401180ae 0x1e200ac011000e 0x640b0825b00c6 0x27c02680430142) (w 0x8c07d80070112 0x5600386d1002a 0x12144698585115d 0x4400a806f0642))) (q (q (w 0x4600380050a32 0x294599822f06d9 0x4431384f3102e 0x542fa83b8802b) (w 0x4400b800518ca 0x360068006802b 0x1e5c2c78a250029 0x7ac3ca892b1236)) (q (w 0x160028011002e 0x5600181830045 0xa3409180051051 0x257a002c011000e) (w 0x232c41a80090992 0x5440908015000a 0x112c006800302b6 0x15c00380110c4e)))) (q (q (w 0x84416280208007 0x4c019804f034e 0xd401e801d008e 0x16001803f00c2) (w 0x40288c1f00e5 0x23c448080850b1e 0x60058003000a 0x48c0288c1f00e1)) (q (w 0x9c047881b0992 0x2bc04f80430142 0x14212800111ce 0xc48088f1002e) (w 0x602b80590016 0x4007827d1201 0x2b80590006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h62 h75 h80 h81 h91 h96 h116 h120 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3943,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,(R u120 Z2053 120),(R u121 Z2933 121)⟩,⟨⟨Z261,Z4045,Z261,Z261⟩,(R (R u28 (R Z1416 u27 27) 28) u32 32),Z2264,Z3270⟩,⟨⟨(R u28 Z579 28),Z4166,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1732,Z2415,Z3608⟩,⟨Z923,(R u37 Z1873 37),(R Z2646 u123 123),Z3821⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3964,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1204 u32 32) u56 56),(R u121 Z2106 121),(R u57 Z3001 57)⟩,⟨⟨(R u65 Z440 65),Z4092,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u62 Z1520 62),(R u101 Z2310 101),Z3399⟩,⟨Z677,Z1763,(R (R Z2457 u16 16) u44 44),Z3666⟩,⟨(R u91 Z967 91),(R u37 Z1909 37),(R u101 (R u85 Z2742 85) 101),Z3864⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3993,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1271 121),Z2165,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z481,Z4115,Z481,Z481⟩,(R u96 (R u91 Z1580 91) 96),(R u62 Z2343 62),Z3493⟩,⟨(R u80 Z760 80),Z1801,Z2547,Z3722⟩,⟨Z1012,(R u37 Z1960 37),(R Z2827 u56 56),Z3896⟩⟩,⟨⟨⟨Z175,Z4025,Z175,Z175⟩,(R Z1336 u92 92),(R (R Z2221 u75 75) u123 123),(R u62 (R Z3184 u58 58) 62)⟩,⟨⟨Z504,Z4135,Z504,Z504⟩,Z1659,Z2389,Z3546⟩,⟨(R u96 (R u80 Z823 80) 96),(R Z1843 u44 44),Z2592,Z3776⟩,⟨(R u85 Z1066 85),Z2011,(R u120 (R Z2908 u116 116) 120),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3949,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1144 21),Z2059,(R u121 Z2941 121)⟩,⟨⟨Z300,Z4080,Z300,Z300⟩,Z1470,Z2268,Z3319⟩,⟨(R u80 Z609 80),Z1750,Z2421,Z3632⟩,⟨Z927,(R u101 Z1890 101),Z2655,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3970,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u120 Z1221 120),(R (R Z2138 u44 44) u58 58),(R u57 Z3013 57)⟩,⟨⟨Z463,Z4101,Z463,Z463⟩,Z1532,(R u101 Z2317 101),Z3420⟩,⟨(R Z694 u16 16),Z1773,(R (R Z2461 u16 16) u44 44),Z3689⟩,⟨(R u91 Z971 91),(R u37 Z1915 37),(R u62 Z2770 62),Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4001,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u28 Z1289 28),Z2169,(R u121 Z3144 121)⟩,⟨⟨Z489,Z4119,Z489,Z489⟩,(R u96 (R u91 Z1586 91) 96),(R u62 Z2348 62),Z3505⟩,⟨(R u80 Z808 80),Z1813,Z2560,Z3739⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1970 37),(R u120 Z2838 120),Z3904⟩⟩,⟨⟨⟨Z179,Z4029,Z179,Z179⟩,(R Z1340 u92 92),Z2252,Z3234⟩,⟨⟨Z510,Z4141,Z510,Z510⟩,(R u37 (R u1 Z1678 1) 37),Z2394,Z3564⟩,⟨(R u21 (R u1 Z847 1) 21),Z1849,Z2606,Z3783⟩,⟨(R u21 Z1083 21),Z2022,(R u57 Z2919 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3953,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1159 85),(R u57 Z2074 57),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,(R u85 Z1493 85),Z2272,Z3327⟩,⟨Z621,Z1754,Z2427,Z3652⟩,⟨(R Z932 u81 81),(R u101 Z1896 101),Z2662,Z3840⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3974,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1227 120),(R Z2142 u58 58),(R (R (R Z3099 u116 116) u123 123) u128 128)⟩,⟨⟨Z472,Z4105,Z472,Z472⟩,Z1543,Z2330,Z3436⟩,⟨Z736,Z1785,(R u80 Z2474 80),Z3710⟩,⟨(R Z985 u81 81),(R u101 Z1936 101),(R u120 Z2791 120),Z3879⟩⟩,⟨⟨⟨Z150,Z4011,Z150,Z150⟩,(R u28 Z1300 28),(R Z2193 u44 44),(R u62 Z3166 62)⟩,⟨⟨Z496,Z4125,Z496,Z496⟩,Z1595,Z2373,Z3514⟩,⟨(R u96 (R u80 Z813 80) 96),Z1819,(R Z2566 u58 58),Z3759⟩,⟨(R u21 Z1045 21),Z1983,Z2849,Z3909⟩⟩,⟨⟨⟨Z184,Z4037,Z184,Z184⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2256,Z3253⟩,⟨⟨Z519,Z4147,Z519,Z519⟩,(R u101 (R u65 Z1704 65) 101),Z2400,Z3570⟩,⟨Z898,Z1859,Z2619,Z3789⟩,⟨(R u85 Z1106 85),(R Z2034 u56 56),(R u57 Z2924 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3958,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R u121 Z2980 121)⟩,⟨⟨Z402,Z4088,Z402,Z402⟩,(R u62 Z1507 62),(R u37 Z2285 37),Z3337⟩,⟨(R Z668 u69 69),Z1758,Z2435,Z3658⟩,⟨Z942,Z1905,(R u37 (R u21 Z2716 21) 37),Z3860⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3981,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1245 57),Z2158,(R (R (R (R Z3103 u92 92) u116 116) u123 123) u128 128)⟩,⟨⟨Z477,Z4109,Z477,Z477⟩,Z1573,Z2336,Z3458⟩,⟨(R Z748 u16 16),Z1797,Z2511,Z3716⟩,⟨(R u28 Z997 28),(R u101 Z1941 101),Z2806,Z3883⟩⟩,⟨⟨⟨Z158,Z4021,Z158,Z158⟩,Z1319,Z2207,(R u62 (R Z3179 u58 58) 62)⟩,⟨⟨Z500,Z4130,Z500,Z500⟩,(R u96 (R u80 Z1635 80) 96),Z2385,Z3521⟩,⟨(R u96 (R u80 Z817 80) 96),Z1830,(R Z2588 u116 116),Z3763⟩,⟨(R u21 Z1057 21),(R u101 Z1995 101),(R u120 Z2888 120),Z3917⟩⟩,⟨⟨⟨Z189,Z4041,Z189,Z189⟩,(R u28 Z1409 28),Z2260,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z533 u27 27),Z4156,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1726,Z2409,Z3589⟩,⟨Z904,(R Z1867 u116 116),(R (R Z2641 u116 116) u123 123),Z3814⟩,⟨(R u85 Z1110 85),(R u120 Z2045 120),(R u57 Z2928 57),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3944,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1133 21),(R u120 Z2054 120),(R u121 Z2934 121)⟩,⟨⟨Z262,Z4047,Z262,Z262⟩,(R u21 Z1449 21),Z2265,(R u62 Z3276 62)⟩,⟨(R (R Z587 u16 16) u44 44),Z1734,Z2416,Z3612⟩,⟨Z924,(R u37 Z1878 37),Z2649,Z3822⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3967,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1213 96),(R u121 Z2109 121),(R u57 Z3002 57)⟩,⟨⟨(R u65 Z441 65),Z4093,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1521 u32 32),(R u101 Z2311 101),Z3412⟩,⟨Z681,Z1765,(R (R Z2458 u16 16) u44 44),Z3668⟩,⟨Z968,(R u37 Z1910 37),(R u101 (R u85 Z2745 85) 101),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3995,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2166,(R u57 Z3117 57)⟩,⟨⟨Z484,Z4116,Z484,Z484⟩,(R u96 Z1583 96),(R u62 Z2345 62),Z3500⟩,⟨(R Z776 u75 75),Z1808,Z2548,Z3724⟩,⟨Z1016,(R u37 Z1961 37),(R Z2829 u56 56),Z3897⟩⟩,⟨⟨⟨Z176,Z4026,Z176,Z176⟩,(R Z1337 u92 92),(R (R Z2222 u75 75) u123 123),Z3211⟩,⟨⟨Z505,Z4136,Z505,Z505⟩,(R u37 (R u1 Z1666 1) 37),Z2390,Z3559⟩,⟨(R u80 Z825 80),(R Z1844 u44 44),(R Z2593 u116 116),Z3778⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2016,(R (R u120 Z2909 120) u128 128),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3950,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1154,Z2064,(R u121 Z2942 121)⟩,⟨⟨Z309,Z4081,Z309,Z309⟩,(R u85 Z1475 85),Z2269,Z3321⟩,⟨(R (R Z615 u75 75) u92 92),Z1751,Z2424,Z3635⟩,⟨Z928,(R u101 Z1891 101),Z2656,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3971,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u120 (R u96 Z1223 96) 120),(R Z2139 u44 44),Z3052⟩,⟨⟨Z466,Z4102,Z466,Z466⟩,(R u96 Z1537 96),(R u101 Z2322 101),Z3427⟩,⟨(R Z697 u16 16),Z1774,(R u80 Z2465 80),Z3703⟩,⟨Z972,(R u101 Z1932 101),(R u62 Z2771 62),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4003,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1294,Z2170,(R u121 Z3150 121)⟩,⟨⟨Z491,Z4121,Z491,Z491⟩,(R u96 Z1588 96),Z2356,Z3506⟩,⟨(R u96 (R u80 Z809 80) 96),Z1814,(R Z2562 u58 58),Z3752⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1971 37),(R u120 Z2839 120),Z3905⟩⟩,⟨⟨⟨Z181,Z4031,Z181,Z181⟩,(R u91 Z1378 91),Z2253,Z3235⟩,⟨⟨Z513,Z4142,Z513,Z513⟩,(R u101 (R u65 Z1692 65) 101),Z2395,Z3566⟩,⟨(R u21 (R u1 Z849 1) 21),Z1851,Z2615,Z3784⟩,⟨(R u21 Z1085 21),Z2024,(R u57 Z2921 57),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3954,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1166 85),(R u57 Z2076 57),(R u121 Z2974 121)⟩,⟨⟨Z360,Z4085,Z360,Z360⟩,Z1496,Z2274,Z3328⟩,⟨Z622,Z1755,Z2428,Z3653⟩,⟨(R Z933 u81 81),(R u101 Z1898 101),Z2663,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3975,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 (R u96 Z1228 96) 120),(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3100 u92 92) u116 116) u123 123) u128 128)⟩,⟨⟨Z473,Z4106,Z473,Z473⟩,(R Z1551 u126 126),(R u62 Z2332 62),Z3439⟩,⟨Z737,Z1787,(R u80 Z2479 80),Z3712⟩,⟨Z989,(R u101 Z1937 101),(R u120 Z2792 120),Z3880⟩⟩,⟨⟨⟨Z151,Z4015,Z151,Z151⟩,(R u28 Z1302 28),(R Z2194 u44 44),(R u62 Z3167 62)⟩,⟨⟨Z497,Z4126,Z497,Z497⟩,(R u91 Z1597 91),(R Z2379 u126 126),Z3515⟩,⟨(R u80 Z814 80),Z1821,(R Z2567 u58 58),Z3760⟩,⟨(R u21 Z1048 21),(R u101 Z1985 101),Z2850,Z3910⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2257,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z521,Z4148,Z521,Z521⟩,Z1712,Z2401,Z3582⟩,⟨Z899,Z1862,Z2620,Z3791⟩,⟨(R u85 Z1107 85),(R Z2035 u56 56),(R u57 Z2925 57),Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3960,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1182,(R u121 Z2096 121),(R u121 Z2981 121)⟩,⟨⟨Z406,Z4089,Z406,Z406⟩,(R u62 Z1510 62),(R u37 Z2291 37),Z3339⟩,⟨(R Z669 u69 69),Z1760,Z2437,Z3661⟩,⟨Z943,(R u37 Z1906 37),(R u37 (R u21 Z2719 21) 37),Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3983,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1256 u27 27),Z2160,Z3105⟩,⟨⟨Z478,Z4111,Z478,Z478⟩,(R (R Z1574 u27 27) u32 32),Z2340,Z3463⟩,⟨(R Z749 u16 16),Z1798,(R u121 Z2516 121),Z3718⟩,⟨(R u28 Z1000 28),Z1957,Z2823,Z3885⟩⟩,⟨⟨⟨Z159,Z4022,Z159,Z159⟩,Z1331,(R Z2217 u123 123),(R u62 (R Z3180 u58 58) 62)⟩,⟨⟨Z501,Z4132,Z501,Z501⟩,(R u96 (R u80 Z1640 80) 96),Z2386,Z3524⟩,⟨(R u96 (R u80 Z819 80) 96),(R Z1839 u44 44),(R Z2589 u116 116),Z3764⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R u120 Z2901 120),Z3918⟩⟩,⟨⟨⟨Z190,Z4042,Z190,Z190⟩,(R u28 Z1410 28),Z2261,(R Z3263 u123 123)⟩,⟨⟨Z565,Z4157,Z565,Z565⟩,Z1727,Z2411,Z3596⟩,⟨Z920,(R Z1868 u116 116),(R (R Z2642 u116 116) u123 123),Z3816⟩,⟨(R u85 Z1111 85),Z2048,(R (R u57 Z2929 57) u58 58),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3947,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1140 21),Z2055,(R u121 Z2939 121)⟩,⟨⟨(R Z270 u5 5),Z4049,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1455 21),Z2266,Z3317⟩,⟨(R u80 Z602 80),Z1735,Z2418,Z3613⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),Z2650,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3968,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u120 (R u96 Z1217 96) 120),Z2117,(R u57 Z3010 57)⟩,⟨⟨(R Z455 u75 75),Z4097,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u96 Z1527 96),(R u101 Z2313 101),Z3415⟩,⟨(R Z692 u16 16),Z1770,(R Z2459 u16 16),Z3670⟩,⟨Z969,(R u37 Z1911 37),(R u101 (R u85 Z2746 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3997,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2167,(R u57 Z3118 57)⟩,⟨⟨Z486,Z4117,Z486,Z486⟩,(R u96 (R u91 Z1584 91) 96),(R u62 Z2346 62),Z3501⟩,⟨(R u80 Z804 80),Z1809,Z2553,Z3733⟩,⟨Z1018,(R u37 Z1962 37),(R Z2830 u56 56),Z3900⟩⟩,⟨⟨⟨Z177,Z4027,Z177,Z177⟩,(R Z1338 u92 92),Z2250,Z3232⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,(R u37 (R u1 Z1672 1) 37),Z2391,Z3560⟩,⟨(R u21 (R u1 Z836 1) 21),Z1846,Z2594,Z3780⟩,⟨Z1076,Z2018,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3951,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨⟨(R Z349 u69 69),Z4082,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1488 85),Z2270,Z3322⟩,⟨Z618,Z1752,Z2425,Z3641⟩,⟨Z929,(R u101 Z1894 101),Z2657,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3972,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1225 96),(R (R Z2140 u44 44) u58 58),(R u28 Z3070 28)⟩,⟨⟨Z469,Z4103,Z469,Z469⟩,(R u96 Z1538 96),Z2325,Z3432⟩,⟨Z722,Z1775,(R u80 Z2468 80),Z3707⟩,⟨(R u91 Z980 91),(R u101 Z1933 101),(R u62 Z2773 62),Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4005,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1296,(R Z2191 u44 44),(R Z3155 u126 126)⟩,⟨⟨Z492,Z4123,Z492,Z492⟩,(R u96 Z1589 96),Z2362,Z3509⟩,⟨(R u80 Z810 80),Z1817,(R Z2563 u58 58),Z3756⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1972 37),(R u120 Z2840 120),Z3907⟩⟩,⟨⟨⟨Z182,Z4033,Z182,Z182⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2254,Z3236⟩,⟨⟨Z516,Z4143,Z516,Z516⟩,(R u101 (R u65 Z1698 65) 101),Z2398,Z3568⟩,⟨Z883,Z1853,Z2616,Z3786⟩,⟨(R u85 Z1103 85),Z2026,(R u57 Z2922 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R u121 Z2975 121)⟩,⟨⟨(R Z377 u16 16),Z4086,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1500,Z2275,Z3331⟩,⟨Z645,Z1756,Z2430,Z3654⟩,⟨(R Z934 u81 81),(R u101 Z1901 101),Z2667,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,Z2152,(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨Z474,Z4107,Z474,Z474⟩,Z1553,Z2333,Z3452⟩,⟨Z738,Z1788,(R Z2482 u128 128),Z3713⟩,⟨(R u28 Z991 28),(R u101 Z1938 101),(R u120 Z2795 120),Z3881⟩⟩,⟨⟨⟨Z152,Z4017,Z152,Z152⟩,Z1305,(R Z2195 u44 44),(R u62 Z3173 62)⟩,⟨⟨Z498,Z4127,Z498,Z498⟩,(R u91 Z1598 91),Z2382,Z3517⟩,⟨(R u96 (R u80 Z815 80) 96),Z1824,Z2573,Z3761⟩,⟨(R u21 Z1050 21),(R u101 Z1986 101),Z2852,Z3911⟩⟩,⟨⟨⟨Z187,Z4039,Z187,Z187⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2258,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,Z1723,Z2402,Z3586⟩,⟨Z901,(R Z1865 u116 116),Z2636,Z3792⟩,⟨(R u85 Z1108 85),Z2042,(R u57 Z2926 57),Z3934⟩⟩⟩,⟨⟨⟨⟨Z35,Z3961,Z35,Z35⟩,Z1188,(R u121 Z2100 121),(R u121 Z2982 121)⟩,⟨⟨(R u1 Z408 1),Z4090,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u62 Z1518 62),Z2299,Z3341⟩,⟨(R Z670 u69 69),Z1761,Z2443,Z3663⟩,⟨Z946,(R u37 Z1907 37),(R u37 (R u21 Z2720 21) 37),Z3862⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3989,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2163,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z479,Z4113,Z479,Z479⟩,(R (R Z1576 u27 27) u32 32),(R u62 Z2341 62),Z3467⟩,⟨(R u80 Z754 80),Z1799,(R Z2537 u81 81),Z3719⟩,⟨(R u28 Z1006 28),Z1958,Z2824,Z3886⟩⟩,⟨⟨⟨Z160,Z4023,Z160,Z160⟩,Z1334,(R (R Z2219 u75 75) u123 123),(R u62 (R Z3181 u58 58) 62)⟩,⟨⟨Z502,Z4133,Z502,Z502⟩,(R u96 (R u80 Z1646 80) 96),Z2387,Z3525⟩,⟨(R u96 (R u80 Z820 80) 96),(R Z1840 u44 44),(R Z2590 u116 116),Z3773⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3919⟩⟩,⟨⟨⟨Z247,Z4043,Z247,Z247⟩,(R u28 Z1414 28),Z2262,(R u62 Z3265 62)⟩,⟨⟨(R u28 Z568 28),Z4160,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1728,Z2413,Z3598⟩,⟨Z921,(R Z1869 u116 116),(R (R Z2644 u116 116) u123 123),Z3817⟩,⟨(R u85 Z1112 85),(R u120 Z2049 120),(R u121 Z2931 121),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3948,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1142 21),(R u120 Z2056 120),(R u121 Z2940 121)⟩,⟨⟨Z290,Z4079,Z290,Z290⟩,(R u21 Z1461 21),Z2267,Z3318⟩,⟨(R u80 Z604 80),Z1749,Z2420,Z3620⟩,⟨Z926,(R u101 Z1889 101),Z2651,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3969,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1219 96),Z2135,(R u57 Z3011 57)⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,(R u96 Z1529 96),(R u101 Z2316 101),Z3417⟩,⟨(R Z693 u16 16),Z1771,(R (R Z2460 u16 16) u44 44),Z3680⟩,⟨(R u91 Z970 91),(R u37 Z1913 37),Z2753,Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3999,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1288,Z2168,(R u121 Z3143 121)⟩,⟨⟨Z488,Z4118,Z488,Z488⟩,(R u96 (R u91 Z1585 91) 96),Z2347,Z3503⟩,⟨(R u96 (R u80 Z806 80) 96),Z1811,Z2554,Z3735⟩,⟨(R Z1036 u92 92),(R u37 Z1969 37),(R u120 Z2837 120),Z3901⟩⟩,⟨⟨⟨Z178,Z4028,Z178,Z178⟩,Z1339,Z2251,Z3233⟩,⟨⟨Z507,Z4140,Z507,Z507⟩,(R u37 (R u1 Z1677 1) 37),Z2392,Z3561⟩,⟨(R u21 (R u1 Z842 1) 21),Z1848,Z2600,Z3782⟩,⟨(R u21 Z1081 21),Z2020,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3952,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1157 85),(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨⟨(R Z352 u69 69),Z4083,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1490 85),Z2271,Z3325⟩,⟨Z619,Z1753,Z2426,Z3645⟩,⟨(R Z930 u81 81),(R u101 Z1895 101),Z2661,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3973,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u120 (R u96 Z1226 96) 120),(R (R Z2141 u44 44) u58 58),(R (R Z3073 u44 44) u58 58)⟩,⟨⟨Z471,Z4104,Z471,Z471⟩,(R u96 Z1540 96),Z2329,Z3433⟩,⟨Z724,Z1782,(R u80 Z2470 80),Z3708⟩,⟨(R u91 Z982 91),(R u101 Z1934 101),(R Z2776 u56 56),Z3878⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,(R u28 Z1299 28),(R Z2192 u44 44),(R u62 Z3162 62)⟩,⟨⟨Z495,Z4124,Z495,Z495⟩,(R u91 Z1592 91),Z2366,Z3512⟩,⟨(R u96 (R u80 Z811 80) 96),Z1818,(R Z2565 u58 58),Z3758⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1974 37),(R u120 Z2841 120),Z3908⟩⟩,⟨⟨⟨Z183,Z4036,Z183,Z183⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2255,Z3237⟩,⟨⟨Z517,Z4145,Z517,Z517⟩,(R u101 (R u65 Z1703 65) 101),Z2399,Z3569⟩,⟨Z897,Z1857,Z2618,Z3787⟩,⟨(R u85 Z1104 85),Z2029,(R u57 Z2923 57),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3956,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1168 85),Z2086,(R u121 Z2976 121)⟩,⟨⟨(R Z378 u16 16),Z4087,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1506,Z2276,Z3333⟩,⟨Z651,Z1757,Z2432,Z3656⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37),Z3859⟩⟩,⟨⟨⟨Z88,Z3980,Z88,Z88⟩,(R u57 Z1242 57),Z2157,(R (R (R Z3102 u92 92) u116 116) u123 123)⟩,⟨⟨Z475,Z4108,Z475,Z475⟩,Z1569,(R u62 Z2335 62),Z3454⟩,⟨(R Z747 u16 16),Z1796,(R u57 Z2490 57),Z3715⟩,⟨Z992,(R u101 Z1939 101),(R Z2804 u126 126),Z3882⟩⟩,⟨⟨⟨Z156,Z4020,Z156,Z156⟩,(R Z1313 u58 58),Z2201,(R u62 Z3178 62)⟩,⟨⟨Z499,Z4128,Z499,Z499⟩,Z1599,Z2383,Z3519⟩,⟨(R u80 Z816 80),Z1825,Z2577,Z3762⟩,⟨(R u21 Z1052 21),(R u101 Z1987 101),Z2858,Z3915⟩⟩,⟨⟨⟨Z188,Z4040,Z188,Z188⟩,(R u28 Z1408 28),Z2259,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z530,Z4153,Z530,Z530⟩,Z1724,Z2404,Z3587⟩,⟨Z903,Z1866,Z2639,Z3810⟩,⟨(R u85 Z1109 85),(R u120 Z2043 120),(R u57 Z2927 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3963,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1194,(R u121 Z2102 121),(R u57 Z3000 57)⟩,⟨⟨(R u1 Z414 1),Z4091,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u62 Z1519 62),(R u101 Z2304 101),Z3372⟩,⟨Z671,Z1762,(R Z2456 u44 44),Z3665⟩,⟨(R Z957 u27 27),(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101),Z3863⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3990,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u121 Z1268 121),Z2164,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z480,Z4114,Z480,Z480⟩,(R (R Z1578 u27 27) u32 32),Z2342,Z3491⟩,⟨(R u80 Z759 80),Z1800,Z2541,Z3721⟩,⟨(R u28 Z1007 28),(R u37 Z1959 37),Z2826,Z3895⟩⟩,⟨⟨⟨Z161,Z4024,Z161,Z161⟩,(R Z1335 u92 92),(R (R Z2220 u75 75) u123 123),(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2388,Z3543⟩,⟨(R u96 (R u80 Z822 80) 96),(R Z1842 u44 44),(R Z2591 u116 116),Z3775⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3920⟩⟩,⟨⟨⟨Z258,Z4044,Z258,Z258⟩,(R (R u28 (R Z1415 u27 27) 28) u32 32),Z2263,(R u62 Z3267 62)⟩,⟨⟨(R u28 Z573 28),Z4161,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1729,Z2414,Z3604⟩,⟨Z922,(R Z1870 u116 116),(R (R Z2645 u116 116) u123 123),Z3820⟩,⟨Z1128,(R u120 Z2051 120),(R u121 Z2932 121),Z3941⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
