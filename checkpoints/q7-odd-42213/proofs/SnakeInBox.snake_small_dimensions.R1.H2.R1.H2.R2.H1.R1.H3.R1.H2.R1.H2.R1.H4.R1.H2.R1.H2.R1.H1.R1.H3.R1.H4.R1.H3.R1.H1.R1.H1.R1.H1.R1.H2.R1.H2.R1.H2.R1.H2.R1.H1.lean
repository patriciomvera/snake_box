import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2748104 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 3309935) (lf 141838207991812) (lf 141838207991812)) (lf 10551960982613777367054) (lf 5839052807) (lf 1071983720075411622)) (node (lf 92919001391241) (lf 1384489) (lf 7583965263) (lf 13577312605488510795824)) (node (lf 15944596496403) (lf 62125695639569) (lf 1794139) (lf 17249050849)) (node (lf 1261021641035644936) (lf 16845856923) (lf 15101321423) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (lf 123705863954577) (lf 1477237857751433224) (lf 131957033582820)) (node (lf 774704907479523460) (lf 163831125229612) (lf 132506252353681) (lf 2056419)) (node (lf 86321931657363) (lf 12148170899) (lf 53332555816989) (lf 3547567)) (node (lf 7969822190145161576596) (lf 139100906021045) (lf 1585320401457348688) (lf 3211591))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (lf 55528894341157) (lf 7315496973) (lf 132507057823917)) (node (lf 113811198828687) (lf 11611185293) (lf 186923151433748) (lf 68726792364093)) (node (lf 6641530511650192507012) (lf 828761849185206420) (lf 123709890977949) (lf 3277079)) (node (lf 120409073901723) (lf 1564859) (lf 9445746397716005191888) (lf 3391829))) (node (node (node (lf 2751537159) (lf 131955623329876) (lf 2751537159) (lf 2751537159)) (lf 1026915284316102788) (lf 6375989319) (lf 132507192058063)) (node (lf 7674638256168252850312) (lf 12819226791) (lf 122610110881943) (lf 17249034479)) (node (lf 87421443301511) (lf 104465551376534) (lf 9298154428528259072156) (lf 3309861)) (node (lf 121506840682645) (lf 6778691653) (lf 130307497435301) (lf 3408225)))) (node (node (node (node (lf 9798992004) (lf 3457393) (lf 9798992004) (lf 9798992004)) (lf 105014032031887) (lf 118211393151111) (lf 57731273498665)) (node (lf 756688309946753158) (lf 10920940892388331929608) (lf 7583965261) (lf 132507192107185)) (node (lf 46732801122323) (lf 132503030849705) (lf 1558297154291458074) (lf 3162371)) (node (lf 153933305774088) (lf 8389107771) (lf 122610245099679) (lf 3506485))) (node (node (node (lf 13221601413) (lf 83572547584016) (lf 13221601413) (lf 13221601413)) (lf 123705863905425) (lf 181425459019852) (lf 1941613)) (node (lf 17043571204103) (lf 12483674284) (lf 1080987069898670224) (lf 1859763)) (node (lf 117108525670547) (lf 33538661720085) (lf 68725987057749) (lf 3178765)) (node (lf 17044376608787) (lf 139100905971869) (lf 123710025212065) (lf 3424585))) (node (node (node (lf 11208302727) (lf 116558836432926) (lf 11208302727) (lf 11208302727)) (lf 10773348927599370608644) (lf 14027432077) (lf 139104127590605)) (node (lf 1187857) (lf 15906218125) (lf 117112149942421) (lf 1711436585126035516)) (node (lf 1237015) (lf 12416606375) (lf 123709890928845) (lf 3473689)) (node (lf 981886983818403986) (lf 1564831) (lf 9445746397715736690848) (lf 3539285))) (node (node (node (lf 1677795333) (lf 131956428636256) (lf 1677795333) (lf 1677795333)) (lf 56628003282983) (lf 14027448519) (lf 132507191861423)) (node (lf 1234000593027235859) (lf 16040583343) (lf 999917878962176150) (lf 17248936127)) (node (lf 118207768879239) (lf 101716973658265) (lf 53332690001999) (lf 3326247)) (node (lf 8117414157133615939732) (lf 125908377247941) (lf 1062975421309026468) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3162487) (lf 4630585349) (lf 4630585349)) (lf 8191210140627843104910) (lf 126457663250566) (lf 7584161893)) (node (lf 86321394720901) (lf 6789194545579406164104) (lf 7583965201) (lf 141303419363505)) (node (lf 29138736029701) (lf 132503030833297) (lf 16846151899) (lf 3252619)) (node (lf 119307280507017) (lf 8389107765) (lf 14967038111) (lf 3408193))) (node (node (node (lf 7231862348606289805445) (lf 1179664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1008894837821472912) (lf 14631420108) (lf 68727060930605)) (node (lf 87420906365063) (lf 7315267629) (lf 14295916691) (lf 25099550806)) (node (lf 117108525703317) (lf 169328347742228) (lf 68725987057693) (lf 3408145)) (node (lf 10404369013426501156891) (lf 1135011022429913244) (lf 141302345490593) (lf 3162443))) (node (node (node (lf 13355835527) (lf 116559507521576) (lf 13355835527) (lf 13355835527)) (lf 99517145063557) (lf 15906611405) (lf 1080994217999302828)) (node (lf 10035389090457605734408) (lf 4228259887) (lf 972894631594852500) (lf 139105067180221)) (node (lf 47830836387863) (lf 12416508055) (lf 123709890863261) (lf 3326235)) (node (lf 10478164998020038606868) (lf 175926021685296) (lf 1876069) (lf 3244381))) (node (node (node (lf 2751668233) (lf 1966192) (lf 2751668233) (lf 2751668233)) (lf 127005338443943) (lf 14966972615) (lf 16040714415)) (node (lf 14161191059) (lf 3288719401) (lf 123709622509781) (lf 16846151871)) (node (lf 14429642899) (lf 4228341787) (lf 52232641437727) (lf 3506473)) (node (lf 1302559) (lf 125358554316997) (lf 131407277777095) (lf 3457381)))) (node (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 88521357631633) (lf 1477224662940811272) (lf 132506789404901)) (node (lf 112710479126669) (lf 8560118009301034123400) (lf 132505178595473) (lf 9445818464107210014896)) (node (lf 46732801187861) (lf 1080961229026295952) (lf 9224371956933029675162) (lf 3350935)) (node (lf 119309428072601) (lf 33538661785629) (lf 53332690051153) (lf 3522881))) (node (node (node (lf 4764803079) (lf 117657945423896) (lf 4764803079) (lf 4764803079)) (lf 55528357437477) (lf 5436448781) (lf 13429788193594314162220)) (node (lf 113810124972175) (lf 11879686309) (lf 981902380739747986) (lf 2056411)) (node (lf 99516339626117) (lf 103916265447573) (lf 105181121531399715726917660) (lf 3178773)) (node (lf 120407060603027) (lf 4228341791) (lf 141302345474209) (lf 3293515))) (node (node (node (lf 7305658333200028598407) (lf 131953475846196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229502117) (lf 1695823) (lf 62129856897103)) (node (lf 6493974569610265067656) (lf 11879702695) (lf 52232641372183) (lf 1153060609606910140)) (node (lf 10256777031044682629126) (lf 104465954128038) (lf 139103053717661) (lf 3359007)) (node (lf 103914654638235) (lf 21475328048) (lf 1603338648727093284) (lf 3211615))) (node (node (lf 92919001325703) (lf 11745419399) (lf 14966972559) (lf 62129722499121)) (node (lf 12013756563) (lf 3288703017) (lf 123159866687700) (lf 140754267390142)) (node (lf 14429642887) (lf 16845873339) (lf 123710025195679) (lf 3244331)) (node (lf 52231030431767) (lf 1630279) (lf 1071984270166999238) (lf 3244397))))) (node (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (lf 88521357615255) (lf 6912794631) (lf 1908841)) (node (lf 684626317392527492) (lf 26940786647049) (lf 5436465169) (lf 13577312605488242360368)) (node (lf 29138736029715) (lf 7583703057) (lf 6376104027) (lf 17248952545)) (node (lf 153933305790484) (lf 9224227824150620029082) (lf 123710025097375) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (lf 88521223381137) (lf 647245) (lf 128108541542568)) (node (lf 918828891648401540) (lf 1433773) (lf 1080987069898670284) (lf 2056403)) (node (lf 99516071190675) (lf 1532083) (lf 68725718605909) (lf 3358983)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 193520556818512) (lf 3293511))) (node (node (node (lf 79187223900077411688054791) (lf 131951865233436) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 55528894275589) (lf 14027432133) (lf 139104396091597)) (node (lf 927837190414786694) (lf 15906218149) (lf 186922681532436) (lf 208915598770268)) (node (lf 7822122132367603810436) (lf 846776247694688404) (lf 139103053766869) (lf 3375385)) (node (lf 837756402579759250) (lf 12819325087) (lf 8302034753247350751392) (lf 3424597))) (node (node (node (lf 13745036271621) (lf 1736788) (lf 13745036271621) (lf 13745036271621)) (lf 1026919682362613892) (lf 7449731143) (lf 132507192058031)) (node (lf 7674638256168252833928) (lf 11745419407) (lf 119311441649815) (lf 17249034463)) (node (lf 10671562903) (lf 12416622761) (lf 1826911) (lf 3211559)) (node (lf 121508719763613) (lf 5704818693) (lf 1062977070778040516) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (lf 7010483411371519295630) (lf 127007486173319) (lf 7584161895)) (node (lf 756688309946753156) (lf 10920940892388331913224) (lf 62128917192781) (lf 141303419363561)) (node (lf 15944596496389) (lf 132503030849681) (lf 14967087323) (lf 3187075)) (node (lf 88520954929301) (lf 68723570860085) (lf 14967070879) (lf 3522869))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (lf 725166411895472272) (lf 1695949) (lf 68727060930661)) (node (lf 43432789811215) (lf 1417261) (lf 1080987069898653840) (lf 1728691)) (node (lf 117110136283283) (lf 1387141674136010772) (lf 53332555767837) (lf 3244301)) (node (lf 32437673631771) (lf 139100905906333) (lf 123710025179345) (lf 3457353))) (node (node (node (lf 13355786375) (lf 131951999451166) (lf 13355786375) (lf 13355786375)) (lf 99517413531813) (lf 14832738501) (lf 139104127590573)) (node (lf 44533509398537) (lf 8707709976289488437388) (lf 121510599237829) (lf 1711436585126035516)) (node (lf 17044108140563) (lf 12416606359) (lf 139103322218709) (lf 3490073)) (node (lf 981886983952621714) (lf 12819226783) (lf 9445746396616225063072) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 1835104) (lf 22541666230281) (lf 22541666230281)) (lf 56627600613383) (lf 14966989007) (lf 16040911055)) (node (lf 10134659219) (lf 16040452239) (lf 972895731106496662) (lf 17248805055)) (node (lf 14429659287) (lf 101716906541208) (lf 53332690001951) (lf 3408169)) (node (lf 8117414157133615939724) (lf 117111747289221) (lf 1062977070777794724) (lf 3539297)))) (node (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (lf 8191210140627843072142) (lf 126458200121478) (lf 62129454227497)) (node (lf 95117487743109) (lf 8560118009301034123428) (lf 62128917192721) (lf 132507057660081)) (node (lf 46730922074117) (lf 132503030800529) (lf 14967070875) (lf 3260675)) (node (lf 119307280490633) (lf 4094009373) (lf 14966972575) (lf 3440961))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 1008894837687255184) (lf 1679437) (lf 68726792429645)) (node (lf 96216999387271) (lf 4094009381) (lf 14698602707) (lf 2072827)) (node (lf 99516071190661) (lf 1387141674136010772) (lf 68725718556749) (lf 3457297)) (node (lf 87421711769747) (lf 1135011022429847708) (lf 123709890961617) (lf 3195211))) (node (node (node (lf 11208417415) (lf 117659019165736) (lf 11208417415) (lf 11208417415)) (lf 125906229469349) (lf 14832738445) (lf 1135039063399170220)) (node (lf 88520417992841) (lf 3288719375) (lf 990909030104334484) (lf 141304224653501)) (node (lf 47830433718279) (lf 12819259543) (lf 139103322218653) (lf 3440925)) (node (lf 10478164998020038606860) (lf 21475344444) (lf 59930162274341) (lf 3277149))) (node (node (node (lf 79790579942186610048679940) (lf 138554572243056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11342766215) (lf 16040714439) (lf 1080995317645164718)) (node (lf 10403111059) (lf 62125695688745) (lf 119311441764505) (lf 16040845503)) (node (lf 10671546503) (lf 12819341499) (lf 12913148743045081579550) (lf 3522857)) (node (lf 52228882915351) (lf 116561924366468) (lf 128108608413863) (lf 3506533)))) (node (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (lf 123705863954589) (lf 12101532530699875680264) (lf 128108608659625)) (node (lf 112711552868493) (lf 8560118009301034107016) (lf 132506252353741) (lf 9445818464107209818288)) (node (lf 46732801122309) (lf 1080961228892078224) (lf 1810525) (lf 3416479)) (node (lf 119309428007049) (lf 68723570810925) (lf 1585320401457348688) (lf 3547567))) (node (node (node (lf 1543626759) (lf 1245208) (lf 1543626759) (lf 1543626759)) (lf 29139809902597) (lf 6241755205) (lf 13429788191944442740780)) (node (lf 113811198713999) (lf 12685025453) (lf 1744981) (lf 2056379)) (node (lf 117108525670533) (lf 101716973625493) (lf 105181121517887267174711324) (lf 3277077)) (node (lf 120409073885339) (lf 4228243487) (lf 141302345441489) (lf 3342667))) (node (node (node (lf 1122313) (lf 1474612) (lf 1122313) (lf 1122313)) (lf 125905692565637) (lf 5436465223) (lf 62129856897071)) (node (lf 7674566190327676371080) (lf 12819243183) (lf 6376054807) (lf 1153060609606779068)) (node (lf 87421443301523) (lf 104465954128022) (lf 139103053652125) (lf 3522847)) (node (lf 121506840682651) (lf 1613893) (lf 13134568226422339960868) (lf 3293535))) (node (node (lf 84122371432581) (lf 15503581351) (lf 16040714383) (lf 13577312605488510992464)) (node (lf 14161240211) (lf 7583703085) (lf 119311374647448) (lf 140753462083774)) (node (lf 7895918115861830975622) (lf 12819325083) (lf 123710025162959) (lf 3260715)) (node (lf 52231030431759) (lf 5839118407) (lf 1071984270166999206) (lf 3309933))))) (node (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (lf 122606352326807) (lf 12027736550504854511622) (lf 62129454243941)) (node (lf 756683911430455428) (lf 10920940892388331929636) (lf 62128917192783) (lf 13577312604388730732592)) (node (lf 46730922074131) (lf 91882494582086001678942224) (lf 6241869851) (lf 141304224686305)) (node (lf 1261021641035644936) (lf 1548349) (lf 15101321375) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (lf 123705863938201) (lf 745549) (lf 131957033582760)) (node (lf 918828892453707908) (lf 1532077) (lf 1008921229322190992) (lf 2056371)) (node (lf 117108257235091) (lf 1466515) (lf 68725718605853) (lf 3383707)) (node (lf 7969822190145161576584) (lf 103915996946589) (lf 193520556802128) (lf 3342663))) (node (node (node (lf 9597689991) (lf 1277980) (lf 9597689991) (lf 9597689991)) (lf 10773132750418941878276) (lf 14832771277) (lf 139104396091565)) (node (lf 927837191354318991) (lf 12684992653) (lf 1531274456545656852) (lf 208915598770236)) (node (lf 7822230218758660702340) (lf 846777897163456660) (lf 121510733455517) (lf 3408153)) (node (lf 981871590655615122) (lf 12819226783) (lf 9445746397716005191840) (lf 3473749))) (node (node (node (lf 1140924421) (lf 123159664394326) (lf 1140924421) (lf 1140924421)) (lf 1026919682631049348) (lf 7449862223) (lf 16175194319)) (node (lf 1543675923) (lf 16040452263) (lf 122609976533143) (lf 17249034431)) (node (lf 118208171548823) (lf 12416622745) (lf 53332690034775) (lf 3227943)) (node (lf 6936696433977169445004) (lf 55531042021381) (lf 1062977070778040484) (lf 3473761)))) (node (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (lf 8191075032088930599054) (lf 127008023044231) (lf 62129454243881)) (node (lf 42333143932933) (lf 128105521160359) (lf 7584096337) (lf 132507192074417)) (node (lf 29139004497941) (lf 97318390276241) (lf 16846135515) (lf 3195139)) (node (lf 119307280507029) (lf 4094074925) (lf 14967038159) (lf 3277119))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (lf 1008894837821505688) (lf 1794253) (lf 62129722662989)) (node (lf 43433863667727) (lf 3288703013) (lf 14430150867) (lf 137454121795762)) (node (lf 86321931657349) (lf 169328817643556) (lf 68725987057741) (lf 3293453)) (node (lf 50029859676187) (lf 851282596235411612) (lf 141302345490649) (lf 3490121))) (node (node (node (lf 10134610055) (lf 1294366) (lf 10134610055) (lf 10134610055)) (lf 95119098552453) (lf 15906480325) (lf 130307497500845)) (node (lf 10035389073414974177288) (lf 1433647) (lf 990910679573217476) (lf 141304224768221)) (node (lf 47830433718291) (lf 12819308711) (lf 123709890928797) (lf 3522841)) (node (lf 1286173) (lf 4228358193) (lf 15504023779) (lf 3391835))) (node (node (node (lf 1677860873) (lf 1867876) (lf 1677860873) (lf 1677860873)) (lf 1324114368627269638) (lf 16040730831) (lf 16040911023)) (node (lf 10403094675) (lf 8781505959783715618958) (lf 999917878962077846) (lf 16846282975)) (node (lf 10671546515) (lf 1531963) (lf 53332689936415) (lf 3424553)) (node (lf 8117414155484147122316) (lf 125907840311429) (lf 1892455) (lf 3391845)))) (node (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (lf 8191210140077751713934) (lf 7047012361) (lf 7047258153)) (node (lf 112709673787525) (lf 8560081976655523119240) (lf 132506252353743) (lf 141303419314353)) (node (lf 46732801155093) (lf 1080961229026328744) (lf 14698569883) (lf 3293443)) (node (lf 119309428007061) (lf 8389107757) (lf 8265145767599913156766) (lf 3473729))) (node (node (node (lf 1543577607) (lf 98966247473176) (lf 1543577607) (lf 1543577607)) (lf 1351717) (lf 6241787981) (lf 68726792429613)) (node (lf 113809185431687) (lf 7315234853) (lf 14430134419) (lf 16980599003)) (node (lf 117108257235077) (lf 1387141674136010772) (lf 68725718556701) (lf 3391763)) (node (lf 102815008792731) (lf 1135011022027194524) (lf 141302345474265) (lf 3244363))) (node (node (node (lf 13355901063) (lf 1376296) (lf 13355901063) (lf 13355901063)) (lf 125905424130181) (lf 15906480269) (lf 1135037413527748780)) (node (lf 114909770817679) (lf 4228243495) (lf 990910679573102740) (lf 139104127525053)) (node (lf 47830836371475) (lf 12013854871) (lf 139103053717709) (lf 3490077)) (node (lf 10478164998020038557708) (lf 175926021685296) (lf 1603340847951945796) (lf 3293533))) (node (node (node (lf 84122371432583) (lf 2064508) (lf 84122371432583) (lf 84122371432583)) (lf 15503532199) (lf 13893165199) (lf 1974385)) (node (lf 12013723795) (lf 3288719377) (lf 123709622509721) (lf 140754267521246)) (node (lf 118208171532423) (lf 12685107379) (lf 123710025195735) (lf 3162411)) (node (lf 52231030431771) (lf 125358017388676) (lf 131407143526599) (lf 3539301)))) (node (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (lf 88521357598865) (lf 1477237857080344584) (lf 132506789404841)) (node (lf 112710479093893) (lf 385069) (lf 123709085556881) (lf 9445818464106941382832)) (node (lf 83418980732527781374738436) (lf 1482931) (lf 53332555817045) (lf 3449251)) (node (lf 6789122479188201341064) (lf 68723570810909) (lf 1585320401457348688) (lf 3178821))) (node (node (node (lf 2617434119) (lf 98966515908636) (lf 2617434119) (lf 2617434119)) (lf 55528894308389) (lf 5167947789) (lf 139104396091621)) (node (lf 96217938911367) (lf 15906250925) (lf 51132995510293) (lf 16846119099)) (node (lf 117110136348821) (lf 846777897163571364) (lf 123709890978005) (lf 3293461)) (node (lf 102815008776339) (lf 1432179320012783646) (lf 123709622460577) (lf 3359055))) (node (node (node (lf 22541666164743) (lf 117661971955796) (lf 22541666164743) (lf 22541666164743)) (lf 125906229436549) (lf 6376005711) (lf 1648378493358686254)) (node (lf 7674638247921714299016) (lf 11879702671) (lf 1540282755446259734) (lf 1139548160517701820)) (node (lf 10268893331) (lf 101167016493206) (lf 8265136760400524181660) (lf 3178789)) (node (lf 103914386186381) (lf 5704884293) (lf 125909316706469) (lf 3318163))) (node (node (lf 92918464454789) (lf 15503515783) (lf 1712209) (lf 13577312605488510992432)) (node (lf 7748434236364146507923) (lf 3288670225) (lf 123159866687640) (lf 137454927200446)) (node (lf 1253401) (lf 16845889723) (lf 15101321431) (lf 3309867)) (node (lf 10551960982613777399830) (lf 6912860231) (lf 1044962122311188646) (lf 3342701))))) (node (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 122606218076311) (lf 127008023109831) (lf 7047274597)) (node (lf 756688309476966532) (lf 10920940888539839889416) (lf 6510223437) (lf 132507192107241)) (node (lf 29139004465171) (lf 97318524493969) (lf 6376087579) (lf 141304157569248)) (node (lf 153933305790472) (lf 4094124085) (lf 14967070935) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (lf 123705863938193) (lf 745551) (lf 131957033566376)) (node (lf 1171471) (lf 1532079) (lf 1080978823360118928) (lf 1859795)) (node (lf 99516339626131) (lf 1482805) (lf 53332555767885) (lf 3211529)) (node (lf 7969822190145161560200) (lf 139100905971885) (lf 141302345490653) (lf 3408201))) (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (lf 10773348923201055662084) (lf 15906513101) (lf 132507057627309)) (node (lf 927837191354310790) (lf 15906349229) (lf 1531274456545656852) (lf 208915598639164)) (node (lf 7822230220957683957892) (lf 12819308723) (lf 139103053766813) (lf 3424537)) (node (lf 981886983952629915) (lf 1564847) (lf 9445746397716005126304) (lf 3490133))) (node (node (node (lf 22541666164741) (lf 1753174) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 100949364644900102929432590) (lf 16175194287)) (node (lf 1812127763) (lf 12819226767) (lf 999917878962176198) (lf 17248936159)) (node (lf 10268893319) (lf 12416524441) (lf 53332690034719) (lf 3309863)) (node (lf 8117288054694580748428) (lf 11953940565911115702276) (lf 1044961022799544484) (lf 3490145)))) (node (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (lf 8191210140627843104918) (lf 117661570228358) (lf 7047274537)) (node (lf 9887797121270329483268) (lf 101716705222821) (lf 6510223377) (lf 141303419363537)) (node (lf 46731190542357) (lf 132503030833321) (lf 14832853147) (lf 3227907)) (node (lf 88520954929289) (lf 4094074909) (lf 122609976598687) (lf 3350935))) (node (node (node (lf 13221798021) (lf 116557896908816) (lf 13221798021) (lf 13221798021)) (lf 1008894837821505680) (lf 1794255) (lf 68727060930637)) (node (lf 9961593105863934074886) (lf 4094042157) (lf 14698586323) (lf 843863)) (node (lf 99516339658901) (lf 169328817643540) (lf 53332555702301) (lf 3293455)) (node (lf 10404224882845128286226) (lf 1135011022429913260) (lf 141302345490641) (lf 3539273))) (node (node (node (lf 11208351879) (lf 98967321215016) (lf 11208351879) (lf 11208351879)) (lf 125905692598437) (lf 13758931085) (lf 139104127393965)) (node (lf 10035389090457605750792) (lf 3288719399) (lf 990910679573217428) (lf 139105067180253)) (node (lf 17044108140551) (lf 12819308695) (lf 139103322218701) (lf 3293467)) (node (lf 51131384569877) (lf 175926021685296) (lf 15436906723) (lf 3178845))) (node (node (node (lf 2751602697) (lf 1884262) (lf 2751602697) (lf 2751602697)) (lf 11745435815) (lf 14027448463) (lf 131407143362735)) (node (lf 12013707411) (lf 1450033) (lf 999917328870719638) (lf 16846282943)) (node (lf 118208171532435) (lf 4228358203) (lf 52232909938719) (lf 3457321)) (node (lf 8117414157133615890572) (lf 125908377182341) (lf 61029808136231) (lf 3424613)))) (node (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (lf 88521357631641) (lf 1477237857751449668) (lf 7584161833)) (node (lf 95118293082253) (lf 8560118005452542083208) (lf 123709085573265) (lf 9445818464107210014928)) (node (lf 29139004465157) (lf 1080961229026328720) (lf 16846119067) (lf 3326211)) (node (lf 119307817394313) (lf 8389107741) (lf 1843297) (lf 3506497))) (node (node (node (lf 2617319431) (lf 116558433779736) (lf 2617319431) (lf 2617319431)) (lf 29140078370853) (lf 7315529805) (lf 13429734148748914294828)) (node (lf 96217938927759) (lf 7315234829) (lf 14698569875) (lf 16980598971)) (node (lf 117110136316053) (lf 103916265447589) (lf 105180088500219139439820828) (lf 3490067)) (node (lf 120407194837147) (lf 1564735) (lf 141302345474257) (lf 3260747))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (lf 99517413499013) (lf 8707854109071898083468) (lf 1957999)) (node (lf 97317584773257) (lf 7449468967) (lf 1761367) (lf 1153060609606910172)) (node (lf 47830836371463) (lf 12819161239) (lf 121510330736797) (lf 3522845)) (node (lf 88521223397525) (lf 21475344432) (lf 1603340847951945764) (lf 3342685))) (node (node (lf 92918464454791) (lf 127004935774343) (lf 16040845519) (lf 62129722695729)) (node (lf 14161207443) (lf 7583703087) (lf 123709622493337) (lf 140754267521214)) (node (lf 14429708439) (lf 12685107355) (lf 15101321435) (lf 3195179)) (node (lf 52228882882575) (lf 125358554259588) (lf 131407143297191) (lf 3178861)))) (node (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (lf 123705863954585) (lf 1477237857751449608) (lf 132506789388457)) (node (lf 112711552966797) (lf 483373) (lf 132505178579089) (lf 9445818463007429755056)) (node (lf 83418980840616371454885892) (lf 12550840499) (lf 68725987057755) (lf 3514795)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 193520556818524) (lf 3227973))) (node (node (node (lf 4764917767) (lf 116558702215196) (lf 4764917767) (lf 4764917767)) (lf 55528088969221) (lf 7315628109) (lf 132507057823949)) (node (lf 113810124955783) (lf 12684992677) (lf 186923151433796) (lf 2072701)) (node (lf 117110136283269) (lf 846777897163571348) (lf 139103322218715) (lf 3227927)) (node (lf 120407194820755) (lf 12819325087) (lf 141302345441441) (lf 3375445))) (node (node (node (lf 1677795335) (lf 123159530176596) (lf 1677795335) (lf 1677795335)) (lf 810742502202318980) (lf 5436465167) (lf 16175194343)) (node (lf 7674638256168252850316) (lf 16040468655) (lf 122610110881991) (lf 1153060608667254972)) (node (lf 118207768879251) (lf 104465954029718) (lf 9298167940976811278492) (lf 3227941)) (node (lf 103914654638229) (lf 6778626117) (lf 128108474179749) (lf 3375457))) (node (node (lf 92919001325701) (lf 1035923583082487942) (lf 6510223439) (lf 111225344864161882050265136)) (node (lf 1220629) (lf 7583703081) (lf 123159866671256) (lf 17249050865)) (node (lf 1261021641035644936) (lf 12550824091) (lf 123710025162911) (lf 3326251)) (node (lf 10551960982613777399822) (lf 6912925767) (lf 1071984270166769830) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe3c36e85591089 0x20543f14877870a 0x167c43dc74710f3 0x21fe18e835a90fb) (w 0x220615f82c103c9 0x220e38e881f0d85 0x20143f6c81d0fd9 0x1c943e584dc910b)) (q (w 0x15ac392c1870e86 0x28e22780a2910f 0xcba444c56b09b9 0x1634273488b822a) (w 0x223e41387ca911b 0x1f84448c81d1035 0x113c22581ec9127 0x225e35485fa912b))) (q (q (w 0x10c405280b501b9 0x226e35186f49133 0x133c31e802d07e9 0x12bc35a86d7099a) (w 0x75c07681c2913b 0x7bc1bb81ca81db 0x1a8c267489f83ce 0x1b5a451c6d71143)) (q (w 0x59427448a58d66 0x22a6086832e914f 0x22ae19283230391 0x133a444c1511111) (w 0x20543a948ad826e 0x20743c847538f0a 0x22c640c87b2915f 0x1f7a459c6b30db5)))) (q (q (q (w 0xda442a48b5904e 0x1acc1d386da86d3 0x20543c248b78e02 0x22ee1e4835e9173) (w 0xd6a105c3c90415 0x20743e048bd8792 0x1f2a460c7e1117f 0x9d42fe47cb916a)) (q (w 0x230e3f487e6916b 0x231e2d188c58f2e 0x22bc3c148c987aa 0xcae19583cf1197) (w 0x1b62466c8150f85 0x1c0445948cf8d66 0x20f409b883e91a3 0x234e10b820c907f))) (q (q (w 0x235628d86290db9 0x1d5246bc63d0dbd 0x1f743dc47558e3e 0x236615084290efa) (w 0xd1246dc6670551 0x1c643bf48dd8496 0x12b4267477f8542 0x2386139835e91bf)) (q (w 0xf5a471c3a90db5 0x164445348e5876e 0x1cfe409873e914f 0x20fc097813110ad) (w 0x239e2ac84ce907f 0x1e0a474c2b90551 0x190c36f48eb903a 0x1fa43c448ed8ab6))))) (q (q (q (q (w 0xcc4478c7c711df 0x202c3e248f38986 0x176426188f58fe2 0x23e646085a491ef) (w 0xaa247dc3a9067d 0x1f0426148fd8782 0x232c1ec48ff8e36 0x240e47c84c69203)) (q (w 0x13b2482c7e90f8d 0x1aac1ae49078afe 0x242e35a85189213 0xa82486c54f0b81) (w 0x152c468477d8efa 0x87c2c285c8921f 0x238e2a988e29223 0x1462489c44d0d2d))) (q (q (w 0x1a7a0dcc4b70372 0x23ea25bc645061e 0x22e440f48fb863a 0x1b1c48bc32f122b) (w 0x246e40a881e9233 0x247619a89150d8d 0x1a1248fc8cb065d 0x1b1a490c62b100a)) (q (w 0x22bc40d49238a36 0xcb2492c3d3115f 0x4b40d34915922a 0x1db440a8792924f) (w 0x24ae48f83d89253 0x245a496c6bd0d59 0x24be26786c701fe 0x1ea2498c39707b1)))) (q (q (q (w 0x24d63f18933902a 0x24e62d18937883e 0x107a49dc6b30de9 0x20a249ec71d0f52) (w 0x204c387482980de 0x25060008779127f 0x178c2f382c30ca5 0x25161d382a89287)) (q (w 0x134a4a3c8150ed9 0xe844a249498a36 0x449f87b4928b 0x18a4362493f8852) (w 0x253646185a29297 0x253e38d881b0d8d 0x16944a8c8930d8d 0x1c6c40d86c492a7))) (q (q (w 0x255618e83409037 0x255e3e0881d0f4d 0x25660db85470a31 0xaa24adc6490bc9) (w 0x17624aec3a30756 0x1c6438b495f847a 0x1c6619080fc8e2f 0x12fa4b0c6b90d59)) (q (w 0x1ab24b1c71b0f82 0x12cc35e89658646 0x259e11e82848d7b 0xc8c15449698c26) (w 0x25b635a86ac92d7 0x25be29581190981 0x12fa4b8c8930b49 0x1b1c40f871d0f86)))))) (q (q (q (q (q (w 0x8f430a85d88e3b 0x167c46283d292e7 0x25de1c8888a92eb 0x25da460c8c10b3d) (w 0x13043e3871f0f12 0xcba4bcc1150a52 0x1c7c3c4897b8722 0x1c7e08a84c10f8e)) (q (w 0xf4a492c9250d8d 0x25f619788cb9196 0x16924bfc1150981 0x191c2184981891a) (w 0x260e34e869908d2 0x1a5a4c2c9510b3d 0x19544c3c69d057a 0x11c420746558d2e))) (q (q (w 0x1aec15449898df6 0x263645786c49317 0x221a4c7c39107b2 0x1fa43d6488782a2) (w 0x1d324c8c7710f5b 0x264e0c4874d8e42 0x265617f862b131d 0x20f24cbc3e1097d)) (q (w 0x233440f483d821e 0x266636184c7119b 0x266e41189050981 0x1c3e388870f0001) (w 0x622388c3911231 0x1c40c4487d90fa 0x267e30a841c933b 0x83a4d0c6290d85)))) (q (q (q (w 0x1ac0c349a3836a 0x24b6259892c934b 0x12fa4cfc071133d 0x25ac1ad49a78a52) (w 0x3fc26349a984f6 0x26b618e833c9357 0x1dca3b6c8790ed9 0x9c415447738e42)) (q (w 0x123430b841e90f3 0xcc24d8c071135f 0x1c843c549b3822a 0x25064a082a08f17) (w 0x16924dac2591359 0x1f0426049b7926a 0x26ee3f089b98e36 0xa824dec48d082d))) (q (q (w 0x220c3e147798ef2 0x220e4cd86c28f87 0x10a24cdc0710839 0xe7c15447b58f6a) (w 0x22bc36549bf874a 0x202640588089383 0x169434289c38fca 0x169449a8416938b)) (q (w 0x271e24683e10c22 0x27261f08611082d 0x1ae42c581b70a31 0x273602d81889397) (w 0x240a4e7c3e10985 0x20743a249d1891a 0x1fb43d349d38f06 0x25a617f896893ab))))) (q (q (q (q (w 0x1e643428721101d 0x275e01180868e43 0x1eaa4ecc2bf067d 0x276e3a487ab9016) (w 0x62241ec1151079 0x2440f749dd93b6 0x27863c983d693bf 0x277603889dd135d)) (q (w 0x278e0c4887b0b49 0x130a4f2c64b0bc9 0x22fc3a249e787b6 0x24f5c4c313d3) (w 0x1d12384c70b0e12 0x1e441ec470b9372 0x1f063e0871b13db 0x1d243b7c80b0edd))) (q (q (w 0x27c60a484dc93df 0xf644f9c94f0f21 0x13044f4818293eb 0x1ae42c586fc93ef) (w 0x27ee1cb86c693f3 0x1e4c3a3c8150e8d 0xf5c4ffc18313fb 0x280e35986f69403)) (q (w 0x222e44583b71195 0xcba502c4ad09d1 0x179a38dc71b0f06 0x27f40c3478387de) (w 0x282603883d9140f 0x282e16383790765 0x1b12506c48d12a5 0xf2437e4a0f8722)))) (q (q (q (w 0x284e08881889423 0x285611e8615050d 0x37a50bc1b303d1 0x23bc1974a19812e) (w 0x60c50dc74b11df 0x13743e585a2943b 0x28864ed8186943f 0x1352511c31101bd)) (q (w 0x8d41964a2587de 0x12c419286ac944f 0x4a40d980fc9453 0x264e4c987ea9457) (w 0xcba516c2ff13e9 0x2642514a2f8f12 0x28c611180d901c2 0x287a519c8c50b49))) (q (q (w 0x1fcc2ed4a35891a 0x11242514a378fd2 0x25ba224c0e101b2 0x28ee2958a3991f2) (w 0x24661ce81191231 0xcb251ec0ff0981 0x18ac36148cb9196 0xe041bf86ac947f)) (q (w 0x23be47787c68703 0x15cc21488b10fb1 0x22c61bb83ae8fb3 0xf52520c2e30185) (w 0x1e5c1ec4a438606 0x29162d287e70fd2 0x168a523c2fd07b1 0x1e5c3f487e7091a))))))) (q (q (q (q (q (q (w 0xed23f3c56b07b2 0x1b121d8c3b1054a 0x18ac08a8391122e 0x29261ed84d4876b) (w 0xf62525c4690b85 0x12b426849ff93fe 0x246629a8918949b 0x18ac1f087c3097d)) (q (w 0x18ac1f089988f87 0x1b124ccc10f0a6a 0x1fbc2ea4a4f8c56 0x294e40f8a51902a) (w 0x1e163c2891b0d95 0x62252ac2e3018d 0x1c430b828913de 0x2966038828894af))) (q (q (w 0x14d42604a5b8c2e 0x297e35485e894bb 0x382530c491083d 0x6b446c4a63816e) (w 0x27a40c04a658356 0x29a62e685fc94cf 0x29ae002800302f5 0x1fba536c66d0551)) (q (w 0x13aa3f7c6c51236 0x2248dc171096a 0x161437c4a6f82e2 0x29ce1ed85e894e3) (w 0xcf253ac70b0301 0x29de152831f04c2 0x29e602a805706b9 0x7ba53dc2350689)))) (q (q (q (w 0x17342fd4a7d8582 0x205640a880694ff 0x2a0608c839d0665 0x1752364c8cd0d91) (w 0x6b40e848cd91ea 0x2a1624a85c89507 0x2a1e24a857b0b91 0x1bd2544c3f90c01)) (q (w 0x28dc3e34a8b8cae 0x28de3c38a808f8f 0x682540c80b0fe1 0x1352546c1a50042) (w 0x20543d44a8f8a36 0x108440ac6850f53 0x2a4e03784911523 0x25ca54ac0b705d9))) (q (q (w 0xf8451b880b0fe2 0x9ec1ac47f1847a 0x2a5e0da8382946f 0x29ea54cc4f11409) (w 0x9644364a7b81fe 0x2a7631e86d89537 0xcf2474c2db11d1 0xf6c2104a9f8d52)) (q (w 0x2a8e24884209543 0x2552c4550149 0x15f427647178e2e 0x2aa615e85e8954f) (w 0xd72555c06f0841 0x2dc1094aad84fa 0x23f61e388fc955f 0xd02558c2a70765))))) (q (q (q (q (w 0xb941ac4ab384ba 0x2ad635983c70dee 0xc7443f82e106b9 0x2ae635b82a9156f) (w 0x13a24ecc9d90681 0x195c37e4abb8afa 0x2afe1bc86ac957b 0x1e62560c62b1319)) (q (w 0x2b0e1ea87998f36 0x1a12562c2e30425 0x23f443f4ac78922 0x2b2e01381ee9593) (w 0x2512566c3ff0839 0x131a567c31d156a 0x13c06c4a6794ce 0x152c2674ad18092))) (q (q (w 0x2b5608c8a5c95a7 0x134256bc5cd0bf1 0xaf42f24ad9804a 0x1d6e3cd875a95b7) (w 0x262a3e3c7c7097d 0x2b7637d86f90cce 0x2b7e18e81631179 0x1be2570c6a10bd1)) (q (w 0x2b8e4c582a90786 0x2b9601382c104c1 0x2952051c0290145 0x13c5204a55809e) (w 0x282e3688a0a9483 0x2a4a56fc36515bd 0x1c540004a938602 0x1c3638680008e2b)))) (q (q (q (w 0x10a000c7130001 0x1cd407440438e46 0x3a639b80e88e27 0xa82391c7750541) (w 0x1dec15047358eee 0x1cde3d884288543 0x10a23bac7b30851 0x1ee421447778f6e)) (q (w 0x10a63dd84288ef7 0x1422233c7bd08cd 0x204435845098f9a 0x1d6641387588d63) (w 0x119a021c8270085 0x20743894467904e 0x142640e85088e27 0x1d2a399c80b0e65))) (q (q (w 0x1fa4074474b8fd2 0x1d5e3cd875681d3 0x1cda391c8170e45 0x205c3584737902e) (w 0x1c3640c870c8d63 0x1dd239ac8190e69 0x204c3af47759032 0x1d9640987648ebf)) (q (w 0x23cdc8130f3d 0x1ffc15040018ffe 0x1dde3ff87768543 0x1cba396c7dd0e59) (w 0x1f7439e472f8fba 0x1d3e3ee874e8e7b 0x1f523cfc7dd0f45 0x1f743ed47a38fba)))))) (q (q (q (q (q (w 0x1c563ee87148f63 0x1d423bdc7dd0ef5 0x1e3c3b447518f1e 0x1e3e4d4835e8ed3) (w 0x2a4a3d9c42d1139 0xc44c47b78c2e 0x1eee11e83308f73 0xcb23dec23d0bb5)) (q (w 0xe4442347cd847a 0x23ac3e647d5871e 0x59c0ae80088fb7 0x4641c7892a8fbb) (w 0x1ffe48a86c48fd3 0x202e31f849b0d2d 0x20462bb85810861 0x1944409c2c70db5))) (q (q (w 0x206622686a3102f 0x1aec4ec83b3067d 0x23f41ad481d8d4a 0xc0c3158ac6904f) (w 0x15c42b7877a908f 0x205e40b86d69133 0x160444ec4950b81 0x13342268816922b)) (q (w 0x24ae1e088e8902f 0x225c14c829706b2 0x26a613a865f0c3a 0x2a4e32f861d112d) (w 0x2014563c891149d 0x197c13a85fa95cf 0x21da574c61f0b9a 0x24041964aeb8c52)))) (q (q (q (w 0x2bb6015833c9203 0xf6253bca77063e 0x7ba577c2ff1582 0x43c2634af195ca) (w 0x2bd6246842095e7 0x6244f4c9e9098d 0x2be6295810f15ef 0x25024dbc9b70841)) (q (w 0x1be2134c26904d6 0x29dc19f426b8d66 0x122c2144a77863e 0x1a9436e4afb890a) (w 0x2bfe316867a95fb 0x23562d288d50d09 0x2a5a580c5670b3d 0xbfc1ec4b03863e))) (q (q (w 0x2562583c385160b 0x256635a85890966 0x3f2584c74d101d 0x6cc19084b502de) (w 0x43a04b0b824e 0x41401e874182b2 0x6240c382890226 0x18ea586c7730e9a)) (q (w 0x1c5a587c77b0ff6 0x2c460898105029e 0x1d340c48187161a 0x2c4e309886c961b) (w 0x2c0258ac51d097d 0x52c0c14b178a3a 0x26ec2cf4b19820a 0x10c258dc51b1377))))) (q (q (q (q (w 0x9ac23b8b1d8b0e 0x8d41a14b1f9406 0x1adc36d4b2181fe 0x2c9605882129647) (w 0x1d1c0c48b210515 0x439d4b27928e 0x1cee22780a48003 0x2c7c594c4510db5)) (q (w 0x10c2595c6b3119e 0x1b6c2288b2d8a86 0x1082597c6b3119e 0x16242184b318f52) (w 0x201c46a4b338b1e 0x1c42468b270fc6 0x2cd6589831d0d66 0x1a12080c1010e29))) (q (q (w 0x2ce61458b378ba6 0x2cee038848d0842 0x2cea59ec79907b1 0x24cc404886d1626) (w 0xf643c98795128e 0x108259acb35070a 0x169259dc07107c2 0x53c0c34b3f8916)) (q (w 0x1c40c34b4180ba 0x252607f89489687 0x169259ac2ff1669 0x95c1654b458a52) (w 0x2d264488a3e968f 0x21d25a5c0ff099d 0xedc37d4a3f947e 0x195c2b1870707ae)))) (q (q (q (w 0x2024461867d0b3e 0x209441088230f32 0x18ac33a8597147e 0xe5c4224a3f90ea) (w 0x5bc0ba8008969b 0x29be0bc8a6e82df 0x2cd44368b13147d 0x12345484a3f85fe)) (q (w 0x4f426983db00e2 0x14c44318845095a 0xbfc51f851b0a52 0x21b443388750c56) (w 0x62251fcb13166a 0xc741a14a9181fe 0x61c01e8286966b 0x2d3e3b9874d00ba))) (q (q (w 0x18e25a8c3c904d5 0x258a5a9c7370fee 0xf1454a4b5587c2 0x2d5e37f893a952b) (w 0x9aa5acc01b0311 0x1acc37e4b5b8dfe 0xabe15786ca96bb 0x1b0a5afc3890d8d)) (q (w 0x408f4b618c66 0x19c08981888003 0x2d660338b5896c7 0x6240c380e50e2d) (w 0x1be2141c283047e 0x2d9635983c90b22 0xa0a5b3c65f0d39 0xb4c10042839682)))))))) (q (q (q (q (q (q (q (w 0x10fc2ea42d385a2 0x2dae25684d296d3 0x1b5a5b6cb590bb1 0x25b7c6b30c52) (w 0xbc0044b7181ca 0xe241dc83d296e7 0x2dde07f834296eb 0x1745a78b210311)) (q (w 0xac41574b218e9a 0x2d3e23f85a2855f 0x1be437e865f0e0d 0x8fc033828a96f3) (w 0x2df6038828a96f7 0x61c0c4803d16e1 0x1d2c0c14b7f8512 0x6244f7828a9703))) (q (q (w 0x2e1632f85fe9707 0x2e1e256813d09a5 0x2dfa578caf11669 0x5dc1b04b8996f6) (w 0x2e361dd83d69717 0xb543bc873f02b1 0xf43cc83d716be 0x62407287730512)) (q (w 0x157a0acc74d030e 0x24ea39fc4d10896 0x19144674b8f8cca 0x37a5c9c3a71723) (w 0x22ca5cac0b90932 0x99c1b04b978dfe 0x10dc3614b998292 0x2d0458c893e9737)))) (q (q (q (w 0x18da5cecb63162e 0x25025cfc77b0ff6 0x2dd45b18b411632 0xbe417887990e9a) (w 0x2e6c22e88d89743 0x16942cf8b1716be 0xbc45d087eb104a 0x25025d0c52905f2)) (q (w 0x2d0458c83bb072a 0xf5c1ec8b7516c6 0x167c3f587990e9a 0x21ec0c349418a52) (w 0x2e9633389449747 0x2e9e17882f90ef9 0x2ea6331827b0bf5 0x2db25d5c6ff1725))) (q (q (w 0x2c8459a8001046a 0x3943d387ed064e 0x1ebc3a681870312 0x9ec22c8410975b) (w 0x7e41b087d904f2 0xe144df83d3078e 0x61c0a484ef175a 0x10843d787990e9a)) (q (w 0x14a418e85630b32 0x1c428f852d0a62 0x21c06380dc975f 0x20c410c81cb000e) (w 0xa9415c842b085a 0xfd423e848f0546 0xbc21081ed04c2 0x2bc459a8bad15ca))))) (q (q (q (q (w 0xc74436828102fa 0x4f40388b8707b6 0x219c28d8531108a 0x10820f6c52910c6) (w 0xa1a49ac5a3126a 0x251c0c382831732 0xa0e5ba87930e8e 0x16440bb8219155d)) (q (w 0x20c446c8283109a 0xf1c16682fd05f2 0x251c5c442838852 0x2bc61ec87930e8e) (w 0x2ebc141847f1269 0xf6c28f852d063a 0x4f42568071170e 0x219c28d8531108a))) (q (q (w 0x26fc578852910c6 0x211403881ed070a 0x21b419385290a62 0x2d64072811e83db) (w 0x2cec4db81870312 0x1d3419381cd00e2 0x1cf43f189330fd6 0x1f844488b5f174e)) (q (w 0x27ec42242838b4a 0x16943f088910506 0x2d7c4578b74936f 0x275a4fdc8d90fb2) (w 0x275e57280e315a2 0x10c404b86470595 0x2dc05c89d70552 0x83c1b08213036a)))) (q (q (q (w 0x21340bb83c90432 0x121c4fd85010ace 0x28fc438828102fa 0xbbc2b1831d10ce) (w 0xbf441882f905e2 0x2e9a4ebc45d08fa 0x7d41b885730f62 0x1e643ab83d303a6)) (q (w 0x18cc21c86cb104a 0x7d61cb845d084a 0x3940858b210e81 0x20943a681870312) (w 0x27ec2b386c700e2 0x275c422839703ea 0xbc417c89b708ba 0x2dfa0fac31d10da))) (q (q (w 0x2dec1cb80711676 0x1d343b9893307b2 0x16943f587e30f32 0xeec4fd4425864e) (w 0x1e4c1ec83d7072a 0x15ce3ec8b9d0e8e 0x2d1a1dec78d0779 0xaa404886470622)) (q (w 0x2e40da80090862 0x84c10780b1016e 0x5dc1e482190a02 0x219c42687d91616) (w 0x1e4c5c6478d8ac6 0xe241ca8b2711b2 0x1faa3d8c32715e2 0x10a43d88573161a)))))) (q (q (q (q (q (w 0xc740e6878d0ace 0x1e4a2b9c42508ba 0x21141cb83d9164e 0x121c24788310ae6) (w 0x21b40fa842500e2 0x7d618e8a3f10e2 0x2b12212c9b70849 0x1ac22b9c9bf0432)) (q (w 0x23c20887290bda 0x21142af81d30856 0x12b45b584ef0ae6 0x10741ed83e110c6) (w 0x8fc3a08033007e 0x62413380e5050e 0x24cc1b08339030e 0x22f43a687730eae))) (q (q (w 0x209440f81770792 0x159c28386c7109a 0x1c424389fb0a02 0xbf417882f91062) (w 0xc7443386bf0b2e 0x109422e83850ac6 0x21b40fa838513ea 0x3940d7850883a7)) (q (w 0x47c11f8b6c835f 0x1dec07281af1742 0x1c423f81870312 0xe5c422828316c2) (w 0x2e9c39e874f130a 0x1fb43f5874d064e 0x167c3f0889116be 0x2dfa08fc86d03a6)))) (q (q (q (w 0xe5403881591282 0x47c1ec8b7b072e 0x1e643a687731122 0x74c2cf87eb0fc2) (w 0x47e0f6886d064e 0x21b20acc6a10df9 0x13a208fc11f0c2a 0x12b427741af94de)) (q (w 0x7b649b85a483a7 0x23f45018ba51655 0x7d643a86ff1726 0xf6c3a68a9116d5) (w 0x8fe2d189350fd6 0xa0e3a3879307a5 0x10c2212c9fd0311 0x1b72284c55b0a8e))) (q (q (w 0x47c0fa45738d6e 0x47e4338a3f10e2 0x7d63a487ab0841 0xfd2358c76f0515) (w 0x1cf626784d10896 0x12642af821901b5 0x1b623a7c42f0172 0x1acc356478d8d6e)) (q (w 0x24d64b187908f63 0x10941eb493787a6 0x2c645b1870e9283 0x14c44c249b79682) (w 0x14c41cb892493af 0x26364c683d2924b 0x167a4fac929079d 0x5dc45e49fb918a))))) (q (q (q (q (w 0x27be4f78186947f 0x99c1ae4a918512 0x2b463158684958b 0x128a572c4730df9) (w 0x14a42cf4af188d2 0x2c861fc84ee961b 0x2c9e0c4887b0b45 0x258a595c40d09d5)) (q (w 0x4fc0044b418a52 0x2bbe1cb8aee968f 0xf625accafb0b49 0x27061ca86311382) (w 0x2d1a5b6c31f0685 0x1d1c4f04b478256 0x2bb6576833e93c3 0x24ec5bdc2e90ce5))) (q (q (w 0x12d40044b7f84d6 0x2e2618e8a3e970f 0x2e4e32185551149 0x2e6633383cb0ded) (w 0x2e8609e89bf067d 0x168a5d6c0b101b1 0x2ebe23f841708c2 0x2dda17ac2f51719)) (q (w 0x22445b04b77870a 0x38400f80de96c3 0x2ece2b685a29763 0x29725dac58709cd) (w 0xad41224a5d917e 0x11c4272840e848b 0x3cc0e544e580aa 0x2ee607b84b8976f)))) (q (q (q (w 0x2925ddc48f0b45 0x7e06f80e1003e 0x1b5a052c6730ded 0xb0c4674bbd8e0a) (w 0x2f0631e86d6977f 0x211a38ec3e10e39 0x1312598c4911662 0x12c20844c5920a)) (q (w 0x294e52986ca9787 0x2b525e2c16b09d1 0x167c3f08bc7917e 0x24242754bc98a52) (w 0x124c3424bcb82d6 0xc0c24989c4979b 0x2f462388410979f 0x270c2d24bd389d2))) (q (q (w 0x11c0d34bd58d06 0x25c43654bd78342 0x2f6632586dc92e3 0x168a3e3c3e10f8d) (w 0x17342f24bdb8ad6 0x4b403d819c97bb 0x2f8625684ea97bf 0xd7a579c3e115e5)) (q (w 0xbbc33e4be384ce 0x237e27888de97cb 0x1b7a5f3c06d1545 0x23342614be98a96) (w 0x26d61d289b4919b 0x2f825f5c1391565 0xf842634bed82f2 0x81410381e697df))))))) (q (q (q (q (q (q (w 0x260444986ca840b 0xf62103c52d0c5e 0x224e1ca82af855e 0x28725c0cb810f11) (w 0xb42674bf1821a 0x24d41eb4bf3899a 0x1fc493493585fa 0x2fd60868182924f)) (q (w 0x1bea262c4c5145d 0x13dc4564bf78cce 0x2fe625085c6915b 0x197c37a4bfb8e0a) (w 0x12b427988a697fb 0x292e2bd8a4a97ff 0x1bea04ec09d113d 0x300e3328c018b02))) (q (q (w 0xcba602c46f0425 0x19ac3004c078232 0x19942c986fa9813 0x30362ac86dc9817) (w 0x2342607c6b311c5 0x1e2c3fa4c118aa6 0x13a423884ea9827 0xcbc3a981d0982b)) (q (w 0x131608c84c48ea7 0x305e267844b09a1 0x1b1a39fc73f099d 0x101c4464c19904a) (w 0x30763f08b0c9837 0x135260fc2fd07ad 0x8842e44c218a92 0x139c02a84e89847)))) (q (q (q (w 0x309e47683f2984b 0x1792614c17509dd 0x221433d4c2b8c7a 0x190c1fa48858baa) (w 0x1b40c343f58c7a 0x1bd45bd86f8985b 0x30be07f832e96f7 0x13ba618c38f065d)) (q (w 0x4c447344098812 0x133a619c4ad09e6 0x303261ac5150a1e 0x12d407e4c378c52) (w 0x30e60af81230642 0x133a61dc57d0b81 0x18f43c64c3d8962 0xb6e16d869a8f1b))) (q (q (w 0x179a61fc2c90ca5 0x15d44854c418b9a 0x311647784c29887 0x311e2bb86b90a31) (w 0x111c26686a30dad 0x16146114c498886 0xc0c24886829847 0x313616386529897)) (q (w 0x1e4a627c4b31849 0xbfc3414c519266 0x31561c886ca98a7 0x315e24f809901c5) (w 0x316634f846d0d31 0x188a334c6690d31 0x15ac2cf46238502 0x317620884e698b7))))) (q (q (q (q (w 0x13a262fc3b706c1 0x161c2744c618966 0xc741ae4c638966 0x319e13a829698cb) (w 0xd8259ec2ff1679 0x1c1446b48e591ca 0x18f437f86d698d3 0x15c2084c6b8d66)) (q (w 0x31be17e828a98db 0x2292638c54b0999 0xd72639c54b0e02 0x4dc1a04c7584ea) (w 0x1240258bca98ef 0x31e61c88c2e9797 0x9b25c7c581171d 0xb0412f47658eca))) (q (q (w 0x31f61e4836098f7 0x255263fc363067d 0x31f2640c36304a6 0xe441e94c838d56) (w 0x2c0e1e18b02990b 0x13b4274840d170d 0x154404c81e6970f 0x94c18f833c990f)) (q (w 0x198c18486989913 0x25ba645c6df12ba 0x97a460c52b1182 0x178c15f8c8d805e) (w 0x32462e688b4991f 0x15ce154895d0ae5 0x324e084811b0e2d 0x1c66258812b0e31)))) (q (q (q (w 0x310e29f84b31885 0x280a64ac37b0391 0xdcc1544c9791fa 0x1b6c36b82c71933) (w 0x2ed62598bb49937 0x13b2106cc950419 0x17a264ac16b09ea 0x186c6484c9d8c9a)) (q (w 0xbac23d86729923 0xa8c15383ae993f 0x14c41cb89849943 0x329613a83589947) (w 0x273a653c3f909b9 0x60c3a28ca9917e 0xa0e14181829957 0x2502656c48d03d9))) (q (q (w 0x32524a0c06b05fa 0x9ec53f4caf8afa 0x32c6035818894ff 0x2792659c25d07e5) (w 0x197c5014cb584b2 0x32e622683f2996f 0x32ee37e86a309dd 0x169265ec5290981)) (q (w 0x11cc2074cbf891e 0x1e40ce4cc18bf6 0x330445a4cc382ce 0x331e1918358998b) (w 0x332622a82c90ca1 0x2cfa665c4f90341 0xc1c5314ccd8a4e 0x333e23585ca94c7)))))) (q (q (q (q (q (w 0x103a668c323152d 0x23c42604cd380aa 0x1dbc3c3832c99ab 0x336601783f299af) (w 0x1b7a66dc66d14fd 0x126c34f4cdd8c8a 0x12842e44cdf8c86 0x13c45694ce18452)) (q (w 0x115461f4ce3895a 0x32de37f8cb6987f 0x312248ac7031229 0x89c6434c49888a) (w 0x330e1b38cc2990f 0x211a3d9c5430f65 0x1acc40e48478c22 0x2d862998b60903b))) (q (q (w 0x1d3a59dc6151675 0xbec4e0474f8856 0x2cc63088b309383 0x22a645c61d1915) (w 0xc6a044c0890006 0x12a2045c3190546 0x2e6a18cc4ab0856 0x113c0f5431b8a66)) (q (w 0x149c21444a98896 0x42c08044ab8a3a 0x20a603888288203 0x1b7c5cdccc903dd) (w 0x339612183309993 0x2fe2673c7011275 0x23c419a4bf98e06 0x1b6428d83850982)))) (q (q (q (w 0x173c3564ce98dae 0x33b62258cd899d7 0x265c2618c930955 0x1234315897099df) (w 0x33c6357886e92e3 0x33ce32283a70dbd 0x33d62be84f519c1 0x33de03c8273052d)) (q (w 0x72267cc4b309dd 0x33ee1098215042e 0x197267ec523097d 0x19b42ff4cff85ae) (w 0x340e37086ac9a03 0x1372682c66d0df9 0x29b430047cb8f96 0x333e66785c49a0f))) (q (q (w 0x13ba684c6c10981 0x15442e34d0b8afa 0xb5c3414d0d8936 0x13c46384d0f859e) (w 0x1a0c1588b0e98e3 0xc7463f42b18cf6 0x34461ca86c698ff 0x7a417382c51931)) (q (w 0xb9e10788d303ce 0x134a64cc70116a1 0x5440c34d138d4e 0x168c21a859e9a2b) (w 0x346623f88d89a2f 0x346e41d84f310cd 0x347603c82730531 0x347e090812d0011))))) (q (q (q (q (w 0x225c03f87dd06b9 0x1f4a690c27518ce 0xec0ff47778eee 0x225c1ae403b83fa) (w 0x348e08a897c8fa7 0x173413a861b0bf5 0x349e24688709a4b 0x1adc1ae826f0551)) (q (w 0x1c543b04d298d4a 0x12343414d2b848e 0x159428e89ba9a5b 0x2403c81a49a5f) (w 0x105a493c9270fba 0x13a2698c47f07f6 0x1572699c4b502e2 0x157636c86df0d6a))) (q (q (w 0x8e14c80230525 0x7ba69ac6a50dad 0x2ada69bc2c9058e 0x14540e44d3986ca) (w 0x5ac5024d3b81f6 0x1cdc3e78536940b 0xcbc00c8d2a8a6f 0x96c2f54d3d865a)) (q (w 0xa8c15383ac9a7f 0x350e1b189ac9a83 0x35162b485650f69 0xd7c1ad826f12d5) (w 0x4cc1b28ab292d7 0x352647e86fc9a8f 0x24fa603c38f180d 0x99c544493f87ba)))) (q (q (q (w 0x352e13386009513 0x17ea6a6c04b081d 0x8f41454d4f8c32 0x30a62068c289aa3) (w 0x69a6a9c16b06b9 0x6126aac1a501d6 0x18c446c4d57822a 0x356609a81a68c63)) (q (w 0xa2a6adc3ff082d 0xa2266bc23d19ae 0x1c45504d5d80d6 0xd841fc89f09543) (w 0x32342f149f18c02 0x4b40ce4c8d8bca 0x35860b581a49abf 0x31c26b1c54d0b8d))) (q (q (w 0x12b45f94c71895a 0x58c1af4d658a96 0xe343bf4d6786ce 0x8f44804d69870e) (w 0x35b61ca88d89ad7 0x29c26b7c5230d85 0x2f0c0cf4d718792 0x1dfc4014bc389d6)) (q (w 0x35ce32d88d89007 0x1f826bac32907b1 0x1c6a6bbc9811682 0x275420b4d79822a) (w 0x14a46bb49d58baa 0x27ec1ec4d7787c2 0x35ee21283d893f7 0xa2a528c3e114a1))))))))) (q (q (q (q (q (q (q (q (w 0x26026bec3d91252 0x14420849939326 0x3606015825e9aff 0x17526c1c385065d) (w 0x33f2122c5d9048a 0x1c8c3fb4cfd87c2 0x361e38a8ba69b0b 0xa2a6c4cba707b1)) (q (w 0x28aa11cc23905f2 0x28ae258832502da 0x121c210843b0b49 0xf7c5b485a49b17) (w 0x1c343c04b69890e 0xc16182806900be 0x1a123c0c0710841 0xbfc1e84d8d85fe))) (q (q (w 0x364638386f69b1f 0x364e0a681530e2d 0x1c3a6cac2fb07a1 0x149c2d24d978802) (w 0x366e1db83d29b33 0x28926ceca410425 0x1fc6af4a258276 0x367e09a81a29abf)) (q (w 0x25ca6d0c02507e5 0x36963f68da387c2 0x1c3a5aac52916a9 0x11743414da78236) (w 0x161464c446588ca 0x36a6380826a9933 0x2fe229cc4270a71 0x1c0c37d4dab8b0a)))) (q (q (q (w 0x36b632f85850792 0x9b26d7cd930955 0xc0c342429d853a 0xe3412083349b63) (w 0x303e3808c0e9b67 0x23ea6dac3651591 0xd726dbc12f06ca 0x1acc5e04db986ca)) (q (w 0x36f63b287789b77 0xa2a6dfc27d0bf9 0x36e26e0c00d0032 0x118c33d4dc3863a) (w 0xe3419a445b88b6 0x2c402c4dc5846e 0xa2416b867e9b8f 0x197c56b42f385e6))) (q (q (w 0x148c3da467f8c32 0xe2c1964dc98a66 0xee41dd87789b97 0x14e621185389b9b) (w 0xffc214876904d9 0x1b542f4476987f6 0x84c23d86fc9b9f 0x31ee0138c7a9ba3)) (q (w 0xe6419a4dd38bd2 0x197c37b4399846e 0x173432f8d4e9bab 0x1004030841c9a9f) (w 0x6a40aa80e89baf 0x55635085e281d3 0x178a6ecc66d19cd 0x192c12f4ddb8c32))))) (q (q (q (q (w 0x376e2e68dda9bbb 0x2a5215ac2b50491 0x2a5613d830b0cc6 0x1186230845d082d) (w 0x17aa53ac05b14e9 0x377e30f824f0c82 0x37860b183c912d5 0xf2445e86a50df1)) (q (w 0xf2c5fb4de382c6 0x37965678c7e97ef 0x58405f820d0425 0x8360488030817f) (w 0x1df2620c61b1881 0x17aa6f3c387071a 0x1b626f4c61f0c7a 0x46441a4deb8c96))) (q (q (w 0x3412419c83d1066 0x195c37d483d8796 0x176e31585da9a0b 0x23726f6c2531881) (w 0x23761e388fd137e 0x22ca6dcc2731b71 0x326a6f7c70112ba 0x1acc37c8df1878e)) (q (w 0x23826fac7011be7 0xc3c15448e182ce 0x6d41544df78612 0x25740f781e9012e) (w 0x37ee1dd88d89bf3 0xaa26a1c2531a85 0x37fe1e28dfd877e 0x9ac50184770b29)))) (q (q (q (w 0x25ae47e896a9c03 0x380e37f86451149 0x1a9413a85930149 0xf2445e88bb1bc6) (w 0x29c63528a70814b 0x312a6f1c1b305cd 0x37646f74e058cae 0x154c69b88a49c0f)) (q (w 0xc3c34c4e098e02 0x381a705c61d0cbe 0xc7463a4e078aa6 0x31d435488b49c1b) (w 0x38461c182a89c1f 0x24fa6f1c15b1bc5 0x44c38b493f87c6 0x37fc6b34e13820a))) (q (q (w 0x385624a85c69acf 0x385e6ff89a30551 0x552707c61d1c1d 0x5565e0861f0c7a) (w 0x33dc68e83bf11d1 0xb0c15443bf91c2 0x386e21a84169c33 0x25aa70ec5531be9)) (q (w 0xe743644e099c12 0x682364cad50a6a 0x2256ac163043e 0x38860b98e1f82da) (w 0x20ea660ccc10bf9 0x31fa711c845021e 0x23741ac826f137e 0x31fe42d88dd863a)))))) (q (q (q (q (q (w 0x23f2341c9c30d05 0xd641488e258576 0x38a613a8cf09c4f 0x1fc12883451c4e) (w 0x33c2715c31d0fba 0x38ae7158e0d9c1a 0x2132716c0ff1c46 0x38b442d4e2f8ad6)) (q (w 0x2f6a63fc0ff18fe 0x1f745644e2d891a 0xf840368b309c63 0x26fc125833c9663) (w 0x9cc1ac83c711fa 0x237409381390012 0x36e400448dd863a 0x38ac09981230fba))) (q (q (w 0x14d453a4db9863a 0x251412588751c4e 0x9d41ac83c711fa 0x383418e814919e2) (w 0x32966528cf094eb 0x29d41a2824b11fa 0x329253ac845063a 0x3ac0a18a6b0792)) (q (w 0x383418e84d70976 0x23746dc883b14ea 0x327c10848dd98fe 0x31fe6a6829894eb) (w 0x216a652c2ab11b1 0x93c4f248dd91ba 0x38361b1885a9b73 0x14d438e48dd91ba)))) (q (q (q (w 0x584004471d872e 0x198c2fd415b82b6 0x125c24e843082c3 0xaa44c58b029c57) (w 0x38ce25085ca9607 0x233a71ac5830861 0x388c4fb4e378e02 0x123447c4e399076)) (q (w 0x123c47c4e3b932e 0x162c21848f9932e 0x38f61818830932f 0x2f0271fc3db12c5) (w 0x187c2f24e418e0a 0x14ac71c4e438c7a 0x27941544e45908a 0x39263808a029c8f))) (q (q (w 0x25146448a9f1c8d 0x2a7e14b829b05b2 0x3512644ccb90bc9 0x14ac71d4d458e1e) (w 0x203e3cc880e9c77 0x32e254fc253153d 0x32e62f385e5005a 0x18c2723c0330e29)) (q (w 0x154421846318c5e 0x203c1eb4e4b8a82 0x393e3a68d149c9b 0x61a728c9cb0861) (w 0xe941a149e193c2 0x395633886fc9ca7 0x1aac4e584310b26 0x7d60fa81869caf))))) (q (q (q (q (w 0x339a72cc7ab083d 0x19ac2184e5b8cd6 0x265e2c989969cbb 0xc9468e80230011) (w 0x58c6b38c75061e 0x37dc63f4d1d84ea 0x383c191889708e6 0x207a63fc27518ea)) (q (w 0x18ac1c88a4f14a2 0x1c0c40fc87111ba 0x10a2528c87510da 0x2b0c3d74d679b26) (w 0x12441ad841f076e 0x2441883250606 0x2b0e02d807f0102 0x349402a866b081d))) (q (q (w 0x383e26b8cf11922 0x397e1098c9f0df9 0x9d469286e906bd 0xa52730ce0f19e2) (w 0xc8c154824f15b6 0x19ac33683611a9a 0x186c13a8d250dd2 0x383c6788c910b9a)) (q (w 0x22528ca5109ae 0x54450e4adb8366 0x22e645c88069c1f 0x1fc731c9a919e1) (w 0x25e441d83670fba 0x21342b58b0c9ccb 0x2d043f08e291176 0x3994436836707c2)))) (q (q (q (w 0x21d44bc883b0e0e 0x399e528886b11ba 0x2d0402d87a71599 0x377c12783db0536) (w 0x2ba44b5886f061e 0x399c732861f06ce 0x1c1c43589791076 0x294652888dd10ea)) (q (w 0x31d41af86e9112d 0x29e40044acd84ea 0x23c64788c069bbf 0x319a732c2550521) (w 0x148c46c4e678c36 0xc940044e698a66 0x36166c286369cd7 0x954733ce6719e1))) (q (q (w 0x398c40f886d1cdb 0x21d43ee807f06ce 0xd9c7314e6f9076 0xc94714835c9cc7) (w 0x398c03f80790012 0xd9c7334e6386ce 0x31d44374e67849e 0x24561832507fe)) (q (w 0x21b4733807f00f2 0x25ac46e8391103e 0x21d4731887106ce 0x268a40fc83b1cde) (w 0x125421849a38786 0x398e3878dcc9587 0xd9c4b582a30149 0x1b41818d7a814b))))))) (q (q (q (q (q (q (w 0x127443888311ccf 0x333c2bc84310936 0x5f427d85cb0b8a 0xf161e283609cdf) (w 0x2ba63578ae910dd 0x39c60c18d790e89 0x383c426821b1cdd 0x1c7c28d8535108a)) (q (w 0x294426b84bb10d6 0x207c08a88750722 0x237440f897911ba 0x126c2e5481f90ea) (w 0x383e2bb843094a3 0x39c2212c42507a5 0x39be08a839102a2 0x301a738c3e11889))) (q (q (w 0x5741ae4e7391d6 0x39de0db81e69ceb 0x39e66af8e6b18e9 0x207c73dc70110d5) (w 0x39fe13a86209cfb 0x17440b186ff1176 0x27242008cee9d03 0x1f8c45f89331a62)) (q (w 0x21c42468bdb0fc2 0x2374740884d0dfe 0x272673e83e1103e 0x9341fc8d01062d) (w 0x88c2b58c67143e 0x249c426807f0046 0x5240ae81630fba 0x21146788acd04ea)))) (q (q (q (w 0x1bfc438848d1476 0x39f42cb84f91392 0x207c46e84d70976 0x398443643179076) (w 0xefc0044317862e 0x85c6658d5f0242 0xc0c1eb43bf82c6 0x1b7432484309393)) (q (w 0x124c46389c8959b 0x20ec1b3831698cf 0x12240348d66862f 0x1f143d58417083a) (w 0x24fe0a6893f0986 0x1c4c19783870361 0x1d4426183e50e2e 0x1d1425588eb117e))) (q (q (w 0x39140c189f7039a 0x36ba0d8c11502fa 0xf9626184c107ca 0x15a446e84db0361) (w 0x39f42b583170aca 0x136e17b86848363 0x26cc1c385d311b2 0x130c08a8db3065e)) (q (w 0x166447588bf1012 0x27dc3a287490a4e 0x4540d881530306 0xc5c2b2856911ba) (w 0x207c73e86ff10e2 0x1c4e32b8a108363 0x149c2cc88090562 0x1afc0c189f70e92))))) (q (q (q (q (w 0x15a446e8563022a 0x15ac42683170aca 0x39f437f88710d66 0x24fa0d8c1b1103e) (w 0x21c40d8815309b2 0x39f42b485650dfe 0x237418b8115103e 0xac617d83d88363)) (q (w 0x1f846728daf0b3d 0xf943e488bf0f16 0x1bfc43843e5822a 0x136c3be4751903e) (w 0x130c38a83870ba6 0x36cc672832f1366 0x1f943c588bf1012 0x12142d187eb0fc2))) (q (q (w 0x54c0a6811507ca 0x4543a88cab07cb 0xc5c73e81b111ba 0x32444478ca689b7) (w 0x4540c18cf10e86 0x26ca3a8c86d0ba7 0x168c57d8d93001e 0x1d343c587e10312)) (q (w 0x45469787c9117e 0x1aac3248e50801f 0x349463e85e30cd6 0x33c413a85cd0c36) (w 0x130c26083db0a36 0x45437f8871001e 0x52443688c1108a 0x136c3a88151109a)))) (q (q (q (w 0x237418b81b11cfa 0x158c6fa400f903e 0x237408c88450aa6 0x26a20d8c86b103e) (w 0x187463f87dd00fe 0xd9c26b86af10de 0x130428d8c9a862f 0x136e13583c70d66)) (q (w 0xd9c14d8e7f0521 0x1b7c2d981a48ea3 0xb0416187dd01c6 0x2043a8824d057e) (w 0xbbc18188310452 0x136c3e4879907aa 0x23f470e8845071e 0xc5c438826b076e))) (q (q (w 0x3c40f88dd06ce 0x21ac2b185d11076 0x153c21841b18362 0x2d4442643178a7e) (w 0x158c0d884db8ad6 0x207a0d8c00f103e 0x237408c88451c3a 0x103c30045b390d6)) (q (w 0x8c34485fe8ea3 0x187464587dd09ca 0x2743ee45ff9cf2 0x154c1b38e0902ba) (w 0x16042bb8431044a 0x46442285b30b0a 0x20ec40f88dd01fe 0xe3c73845b390d6)))))) (q (q (q (q (q (w 0x207c70e884511ba 0x1f72344c86b0b66 0x34d463a8e2700fe 0x233411a86290dbe) (w 0xf847148cf111ee 0x15dc218854f06ce 0x3c40f86890b02 0x16ce41d886b0b66)) (q (w 0x574344c4f9124d 0x18a45e78870919b 0x12ec46648f78a36 0x23361b3859709ae) (w 0x332c344c1210d11 0x165c26b84bb119a 0xc0c5e6492786ce 0xf8445f8cee927f))) (q (q (w 0x168c20083fb0fc2 0x26a44388493143e 0x326a4d9c367031e 0xeac36c8a9311ee) (w 0x25ac63a835f0546 0x20c467882751366 0x3c46e89270446 0x23de1b3881f0d66)) (q (w 0x23dc493c8c11089 0x16cc0d8883b11ba 0x5241b38cca91ef 0x12ec26b859701fe) (w 0x380c28d88f89367 0x23e4633887091f3 0x1c3c4b582ab1b9a 0x20c4426815706ce)))) (q (q (q (w 0x21144d98223042e 0x237408481190236 0x21120abc149103e 0xd9c66588c10d12) (w 0x165c46e84d70976 0x382c67846898292 0x207c1b3896b0c8a 0x2dba47cc149001e)) (q (w 0x202426086850a36 0x168c3f087e5117e 0x88c41883030926 0x1a2443888c1108a) (w 0x207c46e815711f2 0x6c42d988f7001e 0x154c6f741579076 0x37fc23d82128363))) (q (q (w 0x18f424a84b70d2e 0x1a8472144b78c3e 0x1fc73645b39c82 0x1a2641d83670fba) (w 0x10c4678866b1a49 0x192c36b853f0a9e 0x21ac34486b312d6 0x34a2344c83b06ce)) (q (w 0x18f45de85b3049e 0x55c344886c91ef 0x301a344c81f001e 0x154c422811919aa) (w 0xf2c37c48f98a36 0x26ce35986db12ba 0x207c26dc56309b5 0x390a5b7c689001e))))) (q (q (q (q (w 0x29445e824f0d52 0x3992052c1631bc2 0x9bc3ee82df00fe 0xeac4ae896b192e) (w 0x151c47e8e00979b 0x233c36d864b180f 0x249c05286b3179a 0x207c46e84d706ce)) (q (w 0x55c436883b001e 0x2965b786890b2e 0xe8c4ae8df70cd1 0x1e346fb8c5882af) (w 0x55e30f863d02ae 0x26cc36b8649132d 0x326440f46698d66 0xe14468468990d6))) (q (q (w 0x60c3a288eb065e 0x154c344884d02a2 0x23740528115103e 0x286c5fa478d90d6) (w 0xe3c344884d02a2 0x29408a878d108a 0xf94438468991ba 0x156c65588a50c86)) (q (w 0x207c5a88563132e 0x23740528115001e 0x158c46043e58d12 0x207c1f2884516a2) (w 0xf9634488dd001e 0xf9442681511955 0xf9646e80a5022a 0x21b23c6c56316a1)))) (q (q (q (w 0x4543c68b1b0cd2 0x5442b585d28cd3 0x1e3433489268ba7 0x21b434485d3109a) (w 0x294007881f07ca 0x5440c1400f91ba 0xf964ae86da814b 0x1424322859315c5)) (q (w 0x2e644ae86db0db2 0x270c2d146698d66 0xf8447946898cf6 0x1db4145478d847a) (w 0x207e028840e8edb 0x2aaa46ec06f1545 0x11dc1354927891e 0x34b2135c6b30dee))) (q (q (w 0xb941af49b39012 0x2a5e54b82a89387 0xaa2551c2bf04bd 0x142c2184ae3817a) (w 0x178c6ee85e696df 0x2f3630888709733 0x19b42fd4bf590da 0x1574222869e98b3)) (q (w 0x1eea2aec63d11ae 0xb7c53f47bb91d6 0x31d60a8884c98cf 0x2a5e1b0827b152d) (w 0xcd2655c23d10d9 0x19147054ccb93a6 0xaa443c8c5899ab 0x1a846dc8d2890f3)))))))) (q (q (q (q (q (q (q (w 0x2a5e6ff8a9698b3 0x2ea436f86450551 0x34a636d86a10d6e 0x34be32282bb0d31) (w 0x7bc0db809f0861 0x334415441e983d2 0x19a41d58c0699a3 0x135c36a8ce91066)) (q (w 0x1b563338c968cd3 0x1b52334c6690dad 0x1be2603c95d0756 0x325c47e866516de) (w 0x233c36d86450c86 0x2d425b7c6ff0d66 0x1a1c64b4b51932e 0x36ec5c783168d0f))) (q (q (w 0x323415c85e499d3 0x1a1e32286869abf 0x84a3e3c23d0f8d 0x375c6774d679bfe) (w 0x18543d689051a62 0x1fcc4b94cef87c2 0x301a3f9c3e119de 0x1c1469489738e0a)) (q (w 0x25cc4354cef8aa6 0x1e3408c88450fe6 0x25cc34386de92e7 0x21ac2a9870519de) (w 0x1e3408c88450fe6 0x309c2ae468799e2 0x17946af82bf005e 0x18642e68c8d0bc6)))) (q (q (q (w 0x1a1c4368cf10c7a 0x1bfc25d885b10aa 0x1fce30c8bdc8abb 0x157438288f91b75) (w 0x216c42a868710da 0x1a1e16481e48abb 0x280a4b9c66d192d 0x37fc3c74bdd8ce6)) (q (w 0x192c6ff8cd08f1f 0x156c36b4c278dba 0x1740c34cd18c92 0x33be0388b2680bb) (w 0x34a60d882a312e5 0xeb25eec26b17b9 0x18a46c64daf86e6 0xaa432786de9b67))) (q (q (w 0x9ec1e246df92ba 0x35ee0388d7a9b77 0x26ba6eec2bf0bd1 0xbdc6f34def80c2) (w 0x38064c88af49bef 0xe0a6e0c00d1b82 0x23f421883230376 0x1b7432586490552)) (q (w 0x25bc1c787c08377 0x336c4ae81ba8f83 0x19ac50841bb8d66 0x156c21889971c07) (w 0x3732704c6b30a8e 0x35ca3b2c3bb0eca 0x58c72f4d738cb2 0x2e6c36e4e0b8792))))) (q (q (q (q (w 0x2402713ce090d66 0x389e10b8e27070a 0xe343b2c0370ec9 0xf641eb89690516) (w 0x8f417f87990ee6 0x12f42ec4e298c26 0x38a43f587f50b3e 0xbfc713884d0ad6)) (q (w 0x211408a883b01fe 0x8f42e885ed0232 0xf623fac8710c26 0x8dc19648c7918e) (w 0x277e09689de9c4f 0x213461389971079 0x363440688c317b6 0x1acc36e86290c92))) (q (q (w 0x38247178b1a9c53 0x185c2468b1b9c52 0x1e34436855d10e2 0xe3c422838510aa) (w 0x30444354e2f90b6 0xe141c788451c5e 0x13644ff4e2f90b6 0x123417f89dd19de)) (q (w 0x311412f8a729c87 0x1b4c238840f0006 0x9ec37e8a030c02 0xeac4ae88fd0cda) (w 0x1acc30b84d71636 0x12343c6886d0b9a 0x21c417f87c1108a 0x38bc42d88550aba)))) (q (q (q (w 0x1f063808d288da7 0x326c37c826b1c1d 0x234436b8d410c92 0x23e4539c7010d66) (w 0x21b4369886b0f82 0x33c442d88550f1a 0x144e28981ca8da7 0x3ee07d85150971)) (q (w 0x145619189650706 0x1c042a982251991 0x3fc2e887f510d6 0x46442281151076) (w 0x21ac2468e288f83 0x1fd630b8c991c12 0xf5c14287650515 0x2f6c3f587990ee6))) (q (q (w 0x21ac30b82ff091a 0x21b43fa884d1822 0x46442288710f82 0x17b41c68329070a) (w 0x1574369885b10aa 0x1d4004476599e2 0x2c6e272836091f3 0x9ec68086fd112e)) (q (w 0xeac4ae88fd0cda 0x2154313886d0f82 0x189e3598119108a 0x304442687e710d5) (w 0x22a3e0c2ff0fea 0x1440cf82ed0446 0x13942078d4d09f2 0x280c68384710e02)))))) (q (q (q (q (q (w 0x23f4336827b0dfa 0x1acc1d583a312ba 0x12ec31385cd0f82 0x3fc438885509ae) (w 0x46442281151076 0x157442d86d30eca 0xbac3a8455d99e2 0x1cea05ec0c1017a)) (q (w 0x161c67c42eb8052 0x1cee2798a048c4f 0x35923a8c31d1a8d 0xd9c470476589e2) (w 0x1f9e1b38cf68f83 0x257a3fac701171d 0x1c0c67a46098c12 0x257e3828cde91c3))) (q (q (w 0x3782502c2211b55 0x26fc5814b8f86ce 0x237630b88dc9607 0x2fa603c6ff180d) (w 0xd8c6f240bf800e 0x2f617180bc988b 0x3482173c21705cd 0x187463f4cc986ce)) (q (w 0x1da6200876898ff 0x2fa66fc6a51cad 0x4846f140bf885e 0x337e1e58cde99eb) (w 0xaa2613c95d184d 0x309c35086b71b72 0x33e6036818899ef 0x38d2680c6a506c1)))) (q (q (q (w 0x382467b4d218af2 0x21b451d8cdb108a 0x32dc4388611091a 0x37a267bc3c90c06) (w 0x19a45a882350896 0x18f463586ff16de 0x181c305886d10e2 0x216c3598cf710de)) (q (w 0x3264369886b001e 0x21ac0d88a728cd3 0x21b443785d319b6 0x22fc28d89cf0d5e) (w 0x544052874513ee 0x3c3018669109a 0x174e42d883b0da6 0x181414d830f10e1))) (q (q (w 0x21bc11a886d00fe 0x9d41998db90012 0x1e2c3e086a9064a 0xf245c788bd1176) (w 0x21144b7838f0f92 0x135c25d886b077e 0xd9c007860310b6 0xefe2e981630da6)) (q (w 0x18444378d1d10e1 0x19a61b386030c0e 0x1e3e2e68db90f1d 0x153c69084b70861) (w 0x21c472087050a7e 0x31643c7886f0c16 0xefc10f866910da 0x180c2e9836702c6))))) (q (q (q (q (w 0x14221dfc6d3001e 0x55e63586ff02ae 0x9d45fe84e51709 0x1bfc303886f18fe) (w 0x1acc007860309ae 0x2f3436985d306ce 0x1b4a25bc6d3001e 0x153e25b886d15d2)) (q (w 0x21bc692866b0375 0x26ec422851b0c16 0x21b42a788711182 0x216c435856b096e) (w 0x3c30183bf109a 0x1544b541bb8da6 0x8c4958cc8877f 0x9d432f8cb70fba))) (q (q (w 0x21b4303886f18fe 0xd9c380860319d2 0x19ac1df840e896f 0x17346928c911b72) (w 0x182c308886f10da 0x180c1b384b710e2 0x1b4c2e9800f0376 0x267442a41bb89ae)) (q (w 0x37fc5578e16877f 0x174e13388e48a9f 0x3682334c9e70bc5 0x94c6f68a9f12b6) (w 0x2e9464b46d38b9a 0x1e3e5d586ff16de 0x33c23e0c1bb10e2 0x2ca446748c197fa)))) (q (q (q (w 0x22dc4b9894491cb 0x38e428d8cf111a2 0x6ec38086b311c6 0x233c53b8e18916f) (w 0xd9455a8acf067a 0xc742e888b7119f 0x2b22468c7010376 0x2b3c3ee833d04b2)) (q (w 0x21b445b83650ea2 0x1c040dd831d11a2 0x2a6c4d648b790d6 0x2b2442289451c76) (w 0x23461b28db71a72 0x20ec67784d913b9 0x1f040dd848d11a2 0x2efc4d648e38292))) (q (q (w 0x20ec1b28ac9159e 0x3264380884d02a2 0x5240dd88e310d6 0x1976401865c91c7) (w 0x20243b48b0f05e5 0xf841ee82b30ede 0x15940fa8b830e92 0x60c4ee8a570ad2)) (q (w 0x185c6778e4300e2 0x21b2179c48d05fe 0x21143ee8e3b0ea2 0xbcc41d8db711a2) (w 0x238c3e081bb0d7e 0xbce42a88e3116e 0x32e443c83a116d9 0x21bc12985cd13ca))))))) (q (q (q (q (q (q (w 0x180c308860b10da 0x12ec3e082f3001e 0x1b4c43741bb8376 0x180c308860b10da) (w 0x1b4e0db820e85e7 0x27823e0c31d119d 0x1f6c3b5406b80d6 0x22de1d08a769007)) (q (w 0xa2a467c78f0ab9 0x1c41f088d19c02 0x233c43882ff1626 0x8d442a883b10da) (w 0x157471183a9166a 0x3522467c1bb01fe 0x19b41b0860109ca 0x173428a82a904f6))) (q (q (w 0xc7467888e391fa 0xea435984bb09ae 0xea459a88cf04b2 0x15740dd80ff1c46) (w 0xd6413d8cf0919f 0x22dc4ec82a911fa 0x6ec07f8365063a 0x28cc4e448b78aba)) (q (w 0xf2c72a44938926 0x22dc467492b8b26 0x1d444ec8e30916f 0x67a4ddc365063a) (w 0x26ec45b49c980f6 0x6ec07f855d119e 0x157460788b790d6 0x388c3e0855c919f)))) (q (q (q (w 0x22dc38081bb119e 0x233e607885a8f83 0x6ec41d8e23022a 0x3fc4dd48b7916e) (w 0x157445b87c10376 0x45441d83670abb 0x124c41847c18376 0xbec17b877e916f)) (q (w 0x26a40c788cc93c3 0x20ec43584d718fe 0x21b4303886f022a 0x46442287c102ae) (w 0x55e2ae800f0376 0x55c42d86ff1889 0x55e2ae81bb01fe 0x21e41d1832311c5))) (q (q (w 0x216c08c88450d66 0x36e40dd84bb09ae 0x21b4305886f0b9a 0x180c0ab88710c22) (w 0x21b4640855d001e 0x3fc0ab88710c22 0x55e2ae800f0376 0x17fc01186930b8d)) (q (w 0x322c63f82750fba 0x8e3828553044a 0x5542d9802f0fb9 0x21bc303886d11ee) (w 0x154c3018cc30046 0x3c26b8705044a 0x55c08c88450f82 0x45441d80ff0aba))))) (q (q (q (q (w 0x334440840238376 0x1acc3808e0702ab 0x1844305886d10de 0x464422802310e2) (w 0x157400781bb10b6 0x303c0ab402382ae 0xa0401183691c46 0x23ea0c7c1bb0aba)) (q (w 0x63c01181bb01fe 0x3c26b84b686d3 0xda471181570aba 0xbcc43841578376) (w 0x3c011818f02ae 0x1b62007c55d0976 0x197c47e86451a5e 0x8e35986ff196e))) (q (q (w 0xd6a0abc44307e5 0x323c3f9418f8d52 0x335447e41bb8b9a 0x25aa179c6ff196e) (w 0x2c8c154436986ce 0xc8c43c43a3928a 0xa7c1c38d3c896f 0x1eec3a283be853f)) (q (w 0x20ec42d885510da 0x5345c083308abb 0xe3c60888448b67 0xdc13645ff870a) (w 0x9b617888d8806f 0x1da2011c6190045 0x362c6778d0f0a06 0x27742468a571302)))) (q (q (q (w 0x8c43882ff0c2e 0x1d343d588090fd6 0x8e03881890e92 0x186431e81bb18d1) (w 0x1e5c2ff83d88377 0xefe17f83bf0e96 0x21c22ffcc991099 0x21ac2a581bb077e)) (q (w 0x157400788630046 0x8e41d885b10aa 0x60a0ddc6830b45 0x1cb43be43bf90f6) (w 0x1c42468b268abb 0xae01584d48d07 0x1a4e052887b18b5 0x1cb635988131149))) (q (q (w 0xf5a3b4c27b0551 0x37dc1eb47bb974e 0x4ec0f747c187a6 0x2e410948138122) (w 0x17a2466c583114b 0x133a471c64907d2 0x28a447bcbf30282 0x218a47dc6b5095e)) (q (w 0x30c4422496b801e 0x39724f2c5591353 0x193c4cb86fd1396 0x21b44718cde93ef) (w 0xb346f387150486 0xe3c42289f70552 0x1b74198832f046a 0x340435486ab0646)))))) (q (q (q (q (q (w 0x54c42683c906c2 0x9d40a48151029a 0x341c2b18ca68487 0x34044fb82a9107a) (w 0xd8419186ab0d52 0x22d430e8d2694e7 0x21345ed888907f2 0xcbc1c7884514e6)) (q (w 0xd8468086a90dba 0x1fac3a1888f04ea 0x2bea444c1830e9a 0x2f6c0fe877f0a0a) (w 0x213417b856b0d26 0xe1c17983c910e2 0xedc14183d7071a 0x1d2c3cb87430eb2))) (q (q (w 0x7f60c1874d0fd6 0x2e6c34082191c79 0x20f437e8c270cae 0x4ec24685a30ac6) (w 0x18a417988710d66 0xa841de46939c42 0x202434989a88543 0x60c3a687eb0e92)) (q (w 0xef4716884c877b 0x1acc17986dd10e2 0x1d343f581fd1112 0x25ac4f282430306) (w 0x155421841fd8046 0x360c0fe42438a86 0xeb410c8a6283fb 0xc8c69a82c70552)))) (q (q (q (w 0x32c1db883106c2 0x22cc1c283d907a6 0x16c0a4851b08fa 0x60c2cf85a3109a) (w 0x9d426d80a50312 0x167c2b18e028197 0xef628d86cd0486 0xbce2d182f31a4d)) (q (w 0x193c21884fd11f5 0x13f447b44db93ee 0x19ac26d86dd0756 0x1aac19183250552) (w 0x31f441e86fd0d52 0xbcc2b186b30792 0x60c4268149077a 0x230c3c880cb014a))) (q (q (w 0x7f43c488eb0e96 0x8c4b5827509ae 0x17fa011c85b10d6 0x9d466240cb82a2) (w 0x3c487886283fb 0xbcc1c28a1c85e7 0x1d22065c85b0196 0x33e403684911cb2)) (q (w 0x8e065802285e7 0x1e0a065c2bd0529 0x25ca1dec5cd04aa 0x152c38081b10e5a) (w 0x7760ee80d88363 0x136e47e832306c1 0x285a011c0231075 0xab41ec45438252))))) (q (q (q (q (w 0xf92156c38d066a 0x206445143e58ab2 0x17fe2ac88e709aa 0x10c2349c22717f5) (w 0x9f41af46cd87d2 0x17c20087249033 0x1e763ce83e69113 0x185c57a84fd1491)) (q (w 0x99c52c48a380e2 0x1760a9805c9167 0xa2a0a9c1531111 0x1dbc3cb88899aea) (w 0xbfc0c387490e96 0x23de1ed87b6916b 0x13542ff84af0d99 0x1cb447e826b11ce))) (q (q (w 0x156426b81b109fa 0x17fe17d8dcc8363 0x6c247dc95d186d 0x43407f88451cf6) (w 0x9d41b541b18046 0x218a4b5c35b18fa 0xf920d8c00f0362 0x1acc2ac872d12e6)) (q (w 0x1fd43218e0e87cb 0x21ac3598c7317fa 0x23b20d8c1b10dfe 0x6c44314973980e) (w 0x43442241b1801e 0x81470184309353 0x1354710802907d6 0x1752102c3c912d6)))) (q (q (q (w 0x1804436866d11f6 0x105442a82751922 0x1fb449981871146 0x1f843f183f90e9a) (w 0x15ac5ed8a1f0fd6 0x1234102884d02a2 0x1a9c35586b310e2 0x13541ed88e7095e)) (q (w 0x3fc2cb84d709fa 0x8c0d889a90ab2 0x1c430b88b48363 0x3c0d88862840b) (w 0x211437f83e48363 0x218c0d88023021a 0x1dcc4444023801e 0x13642d141b18f32))) (q (q (w 0x6c43d787eb1362 0x1c424682ff040a 0x10b42ca42058c2e 0x8c42d44158856) (w 0x1c2439c811c89b3 0x1ce610c8df8823b 0x6e30b801b1b81 0x231a26cc4d91075)) (q (w 0x20aa444c48d05fe 0x162415c2ff0606 0x228e205860108f6 0x1ecc45ac49b0861) (w 0x13dc2a585cb199e 0x5412348c78e0a 0x239e3558358848f 0x20c20e2c1c50705)))))))))) (q (q (q (q (q (q (w 0x12bc356438380da 0x191415d869a91f7 0x6224b5c46b0c8b 0xe3c08689a99996) (w 0x27de510841e93cb 0x134a50bcc130669 0x24ea510c5e91b02 0x24ee3328c9712d6)) (q (w 0x34524b5c57717f9 0x164c5fb4a4980e2 0x33cc36a83a294c7 0x3ac0a043a38a96) (w 0x29ce30d88788dab 0x396a53bc23d13c9 0x298c6fe4a9b8b02 0x11fc2144a639816))) (q (q (w 0x1dec5d34a9f890e 0x2ad623f877a955f 0x2ba6243852f0b49 0x8d457dc06f18dd) (w 0x37c162801e9647 0xc2e18582a8803f 0x14ea594c2bb0629 0x2e6c60647778eee)) (q (w 0x19c6c94b518ab2 0x2dbe0338a1296db 0xe4e1c982f907b1 0x17a42f585cd0c49) (w 0xa2c1ed8629046a 0xc040378aab0d0a 0x2e0635385e89557 0x107c20b801107cd)))) (q (q (q (w 0x44408187168023 0x111c22185e287cf 0x266a5c1c4a3088f 0x3774510499b87fe) (w 0x2e6e25789ca971f 0xf4a5d2c17306c1 0x9f45d24bab871e 0x9741f785e8974b)) (q (w 0x2f361c788ca977f 0x168a102c20513b9 0x1ce23b6c06f0eda 0x123c3b64a95952a) (w 0x2ce457a476d85fa 0x1eac3b7848d05fe 0xe3c6b54b399012 0x2fee1338c5e97ef))) (q (q (w 0x1dbc3cb85d314b5 0x174e17f87490e96 0x17dc607c4730ce5 0x1a8c68084ef05ca) (w 0x171a608c6f90df6 0x31b41af4c13844e 0x30de09f8ab29863 0x139a622c7011935)) (q (w 0x2b5a273c4ad09e2 0x4540c14ad78cc2 0x3724292811c98b3 0x170a08ec70f0f6a) (w 0x34b2602c583180a 0xbfc5fb4c5f8c2e 0x31a6220808e97ef 0x25c2637c16b06c1))))) (q (q (q (q (w 0x1e141974c7f8a62 0x2dfe3808b7e8f0b 0x3cc1bb81d90385 0x129a0e1c6db0406) (w 0x1ece216842f0f66 0x70e62181c318c1 0x31823d9c7b310c5 0x3c4338c430406)) (q (w 0x171411085c10f66 0x203c34042038a7e 0x171435a81c28d03 0x70e00788670a7e) (w 0x2b4c28c837701d9 0x218c29f86b5095e 0x14fc2e286b50db6 0x3620e1c1c30406))) (q (q (w 0x15740474203818e 0x157602b83608a7f 0x1c450a82cf0515 0x11cc34d42cf847a) (w 0x17941608c8c8f67 0x310e5208d00901f 0x1da62e687690c01 0x2e8a640c5750385)) (q (w 0x15145cd4ba380e2 0x322e3058d5a9737 0x90c13b80cb0ca5 0x1462065c40f1a9a) (w 0xdd41bf8b2f0dce 0xa5415e865310f2 0x10341f485e10196 0x1ae43568a930096)))) (q (q (q (w 0x9dc2fd86cd095e 0x12da065c5cd0c36 0x32c1bac5e5049e 0x173435c86ad0c36) (w 0x1462065c6cd095e 0x3e42c38b870996 0x32c004840f01ea 0x1b3425786b90d5a)) (q (w 0x32e30d83bd0b9a 0x17e207cc4e30825 0x22a21bfc66b080e 0x262433f43bd873a) (w 0xe546be44138e06 0x38841b044b785f2 0x15f46d444cb863a 0x21e635986dc8bc3))) (q (q (w 0x22a633f80571a9d 0x305a4c4c39b1c4d 0x147c2144a938d56 0x237e09e88de965f) (w 0x12d4192817101f9 0x32361db85e0982f 0x18ea555c4911555 0x2bfa647c77f0ffa)) (q (w 0x20fc19f448b8916 0x20fe1938385072e 0x25d257fc9d911f9 0xa2a64bc56b0a62) (w 0x27d617e806f13ea 0x28d264dc39107a1 0x3ac0bd4a3587fe 0x330e31e87f2994f)))))) (q (q (w 0x386a662c57d0e75 0x19e40084cc98876 0x15f467340118c56 0x1cec5e884ea8cf3) (w 0x2f4627984ad02d6 0x17a2665c3fd082d 0x1bfc54e4cd18c92 0x11ec65d4a9d8d66)) (q (w 0x369a23dc21308ea 0x10442774cbb8212 0x337e234841099ab 0x34b2673c56d0b35) (w 0x31441eb4ce99c9a 0x4d8c2ff1362 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389360799403214108672004),(7,16979255381),(8,54504919637412299927881258994395299889),(13,4169401036213244305413),(15,515044718533180521813973803150),(17,76473081297118850762317849),(21,8117540287062857785477),(27,1324114368627269641),(29,10551960982613777399815),(33,124824173590529663033212935),(46,1261055727171215367),(53,2287612460463764455441),(68,92369178460297),(69,131953274978448),(78,4462669916623847844076646281920645),(81,108313439240333),(82,1261055726500126740),(94,8523413693229088104591),(95,67103020661321796974485639),(101,69823915650910577497776297),(116,15827698245454753071123),(118,837758051981418645),(124,1035947224662728838),(125,117661972979867),(128,1823973793681547270),(142,2535531480880623379406947543465988),(143,8412530502476195242009),(169,51682885181447),(170,77380587633863380239638685),(171,116562259910788),(172,130857119236286),(173,87421443301508),(176,8892375605650314879142),(183,118208171532420),(199,124807321944214),(215,999917878962176132),(216,130870057134768111030018056),(220,9224371956933029240979),(221,34156213156237184156172336),(225,9445872500154973249752),(226,5071142200200959281524266887250066),(233,999917329072046230),(238,467994533489602041545992814728),(244,544755883902032456780040347796),(246,3837359667078345834504),(250,3837283092686849622024),(254,8560329705974331154566),(257,4178612185840249384178319526789254),(258,34155733464315227883773977),(259,563012082338471996),(261,720663361889681550),(262,59243416400319521383055493),(284,10920940921525658525704),(287,4462662491399397460933783316537352),(289,139103053717710),(290,881501563393400291938766487556),(291,10773348923201055662093),(308,31131979875570177766735876),(309,140754468593854),(310,27203708975710115926999081),(321,279256163923705876),(334,1324114368560160774),(335,93090977724882706120196102),(336,283758665448914974),(342,1441321209106374676),(343,14020966716625669029933),(344,175929444237357),(346,10773389486384832880644),(359,89464348029142593092001817),(361,10551960975468025602070),(365,77380144857966262831538351),(371,549711874229559411913618800788),(373,108313439338637),(377,4169432573504190054417),(378,175925014814737),(386,2271751207637107473953484406128649),(389,1085469776657350801),(395,139103322218702),(396,131956429430928),(397,1711436583582441549),(405,2287666510257906286612),(436,94569342640278),(442,71335183686970745711648937),(447,1044962122311327951),(448,124258908332187),(449,9663881225),(457,175924880678941),(460,11363433064927097757716),(465,9445872508951267549365),(472,138551150149788),(474,4612194980716322660377),(478,1387177408263856153),(479,194065480204308),(482,801736952080752790),(498,1153060608331653277),(499,1842001386330562566),(506,1139543212782297220),(516,8191322758109539254407),(521,596759038545247573015174561926),(522,1008928926440464542),(530,279256163923689480),(532,224306412503116),(547,1044961022799651021),(548,594278926303732231058777817224),(557,13577312604388730724423),(560,1477237858758156356),(562,13577312602189103489072),(563,124825649582289029129879566),(573,67103316020913201512439958),(581,111225344864159682825822285),(585,508960090381336593),(596,7564052382712339865754),(597,1837521980522930254),(603,4612154417530397818888),(610,3394583752918306299933),(613,855783446144082052),(620,1139537711398584407),(621,102815881281686),(626,14966907031),(627,1013431976379195590),(644,139103053660317),(649,1004404982089474194),(650,75566202618122521378521275),(667,29017651170518961356374044),(668,12839492374438441771036),(671,22971730602180277816107012),(673,66498779238544706425299091),(679,67101729389236637372956817),(686,896320791397974151),(697,9335115471767049961629),(729,3209972179398599802899),(745,10367871892629395677209),(749,107599010140684363212816420),(752,139103322169534),(767,1783487579073945631),(772,13134545706772720951337),(785,128108541542441),(787,120410953269398),(792,37783101318059662709833774),(802,77380587593335930254500013),(810,633901471333153050184327495884),(814,4095636594410358423596),(820,102767402575407293557022740),(828,139104194666711),(831,132506655170758),(832,11843318662559812943920),(833,4169401061502011777044),(835,71635791567149200395419796),(836,34156213174255431157792848),(841,76473450434700800018325649),(856,15680200863405396230152),(862,124259512541371),(868,563009332753899549),(870,1031444175731146949),(873,67103463518288104782012566),(874,6641530511650326749316),(879,77380587498742194661343389),(900,213856219611140),(901,154487558414356),(902,216055242866692),(903,218254266122244),(904,68725651185684),(905,137453852942447),(906,222652312633348),(907,224851335888900),(908,959366236768223379),(909,229252201357332),(910,68726255427613),(911,563000536660877337),(912,11843318661460032880688),(913,213858904293420),(914,3468379737509561810952),(918,140754468700333),(919,3318031),(921,3481873),(922,216057927548972),(923,213861052039244),(924,76472675441731484377055377),(925,122060220833945),(926,8412688192243149996164),(927,623989487689483388551901184148),(928,3172975101312455720964),(931,3449113),(933,3514649),(934,3547417),(935,5111763974927156791759565879345288),(936,125906229338245),(937,3394471154679204233236),(938,3514653),(939,3547421),(940,3383583),(941,3547423),(943,3252517),(946,1139534415213011077),(948,8781690636507039613100),(950,3837359668175239938065),(951,3481897),(953,3547433),(954,216060075294796),(955,37480131907821365579317276),(956,217707194990636),(957,222657145061452),(958,222105241501740),(959,224854020571180),(960,12101532530699741241369),(961,8560320698775009263749),(962,4612172457768705761300),(965,3547445),(966,454910295165706260),(967,16980517045),(972,3547457),(973,3252549),(974,14315123807345938309124),(975,3318087),(977,3318109),(980,3023177),(981,3481929),(982,3514697),(984,139103389237426),(985,77380144848943670346965168),(986,217709342736460),(987,508966136084504593),(988,4422080338314117699579800034803847),(989,1819630175479349289),(990,107598382910851808959569961),(992,1819630178901934133),(993,563012082607030357),(995,32644834507276464907788329),(997,1589822351347335190),(998,1387164214594281513),(1001,8781695141205238923414),(1002,138548934582325),(1004,3505286745255513260062),(1005,1878056573977665577),(1006,10268893316),(1011,1044928033289609351),(1012,46732801343517),(1014,3416421),(1015,196271215050812),(1016,4612140928722553610269),(1017,1085497268072390820),(1018,139104395993295),(1023,563009331076177956),(1025,1337624618693206057),(1028,3481969),(1029,77380144857964065217847501),(1031,71335183677961894102368397),(1032,15101321420),(1033,66498779238544706290983045),(1034,12138466566639385706544),(1035,42540427933789595742189732397735125202),(1036,1040435979876483207),(1037,229256563884092),(1038,1130504673687732372),(1039,117661570228367),(1043,101167016542358),(1044,83572547723273),(1045,92368641335345),(1049,810733705034899477),(1054,1126026915335233695),(1055,55617266225352479594938429),(1059,1657393389933207569),(1083,9335178530960542507061),(1084,139104060407996),(1085,2892057),(1086,3579091739243838603272),(1087,104465954152598),(1088,6383316631413488566420),(1089,563009333223923732),(1090,34156213174255431426113604),(1091,3579060201952221798408),(1092,508960090515537961),(1093,860234262098911257),(1094,972895731106570438),(1095,3383639),(1096,3416445),(1097,1711543788650594349),(1098,7564052382712138514580),(1099,1071984270166614182),(1100,1824010081726464031),(1101,140753462083795),(1102,77380144799411771899838671),(1103,544759509646406076895413289100),(1104,1130524467246309524),(1105,69823804943402543954854023),(1106,67103020796430335752716433),(1107,972895731106177177),(1108,132506655170695),(1109,119858781192347),(1110,8302025742199402438809),(1111,3121473),(1112,1135011022027194523),(1113,10921224649951651635225),(1114,1085491219885859022),(1115,648580475258634302),(1116,3023157),(1117,101166211129494),(1118,101167016435862),(1119,3416405),(1120,1153058959735373911),(1121,3514721),(1122,2892097),(1123,9335137992516583030937),(1124,3579091732649252192304),(1125,34088887427108),(1126,68009715161141307633746065),(1127,139103321694260),(1128,279805884528780543951089467400),(1129,67101249760377172994998414),(1130,61151627840759840220177423281523654704),(1131,9445872508951536042172),(1132,3320765255823988736044),(1133,132507191689388),(1134,1477242804748230673),(1135,8302025743299115393181),(1136,1085491219684073617),(1137,9335083949870810767524),(1138,1153060609606656188),(1139,116011228922022),(1140,105015844151461),(1141,3416373),(1142,9445872508949925167261),(1143,187470759501844),(1144,187472437223453),(1145,382843355278901268),(1146,2924885),(1147,887271256247050257),(1148,689131017068421252),(1149,1126024166355148978),(1150,1564844),(1151,229253879201812),(1152,32988905996324),(1153,3579082728199984545812),(1154,3514709),(1155,8302007728899599098006),(1156,116010826121366),(1157,9335052421375286984858),(1158,77380587521269540660576461),(1159,139103322153148),(1160,9445746394416664535193),(1161,77380144857964063808397509),(1162,1085491220020134095),(1163,209460992057364),(1164,68725181423645),(1165,118761685827731),(1166,4612100382582011887636),(1167,176475643224084),(1168,125732897434903800833507376),(1169,208922041360444),(1170,68725986803741),(1171,12101532540045590077457),(1172,2629929),(1173,137452846440607),(1174,1017933926738911410),(1175,544758907139085310978716827701),(1176,175930249445405),(1177,3449161),(1178,3394583752918440419345),(1179,414377899526176828),(1180,3837359668177857462280),(1181,1153060609002692797),(1182,1896072623096905736),(1183,13577312604388730871825),(1184,279245718563225617),(1185,76171182117838041390874820),(1186,139100905971886),(1187,3449129),(1188,959382182504931349),(1189,208923115102268),(1190,235851754487888),(1191,229256563753020),(1192,194072191664188),(1193,563003285909930044),(1194,101167217803412),(1195,2793801),(1196,1139531116677685405),(1197,9335097462319832735908),(1198,139100905914525),(1199,9335137996365679403184),(1200,124259512500402),(1201,229254349103172),(1202,137454121795771),(1203,89464348029142593159110694),(1204,10920981453922841731110),(1205,9445858998152788189403),(1206,1139534965237235890),(1207,1531277205324603421),(1208,4612194980717128286268),(1209,1153060609002676381),(1210,436900847075967036),(1211,1387177410411536409),(1212,563003285439946777),(1213,169333179719700),(1214,34088887427092),(1215,1531274456545533977),(1216,193521630584924),(1217,633898146676441616215547707565),(1218,563003286044246076),(1219,9445818464106941382829),(1220,1387177408263987241),(1221,16845750444),(1222,68726725001276),(1223,68726724927536),(1224,2695465),(1225,4169401060401426366472),(1226,563012082606710825),(1227,14966947999),(1228,4612194980716322463769),(1229,99135754595085518851350553),(1230,153934379556884),(1231,12101519014403300991001),(1232,208923115102300),(1233,8191196629828961018006),(1234,1261030437330010129),(1235,1531292599292960836),(1236,2213847999418284015624),(1237,1531305793096949828),(1238,103366442524836),(1239,12101573072442370629640),(1240,4169401048309281660953),(1241,15680241429891131383856),(1242,1031425481885720733),(1243,14647975849153043619865),(1244,229254349103124),(1245,125906229338260),(1246,12101573076292473503812),(1247,103915996954781),(1248,68727060791341),(1249,1076464776895651990),(1250,34156139369260889183748144),(1251,4169419077553211744326),(1252,65287897906426778783719557),(1253,990912328638914717),(1254,153940822007828),(1255,186923755413524),(1256,4169401060405453291540),(1257,2531609),(1258,3984965149813216165956),(1259,563003286043983901),(1260,828761849185280148),(1261,2695449),(1262,4169401048307872243732),(1263,66497856775238581711151237),(1264,224857711657009),(1265,3579082725447514095624),(1266,238710573406298120),(1267,186930197864468),(1268,1265562078530797588),(1269,154487088513044),(1270,27917778992),(1271,163279154626568),(1272,6937173413731375992848760355668055),(1273,176480005619772),(1274,3837202023496584298513),(1275,3837283093786361249800),(1276,130856582103199),(1277,436900847075950640),(1278,2629913),(1279,270242367599198228),(1280,279249566853939220),(1281,140754468847806),(1282,1085491220019667089),(1283,176473294159880),(1284,270242368672964630),(1285,138004615635100),(1286,563012082338594876),(1287,208915598770229),(1288,137454927200415),(1289,1261037034399662085),(1290,10920927384338228887560),(1291,1607818055877165076),(1292,62870636653085369849487502),(1293,154485410668564),(1294,270245116378267668),(1295,3579091736498750930966),(1296,39216871107069651019518920144064970920),(1297,72845455256526777146785932),(1298,8449599696438547423365),(1299,169335864131637),(1300,137454121820307),(1301,117108659953811),(1302,563012082002788393),(1303,235299515310100),(1304,4868332964280174423327107244474504),(1305,176478126571600),(1306,4169428084752600719382),(1307,1040435979876712623),(1308,3579082728199984422941),(1309,436895898468261917),(1310,186926976696405),(1311,118209849475231),(1312,113260906021007),(1313,1441214007326769169),(1314,436899746759016496),(1315,175925887311889),(1316,1261055727171264537),(1317,68010194893611054185111712),(1318,972895731307806868),(1319,1711436585461653564),(1320,77380144799410672119685280),(1321,37782916828106975731023932),(1322,113260906135695),(1323,4169180355983011160084),(1324,10920940892388331929625),(1325,10920981424784978264089),(1326,1878069769794723860),(1327,1062975419295621284),(1328,12101573076290661130248),(1329,1153054009650938015),(1330,23576857594774246954082331),(1331,27808430103887521675116552),(1332,1044962122512515238),(1333,963857191877664901),(1334,131407143190700),(1335,14429642884),(1336,1153045212417122463),(1337,8523427210625778286761),(1338,594283460661206683532781674650),(1339,3726481016211514793992),(1340,109413756452999),(1341,846777897162416149),(1342,66497856833789775383339156),(1343,1071984270167023791),(1344,3481957),(1345,85837127803408787481796628),(1346,77380144799411771631329440),(1347,77380144799408473029337248),(1348,1071983720074371111),(1349,140754267390063),(1350,7969822190145161576581),(1351,972894630654935133),(1352,31433842382079911780335624),(1353,972894631259168916),(1354,626470506182420841900278972561),(1355,619039842045550389301536333974),(1356,1013431976379195542),(1357,139103724904655),(1358,139104396026044),(1359,224306882363473),(1360,12101951378660031537177),(1361,851279296895164548),(1362,1067447680156934276),(1363,1013428677844189334),(1364,8449626707038779580580),(1365,61151141169389175156961632587841085457),(1366,1040432680938946695),(1367,3320765255823988760617),(1368,1135011021691650204),(1369,8449437547608159715461),(1370,1824011181439459404),(1371,101167217893526),(1372,9335183005970720981142),(1373,1013428677844287638),(1374,137453853196399),(1375,1017928977191755954),(1376,1445724207446794300),(1377,1085491219885859020),(1378,101167016362023),(1379,1878069771674361916),(1380,101167217868950),(1381,66497856797758229383905413),(1382,76473782494107425654292668),(1383,1153060605512843445),(1384,111225787599528250737033264),(1385,9335065929974743187604),(1386,8302007711854551572628),(1387,8892375605650516467910),(1388,7969952822021810364549),(1389,716158662817661060),(1390,1153054010657718444),(1391,12148007065),(1392,1130533264211607716),(1393,837764099362381959),(1394,1126021966526472382),(1395,1661896989560578108),(1396,193520556679197),(1397,9335178518309179465781),(1398,846777897163571333),(1399,563012082606612509),(1400,1080987069898653895),(1401,12544240884268098887705),(1402,12101573076292473487368),(1403,3394583752915957219336),(1404,3579051193653321211912),(1405,1333122667058069521),(1406,1139540462862303411),(1407,860288696045682836),(1408,1585320401323122719),(1409,815247201609703581),(1410,175929444237353),(1411,175934544945193),(1412,3023129),(1413,968373436358566035),(1414,1585335794821480533),(1415,37480722248671019093557292),(1416,15089819475306847854613),(1417,125351909728297),(1418,1531277205727518788),(1419,1585320401255964703),(1420,1261054626988498963),(1421,1004412131062726822),(1422,122609976590540),(1423,1153060607257837758),(1424,999917328870326343),(1425,1333156206390616081),(1426,67102393472023290447011975),(1427,3579091732646768836616),(1428,1080967826297438376),(1429,8523368657784918950023),(1430,1139532216055480524),(1431,15053106167432971141196),(1432,4612194980716322430993),(1433,122609976574111),(1434,103366241058964),(1435,911158024905821670478988050469),(1436,128452537766644901264826376),(1437,12101519022650443505689),(1438,238051851206697),(1439,1585329197751697485),(1440,1878069770600489028),(1441,153934379556886),(1442,1585335794821406800),(1443,117110136283270),(1444,1878069771674361948),(1445,990910679573217301),(1446,10470006845),(1447,193520556818511),(1448,5132068672287477158941551637012628),(1449,37480832969667857997201452),(1450,1878069770869022805),(1451,139104396099806),(1452,15054128493344745816154),(1453,139104395968702),(1454,139104194642110),(1455,208915598639163),(1456,1878069770868924493),(1457,1261054627659587589),(1458,140754468659359),(1459,9445818460808339390640),(1460,13135667104731418599501),(1461,990910129817288852),(1462,15089828488003660734473),(1463,1261037035473543173),(1464,25389360799404313821626372),(1465,108312969494662),(1466,175930249535519),(1467,815249400095285269),(1468,9298285040065083850942),(1469,9445858997602965242062),(1470,10920940892388331913241),(1471,9335133491666540544206),(1472,1062975420302393508),(1473,72544109497576526230200526),(1474,1085495069048881318),(1475,8523395679932774531204),(1476,118209849499807),(1477,968378385436033183),(1478,175925082054687),(1479,39216871107069651019518920144669016232),(1480,1153060609002537133),(1481,1153060609002741965),(1482,72845418376549429549342860),(1483,139104395952316),(1484,626467786025566774630070681732),(1485,120410818732189),(1486,7140101456226975225653219201114137),(1487,33853944789827131569438764),(1488,7859141737249454276765),(1489,194066553970710),(1490,1040435979473903751),(1491,222105241526313),(1492,1085495069049110703),(1493,175926021627933),(1494,53198639737299335484866695),(1495,12987985065750416711748),(1496,7674638256168252850309),(1497,1585320400517718047),(1498,120411020517574),(1499,981886983952621719),(1500,981902380739747991),(1501,193520556818449),(1502,9335178533710866424028),(1503,8707894651364685815941),(1504,9445872513900143747292),(1505,4665489063924366846413394807013524),(1506,999917878962176153),(1507,1878069769794920477),(1508,4612122919273994035229),(1509,7969961814927749488775),(1510,34088417525789),(1511,4169450606599229636625),(1512,1035946126090641542),(1513,69521204589670402033369222),(1514,34156213156237184021954608),(1515,7969822190145161560199),(1516,9335178527112722612397),(1517,1585320400987488287),(1518,9445872508401847091374),(1519,55616491367525793297211525),(1520,972895731307823254),(1521,104465953898535),(1522,13577600837514064396392),(1523,12101573076290526978065),(1524,9445872506202488479932),(1525,8449437547608159789189),(1526,972895731307823239),(1527,1531279404817883156),(1528,270245116646727702),(1529,990910679573217413),(1530,16107995241),(1531,508962286787174429),(1532,8892344075504718184593),(1533,97866601717799),(1534,1153058959735447774),(1535,118211795476633),(1536,1153052361591742654),(1537,1153054010859184318),(1538,557139516568425717738950090902),(1539,139104395698333),(1540,1040455772629680294),(1541,1153054009651085471),(1542,9335178530960543547549),(1543,1080995317645107374),(1544,9445813951710079991958),(1545,77379554490089513994657937),(1546,972895731106570390),(1547,118207835963539),(1548,237502900961340),(1549,1040450275608510671),(1550,1873566170973192277),(1551,175926021529617),(1552,8302007727800557535380),(1553,9445746394416664535185),(1554,999917878962176135),(1555,76473782494107422701117597),(1556,8523395679382683246727),(1557,9335137996365948010660),(1558,153933305790481),(1559,169334790389813),(1560,8486430124843791220886),(1561,1139528917520195737),(1562,986407079945396372),(1563,8449568153646822473861),(1564,968373436022988947),(1565,9445746396616225120464),(1566,990910679572709523),(1567,138554573168781),(1568,1040457421158686884),(1569,9261193370989105381519),(1570,9335178524913699381422),(1571,1013430877135978650),(1572,9445872495206566863053),(1573,1657386792662138897),(1574,1135039063399170237),(1575,999919528296767623),(1576,2695489),(1577,13577312605488242360361),(1578,1711436585126035509),(1579,72845344589573134576918664),(1580,1261054628464893974),(1581,1585320401323089951),(1582,69521425955105635693084806),(1583,13577312605487772336169),(1584,999919528296767638),(1585,120411020517526),(1586,101167217819798),(1587,1044962122512343215),(1588,9887945740058032709636),(1589,139104396026076),(1590,126457663250599),(1591,968378385436033177),(1592,1139534415213011140),(1593,139104060448981),(1594,86867257270295),(1595,7859141737249454194841),(1596,169334790922293),(1597,98967322140813),(1598,97867676246166),(1599,4612194980717128024093),(1600,9445872500154771898583),(1601,116009618104470),(1602,175930249560117),(1603,8301958157414907936913),(1604,70126147164364328347664516),(1605,12101573075742046683204),(1606,139103322169407),(1607,37480722248663321169739820),(1608,127008962560169),(1609,1842018980395655174),(1610,1013431976379072665),(1611,37782510923154717831061533),(1612,16980385951),(1613,1441220604396478512),(1614,8449626711987856973988),(1615,131957436235919),(1616,138551150149807),(1617,68725987065885),(1618,6382978816356022435886),(1619,7895918115861831000198),(1620,229254953082900),(1621,125347882672165),(1622,4169432588352093732872),(1623,123709488152729),(1624,1261030437329993745),(1625,8449563661043385147557),(1626,9335097462319832539309),(1627,139104396042430),(1628,8560320698774942154901),(1629,1787975784867209222),(1630,1531292599292960788),(1631,193520556802065),(1632,8560329705974331129990),(1633,1139543212379906212),(1634,123709488275609),(1635,104466155503782),(1636,1477237858623922246),(1637,12101532543344930578500),(1638,1585329197751640141),(1639,9445746396616225054880),(1640,9335083949870273822884),(1641,117661570228375),(1642,69521425950599287017750662),(1643,31435797822528365793714184),(1644,116561924366501),(1645,127558852845743),(1646,9445872508950931800237),(1647,126457864577158),(1648,77380144799411771630887057),(1649,1139534415213011092),(1650,1387164214124249093),(1651,12986944727638283509791),(1652,4169459613798484131888),(1653,1126026365982359730),(1654,121510263562405),(1656,1884247),(1658,67103500276667713489936531),(1660,153933305774097),(1661,4503234731298638596562915014361230),(1662,1531292599561445461),(1663,1648378493358686247),(1664,138001461330070),(1665,1157556511042060466),(1666,140752388079727),(1667,8523413684433733386406),(1668,12544348980005004877844),(1669,1013428127752831126),(1670,77380144799411770892746909),(1671,13577312602188096593959),(1672,208915598639149),(1673,1022438075987951764),(1674,1261055726500126728),(1675,193520556818509),(1676,29319771904421380357472300),(1677,119311306506264),(1679,86321931657350),(1681,382840057213919257),(1682,130857387729065),(1685,30224768984008543076139012),(1688,12101532540046865457220),(1689,122060287959187),(1691,8744747577974843482260),(1692,99517547618454),(1693,116010960257179),(1695,8707908163811694452869),(1696,103915929854108),(1697,125906699329705),(1698,29319956398883712532529156),(1700,137454927200428),(1701,1071983720075411495),(1704,89464348029142593159110664),(1705,968375086901149849),(1706,7969822190145161552008),(1707,10330559516384411435016),(1708,65289853400915678338285701),(1710,89464347790445215167488017),(1711,71335183677961894102442152),(1712,7969961814928219381896),(1713,77379554490085665703985309),(1715,8191129075834550403214),(1716,224854221955118),(1717,454896551270416425),(1718,37782252628212985899728942),(1719,1711436585126027349),(1720,140754267414687),(1721,34156250045217882449068076),(1723,563012082607071317),(1724,1878047777884643353),(1725,270242368672964628),(1727,126457663250575),(1730,33853944789819433645621292),(1731,2140043011473245519876),(1732,1819630175345131561),(1733,12987985065750416695304),(1734,13577312604388730732585),(1735,1441214007326769193),(1736,9298285045013825716414),(1737,1842020078028251140),(1738,1441214007326769197),(1739,1787976885586771972),(1740,1585320400853270605),(1741,21476401212),(1742,549707644132933932576710770832),(1743,65289853400911829846261893),(1745,1603336998385786921),(1746,1878056575655387177),(1750,132506655137951),(1751,860291444757594268),(1752,13577312604388730732561),(1753,13577871053491303743529),(1754,99517346291862),(1755,139100368904345),(1756,9335097462319832473769),(1757,1040429382202810518),(1758,3763397025106856566790),(1759,1044962122311188615),(1761,99516943638678),(1762,1387137825308483604),(1763,59847953106111429574983815),(1764,1783494178157273166),(1765,1387177408666705956),(1766,217707530518559),(1767,76473007717346079250292900),(1768,75566055012632637669105814),(1769,71335072983970160288530573),(1770,1153058959735447742),(1771,12101532534548031938567),(1772,1139537714419056815),(1773,1085497268072390852),(1775,896317492863058052),(1779,222105442885678),(1781,9445872513899338105005),(1783,12101573072442370629639),(1784,1153060609606779071),(1785,140754468716764),(1786,139103322226908),(1789,27203708975712865310048287),(1791,12819202207),(1794,1657456062096015377),(1797,75566719199019674828529817),(1798,12416524340),(1799,123710025089228),(1800,75564874335436931207626906),(1801,1842018978516606982),(1802,77380144799411771899764896),(1803,67101803230256677629698198),(1806,139103322226845),(1807,87421308944516),(1808,10671546500),(1809,85772108210197),(1810,12819341489),(1813,123709689569425),(1814,1585329197751656479),(1817,77380144799410672119316625),(1819,139104060448956),(1823,229261395591253),(1827,222660164468740),(1828,139104194666686),(1829,123709890871453),(1831,1950106469487812616),(1833,6678523090535292575892),(1839,619042563678369192688057835670),(1841,2324487928714646044676),(1843,508939744919584785),(1844,37782363340203724858834988),(1845,12013584516),(1847,4612077878327770341401),(1849,229253879078941),(1850,828760199112368275),(1851,66499000473372251483439244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2748104,get4 s2748104 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2748104 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d7637d8b5d0e0d 0x1352677c1150f19 0x15f454c4cf38a9a 0x113c22180e299ef) (w 0x14f42e24d1d87e6 0x31f2693c5751a43 0xc0c1ec4d2982ee 0x237e2a688de9a5b)) (q (w 0x241a697c1770a9d 0x13ba483c4f502ca 0x2c5c5ac4d358b22 0x414089871496b3) (w 0x44e0388d56820b 0x134a69ec4f10999 0x29f26a3c51b168e 0x29f669b85e9057e))) (q (q (w 0x33ca554c2b91551 0x87c05f4cf389ee 0x15ec61240bf8b06 0x35362ba8c248b07) (w 0x101c35685170861 0x18646264d4f8b9a 0x9745df8b350bce 0x17a259ac5cd07de)) (q (w 0x355e19b8a0b9416 0x134c35184af1599 0x218c19d83370486 0xe0219dc00f09b2) (w 0xcea566c7190962 0xaa43b4866f0d9a 0xcea35ac6b70d6a 0x18042fe85df0cd6)))) (q (q (q (w 0x1ad4514800904fa 0xcee12c825d0b9a 0x1ac2265cdff0995 0x21c4038874905fe) (w 0x1ac630186191492 0x15435ac8fd06c1 0x132c42686b10bfa 0x8d412e800904fa)) (q (w 0x23ea265c31d0b9a 0xc1f988fb8d72 0x17942268431081e 0x17341b5831d0bce) (w 0x32c2f34d5b82fa 0xbbc4ff811510c6 0xe44025840b052a 0x136443a81fd04ea))) (q (q (w 0x5440be85cd10b6 0x21c2065c36310ce 0x107420981fd8c2e 0x1d2444387ab10d6) (w 0x29241ed834d00e2 0x11cc20585e70bf6 0x173406588551ab6 0x19f2065c3f910ce)) (q (w 0x200400e8cff056a 0x226452c841d0ec2 0x12043b787ab1012 0x1d2417f84890e4a) (w 0x1ac4193807113ee 0x21541b58a4910e2 0x32c301861b0c32 0x5440be85ed0ba2))))) (q (q (q (q (w 0x322a00ec3f910ce 0x1c040e140cb92ae 0x1d1c5a1883a856b 0x21c417f83d90f26) (w 0x1d9c14e824886c7 0x53438487150eba 0x6240c3803d0032 0x185c0388a590516)) (q (w 0x454431429d85fe 0xcfa209c83b10b6 0x22bc5824761826e 0xa2a3b3c3970d96) (w 0x14b42d2480193de 0x101c56b4887890e 0xae017802a9133 0x11be071846f01b1))) (q (q (w 0x291a457c3911195 0x326a465c48f1466 0x15ac51a495785fe 0x15a423f8a1e93df) (w 0x142c23886cc93ff 0x287e2568b8709d6 0x11de239847709d9 0x28ce2ab85450861)) (q (w 0x79251ac54914a1 0x72a079c0eb01e6 0x4045d34a518a1e 0x2b5e10b8cf48203) (w 0x22c60f388b103dd 0x1204244811d0d8d 0x31862ba8c609917 0x133a67ac5890d99)))) (q (q (q (w 0x4c46794cff8a8a 0x12c409584ce99e7 0x43c3a5899c9ab7 0x35d613389089acb) (w 0x115c1bb864d075d 0x264643849d03de 0x1c0c5b343af8aa2 0x23645d38b8c96cf)) (q (w 0x2c5c243847f0ef6 0x1fac5af88930b4a 0x1d2c3a688910f2e 0x18da6bec5290e8a) (w 0x33f4361c6c31a22 0x121c246847f0f6a 0x224445f87f90a52 0x34466e683d699fb))) (q (q (w 0x16943f587991126 0x22445af8ba719fa 0x2c5c54f4ba78a52 0x1c5c5d387e10b4a) (w 0x2d8c5a1814f0e2a 0x14a46be89b71632 0x10ac217855e953f 0x2e9e5d185a28abf)) (q (w 0x272610c3e91841 0x38ca04ec42d0aa2 0x12345ea4cfd8452 0x36060b78b869afb) (w 0x1cf20a0c0030281 0x14d43b34d838daa 0x369e24881f49b43 0x2a626d4c7a91b19)))))) (q (q (q (q (q (w 0x18142ea4dab82ee 0x25442cd46058c56 0x1dfc5ac459b8a52 0x2d661808d5c92a3) (w 0x3bc27485110d59 0x3d435640ef81d6 0x133c268850d143e 0x3be2e684ad01de)) (q (w 0x3d6366863f1bb5 0x3ba1dfc3bf0b49 0x313c20840ef800a 0x5dc2774511976a) (w 0x1a402f870e943f 0x19fc454840e976b 0x29d653a86fc989f 0x622446c89b1119))) (q (q (w 0x4e03180cd0026 0x18e355835509dd 0x2d5a066c57d16fd 0x22621aac6650b1a) (w 0xe420248998c32 0x34ba5abc4170842 0x5c41ae4b7f8432 0x4d456c4d2f864a)) (q (w 0x12b402584ea95b3 0x37062b388d89abb 0x39da0a0c0070281 0x1ae45bd45458a8a) (w 0x37761f78b6a96f7 0x23626f0c31908ad 0xeec6b6445f88be 0x2dd41eb83d91adb)))) (q (q (q (w 0x2e4e37f8b929bc7 0x37ca6f2c47f1765 0x236c6a44de98dfe 0x37b65da87b491b7) (w 0x25be3f088bf12dd 0x2726fbcd1b099d 0x2761128005025a 0x36d4091825912a9)) (q (w 0x186c6dc4db586ca 0x113c1f94db98b9a 0x195c6a540298052 0x352e17f8c530512) (w 0x2b926e9cdd308ad 0x398a572c40f08e2 0x1c3a6fcc14b029e 0x1c8a6fec14b029e))) (q (q (w 0x1452700c3bb0772 0xba41b04e0391fa 0x381e13d8a7f05d3 0x17341b083731c05) (w 0x12c435182a5063a 0xcfa701c0f7096a 0xd3618e8373069a 0x21fc19b8c890bcd)) (q (w 0x1a8c00285cd0a2a 0x3de07b84b50962 0x3c407b834d1c05 0x3dc4c586ac81ef) (w 0xa9415385cd063a 0x21546d0887081ef 0x32e21a6c863108a 0x179416383430256))))) (q (q (q (q (w 0x173413d82a904b2 0x1ab228ac0f7063a 0x3c4644c3610dde 0x14542fd831d01d6) (w 0xb1c1a140f18b9a 0xaa228ac2590bca 0x3dc078851519b6 0x2be2078c31d0b9a)) (q (w 0x217442088651052 0x2afa07bc8531072 0x10bc1a182a90972 0x17942078cb90c82) (w 0xaa241cc00304ba 0x14541a186530742 0x179c2f28cb907da 0x9f4004825d1072))) (q (q (w 0x17342fd85f914fe 0x384241cc0f1063a 0x19b447e80fb128a 0x173465a87b10d66) (w 0x1792420c839063a 0x10b432989431966 0x17344c586ad0972 0x197c42080f1063a)) (q (w 0x32e428a48419072 0x214e18e85cd04b2 0x334c2fe48419082 0x210413d866f1c0e) (w 0x20e641c831d0b9a 0x9f4420c25d0011 0x21963c1800890bb 0x219242ec27d10ba)))) (q (q (q (w 0x17ea432c00904ba 0x20e407885cd10ba 0x145426485e690bb 0x1bbc47e86ad04b2) (w 0x9f42fe805506c2 0x3c418e85cd10ca 0x2192264c85d1072 0x36fa28ac5cd01e2)) (q (w 0x198432946ef881a 0xd0c2f284310742 0x240168b7307da 0x21042f348398b9a) (w 0x214c154892d1072 0xc742fe85f904f6 0x1324377851501e2 0x1b4432945f98b9a))) (q (q (w 0xaa4356827b02c2 0xd0c218892d0966 0x179c2f28cb907da 0xc74429800904ba) (w 0x1734377851501e2 0x3c626485f9080e 0x1ec20b0c64d11f9 0x186443844c9896a)) (q (w 0x12cc4b6451581e2 0x10c41f68cd08bf3 0x1324004465384ba 0xc742e685f90ca6) (w 0x34b2264c407081a 0xa2c11a8cb116ee 0x1ebc3cc874d0ee6 0xe0c1808491083e))))))) (q (q (q (q (q (q (w 0xc0618e883b10aa 0x20c2368c1390061 0xfe430d86030602 0x964729430181e2) (w 0x5c4093836111fa 0x26c44354839863a 0x72c643883b10aa 0x210621683b71bfe)) (q (w 0x227c06980d705d9 0xe7c22888411716 0xd0c2f483a5137e 0x9741f681390da2) (w 0xc0404c88390012 0xfe430d831d0b9a 0x103407885f30be2 0xd3443a40d3885a))) (q (q (w 0xfb42f4862901af 0xd840b8800904ba 0x186430d831d0b9a 0x34c20680f10be6) (w 0x584180c5150992 0x9741f685e8869b 0x20e61cb8d7a8da3 0x21d441d8855108a)) (q (w 0x3fc19c82cb05de 0xd3c63e81c7182e 0xa469788fd063a 0xdf447e82590bd2) (w 0x1b4400484b50d5a 0x186c18e85cd069a 0x10b420680f10be6 0xc0428a84c901a6)))) (q (q (q (w 0xc0662685e881a7 0x388c1a6c2ff1af5 0x2c121bec83b10aa 0x1b4603884c9940e) (w 0x34c21884b312c1 0x34e203831d0b9a 0xd94420cd2f0011 0x17cc20680d30ea2)) (q (w 0x39d46ef40d381e2 0x214e18e875106ca 0x282a42ec31d15fd 0x97409c8aed005a) (w 0x1ab442e80eb0012 0xd74207842f1772 0xc742e6835914f2 0x217606980f10be6))) (q (q (w 0x18a4433800f01ad 0x97409c802d0bd2 0x9411080da805b 0x17a404587070052) (w 0x26fc62682ed0df6 0xd0c1c2837d0752 0x240bd825d005a 0x11a423a842b09ca)) (q (w 0xc02016c055081e 0x213206bc3370752 0x219c41d88550d62 0x35c6ab417b8c36) (w 0xfcc0bd82350686 0xb4002816d01d6 0x10ac2178bb90d5a 0x17341a78055081e))))) (q (q (q (q (w 0x214c2f8861b063a 0x34c07886190be6 0x2132016c86310ba 0xb441d801d18fa) (w 0x17cc42980d310ba 0x2132180c31d01e2 0x5ea00ec83b003a 0xc0411a82591bfe)) (q (w 0x214c18e802d06c2 0x21c406980f10be6 0x387a016c0f10c32 0x9646ff836100aa) (w 0x23f2069c31d04ba 0x214c00e43018546 0xc7407885f306b2 0x84411084fc8753))) (q (q (w 0x35c6e781c909aa 0x5b400483ef166a 0x11d4176808b0752 0x154207842b085e) (w 0xd8419c833709ca 0x1734153830106b2 0xb42f8861b063a 0x3c430c85f310a6)) (q (w 0x240b683a881af 0x154207842b166a 0xd641b08339066e 0x25142f9802d063a) (w 0x1072108c0f101ae 0x215403883d118a2 0xbfc42a43019076 0xb1c2f483db0602)))) (q (q (q (w 0xedc1b982a904b2 0x17341c280d70422 0x214c1fc861b0c06 0x35e28a80f10be6) (w 0x214c11a80d302f5 0x622108c0f10be6 0x4fc71083018ba6 0x26b41a1801d01fe)) (q (w 0x20ec42a80710422 0xb430d831d01ae 0x145407885f310a6 0x1434228843081af) (w 0x71a108cddd177e 0x134c2f4855701a6 0x353c28b83e902c2 0x5c438c8acd06c2))) (q (q (w 0x2d1c35682110012 0x35c2068407095a 0xc742e685f3005a 0x16440e3402d81e2) (w 0x12b41f484d30aae 0x163421840d38a2e 0x2b34277851701a6 0x1ab401681710e32)) (q (w 0x34e2e6831d095a 0xd0c36784511899 0x35e6ee825d177e 0x9f427786ed0c01) (w 0x4fc06b416182f2 0x2409580d281af 0x12b4356816101ae 0x3c430c831d0b9a)))))) (q (q (q (q (q (w 0xe9c1a140d3805a 0x9ec17440d784b2 0xb418e82a90ed2 0x296c494893082c3) (w 0x20ec42a8875108a 0x84607188711056 0xba638385b70b72 0x356c2dd85bf0421)) (q (w 0x1bec133870705d2 0xf2463e866b0b26 0x21c2f481c70d9a 0xb1c1d282bb058a) (w 0x276406b834306ca 0x2b3428b816104b2 0x186c30c831d0e32 0x4ac003800501e2))) (q (q (w 0x2922108c5cd1452 0x2134174cb0513fa 0x20ec433885510e2 0x34c108815d02da) (w 0xcde07886190c36 0xd0c1b9c23502f5 0xc7419b83850753 0x8440ae816d01a6)) (q (w 0x1da20b6c12b01e2 0x1b72108c02d14da 0xe141b143378aaa 0x21340a882350686) (w 0x219c41d885502f6 0x3c430d8619063a 0x1d1c14e417b81a6 0x21144988793128e)))) (q (q (q (w 0x17442658343073e 0xbfc18e83270bda 0x1864438861b10aa 0xcec471429d81e2) (w 0x219c41d829d10ea 0x5b4069802d0b9a 0x96464e40d38422 0x2e940b3817a853b)) (q (w 0xc7413e88fd06c2 0x5ee2e683e9053a 0x243a880d31565 0xa740b6831d02f6) (w 0x712069c5cd07d2 0x23f41ac8ba50672 0x341c13e831d0d76 0x4fc09e800904fa))) (q (q (w 0x10b40b6802d01a6 0x34e2e683e9053a 0x180433588fb0861 0xc74069802d04fa) (w 0x59c556417b8b9a 0x192c1d08210838b 0x9745df8b350686 0x34c0bd8009027e)) (q (w 0x34e0b6831d0b9a 0x13bc6da857d09fd 0x5b60b884b51236 0x1d441b281c50011) (w 0xe940b0417b863a 0xb40b641c5873e 0x2764413416d81a6 0x17fc1e94211863a))))) (q (q (q (q (w 0xf4214ecbb507b2 0x195c1db867d1a12 0x2219dc60106c2 0x5ea1b1c1270272) (w 0x5ee3a887dd1b6a 0x3f412c86a3152d 0xc740e281b30686 0x218c5a6837c87a3)) (q (w 0xf441d4445190e2 0xc740b68451038a 0x186c0bd887501a6 0x1ad20b6c0f10c32) (w 0x97412c800904fa 0x7141be43a9863a 0x5b41d48343070a 0x21c40698863063a))) (q (q (w 0x3c430d817b0c32 0xdf433689be82db 0xd0c1a883850c02 0xb418e85cd12aa) (w 0x34c431861910e2 0x5b4078861b02f6 0x71411a8800838b 0xbfc301816d0292)) (q (w 0x20ec038861910e2 0x3c430d885502f6 0x18a401485e882db 0x11c026867d01b6) (w 0x21ac1b18657044e 0x123411a88450c02 0x24c4418826708fa 0x2aac52c8d4b16fa)))) (q (q (q (w 0x1dbc3d588090f2e 0x5240c287490e96 0x1c443882ff0b9a 0xcea026c0ff10aa) (w 0x20243cb8a5904ce 0x1d243a588bf0ede 0x21c417f831d0e8a 0x3fc026818901fe)) (q (w 0x5ec41d807102da 0x1734431885510ea 0x3c430d86190c06 0xc02026c0d3005a) (w 0x215418e80ff00e2 0x20ec30c88710c36 0xea20b6c0f102f6 0x1adc1a186ad096a))) (q (q (w 0x5b406b81610742 0x3c433831d0b9a 0x58602680d310c6 0x19ac3b788b30c01) (w 0x2432981870e92 0x5840a4817102f2 0x20ec43380710bf2 0x21c40bd800f05fe)) (q (w 0xc742e6886310aa 0x3c430d86190c06 0xb602680d3005a 0x13636c85b50db9) (w 0x1b642258aa31b9d 0x1acc37986e91be6 0x2a8c19b40d38c92 0x180420684b911c6)))))))) (q (q (q (q (q (q (q (w 0xd8447e8db901a6 0x9f401685cd0f62 0x13e2078c6490d66 0x3112026c04d066e) (w 0x238c2f484f90896 0x23f46dc804d1546 0x1acc01685cd078e 0x392427c41618c92)) (q (w 0x17342f288e30be2 0x1acc026416d8c92 0x2a8c15f8a7282f7 0x10340b0816d02f6) (w 0x586324802d0b9a 0x1b6402686e709dd 0x1b9c107404d8d66 0x112c68e86d7018a))) (q (q (w 0xaec47185e90392 0x1640268aa30756 0xd7c1b581990336 0x1804683866d01a6) (w 0x1aac19181611922 0x9f401685cd01e2 0x13621886490d66 0x5e427d8c7309f9)) (q (w 0x10c4324804d02ce 0x34e1b985e8809b 0x5e40b984fb0d9a 0x9f42e685fd02ce) (w 0x31f41e48a7082c3 0x16ec0448059018a 0x3162a48457093a 0x13bc379836b06bd)))) (q (q (q (w 0x19b406284fd095a 0x17a463d827d0c02 0x316648802d0b9a 0x5b642d88af10e9) (w 0x6641af8173876e 0xbfc6be417b84fa 0x146c42a887110d6 0x180432b85fd0c06)) (q (w 0x21120e2c4f704fa 0x1be41db885b179a 0x325a180c7070d4a 0x219c435884d0faa) (w 0xedc42d8875108a 0x3540f5830106c2 0x371c02c81cb082a 0x71422b831900ea))) (q (q (w 0xa9406284f309ee 0x8d45518c7b04be 0x10c401686cd0bd2 0x58413e85cd1922) (w 0x322a03ac009009a 0x314c00c81150212 0x2244404832f065a 0xe443c8879511d6)) (q (w 0xcc17f839107b2 0x215430086570c06 0x21c42e685fd1922 0xb413e885b10ea) (w 0x24026807510c6 0xd640b3836a80eb 0xaa447e832306c2 0x180433680750c9a))))) (q (q (q (q (w 0x9f401685cd1922 0x178a03ac0090862 0x136c15440c58d9a 0x310466d824f01ab) (w 0x16f422b41618c36 0x5045c7809f03d6 0x23f426981cb0c9a 0xd7c48488bb0646)) (q (w 0x15240b0836b14f2 0xb42e684fb0d9a 0x9f4218840d00aa 0x20a40a88da6838b) (w 0x218441b8849105e 0xbcc416430190a2 0x20cc4798859106a 0x185c42742f38602))) (q (q (w 0x71403a430190b2 0x1d420684fd0012 0x5cc37d41c58012 0x5ec1058707082a) (w 0x37820bdc4f70392 0x17c40bd85571462 0xae4152864d0bc6 0x173411a8c7b04be)) (q (w 0x10340268431005a 0x1d402880550096 0x71427b86cd0012 0x23f46808d9082f7) (w 0x17a42f3864d0be2 0x173436684f702f6 0x154026843104fa 0x5ee0e2800900ea)))) (q (q (q (w 0x19342f2823502d9 0xb41af83b711fa 0x5b62e6827d00aa 0x21120fec1fd10a9) (w 0x216c105c8751232 0x2a8c0f7833b90c6 0x178c2f2880f0896 0x173419182a90c9a)) (q (w 0x27c44f4373805a 0x21d448c88451c96 0x31f447e886310b6 0x6640ca837306c2) (w 0x9f40168cdb02da 0x13e402a804d0862 0x1d40e2840d02f6 0xebc418416d8012))) (q (q (w 0x105c20f83db00de 0x8ec07f81091916 0x2244499832d065e 0xe443c8879311d6) (w 0x16b437b437390ea 0xdca1becd010dfa 0x246464d8845044a 0x2154438887505fe)) (q (w 0x7f442d817d10c6 0xdf41db802d09f2 0x5ec27c816d0be2 0x134218827d0066) (w 0x71402a840d07f2 0x1f9a026c00900ea 0x5b630d8369049e 0x1d402a81c5009a)))))) (q (q (q (q (q (w 0x161467d404d8012 0x82c43140758792 0x51a0bdc85b044a 0x112c0bd819f03d6) (w 0x15402585cd0bc6 0xb463d8aa30012 0x14403a8e370396 0x2402a816d1546)) (q (w 0x5cc37c417b805a 0xbfc67441738d4a 0xedc42a887110d6 0x15420a817306c2) (w 0x5ce38381fd0012 0x2154435876d1061 0x33ec2b18b8301ba 0x14402581730792))) (q (q (w 0x7f413e85fb0cae 0xb463d8235081a 0xae40bd805502da 0xa9432685cd018a) (w 0x5ce0048431009a 0x1acc5cc844b0db9 0xb42e68aa302e6 0x10c4326805502da)) (q (w 0x10c432685e50012 0x9f466d80d50b9a 0x51a06ac00900aa 0x26422a844f1442) (w 0x16bc2d3819f01b6 0x55c06d41738b62 0x238c10e85e90052 0x5cc38385950c92)))) (q (q (q (w 0xc8c15482ed0116 0xd8437e86f70d56 0x173412f88fd1a02 0x10340268431005a) (w 0x1540b680510096 0x3542f8800904fa 0x218c007886682af 0x5ca0bdc3e902e7)) (q (w 0x5ec2f48aa3066e 0x5b4206802d0b9a 0x340421881570c9a 0x5ee004805504fa) (w 0x21c44188373148d 0x12a41c2886310aa 0x113c42d814701b6 0x72c0cf8dd307d2))) (q (q (w 0x1d42d885af0b4e 0x1bf437b817b0e0e 0xcc01685cd1a02 0x14402583f9009a) (w 0x1540b681fd02fa 0xa9406a85f104fa 0x2421881570c9a 0x77c04582ca80eb)) (q (w 0x6940d181470446 0x5ee00480550096 0x21ac246856b0b35 0x219c42685c10722) (w 0x1bc4431887110ea 0xd1c3d886ad0dca 0x113c25c885b02f6 0x177c1f484430896))))) (q (q (q (q (w 0x5b4206802d0b9a 0xf24326800900aa 0x107c037883082f7 0x154422b847d093a) (w 0x714716886a838b 0x1e5c04f89331186 0x246464d88450f26 0x21d4433884d05fe)) (q (w 0x216c431885510e2 0x2a3c4a741c583fa 0x326c195879101fe 0x21c443a82ff0722) (w 0x17a411a885b10aa 0xb42e680f1038a 0x1540b6840d07f2 0x8ba078c64d0012))) (q (q (w 0x4c42a4844501ba 0xc646e941c5899a 0x51c111822503c2 0x6940d18c7b038a) (w 0x1aac1a385e91552 0xedc1e4817b01e2 0x3540ab864d00ea 0x10c401685cd02da)) (q (w 0x14402a804b009a 0x34c2f140758012 0xd7c45d88fd0c9a 0x154206827d0b9a) (w 0x2182069c02d06d6 0x20dc42b885f040a 0xc0417940d590a2 0x3dc06a883311e6)))) (q (q (q (w 0x3561ed81cb112a 0x352078c02d06d5 0x8d455180dd0b82 0x17946af86f30dd2) (w 0x110c0a285cd0bf6 0x356227844b089a 0xb2c1c2841312f9 0xcea045c85b0116)) (q (w 0x37459486dd112a 0x72c06a85df0116 0xc8c1db83c711fa 0x29e41af88bb0d4a) (w 0x1134225844f01e2 0x10c413e80d30886 0x12c20683f9009a 0x514004805100aa))) (q (q (w 0x502045c075005a 0x1aac54984cd0aae 0x34c1b58dde81a7 0x10c4016808b0d9a) (w 0x13603a8009009a 0xdd203ac6cd02c1 0x17340b08c89089a 0x1d425c8d250c36)) (q (w 0x9f42068055009a 0x3022026c0090862 0x23a203ac27d0816 0x10dc46c408b8646) (w 0xf641e986cb05a2 0x330a06ac89316be 0x3c631e8ddb19da 0x2fe207bc4a11825))))))) (q (q (q (q (q (q (w 0x147c68c4141844e 0x51668b859f0b46 0x14f40a3c5490861 0x58615b8c6882af) (w 0x36aa07cc05501f1 0x15dc15a416d8afe 0x71611189de82f7 0x1a4a0f0c2211199)) (q (w 0x1bfc5c841fd8aa6 0x82e2598d4c840b 0xe8a15ac55b0dbd 0x1bfc49d42b78dfe) (w 0xbce2c9847a8573 0x2232180c60f1335 0x8642a743198b1a 0xcde1fd89fe8657))) (q (q (w 0x16ca035c2fd00d5 0x30545e1433b8206 0xda630a8b38868f 0x23fa008c6770021) (w 0xb740634373822a 0x253a1bac0e301b6 0x22c21bec391097a 0x22c21d0cc3f1a6e)) (q (w 0x1ae44b540a38146 0x23f456e43a38e06 0xebe47e8cc68753 0x17ea1e8c9130ca9) (w 0x102e350898b05b2 0x2ac2209c1b70861 0x1c0c48844158546 0x114628186c6886f)))) (q (q (q (w 0x366222ac57d1be9 0x191c22b447b890e 0x19cc6a444a9813e 0x335225cc2a5054e) (w 0x1712265c00702e2 0x309226dc57d0e02 0x1c145f444f98afa 0x14560948c3c8a1b)) (q (w 0x303228bcbb50ef1 0x2e8c4c0454f92ba 0x162c10b86d28aab 0x166e2bc8d208b2b) (w 0x169e2e284450b91 0x2cea2d6c6151aa1 0x1a9445e45b19b52 0x6dc2a085188b67))) (q (q (w 0x1ae40db8a748a33 0x1ae42c586f88b6f 0x16f611d87168b73 0x174e257853d1159) (w 0xc7409981231bbd 0x57c25a8aba8bbf 0x208c6b745f389ea 0x273c3d089050eea)) (q (w 0x120401e85ef080a 0x19f40c2899f0912 0x1e9c402868514b2 0x18ac17f87450ed6) (w 0x1c41f086151952 0x616038887c807b 0x10160c18b6d0311 0x37322fcc9b71a21))))) (q (q (q (q (w 0xfac26a4653936e 0xc061ed83008cab 0x31fa185c3110615 0x2cf43f54677872e) (w 0x14c452246938b4a 0x1f2c62d46b1872e 0x1f8423d46b58ad6 0x11fc1fd89388d6f)) (q (w 0x1ade5b086b687f7 0x2ed40a9859913ed 0x288a367cd930e2e 0x15ec64a46d9812e) (w 0x14c42d246df880e 0xaa44c589648dd3 0x13bc2fb86fc8de3 0x1c6617887788bef))) (q (q (w 0x2ed40c48b11030d 0x379458c84290f6a 0x27223b4cb1708f6 0xfe435a476d825a) (w 0xb261648aa48d6b 0x2dea3bac0690841 0x11d46bf47cb885e 0x1f562c08a8488eb)) (q (w 0x10c23f3c5811c29 0x349a105c20b0b06 0x1ae437c458389e2 0x20a62b58ba6901f) (w 0x842415c7051219 0xde4154482d86ca 0x20ce04880dc905f 0x2241ac58d1639)))) (q (q (q (w 0x152432a48379656 0x213e0b48b2a9093 0x31da40ec81d10b5 0x28e2428c31d06ca) (w 0x4a400448538a52 0x15e428c41298276 0x15e62be83a88a33 0x215e024804706bd)) (q (w 0x216613c80b305d9 0x1a1a42ec5670851 0x1a1e44085e5058e 0x128a340c68107b1) (w 0x162c369485f88da 0x21961f684308da7 0x32b243ec577101d 0x150c00448818c22))) (q (q (w 0x365c36745439026 0xc62367c1110206 0x172a18cc66b080e 0x6c43d7449d893a) (w 0x622409c06f124e 0x184c2d8488d93d6 0x184e48b8a4e8b63 0x273c48288230d89)) (q (w 0x184e1c88612912b 0x22523bfc3950efd 0x200c2d648958c56 0x22b61e38a369007) (w 0xf6417c82f10289 0x1012457c56b16ea 0x11fc3da84290d9e 0x167c2d18d170a3e)))))) (q (q (q (q (q (w 0x1746c58a131a8a 0x1b3e5378836880b 0x1d143d387e10809 0xcec30a80710fb6) (w 0x286c0bf433b847a 0x1016461898082ff 0x20a208fc11f10b5 0x1ec004482982a2)) (q (w 0x69c5eb815d106f 0x29440f241a78342 0x22ce1c88a1c83cb 0x23e2466ca3317e5) (w 0x1e12471c19f0eda 0xe5c36847858c56 0x2336466873c8da3 0x19562188a330ca9))) (q (q (w 0x1d2c4488797055d 0x3602157c3950e8a 0x5a400448f38b22 0x23ee3358c0082d3) (w 0x2e1a47fc169170d 0x33fa47fc8ff02be 0x1a44071490d895e 0x233660d88cc9223)) (q (w 0x1272087c10f1071 0x116c20b449d844e 0x116e40287a70902 0x32a42ed838514f5) (w 0x18441f087ed158e 0x20e63cc8d9a8bb7 0x1a450989d319c9 0xe1c4be49138222)))) (q (q (q (w 0x1d2c0868188922f 0x1ffa1dec3bd0f12 0x40c5da47ff8722 0x2ed40c34927830e) (w 0x1e7639b879c9253 0x12742e28ccf1c1d 0x1a1421a8d72925b 0x8942b0467d8cfa)) (q (w 0x10bc21585c10b92 0x14562a685148ac3 0x2f7a24ec5510939 0x2ec249cc21902c6) (w 0x1b34266493b8616 0x119e1fe84669287 0x216a4b0cd4710b5 0x164c6e8496b95da))) (q (q (w 0x266e2c988a492db 0x337a4cfc6a309a1 0x25c50c80d90096 0x114406a49b188ea) (w 0x237e46f885a81ab 0x20aa09ec13d10b5 0xb6c37b482b8936 0x19146d742db8cce)) (q (w 0x284a322c6b30dee 0x15a45a749c9976a 0x4be097885a93a7 0x84a4efc8bf1979) (w 0x14420ebc21503ae 0x216a288c42f0b0e 0x147c4c243218642 0x13dc09a884893d7))))) (q (q (q (q (w 0x27fe1e485b89093 0x3062503c10d0559 0x752505c535072e 0x286e29a8c190eae) (w 0x216a1d2c3a510b5 0x92c42d425784ae 0xcf619e885a8497 0x216a1a0c34110b5)) (q (w 0xcfc42d487f90fe 0x4de09b885a867f 0x216a1a1c34310b5 0x4e442d4345868a) (w 0x49e093885a8273 0x216a091c12310b5 0x4cc42d412b8256 0xce619c885a8267))) (q (q (w 0x216a09fc13f10b5 0xd9442d425184a2 0xc7618e885a86cb 0x216a1d6c3270759) (w 0xe7c42d431f863e 0x94e129885a873f 0x216a12cc25910b5 0xc9c1b5425d84ba)) (q (w 0x97e193825e86d7 0x992131c32704c5 0xc9c1d84265864e 0xe9e1d3885a8763) (w 0x216a4d6c9ad10b5 0x2b7c42d49bf937e 0x27664ec885a9443 0x216a4a2c94510b5)))) (q (q (q (w 0x2b2442d4a23959e 0x28de55b885a9463 0x216a522cb0b10b5 0x2e2442d4a519742) (w 0x26d64da885a94b7 0x216a536cc3910b5 0xc9c6504a7197d6 0x25564aa885a94e7)) (q (w 0x216a53acb4710b5 0x1d4442d4a7b9a72 0x29fe1938d408ea3 0x216a542cab910b5) (w 0x370c42d4a8f9b6e 0x2a8e581885a952f 0x216a552cd4310b5 0x26ec42d478f8f1e))) (q (q (w 0xade15b885a9377 0x216a011c3270045 0x20fc42d4aab977e 0x136619384d8907f) (w 0x216a36ac3270da9 0xc9c45847618ec2 0x2ab61938d829163 0x216a069c32701a5)) (q (w 0xc9c05142118422 0x35e06b885a8147 0x216a1b1c36310b5 0xb442d4ab1986e) (w 0xe8619383a0805b 0x216a2e9c5d310b5 0x177c42d4ab398ca 0x2146428885a8bbf))))))))) (q (q (q (q (q (q (q (q (w 0x216a416c82d10b5 0xc9c32245db8bb6 0x191627a8510864f 0x216e1448a89083d) (w 0x1f2a106c12d0419 0x219a289c1cb0a26 0x195c6a447cb99e2 0x2ade7348b489513)) (q (w 0x282a55cc303131d 0xe7c1a14a0b8f32 0x6a4384431f863e 0x143c0e3439f8eba) (w 0x13c42568942838f 0x134461f8b808a1f 0x309400444d18062 0x12b43b28ad301d6))) (q (q (w 0x3ae2788cf70afa 0x10c21c4c3890efd 0x502285c50b088a 0x21fa2a0c5770a82) (w 0x23ac4bd477f86ca 0x250e5f986d490ff 0x1bd24bdc21b1a19 0x31c255fc6b90b0e)) (q (w 0xfd6286876507ea 0x20b2286c00f10e9 0x7940f74ac982d6 0x2a1c18b85ca83cb) (w 0x2ebc58b826c959b 0x1e443d387e107ae 0x13bc0b28bb684db 0x10fc31b43818702)))) (q (q (q (w 0x18de1c886c7141e 0x1cf2507cae7108d 0x128c1ba473d8962 0x24444f842f085a) (w 0x14001812d1272 0x389434c43758446 0xdf45a046999406 0x1b1a1bec5290e22)) (q (w 0xe7438d48219042 0x2b3e25784309273 0x219a2aec0550ab9 0x23f437b4ad38d5e) (w 0x2b7658786848def 0x2b7e35986eb1be1 0x1c5a576c7031805 0x95c1a14af98072))) (q (q (w 0x9641a14257874a 0x2c0e628841e95ff 0x35e2585c11519f1 0xdf460e4b118722) (w 0xeac2c8832a963b 0x120433d4b2990f2 0x2cd627a8bc49657 0x2d72334c1150cd1)) (q (w 0xb843004b39876e 0xf74243841685c3 0x2cf648c850c87bb 0x2d0625a817109dd) (w 0x13025a3c3b716b5 0xe4406a4b4d9976 0x26ac1a140d588ba 0x11845dd80729357))))) (q (q (q (q (w 0x32ec38687b50e4e 0x2c5465481150212 0xe431688bf0c22 0xe6308848d082e) (w 0x1712039c11b19c9 0x89427a857d0e06 0x184629589d088c3 0x10c2316c8c702e5)) (q (w 0x1f7441647278aea 0xae42881370056 0x1acc5ee8a7f0db5 0x10bc21684a68db7) (w 0x5e413c83c4905b 0xf16552885484f3 0x5160a28de51b81 0x108420b800d15f1))) (q (q (w 0x17bc4d98748801b 0x1c44ee8a570312 0x1a22210c2ff0c1a 0x12446d845ef8c52) (w 0x184020841c8d13 0x107610e88a48083 0x215214dc29b10a9 0xc841a0425384a6)) (q (w 0x5ac53d48a58246 0x57e0af8168918f 0x2c920b4c9a70a19 0xcfa0adc00902b6) (w 0x1e442a433f8d4a 0x205e40b86d680f3 0x21524d3c6410d35 0xd945184297852e)))) (q (q (q (w 0x2c456d49b382d6 0x2776305886e93a3 0xe9404b80f303c9 0x59c00440f3854a) (w 0x239635988e483cb 0x30ea36ecae10db9 0x11444f54a7b8e06 0x3fc12184d288a3)) (q (w 0x2be60b28d34954b 0x8a1b9c3e106e5 0x11ac285402382fa 0x142e111876c88d7) (w 0x19523b6c7030fcd 0x10ac07a46558276 0x83603d820c81eb 0xb3a3f3cb0d0a19))) (q (q (w 0x12d426542cf8c2a 0x177e1b285de8997 0x20fa2bcc7030af1 0x8642a1483f8722) (w 0xfee2b483fa8a87 0x16da2b4c2271259 0x88c471458b8b16 0x1a6637f86988b6f)) (q (w 0x2342008c62f0021 0x1bfc19348d18c2e 0x13161ce84c4864f 0xcfa409c2fd1025) (w 0xcfe35289d9105e 0x2152186c30d10a9 0x93442a430f861e 0x92e1258854849b)))))) (q (q (q (q (q (w 0x215230fc61f10a9 0x187442a461b8c36 0xc4e18988548c3b 0x2152184c30910a9) (w 0x20442a4307860e 0x1fe03f88548103 0x215203ec07d10a9 0x94442a407780ee)) (q (w 0xd9e1b3885484a3 0x2152417ce0d10a9 0x9bc42a428d851a 0x9c6138885484df) (w 0x215213bc27710a9 0x93c42a427584ea 0x95612a8854849f 0x2152147c28f10a9))) (q (q (w 0xa4c42a427384e6 0xa4614888548527 0x215214cc29910a9 0xa0413f4295852a) (w 0x986140826084ff 0x98a12fc28104bd 0xa0404442638502 0xc5614083148113)) (q (w 0x212312c2810c49 0xa0404340858502 0xa06140836a810f 0x1ed41b5c51f1601) (w 0x238e2c881d290ab 0x2ed2496c2530bcd 0x9d42fe4b018296 0x253c4a483348bfb)))) (q (q (q (w 0x31544a4887e964b 0x2c9411a85e90c52 0x1846c349499122 0xc741b28760964b) (w 0xd9c03f88408ec3 0x2d3e1b38d529083 0x31f41e482f31b39 0x4e412b4b5b82ee)) (q (w 0x19b45ae42578d4a 0x388c5414b618796 0xc241544a83908a 0xbfc4684309861e) (w 0x18416b8dbc91a3 0x23444b48c5f1ae6 0x20143b5823d05fe 0x37ea16bc38d070e))) (q (q (w 0x18541f0826d1bca 0x9b654a884d0fc2 0x185450a8b2512cd 0xb5c136887092d3) (w 0x3fc1f0851b0a3a 0x2bec4188119108a 0xe4443a8615047a 0x1dac4b4826910de)) (q (w 0x46c0848387071a 0x14241364a958f1a 0xb5c3da887108b2 0x46442280ff07c2) (w 0x185411e8afb1062 0x9a4437839110ea 0xe1c1c6876b12d2 0x9b63c6811b0212))))) (q (q (q (q (w 0x123454086390f79 0x109c25f8b570f8a 0x18541f08a9504da 0x25a413483910f4e) (w 0x4241c3838d0ed6 0x1e9465d87f90236 0x2d5a136c78d1926 0x1e941368423090e)) (q (w 0x1e9c30a83e11926 0xe343b5896904d2 0x1e3408d8109070e 0xf841c389690082) (w 0x1e3408d81090c2a 0x368a020c7a70ed6 0x8f419687871502 0x218c020cda50082))) (q (q (w 0x13d4435817d1a36 0x189c218426d90ce 0x116425fc3f905af 0x32ec49987b5082e) (w 0x23446c68061100e 0x18a431e8871091a 0x25c04c825f0dba 0x7140f7815f0052)) (q (w 0x2c5440988310446 0x146c7398845117e 0x105e07f88630a4e 0x21c443c848d1b65) (w 0x11d41c0463990d6 0x84c10786a10d46 0x5942c886d31cbe 0xf845294381842e)))) (q (q (q (w 0x15ec39346dd8a6a 0x168c169845e8e4f 0xb4e1008b171402 0x37ea22fc6ff12e5) (w 0x1d642d182d3090a 0x1d343f58b170e86 0x4ec26942d38306 0x218c1f5c4ad07d6)) (q (w 0x17aa3c3c42b0a12 0x34f23d2c63f07d2 0x1ffc43a47bd895a 0x18a4324823504a6) (w 0x21c42f185e70c2e 0x180c21680f50b9a 0x281441847f987d2 0x1d2c0528cf9109a))) (q (q (w 0x20ec1c883350f12 0x344c5de887501fe 0x8d412980c50d42 0x183c43887a50c7e) (w 0x219c3fc886f13ba 0x1ef4216842b0c06 0x29627b854907d2 0xcd6418838314c1)) (q (w 0x1f2a3d2c0b104fd 0x1f2e2a483e90f7a 0x1c923fcc6290d11 0x1ffe2b1858518ea) (w 0x20c419a8c511a59 0x25ce32c8b2a91a3 0x20c2500c27306b1 0x12c02880dd1572))))))) (q (q (q (q (q (q (w 0x173421585fd081e 0x1bc2529c61b10e2 0x154633828f1212 0x9d42fe8a53081e) (w 0x192461f864d10ea 0x111c49685e70c52 0x1734215861b018a 0x10b407a85490f7a)) (q (w 0x2962147c3e90f96 0x23ac4a389491aea 0x13243c887930292 0x8c43a8391160a) (w 0x20ec03885cd0502 0x294147802d05fe 0x15241f487bd10ce 0x1f2c07a887109ee))) (q (q (w 0x11406f4023885a 0x9c12f40a581c6 0x18fc2f484570582 0x7940d240df8936) (w 0x48400441e59aaa 0x2f8460a8c30851f 0xe346ca45e7895a 0x6845e5828e8bfb)) (q (w 0x15ca147c16b034a 0x15ce324895b049e 0x2d6a3dec6f30c01 0xfa426a47cb8b22) (w 0x1a9c2f244d58aae 0x472496c4cf0742 0x5ac2f3411d820e 0x252603f8d9e8bcf)))) (q (q (q (w 0x2f824adc49f01b9 0x9543c14a5397a6 0x29323c1c61b0b9a 0x10740424a4d87de) (w 0xc8c184408595b2 0x29861b38b4f0532 0x31b254acd5903c9 0x285c6d1447188e2)) (q (w 0x9441a24ab9847a 0x22e462941338266 0x294e2568a529173 0x210256cc0471ab9) (w 0x22c14c4b1584ea 0xaa2045c35f06ba 0x23f4191835f04de 0xc3c14d4b25904e))) (q (q (w 0x6d457180089657 0x6d610782130366 0xa624aac25312a9 0x10a214cc2750c3a) (w 0x18c43178dcb0b7a 0x18be30d8a688b7b 0x20fc5824ae384ea 0x2eb25a7c365063a)) (q (w 0xc3404b8b5b80ee 0x864515832b0012 0x22e045829696db 0x2dce1ac8e250525) (w 0x1fbc31a82410bad 0x1eca120c39b0c6a 0x111416d439b88d2 0x190c47286d7128a))))) (q (q (q (q (w 0x151c6f942db8d66 0x93414a44698b0e 0x74c27f84ec8baf 0x104431346358822) (w 0x155c5b546d782d6 0x92c14947b38d9a 0x246c2388d328fdf 0x65c420800908e3)) (q (w 0x33620cbc07900fe 0xc242f18c2b12be 0x235c5e083790d42 0x22721bcc61f0c7a) (w 0x177c56445e38af6 0x210618b8df28bbf 0xc2244eccdd0751 0x235e34b869b0c46))) (q (q (w 0x187c320830f0d3d 0x158624a856091cb 0x246e2be84f918b9 0x1a9c05080df11c9) (w 0x18fc2668457026e 0x212467e86cd1842 0x13dc51a82250936 0xc6627883188143)) (q (w 0x102a31fc6191015 0x102e32f8b67130e 0x2b82041c0210105 0x96e326825b07da) (w 0x139c37d84731235 0xfb62be84ad09e2 0x202e47d887d0861 0x199434e89a70c45)))) (q (q (q (w 0x226c6854623892a 0x14f42bb85c69093 0x126c323869a8a7b 0x15241f480de90fb) (w 0x28d421840df8d42 0x1e9605b87a49137 0x13c454385831135 0x1fce32087f28b07)) (q (w 0x226e325824f0bc9 0x257e03c807f0011 0x8424d3c24b1359 0xa42543c15d0246) (w 0x397a564c27300ee 0x1f025b3c5910792 0x18d25bbcdf90e2a 0x13b435584730aba))) (q (q (w 0x16441e484e91422 0x9cc0bc8ab289db 0xe9c4d34b7b905e 0x5dc60843a7905e) (w 0x10a24d3c5910792 0x12f400649e193c2 0x1964233400d8212 0xbcc369843088cf)) (q (w 0x2e0e23f8ce69703 0x1acc38081551c39 0x2e1e1b38d6082ab 0x161470581630b65) (w 0x154c23685c68b67 0x15f438080cd0cf2 0x26405a8430819b 0x2d671580a501c2)))))) (q (q (q (q (q (w 0x2e2617d80691bf1 0x10c22d9c21f0b65 0x1fd418b4b8f9056 0x169c2184b919be6) (w 0x13d43228561044a 0x10422d3c57d0e06 0x32542b086ab14f2 0x10c22b0c367166a)) (q (w 0x16e63818aed0b72 0x14625ccc0b90861 0x2e4228cc6b90966 0x2eca5c8c57d0e06) (w 0xbd43be4485890a 0x161c2a3889c85eb 0xd5422f8c070862 0xb44150445f8dfe))) (q (q (w 0x16544cd84308a8f 0x92c5954595843a 0x177e2ef8cae913b 0x19f629186c10cf9) (w 0x17941ed86a91355 0x389414845e58bd6 0x2c54045435786ae 0x1bbc13a816b06ce)) (q (w 0x10c2360c61b0b9a 0x31aa15ac3c3056a 0xc2414c40f181e2 0xd640ae83c112be) (w 0x9d444b83670fa6 0x22d214cc65f0c3a 0x2ff4350840b06fe 0xf0e1d187030afa)))) (q (q (q (w 0x10c2377cabd0cf5 0xd5437f82db157e 0x25c18680e285b7 0x1c0442047d38432) (w 0x15404548418afa 0x186c5348cc10096 0x10a202ac2750b9a 0xc1c17648b58902)) (q (w 0x19b413883cb016e 0x23f418487ee84e3 0x20bc13a83590782 0x35223f7c61d063a) (w 0x26ae15183c71386 0xd6c37e8c0f00c5 0x19ea4e1c9ab06be 0x1acc314864b1512))) (q (q (w 0x2a262018dee8cf7 0x290255ec6a51385 0xbcc1098d010f4a 0x2afe1e4817716ce) (w 0x1bf41b082e504fd 0x86c55f4b2b8aba 0x2e86171827e96cf 0x17de45d86ab0bed)) (q (w 0x17da5d1c707134d 0x17de51f81770d4a 0x2e72276c17709d9 0xd0a5cecccd090a) (w 0x2bfa565c1391596 0x101c4244aff874a 0x2a9c3518b2a9093 0x15f45b34bad9576))))) (q (q (q (q (w 0x107c2318c5296cf 0x51220fc0710902 0x14b459f4463910e 0x19e423b8840967f) (w 0x19e60278ba088ef 0x58c1098e0b1a02 0x11ec6f2877a9083 0x8dc480447b962e)) (q (w 0x199c027827e846f 0x1a8c35586fd1a52 0x240423a8af89203 0x2be635587ca9203) (w 0x1dfa480c5911201 0xb5401b477f82d6 0xde11e89670516 0x1c0c3fa81c3171d))) (q (q (w 0x1ae421841c38afa 0x1c0c57686f90517 0x11ec3be42d58afa 0x240410947f58772) (w 0x24062c8816b0446 0x25121c5c38b0d8d 0xb6e54e82db0cce 0x2c40d9883701c5)) (q (w 0x83c04f849f0616 0x16544d182130656 0x165241bc21902c6 0xee40a2459582c6) (w 0x34343118430828b 0xc4438182270a82 0xe8c31f843092cf 0x236231fc65f0e06)))) (q (q (q (w 0x5d42044b1788b2 0x12b4495895d0a86 0xc120bac5590d66 0x1f4004430580da) (w 0x2c84664440980ee 0x73409d877714de 0x179a2a1c4ad0976 0x20ca2f3c4f306ce)) (q (w 0x1024537862917ca 0x19c45a084ef0a9e 0x195c35984ad08e6 0x26416f80dc8ce3) (w 0x132c21886730812 0x2dda16fcc9f0ce2 0x2cb46f446718296 0x79a495cb9306aa))) (q (q (w 0x26403b807d15b6 0x155e1898c570aae 0x14e636805309dd 0xa7a55ecabd06b5) (w 0x1924062429f949e 0x13cc47f40c58862 0xd842068e6a949f 0x2b6e13a8a6f09de)) (q (w 0x104410a80070391 0xd82003c47501f2 0x236c332832318da 0x9bc4c540f99a92) (w 0xf0a07cc0f91a02 0x1f406e48db8c3a 0x23941158aad0126 0x23f41e4873b0612)))))))) (q (q (q (q (q (q (q (w 0xfb42c18cf70782 0x13e466f84750e06 0x246c48a854d09ce 0xfb627884ad11b6) (w 0x287a273c3c90bed 0x17dc13f491b9362 0x22ec35280571356 0xf240bb8a1f147e)) (q (w 0x2cfc2428de28bef 0x224d5c36b05fe 0x9d41af4b21826a 0x2cfe3668b6a965b) (w 0x257a5bbc2751709 0x187413a8a611a5e 0xd9c0b5819c94c3 0x315c5cc80e0971f))) (q (q (w 0x126421840e18432 0x2e661898c5701c2 0x2564218858f16fd 0x359a325c6490c96) (w 0x126405c86d90b1e 0x20ea36cc21902ee 0x193c41a4ba182d6 0xd7c13a88791386)) (q (w 0x128a4e1cb250d66 0x11bc09081cb085a 0x2040f781eb01c6 0xc0c4188223012e) (w 0x23520f5c2a505de 0x128e24687e1100a 0x230c57a80390d09 0x1e5c03989331012)))) (q (q (q (w 0xf8447587930f2a 0x7ac43684a307ae 0x2c941d58bd91076 0x123435985971742) (w 0x1ce1b3883a8073 0x270c1e483b70071 0x1cc5d08b250756 0x2c9c58082d28073)) (q (w 0xbdc4f087790ada 0x7ae24685270a3a 0x1e5c3a388c30ed1 0x17f40f542d38f26) (w 0x45448b82d307ae 0x128e13a88ba83d7 0x5dc27482751905 0x13fc426859109da))) (q (q (w 0xeac4e144ed8d66 0xab43fa43ab964a 0x23ac1dd811505a6 0x31643a687eb0e8a) (w 0x1e2c1568df885a7 0x2c9c3f580690f32 0x7ac16981f90b46 0xe40be811509da)) (q (w 0x146c25d8597091a 0xe6294887510e2 0x24404b8dff0369 0x1e643c582ac836b) (w 0x16c10c8b9883d7 0xab667c81891062 0x21ba01cc45f0071 0x181c4ae86990cc6))))) (q (q (q (q (w 0x21b4218864311da 0x31ac37f835508d2 0xb4e28d80390c06 0x256441e85730861) (w 0x17341bf86b30b22 0xaa435e843088d3 0xdfc44d8cdb0ae6 0x180c28d84ed8b9a)) (q (w 0x21c401c89dd17ea 0x2e4c41a403985a6 0x123c11f42d39bd2 0xb4a11fc8310706) (w 0x15ce01c88630a36 0xeec7008d690561 0x12143f587990f82 0xcd43d48c4a8c87))) (q (q (w 0x195c1fc8b6d1062 0x12b45088177143e 0x10c43c385910d66 0x1e8c321884d1736) (w 0x20ec43887cf0fae 0xcd622c88631866 0x180c5fa846913b9 0x1e8c321884d066a)) (q (w 0x1ddc29d87cf0fae 0x21c40e686bf0a36 0x74a19ac0390ae6 0x150c1fc8ddd14de) (w 0x11a6211851b1992 0x20341e9867b10ed 0x11a43d787ad0f32 0x20d435988710d7e)))) (q (q (q (w 0xd4c37e453b8866 0x1ec41fc865703a6 0x21b42e789d5110a 0x1bba1a9c6b3095a) (w 0x14ec3d683b7101a 0x1acc43886bf08d2 0x11a62198835087e 0x1e5c3f688c316d1)) (q (w 0x2034245453b8f22 0xbdc5ab865d0f5a 0xf5c2fe879f070e 0x108c24687c107a6) (w 0x31c41982308917 0x9415e84130006 0x2dac5a8890b0ca2 0x4ec218895d0a9e))) (q (q (w 0x2b6c335885f0cda 0x14ec24583b70dfa 0x11a443683530bda 0x12b42cb851b09ae) (w 0x10ec21f88350d66 0x21c424683350866 0xe44318c330ae6 0x2fd427689dc8463)) (q (w 0x21c428d82310c06 0x102414a42318ae6 0x99451487b10692 0x193c31085cf164a) (w 0xf5c43b82ef0c92 0xa52132c6b307a6 0x8d402c854f05ba 0x17542ec83f90c52)))))) (q (q (q (q (q (w 0xf3459b42dd937a 0xf6c552832f0662 0x1024004834905ba 0x18842e78a290f62) (w 0x21c424686b310da 0x2cc03b844885bb 0x153c09481df060e 0xb743248b3f10f2)) (q (w 0x29bc13283b70756 0x12b42cb842b0f0e 0xb7a132c8630d66 0xbdc05742dd88da) (w 0xf5c01d81ff0e5e 0xb7437e83b70f82 0x20d42188175109a 0x1d6c3cc86b304ca))) (q (q (w 0x1f843f687eb0f16 0x1f9440487e31266 0x324438848d0b46 0x218c619883b047e) (w 0xbdc32e85ee8077 0xf5c2fe838710ee 0x1fac3cc86b307a6 0x137c36740af8b46)) (q (w 0xd8435483250c02 0x9d456d8a6f0dce 0x10c43358b5c8193 0xf940648787106a) (w 0xec2f680af076e 0x218c24684ad0b2e 0xdfc062403b90e2 0x180c5fa89dd0b9a)))) (q (q (q (w 0x140428185050076 0x218c28d8231084e 0xe62b988710072 0x7ac5d58df90305) (w 0x1fac03487990e9a 0x16442d18b27109a 0x253201dc10d0ac6 0xcbc50e878903f2)) (q (w 0x1234086838f12fa 0x10b43288878815f 0x12e400382a314fe 0x284423983c90ce6) (w 0xc342eb40c58d66 0x17c42fa86f100fa 0x31413a82710192 0x1acc50f83c91422))) (q (q (w 0xe3c0868e671062 0x21c4246803b1be6 0x2bc406e40c5908a 0xc43c842d0592) (w 0x29fc18380070812 0x19cc25c84cb0c6a 0x11cc1e4817708ea 0x322003c6b31422)) (q (w 0x287c1e480070f06 0x37cc057884d018a 0x43473388310076 0x165c26b8d1b09e6) (w 0x12342568845071e 0x179a003c2d310e2 0x1b3442788170dd6 0x318c2748c150012))))) (q (q (q (q (w 0x2fcc359815f024a 0x2be25684cd099e 0x20ec36a803b09d1 0x1c5f984cf015e) (w 0x21c42568845091a 0x22003c86305a6 0xee2568125109e 0x146c422852b000d)) (q (w 0x29e45f640078072 0x346c41d807317a2 0x37da01cc4d710c6 0x135c062c83b0262) (w 0x218c25688450193 0x1bac37988d682bf 0xa341e841758782 0xd6c1b086ed0dc6))) (q (q (w 0x28720ffc3251452 0x3212118c97d1bf2 0x1ed46e68de5118a 0xaac11881030e1e) (w 0x2cc19182a91226 0x1dc13980dd06c2 0x5d40ff80090066 0x173c303823f0626)) (q (w 0x1134221844f10da 0x21d41c88b6b167e 0x161c41a856310de 0x37946f640778b1a) (w 0x52c3a588c30312 0x3fc1978a1d0f12 0x20d427083eb00ee 0x1de42688750722)))) (q (q (q (w 0x37f2059c9270505 0x1ed4059814b1392 0x1e5c3a388c31bca 0x2ce1c88c850f26) (w 0x18d407c84591949 0x1a44148417583a6 0x1be437e834b00c6 0x2c5c21840638d5a)) (q (w 0x138c03186b90482 0x94017860702ea 0xfac5b5886d0b9e 0x12b4001813b1bba) (w 0x1e2c513402590de 0x51434587eb052a 0xaac18786f90dfa 0x15c07c804b1a02))) (q (q (w 0x9453781d302ea 0x2cc1db83bb0772 0xe442cb884d00ee 0x2114431851f0a5a) (w 0x14a4298815f02fa 0x9628d800710ea 0x1f6401984590c69 0x284c5dd81030e82)) (q (w 0x1d343f282ad185a 0xf6c20c87af0f56 0x20c41c1848f16d6 0x11d410981d70432) (w 0xf240bb8a1f07f2 0x135c0f88b9b0b22 0xbe0be84ad0b2e 0x3744368607047d))))))) (q (q (q (q (q (w 0xc2422783e90886 0x2b642ae832301a6 0x29bc5f08a5308ea 0x158c41a858d0caa) (w 0x12e288886f02fa 0xedc0258bf3035d 0xbc42680250166 0x12b4422851f0a5a)) (q (w 0x14a4298815f10c6 0x9628d800710ea 0x17ec44b8b1b02b1 0x2cc1db8275170a) (w 0x31f2017c65f0c3a 0x213413a8177112e 0x9430e865f005e 0x147c296851b02be))) (q (q (w 0x1c43a85310a52 0xbe25680c8804b 0xff44b9879b0021 0xf6417d89e11b9a) (w 0x1f943cc89331012 0x461dc87eb0fc6 0x27842b18d050d01 0x12e24285a30c62)) (q (w 0x4643789dd0021 0x2400c81031c8d 0xc94196832f07d6 0x29bc27086548033) (w 0x20d42c3801906c2 0x2b6c1f584308033 0x4413a8019101e 0xbec4f0877d08b2)))) (q (q (q (w 0x1fac3cc878b07b2 0xedc1dd83b90096 0x123425683910166 0x46431802f10e2) (w 0x1c1c00889a71099 0x14b428f8845004a 0x146c43a85290a62 0x16f2003c0070b2e)) (q (w 0x119401f8d0f0206 0x26bc52c81890d0a 0x24cc4a387471012 0x1e443c9879511d6) (w 0x12342648b051112 0x1c41c8861705fe 0x2e9c5b78df88023 0x1fac23f856d0e9a))) (q (q (w 0xee41dd814511b2 0xbe411b40198166 0x17da012c3910032 0x3d4218404b8b22) (w 0x12c42640579132 0x5f414084ad004a 0x211425684d7018a 0x285c304402590c6)) (q (w 0x163c67a4063847a 0x14b428f802480ef 0x1c28d85290a62 0x3160d887ea804b) (w 0x123403886830b46 0xb4c438861705fe 0x1c28d85630193 0x1e02069c02510ea))))) (q (w 0x1ddc21d843f102a 0x159c2b6861705fe 0x37a406488710b32 0x9443a80070a36) (w 0x7ac0d30976 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25389360799403214108672004),(3,968327252440162344),(6,1012734087889991113291355037717),(7,16979255381),(8,37783101264016465503526937),(9,84634842762101855451463685),(12,2535541388027715251910069381750809),(13,4169401036213244305413),(14,571997517049121406113014857880),(15,515044718533180521813973803150),(17,1031448024290336973),(18,968342645871714357),(20,14228693133),(21,990910679572750388),(22,15504023604),(23,990910129816969240),(27,6004321182859829149759622894452777),(28,8486470645688450744344),(29,69823436044575705507471492),(30,309519165702378841188245643284),(32,3726679199337889046569),(33,124824173590529663033212935),(37,968389380954906665),(38,594281042772655960527213838468),(41,69521425950599287017889927),(42,1040457422366769192),(43,8892371100950639337685),(46,1261055727171215367),(49,31133566403657354145243156),(53,279245718563242001),(57,12415467544),(58,127008761307271),(59,8449613206687674048671),(60,84121834545192),(62,79723788017704),(63,84121834528808),(64,84122371432488),(65,684629066641383558),(66,2475676756396874065897655158110558426860929065),(67,684622468900487209),(68,83572548509737),(69,8560118003802200670248),(78,8301958157964865118341),(80,42540184492876336173100780274191016089),(81,5111711973283449530799767854121013),(82,7674638256168252833927),(87,626470203545119585012949393448),(89,309514329593226964410084614169),(90,557138910629564697202163515527),(94,8523413693229088104591),(95,8301967165713808564359),(98,106691540742475527535894536),(100,5131994388328779738742173058015257),(101,12581188421658495025220),(102,76473413563732299667996829),(105,67405547502787324782485529),(106,114859759342599132108431413),(107,9335083923479846879284),(111,621518745951514892194015518761),(112,596752993067360545410701729928),(116,15827698245454753071123),(117,139103322169557),(118,837758051981418645),(119,69823915677937673894011027),(120,1139543212379906260),(121,428375616455404435738861903924),(122,532378595771695211414313730073),(123,77380144799411771899355281),(125,117661972979867),(128,17531232349994875887984646),(130,1824004580007124998),(135,4612068850786745163801),(137,10330559516385485201430),(142,20771073891374067794048902647787864068),(143,8412152194057900466201),(145,84122639949876),(147,86321663205428),(148,117108525670534),(149,117107988783156),(151,86321931657268),(153,6936804518167793008680),(155,117108257234996),(156,86321663090740),(158,117108525670452),(159,117107988668468),(160,8892344075504718160017),(163,1013431426824708302),(169,51682885181447),(170,139103590686877),(171,123709890928846),(172,130857119236286),(173,549702807322814796991256731780),(176,1207024624592855044),(180,1531277205459083332),(182,123709488275615),(183,118208171532420),(185,16980295892),(189,139103322202328),(191,2213847993370768736264),(194,3579091739244912386068),(199,124807321944214),(203,8486470636347233214504),(211,7969822190145161560209),(216,130870057134768111030018056),(218,67101286662874168734916749),(220,9224371956933029240979),(221,34156213156237184156172336),(225,1139543211977146583),(226,8117414155484079988869),(227,995397782834741403),(233,999917329072046230),(235,67102393467518591308046478),(238,467994533489602041545992814728),(240,8301967182756440096913),(242,7969822190145161461892),(244,544755883902032456780040347796),(245,238047824551956),(246,3837359667078345834504),(250,3837283092686849622024),(254,9335137992517186986129),(257,4178612185840249384178319526789254),(258,139104395690157),(259,563012082338471996),(261,8302007728900404772999),(262,7231862353554964619397),(264,101165137297460),(284,10920940921525658525704),(289,139103053717710),(290,881501563393400291938766487556),(291,10773348923201055662093),(293,95118829191208),(294,95118829854760),(295,125905692565544),(296,90718635196456),(297,125905154768936),(298,125905155432488),(299,1130498624762978356),(300,125905692565556),(301,1130529414310109317),(302,125905155432500),(303,774709854475821097),(304,1026915284114505769),(305,1026911433608568873),(308,31131979875570177766735876),(309,140754468593854),(310,8006576034264042086441),(311,11745419304),(313,11208286248),(314,15503515688),(315,127004801294376),(316,968371788164882567),(319,1035923583015108649),(320,101715026550825),(325,16846012620),(327,65289927187891973445066884),(328,6789194543930004275240),(329,8560118009300832780328),(331,8560118003803140194344),(332,132506654548008),(333,8560118009300698333224),(334,96718234803564014085488649),(335,63144577091460592867045623478582657030),(336,283758665448914974),(343,154489773064237),(344,175929444237357),(346,633901772715913588719293292701),(347,1139543211977121844),(348,139104395845821),(359,10920927384338631565337),(361,1139543211641594069),(362,1085491219684491454),(363,968387183274147990),(365,1139543212245573684),(368,8781690634857772212399),(371,549711874229559411913618800788),(372,4169356006814040449049),(373,108313439338637),(377,7933032301282316247190),(378,14906410395326866513937),(384,12101951378110745485337),(386,277313379838514095941587451913),(389,132503634845841),(390,97318390079528),(391,132503030833192),(393,132503030603816),(394,1080961229026328617),(395,139103322218702),(396,9445773420962701287631),(397,1711436583582441549),(398,1466420),(399,842263300809064500),(400,12013690932),(403,76473450493239896512364597),(405,8191129075284660371601),(411,53332153065494),(412,103916265185332),(413,309515538777350534567582572569),(414,846777896962129972),(415,1130504673217904692),(416,828760198978109492),(417,846774597487591476),(418,846777896022474804),(419,569517707998579912017085382804),(422,508939745993367572),(426,139104395911375),(427,57733181584610906826932264),(433,86321663098932),(434,12416393268),(435,12416393256),(436,15680241424942858838024),(437,1585335794821455903),(441,1878056575655387161),(442,4868332968511709939883488708722821),(444,633901773564567417596147302440),(446,1878069770600489013),(447,1044962122311327951),(448,72544035647530041037004953),(449,9663881225),(452,224858516987950),(453,1711436584052023349),(457,175924880678941),(460,11363433064927097757716),(461,9445818463005751959728),(463,10809931654726976323588),(464,623994324093756107127457480757),(465,132506655138011),(466,103915459944500),(467,139099831173160),(468,140753663410348),(469,5132043907441582634332000678494248),(470,851282595698409525),(471,102816686637222),(472,138551149953077),(474,4612194980716322660377),(478,562979092425809928),(479,3579082725447514112020),(481,1085495069049102551),(482,125906698272808),(494,12101532540046731223110),(499,1842001386330562566),(502,72846082666531906145132584),(506,9335137992516717682876),(509,468427693399597064),(514,235852828254300),(516,80274080735272),(517,77380513806356338425209040),(522,138551150108828),(523,2556391900160535714580212442906113459393768279913993109525),(526,67103020796429785594249361),(527,111233276977622175338274841),(528,4169428084749043441684),(530,279256163923689480),(532,224306412503116),(539,8892344072205377986713),(547,1044961022799651021),(552,1711436584387829820),(554,139103322210519),(557,15348200035464847679556),(559,139104395911325),(560,8892344074404870987929),(561,106390084248986847541559327),(563,124825760303293564682100750),(565,14967087313),(567,7637744768020833730696),(568,1035946675980787859),(570,15436669071),(571,1139534415280136342),(573,1824151369641795615),(585,508960090381336593),(590,9445746394416463192209),(593,1040432679663878184),(596,72845898136035275568423069),(597,1837521980522930254),(603,4612154417530397818888),(607,968387183273754695),(610,4612100396326914007069),(613,1035949974515990675),(616,41875550212571554243530796715492835461),(618,8449581680390233628820),(620,1139537709519003701),(621,9335065932173967810720),(626,14966907031),(627,1040453574143180959),(636,1013428677844287623),(644,139103053660317),(645,7969700589106730508421),(646,8322211925),(647,69219305198682468769243342),(648,126458535805143),(649,77380107928421827247038610),(650,1013428677709635731),(651,2140029502324100710409),(652,1013430327111311517),(667,29017651170518961356374044),(668,12839492374438441771036),(670,9445746396066267922592),(671,22971730602180277816107012),(672,1085491219952541841),(674,66196547657539709675143308),(675,283758665650241566),(679,9335178530960543432861),(682,4169401060402500149270),(683,4888588138900140073680389195046952),(686,109414159106183),(687,1135030266232430748),(688,348491019297538446344884595617619994943528),(692,9445746396616224645265),(700,132506252402860),(705,9445818456958974992544),(709,72544035665544439613612189),(714,7527127353424409206929),(717,77379554476576516424859807),(723,623994626066979141991215112345),(726,10920927384338698674184),(728,34156139355743492426244121),(729,8855473107002287448217),(731,65287787225962336526418065),(732,1085491218946179231),(745,1013430326977044532),(749,126037305659656299185086516),(751,123709487783988),(752,139103322169534),(753,77380144799410672119767247),(754,6896603643066257636832965005320244),(761,123709487784083),(764,792366253086179089482414022681),(767,1783487579073945631),(770,13134644792563942072388),(776,4169401056556021424148),(777,563012082606710804),(781,128108608659496),(782,132506789404712),(783,132506789388328),(785,633898146381262179789945806889),(786,131957033582633),(787,120410953269398),(790,9335137992516650139801),(791,1040457421292879912),(792,37783101318059662709833774),(794,569520126108496101594205700230),(795,114861382656086964934451244),(796,911200342327576590277067735081),(799,1085494519159070926),(802,1035951624051941529),(805,76473302878758756467056785),(809,84627943603267541385076761),(810,8043753310768690602117),(814,4095636594410358423596),(820,841870561897736548819130556441),(824,6490650863637303594602904506384388),(827,563012082607071261),(828,126455045546025),(830,500916415587225365402682993442016649936940),(831,132506655170758),(835,574473397570296917097165570196),(836,1657386792527921169),(841,4169401060405117681705),(856,563003285104361501),(858,7342241041083630084118),(859,563005485268770893),(864,1040457422433624104),(865,114861382656086964934770764),(868,563009332753899549),(872,4612194947727215501334),(873,8080529676185585819798),(875,8486488680436113547398),(876,8892299031258013606033),(877,633901773527678430297562775605),(878,37782916828106975261196317),(879,1040455223410811033),(884,1585335794821365789),(888,124258908225708),(891,140754267521196),(900,213856219611140),(901,154487558414356),(902,216055242866692),(903,218254266122244),(904,68725651185684),(905,137453852942447),(906,222652312633348),(907,224851335888900),(908,1783457341564616745),(909,229252201357332),(910,68726255427613),(911,563000536660877337),(912,11843318661460032880688),(913,213858904293420),(914,3468379737509561810952),(915,123710025162956),(918,140754468700333),(921,3481873),(922,216057927548972),(923,213861052039244),(924,76472675441731484377055377),(925,122060220833945),(926,8412688192238989238404),(927,623989487689483388551901184148),(928,3172975101312455720964),(931,3449113),(933,3514649),(934,3547417),(935,5111763974927156791759565879345288),(936,125904350126132),(937,3394471154679204233236),(938,3514653),(939,3547421),(940,3383583),(943,3252517),(944,117110606078004),(946,1139534415213011077),(947,4612194984565083021341),(950,1085491220020060320),(951,3481897),(953,3547433),(954,12101532530699741110277),(956,217707194990636),(957,222657145061452),(959,118210251923508),(961,1040457422299242536),(962,37783101282031963994497044),(963,9335020887927396802644),(965,3547445),(966,454910295165706260),(967,16980516916),(972,3547457),(974,30226466282644251840389124),(978,8486254462465070981161),(981,3481929),(982,3514697),(984,139103389237426),(985,567042432382932494873013756052),(986,217709342736460),(987,508966136084504593),(988,4422080338314117699579800034803847),(989,1819630175479349289),(990,8523413698178434195622),(992,1819630178901934133),(993,563012082607030357),(995,32644834507276464907788329),(997,968371787158249616),(998,1387164214594281513),(1001,62870525909568882736169000),(1002,9445818456959042052256),(1004,3505286745255513260062),(1005,1878056573977665577),(1006,10268893316),(1011,1585320401457307733),(1012,46732801343517),(1015,132506653720616),(1016,4612140928722553610269),(1017,1085494519158644900),(1020,1657454962584387601),(1023,8302039183719655481352),(1024,31433842382078812268707848),(1025,3726512548007251353608),(1028,3481969),(1029,1153048513301020862),(1032,15101321420),(1033,31435650284604572666339345),(1036,1040435979876483207),(1037,229256563884092),(1038,1130504672009945140),(1039,117661570228367),(1040,233104854450236),(1043,101167016542358),(1044,3579060207450451075097),(1045,9335137992517187469517),(1046,131956093886608),(1047,12415565864),(1050,14967038156),(1051,72845971841921485729112209),(1052,29059702844),(1054,1126026915335233695),(1055,6789203543979815764029),(1056,594280740282820513756968329257),(1059,1657393389933207569),(1060,633897239723790965214438613142),(1063,8523368657784918974599),(1064,117108995465268),(1065,4612122914325856165917),(1066,119696643212679464790622239),(1067,104465953792135),(1068,8781505959783715446919),(1069,54504352009753514187822073206347735048),(1070,15052980065542886490143),(1074,1031444175261311109),(1085,2892057),(1086,77380144857960215316136109),(1087,229256563433492),(1088,4169419077553211621384),(1089,563009333223923732),(1091,193522435891277),(1092,508960090515537961),(1093,860234262098911257),(1094,382843353399721992),(1095,3383639),(1096,3416445),(1097,1711543788650594349),(1098,4612194980716322717716),(1099,1071984270166614182),(1102,72846340749789057327202344),(1103,544759509646406076895413289100),(1104,1130524467246309524),(1105,69823804943402543954854023),(1106,828752501658509364),(1107,972895731106177177),(1108,132506655170695),(1109,119858781192347),(1110,127005942497455),(1111,871606506334599799286985465887),(1112,623988277066311086771828523061),(1113,562979092157349908),(1114,1837530776414593100),(1115,648580475258634302),(1116,11400596804790515269673),(1117,101166211129494),(1118,101167016435862),(1119,3416405),(1120,1153058959735373911),(1121,3514721),(1122,2892097),(1123,118209245290548),(1124,3579091732649252192304),(1125,436899745416683537),(1126,571997214891525551740847104148),(1127,139103321694260),(1128,5313171257165546487833),(1129,67101249760377172994998414),(1133,1085494518890553384),(1134,1477242804748230673),(1135,1013428127953821748),(1136,1085491219684073617),(1137,968391031161872534),(1138,9445818459157528158248),(1139,116011228922022),(1140,105015844151461),(1141,3416373),(1143,187470759501844),(1144,187472437223453),(1145,1040450275608092804),(1146,2924885),(1147,887271256247050257),(1148,689131017068421252),(1149,1153048513301045438),(1150,1564844),(1151,8523395679932774555780),(1152,4888630231884897130290731610677289),(1153,3579082728199984545812),(1154,3514709),(1155,1013428126947205273),(1156,116010826121366),(1158,986407079945412756),(1159,139103322153148),(1160,636374026791797746632246788232),(1162,1085491220020134095),(1164,68725181423645),(1165,38219808106126034009094980164039975057),(1166,4612100382582011887636),(1167,176475643224084),(1168,125732897434903800833507376),(1169,208922041360444),(1170,68725986803741),(1172,1788082985371877394),(1173,1139543211775811797),(1174,2810220604639359711079129027592481357585088565),(1175,544758907139085310978716827701),(1176,175930249445405),(1177,3449161),(1178,3394583752918440419345),(1179,414377899526176828),(1180,1878069767647240212),(1181,72845455315073572302602373),(1182,1896072623096905736),(1183,13577312604388730871825),(1184,279245718563225617),(1185,4462664967283387007182228157538357),(1186,139100905914420),(1187,3449129),(1188,65289853400911829846237224),(1189,208923115102268),(1191,229256563753020),(1192,7139687984254112194573736949940255),(1193,563003285909930044),(1194,1031425479670136872),(1195,11806479219254102499369),(1196,1139531116677685405),(1197,72845344589564887233036424),(1198,139100905914525),(1199,84122438541352),(1200,7859258839083149664308),(1201,229254349103172),(1202,137454121795771),(1203,596756620472215861083791040553),(1204,732891030773951418000040148996),(1205,846777896961876020),(1206,9224304386441984860310),(1207,1589824000480419869),(1208,4612194980717128286268),(1210,436900847075967036),(1211,1387177410411536409),(1212,563003285439946777),(1213,77380144799411770892738717),(1215,1531274456545533977),(1216,193521630584924),(1217,633898146676441616215547707565),(1218,563003286044246076),(1219,9445818464106941382829),(1220,1387177408263987241),(1221,16845750444),(1222,68726725001276),(1223,68726724927536),(1224,2695465),(1225,4169401060401426366472),(1226,563012082606710825),(1227,14966947999),(1228,4612194980716322463769),(1229,7637807818416556523665),(1230,153934379556884),(1231,1130522268021588116),(1232,208923115102300),(1233,8191196629828961018006),(1234,1261030437330010129),(1235,140753596244127),(1236,2213847999418284015624),(1237,106397278605306623825354783),(1238,103366442385460),(1240,69520577224711166858862737),(1241,118209043963956),(1242,1031425481348718644),(1243,14647975849153043619865),(1244,229254349103124),(1245,125904350249012),(1247,103915527053364),(1248,68727060791341),(1250,34156139369260889183748144),(1251,4169419077553211744326),(1253,990912328638914717),(1254,153940822007828),(1255,186923755413524),(1256,5866771765803017691268),(1257,193520556761167),(1259,563003286043983901),(1260,828760199582089268),(1261,2695449),(1262,15435964521),(1263,1878069770600488980),(1264,4169369527510876241969),(1265,3579082725447514095624),(1266,238710573406298120),(1267,186930197864468),(1268,1265562078530797588),(1269,563003286044237884),(1270,27917778992),(1271,4169428084752130498582),(1272,6937173413731375992848760355668055),(1273,176480005619772),(1274,3837202023496584298513),(1275,3837283093786361249800),(1276,130856582103199),(1277,436900847075950640),(1278,2629913),(1279,17181663391),(1280,855785096216633384),(1281,140754468847806),(1282,1085491220019667089),(1283,11807303344999421419545),(1284,270242368672964630),(1285,176480005562397),(1286,563012082338594876),(1287,563012082606768145),(1288,137454927200415),(1290,10920927384338228887560),(1292,62870636653085369849487502),(1293,4612068857383009550348),(1294,270245116378267668),(1295,999917328870719647),(1296,10671562804),(1297,1153060605512843316),(1298,8449599696438547423365),(1300,137454121820307),(1301,117108659953811),(1302,563012082002788393),(1303,235299515310100),(1304,101166613708852),(1305,121510330744989),(1306,77380144799408472895103136),(1307,101166815035444),(1308,3579082728199984422941),(1309,436895898468261917),(1310,186926976696405),(1311,118209849475231),(1312,113260906021007),(1313,1441214007326769169),(1314,968361341596360756),(1315,175925887311889),(1316,1261055727171264537),(1317,68010194893611054185111712),(1318,8449581681490282053765),(1319,8523395679382884524164),(1320,7859141735599918260276),(1322,113260906135695),(1323,4169180355983011160084),(1324,10920940892388331929625),(1325,118209849319476),(1326,1878069769794723860),(1327,1062975419295621284),(1328,8892371093251775733800),(1329,1153054009650938015),(1330,23576857594774246954082331),(1331,27808430103887521675116552),(1332,1044962122512515238),(1333,963857191877664901),(1334,968358592548855860),(1335,14429642884),(1336,8449437545957482864692),(1337,138551150108725),(1338,117107988676660),(1339,3726481016211514793992),(1340,109413756452999),(1341,8892344074404938571984),(1342,567044850418962585529831628948),(1343,103915594154037),(1344,3481957),(1345,703197096029285546287421685791),(1346,9335183005970116821044),(1347,101165338615860),(1348,12101573075742717452295),(1349,140754267390063),(1350,7969822190145161576581),(1351,139098758258740),(1352,31433842382079911780335624),(1353,972894631259168916),(1354,7969952807728964640904),(1355,91269733990452),(1356,1013431976379195542),(1357,139103724904655),(1358,139104396026044),(1359,4612122914323238739993),(1360,12101951378660031537177),(1361,783720903834050612),(1363,1013428677844189334),(1364,1031448572636569773),(1365,8707894651364685422644),(1366,4624924244112600370573806167687221),(1367,3320765255823988760617),(1368,8449568153646620778548),(1369,101166211055668),(1370,1824011181439459404),(1371,8458074323888448941119745254866988),(1372,3726625141846561857556),(1373,1013428677844287638),(1374,72544035679068984404541590),(1375,72544035679068982391070761),(1376,1445724207446794300),(1377,1085491219885859020),(1378,101167016362023),(1379,1878069771674361916),(1380,6789194542829217570856),(1381,66497856856305024539598900),(1382,633901773564549398249499918496),(1383,117112150016204),(1384,111225787599528250737033264),(1385,1753191),(1386,8302007711854551572628),(1387,8191345248066774179987),(1388,972895731307323527),(1390,500916249433725891381393812782068896497708),(1391,139103187992767),(1392,1130533264211607716),(1393,127008962560040),(1394,1126017567943016582),(1395,1661896989560578108),(1396,193520556679197),(1397,9335178518309179465781),(1398,132506252337342),(1399,563012082606612509),(1401,12544240884268098887705),(1403,3394583752915957219336),(1404,968389929100107920),(1405,1333122667058069521),(1406,1139540462862303411),(1407,8449410521610939695156),(1409,1445712660359856136),(1410,175929444237353),(1411,175934544945193),(1412,3023129),(1413,1261054628464893969),(1414,1585335794821480533),(1415,37480722248671019093557292),(1416,1878069769794920473),(1417,125351909728297),(1418,8523364120095532040232),(1420,1261054626988498963),(1422,563003286044188725),(1423,1153060607257837758),(1424,959350843269857414),(1425,1333156206390616081),(1426,101166613708840),(1428,626468994619295435994063618193),(1429,619039541068568668145546608681),(1430,1040435979876483112),(1431,15053106167432971141196),(1432,4612194980716322430993),(1433,122609976574111),(1434,1013431976379170969),(1436,1080994767486828607),(1437,12101519022650443505689),(1438,47834460495901),(1440,122060220711059),(1441,153934379556886),(1442,1585335794821406800),(1443,139104395968575),(1444,1878069771674361948),(1445,990910679573217301),(1446,14648246068981929517062),(1447,96719710835868970565140521),(1448,5132068672287477158941551637012628),(1449,37480832969667857997201452),(1450,1878069770869022805),(1451,812187197062890234389511913540),(1452,89464680084040121072164881),(1453,53198639737299335484858408),(1454,1080994767486828734),(1455,208915598639163),(1456,8855477610054709272735),(1457,1261054627659587589),(1458,140754468659359),(1459,72544035692579781206057001),(1461,990910129817288852),(1462,549709758609375084113002790952),(1464,25389360799404313821626372),(1465,70124671235668553455927336),(1466,175930249535519),(1467,1085495069048881192),(1468,9298285040065083850942),(1469,118206560108584),(1470,10920940892388331913241),(1471,8191322737215597158545),(1472,64987289931640292439728278),(1473,1585320401323024415),(1474,1085495069048881318),(1475,7969961801733609947176),(1476,34154478914559987438247945),(1477,968378385436033183),(1478,175925082054687),(1479,7932820611758059225128),(1480,139104395993303),(1481,139104395894989),(1482,72845418376549429549342860),(1483,139104395952316),(1485,120410818732189),(1486,871594416633681794125422387225),(1487,33853944789827131569438764),(1489,1135039062526845087),(1490,1040435979473903751),(1492,1085495069049110703),(1494,4665511348960915569061719560077353),(1498,218254735982601),(1501,193520556818449),(1506,999917878962176153),(1507,1878069769794920477),(1508,4612122919273994035229),(1511,4169450606599229636625),(1512,1035946126090641542),(1514,34156213156237184021954608),(1516,9335178527112722612397),(1517,1585320400987488287),(1520,972895731307823254),(1521,104465953898535),(1523,12101573076290526978065),(1527,1531279404817883156),(1528,270245116646727702),(1529,990910679573217413),(1530,16107995241),(1531,508962286787174429),(1532,8892344075504718184593),(1533,97866601717799),(1534,1153058959735447774),(1535,118211795476633),(1538,557139516568425717738950090902),(1539,139104395698333),(1541,1153054009651085471),(1546,972895731106570390),(1547,118207835963539),(1548,237502900961340),(1549,1040450275608510671),(1551,175926021529617),(1552,8449622214436684669076),(1553,9445746394416664535185),(1555,76473782494107422701117597),(1556,8523395679382683246727),(1558,153933305790481),(1559,169334790389813),(1561,1139528917520195737),(1562,986407079945396372),(1569,9261193370989105381519),(1571,1013430877135978650),(1572,9445872495206566863053),(1573,1657386792662138897),(1575,1085494519158980814),(1577,13577312605488242360361),(1579,72845344589573134576918664),(1581,1585320401323089951),(1583,13577312605487772336169),(1584,1013430327178879126),(1589,139104396026076),(1591,968378385436033177),(1592,1139534415213011140),(1593,139104060448981),(1596,169334790922293),(1598,97867676246166),(1600,9445872500154771898583),(1602,175930249560117),(1606,139103322169407),(1607,37480722248663321169739820),(1609,1842018980395655174),(1612,16980385951),(1615,131957436235919),(1617,68725987065885),(1619,7895918115861831000198),(1621,125347882672165),(1622,4169432588352093732872),(1623,123709488152729),(1624,1261030437329993745),(1627,139104396042430),(1631,193520556802065),(1633,1139543212379906212),(1634,123709488275609),(1637,12101532543344930578500),(1639,9445746396616225054880),(1643,31435797822528365793714184),(1645,127558852845743),(1647,126457864577158),(1648,77380144799411771630887057),(1649,1139534415213011092),(1653,1126026365982359730),(1655,454910295165706265),(1656,1884247),(1657,1013427027301343385),(1659,123709488275606),(1661,4503234731298638596562915014361230),(1662,77380144799410672119259281),(1664,138001461330070),(1665,1157556511042060466),(1666,140752388079727),(1667,8523413684433733386406),(1669,1013428127752831126),(1674,1261055726500126728),(1677,119311306506264),(1679,86321931657350),(1681,382840057213919257),(1684,118209446723743),(1685,30224768984008543076139012),(1687,118209849376915),(1688,12101532540046865457220),(1693,116010960257179),(1695,8707908163811694452869),(1713,77379554490085665703985309),(1714,1932090972137824281),(1716,224854221955118),(1717,454896551270416425),(1718,309512213530320781590292545567),(1720,140754267414687),(1723,563012082607071317),(1724,1878047777884643353),(1730,33853944789819433645621292),(1732,1819630175345131561),(1733,12987985065750416695304),(1735,1441214007326769193),(1737,1842020078028251140),(1750,132506655137951),(1757,1040429382202810518),(1758,3763397025106856566790),(1762,1387137825308483604),(1764,1783494178157273166),(1765,1387177408666705956),(1766,217707530518559),(1770,1153058959735447742),(1771,12101532534548031938567),(1772,1139537714419056815),(1774,8449599695888791535749),(1775,896317492863058052),(1777,96718677660555613881892895),(1778,193520556695583),(1779,222105442885678),(1780,139104395968732),(1781,9445872513899338105005),(1787,8117526774611486359576),(1788,2324487928715115945988),(1790,1787946096174227460),(1791,12819202207),(1794,1657456062096015377),(1797,75566719199019674828529817),(1801,1842018978516606982),(1803,67101803230256677629698198),(1809,85772108210197),(1810,12819341489),(1813,123709689569425),(1823,229261395591253),(1829,123709890871453),(1831,1950106469487812616),(1843,508939744919584785),(1847,4612077878327770341401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2748104 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dac31488f71061 0x2d84094854f0e72 0x165c6f486b310e2 0x3d442684ad1852) (w 0x1c28d886f01a6 0x3d6422802510ea 0x6c45b587af1541 0x166417f842101fe)) (q (w 0x146c6f480c910e2 0x183c038802510ea 0x32607a80d3000e 0x330c3cb8b0510e1) (w 0x62411a886d0e96 0xe3c03889a914ee 0xb4c43840d3821a 0x34c437842101eb))) (q (q (w 0x1c28d80c9021a 0x19a2064c02510ea 0x34e2e686190c7a 0x185c58283850c71) (w 0x20243cb80d310e2 0x1d243a5886d117e 0x165c4ce8cef0e8a 0x324431886f022a)) (q (w 0x146c003802510ea 0x3e6635886c81a7 0x146c2108cef10e2 0x218c0128875022a) (w 0x32600380c901a6 0x1a146298659161d 0x1e5447588090732 0xbfc2468b050f22)))) (q (q (q (w 0x18c07a860f071e 0x30cc422838f07b6 0x14bc290886f10ea 0x211426680ff0076) (w 0x30cc68d8df717e6 0x146c26b8863095a 0x20ec0128875000e 0x135c020403b8192)) (q (w 0xca420b87e08083 0x12ec44485a3070a 0x104436848d0c2e 0x32441d803b097a) (w 0x18e0128875000e 0x34e0b286491651 0x33ec203866f05c1 0x34c599843115ae))) (q (q (w 0x59439c82a7016e 0x6c2069c5cd12b2 0x3464987af00c2 0x36031856d0956) (w 0x10443680d3109a 0x3fc25e88131062 0x20ec01288750a36 0xbfc29588450192)) (q (w 0x123400386170076 0x202431c406390e2 0x22242d183850fca 0x21c424686170b2e) (w 0x20246e28adc81a7 0xbfc3c8879511d6 0xf5c1dd8d6881eb 0x15b425580f5160a))))) (q (q (q (q (w 0x149c28e851b01a6 0x21c4246861705fe 0xaa207ac8750f1a 0x2d844d1895d17b2) (w 0x5942c881458d66 0x21b407a884d042e 0x165c28d80630f1a 0x20ec0128875000e)) (q (w 0xec29588450192 0x10407c406390de 0x94003851b10ea 0x18e03180f98076) (w 0x1c30682ff0019 0x21c4246803b00c6 0x57e1e58380801b 0x20c4006884d0e72))) (q (q (w 0x146c07f84bd1026 0x32441d802510ea 0x18342f6852b108a 0x21c401d8063000e) (w 0x37fc4ae8bd8801b 0x2134359838102be 0x343c680f510da 0x20ec01288750a36)) (q (w 0xec29588450192 0x1e03180070bda 0x1a006c45f10e9 0x27f4523400781f2) (w 0x246c5bf40259962 0xee10c84b30b12 0x75a031c591157d 0x22c41548dff016e)))) (q (q (q (w 0x160a064c2191346 0x338c1fa870503be 0x13e409484ce81eb 0x218c27884ad0a36) (w 0x82a07cc00710d6 0x273462b415f87d2 0x7f411383130e4e 0x20ec08a8b0b1062)) (q (w 0xf5c4fe899c82eb 0x2c2c4ed8be6835f 0x26c45a0840883bf 0x7f65bf830d0fa6) (w 0x11bc05a80910011 0x10c205ac409044e 0x38ac05a80e30132 0x10c205ac409044e))) (q (q (w 0x86c3b6870312f6 0x7fc2738b6683ff 0x15f4140851b0a32 0xad2105c00710d6) (w 0x17843808a9b1bb2 0x86c28c857d019a 0x20c471581fc8463 0x86c41d81151cce)) (q (w 0x8c443a839110e2 0x7f62be851903fe 0x5bc432894b08ad 0x279c2f542378862) (w 0x8dc064824f0c9a 0x1e243c58905104a 0xdfc218809912ee 0x20c430d85cd1c56)))))) (q (q (q (q (q (w 0xe4408a81fd1cce 0x21d443883b510da 0x15f428c81ff0462 0x3e428d820b1076) (w 0x21d2064c00710d6 0x2c2c3a2845f1622 0x15f441d81411062 0x11f42f68b5683fb)) (q (w 0x171c06687a10a72 0x2ed4113870d0fa2 0x2c64418806900be 0x1d143d381df111a) (w 0x21b45fa837307c2 0x135c35f81550e02 0x15f441d8115039a 0x32442681fd10e2))) (q (q (w 0x146c003886b01f2 0x60c5c4818883bf 0x1e443a283d307b2 0x20ec08a81ff90fe) (w 0x21c40ef88750722 0x3e4064884d03fa 0x326003886b0a36 0x31847158af91789)) (q (w 0x13d42bf81650b86 0x126c39340f9844a 0x77e3828acd0b8a 0x1c43584610191) (w 0x1cc14741fd8a36 0x15f4435420b82fa 0x12cc59a4231800e 0x13d411285c31c56)))) (q (q (q (w 0x27447f8624846f 0x292c35384a7088e 0x8942e18caf178a 0x2654436823709ea) (w 0x21c407c84db10ea 0x13d4112823103fa 0x146c003886b0192 0x5ac546820a83fb)) (q (w 0x7f4039c17d00e6 0x21ac06484f5044a 0x178c21840c9800e 0x7f6382882b1902) (w 0x218a105c943099d 0xe3c07585e11116 0x13c41058cf68463 0x21d429a8863095a))) (q (q (w 0x21ac28d883b0462 0x82e0648845000e 0x126c21883a30a21 0x218a11bca7b122a) (w 0x115443a85350e76 0x324422820b0afa 0x1e28d800710d6 0x326439852910c1)) (q (w 0x143a105c8c31739 0x1dd211fc5750af6 0x1eac42d424187c6 0x123c4f142658ede) (w 0x10c2138c8310706 0x7ec2ce4283972a 0x39c28b41fb819e 0xefc0c482d106e2))))) (q (q (q (q (w 0xf4c50381d107b2 0x1c1a146c38f021a 0x269c5c08b6d0f0e 0x12ec1e485910432) (w 0xa3c338884c851f 0x6240a4803500d2 0x211413883bf03d6 0x1d343c58757051a)) (q (w 0x12344c087eb0f32 0xa56003886b10e2 0x21b44ee87830011 0x21344408cad1456) (w 0x17c0c3814f007e 0x30b4418403f8066 0x7c40bb8741051e 0x379c158428f89ae))) (q (q (w 0xa3c42683bb1b9a 0xfc38a870f0f82 0x211414a81110206 0x1d343c58757051a) (w 0x12344c087eb0f32 0xfe003886b10e2 0x22fc01f897f10c5 0x21c400389810fc2)) (q (w 0xb4a01fc83b10d6 0x1d4a146c3550486 0x24aa073c74101ce 0x1fac43a859f0ac6) (w 0x1c3a2874d1272 0x1c26b80e6851f 0x2ba45c1885c81cf 0x37e41e942958b3e)))) (q (q (q (w 0xa543f5879903d6 0x1a4073814b0e2e 0xa3c0c18189006a 0xd6086838f000e) (w 0x167c6918563168d 0x21d41c7896f000e 0x211401a886312f2 0xd601f886b1076)) (q (w 0x1692034c55905a5 0x1e5c3f5859f01aa 0x1d143a5874d1122 0x5bc0da8b9481ab) (w 0x3842ab807d0862 0x1f61898b9b0432 0x11f442687d316fd 0x167c2d281f90ac6))) (q (q (w 0x1e443f0805b190a 0x9c438d81830312 0x38600380d50722 0x1694418847d00f9) (w 0x1f62c88007197e 0xf641c588930a8d 0x1f843cc8891190a 0x1c0f8807d0fd6)) (q (w 0x1f622f88750722 0x2cc3da81f91251 0x167c4438b8306d6 0x37e40c340b381aa) (w 0xf6444983bb060a 0x1f843cc8891190a 0x1f442680b30fd6 0x38407f81110206))))))) (q (q (q (q (q (q (w 0x117c43a839101aa 0x1f633a886b000e 0x1f443189790019 0x20ec01f803510d6) (w 0xfe0388992806b 0x1c44c086170189 0xd443882ff007e 0xfe003883b10d6)) (q (w 0xd4038828f0311 0x20ec086886b007e 0x1a443a407d908a 0x1c038818901aa) (w 0xfc01a886b1076 0x1ecc21840c580fa 0x12e256804a81c3 0x1c54073cb751b11))) (q (q (w 0x2d0c3f5814f0f32 0x21d406a83910166 0x1c025884d00d2 0x31408881030502) (w 0xd4435883b00fa 0x1c2c4ce403f807e 0xfc43181150097 0xd601a883b000e)) (q (w 0xfe1ce810d02fd 0x287c355867906c1 0x3184218407d88ea 0x20ec11880348167) (w 0x91c48e40c5908a 0xbdc1b887790ebe 0x7440ea893107a6 0x1c6c4e087550f22)))) (q (q (q (w 0x17440628875145e 0x20ec0868871000e 0x2aea062c845071e 0x12b42788765155a) (w 0x2bca0a5c03510c6 0x434003814b11de 0x21b4422838f1076 0x52c3c288748297)) (q (w 0x4341c780c510da 0x21c441d8007108a 0xd42a98454818b 0x1c7c431414b818a) (w 0xe44003892e82df 0xd42a684f1095a 0x7ae43a817f82de 0x20ec00380c50296))) (q (q (w 0x152c11f81fc818b 0xc4c418414b89e2 0x1d1424a8b0b0d3e 0x218c1bc8d79062e) (w 0xd4382863d0296 0x52e062861f1076 0x7e601a857d07d9 0x1c0a5887502de)) (q (w 0x21141c780c51076 0x20ec4788af28297 0x7f40fc886283fb 0x1c422814b10da) (w 0x1c141bc414b818a 0x1c0f5855301ea 0x52c062883b006a 0xf844f4817483d7))))) (q (q (q (q (w 0x1c07a8863022a 0x8da07ac0351076 0x5bc01a84f10a9a 0x7ac43680f510ea) (w 0x20ec00380c50296 0x3d60258862818b 0xfa0a5c0eb0069 0x52c43a8cf70292)) (q (w 0x1c422810d01ea 0x20ec0628071006a 0x3d601a8155007f 0x21b467780eb10c5) (w 0x31401a883b01ea 0x20ec003817e806b 0xd601a8875007e 0xdc400b843d0a7d))) (q (q (w 0x1d541e981d103aa 0x28bc18182f70f22 0x27043f484c5178e 0x5e43a838f10e2) (w 0x84a01fc0ef0011 0x4944af40c580fa 0x3d609a8a4c81df 0x346c2d2896f10c5)) (q (w 0xd40be800709ae 0x90a0aac48d0297 0x218c25680af182a 0x1c51c803502d6) (w 0x21c44358155091a 0xc341278ac8815f 0x794045822f0c42 0x2f444a4807904e6)))) (q (q (q (w 0x218a045c36702d6 0x2c944d3808b10a6 0x21d4383816b06ce 0x211401a8155015e) (w 0x1a4c4358871091a 0x1234422838f000e 0x2522045c86b10e2 0x271c00488631a36)) (q (w 0x5f426b83f9081a 0x2bc3de84ee815f 0xd7c1ae89090d52 0x1b0413a886d1a5e) (w 0xd4003816b06ce 0x2be045886b10e2 0x293c07a8bf710d9 0x218c46185a10ac6))) (q (q (w 0xf640a58a390f2e 0x123404580af05fe 0xe3c4388035000e 0x5a045c86b108a) (w 0x33dc431811908ee 0x22c42284f5000e 0x21b200bc03502d6 0x3d401f408b8f1a)) (q (w 0x5f468d884f00ae 0x5a01fc4ad09ae 0x26c4ad4057851a 0x2e1c592822f061e) (w 0x2992057c16b06ce 0x7442d0839308fe 0x1d5446187910776 0xe3c5178939124a)))))) (q (q (q (q (q (w 0x3d407f873e81eb 0x20d44268433015e 0x15c43a8bff0a22 0x2f8456c80510ac6) (w 0x12b468d8bd10e76 0x21140be800709ae 0x21ac01a816b002e 0x111404084a480a3)) (q (w 0x31ac472824f0536 0x15e37f830f0c3e 0x11045a9847f1995 0x7440ea85d5035a) (w 0x1f143ab87ab1502 0x2fbc1f086070f92 0x2d94426805710da 0x19d435f86ff06aa))) (q (q (w 0xd9c59282ab10d6 0x141c39b405782d6 0x1d5c04781d10e52 0x121c23f848f002a) (w 0x286c48e8bc91832 0xaac02b887510a6 0x21bc1c78367164a 0x21ac02888630232)) (q (w 0xd4422801702d6 0x1a342f54015800e 0xc024825f01ba 0x123c52a827f1062) (w 0x112c229859d18de 0x2c7c2b1846b0646 0x23f41d486f70552 0xd543598035000e)))) (q (q (q (w 0x31ac31e86ff16ca 0x11d422282d680af 0xf3a047c0d901c6 0xbf4247806f03f6) (w 0x6640cd808e815f 0x1bcc2ae84108297 0x1aa43538bc509d6 0x112c22285e9064e)) (q (w 0xd540b585110862 0x55654e8c6b0c7a 0xc53c83f314bd 0x5ac21886d70c4e) (w 0x1bcc029827e82df 0x1aa4353818f06ba 0x112c22285e9064e 0x20c40aa814b02de))) (q (q (w 0xaec16282bf015e 0x2a744268a7f00ae 0xd545b2863d18d6 0xd400b816b0dfe) (w 0x1e4455c886d12de 0x1c00a89b90e62 0x218c08c838f10d6 0x21d200ac84500a2)) (q (w 0x218c00a80539232 0x5a00ac84500a2 0xd400a84f50386 0x15e662803480a3) (w 0x15c2be87030ac1 0x5427a801700a2 0xd9c5304057806a 0x5400b8035015f))))) (q (q (q (q (w 0x3c408c808a8297 0x5c422828d10c6 0x25a2045c14b002a 0xf4c5ba8a9317f6) (w 0x1dac07f8107022e 0x10cc3ed80f50f22 0x21342b1883510da 0x2ffc279873b007e)) (q (w 0x21141c78017000e 0xd40b5814b002a 0x56435808b10ea 0x21d400a891910c5) (w 0x15a00ac8450116 0x15e00b801511b6 0xd40b58cf70029 0x218c02880528117))) (q (q (w 0x21b2028c8450116 0x186403782fd19ae 0x23841e188310c06 0xe3c00a805700a2) (w 0x5600b8845006a 0x6cc277847511a5 0x119a00bc165096a 0x146246856d0156)) (q (w 0x1c3f088bf1479 0x2040ce84f310c6 0x4844af4053806a 0xb9a02bc1a50342) (w 0x23c06c8d1f0412 0x6d4186846f16b6 0x5c4af84931062 0x5942c883b71bfe)))) (q (q (q (w 0xd400382170702 0x142200bc871002a 0x22e55e83ab0b1a 0xd400a822300a5) (w 0x124c1db808a80a7 0x21c400a800710ea 0xd40b5836710d6 0x2d7c22886308117)) (q (w 0x14432d808b0722 0x14c4188c4b179e 0x2244404816b06ce 0x16943f087df0fca) (w 0x21bc3058035000e 0x5c4268871091a 0x20d439d401790d6 0x218c09880391526))) (q (q (w 0xe600a803502fa 0x22fc0cb8a3d0345 0x1f840b5836700e6 0x1c00b80390b4a) (w 0x21c42468015006a 0xf241c0401790d6 0x373201cc035002a 0xf5c544838d169a)) (q (w 0x1e6445f8933160a 0x16943f587e10fc6 0x218c028c039109a 0x21bc01a800709e6) (w 0x14e43882ff091a 0x21b439d84d51069 0x30cc0988875132a 0x14400a803510c6)))))))) (q (q (q (q (q (q (q (w 0x123400b82ff00a6 0x21ac437800710e2 0xd1c25a85b6802f 0x1f840d889b880a3) (w 0x1bc17e8cbf0fd6 0x123c4a940538c1e 0x11bc218408b8722 0x26c404b8c570c4e)) (q (w 0x22c41880810446 0x5ac1b38b25061e 0xd400a8007001a 0x20c41e489008117) (w 0x21bc00a800700a6 0x22c01a84f310c6 0x253c3c880e6811f 0x114455a40d98722))) (q (q (w 0x224449983dd03da 0x1f843f1840300c2 0x46c06c847b0e2a 0x341c887110212) (w 0x22c307808f109a 0xd400384f310c6 0x35aa030c86f002a 0x1354418886d05fa)) (q (w 0x1cec1a388350446 0x12b443a839102d6 0xd443180690262 0x1a60458061002a) (w 0x20c40b5822300a1 0x34388805301fe 0x5c030808b00d2 0x21bc00a8035000e)))) (q (q (q (w 0x13d4039400d90d6 0x5401a800d044a 0x1462a981de802f 0x1e4434380ff0e35) (w 0xf0447e89570396 0x1aac3538b2b076e 0x15f455d8aa70d46 0x21b401c816b0722)) (q (w 0x17cc0668875132a 0x13d443886250c8a 0xd400a800d044a 0x15342d34017802e) (w 0x13d400b846100a2 0xd400a800d044a 0xf84317886c801b 0x347c20682771206))) (q (q (w 0x21ac438848d01fe 0x22da00bc4f310c6 0x1c00a80350446 0xe41db8b2c8073) (w 0xe600680350332 0x540068017171d 0x21ac4388039006a 0x1e458a4017800e)) (q (w 0xd400680170073 0xd9c01c81a2802f 0x16943f088bf147a 0xe60068035000e) (w 0x12b460d8a33005d 0x5401a817d10c6 0x123400b8039001a 0xd40b5886b10e2))))) (q (q (q (q (w 0x5e0068035015e 0x2f543f2865704c9 0x185c246806f197e 0xf242ca402f85fe) (w 0x543258b290ab6 0x21b42e6802f1062 0x21ac43884d704da 0xd40b28007001a)) (q (w 0x10cc41a402f9746 0xe441c68b5d191e 0x2c141db83b90776 0x1fac32b879907ae) (w 0x21342d28bd5138a 0x1c26b826d005e 0x21ac30b848d006a 0x1f2a017c87105fe))) (q (q (w 0x229c47986ab0a16 0x5401a8165042e 0x18ea017c02f001a 0x1d8c3fb8423006e) (w 0xe3439a87230cba 0x2c141dc83bb0722 0x1fac3cc877307ae 0x12342d28bd5138a)) (q (w 0xbc42682ff0c2e 0x342f6800710e2 0x21b2017c01710d6 0x30cc017800d01e2) (w 0x5a01bc035002a 0xdc01cc86b0082 0x5401a8c3310c6 0x1061e48836806f)))) (q (q (q (w 0xe4446588310b22 0xd4003803710ea 0xbc00b886b002a 0x12b401f88cc806f) (w 0x5401a813109e6 0x11ea01fc02f001a 0x21d406c837d0fc2 0xe4436886301e2)) (q (w 0x34003803f10c6 0x2134017801710d6 0x101c7254007806e 0x5401a80f9120e) (w 0x1b7c0594017801a 0x15f447f809d02d6 0x1c27a800d002e 0x312003c035002a))) (q (q (w 0x23d4302400d82ee 0x62200ac3e1098e 0x51c11f401781aa 0xc44195402f8af6) (w 0x84a01ac5890076 0x22c201bc3510f4a 0xfbc2f48a7d004e 0x9e09480090742)) (q (w 0x115a011c0231841 0x4a201cc09f0c9a 0x1be435288a1174a 0x158c2b5884d0792) (w 0x10a41f38a1c8077 0xa8201fc153066e 0xf6416882fb053e 0x1e643c58891190a)))))) (q (q (q (q (q (w 0x1fac3f08151029a 0xec0a985a3007e 0x147c2988011108a 0x218c00388670a36) (w 0x21c4103848d12f2 0x21c427e8a0d0722 0x21d41c885970e0e 0x20ec003886709b2)) (q (w 0x1c569401190de 0x21ba008c0110077 0x14e26c80518076 0x10c2030c00710ce) (w 0x1734011802700ea 0x2d441840278a9a 0x1a643882ef0606 0x21b44ca862b131e))) (q (q (w 0x28ac10d8b9b004e 0x287407f810d108a 0x44435883b10e2 0x1ce03088750722) (w 0x7fa03cc39117e1 0x186c2fd408b8722 0x1bc2047c5cd04ea 0x19ac00e8acf049e)) (q (w 0x186c0478a6919b6 0x9d42e6802300aa 0x2ed47278824803b 0x23e29b87b50d96) (w 0x206c0fa87910539 0x18ac047848907be 0x40c00e886d17ea 0x15bc2b8808b01fe)))) (q (q (q (w 0x1e425d801110d6 0xe44039884d05d2 0x20ec438806110ea 0x2632045c00710ce) (w 0x21b4315898f0bfe 0x444081870f003a 0x22c50e815301fe 0x219c039884d05d2)) (q (w 0x21ac003883b10e2 0x18443a83910022 0x2f8c52b401d90de 0x103c57182ff0502) (w 0x8840f082130162 0x20ec4388e671062 0x18443a8391000e 0x4443585850792))) (q (q (w 0x86c5cd802680e7 0x3fc08688451456 0x44435883b00e6 0x1a44f6407380c2) (w 0x4344228b9b1036 0x9d41b083250c26 0x1cc43689950c56 0x5240a8884d0792)) (q (w 0x20ec4388867003a 0xe44008886b000e 0xec437806110ea 0x219c0a888b2803b) (w 0x1c841ec403b800e 0x44c5848c5280c3 0x195c2078ae30c2e 0x21b41e48a11174a))))) (q (q (q (q (w 0x1c433850d076a 0x5241e4820e80d3 0x1a41e4858a80e7 0x272c0db86ab00e6) (w 0x11f471584970d72 0x13ec73385c31062 0x146c1c8811510e2 0x14d4422821b0b0a)) (q (w 0x218c286883b0e3e 0x21ac0038867003a 0x39bc42640118022 0x74431850d0022) (w 0x4641d800710ce 0xb3c20089891b79 0x1dbc6e584dd142a 0x1d0c3a488eb111e))) (q (q (w 0x7611e80710e8a 0x1e2034c4e51a0d 0x1a84572407382a2 0x2e142fd88970aba) (w 0x187432f82750792 0x2e1203cc0070022 0xfc13a852d0d6a 0x21340a8856b13d6)) (q (w 0x187443a839100f2 0x44433805109b2 0xfe41d886b000e 0x21d203ccc07172d) (w 0x14e003886700a6 0x5e0868531002d 0x2b9409d83ef133d 0x19fc45483c90012)))) (q (q (q (w 0xcec43680111456 0x13f41c8897910c6 0x5c422805110ce 0x21ac01f807100a6) (w 0x6200bc83b000e 0x28244f5848705f2 0x21340a8856b1052 0xfc0298391002e)) (q (w 0x20ec003886710d6 0x6601d884c802f 0x1c0c1e4897b0b71 0xfe6b184fa8077) (w 0x197c1d189831709 0x1abc437861d04ea 0x219c38183a9061e 0x22e00b8011000e))) (q (q (w 0x22a01fc03f0b91 0xc04570408b8ac6 0x35c43d5864110de 0x8d43a483a91b5a) (w 0x29dc4f2818910da 0x1c4338845021a 0x20ec04580710ac6 0xec00b80110e06)) (q (w 0x23e2b180170022 0x21b411a87f310dd 0x1c453b89e50d5e 0x44381808b0752) (w 0x219c41d8563002e 0x6441d409f800e 0xa2a00cc053011e 0x21b457686f901be))))))) (q (q (q (q (q (q (w 0xbf41e785ad076e 0x218c2a681411062 0x27c4228019022a 0x1d2c381876f0f2e) (w 0x23c4268a490e92 0x219c2b1808b00e2 0x5c41d80070022 0x211200cc0530722)) (q (w 0x22e029883b077a 0x4401dc5850075 0x2dda045c08b002e 0xfe41ff886f0c3a) (w 0x22c42681510e4a 0x20ec003801110ce 0x19fc436408f8032 0xfe41ff886f003a))) (q (q (w 0x21340a88a490e4a 0x44433808f0116 0x64029883b000e 0x266c0ab84fa8033) (w 0x8845028c230792 0x1cc50e884d0292 0x1c4338845021a 0xe0c25080530722)) (q (w 0x44381883b0032 0x204401f401d802e 0x1c0c00e822718ae 0xe0c03884a10626) (w 0x1c00b801900b6 0x2692008c0111076 0x67200bca4713fa 0x1a8405e40198fba)))) (q (q (q (w 0x257c0ce401d907a 0x2b5c0e2815a807f 0x83c28589d080a7 0x49459040738426) (w 0x85c515803e8117 0xfe098836702c6 0x23e5dd88c5148d 0x28ca04fc07b11f1)) (q (w 0x315c14140af8e9e 0x4c42a288b10622 0x2be2cb80af0022 0x32fc60588390fd5) (w 0x1bfc6f4851b0486 0x2d600f82048167 0x10c405b81c10551 0x87420e8213041e))) (q (q (w 0x25d41db8c0a817b 0x265c6f4851b0486 0x21d2062c6ff1726 0x31643880c513ae) (w 0x126405c83110169 0x20c4121821d14c6 0x1bfc5c980b31bd2 0x328c43a40b390c6)) (q (w 0x2e644480c4816b 0xd9c45d827519e1 0x1acc38940c582c6 0x1ac4404887518be) (w 0x123458282ff0f2a 0x127c4888a10819b 0xea405e898b012a 0x58c10e8213016e))))) (q (q (q (q (w 0x27e204ac07b0792 0x72407189ff0d1e 0x25415283110126 0x874107800500f6) (w 0xb2a002c3c902c6 0x26c3238c4f04c6 0xaa41858431006e 0x6f40df88bd18fa)) (q (w 0x2c40028009064a 0x266c109820f016e 0x14c44658831043a 0x21c405988750762) (w 0x58c1e481cd019a 0x441c780c5167a 0x2e2002c00710ce 0x2cf443180050ac6))) (q (q (w 0x1c4338011018a 0x1545fa4005871e 0x2ce203dc87113ba 0x2566258a430cae) (w 0x1aa43ee824d0de1 0xd641af88e70522 0x21bc17782750cda 0x1bf432b86af0376)) (q (w 0x2d424683670d66 0x25441880810ad6 0x1f94404836700f6 0x12345ed87eb0f32) (w 0xe3c002884d10e2 0x442cb800710ce 0x9d41f786208137 0x24c148829b0062)))) (q (q (q (w 0x2041b38135049a 0x90c57e4031861a 0xb0c15f80091146 0xd7414886a9064a) (w 0x23f418680310fba 0x25441880810136 0x1e6451d8863071e 0x9d43f288090fd6)) (q (w 0x154436867710ea 0x2f6c03d8ad310de 0x144268367091a 0x165c00388670022) (w 0xbbc0dd403190e2 0x93430082910cae 0x1f742728d0712be 0xd7c3548323064a))) (q (q (w 0x21bc13a856b06b2 0x441b3807b15a6 0x144268871091a 0x24e018800710ce) (w 0x20406e82c10521 0x11ac177883108f2 0x2b7c4648a430486 0xc404983b711fa)) (q (w 0x154436867710ea 0x1e64569886f04ea 0x28ec5ed88630fd6 0x15ac1c78871091a) (w 0x219c002884d06ce 0x90a018c011000e 0x1acc6f486f50cca 0xa6467840938dfe)))))) (q (q (q (q (q (w 0x219c00880310137 0x15ac6514031800e 0x173c4b282a88167 0x2b3c3338c6b0e5a) (w 0x32dc1358a030486 0x2d65c986ff0d66 0xedc56f851b12e9 0x2cc43a80b50126)) (q (w 0x222459e887110c6 0x14426856b0062 0x160038867071e 0x165c04a8aeb127d) (w 0x1acc003817310e2 0x2041ba80188063 0x1a200cc3670446 0xd7c15182a70d52))) (q (q (w 0x18a456f854f06b2 0x64418893f0062 0x2024569886f04ea 0x2f6c3f587e50f32) (w 0x1acc098803f109a 0x165c43381730ab2 0x21c42468005108a 0x1c008836700f6)) (q (w 0x146c09880188063 0x211c4b888631062 0x21bc02a886d1aee 0x2f6c3f2880915a6) (w 0x21d41c880c5109a 0x219c00883670062 0x144228597000e 0x2d4200cc871091a)))) (q (q (q (w 0x382c5b0814512ba 0x15ac426821702c6 0x1acc2ac85970ac6 0x5cc2ac80d30262) (w 0x211400388670022 0x317a018c019000a 0x213440483c91a0a 0x2c142b1856b0f2a)) (q (w 0x1c1c1c882ff1112 0x21c400c803110ea 0x662cb800710ce 0x62018c55900f1) (w 0x1c43380110136 0x1ccc05380ce807f 0x291c2b187950426 0x1bc24782fd011e))) (q (q (w 0x27c04c80ae80d3 0x28ac03488310b2a 0x4410b83c902c6 0x6401888750722) (w 0x1a601f8005108a 0x262436282f11b09 0x22445ba83d90f9a 0x1fac3f087990f16)) (q (w 0x262431b40798722 0x23ac44887fb0f9a 0x22bc4e987910ef6 0x27ac4c2852d00f2) (w 0x1a442683910ad6 0x219c0188875007e 0x19d40028845000e 0x26c00840318032))))) (q (q (q (q (w 0x1e658e850c80d3 0x158c2b580411099 0xfc465883100f2 0x218c28685290722) (w 0x1c43380110062 0x1600c8005108a 0x2b7c10282b90485 0x6604980b511fa)) (q (w 0x333c6248e2b094d 0x2b0a018c54b0b96 0x1c0c21b8a350b36 0x2a5201fc21f09ee) (w 0xd9c10f8ad501de 0x1fe4639404189ee 0xd9c3ca880900f6 0x14435800710e2))) (q (q (w 0x9d41d740798022 0x243c36d872d075a 0x1e452183b70e02 0xe3c43883670a96) (w 0x21ac0088863108a 0x1946954079800a 0x24cc07483330836 0x1e443c9879711d6)) (q (w 0xedc2f48a4307b6 0xd741af82bd0d52 0x93c01982730522 0x2c9407f808b0556) (w 0x12441c783670346 0x95426840658ba2 0x1943ee818b07de 0x1ec02a886f07fe)))) (q (q (q (w 0x13dc54a82291062 0x104426886710e2 0x441b3800510d6 0x283c4364065800e) (w 0x20c403c887500ca 0x21c41b38a950452 0x218c422838f09ee 0x196002886b0022)) (q (w 0x2c9415281c7099d 0x12c40ae832501fa 0xd9c032895f024a 0x21ac431804109ee) (w 0x257a020c011000a 0x89402b8a9502ba 0x21ac43184f70082 0x1060088367000a))) (q (q (w 0x15e0038867167a 0xd9c0b184a30b65 0x124406584c280cb 0xc34554883107b6) (w 0x154127886f0522 0x2254436407990ce 0x9cc1ae86a900f2 0x14340ce80ff1a3e)) (q (w 0x1e61b38b2510ce 0x21bc3c983ff1279 0x12441db82751486 0xc94418835b06ba) (w 0x1e402d895f0102 0x219c286839106ce 0x144358225000e 0x15467840798022))))))))) (q (q (q (q (q (q (q (q (w 0x934458405590ce 0x146c418820d0122 0x18ac3e188050d12 0x15443683f1158e) (w 0x1e43ee809d025a 0x2114112807b00ca 0x3c286839100ae 0x1c43380410976)) (q (w 0x441b3800510d6 0x1c433806910e2 0x34ec04284308083 0x1560cf820f186a) (w 0x30a02bce4b03d1 0x21b2022c045003a 0x18a430186190f8e 0x104330869b0d3a))) (q (q (w 0x20b445540658c46 0x38aa034c0b1174a 0x1a404580c3186a 0x84c27b85c3180a) (w 0x1a60b1821f041e 0x25b404586bb00a9 0x1a40ab8549017e 0xf244208213003a)) (q (w 0x1c10f81630b0a 0x21ac00884f70082 0x1b1a02ac863000a 0x31cc43a832f023a) (w 0x2ac11d86290882 0x2bec34480d10152 0x5f40378491019e 0x23ac17f86170022)))) (q (q (q (w 0x1e4c4a387911122 0x2c143ca88090e66 0xe3c020800510d6 0x1c040bd803080d3) (w 0x12bc5a5832e8063 0x31e401140799c56 0x23ac03c85c31022 0x21b41c78b050f22)) (q (w 0x8a40188875132a 0x15442680691062 0x4443884f7108a 0x218c020800510d6) (w 0x8a401888751246 0x1e4444880691062 0xe3c02a884d160a 0x13dc4388041108a))) (q (q (w 0x218c002886b0022 0x227c160892c8047 0x16dc70586250146 0x24343ee8811004e) (w 0x21b451284d50a2a 0xc44508875132a 0x8942a68cf30262 0x4443184f70046)) (q (w 0x21c4020800510d6 0x9e70282648047 0xf246b888fb1885 0x65413e88ba8063) (w 0x237202ac1631a3e 0x99c1ed82891322 0x1bc30b8d0114fa 0xf6c49988dc80d3))))) (q (q (q (q (w 0x10c46298039100e 0x1a4508896d0cae 0x20c401884910b76 0x161410982ff0c2e) (w 0xc62e683c90da6 0x6d402982bb01c5 0x1b4c0188e2b013e 0x8942c2820f0366)) (q (w 0xc602a81630792 0xc472585b511f5 0xf242c2884110e2 0x22e41974031844a) (w 0x180407f80398cae 0x11440f8a41033e 0x1160b183c90426 0x19ac28d82651041))) (q (q (w 0x1bc2488045180a 0x385c01880731062 0x210410985cd003a 0x185c0b185850792) (w 0x21b41c882ff044a 0x21ac59e8845132a 0x14344388011000a 0x10400388670046)) (q (w 0x12445818a46803b 0x9a018c61700de 0x124452387951012 0x9e17f861700de) (w 0x11668f81951031 0x25c0f782bb08dd 0xd6c13d819b0de2 0x1bf435186a51a02)))) (q (q (q (w 0x97c2f440538cd6 0x12ec45880290122 0x21b42e680271062 0x21c42868391132a) (w 0x3c00882250742 0x21ac0208b3d108a 0x1c4338023000a 0x340452a8a188053)) (q (w 0x15637d86fd0b76 0x1b84034ce2b0b8d 0x29406340738d72 0x1be42dd80799432) (w 0x7bc15d805500e6 0x14c01482a3012e 0x9c4188225008a 0x1444ca886d0b9a))) (q (q (w 0x21142868391003a 0x219c0118011167a 0x144358871000e 0x2b1414440298082) (w 0x227c02d819b064a 0x1a2029c42f08de 0x1e202ac6b90dca 0x2a2c629405b812e)) (q (w 0x15402d847d0b76 0x30bc0f78e2500a6 0x1e5447589471012 0x363c04b87910f26) (w 0xa41db88fd078e 0x20c417f82250c2e 0x265443685cd004e 0x14341c8801d00a2)))))) (q (q (q (q (q (w 0x8c0088b3d108a 0x21ac438800710ce 0x16a014c041000a 0x7bc4588a730576) (w 0x9f402687bc80a7 0x14c68f8121008a 0x15dc2d5809d0132 0x20c401488110b02)) (q (w 0x3c02885cd004e 0x26544368391044a 0x144358b3d108a 0x8c28688710022) (w 0x74020800710ce 0x10bc2dd80528053 0x79c44f83770a26 0xc441881c50122))) (q (q (w 0x1c433886f07fe 0x21ac11288710082 0x80a018c011000a 0x227c458842f0576) (w 0x20c40e2809114e6 0x64401885cd004e 0x1f740ae8167031a 0xe44112800f0052)) (q (w 0x2cf4422899510da 0x21c4008800510d6 0x1c43380230a1a 0x363a014c01d0082) (w 0x14440583b713e6 0xa428d85510b6a 0x2cf4422839110e2 0x1434002886b0082)))) (q (q (q (w 0xa600388670046 0x363a018c0390df9 0x3fc01883b7123e 0x1ae40dc809f033e) (w 0x185c2e1847d1c56 0x9c4188029044a 0x1444ca886d0b9a 0x2cf4422850d0722)) (q (w 0x1c43380230022 0x104002886b10e2 0x9f402686008063 0x2640298d1f0242) (w 0x16042bb85af0dce 0x3c28580311022 0x20c40148569044a 0x265443685cd004e))) (q (q (w 0x14341c8801d00a2 0x2cf442288710022 0x1c43380230082 0x1bf2007c00510d6) (w 0xd2c07d86b91a06 0x69c0f3889f069e 0x27409680911022 0x15a400787dd02ba)) (q (w 0x20c401482250976 0x265443685cd004e 0x14341c8801d00a2 0x8c0088b3d108a) (w 0x21ac438800710ce 0x28b2007c041000a 0x14341c8800f0a36 0x1c43388710046))))) (q (q (q (q (w 0x15dc050400f8082 0x171200ec7031022 0x2b3c62384cf01da 0xea424d82a50862) (w 0x200c436801d0b82 0xe3c3818011007e 0x10417e806f108a 0x3c002886b122a)) (q (w 0x6600c8172803b 0x13dc51a881119c1 0x72011c2290e06 0x44002886b09ee) (w 0x186465589f4803b 0x2ff41db840b0c06 0x1042c0849515da 0x3c028838f0e06))) (q (q (w 0x9e422800510d6 0x1fc443181570039 0x104013863f10da 0x21d4422800510d6) (w 0x144003800f0032 0x18a430c8696803b 0x218c3f886c910da 0x7441884a10046)) (q (w 0x6443a80510cbe 0x4400388450e06 0x3c002886b0082 0x21b46278cf08033) (w 0x219c03782fd1006 0x18b443a83910082 0x894007876d000e 0x44002886b0032)))) (q (q (q (w 0xc2c52a83ae803b 0x64c05280db0622 0x2640298d1f032a 0x12842a08cfd0862) (w 0x18b43b6801d1062 0x1c0c0038011044a 0x21ac00780190076 0x38fc570401d800a)) (q (w 0x21b43c882350c82 0xbf440183cf13ea 0x21d41c8804100de 0x146c00882250c5a) (w 0xedc003854d10c6 0x261c30186f515da 0x154440883a90cca 0x7472584950e06))) (q (q (w 0x14435800f0032 0x20c41888064800f 0x204424a83a9000e 0x15342a88e4b10c6) (w 0x64381801d0a36 0x104002886b001e 0x1e24f8430800b 0xd62007c73d0011)) (q (w 0x12044f0401184de 0x7624d8ac28033 0x2cba011cdff1715 0x14f421840278a5a) (w 0xa638187d5146a 0x14018c02d19e1 0x1409b89ba8073 0x1b6401a80e0807f))))))) (q (q (q (q (q (q (w 0xd60028177005a 0x2554558812b0011 0x1418e882f16f6 0xbac06e82328083) (w 0x21c13f8a4505b2 0x1f42ae8cdf0012 0xfbc03b8a1f001a 0x8c6ff8177095a)) (q (w 0x2932006c005063a 0x57c0044023827e 0x1d942788c710256 0x20ea022c86b19c6) (w 0xb6c43a403f807e 0x146c202404d800a 0x17745be84d30ee2 0x14630b82ff046a))) (q (q (w 0x158c0a48b2b09dd 0xd0c1c288891412 0x1ec406b88fd00a2 0x21bc21080ff063a) (w 0x1435982ff095a 0x21d40268871005a 0x114002803f0082 0x1160028875095a)) (q (w 0x14022803110cd 0xc8409583408063 0x8e0028022808b 0xba022c0050089) (w 0xbe2788a9918c2 0xa4c14b8e2510ad 0x1460028273105e 0x13c4017802314dd)))) (q (q (q (w 0xe601c8866805f 0x23445008e251591 0x144301861f10e2 0x219c1c2800907fe) (w 0x1041e280451562 0x21bc18e8253105e 0x106002803f005a 0x1d1c39980130e2d)) (q (w 0x9c072814f03ee 0x943c987950ada 0x291c04788cb002e 0x2ec49d4013891e) (w 0x377451981e30932 0x77200bc005027a 0xd8460b82e303b2 0x5c5378009010e))) (q (q (w 0x4c418830b10b2 0xd0c15483850cce 0x1040be8031063e 0x23f401f802f10d6) (w 0x1409e831d15fe 0x2dd45578de28027 0x1e546c5836b1bca 0x1dc43b787ad1186)) (q (w 0x29bc1b08267050e 0x1c4009823504ba 0xb443780410c1e 0xc4017886b007e) (w 0x4f418e8aff11fa 0x123c0f64013800a 0x20c41fc855d12c2 0x5dc01a88e3001a))))) (q (q (q (q (w 0x2bfc47e8013109a 0x1c40be831d027a 0xb443780410c1e 0xbc435803f095a) (w 0x4044fd4013800a 0xdb40e98563030a 0xc7447e83b30aba 0x5e00281790066)) (q (w 0x126424f84bf03d9 0xc4416280a508fa 0x21140388179002e 0x118a00bc8cb1062) (w 0xabc17880258fd6 0x5245a18a090e9a 0x23f41d9836106da 0x9e002831d0d7e))) (q (q (w 0x11d466f842b003d 0x25d42b184ef0c6a 0x1418e8361076e 0x56434586f8803f) (w 0x34fc55584e115c2 0x29bc1a7802307de 0x9c3208311003e 0x1afc20a801704fe)) (q (w 0x12b4016886f0c1e 0xe5c29888cb1062 0x21ac0208031108a 0xbc00981f1045a) (w 0x5e002803f02fa 0xabc1dd83b90049 0xe5c0c484250e9a 0x5c1a1401f8a62)))) (q (q (q (w 0x211400f80ff063a 0x1c4017886b0026 0x14018803f0082 0xdac6f28b9e802f) (w 0x1eb446186cb1b16 0xa1c3b587711122 0x23f4537836104ce 0x8d412c825d096e)) (q (w 0x1c418e85d1002e 0xb443780410c1e 0x21142988397007e 0x21ac01888710026) (w 0x2daa00bc005005e 0x9fc2af82a3001a 0x238c2ae841114ea 0x1afc0bb83c91a52))) (q (q (w 0x5f418e802d0062 0x36002802f007e 0x3fc5588a6f0421 0x34426801f002e) (w 0xc44388013108a 0x21ac0208071063a 0x1401f8867005e 0x140a78b70801b)) (q (w 0x147c1fe879c8027 0x15544fb81f50a5a 0x1ac44d3884d0026 0x108424687070036) (w 0x1744006867505fe 0x1c401886bf0976 0xb443780410c1e 0xfc433802f10d6)))))) (q (q (q (q (q (w 0x140168cf1000a 0x22444d085e4801b 0x82a009c005117e 0x21ec2fc40178e96) (w 0xbfc00b87971356 0xe9200fc5291382 0x1419e4023800a 0x9e0028340804b)) (q (w 0xd12017c0050685 0x1409e4031800a 0xd600281228067 0xce201fc0050255) (w 0x1409f4041800a 0x156002831c80a7 0x96202dc0050491 0x1412e4065800a))) (q (q (w 0x1be00289ac80d3 0x2882039c005137d 0x144ec4077800a 0x1ee002894480f3) (w 0x28da03ec0051445 0x145224081800a 0x21e002881c810b 0x47a000c0050001)) (q (w 0x14528408b800a 0x246002896a811f 0x26d2049c00514b5 0x145364095800a) (w 0x2660028a70812f 0x2a1204dc0050ea1 0x14547409f800a 0x28e0028a968143)))) (q (q (q (w 0x1e3a052c0051545 0x144dd40a9800a 0x2be00282b68157 0x842058c00511bd) (w 0x1412240b3800a 0x2de00280d6816b 0x2aca016c0050059 0x1442840b9800a)) (q (w 0x2f600285d28177 0xd9205fc005024d 0x1409740c3800a 0x31e0028136818b) (w 0x176a065c00506c5 0x1409c40cd800a 0x3460028252819f 0x3ca069c005067d))) (q (q (w 0x1412840d5800a 0xae002802a81af 0x26ca06cc0051461 0x1441740db800a) (w 0x386002824a81bf 0x2292071c005118d 0x141e240e5800a 0x3a6002895481cf)) (q (w 0x4ca076c0050ec1 0x145a740ef800a 0x3ce0028a8681e3 0x227207ac005074d) (w 0x145bd40f9800a 0x3f6002825681f7 0x2b2a080c00515fd 0x142ef4103800a))))) (q (q (q (q (w 0x42600287ee820f 0x1dfa086c005119d 0x8d40094005800a 0x12e29a804a8027) (w 0x1ff421485230d85 0x44e0b988748223 0x2dca028c61f00a1 0x21d430f807b04de)) (q (w 0x37c068805510e2 0x394004411581ce 0x39606f80d10136 0x39208bc0fb1076) (w 0x34441d887100a2 0x34431405181ce 0x7cc0d489288233 0x10e428387b50fb2))) (q (q (w 0x1ba458681d108ba 0x30643a287e10eae 0x211429489df1436 0x3a407f838510d6) (w 0x135c08a811900a2 0x187c5b9826f00e6 0x39c02a80df01a2 0x6a449487b48237)) (q (w 0x744425850703e6 0x2c3451f888708fe 0x1d143f087570dd2 0x3244ef88431832) (w 0x3408d88690196 0x3fc073838500aa 0x14435f80df01d2 0x32607d81150232)))) (q (q (q (w 0x239407c84a10105 0x21c430f87030af2 0x37c07480fb0192 0x14601c805102fa) (w 0x15404c80bf0011 0xd5a041c0df01d2 0x2041ac8a6f0042 0x15443a807b04de)) (q (w 0x37c07480e701a2 0x90404680188043 0x1de45da81811bfa 0xedc15583d505ee) (w 0x6602a835b01b2 0x2ed439581611105 0x29bc0c3800b00da 0x6a44ee80190292))) (q (q (w 0x1d5c0e88a830356 0x30643c887450f4e 0x28fc4268a1b14ba 0x8408b88450a6a) (w 0x3ec07280830232 0x39c1c2802d00aa 0x14406f80e901fe 0x88401b40198072)) (q (w 0x1ec032806e8043 0x1b6709899c80a3 0x36a026c04d10e1 0x14606180e300a2) (w 0x14ac1c987eb12a1 0x33c0c188450e9a 0x29bc034802f01fe 0xdbc5c680550292)))))))) (q (q (q (w 0x2c141c282ff07ae 0x13408c80170f2e 0x6443a80511076 0x16c3af8dcc8103) (w 0xa2414280670566 0xedc040836104ce 0x1e5c3b883d7160a 0x46402a85d1002e)) (q (w 0xb4437860d05fe 0x14441d804d0032 0x76c613401790ea 0x2dc18a87b880b7) (w 0x11b402d81430466 0x19cc00180490856 0x189c5a0821504fe 0x28445958c9f05ca))) (q (w 0xf24694859100c6 0x21ac00b884d02ee 0x640168055001a 0x144359804d0cea) (w 0x390ea 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3099179116718851145732),(1,125909115527292),(2,14429962393),(3,1085487370991157393),(7,8412688192238989131908),(8,855785096216961064),(9,1032512118911000328972574302245),(10,37783101291044113199308820),(12,1876008),(13,4169401036213244305413),(14,132506252427473),(15,37783101264013715919069209),(16,4665511348959956203249252183449641),(17,12684992669),(18,103366442500260),(19,101167016476820),(20,8892344072205713932448),(21,120960776315033),(22,1892581),(23,103366039732372),(24,103366442385556),(25,14295474325),(26,10268876947),(27,4665503911648129385541190712172585),(28,1876182),(29,132506251944093),(30,309519165702378841188245643284),(31,14295408787),(32,12685090965),(33,124824173590529663033212935),(34,117110337732755),(37,4612068846937649127444),(41,14295408773),(42,179),(43,557135284294886259529031590036),(46,1261055727171215367),(48,4169450606598088523824),(49,8855473101503118696489),(50,15369347237),(52,15369281669),(53,279245718563242001),(54,15090697706922072809478),(55,12617973924),(57,12685000861),(58,127008761307271),(59,1302681),(60,101167016550548),(61,16980091054),(62,140754468446392),(63,84121834528808),(66,118208171581587),(67,138001058594964),(68,83572548509737),(69,1026874047126118425),(71,959367887646474397),(72,103366442500229),(73,14429913247),(74,125906430828701),(75,118207836004499),(77,15369183365),(78,8301958157964865118341),(79,1139548706783461526),(80,16979828889),(81,11141324950),(82,95669055643805),(84,2072817),(85,15369183380),(87,139104395993301),(88,123709488275613),(89,12349259924),(90,107605171312670934074458116),(92,12349390998),(93,14295531673),(94,123709756711065),(97,1515673),(98,10537345173),(99,14295441557),(101,10537312390),(102,15385413288532263084117),(105,138001058742420),(106,52291945368091361784529041),(107,11074052136),(108,12349440150),(109,14429814937),(111,1515560),(112,11611185192),(117,139103322169557),(118,14295728281),(119,846777895284154408),(120,11806605326644161445929),(121,12349284499),(122,16979959848),(123,77380144799411771899355281),(125,14429511720),(126,138000320405637),(128,1031422182813835412),(129,8117414167029421940869),(130,1824004580007124998),(131,15101255833),(132,16175128616),(134,16980385949),(135,4612068850786745163801),(136,1010273924621924170656222134348),(137,14363033724),(140,1876052),(160,8892344075504718160017),(171,123709890928846),(172,130857119236286),(180,1531277205459083332),(182,123709488275615),(215,279249567927705620),(235,67102393467518591308046478),(250,3837283092686849622024),(283,1085491220020134103),(284,10920940921525658525704),(301,1130529414310109317),(304,1026915284114505769),(308,31131979875570177766735876),(313,11208286248),(314,15503515688),(316,968371788164882567),(319,1035923583015108649),(328,6789194543930004275240),(336,283758665448914974),(362,1085491219684491454),(377,7933032301282316247190),(378,14906410395326866513937),(389,132503634845841),(390,97318390079528),(391,132503030833192),(396,9445773420962701287631),(397,1711436583582441549),(422,508939745993367572),(427,57733181584610906826932264),(436,15680241424942858838024),(437,1585335794821455903),(452,224858516987950),(461,9445818463005751959728),(463,10809931654726976323588),(465,132506655138011),(468,140753663410348),(509,468427693399597064),(527,111233276977622175338274841),(532,224306412503116),(552,1711436584387829820),(557,15348200035464847679556),(561,106390084248986847541559327),(568,1035946675980787859),(573,1824151369641795615),(590,9445746394416463192209),(596,72845898136035275568423069),(613,1035949974515990675),(646,8322211925),(700,132506252402860),(705,9445818456958974992544),(728,34156139355743492426244121),(752,139103322169534),(776,4169401056556021424148),(785,633898146381262179789945806889),(786,131957033582633),(787,120410953269398),(809,84627943603267541385076761),(810,8043753310768690602117),(830,500916415587225365402682993442016649936940),(859,563005485268770893),(872,4612194947727215501334),(878,37782916828106975261196317),(888,124258908225708),(900,213856219611140),(908,1783457341564616745),(910,68726255427613),(923,213861052039244),(927,623989487689483388551901184148),(931,3449113),(933,3514649),(934,3547417),(939,3547421),(940,3383583),(943,3252517),(947,4612194984565083021341),(951,3481897),(956,217707194990636),(981,3481929),(987,508966136084504593),(989,1819630175479349289),(993,563012082607030357),(997,968371787158249616),(1004,3505286745255513260062),(1006,10268893316),(1011,1585320401457307733),(1023,8302039183719655481352),(1024,31433842382078812268707848),(1028,3481969),(1032,15101321420),(1043,101167016542358),(1044,3579060207450451075097),(1055,6789203543979815764029),(1060,633897239723790965214438613142),(1066,119696643212679464790622239),(1086,77380144857960215316136109),(1095,3383639),(1096,3416445),(1110,127005942497455),(1114,1837530776414593100),(1119,3416405),(1120,1153058959735373911),(1121,3514721),(1140,105015844151461),(1150,1564844),(1159,139103322153148),(1168,125732897434903800833507376),(1177,3449161),(1178,3394583752918440419345),(1179,414377899526176828),(1184,279245718563225617),(1187,3449129),(1201,229254349103172),(1203,596756620472215861083791040553),(1216,193521630584924),(1218,563003286044246076),(1221,16845750444),(1228,4612194980716322463769),(1230,153934379556884),(1235,140753596244127),(1243,14647975849153043619865),(1248,68727060791341),(1255,186923755413524),(1263,1878069770600488980),(1271,4169428084752130498582),(1272,6937173413731375992848760355668055),(1276,130856582103199),(1285,176480005562397),(1288,137454927200415),(1300,137454121820307),(1316,1261055727171264537),(1324,10920940892388331929625),(1331,27808430103887521675116552),(1333,963857191877664901),(1335,14429642884),(1344,3481957),(1345,703197096029285546287421685791),(1352,31433842382079911780335624),(1359,4612122914323238739993),(1371,8458074323888448941119745254866988),(1376,1445724207446794300),(1384,111225787599528250737033264),(1395,1661896989560578108),(1398,132506252337342),(1399,563012082606612509),(1401,12544240884268098887705),(1403,3394583752915957219336),(1410,175929444237353),(1411,175934544945193),(1417,125351909728297),(1420,1261054626988498963),(1425,1333156206390616081),(1426,101166613708840),(1432,4612194980716322430993),(1437,12101519022650443505689),(1442,1585335794821406800),(1444,1878069771674361948),(1450,1878069770869022805),(1452,89464680084040121072164881),(1455,208915598639163),(1457,1261054627659587589),(1459,72544035692579781206057001),(1466,175930249535519),(1468,9298285040065083850942),(1470,10920940892388331913241),(1478,175925082054687),(1480,139104395993303),(1485,120410818732189),(1490,1040435979473903751),(1492,1085495069049110703),(1494,4665511348960915569061719560077353),(1532,8892344075504718184593),(1534,1153058959735447774),(1541,1153054009651085471),(1551,175926021529617),(1581,1585320401323089951),(1598,97867676246166),(1606,139103322169407),(1612,16980385951),(1617,68725987065885),(1619,7895918115861831000198),(1653,1126026365982359730),(1656,1884247),(1669,1013428127752831126),(1674,1261055726500126728),(1684,118209446723743),(1687,118209849376915),(1688,12101532540046865457220),(1714,1932090972137824281),(1718,309512213530320781590292545567),(1737,1842020078028251140),(1750,132506655137951),(1757,1040429382202810518),(1764,1783494178157273166),(1770,1153058959735447742),(1771,12101532534548031938567),(1775,896317492863058052),(1777,96718677660555613881892895),(1781,9445872513899338105005),(1801,1842018978516606982),(1809,85772108210197),(1810,12819341489),(1829,123709890871453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2748104 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xf1c47e807b1bd5 0x1acc00187010bc2 0x1c641eb400390ea 0x3632989b716ea) (w 0x5e00c802d0041 0x1e06e8499000d 0xbf41ea89df0f21 0x389416280071062)) (q (w 0x124422806f072e 0x3140328627009e 0x377c051800901fe 0x1407980ab01b6) (w 0x15404d80c30fba 0xc43581190032 0x35943cb83d2800f 0xda010c019072e))) (q (q (w 0x24c1e48d290b22 0x2a7c418884d0432 0x64016805505fa 0x2152024c0030232) (w 0xe24088404d936e 0x1f640528451059a 0x3fc080804d109a 0x167c22e831b0982)) (q (w 0x22443a388c3168a 0x1e443c98797117e 0x84422804907ae 0x1542e880071076) (w 0x14a443884d70032 0x1e08c800310d6 0x21145af8d651045 0xbe454f80490542)))) (q (q (q (w 0xc435852905e2 0xedc002883b0032 0x402010c119000e 0x9fc052804f03ae) (w 0x12600c802d00aa 0x85403481d9005d 0x9e4171800903ae 0x1f2c11980850092)) (q (w 0x1546948177000a 0x43c42240498b22 0x164402480370432 0x2a7c42680931a52) (w 0xedc002883b0042 0xb402a886b000e 0x1e08c80030032 0x259c711804b1089))) (q (q (w 0x15f400182fd1062 0x20ec08c88710af2 0x640168007020e 0x3fc0808e228043) (w 0x840d7403780aa 0x15e401b883b0032 0x464003810710e2 0x99c53783608093)) (q (w 0xb5437c8a5904b6 0x183c3a483b70ede 0xdc010899d0092 0x15f438185791076) (w 0x1544388007020e 0xb443781190032 0xe5c50583d4800f 0x36c04a83b7108a))))) (q (q (q (q (w 0x7c41d80c3000a 0x21ac38389a7109a 0xbfc33a81190d7e 0x7e00c80070006) (w 0x24cc306841f1b91 0x863ca88090f26 0x27045af826914b1 0x2d8c4db8b190042)) (q (w 0xb4437860d0232 0x1e4444881071076 0xf5c3c98747128e 0x1c17f8003003e) (w 0x2d6441840378032 0xf246948267002e 0x251c01b884d0126 0xbfc02a83d70f26))) (q (q (w 0xb443780070c1a 0x41c41d857d0032 0x4c5be4017803e 0x1dbc404867d0c4a) (w 0xe5400687450e92 0x19d408c8b05070a 0x1c306800305fe 0x20ec00c802d10de)) (q (w 0x5c1dc801f020e 0x26dc01089c08027 0x4c3c987470ca6 0xb443781190006) (w 0x41c41d8019000e 0x2eb2001c017003e 0x5dc4d380630b7e 0x5c1db8003109a)))) (q (q (q (w 0x1c33a801f0afa 0xe400c802d00aa 0xfc02980088007 0x14c06b8026800f) (w 0xfc0b880b28027 0x37c07d80130012 0x384154401780aa 0xd404b803106f6)) (q (w 0x3200cc0ef0012 0xc436400d8e8a 0x27c13a8cea803f 0x2425a81711a5e) (w 0x37c07d80f50122 0x2bda010c00300aa 0x120c59d402787c2 0x53c70989330852))) (q (q (w 0x307c03589410f26 0x148c29980f71062 0xf8449a402d8a36 0x388c29a8026806b) (w 0x9e422817d10c6 0x388c29a83e114cd 0xde422817d10c6 0x40c01782c104c1)) (q (w 0xe6001803303de 0xfe00480871451 0x37c02a83c70021 0xfe003803e8023) (w 0x23f4070835700dd 0x9cc1ae8359008e 0x154009808f007e 0x82009c01101be)))))) (q (q (q (q (q (w 0xf8449b402180f6 0xedc43583850a52 0x20ec00281070032 0x173c009886310da) (w 0x21d406f80fb0bda 0x6600180110042 0x38406b8a6f1649 0x1cc018403f81be)) (q (w 0xe6c26540498196 0x15f46858703061e 0x5427f862910e2 0x12d423886070dba) (w 0x29bc00480b901b2 0x640be8e2310da 0x1244228535072e 0x21d406f80fb007e))) (q (q (w 0x218c00888670042 0xc2f685cf0026 0x53c02f8042802b 0x1cdc38480ad07fa) (w 0x6ac3ae875f0ef2 0x2a0c0e880b50352 0x1f1431987571502 0x2bcc36e87c90f7e)) (q (w 0x99c155860707c2 0x213443680b901b2 0x640be8e230126 0x1244228535072e) (w 0x21d406f80fb007e 0x218c00888670042 0x2c2f685cf0026 0x2d2021c003002a)))) (q (q (q (w 0x1d5c54081d1073e 0xdc3e487c500be 0x52430383e115e6 0x14d400a800b0086) (w 0x1244228e23072e 0x21d400c817d007e 0x24c07d884d0042 0x218c00880df10ce)) (q (w 0x21b42f685cf0026 0x15a005c6af0006 0x4e10d80a500e6 0x1f7403f835701dd) (w 0x2664422401581be 0x3ec43180490033 0x21c4008886d002e 0x20ec08480f510ea))) (q (q (w 0xd6447e80e1002a 0x154437827506ba 0xd5a00bc00301be 0x1140128009008e) (w 0x20c2004c0df00aa 0x11c148830d1662 0x21c44368031194e 0x20ec07a88750212)) (q (w 0x5c535800910c6 0x23f407080150792 0x21bc13a835d06b2 0xc00580df00aa) (w 0x8403980188043 0x5c535800910c6 0x3d443a80151076 0xd6447e83c901c2))))) (q (q (q (q (w 0x42413a887106ba 0x37c436886f0022 0x26001800b00aa 0x2112005c6ff00f9) (w 0x21bc29888ad00e6 0x219c2b586af130a 0x2c43580db10ea 0x3b415f884d070a)) (q (w 0x15405d80c300ee 0xbc46f1400b9076 0x8e45ba836b08c6 0x121c3b787970fd6) (w 0xfec3a4874b0e9a 0x21d430a8d151052 0x22c038886d109a 0x2a443580030012))) (q (q (w 0x9ec34a82ec8023 0x3f44c58ba90182 0x164c6058a1102b2 0xcc5cd800f0caa) (w 0xf2402a8ba50cbe 0x158c651400f8006 0x211439f86a316f2 0x2e9400789f9000e)) (q (w 0x13f443a8cf10cbe 0xf24054805502fa 0x2404584d70022 0x218c005886b0006) (w 0x16a4014400b90e2 0x1e400e802b0752 0x31c05e84f70186 0x218c41d870300aa)))) (q (q (q (w 0xbbc43e400f8016 0xc4418c86228023 0x8dc2c1822b02ae 0x2c42bc84f102da) (w 0x1bc200ac0090e06 0x99c13d8a910022 0x158c35086a313e2 0x2bb437d8dd50862)) (q (w 0xe8c32f80550e06 0x2c8c41840118012 0x15340118141005e 0x2443686150066) (w 0x1c01740178006 0x10c416182c700ea 0xf3c177887d0d36 0x1a8400b8845072e))) (q (q (w 0x21d402a870317fa 0xe8c00e865f015e 0xd3c02c8006802f 0x224037802f04ce) (w 0xc2c4748e251522 0x21f41fc80a705de 0x158c40887ff0402 0xedc1e088fd002e)) (q (w 0x223c3b787970022 0x1d0c3a4874b0eb2 0x36b442681511a2a 0x544338cf10cbe) (w 0x1c40be886d0c2a 0x1540058703001e 0x21c443180030012 0xc5898008800f))))))) (q (q (q (q (q (q (w 0x30c41f8ac08017 0x2c1c017400f81e2 0x20043a582350f2e 0x2417f800b030e) (w 0x30c03c80da8023 0x15441d8867018e 0x22b44f7886e802b 0x2cc426807b0292)) (q (w 0x31c061807701da 0x21d443580151076 0x21aa00ac055000e 0x5e00480030116) (w 0x53400d81cf0001 0x1740c381891302 0x1e543a487e5160a 0x1c400382ff06d2))) (q (q (w 0x5c00f886b0012 0x2b9a00ac0150003 0x21b40618ad1107e 0x21ac24680551076) (w 0x1c00a82ff0016 0x218c00080090006 0x21d407588668003 0x2c45778844802b)) (q (w 0x30c41d401990ce 0x21d4380890f00fa 0x20ec007886c8037 0x218c00080070036) (w 0x3e001800900aa 0x1c00f80190029 0x5600488630002 0x1f40a880410021)))) (q (q (q (w 0x3264380890f109a 0x24038805510ea 0xe417180728033 0x161410d8c7d0426) (w 0x5240a8884d0792 0x154019854d0022 0x364c45a40118012 0x42c0308525086a)) (q (w 0xe5c3b386d1069a 0x21b43158011108a 0x3c03880150032 0x1c17f800b10c6) (w 0x600180090002 0x2d5449040078976 0x24000848d0c2a 0x245ba87ba8017))) (q (q (w 0x258c3c887e108f6 0xf8405488750a52 0x1dc426886b10da 0x5c41d8005076e) (w 0x16001800110ce 0x2cc42280ff0c21 0xbfc00588750142 0x30c0b5800510e2)) (q (w 0x21ac43380171076 0x24000886d07c2 0x1b441d40058006 0x21342b280770852) (w 0x34c46eb8c5b0fce 0x22fc3a687ab0fc2 0x14a435b87c90f8a 0xf84002850d02d2))))) (q (q (q (q (w 0x4435886d0c2a 0x1722002c0030012 0x2e113849d1022 0xd2007cb9110e9) (w 0x24000886d005a 0x154425440118006 0x1be424d80fd07ee 0x1c381857d05aa)) (q (w 0x197c42440158006 0x2fe44b380d51c96 0x2bdc41880ff044e 0x541db802d0022) (w 0x1c4013803b109a 0x3c08385791076 0x15f443683e10e06 0x1c0008009000a))) (q (q (w 0x26dc6e4400f8006 0x1e443c98b490e8e 0x32008c0090002 0x2dd45828395156e) (w 0x2417f8011171a 0x36ec009400d8002 0xf240bb8b6705e6 0x1204113800d109a)) (q (w 0xf42d8883101fe 0x154083883b1662 0x1408688750c56 0x3c43884d710da) (w 0x4600180010012 0x26640d78c8d10e9 0x2114083883b1c46 0x3c43882ff0022)))) (q (q (q (w 0x4004800510da 0x34c460400f8006 0x31406183a90546 0x1f7425488268023) (w 0x126c04e855107ee 0x15406180111022 0xc003803b0e06 0x20c408282f48023)) (q (w 0x273c11c8dd716ea 0x1dbc3d587970016 0x1d243a5847d117e 0x54452481f50e8a) (w 0x4441d84fb00e2 0xf84381803b109a 0x219c089886d0c2a 0xc00480070002))) (q (q (w 0x2dd46b683d68017 0x21343c8845b160a 0xf840618077019a 0x21b431582ff0c2a) (w 0x4600180010012 0x170c00685851099 0x13ec2d8847d0902 0x20c411380111076)) (q (w 0x1edc28d85330a46 0x2c438862b0f86 0x44c43683e1000a 0x1c0008009001e) (w 0x1c7442240058006 0x21b40078113000a 0x180070002 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h59 h60 h64 h91 h100 h122 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2748104 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3824,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z749 u16 16),(R u36 Z1774 36),(R Z2646 u123 123)⟩,⟨Z184,Z989,(R u36 Z2017 36),(R Z2883 u64 64)⟩,⟨Z460,Z1201,Z2276,(R u127 Z3293 127)⟩,⟨(R (R Z587 u16 16) u44 44),(R u85 Z1493 85),(R u127 Z2416 127),Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,Z812,(R (R u36 Z1844 36) u44 44),(R (R Z2694 u100 100) u124 124)⟩,⟨(R Z294 u69 69),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2057,(R u121 Z2939 121)⟩,⟨Z486,(R u121 Z1271 121),Z2333,Z3339⟩,⟨Z614,Z1533,(R (R Z2459 u16 16) u64 64),Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3951,(R u1 Z104 1),(R u1 Z104 1)⟩,Z901,(R u37 Z1915 37),Z2792⟩,⟨Z346,(R u85 Z1108 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3178⟩,⟨Z506,(R Z1338 u122 122),Z2359,Z3427⟩,⟨Z660,(R u127 (R u91 Z1592 91) 127),Z2482,Z3708⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4120,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z932 u81 81),(R u37 Z1969 37),Z2838⟩,⟨Z404,(R u85 Z1166 85),Z2203,(R u127 Z3239 127)⟩,⟨Z543,(R (R u91 Z1393 91) u123 123),Z2380,Z3495⟩,⟨Z710,(R u36 Z1726 36),Z2586,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3829,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z764,Z1809,Z2651⟩,⟨(R Z192 u100 100),(R Z1014 u28 28),(R u36 Z2023 36),Z2889⟩,⟨Z469,Z1215,(R (R Z2299 u41 41) u61 61),Z3317⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1504 32),Z2421,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,Z821,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2753⟩,⟨Z305,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2062 u100 100),(R u121 Z2943 121)⟩,⟨Z492,Z1305,Z2341,Z3372⟩,⟨Z619,Z1545,Z2465,Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3970,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z908 u17 17),(R u101 Z1935 101),Z2796⟩,⟨Z353,(R u85 Z1112 85),Z2152,(R (R Z3183 u58 58) u61 61)⟩,⟨Z512,(R u91 Z1369 91),Z2366,Z3436⟩,⟨(R Z669 u69 69),(R u127 (R u91 Z1598 91) 127),Z2486,Z3715⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4137,(R u36 Z156 36),(R u36 Z156 36)⟩,Z943,(R u101 Z1985 101),Z2842⟩,⟨(R (R Z429 u25 25) u41 41),(R u85 Z1170 85),(R Z2219 u123 123),(R u127 Z3246 127)⟩,⟨Z547,Z1434,Z2387,Z3506⟩,⟨Z720,Z1755,(R Z2592 u122 122),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3850,(R u1 Z39 1),(R u1 Z39 1)⟩,Z774,(R (R Z1814 u97 97) u100 100),(R u36 Z2659 36)⟩,⟨Z284,Z1036,(R u36 Z2030 36),Z2894⟩,⟨Z473,Z1224,(R u101 Z2316 101),Z3322⟩,⟨Z600,(R u32 Z1513 32),(R u127 Z2427 127),Z3615⟩⟩,⟨⟨⟨Z87,(R (R Z3915 u60 60) u124 124),Z87,Z87⟩,(R Z828 u96 96),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2768⟩,⟨Z331,(R u21 Z1080 21),(R u121 Z2100 121),(R (R (R u59 (R Z3024 u27 27) 59) u60 60) u63 63)⟩,⟨Z498,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2345,Z3393⟩,⟨(R Z642 u5 5),(R Z1549 u96 96),Z2471,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4023,(R u65 Z127 65),(R u65 Z127 65)⟩,Z923,(R u101 Z1939 101),(R Z2802 u117 117)⟩,⟨(R Z379 u16 16),(R u21 Z1131 21),(R Z2167 u122 122),Z3193⟩,⟨Z519,(R u91 Z1375 91),Z2370,Z3449⟩,⟨(R Z694 u16 16),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2541,Z3745⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4162 u60 60) u124 124),(R u36 Z161 36),(R u36 Z161 36)⟩,Z969,(R u101 Z1995 101),(R u127 Z2852 127)⟩,⟨(R u65 Z441 65),(R u32 Z1187 32),Z2250,(R u127 Z3253 127)⟩,⟨(R u91 Z554 91),(R u21 Z1461 21),Z2400,Z3514⟩,⟨Z724,(R (R Z1759 u97 97) u100 100),Z2626,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,Z805,(R (R u36 Z1840 36) u44 44),Z2674⟩,⟨Z288,Z1040,Z2047,Z2907⟩,⟨Z478,(R Z1233 u96 96),Z2325,Z3328⟩,⟨Z610,Z1517,Z2437,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3930,(R u1 Z92 1),(R u1 Z92 1)⟩,Z896,(R u37 Z1909 37),(R Z2777 u53 53)⟩,⟨Z335,(R u85 Z1103 85),(R Z2112 u97 97),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z502,Z1326,Z2353,Z3412⟩,⟨Z651,(R u32 Z1556 32),Z2477,Z3668⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,Z927,Z1958,Z2812⟩,⟨Z400,(R u85 Z1156 85),Z2188,(R Z3206 u122 122)⟩,⟨(R Z538 u27 27),(R (R u91 Z1389 91) u123 123),Z2374,Z3460⟩,⟨Z700,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2565 u49 49) u58 58),Z3752⟩⟩,⟨⟨Z175,(R u91 Z979 91),(R u101 Z1999 101),Z2875⟩,⟨(R u65 Z449 65),(R u32 Z1193 32),(R (R Z2270 u100 100) u124 124),(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u91 Z558 91),(R u85 Z1482 85),Z2412,Z3521⟩,⟨Z743,Z1765,(R Z2641 u123 123),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,Z751,(R u36 Z1775 36),Z2647⟩,⟨(R Z189 u100 100),Z1001,(R u36 Z2018 36),(R Z2884 u64 64)⟩,⟨Z462,(R u32 Z1202 32),(R u37 Z2278 37),(R u127 Z3298 127)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1496,Z2417,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,Z814,(R u37 Z1873 37),(R (R Z2697 u100 100) u124 124)⟩,⟨(R Z296 u69 69),(R u85 Z1060 85),(R Z2058 u100 100),(R u121 Z2940 121)⟩,⟨Z488,(R u121 (R u91 Z1274 91) 121),Z2335,Z3340⟩,⟨Z615,Z1536,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3649⟩⟩,⟨⟨⟨Z113,Z3957,Z113,Z113⟩,Z903,(R u101 Z1932 101),Z2793⟩,⟨(R Z349 u69 69),(R u85 Z1109 85),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z507,(R Z1339 u122 122),Z2361,Z3432⟩,⟨(R Z665 u69 69),(R u127 Z1595 127),Z2483,Z3710⟩⟩,⟨⟨⟨Z152,(R (R Z4121 u60 60) u124 124),Z152,Z152⟩,(R Z933 u81 81),(R u37 Z1970 37),Z2839⟩,⟨Z405,(R u85 Z1167 85),Z2205,(R u127 Z3240 127)⟩,⟨(R u91 Z544 91),(R u91 Z1422 91),Z2382,Z3500⟩,⟨Z713,(R u36 Z1727 36),(R Z2588 u122 122),Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,Z35,Z35⟩,Z771,Z1810,(R u36 Z2653 36)⟩,⟨(R Z193 u100 100),(R Z1015 u28 28),Z2025,Z2890⟩,⟨Z470,Z1218,(R u101 Z2304 101),Z3318⟩,⟨Z592,Z1507,(R u127 Z2424 127),Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z824 u96 96),(R u101 Z1889 101),Z2764⟩,⟨Z309,Z1076,(R Z2063 u100 100),(R u121 Z2944 121)⟩,⟨Z495,(R (R Z1309 u25 25) u28 28),Z2342,Z3375⟩,⟨Z621,Z1546,Z2466,Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3977,(R u65 Z118 65),(R u65 Z118 65)⟩,Z920,(R u101 Z1936 101),Z2797⟩,⟨Z372,Z1128,Z2154,(R (R Z3184 u58 58) u64 64)⟩,⟨Z513,(R u91 Z1370 91),Z2367,Z3437⟩,⟨(R Z670 u69 69),(R u127 Z1599 127),Z2487,Z3716⟩⟩,⟨⟨⟨Z158,(R (R Z4138 u60 60) u124 124),Z158,Z158⟩,Z946,(R u101 Z1986 101),(R u127 Z2849 127)⟩,⟨(R u65 Z434 65),(R u85 Z1171 85),(R Z2220 u123 123),(R u127 Z3247 127)⟩,⟨(R u91 Z548 91),(R (R Z1446 u96 96) u124 124),Z2389,Z3509⟩,⟨Z721,Z1756,(R Z2593 u122 122),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,Z775,(R (R Z1815 u97 97) u100 100),Z2660⟩,⟨Z285,Z1037,Z2031,Z2901⟩,⟨Z474,Z1227,(R u101 Z2317 101),Z3323⟩,⟨Z606,(R u32 Z1514 32),(R u127 Z2428 127),Z3616⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,(R Z829 u96 96),Z1905,Z2770⟩,⟨Z332,(R u21 Z1081 21),(R u121 Z2102 121),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z499,(R (R Z1313 u25 25) u58 58),Z2346,Z3395⟩,⟨Z645,(R Z1550 u96 96),Z2472,Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,Z924,(R u101 Z1940 101),(R Z2803 u117 117)⟩,⟨Z384,(R u21 Z1132 21),(R Z2168 u122 122),Z3199⟩,⟨Z521,(R u91 Z1379 91),Z2371,Z3454⟩,⟨(R Z695 u16 16),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2560,Z3746⟩⟩,⟨⟨⟨Z162,Z4163,Z162,Z162⟩,(R u91 Z970 91),(R u101 Z1996 101),(R Z2855 u117 117)⟩,⟨(R u65 Z443 65),Z1189,Z2253,(R u127 Z3257 127)⟩,⟨(R u91 Z555 91),(R u85 Z1475 85),(R Z2408 u63 63),Z3515⟩,⟨Z737,(R (R Z1760 u97 97) u100 100),Z2630,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,Z807,(R u36 Z1841 36),Z2677⟩,⟨Z289,Z1041,Z2051,Z2909⟩,⟨Z479,(R Z1234 u96 96),Z2329,Z3331⟩,⟨Z611,Z1518,(R (R Z2456 u44 44) u64 64),Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3937 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,Z897,(R u37 Z1910 37),(R Z2778 u53 53)⟩,⟨Z336,(R u85 Z1104 85),Z2117,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z503,Z1328,Z2354,Z3417⟩,⟨Z654,(R u32 Z1561 32),Z2478,Z3670⟩⟩,⟨⟨⟨Z141,(R (R Z4047 u60 60) u124 124),Z141,Z141⟩,Z928,(R u37 Z1959 37),Z2813⟩,⟨Z401,(R u85 Z1157 85),(R u59 Z2189 59),(R Z3207 u122 122)⟩,⟨Z539,(R (R u91 Z1390 91) u123 123),Z2375,Z3467⟩,⟨Z701,Z1712,(R Z2567 u58 58),Z3755⟩⟩,⟨⟨Z178,(R u91 Z980 91),(R u101 Z2000 101),(R Z2880 u64 64)⟩,⟨(R u65 Z450 65),(R u32 Z1197 32),(R (R Z2273 u100 100) u124 124),(R u127 (R Z3262 u123 123) 127)⟩,⟨Z560,(R u85 Z1487 85),Z2413,Z3522⟩,⟨Z744,(R u36 Z1770 36),(R Z2642 u123 123),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,Z757,(R Z1791 u33 33),Z2648⟩,⟨(R Z190 u100 100),(R Z1011 u28 28),Z2019,(R Z2885 u64 64)⟩,⟨Z463,Z1205,(R u37 Z2285 37),Z3304⟩,⟨(R (R Z589 u28 28) u44 44),Z1500,(R u127 Z2418 127),Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,Z816,(R u37 Z1875 37),(R (R Z2698 u100 100) u124 124)⟩,⟨(R Z298 u69 69),(R u85 Z1062 85),(R Z2059 u100 100),(R u121 Z2941 121)⟩,⟨Z489,(R u121 (R u91 Z1277 91) 121),Z2339,Z3341⟩,⟨Z616,Z1543,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3958 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z904 u17 17),(R u101 Z1933 101),Z2794⟩,⟨(R Z350 u69 69),(R u85 Z1110 85),(R (R Z2142 u41 41) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z509,(R Z1340 u122 122),Z2362,Z3433⟩,⟨(R Z666 u69 69),(R u91 Z1596 91),Z2484,Z3712⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4124,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z934 u81 81),(R u37 Z1972 37),(R u127 Z2840 127)⟩,⟨(R u1 Z408 1),(R u85 Z1168 85),Z2214,(R u127 Z3241 127)⟩,⟨Z545,(R u91 Z1423 91),Z2383,Z3501⟩,⟨Z718,Z1732,(R Z2589 u122 122),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,Z772,Z1811,Z2654⟩,⟨Z265,Z1024,(R u36 Z2028 36),Z2892⟩,⟨Z471,Z1220,(R u101 Z2310 101),Z3319⟩,⟨Z595,(R u32 Z1511 32),(R u127 Z2425 127),Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z826 u96 96),(R u101 Z1891 101),Z2765⟩,⟨Z320,(R u21 Z1077 21),(R u121 Z2093 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z496,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2343,Z3378⟩,⟨Z622,(R Z1547 u96 96),Z2467,Z3658⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3978 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,Z921,(R u101 Z1937 101),Z2798⟩,⟨(R Z375 u16 16),Z1129,(R Z2164 u122 122),Z3187⟩,⟨Z516,(R u91 Z1372 91),Z2368,Z3439⟩,⟨Z671,(R u32 Z1608 32),(R u121 Z2516 121),Z3735⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4145 u60 60) u124 124),(R u36 Z159 36),(R u36 Z159 36)⟩,(R (R Z962 u17 17) u27 27),(R u101 Z1987 101),(R u127 Z2850 127)⟩,⟨(R u65 Z437 65),Z1180,(R Z2221 u123 123),(R u127 Z3251 127)⟩,⟨(R u91 Z550 91),Z1447,Z2391,Z3510⟩,⟨Z722,Z1757,Z2594,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,Z776,(R u36 Z1828 36),(R u36 Z2663 36)⟩,⟨Z286,Z1038,Z2045,Z2903⟩,⟨Z475,(R Z1230 u96 96),(R u101 Z2320 101),Z3325⟩,⟨Z607,(R u32 Z1515 32),Z2430,Z3617⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3923,(R u1 Z90 1),(R u1 Z90 1)⟩,Z883,(R u37 Z1907 37),Z2771⟩,⟨Z333,(R u21 Z1083 21),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨Z500,(R (R Z1314 u28 28) u58 58),Z2348,Z3403⟩,⟨Z647,(R Z1552 u96 96),Z2473,Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4031 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,Z925,(R u101 Z1941 101),(R Z2804 u117 117)⟩,⟨Z388,(R u21 Z1140 21),(R Z2169 u122 122),Z3204⟩,⟨Z525,(R u91 Z1381 91),Z2372,Z3456⟩,⟨(R Z697 u16 16),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z2562 u49 49) u58 58),Z3747⟩⟩,⟨⟨⟨Z172,(R (R Z4165 u60 60) u124 124),Z172,Z172⟩,(R u91 Z971 91),(R u101 Z1997 101),Z2859⟩,⟨(R u65 Z446 65),(R u32 Z1190 32),Z2256,(R u127 (R Z3258 u123 123) 127)⟩,⟨Z556,(R u85 Z1478 85),Z2409,Z3517⟩,⟨Z740,(R (R Z1761 u97 97) u100 100),Z2632,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,Z808,(R (R u36 Z1842 36) u44 44),Z2680⟩,⟨Z291,(R u21 Z1044 21),Z2052,Z2910⟩,⟨Z481,(R u121 (R u91 Z1265 91) 121),Z2330,Z3333⟩,⟨Z612,Z1519,(R (R Z2457 u16 16) u44 44),Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,Z898,(R u37 Z1912 37),Z2790⟩,⟨Z343,(R u85 Z1106 85),Z2135,(R u121 Z3150 121)⟩,⟨Z504,(R Z1336 u122 122),Z2356,Z3418⟩,⟨Z656,(R (R Z1579 u27 27) u63 63),Z2479,Z3680⟩⟩,⟨⟨⟨Z149,Z4114,Z149,Z149⟩,Z929,(R u37 Z1960 37),(R (R Z2832 u53 53) u63 63)⟩,⟨Z402,(R u85 Z1158 85),(R (R Z2192 u41 41) u44 44),(R Z3209 u122 122)⟩,⟨(R u91 Z541 91),(R (R u91 Z1391 91) u123 123),Z2377,Z3488⟩,⟨Z705,(R u36 Z1723 36),Z2577,Z3756⟩⟩,⟨⟨Z179,(R u91 Z982 91),Z2011,(R Z2881 u64 64)⟩,⟨Z455,(R u32 Z1199 32),(R (R Z2274 u100 100) u124 124),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z565,(R u85 Z1488 85),(R u127 Z2414 127),Z3524⟩,⟨(R Z747 u16 16),(R u36 Z1771 36),(R Z2644 u123 123),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,Z763,Z1808,(R u36 Z2650 36)⟩,⟨(R Z191 u100 100),(R Z1013 u28 28),(R u36 Z2022 36),Z2886⟩,⟨Z465,Z1214,(R u37 Z2291 37),(R (R Z3316 u96 96) u124 124)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1501 32),(R u127 Z2420 127),Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,Z818,(R u37 Z1879 37),(R (R Z2699 u100 100) u124 124)⟩,⟨Z300,(R u85 Z1066 85),(R Z2060 u100 100),(R u121 Z2942 121)⟩,⟨Z491,Z1288,Z2340,Z3352⟩,⟨Z617,Z1544,Z2464,Z3653⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3959,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z906 u17 17),(R u101 Z1934 101),Z2795⟩,⟨(R Z352 u69 69),(R u85 Z1111 85),(R (R Z2143 u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z510,(R u91 Z1368 91),Z2365,Z3434⟩,⟨(R Z668 u69 69),(R u127 (R u91 Z1597 91) 127),Z2485,Z3713⟩⟩,⟨⟨⟨Z155,(R (R Z4130 u60 60) u124 124),Z155,Z155⟩,Z936,Z1983,(R u127 Z2841 127)⟩,⟨(R u1 Z417 1),(R u85 Z1169 85),(R Z2217 u123 123),(R u127 Z3245 127)⟩,⟨(R u91 Z546 91),(R u91 Z1428 91),Z2386,Z3505⟩,⟨Z719,(R Z1737 u33 33),(R Z2591 u122 122),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,Z773,(R (R Z1813 u97 97) u100 100),(R u36 Z2657 36)⟩,⟨(R Z270 u5 5),Z1026,(R u36 Z2029 36),Z2893⟩,⟨Z472,Z1221,(R u101 Z2311 101),Z3321⟩,⟨Z596,(R u32 Z1512 32),Z2426,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3907,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z827 u96 96),(R u101 Z1895 101),Z2767⟩,⟨(R Z323 u5 5),(R u21 Z1078 21),(R u121 Z2096 121),(R u59 (R u57 Z3013 57) 59)⟩,⟨Z497,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2344,Z3388⟩,⟨(R Z639 u5 5),(R Z1548 u96 96),Z2469,Z3660⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4017,(R u65 Z126 65),(R u65 Z126 65)⟩,Z922,(R u101 Z1938 101),Z2799⟩,⟨(R Z378 u16 16),(R u21 Z1130 21),(R Z2166 u122 122),Z3192⟩,⟨Z517,(R u91 Z1373 91),Z2369,Z3447⟩,⟨Z690,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3742⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4151 u60 60) u124 124),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u91 Z967 91),(R u101 Z1988 101),Z2851⟩,⟨(R u65 Z440 65),Z1182,(R Z2222 u123 123),(R u127 Z3252 127)⟩,⟨Z551,(R u21 Z1449 21),Z2395,Z3512⟩,⟨Z723,Z1758,Z2613,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,Z804,(R (R u36 Z1839 36) u44 44),(R u36 Z2666 36)⟩,⟨Z287,Z1039,Z2046,Z2906⟩,⟨Z476,(R Z1232 u96 96),(R u101 Z2322 101),Z3327⟩,⟨Z609,(R u32 Z1516 32),Z2435,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3929,(R u1 Z91 1),(R u1 Z91 1)⟩,Z894,(R u37 Z1908 37),(R Z2776 u53 53)⟩,⟨Z334,(R u21 Z1086 21),(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨Z501,Z1325,Z2351,Z3408⟩,⟨Z648,Z1553,Z2475,Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,Z926,Z1957,Z2806⟩,⟨Z396,(R u21 Z1142 21),Z2170,(R Z3205 u122 122)⟩,⟨Z530,(R u91 Z1384 91),Z2373,Z3458⟩,⟨Z698,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2563 u49 49) u58 58),Z3749⟩⟩,⟨⟨Z173,Z972,(R u101 Z1998 101),Z2872⟩,⟨(R u65 Z447 65),(R u32 Z1191 32),Z2262,(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u91 Z557 91),(R u85 Z1481 85),(R u127 Z2411 127),Z3519⟩,⟨Z742,(R (R Z1762 u97 97) u100 100),Z2639,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,Z810,(R (R u36 Z1843 36) u44 44),Z2686⟩,⟨Z293,(R u21 Z1046 21),Z2053,Z2911⟩,⟨Z484,(R u121 Z1268 121),Z2332,Z3337⟩,⟨Z613,Z1532,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3950,(R u1 Z103 1),(R u1 Z103 1)⟩,Z899,(R u37 Z1913 37),Z2791⟩,⟨Z344,(R u85 Z1107 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3158⟩,⟨Z505,(R Z1337 u122 122),Z2358,Z3425⟩,⟨Z657,(R u91 Z1591 91),Z2480,Z3707⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4115,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z930 u81 81),(R u37 Z1962 37),(R u127 Z2837 127)⟩,⟨Z403,(R u85 Z1159 85),Z2201,(R Z3210 u122 122)⟩,⟨Z542,(R (R u91 Z1392 91) u123 123),Z2379,Z3491⟩,⟨Z709,(R u36 Z1724 36),Z2583,Z3758⟩⟩,⟨⟨Z181,(R Z985 u81 81),(R u36 Z2016 36),Z2882⟩,⟨Z459,(R u32 Z1200 32),(R (R Z2275 u100 100) u124 124),(R u127 Z3292 127)⟩,⟨(R (R Z586 u16 16) u28 28),(R u85 Z1490 85),Z2415,Z3525⟩,⟨(R Z748 u16 16),(R u36 Z1773 36),(R Z2645 u123 123),Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
