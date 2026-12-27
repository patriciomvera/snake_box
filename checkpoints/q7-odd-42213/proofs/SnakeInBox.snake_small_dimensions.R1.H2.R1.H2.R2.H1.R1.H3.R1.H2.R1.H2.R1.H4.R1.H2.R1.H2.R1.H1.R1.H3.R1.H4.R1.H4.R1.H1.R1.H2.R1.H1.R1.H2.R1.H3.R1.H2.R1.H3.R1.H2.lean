import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12885426211) (lf 155653) (lf 155653)) (lf 97318121808009) (lf 56630687948871) (lf 1958123)) (node (node (lf 86321394720901) (lf 116561118134336) (lf 86321394720901) (lf 86321394720901)) (lf 3288719401) (lf 16040714439) (lf 1859763)) (node (lf 5838659591) (lf 1107989974220062870) (lf 14967070875) (lf 69827176546366)) (node (lf 1351843) (lf 4228341815) (lf 8634112179769926238370) (lf 3211591))) (node (node (node (lf 4630585349) (lf 1925155) (lf 4630585349) (lf 4630585349)) (lf 1925293) (lf 15638012103) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 15436636262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 5839151123) (lf 16980549813)) (node (lf 1319049) (lf 1548349) (lf 8389369885) (lf 3162371)) (node (lf 95119098552453) (lf 1581121) (lf 9003074083391570215076) (lf 3309933))) (node (node (node (lf 4764803079) (lf 126455112319016) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 1695939) (lf 7449976913)) (node (node (lf 7748434236364146507923) (lf 117661971955796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 14832804037) (lf 8523833403)) (node (lf 6936696433977169445004) (lf 68723570745373) (lf 1135028616360984732) (lf 3277083)) (node (lf 56627600613383) (lf 141300197728433) (lf 131407143297191) (lf 100065222246416))) (node (node (node (lf 9731907719) (lf 139650057355316) (lf 9731907719) (lf 9731907719)) (lf 7449600047) (lf 13758931085) (lf 811059)) (node (node (lf 10537312389) (lf 138553766936676) (lf 10537312389) (lf 10537312389)) (lf 9002857884217955877012) (lf 122609976533143) (lf 141304224768189)) (node (lf 4362346513) (lf 103915996946589) (lf 140202699612375) (lf 3178801)) (node (lf 127005875298439) (lf 1859779) (lf 7047258153) (lf 13087506460)))) (node (node (node (node (lf 1204357) (lf 1597603) (lf 1204357) (lf 1204357)) (lf 1044931881915957412) (lf 127007486189767) (lf 8389501029)) (node (node (lf 918828891648401540) (lf 12885778496) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055115281) (lf 16040714383) (lf 1024117)) (node (lf 14429642899) (lf 4094124083) (lf 1810525) (lf 141304358756543)) (node (lf 1351717) (lf 69823216672815) (lf 59930162274341) (lf 3162443))) (node (node (node (lf 9463472261) (lf 16912769148) (lf 9463472261) (lf 9463472261)) (lf 1925307) (lf 15638077641) (lf 8523735119)) (node (node (lf 7674638256168252833928) (lf 16912449603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 14430134419) (lf 1135041811574325428)) (node (lf 102814874558611) (lf 33539064504349) (lf 105181121517887267174711324) (lf 3252619)) (node (lf 125905424130181) (lf 35738221944865) (lf 57731273252903) (lf 3342703))) (node (node (node (lf 9597689991) (lf 139649252048936) (lf 9597689991) (lf 9597689991)) (lf 15906349229) (lf 1925339) (lf 60480388137040)) (node (node (lf 46732801122323) (lf 15772319828) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 47834326425623) (lf 16980599003)) (node (lf 4228128795) (lf 106115557187765) (lf 778331) (lf 3309861)) (node (lf 88858040197222780681601030) (lf 1153027620231151792) (lf 9076843046387410583718) (lf 116557896908816))) (node (node (node (lf 9731907717) (lf 13423263798) (lf 9731907717) (lf 9731907717)) (lf 11879702671) (lf 1695823) (lf 2056437)) (node (node (lf 14295408773) (lf 138553901154406) (lf 14295408773) (lf 14295408773)) (lf 34638307581975) (lf 1761481) (lf 141304224522429)) (node (lf 4362346525) (lf 7084401006900703232156) (lf 6376103969) (lf 3195197)) (node (lf 1384489) (lf 11953868503918561476612) (lf 128108608430249) (lf 125354795368476)))) (node (node (node (node (lf 1335431) (lf 14228414548) (lf 1335431) (lf 1335431)) (lf 385069) (lf 118211393151111) (lf 8389500973)) (node (node (lf 9961593105863934074886) (lf 1638467) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4362477609) (lf 663569) (lf 8389566565)) (node (lf 118209782145171) (lf 8254873627) (lf 68725718605909) (lf 9445881521099733975230)) (node (lf 55528894308389) (lf 140200686117051) (lf 4280131071041755185188) (lf 3293515))) (node (node (node (lf 11074117765) (lf 100066832859176) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 745551) (lf 110621361574202983892762670)) (node (node (lf 1812127763) (lf 14228717652) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 51132995624981) (lf 16577781975)) (node (lf 119859250946194) (lf 35738221977629) (lf 139103053717709) (lf 3350935)) (node (lf 6641602578041397330052) (lf 35738154827808) (lf 495453140528414790) (lf 3277179))) (node (node (node (lf 11208351879) (lf 13423247412) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 6241787981) (lf 1007733)) (node (node (lf 46732801122309) (lf 126458199326806) (lf 46732801122309) (lf 46732801122309)) (lf 522450545680990228) (lf 47834259308566) (lf 2072701)) (node (lf 4228079639) (lf 139100906021045) (lf 8523604047) (lf 3309863)) (node (lf 96218610196615) (lf 1153027620096835744) (lf 7047274597) (lf 138548129792016))) (node (node (node (lf 13490004101) (lf 126456051843126) (lf 13490004101) (lf 13490004101)) (lf 16040452263) (lf 6375989319) (lf 2056439)) (node (node (lf 117110136348821) (lf 17046683755) (lf 117110136348821) (lf 117110136348821)) (lf 34088551759894) (lf 6376104027) (lf 9445872513899808129212)) (node (lf 106113677893777) (lf 4362592315) (lf 51683221176352) (lf 3350935)) (node (lf 468396903785332744) (lf 125907571875973) (lf 128108541313192) (lf 138548935098396)))) (node (node (node (node (lf 873787397950718084) (lf 15302156388) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609442) (lf 8486430125394151096454) (lf 139104127590573)) (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 5839167571) (lf 7852564533)) (node (lf 1237129) (lf 16845873339) (lf 8389369941) (lf 141304359002305)) (node (lf 88253503491431971867082756) (lf 140200551866551) (lf 9003074085041039229124) (lf 3162467))) (node (node (node (lf 13221798021) (lf 13423149096) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 1695949) (lf 140203773255855)) (node (node (lf 10403111059) (lf 1638507) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 522464291522641940) (lf 8523849851)) (node (lf 51129505521685) (lf 68723839311901) (lf 1135028616763703500) (lf 3326217)) (node (lf 30239724216359) (lf 106115691323553) (lf 131407277777095) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 7315628109) (lf 1007715)) (node (node (lf 12147925139) (lf 139652339056726) (lf 12147925139) (lf 12147925139)) (lf 846776247694688404) (lf 14967038103) (lf 563017031416119356)) (node (lf 423372451980951566) (lf 139101174472885) (lf 8523604059) (lf 3244331)) (node (lf 127004935774343) (lf 811075) (lf 7047274537) (lf 92369446043676))) (node (node (node (lf 110512261177481) (lf 139650191573046) (lf 110512261177481) (lf 110512261177481)) (lf 8781505959783715618958) (lf 14027448519) (lf 2056419)) (node (lf 3691175955) (lf 855784546461073558) (lf 4501428942933745877018) (lf 69827243663455)) (node (lf 303139) (lf 69823350956087) (lf 1859683) (lf 3260741)) (node (lf 128104447402149) (lf 7822338331541218279556) (lf 909419) (lf 12080021539))))) (node (node (node (node (node (lf 286739) (lf 12886237248) (lf 286739) (lf 286739)) (lf 128104984289445) (lf 56630687883271) (lf 1925347)) (node (node (lf 95117487743109) (lf 117660629778496) (lf 95117487743109) (lf 95117487743109)) (lf 35737416622097) (lf 13893165199) (lf 1728691)) (node (lf 5838921751) (lf 9076653868811560468630) (lf 14698569883) (lf 69827176415294)) (node (lf 1368227) (lf 69823216705591) (lf 1876069) (lf 3227975))) (node (node (node (lf 2483200005) (lf 1335403) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 128106595147913) (lf 8523735143)) (node (node (lf 7674638247921714299016) (lf 876611) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 14698586323) (lf 16443547861)) (node (lf 87970997764232) (lf 35738222026805) (lf 68725718556749) (lf 3187075)) (node (lf 125905692598437) (lf 35738356260913) (lf 9003074085041038983332) (lf 3342701))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 1794255) (lf 7449976881)) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 9003002017000365523092) (lf 8255135803)) (node (lf 8117288054694580748428) (lf 95507501207548606221221916) (lf 1826911) (lf 3326235)) (node (lf 56628540203047) (lf 141300197728417) (lf 9076870068535266394310) (lf 105562780467216))) (node (node (node (lf 11342520455) (lf 105565330604086) (lf 11342520455) (lf 11342520455)) (lf 4058562945784431820814) (lf 15906611405) (lf 679987)) (node (node (lf 12147990677) (lf 139653278580836) (lf 12147990677) (lf 12147990677)) (lf 1098981675319459988) (lf 9076798001593970114710) (lf 139105067180221)) (node (lf 270353) (lf 139100905971885) (lf 140202699579599) (lf 3326257)) (node (lf 6715398561535624495238) (lf 1613893) (lf 860201) (lf 13423050780)))) (node (node (node (node (lf 1335429) (lf 1638435) (lf 1335429) (lf 1335429)) (lf 1044928033423917192) (lf 127008023060679) (lf 7315693645)) (node (node (lf 918828892453732493) (lf 15772155968) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288703017) (lf 1712209) (lf 958565)) (node (lf 12282159239) (lf 8254890043) (lf 6241869909) (lf 140204578824383)) (node (lf 29140078370853) (lf 8523341879) (lf 4280131071041755430980) (lf 3195211))) (node (node (node (lf 10000343173) (lf 17046683683) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430754) (lf 15638012041) (lf 8523735087)) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 14698569875) (lf 17114783975)) (node (lf 102265051635858) (lf 68723570860085) (lf 139103053766869) (lf 3260675)) (node (lf 99517413499013) (lf 35738289143856) (lf 61029808365607) (lf 3252619))) (node (node (node (lf 10134560903) (lf 100067638165556) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 1053962173398220994) (lf 60480388137008)) (node (node (lf 29139004465157) (lf 138552693194836) (lf 29139004465157) (lf 29139004465157)) (lf 33538661720085) (lf 52232641372183) (lf 16980598971)) (node (lf 4228128791) (lf 106115557187741) (lf 6376054863) (lf 3326245)) (node (lf 88859811084653856798556166) (lf 1153027620231151776) (lf 9076870068535266164902) (lf 117657408552976))) (node (node (node (lf 92918464454789) (lf 116560447045686) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 5436465223) (lf 2007267)) (node (node (lf 14295670933) (lf 139653412798566) (lf 14295670933) (lf 14295670933)) (lf 34088551858214) (lf 1745097) (lf 9445872513900345131228)) (node (lf 4362346513) (lf 9298023808194401632412) (lf 6376005665) (lf 3244349)) (node (lf 26940786663461) (lf 11953940561512599404548) (lf 128108474212521) (lf 126454307012636)))) (node (node (node (node (lf 1597575) (lf 14362001443) (lf 1597575) (lf 1597575)) (lf 483373) (lf 127008023044231) (lf 68726792429645)) (node (node (lf 113809185431687) (lf 1638595) (lf 113809185431687) (lf 113809185431687)) (lf 3288670225) (lf 114912858284177) (lf 8389566549)) (node (lf 118209782145159) (lf 4501284810151336230938) (lf 51133398294557) (lf 9445881521099197104318)) (node (lf 55528088969221) (lf 106115691372719) (lf 128108474425509) (lf 3342667))) (node (node (node (lf 13221601413) (lf 105564391079976) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 876623) (lf 140203773452495)) (node (node (lf 3422740499) (lf 14362935382) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 51132995510293) (lf 16577781943)) (node (lf 1286173) (lf 68723839311925) (lf 121510330736797) (lf 3178761)) (node (lf 8412490009117514285188) (lf 106115691421873) (lf 495453140528414758) (lf 3309947))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 7315529805) (lf 958563)) (node (node (lf 10182836931262867980292) (lf 14362173526) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 522446697188851732) (lf 51682885550102) (lf 68727732019261)) (node (lf 6375563287) (lf 139100906021021) (lf 778319) (lf 3326247)) (node (lf 127005338443943) (lf 565315) (lf 7047274597) (lf 139647641436176))) (node (node (node (lf 110512261111941) (lf 12214689846) (lf 110512261111941) (lf 110512261111941)) (lf 12819226767) (lf 7449731143) (lf 2023651)) (node (node (lf 117110136283269) (lf 17047576702) (lf 117110136283269) (lf 117110136283269)) (lf 279253416822489110) (lf 6241869907) (lf 9335178535360133824700)) (node (lf 12953329809) (lf 69823350956091) (lf 6308986912) (lf 3178821)) (node (lf 468400752277372936) (lf 125908377247941) (lf 128108407095464) (lf 139648446742556)))) (node (node (node (node (lf 1089541) (lf 15435874339) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 13490512069) (lf 139104127393965)) (node (node (lf 44533509398543) (lf 14362894422) (lf 44533509398543) (lf 44533509398543)) (lf 106114751783057) (lf 6107603027) (lf 7852433461)) (node (lf 10805747849) (lf 12819325083) (lf 6241820701) (lf 17249059068)) (node (lf 88255274378863047984037892) (lf 140200551833775) (lf 9003074085041039229092) (lf 3309923))) (node (node (node (lf 7231862348606289805445) (lf 116559507521576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 1679555) (lf 1076488969238724782)) (node (node (lf 12013723795) (lf 1925320) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 522468140014665748) (lf 8389615707)) (node (lf 51131384569877) (lf 33538661785629) (lf 995415378645057692) (lf 3293455)) (node (lf 56628003282983) (lf 141300197744817) (lf 131407277777063) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 12080472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3154436111) (lf 15906513101) (lf 1007699)) (node (node (lf 14295408787) (lf 126459138850916) (lf 14295408787) (lf 14295408787)) (lf 1098981675319574692) (lf 16577650887) (lf 563017031415988284)) (node (lf 1318945) (lf 106115557073053) (lf 69825364418639) (lf 3260715)) (node (lf 100617059360903) (lf 1614019) (lf 7047274537) (lf 98966515908636))) (node (node (node (lf 13490266249) (lf 12885450816) (lf 13490266249) (lf 13490266249)) (lf 1450033) (lf 16040730831) (lf 2056403)) (node (lf 5838659603) (lf 1107989974220161190) (lf 14967087323) (lf 69827243532351)) (node (lf 319523) (lf 4362592303) (lf 6913040483) (lf 3293509)) (node (lf 97318121824393) (lf 8412634141899923931268) (lf 876643) (lf 12080930868))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 548899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447385737) (lf 12027664488512300269574) (lf 2056427)) (node (node (lf 95118293082253) (lf 125357211287616) (lf 95118293082253) (lf 95118293082253)) (lf 4362477615) (lf 16040845519) (lf 9224480056518695862450)) (node (lf 47832446984199) (lf 1531963) (lf 16846119067) (lf 69826371108926)) (node (lf 1466531) (lf 8523341883) (lf 55531981545509) (lf 3293511))) (node (node (node (lf 4630683653) (lf 1925283) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 15638012101) (lf 7449927759)) (node (node (lf 7674638256168252850316) (lf 1925187) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 864788446912544936) (lf 14295916691) (lf 16443547829)) (node (lf 3959660571) (lf 35738222026781) (lf 68725718556701) (lf 3195139)) (node (lf 99517145063557) (lf 35738356260897) (lf 1892455) (lf 3285391))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 1925327) (lf 7449747505)) (node (node (lf 29139004465171) (lf 126458065109076) (lf 29139004465171) (lf 29139004465171)) (lf 33538661834789) (lf 1761367) (lf 114248139091603012690067514)) (node (lf 8117414157133615939732) (lf 95509714830349899919622172) (lf 6376087639) (lf 3178789)) (node (lf 56628003266567) (lf 141300197630113) (lf 9076870068535266394278) (lf 13087408144))) (node (node (node (lf 13490004103) (lf 12214362166) (lf 13490004103) (lf 13490004103)) (lf 11879702695) (lf 14832738445) (lf 549502932790951986)) (node (node (lf 14295474325) (lf 15435915366) (lf 14295474325) (lf 14295474325)) (lf 1499191) (lf 14430150857) (lf 141304224653533)) (node (lf 532513) (lf 139100905971869) (lf 122610177982670) (lf 3309875)) (node (lf 8486285992611741450374) (lf 55531042086981) (lf 128108608659657) (lf 116558702215196)))) (node (node (node (node (lf 1597573) (lf 1638563) (lf 1597573) (lf 1597573)) (lf 1044931881915957384) (lf 127007083520135) (lf 7315693613)) (node (node (lf 918828892453707908) (lf 138551351017536) (lf 918828892453707908) (lf 918828892453707908)) (lf 4362477613) (lf 663631) (lf 958549)) (node (lf 14429642887) (lf 4228341811) (lf 8389369947) (lf 9445881521099734106334)) (node (lf 55528357437477) (lf 8523341871) (lf 4280131071041755430948) (lf 3244363))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 8560226109437932765320) (lf 69826438291535)) (node (node (lf 1543675923) (lf 17046683715) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 8043744303020015894674) (lf 17114783959)) (node (lf 119857237680274) (lf 68723570860061) (lf 121510733455517) (lf 3293443)) (node (lf 125906229502117) (lf 35738289143840) (lf 56631493189671) (lf 3187075))) (node (node (node (lf 11208302727) (lf 105565196386356) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 1679437) (lf 60480119504944)) (node (node (lf 46731190509573) (lf 139652204838996) (lf 46731190509573) (lf 46731190509573)) (lf 270245118056103956) (lf 51682885648454) (lf 17114816731)) (node (lf 6375612439) (lf 139101174472891) (lf 8523604055) (lf 3211559)) (node (lf 88859811120685952352403462) (lf 9445602264933595480224) (lf 9076870067985174806694) (lf 125353990062096))) (node (node (node (lf 110510650499205) (lf 117659958689846) (lf 110510650499205) (lf 110510650499205)) (lf 12819226791) (lf 6376005711) (lf 2007251)) (node (node (lf 99516339626117) (lf 16912449643) (lf 99516339626117) (lf 99516339626117)) (lf 34088551858198) (lf 14363033800) (lf 9445872513900345131196)) (node (lf 10805813393) (lf 1564735) (lf 6241787937) (lf 3277117)) (node (lf 22542605918217) (lf 125907840344261) (lf 128108541542600) (lf 10469859356)))) (node (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (lf 483375) (lf 8486466157489772093634) (lf 110016824868412175078228012)) (node (node (lf 113811198713999) (lf 14227767363) (lf 113811198713999) (lf 113811198713999)) (lf 4362477585) (lf 114912791199944) (lf 8389566517)) (node (lf 963870385950048390) (lf 12819341499) (lf 68725718605853) (lf 9445881518900173848766)) (node (lf 55528894341157) (lf 140200686117047) (lf 128108474179749) (lf 3277149))) (node (node (node (lf 11074183301) (lf 11274838056) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 876635) (lf 140203773452463)) (node (node (lf 10134659219) (lf 15302459492) (lf 10134659219) (lf 10134659219)) (lf 92484965266054652776169490) (lf 522468140014780484) (lf 16577650871)) (node (lf 18143888236565) (lf 35738221912093) (lf 139103053717661) (lf 3211529)) (node (lf 8412526040113556504708) (lf 106115691421857) (lf 468430992672604198) (lf 3342715))) (node (node (node (lf 11208417415) (lf 117659824472116) (lf 11208417415) (lf 11208417415)) (lf 3288719375) (lf 6241755205) (lf 958547)) (node (node (lf 10182981046450943836164) (lf 15772336214) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 522450545680875540) (lf 14430134471) (lf 68726792364093)) (node (lf 6375858199) (lf 106115557138605) (lf 1040479) (lf 3162411)) (node (lf 100616656707719) (lf 581699) (lf 57731273498665) (lf 10469269532))) (node (node (node (lf 11342585993) (lf 15772074038) (lf 11342585993) (lf 11342585993)) (lf 16040583343) (lf 5302181903) (lf 2023635)) (node (node (lf 7822230220957683957892) (lf 139654889193596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 100617327796375) (lf 8255152219) (lf 9445872510601273245884)) (node (lf 105563922071696) (lf 35738356211759) (lf 6308888608) (lf 3195205)) (node (lf 468400752277356552) (lf 125907840311429) (lf 1925227) (lf 11274616867)))) (node (node (node (node (lf 1409359877) (lf 15436374118) (lf 1409359877) (lf 1409359877)) (lf 1417379) (lf 110514274869385) (lf 1067481769849749676)) (node (node (lf 26940249612297) (lf 15301640259) (lf 26940249612297) (lf 26940249612297)) (lf 106114751766697) (lf 5704933395) (lf 16980549861)) (node (lf 1319061) (lf 16845889723) (lf 8389369933) (lf 17249059008)) (node (lf 88255274414894044026257412) (lf 1144019871287689390) (lf 8707908163813707907236) (lf 3342691))) (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 1794253) (lf 1144045712696787118)) (node (node (lf 14161207443) (lf 16913072252) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 14295916693) (lf 8389615675)) (node (lf 2213753419977885646860) (lf 68723570810925) (lf 1135028616763703452) (lf 3178773)) (node (lf 30239321546759) (lf 141300197744801) (lf 128108608413863) (lf 92368640737296))) (node (node (node (lf 1122313) (lf 15772057652) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 14832738501) (lf 1007667)) (node (node (lf 99516339626131) (lf 15301697636) (lf 99516339626131) (lf 99516339626131)) (lf 1098981675319574676) (lf 14430036119) (lf 563017030879117372)) (node (lf 4362346525) (lf 139101174472877) (lf 8523604055) (lf 3309867)) (node (lf 127005875364007) (lf 1630403) (lf 860261) (lf 100066027552796))) (node (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (lf 35737416622121) (lf 14027448463) (lf 2056371)) (node (lf 47832446984211) (lf 1107989974220161174) (lf 14832853147) (lf 69826438225983)) (node (lf 417827) (lf 69823350956079) (lf 106993846205060452603936802) (lf 3342661)) (node (lf 128104984289447) (lf 8412670172895966150788) (lf 1007723) (lf 12214255651))))) (node (node (node (node (node (lf 1106053) (lf 1597475) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 12027736546106338197510) (lf 1941613)) (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605737) (lf 14966972559) (lf 2007157)) (node (lf 12282159251) (lf 4228358203) (lf 9224371956933029675162) (lf 141304358887615)) (node (lf 1859747) (lf 4228309039) (lf 59930430971973) (lf 3342663))) (node (node (node (lf 4630814725) (lf 16912449571) (lf 4630814725) (lf 4630814725)) (lf 1532067) (lf 13490495625) (lf 7449927727)) (node (node (lf 7674638256168252850312) (lf 1925315) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 797232803100295312) (lf 14698602707) (lf 16443416757)) (node (lf 10404369013426366930962) (lf 68723839311931) (lf 68725718491165) (lf 3227907)) (node (lf 125906229469349) (lf 35738356162593) (lf 61029942616135) (lf 3309935))) (node (node (node (lf 4765048839) (lf 138549740404776) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 1794243) (lf 7315529777)) (node (node (lf 46731190509587) (lf 14227955796) (lf 46731190509587) (lf 46731190509587)) (lf 33538661834773) (lf 52232641470487) (lf 17114833147)) (node (lf 8117414157133615890572) (lf 95509714816837451367415836) (lf 8523604059) (lf 3227941)) (node (lf 56628540137479) (lf 869299194305052832) (lf 8781695141208057757862) (lf 13422952464))) (node (node (node (lf 110512261111943) (lf 13087719478) (lf 110512261111943) (lf 110512261111943)) (lf 12819243183) (lf 15906480269) (lf 2023669)) (node (node (lf 12147925125) (lf 15772467302) (lf 12147925125) (lf 12147925125)) (lf 30239992635415) (lf 1761493) (lf 141304224653501)) (node (lf 2214830097) (lf 139100905906333) (lf 6376104017) (lf 3178813)) (node (lf 8486322024707295297670) (lf 55531042021381) (lf 128108608659625) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 14227767331) (lf 1204359) (lf 1204359)) (lf 1044931881915941000) (lf 127008023109831) (lf 8389501005)) (node (node (lf 1171471) (lf 139650862661696) (lf 1171471) (lf 1171471)) (lf 35737416572945) (lf 663629) (lf 958517)) (node (lf 14429905047) (lf 8254906427) (lf 6241869853) (lf 9445881521099734106302)) (node (lf 29139809902597) (lf 106115691405495) (lf 4280113054993776934948) (lf 3260747))) (node (node (node (lf 10000375941) (lf 98967321215016) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 647245) (lf 69826438291503)) (node (node (lf 3422724115) (lf 17047249022) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 1744981) (lf 17114783927)) (node (lf 119859250954395) (lf 35738221977645) (lf 139103053766813) (lf 3326211)) (node (lf 125906229436549) (lf 35738289045536) (lf 61029808136231) (lf 3219847))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 5436448837) (lf 59380607877168)) (node (node (lf 46732801187861) (lf 125358687682646) (lf 46732801187861) (lf 46732801187861)) (lf 522450545680990244) (lf 51682885648406) (lf 17114816699)) (node (lf 6375858209) (lf 103916399665309) (lf 778327) (lf 3227943)) (node (lf 100617059377319) (lf 1153027620231053472) (lf 1908841) (lf 15771762704))) (node (node (node (lf 11342520453) (lf 125356540198966) (lf 11342520453) (lf 11342520453)) (lf 11745419407) (lf 7449747535) (lf 2007219)) (node (node (lf 117108525670533) (lf 16913358972) (lf 117108525670533) (lf 117108525670533)) (lf 30239925518358) (lf 1794139) (lf 9445872513900345000124)) (node (lf 12953329821) (lf 35738356244535) (lf 6308986960) (lf 3326269)) (node (lf 468400752277372964) (lf 125908377215173) (lf 128108541542568) (lf 15771861020)))) (node (node (node (node (lf 1597587) (lf 15301640227) (lf 1597587) (lf 1597587)) (lf 483363) (lf 7896134315035445444742) (lf 139104127590605)) (node (node (lf 113261375774854) (lf 14228676692) (lf 113261375774854) (lf 113261375774854)) (lf 91880723694654925561987088) (lf 1728595) (lf 7852564565)) (node (lf 1237141) (lf 12685107355) (lf 6241820749) (lf 9408965512754617893054)) (node (lf 55528894275589) (lf 140200686117039) (lf 130307497435301) (lf 3318163))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 12175328519692063703106) (lf 131407143362735)) (node (node (lf 14161191059) (lf 15436677222) (lf 14161191059) (lf 14161191059)) (lf 12282405043) (lf 522468140014780436) (lf 2056315)) (node (lf 33537051025429) (lf 68723839311917) (lf 139103053652125) (lf 3293449)) (node (lf 1368103) (lf 141300197744829) (lf 495453140528185382) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 125356405981236) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 7315497029) (lf 958515)) (node (node (lf 10537312403) (lf 138552827412566) (lf 10537312403) (lf 10537312403)) (lf 103915996881045) (lf 14967038151) (lf 563017031416119388)) (node (lf 423372451980984334) (lf 106115557138589) (lf 69825364451415) (lf 3195179)) (node (lf 127005875314855) (lf 680003) (lf 860263) (lf 10940022812))) (node (node (node (lf 13490069641) (lf 138550679928886) (lf 13490069641) (lf 13490069641)) (lf 16040452239) (lf 7449862223) (lf 2023603)) (node (lf 1237015) (lf 105015642742935) (lf 6241869851) (lf 2089087)) (node (lf 1335331) (lf 4362592311) (lf 6174670880) (lf 3227973)) (node (lf 97318121824421) (lf 125908377182341) (lf 893035) (lf 11275624488)))) (node (node (node (node (lf 2483101701) (lf 876579) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 14027399367) (lf 1135037413930401964)) (node (node (lf 6493974569610265067656) (lf 15302418532) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318390276241) (lf 6107619411) (lf 16980549845)) (node (lf 1220745) (lf 9224227824150620029082) (lf 6241755165) (lf 17249042624)) (node (lf 99517413531813) (lf 1144019321196298414) (lf 9003056068993060733092) (lf 3178861))) (node (node (node (lf 2617319431) (lf 125355600674856) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 1925325) (lf 7449976937)) (node (node (lf 14161240211) (lf 17047289982) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 117112149942421) (lf 8523833435)) (node (lf 3394345040695296950284) (lf 68723570810909) (lf 1135028616763637916) (lf 3244315)) (node (lf 56628540153895) (lf 106115557105825) (lf 131407143526599) (lf 98965710602256))) (node (node (node (lf 1188959098322862084) (lf 138550545711156) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4228243471) (lf 15906480325) (lf 811091)) (node (node (lf 117110136283283) (lf 15772450916) (lf 117110136283283) (lf 117110136283283)) (lf 1098977826827436180) (lf 16577650839) (lf 563013732344234044)) (node (lf 270365) (lf 139101174472861) (lf 8523604047) (lf 3326251)) (node (lf 127005338427527) (lf 1728707) (lf 7047258153) (lf 105563585773596))) (node (node (node (lf 24740957888517) (lf 13423345728) (lf 24740957888517) (lf 24740957888517)) (lf 26941189333009) (lf 14966972615) (lf 1859795)) (node (lf 3691175943) (lf 1107986125593821334) (lf 14967070931) (lf 69827176546398)) (node (lf 811043) (lf 8523358271) (lf 15504023779) (lf 3162439)) (node (lf 128104447402121) (lf 1630279) (lf 1941739) (lf 12215148598))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeb2362c5fd0d89 0x152c26648f786ee 0x175c43848f98802 0xbe433b830091f7) (w 0xb6433782e285f3 0xc0615b82fc85b3 0x23f607681a505b1 0xe2c47fc6b90e05)) (q (w 0x240e24c84ce9203 0x241612182450281 0x241e36b865b0969 0x24261c883970455) (w 0x10b2485c65b0e05 0x19a4378490d8bd2 0xd5c16e46f18dea 0x243e2aa89008deb))) (q (q (w 0x16762ce866b0b45 0x8641c481b905d5 0x1ca43a287590336 0x1439087270e46) (w 0x19dc34085c48b47 0x244631187008e8b 0x50c0a383170261 0x1c0c32e82ec8287)) (q (w 0x244e33184ce862f 0x40c48ac2ab05d9 0x1a7c36386ea922f 0x246e24c84b69233) (w 0x134248ec6b90db5 0x248624c891f8206 0x214a491c57b0b61 0x1bba492c85109d6)))) (q (q (q (w 0x1a84493c6c70e32 0x175c326492986b2 0x21fc27588809257 0x24be35c86fe925b) (w 0x1bfa498c2ab05a5 0x15342ba49338cb6 0x12ee34684ba926b 0x8aa49bc6c70dd9)) (q (w 0x6040cf81a711be 0x21a4275886a9273 0x24f61bc87029277 0x24fe3ed80eb0fc9) (w 0x8aa4a0c67705b9 0x1a3c4984943853a 0x97c12d82ea9263 0x25161b683ae84bf))) (q (q (w 0xb324a3c6e50b31 0x2142166c2d50cae 0x21aa16ac8b101d6 0xbaa4a4c84b01d6) (w 0x1adc381494b836e 0x1d743cb8790929b 0xb724a7c219086e 0x67c16c49518576)) (q (w 0x25561b682fc92a7 0x255e35083590ddd 0x1d7e10c87310ebd 0xbe24acc6af05f9) (w 0x126425c495b83aa 0x67c48483c892bb 0x19842c7495f86b2 0xd9435086ee92c3))))) (q (q (q (q (w 0x2596365822a92c7 0x24fc07180e510a5 0x259e2a18574927f 0xeba4b4c23b0455) (w 0xd9416e496b86f2 0x25be078869f12db 0x163a1ccc3990455 0x60c10549718af6)) (q (w 0x181c37849738302 0x2576346895c92eb 0xbfa4bbc6bf0e05 0xbfa4bcc6750d06) (w 0x198c25c497b8d5e 0x1d763ae821892fb 0x8324bfc6230e09 0x1baa4c0c5e903b2))) (q (q (w 0x188c2d849838cde 0x83a4c3c57b130b 0x133a4c4c29d033e 0x1ad417f498b9216) (w 0xadc350896c931b 0x42c083801892db 0xf424c7c8af10f2 0x22ca4c8c16f06be)) (q (w 0x1b6a4c9c40f0812 0x1a544cac521067e 0x266630486de932f 0xbaa4cdc3770755) (w 0xfbc2cf499d86f2 0x1a5419f82ce933f 0x268e33182d09343 0x5944d2c37f075d)))) (q (q (q (w 0x26a6363870c934f 0x1d644d5c7ab0e4d 0x91c30f49ad800a 0x8aa4d7c5990b3e) (w 0x1e324d8c35106c6 0x26ae21b80051356 0x1e324d9c2ab059d 0x19642c649b58f56)) (q (w 0x26e62a684cc936f 0x166a4ddc6170b31 0xaac17549bd8c2e 0xd4c1b3822a937f) (w 0x27062aa857486a7 0x302397c7310e5d 0xaf434247318576 0x271632086fe9387))) (q (q (w 0x25b24a8c0dd12a1 0xdb44a640dd81ba 0x271e0c881ee929b 0xaf411549c98bbe) (w 0x3b6076896c9397 0x1b5a4e6c4990999 0x33c25b49cf8d72 0xeba4e8c69b0a36)) (q (w 0x1b3c11549d38522 0x275e19983b093ab 0x1b624ecc6110db1 0x12442ba49db8c86) (w 0x1ca4393800493bb 0x1ca634986da8e4f 0x277e1698663096d 0x1ca24f0c6091169)))))) (q (q (q (q (q (w 0x115c36b49e38666 0x279e13d83ae93cb 0x60c0ee89cb05f9 0x27ae15b82da93d3) (w 0x8624f6c1d30455 0x6b44f549ad935a 0xccc32e82d093df 0x1a124f1c69313c6)) (q (w 0x1d6410c49f18582 0x12dc32d86d68eb3 0x27d632c858a93e7 0x8aa3c6c78d086d) (w 0xd3c11549f78692 0x196c36d434f86c2 0x27224fcc4b506c3 0x25f416949fb8522))) (q (q (w 0x90c16e49fd8d36 0x27fe24887c68487 0x166a500c081028d 0x19743814a038c32) (w 0x1c8c3908004940b 0x1c8e28d84b68e43 0x15ca503c321078d 0x15344e64a098a36)) (q (w 0x283607b84d29417 0x1a124eac60513a9 0xddc1784a0f8956 0x284e363870e9423) (w 0x167a50ac2ab05dd 0x182436b4a1787ee 0x197436d4a198d22 0xaa417e4a1b85a2)))) (q (q (q (w 0x287e06184c2943b 0x288641e854d1091 0x288e34d851b1235 0x288a512c0690141) (w 0x3dc0914a23819e 0xcfc06782d0944f 0xddc4df4a298d2a 0x28b60af85729457)) (q (w 0x28be308833d0db1 0x28c607b805d0245 0x1332519c28f0761 0xd544fb4a358cb6) (w 0x28de31586fe93ef 0x28e62cf845f0b35 0x1c0a51dc6070c95 0x163251ec55d06fe))) (q (q (w 0x29061698a3f8cc2 0x16c2137c26f012d 0xa6c4fb4a438cbe 0x2422522c3cf0796) (w 0xd6437683cb0c32 0xa844844a478d8e 0xb6a524c3cb07a2 0x904376867d0476)) (q (w 0x293631186fe9497 0x8aa527c525096d 0x23bc4fb4a518c6a 0xd6c1154a5386b2) (w 0x15ec2d94a558696 0x1dd63d7877494af 0x296635c85250db5 0x6cc16d4a5b8d26))))) (q (q (q (q (w 0xbfa52ec21f0572 0xb6252fc05700b2 0x120431e4a618312 0x18b4317894e94c7) (w 0x299632f85b48c5b 0x16ca533c57f0b89 0x15744804a698c46 0xf441c98a5494d7)) (q (w 0x19642d84a6d879e 0x99408581e494df 0x29c617d82fd0306 0x1732539c6090db1) (w 0x164253ac62107fe 0x38c16c4a778c12 0x29ee02b85cc94f3 0xb7253ec265079d))) (q (q (w 0x142406186ef0cfa 0xbea53fc4b50972 0x1a2448e4a8183ba 0x299653284d09507) (w 0x16d2542c5091505 0xe3c1154a8787fe 0x2a2e2ae88fe9513 0x2a36357839505f5)) (q (w 0xb62547c3e30b1d 0x170a548c02b005a 0x1a2425b4a938c42 0x22da54ac5250932) (w 0x1a344654a978bb6 0x1540f14a998d12 0x23ba54dc26d05ee 0x188c4624a9d8dda)))) (q (q (q (w 0x25a61338968953f 0x25a2550c04f0b91 0xf4416e82e30572 0x293e3468a4e85c7) (w 0x141a551c623125d 0x1574481412b8256 0x173433c870e8a0f 0x1a0416d4aa58d56)) (q (w 0x1aac2e44aa78cd6 0x19ac34082de9553 0x2ab635885cc9557 0x12557c26b0e1d) (w 0x29f417d472f8e5e 0x141c46a4a7d8726 0xbfa558c0f7021e 0xc541ce4ab383c2))) (q (q (w 0xe661cd8398956b 0x2ade35281af05bd 0xbea55cc6210e1d 0x9b417f4abb84e2) (w 0x2a0255ec2b70602 0x1acc1804a818d66 0xc0455e8ab4957f 0x2b0e284891a9583)) (q (w 0x452121c24305bd 0xbe2562c009000e 0x192a563c1b706da 0xc845304ac98c46) (w 0x2b2e310871694c3 0xc0248ec3391239 0x15ec2da4acd8732 0x2b460d682da959f))))))) (q (q (q (q (q (q (w 0x2b4e30386b70de5 0xb7256ac6b91479 0x2b32560c2b71582 0x1abc1804acd8d5e) (w 0x14404f4ad7872a 0xa4c3e34ad9809a 0x2b7614987cc95b7 0x8aa56fc05505f5)) (q (w 0x2a4a570c35d069a 0x9ac5094a9387fe 0x19f43874ae395c2 0x21dc19c87dc95cb) (w 0x23a419c87ea95cf 0x22f419c87e295d3 0x10dc4da877695d7 0x1bb2576c3eb136b))) (q (q (w 0xb74171867d0bfe 0x1c52171c3590796 0x6ca389c7130ce2 0x9ba38ac031048a) (w 0x60c54d405180a2 0x1c560c0871484df 0x105231dc6010c75 0xf7420c441587ba)) (q (w 0x16061f085808833 0x12b220bc3dd082d 0xf6c1fe44ad87be 0xfe61ed83f887fb) (w 0x78a1fdc3db07f5 0x60c0f341e38306 0x7960c181e483cf 0x187231ec6010c79)))) (q (q (q (w 0x17fc30f461d8bfe 0x6ce0c081b28c3f 0x6d20d8c1810361 0x6044b441b58302) (w 0x298e3008a6292d3 0x185237ac0e30de9 0x5ec0e446158bee 0x7360bd81cc8393)) (q (w 0xad20e5c17b0395 0xf4c1f542b582fa 0x10161ea840487d7 0x662203c3d5080d) (w 0xf4c1f4419982f2 0x18c62fc863087d3 0x66a2bec5fb0af9 0x5e40ce419b82f2))) (q (q (w 0x26060338980833b 0x26f24c7c82d131d 0x1a8c4cf49bd8d3a 0x280e34e8a02933f) (w 0x284250bc6a3142d 0xd8c5254a118206 0x27a635989e89497 0x28b252ec22714b9)) (q (w 0xf045714a9b8a42 0x18b62fc862c95c7 0x291a4afc18112bd 0x1a8453f4a478d3a) (w 0x168e0bc85a294ff 0x12396c72d0009 0x1cac00247258e4a 0x1cae3aa8218800b))))) (q (q (q (q (w 0x8623aac7570431 0x1d9415a42198eb6 0x1d5e3c48436856b 0x10da3adc78b086d) (w 0x1e4421b47658f1e 0x10de3c984368f13 0x15f23c5c79d0af9 0x1e642be478f8f36)) (q (w 0x1e463d886c48afb 0x1b123c9c7b50d89 0x1eb43bf46c58f66 0x1cae3d6872a8eff) (w 0x15f23abc7ad0ead 0x1ebc3b4457d8f5a 0x1c963d787248ed3 0x1d6a3aac7af0ea9))) (q (q (w 0x1eac3a3475b8f5e 0x1d3e3d5874e8e8f 0x1e0a3bbc7ab0eed 0x1e943bc47838f56) (w 0x163d280048ef3 0x1d9210cc7a50431 0x1e5c39b47658f4a 0x1cee3cb873a8e6f)) (q (w 0x1e123bdc7970ef5 0x1e5c39647858f2e 0x1e263cb87888e5b 0x1d0a3a5c7710e95) (w 0x1dc43a947438ee2 0x1ce63b887388ea7 0x1d8a3b7c7710edd 0x229c00c47638ee2)))) (q (q (q (w 0x110622080188ee3 0x621efc3df0031 0x201c00c43db87b6 0xf761ee80188f2f) (w 0x621f0c3e10031 0x111c00c443b8876 0x1e6641b8018888f 0x623cdc89f0031)) (q (w 0x225c00c479d9126 0x1eae43e80188f4b 0x623d6c8ab0031 0x226c00c47af915e) (w 0x1ece43380188f63 0x623dac8a10031 0x1f1400c4807909e 0x663f080188f8b))) (q (q (w 0x112a00bc0170895 0x3422547e19012 0x4e009844a801b 0x1dc2225c8250fc1) (w 0x61c2c04771904a 0x1e5e0bb87968b03 0x1e2a1f0c18707c1 0x5fc3c7478b82fe)) (q (w 0x15f60bf857c8f1f 0x1e6a3ccc7f70f31 0x20343ce479b9032 0x1e9640887a48f3b) (w 0x1eb23d5c8030f55 0x20b43d747ad9052 0x1ec640a87b08f5f 0x1ed23d9c7ff0f65)))))) (q (q (q (q (q (w 0x1fec40347b5903a 0x1eee3dd87c48fc3 0x292a00cc7d70031 0x27a417c47c58d42) (w 0x20261d98ae2900f 0xb4a41bc719148d 0x644520484f8cc2 0x42c08387aa90cf)) (q (w 0x224e1bb891690fb 0xb3a44bc1910b21 0x26b244dc19112c2 0xb440c782af055a) (w 0xb40d9489f859a 0x226a450c2df0486 0x41c1ed489b8d32 0xcc41d848a78216))) (q (q (w 0x22be34a8a729157 0x25861bb810305d9 0x17224f4c69114e5 0x291e0eb8a418d66) (w 0x1874525c2490ddd 0x82c11d81b494e7 0x2b8e0ec85e91302 0xb42577c38b122d)) (q (w 0xaec16f4af18556 0xe644ac4af3834e 0x2bde1bf83ac95eb 0x2be6346868b1185) (w 0xeba57dc62310b1 0x69416f4afd852a 0x2c0635082b715ff 0x238a581c5dd10ad)))) (q (q (q (w 0x17744374b058bba 0x2c262ee88b4960f 0x230a585c5dd11c1 0x7541ef4b0d8bba) (w 0x29cc3754b0f92f2 0x1a2434588e094e7 0x2c4e1bb88689623 0x2c56345868f10ad)) (q (w 0x1f8258bc1031205 0x171258cc10b020e 0x1a641674b1b83ae 0xe5c1e74b1d8322) (w 0x2a22404cae11012 0xf441e5829b0542 0x2c7e1c983ce9513 0xf2a590c3e30985))) (q (q (w 0x197458e48099012 0x122c05448af915e 0x99c139809e9647 0xd601a82da964b) (w 0xfa252eca5d0572 0x1c540a34b278ee6 0x196436b4b2985b2 0x26aa595c6910b1a)) (q (w 0x15da4d5c49d0936 0x91c30e4b2d891e 0x1bbc16d8b2f88c6 0x2cc633886770dda) (w 0x1bc4377824112c9 0x6ec0e089ac92cb 0x2cce3638710935b 0x2cd60c481b703dd))))) (q (q (q (q (w 0x297615c8a5d05b9 0x2cde150829b0455 0xf1a59cc5550ae5 0xe2c1764b3b86da) (w 0x188c0df85b2967b 0x151c4bb4b3f8af6 0x123424784369683 0x2d162a485729687)) (q (w 0xa441d84b478a1e 0x17dc2fc864a9693 0x5ec0bc81ee9697 0x21d43ff8b36969b) (w 0x1e9c3184b4f8f82 0x1e243d0861496a3 0x2d4e15982ec8f43 0x2d125aac0c30971))) (q (q (w 0x2d665a18b578a16 0x15ca5adc50b0969 0x2d7e2858b5d8a8e 0x16145b0c1cd03dd) (w 0x2d9636586ee96c7 0x2d9e1a382190ed9 0x2d725b4c5171659 0x6fc2da4b5d8a1e)) (q (w 0xe2c2aa870496d7 0x2dbe23186ee96db 0x3400980170f55 0x192456986fe96e3) (w 0x2dce0de82ee95a7 0x23cc00680130f5d 0x20403680a896eb 0x2dde38c8b3280db)))) (q (q (q (w 0x1c0a5bcc6070c91 0x1b042aa8b7b870a 0x5fc2c6881696fb 0x155437f4b7f82f2) (w 0x2e0e304858a9703 0xf4c1ec889d1152 0x17f436c88ec9153 0x1ae44f44b858bee)) (q (w 0x2e263b38342970f 0x2e2e30485191655 0x2e360bc8817104e 0x15d25accb590aed) (w 0x2e465a18b8f8aa6 0xfea5c9c3950e2d 0x1b5a5cac4610066 0xac43324b978bfa))) (q (q (w 0x2e6e1bd83ae9733 0xcb45cec6bd0db5 0x189c0dd85b2973f 0x94c12b87009743) (w 0xf5c1e984b49747 0x94c12b8704974b 0x2ea638c8936974f 0x1df25d5c0250b21)) (q (w 0xf4c01283e90e5e 0x2ebe15b82dc975b 0x16d25d8c5fb0b19 0x94c1754bb38cc2) (w 0x2e5e2fb8b96976b 0x2e725dbc2310dbd 0x27d436b4bb9864e 0x2ef602285b49777)))))))) (q (q (q (q (q (q (q (w 0x2efe12b825114ad 0x1a2c5e0c57b0b19 0x12ec1f289aa9787 0x16c25e2cba5096e) (w 0x1fc25e3c47108ee 0x2eba5e4c35906ae 0x2ef25e5c6a106b2 0x113c1f44bbd8086)) (q (w 0x2eae0c98baa979b 0x2f3e350835913d5 0x2f4622a84590b21 0x2f4e170867d0ddd) (w 0x2f562fe85f90dfd 0xdcc5ebc6c10e05 0x2f6e22c858a97b3 0x232a5e9c6a117a5))) (q (q (w 0x102c2e14bdd8d4e 0x15d423786fe97bf 0x17dc5d84be18aa2 0x27d64fa86d89763) (w 0xeb25f1c03907b5 0x7c25f2c32706e2 0x4c3cd4be78046 0x2eda5f4c00d002e)) (q (w 0x155447f4bb78466 0x2f763508bdc97d7 0x294a5f6c6b50601 0x1c0a529c3591052) (w 0x6045f14bef86da 0x2dc64458b7097c7 0x162a5f8c1890b21 0x1c025f9c5f70bf6)))) (q (q (q (w 0x148459c4bf58d82 0x2fe63c1878c97ef 0x2fee38b82f709c5 0x1b6a5fec5190ae5) (w 0xa1c3ae4bff8d76 0xdf41d74c0184fa 0x3400987b09807 0x13e2602c8d5002e)) (q (w 0x197449e4137826e 0x3c45d74c0785da 0x2f8a604c6a706ae 0x14842b94c0b8026) (w 0x2a1e54384e2981b 0x151e2a885470f19 0x2dd25adc49b16b5 0x192a5bac8f3002e))) (q (q (w 0x18243274c0f8c62 0x304e28485729823 0x23ca60ac4810e2d 0xb6a60bc6050e1a) (w 0x305a60cc1850302 0x19f416f4c178c02 0x30760b883d09837 0x1bfa60fc51910ed)) (q (w 0xd5c16c45478a8e 0x308e35d86d69843 0x301a612c3370761 0x9c40f14c0786f2) (w 0x1602613c5c90b86 0xd416e45818c06 0x30a60df81ee806b 0x51a615c2750c75))))) (q (q (q (q (w 0x1adc36d4c2d810e 0x11ee23d863c985f 0xbba141c2831735 0xeba5cdc17b02fa) (w 0x2f1c2ba4c31977e 0x30ce0238404978f 0x1a4430983e5120d 0xdd40e182ea920f)) (q (w 0x30de0e382ee986b 0x30e6237846b0b61 0xdec6184bc7978e 0x30ee0e782fa9863) (w 0x16ca61ec2370331 0x1adc32c87170c42 0xccc36c4c3f8db6 0x11fc27084169883))) (q (q (w 0x153c2b944e180ae 0x150421e853c9887 0x29c014808c8a7b 0x5a45044029814a) (w 0x150607b82f8811b 0x1e62622c0e305b9 0x1a841714c4780ca 0x31263578a1285c7)) (q (w 0x2022561cac30de5 0x2aca404c3950d5e 0x1a444fa4ab38d66 0x2a860268aa093eb) (w 0x20fa625c54f099d 0x1c644044c4d8bba 0x9c42e081e49013 0x1c645094c4f80b2)))) (q (q (q (w 0x314e248864e98a3 0x1e6262ac4910aed 0x15544bf4c578576 0x153c4814c5986fe) (w 0x31762aa8a0898b7 0x317e01c85950365 0x10b2630c0f71205 0x1dcc1f54c638916)) (q (w 0x2140544c658e42 0x31a60b1857298cf 0x1bca635c35f0fb1 0x175c5644c6d8c32) (w 0x18ac360894e98df 0x1334382870308e6 0x31ce15083c698e3 0xf1a63ac6a705b9))) (q (q (w 0x14645414c7786b6 0x31ee2a7857498f3 0x1a40914c7d82ca 0x9d455d4c7f81c2) (w 0x32060b887bc9577 0x77431a8ae51519 0xd7c29a892695cb 0x321631486fe9907)) (q (w 0x2e0a643c2410791 0x6245954b838d22 0x15ec2e8858c9913 0x14342a285729917) (w 0xcdc5db83b0991b 0x323e35c8700976f 0x227644e85dd1151 0xf441e5831b12d1)))))) (q (q (q (q (q (w 0x324619988ae9153 0x2e92649c6b90cc9 0x2f8a5d2c5190d26 0x130c16c82dd0576) (w 0x276e4ed8700992b 0x277264bc54d0119 0x153c5164c9982c6 0x247a64ec5211937)) (q (w 0x170a48fc3d707aa 0x102635586330812 0x26e264fc1a705b1 0x2192650c3d707aa) (w 0x1ac45ef4865923e 0x32961bb8afc9947 0x2472653c1f70b89 0x1a94579491d8d12))) (q (q (w 0x32a61af86f095e7 0x1c6434e835f0ddd 0x22a645482d89957 0x130a656c5970985) (w 0x14d43794caf87ee 0xd743764cb18d3e 0x32ce30c869d0d8e 0x15ca65ac0750245)) (q (w 0xa3c1d74cb782ca 0x32ee35c893c9973 0xeba65ec45f0c39 0x33061bb8cbf82ca) (w 0x1c42661c3f90b3d 0x32ea615c70d1856 0x1a541684cc58a9a 0x18c1064cc78556)))) (q (q (q (w 0x332e27488909993 0x2aa2432c8651132 0x2aa6206857f03b2 0x323a652c1611949) (w 0x69c16f4c8f8c46 0xaec25480c0999b 0x187a667c10901b2 0x15fc2cf4cd18496)) (q (w 0x33561bc83aa99a7 0x2762641c69f1905 0x92430f49d9866e 0x3366148864c99af) (w 0x167266dc333059d 0x5a41d64cdd8312 0x5bc071814499bf 0x338e0ec820a99c3))) (q (q (w 0xeb2672c5190969 0x5ac57e4ce782ca 0x33a615f82fe95fb 0x82a675c54f0999) (w 0x5ac1d84ced83ae 0xa440ae83b099df 0x332c675889899e3 0x48a665c3d707aa)) (q (w 0xf544c24cf38186 0xe5417c498587b2 0x33de0eb82fe99eb 0x33e607586a705bd) (w 0x24da67dc0eb1795 0x14243794c87990e 0x33fe35282de99fb 0x36416f4d01856e))))) (q (q (q (q (w 0xeaa681c6a5034e 0x1d3c0e64d05861e 0x34260b283b09a0f 0x3402685c2450361) (w 0x4a418f4d0d834e 0x17a4039820a9a1f 0x344e48982ee9a23 0x4c00680170f49)) (q (w 0x39c3d24d159192 0x3843d24d1781b2 0x9ac31e4d1981ae 0x69c15c82da9a37) (w 0x250e14c89429a3b 0x134268fc6b305f5 0x1aac2e14d218932 0x171c35884169a47))) (q (q (w 0x1acc4e14d258b8a 0xe0c1c4894e9387 0x34a601c81b09a4f 0x291a695c3650fbd) (w 0x3443974d2d8afe 0x14644fc4d2f8192 0x129406f87309a63 0x64419986148e63)) (q (w 0x31261cc8c489a67 0x265269ac3150455 0x1dc27649958d72 0x179c6964d378246) (w 0x4145b9819a9a5b 0x1d743ac872d0e8e 0x34ee11b86de9a73 0x34f613b84890c75)))) (q (q (q (w 0x34ee19e8d3b059d 0x414177804709a1 0x350623584069a7f 0x336e0bc817d19b5) (w 0x336a6a1c7890d89 0x55a66dc7f90d2a 0x26941bf81270136 0x5b436287410f72)) (q (w 0x11443ea87890eca 0x15cc5048b5708d6 0x1a3433284cd18fa 0x5fc001817d0932) (w 0x153c40f8805042e 0x26e275880e8007 0x174c3fa8d0d102d 0xffc26942178bb6))) (q (q (w 0x20160738ab68e83 0xadc08581070f2e 0x30ee1c98c3a903f 0x351640b860916fd) (w 0xe3c4fb8ad10455 0x351440f8301157a 0x1a2415b882102ee 0x38c48e87d495a3)) (q (w 0x1a246a2881f1582 0x247656888010dee 0x2472534ca691035 0x126440986b50a32) (w 0x5fc35c85cf0cca 0x2476352817d0d12 0x2a161908a850985 0x3ac67c82dd0b2a))))))) (q (q (q (q (q (q (w 0xadc352891d101e 0x5fc35c8665092e 0xb722cac17d0d12 0x247635380eb150a) (w 0x204c542c4e91015 0x2474407849915a3 0x165440b858f07c6 0x5e40be8665092e)) (q (w 0x1a242e782b702fe 0x3cc57f45958d72 0x90c5664d478d4e 0x7e41cc82fa9a93) (w 0x20840bb82df0486 0x3ac6a5c6af056e 0x353635385951056 0x90c566839915bd))) (q (q (w 0xadc410817701d6 0x1a1256fc6a70d5e 0x130c2c98509185e 0x90c1908c5f0366) (w 0x37c25282dd05be 0x1a2415b8adf0f2e 0x1a9c2ca882b0d5e 0x30322c9c80f1a9a)) (q (w 0x2adc2f94adf82d2 0x164c0798d4b056e 0x1654415880f0d4e 0xa445a6409b8136) (w 0x3512617c5cf0b27 0x173c61787f50bd6 0x7543cb4c5f8d12 0x343468182ff01ce)))) (q (q (q (w 0x202a6a2c2b7103e 0x207c56b4c5f98be 0x16544158c5f1002 0x317e0ee85ee8b2b) (w 0x3dc0878c5b1025 0x173c5c64d4d95ae 0x26e2ca809b0da2 0x5ec40585e914d1)) (q (w 0x165641585cf02fe 0xbfa5c6c94512b1 0x39c3cb81d50216 0xadc3578d4b01b2) (w 0x165404d88270d42 0x165461787f48b2b 0xdb42aa890a985f 0x246c25b881317da))) (q (q (w 0x1f543cb851b0216 0x1bd406180d901ce 0x1a3461788011796 0x26c41386a1056e) (w 0x5a41908af6985f 0x3ac3ea880105ba 0x30bc407896f19f6 0x26c41386a1056e)) (q (w 0x6b40f085ee92df 0x1e5c0858acd05fe 0xd416e82db01b2 0x1a8415b882102ee) (w 0x17be04d88270d5e 0xe6440f8c5f05f5 0x17bc1b189b1159a 0x5dc4b7882b0d5e))))) (q (q (q (q (w 0x26c41382b71042 0x39c580409b8b2a 0x42c08387968b2b 0x1bcc3038b7e8bdf) (w 0x2a2c48d88270a12 0xb5c0d388170ba6 0x18c17c820b06da 0x203c3cb868d03aa)) (q (w 0x30c07580d901ce 0x20ac33886670136 0x206c35a88130d5e 0x122c49a496f8d66) (w 0x1ec091842d02b6 0x16d41f1880b07fe 0x5fc0bc817b0b1e 0x204c357882b0136))) (q (q (w 0x1acc40d82170d6a 0x25bc68688170d16 0x17bc0738afe92df 0x25be15b866712de) (w 0x14944818543187d 0xd3c28387d51056 0x206c17b81cf0ba6 0x33b410588270642)) (q (w 0x1bc2ca880f05b2 0x204c6a380e7034a 0x5ec07b810f0bde 0x26c15b882102ee) (w 0x25bc6a288170d16 0x83c11e8d348a0f 0x5dc0d2806f05b2 0x1ec4054aff9042)))) (q (q (q (w 0xc541b5823d041e 0xb6435089f7069e 0x26c410817705be 0xadc2838301157a) (w 0x19b4060436b92de 0x8ac1c7831b1582 0x1e5c1b5819f159a 0x26c410817715fe)) (q (w 0xbfc0ea8301157a 0xdae4b782b70a0e 0x36457fc0e70f2d 0xbfc0ea836b1603) (w 0xdae15b896f0a0e 0x324a283c6091655 0x1a8440788270932 0x25be0bf817d0d4e))) (q (q (w 0x209c3ea85211505 0x1abc4158bcb06ae 0xadc33382dd0642 0x2dfc2c9880096ff) (w 0x206c10b836b0fea 0x240c40742178d66 0x43c409880b09d6 0x204c2a78abd01ee)) (q (w 0x85e10b8abd021e 0x164e38b8543099d 0x2bfa533c1dd14cd 0x2af42e580b500ae) (w 0xadc35981dd1576 0x16a04dc2170136 0x7c42da805d07fe 0x17bc3cb82f904e6)))))) (q (q (q (q (q (w 0x5e40bd80d901ce 0x206c2ed821702fe 0x26e1b587f50136 0x85c04d81db1601) (w 0xdac2f187f48137 0x85e346891a83b7 0x28b22f7c51b1459 0x2bfe28d87978aaa)) (q (w 0x16cc56b86231055 0x2dfe0bd81db02fe 0x206c5bf82911001 0x76c5a68b0103c2) (w 0xadc17f836b0fea 0xb74350882696ff 0x1f541d683210672 0x56c0b9816d1002))) (q (q (w 0x204c5458826985f 0x2b5c5e584e91056 0x1ee414788011016 0xdb45bf8123185e) (w 0x1745a682b70602 0x76c0bc817b03e2 0x20aa413c36b0fea 0x209c35786b314d2)) (q (w 0x209e0ed817b02fe 0x25bc4078d4d1055 0x20044fb8baf0d4e 0x2c04409868b0522) (w 0x207c085810f102e 0x26c4108177104e 0xdac3fa81db169a 0x76e49984ce8137)))) (q (q (q (w 0xb7a1b5cc130de5 0x40c17748178d06 0x209e0be817b103f 0x24ce04d81030ff9) (w 0x24cc04d8b9b0ff9 0x6b4501409b9026 0xc5e1c583169027 0xc8437949338aaa)) (q (w 0x193c1d885090c0e 0xa54248816b0aee 0x1a142df84e292df 0x29a62bf8bde8b7f) (w 0x2442580c19f0411 0x150c3894b7f86f2 0x117c1fc4b9b8c42 0x30be33d84e297bf))) (q (q (w 0x12643324c3f8e2e 0x5fc0be869318bf 0x324e2a686fe82ff 0x176c2d94d358d72) (w 0x26e542809a9a8b 0x2a1635283491a39 0x203e40784eb1015 0x352e2e28481082d)) (q (w 0x336a6a6c0630245 0xfbc2614cdb8136 0x352c5234d4f8d46 0x35462848c429a97) (w 0x354e0ec840d0b91 0xdb41ca8a8b1055 0x355e15e82fa9aab 0x1fd440d894303ae))))) (q (q (q (q (w 0x20840bb85e30bae 0x124415187b882ef 0x5dc5a6864f0fea 0x20ac1e386af04f6) (w 0x5fc35c86d31aaa 0x33c19087d502de 0x336c16982cf1002 0x1fe434a817902fa)) (q (w 0x203c41387fd0136 0x5fe07b8c5a82ef 0x1872369c32112e9 0x48a125c4670496) (w 0x202c03d87b982fe 0x202e03d84ec8ffb 0x178c0f8481b8246 0x1ee40bc817b00ba))) (q (q (w 0x20020bdc7fd0fea 0xe0ad816f0006 0x1fe40bc817d05a5 0xc0bd80c30136) (w 0x12640bb89d10faa 0xe04d87f90d36 0xd141f587790ed9 0x5de0b983ce8137)) (q (w 0x15ca001c003101d 0x114429441798a9a 0x11ac32d89b882f7 0x1acc533417d97c2) (w 0x1abc1ca8c508f73 0x134c53a81da8fab 0xbe417d80f70d02 0x18723fac54d0d66)))) (q (q (q (w 0x174c56747f98482 0x20060b68cb48ffb 0x24c2001c00315a1 0xf643c7480f8186) (w 0x1e2e1ec878a8f1f 0x33421ecc3d90af9 0x1c64659457d88ce 0x209e0758d169043)) (q (w 0x3382415c5d314ad 0x1a9468e497586ae 0x2b3e2ec8b3e94cf 0x225a4c3c5d1130d) (w 0x174c5e148978d32 0x241e291890695a3 0x2652141c1610505 0x1c644af49958d2a))) (q (q (w 0x2b8e0038ae292bf 0x27e2598c6671661 0x17dc3d049f98d26 0xd8632a83608f43) (w 0x325232acb111139 0x1acc572489d8d4e 0x2cfe2ee8b8295cb 0x219a5a6c2351a65)) (q (w 0x1ad45fd48678d32 0x16fe35885be9707 0x171e2e386730b95 0x2b8a2e5c2bb1a05) (w 0x1a3c5784ae380ce 0x2b961cd8ae495e3 0x2f3a5e1c1911261 0x145c21b4be1833e))))))))) (q (q (q (q (q (q (q (q (w 0x1a642c74bfb8a16 0x32b264ac57b0322 0x1bbc3788bd30cf6 0x32b607883650a6a) (w 0x130a605c0171815 0x1bc433d8247197a 0x3c41b2896317a6 0x32524b1c69f0a6a)) (q (w 0x92c0a34cb38ba6 0x199265ac6f10497 0x65c1694cd18f16 0x31960018c6499b7) (w 0xbaa670c1bf05dd 0xf7a681c3070612 0x1a0c01688a100c6 0x237c5f448a18302))) (q (q (w 0x1b1c357868497d3 0x347638c8ca89a2f 0x82a329c653109d 0x15da427c06303aa) (w 0x182c2c54d338a12 0x1ab425384e28c17 0x10dc28884b49aab 0xc3978c651ab3)) (q (w 0x3f415982ee9ab7 0x148c4f284b49abb 0x1c8439e80d28a47 0x119404540d38006) (w 0x22fa045c4c10076 0x130645e87e317ee 0x27da4f2c1d30bd9 0x130c1fb89e51176)))) (q (q (q (w 0xefc103820f0116 0x1bc00586a702e6 0x69416c835706aa 0x351c34184eb01d6) (w 0x279613882068117 0x2fde30089f71286 0x2b166a382b71589 0x48a2bec57d0075)) (q (w 0x1bc273808b158a 0x14fc261408b81d6 0x10ec22383db158b 0x17342f6820a9abf) (w 0x2fdc6af805500ae 0x19dc0c286830576 0xd6435382df1556 0x130a555c3570692))) (q (q (w 0x153c46c4d6187f6 0x23fc45f4d638aaa 0x22ec4a14d65917a 0x153c4cc88ce9acf) (w 0x26660af85210ae6 0x18242c6865f099d 0x26643f487e70a9e 0x139c58888bd1612)) (q (w 0x3dc1ab83590642 0x13ac08c8aab0312 0x81a4ccc0eb0116 0x1a0c6af80551ace) (w 0x172c0d382df030a 0x3ac35381191332 0xd241ac84eb0116 0x30343f7499986ae))))) (q (q (q (q (w 0x358c0e889f714a6 0xefc1e1870f040e 0x48c5fb815b076a 0x6143418d5f00c6) (w 0x69c16f86770cfa 0x22c07586a70b96 0xd5c1a4835909ce 0x7642f64aab9332)) (q (w 0x48c1df8207041e 0x1a0c15d8d5f00c6 0x3ac35382df030a 0xd5c1ac84eb0116) (w 0xed41e1870e9623 0x129447988a10246 0x14842618a830cea 0x23bc3f783fb0a7e))) (q (q (w 0x1814300843f0892 0xc8427580eb0d4e 0x17b229fc35706b2 0x74413c80530b9a) (w 0x16e4240841484f3 0x332413c827700b6 0x19d433f83df03a2 0x10f427d8d6084f3)) (q (w 0x2a9423f83df8aca 0x17b426086350e26 0x9e46af81d11992 0xd6427384eb0d4e) (w 0x14fc4a189f706ae 0x2c440c083490116 0xf0c1da815b1556 0x9e607589990246)))) (q (q (q (w 0x4bc21e84fd1ac1 0x9e41dac4a50e62 0x13ac04580eb0d4e 0x2aac4cc83570692) (w 0xed635383b484f3 0x3ac35388a11abd 0xfec56244158302 0x14fe31a85c68983)) (q (w 0x16e63db85210fa1 0x9e403183b50829 0xd5c4cc8aab1622 0x22c07583590692) (w 0x33243ce427989d6 0x1a9c16e82bb09d6 0x1e721dac29901d6 0xb7415d84eb03a2))) (q (q (w 0x1c5a20ac6a701d6 0x150c6b187318c6a 0x8942b98d631212 0x45413a8a7a9143) (w 0x1c6a4ccc123078e 0x10e437983df0e62 0x142426183fb08be 0x26640ad83bd1142)) (q (w 0x10541da82050bda 0x139c275808b0532 0x19dc5d78c19193e 0xaec34186810cfa) (w 0xb640cf86a705ba 0x8aa102c0eb04f2 0x306427582051176 0xb640cf82dd0572)))))) (q (q (q (q (q (w 0x81635380eb04f2 0x13021dacd6707a1 0x10fc22485ff0dda 0x14244ab8d64877b) (w 0xdb44848d630ae6 0x5bc1de89430792 0x13ac04583b502b6 0x1a0c33e8c19193e)) (q (w 0xb640cf82dd0572 0x139c35380eb04f2 0x358c2b9408b840a 0x9e61c5898a840b) (w 0x27a21dac1030aba 0x58c3db43bd936e 0x180452843df82be 0x105635585cd07f7))) (q (q (w 0x124445d8b370f8d 0x3400b87ba8983 0x34a398c7cf0026 0x1932450c0fd020a) (w 0x32124abc25104ba 0x12cc44b498b8cb6 0x17843048b2b10ce 0x18344a749998322)) (q (w 0xc2c7858d08ae 0x1afc2ab86fe936f 0x29ee3c3840694a3 0xc2ab855b129d) (w 0x19ac33f84c28aaf 0x15d42288572954b 0x18b6001862c9557 0x26b244fc003113d)))) (q (q (q (w 0xc39049ad8006 0x1600180048e43 0x26aa392c0030e49 0xc39749ab8006) (w 0x1c9e00187268e5f 0x1d72396c0030e59 0xc3af475d8006 0x1d6600187588ebf)) (q (w 0x1d52395c0030e55 0xc10c47558006 0x2b160018bc48433 0x30024a7c003129d) (w 0xc5b34b118006 0x2eb60018bac96cf 0x349a5e2c00318e1 0xc6974bf78006))) (q (q (w 0xe0018d389803 0x303603181d50419 0x5ec3b2c7650f29 0x1e561bf8ce682f7) (w 0x1d72534c5e514d1 0x2440ab4c718e5a 0x321608084ce8123 0x1712664c74505fd)) (q (w 0x349e2bf81d70bce 0x34be46781911079 0x1cca69ccc01086d 0x1cb43a44d5f8e42) (w 0x1d3c0e44d618336 0x156c3824d658eb2 0x2b1427a8d428ab7 0x15343824ac58cca))))) (q (q (q (q (w 0x10da3c8c6650f22 0x359e2358d438e5e 0x146425d82cb06c1 0x35ae0c882d29ad3) (w 0xb6106802d0411 0x17124c1c67d1305 0x35b634086770bd2 0x171c4f6c18313d9)) (q (w 0x19d408782fc9adf 0x8c6b04d718d06 0x27a6b0c2cf05a2 0x35ce0348b370106) (w 0x18a437f846d0c91 0x76420985c89aeb 0x2b40694d778d62 0x2bd40e789ca81a7))) (q (q (w 0x33c50d49cb85f2 0xe6438b4a1b8a4a 0x33de3598cf69af3 0x17326bdc519196d) (w 0x246c46a4d7d83ae 0x180c30085e91946 0x6444ef491b8d1e 0x35fe347891b108a)) (q (w 0x23526c0c1e30b99 0x1a743764d83842e 0x17126c2c5ff0c0a 0x1acc6934d87836e) (w 0x362e28c84b69b13 0x142428c86f111dd 0x358c47f4d8d8bfe 0x13141b6839511e6)))) (q (q (q (w 0x363c48b88749b1f 0x1a7c3764d9186da 0x16726c9c5ff0c0a 0x17142e181f70836) (w 0x365630185ff0c02 0x16640fb841b0b8d 0x18046ca86670b36 0x21126cac6030bfe)) (q (w 0x22ec6ca8d978bc6 0x36662e785dd11be 0x6240c8859d11bd 0x170c0db841b03de) (w 0x180c2ff86010b8a 0x36766c888ee9b37 0x23546cd86670dda 0x17fc30086051946))) (q (q (w 0x1cac3b94d9b8c06 0x842598bcd04ba 0x219c2c8864f0c96 0xcac59589c903ea) (w 0x1a3c30488af067a 0x9bc6794d9f8322 0x199c46485cd1afe 0x1bc4376869f0a12)) (q (w 0x10ac5f48d9f11de 0x21146cd85e50842 0x111421f86010c0a 0x180c2ff85f50892) (w 0xaac07b82f284df 0x75c0fd88750246 0x246c2e280c3036e 0x1a7c28486671192))))))) (q (q (q (q (q (q (w 0x17fc30286f10dda 0x367430086030bd2 0x9bc2f48ca311aa 0xdb4301860104f6) (w 0xeec6cc83b30772 0xbce3598b1a84df 0x48a137c26f1175 0x26fc07b81ed101e)) (q (w 0x7b602e82ab05da 0x22ea215cd9111a9 0x12f4342480f89d6 0x181415b8baf0d66) (w 0xbb225ec6a70c06 0x62415481f51462 0x22c16c82dd108a 0x1a9c1dc827b01d6))) (q (q (w 0x217425e887506da 0x12f66cc83b304de 0x180c3008203194d 0x171402c85c29237) (w 0x2c6e30186011463 0x18040f08a5f0b99 0xd0c36c4ca78c06 0x12e40c68a4f0b12)) (q (w 0x30c3b58be911de 0xb6439386a50d42 0xacc0c4801f05b6 0x7cc32e86630562) (w 0x7f442282eb03de 0x111421f827b036e 0x1a3442e88a50892 0x23ba00fc8750b9e)))) (q (q (q (w 0x38c35087ef152a 0x12b409186850186 0x104c027805711aa 0x2c6c653801f0b9a) (w 0x1804302800f007a 0x21741b686030892 0x108445d401f9192 0x1a1405b87708687)) (q (w 0x180c302803505ba 0x17141a185cc994f 0x1fba1a1c6030c02 0x35fe54a8cf381c6) (w 0x22ec0618ca311aa 0x78c0fb81fd05b2 0x89430082e50686 0x1a8447788c90c06))) (q (q (w 0xee425e801f194e 0x9bc42e83b30742 0xe545f588f28687 0x1a84477834310ea) (w 0xdb41d0801f194e 0x9bc42e83b30772 0x1e0c203401f897a 0x30c6bf43438f1a)) (q (w 0xb7446a88ef194f 0x7c33386b10dda 0xecc1dd85ff0c0a 0x12f4464826f10ba) (w 0x89437b839e803f 0x252c2e64d7f8452 0x21d430186010826 0x252c58b88d49297))))) (q (q (q (q (w 0xdb46bf8c170a86 0x21d415484bd1192 0xeec137885d056e 0x360225ec01f0cee) (w 0xb64091891b09ba 0x180c112860101ce 0xecc15b86771522 0x7c15d84bd0ee2)) (q (w 0x13761dc826f10ba 0x17142e68421082d 0x39c16c891b03c6 0xadc25e877109ba) (w 0x217400f86770576 0x1114112860104de 0x305a00fc3b30c06 0x9be48185430a9a))) (q (q (w 0x12f633386770069 0x12f4407826f1191 0x1364386839e89bb 0x12f426e8c05021e) (w 0x2a44073812301ee 0x8a411286010c0a 0x13762248445087e 0x1bb24a5c10f05fd)) (q (w 0x35fe2ff86050d42 0x23226c0c4e91175 0x3ac46485251b06 0x1bd416e87ef0186) (w 0x329c4644d838cee 0x150c58b4ca781d6 0x1c042d582ea9b33 0x16ae34486b90cca)))) (q (q (q (w 0xdb42d58d99182d 0x21d416e82a90932 0x239c6c18ca7175e 0x23bc6c088d5003e) (w 0x16ae1d983bb1afe 0x21146c1c1bf05d5 0x21d42d588c90116 0x329c16e8baf0552)) (q (w 0x23bc6c088d506da 0x7c47383b31afe 0x159460b45ab8776 0x289a60bc449088a) (w 0xb640d9826f0402 0x1a9c35288c9194e 0x360446a85ab0cce 0x23bc1dc84dd0442))) (q (q (w 0x9be1dd83b31afe 0x360a26ec1bf03e5 0x364c47745ab8556 0x41c08587709b07) (w 0x366e0b185769b33 0x364c273842b11dd 0x2d042018d388857 0x2fa41f28c171416)) (q (w 0x361425a88f90cce 0x364410b88ef0dda 0x22942ff85f50c0a 0x1264262868f06da) (w 0x112421f84451b1a 0x3012215c42b1192 0x10fc2158d8d9b02 0xecc1dd8449088a)))))) (q (q (q (q (q (w 0x9bc42e801f11ce 0xfbc3518598803f 0x15da137c6030bfe 0x10ae0b383b38a36) (w 0x23bc42e83590dd9 0x17fc30286890d1e 0x30a661488749b23 0x6dc0df82fb10e9)) (q (w 0x14646b484b49b27 0x12dc16586da9ad3 0x35a4576849b0d76 0x150c2b7848f091a) (w 0x181438d85190e2e 0x23bc45285f50c02 0x217446481ef031e 0x1a94351869d1b26))) (q (q (w 0x9ec333866f0d0e 0x237c42285d9003e 0x109621285f09ad3 0x6242cd85a10b4a) (w 0x176430185ff03de 0xe46cc4d93908a 0x180c2ff84250b36 0x6fc43a82f90b4a)) (q (w 0xbe2212c1b7108a 0x21140df88751b32 0x15340ed4d9d836e 0x25c0504da18c46) (w 0xc422282250852 0x16842f88d9d000e 0x17fc02e84250b32 0x17c2212c5a50c06)))) (q (q (q (w 0xfc46cc4d9d8b4a 0x6242cd85a11b3a 0x21d417c842503ea 0x35a46c981b7037e) (w 0x7c30185ff04f6 0x17641128221054e 0xf161e2884511be 0x109631186b91701)) (q (w 0x1c3c38986ad0ac9 0x1804302842511e6 0x1baa5c0c449088a 0x361434e835f0a76) (w 0x10fc3028b8111de 0x237c00f85ff0892 0xfbc2f84b81878a 0x180c2ff859b0b42))) (q (q (w 0x1abc6144d698d46 0x176430086050e1e 0x123c39385469b27 0x19340e080c50cba) (w 0x6c0f782cd059e 0xc843f7885d0362 0x8846c2835f06b2 0x21142ec88a50bea)) (q (w 0x188c0c486a31b22 0x151c21288ee8a8f 0x35a40c48d9311e6 0x169400f827b1702) (w 0xf161e2884511be 0x294a212c611129d 0x217416d82df194e 0x9ec0f781890322))))) (q (q (q (q (w 0x21d40df8547844a 0x19dc35686af11aa 0x21142ea870f0cce 0xf143028601003e) (w 0x64416d885c9703 0x21d40df81ef0312 0x175433386770d5e 0x1c5c26285649ad3)) (q (w 0x9ec22484451ad2 0x180400f88450782 0x35a65c083c50c0a 0x13046b484e91809) (w 0x175411488250c9e 0x111438c88ef0c12 0xf145c08449087e 0x3632260c27b108a))) (q (q (w 0x2e0621f84450892 0x232436082b118bd 0x22ec39384eb0eb2 0x295c2da862f0806) (w 0x7bc0c9818d1aba 0x15ec45285f5037e 0x23ba317c68b0baa 0xadc5e782df194e)) (q (w 0x296c48e88c8979f 0xe425e832114a6 0x1bd43f78bcf0366 0xadc53886670cea) (w 0x88413d862f10ea 0x160c2d2801f044a 0x13044798845078a 0x12845d640399702)))) (q (q (q (w 0x240c48984cf05a6 0x70417c80f70aba 0x2b4422b81ef036e 0x175400f827b1966) (w 0x1a645c084c111e6 0x217442283c50322 0x21740c88c290072 0xf142ea827b0072)) (q (w 0x203c4644039908a 0xd7c3f78af1019e 0x1abc37688750642 0x17fc38c8c510cce) (w 0x6ce3028601003e 0x23bc1e2c60918a5 0xa8c398827b0366 0xe421f8449088a))) (q (q (w 0x9ec62944bd8bae 0x112422282a30e62 0xe430485d7087e 0x294c38c8d7e8983) (w 0x1304317c22511de 0x9ba25ec4bd10ba 0x232445d826f8bd6 0x358442e44c19206)) (q (w 0x23244a7808b0562 0x41428c850d0daa 0x17d4260856f01fa 0x1a2446f81e9114a) (w 0x184431386250a9e 0x1244327892b0c1e 0x10fc22484450e62 0x24762b287168983)))))))) (q (q (q (q (q (q (q (w 0x235426088750d5e 0x111430286011b02 0xe4151827b0892 0x12f625e801f0bae) (w 0x23bc31781b310b9 0x124449541b3897a 0x1114151873104f6 0xe4311843f0892)) (q (w 0x1c3a01cc1b311e6 0x1cbc53d41b38d56 0xc0c1ff8a0c897b 0x18be35985cd0983) (w 0x1fba210c4210b99 0x239a398c8ef1962 0x22ea495c0391b2a 0x199c2cd4a0d9946))) (q (q (w 0x6240c885c511be 0x18040f981f5036e 0x166252dc6030bfe 0x884538c59b1a52) (w 0x23ca53dc6030bfe 0x1acc3558875076a 0x2f3e65188d50b8a 0x22ec46f892b1089)) (q (w 0x2f3a495c5dd0bc6 0x207a5e7c6010c06 0x75c43a881f8556 0x328c46a8bcf036e) (w 0x180c01c88e71176 0x348446a4bcf8c02 0x78c17e80f7021e 0x170c58d88c907fe)))) (q (q (q (w 0x166c333866f0d46 0x7bc4e4818911be 0x21142ff8225036e 0x232258dc6010c06) (w 0x34846928c2989d6 0x7b409182e900ae 0x171c1ff805d088a 0x1ac446a86b310ea)) (q (w 0x30c30086030b8a 0x23545f485471786 0x1acc3588a7b10ea 0x2c6c2e287450cce) (w 0x2114153817314b6 0x88413d892b179e 0x111421f82250c02 0x239c00f86030892))) (q (q (w 0x22ea2a3c2c30072 0x296e46f892b8bca 0xa9c0b9838b03d9 0x7b61128221108a) (w 0x239a153c0f71679 0x173c0fa819114b6 0x7b401c827b0a8e 0x173c6cf41ed908a)) (q (w 0x1aac62888ef14b6 0x180413d81ed11e6 0xe4473801f0bea 0x23ca0f6c8450a8e) (w 0x134c2a1855d0e2e 0x43c1ff88d514b7 0x1acc17c85cd01ee 0x180430281ed10ea))))) (q (q (q (q (w 0xe4473801f0c06 0x29ee070812283db 0x151c01c892b11cd 0x173c0f7819111be) (w 0x7b413d81b7108a 0x3f426741ed8a8e 0x2c6e3558c509257 0x151c0f685e91175)) (q (w 0x17ca0f6c03911ce 0x1acc1808d99100a 0x217415b8d1f03ae 0xe4473801f03da) (w 0x13ac62d88c88a8f 0x43c46a80f70a8e 0xe447386b30602 0x151e0f6885d003e))) (q (q (w 0x151c2e183ff14b5 0xc0407b810f11aa 0x180c30086050d66 0x217401c88e7003e) (w 0x1aac48e454783da 0x180430283b511e6 0x21d42628449088a 0x239c00f88d50a8e)) (q (w 0x102c45d4a5b8072 0x296e01c88e714b6 0x294a0d9c1b311e5 0x23ba52cc32114b2) (w 0x12dc54a85090de6 0x126452c82dd0186 0x23cc46a87ef0d1a 0x19dc35586b10dea)))) (q (q (q (w 0x17fc11286050cce 0x1a8429d86f2952b 0x112421f860511de 0x329c5c0443f8bfe) (w 0x2174071880f087e 0x29640d94b3d83da 0x38c3f78b3d0782 0x1a3400f82250c0a)) (q (w 0x239c30081ed10ba 0x7e40788c90072 0x7c09183bf05b1 0x173c42281ef0312) (w 0x7f40f18055009a 0x2a542e685c3036e 0x18040f6854710ba 0x239c13d8603044a))) (q (q (w 0x203c4648a5b0072 0x8842f482a4803f 0x269201cc01f044a 0x40c26941b382ba) (w 0xc841998d8283db 0x89411082a4877f 0x5944454547803e 0x7c4f3888a94b3)) (q (w 0xe601c88ba93cf 0x89446f89390b35 0x24e630185ff0452 0xbce301860105e5) (w 0xbcc43a8379197d 0x222c13d803911e6 0xbaa52dc547003e 0x33cc16c4a95940a)))))) (q (q (q (q (q (w 0x26fc190816910ba 0xdb40db83ab075e 0x1aac38b891b0b8a 0xe4179887514b6) (w 0x9ec30186010c0a 0xe62a3801f1116 0x23cc1d58709077d 0xadc1b6885d0e06)) (q (w 0x222c13d8cf705f2 0xe42a18547003e 0xefc4b08874877f 0x198c32d84991192) (w 0x150c00f888b099a 0x16401c84e107fe 0x1d521dfc41311aa 0x72c4db874d046a))) (q (q (w 0x18a431586590d7e 0x2f64382893d0086 0xde454a8c0719aa 0x169413d88a50bea) (w 0x173c01c854303d2 0x222c2f388df0d16 0x2a5248dc547003e 0x105a52dc8f306f2)) (q (w 0xe422283bf09ae 0x18043598d7c877f 0x246c4794b3d8c06 0x180411085c7082a) (w 0x21d43018229104a 0x296a48dc547167a 0x246c0db81fd1a46 0x180c3008b3d10ea)))) (q (q (q (w 0x150c2a3801f1116 0x273461445478072 0x102c46a83ff0a86 0xe62a383bf0072) (w 0x181438e8c8f1539 0xe4473801f0bfe 0x30d44a743bf8dee 0x1afc22982391872)) (q (w 0x19345fa865d0cb2 0x175c31189111592 0x239c13d88a50bea 0x7c44583790072) (w 0x222c2a3c27b19aa 0x132c6d0491b803e 0x244438286590b62 0xe447385d70c46))) (q (q (w 0x1ad44e6c8d51223 0x239a48dc91b10ea 0x246a52dc0391b42 0x246e00f888b06fe) (w 0xce44648ac311dd 0xb743f780c301d6 0xc842ff8605188a 0x2a3e54784c2953b)) (q (w 0x23cc357837710e9 0x2b0e00f888b1236 0x1a2c5618a9d0755 0x235433b827b1272) (w 0x199c48d88f30d5a 0x1cc254ec01f1116 0x181419083310666 0x224c44545ff8bfe))))) (q (q (q (q (w 0x21d454e885d003e 0x23cc35686af11aa 0x5945e347319236 0xe4473801f1116) (w 0x189c0e28a569237 0x22942fa894f1356 0x12ec22c891b0936 0x162c16581970972)) (q (w 0x15ec2e9868f0b1e 0xc8c197803911ce 0x7c44585ff1192 0x7c1bf888a838b) (w 0x222c13d8cbe9237 0x24744794a9d803e 0x360454e836d1236 0x112422286010c0a))) (q (q (w 0x3ec39747318e62 0x2a7615b82fa9237 0x24e646f86a51271 0x1632265c4cb05e1) (w 0xbe2561c2350472 0x9844a74ac9821e 0xc8c197875e979f 0x30a633782fa980f)) (q (w 0x317e15682af1359 0x26760df8bb31339 0x7d25d9c72f0f0d 0x43c2b24ca3831e) (w 0x17a653c449088a 0x4145324cbf9abe 0x1cc41524a658806 0x1cc61128221003e)))) (q (q (q (w 0x1dc2679c54511a9 0x329c38b4d2381ae 0xddc43a86af05f2 0xdb444586010c0a) (w 0x279e00f8a5913ce 0x6643a3c7470eb1 0x1cc42f588ba8333 0x7c1128221054a)) (q (w 0x279c2a388f28e63 0xefa2a3c01f1116 0xc844f388f30cde 0xefc1ce82fa877f) (w 0x8a4112837f0756 0x23cc00f888b04f6 0x151c43a86b513ce 0x296c1b68540873b))) (q (q (w 0x23544f388f31222 0xe744e643bf873a 0x21d41bc89e711e6 0x222c4f388f3077e) (w 0x132c54a439d803e 0xefe0df8379133a 0x7ee02681fb03c9 0x237a265c0590831)) (q (w 0x193a0e2c731038a 0x1cc446f85d304f6 0x1506245803911ce 0x17d42a3c627129d) (w 0x13a46794911914a 0x122c488850b0ade 0x7141f183e5085a 0x8940fd8ac30646))))))) (q (q (q (q (q (q (w 0x11cc2bd88c90d1a 0x174c3fe83ff14ae 0x239c46f801f1116 0x1cc41ce81b70072) (w 0x222c13d8d09101e 0x21140fe88bb003e 0xe740db827b138e 0x239c39888df0ba6)) (q (w 0x7c52c41c58072 0xc1c2858910933b 0xec41d785771586 0x22ec216848b133a) (w 0x2b442c7845707c6 0x1a3411281fb04f6 0x11cc2bd880f1192 0x174c3fe83ff14ae))) (q (q (w 0x1cc446f801f1116 0x7f40db803911ce 0x15042164911873a 0x8940fd83e30b12) (w 0x1cc446f87fd07fe 0x7f40db803911ce 0x13a446a4039873a 0x203c464803912ba)) (q (w 0x217416c80c31222 0x22ec1ce81f7038a 0xc844ce83b08073 0x7c445827b0072) (w 0x7c1128221054a 0x18240c88c8a803f 0x1ae436c40398d2a 0x7ee0c482cc838b)))) (q (q (q (w 0x1fba0fec16f0fdd 0x14c20c42a58a42 0xe76286856e80a7 0x15062c78c3d0b15) (w 0xc841ab82a51505 0x1cc615682ce854b 0x203e0c6828703e9 0x24460e084030ff9)) (q (w 0x13324cec37317e9 0xbea4c5c46b1316 0x6f439349cd836e 0xa441d549e78eb2) (w 0x296e0df8d1294b3 0x1b6635e832b0db1 0x2d0c32682330c91 0x329e1f1895c987b))) (q (q (w 0x305e47986af182d 0xeb23aac7550e99 0x11443244cf386da 0x72a684c60f0dae) (w 0x34244a747558eaa 0x34a615283c89a4b 0x357e1be83730eb9 0x180430286af1725)) (q (w 0x1a2424c85229727 0x35a623984368a47 0x1076211841d0b39 0x2322211c7530391) (w 0xadc5588d991a8e 0x35f61b689169563 0x269a6bfc33314b1 0x36164798d838522))))) (q (q (q (q (w 0xd6467d86f5087d 0x363615b86d10d42 0x23bc38d8d8f1a51 0x34a6479801f1b1a) (w 0x34a46c6c3b510e9 0x21144798d851116 0x23fc1528b3a9a53 0x316447342a5803e)) (q (w 0x23cc15b8ab119ee 0x2ac64798d8d1a52 0x1534152815b17f9 0x2cee071881a854b) (w 0xa94529843f02de 0x22c464890301ee 0x8946948ab11116 0xa96479854d098a))) (q (q (w 0x188c52686590b65 0x294e237894e887f 0x2d041978ba71556 0x269c0b28c7d0e0a) (w 0x17d45ec837f0f2a 0x2174479854d114a 0x6444db4ab1854a 0x22942fa85e511be)) (q (w 0x28244644bfd8d1e 0x1fbc275815f1a53 0xf1c1e7871b06be 0x27743e74d85803e) (w 0x22ec6c2815b02e6 0x2ac444588f30a9a 0x1acc5fe85c28f9f 0x18044bf862b11ce)))) (q (q (q (w 0x11cc45d87050c06 0x26e432c86c107fe 0x242c3828b410e06 0x2bbc43a87cf06da) (w 0x2174479854d108a 0x25fc47342a5854a 0x242c4dc83ff167a 0xa943e7836d073e)) (q (w 0x23cc2a68229044a 0xe7e69487ee854b 0x1804302836d1239 0x13143578449088a) (w 0x5944e947cf854a 0x23ce3e7888b108a 0x2c3c06e84a5073d 0x16543508d990d0a))) (q (q (w 0x1abc30188250c0a 0x1c7c15b82a50a9e 0x1bdc2628c1702ca 0xe7e479888b054a) (w 0xc8c4a78b571191 0x123411882850bfe 0x31f41d783ad1556 0x153c45285f502ca)) (q (w 0x222c1cf885d0f9e 0x12960378a7a873f 0x11141cf85651725 0xe7e15284c50892) (w 0x6dc17487410829 0x180c11488250442 0x40c48989608443 0x21d444582298a9e)))))) (q (q (q (q (q (w 0x88447345f5873e 0x344c48982ed037e 0x21d4110c54f0206 0x316a2ffc2a5073e) (w 0x22c46486058206 0x21742fa85ff108a 0x21122fac39f10ea 0xa941cf88750442)) (q (w 0xe7c11488748443 0x1d060818d128bff 0x6dc103807b1175 0x624110801f0e82) (w 0xe7c43a82ab059e 0x1c4a110c5f50d1e 0x112422286010aca 0xcfc0fe83c6888b))) (q (q (w 0x1c6447782210642 0x17fc4458d7d088a 0x21d415284c5003e 0x29920fec5f5073e) (w 0x9842d94221838e 0x153c0fe42a584b2 0x7ac16741fd9702 0xaac1d581eb937e)) (q (w 0x11160c48206873f 0x348a224c2390c9d 0x5ac65c45f581c2 0x1f3e6cb81fc8bff) (w 0x173c17985d711cd 0x2352179c7cf03fa 0xbce17988750452 0xbca3e7c5dd1271)))) (q (q (q (w 0x7f2179c8bb09d2 0x62449848258bc6 0x18c606820f10ea 0x173c00f80c30bea) (w 0x2cec42e881b03fa 0x209442284af02de 0x1f3a179c2f31116 0x209442281fd0b9e)) (q (w 0x1fbc4e8885c8beb 0x235417985f50932 0x176c50688e685e7 0x7f42e786030c02) (w 0xbce6c082f28beb 0x126417980f71895 0xb450681e68f9f 0x43408488450ee2))) (q (q (w 0x1f3c46a85f5021e 0x180c112860105e6 0x7e0fe85cf003e 0x232413785dd11bd) (w 0x209442281fd003e 0x11cc326401f9176 0x10402381f283fb 0x11b43264225880e)) (q (w 0xcd46af426f88ee 0x11de02280d285e7 0x332c24c8903099a 0x740c981f48beb) (w 0x19943158b628c03 0x1d4c05986bf14a2 0x1e043c387250eb6 0x180e02283d3044a))))) (q (q (q (q (w 0x2d2c301898b03f9 0x9c0fa41fd899a 0x1dc65d98d408c07 0x156a3e7c1050e5d) (w 0xfac576877b1abe 0xc241d547ef87a6 0x12d215ac2b5061a 0x3562186c3e517b6)) (q (w 0x1992412c77d07d6 0x634316484589ea 0x24ba42eca5703de 0x3504266487588e6) (w 0x1a342888bfe9117 0x11ac285878c914b 0x15d42668aab0ae6 0xd6469548bb8932))) (q (q (w 0x1f7456b87de9193 0x9440e648d58fe6 0x7c246fc1f103ea 0x1adc37f48e7808e) (w 0x24a443c48ef8de6 0x8463248f390ee 0x1acc35788ea923b 0x8643b6493985fe)) (q (w 0x1db61188219868a 0x35a24b0c47315a5 0x357c381870509ea 0x7ba506c72d13a7) (w 0x2c440e68a65831a 0x274e5ec875113a6 0xad20fec29103f9 0x1994059872d0522)))) (q (q (q (w 0xd1c1d542b58af6 0x73410a821104b2 0x237c02f828f03de 0x1da43a987390b0a) (w 0x2cc3c087870cca 0x332c15a84bd080e 0x60c56642b5808a 0xd1e00f82b71272)) (q (w 0xd0c235847319b1 0x38c1ab8b288ed3 0x2b4e14881f49563 0x25b2587c0fb18c9) (w 0xadc6a44b3d81c6 0x235443186a501c6 0x21344018885111e 0x9c5694b63803e))) (q (q (w 0x9c0f84b818042 0x2e4e48e81bf18ca 0x2d2a5d9c28b1789 0x1cbc5064bdb8522) (w 0x1f7c59e8862941b 0xe9c2ad4bfd911a 0x253c23584730aea 0x253a1d3cbd904fa)) (q (w 0x1d625ffc4010376 0x11cc2ad837d1a0e 0xe9c0f98bff0686 0x305e5fe8bd9101e) (w 0xba43ae818d03e1 0x11cc2ad83890706 0x3f4397872d17f6 0x12642668045182e)))))))))) (q (q (w 0x146c28c850b1206 0xe9e14383a6982f 0x1ce45618cef00bd 0x100442e8bfb17fe) (w 0x142c665868d0af6 0x1ce439b89d290bb 0x156c0b5837d00be 0xd0c23584730aea)) (w 0x2ff45ec83a710ba 0x240c24c84cd008a 0x305c28d85190a16 0x7379996)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(15,235),(20,515044718053547161499015979150),(22,1044931881915957381),(26,1098981675319574661),(28,563006585048571945),(40,13825794191),(41,1035941177416278159),(54,62871559003799854209179781),(69,117110941851817),(70,51682751291421),(72,5476483349289677751891024563798022),(77,20605062363814303500275551198286938116),(105,19949194611138482535448580),(110,1139511323186667667),(118,1139511323186667653),(149,619037123143232545580559597714),(155,302085782737004513073710735381),(161,66498963579883003948712076),(187,1153027620231053457),(188,69825163092000),(189,20605184100368234344513846969725632540),(190,572004986868326432),(191,10134151253),(204,262460819671553603842240454660),(205,10773348923201055662084),(206,10773348927599370608644),(216,810742502202318980),(217,69823350833181),(218,1026919682631049348),(226,572025879938302012),(228,10846928735012546469894),(229,10847144907794660253702),(230,10847144912193109417990),(237,572017632124526614),(241,819750800968704134),(242,1035923583082487942),(243,1035927981531652230),(245,287220829678269266493870317609),(246,51682885550135),(253,90713736257556),(254,778594545766014015177848702928404142031774081093780824068),(258,139652338778144),(267,50583374045204),(268,307041168638452088749129302044),(272,468430991934283783),(274,98531291680769657035685929),(276,5839003703),(289,1098977826827509908),(293,71637267518359673010102420),(303,30239925592079),(311,57180980633648),(316,572008835561480214),(321,4362461201),(338,468430992672546863),(339,83021651173426),(346,6227632866138536002786877071652545275484526974617168879214596),(358,32988905898004),(362,109961162686516),(364,103366241058964),(369,77380587377131808972079252),(377,122106193731489567728967709),(380,104465886920854),(384,1107989974220185750),(390,35062686146509021792321613),(395,69825297047574),(417,262474119257666047147430658054),(419,77075773324009688204820582),(423,8633927506343123763357),(425,9335106447525364908189),(432,68725651431484),(437,76473782561670214143688736),(460,9408893424920318804130),(462,68725785714768),(463,35061247124809994245414953),(467,172881056573550247821979465828660620435497),(473,46734613151773),(474,8523538487),(478,37783211994028203464687652),(479,38387232159450402621153321),(482,563007134804344849),(492,213861857525859),(493,887298196832829572),(494,896305396087570564),(495,10470162465),(496,124804368744580),(500,1459212463857246212),(501,1459221259950268420),(508,954875284611965060),(509,9408915964908889538722),(510,1026937276964839556),(514,1468220762757849094),(515,1468229558850871302),(516,9408884439714182586569),(522,631419243840446821342454792354),(523,963883583378350214),(524,1035941177416278150),(526,8707894637619850805385),(528,74357719605944501929582758),(529,15089679871965743341574),(530,2535571103424878000936832075251758),(533,46734613127185),(539,15053020595190753755202),(541,923326993851793540),(543,572014334193680422),(544,932334193106534532),(546,792726454290939941),(547,986377388634980484),(548,468418345805676589),(549,119860593524899),(571,21460868502579972841578500),(573,139654017458350),(594,761196308493156485),(598,981902380739747986),(605,50583239688212),(606,30830486412040401280090116),(608,609126650398519927660924878935),(613,1035941177416278183),(622,3837386668332997222408),(624,122608969900183),(643,563007134804705316),(657,563017029469773901),(670,138553297895580),(671,9408884439712303276198),(672,5922750837791199965689772211765252),(675,2251609940426824538008949281472556),(683,2576128491667288936085707345477676),(685,572017631654699070),(702,76171071275208273185276037),(704,15436906723),(713,631424986976139899957829845014),(714,1139511323186765957),(718,1062977070777794724),(721,1416241616446957777358985134688689933623803908),(725,463904850171043881),(732,1134992877668769808),(735,5071206587893929989214439466221718),(739,1071984270166769830),(741,125906229469331),(759,6308929565),(762,28412966877247168575610884),(767,35738288988177),(768,3837377657284981858309),(769,3837233542096905895941),(770,5839167543),(773,4280113054993777008708),(778,13429788191944442740780),(782,130307430383788),(783,138554371571884),(790,314470321470415540720478142508),(791,4827785482278566801817606686490711),(792,13503584176538181550126),(797,131407076245678),(798,139654017433774),(809,54429382639636),(810,16913301571),(866,14905536733288342437946),(873,1153060607592603709),(876,563013732343963701),(888,1153060608667254972),(890,1098984424098644125),(905,1153061708313116862),(906,125355601207437),(912,1751936540138848260),(913,522464291522322452),(914,1769950938648330244),(915,1787965337157812228),(916,563017029805318204),(917,1751958533056086060),(918,1823994134176776196),(919,1842008532686258180),(920,522450546083668004),(923,143687991609691003422638961710751457598797520019202052),(925,3318031),(928,51682885427238),(929,3350811),(930,1071984270166614182),(931,1319612968828518444),(933,3350821),(935,3252519),(937,3350823),(938,262474118076930293647676858374),(939,14352044320389790793794),(940,1783483730447679532),(941,14499618272979467206722),(942,1819512527466643500),(943,1842030525603495980),(945,3350833),(946,12876304794493026664514),(948,17614380567315886739083330364341821446),(950,307041168638452088749330645020),(951,3350845),(952,30830597092504843537399812),(954,3219781),(955,3252549),(956,3285317),(957,3318085),(959,3187015),(961,3252551),(962,3318087),(964,14942340130748496445506),(965,224307217989731),(966,14610298737421724516418),(967,222108194734179),(968,544472392460468098191669320088556658966578),(969,15053110685878018850874),(970,8523358268),(971,8523579421),(972,756685010740740136),(973,1026900988382969956),(974,109960961769604),(976,307042076661112988414421516332),(978,954843394345042004),(981,864771401797632064),(982,1134987379439861884),(983,1143994578694602878),(984,963850593599782998),(985,819735405523927094),(986,1035908187637710950),(988,8781695141208258961583),(989,657604719426961424),(994,1153060604975915181),(999,123615875086332472095555588),(1002,1148557009173881015),(1008,810728206269186100),(1015,172881721430961815231621886025296653942788),(1018,8523251546599468294231),(1020,130307430383793),(1022,56631627399206),(1024,761194658755936401),(1026,125906229543045),(1027,8634116662475879710870),(1028,77078356106882334879662240),(1029,117661972635785),(1031,3837377666631099293704),(1033,9335097462319832539309),(1035,1098994319703179412),(1037,7896161319588161831060),(1039,47832447229990),(1040,1148557008569901229),(1042,555361594355427699220945557306437855100932),(1043,99515802632276),(1045,60480052568102),(1051,631425893227742222419611631776),(1058,4280086028997496553522),(1063,1044935730206638215),(1070,52250093314815127721030240604438134169768408933267627532345196548),(1074,1491011),(1075,3984965149811403989012),(1082,572025878461669447),(1086,864791743903596608),(1093,98531217857769513719308294),(1097,47833118335029),(1099,3984965149812410720297),(1101,3837377668281373466665),(1102,66498779337639292866560134),(1103,19275956037725488262696618095085256710),(1104,215421516141055859897210675204),(1106,68725584339004),(1107,887309742778802308),(1108,633896029395852145253445492884),(1109,292763116058705949),(1111,563005482785480745),(1117,119687567274978114154283040),(1124,1139514621720789020),(1130,54709649397322185169092636),(1135,727940178934492589958258294790),(1139,3837242545447534395399),(1143,626471413061253009550160543838),(1145,66498041341771702936240182),(1147,35738154885152),(1148,56630687973455),(1149,126456051867702),(1150,846776247090651269),(1151,69827377741886),(1152,69827377741879),(1153,51682885672982),(1154,6383316631413488566420),(1155,68726255427661),(1156,9408893426020367302818),(1157,69825297276990),(1158,69823140833611887920095368),(1159,8523849783),(1160,463926292795170823),(1161,51682885394454),(1162,34088551882774),(1163,47832917008437),(1164,9445881522748330311893),(1165,15089828501747421724676),(1166,30225949706249592599814150),(1167,5839020087),(1168,47834460635191),(1169,495453140528439366),(1170,12080283700),(1171,9408979022452780179644),(1172,1148557007965921461),(1173,423386199232012307),(1174,12885590080),(1175,69827377872990),(1176,30240126828564),(1177,8523276310),(1178,69824827490336),(1179,9445881522748867313852),(1180,6752310062980900307046),(1181,12214501430),(1182,572024229194113079),(1183,81919253839900),(1184,1112523260997050516),(1185,8633945523490613698722),(1186,105007722922016),(1187,636377653753832155586510954692),(1188,819737051435286580),(1189,1108003718115508390),(1190,138001528119390),(1191,262470492037476332793191841836),(1192,1098981675319402643),(1193,846776247359185044),(1194,1107986125593690175),(1195,57179973738535),(1196,1148522370866495638),(1197,855784545856962695),(1198,47834460618772),(1199,631425893227580086235621040293),(1200,42041784819391696973196970703394037831),(1201,9445872501803636400285),(1202,5192923329947815094563755007525026),(1203,14965932064),(1204,1053947328648847525),(1205,571992890495336480),(1206,1139511323186667668),(1207,9335178535351274184721),(1208,4280113056093489889316),(1209,127554691555464),(1210,990898033041580186),(1211,69825297342526),(1212,116010759012502),(1213,1148518522240155798),(1214,522464290582978580),(1215,69825901346878),(1216,1040442026653720711),(1217,1153060608667254963),(1218,69825968529475),(1219,69825901404230),(1220,8560158544446727987336),(1221,572008835561693263),(1222,968374537145335958),(1223,1143997327339405366),(1224,1153060605781213341),(1225,127007486173270),(1226,69827377405981),(1227,68727664451613),(1228,563005484463202345),(1229,35738154885168),(1230,69826370871355),(1231,8560320698775009566884),(1232,562979093835186205),(1233,522463190534496276),(1234,69823350833184),(1235,8523358256),(1236,9445881522749001547998),(1237,262468981064678267941168398340),(1238,2150190453584585897409895756611588),(1239,623995532908949338447685451972),(1240,9335106447525834768546),(1241,522450545815232548),(1242,11990861078954968186946),(1243,157908632631880289472034510006674132418596),(1244,69824827506758),(1245,76473561146694288360972484),(1246,9335097462319832735908),(1247,34088551882790),(1248,8523481120),(1249,75566866777478066511241399),(1250,572024230200983633),(1251,3837377660034230853670),(1252,454892702644117542),(1253,631420149206578397316054794390),(1254,1107989974220161063),(1255,572025879938302044),(1256,46734747541533),(1258,1148555905367113890),(1259,562985691106377760),(1260,563017031415767085),(1261,38388007008285834059677745),(1262,6308495377),(1263,4280059002999135305748),(1264,125357748363373),(1265,4612100396326712680468),(1266,8818336396986193051784),(1267,17613609726801645310645872814238875652),(1268,68727664844860),(1269,1098981675453816996),(1270,8634116660276118233255),(1271,9003042535651304448173),(1272,75566940623001156505264275),(1273,4612208495363965493268),(1274,4612172464368527114300),(1275,8633945525140149616802),(1276,563000536661000252),(1277,454899300049428518),(1278,382843355278901268),(1279,13422952529),(1280,66497856775238581375606917),(1281,9335097462319832473764),(1282,69825297104947),(1283,869299193499615293),(1284,51682751021085),(1285,69824827531334),(1286,1416241615450584450150274533054819426436694020),(1287,75566940623001157109170323),(1288,47833118335014),(1289,9445881522749001547966),(1290,30240126844950),(1291,8560320698775009263749),(1292,68727664844892),(1293,4612208482717434028061),(1294,1107989974219931699),(1295,9003002017000365522965),(1296,1144031964371345448),(1297,47834460495901),(1298,7674566190327676371077),(1299,87970863448087),(1300,562996686222671901),(1301,35737819324454),(1302,6308986909),(1303,563017031415668781),(1304,9076870068535266394247),(1305,292766963879641105),(1306,67626274054214),(1307,69827176415279),(1308,9003056068993060806820),(1309,130299510718512),(1310,69827176357953),(1311,4280131071041755045924),(1312,8560329705973257527462),(1313,495453140528291910),(1314,633896029395861152452834492561),(1315,8560329705973257527465),(1316,633902377769060657947357741201),(1317,77380587633871627382128813),(1318,69827176489054),(1319,562996688168656916),(1320,69826371084375),(1321,2251609936497483573855380341899308),(1322,8633945525139679756445),(1323,495453140528439334),(1324,35738289143849),(1325,3800452665381587591190),(1326,9003038032051945513128),(1327,1107994922022486151),(1328,99515734925349),(1329,139654017376430),(1330,3837377657285250457638),(1331,1031427681311695017),(1332,9076870067985376272585),(1333,69827377684535),(1334,633896029395829624506663829661),(1335,554003234286264390),(1336,604186074354943536044875022504),(1337,77380587633871626778149068),(1338,9076838540034976899143),(1339,4612208493165546078244),(1340,103366241058973),(1341,720662262109503621),(1342,77380329122715877623849120),(1343,633901771608996313068376571972),(1344,1040435979809603759),(1345,69827377725500),(1346,1031430430090764457),(1347,4990022472863264745527480802885670),(1348,633896029395852146353091379345),(1349,69827377684542),(1350,1148524020133937318),(1351,40545916528978668292919869428718125092),(1352,103366240837765),(1353,9076843046387409870919),(1354,572008833883758630),(1355,126457259827241),(1356,16913170549),(1357,8389378077),(1358,1107989974220185766),(1359,1035944471051493460),(1360,9076843046387410083975),(1361,69827377815646),(1362,1022438075987951764),(1363,124807187701924),(1364,77077581330140232613699719),(1365,6308864032),(1366,8781690634858913120422),(1367,77380661420849018577494191),(1368,68916889154720540321382557),(1369,1040432131183132807),(1370,1144019871287713966),(1371,1031423832416747653),(1372,9445881521099733713007),(1373,1108016912255041711),(1374,1107986125795221654),(1375,1040435979809628310),(1376,628947897897755379059177734292),(1377,4280113054993776877613),(1378,6328078753869232509845562166845425766568632177058751040241668),(1379,100615380787239),(1380,118210252169382),(1381,9408965512753543889007),(1382,77077654900917355112841366),(1383,572013784303329321),(1384,59380540940324),(1385,468410098126192648),(1386,69827377684545),(1387,1148524020133961878),(1388,6494006103054195196039),(1389,109960826855465),(1390,1026899886588960809),(1391,68725785501725),(1392,9335106449725394895010),(1393,8523422693281852891271),(1394,9445881510650816422063),(1395,9297978754048064987190),(1396,9298194926832661831741),(1397,1135017067729657917),(1398,262473514794756239832709087236),(1399,69824827285557),(1400,32989040254996),(1401,1031423831812767891),(1402,77077654900915705845399702),(1403,69823350931488),(1404,15302557813),(1405,1035926878865449012),(1406,4362584081),(1407,8523522077),(1408,8560104498502420471974),(1409,125356406022196),(1410,139653278580841),(1411,125356540239926),(1412,15302459497),(1413,138553766936681),(1414,125358553505876),(1415,247614304797868557027942383620),(1416,14905446628855839596585),(1417,109963377123391),(1418,15302295669),(1419,51682885673015),(1420,824257697989820468),(1421,9408979019154983493822),(1422,454896551270432809),(1423,9445602261084499468448),(1424,9003002017000365129797),(1425,6493974569610130817105),(1426,7047444454062500708488),(1427,1747442840008957956),(1428,564567155771003225575670390932),(1429,4612172464368527310884),(1430,6174646304),(1431,130307430523045),(1432,9445872512250003554485),(1433,9445881522749001416894),(1434,752191854459879465),(1435,8633945523490613641361),(1436,8523579424),(1437,64685353584114365721976982),(1438,139100503318685),(1439,68726255534148),(1440,8523571262),(1441,1837526928123895874),(1442,6174760992),(1443,6107168797),(1444,35738154770464),(1445,7181500464),(1446,901253294632539205489865859109),(1447,7121280982050014674960),(1448,14905536726140107472942),(1449,34088551628819),(1450,671100121857540164),(1451,6107602976),(1452,15053020596290735063072),(1453,63777782014020),(1454,69825095532573),(1455,69825095966752),(1456,5963285945831363328468749115490310),(1457,475414314452851475880855633948),(1458,9445872510600199241915),(1459,307041168527758110209454997532),(1460,5704884256),(1461,3837386691973973729321),(1462,8523726903),(1463,77380587633871627382005948),(1464,981897982156210240),(1465,247725470047715335),(1466,1144034165945630846),(1467,9408979023552426025150),(1468,130299510718544),(1469,69827176415291),(1470,1040443),(1471,572024229798092855),(1472,468412298760101893),(1473,5172633490890096238072543470608551),(1474,138546250604604),(1475,69827377799228),(1476,117268165960611931365933084),(1477,563007134804647972),(1478,77075773310486788989911072),(1479,5369356320),(1480,15053020595190820782112),(1481,17282053281004062463399841271317151750),(1482,125357748953229),(1483,68727262240860),(1484,4501528025423478743095),(1485,1153061705090981983),(1486,563013731270230075),(1487,563013731270221853),(1488,468430992672415785),(1489,69827176046639),(1490,8389304387),(1491,69825296998447),(1492,9408979022453853921468),(1493,35062833733974056664997893),(1494,3099395315889445421062),(1495,1098981675453816980),(1496,522476387627212836),(1497,172881056573550247822200849275543070580777),(1498,247725470584791078),(1499,4612208486566060204064),(1500,563013731270271035),(1501,37783211994028203464949828),(1502,468430992672219143),(1503,468430992873758767),(1504,4280131071041889673252),(1505,454893802491289620),(1506,21103644601263457986108502108830941228),(1507,468430992672677920),(1508,869298644079050780),(1509,1139516820879220884),(1510,1459212464192790532),(1511,2251609936497372893390938420232236),(1512,4280113054993441464356),(1513,77380587498732848476881044),(1514,8523702366),(1515,69825297104955),(1516,69825297129531),(1517,58830851940393),(1518,134702322122836),(1519,1067469673342738564),(1520,9334921796642577686697),(1521,108312969494662),(1522,68723839295520),(1523,3837107435808439205893),(1524,1026940575633997924),(1525,8523849790),(1526,968378385771700374),(1527,105011884277854),(1528,6087948021261535060036),(1529,522476387627212868),(1530,69826370846779),(1531,2576128490155799620174094440783916),(1532,12064648055249806393410),(1533,15053020596840490975298),(1534,7084364944011038212124),(1535,144296839210555928168030771995941166981159),(1536,15089819494550180372486),(1537,571992890025566240),(1538,981902380337037398),(1539,15089914069593136472110),(1540,959372835784401053),(1541,8634058124478226407589),(1542,1044935730676441223),(1543,906210193905181372407999758382),(1544,563007134804607024),(1545,14831829024),(1546,77078245480477032680317118),(1547,1177092027266588700038258374334475940649349290594373009412),(1548,134153036538019),(1549,1130537659036631188),(1550,9445602263833278390417),(1551,1135007167897313334),(1552,869294244891959444),(1553,563013732344234075),(1554,562985690770808864),(1555,609136625549358428175966994566),(1556,1108020211259728038),(1557,77380661420849021262217422),(1558,66498484090639526938181777),(1559,9261373532570748764310),(1560,3837386693622905561120),(1561,1468220762757849127),(1562,463906499438460975),(1563,463901001544548359),(1564,468430992672694351),(1565,9076667379610442653865),(1566,123314492361827133067640877),(1567,631423777755100336306609701014),(1568,4612235521360849805365),(1569,6174728224),(1570,1098981675319574685),(1571,7416347802642181816360),(1572,633902378470239620021729198242),(1573,5839142934),(1574,125355600715816),(1575,131404995559591),(1576,9408979023553499766974),(1577,59380607614993),(1578,6174277649),(1579,6678527591384127406120),(1580,8523669569),(1581,5839167510),(1582,69824692879389),(1583,2150190453584401461496005454520324),(1584,83019436843093),(1585,8560194582591139020881),(1586,30225949706249592599789572),(1587,62870636653085369849487496),(1588,6308986897),(1589,9334921799940239065116),(1590,76473782561666368001245357),(1591,69826236964912),(1592,262463237744553761983627837444),(1593,7121298999746791473297),(1594,959370086871089300),(1595,7121298993149721706653),(1596,69827377668156),(1597,5839126560),(1598,5839126593),(1599,720662262109577349),(1600,7121199905710507622416),(1601,1148557007496159389),(1602,51682885648391),(1603,633902378470266619079974944941),(1604,6087988553658181394524),(1605,522476937315917860),(1606,68725584355360),(1607,69827377815614),(1608,563005483121025065),(1609,69827176546391),(1610,3837386693623106936873),(1611,572004987136647197),(1612,770065),(1613,6174728221),(1614,8389320733),(1615,1031427680908943508),(1616,8523538499),(1617,3837161484502867968005),(1618,4362526737),(1619,108307734503444),(1620,9445872506202152771741),(1621,77078356178959722610172061),(1622,77380587606841781669765277),(1623,73752924596187168735658117),(1624,9335178530960543547549),(1625,463926291520200745),(1626,633901773084911518938060529812),(1627,6308986945),(1629,572025878461554743),(1630,130307430326444),(1631,2435051291319650533380),(1632,4362526768),(1633,4949482416688578056024804088381572),(1634,572025877991792695),(1635,562982942461566996),(1636,74357719601440899416244374),(1637,67),(1638,9003042531802678108308),(1639,118209647952019),(1640,123314935128719799530176562),(1641,9003056070092773687460),(1642,571992890830938160),(1643,138554371571901),(1645,4280099517803394138117),(1646,1062977070777794597),(1647,35738289143837),(1648,463901001544704022),(1649,8560329674634894049415),(1650,563013730800648260),(1651,4362584124),(1652,1107986124788383891),(1653,5839142982),(1654,8560329682331811217544),(1656,35738154770461),(1657,105007723020320),(1658,1148524020133838998),(1659,1040432131183288470),(1660,117110136520868),(1661,1139527816666603701),(1662,9335178535360133562461),(1663,1031423832416878740),(1664,1031424932129833108),(1665,33539064520742),(1666,553978492321488944),(1668,4612235521360984342605),(1669,810740302977540228),(1670,1031424932129874068),(1671,75564874335441879278264467),(1672,8523301078498788278405),(1674,981901280825409620),(1675,77078356151936474907336882),(1676,954849442665644116),(1677,139654017433777),(1678,9408979018054733668509),(1679,1040435979809603750),(1680,47834460635158),(1682,1393962651979258630728558080276634832304717868),(1683,9076870067985376010409),(1686,1040457421293019305),(1687,8412679160296561352741),(1688,563013730800533564),(1689,14831714336),(1690,69827377872983),(1691,7896161314639688401041),(1692,2150158272886700134584118252052486),(1693,4612208486565254938669),(1694,16040902799),(1695,391858251249369095),(1696,1468229559052197894),(1697,262470492037476332790507159556),(1698,495452590436589606),(1699,959366238378991749),(1701,40878466961410820634091620507504132230),(1702,761196308023378055),(1703,8449599694789079015572),(1704,14831771680),(1705,74357498236005667703169159),(1706,9408839397120100843670),(1707,1107989974488637606),(1709,1393954483540714657378122416727341194811588612),(1710,47832447107091),(1711,14905541226988472623148),(1712,19275834343267866352692088810019897350),(1713,17047404639),(1714,262460819745340580137078677510),(1715,2150158271677700505475193753354244),(1717,4280099517803394310164),(1718,8781690621112601616550),(1719,589330189420618157237992784041),(1720,118211661512887),(1721,4746561748331088951190638287765637),(1722,572024230133956687),(1723,8560329705974398263431),(1724,5172633493308538258687149508755618),(1725,68725785665601),(1727,562985691710398505),(1729,8523358249),(1731,9076870068535266394151),(1732,1071983720276615337),(1733,563013730800648212),(1741,6174670865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0c1748a650eb1 0x15d42ad809d0712 0x1c9c5fd846b08e6 0x1cdc07e8cbf0e5e) (w 0x13340228ccb182e 0x7f204ec9030932 0x7cc5068bff01fa 0x13340228455101e)) (q (w 0x21743b441fd97b2 0x21345ec83a703fa 0x1154665868d013a 0x240c24c84cd008a) (w 0x21e204ec3e70a16 0x31f20fec7f3167a 0xc2c682473788d6 0x332c3c482b50d8a))) (q (q (w 0x2ff414882b58e6e 0x133422a868d162e 0x146428589030932 0x1b1604e83e70a36) (w 0x21341488b170569 0x1a341f3809d0d8a 0x240c24c84cd08aa 0x27628d85190a16)) (q (w 0x156a15ac3a7134d 0x9c23981f105d2 0x2e4c48e8c650686 0x180a1d3c04501fa) (w 0x142c15a46038042 0x332c24c84cd08aa 0x1b165fe884c856b 0x142c22a83a7056a)))) (q (q (q (w 0x1264266851b0a32 0x2de215acccb1206 0xd0c379846b08e6 0x1a9407e8b930d8e) (w 0x22345b188c9111e 0x11407b884d110a 0x332c5c08aec8e73 0x1cdc3b4c50b08aa)) (q (w 0x332c04e82b50e72 0x126426684550a12 0x146c28c850b1206 0x11448d8bfa813b) (w 0x1f7455f87ea856b 0x156c0ad836d1562 0x23e423584730aea 0x126426680f7056a))) (q (q (w 0x1ce62c1851b0a12 0xf1c3ac827b14c9 0xdb41c1838905d2 0x11cc2ba855b02b6) (w 0x1cbc3938bfb08d6 0x1145e4873901fa 0x146c28c8499099a 0x19bc12088ee8e73)) (q (w 0xdb417e83c7100e 0x11cc42c855b0d66 0x3dc42582b511f2 0x5bc2848499099a) (w 0x217c28d87db06be 0x1ce458b801f0a32 0x2ac215ac9031996 0xe5417e473982de))))) (q (q (q (q (w 0x1fc449487f2901f 0x2c5c425485d8e72 0x1bbc333866f101e 0x1f6c363871906be) (w 0xad442e885f10c2 0x142407b858307ce 0x27428d85191206 0x13340228b0e856b)) (q (w 0x1f724e9cccb1237 0x29961e382f902de 0x1c1423985af0685 0x9ec0db8a6506da) (w 0x8401381f503e2 0xe9c07b8bc913a6 0xe9e26680451996 0x9ec1e3836d1765))) (q (q (w 0x246c010802703ea 0x217c3ed816f06be 0x1bd21d3cccb074e 0xe8446a88f3056e) (w 0x3dc42e86a5162e 0x146c28c89030a12 0x246e3638caa91e7 0x217c43088570fb6)) (q (w 0x27415a83a711e6 0x115428484991206 0x27628d85190a16 0x6245d8891d03e1) (w 0x2cc43982e105ce 0x2cf407183650552 0x23b43f686650d42 0x2742fe85fb10b6)))) (q (q (q (w 0x115402285190a36 0x240c25b84b9099a 0x27666584990d1a 0x2ce21f8ac712fd) (w 0x21da15ac85d17f9 0x17221d3c8f515ae 0x25341e5485d83c2 0x2fbc17e48f38dde)) (q (w 0x8aa4a6c6710d6e 0xbfc1c783930306 0x2fc24e9c01f05fa 0x29963788bd30c0e) (w 0x2f9a4b0c46b12c1 0x8c0fa4ab1803a 0x17d41488ac7803a 0x2d8e15b897a961f))) (q (q (w 0x2de62fe85fb0cc9 0x21dc39c86a5175d 0x19225c0cbc90fe2 0x1d625c9c46b08e6) (w 0xcbc166427f84fe 0xe8c5024bb38316 0x9c16982cd03ea 0x2ecc22a8a0d0042)) (q (w 0xb32506c68d0972 0x2dea5e9c18b0462 0x2e9c3ac4b7b8d82 0x1afc21b4be797a6) (w 0x2fbe382870308e6 0x7d43308ac31239 0x1d640c582d3059a 0x2dec5f38bef071a)))))) (q (q (q (q (q (w 0x1a3425b84b908aa 0x1334022872f0e4e 0x2b0e66589030932 0x24c45f3c19118c9) (w 0x240c266804501fa 0x1a3425b84b908aa 0x18ac3824bf18932 0x191e32381f497fb)) (q (w 0x2fc6498818f17e1 0x168a60bc38317ad 0x2b0a2d1c2ab0316 0x6441f382d3055e) (w 0x32ae34684990972 0xd122d1c1910b45 0x16bc5ff892f0a26 0x1cac3a7876711be))) (q (q (w 0xab41288bd30eb2 0xb4c16681f103ea 0x1334022818f0042 0x12dc25c84551206) (w 0x1d62289c4990d1a 0x1d9e47f833d0712 0x1d645ff874f11bd 0x52c2ba4bff83e2)) (q (w 0x2ffa65ccbef08d6 0x2e9c28b8b7b0516 0x8c56384b516b6 0x17bc2fa801d004a) (w 0x13340228bd51996 0x2d6e48184990d1a 0x113c6328acf1a81 0x146c3c384b50ade)))) (q (q (q (w 0x11466580d30e5e 0x2b424c868d099a 0x1d7a66ccb5b1206 0x1c0c5f786c10516) (w 0x12d45d382e90a2e 0x940118ac703e2 0x2745ad8cd9003a 0x126426689031996)) (q (w 0x2bb25adc68d17aa 0xc1c3814cd991f2 0x2f541a14cef8d82 0x26a682c5170a16) (w 0x33bc68284730fde 0x2b0c15782d119b2 0x114665818f0316 0x12e44e88903099a))) (q (q (w 0x146465585170a16 0x1a345ea8499096e 0x28342898ac28137 0x12dc04d82d3055e) (w 0x13340228bd51996 0x26e48184990d1a 0x2f5428b8cb917f5 0x52c2278bee8a27)) (q (w 0x12d42b9856f0fdf 0x332c04d8c010a26 0x1a34266804517aa 0x7ba04dc9030932) (w 0xde417483450462 0x1c1423984bc941b 0xb3c3b38a0d0b56 0x1c9c3b58c170b46))))) (q (q (q (q (w 0xaac07e8bf101a2 0x332c5ad89d10136 0x1a34266804517aa 0x217a04dc9030932) (w 0x63c5f347679702 0x1dae02284551996 0x2c441418cbf03e9 0x332c393872d0eb2)) (q (w 0x13dc0484283808a 0xea45ff873b0862 0x944588828f0746 0xa0c01081f103ea) (w 0x1dac16982cd055a 0x11422a8ccb1766 0xa0e357880e8123 0xc0a147c78f0cc9))) (q (q (w 0xd7c43143a98d5e 0xe5440144318fba 0x7c3578a131892 0xe54401839889ef) (w 0xa043ac473b803e 0x116430a476b8516 0x9fe144827e941b 0x9fc1288cbf03e1)) (q (w 0xa2666587270eb2 0x237a398c32b0e61 0x1cec17c4ac3997e 0x199416383b09623) (w 0x7bc65f85ad02c2 0x55a163cccb03ea 0x55a12dc25904b6 0x96c0f7825504a6)))) (q (q (q (w 0x26b414481ee84ab 0x97c13145ad9996 0x12e422a8c6484bf 0xc2c3c94263896e) (w 0x63c49844f589ea 0x2f0c1314b5b81a2 0x2e065ad84990d1a 0x126445286bb026d)) (q (w 0x197436b41378a4a 0x237448d88ec914b 0x246e47887ed1112 0xc8c1d283d90f21) (w 0xb442ba87730ef2 0x23e4235847307d6 0x2443b48001055e 0x240c24c84cd0d1a))) (q (q (w 0x24625985170a16 0xf6602280fd1701 0x332c1ec8bdb0121 0x12cc24c84cd1206) (w 0x319448e8ca28123 0x199466c878e87b3 0x1dbc1a2830b16f2 0xb4c3be877b0316)) (q (w 0x415783eb05a2 0x21cc1ca83a88617 0x9445ff88f11112 0x7c415482ad036e) (w 0x63c5ad8bd305a6 0xc2c632891d07b2 0x332c34684b30122 0x133402289d101ee))))))) (q (q (q (q (q (q (w 0x145c28589030932 0x1c9c0b288ba8123 0x11466580ad01a2 0xc2e4818499099a) (w 0x2de425e82c9058d 0x1a3418585fd0866 0x126426680451996 0xa440688903015a)) (q (w 0x1a3424c80910972 0x7bc12a81cc858f 0x95615682c9024e 0x1e4c188830f02ad) (w 0x1e4212ac2550cca 0x7d40e682c9042a 0x52c0b18cbf03e6 0x1c9c39f800504aa))) (q (q (w 0x332c05687250e9a 0x11cc23a878f0206 0x114056872d11f2 0x2b0a002cccb099a) (w 0x1c9c15682c904fe 0x85666587250e9a 0x1e4c1098a0d0c91 0x1e3c3d182150cca)) (q (w 0x84e66580ad0e5a 0x1e4c27a830f03d5 0x1e3c10982ab0cca 0x23e42358473000a) (w 0x1cb4163891b17f6 0x12e405680d11802 0x1a34284850b0122 0x133402289d11996)))) (q (q (q (w 0x15ba002c9030932 0x2b40688c65089e 0x1a3400284b7096a 0x126426680451996) (w 0x2092002c09b1206 0x344600846b089e 0x12dc25a8b970ade 0x133402280050a32)) (q (w 0x332c24c868d1206 0x27428d8b0e800b 0x24a40fe4091800a 0x215c4108b1083d7) (w 0x1d9c0f588611096 0x7c40db81030d8a 0x17d407b801d0046 0x1404e80c31206))) (q (q (w 0x146c28c85090122 0x113c2b8401d8136 0x2b46658c6502be 0x942fa8045004a) (w 0x1a3448184b5099a 0x74002809d0932 0x7646a87da800b 0x12d4266802508ed)) (q (w 0x332c24c868d1206 0x255a0f5c5ef0123 0xa243c389c71a82 0x1cbc39685ad0eba) (w 0xf9c11c82af055a 0x12e443382d3059a 0x1a340c88bb11996 0x32fc08188de8427))))) (q (q (q (q (w 0x11ac239864d0526 0x30042598bfb192a 0x32466587250e9a 0x240c022821301a2) (w 0x1a345d88499099a 0x191c56842158322 0x15bc2488d41197e 0x3240688191042a)) (q (w 0x141098c010f0e 0x126426680451996 0x347443042139206 0x7436282b50ece) (w 0x2eac30382910206 0x142428d85f50c02 0x142c1809b0d1a 0x3dc109809d0186))) (q (q (w 0x17bc2fa409b9206 0x1a3404d84b507ce 0x1264109809d000a 0xf9c09b8d668137) (w 0x2e5c25a80910ade 0x11404d8519120e 0x1a3448180ad099a 0x2740028ccb0932)) (q (w 0x10447340058426 0x342a020c10109a2 0xe545bb40918062 0x1740f9409b8d5e) (w 0x162a78004813b 0x4060c5833b0599 0xbb40df86fb19a1 0x1a346c5413785de)))) (q (q (q (w 0x16da10ac4990427 0xbcc1d74255837e 0x1be4311828e84ff 0xa3e08587ac8513) (w 0x6c215ac0fd16a5 0x7c48442c78c32 0x8ae00f822a8593 0x201a179c01f12bd)) (q (w 0x7c1a9430f803e 0xd1600f834e8623 0x27da1a7c01f135d 0x7c52a4353803e) (w 0xf6600f88368753 0x25a223ac01f14d9 0x7c1cc4477803e 0x15c600f8ae08733))) (q (q (w 0x2b322fac01f1361 0x7c5224601803e 0x1be600f8af48c8f 0x2a22006c01f0019) (w 0x7c52446fb803e 0x1d3600f89648e7f 0x4a3b3c01f166d 0x7c00b4013803e)) (q (w 0x1da600f8808802f 0x250a3b7c01f1151 0x7c6054779803e 0x1e3e00f8d788efb) (w 0x35ca3c8c01f1add 0x7c4f64793803e 0x7e00f89ca900f 0x23b2002c1e90009)))))) (q (q (q (q (q (w 0x8d45b04809972e 0x67611b819c904b 0x20de0128ccb15d9 0x7ba454c6bd1731) (w 0x9ec1e348d584f6 0x239e00687e091bf 0x1d72483c6a50de9 0x2a343d9490986ea)) (q (w 0x2cac53086de9237 0x1cac5c4491d8c12 0x3400b87b29287 0x5c00987b492af) (w 0xaac69f495f801a 0xf441aa82c892cb 0xb241e54969879e 0x25a414c829d06a6))) (q (q (w 0xf441ad82c892d3 0x4c47349af879e 0xa7416448e7802e 0x20624d8c3cb07a2) (w 0x272e0c2818119fe 0x2c00881831235 0x1de248dc015030a 0xb6416e82f30572)) (q (w 0xbce35083591832 0x27b600680170f31 0x27de1648779079d 0x1c644d8835d069a) (w 0x18ec2dd8206941b 0x86c14e819f1312 0x110c598861d0e1a 0x26c4231811b0a76)))) (q (q (q (w 0xbcc60c8ba901c6 0x1b1c35083591252 0xb241e4411b8e32 0x2a1460c88210ef2) (w 0x1c6435083590236 0xf2c1c787788237 0x1de458f45bb87a2 0x1c362dd834d0ae2)) (q (w 0x2502522c1a90415 0x20401d49418cce 0x292619986de8077 0x334a52ac65d059d) (w 0xcbc3ae4a6d8bce 0xce43ec4a898646 0x2b3652a86da9587 0x2b860c2818105bd))) (q (q (w 0x1bcc04280870c39 0x18843894aed828e 0x54005879c95eb 0x10ec0ea82fa961f) (w 0x67c0d3861d0732 0x3b44f586f31832 0x1abc15b836501ba 0x1e6206ec6a10d8e)) (q (w 0x69c53640ed80e2 0xd144a94b118d4a 0x27da1cdc39b0732 0xd2e4d8834b06b6) (w 0x256a4a9c371129d 0x246c3b4495b8216 0xb441918ac493ef 0xf9c2bd8727055e))))) (q (q (q (q (w 0x26c4194ac58972 0x27aa58fc8471062 0x22259bc6a5034e 0x67c57686f308ce) (w 0x327c0a382d90cfa 0x7ac10a4aed988a 0x2d8614e8c7696a7 0x20cc48180f715ad)) (q (w 0x2e06002882f1062 0x720f5c1eb042d 0x217a00ec6c502de 0x3dc00e8a0d074e) (w 0x146c362891b1206 0x765c081eb0a32 0x48c02680ed09d9 0x274406187d902de))) (q (q (w 0x203c17c82bf096e 0x20c441986af072a 0x1a3424c84c5095e 0x56c40d40ed800a) (w 0x12bc10b80c30ae6 0x12142b243a7898a 0x7a407cb331426 0xe9c076401f8732)) (q (w 0x1da2076c90301ee 0x20cc42387d902de 0x2d825c0c7f71062 0x1fc41ca801f02de) (w 0x1eda5b0c91b10ee 0x5cc5c4c5750922 0x2d84506815b02de 0x2e0448d890301ee)))) (q (q (q (w 0x12443e1491b800a 0x1f0e0ad816d0aea 0x1bcc1238241040d 0x1eac0ea82ff0cde) (w 0xd9c09180e101ae 0x3dc00f87c31016 0x200c26284af1206 0x218c3ef86af0d8e)) (q (w 0x146c5c0891b111a 0x7407685090a32 0x762a78b17000a 0x3b648180f7074d) (w 0x1cbc2c284f50cc9 0x12e416982d119b6 0x38c1cd8300874f 0x21dc3f8885f0d5e))) (q (q (w 0x20ba1cdc8471052 0x13d641887d9167a 0x5b42ba84910f81 0x131406e8b3b02b6) (w 0x15d424887be81bb 0x215a2c2c15b02da 0x22ec393861907ce 0x19bc0b280fb0de6)) (q (w 0x12e43f081d505fe 0x206c06180e101ae 0x1abc00f83670b0a 0x12bc06e884b0ff6) (w 0x3dc665868d098a 0x1b1c24c84cd008a 0xd8c0cf89ea81bb 0x1f6c3eb86010d42)))))))) (q (q (q (q (q (q (q (w 0xe6c27a80dd0fba 0x4c00c40dd81ee 0x3721cdc00d002e 0x142448180050206) (w 0x7465b851b0a32 0x5ac4ee40dd8a9e 0x96c31385b28b0b 0xab4197894f024e)) (q (w 0x9c1698653059a 0xd0c3a18c010972 0x22ec2358b430e4e 0x332c0b28c7d01f6) (w 0x126434684cd008a 0x146c28b850b1206 0x153c00e80dd196e 0x60c4bd87fe803b))) (q (q (w 0x1aec27c40dd830a 0x194e13d894484b7 0x98a147c28f10ed 0x12dc16983a7004e) (w 0xd9c37942638972 0x115c1f543a78c32 0x22ee15f8cf69017 0x255a48dc01313d9)) (q (w 0xe3c11549458026 0x25ee28c80ec92af 0x21840fe851b03d5 0x316c4bd88f50206) (w 0x7400288490a9e 0x27b64e887f283d7 0x2d86447849902de 0x238c47c83e71a85)))) (q (q (q (w 0x30344c085eb11d6 0x256c1dd80fb09da 0x13342dd87af008a 0xd7c07080d70972) (w 0x142c28d85170fe6 0x22b43468499042e 0x30c4bd88f5105a 0x240c07b8b611036)) (q (w 0x14424854f03d6 0x12bc262801d111e 0x259407e8262905b 0x30c41688790556) (w 0x240c07b8b611036 0x126426284af12f6 0x2124456854f0d1a 0x7ae0f5801d000a))) (q (q (w 0x25ea416c2b719ed 0x1400e88490a9e 0x2d862a78cb691f3 0x12cc2c74b8183d6) (w 0x20b4475857b1702 0xb7c471898f0312 0x21e415b8d0d0b2a 0x23e447a86a10c0a)) (q (w 0x74424868d0186 0x23d22c7c217000a 0x21244bd851b03fa 0x742a78605000a) (w 0xa141d741fd8b1e 0xc2c430437586ea 0x153c0f5801d03fa 0x17ac6318c7c8617))))) (q (q (q (q (w 0x10043c68ac511c6 0xf8c02283ff115a 0x142c45f84b908aa 0x163e24c868d096e) (w 0x17a467b8681148d 0xc2c6bd858e91f3 0x21e447c88eb00f6 0x126426683ff117e)) (q (w 0x7f4430890301ee 0x14424854f03d6 0xccc131458f803a 0x163c15580fd05a2) (w 0x133402288ad0d1a 0x7f443089030932 0xc2c2a781eb003a 0x153428c8b52803b))) (q (q (w 0x20bc4188bcb108e 0x153458b41eb800a 0x7ae06181eb03fb 0x1bd4038806518ad) (w 0x1a84071816f0246 0x240c42387d901ee 0x12dc2a682150a36 0x7ac00284990d1a)) (q (w 0x72a0f5c005105e 0x157400e426384b2 0x20cc0f588388617 0x2bb20f5c01d000a) (w 0x291a2c7c8fd0d42 0x347a47ec7b50bd2 0xc7c115498f83ae 0x17ac3bc820e958b)))) (q (q (q (w 0x2e22576c1a7150a 0x5cc0ad80ed0a36 0xe4c4ab4b5382de 0x2e065f0895b12af) (w 0x2d4e1858b5303d5 0xf9c39389610f19 0x13b407e8aed0fd2 0x640318b810fba)) (q (w 0x39c02286a10972 0x1fc43eb80c301b2 0x2f2459d881b1372 0x145c285851b01ee) (w 0x3b44bd89030a12 0x1a3424c84c5095e 0xc2c5a98ccb003a 0x18c103496183d6))) (q (q (w 0x146c0764b3b83a2 0x2c5c4bd86c516a7 0x25864b081eb0616 0x21340b78b530fb5) (w 0x2e06630881a92f7 0x212a5c4c4c5095e 0x25ec5c44b998206 0x25ee4b081eb0616)) (q (w 0x23e41b6897f10b1 0xffc2768b9912b6 0x38406b87e11372 0x2d4c48187db01ee) (w 0x7ac24c84c5095e 0x2584185897b003a 0x9743a981ca83d7 0x1c1454a8bef0b5e)))))) (q (q (q (q (q (w 0x146442384f506f2 0x20d464b8cb70a2e 0x12642668045000a 0xc2c00e81eb1206) (w 0xf8447e879c8397 0x11ac62c834289eb 0x142c40d815b0aea 0x13142578cb70a2e)) (q (w 0x133402283d501ee 0x7ac18589030932 0xd0a0e5c1cb003a 0x1afc382847312fe) (w 0x1141ea8a3d06fe 0x744818499099a 0x30c10b84b908aa 0x7ac24c830b0396))) (q (q (w 0x69c66941cb8d1a 0x34b45318d2683d7 0xdb44ad42178d66 0x2586315864a91fb) (w 0x344022872f0a25 0x240c25c84cd0192 0x72c00e868d0932 0x1c12289cccb0616)) (q (w 0x1e52316cd5f0c5a 0xf4c3c4862d065e 0x1afc51e462d88aa 0x18b6200862c8f2b) (w 0x197416883a50ae9 0x11ac23986ff0e0a 0x2f643ca862d0686 0x115425983d30d1a)))) (q (q (q (w 0x23f43da462d808a 0x11cc07080d70e0a 0x142c0b783431036 0x13b447c88870fd6) (w 0x2cc4e883ff095e 0x3dc26680450c5a 0x7424c84c51206 0x11541e9830b0396)) (q (w 0x346c2e347958a26 0x17a44c081d908d2 0xffc43488710686 0x2fec12c842291fb) (w 0x23f4200897f087e 0x206c07080d70f66 0x114316886302de 0x240c3ee80f7099a))) (q (q (w 0x1314257850b0a36 0x7437b80050932 0x11541e9830b0396 0x3b2211c7950a26) (w 0x237a076c4230616 0x11cc382864d06da 0xd7c059834308d6 0x211c316883302de)) (q (w 0x146428b850b0a26 0x3dc4188835003a 0xc2c48184cd008a 0x72c24c89d10fb2) (w 0x1fba211c00501da 0x12dc2b9856f1802 0x743468423096a 0x133402288350396))))) (q (q (q (q (w 0x1407689030932 0xe245f740ed8616 0x8d439787270eb2 0xb4422a8cef004e) (w 0x219415584b905a6 0x2bbc00e430b85ca 0x324a00ec0ed0396 0x74076c5f90bfa)) (q (w 0x75c2d988e48397 0x108e2fd85f9036e 0x210c48180f705fe 0x153c289c005003a) (w 0x216c43986af056e 0x72e00e81cb11e2 0x12e446e80c31999 0x1a9446e462d97e6))) (q (q (w 0x1b5a316cbf30c5a 0x1e562fe85f70a32 0x23b446e86a103d5 0x12f42f4879507ce) (w 0x16cc1f188e51172 0xaa417384cd0c5a 0x240c07e81050cca 0x10cc2fe868d0932)) (q (w 0x153c45185fb0bf2 0x74421885b0396 0x1abc4784005800a 0x17e42a786ff0a26) (w 0x199415588730552 0x17ec34684990bfa 0xea2002c01d000a 0x5bc2dd84750532)))) (q (q (q (w 0x72e1558b78803b 0x16720f5ca630b89 0x9d453142e78afa 0x23e467b8d6d05f2) (w 0x274c560443383ae 0xd4a289c2b70486 0x150c565457d9876 0x15f615b857c8c5b)) (q (w 0x29ba332c1a31405 0xd9453c47958c46 0x228e30c822a8fdf 0x338a47cca030455) (w 0x2a9c47c48fd8bd2 0x83c13285f514ce 0x1ec2f588f98416 0x5c41e3497b834e))) (q (q (w 0x167c5ef859a947b 0x38c1a282d894cf 0x29e668d85c294df 0x23e60d3897311f1) (w 0x12f2565cba312c1 0x8bc3254b53808e 0x166c01b8bde96f3 0x93c1154b898b3e)) (q (w 0x10e41fe890c9733 0x171c1358d1b08f6 0x19c0ec8981081a 0xae40cf822a80cf) (w 0x16ca1fec2dd05b2 0x10920e1c6270386 0x1a4c25a44258c1e 0x243632c89b68c4f))))))) (q (q (q (q (q (q (w 0x26de3ed835f1099 0x2e8e327846f0c95 0x118c5d9c4fb0a75 0xbcc08e89b09793) (w 0xa144b042f386b2 0x2f4e31085c69363 0x240c177847116a5 0xf725a9c49909a2)) (q (w 0x9940f34bdf94be 0x996061881a83cf 0x2f9e3bc83bb1aad 0xbfa445c88b0add) (w 0x42c3ce4bef820e 0x6544a74bf1820e 0x5bc1d483d097e7 0xd2e0b7834a97ff))) (q (q (w 0x302e20184011a85 0x2f4a0e3c1c718e1 0x9d417c4bd387fe 0x30ee0eb8d89042e) (w 0x3032624c4910c99 0x1d1262bc95b0776 0xfee68f82bd07f6 0x832554c5eb1551)) (q (w 0xdbc4844be797ce 0x242611a821886df 0x1d322d1c18f0b45 0x181c44b4c5b84ce) (w 0x3dc0594c638de2 0x20841644c71899e 0x249a649c71118ef 0x18d43874c9586be)))) (q (q (q (w 0x1fac3eb85710592 0x325e363835d06be 0x1b1c38784851665 0x26e45288c0a9947) (w 0x32de08184ce9957 0x219a65cc101113d 0xb22369c2cd0da6 0x264449b83cb0482)) (q (w 0x51a666c35f02de 0x167c2cc80310dca 0x5bc07182e28dcb 0x1c60388a7a99a3) (w 0x1c0c31586291219 0x1b92486cb7b0e0a 0x1b9634e83f101c2 0x167a669c0650245))) (q (q (w 0x2f9a163c599058e 0xb1a5f3c6b303ae 0x109c09142c78d3a 0xfc40d7859e884f) (w 0x338e02a85c899b3 0x12dc4458c010f0d 0x29e23c3c68d0932 0x1bbc1e686670cd6)) (q (w 0x15d41b686b702b6 0x11cc235855b0dfe 0x145c285834308d2 0xffc02287870a12) (w 0x12642a689b91206 0x178c626455b8dee 0x31362f1883894f3 0x142e78ccb0ab5))))) (q (q (q (q (w 0x33fe2f187d88ab7 0x25741f181fb0b3d 0xc841af8cff019e 0x29e434e857f0ab6) (w 0x1f720fdc0050b9e 0x58c49a495d93a2 0xf4415187c10922 0xaf468f45bb8b76)) (q (w 0x75c10687790772 0x25cc2dd816f12ba 0x8321dcc5cf0932 0x1f8a2ddc9730ef2) (w 0x16ec03d89359446 0xd741a6835f100e 0x142e781fb0ab6 0x156e2f1884083f7))) (q (q (w 0x744aec9d10fd5 0x20742ad81fd10e2 0x7ee002849903f6 0x1fda682c5e31091) (w 0xf6c1634d078bc6 0x13ec0098017001a 0x341c63b8b331946 0x1aac493893708c6)) (q (w 0x29e434e857f1a0a 0x18d458d4d0b8b9e 0x341c63b85711637 0x342e6858a791a0a) (w 0x12642ee89d10fd1 0x21e2689cb050696 0x27443f9801d162e 0x7624c84c51ac6)))) (q (q (q (w 0x13ee59984fb101d 0x1a743558c77124e 0x344c262801d1667 0x203403d8972803b) (w 0x344e31a85c492e7 0x1ec2bf88bf0d56 0xb4104820d036a 0xd342b88779100e)) (q (w 0x342c4b9801d06ba 0x257200ec2c30b9e 0x20742f188410696 0x12640fd801d11d6) (w 0x178c417401d800a 0x1144c584bc805b 0x240c2b78025015a 0x146c53f84b71372))) (q (q (w 0x33fc34684990a9a 0x1a740168c1919a2 0x740028ccb14f2 0x7ec1ac802c83f7) (w 0x326a0fdc01d000a 0x58c609434b8a36 0xa8c14c87bf0e9a 0xd2c3ed495d8d3a)) (q (w 0x15744ae89910697 0x201c104495d9606 0x2a140d386650ef2 0x17bc3f4498b8afe) (w 0x262c668854d0bba 0x25cc00e85cf12ba 0x257600285cf03f6 0x201c428807b0b75)))))) (q (q (q (q (q (w 0x25741ae834d06b2 0x7400285cf03f6 0x146c0af817883f7 0x207442c8cd10fd6) (w 0x24a20bcc01d03f6 0x341463b86ab09f6 0x342c3508c1914f2 0x7ee2ad8d0b06b2)) (q (w 0x13ee4308b331605 0x24a408d8bc9126d 0x1a84668898b160a 0x173c26284af09f6) (w 0x25ec2ee88da8237 0x83227dc8b710b2 0x1de4403885100f6 0x46c1ae834d06b2))) (q (q (w 0x5e40fd897309f6 0x142e784c5003a 0x255c083830e803b 0xf8c5aa84268237) (w 0x3dc0b786e5058e 0x15344e889030fb2 0x173c24c82c30bc6 0x341453c8c4d0d1a)) (q (w 0x1143b841798e32 0x240c2b780ad019a 0x1a3424c84b71372 0x1e620fdc51b0a9a) (w 0x38c4a880f719a6 0x7ec3ec890302de 0xb466c85e30a9a 0x31342e7857f02f2)))) (q (q (q (w 0x29e434e87191a0a 0xd643738a7082f3 0x156c2bf817906ba 0x173c6658a790d3a) (w 0x29b20bcc01d000a 0x12920fdc3f10352 0x99418542c798c2 0x240c3c380f701fa)) (q (w 0x12bc1558d3f1372 0x15343468499098a 0x9945f38b0684cb 0x177451187e902de) (w 0xc2e2e78b0900f6 0x10b40b1859706d5 0xa6423d86710f82 0x26042e385c90546))) (q (q (w 0x1c6447e840d03b2 0xdae03d857f0d3a 0x131425780d71701 0x7ec1b587b2884f) (w 0xf74696447b8d3a 0x1534213847b18ae 0x11ee0b7869d03f6 0x1f7462b811b0031)) (q (w 0x7ec0fe8a2308f6 0x173c2bf86650d3a 0x1314257830b09da 0x171c3108b6c8033) (w 0x109c3f0840d03b2 0x7ec2a6816f08f6 0x2144581834b0d3a 0x2c5a00cc5cf0032))))) (q (q (q (q (w 0xdac08dc4c51ac6 0x358c21387af18ae 0x7ec38c84c502de 0x218458289ed0d3a) (w 0x173c24c8019117e 0x17743cd40198e32 0xd416e806701b2 0x16ea033cb090b9e)) (q (w 0x19c15c830b900e 0x262c584807b1312 0x332c25780190d42 0x5e44b9801d0e32) (w 0x206a00cc0050b9e 0x1ed2033c0d7020e 0x21c462b8067058e 0x288c3f5816f04ca))) (q (q (w 0x236c2a68aed10b2 0x22dc2ee88eb00f6 0x25cc66584c5095e 0x24d442840678b9e) (w 0xd64403820d00f6 0xd741e0834d06be 0x173c0bc80670032 0x6600e8719000a)) (q (w 0x23c442d81fd0771 0x177446e8b331316 0x13142f1884300f6 0x142e788e51046) (w 0x23c200ec0191172 0x6400e871901da 0x19e03d830a803b 0xd3403385e31085)))) (q (q (q (w 0x239445c801d06ba 0x6600c80050b9e 0x6400ec5d70009 0x3b64b987f68033) (w 0x2c6a0bcc1eb0b91 0x7ae2b8835d0592 0x1e72132cbe112ad 0xb1e00b800d0026)) (q (w 0x12185c5d711b5 0x21f4219434b8bba 0x221c0fd81fd10c6 0x142f188330bae) (w 0x221434e887f0dee 0x344a1b5c0190696 0xee6355822b100e 0x2dc4213c3ed1375))) (q (q (w 0xee416086850956 0x7ec3d586650812 0x1a7455486ab0afe 0x17742eb8885110e) (w 0x21fc1b5888f0d8e 0x173c40185e31066 0x332200cc019000a 0x17545e0436b8d66)) (q (w 0x1b2429786f28867 0x12960db8bd288f7 0x284a27dc4ff0959 0x1cb454444ff8c76) (w 0x1b9e36588a28dcb 0x1bc23b8c5a3059d 0x1b9e18886ef0dce 0x1bc227fcca309fd))))))))) (q (q (q (q (q (q (q (q (w 0x186e188822b0c36 0x208e07b816d0245 0x1ee2451c2851511 0x18942a348fd8c6a) (w 0x24d60c582ce8a8f 0x4c24aec0e11401 0x140c25645018a02 0x270c18f8503817e)) (q (w 0x39468c498b857a 0x26ee2b08d549323 0x29a24f6c2b71a8d 0xadc4024a018d62) (w 0x29a63528cac900b 0x2f6a4e7c689139d 0x1a9466c4a6d8bc6 0x26ae1eb89aa94e3))) (q (q (w 0x319253fc69919b5 0x176c26e4b1b87a6 0x1e3e357878e89bb 0x34a599cccb197d) (w 0xf5425e40d39996 0xd1e37b8346897b 0x29da517c695145d 0xb944fb4a778d22)) (q (w 0x2d5634a8c4093ef 0x325a524c6951491 0x17a40334b818e32 0x2f062aa8c9880cf) (w 0x1b9a1fecc1907f9 0x1a4c69846e78d3a 0x2f6e34a8d3a9793 0x1e4a4efc69b13bd)))) (q (q (q (w 0x1a5450d47938016 0xd0e1ea83429437 0x10925f0c7191999 0xf5460544258bee) (w 0x151e2fc854697cf 0x2532605c6890db5 0x1a5c186494d8cfa 0x163e1b2858e861b)) (q (w 0x356a34bc68b1239 0x247c5a9491d9356 0x1a841b289509357 0x165c1238cbc92a3) (w 0x19f437986830986 0xb64350853505ba 0x258a078c36501e2 0x5cc3c9459794d2))) (q (q (w 0x258e19f8a1a8f27 0xbca0e5c68f0395 0x5bc3e142f38e32 0x1a5e2ee86968f87) (w 0x250248ec6931239 0x16aa50dc36501c6 0x1fe41e84a6986da 0x19f418147f98dda)) (q (w 0x8e43254b538ce2 0x2dbe5b789369883 0x67c34082b90771 0x1a841b287ef188a) (w 0x2a4e5498704988b 0x2976350835114b9 0xc0c2e684e10f1d 0x23f40ee86350bca))))) (q (q (q (q (w 0x1abc2bf898b0456 0x33c3ee44e18732 0xa34142875e9317 0xff62fa83fc98af) (w 0x1382632c2bd09c1 0x1b1c68388fd0bea 0x204c15b86a11a0a 0x29e42eb855b0afe)) (q (w 0x1cdc4dc44e18b9e 0x142c1a147378932 0x133c02287870a2e 0x26e439b87878932) (w 0x1c1239bc4990a9a 0x15344dc8a95094a 0x325e1bf8704894b 0x1df2632cc650455))) (q (q (w 0x1864501859908f6 0x15fc34e831118ca 0x33fa188c8fd0d8e 0x131420483111446) (w 0x15fc2138d07095e 0x29e434e85cf189a 0x1401685d70ab6 0x15345ea87368623)) (q (w 0x1cde2f1883088f7 0xffc2e481b71421 0x40c00285cf1a42 0x156c2bf8d050d56) (w 0x1cdc00c8a790bae 0x280e1bc84a48efb 0x2846339868105f9 0xb418888930e6d)))) (q (q (q (w 0x11ea188c0050032 0x2a4c2664a239996 0x1264359837f0aba 0xc4468285cf1527) (w 0x29e42eb855b0afe 0x1cda632c0050032 0x3414632873783fa 0x1df2188c0050622)) (q (w 0x1314257831109c2 0x15fc5494311800a 0x173c53c85d70ab6 0x1cdc00c8311000a) (w 0x1e1a188c0050622 0x358c63e84cd08d6 0x131447888ad10c2 0x174c47544e18932))) (q (q (w 0xdb4382473791c6 0x171c34086210606 0x133c1ff80f70b92 0x1df62a686b31372) (w 0x2d823c3ca031095 0x169c2664a938a12 0xff635083fc8b4f 0x1a842fa8b650455)) (q (w 0x31962e7897296cb 0x1bba185c5dd0615 0x347a656c6790cd6 0x13841cc82d30552) (w 0x2c0c2d2868d08f6 0x8ec0c48ccb0032 0x1ec2e78ced041a 0x319418581d71612)))))) (q (q (q (q (q (w 0x13d2270c311000a 0x1654083810b07ba 0xc4463284e1105a 0x1386002830b0b4a) (w 0x138458388931605 0x1fa22cac019000a 0x12dc28d882d8bba 0x12645018b05188a)) (q (w 0x2c1c18585cf0d1a 0x1654632801909c2 0xee2270c0050622 0xe6468f8681057a) (w 0x288c582459583ae 0x834632823b0b2a 0x16942e781d70416 0x2c0c584807b0616))) (q (q (w 0x177440c4a03800a 0x280c4498b06988b 0x1458180190622 0x347c4908b069407) (w 0x9ac3c88d6d07fe 0x74c105820d08ee 0x280c1fe821b0446 0x1ec27080c3188a)) (q (w 0x142e78b090616 0x9d410b44e18622 0xffc24c8cea842f 0x1e4627083111a5a) (w 0x142eb847b11d5 0x3dc1d3801e88f7 0x175c3f5854f1206 0x138434e847b0d8e)))) (q (q (q (w 0x142e789731996 0x12dc28d85090622 0xe9e34684990032 0xe9c490c5d710b1) (w 0x83a1d3c0050f22 0x68c0ad8a110ca6 0x318400f881b0cca 0x175c45b807b0a9e)) (q (w 0x13141d380c308f6 0x25cc66584e1095e 0x1e4449083110b9e 0x27c21d3c019000a) (w 0x2aa44a287b30956 0x1b1c35584090772 0x288c0fd842710f2 0x1a7400c87ff10d2))) (q (q (w 0xc442bf86650b4a 0x8a400285cf09c2 0x5a23dc019074e 0x2aa43f082c1141e) (w 0xee40fd84270812 0x218442886c70d56 0x1a7424c87fb0f0e 0x15fc3328019074e)) (q (w 0x142e784e10622 0x224c47d41fb88f6 0x141d381fb1242 0x329c58840198032) (w 0x7ee18884e10032 0x272c037806307b5 0x7ec06185cb11f2 0xc4400285cf1622))))) (q (q (q (q (w 0x7ee00c84e10b06 0x25ec1d3c5d7116d 0x142e781fb12e6 0x6600c84e10622) (w 0x13320fdc1910da5 0x1e143c48d4109e6 0x73601f81cc8623 0x109e29585311235)) (q (w 0x32a223dc3951945 0x7ac49344ab8a6a 0xf3414d874c89c3 0x1b1c52589188ca7) (w 0x14d43d246d38d3e 0x5400580110fae 0xb441b68a1c8e9b 0x127c5a14787875a))) (q (q (w 0x2f3a3c8c56f1116 0x76c24f890b08e6 0x2f6455584cf09a6 0x77411544738a9a) (w 0x181c32088ee9117 0x9f613e8c0291df 0x228e1d688a3075d 0x178443349459abe)) (q (w 0x204077814692f7 0x15fc2f2899e81df 0x8dc117864e933f 0xf2c62d83d09397) (w 0x280e133822a93e3 0x283e0eb86b31a95 0x287629585310735 0x285a511c28d1abd)))) (q (q (q (w 0x1302525c57f0352 0xdb431085c70e8a 0x1df432d890b0dfe 0x291a260c6b30a9a) (w 0x36222e3c3e107ba 0xcd43ae4217842e 0x288c1d8477d864a 0xcec3ae4a23875a)) (q (w 0x8445444a478652 0xc424a2c9451446 0x2aa62a68945091a 0x347a581c2ad05a1) (w 0x18841b685cd0d02 0x134c0ed890b07fe 0x35aa588c6b3099e 0x242c2524bcf8d32))) (q (q (w 0x11c26944a58a9a 0x105a601c10505de 0x17242e284810026 0x1b24261880707e6) (w 0x1a7c338867b0d96 0x13021f9c5e70afe 0x2144364c5e903ae 0x316e1bc84a4900f)) (q (w 0xe0c8818b0005 0x9fe511829104fd 0xb9443282ab0005 0x28ee1308a3a8007) (w 0x159621c843d0ac9 0x352630c49f099d 0x35666587210e7a 0x26fa390c4a11255))))))) (q (q (q (q (q (q (w 0x101a39ec3890372 0x1dfc26784d10a96 0x2ccc39984a1015a 0x7bc0fa803f00be) (w 0x13464b78291158e 0x22ea399ca750999 0x1ccc382477f820e 0xa440d947339216)) (q (w 0x4dc12c875e8367 0x3f46ae82b50e42 0x1a3c5e185a30942 0x24c457882350556) (w 0x22ee0828b72826f 0xa2209bc2ab026e 0xad40de84c70e5a 0x340c5fa8cef05da))) (q (q (w 0x2f0c0c781370706 0x4de155868f1262 0x2c72144c3211135 0x24ae0c884c7947e) (w 0x226c51fc0c31641 0xc3a53ac69f03f6 0x32c3964b7392ae 0x32d2523ca47018a)) (q (w 0x2c72632c0e50a6a 0x1abc23d4ca78556 0x32a60658a7e88f7 0x14ac5394cbd97ce) (w 0x26c1ca8565101e 0x32fe363869f0d5e 0x332660183870ea9 0xbea666c2ab19c1)))) (q (q (q (w 0x296a668c6750d06 0x28fc44b4a5b8206 0x125c32f8a8e912f 0x2a3e24887cc947f) (w 0x1cf449888bb148d 0x40c13c4cd38556 0x336607582dc84f3 0xb6a532cb2114c9)) (q (w 0x2c860c0818506b2 0x128c34f811d0985 0x8840628bac99b7 0x15ec2c5801915e2) (w 0x33ae33a84c299c3 0x32d204ec27b0139 0x2bc5d64ced8186 0x2ea41908b1d059a))) (q (q (w 0x32cc2c684570c0e 0x642bd81911222 0x1db456340af8d1e 0x33bc390876d81aa) (w 0x247c2a6873d19a6 0x1f4a488c2ab1176 0x147c2bb4cb382e6 0x2eb42848c6299a7)) (q (w 0x318e00c8aab0ae6 0x24641908607098d 0x1b1c0c8869f0dde 0x318c5d68288898f) (w 0x28fc2678041015a 0x15cc28481fb0186 0x178434f80191556 0x1fca020c1910d16))))) (q (q (q (q (w 0xe0c3b8428982be 0x1dc615588bb0e42 0xb3c45d8bd70b45 0x2f5415587210ee2) (w 0x28fe0af87d68ee3 0x26d25ebc15f0fbd 0x15cc2ba8bcd0a1e 0x162c0cb8b1f0a86)) (q (w 0x15ec5688ce1178e 0xd7c27087d91082 0x210c4198849105e 0x1b4441a883f0fee) (w 0x29e4190869f0032 0x18742268607162a 0x30c67541978492 0xb245788c51107f))) (q (q (w 0x131c27b888510de 0x1dc05144c78d3e 0x9ac3258add116a 0x15c427086211a7a) (w 0x206444288e3098e 0x29e4190869f1256 0x117c233845b0c0e 0x2492233c2490c3a)) (q (w 0x65c23384c78032 0x57c3ec4197962a 0x2b76419835f136b 0x21341af815f0fb5) (w 0x65c56e846718c7 0x255c0bb4197962a 0x20cc3fb8aef1062 0xd343de876708cf)))) (q (q (q (w 0x1fdc419882f13ba 0x13ac45a4aef8a9a 0x29e4190892b19c3 0x7d40e681ee99d7) (w 0x6341458c8b19ff 0x2f5413c8b7b0ebe 0x1e2421b87511a17 0x15c43ed824f16ba)) (q (w 0x215c42687fb06be 0x15d40be8aef19d6 0x18742268607162a 0x29e45ea8ca10492) (w 0x1fa20cbc1970a9a 0x24ac442835f02be 0x65c56e8c630642 0x65e58a8a790c0e))) (q (q (w 0x238c4248a7510c1 0x170c0ef841695df 0x77e27585f30b8a 0x20cc52685711082) (w 0x33aa631c4c50fee 0x33ae2a685750c82 0x33ac689c4eb10a1 0x1bfc3108c63162a)) (q (w 0x1adc1908aef0a9a 0x1bac33886790cf6 0x29e40cb89190d3e 0x221453e85709a33) (w 0x1dc453a886f1032 0x77c2b84a758642 0x29d442687fb15f6 0x18846318d1902b6)))))) (q (q (q (q (q (w 0x2bbc2a68ca10dfe 0x19c433c867b0d6e 0x65c48c86eb1306 0xc8434f84c5162a) (w 0x64496419794f2 0x2d0c3a98d0a83bf 0x222443d8b5d0aea 0x1bae2a6824f0d16)) (q (w 0x1baa43dc35903bd 0x57c2a685750c82 0x21ec0cb46eb8dfe 0x2540b98028832f) (w 0x1ef4245887b8ece 0x1fdc21c89dd0aea 0x124c2f985c29307 0x1d9c04a802908f2))) (q (q (w 0x56c0b387bd0927 0x15c442087d91306 0x20cc52684ab06ba 0x260e2a684390fee) (w 0xd742b8887b0f7d 0x1fec24584910956 0x2c546758575109a 0x153437f86211306)) (q (w 0x1b8c190867b15de 0x19e435b86cb0d8e 0x1a7c21c8a730ce2 0x124c3df487b94f2) (w 0xd742b887db02ce 0x21343fd8afb0956 0x260c43d815b14ea 0x153465086ff0c42)))) (q (q (q (w 0x29e41908b1515de 0x19f433d86790ce2 0x1b8c36386cb0d6e 0x124e34f843914e6) (w 0x223c5b2854d0dd5 0xd8c44288031066 0x1b1c24983591192 0x65c21c8a730d6e)) (q (w 0x28b20cbca790d3e 0xe5c31c87130a86 0x1d9c04a80288927 0x59c24587bd0957) (w 0x28842b9856f02b6 0xd341ae85710926 0x1fdc41984270fb2 0x14c429a8509098a))) (q (q (w 0x2bc0f5895e8927 0x2fa422588e716ea 0xb2431c8712815f 0x1ffa225c35d0ae2) (w 0x112c40c87fb194e 0x1fea225c32108f6 0x1d9c5a78819194e 0x121c1ef80290132)) (q (w 0x56c190847b0896 0x2bc144835d069a 0x24ac32e89c48053 0x2be5f488e7163a) (w 0x2c74502814b1225 0xd3425585708897 0x1efc3fd834d86ba 0x2a3a255c48b0922))))) (q (q (q (q (w 0x12ac2258819069a 0x122c5eb8029015e 0x153c2b9856f02b6 0x2322014c321162a) (w 0x14c424980291936 0x65c28485350a56 0x326a014ca790d3e 0x320c49387d90a12)) (q (w 0x194a0cbc69f015f 0x31943ec434d82e6 0x27740ad81670897 0x1fdc34f834d0f7a) (w 0x1bbc35b870306da 0x65c51088490d3e 0x26d42b944ab898a 0x288425585090a6a))) (q (q (w 0x65e2628833032e 0x12ae34f889703f5 0x19f42558cd910c1 0x1bbc47186070cf6) (w 0x14ae34f89270de2 0x56c34f86c70ff1 0x14242a785730512 0x65c29585310a6a)) (q (w 0x326c3ef452b94f2 0x1b1c37785090a6a 0x14ae34f852b111e 0x20644ee834d0f99) (w 0xd343df46538a9a 0x194c25587fb13ba 0xdb433d86f10c0e 0x1adc2a68a790e06)))) (q (q (q (w 0x23ca329c69f0dde 0x1a7c2a6865302b6 0x1a7c377867d19b2 0x194e014852b032e) (w 0x2f12338c15b0795 0x1bb430e822d091e 0x1c0c5a0890b0d6e 0x18762a68bd51942)) (q (w 0x15bc30e836d0ce1 0x1424298854d0ae6 0xa4295869f0ca6 0x21340758a648a63) (w 0x1bbc303867b0956 0x2214345869f0de2 0x14d45eb85728957 0x153429884ab0a12))) (q (q (w 0x29e401481970a56 0x65e27588388053 0x254a255c3b10522 0x12aa295c48d0a1e) (w 0xa40b280290642 0x191452887888a63 0x2aac0be83b11446 0x15345ea8ca10aea)) (q (w 0x1b1c54986ee8c3b 0x26e2338c69f0ca7 0x253c188849f008a 0x8ac11684731abe) (w 0x2104418862f03ba 0x293449e836d0c42 0x1adc36587030dfe 0x1bbc65689b10cfa)))))))) (q (q (q (q (q (q (w 0x2aac28488ef02fa 0x1fdc41a85730aea 0x112a239cbd91086 0x2884239815b02d2) (w 0x1a7c26286711092 0x1e243be444b94f2 0x21842cb87f30a1e 0x238c45682610082)) (q (w 0x1bbc30386c70c96 0x2aac284848d0de2 0x29b434f85730aea 0x10614883af0762) (w 0x102239c2610c95 0x5942258a790a9e 0x9fc5ae87888083 0x1d44412427f9556))) (q (q (w 0x114554831116ce 0x5ec24f89b9099e 0x24f41d18a4d04fe 0x5f437786b70e06) (w 0x15cc2ba8aab0a12 0x64368861d04fa 0x2f54650844b0d3e 0x29e4020854d17b2)) (q (w 0xa6014853102ca 0x20c433a8a1f15e1 0x10634f84f71426 0x8bc26180c30599) (w 0x192c48d82970946 0x1d8c02086210c72 0x124441c8b4307de 0x1a7c2b985750a1e)))) (q (q (q (w 0x1fdc63b8843106a 0x185c303824f1066 0x2de46b040419232 0x88431082cf018a) (w 0x2c7c38982ab15e2 0x246430380410a86 0x210434785d70926 0x31dc0f587d9105e)) (q (w 0x15c41af835d06b2 0x20d43fb88331092 0x10619085830da2 0x1cba110c3ef19b5) (w 0xaac57888bb0196 0x13ac434427d8e42 0x21945a1827d04ff 0x192c5a5862109ee))) (q (q (w 0x181c36985750642 0x178c2b9850f1232 0x22e424b8d4e8747 0x9f40618b430396) (w 0x2b6a0e5c91f15e2 0x27dc0b9880f0442 0xc144a742218d5e 0x88213ec88906d2)) (q (w 0x9f4369827f0e76 0x88609986d3098a 0x9f61ea83d70999 0x72c140828b0441) (w 0x123455583210746 0x15cc287827d0aea 0x63c06a4221898e 0xaac57882cf1176))))) (q (q (q (q (w 0x1fb2182c68f0e42 0x2dc21b4c88906be 0x328a1cdc39b1906 0xc121d1c6af0e76) (w 0x10c44db83210032 0x5ec277839b0746 0x64368822106d2 0x15d42468aab0ae6)) (q (w 0x246430b86d304fa 0xc16275887e8443 0x22fa110c22106b2 0x886110836989d6) (w 0x22ec0df8d5d01a9 0x1aac3f5439b8556 0xe6a1eac35f1702 0xe6e0df8af11562))) (q (q (w 0x8821ebc8c9136d 0x354401480410a9e 0x1d72110cadd0083 0x196436185ab054a) (w 0x10d424f84f90f22 0x4d409c856f0396 0x1cbc396818b15e2 0x247c39087250f02)) (q (w 0x22ec34782cf031e 0xf5209ac5e30556 0x4e619080190736 0x95c3188a690e25) (w 0x1e9c324864f0c42 0x1cb42a1854b0ad6 0x2bc448f80c5026a 0xaac167818f1176)))) (q (q (q (w 0x35209ac5e30d1e 0x4d42a781cb8e42 0x2bc416788bb031e 0x181c19080190556) (w 0x9fa09ac68f1232 0x4d4182815b13ee 0xa960af83d6826b 0xd7c1444135826a)) (q (w 0x4e209ac135111e 0x10c209cc5e302be 0x4e40af8a1d0746 0x14d45eb853506ba) (w 0x4d429a8289054a 0x10611080410052 0x1a7c41980af1091 0x1fac2b58a5a815f))) (q (q (w 0x328c13d86ab0c9e 0x11ec63b87dd079a 0x640af8a1d0e9a 0x1bbc29a89370c0e) (w 0x2f5c0ad869f0d8e 0xa40578c430bc6 0x1b1c37785350a12 0x1061b480410d3e)) (q (w 0x27743de829b08cd 0xd743fb85710a9a 0x57c4198359105e 0x2be419835f0fb2) (w 0x32c062803f1665 0xa2c08081f503de 0x32845ae894f0316 0x15d40be8aab17aa)))))) (q (q (q (q (q (w 0x15344ee85e316f6 0x4e627587e2826b 0xd7c2b8824f026a 0x20741c6897e8443) (w 0x1f5c406899f026a 0x15341af82210302 0x212c1c981768443 0x27743df829b04f2)) (q (w 0x153411087fb0ae2 0x5da110c359015e 0xf7c21889570536 0x15c41ae835f02be) (w 0x1a3c6508771147e 0xa941af83210a9a 0xa40208221015e 0x5de32d8c70815f))) (q (q (w 0x2bc0ef4221949a 0x4dc1658910815f 0x178c5ea8ca10ee2 0x1f1a09bc68f0a9a) (w 0x1a7c275880d069a 0x1bbc35b870306da 0x1a7c2b989dd0a12 0xa9605780410a9a)) (q (w 0xf7a1a6c1e11a3d 0x1a7c4f886fb0a6a 0x9e4418439b82b6 0xe8e2a687f70736) (w 0x24ea1eac15f0fb9 0x57c3a643d78032 0x4dc1eb839b11e6 0x1a7c00c86d10746)))) (q (q (q (w 0xf5a1d1c15b0a9a 0xe6e2a6839b04f2 0xe6c0c28cd90ff5 0x10fa1cdc69f0746) (w 0xe6c02043a3837e 0x1fea020c2a5015e 0x1040ef40af9832 0x59419084ab0083)) (q (w 0x194c42442a58082 0x2e6c2b9439b8d3e 0x1bbc30385090c96 0xdb41b486c7126e) (w 0x594148869f075e 0xe6e15280410736 0x1bbc2bf8409084d 0x175c62686c70ab6))) (q (q (w 0xe6c2e785e31a0a 0xa615280290d3e 0x1040148d83032d 0x31c426481da8053) (w 0x2e52020c623130e 0x32c433d84c309d6 0x3940b7824b028e 0x92e1af85350d3e)) (q (w 0x2aac2b9852b0ae9 0xeb4146836e854b 0x123c669436f8762 0xf5e0658bcc8737) (w 0xb321f7c7650a51 0xf5e0c8889b07ae 0x22dc44e8aa10151 0x1a0434187670e2a))))) (q (w 0x297416c8941159e 0x5cc1ac886919b2 0x20343e388511796 0x13ac34f85f305aa) (w 0x4278032 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17614035657403322253988199937570127876),(2,6980034645),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,16979255381),(14,6912925781),(15,9408663730893022838934),(20,1153060607123325015),(22,98967321649204),(26,1098981675319574661),(28,563006585048571945),(29,59243416400319521383055493),(32,55313042188794999843045463),(40,13825794191),(41,1035941177416278159),(51,8523301091694270054569),(54,62871559003799854209179781),(56,905311496569012357),(69,117110941851817),(70,51682751291421),(72,98967322140813),(77,1148557008100139191),(78,797212457570738214),(87,134153036390452),(89,6752183940747769995358),(105,1918587497101152796676),(106,3099179116718851145732),(110,140198672515126),(118,15570591784),(119,66498779238544706290983045),(120,139102516584605),(128,238715522013962260),(141,139643815895095),(149,619037123143232545580559597714),(154,38386604744949373528703005),(155,314474249889006449711018057769),(156,14295466012),(161,66498963579883003948712076),(187,55313042274363942653116503),(188,76775866388575340004229286),(189,20605184100368234344513846969725632540),(190,572004986868326432),(191,10134151253),(203,14295564328),(204,262460819671553603842240454660),(205,10773348923201055662084),(206,10773389486384832880644),(216,810742502202318980),(217,69823350775837),(218,1026919682631049348),(225,468430992672481327),(226,572025879938302012),(227,17614360195764928077432756408097587204),(228,10846928735012546469894),(229,232759024621528827622867386372),(230,10847144912193109417993),(237,572017632124526614),(239,139101106528320),(241,819750800968704134),(242,1035923583082487942),(243,1035927981732978822),(245,9408979015304142626978),(246,51682885550135),(253,633901772789241148365995319316),(254,69824827531319),(258,139652338778144),(265,68725181661204),(266,68725315903508),(267,9371986446865275478185),(268,307041168638452088749129302044),(272,6752080345311889571927),(274,98531291680769657035685929),(276,5839003703),(277,102266259734690),(289,1098977826827509908),(293,1139536064346071197),(298,4058752127206894788649),(301,4612109407376003186714),(303,33247747683392912806502438),(305,10847144917140509089798),(306,76471679394125893476884642),(311,57180980633648),(316,69825297309751),(318,6308945987),(319,14295679030),(321,1148524020133937302),(324,139648446742561),(327,9297839136966555172918),(338,2150168170664137100553121540866077),(339,83021651173426),(346,47832917008403),(355,119860593524936),(356,1148524020670759074),(358,32988905898004),(362,109961162686516),(364,103366241058964),(369,77380587377131808972079252),(371,623991905946860888497117528197),(377,9408978994412616229026),(380,104465886920854),(384,1107989974220185750),(386,14295760960),(389,15436906601),(390,3837377684775725842509),(391,1040435979809554582),(392,551275048751903001356574278560723528859654),(395,69825297047574),(417,32040297760945562395926534),(418,851279847053607069),(419,9408663735841026392166),(421,6778708053),(422,1040435979809603719),(423,76171329691790631067287748),(425,869298644079460514),(432,68725651431484),(436,17047396478),(437,8781695141205171814550),(439,14905446628855973863456),(442,35737819275296),(460,1148522920622260386),(461,5167644701),(462,68725785714768),(463,35061247124809994245414953),(465,4685941425714630156329),(467,15436677225),(468,869298643609600157),(473,46734613151773),(474,8523538487),(476,631419546256495266526410383522),(478,37783211994028203464687652),(479,38387232159450402621153321),(482,563007134804344849),(490,100066027552801),(491,6571758233639788939554417023459357),(492,77078356084364336608592032),(493,887298196832829572),(494,896305396087570564),(495,10470162465),(496,124804368744580),(500,1459212463857246212),(501,1459221259950268420),(503,2515281262251981731506388558430236),(505,344407464538161138240792276410020205502612),(508,954875284611965060),(509,631419546256333135290557579426),(510,9334867748498441519252),(514,1468220762757849094),(515,1468229558850871302),(516,9408884439714182586569),(522,631419243840446821342454792354),(523,963883583378350214),(524,1035941177416278150),(526,8707894637619850805385),(528,74357719605944501929582758),(529,824251651749404776),(530,37782953658532082238308398),(531,23112537224731412690166615916376982252138608795664),(533,46734613127185),(537,4280131070491999150116),(539,15053020595190753755202),(541,923326993851793540),(543,572014334193680422),(544,932334193106534532),(546,792726454290939941),(547,986377388634980484),(548,468418345805676589),(569,486445938588909615),(570,77378373722804218773110941),(571,105015844151461),(573,9445881522746383933623),(594,8560329651539981877303),(598,981902380739747986),(605,50583239688212),(606,3763487110841554223108),(608,8560329682331609587799),(613,1035941177416278183),(616,42041906573245052404292079544711806997),(622,463901001410486280),(624,77078356151939224357576866),(634,59848580340443732211957862),(637,1004420378876600466),(639,77380661434359820144066734),(640,122608030015634),(641,117661972979867),(643,563007134804705316),(649,76775866442592144233513108),(657,563017029469773901),(670,138553297895580),(671,9408884439712303276198),(672,5922750837791199965689772211765252),(675,33551491928950896100589612),(683,2576128491667288936085707345477676),(685,126455112343654),(690,14967029965),(696,1139516821281816738),(702,74356059200793093166407842),(704,15436906723),(706,6308765713),(711,76472675473262179528188052),(713,631424986976139899957829845014),(714,77077581330114941900103842),(718,1062977070777794724),(721,21103644531929143198848045331077283846),(723,4095650118955552137298),(725,463904850171043881),(726,17614380569782094230370428678681182212),(732,1134992877668769808),(733,8560158547195238596744),(735,5071206587893929989214439466221718),(739,574474000446768720772995268740),(741,125906229469331),(759,6308929565),(762,1139514621721690274),(767,35738288988177),(768,9408663735841026490518),(769,468412297619251205),(770,5839167543),(773,4280113054993777008708),(778,13429788191944442740780),(781,633901772789696058665725083805),(783,138554371571884),(787,563000536661114948),(790,9408965512751395758175),(797,131407076245678),(798,139654017433774),(803,77378373754332164943773841),(810,16913301571),(818,9335097462319832473769),(843,815232904803950684),(866,7084108205846258155548),(868,8523301086195570696279),(873,9445881522747256512685),(876,563013732343963701),(882,2150098845719558045365482201071620),(883,77380587539282836839481501),(888,1153060608667254972),(890,1098984424098644125),(892,9408663734191759048854),(893,77378373745326065200660625),(902,77380587377132908953485472),(905,1153061708313116862),(906,125355601207437),(912,51682885427219),(913,522464291522322452),(914,1769950938648330244),(915,1787965337157812228),(916,563017029805318204),(917,1751958533056086060),(918,1823994134176776196),(919,1842008532686258180),(920,563013729055580196),(921,609136323133165828765366542398),(923,1144040764491153513),(924,8412706195644597207197),(926,571987392802971689),(927,77380661164111952100982929),(928,51682885427238),(929,3350811),(930,1071984270166614182),(931,1319612968828518444),(933,3350821),(935,3252519),(937,3350823),(938,262474118076930293647676858374),(939,14352044320389790793794),(940,1783483730447679532),(941,14499618272979467206722),(942,1819512527466643500),(943,1842030525603495980),(947,869296994543485073),(948,9408978994412750389408),(949,1783483730447704105),(950,11327819770381442570396462113670363487287195615238),(951,77378373745324965554774164),(954,3219781),(955,3252549),(956,869296994543542434),(957,3318085),(958,14905446628856040898589),(959,127005875314835),(961,3252551),(962,3318087),(963,4989925893891687546412296248229908),(964,14942340130748496445506),(965,224307217989731),(966,14610298737421724516418),(967,77078245444448234050519202),(969,7121280977100065587333),(970,572024779621326918),(971,8523579421),(972,756685010740740136),(973,1026900988382969956),(974,109960961769604),(976,307042076661112988414421516332),(978,954843394345042004),(981,864771401797632064),(982,1134987379439861884),(983,1143994578694602878),(984,963850593599782998),(985,819735405523927094),(986,1035908187637710950),(988,8781695141208258961583),(989,657604719426961424),(993,88521222897728),(994,1153060604975915181),(999,123615875086332472095555588),(1002,1148557009173881015),(1008,810728206269186100),(1015,139100368961693),(1018,8523251546599468294231),(1020,5192923331761572794904767146459296),(1022,56631627399206),(1024,761194658755936401),(1026,125906363785349),(1027,69822218401816662717947956),(1028,138546250604636),(1029,1459226209363206148),(1031,77380661434359819338956990),(1033,9335097462319832539309),(1035,1098994319703179412),(1037,7896161319588161831060),(1039,47832447229990),(1040,1148557008569901229),(1041,707146515089522711),(1043,99515802632276),(1045,60480052568102),(1046,125354795409436),(1051,32040223973969267557703701),(1055,9113790571682171748373),(1058,4280086028997496553522),(1063,1044935730206638215),(1070,74357498236005667501957255),(1074,1491011),(1075,3984965149811403989012),(1082,572025878461669447),(1086,864791743903596608),(1093,8523233532201361793186),(1097,47833118335029),(1102,66498779337639292866560134),(1103,19275956037725488262696618095085256710),(1104,215421516141055859897210675204),(1105,14905446628856108064800),(1106,563013732344234035),(1107,887309742778802308),(1108,4612208489865736052791),(1109,292763116058705949),(1111,563005482785480745),(1117,391843407506776071),(1130,797194311400996900),(1135,869299194304921649),(1143,626471412470813050467066298449),(1147,35738154885152),(1148,9335097462316812542088),(1149,126456051867702),(1150,9408884439714383716527),(1151,69827377741886),(1152,69827377741879),(1153,51682885672982),(1154,6383316631413488566420),(1155,1031430429688086685),(1156,307041168638452088749129244700),(1157,69825297276990),(1158,21103847455074287202593404337011540004),(1159,8523849783),(1161,51682885394454),(1162,34088551882774),(1163,47832917008437),(1164,9445881522748330311893),(1165,981897982156013608),(1166,20771337617170997999964174930765987844),(1168,126455917649972),(1169,495453140528439366),(1170,12080283700),(1171,9408979022452780179644),(1172,1148557007965921461),(1174,12885590080),(1175,69827377872990),(1176,30240126828564),(1177,8523276310),(1178,4279914870218672152617),(1180,6752310062980900307046),(1181,12214501430),(1183,81919253839900),(1184,135802303979668),(1185,262462633392378466706752110620),(1186,14905541226988472541216),(1187,636377653753832155586510954692),(1188,819737051435286580),(1189,1108003718115508390),(1190,1130504121851306078),(1191,262470492037476332793191841836),(1192,139100368904339),(1194,1107986125593690175),(1195,869299743725289634),(1196,1148522370866495638),(1197,104465886945415),(1198,8117414157133615865989),(1200,572016533283668015),(1201,68725181423645),(1202,391858251249393671),(1203,14965932064),(1204,77380661164108104280064160),(1205,571992890495336480),(1206,1139511323186667668),(1207,9335178535351274184721),(1208,4280113056093489889316),(1209,15570641059),(1210,990898033041580186),(1211,69825297342526),(1212,116010759012502),(1213,486444288650321940),(1214,522464290582978580),(1215,69825901346878),(1216,1040442026653720711),(1218,69825968529475),(1220,8560158544446727987336),(1221,6715317451105015078933),(1222,968374537145335958),(1223,1040435979809603753),(1224,86321663098964),(1225,127007486173270),(1226,69827377405981),(1227,68727664451613),(1228,563005484463202345),(1229,35738154885168),(1230,69826370871355),(1231,1040457422299799716),(1232,562979093835186205),(1233,522463190534496276),(1234,69823350833184),(1235,8523358256),(1236,9445881522749001547998),(1237,252566065286988412263367589892),(1238,2150190453584585897409895756611588),(1239,77380661164105355031216285),(1241,522450545815232548),(1245,1148538315932745878),(1246,9335097462319832735908),(1247,34088551882790),(1248,8523481120),(1249,75566866777478066511241399),(1251,3837377660034230853670),(1252,454892702644117542),(1253,57179973722149),(1254,1107989974220161063),(1255,69827377856604),(1256,46734747541533),(1257,9076667379610442629270),(1258,1148555905367113890),(1259,562985691106377760),(1260,563017031415767085),(1261,38388007008285834059677745),(1263,414377898519330836),(1264,125357748363373),(1265,4612100396326712680468),(1266,8818336396986193051784),(1267,17613609726801645310645872814238875652),(1268,68727664844860),(1269,1098981675453816996),(1270,959367338091946117),(1271,9003042535651304448173),(1273,4612208495363965493268),(1274,4612172464368527114300),(1275,1148557006153900192),(1276,563000536661000252),(1277,454899300049428518),(1278,382843355278901268),(1279,13422952529),(1280,1071983720276877513),(1281,860289795288826018),(1282,69825297104947),(1283,869299193499615293),(1284,51682751021085),(1285,69824827531334),(1286,9408978994411810865312),(1287,574474002033391393988452622470),(1288,124807321936022),(1289,9445881522749001547966),(1290,30240126844950),(1291,8560320698775009263749),(1292,68727664844892),(1293,139104798285981),(1298,7674566190327676371077),(1299,87970863448087),(1300,562996686222671901),(1301,35737819324454),(1303,68727664451629),(1304,9076870068535266394247),(1305,292766963879641105),(1306,67626274054214),(1307,69827176415279),(1308,9003056068993060806820),(1309,1067410290519703599),(1310,7121298999746992775313),(1311,10940022817),(1312,8560329705973257527462),(1313,495453140528291910),(1314,8560320667435773526149),(1315,262463237855265752723526688774),(1316,563009333223759925),(1317,8560329707623531487365),(1318,69827176489054),(1319,562996688168656916),(1321,2251609936497483573855380341899308),(1322,554006529867948068),(1323,495453140528439334),(1324,35738289143849),(1326,1139536062601142440),(1327,1107994922022486151),(1328,99515734925349),(1329,139654017376430),(1331,604184865318429938479321612420),(1333,69827377684535),(1334,7181180969),(1335,815247201072857245),(1336,8560320698774204096645),(1337,77380587633871626778149068),(1339,563007134804508708),(1340,15302197353),(1341,720662262109503621),(1343,454892702778163205),(1344,1040435979809603759),(1345,69827377725500),(1346,1031430430090764457),(1347,4990022472863264745527480802885670),(1348,14905446628856040955950),(1349,69827377684542),(1350,1148524020133937318),(1352,103366240837765),(1354,572008833883758630),(1355,126457259827241),(1356,16913170549),(1357,8389378077),(1358,1107989974220185766),(1359,1035944471051493460),(1361,69827377815646),(1362,1022438075987951764),(1363,124807187701924),(1365,6308864032),(1366,8781690634858913120422),(1367,77380661420849018577494191),(1368,468396903785209861),(1369,1040432131183132807),(1370,1144019871287713966),(1371,1031423832416747653),(1372,9445881521099733713007),(1373,1108016912255041711),(1374,1107986125795221654),(1375,1040435979809628310),(1376,628947897897755379059177734292),(1377,6198808639032118452264),(1378,619027450555899340452879679642),(1379,468400752277233669),(1380,118210252169382),(1381,572024230133956655),(1382,4612208486565724725284),(1384,59380540940324),(1385,468410098126192648),(1386,69827377684545),(1387,1148524020133961878),(1388,6494006103054195196039),(1389,109960826855465),(1391,68725785501725),(1392,134152566628500),(1393,8523422693281852891271),(1394,9445881510650816422063),(1395,9297978754048064987190),(1396,9298194926832661831741),(1397,1135017067729657917),(1398,69218419633349396719222920),(1400,32989040254996),(1401,1031423831812767891),(1402,1153061707239112815),(1403,69823350931488),(1404,15302557813),(1406,4362584081),(1407,8523522077),(1408,8560104498502420471974),(1409,522450546083667988),(1410,139653278580841),(1411,125356540239926),(1412,15302459497),(1413,138553766936681),(1414,125358553505876),(1415,13423108230),(1416,69822218338743175975985174),(1417,109963377123391),(1418,15302295669),(1419,51682885673015),(1420,824257697989820468),(1421,3689691126247949647876),(1424,1139544859096817827),(1425,6493974569610130817105),(1426,7047444454062500708488),(1427,1747442840008957956),(1428,564567155771003225575670390932),(1429,4612172464368527310884),(1430,6174646304),(1431,130307430523045),(1432,9445872512250003554485),(1433,81073589989720068),(1434,752191854459879465),(1435,1031427681043259561),(1436,8523579424),(1437,792729753027379335),(1438,139100503318685),(1439,68726255534148),(1440,8523571262),(1441,1837526928123895874),(1442,6174760992),(1443,6107168797),(1444,35738154770464),(1446,901253294632539205489865859109),(1448,14905536726140107472942),(1449,1130507972356915350),(1450,563017030878896181),(1451,6107602976),(1452,15053020596290735063072),(1453,382836208453361669),(1454,69825095532573),(1455,69825095966752),(1456,6174728257),(1457,1148518522441482390),(1459,307041168527758110209454997532),(1460,5704884256),(1461,3837386691973973729321),(1462,8523726903),(1463,77380661434362020106969276),(1465,8523265057398753345686),(1467,9408979023552426025150),(1469,8523595835),(1470,1040443),(1471,572024229798092855),(1473,5172633490890096238072543470608551),(1474,138546250604604),(1475,69827377799228),(1476,604184865318429938479321612437),(1477,563007134804647972),(1478,77075773310486788989911072),(1479,5369356320),(1480,15053020595190820782112),(1481,59380607868999),(1483,68727262240860),(1484,102266125434927),(1486,563013731270230075),(1487,563013731270221853),(1488,468430992672415785),(1489,59380607868976),(1490,8389304387),(1491,69825296998447),(1492,9408979022453853921468),(1493,35062833733974056664997893),(1494,3099395315889445421062),(1495,1098981675453816980),(1496,522476387627212836),(1497,1004424227167240348),(1498,247725470584791078),(1499,4612208486566060204064),(1500,563013731270271035),(1501,37783211994028203464949828),(1502,468430992672219143),(1503,468430992873758767),(1504,1040401),(1505,454893802491289620),(1507,468430992672677920),(1508,68725181546556),(1509,1139516820879220884),(1511,454892702778335252),(1512,4280113054993441464356),(1513,1044962118283944007),(1514,8523702366),(1515,105563585773601),(1517,563000534513369133),(1518,134702322122836),(1519,74356280534697629862477956),(1520,9408979022450967986333),(1521,108312969494662),(1522,68723839295520),(1523,262474421489161483201370275844),(1524,1026940575633997924),(1525,8523849790),(1526,968378385771700374),(1527,1107986125593821331),(1528,109963444936836),(1529,17614319690372888063741565640496234533),(1530,69826370846779),(1531,2576128490155799620174094440783916),(1532,12064648055249806393410),(1533,15053020596840490975298),(1534,69825297104943),(1535,9445602257236074447005),(1536,15089819494550180372486),(1537,423386197420032007),(1538,981902380337037398),(1539,15089914069593136472110),(1540,959372835784401053),(1541,68727664771132),(1542,1044935730676441223),(1543,906210193905181372407999758382),(1544,563007134804607024),(1545,14831829024),(1546,77078245480477032680317118),(1547,69825297080375),(1549,1130537659036631188),(1550,9445602263833278390417),(1551,1135007167897313334),(1552,869294244891959444),(1553,563013732344234075),(1554,562985690770808864),(1555,609136625549358428175966994566),(1556,1108020211259728038),(1557,77380661420849021262217422),(1558,66498484090639526938181777),(1559,9261373532570748764310),(1560,3837386693622905561120),(1561,1468220762757849127),(1562,463906499438460975),(1563,463901001544548359),(1564,468430992672694351),(1565,9371986446864738492566),(1566,123314492361827133067640877),(1567,631423777755100336306609701014),(1568,495453137709432877),(1570,15302156393),(1571,7416347802642181816360),(1572,60480119242769),(1573,5839142934),(1574,13423149161),(1575,131404995559591),(1576,9408979023553499766974),(1577,59380607614993),(1578,6174277649),(1579,1842030526073356337),(1580,8523669569),(1581,8560329651539981901879),(1582,69824692879389),(1583,2150190453584401461496005454520324),(1584,51683154124822),(1587,62870636653085369849487496),(1588,6308986897),(1589,9334921799940239065116),(1590,76473782561666368001245357),(1591,69826236964912),(1593,7121298999746791473297),(1594,959370086871089300),(1595,9408979014204631015586),(1596,69827377668156),(1597,5839126560),(1598,5839126593),(1599,720662262109577349),(1600,7121199905710507622416),(1601,1148557007496159389),(1602,51682885648391),(1603,633902378470266619079974944941),(1604,6087988553658181394524),(1605,522476937315917860),(1606,68725584355360),(1607,69827377815614),(1608,563005483121025065),(1609,5192928284428645743144262272819362),(1610,9408979022452780179613),(1611,69826371108929),(1612,770065),(1613,6174728221),(1614,8389320733),(1615,1031427680908943508),(1617,9445881522749001294014),(1618,4362526737),(1619,454896551404675113),(1620,454892702778236933),(1621,21103725760616362544553072040232501252),(1623,73752924596187168735658117),(1624,9335178530960543547549),(1625,1144020419029745680),(1626,633901773084911518938060529812),(1627,51682885648439),(1628,19275956037725488262696616445012508678),(1629,572025878461554743),(1630,144296839433669864773165352837227412168722),(1631,633902378470194573032352653495),(1632,4362526768),(1633,4949482416688578056024804088381572),(1634,572025877991792695),(1635,562982942461566996),(1636,144296673138186089538664762078392423350311),(1637,67),(1638,463901001746030614),(1639,118209647952019),(1640,116011228913830),(1642,571992890830938160),(1643,138554371571901),(1646,1062977070777794597),(1647,35738289143837),(1648,15302565988),(1649,74357498236005667501695111),(1650,563013730800648260),(1651,4362584124),(1652,1107986124788383891),(1654,633901773084911518938060529685),(1655,69825297096763),(1656,35738154770461),(1657,105007723020320),(1658,1148524020133838998),(1659,1040432131183288470),(1660,117110136520868),(1661,1139527816666603701),(1662,9335178535360133562461),(1663,727940178934492593807220351012),(1664,1031424932129833108),(1665,33539064520742),(1667,11275624553),(1668,4612235521360984342605),(1670,1031424932129874068),(1671,75564874335441879278264467),(1672,8523301078498788278405),(1673,14295662644),(1674,981901280825409620),(1675,77078356151936474907336882),(1677,139654017433777),(1679,1040435979809603750),(1680,47834460635158),(1682,1393962651979258630728558080276634832304717868),(1686,1040457421293019305),(1687,8412679160296561352741),(1689,14831714336),(1690,69827377872983),(1691,7896161314639688401041),(1692,2150158272886700134584118252052486),(1694,16040902799),(1695,391858251249369095),(1698,495452590436589606),(1702,761196308023378055),(1704,14831771680),(1705,74357498236005667703169159),(1707,1107989974488637606),(1710,47832447107091),(1711,14905541226988472623148),(1712,19275834343267866352692088810019897350),(1713,17047404639),(1714,262460819745340580137078677510),(1720,118211661512887),(1722,572024230133956687),(1723,8560329705974398263431),(1725,68725785665601),(1727,562985691710398505),(1731,9076870068535266394151),(1732,1071983720276615337),(1733,563013730800648212),(1741,6174670865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8409d88ef12f5 0x1e343bb842707ae 0x1a7c00c836917aa 0x122c2848ccb14f2) (w 0x12342488ce10e32 0x143c55581970052 0x6449685750ae6 0x184091413b82be)) (q (w 0x4ee2a7813a87af 0x14fa213c24b0271 0x109c182443183ba 0x92c3f4413b8276) (w 0x92c3f94427910a 0x1c843e744358e32 0x244c601444b84fa 0x1c8413e872f0896))) (q (q (w 0x123c28f856e8897 0x1894200892288cf 0x5f60be85748927 0x1b1c3798a3b129d) (w 0xc8419a8325075e 0xa44536848d0e3a 0x15d4284850f1692 0x1a7c0b48aab0ae6)) (q (w 0x178409d83a10052 0x23c2251cccb032e 0x16bc26844ab97aa 0x192c4fd819110ce) (w 0x2d42263c5e10522 0x2d9c0c68ad10622 0x181c3258261098e 0x133426786f3008a)))) (q (q (q (w 0xebc24f8321060e 0x14242b6817b1692 0x332c2f080190da2 0x1bdc34f8b610522) (w 0x1c7463e8a6d0d8e 0x4ec25180290742 0x4ec63e848f032e 0x128c2468c7c8947)) (q (w 0x5f209dc54f0276 0x4ec67044a38a9a 0x2b1c11c813c8277 0x1d74145807f18de) (w 0x1b0407d81511956 0x29340ed81bb0cb6 0x1e24311843f12fe 0x15cc2878575091a))) (q (q (w 0x196c51b813480ff 0x133c0228342826b 0x4d4428413d899a 0x3ac1eb889c826b) (w 0x1f1c09a817306b2 0x89426980f709d6 0x196c24b86ff0c8a 0x1d6c3c0807f027a)) (q (w 0x77c38c84ab06d2 0x14242878491091a 0x153c66585730aea 0x222438c88f080ff) (w 0x54638c8368826b 0xc3c43441bb83be 0x2140788851026e 0xd7c07287c3028e))))) (q (q (q (q (w 0x1b443f187c7116e 0x124452684eb0032 0x2d04267836d01ee 0x1c740bd849f0d7e) (w 0x6ec37b8bd502fa 0x9f42b985750a12 0x65c03f80190da2 0x2aaa03fc54f0052)) (q (w 0x313203fc07f0a9e 0x1fe03f81db89d6 0x5dc434422582be 0x2dca0bbc3a3149a) (w 0x2034077808517e2 0x1f1a077c0e5028e 0x4dc43480ef1782 0xd7c07888b710a2))) (q (q (w 0x1b443f181770a6a 0x65c0ad84eb0032 0x1c64112836900fe 0x1c641b4854d0052) (w 0x76c00c892d0052 0x1514287857280ff 0x1d7c3d0847281df 0x12341d78335064a)) (q (w 0x15d41488b491686 0x22e407786d11556 0x4ec2c188390a9e 0x4de275807f1996) (w 0x4ee2d7818f03dd 0x214454483110e5a 0x332c07d8b13167a 0x192c13080451172)))) (q (q (q (w 0x32c426784cd0c0e 0x5ec1d78321093e 0x22e43f182911692 0x15d4555848d1072) (w 0x332c00c86d10ae6 0xe8438e86c7026e 0x13ac2a7807f0052 0x32ba014c07f02ca)) (q (w 0x76c014407f892e 0x216467d88708053 0x56c5068288826f 0x20fc4074177947e) (w 0xc8421e845f15e2 0xb2448c892714e6 0x1a7c26286c70da6 0x143c65e81ec83b7))) (q (q (w 0x238c25587f311d6 0x1424555872103b6 0xa412581770ae6 0xa8c10342258556) (w 0x2034248807b0f76 0x2c00881810306 0x143c1a1427d802a 0x7b425587f308d6)) (q (w 0x300c11281db0b4a 0x15cc2848aab0556 0x92c0bb857504fa 0x5cc3df41db8052) (w 0x76c4308a0d0922 0x92c0bb857504fa 0x2d0a0edc0290116 0x8962ba85730a1e)))))) (q (q (q (q (q (w 0xaac654844b02be 0x4d421a88e310c2 0xe8466581db0e32 0x4d613c80290116) (w 0x21e43e081731419 0x1c3465f8cb283b7 0x9f40a8849103b6 0x5dc01484c50aea)) (q (w 0x1c120a8c24b0052 0x9cc2b841db871a 0x5cc05383d1079e 0x162a139c2a300ea) (w 0x32a437f83e90c82 0x4f4331865b0cbe 0x2f545ae87570ee6 0x1faa13ecaab0aea))) (q (q (w 0x9f43f183118d92 0x5f449d8ce10082 0x5f60458b151996 0x109c3f180410621) (w 0x640be83d502be 0x54412580290742 0x201c09b417d826a 0x5f442b884b0082)) (q (w 0xa4045813502a2 0x26945d3877c8083 0x24b209acbd515ee 0x1040ef413782ca) (w 0xdbc1ba877c82a3 0x8a40a8417d8f12 0x108c03d844482a3 0x22e446e8bb110e6)))) (q (q (q (w 0xdc4246828d129e 0x22ac1d6827b04a6 0x77e665868f0662 0x86c5f886f9117d) (w 0xff44f682b7026a 0x21a440688510f12 0x12342758ccb1172 0x10449680ef03be)) (q (w 0x6401481511556 0x2efc3be41358aea 0xdb442c83ad075e 0x1f843c4895b15c6) (w 0x252416a885710b6 0x4d407580e901b6 0x332c07781df091a 0x15d40a8892d1556))) (q (q (w 0x4d600c80290082 0x1f8a0a8c4eb1171 0x13ac0efc7c71002 0xfbc24f84cf01ee) (w 0x4e2125cccb02a2 0x1234248824b01ca 0x15cc55585750497 0xa400c86d1026a)) (q (w 0x4de00c8136826b 0x452020c1350082 0x1f1a09ac1d90172 0x203424881bb04e6) (w 0x122c13c84eb10fe 0x57c11480290aea 0x5ec24f8cb68377 0x2aac27588b9091a))))) (q (q (q (q (w 0x6436885750ae6 0x320c0bb42739996 0x4de13c813706d2 0x9ca0bbc5350271) (w 0x4de01481bb026e 0x3dc5f8807f099d 0x68c4ab407f8246 0x1e740ea895b040e)) (q (w 0xa8c03f80e901b6 0x12443e3807502e6 0x13ac406869f10fe 0xcc4679895a80ff) (w 0x3a406d82d50f3a 0x894146875e81b7 0x22e4665837b06e2 0x22ac19883ad09d6))) (q (q (w 0x6406d8d0d10a2 0x4dc275886900fe 0x1042ba85730a12 0x15cc555824b0052) (w 0xa400c86d10aea 0x1f1c0408bf08083 0x13ac0ef814710d2 0x58c09c80e506be)) (q (w 0x64496815f02ee 0x4dc020816502b6 0x31457840418052 0x1062a7804080ff) (w 0x23e206dc7850ea1 0x125c26740e98bd6 0x5de60984e0826f 0x5dc0ddc4eb074d)))) (q (q (q (w 0xa44b980410d3e 0x5de2a780410b9e 0x5dc1b4827904fd 0xc1426281771ac6) (w 0x6ee0dd804082ef 0x5da0efc4eb1611 0x5de27588690452 0x1faa0efc1df0081)) (q (w 0x9e4583424b8bae 0x283458242738a9a 0x56c014830504e6 0x9ce0208c4502ee) (w 0xa8c09181350419 0x32c430b808900ea 0xd7c1f98147028a 0x57c3f1853501ca))) (q (q (w 0x292c33284eb060a 0x13140dd82730afe 0x56c02085cf0052 0x4d60bb816502ee) (w 0x22120a2c5d7110d 0xe6410b41778bba 0x13ac20b801112b6 0x34b42bf84810cca)) (q (w 0x4d40dd81df1b12 0x131401480410b9e 0x75c3598a9c8053 0x35605680d48083) (w 0x1d8209ac29112d5 0x25dc48641bb8e56 0x1704240863a83bf 0x19ec5a984e304e2))))))) (q (q (q (q (q (q (w 0x9ce35787110e26 0x234a13cc4fd0a71 0x2ec213ec8b909d2 0x302a182c8dd0322) (w 0x2d5444443118a32 0x5ac519432590b6 0x17ec2fc8d4482d7 0xe8e4d184b686df)) (q (w 0xc4a1ebc1b913cd 0x197c2664125824a 0x192a189cc3908da 0xd3a1f9c6090bbe) (w 0x220a1fec6670ce6 0x2152211c8810052 0x30a2213c8530032 0x643d244358cce))) (q (q (w 0x60c44544458052 0x3452225c57f0b9a 0x2bc2239cc050032 0x195c45244c7819e) (w 0x1b7432886de8993 0x1544314870489a3 0x18443048d6089df 0x24bc5e984cc89ef)) (q (w 0x14a619e893489f3 0x339a295c60709a1 0x64435453186ee 0x14441453590da) (w 0x1d7c3d186148a7f 0xce449f82dc8ad7 0x10922b6c2c30642 0x2e7c36d858b8d76)))) (q (q (q (w 0x1af42c545978a42 0x177e4c887e48b17 0x82c427806f0b8d 0x253a2e3c77f03ae) (w 0x61c2e445e184a6 0x1ac420585fb8306 0xa42134615902a 0x8cc0f7442790aa)) (q (w 0x2ab20c6c18d0866 0x187a219c1870306 0x1a9c17043ed87da 0xccc19c87fb127e) (w 0x1e940c081850642 0x187600880150016 0xfca317c011161d 0x17a43cd87990522))) (q (q (w 0x4400580150bca 0x193e27587a48c63 0x18c430a8651800a 0x18c6008800b002a) (w 0x18c42e789731a0d 0x2c00a87ab103a 0x1ec2318c62f0022 0x195e222865389d2)) (q (w 0x5431086311052 0x18c631780110016 0x1e6a219c40b0865 0x1e9430e899f13d2) (w 0x1ae440e8181000a 0x5400884451052 0x29ac414461d8016 0x442198815088a))))) (q (q (q (q (w 0x199640e800b002a 0x1eca30ec5cf0c39 0x18742e286b30cca 0x60c008800b002a) (w 0x20742198815030e 0x1aac21085c48867 0x18bc31884330f5e 0x1eac0c38183103a)) (q (w 0x1086008800b002a 0x10ce0c0818519f1 0x1084275801d1021 0x3b62ed80ec8843) (w 0x1e7230ec0051021 0x4400580150842 0x18be13d899a8843 0x3b2318c68d0e45))) (q (q (w 0x13a43ce40ed8b9e 0x4400580150ccb 0x4400580150f62 0xccc63c44218842) (w 0x120c2448c3e8ce3 0x127425b46738d5a 0x3b607680048ceb 0x2c3d284eb1019)) (q (w 0x15da33dc011002a 0x194a0a7c56f029e 0x54005867b01da 0x106427140ed8022) (w 0x2c076879c8ca7 0x1062076c011002a 0xd8425b447988f2 0xd6435080ae8cf7)))) (q (q (q (w 0x60451c40af8ff6 0x6ec14b4187830e 0xa5e3118b6c8377 0x16c234fcbf90809) (w 0x2032361c5b31866 0x4400a800b0cae 0x1e644cc864e8caf 0x1084076881d00ce)) (q (w 0x440058227043a 0x187430a464f802a 0x18560c085e5133e 0xc8416c864f0fc1) (w 0x30c32b88290302 0x1e642f186150f36 0x89c10e842100ce 0x5440680ed103a))) (q (q (w 0x1a5a30ec0110016 0x1fec67c88110a32 0x18543cd861d115e 0x207403387990bc6) (w 0x61410e842101da 0x2c40682270302 0x195c4148011002a 0x1434611461d8186)) (q (w 0x1b2634489f28c9f 0x19c30a85e30f31 0x206421080ed103a 0x2c4068227043a) (w 0x1b2230ac011002a 0x33e440886cb8a32 0x19c3cc897b0ff6 0x87421080ed103a)))))) (q (q (q (q (q (w 0x440058185002a 0x185430482270302 0x203432b88290c3a 0x14941b08a4e830b) (w 0x89e346867a843b 0x60421080e31841 0xde44ed8cd48c2b 0x1b5a30ec6890d72)) (q (w 0x17243da46578c1e 0xf741f085cf0bae 0x9c431e46d3830a 0x286236ec5c90b86) (w 0x1bb628c86eb8d72 0x1bbe1e5847707a1 0x173c2ee834f17d1 0x1c343528be88e1b))) (q (q (w 0x178c32847238bba 0x10ec2208665180a 0x111c1638185088e 0x1cee0c2843b0882) (w 0x28bc19e819514a9 0x13ac16346998d32 0x61421d8441088e 0x6dc40f87b28e9b)) (q (w 0x142eb86d309ea 0xf741ed8be907fa 0x30143d2873b0f32 0x111c332874d08e6) (w 0xff60c284410876 0xf8400286a90e19 0x11cc3d28c0507b6 0x110421d84470cca)))) (q (q (q (w 0xb0c1fe8583030a 0x173c00243fd8e9a 0x111c3328c0507fa 0x1e940c2843b0882) (w 0x1c8c32843fd8e9a 0xf841ed83fd0fc2 0xb1c3328c05088a 0x61421d8441088e)) (q (w 0xd04565894e858f 0xcb62938515065a 0x17342e181d70be5 0x2b5c02a8a8c87c3) (w 0xcb44f443fd856e 0x182435c89cf1aea 0xb44068819a865b 0x66e19182ad059e))) (q (q (w 0xab606c80e70f61 0x10ee083810b0f61 0x1ec2222c0eb18e9 0x1ec2223c06900c2) (w 0x2332239c06300de 0x146447a44f586d2 0x1b8416e45158032 0x27a293c6a10cfa)) (q (w 0x5c4328c0a908fa 0x1b4e14d83a88d53 0xfa2370c65d13d1 0x338c613470d8eee) (w 0x14b4354800c8e47 0x8cc1d8452d8a66 0x15fc52045338472 0x16ec15e898e8d53))))) (q (q (q (q (w 0x2e40a045bb83ae 0x13f4098473b816a 0xf5a27ec1470263 0x1844268474d8656) (w 0x2a6c3f943418682 0x8c411782cc8ea3 0x9de13b80968eb7 0x322a3b0c37912fd)) (q (w 0x1a2c3068c6f045e 0xac615883d68c1b 0x250a3b1c16f135d 0x215a3b2c3830712) (w 0x188449747719432 0x11d436986fa8efb 0x1e161ef85728da7 0x9da060c2c10181))) (q (q (w 0x1442942778912 0x114069448990aa 0x34e2668903004a 0x2cfa3b2c3790ec9) (w 0x13a442847918af6 0x109e42f84270f33 0x325a3d1cbbd186d 0x1ab464947a78aaa)) (q (w 0xbd427147ab8e32 0x31cc18742f58d06 0xafc08882fe8f77 0x1cc52247bd8d6a) (w 0x8d611a85908f7f 0xf1a2c8c231075d 0x1a240e247cd8752 0x1f3e3668c2a838b)))) (q (q (q (w 0x135e26b84db0e2d 0x340226dc2750c79 0xd1e1a380d9035a 0xce019846107f1) (w 0x118642880e30fc5 0x2d4015804b0f49 0x19643d184f68057 0x2bc406286db0dbe)) (q (w 0xcfc15586890bae 0xc4e235831289ef 0x18f608581070f49 0x1e9618a823d1405) (w 0xfa2327c6910c9d 0x11fc60a40218042 0xdc4395447f882e 0x103442e472b86f6))) (q (q (w 0x9244f547d78d66 0x1a942bf81ad0b36 0x15fc0d68a670bca 0x9d418147db8d4a) (w 0x9d635981dd0f72 0x2afa18ac315175d 0x1a9405b8315017a 0x2ebc05a8abe817b)) (q (w 0x2f43428319063a 0x1a9415b857f0d66 0xb8406f87da817b 0x8ac0d6859b0492) (w 0x1a9415b857f03ba 0xc5605e80150012 0xc0c342870b09b5 0x1a9415b80b5016e)))))))) (q (q (q (q (q (q (q (w 0xc542e28a410902 0xb8205bc6b30afe 0x1a940d6859b0492 0x92455d822a8493) (w 0x2f418a85c5016e 0xadc2bf86b3002a 0x29c45c48ab6802b 0x110205bc6a5035e)) (q (w 0x2f7c2e486dd03c2 0xadc2bf86b3016e 0x8aa05bc185002a 0x924170861f06a2) (w 0x167c2cd8b8907ea 0x7841ee81af14e2 0x17142e187b90306 0x1a9415b857f0d66))) (q (q (w 0x17d456240bd802a 0x1b1c31a83990a06 0x15fc40980b71a2e 0x2de05e86a5056e) (w 0x6bc5f187d707f1 0x10f430f834f0b36 0x1acc4ea8685095a 0x5435282b70afe)) (q (w 0x1f5c1ed4183816e 0x9242cf80371712 0x1a9415b857f035a 0x297c5204315802a) (w 0xadc2bf86b303c2 0x1ebc69a87ac8633 0x188400a83190f62 0xc540c180b7017a)))) (q (q (q (w 0x29c420b40b7900a 0x9d4520805707ba 0x15fc05b81dd0c6e 0x61405e8015056e) (w 0x167c50b83da816f 0x7841ee81af017b 0x1a942bf85c50b86 0x1acc05b8185002a)) (q (w 0x2f40d782c68307 0x12fc2cf40bd8d4a 0xe6434281ad0492 0x9d41818a630e16) (w 0x2f40f08a4100ae 0x5435282b70afe 0x60c35980b7030a 0x217205ec4e7016f))) (q (q (w 0x187a0c1c6b30826 0xfd4170859b06a2 0x15fc1ed803717c6 0x6bc33240378d4a) (w 0xc5411580370b3e 0x1acc2e485fb03ba 0x2f400a86a5056e 0xde2bf80b70306)) (q (w 0x129c34286e30c3d 0x2e241fa82e1001a 0xf740d7859f0b36 0x1a9415b86b3062a) (w 0x15fc0c180bd002a 0x2dc01b840f0816 0x6040c38cc2802b 0xdc20580150016))))) (q (q (q (q (w 0x1a942bf80b7017a 0x20145f78bde8017 0x2c0c285bd056e 0x2aec225400b8d66) (w 0x90c1a48353002b 0x1a9415b86b3175e 0x27ba01bc00b030a 0x2de352895706a6)) (q (w 0xadc05ec10b1565 0x61c40282c6830f 0xd3455d80b6830f 0x7842e68185056e) (w 0x926005857f0d66 0x1acc55f8abd016d 0xd5400a4275830a 0xb1c01a834906a6))) (q (q (w 0xdc1248275016a 0x61435282b70d66 0xd1c560400b8016 0x1a9435985a5020e) (w 0x2b02005c1870016 0x5615b82430df2 0x2e00580d9030d 0xd641d80191079)) (q (w 0x1f9a01bc395078d 0x230442a88d71452 0x22f451487e2816b 0x144412d41879162) (w 0x190c38042498936 0xccc35c8b550756 0x9d615e847684b7 0x1ec67b82f9041a)))) (q (q (q (w 0xb860eb85e90b8e 0x1b7c1298453129d 0x2edc5dc83b1075a 0x101c06d826284a7) (w 0x19e436783b881b7 0xb7415d82c684c7 0xc0e16c86a5035e 0x24ba18ac1850591)) (q (w 0x156a18cc8ff04c2 0x1a84590431d8bae 0xd3638c847a868f 0x1e4a1a7c10f0875) (w 0x5b44ae4351843e 0x9961a382648757 0x19ca1edc6950db1 0xe4c05b440b890e))) (q (q (w 0xbce1a382f2816f 0x15aa1a3c5370c35 0x1a5429444178bee 0x36e02380da8877) (w 0x2b320c6c5d50319 0x2b8400a44418d2a 0x5ee228817a802b 0xcb21f0c6b307c1)) (q (w 0x1a6c0cd432d8bba 0x77e5d881de8337 0x25a129cb9704a5 0x28605480a104d2) (w 0x9a647485d311c1 0xe3c4ab87791601 0x1060c281d70082 0x23a21c7c5e3108d)))))) (q (q (q (q (q (w 0x2ec68f444b8bae 0x75c10b87d707ba 0x6142bf8d2d1876 0xf7622b8b1a8177) (w 0x2924220860719b9 0x114619983e30966 0x12d425b8b97106d 0xc962fb832488f7)) (q (w 0x24ba0fec1fd10ed 0xe646ab44818b4e 0xc542108398890f 0x12b600682c68843) (w 0x13145078a6b10d1 0x2c242bf85cf189a 0x1400c88bd074e 0x7642ae84f8896b))) (q (q (w 0xe9c45e88bf096a 0x173c24c8019189a 0x8dc4d944b5800a 0x12fe344833d038a) (w 0x13c635d84f10db5 0x7ba27cc0191185 0x19042b74503976a 0xc1c1764511925e)) (q (w 0x39c16c43098612 0x156e2d489aa8a53 0x15ae00c80291189 0x11c443a45a791a2) (w 0x115622a865688e3 0x16f6237846d125d 0x1756248816318f5 0x17de12c82610b6d)))) (q (q (q (w 0x16ea2fdc68f1365 0x23d42e781fd042e 0x22f403d844b1616 0x2ea0fec005071e) (w 0x316c43b81d70f7e 0x22f41c781fd111a 0x142e78b0b0896 0x8ec00f40bb91ea)) (q (w 0x1eb4147884f181a 0x36a00fc2e51052 0x357415a8d210b52 0x112a06dc00501fa) (w 0x3f62e788290b8e 0x68c00f877f04d1 0x7e2e780fd0342 0x20a400f85950895))) (q (q (w 0x181443b401f8b9e 0xe3c00280bb003e 0x13ac45e401f800a 0x26cc52389308177) (w 0x3645ef40fd8d1e 0x235a0fec2b701ce 0x2ec465801f09d2 0x19a460d4217917a)) (q (w 0xa3e336881684d3 0x22f215ac2b71319 0xd74643438f89d2 0x112e62784d686bb) (w 0x366a143c2871849 0x18b432645a98922 0x1a444ec45bb8ade 0x186e3ab8b268b8f))))) (q (q (q (q (w 0x215230fc3e314ed 0x1e64244462d8f32 0x193c5a14637895e 0x1ae43b846418c12) (w 0x10e422185388c87 0x195e28e87888a73 0x1222332c1a11a21 0x19ce0f4802d09d2)) (q (w 0x214233cc69d18d9 0x23fa339cd130ce6 0x1b662a687f506da 0x1c043108d890c85) (w 0x214c17c851906da 0x1b6442a84e7021e 0x19cc41781d70d72 0x2142213c42710c2))) (q (q (w 0x2c62170c7fb05c2 0x21442f485950cca 0x75c21387fb05c2 0x8ac4ea89c285c3) (w 0xb42758488884f 0x1c5a016c85105c2 0xb2170c4e30b82 0x248431b402d8f32)) (q (w 0x15da016c925005a 0x148419c825384a6 0x94412b85b68913 0x1b5a12bc5f7075e) (w 0x114e28e856f08a6 0x33d4271867d0895 0x1ad40878d710506 0x152c2b7444b872a)))) (q (q (q (w 0x5a42444595891a 0x13ac58b88528b6f 0x153c428802d1096 0x110c3e7402d8c5a) (w 0x193411981ba8b83 0x120c02941bb8c92 0x8ce6b185ee80a7 0x1bfc19d846f17ed)) (q (w 0x126c2278af11216 0x33c4e884bb0cb6 0x1f9a227c51b0ade 0xd3c180446f8bde) (w 0x8c45294483900a 0x2d045bd8aab0aea 0xebc57b87a7174e 0x140a2fbc37f02ca))) (q (q (w 0xcfc57845038372 0xd4e1a9802c8c5b 0xb231bca850059 0x104c20a464386b2) (w 0x1aac36687108ccb 0x1b6628d88ca8ce7 0x293227cc02909f1 0xacc15846dd8f2a)) (q (w 0xace15b8cf88563 0x1b7e46b801f1195 0x2fda2e0c5610b81 0x12fc34788ff08a6) (w 0x125c6c544bf8d72 0xf458d46e389c6 0x127422b80270b12 0x362c36484bb058e))))))) (q (q (q (q (q (q (w 0x30c06b80e11262 0x71a2c4c5190d1e 0xaac48a82ef04b2 0x9662368576838f) (w 0x8ac18a89d5063d 0x24a459782d88d93 0x2bb21acc3591752 0xafc163470180f6)) (q (w 0x29e4020830a8e17 0xc7400240418b9e 0x1d5e08382c6863b 0x12e026804b05f1) (w 0x1442026cc5d117d 0x144628c89cf0aaa 0x13f61ad84fd0281 0x253a3b8c4a117cd))) (q (q (w 0x3024016477f87b6 0xe141c6894e8f27 0x6ae0d58528870b 0x14a628c85210fc9) (w 0x8227cc4f9119d 0x86568897108ae 0x2562006c3f50019 0x61445382c7057e)) (q (w 0x115e51b894e87eb 0x3641a78ab3058d 0x1d7a3cac2b701ce 0x643f34799866e) (w 0xe541ae47a78fca 0x29dc22a83e886bb 0x182434883bc87d3 0x4c60988140877b)))) (q (q (q (w 0x7a3d6cadf0fb9 0x50210ac019042a 0x13c4244427984f2 0x15162a28c608913) (w 0x1ee630486911775 0xb1a3bfca2f0efd 0x5cc39f47bf821a 0xbb415882f08e7f)) (q (w 0x1d32158c2e510ca 0xbc61728865067a 0x13423a6c0c901a2 0x14643048b8b14c2) (w 0x1f6e56188468f9f 0x1c3c2e6826d03c5 0x1f6c41941e38c66 0x220c19c87e684db))) (q (q (w 0x5c00984ac8fb7 0x220400c88828027 0x18cc2b189a8802f 0xac430884c8895b) (w 0x18a421242b185da 0x14bc29b80128993 0x18ce19187548a5f 0x30723f0c5210fcd)) (q (w 0x12cc26847ed8546 0x1b8434a89f505a2 0x126467244b38c12 0xd5e1ab802c8dc3) (w 0x142428d8c6b0de1 0x6b41aa82da8de3 0x3584309878c8fef 0x3140658d3f0e4e))))) (q (q (q (q (w 0x2bc4268865b0d76 0xaac19f8bdb1816 0x11ac51a40c58d12 0x32e19f80c51816) (w 0xf32235c4e91071 0x192413d84911902 0x53448a46138c96 0x20ea0a6c577029e)) (q (w 0x1fee3028649832e 0x148c36b858708f5 0x156c177447b8932 0x3484012847b0cba) (w 0x14370821501b6 0x20f206dc6890a32 0xd223dc46b0ff6 0x184a291c83d0052))) (q (q (w 0x181c30b835f14f2 0x20ec28d86f10fb2 0x1c642b0891b09ca 0x26c62886210a46) (w 0x13961ca86af069a 0x211c28c84eb1075 0x1396418883909ca 0x326a291c2bf0505)) (q (w 0x1396235883d09ca 0x48c03882bf188d 0x30c0bf816f0506 0x20c40028215189a) (w 0x11ac27287d9107a 0x5fe424847b0c92 0x5242de8249129d 0x15bc2298239071a)))) (q (q (q (w 0x273c47f8c0b0ae6 0x1a345bd85190d72 0x1441e41498aaa 0x15542fb42499076) (w 0x38e071802c871b 0x15ca15dc2bb0059 0xa4463447b8a1a 0xdb40ef44e591da)) (q (w 0x161e0af87e48ab7 0x8822dec3b510d5 0x8dc63745f78bae 0x2d541178a548c27) (w 0xcbc34785330762 0x67e0cf802c845f 0xb2299c6f50059 0xb7c01642db85b6))) (q (q (w 0xc06180802c85bf 0xb216ec2dd0059 0xd5401643498692 0x3ae075802c86ab) (w 0x3d216cc2d90059 0x36401640f58586 0x37e06f802c81b3 0xb2073c0e70059)) (q (w 0x1a8401640f381e6 0x1a86353802c8c93 0xb2352c6a50059 0xadc01641a5834a) (w 0xae615c802c856f 0xb20d3c1a70059 0x6bc01641ad835a 0x6c616181b0835f)))))) (q (q (q (q (q (w 0xb20dac2c30369 0xd9401642d785ae 0xd8e1b1802c86cb 0xb2353c96d0059) (w 0x27ac01646f19312 0xd161a2802c8deb 0xb21ecc3d90059 0x2a4401647fb95ae)) (q (w 0x1f163e2802c8fff 0xb2121c2430059 0x180401645f58bea 0x191e323802c8c03) (w 0xb2400caa70059 0x2cc401642e385c6 0x201e579802c9007 0xb2407cbdd0059))) (q (q (w 0x2f2c016481797da 0x2076494802c9033 0xb240fcb290059 0x1dbc0164825993e) (w 0x20a6667802c8edf 0xb2413c8270059 0x3434016482f92ea 0x20de680802c9063)) (q (w 0xb22e5c5cb0059 0x2af4016408b8116 0x2016402802c907f 0xb2421cb3d0059) (w 0x2d8c01647398e72 0x1a5e34b802c9093 0xb2289c5130059 0x241c016457d8afa)))) (q (q (q (w 0x213659b802c9097 0xb2427c9690059 0x2504016458f8b1e 0xbce179802c90a3) (w 0xb2429ca6f0059 0x3c401647ef8fde 0x204e409802c81e3 0xb242aca1b0059)) (q (w 0x2974016485792a2 0x996132802c90b3 0xb2222c4450059 0x15b401640e981d2) (w 0x10ce219802c8adb 0xb230ac6150059 0xb0c04845278a4e 0xff61fe802c8123))) (q (q (w 0xc9205bc0b70059 0x5401643258586 0x2d616180b4802b 0xb2161c3030059) (w 0xad4016400b8016 0x9a6134802c856b 0xb2147c28f0059 0x120c01641fd83fa)) (q (w 0xace159802c8607 0xb2241c7950059 0x10401642ad855a 0x6ae0d5802c8083) (w 0xb2380c7010059 0x1f3c016435986b2 0xb63fb802c8f2b 0xf9e1f3897d14fd))))) (q (q (q (q (w 0x24c407c818f05e1 0x1f3e48a89bf15e2 0x17740ef830d17e5 0x1c0c32c890b0d1a) (w 0xc36382862b0c52 0xe12375c6eb119d 0xf2a1c2c55f0ab2 0x12c46054559862a)) (q (w 0xf5c3c586bd1152 0x10ec65381bd0e5e 0x16ac57880d10192 0x12c634682ab137e) (w 0x2761e7809d0245 0x230201dc0e10075 0x30c07282d10d36 0x20f40d388ce8abf))) (q (q (w 0x312381c5e30bba 0x32c2b740c58a42 0x302c2fe80c50a96 0xcfc17288650a42) (w 0x1b3c15c8684818b 0xb642848c888197 0xc841de4685903e 0x8aa1dec6090d0a)) (q (w 0xc9c3cc46858572 0x18443a3819c8f17 0xce4394419d8c12 0xbac3308b6a8c23) (w 0x16f62de88cc8e53 0x5cc1e38a0d04ca 0x1f2415186431022 0x2302132c8c10baa)))) (q (q (q (w 0x6623a3c3b509d2 0x2cac3dc8b9f004e 0x6400f41998c12 0x1ca60df8728803f) (w 0x1ca41b68af504a9 0x13f610f84fc8e53 0xe8a1aec71906b9 0x3fc17743a38d36)) (q (w 0x2e416342ef837a 0x10b6216812300ae 0x1fea3ccc0310111 0x13ac45947b9869e) (w 0xa6c0b983c68fef 0x10f424a80a08537 0x38404081430886 0x260b68009000e))) (q (q (w 0x2f22070c805069d 0x14644f1833308a2 0xd9407182dc8287 0xef43f08b2a887b) (w 0x1c6446b84518c12 0x6b438183d1119e 0xb640c4819f08ee 0x2682381c391062a)) (q (w 0x1dc45947e18556 0x48c2d487cb103f 0x13f40a3873b0a12 0x1c6446b87e10fce) (w 0x62423b824507a2 0x1cee3818391062a 0x1d343f0c7f71181 0x234c22089bf1262))))))))) (q (q (q (q (q (q (q (q (w 0xbc45ce474d907a 0x26fc48a80f907ae 0x234c41e874d031e 0x1f2a178c68f1132) (w 0x6dc10380750b52 0xdb4178829d137e 0x1f82178c315045a 0x1cec38182f10a32)) (q (w 0x3c4c981e285e3 0x32d427e88d10a5e 0x199c335823f0b56 0x2084363883d07a2) (w 0x235c506871917c2 0xdb4172881505e2 0x34ba0f1c703062a 0x24c4506823f9042))) (q (q (w 0x205446080cf016a 0x1fdc178c7e70556 0xc5438181e30ccf 0x283431688d683c7) (w 0x8fc169462d902a 0x18b4578833f11ae 0x39434782ab0fce 0x78c061831501d6)) (q (w 0x1f3c63b88d6847f 0x2054469883d1a5e 0x81a316c93106da 0x6dc316829d08e6) (w 0x24c406b8189137e 0x30c18a836d05e2 0x4fa178c23f03c6 0x198c03e82ed02a6)))) (q (q (q (w 0x18c422387670152 0x282424584910f96 0x1f9c28d815f0aee 0x230417880e301b2) (w 0x20540f180c3047e 0x199a03ec39106da 0xe5c03e835306b6 0x1f8203ec815062a)) (q (w 0x2bc43f3813f819e 0x205419083530752 0x97413089be82a7 0x235c28c85a883c7) (w 0x1f2c45984eb1182 0x1f40a983c70546 0x54e46c8815141a 0x233c34b80c3044d))) (q (q (w 0x22c38085291182 0x8fe190881506ae 0x3445ed86bd038d 0x3dc28c83110192) (w 0x30c27581231182 0x234411f82ab15e2 0x2264469806700f6 0xf1c46b88b30642)) (q (w 0x54c10d82230532 0x236403e8815141a 0x1f2c04880a082a7 0x193430384910b3a) (w 0x107c20d86210c96 0x1c8c20485c5081a 0x234435585e50afe 0x3dc50a81b7037e))))) (q (q (q (q (w 0x20f42f182e50246 0x181c20e409184f6 0x1aac2f2857f0b92 0x6dc468818918a6) (w 0x7cc26e81f50f96 0x1624048805d00ee 0x1b4441e80b50bc6 0x22cc13d84af0556)) (q (w 0x53a03bc15311b2 0x12c4127858b091a 0xc841d4831109a2 0x146405a8077078e) (w 0x226440a88d3095e 0xaac36888d900fa 0x233c3f08153107a 0x14643bd83e880ef))) (q (q (w 0x2eac595875d0cb2 0x182428187310b1a 0x10ec03b8191179e 0x54c41e88d30bc6) (w 0x27203bc2ab0d1e 0x6fc0618a1501ee 0xc840f588d115e2 0x1dc46b87190796)) (q (w 0x236403e88150bc6 0x11ba03bc153107a 0x165c3fb88c10aa6 0x1f9c46b852109a2) (w 0xd4c1ab8643049e 0x205403b88990642 0xb7415c84148123 0xb0c352857f00ae)))) (q (q (q (w 0x15c22888ce80af 0x6dc0df812311a2 0x235c0fa81ef00ba 0x1c6413d81890476) (w 0x15e1e583c705b2 0x178c03e80c30122 0x20f446c881500ee 0x1f402b409182a6)) (q (w 0x15e41e88150bc6 0x1b6c32d86310fc1 0x190c3f388d70a42 0x15e02b832106ae) (w 0xc84321831111ad 0x115450c891c813b 0x9ec46b826f0c06 0x2741e583c70e32))) (q (q (w 0x18c425d865b093a 0xf4460846f0a36 0x38c15680eb0fce 0x2264469809100ae) (w 0x236403b85e300fa 0x1f8201ec153107a 0x236201ec03d0d1a 0x38c30087e70366)) (q (w 0xd3c37a82dd035a 0x1a9440a82b7100a 0xddc43640578642 0x15e0b28057075e) (w 0x3a407187db11ad 0xc8441285cb08e6 0x20f4148805680ef 0x15e1d088b300ee)))))) (q (q (q (q (q (w 0x57409180e30fcd 0xadc4ac407782b6 0x23641b6837710da 0x15c03b8af7075a) (w 0x45203bc5cb08e6 0x21b203ec2ad106e 0x15408582070c5e 0x172c239807700fa)) (q (w 0x296202ac057034e 0x15441e886d06ee 0x23da03bc0e100ae 0x207c091407d80ae) (w 0x1f9a048c07702b6 0x1f404880e302ba 0x2440b087ca8123 0x174569407d80fa))) (q (q (w 0x5b441b81230312 0x176c0b587cb01c6 0x1f4436800b11a2 0x15c02a883d00ee) (w 0x20f467887e680ef 0x15603b805700aa 0x146c3dc879711b1 0x1fdc02a88831182)) (q (w 0x21b459c803c80af 0x1f9c28d815f00ae 0x230469b80e301ce 0x15444181730fee) (w 0x21b4499803c80af 0x5cc02b80f701c2 0x48a02bc0551106 0x1ec42768065054e)))) (q (q (q (w 0xaa415d82d9035e 0x1a94071853306ae 0x154441803d0fee 0x1de0b38c5480cb) (w 0x2463f3807d8a36 0x1f2c3fb88c100ca 0x212c048406580ae 0x15444188c1056e)) (q (w 0x27602b87cb0fee 0x1f2c3fb80911181 0x21b4032816f00ae 0x15602a8883013a) (w 0x1f642b9854b0911 0x15e344883d04da 0x1963ee833f10ed 0x1b5a048c52b0b39))) (q (q (w 0x2dc17c409d8d12 0x100452184cc8143 0x211a05bc54b0c4a 0x1f640b4883500ae) (w 0x4cc42385211066 0x16dc2368ade80af 0x148436d86bb0aee 0x3a60238d6481c3)) (q (w 0x169418e846b1079 0x18420a9c1971076 0xdf45fe415d8a4a 0x65c274803482c3) (w 0x5fc3be8a0082d7 0x1bfa0d9c16b108e 0x92428c89cf0c7e 0x5ac42386b90366))))) (q (q (q (q (w 0x5ae0cb883b02fe 0x50c37080d31b15 0xd400f849900ae 0x65c41d868d107a) (w 0x17940b584e91066 0xd60a988411072 0x15e030810d0245 0xd2069c5910759)) (q (w 0xd6235883d0a9e 0x54e4df80431229 0x14f4019845d04f1 0x5fe06883e682d7) (w 0x36a0d9c2390469 0x85445089030a96 0x29e412440db803e 0xd60cb803508d6))) (q (q (w 0x245a0cbc1a505b1 0xdf42ab41c78702 0x323c5518d09133a 0x7be35c89d90c46) (w 0xd211acccb0291 0x27542dd4239909a 0x98c1608d0e847f 0x96a124c3150772)) (q (w 0x27fc2bb426386f2 0x9be60f886a84db 0x9e629486d90fe1 0xa9e466801911b1) (w 0x1f220b5c16b028d 0x196c04e42ad80ee 0x643e542f18c4e 0x110c29d43118f92)))) (q (q (q (w 0x18843ea437d8872 0x198443681c10b66 0x234c1688af11972 0x15c412783211132) (w 0x7ac2d3835f0fce 0x4fc34785e3102a 0x16ca09fc35f0fce 0x188443685a707ae)) (q (w 0x14ec389809b0ce6 0x2ea449384631766 0x34bc194869d18ee 0xe8c32f849d031e) (w 0x146c318810113be 0x205444c88d30fce 0x230409f871903d2 0x862080c5e30fee))) (q (q (w 0x169c5d081bf1a06 0x12dc651865f0d56 0x1a7449385090a5e 0x24c431684f90316) (w 0x7a44698bc315e2 0x4fc38c86d10d1e 0xe842f187f71182 0x13e209fc1010266)) (q (w 0x1c6464a81fb0d3a 0xd3409f886c83f7 0x178c08081fb0a5e 0x27dc01e886c8203) (w 0x40406787e702de 0x40637b87f71182 0xd446b82930789 0x1a84075808b06b2))))))) (q (q (q (q (q (q (w 0x4fe02a88cf0bba 0x124409f83b31181 0x5bc0b987e70f96 0x4fe44188d902b6) (w 0x148446087930fcd 0x235c07386970a32 0xf443689f70f72 0x220c02a88cf0dee)) (q (w 0x1542ee88ce83f7 0x236409f81fa8723 0x4fc02a86ea827f 0x1ce43f341fb8742) (w 0x22c02a85090a42 0xe8409f85111182 0x8cc3f041fb83f6 0x8ce1d0813f0dee))) (q (q (w 0x21b40c4838b03bd 0x8cc3f388430fde 0xe441d0813f1996 0x235c02a88cf0d16) (w 0x4fc37b8d6303f6 0x19241ac41fb8742 0x83e10780348467 0xe46324864305b9)) (q (w 0x190c40e84631751 0x1a0416e43b38c92 0xd043ae43b98cd6 0x31e063872d173e) (w 0x22fa1e2c1a70069 0x9440543e7921e 0xc841138bc909a2 0x22c434b88b50586)))) (q (q (q (w 0x1dac27380d90eee 0x2b6c0308069058e 0x22e43f18521173e 0x3c32943e98d12) (w 0x2fc0db85c50a72 0x7c42f9873909fa 0x4640d68245120a 0x1c24383818909ce)) (q (w 0xee41e382d9062a 0x185407183570ec6 0xf9c356812107d2 0x9ec01a805d0da2) (w 0x230a007c1fb09d2 0xf5c5638193044e 0x1b6c26886bd046e 0xd5c3528b850a52))) (q (q (w 0x139c16c82df0642 0x332c05580d90576 0x2ae0c486890da2 0x1b6c26886bd0339) (w 0xd5c2738b850a52 0x1b4400d87ff0642 0x2ac16340bf8d12 0x7d40f981b9017e)) (q (w 0xa3a055c03500ba 0x150c35884e3023e 0x13c0868573116e 0x38c1ab82d8817f) (w 0x14a41ef80be823f 0x13a405584e700c2 0x7d40c4811f09ba 0x7ec007805d006a))))) (q (q (q (q (w 0x36415d82de801f 0xd42f1800e80bb 0xdb45f588be801f 0x21a40878817072a) (w 0x3e0fd800f09d2 0x7ea055c3550355 0x57c23040bf89d2 0x205a0c9c5430ae6)) (q (w 0x1ecc3d7810f072a 0x64a0cec0d901ce 0x38c0758529017e 0x1ad40fe86e28327) (w 0x43400880c30d12 0x676288819c8023 0x7ec0ce801110d1 0x104c5b588b68023))) (q (q (w 0x22fc35684e307fe 0x12dc32f8497021a 0x1a240fd8511058e 0x39c06180110bc6) (w 0x38c075852901b2 0x2fc01a819305aa 0x64e27388b08023 0xf0405382770e2d)) (q (w 0xb0c323848b04d2 0x22d43e3814f035e 0xb2434b85a90562 0x6c0558149117e) (w 0x43426c880d0f3a 0x48c07b84df0212 0x146401a88091996 0x52634486d10326)))) (q (q (q (w 0x6760ad817304d9 0x5260c985190292 0x5cc091810f10d1 0x112c43441ab93fe) (w 0x14640d5856f0a86 0x22fa0a4c1490326 0x64c0a481ab8a22 0x7ec00780bf0022)) (q (w 0x4602687e2801f 0x10ac3e3404d87be 0x1c5409840bf8fc6 0x5bc42b87ef0e72) (w 0x190c42c804d01c6 0x222026c00f042e 0x142437981470c2e 0x13c27185430ade))) (q (q (w 0x27fc163810d0246 0x149c34181af035a 0x10f43f7885505c6 0x1924071816f10ae) (w 0x13405f80af0c86 0x27fc0fd800f042e 0x22fc3cb87e2809b 0x36415d8390809f)) (q (w 0x4c628d87e2817f 0x2c941154147809e 0x1ffc0558031078e 0x15c15c82c70ece) (w 0x51c071843d0fde 0x19240fd804d02e6 0x85c05f80af0c86 0x1360fd8193001e)))))) (q (q (q (q (q (w 0x1320a3c74710d5 0x1fe2026c1fb09d2 0x2ecc3d58233023a 0x207436383b317c2) (w 0x2bc273804d0e32 0x3c10b86490c86 0x2e43df400f83f6 0xae4367831f0246)) (q (w 0xb241e387790402 0x5bc08f8197033e 0x1360c280e306ae 0xd4c1e089e50e2d) (w 0x65c164826909b2 0xb1c05581a500de 0x213c3568109021a 0x18e420c40ab830a))) (q (q (w 0x1ab438b84e30c6a 0x2e62a18784815f 0x2e40578505025d 0x6141a48353076e) (w 0x13a416388290952 0x80416483c6815f 0x1d405782d9033e 0x2ac091806300de)) (q (w 0xbcc10b804d0a52 0x2ae0458185109e 0x1ab406585bf0b01 0x16a057c6cf0572) (w 0x19fc26a8d771a7a 0x1b3c3568717015e 0x2be2b0812c80b7 0xb6c0fb820300b5)))) (q (q (q (w 0x104c31d405b8572 0x16c33684e30822 0x1b3c18f80af0e2e 0x1de414c86370572) (w 0x16e0c286ad078e 0x138c35286830059 0x81c0ec80590bda 0x1c241dd819f0de2)) (q (w 0x2cea016c6ad062a 0x16c1a982d70782 0xb1c0868063005a 0x213c05580e701b2) (w 0xb6026818509d2 0x5cc274815b04d9 0x85c0268529005a 0x3c0fd808b05e6))) (q (q (w 0x1360d588b0805b 0xd5c0b7876f105d 0x142438d827901c6 0x16e071858e80b3) (w 0x65c163810d1a99 0x22c2055c0bf0c86 0x13a402d80af8262 0x16604580590a12)) (q (w 0x13a40b7808b015d 0x13a40ce805980b2 0x2ac071804e80b7 0x13e02c84e900b6) (w 0x13c02cc04d042d 0x3c01684e90116 0xae423b400f83f6 0x47c42583d10796))))) (q (q (q (q (w 0x43c41f402d82de 0x16e370801e809f 0xb72055c693018d 0x1a5a05cc6690cfa) (w 0x326a05fc8c304f2 0x2fc002882d04f2 0x3dc32f8c4a817f 0x18241de881b0b1a)) (q (w 0x3c26281890bba 0x354c3cd40c782de 0x29e40cf81970492 0x142e7830b1612) (w 0x214406381811186 0x85c22282d90772 0xb7435286870722 0x111400780bf001e))) (q (q (w 0xb743528391042e 0x8ac55783c8818f 0x32743f440cb8592 0x142430f84c2821b) (w 0x141a096c697023f 0x29e408680bf023e 0x1b440c481ad033e 0x1b4413c8784823f)) (q (w 0x13ac64c87c68263 0x8ac14d81498262 0x19bc341811f062a 0x60406382b9001e) (w 0x1c5c2a1819385b2 0x2144007811f062a 0x1a0c33782d90172 0x1d9c3cc4197818e)))) (q (q (q (w 0x14041e38141120a 0x1bbc0c087090aca 0xc5412284fc833b 0x13140b7819d0e2e) (w 0xb6405c8851001e 0x67606382bb0572 0x6ae1ac8c7718a1 0x6ac10b819d032d)) (q (w 0xb640c080c70cde 0x153c0c9419790a2 0x1c641e3821702de 0x214411580cb04d6) (w 0x3c16c81810172 0x2e60cb80c70572 0xf1c10b816f023d 0x2e40d6823b0466))) (q (q (w 0x1a0c33782d9001e 0x47c10b40b9818e 0x1c1c0d68bff0466 0x2e418a839708ee) (w 0x19bc34182b9032e 0xb640c0800f018e 0x21ac3a388b08173 0x206427a800f0052)) (q (w 0x2e40078217003e 0x1a0c096810c818f 0x1a84045844514f2 0x1b4416c8189017e) (w 0x522065c00f018e 0x140b984f50a9a 0xd415c85e30dde 0x32c352882505ba)))))))) (q (q (q (q (q (q (q (w 0x3c06386d10e36 0x222063c0b905b2 0xc438a84650fda 0x1dbc10f882f0282) (w 0x5bc16c802d0dde 0xb405c871a805b 0x3c42de402d818e 0x31c01680191032)) (q (w 0x13b2016c0b9001e 0x12bc018c00f098a 0x19c18580048113 0xd241aa800f0e02) (w 0x178c0024067830a 0x3c03380350173 0x2042033c02d0112 0x17542dc40898866))) (q (q (w 0x148403b40c78ae6 0xd5c2a780c68197 0xf3c0ad81730c86 0x19c1aa80890592) (w 0x165a063c00f005a 0x3c629084d10b2a 0x3c3448ccb0272 0x190c10b83570642)) (q (w 0xb40448353049e 0x1c4c2a1813100ce 0xb24063876704d6 0xd5c033808906a6) (w 0x190c10b834906aa 0x32c10b4067805a 0x2a0c3e940c78c86 0x85c1908521018e)))) (q (q (q (w 0x13240e240c78c86 0x12444978383073a 0x1edc3ee854d1516 0x3c66580c70fe6) (w 0x190c10b83570642 0x19c0c28353049e 0x23fc3a840c7805a 0xdb4321821706ae)) (q (w 0x6146b181730c8e 0xb4063800f098a 0x2cec08a406780ce 0x206c05f81a7100e) (w 0xd5c00784c50116 0xf0c1e08643042e 0xb4033818506a6 0x3c409c87e480cf))) (q (q (w 0xd43448ccb0172 0x85c1ab832100ce 0xd4c127800f0c86 0x3c2033c02d030a) (w 0x1abc2be408b8d12 0x145418089119a 0xc8400788310082 0x19c0168643042e)) (q (w 0xd4c127808a8083 0xc8466580890fca 0xd5c3218217001e 0x10401a80b9005a) (w 0x85c1ab800f0a52 0x164a020c02d0c86 0x1fec35780f71576 0xd8436d84f50d6e))))) (q (q (q (q (w 0x2fe34482b71506 0xc8405f85210271 0xd544ab84af06ae 0xd4c3218217001e) (w 0x19c01680410866 0x1464e893e805b 0x19e18e88cc8083 0xb42ec8041001d)) (q (w 0x200c08e83d8817f 0xecc1be8bb31856 0x190c38c881d0d8e 0x3ac07180bf042e) (w 0xd401680ed0b4a 0xb40758146817f 0x31c2a68220818f 0x176405f8067000a))) (q (q (w 0x3c2d2802d01d6 0x176c0024067806a 0x31e00e800e817f 0xff40cc81c310d5) (w 0x15ec19688cd0682 0x9e410b86910ba2 0x24fc46382651186 0x7a438082c7018e)) (q (w 0x39c2628ccb00ce 0xb406c80eb01c6 0xc2033c00f01da 0xc6016806701d6) (w 0x3c01680c30429 0x18e031803480cf 0x10205ec2b70179 0x106016800f0bc6)))) (q (q (q (w 0xd44c082a30559 0x24fc07185290082 0x19c01888c5104e 0x1fe2020c02d01d6) (w 0x1c6436383b307b2 0x203c3218747119a 0x21ac0448041042e 0x209c01888c5017a)) (q (w 0xc601680eb00ce 0x5cc020c5d50f91 0x3ac033800f0062 0xb403382d5005a) (w 0x2a423e8096801f 0x5cc10d82a106a2 0x1484268402d80d2 0x82c01a4031867e))) (q (q (w 0x2261838bf480cf 0x7d2063c10f0c01 0x1d3c0c889c7039a 0x352065c759082e) (w 0x7445b40d58046 0x1b1c5b740ed9166 0x436274886881e3 0x1c5c4a786211881)) (q (w 0x123c2b985430a92 0x14d208ac577091a 0x43408ec86d0052 0x2e444a7411f86ee) (w 0x5941978c07025b 0x4b63af812c8263 0x123c1b88b57129d 0x5942bb83ad091a)))))) (q (q (q (q (q (w 0x66a0a0c28d050a 0x145c5fd894f0e96 0x13c423d41478a16 0x60600f84e48293) (w 0x124a0c9c00f0d89 0x19dc17a41978ba2 0x66e2fe83248333 0x17020cec16d18fd)) (q (w 0x1a5439841a78d5a 0x6be35584ac8357 0x10f201dc0690075 0x5c436940698c92) (w 0x7c636387aa839b 0x7a0f9c5d91741 0x1c01641f78dda 0xb6199856c800f))) (q (q (w 0x14b20fdc3d30c35 0x1a6c0bf41fd8102 0x80635582e082ff 0xa101c5dd0a0d) (w 0x16240714003831e 0xb9406e86f88417 0xd2113c2b701bb 0xa7c01a4233853a)) (q (w 0x6860d08034846f 0xd20cfc19f0069 0xa8c01a42498532 0x9962f38034849f) (w 0xd2134c5eb0069 0x1d401a426d8bd2 0x1e603c803480eb 0xd203dc07b0069)))) (q (q (q (w 0x1ac01a406f80de 0x6960d2803480d7 0xd20ffc1ff0069 0x74401a41cf839e) (w 0x74e0e9803483a3 0xd20ecc1d90069 0x68c01a41d783ae 0x6a60d480348347)) (q (w 0xd2039c0730069 0x75401a41f983f2 0x826104803483ab 0xd2103c2070069) (w 0x7a40f24035841a 0x6c60f481b083cb 0x17c2106c1e90be5 0x14345a241e983d2))) (q (q (w 0x1a941e2859e84ef 0x166412381b0851f 0x75c2e441b18b3e 0xcc40ea85de8533) (w 0x30c49882cd1276 0xa7e35784f4853b 0xa8e0b789570f99 0xa62156c2b70889)) (q (w 0x73c1d442998d66 0xaee35185a08563 0x19d2161c1fb0a81 0x6dc3a042c98d1a) (w 0x1bc3de82c685ab 0xb8603d806685af 0x19c68f81a112ad 0xbce35a894a85c7))))) (q (q (q (q (w 0x20c11b806b0151 0xbd60ea82c680d7 0x33d4141867d0401 0x99c17c42019ae2) (w 0x14645244267839e 0x6a41f882e6863b 0x7fc67482c6863f 0x2a320ffc06f00c6)) (q (w 0x124052432583ae 0x2a9415d40498152 0xdb43408732814b 0x2c4407b82f905fe) (w 0x1e2215dc6b303ae 0x18a4665868f08a6 0x2dec18c875d125e 0x22f435c8a2f0aba))) (q (q (w 0x1bdc25a88b10052 0x101c26643419172 0x1e0c1a0849f190a 0x24bc18c87590c52) (w 0x157445c8a2f16f6 0x22c401488bd0d72 0x22c218cc6f7096a 0x188c49788bd0052)) (q (w 0xc6618c855d003a 0x81a1a0c1a90411 0xdfc12d43498342 0x75408982f884b7) (w 0xd5e085875686ab 0x14bc13586e71969 0xd7c5098ca3079a 0x30609480c084d7)))) (q (q (q (w 0x20aa094c1d705e5 0xa0c0db867d1572 0xd661ca86af19ea 0x33d21bec1a50565) (w 0xb8a085c10b03aa 0x9240da822b057a 0x75c01a80670466 0x3e437241b584da)) (q (w 0x39c0d282d885c7 0xb5e0eb82d686ff 0x19a1c8c6a10a25 0xd20f3c20f03ce) (w 0x9d617c82ff04ea 0xaf417c81cf0455 0x20da17cc6f90732 0x13ac18c4397878a))) (q (q (w 0xe7603a81228733 0xb0621682c10d91 0xa041f9825d138d 0x1e041800684bb) (w 0xb1c119806f0691 0x1a0434182bf084e 0xc9408581d70cde 0x9c01289308107)) (q (w 0x331c19580028693 0xcac58143b39262 0x1714136847e876f 0x18d433e8681082a) (w 0x42c0eb821b0446 0xe543558083064a 0x88e08385228107 0x2d221dec6af090d))))))) (q (q (q (q (w 0xb60b282b7005a 0x8221e1c27500cd 0x26ea1e4c2fb0f4a 0x277a1e6c4190212) (w 0xf3e0c880cf0a36 0x10121e8c39506a9 0x2c6c3c085b5085e 0xb24392865f135a)) (q (w 0x277c0c789d10976 0x33c1d1833b0652 0x153c3a043a38bb6 0x1b341e6812a87a7) (w 0x4ae22184a70ac2 0x142437983210f0d 0xf360b2868f0aee 0x158c5c143d993fe))) (q (q (w 0x14469e80530952 0x8dc03580a7058e 0x122c1e6405383aa 0xf6411b820700a6) (w 0x61417c86c70d5a 0x21411b824c80a7 0x14c43f406b8346 0x48c30c81a30186)) (q (w 0x21a408782f903fe 0x17b434e86ad030a 0x20fc2fa40538e3e 0x14c434810f0472) (w 0x1c7c35681850bda 0x1c240db8a8680a7 0x19fc2bc8a1105e6 0xf3608786ad0d02)))) (q (q (q (w 0x1a7430c81a30b35 0xafc2548d1687cf 0x18c03782c687d3 0x904123820e87e7) (w 0x48c06183d90483 0x1b1c35683e907e6 0x91e0c2810f05f2 0x95c23481471185)) (q (w 0xffc26581b70ffa 0x19b433784e305e6 0x15dc2ba8543048e 0xf9c11686ad02ca) (w 0xe9c0c2810f05f2 0x27a0a3c87f13fe 0xd4122865100a2 0x27e03a8237041e))) (w 0x61408782f9028e 0x1c7c1d383cd00a6 0x21a4262827d1996 0x53916e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2150150837085366486082543937691666),(2,6980034645),(3,106114483101829),(4,8117468198679071490181),(5,127008962437172),(6,1031444175261311109),(7,1581108),(8,1144024266984562720),(9,14631420108),(10,74357940782199408342237236),(11,1139528367697559616),(12,16979255381),(14,6912925781),(15,8322211925),(16,802220208143081936004879515657),(20,16980287575),(21,954846144130785364),(22,73751227067819494625148969),(24,68726724927517),(25,116561655931021),(26,1044931881714384936),(27,9408708775686329204896),(28,563006585048571945),(29,882795697455374469),(30,7896075746245157240887),(32,116557896933460),(36,7674638256168252833927),(37,104465886683271),(38,139652205445245),(39,1108003718115483700),(40,13825794191),(41,349852647002576971771022818299901666304040),(42,125908443381812),(43,968361890748178567),(44,139654889898184),(45,63777513578564),(46,134151425646644),(49,9195020328),(50,9297978754047796494389),(51,1044926384022028328),(52,139100167577652),(53,71335072812820728521039912),(54,62871559003799854209179781),(55,9195003944),(56,905311496569012357),(57,110510113595432),(58,9731907624),(59,6174253073),(60,110510650499112),(61,13490004008),(62,5704491025),(63,270246217769000979),(65,77077544360071099111981096),(68,69826370838587),(69,4612077867882879762461),(70,51682751291421),(72,70126147029229946415054908),(77,1148557008100139191),(78,68727664902236),(79,1044930232044363816),(80,69218124440399974285623348),(82,71335072956957909446852756),(85,20771337597363956928541104433765859332),(87,116561655595101),(89,6752183940747769995358),(90,76170222797034074375888946),(91,57181517570127),(92,5839167529),(93,16913178748),(94,127005875036212),(95,56630687997993),(96,7748474770410060284051),(98,4612077861835095998493),(99,9408807852128613974068),(101,11327853224224823142456847554874268314548499218473),(105,35738289020960),(106,3099219652964123844614),(108,10000425012),(109,1825632291587594879078254178959364),(110,1148518522240204950),(111,117107988783156),(112,37783211804855575886692381),(113,10537312308),(115,10000310324),(116,262464748901864310168371920935),(117,14295408692),(118,126458200129621),(119,50033617797149),(120,9445881522748867059900),(121,117107988668468),(122,7822122130718134927413),(126,262463237633904823839481896966),(128,77078356016810335821799465),(133,1148524020133584936),(134,14429896758),(138,23295470272980501952060196109119440942750912331808),(141,139643815895095),(142,139102583701558),(143,139100435259455),(146,4501284810151336230941),(148,1040449723704950824),(149,5172583967848247954125775598485638),(150,262470491963644316103228096544),(152,2150158270166174269051089235386414),(154,571992890495279136),(155,116004785676310),(156,14295466012),(157,274854124593013465284138573829),(158,262474119405294048980687765580),(159,963839595261722676),(160,32039928803539492259987505),(161,8560320643241081315381),(162,126456722956352),(164,563013731203121184),(166,427892547504234549),(167,6174670911),(168,1745003),(169,34088551882759),(174,563017029335392285),(176,69825297129519),(181,5111692167150437792732466264572044),(187,125357211328576),(188,76775866388575340004229286),(189,2515281262251981731508037960089628),(190,2150158270771006118245676462899229),(191,55531041890309),(192,8322375767),(193,8560329705974398378119),(194,163),(195,9298113886232248754226),(198,4280108551390592573478),(201,558481541790335004),(203,56631627538511),(204,8191322751510859112615),(205,105561505751093),(206,86321730297989),(207,95118829191208),(208,95118829854760),(209,125905692565544),(210,90718635196456),(211,1153061707776221399),(212,125905155432488),(213,68723436593188),(214,125905692565556),(215,9445881522747994726607),(216,604184865318429929678664278057),(217,4280113054991763611693),(218,4685801179857093704432538341515304),(221,2231327531125035324546893402669072),(225,468430992672481327),(226,69827377856572),(227,47832715681845),(228,10846928735012546469894),(229,232759024621528827622867386372),(230,9445602261083559796881),(231,100617059360808),(232,96218475716648),(233,127005338427432),(234,100616522227752),(235,127005875298344),(236,127004801294376),(237,69826371108911),(239,314471832664633096645871386660),(241,61026586763311),(242,1035923583015108649),(243,70126183859667699789512744),(244,128108541313065),(245,9408979015304142626978),(246,51682885550135),(247,2576175539736343435908890120175681),(248,77078356084380281809150114),(249,56631425884201),(251,69825767071829),(252,128104313167912),(253,32039855012066195602448388),(254,547233879785268492816664821893),(255,9076847523593658114088),(256,631419243692949433795942473878),(257,68726255484964),(258,139652338778144),(259,792724804889280552),(260,1044931881714614312),(261,707147063502741559),(262,128108407095337),(263,1044931881580167208),(265,68725181661204),(266,5839167508),(267,2064508),(268,307041168638452088749129302044),(270,562996686692261908),(272,6752080345311889571927),(273,140200686051475),(274,15053020597388971343901),(275,1148518521837371444),(276,5839003703),(277,102266259734690),(279,562985691106353184),(281,106114751766568),(282,69827377840213),(283,97318390079528),(284,1031427681042202664),(287,42374132308876501307740483577518358576),(288,1067480666646577192),(289,1098976177224319028),(292,106114751782952),(293,126454307037212),(295,106114751537192),(297,2535588430354187627603980926287904),(298,4058752127206894788649),(300,52232976982048),(301,69827377504309),(302,4612154448317528793129),(303,33247747683392912806502438),(305,572025876515315765),(306,128108608659496),(307,824256050333138984),(308,128108474212392),(309,42540468506038255046487636723518120084),(310,128108608430120),(311,1135023666544484406),(313,77380661294731186580938902),(314,609136623778200762978118205480),(315,8389353504),(316,138552693456989),(318,876630),(319,14295679030),(321,1148524020133937302),(323,562985690569449504),(324,139648446742561),(327,8560320698773867495464),(331,8523669559),(332,8560329705973257527336),(333,869299194305044625),(334,524937054807478219397103157284),(335,135801967984724),(337,58337423097466038848340125),(338,2150168170664137100553121540866077),(339,1144053407936053374),(342,117110606323764),(344,58337644489916271792726056),(345,117110270623796),(346,968374536339898420),(347,12282388532),(348,12550823988),(349,8523219990610918957096),(352,12806709851713192972332132298229563472258928610047357170548868),(353,26673698468807498620548603103999554765189592449028),(355,9798992004),(356,50583239294995),(358,32988905898004),(362,91815529865271),(363,8523364136588206456872),(364,103365100077108),(365,1098981675118133300),(366,1098981675118002228),(367,1098976176620339252),(368,1044945625609961512),(369,17613609744134619581452547077712166916),(371,623991905946860888497117528197),(375,30239925542919),(376,563009333223923780),(377,118209782366374),(378,824250550828695592),(380,9408663730892552978472),(384,1107989974219931700),(385,9076829513045653504052),(386,8412237773999182356521),(388,33539064520726),(389,15436906601),(390,21103644618595827572617410329906200629),(391,1040435979809554582),(392,1139528367697166352),(393,468430991934496847),(394,140200686117036),(395,69825297047574),(396,109959686316085),(398,563009332753997877),(399,623991905946883397698356027432),(402,9408879915220948369448),(406,4686036002956542230557),(416,8560320671284064198696),(417,32040297760945562395926534),(418,851275997957562420),(419,77380587431177754084917405),(420,37936842579973),(421,6778708053),(422,1148557007093506231),(423,100615448461398),(424,869289845570257029),(425,869298643609600052),(426,968378385771323432),(427,12282159236),(428,77380661164109202516140133),(430,9408979022450968158381),(432,68725651431484),(433,139100905906228),(434,139100905775156),(436,17047396478),(437,8781695141205171814550),(439,58830784634918),(442,35737819275296),(446,959367334869762088),(447,103363018915880),(450,38387305910391853193617452),(454,69826102444097),(455,16913195132),(456,76775866302980553704636468),(459,1031424929914322984),(460,117106511896629),(461,5167644701),(462,720658413684662312),(463,35061247124809994245414953),(465,144296839413392406627771387906050494799878),(467,15436677225),(468,869298643609600157),(469,990895282651799685),(473,2535563670040953260794049395326994),(474,8523538487),(475,563013729055580180),(476,124807187431476),(478,9408681751339047633058),(479,38387232159450402621153321),(481,74357498019799896817729576),(482,125905154768936),(484,4990047223805036627592787354992680),(486,77682892772152841541058663),(487,454910295165706269),(488,9408807857626910089256),(489,5838921766),(490,100066027552801),(491,2150098843603716459575852614696964),(493,68726724976693),(494,4021840605965778468868),(495,10470162465),(496,71939609689777462985670839),(499,9335097462319832473640),(500,77078356151936475242881171),(501,1459221259950268420),(502,9298226492168872698028),(503,2515281262251981731506388558430236),(505,9799016488),(506,9408726791184349970564),(508,954875284611965060),(509,631419546256333135290557579426),(515,1468229558850871302),(516,9408884439714182586569),(517,9408807865323961368719),(523,37480722248663321169739820),(528,140200551833772),(529,1139528366354497600),(530,37782953658532082238308398),(531,5172618633494152180603390147264674),(536,9408884439712303341743),(538,134702926586022),(539,15053020595190753755202),(541,562979093835259945),(543,572014334193680422),(544,563000534983155748),(548,468418345805676589),(551,314468809981077105610804600861),(553,563017031416004685),(554,563017031415865413),(555,21103969149528886392166476535352999980),(563,6308864029),(568,69827377619015),(570,77378373722804218773110941),(572,1035942826683719814),(573,68725785714720),(576,38388006931717495716503634),(577,1040432129236451380),(593,69824827482144),(594,8560329651539981877303),(597,17046528094),(601,4612154448319676383285),(605,50583239688212),(606,3763487110841554223108),(607,2576175536713586101950408066261045),(608,8560329682331609587799),(611,382838957366747165),(616,68726725247036),(619,9408965508355027689662),(621,139654017433791),(624,77078356151939224357576866),(631,8523472958),(634,17046683732),(635,309516143055698322804120551453),(636,139103523487844),(637,1004420378876600466),(639,77380661434359820144066734),(641,3837170492802037260324),(648,8523849813),(650,1143983580826493013),(660,116558702551133),(663,139103053660317),(664,4362567735),(666,1139528367697477686),(671,963875880353570880),(674,6107619350),(675,33551491928950896100589612),(684,9445881489759759859872),(685,472931482681901084481270857764),(687,64683324298105433151152178),(693,139103656788055),(696,1139516821281816738),(704,15436906723),(706,6308765713),(707,116558702215201),(714,6174728271),(718,1062977070777794724),(721,21103644531929143198848045331077283846),(723,139103657705574),(724,753681),(725,463904850171043881),(726,17614380569782094230370428678681182212),(733,631424986975923679897051594800),(739,563017030409134125),(746,712721),(752,2150158270771006118244577152737324),(759,6308929565),(762,1139514621251829812),(763,824228557710147671),(765,32989040255012),(767,35738288988177),(769,468412297619251205),(770,5839167543),(773,4280113054993777008708),(774,69825901404205),(777,572013780746477605),(782,572025876515356727),(793,17614339910880350967769306588158156806),(797,131407076245678),(798,954863736451006548),(800,15053106172381310361666),(804,16980549684),(807,68726725320795),(808,7637744768020833730696),(810,16913301571),(811,122408351399432325159305282),(818,5172586445541567549735895783719047),(824,572025877857574965),(828,9335178527112722612397),(829,4612208486567402504212),(834,806240002354987060),(843,666601471106318388),(844,68726255165485),(847,262470492332633250670230126598),(848,16443416628),(850,16443547700),(851,1139511321575981108),(852,8560329707622524969126),(865,98531513050719486512644174),(866,7084108205846258155548),(869,68726725189652),(878,572014334193680454),(879,138552828133500),(882,2150098845719558045365482201071620),(890,1098981675453677620),(893,77378373745326065200660625),(901,100617327526020),(902,1787975236655292420),(912,51682885427219),(915,1787965337157812228),(916,633902377325937933076073472041),(917,1751958533525987372),(918,1823994134176776196),(919,1842008532686258180),(923,1144040764491153513),(926,571987392802971689),(927,9445881489759759777937),(928,51682885427238),(929,3350811),(930,1071984270166614182),(937,3350823),(938,262474118076930293647676858374),(940,1783483730447679532),(941,29140346839060),(942,1819512527466643500),(943,1842030525603495980),(944,572013783833649207),(945,9445881489758954471581),(946,314468808837270880602240155676),(947,869296994543485073),(948,9408978994412750389408),(950,11327819770381442570396462113670363487287195615238),(952,262474421489161487049996951556),(954,3219781),(959,20771662155538044358540889757403488302),(961,3252551),(964,14942340130748496445506),(965,15089999660526313381934),(966,14610298737421724516418),(967,77078245444448234050519202),(968,68726389776452),(969,959372835784204340),(970,5460799252952831926324),(971,8523579421),(974,109960961769604),(976,307042076661112988414421516332),(977,3837386691972967055367),(978,105016045478050),(979,1139528367697264668),(982,6715317473097932087350),(984,963850593599782998),(986,1035908187637710950),(989,571986635831251618216702820497),(990,118209782268051),(993,88521222897728),(994,1153060604707446836),(1002,1148557009173881015),(1003,8560329705973458854023),(1015,139099228053556),(1018,8523251546599468294231),(1019,14363041878),(1022,56631627399206),(1024,124807187562548),(1026,125906363392052),(1028,138546250604636),(1031,134698496589876),(1033,9335097462319832473652),(1041,707146515089522711),(1044,118207835955252),(1045,60480052568102),(1055,1107986125392363572),(1057,139100503121972),(1058,4280086028997496553522),(1060,1148518521434718260),(1065,783716505988866100),(1067,139098758209588),(1074,1491011),(1075,3984965149811403989012),(1086,864791743903596608),(1097,47833118335029),(1103,19275956037725488262696618095085256710),(1104,215421516141055859897210675204),(1105,14905446628856108064800),(1109,292763116058705949),(1111,563005482785480745),(1117,391843407506776071),(1130,797194311400996900),(1135,869299194304921649),(1149,126456051867702),(1150,9408884439714383716527),(1151,69827377741886),(1152,69827377741879),(1156,307041168638452088749129244700),(1157,69825297276990),(1159,8523849783),(1162,34088551882774),(1163,47832917008437),(1166,20771337617170997999964174930765987844),(1171,9408979022452780179644),(1174,12885590080),(1175,69827377872990),(1176,30240126828564),(1177,8523276310),(1180,6752310062980900307046),(1181,12214501430),(1185,262462633392378466706752110620),(1186,14905541226988472541216),(1187,636377653753832155586510954692),(1190,1130504121851306078),(1191,262470492037476332793191841836),(1194,1107986125593690175),(1195,869299743725289634),(1196,1148522370866495638),(1200,572016533283668015),(1201,68725181423645),(1202,391858251249393671),(1203,14965932064),(1207,9335178535351274184721),(1212,116010759012502),(1218,69825968529475),(1221,6715317451105015078933),(1224,86321663098964),(1226,69827377405981),(1227,68727664451613),(1235,8523358256),(1238,2150190453584585897409895756611588),(1241,522450545815232548),(1246,9335097462319832735908),(1247,34088551882790),(1248,8523481120),(1251,3837377660034230853670),(1252,454892702644117542),(1253,57179973722149),(1254,1107989974220161063),(1255,69827377856604),(1256,46734747541533),(1257,9076667379610442629270),(1258,1148555905367113890),(1259,562985691106377760),(1263,414377898519330836),(1264,125357748363373),(1275,1148557006153900192),(1276,563000536661000252),(1277,454899300049428518),(1278,382843355278901268),(1279,13422952529),(1282,69825297104947),(1283,869299193499615293),(1284,51682751021085),(1285,69824827531334),(1288,124807321936022),(1290,30240126844950),(1292,68727664844892),(1298,7674566190327676371077),(1299,87970863448087),(1301,35737819324454),(1303,68727664451629),(1304,9076870068535266394247),(1310,7121298999746992775313),(1315,262463237855265752723526688774),(1318,69827176489054),(1323,495453140528439334),(1333,69827377684535),(1334,7181180969),(1339,563007134804508708),(1341,720662262109503621),(1344,1040435979809603759),(1345,69827377725500),(1349,69827377684542),(1354,572008833883758630),(1355,126457259827241),(1356,16913170549),(1357,8389378077),(1359,1035944471051493460),(1365,6308864032),(1368,468396903785209861),(1370,1144019871287713966),(1379,468400752277233669),(1380,118210252169382),(1386,69827377684545),(1388,6494006103054195196039),(1389,109960826855465),(1391,68725785501725),(1394,9445881510650816422063),(1395,9297978754048064987190),(1396,9298194926832661831741),(1397,1135017067729657917),(1400,32989040254996),(1404,15302557813),(1406,4362584081),(1407,8523522077),(1410,139653278580841),(1411,125356540239926),(1412,15302459497),(1414,125358553505876),(1417,109963377123391),(1421,3689691126247949647876),(1425,6493974569610130817105),(1429,4612172464368527310884),(1430,6174646304),(1433,81073589989720068),(1434,752191854459879465),(1439,68726255534148),(1440,8523571262),(1441,1837526928123895874),(1443,6107168797),(1444,35738154770464),(1446,901253294632539205489865859109),(1451,6107602976),(1452,15053020596290735063072),(1453,382836208453361669),(1455,69825095966752),(1456,6174728257),(1460,5704884256),(1462,8523726903),(1465,8523265057398753345686),(1467,9408979023552426025150),(1469,8523595835),(1470,1040443),(1471,572024229798092855),(1474,138546250604604),(1475,69827377799228),(1476,604184865318429938479321612437),(1477,563007134804647972),(1478,77075773310486788989911072),(1479,5369356320),(1481,59380607868999),(1483,68727262240860),(1484,102266125434927),(1486,563013731270230075),(1489,59380607868976),(1490,8389304387),(1493,35062833733974056664997893),(1494,3099395315889445421062),(1500,563013731270271035),(1504,1040401),(1505,454893802491289620),(1507,468430992672677920),(1508,68725181546556),(1511,454892702778335252),(1512,4280113054993441464356),(1515,105563585773601),(1517,563000534513369133),(1522,68723839295520),(1523,262474421489161483201370275844),(1528,109963444936836),(1533,15053020596840490975298),(1536,15089819494550180372486),(1537,423386197420032007),(1539,15089914069593136472110),(1541,68727664771132),(1543,906210193905181372407999758382),(1544,563007134804607024),(1547,69825297080375),(1558,66498484090639526938181777),(1559,9261373532570748764310),(1560,3837386693622905561120),(1562,463906499438460975),(1566,123314492361827133067640877),(1568,495453137709432877),(1572,60480119242769),(1576,9408979023553499766974),(1579,1842030526073356337),(1580,8523669569),(1583,2150190453584401461496005454520324),(1587,62870636653085369849487496),(1588,6308986897),(1595,9408979014204631015586),(1598,5839126593),(1602,51682885648391),(1605,522476937315917860),(1606,68725584355360),(1607,69827377815614),(1608,563005483121025065),(1612,770065),(1614,8389320733),(1618,4362526737),(1620,454892702778236933),(1629,572025878461554743),(1632,4362526768),(1634,572025877991792695),(1636,144296673138186089538664762078392423350311),(1637,67),(1638,463901001746030614),(1640,116011228913830),(1643,138554371571901),(1647,35738289143837),(1654,633901773084911518938060529685),(1655,69825297096763),(1658,1148524020133838998),(1662,9335178535360133562461),(1663,727940178934492593807220351012),(1665,33539064520742),(1668,4612235521360984342605),(1675,77078356151936474907336882),(1677,139654017433777),(1679,1040435979809603750),(1682,1393962651979258630728558080276634832304717868),(1689,14831714336),(1690,69827377872983),(1691,7896161314639688401041),(1692,2150158272886700134584118252052486),(1704,14831771680),(1710,47832447107091),(1711,14905541226988472623148),(1713,17047404639),(1714,262460819745340580137078677510),(1722,572024230133956687),(1725,68725785665601),(1727,562985691710398505),(1731,9076870068535266394151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d42bb836719f9 0x186434e815b13fe 0x66423c80a2828f 0x344ac85630816) (w 0xb1c1d6812b06da 0x9340ea83210dd2 0x51c11b816d040e 0x4840ad821f0d8e)) (q (w 0xbe40d1871f0c32 0x21fc0198185021e 0x18640d183e90b42 0xbe438f85ed0d3a) (w 0xe9c1e68185021e 0x9d40d082f4801b 0x1bcc4ff8d328147 0x28c107823d046e))) (q (q (w 0x90435686c707d2 0x22d2051c18505f2 0x1c2427183ff0ffa 0x19bc17982fd036e) (w 0xf9c35680a30cda 0xf340c2810f05f2 0x56c006871f074e 0x21a402988b70242)) (q (w 0x67c37a400d89da 0x20fc11385f500a7 0x28e32486ad021e 0x41e08380d90029) (w 0x5442480e705e9 0x13b2073c6af020e 0x61400688690146 0x44c15a400d8e3e)))) (q (q (q (w 0xd8c02940a383aa 0x1d463340538c92 0xa145ab81308227 0xeb41d7832316d2) (w 0x86c27f836d1996 0x21432841218d5a 0x1f24009807502da 0x9ec3f28afd068e)) (q (w 0xeb41d781210662 0x13fc1b6887f02ca 0x43c17c821b043e 0x69c356818510d2) (w 0x13b4262827d001a 0x14640a083b08243 0x332c0b288bd0666 0x9f4090887f1162))) (q (q (w 0x30c1ce4121898a 0x50600288b28257 0x5d61d381479162 0x5d20ccc53f1101) (w 0x8f410741218242 0x20a4163806f06fe 0x1a9442985ed025e 0x28c073821f033e)) (q (w 0x61408780c7009e 0x340d388690d5a 0x14436400d8242 0x340a340c790d6) (w 0x315c21b400d874e 0x2d5c19181308243 0x22dc1d68c3516d2 0xaac17288651626))))) (q (q (q (q (w 0x4be45881651172 0x21fa0a3c2310891 0x17b2097c00d025e 0x5d61038035078a) (w 0x340c3308bc7129d 0xeb40ba81b705d6 0x2d5c1ba827b051a 0x594660837716d2)) (q (w 0xe9c45c82e510ca 0x22dc65287c700ea 0x86e0cf885282eb 0x3409781751161) (w 0x45c073400d90fe 0x23b2097c6a5072e 0x30c0b541758336 0xcc5e484bb0642))) (q (q (w 0x2112019c51907c6 0x8a4435416b89e6 0x5360a6856e8337 0x29c04380930025) (w 0x1e8c05540498092 0x33432e8659186a 0x5bc11985588127 0x2ae38c876306be)) (q (w 0xe5431d82711591 0x336434834d0faa 0x82210fc00d117a 0x70c3af4237836e) (w 0x2d6432f83290676 0x2bc4e8815f098e 0x87c66588b90fc6 0x614055800f074e)))) (q (q (q (w 0x87e45e88b7001a 0x43c16383f314f5 0x5bc1e88223048b 0x258c43487e3048f) (w 0x92411f4257801e 0x8fe1e3827b0466 0xb1c0a780811645 0x48c07b8109122a)) (q (w 0x1f1c127807500ae 0x1464105816f0b52 0x3c12b89630fc6 0x13da006c00d043e) (w 0x232c44a87e504f2 0x13b400688b080af 0x53e08f83ae801b 0x2e3a105c4e90019))) (q (q (w 0x4841d8421f891a 0x228c1bd83710262 0x332c5b4821f0f12 0xa54624413196ae) (w 0x4c60b2813084af 0x9e6002827591a6 0x175c2d3814311d1 0x82c13c85cf0616)) (q (w 0x221c2eb8198850b 0x1512142c20b050a 0x27c0bd82f901ee 0x5b40998c7d16c2) (w 0xa561348895118e 0x68c0d4863d05f1 0xcc41d8827b041e 0x61414a87e502d2)))))) (q (q (q (q (q (w 0x2dc006826900f6 0x1b1c4b787c9118a 0x1aa14ac8cb0d3a 0x224c435406b8c32) (w 0x359214ac8c3052a 0xdc441585450086 0x30c4322817b051a 0x31f45b083b1075a)) (q (w 0xbfa021c0b702ca 0xaa41628123053a 0x5b42a2816b01ee 0x2d8402187c902f6) (w 0x231c0998c7d0baa 0x2dc2bd807b112a 0x10e43586af0d1e 0x2254463854f0549))) (q (q (w 0x30c4146816b82d2 0x5a41988cdf0762 0xa5444980430fca 0x1782021c00d118a) (w 0x11ec5f283ad0626 0x31f4555822f13ae 0x2254463854f02ca 0x230446280430666)) (q (w 0x175c142820b1102 0xeb2021c285118a 0xf94305411f823e 0x41c27d878e82f7) (w 0x1b1c32480531a2e 0x94a142c2b70d5e 0xa1436f85190f16 0x1e343c186c30c42)))) (q (q (q (w 0x30c45ab821f086e 0x1542c088cf0af6 0x226446988d1102a 0x664021816516d2) (w 0xa16346820b000a 0x1f9c18480e31045 0x47c5ab817d0242 0x1444c88d31982)) (q (w 0x15ec0bd8bc7018e 0x25bc3e58055119e 0x664363868d0c92 0x47e0cc8165000a) (w 0x18240bdc0c30d95 0x233c08f86df0f2a 0xa14002807b00aa 0x144688043001a))) (q (q (w 0x24c10e411f8416 0x24e292815d0672 0x8e41e481cf0689 0x57615b8269078a) (w 0x79a10ec5190cf5 0x1ec429806703a2 0xa562eb85a6850b 0xf140c285cf0509)) (q (w 0x1abc0ae429d8616 0x5761858185053a 0x2464fc83e30121 0x57412585250672) (w 0xc2c1e282950dbe 0x47c2e78043001a 0x86c113415d8416 0x51210dc6af107e))))) (q (q (q (q (w 0xa1208fc11f02ba 0x57613483c5025e 0x2202113c01b03f5 0x3234113424b8452) (w 0x153c31e8b3f1556 0x594353821b1196 0x15ec05b824b10d6 0x34071815d1186)) (q (w 0x231c44088110086 0x47c46285d71182 0x204c342415d8416 0xce440082db1196) (w 0x9ec0e883b10642 0x4bc107806703ce 0x204413483c50d4a 0x5a4021800d00f6))) (q (q (w 0x47c440815d0fca 0x3be0b480ee825f 0x153c0738adf101d 0x6c0be886b0c7a) (w 0x3bc3c487490586 0x230c2bd80b70736 0x10c0b4812f15f2 0x230444a88c71102)) (q (w 0x1f9446285d70416 0x81a021c11f02ba 0x2302073c2f70f4a 0x9c401a411f8452) (w 0x31dc27f870f0492 0x4be0c287190d8e 0x5cc3f3807d0f95 0x31c01e816f00fb)))) (q (q (q (w 0x1bdc2eb801d0416 0x1814468415d8086 0x340ae887109d2 0x17ec18a8a0682bb) (w 0x86e10781890346 0x89e5c582cb0d95 0x2e62125c8fb018d 0x6dc07481a3077a)) (q (w 0x181c2d985b10b3a 0x126c22a809d0a8e 0xcf41f1865b0cbe 0x87425d82130656) (w 0x276346851905ca 0xd2074c24f1479 0x93c03c80e90562 0xc7c061809c8427))) (q (q (w 0x42c09782c70dbe 0x1abc0c2807b0446 0x234c0218ccb02ba 0x9a4105800511a2) (w 0x56c504409d801a 0x26c3d387690a86 0xb2c25b42718156 0x18245c584d10cb6)) (q (w 0xa1634685191432 0x233c14282710dbd 0x5740c28005013a 0xbe204ec0430416) (w 0xc7c10781170466 0x42c3da81178352 0xa540c2807b0446 0x2742e785d70616))))))) (q (q (q (q (q (q (w 0x82c0ae800d0086 0x93c03c820e813b 0x10c04e800e82bb 0x1e40b8821a813b) (w 0x10403cc269049e 0x86e04e800d0086 0x26cc1248189041d 0x3542138c3210ae2)) (q (w 0x9c41e5892702b6 0x1a7463b871900f6 0x82c460821b00ae 0x10c462818510d6) (w 0x27400682690d1e 0x82c2ea88c080af 0x340c282130f92 0x82e0218395013a))) (q (q (w 0x42c0978117058d 0x9a40c2807b0446 0x3402180570d5e 0x190428e814c80af) (w 0xf6c327875f03f6 0x2cfc30486990692 0x2ac46088cb032e 0x2254463818509d2)) (q (w 0x15c461857b0386 0x231400680430bae 0x1fc3934117813a 0x2d1c4a7878d0652) (w 0x6540af821f0736 0x45c3f28ca901fa 0x231c15581c30f46 0x230c2bd85d7112a)))) (q (q (q (w 0x1fe04e88c500ae 0x17543e4824f00d9 0x91c0b788c10852 0x42c163800d0416) (w 0x27403f886b0446 0x15143b8406d8086 0x3dc23384d3099e 0x1c6404d83590a86)) (q (w 0x232c3048030822f 0x231c27488c1022e 0xb1c00d806d0fca 0x1fc43582230216) (w 0x230c462800d0086 0x2cb2006c09d00ae 0x3400740578a3a 0x153c16a400d8086))) (q (q (w 0x4c2021c07b006a 0x1252036c87f1172 0x2a4328824d08b6 0x34c319407f810a) (w 0x3304298825102a6 0x276515816506ee 0x34e0a1801f04e9 0xf0a08bcb090281)) (q (w 0x60c0eb810f05ae 0x4c2097c2650afe 0x656262814184fa 0x34a0e1c4e900d9) (w 0x70c036800d04da 0x32406883dc81a7 0x85402d831d12ca 0x1a34467801f0932))))) (q (q (q (q (w 0x34c13c8b070bba 0x10841fd40d38386 0x1ec17080350476 0x34c105c1d704da) (w 0x34e0c2800d00da 0x220c105860510c5 0x1b40c281c301a6 0x1d14179406d801a)) (q (w 0x75c56440d383ae 0x1b40068869072a 0x8cc4ea84d68387 0x170c0e983a9078e) (w 0x84e0b786ab0b8a 0x2bc03b873f0f8d 0x1c6405581eb0fc6 0x14bc29d421b917a))) (q (q (w 0x7c427080f10ac2 0x6bc0c281eb0d3a 0x61410d40f18e32 0x8da0f8c06d001a) (w 0xc544df82330346 0x3a44ff41a386da 0x84c31a83a9047e 0x9942bf816f0d56)) (q (w 0x12ca10dc2650346 0x89e45a89e1044e 0x1f1a10dc5190436 0x18d41d480e90b52) (w 0x2c242bf81a30426 0x14640c3821b0b9e 0x340c281f10da2 0x13a40e182ab00da)))) (q (q (q (w 0x1a041ae8426830f 0xc94572843519a2 0x68e38c839503ae 0x1bdc055807d0079) (w 0x7c36f81a310da 0x61c036800d030a 0x93c63487c080fb 0x31a20e1c54f006a)) (q (w 0x27c18a41f18a9e 0xea40f887c101d2 0x1ec0b781c303a6 0x262c032821c813f) (w 0x21a428c85cf013e 0x614041886d018e 0x61c036868d001a 0x2d2032c07d0da2))) (q (q (w 0x1814155803d02de 0x61c03e80650da2 0xb1a01ec06d0dee 0xae40cf81f90cca) (w 0x215c3f7837f0772 0x1961b280e300d2 0xb1c11586351461 0xdfc1dc82b9033e)) (q (w 0x38c03488570fde 0x4a2034c6ab06ca 0x335c16c406d856e 0x166c2cf8b8908be) (w 0x15fc13283c50d4a 0x34036886880fb 0xf8c178406d807a 0x1a942cd859f0c0e)))))) (q (q (q (q (q (w 0x1b204fc57f078a 0x2d5c0be406d89d2 0x2342bb8b6908da 0x219405787e302d2) (w 0x61403280b59172 0xf403682e5042e 0xb6a032c00d09d2 0x19443f41298572)) (q (w 0x13a405a406589d2 0x3401e806905ca 0x194274887f030a 0x5f2032c06d042e) (w 0x219428d808d04b2 0x27a036cb6905ca 0x1a5c45a408d84ca 0x2bac268409f81c6))) (q (q (w 0x1b4404f88b50c12 0x3404684e90a32 0x21fa04fc519007a 0x19404f80b589d2) (w 0x14c2108d1e80cb 0x22ca029c2b703ae 0x2d5c036409f803e 0x234c03487e702d2)) (q (w 0x9b44418053023a 0x61400f86df013e 0x14e032803d001a 0x1a628c808d022d) (w 0x27e0468b07018d 0x36e450854501b5 0x36c0b480ef00d9 0x233c02d8215004a)))) (q (q (q (w 0x5ec34b40258d1a 0x202401285190c12 0x1464368868d011a 0x6640468176804b) (w 0x82c432809f004a 0x614029851900d2 0x3c032803d001a 0x13a44584025807a)) (q (w 0x22c2029c025007b 0x9400681850416 0x2204460819b00b7 0x2dda032c02500a6) (w 0xc54248816712ce 0x10c12782330f92 0x14c46088b104da 0x68c055886b0fca))) (q (q (w 0x9400686ab030a 0x2b24041404380ca 0x2eb2034c39503ae 0x29dc6ae8a15020a) (w 0x18244988b2b17a2 0xd44618189036e 0x1f24127807902ba 0x3143f2868f0baa)) (q (w 0x9b40c2806910d6 0x94458807b001a 0x28544c88a2680f3 0xb0204fc1b703b2) (w 0x8ac1d482c71322 0x6a4206841f0836 0x19c2e482330492 0x2c342bf809f006a))))) (q (q (q (q (w 0x22c4136807b00f2 0x230406287e502de 0x232c034886b00a6 0x3435581850086) (w 0x220201ac065004a 0x14c08f4043801e 0x10c012805b10d6 0x502012c035004a)) (q (w 0x17f409840358032 0x1b7c28c83331816 0x4c201ac035032a 0x1c42021c02514da) (w 0xdb407b83ff185e 0x1ab42d58ccd0e52 0xd4066887e80a7 0x404441405b89d2))) (q (q (w 0xd400c80b500cb 0x2d5c34f4079804a 0x954022814b043e 0x31440098621089a) (w 0x14c1b7836d0ac6 0x1ab40df85ab199a 0x1c640d385e31996 0x22da009c01900ca)) (q (w 0x1e4009804589d2 0xd400c806500b6 0x2d44414013804a 0x6601280b9006a) (w 0x28440ce866f0361 0x5c4019810f0506 0x258c2d487e30f8e 0x22f411383950a32)))) (q (q (q (w 0x178c00981e910d2 0xce2748019004a 0x1d9c01ac321006d 0x34dc15482bd0abe) (w 0x14e0b781850506 0x32401b89ad11a9 0x11044ef8321067a 0xfc401d81890356)) (q (w 0x5bc029834f0036 0x332c2d480ed0f96 0x233c4b187e70a32 0x9405c85e30072) (w 0x4c019824b0dbe 0x6401280b904fa 0x4c02288d08027 0x24c2009c0250172))) (q (q (w 0x2fec4a78c010316 0x87c5b48b570ae6 0xe041c3814b02aa 0x6fc2d58ccd06de) (w 0x6615582ef1996 0xce0098025008a 0x234201cc0c90591 0x2e400980330032)) (q (w 0x26c43f4013804a 0x662748195021a 0x32c3d48ba3181d 0xcbc14885e3180e) (w 0x5b461640338646 0x1f0c4fb80b4808b 0x5cc4fb405b8a86 0x16c3ef87b700f3)))))))) (q (q (q (q (q (q (q (w 0x6542a18c990bde 0x80200cc10d0032 0x4c4446805b872a 0x784163409b821e) (w 0x1fc41118cf5033a 0x32642f7888d0fa2 0x6404d85430262 0x43c262827d0026)) (q (w 0xdb41394019821a 0x1b441d08d7f0e3e 0x21fc087805a8137 0x16e08784e90136) (w 0x1444ff83510f39 0x33d45b984e903c2 0x14642b780b50446 0x150c2b18195021e))) (q (q (w 0x614086801900b6 0x33b200cc0250026 0x22d40d78bc30a5e 0x7ac078871902de) (w 0x940c2887f0fc6 0x10c00c801309d2 0x2da40c78b1a8087 0xf3c49884bb0072)) (q (w 0xbbc067851b02be 0x10c1c740518556 0x10e00c802500a2 0x123424786411239) (w 0x332c177814d0e5e 0x1a345cb8b5b0556 0x10c028c5190072 0x97a00cc0250032)))) (q (q (q (w 0x6e40f18281070e 0xb8c1cf40438556 0x28ac1bb81b9122a 0x19202dc2ab05de) (w 0x2e400c88d30262 0x1794459409b804a 0x27e64888cf0286 0x275413d848b0b75)) (q (w 0x2040038037144a 0x1f5c1a783a9012e 0x179402988fd0812 0xe542d488b30f96) (w 0x5bc28c86ab030a 0x233c2bf89630fce 0x178c04f8883050a 0x21b2029c0250172))) (q (q (w 0x26c36f805300a2 0x9405c80190026 0xa440b2814e8027 0x2e3200cc025042e) (w 0x14615b8165021e 0x62029c2911981 0x4c012829100a2 0x14600780b48033)) (q (w 0x45200cc0130032 0xebc1b6830706f6 0x2d5c1bd84248103 0x11b438886b70dae) (w 0x15cc2bb836d0a86 0x2e9414886ad075e 0x59428c868d1772 0x1b4401283a10e3e))))) (q (q (q (q (w 0x4c02840198032 0x6344a740198032 0x6dc10f8b5706f6 0x226418182fb119e) (w 0x2da415b86af11a6 0xdb40b28b49060e 0x5944688291075e 0x9405c868d10da)) (q (w 0x2e437b813e812f 0xb7432486de8137 0xc8446784830f2a 0x59404b83b10016) (w 0x21b415b809b0522 0x2e400c85e30026 0x4fc0128053004a 0x2e400c80130dee))) (q (q (w 0x6601e8013804a 0x105c5a6802103e9 0xdec22c87730f3e 0xcbc34780810e56) (w 0x178c14883a50646 0xaac28180fc8043 0x1cb409d864a807b 0x321426680fb0042)) (q (w 0x127c2a2875d0066 0xfbc197832306f6 0x123c5a483af1156 0x2d8463e8165091a) (w 0x1b1c03c88810522 0x225446386f71196 0x153c43586af0bc6 0x230401285d50f92)))) (q (q (q (w 0x275a010c0130032 0x2f9a019c29102ca 0x6c32d84a108a6 0x18f42a284cf09a6) (w 0xea03cc8c701ee 0x17941f886a9166a 0x18245c9877e8077 0x9ec151408184ba)) (q (w 0x230c2f2803b0862 0x2a6c22987e50102 0x1c462865b07fe 0x1e42a284cf09a6) (w 0x231c0c280f70c7a 0x17543e4854f112a 0x1d9c01a82d0800f 0x34dc15482bd0186))) (q (q (w 0x5cc27680070506 0x1f2401080331102 0x1a3c2f181850baa 0x21ac00c88c1004a) (w 0x14c01240078026 0x1044604021800e 0x1f9201ac0190026 0x24c407e80c304d6)) (q (w 0x1c8446280030d56 0x10c0e38ccd06da 0x61408189170a9e 0xaac45d8895118e) (w 0x4c4608025000e 0xd40b987190032 0x4c46580211102 0xd619f808a8043)))))) (q (q (q (q (q (w 0x101c0a686d51725 0xc3c18b430bf6 0x7b439087590ebe 0x10c0e38545199a) (w 0x22ec2f181030a9e 0x8401dc2ab0876 0x225400c88c1000e 0x1e0098025118e)) (q (w 0x1f9419a837b02d5 0x5944218b49075e 0x3c44082911182 0x940098019000e) (w 0x84660886a8043 0x3c44082911196 0x860128013000e 0xc9c1bd82770259))) (q (q (w 0x2d241d78057066e 0xa4444a88c702ca 0x4c003800f1102 0xfaa003c021004a) (w 0xabc25c8bcf0a2e 0x4064849d0072 0x3c43140018d1a 0x8608783008027)) (q (w 0x2212012c2ab0875 0xcac5ce4041801e 0x15e27380068087 0x83a03cc33901c1) (w 0x1ce03982690352 0x2d0a03cc16900f1 0x8bc1d6837b0ebe 0x20613b833317ca)))) (q (q (q (w 0x49a045c16517ad 0x23c0ac81570162 0x12142e6408f86da 0xbcc4bc868109c6) (w 0x103c358810f03ae 0x42406b80c0812f 0x214163822b0952 0x29c05483ab012a)) (q (w 0x126127835f0092 0x25602b89c1117d 0x26e02b8555117d 0x93c074808f014d) (w 0x2df4098887f06be 0x26c2b98519117a 0x2d0c03a816d0e86 0x22e424a809513fe))) (q (q (w 0x4cc02b88bf16be 0x2514024887e811f 0x15cc2848519117a 0x27fc03a816d0136) (w 0x11a43c480950916 0x2da445c808f0886 0x61402b88bf16be 0x1f8c05787968093)) (q (w 0x22c445f8049011f 0x21fa024c0571996 0x1e24054824f128a 0x123403a808702da) (w 0x26c2ba848b13fe 0x224445c88bf16be 0x12422680571162 0x12400888b08093))))) (q (q (q (q (w 0x43c091401180ae 0x24c44848af08093 0x256463838c810f 0xd5417e82bf0489) (w 0xe2c277409f8d6a 0xe240f18704814f 0x2d040a98d388157 0x2c6288838b010e)) (q (w 0x1f1c186806b1169 0x22f42aa8b7d02c6 0x255c5a0804d06b6 0x56c087809f06da) (w 0x15c45f88b91996 0x614008816510fe 0x2ac05380b0809b 0x4cc2b48517182e))) (q (q (w 0x1ae02b88bf1172 0x4cc247848d0161 0x15bc02b88bf1172 0x1ac04d8c170156) (w 0x22fc0b2804d10d2 0x13600880571996 0x1f245e8818900fd 0x58c46183ef03fe)) (q (w 0x8cc33c84ef01a6 0x22044ab835f153e 0x1c14465862102ca 0x14242b488ff129a) (w 0x2254463813302b6 0xdb45a0810f0d6a 0x122c089406b830a 0x15540b1856f0f92)))) (q (q (q (w 0x59444089570466 0x56c087809f00d6 0x3dc095406b830a 0x58c18b80870f92) (w 0x305c463815b1202 0x21ac0b285550156 0x2334099801100d6 0x1363478057009a)) (q (w 0x1554035c0570511 0xc3203fc011009a 0x2b243f48b7d06da 0x2cc3f581d7025e) (w 0x332c285851b021e 0xafc4aa409b8d6a 0xbc25b80f51216 0x1d402480a90186))) (q (q (w 0x22c12786b5021e 0x15bc245815b07be 0x131413e809b0d1e 0x134035807f07aa) (w 0x113c3f1402f8022 0x219402b807f0956 0x134017806b05ca 0x4402685870022)) (q (w 0xbe13e838c8023 0x2c22024cccb098a 0x21a435a83a7025e 0x15c45f404d8022) (w 0x18846c38a9480d7 0x15fc2aa8b6d0716 0x173c1d38b090d62 0x46026801100d6))))))) (q (q (q (q (q (q (w 0x252017c865005d 0x2b640f2404d912a 0xbfc1c983bb010a 0x1d63408a1113a6) (w 0x9f403fcccb0719 0x126024806a812b 0x1140c480c313f9 0xf8c1fc8537137a)) (q (w 0x67403a869d0362 0xd7c087816d039a 0x1932022c1850d6a 0x11403acadb13fe) (w 0x21fc43488b70c46 0x1ac00881e90092 0x1160358511117a 0x26b2024c0890431))) (q (q (w 0x2f3c16780c90112 0x18340bf8a5718be 0x22dc45a86230322 0x332c3478045117e) (w 0x15c262827d0022 0x197c0e085b2808b 0x22dc4e883a30c46 0x332c2c187e3015e)) (q (w 0x131413e8045117e 0x22d2044c0570022 0x11404487e3079e 0x62c67f40458022) (w 0x86416740898516 0x281438281890c56 0xa84042836d049a 0x2dcc3dd822d0c32)))) (q (q (q (w 0x1f0c43f87c706be 0x15540988b7d1782 0x61436881330d1e 0x17fc37e8256810b) (w 0x43c042409b8b0a 0x9f402b886900b2 0x1660358045098a 0x2ccc39a87750001)) (q (w 0x26c0fa803f00be 0x5fc0c8829113f6 0x18840db836a8003 0x2641498075138e) (w 0xdb42aa81de807f 0x5bc01f87c70f76 0x21fc1af8191021e 0x22d411388bd0002))) (q (q (w 0x1ac02c820d10d2 0x1140088ccb0d1e 0xfe04788be8003 0x16a000c0570002) (w 0x2c2022cb5b0d1e 0x1665b68b7d0c52 0x22fc39e8517008a 0x332c09988b900ae)) (q (w 0xe7c0a986e4808b 0x16e39e868f06f2 0x4cc0a6848f00b1 0x11401c805b0e7a) (w 0x2d6c45c8057117e 0xfc00880011996 0x1464446400180ae 0x346c1a0403f9102))))) (q (q (q (q (w 0x1ef42e2840f058e 0x15fc0eb82990306 0x255a022c2650d6a 0x1660c284750466) (w 0x17e195833d0eb1 0xd4a03ac1850455 0x6141d44085830a 0x2660c28474811f)) (q (w 0x17d204dc1850ae1 0x61437d409f830a 0x2a60c28766814f 0x2dca055c18510a5) (w 0x6140e640af830a 0x2ce0c287a48163 0x282060c185084d 0x61404140a1830a))) (q (q (w 0x32e0c280e68107 0xbe2066c1850369 0x61403440d3830a 0x36e0b2813480d3) (w 0x1534286851d08ad 0x1cc38540e18d72 0x5e41c982491502 0x75c136857f0fae)) (q (w 0x9c0fd40738d66 0x1c6c02c83ca804f 0xb3c52382d280b3 0x1e84140896081cf) (w 0x3b61188c4081d3 0x3be31485510dfd 0x253a078c5a711d1 0x184c16640e981d2)))) (q (q (q (w 0x227a076c0ed0eb6 0x3b2024c68f0092 0x15c43c40ed8c46 0x15c46840f590da) (w 0x1a3c18240fb91d6 0x4062fc8d3481fb 0x41644780571105 0x2232084c11d10ed)) (q (w 0x54c06a410d8846 0xaac1c181ab05da 0x4562aa81da8227 0x45e4718057119d) (w 0x9f2000c0011161 0x7c458411d8302 0x604469411f9166 0x4ae00382a6824f))) (q (q (w 0x12631180ed0091 0x1f9a035c06b1165 0x2332076c7f300ae 0xc4c2ba412d800e) (w 0xe14526412f8a96 0x323c6848a2f130a 0x1ae434786230bae 0x62430380a48263)) (q (w 0x10c0d583db0a12 0x197451740438d1e 0x126424040a58876 0x1d046648916826b) (w 0x349209dc2ab0a9e 0xb1a09fc5af0cb6 0xf8410384130342 0x1a0426d83f30466)))))) (q (q (q (q (q (w 0xbcc56487bd015e 0x75c08784e9012e 0x29ac078409780ae 0x1aa057c871098a) (w 0x2020a0c4eb012a 0x31f445e81651996 0xe840a0802902ea 0x354168408189d6)) (q (w 0x1aa06ac68f059e 0xa445e414189d6 0x300c0e5414b8282 0xaac16882cf0046) (w 0x3142a780238d1e 0xcac19e813a829b 0x16942578141029a 0x4ee27588b90296))) (q (q (w 0x21a20a5c08110fd 0x21e20a6c4c50106 0x4ec0b7814d00b2 0x1fca02cc14b0052) (w 0x2620a7c7dd0106 0x9240a688790e36 0x4ec0b78059011e 0x81202cc14b0052)) (q (w 0x148443480830512 0x4ec0a58059029e 0x223202cc4eb098a 0x16447a88770106) (w 0x4ec04084c50052 0x2364022809680b3 0x16407a810500d2 0x13ac18c80810276)))) (q (q (q (w 0x1662738882808b 0x13ac27380451165 0x1a6662887e808b 0x220a040c007117e) (w 0x20446c808384b6 0xa9a040c045000e 0x20436f8127071a 0x1140038ccb10fe)) (q (w 0x140a18b048103 0x1c466888f11b2 0x259406884bc811f 0x126450582150072) (w 0x3bc440803f1106 0x1b4404786b904c6 0x49c04e80168073 0x20413680390dbe))) (q (q (w 0x4201cc0450b4a 0x11401c801189d2 0x233430288d88073 0x243c01fc045000e) (w 0x23e02284ec8103 0x19a04bc3b5007d 0xb4c163818903b2 0x48c03880c301ae)) (q (w 0x1ec13682ab0d1e 0x5741884071811e 0x146c16980770312 0x9b4155868f019e) (w 0x20436f808f0072 0x1de02280971182 0x5bc03880f71265 0x20436f80770f4e))))) (q (q (q (q (w 0x4401c8045007e 0x19c44354039808a 0x11401c82bb10c6 0xe3400b403f8a9a) (w 0x14545b04071823a 0x1c466888f11b2 0xfc36f4077808a 0x1b7c0418077008a)) (q (w 0x1c201fc077008a 0x332c03b803f0da2 0x1cc066403f808a 0x21e445f807b00e3) (w 0xfc01c8045000e 0x1c203bc31900e7 0x1c603d8045000e 0x21ac43982350dbd))) (q (q (w 0x11403b80710a6a 0x1ce039803f0072 0x1cc436807109d9 0x4401c8045007e) (w 0xfe45b8039808a 0x4fa022c54f03d9 0x133c3a08545070e 0x153c0818917008a)) (q (w 0x22e4665868f038e 0xfc01c83a7016e 0x26cc2b389ca808b 0x1145ed833d0046) (w 0xe434780c5074e 0xa445e82ab095e 0x482011c4eb00d6 0x2aac23d89d7025e)))) (q (q (q (w 0x332c2a7816517ca 0xfc01481750bae 0x13ac01488bd10fe 0x8e0118868807f) (w 0x1f8a004c1fd0011 0x1f1c12780091536 0xb1c1f9854f0baa 0x8c45f810b0446)) (q (w 0x13ac01488bd007e 0x17da011c4eb00d6 0xe64011403f8a9a 0x116469807e8047) (w 0x8e27580231165 0x34466811b10f1 0x2ba038c0390046 0x31a039c0710072))) (q (q (w 0x1cc1da886b026a 0x1ce03880230a9a 0x1c403983b50211 0x233400e88ea80e3) (w 0x1ce01c8023001a 0xe447282351189 0x1c203bc0730046 0x1de03b8073007e)) (q (w 0x1cc03b803f01e1 0x236201fc03900e2 0x11446c40718a22 0xe4011800d007e) (w 0x3414b88d880e7 0x8c01f803911a2 0x7243a98b4280ef 0x4540dd86bf008e))))))))) (q (q (q (q (q (q (q (w 0x326452686dd087e 0x332c6b18b7d0c46 0x2344469800d11b2 0x8c01f80730072) (w 0xfc46885d700ee 0x44273800d8072 0xca4092400d801a 0xf407c85a30d82)) (q (w 0xaac1c582ef05da 0x26b2008c00d1996 0x3440648c01187a 0x4c466585ef0092) (w 0x11c3118115001a 0x293435f843f0dba 0x1db406a40238aaa 0x2df4043891501f2))) (q (q (w 0x441c582ef121e 0xe6006873d0556 0x178c27484e70001 0xe3401c4001801a) (w 0x14c00640399996 0xf4000810c807b 0xfe0008109095e 0x409384af0071)) (q (w 0x24c4073876c8073 0x11e39080030bf6 0x245c0e3854f070e 0x49c0068ccb0d1e) (w 0x2362024c2ab0002 0xe402488d700ca 0x12bc006800105de 0x11a01cc3a10556)))) (q (q (q (w 0x1a3c45d854d182e 0xaac00081271996 0xfa023c00d0e7a 0xe600081090072) (w 0x1fda01dcccb0075 0x44c1db403f8002 0x11c425f40498d1e 0x2ac4174854509a6)) (q (w 0x1c843ac83b30e4e 0x2a2c2a681010092 0x94665873d132a 0x9600682ab1176) (w 0xd201dc03b0019 0xec01f40359996 0xe613f803902a2 0xf5c5a181470bf5))) (q (q (w 0x21c0568c010b46 0x2df44df89151682 0xbbc01e838b0022 0x2d6c46982ab1996) (w 0x1c46c873d1182 0x340008039018e 0x1c46088d90a22 0x24c2008c0010072)) (q (w 0xc148805b158e 0x9460b8721008e 0x2334463873d0a9a 0x3466580110172) (w 0x401c80c7000e 0x401f88c08007 0x12bc022812a8023 0x9600088d70022))))) (q (q (q (q (w 0x12bc01ccbc10255 0xee00088d70022 0xd3c3d880d71a6d 0x251c1d5403d8002) (w 0x1f5c01e804787e2 0xf62bf869d0bca 0x3c4011cb7d0045 0xc4405884ed007a)) (q (w 0xc09588d30076 0x9400b835f02de 0x235c00884af0f4e 0x401c403b8002) (w 0x271c15e89cc8073 0x1acc1e3827b0152 0x8c0ef85a706da 0x1a3c0958ccb0aaa))) (q (q (w 0xc2578001002e 0xe4188800d0322 0x5bc1af803b09f2 0x234c3d38025002e) (w 0x400884af11ae 0x12bc46b812b15fe 0x2302008c0010022 0x4401f800700e2)) (q (w 0xa405d40118002 0x32012c0110047 0x302019c0250066 0xa6c15080f7026e) (w 0xe5400880370f76 0x17543e340378006 0x6c201dc4eb0022 0x674508806107ea)))) (q (q (q (w 0xf60b6800d0246 0x128402181890b59 0x6c1fb82e70806 0x2fc408c84d3099e) (w 0x16940f4803d01ee 0x22e435180e50006 0xa427588bd001a 0x464004401b8022)) (q (w 0xd6c1e0830f17e2 0x6c45b857f006e 0xe540b686a309d6 0x4401480b10e36) (w 0x22f4052854f0006 0x44014800d10fe 0x26019803b09d6 0x2eac02f851d0e19))) (q (q (w 0x97453b820310ce 0x22d44f08191115e 0xa400280bb09d6 0x34347801101fa) (w 0x4f2004c1390012 0x196435d81f30a9e 0x2e142ca83610c1e 0x14840188997006a)) (q (w 0x343478025067e 0x2600880090052 0x231c003807f1199 0x6e00880050012) (w 0x264469b80470c79 0x29c2bf87d70d3a 0x13040ee809b02e6 0x153411085a70bca)))))) (q (q (q (q (q (w 0x144658007119a 0x6c0cc80030022 0x222012c0010012 0x89407487530422) (w 0x147c287815f0946 0xc4401287a70f2e 0xb9466585d516f6 0x153411088cb118e)) (q (w 0x140068007119a 0xc00080090022 0xc6446640258b06 0x440028009000e) (w 0x272404d88de8063 0x169c3fa81b703ba 0x1c466854d0442 0xc440b98003001a))) (q (q (w 0xc401288c30072 0x66400880051196 0x156c00080090036 0xc401288c30322) (w 0x343478ccb0a9a 0x440028007119a 0x2f043e440258012 0x265438d87e50162)) (q (w 0x440028007119a 0x4004801b0332 0x178c01286d10006 0x43c1c84001801a) (w 0x85c01480548007 0x152004c00109ce 0x46273800d8002 0x3a00dc8010b35)))) (q (q (q (w 0x8a443f40258002 0x139c007805509d6 0x2e4c1a140318002 0xf4c2a284d3037a) (w 0xce2f181030a9e 0x41e282b304fd 0x1ad40758002806b 0xc413f40038002)) (q (w 0x357c32b8252806f 0x4bc0a483ad06d2 0x59406e8321050e 0x22e445b8a97035a) (w 0x24b44028bf1055a 0x12bc00784eb0566 0x2434482b70016 0xdc01a8ccb0002))) (q (q (w 0x12a004c0110062 0x75410480670166 0x22c457580908023 0x1bc0f340318012) (w 0x4a403a4035858e 0x19c3e281d1013e 0xde0008063041e 0xdfc03381d3013d)) (q (w 0xdc163803500de 0x1b201bc00100ba 0xde45a087e302d2 0x24458827d10d2) (w 0x85c3f784e900d6 0xe6000800d078a 0x3d407d80930fe5 0x2ac29480308077))))) (q (q (q (q (w 0xd4031806703a2 0x1f41e286a500ba 0xc600080090da2 0x1b44541861d04dd) (w 0x38c16c832100d6 0x2ba201ac0010012 0x1ae45418ae716fe 0xec466403d8da2)) (q (w 0x22e401a8529007a 0xc42e788650012 0x2401c86d100fa 0x400684e9078a) (w 0x6600680090032 0xc6439838d01e9 0x219401880530031 0x400781048033))) (q (q (w 0x400788828063 0x400c8051006b 0x153466287ac8033 0xefc252856a8073) (w 0x9a4458403b86f2 0x1a9436f801f006e 0x41e284c50012 0x2ac0e98066806f)) (q (w 0xe4134807b11f6 0xdc6628869018e 0x41e284c50012 0x7404688ea806f) (w 0x4ac4668515042e 0x2400384c5006e 0x179408f40378002 0x1d842f1856b0076)))) (q (q (q (w 0x13140048cc50dbe 0x2e443540398a9a 0xe405c88cc8077 0x6438e80370076) (w 0xde00480070742 0x1a9411e82410035 0xfb400083c5041e 0xf1403d828f0b36)) (q (w 0x1a40a280b90afe 0x664447801f0b9e 0x1a940078881002e 0x40048007098a) (w 0x401b80130032 0x5e00082de801f 0x36200cc00105b1 0x406f401b8002))) (q (q (w 0xe600080f2806f 0x1a9201dc0010d41 0x415b403d8002 0x10e0008084807f) (w 0x27a023c0010485 0x441440498002 0x14600088048097 0x64a029c0010d89)) (q (w 0x44a140558002 0x17e000876480b7 0x3aa00ac0010029 0x400540618002) (w 0x19600082b28017 0x1e52033c0010f25 0x407140698002 0x1c600080a080db))))))) (q (q (q (q (q (q (w 0x2f2039c0010789 0x40d240778002 0x1f6000819e80f7 0x172027c001009d) (w 0x411c405d8002 0x206000839680ff 0xdfa041c0010559 0x401640858002)) (q (w 0x21e0008106805b 0xdf2044c0010145 0x4020408d8002 0x4e00080128083) (w 0x2202000c0010041 0x2362010c009004a 0x174163408f800e 0x3c039803d00a2))) (q (q (w 0x246007808900bb 0x142e7801100b9 0x34007807f00e6 0x99c10340118122) (w 0x14402e863d00c6 0x3c0e780730012 0x126007807f0092 0x4b42eb8a9903dd)) (q (w 0x2444608895118e 0x232c007800b118a 0x12600880090092 0x73c103802b00e1) (w 0x2444080430492 0x3c040807f00e6 0x2008c0110092 0x1ad40b283af06da)))) (q (q (q (w 0xae0088291001e 0x7c463838d0259 0xac0068ccb0012 0xac56a800c8087) (w 0x2c05f88ea8093 0x240968011001e 0x240218049000e 0x1b7a015c02b001a)) (q (w 0xac01040438256 0x1540458a088043 0x542aa851100da 0xf4012805110fa) (w 0x84015800f05ca 0x36006800f0d6a 0x9444385db0331 0x3c0058009098a))) (q (q (w 0xc2004c02b0022 0x2400680090056 0x2e1c688808013 0xec01c807b002d) (w 0xdc0888014801b 0xfc044800d058e 0x1d52007c6b50076 0x2a540b0828d01fe)) (q (w 0x269c18b8b7d18b2 0x461bc855501b6 0x5e27388c710d6 0x5c43688d30021) (w 0x4402c88808023 0x4437b80028023 0xc44a800a8007 0x22641c6400384fa))))) (q (q (q (q (w 0xe13e80031106 0x1d2005c02f0169 0x12c00c831b00fa 0x4604282c70036) (w 0x5e099851100a5 0xb9400b8aff0fbd 0xe0058003012a 0x9400180451105)) (q (w 0x221465d88e08007 0x21c163400b8012 0x21bc03b86b3011a 0x5e004803b11b6) (w 0x153446d82bb10dd 0x8c00140198012 0x6c02688808037 0x243c00dc003003e))) (q (q (w 0x5c2fb886e8043 0x24b200bc0090a9a 0x33bc229894f0b8e 0x9842fc8b870c9e) (w 0x17746ba88ff125e 0x332c25786b90a9a 0x5c011c6090d22 0x5e010801b0006)) (q (w 0xa2c0d9860303f5 0xcb402f850d0a3a 0x7144e788891aea 0x1ae42a68cc511fe) (w 0x182434882e510ca 0x6c0018cc5110a 0x2400b85e3095e 0x2214016886e8043)))) (q (q (q (w 0xec25780230012 0x6c00180170042 0x866628880802f 0x153401081f70015) (w 0x7400c400b8da2 0x2a7a00cc0091186 0x14063892f0576 0x642a684c50bba)) (q (w 0x35ec461400b8016 0x66004854d110a 0xa1c1b980e11431 0x23fc00588c702ca) (w 0x17746ba80050332 0x5c00c86090caa 0x131400d86d10d72 0x9400480030a9a))) (q (q (w 0x13c55a80108007 0x9404486b50002 0x2e01287de8003 0x32a008c0251111) (w 0x8a408b401780f6 0x2443780030012 0xa400181408033 0x13a4035401b842e)) (q (w 0x6c096801f0086 0x1b4034401b8006 0x13ac096807901da 0x174c00d869110ca) (w 0xc03580030032 0x4b200ec2290037 0x174c00d800504fe 0x66001801d0032)))))) (q (q (q (q (w 0x11c46c834f01a5 0xec0078061001a 0x23a007c003007e 0xe8400780070002) (w 0xa7c00a40018006 0xec006806106ae 0x36001803f095e 0x4b400387370009)) (q (w 0x16941d08001001a 0x600180090032 0xc46c84e9117d 0x3e00184f4800b) (w 0x24001834b11c5 0x1a002c005001e 0x15c459800f89d6 0x3c0024015800a))) (q (q (w 0x21a41148014801f 0x34003400f801e 0x212006c00311d6 0x347c1ab806f002e) (w 0xfc00681d71272 0x3c1d080010006 0x65c0138c8a8003 0x223a006c6090f22)) (q (w 0xc000800f804a 0x94000892c802b 0x425780068003 0xc0074001802a) (w 0xa4466080f4801f 0x24ec11480030002 0x5e2f18000802b 0xa441d883210105)))) (q (q (q (w 0x4b400a800102ca 0x3401940158006 0x1824345864f0022 0x15c01a8029042e) (w 0x4c020812d001e 0xc0048001002a 0xa0435e805a801b 0x304450c84d10516)) (q (w 0x44006848f0a3a 0x4b401482170c12 0x15c01a8041002e 0x240008015001e) (w 0xa410b8c9d0006 0x4b40078057006a 0x24b2000c003002a 0x2e00a800b00ce))) (q (q (w 0x1484595818900c9 0x85c30480010016 0x10400b812d0052 0x540078057006a) (w 0x625780030012 0x80070009 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h15 h28 h36 h44 h48 h56 h59 h60 h64 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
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
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3987,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1027,Z1782,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z284,Z4068,Z284,Z284⟩,(R u56 Z1189 56),(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨(R u15 Z530 15),(R Z1392 u92 92),(R u101 Z2317 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u15 Z1565 15),Z2537,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1064 85),(R u108 Z1852 108),Z2806⟩,⟨⟨Z401,Z4090,Z401,Z401⟩,Z1222,(R u57 Z2080 57),(R u121 Z2979 121)⟩,⟨(R u108 (R u76 Z609 76) 108),Z1500,(R u48 Z2345 48),Z3317⟩,⟨Z921,Z1606,Z2592,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u101 Z1894 101),(R u56 Z2862 56)⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,(R u121 Z1280 121),(R u108 Z2154 108),(R u57 Z3118 57)⟩,⟨Z718,Z1520,(R Z2381 u112 112),Z3446⟩,⟨Z946,Z1647,Z2639,Z3902⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4049,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1144 21),(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z496 76),Z4146,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1339,Z2214,Z3188⟩,⟨(R u15 Z785 15),Z1543,Z2420,Z3545⟩,⟨Z982,(R u101 (R u65 Z1704 65) 101),(R u60 Z2662 60),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1037 u92 92),Z1797,(R u56 Z2764 56)⟩,⟨⟨(R Z296 u69 69),Z4073,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1194,(R u101 Z2000 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R u76 Z542 76),(R u21 Z1452 21),Z2329,Z3247⟩,⟨Z883,Z1571,Z2560,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1073 85),(R u108 Z1861 108),(R u56 Z2814 56)⟩,⟨⟨Z405,Z4099,Z405,Z405⟩,Z1235,(R u121 Z2106 121),(R Z2998 u124 124)⟩,⟨Z650,Z1506,Z2354,Z3322⟩,⟨Z925,Z1620,Z2604,Z3825⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4033,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1111 85),(R u101 Z1901 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z469,Z4119,Z469,Z469⟩,Z1296,Z2185,(R u121 Z3137 121)⟩,⟨(R u15 Z727 15),Z1527,(R u48 (R u15 Z2386 15) 48),Z3495⟩,⟨Z957,(R Z1654 u92 92),Z2644,Z3907⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4053 u36 36),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1158 85),Z1958,(R u121 Z2931 121)⟩,⟨⟨(R u76 Z500 76),Z4152,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1358,(R u108 (R u76 Z2258 76) 108),Z3200⟩,⟨(R u48 Z793 48),Z1547,(R u48 Z2439 48),Z3599⟩,⟨Z989,(R Z1734 u36 36),Z2683,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1044 21),Z1809,(R u56 Z2768 56)⟩,⟨⟨(R Z323 u5 5),(R Z4079 u36 36),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u56 Z1200 56),(R u56 (R u48 Z2031 48) 56),(R u57 Z2951 57)⟩,⟨Z554,(R u21 Z1467 21),Z2335,Z3260⟩,⟨Z898,Z1583,(R Z2567 u178 178),Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4018,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),(R u37 Z1879 37),Z2832⟩,⟨⟨(R u1 Z417 1),(R Z4103 u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1248 57),Z2124,(R u121 Z3039 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1512,Z2372,Z3328⟩,⟨Z930,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3870⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4038 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),(R u37 Z1907 37),(R u57 Z2915 57)⟩,⟨⟨Z479,Z4126,Z479,Z479⟩,(R (R Z1311 u28 28) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3158⟩,⟨(R u15 Z736 15),Z1533,(R u48 Z2390 48),Z3505⟩,⟨Z968,(R Z1658 u92 92),(R u56 Z2648 56),Z3916⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4058,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1168 85),(R u37 Z1969 37),(R u121 Z2935 121)⟩,⟨⟨Z504,Z4160,Z504,Z504⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3208⟩,⟨Z817,(R u15 Z1556 15),(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3613⟩,⟨(R (R Z1013 u28 28) u148 148),Z1754,(R (R Z2698 u120 120) u124 124),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4002,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R Z1059 u5 5) 21),Z1814,Z2797⟩,⟨⟨Z353,Z4083,Z353,Z353⟩,Z1213,(R u57 Z2067 57),(R u57 Z2955 57)⟩,⟨(R u108 (R u76 Z600 76) 108),(R u85 Z1482 85),(R u48 Z2341 48),Z3294⟩,⟨Z904,Z1592,Z2588,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4022 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R u101 Z1889 101),Z2852⟩,⟨⟨(R u65 Z443 65),(R Z4108 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1268 121),(R (R Z2141 u44 44) u170 170),(R u57 Z3106 57)⟩,⟨Z684,Z1516,(R Z2376 u112 112),Z3359⟩,⟨Z941,Z1640,Z2626,Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z488 76),Z4132,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1335 u92 92),(R u108 Z2203 108),(R (R Z3180 u64 64) u190 190)⟩,⟨(R (R u15 Z749 15) u143 143),Z1539,(R u15 Z2398 15),Z3521⟩,⟨Z972,(R u37 (R u1 Z1678 1) 37),(R u56 Z2654 56),Z3943⟩⟩,⟨⟨⟨Z186,Z4064,Z186,Z186⟩,Z1180,(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨(R u15 Z524 15),(R Z1388 u92 92),(R Z2299 u173 173),Z3225⟩,⟨(R u21 (R u1 Z836 1) 21),Z1560,Z2488,Z3637⟩,⟨Z1019,Z1760,(R u37 (R u21 Z2716 21) 37),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3988,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1028,Z1785,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z285,Z4069,Z285,Z285⟩,Z1190,(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨(R u15 Z531 15),Z1393,(R u101 Z2320 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1566,Z2541,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4007,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),Z1854,(R u56 Z2811 56)⟩,⟨⟨Z402,Z4091,Z402,Z402⟩,Z1225,(R u121 Z2096 121),(R u121 Z2980 121)⟩,⟨(R (R u76 Z612 76) u92 92),Z1501,Z2346,Z3318⟩,⟨Z922,Z1608,Z2593,Z3817⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u101 Z1895 101),(R u56 Z2863 56)⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,Z1288,Z2168,(R u57 Z3124 57)⟩,⟨Z719,Z1521,Z2382,Z3449⟩,⟨Z954,Z1648,Z2641,Z3903⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4050,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1154 u151 151),(R u101 Z1939 101),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z497 76),Z4147,(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1340 u92 92),Z2222,Z3193⟩,⟨(R u48 (R u15 Z786 15) 48),Z1544,Z2425,Z3551⟩,⟨Z983,Z1712,(R u60 (R u56 Z2665 56) 60),(R Z3949 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3993 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1039 u92 92),Z1799,(R u56 Z2765 56)⟩,⟨⟨(R Z297 u69 69),Z4074,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u56 Z1195 56),Z2011,(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u76 Z546 76),(R u21 Z1456 21),(R u48 Z2330 48),Z3252⟩,⟨Z894,(R u15 Z1572 15),(R Z2562 u178 178),Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4015,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u108 Z1864 108),(R u56 Z2815 56)⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,(R u57 Z1239 57),(R u121 Z2109 121),(R u121 Z3036 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1507,Z2361,Z3323⟩,⟨Z926,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2607,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),(R u101 (R Z1904 u69 69) 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z476,Z4122,Z476,Z476⟩,Z1305,Z2188,(R u121 Z3138 121)⟩,⟨(R u15 Z730 15),Z1529,(R u48 Z2387 48),Z3496⟩,⟨Z959,(R Z1655 u92 92),Z2645,Z3908⟩⟩,⟨⟨⟨Z179,Z4054,Z179,Z179⟩,(R u85 Z1159 85),(R u37 Z1959 37),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z501 76),Z4153,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u108 (R u76 Z2264 76) 108),Z3205⟩,⟨(R u48 Z797 48),Z1550,(R u48 Z2444 48),Z3601⟩,⟨Z990,(R Z1735 u36 36),Z2689,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1046 21),Z1811,Z2770⟩,⟨⟨Z333,(R Z4080 u36 36),Z333,Z333⟩,(R u56 Z1201 56),Z2044,(R u57 Z2952 57)⟩,⟨Z558,(R Z1470 u157 157),Z2336,Z3261⟩,⟨Z899,Z1584,Z2571,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4019,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),(R u37 Z1880 37),Z2849⟩,⟨⟨(R u1 Z420 1),(R Z4104 u36 36),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1251 57),Z2135,(R u121 Z3040 121)⟩,⟨Z671,Z1513,Z2373,Z3351⟩,⟨Z932,Z1634,(R (R Z2616 u59 59) u179 179),Z3871⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),(R u37 Z1908 37),(R u57 Z2916 57)⟩,⟨⟨(R Z480 u12 12),Z4127,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1312 u28 28) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3167⟩,⟨(R u15 Z737 15),Z1536,(R u48 (R u15 Z2391 15) 48),Z3506⟩,⟨Z969,(R u37 (R u1 Z1666 1) 37),(R u60 Z2649 60),Z3917⟩⟩,⟨⟨⟨Z183,Z4059,Z183,Z183⟩,(R u85 Z1169 85),(R u37 Z1970 37),(R u121 Z2936 121)⟩,⟨⟨Z505,Z4161,Z505,Z505⟩,(R (R Z1367 u59 59) u155 155),(R u37 Z2281 37),Z3209⟩,⟨(R u76 Z820 76),Z1557,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3632⟩,⟨(R (R Z1014 u28 28) u148 148),Z1755,(R (R Z2699 u120 120) u124 124),Z3960⟩⟩⟩,⟨⟨⟨⟨Z35,Z4003,Z35,Z35⟩,(R u85 Z1060 85),(R u108 Z1846 108),Z2799⟩,⟨⟨Z363,Z4084,Z363,Z363⟩,Z1216,(R u57 Z2070 57),(R u57 Z2956 57)⟩,⟨(R u76 Z602 76),(R u85 Z1487 85),(R u48 Z2342 48),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨Z906,Z1597,Z2589,Z3773⟩⟩,⟨⟨⟨Z87,Z4023,Z87,Z87⟩,(R u85 Z1103 85),(R u101 Z1890 101),(R Z2855 u120 120)⟩,⟨⟨(R u65 Z446 65),(R Z4109 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1271 121),(R (R Z2143 u44 44) u170 170),(R u57 Z3111 57)⟩,⟨Z690,Z1517,(R Z2377 u112 112),Z3388⟩,⟨Z943,Z1641,Z2627,Z3899⟩⟩,⟨⟨⟨Z139,Z4044,Z139,Z139⟩,(R u21 Z1141 21),(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z489 76),Z4141,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1336 u92 92),(R u108 Z2204 108),(R (R Z3181 u64 64) u190 190)⟩,⟨Z777,Z1540,Z2399,Z3522⟩,⟨Z979,(R u101 (R u65 Z1692 65) 101),(R u60 Z2656 60),Z3944⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4065,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1182,(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨(R u15 Z525 15),(R Z1389 u92 92),(R u101 Z2304 101),Z3227⟩,⟨(R u21 (R u1 Z842 1) 21),(R u15 Z1561 15),(R u57 Z2490 57),Z3639⟩,⟨Z1021,Z1761,(R u37 (R u21 Z2719 21) 37),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3989,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1031,(R Z1787 u36 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z287,Z4071,Z287,Z287⟩,(R u56 Z1191 56),(R u101 Z1998 101),(R u121 Z2945 121)⟩,⟨Z532,Z1447,(R u101 Z2322 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u15 Z1569 15),Z2551,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4008,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R u108 Z1858 108),(R u56 Z2812 56)⟩,⟨⟨Z403,Z4092,Z403,Z403⟩,(R Z1230 u120 120),(R u121 Z2100 121),(R u121 Z2981 121)⟩,⟨(R u15 Z621 15),Z1503,Z2348,Z3319⟩,⟨Z923,Z1609,Z2594,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),(R u101 Z1896 101),(R u56 Z2869 56)⟩,⟨⟨Z465,Z4117,Z465,Z465⟩,Z1293,Z2170,Z3129⟩,⟨Z720,Z1524,(R u48 Z2383 48),Z3488⟩,⟨Z955,Z1652,Z2642,Z3905⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4051,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1156 85),(R u101 Z1940 101),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨⟨(R u76 Z498 76),Z4148,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1341,(R u108 Z2251 108),Z3198⟩,⟨(R u48 (R u15 Z787 15) 48),Z1545,(R (R Z2430 u79 79) u112 112),Z3560⟩,⟨Z985,Z1729,Z2676,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3994 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1040 u92 92),Z1801,(R u56 Z2766 56)⟩,⟨⟨(R Z298 u69 69),Z4077,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1197 56),(R u56 (R u48 Z2019 48) 56),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u76 Z547 76),(R u21 Z1458 21),(R u48 Z2332 48),Z3258⟩,⟨Z896,(R u15 Z1573 15),(R Z2563 u178 178),Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,Z1867,Z2823⟩,⟨⟨(R u1 Z408 1),Z4101,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),Z2112,(R u121 Z3037 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1510,Z2362,Z3325⟩,⟨Z927,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2610,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1128,Z1905,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z477,Z4123,Z477,Z477⟩,(R (R Z1309 u28 28) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨(R u15 Z731 15),Z1530,(R u48 Z2388 48),Z3500⟩,⟨Z962,Z1656,Z2646,Z3910⟩⟩,⟨⟨⟨Z180,Z4055,Z180,Z180⟩,(R u85 Z1166 85),(R u37 Z1960 37),(R u121 Z2933 121)⟩,⟨⟨Z502,Z4158,Z502,Z502⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R u108 Z2270 108) u112 112) u124 124),Z3206⟩,⟨(R u76 Z814 76),Z1553,(R u48 Z2450 48),Z3602⟩,⟨Z992,Z1750,(R (R Z2694 u120 120) u124 124),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1050 21),Z1812,Z2778⟩,⟨⟨Z336,Z4081,Z336,Z336⟩,(R u56 Z1202 56),(R (R Z2058 u112 112) u120 120),(R u57 Z2953 57)⟩,⟨(R Z564 u79 79),(R u85 Z1475 85),Z2339,Z3262⟩,⟨Z901,Z1586,Z2583,Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),(R u37 Z1885 37),Z2850⟩,⟨⟨(R u65 Z434 65),(R Z4106 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1256,(R (R Z2138 u44 44) u170 170),(R u121 Z3041 121)⟩,⟨Z672,Z1514,Z2374,Z3352⟩,⟨Z934,Z1635,(R (R Z2618 u59 59) u179 179),Z3872⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1132 21),(R u37 Z1910 37),(R u57 Z2917 57)⟩,⟨⟨(R Z481 u12 12),Z4128,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1314 u28 28) u154 154),(R u108 Z2198 108),Z3178⟩,⟨(R u15 Z743 15),Z1537,(R u48 (R u15 Z2392 15) 48),Z3517⟩,⟨Z970,(R u37 (R u1 Z1672 1) 37),Z2651,Z3941⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4060,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1170 85),(R u37 Z1971 37),(R u121 Z2937 121)⟩,⟨⟨Z510,Z4167,Z510,Z510⟩,Z1381,(R u37 Z2284 37),Z3210⟩,⟨(R (R Z827 u79 79) u112 112),Z1558,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3633⟩,⟨(R (R Z1015 u28 28) u148 148),Z1757,Z2700,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4004,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1061 85),Z1848,(R Z2802 u120 120)⟩,⟨⟨Z370,Z4087,Z370,Z370⟩,Z1219,(R u57 Z2074 57),(R u121 Z2977 121)⟩,⟨(R u108 (R u76 Z604 76) 108),(R u85 Z1488 85),(R u48 Z2343 48),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨Z908,(R Z1603 u79 79),Z2590,Z3774⟩⟩,⟨⟨⟨Z88,Z4024,Z88,Z88⟩,(R u85 Z1104 85),(R u101 Z1891 101),(R Z2856 u120 120)⟩,⟨⟨(R u65 Z447 65),(R Z4112 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),(R u108 Z2147 108),(R u57 Z3112 57)⟩,⟨(R Z692 u142 142),Z1518,(R Z2378 u112 112),Z3412⟩,⟨Z944,Z1642,Z2630,Z3900⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,(R u21 Z1142 21),(R u101 Z1936 101),(R u57 Z2925 57)⟩,⟨⟨Z491,Z4142,Z491,Z491⟩,(R Z1337 u92 92),(R u108 Z2205 108),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u15 Z780 15),Z1541,(R u15 Z2401 15),Z3524⟩,⟨Z980,(R u101 (R u65 Z1698 65) 101),(R u60 (R u56 Z2658 56) 60),Z3945⟩⟩,⟨⟨⟨Z247,Z4066,Z247,Z247⟩,Z1187,(R u101 Z1988 101),(R u121 Z2941 121)⟩,⟨Z528,(R Z1390 u92 92),(R u101 Z2311 101),Z3231⟩,⟨(R u21 (R u1 Z847 1) 21),Z1562,Z2511,Z3641⟩,⟨Z1022,Z1763,(R u37 (R u21 Z2720 21) 37),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1036 u92 92),(R Z1788 u36 36),Z2753⟩,⟨⟨Z288,Z4072,Z288,Z288⟩,Z1193,(R u101 Z1999 101),Z2946⟩,⟨(R u76 Z541 76),(R u21 Z1449 21),Z2325,Z3246⟩,⟨(R u85 (R u65 Z875 65) 85),(R u15 Z1570 15),Z2553,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1069 85),(R u108 Z1859 108),(R u56 Z2813 56)⟩,⟨⟨Z404,Z4094,Z404,Z404⟩,(R Z1231 u120 120),(R u121 Z2102 121),(R u121 Z2982 121)⟩,⟨(R Z643 u5 5),Z1504,Z2349,Z3321⟩,⟨Z924,Z1614,Z2600,Z3824⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),(R u101 Z1898 101),(R u56 Z2875 56)⟩,⟨⟨Z466,Z4118,Z466,Z466⟩,Z1294,Z2183,(R u121 Z3132 121)⟩,⟨Z723,Z1525,(R u48 Z2385 48),Z3491⟩,⟨Z956,(R Z1653 u92 92),Z2643,(R Z3906 u36 36)⟩⟩,⟨⟨⟨Z177,Z4052,Z177,Z177⟩,(R u85 Z1157 85),(R u101 Z1941 101),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z499 76),Z4149,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1355,(R u108 (R u76 Z2253 76) 108),Z3199⟩,⟨(R u48 Z792 48),Z1546,(R u48 Z2437 48),Z3598⟩,⟨Z988,Z1732,Z2677,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1041 u92 92),Z1808,(R u56 Z2767 56)⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,Z1199,(R u56 (R u48 Z2025 48) 56),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u76 Z548 76),(R u21 Z1462 21),(R u48 Z2333 48),Z3259⟩,⟨Z897,Z1580,(R Z2565 u178 178),Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4017,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1077 21),(R u37 Z1873 37),Z2824⟩,⟨⟨(R u1 Z414 1),Z4102,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),Z2117,(R u121 Z3038 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1511,Z2365,Z3327⟩,⟨Z929,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2613,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,(R u37 Z1906 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z478,Z4125,Z478,Z478⟩,(R (R Z1310 u28 28) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R u15 Z734 15),Z1532,(R u48 (R u15 Z2389 15) 48),Z3501⟩,⟨Z967,(R Z1657 u92 92),Z2647,Z3913⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4057,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1167 85),(R u37 Z1961 37),(R u121 Z2934 121)⟩,⟨⟨Z503,Z4159,Z503,Z503⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2276,Z3207⟩,⟨(R u76 Z815 76),Z1554,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3604⟩,⟨(R (R Z1011 u28 28) u148 148),Z1752,(R (R Z2695 u120 120) u124 124),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4001,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1053 21),Z1813,Z2796⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4082,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1203,Z2064,(R u57 Z2954 57)⟩,⟨(R u108 (R u76 Z595 76) 108),(R u85 Z1481 85),(R u48 Z2340 48),Z3263⟩,⟨Z903,Z1588,Z2586,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4021,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u37 (R Z1888 u5 5) 37),Z2851⟩,⟨⟨(R u65 Z441 65),(R Z4107 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1265 121),(R (R Z2140 u44 44) u170 170),Z3105⟩,⟨Z677,Z1515,Z2375,Z3357⟩,⟨Z936,Z1636,(R (R Z2619 u59 59) u179 179),Z3896⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),(R u37 Z1911 37),(R u57 Z2918 57)⟩,⟨⟨(R u76 Z486 76),Z4131,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1331,(R u108 Z2201 108),(R (R Z3179 u64 64) u190 190)⟩,⟨(R (R u15 Z748 15) u143 143),Z1538,Z2394,Z3519⟩,⟨Z971,(R u37 (R u1 Z1677 1) 37),(R u60 (R u56 Z2652 56) 60),Z3942⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4063,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1171 85),(R u37 Z1972 37),(R u121 Z2938 121)⟩,⟨Z512,Z1384,(R u37 Z2285 37),Z3211⟩,⟨Z830,(R u15 Z1559 15),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3635⟩,⟨Z1016,Z1758,(R u37 (R u21 Z2710 21) 37),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4005,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),(R u108 Z1849 108),(R Z2803 u120 120)⟩,⟨⟨Z400,Z4088,Z400,Z400⟩,Z1220,(R u57 Z2076 57),(R u121 Z2978 121)⟩,⟨(R u108 (R u76 Z606 76) 108),Z1496,(R u48 Z2344 48),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨Z920,(R Z1605 u79 79),Z2591,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4026,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1105 85),(R u101 Z1892 101),(R u56 Z2860 56)⟩,⟨⟨(R u65 Z450 65),(R Z4113 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1277 121),Z2152,(R u57 Z3117 57)⟩,⟨(R Z693 u142 142),Z1519,(R Z2379 u112 112),Z3445⟩,⟨Z945,Z1646,Z2632,Z3901⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4048,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1143 21),(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨⟨Z495,Z4143,Z495,Z495⟩,(R Z1338 u92 92),(R u108 Z2206 108),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u48 (R u15 Z781 15) 48),Z1542,(R u15 Z2402 15),Z3525⟩,⟨Z981,(R u101 (R u65 Z1703 65) 101),(R u56 Z2660 56),Z3946⟩⟩,⟨⟨⟨Z264,(R Z4067 u36 36),Z264,Z264⟩,Z1188,(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨(R u15 Z529 15),(R Z1391 u92 92),(R u101 Z2313 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u15 Z1563 15),(R u121 Z2516 121),Z3642⟩,⟨Z1025,Z1765,(R u101 (R u85 Z2736 85) 101),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
