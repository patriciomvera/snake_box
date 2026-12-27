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
private def s2457610 : Store4 := (node (node (node (node (node (lf 1106053) (lf 128108608413863) (lf 1106053) (lf 1106053)) (node (lf 15100813469) (lf 3318163) (lf 15100813469) (lf 15100813469)) (lf 1098981675319574692) (lf 127008023060679)) (node (node (lf 13355835527) (lf 1067481769849749676) (lf 13355835527) (lf 13355835527)) (node (lf 96218610196615) (lf 15033720928) (lf 96218610196615) (lf 96218610196615)) (lf 68723839311925) (lf 15906611405)) (node (node (lf 7674566190327676371080) (lf 1859763) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1532079) (lf 1753283) (lf 1532079) (lf 1532079)) (lf 140200686117051) (lf 1843415)) (node (node (lf 12282159251) (lf 9335178535360133824700) (lf 12282159251) (lf 12282159251)) (node (lf 4362477613) (lf 16913186940) (lf 4362477613) (lf 4362477613)) (lf 141300197728433) (lf 6510338139))) (node (node (node (lf 1335431) (lf 1044962122311188646) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 14362476560) (lf 1368227) (lf 1368227)) (lf 1098981675319459988) (lf 8486466157489772093634)) (node (node (lf 7305658333200028598407) (lf 140203773452463) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127004935774343) (lf 14362771508) (lf 127004935774343) (lf 127004935774343)) (lf 139101174472891) (lf 16040714439)) (node (node (lf 14161207443) (lf 16980549813) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 15034024032) (lf 12684992677) (lf 12684992677)) (lf 140200551866551) (lf 123159665344712)) (node (node (lf 1319063) (lf 1153061708313116862) (lf 1319063) (lf 1319063)) (node (lf 106114751783057) (lf 2081003) (lf 106114751783057) (lf 106114751783057)) (lf 1153027620231151776) (lf 1008928926708973774))) (node (node (node (lf 873787397950718084) (lf 128108608659657) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 14362574876) (lf 55528894308389) (lf 55528894308389)) (lf 104465886920854) (lf 1679555)) (node (node (lf 13490069641) (lf 59380607877168) (lf 13490069641) (lf 13490069641)) (node (lf 128104447385737) (lf 13423345728) (lf 128104447385737) (lf 128104447385737)) (lf 139101174472885) (lf 6510223377)) (node (node (lf 10537312403) (lf 17114816699) (lf 10537312403) (lf 10537312403)) (node (lf 12819226791) (lf 16913072252) (lf 12819226791) (lf 12819226791)) (lf 35738289143856) (lf 1810525)) (node (node (lf 119859250946194) (lf 141304224555201) (lf 119859250946194) (lf 119859250946194)) (lf 12550840499) (lf 1630403) (lf 53332488618016))) (node (node (node (lf 13221798021) (lf 1958123) (lf 13221798021) (lf 13221798021)) (node (lf 125906229469349) (lf 1638435) (lf 125906229469349) (lf 125906229469349)) (lf 16845889723) (lf 1794243)) (node (node (lf 112711552966797) (lf 2056419) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044931881915941000) (lf 17047224384) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1564735) (lf 14832804037)) (node (node (lf 12147925125) (lf 68726725247036) (lf 12147925125) (lf 12147925125)) (node (lf 16040452239) (lf 15302574180) (lf 16040452239) (lf 16040452239)) (lf 106115691421873) (lf 53332555767837)) (node (node (lf 6509830161) (lf 3309867) (lf 6509830161) (lf 6509830161)) (lf 4026966036) (lf 125908377182341) (lf 9003074085041039229092)))) (node (node (node (node (lf 1204357) (lf 131407143297191) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 85771570872336) (lf 12953329809) (lf 12953329809)) (lf 1098981675319574676) (lf 127007083520135)) (node (node (lf 11208417415) (lf 1135037413930401964) (lf 11208417415) (lf 11208417415)) (node (lf 127005338443943) (lf 13423149096) (lf 127005338443943) (lf 127005338443943)) (lf 68723570810909) (lf 14832738445)) (node (node (lf 7674638256168252833928) (lf 1728691) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1925295) (lf 15033983072) (lf 1925295) (lf 1925295)) (lf 106115691372719) (lf 1761481)) (node (node (lf 12282159239) (lf 140204578824383) (lf 12282159239) (lf 12282159239)) (node (lf 4362477609) (lf 2080982) (lf 4362477609) (lf 4362477609)) (lf 141300197728417) (lf 6510338127))) (node (node (node (lf 1597575) (lf 1071983720075411622) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 138548129792016) (lf 1466531) (lf 1466531)) (lf 104465887019174) (lf 7896134315035445444742)) (node (node (lf 11342520455) (lf 1076488969238724782) (lf 11342520455) (lf 11342520455)) (node (lf 127005875364007) (lf 1597622) (lf 127005875364007) (lf 127005875364007)) (lf 139100906021045) (lf 1712209)) (node (node (lf 7748434236364146507923) (lf 16443547829) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218149) (lf 1884360) (lf 15906218149) (lf 15906218149)) (lf 140200551833775) (lf 14967087323)) (node (node (lf 1237129) (lf 1148555359906676926) (lf 1237129) (lf 1237129)) (lf 106114751766697) (lf 1153027620231053472) (lf 53332622934096))) (node (node (node (lf 11074084997) (lf 128108608430249) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 123155772080156) (lf 99517413531813) (lf 99517413531813)) (lf 855784546461073558) (lf 1794253)) (node (node (lf 13490266249) (lf 2056437) (lf 13490266249) (lf 13490266249)) (node (lf 792726454291169416) (lf 14362869824) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115557073053) (lf 14295916691)) (node (node (lf 12147925139) (lf 2072701) (lf 12147925139) (lf 12147925139)) (node (lf 11745419407) (lf 2080968) (lf 11745419407) (lf 11745419407)) (lf 35738289143840) (lf 53332555817045)) (node (node (lf 6936696433977169445004) (lf 141304291885280) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12148170899) (lf 1728707) (lf 15504023779))) (node (node (node (lf 7231862348606289805445) (lf 1925347) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 1638563) (lf 125906229502117) (lf 125906229502117)) (lf 1548349) (lf 1925339)) (node (node (lf 918828892453732493) (lf 2056403) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10994736881380318609442) (lf 1638467) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 4362592315) (lf 9003002017000365523092)) (node (node (lf 14295670933) (lf 139105067180221) (lf 14295670933) (lf 14295670933)) (node (lf 8781505959783715618958) (lf 1884374) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 106115691421857) (lf 68725987057693)) (node (node (lf 6510092321) (lf 3326251) (lf 6510092321) (lf 6510092321)) (lf 3557064724) (lf 7822338331541218279556) (lf 9003056068993060733092)))) (node (node (node (node (lf 1335429) (lf 1071984270166999238) (lf 1335429) (lf 1335429)) (node (lf 15101075617) (lf 105562780467216) (lf 15101075617) (lf 15101075617)) (lf 1098977826827436180) (lf 127008023109831)) (node (node (lf 13355901063) (lf 1957999) (lf 13355901063) (lf 13355901063)) (node (lf 100616656707719) (lf 14362673192) (lf 100616656707719) (lf 100616656707719)) (lf 106115557187765) (lf 14027448463)) (node (node (lf 10134659219) (lf 1126034062429536434) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430754) (lf 14228717652) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 140200686117047) (lf 1745097)) (node (node (lf 14429905047) (lf 1153061709118554302) (lf 14429905047) (lf 14429905047)) (node (lf 3288670225) (lf 138553498501216) (lf 3288670225) (lf 3288670225)) (lf 869299194305052832) (lf 140202699612375))) (node (node (node (lf 1335443) (lf 860261) (lf 1335443) (lf 1335443)) (node (lf 1859747) (lf 12215091228) (lf 1859747) (lf 1859747)) (lf 104465887019158) (lf 12175328519692063703106)) (node (node (lf 9731907717) (lf 1144045712696787118) (lf 9731907717) (lf 9731907717)) (node (lf 127005875298439) (lf 1638582) (lf 127005875298439) (lf 127005875298439)) (lf 106115557138605) (lf 6510223439)) (node (node (lf 1220629) (lf 16443416757) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 1638507) (lf 15906349229) (lf 15906349229)) (lf 1144019871287689390) (lf 14832853147)) (node (node (lf 87970997764232) (lf 141304359002337) (lf 87970997764232) (lf 87970997764232)) (lf 106114751766673) (lf 1153027620096835744) (lf 53332622934048))) (node (node (node (lf 11074183301) (lf 128108541542600) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552453) (lf 138548935098396) (lf 95119098552453) (lf 95119098552453)) (lf 12819341499) (lf 1925325)) (node (node (lf 86321394720901) (lf 2007267) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044928033423917192) (lf 123158187999296) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 139101174472877) (lf 14698602707)) (node (node (lf 117110136283283) (lf 8389492828) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 14363033684) (lf 16040452263) (lf 16040452263)) (lf 35738289045536) (lf 53332555767885)) (node (node (lf 1318945) (lf 141304157438144) (lf 1318945) (lf 1318945)) (lf 12550856883) (lf 1859779) (lf 8634112179769926238370))) (node (node (node (lf 10134610055) (lf 2056427) (lf 10134610055) (lf 10134610055)) (node (lf 125906229436549) (lf 1753123) (lf 125906229436549) (lf 125906229436549)) (lf 35738222026805) (lf 1053962173398220994)) (node (node (lf 113261375774854) (lf 2056371) (lf 113261375774854) (lf 113261375774854)) (node (lf 1433773) (lf 1638595) (lf 1433773) (lf 1433773)) (lf 4362592303) (lf 999917328870719638)) (node (node (lf 117110136348821) (lf 9445872513900345131196) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 1753195) (lf 1450033) (lf 1450033)) (lf 141300197744801) (lf 9298167940976811278492)) (node (node (lf 10805813393) (lf 3293515) (lf 10805813393) (lf 10805813393)) (lf 103915996995749) (lf 8412634141899923931268) (lf 131407277777123)))) (node (node (node (node (lf 1597573) (lf 1071984270166999206) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 13422952464) (lf 1351843) (lf 1351843)) (lf 9002857884217955877012) (lf 127008023044231)) (node (node (lf 13356032135) (lf 140203773452495) (lf 13356032135) (lf 13356032135)) (node (lf 127005875314855) (lf 13423247412) (lf 127005875314855) (lf 127005875314855)) (lf 106115557187741) (lf 14966972615)) (node (node (lf 14161191059) (lf 16980549861) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 1753288) (lf 11879686309) (lf 11879686309)) (lf 140200686117039) (lf 1843401)) (node (node (lf 963870385950048390) (lf 1153061709118423230) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106114751783081) (lf 17047486560) (lf 106114751783081) (lf 106114751783081)) (lf 1153027620231151792) (lf 140202699579599))) (node (node (node (lf 1597587) (lf 860201) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (lf 100617260679318) (lf 1695949)) (node (node (lf 11342520453) (lf 60480119504944) (lf 11342520453) (lf 11342520453)) (node (lf 128104984289445) (lf 1753270) (lf 128104984289445) (lf 128104984289445)) (lf 106115557138589) (lf 6510223437)) (node (node (lf 46732801187861) (lf 17114833147) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 1925320) (lf 16040468655) (lf 16040468655)) (lf 1581121) (lf 14967070875)) (node (node (lf 119859250954395) (lf 141304359002305) (lf 119859250954395) (lf 119859250954395)) (lf 12282405043) (lf 1614019) (lf 53332622835744))) (node (node (node (lf 13221666949) (lf 1941739) (lf 13221666949) (lf 13221666949)) (node (lf 99517145063557) (lf 1491107) (lf 99517145063557) (lf 99517145063557)) (lf 16845873339) (lf 1695939)) (node (node (lf 95117487743109) (lf 2007219) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044931881915957384) (lf 138551351017536) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 139101174472861) (lf 6174711828)) (node (node (lf 10537312389) (lf 8389361724) (lf 10537312389) (lf 10537312389)) (node (lf 16040583343) (lf 15034138720) (lf 16040583343) (lf 16040583343)) (lf 35738154827808) (lf 68725987057749)) (node (node (lf 6509830173) (lf 3350935) (lf 6509830173) (lf 6509830173)) (lf 12282388627) (lf 125907840311429) (lf 59380608049188))) (node (node (node (lf 11208351879) (lf 8389501029) (lf 11208351879) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 1753251) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738221977645) (lf 15906480325)) (node (node (lf 6493974569610265067656) (lf 1859795) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1532077) (lf 1753155) (lf 1532077) (lf 1532077)) (lf 106115691405495) (lf 1761493)) (node (node (lf 117110136283269) (lf 9445872513900345000124) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362477615) (lf 1925334) (lf 4362477615) (lf 4362477615)) (lf 106115557105825) (lf 1826911)) (node (node (lf 12953329821) (lf 3342667) (lf 12953329821) (lf 12953329821)) (lf 846776247694688404) (lf 127007486189767) (lf 131407277777095)))))
set_option maxRecDepth 65536 in
private def p2457610 : Prog := (q (q (q (q (q (q (q (q (w 0x3fe07f82370211 0x312084c0ef0219 0x81a0a0c141028e 0x9bc12f42eb8482) (w 0x4c412482ed849e 0xb240e182d685df 0xbce0e382c685e3 0xbc617882f58382)) (q (w 0x31217bc24f04b9 0x3ac06242f98126 0xbf609c815485f7 0x63413c828104f9) (w 0x9dc13d42ff8176 0x52406242778176 0xb5c04282b28293 0x20403f82b484f7))) (q (q (w 0x2ee13c80ba8103 0x41213cc21f04b1 0x3cc02542f985f2 0xc0607a82448097) (w 0x312181c0f50189 0x6c40f7425184a2 0x95e0908256860b 0x22405583030219)) (q (w 0xc1e07781008607 0x49406243098136 0x8f408b82f88617 0x32408142f9843a) (w 0xa1e0d882868193 0x942186c1d9036d 0x93c1324251843a 0x95610f8254861f)))) (q (q (q (w 0x7b2020c02d0081 0x4b4185407780ee 0x7ec0cf81f88617 0x34e069803c8623) (w 0x312189c2290189 0x43a093c1270266 0x3fa013c025004e 0x7cc103408f811e)) (q (w 0xc5e012820a862b 0x99218cc1450215 0x41211cc20b0472 0x43a11ac2350482) (w 0x4540a6431b815a 0x5260a58148829b 0x52e125809d0209 0x43a18ec0d50215))) (q (q (w 0x346077810901a2 0x4120a6c109029a 0x403340c98192 0x46c047431f8006) (w 0x896112826a811f 0x40a190c1490211 0x4220a6c0ef029a 0x4a40624323828a)) (q (w 0x33c1874129826a 0x7c06940cf8252 0x34e10c822a803f 0x7d20c4c1710311) (w 0x5c40c5417582ea 0x5ee0b7817a8317 0x8b20bec16f02f9 0x85c11041f58432))))) (q (q (q (q (w 0x88e10b82228443 0xbe204fc087013d 0x584067422b8466 0x58613e818c819f) (w 0x5820c6c27f0319 0x65c00841618502 0x5ce0b98010832f 0x420b7c16f0021)) (q (w 0x644008417182e2 0x6660cc80108323 0x42116c2bd0021 0xaac00842338582) (w 0x46161801084fb 0x672007c00f0339 0x2c0ce4007800e 0x5d604681748017))) (q (q (w 0x8ca0cec29b0459 0xa5c13e422d853e 0x4615080108467 0x33a13ec3030221) (w 0x24407d40cf82b2 0x324009809e8123 0x25c082409f820a 0x33c0a3816a81f7)) (q (w 0x402067c1690252 0x6bc0f84015802a 0x6840658220828f 0x56612782668197) (w 0x3a607680e90189 0x5a60d681af0319 0x6be0e981e103d9 0x97a0a3c1d5028d)))) (q (q (q (w 0x9bc0ac41a18342 0x74e0f181ee82b3 0x9bc17b416982d2 0x786077810283ab) (w 0x66043801902dd 0x3c003800b0459 0x1740f041e385be 0x9aa02ec24d025e)) (q (w 0x21c08042218352 0x86c0ba41018116 0x5600a810282eb 0x33e1378145019d) (w 0x8c212fc26f061d 0xb403642318362 0x35c18e427f80ae 0xa5e03c83048503))) (q (q (w 0x5fe113817f0409 0x7ea102c09901fd 0xac05b422782f6 0xafc0e182ba8537) (w 0xa860a28110853f 0xaae077824b0209 0x92c04c80530209 0xaf607382fa8577)) (q (w 0x12e0d980550095 0xc603680310391 0xa620a5c0590295 0x3ea0e4c29d0386) (w 0x43202fc24d00be 0x2ac18a40fb85fa 0x1de0ec80768533 0xaea0bdc19f02f5)))))) (q (q (q (q (q (w 0xac0b9429d81e6 0x21c1218013013e 0x27e0e282c88027 0x6e400d81a30075) (w 0xee05182148037 0x5e401d82cf0615 0x2cc05c801b0376 0x14126808302be)) (q (w 0x3fc097812d005e 0x90c0e2805b012e 0x354059401b80be 0xee10c830b057a) (w 0x1b402f80ef063d 0x16c01781bf0036 0x17e0ee81ba8037 0x25e0c8819902de))) (q (q (w 0x9410582150169 0x3cc01d80970046 0x41411a808b0486 0x4bc0928131049a) (w 0x5e60be81ba8147 0x35c114827302d5 0x854122820b0456 0x21c098824d015e)) (q (w 0xb3c15e40af81fa 0x5ae043812501fb 0x36c0d1c14105a5 0x86c0ba830b03fa) (w 0x940b5829b015e 0x1a40968023003a 0x71403580a3010e 0xb6200ec05b0036)))) (q (q (q (w 0xb4414681db04f2 0x7404b8061004b 0x4c408d81bf049a 0x1ac0518087025e) (w 0x7602d801b038a 0x6cc0b980630049 0x16c0518087003a 0x46c0df81c50036)) (q (w 0x76035812f0262 0x25c01180fd0165 0x264082808b0486 0x934035801d053a) (w 0x4c40e2801b00b6 0xb8a00ec12f024a 0xec0ad816304ca 0x90c04b802b00da))) (q (q (w 0x264082823d0116 0x6c02d824d053a 0x4bc0928131037e 0x2a410a4023803a) (w 0x1b40af80b30172 0x90c07980970056 0x16c12681050116 0x4bc09881c50036)) (q (w 0x56c0b18264804b 0x6cc174801300da 0x66c0be81dd0376 0x93410e8219032a) (w 0x4bc09881c500b6 0x8410582148077 0x622010c0a101b6 0x36401481ff0352))))) (q (q (q (q (w 0x5cc050829b0042 0x72c0bc4021847e 0x69c014c1e90326 0xb4c11482690472) (w 0x25c050829b042a 0x6fc0e2824d0042 0xaf4185812f0262 0x21c092801b0076)) (q (w 0x58c0ad8023004a 0x8602d801d00da 0x1bc0c981cd02f1 0x8401dc1b30096) (w 0x71400d805b049a 0x8c00e812f024a 0xee126803a8043 0x16c1268013012d))) (q (q (w 0x5f402f4013810e 0xac01d80128097 0x7401180250042 0x16c0988125025e) (w 0x672009c1c50036 0x40c07981c50536 0x76073805b049a 0x3cc0e280a10339)) (q (w 0x86126805b0206 0xb8c011c22904d5 0x7b4171814103be 0x35c18b40258186) (w 0xae036816500ce 0x984014802304e5 0x6ec0be819f031e 0x1d40ae802503a2)))) (q (q (q (w 0x7405882150056 0x71400d80e70042 0x7840808205037e 0x3cc1218241047a) (w 0x3fc049824d0206 0x31200ec05b0026 0x4040e2801d059e 0x3fc049810301e2)) (q (w 0x76126805b0026 0x12a010c0fd02d9 0x6540cd821704ba 0xaf40d181668047) (w 0x6c010807f0046 0x8f40808205038a 0x24c08180f10486 0x93402d801301fe))) (q (q (w 0xc4a009c09f003a 0x76105801b8432 0x9da010c1c90175 0x72417f40238392) (w 0x90c032810c804b 0x3a401b803e8053 0x13c07c402b805a 0xfe032810e8077)) (q (w 0x12e16f81c3059d 0x7c202fc07903e1 0x87c118406783b2 0x1ae032811080d3) (w 0x1b608e811f0045 0x1be09080e302a1 0x3bc08780890641 0x51408640798096))))))) (q (q (q (q (q (q (w 0x25e05682088127 0xb9a04cc14502b1 0x9b415a409f84e2 0x27c15c40a184de) (w 0x12c0a0409f8142 0x28e02580c48143 0xc2a054c04b04f9 0x12c09340af8096)) (q (w 0x2e602581488163 0x1a05dc04b0251 0x12c07440078096 0x2e025800a8187) (w 0x33a007c04b001d 0x12c01540c58096 0x1fc04282928057 0x33e18c82328097))) (q (q (w 0x87c0fb808f04b1 0x2404480ce811f 0x22e006808b000a 0x8608e811f0041) (w 0x33e00680050339 0x4602880570021 0xa12028c08b0189 0x1d403e81ef0362)) (q (w 0x50c09f80a280af 0x3160ef82248117 0x3660fd817b03f1 0x7ec0fc801702f5) (w 0x39e013817081b7 0xbaa074c061021d 0x6e08580f50036 0x97a078c13705d9)))) (q (q (q (w 0x2ec09a80a10452 0x8606f80208143 0x1c205dc2290531 0x3bc0a54071839e) (w 0xae002802a81e7 0xaa02bc0570101 0x48c01d402b8106 0x15e03f80568077)) (q (w 0x44a040c20d011d 0x68417b40fd847a 0x38406f80228203 0x37e05580a28047) (w 0x860a9802102a9 0x42a054c08b0151 0x6a406940e1815a 0x3f40de80d50406))) (q (q (w 0x34e13382690476 0x35616681c305b9 0x7cc105808901bd 0x224046820881bf) (w 0x33e00480ce8113 0x1400681c30459 0x672004c0cf0012 0x21c18840cf8386)) (q (w 0x33c0f1408d811a 0x240c881970332 0x184031822c81fb 0x42e0e182a6820b) (w 0xaaa06bc0d703e9 0x1e603c80530136 0x4360c581a70441 0xc1a087c183012d))))) (q (q (q (q (w 0x7cc04d81f9019a 0x26c06c82110496 0x78206cc24b03e6 0x1240844111822a) (w 0x12612580470222 0x4640f080450211 0x7cc0248245022e 0x362024c24b01de)) (q (w 0x7e4066810700aa 0x7cc05580a30136 0x34001824b01de 0x98c06b40038092) (w 0x1140238113048a 0x8240d4824b01de 0x11e0f98003040e 0x26c0fc80cd020d))) (q (q (w 0xa0405140558496 0xc103804700aa 0x3bc0f9800d0092 0x36c087816e8007) (w 0x26c02a81fb002e 0xc12580ef03e6 0x2b40138208801b 0xc11680ef03e6)) (q (w 0x11e0df802781e6 0x88a024c187012d 0x5dc08381f90256 0x7cc0b780170032) (w 0x27406740178496 0x34051801703f6 0x3bc10480890156 0x12402380030496)))) (q (q (q (w 0x88a00bc1f3004e 0x1c0da824504b6 0x7e406d8177020e 0x340b8809d03f6) (w 0x11c001824b01de 0x6140c081f30092 0x89a001c027002e 0xc0028087011a)) (q (w 0x9c02380170302 0x39a001c24b03e6 0x80407780f301d2 0x37a001c0030012) (w 0x49405780058502 0x92c07781e10192 0xc22006c0030012 0x5e125808b015e))) (q (q (w 0x6607780630635 0x6600c80f301f9 0x3bc0708281002d 0x7cc056820b0012) (w 0x34400b40278006 0x1200bc0090212 0x5409280af025a 0x9c00b804501fa)) (q (w 0x2412580ef001a 0x1e40a640038006 0x64001824b00c2 0xc02980188007) (w 0x160a281648007 0xaa006c0650209 0x2405c4015817e 0x1e00380fc802f)))))) (q (q (q (q (q (w 0x17a00cc00305b5 0x31411740278362 0x42c154402b83d6 0x28c1288300808b) (w 0x6f4101826a808f 0x6600c82ae8093 0x75417780cb01fd 0x17402240558262)) (q (w 0x3418d80fc80bb 0x14e077805900a6 0x1a02fc1d7011d 0xa8a003c00f0016) (w 0x3dc049400b8386 0x1e60848044801f 0x112043c1030089 0x164022405b80b6))) (q (q (w 0x226124804480b3 0x112045c24d0089 0xc8c022408d81de 0x4e0098044811f) (w 0x112040c0810089 0x14c02240038006 0x6600c804480a7 0x11202ac0550089)) (q (w 0x13407c404580be 0x17e17a82d6809b 0x34047409783ae 0x26e0e282c6811f) (w 0xbc204ec1d704ad 0x2c15240a380f6 0xb5c18682908017 0x2ae17a809b05aa)))) (q (q (q (w 0x3c4048824705b1 0x2440e881b68123 0x24604d82d50156 0xa4403f8051055d) (w 0x26c16a8091009e 0xb840728068809f 0x16c00980550016 0x6416c820d0116)) (q (w 0x4c03382d48027 0x20c14882890362 0x1d4042827b00fe 0xa42009c2b305c6) (w 0x25c0ed82d500ba 0x23c17080590102 0xb64157805f00a2 0xb8c00982b30032))) (q (q (w 0xb2200cc14f0027 0x51416940558386 0x70c156806500f2 0x69401e40198032) (w 0x2f407680150086 0x2a016c02d0106 0x93c0804043816a 0x16e0e182ac80b3)) (q (w 0x5a4012405d855e 0x9603d811f00da 0xb202fc07d04fd 0x3ac00540018002) (w 0x19e04a800a805b 0x2a034c2130015 0xbc00540338066 0x1b6053800a805f))))) (q (q (q (q (w 0x2a03ac0a50015 0x2dc00540798166 0x10e01980428017 0xa84049823d0091) (w 0x1b418c40298052 0x19e03380788093 0xa8201fc06d007d 0x2031c06300ea)) (q (w 0xbc0334001806e 0x3dc02380fd005a 0x1b411b82410486 0x432016c04900c6) (w 0x90400e820700d2 0x2f40608229047a 0xb4024806300da 0x184007401d828a))) (q (q (w 0x8e011818c801f 0x74a016c1c30595 0x8c0ab402f835a 0x8409e813b004a) (w 0xa7c0a3802f02c2 0xb74010c07b035e 0xb416d402385ae 0xb604b8254804b)) (q (w 0xb2415882cd0041 0xde06a8020805f 0x70401740478592 0x1260e1802f858e) (w 0x5c00d40238046 0xcc021800b018e 0xaca005c06d00d2 0xba00bc0490046)))) (q (q (q (w 0x1aa00bc017038e 0x94156814500da 0xaba00dc1c3002e 0x5c0128009003a) (w 0x23401f40178036 0x70c00b8025055a 0x6e0e182b0802f 0x24163800b055d)) (q (w 0xb12005c017004a 0xb5400580178386 0x13c159400b8016 0x30c08d8004803b) (w 0x24c01880f5009a 0xac2011c07f0012 0x70c023805b0132 0x35401082f0805f))) (q (q (w 0x15c028801a8063 0x20c028403383be 0x1dc019828f0506 0x162019c1df052e) (w 0xad40508093046e 0x1c0188033013e 0x2401781e703ca 0xbe02d8065004a)) (q (w 0xadc014c1450051 0x3f2018c0650042 0x3c150805f015a 0x1dc15b828b052a) (w 0xc40ef8021052e 0x354012802f05ca 0x34a017c05b00ca 0x53c03782750272)))))))) (q (q (q (q (w 0x194014403184a6 0x1940e180310562 0xc601b80548053 0x7c14380150339) (w 0xa8405481c3015a 0x75c0f5801b001e 0x1c4039401580ca 0x3d409980390022)) (q (w 0xa8404980a9015a 0xad4149804b001e 0x7940038031002a 0xec01481df03ce) (w 0x2402d8065005e 0x1e0e0800b004a 0xb5c16e80210039 0xaa007c00b000e))) (q (q (w 0x10412880dd0356 0xf401a8001000a 0x5fc087800d0162 0xa2410880230176) (w 0x240a28027058e 0xec148807f03ae 0xacc01682d903e6 0x2c10782d7013a)) (q (w 0x9400782e1055e 0x600382f3000e 0x234051806501f5 0x400580e300ba) (w 0x1400c801a800b 0x22417040058002 0xb640298045010e 0xb6c0ab80030236)))) (q (w 0x23400980e30146 0xb5c1078001055e 0x617a800b000a 0x600082d5002e) (w 0xb8a001c2d3037e 0x6fc16340018002 0x70c0014005838a 0xc00280008007))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2457610 : (runProg 5 (evenMask 217) (s2457610,get4 s2457610 0) p2457610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h15 h28 h36 h44 h56 h59 h60 h64 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2457610 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2630,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z816 76),Z3756,(R u76 Z816 76),(R u76 Z816 76)⟩,(R Z1336 u92 92),Z1799⟩,⟨⟨(R u65 Z127 65),(R Z2802 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z968,Z4000,Z968,Z968⟩,Z1513,(R u101 Z1939 101)⟩,⟨⟨Z401,(R u121 Z2943 121),Z401,Z401⟩,⟨(R u85 Z1066 85),(R Z4084 u43 43),(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1583,(R u108 (R u76 Z2256 76) 108)⟩,⟨⟨(R u76 Z541 76),Z3209,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u56 Z1197 56),(R Z4131 u43 43),(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z1647,(R u15 Z2386 15)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2644 u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z3908 u43 43),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1340 u92 92),Z1812⟩,⟨⟨Z139,Z2850,Z139,Z139⟩,⟨Z972,(R Z4040 u43 43),Z972,Z972⟩,Z1530,(R u101 Z1996 101)⟩,⟨⟨(R u65 Z447 65),(R u121 Z2979 121),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1107 85),(R Z4105 u36 36),(R u85 Z1107 85),(R u85 Z1107 85)⟩,Z1592,(R (R u108 Z2270 108) u124 124)⟩,⟨⟨(R u108 (R u76 Z598 76) 108),(R Z3262 u123 123),(R u108 (R u76 Z598 76) 108),(R u108 (R u76 Z598 76) 108)⟩,⟨Z1216,(R Z4161 u63 63),Z1216,Z1216⟩,(R Z1655 u92 92),(R Z2430 u79 79)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2676,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,(R Z3951 u43 43),Z898,Z898⟩,(R (R Z1392 u92 92) u123 123),(R u101 Z1890 101)⟩,⟨⟨(R u76 Z185 76),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1031,(R Z4067 u36 36),Z1031,Z1031⟩,Z1539,(R u56 Z2031 56)⟩,⟨⟨(R u76 Z486 76),(R u121 Z3144 121),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u85 Z1166 85),(R Z4112 u36 36),(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2329⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z3306,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u121 Z1268 121),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 (R u85 Z2742 85) 101),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,(R Z3993 u36 36),Z924,Z924⟩,(R u85 Z1488 85),(R u101 Z1898 101)⟩,⟨⟨Z293,(R u121 Z2939 121),Z293,Z293⟩,⟨(R Z1041 u92 92),(R Z4078 u63 63),(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z1553,(R u108 Z2154 108)⟩,⟨⟨(R u76 Z499 76),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u85 Z1171 85),(R Z4125 u43 43),(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z1634,Z2342⟩,⟨⟨(R u15 Z786 15),Z3524,(R u15 Z786 15),(R u15 Z786 15)⟩,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z1758,Z2589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z820 76),Z3896,(R u76 Z820 76),(R u76 Z820 76)⟩,(R Z1337 u92 92),Z1801⟩,⟨⟨(R u65 Z128 65),(R Z2803 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,(R Z4022 u36 36),Z969,Z969⟩,Z1519,(R u101 Z1940 101)⟩,⟨⟨Z405,(R u121 Z2944 121),Z405,Z405⟩,⟨(R u85 Z1068 85),Z4086,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1584,(R u108 (R u76 Z2258 76) 108)⟩,⟨⟨(R u76 Z546 76),Z3252,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u56 Z1200 56),(R (R Z4132 u43 43) u63 63),(R u56 Z1200 56),(R u56 Z1200 56)⟩,Z1648,(R u15 Z2391 15)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2646 u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z3916,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R (R Z1389 u92 92) u123 123),Z1813⟩,⟨⟨(R u76 Z175 76),(R Z2855 u120 120),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z980,(R Z4052 u27 27),Z980,Z980⟩,Z1533,Z2011⟩,⟨⟨Z455,(R u121 Z2981 121),Z455,Z455⟩,⟨(R u85 Z1109 85),(R (R Z4107 u36 36) u51 51),(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1597,(R u101 Z2304 101)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z3263 u123 123),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1219,(R Z1657 u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2683,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,Z3952,Z920,Z920⟩,(R Z1393 u123 123),(R u101 Z1891 101)⟩,⟨⟨(R u76 Z187 76),(R u121 Z2931 121),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1036 u92 92),(R Z4069 u43 43),(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1540,(R u121 Z2100 121)⟩,⟨⟨(R u76 Z488 76),Z3158,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u85 Z1167 85),(R (R Z4113 u36 36) u63 63),(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2330⟩,⟨⟨Z718,(R (R Z3311 u120 120) u124 124),Z718,Z718⟩,(R u121 Z1271 121),(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121)⟩⟩,⟨⟨⟨Z87,(R u101 (R u85 Z2745 85) 101),Z87,Z87⟩,⟨Z927,(R Z3994 u36 36),Z927,Z927⟩,Z1500,(R u101 Z1901 101)⟩,⟨⟨(R Z297 u69 69),(R u121 Z2940 121),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4079 u36 36),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u15 Z1556 15),Z2168⟩,⟨⟨(R u76 Z501 76),Z3193,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1180,(R (R Z4126 u43 43) u51 51),Z1180,Z1180⟩,Z1635,Z2345⟩,⟨⟨(R u15 Z787 15),Z3525,(R u15 Z787 15),(R u15 Z787 15)⟩,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z1760,Z2591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2641 u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z822 76),Z3903,(R u76 Z822 76),(R u76 Z822 76)⟩,(R Z1338 u92 92),Z1808⟩,⟨⟨(R u65 Z129 65),Z2806,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z970,(R Z4024 u43 43),Z970,Z970⟩,Z1527,(R u101 Z1988 101)⟩,⟨⟨(R u65 Z434 65),(R (R u121 Z2945 121) u123 123),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z4103 u36 36),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1586,(R u108 (R u76 Z2264 76) 108)⟩,⟨⟨(R u76 Z548 76),(R Z3259 u123 123),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u56 Z1201 56),Z4139,(R u56 Z1201 56),(R u56 Z1201 56)⟩,(R Z1653 u92 92),Z2420⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u60 (R u56 Z2658 56) 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z3945 u27 27),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R Z1390 u92 92) u123 123),(R u37 (R Z1888 u5 5) 37)⟩,⟨⟨(R u76 Z178 76),(R Z2856 u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z982,(R (R Z4053 u27 27) u36 36),Z982,Z982⟩,Z1537,(R u56 Z2019 56)⟩,⟨⟨Z459,(R u121 Z2982 121),Z459,Z459⟩,⟨(R u85 Z1111 85),(R Z4108 u36 36),(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R Z1603 u79 79),(R u101 Z2311 101)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z3293,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,Z1222,(R Z1658 u92 92),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z2694 u120 120) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z921,Z3959,Z921,Z921⟩,(R u85 Z1475 85),(R u101 Z1892 101)⟩,⟨⟨Z284,(R u121 Z2932 121),Z284,Z284⟩,⟨(R Z1039 u92 92),Z4070,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1541,(R u121 Z2102 121)⟩,⟨⟨Z495,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z495,Z495⟩,⟨(R u85 Z1168 85),(R Z4114 u43 43),(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2340⟩,⟨⟨Z777,(R (R Z3316 u120 120) u124 124),Z777,Z777⟩,(R u121 Z1274 121),(R u101 (R u65 Z1704 65) 101),Z2537⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u101 (R u85 Z2746 85) 101),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z929,(R Z3997 u43 43),Z929,Z929⟩,Z1501,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u121 Z2941 121),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,⟨(R u85 Z1060 85),(R Z4080 u36 36),(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u15 Z1561 15),(R Z2222 u123 123)⟩,⟨⟨Z504,Z3206,Z504,Z504⟩,⟨Z1182,(R Z4127 u43 43),Z1182,Z1182⟩,Z1642,Z2379⟩,⟨⟨(R u76 Z814 76),Z3668,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1319,Z1761,Z2621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2642 u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z3906 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1339,Z1811⟩,⟨⟨(R u65 Z130 65),Z2849,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z971,(R Z4038 u36 36),Z971,Z971⟩,Z1529,(R u101 Z1995 101)⟩,⟨⟨(R u65 Z441 65),(R u121 Z2977 121),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1103 85),(R (R Z4104 u36 36) u43 43),(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1588,(R u108 (R u76 Z2267 76) 108)⟩,⟨⟨(R Z564 u79 79),(R Z3260 u123 123),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1213,(R Z4140 u63 63),Z1213,Z1213⟩,(R Z1654 u92 92),Z2425⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u60 (R u56 Z2665 56) 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,Z3946,Z883,Z883⟩,(R (R Z1391 u92 92) u123 123),(R u101 Z1889 101)⟩,⟨⟨(R u76 Z181 76),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1028,(R (R Z4055 u27 27) u43 43),Z1028,Z1028⟩,Z1538,(R u56 Z2025 56)⟩,⟨⟨Z478,(R u121 Z3132 121),Z478,Z478⟩,⟨(R u85 Z1159 85),(R Z4109 u36 36),(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z1606,(R u101 Z2317 101)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z3294,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u121 Z1265 121),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 (R u85 Z2736 85) 101),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z923,(R Z3986 u27 27),Z923,Z923⟩,(R u85 Z1482 85),(R u101 Z1894 101)⟩,⟨⟨Z285,(R u121 Z2934 121),Z285,Z285⟩,⟨(R Z1040 u92 92),Z4077,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1542,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨(R u76 Z496 76),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u85 Z1170 85),(R Z4124 u43 43),(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2341⟩,⟨⟨(R u15 Z781 15),Z3328,(R u15 Z781 15),(R u15 Z781 15)⟩,(R u121 Z1277 121),Z1757,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u56 Z2764 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z932,(R Z3998 u43 43),Z932,Z932⟩,Z1511,(R u101 Z1937 101)⟩,⟨⟨Z400,(R u121 Z2942 121),Z400,Z400⟩,⟨(R u85 Z1062 85),(R Z4083 u43 43),(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1580,(R u108 (R u76 Z2253 76) 108)⟩,⟨⟨Z505,Z3207,Z505,Z505⟩,⟨(R u56 Z1191 56),(R Z4128 u43 43),(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z1646,Z2382⟩,⟨⟨(R u76 Z815 76),Z3670,(R u76 Z815 76),(R u76 Z815 76)⟩,(R Z1335 u92 92),Z1797,Z2626⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2457610 ok2457610)
