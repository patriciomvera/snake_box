import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2634834 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 92919941079177) (lf 1540282755446358038) (lf 3227941)) (node (lf 7674638256168252850316) (lf 11879653521) (lf 122609976598687) (lf 3375481)) (node (lf 88520954929301) (lf 106115557187765) (lf 16040911023) (lf 1376296)) (node (lf 53328528777233) (lf 56630687883271) (lf 138555311210682) (lf 53328528777233))) (node (node (lf 13221666949) (lf 7315267629) (lf 123159866687640) (lf 3359031)) (node (lf 29138736029701) (lf 1387141674136125476) (lf 1859683) (lf 3408255)) (node (lf 87421711769747) (lf 9298023808194401632412) (lf 679987) (lf 138550679928886)) (node (lf 123708011454623) (lf 7315497029) (lf 210014909087806) (lf 123708011454623))) (node (node (lf 7305658333200028598407) (lf 3288719375) (lf 68725987057693) (lf 3490121)) (node (lf 47830836387863) (lf 11437260579116744491030) (lf 1108016365720846534) (lf 86871619387416)) (node (lf 8117414157133615939732) (lf 106115691307167) (lf 1728691) (lf 138552827412566)) (node (lf 95119098552453) (lf 7449862223) (lf 3195139) (lf 95119098552453))) (node (node (lf 756688309476966532) (lf 35737416572945) (lf 53332690001999) (lf 3408225)) (node (lf 100615582834823) (lf 16845889723) (lf 1941613) (lf 123155772080156)) (node (lf 8191210140077751713934) (lf 141300197728417) (lf 141303956283609) (lf 8191210140077751713934)) (node (lf 100617059377319) (lf 6510223377) (lf 3326231) (lf 100617059377319)))) (node (node (node (lf 1089541) (lf 92919873962120) (lf 119311441649815) (lf 3424553)) (node (lf 82814444134824463330082835) (lf 3959857203) (lf 53332690051153) (lf 3506553)) (node (lf 88520954912905) (lf 139100906021045) (lf 16040960209) (lf 126455112319016)) (node (lf 53330676293657) (lf 126458200178887) (lf 1711436586065559612) (lf 53330676293657))) (node (node (lf 1543626759) (lf 12685025453) (lf 6376087579) (lf 3522871)) (node (lf 99516071190675) (lf 103915996881045) (lf 7315693605) (lf 83572547584016)) (node (lf 102815008776339) (lf 4362592303) (lf 2007267) (lf 126456722931776)) (node (lf 123708011454621) (lf 14832738501) (lf 17249050873) (lf 123708011454621))) (node (node (lf 22541666164741) (lf 7449600047) (lf 139103322218715) (lf 3260747)) (node (lf 47830836371475) (lf 1107989974220161190) (lf 1108016365720617126) (lf 1245208)) (node (lf 1302559) (lf 864796144299327646) (lf 16712114357) (lf 138553498501216)) (node (lf 125905424130181) (lf 16040730831) (lf 3260675) (lf 125905424130181))) (node (node (lf 918828891648401540) (lf 11879702697) (lf 53332689936415) (lf 3539297)) (node (lf 118208171532435) (lf 1548349) (lf 15906676941) (lf 92369580261406)) (node (lf 35736342749213) (lf 9445602264933595480224) (lf 136905708437720) (lf 35736342749213)) (node (lf 127005875314855) (lf 15101206733) (lf 3490073) (lf 127005875314855)))) (node (node (node (lf 2483200005) (lf 163831125229612) (lf 9076770979996205891734) (lf 3309867)) (node (lf 14161207443) (lf 12282405043) (lf 1585320401457250336) (lf 3375485)) (node (lf 972865490711134356) (lf 139101174472885) (lf 140753462198480) (lf 123157382692916)) (node (lf 88521357631633) (lf 181425459019852) (lf 139104127525053) (lf 88521357631633))) (node (node (lf 10134560903) (lf 15906218149) (lf 14967070875) (lf 3375425)) (node (lf 99516071190661) (lf 1098977826827436180) (lf 1099004218327990436) (lf 105562780467216)) (node (lf 33537319477275) (lf 4228309039) (lf 2023651) (lf 1835104)) (node (lf 1351717) (lf 14832738445) (lf 17249050817) (lf 1351717))) (node (node (lf 84122371432583) (lf 11745419407) (lf 123709890863261) (lf 3359063)) (node (lf 47832446984199) (lf 9076653868811560468630) (lf 6913040425) (lf 126454038577176)) (node (lf 86441664369572614550798350) (lf 1581121) (lf 16712130791) (lf 136354877866086)) (node (lf 810742502202318980) (lf 16040845519) (lf 3416479) (lf 810742502202318980))) (node (node (lf 113810124972175) (lf 106114751766697) (lf 6376054863) (lf 3309933)) (node (lf 118209782210711) (lf 35738221977645) (lf 139104127590605) (lf 1294366)) (node (lf 53328528793625) (lf 125907840311429) (lf 1024123) (lf 53328528793625)) (node (lf 127005875298439) (lf 1728595) (lf 3293467) (lf 127005875298439)))) (node (node (node (lf 13221568645) (lf 12483674284) (lf 123709622509721) (lf 3391797)) (node (lf 1220629) (lf 12282388627) (lf 9445746397716005191840) (lf 3506557)) (node (lf 10404368998033204142098) (lf 103915996946589) (lf 140753461969072) (lf 123157516910646)) (node (lf 106113677910169) (lf 14631420108) (lf 9445872513899808129212) (lf 106113677910169))) (node (node (lf 13355835527) (lf 8707709976289488437388) (lf 68725987057755) (lf 3522881)) (node (lf 1237015) (lf 1396149973036711974) (lf 7449927751) (lf 125353990062096)) (node (lf 85837127663781805736230924) (lf 106115691405495) (lf 2056403) (lf 2064508)) (node (lf 55528894341157) (lf 6376005711) (lf 141303956119745) (lf 55528894341157))) (node (node (lf 92918464454789) (lf 8781505959783715618958) (lf 1135030266232520860) (lf 3277149)) (node (lf 118207768879251) (lf 94905178124558541550665754) (lf 991333) (lf 92369446043676)) (node (lf 7010483411371519295630) (lf 1441187619047604256) (lf 16577781943) (lf 7010483411371519295630)) (node (lf 30239724216359) (lf 1712209) (lf 3383707) (lf 30239724216359))) (node (node (lf 1187857) (lf 12953460909) (lf 123710025195679) (lf 3342703)) (node (lf 1261025489527685140) (lf 68723839311901) (lf 7449927759) (lf 126454441230366)) (node (lf 18143888220177) (lf 6912925767) (lf 1007675) (lf 18143888220177)) (node (lf 1384489) (lf 14430134419) (lf 3522847) (lf 1384489))))) (node (node (node (node (lf 1106053) (lf 792726454291169416) (lf 1540278906820018198) (lf 3309861)) (node (lf 7674638256168252850312) (lf 12953460881) (lf 1008928926708973774) (lf 3408249)) (node (lf 119307280507029) (lf 106115557187741) (lf 16040714415) (lf 117659019165736)) (node (lf 53330676293661) (lf 127008023109831) (lf 2072701) (lf 53330676293661))) (node (node (lf 13221798021) (lf 7315234853) (lf 136354006220952) (lf 3408183)) (node (lf 29139004465157) (lf 1387141674136125460) (lf 194620404039779) (lf 3441023)) (node (lf 102815008792731) (lf 1564735) (lf 1666398938913718322) (lf 1572928)) (node (lf 88521223381137) (lf 7315628109) (lf 210014908956734) (lf 88521223381137))) (node (node (lf 1122313) (lf 7449485359) (lf 68725718491165) (lf 3162443)) (node (lf 30238247673863) (lf 105015642841255) (lf 1108016365720846502) (lf 92369177608216)) (node (lf 8117414157133615939724) (lf 105015911309471) (lf 9224480056518695862450) (lf 125359358771296)) (node (lf 125905692598437) (lf 7449731087) (lf 3219847) (lf 125905692598437))) (node (node (lf 86321394720901) (lf 11215841098488869093392) (lf 6510338135) (lf 3440993)) (node (lf 118207768879239) (lf 12550824091) (lf 68726792429645) (lf 125354795368476)) (node (lf 1318945) (lf 869299194305052832) (lf 1153058410315284696) (lf 1318945)) (node (lf 96218610196615) (lf 15101206735) (lf 3375385) (lf 96218610196615)))) (node (node (node (lf 872488965) (lf 96768366002312) (lf 9076798002144061571270) (lf 3162411)) (node (lf 10134659219) (lf 3557187603) (lf 53332690051105) (lf 3539321)) (node (lf 119307817394325) (lf 139100906021021) (lf 16040960177) (lf 138549740404776)) (node (lf 53330676293649) (lf 117661570228358) (lf 14020088513050138345532) (lf 53330676293649))) (node (node (lf 2617434119) (lf 15906250925) (lf 8255135771) (lf 3391803)) (node (lf 99516339626131) (lf 846776247694688404) (lf 1099008066820260036) (lf 85771570872336)) (node (lf 120407194820755) (lf 4362592287) (lf 2007251) (lf 136352327729216)) (node (lf 106113677861009) (lf 15906480325) (lf 141304224751841) (lf 106113677861009))) (node (node (lf 1677795333) (lf 11879702695) (lf 123709890977949) (lf 3293515)) (node (lf 47832446984211) (lf 1107989974220161174) (lf 9076870067985174806694) (lf 117657945423896)) (node (lf 34636831121435) (lf 864796144299262110) (lf 16980549861) (lf 126459138850916)) (node (lf 99517413499013) (lf 14966972615) (lf 3293443) (lf 99517413499013))) (node (node (lf 918828892453707908) (lf 106114751783057) (lf 6510338079) (lf 3342691)) (node (lf 118209782145171) (lf 68723839311931) (lf 15906676909) (lf 98966650126366)) (node (lf 53328528793629) (lf 1153027620231053472) (lf 140754200477912) (lf 53328528793629)) (node (lf 127004935774343) (lf 123709085556881) (lf 3522841) (lf 127004935774343)))) (node (node (node (lf 9463472261) (lf 1433773) (lf 9076798002144061472918) (lf 3326251)) (node (lf 12013756563) (lf 12550840499) (lf 1585320401323032608) (lf 3391869)) (node (lf 972861642219094152) (lf 106115557073053) (lf 140753462198448) (lf 136351522422836)) (node (lf 106113677910173) (lf 1695949) (lf 9445872513900345131228) (lf 106113677910173))) (node (node (lf 11208302727) (lf 12684992653) (lf 14698569883) (lf 3408193)) (node (lf 99516339626117) (lf 9002857884217955877012) (lf 9003074083391570215076) (lf 1179664)) (node (lf 51129237069845) (lf 4228309023) (lf 2023635) (lf 1867876)) (node (lf 29140078370853) (lf 15906480269) (lf 141304224555201) (lf 29140078370853))) (node (node (lf 92918464454791) (lf 16040452263) (lf 139103322218653) (lf 3424599)) (node (lf 84023517546408279781031942) (lf 1531963) (lf 991335) (lf 136349643374616)) (node (lf 86441664369572614550765582) (lf 1441187619047702576) (lf 16712130775) (lf 138553901154406)) (node (lf 1026915284316102788) (lf 14966972559) (lf 3449251) (lf 1026915284316102788))) (node (node (lf 113810124955783) (lf 97318390276241) (lf 6376054815) (lf 3211631)) (node (lf 118209782145159) (lf 35738221977629) (lf 139104127590573) (lf 117658348077086)) (node (lf 35736342749201) (lf 13691822212) (lf 8389615707) (lf 35736342749201)) (node (lf 819750800968704134) (lf 6107619411) (lf 3326235) (lf 819750800968704134)))) (node (node (node (lf 11074117765) (lf 1417261) (lf 136903762043033) (lf 3424565)) (node (lf 29138736029715) (lf 12550824083) (lf 9445746397716005126304) (lf 3539325)) (node (lf 10404369013426501156891) (lf 139100905971885) (lf 140753327751344) (lf 125356540198966)) (node (lf 123705863954585) (lf 6241787981) (lf 9335178535360133824700) (lf 123705863954585))) (node (node (lf 11208417415) (lf 1433647) (lf 68725718605853) (lf 3547567)) (node (lf 30238247673875) (lf 1396149973036711958) (lf 61029808136231) (lf 126453501706256)) (node (lf 88521223397525) (lf 106115691405471) (lf 2056371) (lf 123159664394326)) (node (lf 55528894275589) (lf 7449747535) (lf 17248821441) (lf 55528894275589))) (node (node (lf 92919001325701) (lf 1450033) (lf 1135030266232406172) (lf 3293533)) (node (lf 87421443301511) (lf 12819341499) (lf 8120999977) (lf 100066027552796)) (node (lf 8191075032088930599054) (lf 1441187618913386528) (lf 16577650871) (lf 8191075032088930599054)) (node (lf 30239321546759) (lf 6510223439) (lf 3358995) (lf 30239321546759))) (node (node (lf 6493974569610265067656) (lf 11879686289) (lf 123710025162959) (lf 3391859)) (node (lf 1261021641035644936) (lf 33538661785629) (lf 7449927727) (lf 136350046027806)) (node (lf 35736342732825) (lf 5839052807) (lf 16980599003) (lf 35736342732825)) (node (lf 26940786663461) (lf 119861130453138) (lf 3293473) (lf 26940786663461))))) (node (node (node (node (lf 1204359) (lf 96768366002340) (lf 1540282755446259734) (lf 3211559)) (node (lf 7674638256168252833928) (lf 1466419) (lf 1008928926708908190) (lf 3424633)) (node (lf 88520954929289) (lf 139101174472891) (lf 131407076245678) (lf 123156577386536)) (node (lf 35736342700049) (lf 127007486173319) (lf 1711436586065690716) (lf 35736342700049))) (node (node (lf 1105927) (lf 7315365933) (lf 136354476007576) (lf 3424567)) (node (lf 10182728842672787832836) (lf 1387137825643986964) (lf 15504023779) (lf 3506559)) (node (lf 120407194837147) (lf 4362592315) (lf 2023669) (lf 123158187999296)) (node (lf 106113677893785) (lf 14027432133) (lf 210014103650366) (lf 106113677893785))) (node (node (lf 22541666164743) (lf 4228243495) (lf 12839366271999406604316) (lf 3195211)) (node (lf 47830433718279) (lf 135802505322663) (lf 1071983720075411622) (lf 100065759117336)) (node (lf 8117414155484147122316) (lf 105015642808479) (lf 16980582645) (lf 126458870415456)) (node (lf 99517145063557) (lf 100949364644900102929432590) (lf 3227907) (lf 99517145063557))) (node (node (lf 95118293082253) (lf 106114751783081) (lf 53332690001951) (lf 3490145)) (node (lf 118209782161559) (lf 16845856923) (lf 1639370194458083372) (lf 126454307012636)) (node (lf 18144022470681) (lf 1153027620231151792) (lf 140754200477940) (lf 18144022470681)) (node (lf 127005338443943) (lf 123709085573265) (lf 3408153) (lf 127005338443943)))) (node (node (node (lf 1409359877) (lf 96768365985928) (lf 8191327264458147414166) (lf 3195179)) (node (lf 10403094675) (lf 3959873587) (lf 1585320401457348688) (lf 3187075)) (node (lf 119307817394313) (lf 106115557138605) (lf 17248936113) (lf 105565196386356)) (node (lf 87046201075363972919820304) (lf 126457663250566) (lf 1711436585126035516) (lf 87046201075363972919820304))) (node (node (lf 4765048839) (lf 12684992677) (lf 14832853147) (lf 3211583)) (node (lf 86321931657349) (lf 1098981675319574692) (lf 1099008066820260004) (lf 86871082516496)) (node (lf 981886983818403986) (lf 4228341815) (lf 2007219) (lf 138551351017536)) (node (lf 123708011454617) (lf 13758931085) (lf 141304224751809) (lf 123708011454617))) (node (node (lf 1677860873) (lf 12819243183) (lf 139103053766813) (lf 3342667)) (node (lf 47830836371463) (lf 1107986125593821334) (lf 8121016421) (lf 123155503644696)) (node (lf 52231030431771) (lf 864796144030826654) (lf 16980549813) (lf 136354743648356)) (node (lf 125906229502117) (lf 16040714439) (lf 3326211) (lf 125906229502117))) (node (node (lf 87420906365063) (lf 12953460911) (lf 6376087639) (lf 3178861)) (node (lf 100615985488007) (lf 33539064504349) (lf 16980484301) (lf 100066161770526)) (node (lf 18144022437905) (lf 1153027620096835744) (lf 140754200461528) (lf 18144022437905)) (node (lf 127005875364007) (lf 14027432081) (lf 3195163) (lf 127005875364007)))) (node (node (node (lf 10000343173) (lf 1532077) (lf 9076798001593970114710) (lf 3211569)) (node (lf 14161240211) (lf 12148170899) (lf 123709890961569) (lf 3416479)) (node (lf 972865490711134344) (lf 139101174472877) (lf 130857723101360) (lf 105565330604086)) (node (lf 123705863954589) (lf 1794253) (lf 9445872513900345131196) (lf 123705863954589))) (node (node (lf 13355786375) (lf 15906349229) (lf 9224371956933029675162) (lf 3440961)) (node (lf 702645114753925252) (lf 1098981675319459988) (lf 1099008066820014244) (lf 117657408552976)) (node (lf 33537319477269) (lf 4228243487) (lf 2023603) (lf 1884262)) (node (lf 29139809902597) (lf 1695823) (lf 17249018081) (lf 29139809902597))) (node (node (lf 92919001325703) (lf 16040583343) (lf 139103053652125) (lf 3490135)) (node (lf 87421443301523) (lf 4228358203) (lf 8121016361) (lf 138548666662936)) (node (lf 122608365609119) (lf 1441187619047702560) (lf 16712130743) (lf 138555109113976)) (node (lf 1026919682631049348) (lf 16040714383) (lf 3514795) (lf 1026919682631049348))) (node (node (lf 927837190414786694) (lf 11879686313) (lf 6375989279) (lf 3244399)) (node (lf 1253401) (lf 68723839311925) (lf 1135037413527748780) (lf 123155906297886)) (node (lf 53328528793617) (lf 1630279) (lf 8389615675) (lf 53328528793617)) (node (lf 1035923583082487942) (lf 5839151123) (lf 3490077) (lf 1035923583082487942)))) (node (node (node (lf 13221601413) (lf 3288703013) (lf 136904298930329) (lf 3506485)) (node (lf 29139004465171) (lf 837769598330101906) (lf 9445746397715736690848) (lf 3359103)) (node (lf 10404369013426366930962) (lf 139100905971869) (lf 1007699) (lf 126456051843126)) (node (lf 106113677910161) (lf 7315529805) (lf 9445872510601273245884) (lf 106113677910161))) (node (node (lf 13355901063) (lf 3288719399) (lf 68725987057741) (lf 3227973)) (node (lf 47830433718291) (lf 1396146124410372118) (lf 127008828350631) (lf 136349106503696)) (node (lf 86322065875085) (lf 106115691372719) (lf 1859795) (lf 125358687682646)) (node (lf 10773348923201055662084) (lf 7449731143) (lf 3162371) (lf 10773348923201055662084))) (node (node (lf 92919001391241) (lf 35737416622121) (lf 1826911) (lf 3318163)) (node (lf 100615985504407) (lf 16845873339) (lf 827433) (lf 1277980)) (node (lf 8191210140627843104918) (lf 106115691323553) (lf 2039929) (lf 8191210140627843104918)) (node (lf 56628540153895) (lf 6510223437) (lf 3490067) (lf 56628540153895))) (node (node (lf 7674566190327676371080) (lf 106114751733905) (lf 123710025162911) (lf 3424627)) (node (lf 1261025489527685128) (lf 68723570810925) (lf 1648378493358686254) (lf 98967321215016)) (node (lf 53328528777241) (lf 6912794631) (lf 16980598971) (lf 53328528777241)) (node (lf 22542605918217) (lf 1761367) (lf 3178789) (lf 22542605918217))))) (node (node (node (node (lf 9798992004) (lf 792726454291169416) (lf 119311441748167) (lf 3309863)) (node (lf 1812127763) (lf 3691421747) (lf 1843297) (lf 3449251)) (node (lf 119307817394327) (lf 103916399665309) (lf 17248936173) (lf 125355600674856)) (node (lf 53328528744465) (lf 127008023044231) (lf 1711436586065690684) (lf 53328528744465))) (node (node (lf 1543577607) (lf 11879686309) (lf 6376104027) (lf 3506487)) (node (lf 86321931657363) (lf 1387141674136010772) (lf 1876069) (lf 3539327)) (node (lf 102814874558611) (lf 4362592311) (lf 2056437) (lf 125357211287616)) (node (lf 123705863938201) (lf 14832771277) (lf 1720442135247568958) (lf 123705863938201))) (node (node (lf 1677795335) (lf 7449468967) (lf 12839492372788972978204) (lf 3244363)) (node (lf 47832447000599) (lf 855784546461073558) (lf 1108012517094375590) (lf 105563317338136)) (node (lf 8117414157133615890572) (lf 864796144299327662) (lf 16712114405) (lf 136354475212896)) (node (lf 125906229469349) (lf 14027448519) (lf 3252619) (lf 125906229469349))) (node (node (lf 112710479126669) (lf 97318524493969) (lf 6510338127) (lf 3514795)) (node (lf 100615985488019) (lf 9224227824150620029082) (lf 16980484325) (lf 136349911810076)) (node (lf 18144022470673) (lf 1153027620231151776) (lf 1153058410315284696) (lf 18144022470673)) (node (lf 100616656707719) (lf 14027448465) (lf 3424537) (lf 100616656707719)))) (node (node (node (lf 2483101701) (lf 385069) (lf 9076798002144061571222) (lf 3244331)) (node (lf 14161191059) (lf 3691405331) (lf 1585320401457348640) (lf 3219847)) (node (lf 720660063086346376) (lf 106115557138589) (lf 16040730801) (lf 1474612)) (node (lf 88521357631641) (lf 1477224662940811272) (lf 141304224522429) (lf 88521357631641))) (node (node (lf 9597689991) (lf 11611185293) (lf 14967070931) (lf 3350935)) (node (lf 99516339658901) (lf 1098981675319574676) (lf 1062975421309026468) (lf 92368640737296)) (node (lf 1286173) (lf 4228341791) (lf 2056439) (lf 1753174)) (node (lf 123708011454609) (lf 15906611405) (lf 17249050849) (lf 123708011454609))) (node (node (lf 2751668233) (lf 12819226791) (lf 139103322218701) (lf 3359055)) (node (lf 47832447049751) (lf 1107989974220062870) (lf 843877) (lf 125354526933016)) (node (lf 86441664369572614550798358) (lf 860289795624386718) (lf 16443547829) (lf 138553766936676)) (node (lf 125906229436549) (lf 13893165199) (lf 3350935) (lf 125906229436549))) (node (node (lf 96217938927759) (lf 11879702673) (lf 52232909938719) (lf 3195245)) (node (lf 118208171532423) (lf 68723570860085) (lf 16980484269) (lf 105563719991326)) (node (lf 35736342749209) (lf 1459221259950268420) (lf 2056315) (lf 35736342749209)) (node (lf 127005338427527) (lf 15101206673) (lf 3277083) (lf 127005338427527)))) (node (node (node (lf 11074084997) (lf 1532079) (lf 136904298930391) (lf 3375413)) (node (lf 7748434236364146507923) (lf 12550856883) (lf 123709622460577) (lf 3441021)) (node (lf 972865490711117960) (lf 139101174472861) (lf 1153052362329948336) (lf 1490998)) (node (lf 88521357598865) (lf 1794255) (lf 9445872513900345000124) (lf 88521357598865))) (node (node (lf 11208351879) (lf 15906218125) (lf 1810525) (lf 3506497)) (node (lf 810733704834072708) (lf 1499191) (lf 1892455) (lf 123154966773776)) (node (lf 85837127663781805736280084) (lf 96111964126363120197550110) (lf 2056419) (lf 2031736)) (node (lf 55528894308389) (lf 5436465223) (lf 17249018049) (lf 55528894308389))) (node (node (lf 84122371432581) (lf 16040452239) (lf 1135030266232520908) (lf 3178845)) (node (lf 100615582834835) (lf 8254873627) (lf 843817) (lf 86871887822876)) (node (lf 87421577519247) (lf 11806208975238779502624) (lf 16577781975) (lf 87421577519247)) (node (lf 1368103) (lf 8781650092566125265038) (lf 3547567) (lf 1368103))) (node (node (lf 927837191354310790) (lf 106114751766673) (lf 123710025195735) (lf 3285391)) (node (lf 18143619768341) (lf 68723839311917) (lf 1957999) (lf 125354929586206)) (node (lf 53330676293663) (lf 5839118407) (lf 1007707) (lf 53330676293663)) (node (lf 1035927981531652230) (lf 14698602707) (lf 3359007) (lf 1035927981531652230)))) (node (node (node (lf 11074183301) (lf 4094042157) (lf 136354476007638) (lf 3522869)) (node (lf 29139004497941) (lf 1482805) (lf 9445746396616225063072) (lf 3383707)) (node (lf 10404369013426501148690) (lf 139100905906333) (lf 1007667) (lf 136351656640566)) (node (lf 123705863954577) (lf 6241755205) (lf 210014909087838) (lf 123705863954577))) (node (node (lf 13356032135) (lf 4228259887) (lf 53332555702301) (lf 3424585)) (node (lf 30238650343447) (lf 1396149973036613654) (lf 131407143297191) (lf 85772107743256)) (node (lf 6936696433977169445004) (lf 106115691372703) (lf 1859763) (lf 126458199326806)) (node (lf 99517413531813) (lf 5302181903) (lf 3187075) (lf 99517413531813))) (node (node (lf 684626317392527492) (lf 35737416605737) (lf 6510338139) (lf 3375457)) (node (lf 118208171548823) (lf 12819325083) (lf 991273) (lf 117658213859356)) (node (lf 8191210140627843072142) (lf 141300197744801) (lf 3080313) (lf 8191210140627843072142)) (node (lf 10847144907794660253702) (lf 5436448785) (lf 3178773) (lf 10847144907794660253702))) (node (node (lf 7674638247921714299016) (lf 12953460905) (lf 123710025097375) (lf 3252619)) (node (lf 1261025489527668744) (lf 68723570810909) (lf 16040911055) (lf 105564391079976)) (node (lf 35736342732817) (lf 56630687948871) (lf 16846119099) (lf 35736342732817)) (node (lf 10920688686960707141640) (lf 1540282755446358086) (lf 3195173) (lf 10920688686960707141640))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xffa3abc37907fd 0xb3a3acc37f08c2 0xad2163c2c70a6a 0xc64155c2ab0a5a) (w 0xb2a167c0b30396 0x714155475b8522 0x15c42d1475d8166 0x168a3b0c3330ebf)) (q (w 0x194420247638a3a 0x1d9607e85e30bb2 0x16662ce85270b31 0xaba2cec4650809) (w 0x1a7c3284767861e 0x1dae34f86208ed3 0x3e415d876d8bc6 0x11ac3b0476f850e))) (q (q (w 0x1dce34a86928ee3 0xea40a246618cc2 0x1240004775875a 0x14a425a4045808a) (w 0x76415c4049895e 0x183c0de82110662 0x17142df85c70bfa 0x130a257c0010b7a)) (q (w 0xaea25ac5350a7e 0x1a8c31385a30a3e 0x194c32a85d30baa 0x11fc23c83988bfb) (w 0x1de629084008eef 0x1dee06782870575 0x1df605480b1000d 0x1a443bfc69f0d39)))) (q (q (q (w 0x1e0e2c485a30f03 0x1e1609080ab027d 0x1e1e06a80db000d 0x103620685330825) (w 0xbcc209c09f0545 0x3042ce47898a42 0x176434e85a48b3b 0x1ce427387328f17)) (q (w 0x1e3e29785928f1b 0x8623c8c19b0229 0x45219dc33b0682 0x1a7c34043418332) (w 0x18ca3c9c55f0d3a 0x14942b547958d2a 0x1a3c322456d8ada 0x1e6634f865e8f2f))) (q (q (w 0x1e76248879b8d3a 0x168a3cfc5450ac5 0x1e8631885d90d3a 0x185a30dc6870c35) (w 0x1a142af47a38ed6 0x1e6432847a58ba6 0x19923d3c3ff0f33 0x1eae31b87a98cce)) (q (w 0x1e5430c47ad8922 0x10ac16b811e8f5f 0xb5e2b8859e823f 0xffc215c51d0b3d) (w 0x1ece3d286628f63 0x16823dac79d0b45 0xc9c2d147b78ae2 0x18c23ddc5710f73))))) (q (q (q (q (w 0x1a0c2af47bd8d3e 0x1e9431a47bf8ba2 0x1d0a3e0c3590f4b 0x1a3c2f647c3899a) (w 0x176431883588bdb 0x69436b47c58d3a 0x1f263b586308f8f 0x8623e5c535055d)) (q (w 0x1efc30c47cd84e2 0x56a3dfc287054a 0x15542b447cf831e 0x1f4e27385988fa3) (w 0x1cda2fac5d50be9 0x153438747d58a8a 0x184432e864a8faf 0x159a3ecc2110722))) (q (q (w 0x79c16647db8aa6 0x1f7e2aa85668fbb 0x1ec23f0c295055d 0xaaa1dfc3bf0786) (w 0xc442cb43c3837e 0x173c30947b18a9a 0x1a5434146138422 0x1d8c1ff47e38c32)) (q (w 0x1f9e0f382c68fcb 0x165a020c1e70081 0x8623f4c31d0a9a 0x2bc38747eb8afa) (w 0xaba3f7c6dd0fdb 0x173c2f047f18522 0x1fce11382188bc3 0x16623fac6950c31)))) (q (q (q (w 0x121222ac45509da 0x156426447f78862 0x78416347f983d2 0x1ef63de869c8ff7) (w 0x8323e2c7c50b49 0x1c8a3fec271037e 0x8323ffc731035a 0x1a1c342480184fe)) (q (w 0x11f420648038c6a 0x201e2bb85a2900b 0x842404c51f0b45 0x7ac10546118c22) (w 0x20362dd85189017 0x1002407c52d0b25 0x36400348118ec6 0x110409c481381c6))) (q (q (w 0x38406b80068273 0x205e13f820a902b 0x20660d2831706d9 0x1a5a3e4c7c906a9) (w 0xbfc2c482a30c36 0x1a5a30dc09f0882 0xc9c1aa481b8d0e 0x18642e88633103b)) (q (w 0x208614382a3103f 0x1622411c4410b11 0x15c42c348258ae2 0x207e40f82a0904f) (w 0x1452414c4ad0e65 0x1dac348482b89ea 0x15c419385890572 0x1e0e2b88782905b)))))) (q (q (q (q (q (w 0x1c8a417c3270571 0x29c00348318b6e 0x20d60888833815a 0x1f2619387c90571) (w 0x60c1798837850e 0x1e563ca86929073 0x2b408b483b86aa 0xf2c2188482907b)) (q (w 0x150a41fc15f02b2 0x118c1ff457f8afe 0x210e0bb86c09083 0x13f41c887970ce5) (w 0x1a8c32a87e48f2f 0x189431385d30baa 0x175619384630572 0x1a8c3f2c6870ca5))) (q (q (w 0x147c29087b907fe 0x18fa2eac4630baa 0x1a1c312463f8d0e 0x168c15c86258d46) (w 0xcbc19a8210908b 0x183c33f85c4908f 0xc6c10c48498002 0xb842c0484b8612)) (q (w 0x213614c85430596 0x150c04b82e50b01 0x19842c4484f852a 0xa82428c4930cc3) (w 0xa441584853850e 0x215e14382b890ab 0xc2e185831f0431 0x1ed218fc79b0b45)))) (q (q (q (w 0x17323dac32b08d6 0x8b410c45cd8b9e 0x1d6c15882af0686 0x2ac00345cf8522) (w 0x1956333865490b3 0x2ac3f0485b8c4e 0x21763ae80070fc3 0x161242fc2970431)) (q (w 0xc9c42b48618ae2 0x21962a4856490c7 0x15c423583331089 0x21a62a8856490cf) (w 0x1b0a435c33906cd 0x1eac1aa46c389ba 0x1e9c24747ab891e 0x21b62a385628f4f))) (q (q (w 0xd52437c83b0b11 0x21ce15188718f5e 0x144243ac661091d 0x101243bc5190456) (w 0x21dc27a487990b6 0x1e542c348778a22 0x21ee17a835b0f2b 0xa1c0c482f50f91)) (q (w 0x101442d82bc90fb 0x2206063828710ff 0x199c320488388c6 0x221643e87228c83) (w 0xa840d881b71051 0x18cc2e886191053 0xbd443d835b09c2 0x17ae2eb85ea90f7))))) (q (q (q (q (w 0x1c040f488370e2d 0x75c0c482f509ba 0x221e189833a906f 0x22260c9836d06d6) (w 0x86419d830306cd 0x1b740c9888904e2 0xa1c433861b0de2 0x75c0f481e50e2e)) (q (w 0x1374380488b8ae2 0x20dc391888b111b 0x152438785470e66 0x20de36485510aca) (w 0x2445c5470ac9 0x12aa447c5c70b8a 0x10842b648918a8e 0x22562a8888a9127))) (q (q (w 0x160244bc4dd0e4d 0x48c0ae4899842a 0x118c23586f29137 0x8c1d28372913b) (w 0x15fa44fc4ad0a2a 0x8641cc857f87ee 0x19e2450c4eb09d2 0x138428a48a38c26)) (q (w 0x124c2c288a587b2 0x1702453c65f0d22 0x13f400086730d1e 0x168406184671153) (w 0x1612455c2bf0f72 0x217c16543a18742 0x2282457c1ed115b 0x13ac0f688af0586)))) (q (q (q (w 0x151c44f88909143 0x22c614882ac913f 0x22bc14b82e10a85 0x18a2459c1ed0432) (w 0xa5400346298bae 0x22de0f28218916b 0x8422ebc5d70c3d 0x734458461f9092)) (q (w 0x22e630782109093 0x86245dc6470721 0xc1c10c48bd8602 0x71445a48bf8632) (w 0x179245ac2b5055e 0x21a2460c6190d2a 0x7c15748c38a8a 0x231e11682ae918b))) (q (q (w 0x1592464c5a91185 0x23362a288cb8b52 0xa72467c5511195 0x147c3dc40938126) (w 0x2346310869d105e 0x1abe027804d0d5d 0xafa469c4f30959 0x15142b448d5817e)) (q (w 0xafc3b680fc91af 0x4ac046884e91b3 0x584004800707f2 0x8ec128824f1156) (w 0x2e4417828f0a3e 0x23619381d7057e 0x4ae2df85bd0001 0x23520b0c4dd0e9d))))))) (q (q (q (q (q (q (w 0x7c42c45bd8666 0xa4445f88b1055e 0x1d3e05c84048b7f 0x20be05c83230eb5) (w 0x20922dfc1ed0b7d 0x18cc427c5d10d26 0x4941cc4859903a 0x236e34385e69157)) (q (w 0xa5c17348dd8c6a 0x238623187a691bf 0x92427e83251145 0xa92451c59f0b46) (w 0x175438b48e39182 0x239e14382bc91cb 0x2104202882f0ec5 0x1a7c23186510d3a))) (q (q (w 0x73c415482f8cbe 0xabc1558295000e 0x20bc24748e98a92 0x6242ea84630e2e) (w 0xc8c437482f8882 0x15442b484090eb6 0x23ae39c85710a92 0x23ac38b832710dd)) (q (w 0xdd4417872f0ae2 0x1b240c481d70aa2 0x232439c82f90882 0x79445f885c905f) (w 0x119c27e485d8a92 0x176434e88d10b42 0x18342e18673114e 0x216417b82eb0422)))) (q (q (q (w 0x75c25b8571064e 0x6244648739097e 0x23437845c38d92 0x1a7446888d508ba) (w 0x23619381d70c42 0x51c0a080671155 0x98437886b30322 0xd6405f809905d2)) (q (w 0x18c407e80ff06aa 0x13c04685d90bc6 0x1754193872f0706 0x75c2a884b706ea) (w 0x1b240c488c9097a 0x8ec12585c3086e 0x1c5c42e870103e6 0x152441786dd0b7e))) (q (q (w 0x1ce441b8831007e 0x151c256408d9192 0xb2a2dfc1b10e66 0x28407f45c38a5a) (w 0x402285e70c43 0x171c33185c50ba6 0x8441dd860f0922 0x170c43d825f1146)) (q (w 0x167c19183250652 0x6242a884b70ebe 0x1162b885b70e46 0x12442c3825b1149) (w 0x18c432f869106b6 0x2e4062804484bf 0xffc202852107ea 0x97c2ec86510d3a))))) (q (q (q (q (w 0x62417a857108c6 0x7a438085b70e46 0x75c1ba88830e2e 0x1c3c36484bd097e) (w 0x232439c8837011a 0x97e26e8732808b 0x228439945c7913e 0x2e419185c309ba)) (q (w 0x179431980fd06aa 0x13842c386930ba2 0x1c8c17a804f0aa2 0x7fa2ecc5710b6e) (w 0x174c30484dd0b7e 0x171c12d835b0c6a 0xbd443e87170bb2 0x13c2db87230312))) (q (q (w 0x1b2425e84bf03ae 0x1ce441b808d0e1e 0x11439783831192 0x1c5c2db8884808b) (w 0x20dc022870103d2 0x1b240eb87390e1e 0x202022c08d1192 0x147c2c4408d80ca)) (q (w 0x174430c86930546 0x16fe19f883e83ff 0x171e20287990921 0x22ca2e8c27b0101) (w 0x1a2e9c5391132 0xfcc47045d98026 0x1a9445145e78872 0x199443a866705ee)))) (q (q (q (w 0x18262318571091e 0x1bfa307c121012d 0x162a30cc71503d2 0x2541fd458b8ae2) (w 0x151c0b0870a8c67 0xfec2a141618a8a 0x1a4e2d487388cc7 0x154434981610ac9)) (q (w 0x106c2b4416183d2 0x1d02385c5510d3b 0x16dc39685d50d3a 0x1544390837503ae) (w 0x15940b088cf008a 0x151439c41618aa2 0x63c088416182c2 0x20c2396c8330e43))) (q (q (w 0x1cbc1ba81d70baa 0x20be14388668f33 0x1cb436e88391061 0x75c41786f101be) (w 0x1143cc8561007e 0x5dc43a479982c2 0x1e6438b483785ea 0x11040c1886e8f33)) (q (w 0xc8c39682f50dba 0xcfc2b885610e46 0x1cb62a880dd0b86 0x139242ec8710541) (w 0x19cc347866f09ba 0x89419a83bb09fa 0x12342d1859f073a 0x197c35185850b12)))))) (q (q (q (q (q (w 0x194c34f86870d22 0x11ac2b884050ca2 0x219e19588308cdf 0x194c34386a30b46) (w 0x2e4072872f080a 0x21c6235857106ea 0xb6c04b85d90289 0x44c0d2834b05be)) (q (w 0x110436e88330222 0x5ac43a4145886e 0xd7c41a45d985fe 0x20dc2ec87230dba) (w 0x14ac2a885c3028a 0x11ac2b885610a5a 0x7b439686f110e2 0x584022803f0f32))) (q (q (w 0x4841618662828b 0x15860c787cf107e 0x24c2c086330a85 0x24e41f815b05be) (w 0x58c0c185bf0e45 0x1b7422082ff10ea 0xf2c1e785d30ac2 0x1bc420d838b072e)) (q (w 0x12f401f85510ad2 0x5842c18045090e 0x20e436e4561828a 0x24c0cc818f0e46) (w 0x106c1c58397079e 0x75c2b486f10e2e 0x24e14f8487007e 0xf2c01f869d0715)))) (q (q (q (w 0x12f42a885610126 0x15c40a28583008a 0x1a74397409382c2 0x1142a8809308c6) (w 0x118c43f4093828a 0x37c38b872f050e 0xdd40eb86f101ba 0xb8c2a145618172)) (q (w 0x158402242e385ca 0x20bc38b40938126 0xb96049816103ae 0x211c05c821b115d) (w 0x19443af84050646 0x197c333869f0d4a 0x19cc27e45618cca 0x1d7c34783350b7f))) (q (q (w 0x1a8c32285c38b3e 0x10f421c86870722 0x15c4202866f0ca6 0xf7424645d388d6) (w 0x19fc3238391087a 0x1c00480010b8a 0x21041f883f3109a 0x168c35186870ca6)) (q (w 0x11ac2b8858310ce 0x171606680c90172 0x199c30686a50b85 0x174c2e286650ac2) (w 0x12f41ba84b70e02 0x24c23581610ae2 0xe2c1da839703d2 0xfc0a2855105ca))))) (q (q (q (q (w 0x1142a8869d0e5e 0x94403d4093828a 0xb9628e83fe828b 0x1c3c25ec5490ad1) (w 0x1142a8841b0ac3 0x24c38745c38126 0x171618688bc8127 0x174e0eb81ed11c9)) (q (w 0x1b7422081830c11 0xdd425b85d3117e 0xfc1c583b502c2 0x24c2e1872f1062) (w 0x72c12588e88ba7 0xa54148800703e6 0x152445a82ab055e 0xe2c1c983c70ba6))) (q (q (w 0xfc2e180930efa 0x5842c18045097e 0xe4c1e388768127 0x15ac2a3841b0716) (w 0x12fc01f85510aca 0x24c0b08583008a 0x24e4468732808b 0x22aa0b0c7a30545)) (q (w 0x1ddc0af815d079e 0x12fe1d584ac8397 0x168a2b5c41d0979 0xb2a2e1c4730656) (w 0xe0c21045d381ba 0xd9c13585c48c13 0x105c3ed463386d6 0x14ec11382ac8c8f)))) (q (q (q (w 0x1592328c22b0b2a 0xd2a329c5510b6a 0x131a331c213042a 0x191a332c551094a) (w 0x102a337c5490b72 0x2314458469d88f6 0x304378472d8522 0xc0c18982188f33)) (q (w 0xa4c0e982ac8607 0xfc1664313842a 0x13ec3ec47a3807a 0x129426147cf89f2) (w 0x20be12781f48fb7 0x20ba418c0330229 0x104416682cb0f46 0x11cc3b0482f81ca))) (q (q (w 0xdb419e8302906b 0xc0c435483786d6 0x20dc13c826d0432 0xdb413c833a906f) (w 0x11f424e483986ce 0x11dc2258498908f 0x92c07081f4909b 0x132a433c2c90596)) (q (w 0x442435c4f706ea 0x15a2438c115002a 0x21ee2a888778a8e 0xdaa43ec5b50ad9) (w 0x171419d887f8496 0x9dc19d4883861a 0x962442c36706da 0x220c19d826b00de)))))))) (q (q (q (q (q (q (q (w 0x220e442830d0b8a 0x86244cc53b055d 0xdb419c833d04f2 0x7b4164489f86ce) (w 0x162440d86849143 0x206e3b486808d0b 0xb9a451c3390431 0x5c15548a58246)) (q (w 0x139c2ca48a7802a 0x1fce12687f29167 0x1fca45ac035098d 0xdb415782b50526) (w 0x14a429f82ac856b 0x14a429f82b0917b 0x17362e68000918b 0x23462528557098d))) (q (q (w 0xb3246ac26d0b89 0x7c416648e18066 0xdac19e85c491cb 0x1bc0af48e986da) (w 0x23b616d834a91d7 0xac2477c2170641 0xb32478c54f039e 0x23ce148875b049e)) (q (w 0x86247ac3e30a31 0x23de297857d11e6 0x1d6a47cc5591141 0x23cc47648fb8ab2) (w 0x231c15848ed8eb6 0x18e631d8638918f 0x23b21abc6a706ae 0xa4415788f30b9e)))) (q (q (q (w 0xcc01b807a91fb 0x240619d836a91ff 0xc05a49038342 0xec1644905800a) (w 0xc541828218920f 0x242e25284c09213 0xcac2b883570b85 0x17e631d85f886af)) (q (w 0x227a31dc5710b85 0xdb2474c8e911aa 0x12ca486c30d04f2 0xad41b344b38a6e) (w 0x11cc3af42b58622 0x6c11781d2921f 0x24462a488b08037 0x2152489c5550eb5))) (q (q (w 0x155443248558a92 0x1d9e0578766922b 0x174a469c54b11a5 0xc6c32845d38aaa) (w 0x22be2ac88ae8ca3 0x22120e5c1950395 0x11c41df4885833a 0x176622085d8877f)) (q (w 0x173a441c19d1105 0x172c00045cf91e6 0x17062e080008b97 0x222000c5c90001) (w 0x177404445c98bb6 0x176e30582108113 0xb62108c60d0421 0x190c1c842d98c56))))) (q (q (q (q (w 0x182e32283908bbb 0xe42306c6490721 0x19341c8462b8c96 0xf1632783c48723) (w 0x148a251c66b0945 0x19f429146438cf6 0x17de34f85f68a47 0xf122e4c69f0b91)) (q (w 0x1a5416c43c58d3e 0x190e34a864285b3 0x17a2291c6870a45 0x199c04445e98cce) (w 0x176e34685da8113 0x17fa2eec68d0bb9 0x1a3c2e045ff8d1e 0x84634782108b83))) (q (q (w 0x1802305c68f0c15 0x19fc31e46018cfe 0x633b80008c7b 0x17c2306c6770c19) (w 0x19742fd45f18cba 0x191632e865a8bf7 0x18aa2e5c65d0b95 0x18bc2f9462b8cba)) (q (w 0x18be2a4872c8be7 0xb1a324c54d0ca1 0x5dc3da464b915e 0x193e2ad882e8c9b) (w 0x187e14582890c3d 0x231c328c01703a5 0x1564263465b8562 0xaea333c1e90cbb)))) (q (q (q (w 0x20d4335c6a70c52 0x19de06782870666 0x12b414984eb0641 0x153c46282ab0562) (w 0x89c0ea4321838e 0xccc3bd467b8412 0x71c14a82b08cfb 0x157c40183548cff)) (q (w 0x1a36179832b0d0f 0x10141fa837b111d 0x714158468f8802 0x136437b46958522) (w 0x1c6e26c871a8d3f 0x130a396c4d90e65 0x9dc45147b583d2 0x200e1b6836704d6))) (q (q (w 0xab2417c33d06d5 0xc4c14988a3803e 0x192412682190627 0xad615a836d06ce) (w 0x16642cb822b0fd5 0xc442a682b48457 0x7c11881d2856b 0x165c29d82ad055e)) (q (w 0xc4c15747eb8b32 0x9ac10c43138526 0x2ec447427784ee 0x245e19986f0915f) (w 0x25a403c45f100d 0xa54074c3f901d2 0x123a48cc0ab0242 0xa3c15d491b8f36)))))) (q (q (q (q (q (w 0x247e19f82ca923b 0x165a490c5210575 0x89c0e949238afa 0x249e05f80fc924b) (w 0x24a6199846b0b49 0xaf2495c51f0571 0x19403d492d83b6 0xcbc2d1492f80da)) (q (w 0x24c61ea8076865f 0xaea457c0c3115d 0x1dfc2f14933817e 0x21863b98860926b) (w 0x24de11f82430b41 0x24e611f82430b49 0x8fc11e892b126d 0x17862f08390847b))) (q (q (w 0x24ae2a683110fe1 0x22c249dc5eb0d15 0x168a49ec54d0622 0x167a49fc3250af2) (w 0x250623384910776 0x1a4a1c32506a9 0x13bc0e949458046 0x2526235848e928f)) (q (w 0x1ce20fec1fd0579 0x3c4168494b8a9a 0x19d633a84fc929b 0xf9c27f838307ad) (w 0x13921ebc48100e2 0x13f21f3c62b0ce2 0xbac4a1494f8cf2 0x137c26e874c9287)))) (q (q (q (w 0x254e31c835492a3 0xd524aac7a106a9 0x3fa4abc8db0c6a 0x15f42cd48dd91ba) (w 0x3f43b685bc92b3 0x18943b845bd817e 0x1dc641d88248edb 0x1d7a41dc57d0b29)) (q (w 0x18bc0e9491b9236 0x13220e9c5491162 0x13bc2ca462f8a02 0x21d24adc2191096) (w 0x257e235895d8ae2 0x244c476866303a5 0x110417c886e83a7 0x1e563ca835490df))) (q (q (w 0x23b6233845f0c55 0x117e233845f1175 0xc762d4831d08a9 0x220c31982550b89) (w 0x123a441c19d110a 0x9b410c49618882 0x16dc2b2496384f2 0x105429e84c692cb)) (q (w 0x1bc444186b292cf 0x18c43b582ba92d3 0x130412981f292d7 0x228c15741f3898e) (w 0x25b61fc80069147 0x25be137806f0101 0x1bca450c3451141 0x251c1564971817e))))) (q (q (q (q (w 0x14bc29a85951146 0x25ce0218206928f 0x25d604180130101 0xb22234c4690921) (w 0xbd42c3497783c2 0x154c20d856692f3 0x116c1ca845892f7 0x116e2db856c88b3)) (q (w 0x204041801300d5 0x1ae2d5879e8027 0xd261a482170699 0x1aa1a6c5af0b25) (w 0x164a3cfc41d0aaa 0x258c417497d89ce 0x227e44f83051212 0xe62472c55911c9))) (q (q (w 0xcc45a497f87d2 0x26063b48400916b 0x147420049838cbe 0x260e4c1848e930b) (w 0x261e23585710bb1 0x1e0e22082ff0f05 0x159a44fc5b1113d 0xe322b3c5450b5a)) (q (w 0xfe4208840f0796 0x134c38449898aa6 0x44401881168e13 0x13ac0e684ac9317) (w 0x130402284c2931b 0x263e1a285d2808b 0x43a4c8c4a50959 0x22424c9c0ad00ae)))) (q (q (q (w 0x92c03d4995894a 0x3b4003499780de 0x7c4332499981ce 0x155448389129337) (w 0x14744c049078522 0x2606248864d0cbe 0x1124cec31f091d 0x17324cfc551094a)) (q (w 0x1a3c4d0c0bd018a 0xf124d1c8bb0722 0x1e3c46543bf877e 0x21221e2c54709ce) (w 0x2cc478478f8632 0x15c43c985a09093 0x269e0638402934b 0x1a0240dc81b0abd))) (q (q (w 0xaec4d4c55f0ed6 0x151c25285429357 0x26be14382a2935b 0x12624d8c3270575) (w 0x16c41e49b38b72 0x26d604f80f8907b 0x17f24dbc3d9071d 0x157a4dcc463064e)) (q (w 0x60c40e49bb8d02 0x71c155481d85e6 0x213e4278682937b 0x157a33fc54f0cfd) (w 0x155c20849bf8d12 0x270e18b85989383 0x1212427c84f0abd 0x271620784110796))))))) (q (q (q (q (q (q (w 0x43a499c2871265 0x158a4e3c19700ba 0x25ac1aa49c98aa2 0xd6613083589397) (w 0x21f24e6c549055d 0x16e42b649cf883a 0x154443649d1883a 0x24ce199893290db)) (q (w 0x16a42a285530ac9 0x105c2da856293a7 0x139c25645638aa6 0x7760ee85d493ab) (w 0x82a2eac4630f75 0x147c4d549d780aa 0x276619d83629357 0xd524bec54b12f9))) (q (q (w 0x17a44df49db82f6 0x27760b78354937f 0x1ee24efc27f0a35 0x25a3dcc5710f26) (w 0x364054829507f2 0x1e963d2835a93c3 0x12c241dc4e71075 0x152c45949e3894a)) (q (w 0x26c614389b09167 0x154425e49e5818e 0x27a63ce85a493cf 0xfb61f680670109) (w 0x123a4f5c4a50955 0x151c46549ed88ca 0x27be2aa88769197 0xb324f8c5af0fa5)))) (q (q (q (w 0xa1415149f383d2 0x1a360b4868c93eb 0x27de148854f0561 0x153c0e380a90561) (w 0x27ee0d3810e93f3 0xd524fec1c713ed 0x1de415e49ff85ea 0x103c1c3896c9403)) (q (w 0x21da4b6c557081a 0x2112501c55b0836 0x15c43e4882d0916 0xa4c156448b864e) (w 0x9943e64845838e 0x140413485128f9b 0x82a502c5990616 0xb22503c1e504d2))) (q (q (w 0x155c1c54a098ab2 0x1f62505c4c3098a 0x742506c32d0662 0x22441168a0f8046) (w 0x1f4c2c98537095a 0x1ab2508c5a909ce 0x210a509c18b02ee 0x16c42cc48438312)) (q (w 0xc2c4ac4a15862e 0xb7c09649598432 0x31c3bc82ba825b 0x86250bc7690ed6) (w 0x165c2c9823505b6 0x26d60b289b49433 0x56a30fc61f0545 0xbfc411412d825a))))) (q (q (q (q (w 0x5d4248415b8ae2 0xf4c20a482387c2 0x44203ac0750706 0x24b40de43d3883e) (w 0x22e42e5860101a2 0x88c2c646018c22 0x1dcc3fa82fd0542 0xaf401684028b1b)) (q (w 0x1a2c34086290ed2 0x118c4084a1b81a2 0x1e4c3b14a1d864e 0x11cc195881b0802) (w 0x110417c88748f27 0x287e2aa88cc9037 0x23c2510c3750809 0x255c07c4a238162))) (q (q (w 0x2896114820292af 0x15aa4bbc33d12ed 0x3cc3ee4a278aaa 0x28a629580968fbb) (w 0x24ee2af893b01fd 0x28ae0e280150411 0x1fea4dfc9bf01f1 0x3043c94a2d867a)) (q (w 0x28be0b483548f27 0x10023edc1ed0fb5 0x6641b3442b8856 0x28ce0df82049463) (w 0x168251ac54912f5 0xdca51bc3270c4a 0x15244b24a398756 0x28ee0d6836a92cb)))) (q (q (q (w 0x28f62b884630b3d 0x18ba51fc3e10925 0x2e420a462f83ca 0x13141e38a0a9483) (w 0x27660cc89d89417 0x290e2a783011089 0xe2a0bcc17901fd 0x291e2618a45879a)) (q (w 0x5c44f64a498cce 0x16c0e0820c93db 0x292e20e856c8383 0x1232526c5551115) (w 0x15542b24a4f88c6 0x1f42529c54514a3 0xcac1aa4a558842 0x111e1cd844694af))) (q (q (w 0x25041db851d1081 0x1f6e2ac87da94b3 0x14fc202886b0855 0x156416382c90172) (w 0x105c2b6486b88c6 0x14ac296864e94b7 0x297617a88268c9f 0x45a390c0df0e41)) (q (w 0xf242824a5f80b6 0xdca1e4c5130a36 0xfa428d45138046 0xc5c22a4a6189da) (w 0x15440224a638b62 0x22862ac88a0808b 0x20ea3c7c54f0f1d 0x15444d6483b8a96)))))) (q (q (q (q (q (w 0xf162d483c4935b 0x21123eec55b0fb9 0x14943e548458a9e 0x262600289888f97) (w 0x25fa437c18310dd 0x14944a3497f87c6 0x1fae2a687ea928f 0x1d2508c5471421)) (q (w 0x15344ad40758aae 0x2606231898092b7 0x131626285310991 0x74a264c29513f1) (w 0x6dc3df41d38aaa 0xea41d6814293f3 0x29960df893c8287 0x1fa2384c4df0e11))) (q (q (w 0x1662226c57b089a 0x1da450047e98756 0x133c3934a018ed6 0x299e1d485128e4f) (w 0xf142558a69895a 0x108c24c4a6b89ce 0x29be06380fa94db 0xc6e277831b0b31)) (q (w 0x1fda05ec0bd0801 0x1fde208840f0796 0x2de0028003016d 0x442538c3790805) (w 0x257a539c0d90152 0x1d4a53ac16b0882 0xccc4084a7789a6 0x1d0a53cc0cf08e6)))) (q (q (q (w 0x134c3a24a7b89b2 0x1ab40c086d694fb 0x5ac0ba86aa94ff 0x14944f9417594fe) (w 0xbd42454a7f8a5a 0x1a142af448b850e 0xa1c4b583528d0b 0xfc206496b864e)) (q (w 0xd42064a818076 0x11b42cf4a838062 0x11bc2004a858aee 0x26ac2d0446f8182) (w 0xfac1f283989357 0x2a1e0b780fc87cb 0xe6e248839b091d 0x1f62544c55311ad))) (q (q (w 0xcac4ee4a8b87b6 0x1540f3820a93bb 0x15a42a8871c951b 0x106c3644a8f8fa2) (w 0x5dc4394a918e5e 0x2a4e195846b1012 0x181e2e5860703bd 0x1836223860d0cb1)) (q (w 0x53c0a880290b99 0x111c0518133013a 0xeec1c885dd0cae 0x17dc24784910736) (w 0xa631b87a90c62 0x21041de837b1151 0xa41aa41338eae 0x5dc3af88071526))))) (q (q (q (q (w 0xa6235832b0b4a 0xb320a7ca7f0fa1 0x12943da4447896a 0x196628285148bef) (w 0xcac01489530d4d 0x89c28a402982ee 0x172c30145158462 0x105c0354603837a)) (q (w 0x22a623185a48f6b 0x25824a9c5cd0721 0xea43f449618306 0x29fe0db82a48fd3) (w 0x2a4e10580170409 0x1b72407c53b101d 0x22dc2624a95813e 0x177432b8444952f))) (q (q (w 0x25b41c6840c8bbb 0xa8c00886028caf 0xddc1ff46038542 0xe1c26343ff88e2) (w 0x217a54cc55703d6 0x155416382cb03c2 0x27ce2ac89f290bf 0xaea46bc55511ad)) (q (w 0x130a54dc287018e 0x15642fb4a9d83ae 0x2a7e01a838a8bef 0xb32550c3750989) (w 0x3640884aa381ca 0x26d62f489b4954b 0x280252dc5b914b5 0x31c2024aa7818e)))) (q (q (q (w 0xb441ba874e9553 0x2aae01083728e9f 0x2ab62568a0f0955 0x1002056c0ad021d) (w 0xec4184aaf8196 0x1dfc40482b89063 0xae634586810c52 0x18a40638921134d)) (q (w 0x248634087690d16 0x1d5a4d3c2910591 0x2ac63b4877f0ec6 0xb223d7c7af06a5) (w 0xbdc3ec4ab38a5a 0x2e41684ab585d6 0x3544e34ab78646 0x14d415640a7814e))) (q (q (w 0x6c415340d58a4a 0x19ae3bc866a9573 0x31c3dd8abb8bfa 0x21c44b64abd864e) (w 0xa824b6c19b01be 0x118c5544abf836e 0x2b0614482a09553 0x2b0e23384f90b3d)) (q (w 0x223a2edc5db0cd9 0x27fa336c8b903b6 0x84430249ff8312 0x2b1e1918354958b) (w 0x1842562cac503bd 0x270a564c329064a 0xafa4e1c5b308a6 0xfbc28b42bf83ae))))))))) (q (q (q (q (q (q (q (q (w 0x2b361dd87d89597 0xa82056c05b0159 0x175c1a9885703f6 0xdca567c6390c52) (w 0xa643074ad18032 0xd660c583588c1f 0x4d63e0813506a5 0x2d204bc0ab012d)) (q (w 0x7e495893d003e 0x6a42d9845314d9 0x64c0d486f4816b 0x2b4e19385a0927b) (w 0x2b560db82f3054d 0x6e617881b9054d 0x2b5e18885b306d9 0x86256cc1f1098d))) (q (q (w 0xb2c56dc339067a 0x2b7e0d68ad695bb 0xe42197c579065d 0x6cc25745798aee) (w 0x2b02257c1b7050e 0x32c0444ac185de 0x2b8629b84aa8113 0x23a248ec0cb1239)) (q (w 0x3b41634ae38b76 0x1d9e2a7876695cb 0x240a573c4f70a31 0x2ba62dd827f121a) (w 0x24f437081a10dad 0x2bae0f085c4927b 0x2bb60e184eb0959 0x2bbe19d87cd06c5)))) (q (q (q (w 0x1f1a578c7cd06d5 0xce43e647c78332 0x20ba579c36d06ce 0x2bcc18289090f9a) (w 0x1cc096815e905f 0x147c150407381b6 0x2bce17887d8825b 0x278a57ac2810415)) (q (w 0x1f9a57bc54f038e 0x9d410c47e781c2 0x71c4584af984d2 0xd0c10c48b18a9e) (w 0x14b44524afb868a 0x2ac059800695fb 0x1a580c6bf15ff 0x17402d86b90992))) (q (q (w 0x1bc03e4b0380aa 0x2c1e12281de960b 0x504577c12315dd 0xec413e80689613) (w 0xcec584813f06c6 0x79c572406995de 0xc4444c87b08763 0x9c419d48998a9a)) (q (w 0x28c6518836d04e3 0xc5418287cd1205 0x2bbe2d98a3115cb 0x2bba584c3450ff5) (w 0x88c1504aef8336 0x16bc1f1849a9617 0x2c3e2dd8836961b 0x226e57d889b0431))))) (q (q (q (q (w 0x2222588c93706a5 0x2b82589c5bb04fe 0x2b864be84e70a96 0x131a58ac2650605) (w 0x10740884a47948e 0x2b7447e4b17834e 0x171256ec291118e 0x289406a4b1992ee)) (q (w 0x16d45284a25837e 0x2c661488b189637 0x82a58ec2691525 0xf3410c8275153e) (w 0xb1c25a866704aa 0xb3458fc2970a7e 0x70c4694b218aaa 0x1d741e180689647))) (q (q (w 0x14042614069861e 0x48451482ae8787 0x2c32514c2950156 0x140c28b4b0d88fe) (w 0x14e029892e8a2f 0x211445e88d30431 0x824106824b1096 0x234e51c84ac908b)) (q (w 0x24be05788bf0555 0x130a035c41d00d5 0x2112592c5a109ee 0x16a42b64845838e) (w 0x12b40108a38964f 0x14d41588a398962 0x6fc10c4b298a62 0x22fc15782ab0526)))) (q (q (q (w 0x14e13980529657 0x684481822d06d9 0x291c00181d484e7 0x1494104820b044e) (w 0x19ec1054b2d8a52 0x2cbe12385a08cf7 0x211402d8055000d 0x22f451c44c98992)) (q (w 0xf0a422c1c7137a 0x15f4598c219116e 0x113c1cc4b338a6e 0x2c7c4f944498892) (w 0xca45884b1f83d2 0x2cd627b84c49623 0x291a590c1e91641 0x2bec42f4b3783d2))) (q (q (w 0x2cee12581f69673 0xb422edc5db09c9 0x155459b4b3d868a 0x237646e8354966f) (w 0x2cb259fc16f01f1 0x15540f48b37116a 0x29344348b2d8a52 0x2c5658a88889683)) (q (w 0x2d0e0d2830306d9 0x254a523c551148d 0x2cd21c0c38106fe 0xcec5784b3586ea) (w 0xa5c1e1821895e3 0x156457d82d10a7e 0x2cfe0608b3e968b 0x2224138c27106cd)))))) (q (q (q (q (q (w 0x9c41b64b478326 0x12ba138c1a115ca 0x93411544af836a 0x1ae2a8806a8457) (w 0x1faa572c0390715 0xad618882b5092a 0x2b5c1b386490675 0x192652281f2892b)) (q (w 0xa9a227c44f0a25 0x12bc15247eb8bae 0xd94277833a895f 0x15145354a458b2a) (w 0xdcc18a87e894d7 0x12ac2568023141e 0x283e252854b09ce 0xdca01dc03b098d))) (q (q (w 0x1d0a56bc1cf0fd2 0x27525a4c70509b6 0xa5c50449d58a96 0x2d363e6820a9697) (w 0x12b4255831115ad 0x152c25284e7141e 0x237a507c7090e0e 0x1d3246fc1230afa)) (q (w 0x299456d4ad78a96 0x2d3e46082a694cb 0x258a5a8c4d70ea1 0x134c394483b9076) (w 0x2d56277821896a7 0x1b3a223c559088d 0x140c2884b5789a2 0x20263de88088a07)))) (q (q (q (w 0x29a62528a691329 0x2cd25acc17b0dc1 0xc943e74b5b83ae 0x7725aec5a30b3e) (w 0x1fa428941dd86f2 0x22cc29b8891095a 0x1fa627385a90a8a 0x4525afcafb0c95)) (q (w 0xc3244b6181ba 0x2cf60f68b3c96c7 0xa825b2c4290235 0x20244394b678366) (w 0x2cf62ac8b3c9013 0x25604a843307f5 0x288a219c5530f69 0x16bc53047b58522))) (q (q (w 0x11be1f9846e9447 0x2224b3c55712cd 0x6a45874089851e 0x26060bb8980851f) (w 0x1ca4b6c47d12d9 0x6645184073800a 0x29862928b289463 0xad2422c54f1089)) (q (w 0xfd404442b58b66 0x14e0c880528113 0x1ca4b6c41912d9 0x6845744073872e) (w 0x1a60c9806895d3 0x2cb2138c5b304e1 0x1e8c4cd4b0f8a8e 0x2cb60278a6e9653))))) (q (q (q (q (w 0x29ae465853114d5 0x1c72268c4d10e85 0x133c3674b6989ae 0x16642be8b5496d7) (w 0x2db61858b558b2e 0xb425b7c3730091 0x23da5b8c52f0a76 0x153445982ad039a)) (q (w 0x23ac44d48f78522 0x5ec07c489b95f6 0x2026404835491d7 0x1afe0c181890d7d) (w 0x2722090c121027d 0x133c3a14b738b52 0x1ba426d86f696eb 0x1c1426a874496ef))) (q (q (w 0x137c26c870696f3 0xae45ad85a496f7 0x1dfc3b484631082 0x8b45564b7d8d02) (w 0x1d12556c4a51322 0xc8c2d247c38f86 0x131429f84f705a2 0x10041ba80b9098e)) (q (w 0x15643b4877f1082 0x134c3a5484188c6 0x212c491821896ff 0x13645bf49238a9a) (w 0x2e0626c86ce96ff 0x14045038a9f152d 0x14a42cb4217842e 0x6ec30f4a9f8a6e)))) (q (q (q (w 0x10020dcc1b9054e 0x29a450841bb818a 0x24c3ea8a1189ce 0x139c55689f094d3) (w 0x29a6534873693e3 0x1462556c5ad10d1 0x3044df4b838a02 0xda446f8276970b)) (q (w 0xcfc35986dd062e 0x237e52c849084ef 0x2b6c0f6828505a1 0xba418a89090546) (w 0x22841854a598ab2 0x55c1f2807c970f 0x1c40af4157824a 0x137c380407188fe))) (q (q (w 0xdb2534ca691713 0x2612115c3670456 0x1cda4c2c5c308e6 0x29563ea83fd14aa) (w 0x2cde59b803d0ccd 0x1c7a126c24d0431 0x233e3ea8a55119e 0x1f5439b85ab14a1)) (q (w 0x7a42ac8a488b57 0x29561c584c49493 0x16ae46785ab0e2d 0x2b6c2ca82310409) (w 0x27cc163853b06ba 0x2bca1aec82f03d2 0x1d8c15189410652 0xe6c290851d07e6))))))) (q (q (q (q (q (q (w 0x175c2318841127e 0x1ea4340877f0d16 0x1c8c0c4855f0d12 0x123a2cac70f0e62) (w 0x2adc1aa47b38f66 0x25ca467c17b11d6 0x24fe1ad80ff04b6 0x24fa2cac1e90b29)) (q (w 0x27d4467493f9572 0x16542d548cf85e6 0x12d43a7459594d2 0x167c19184f7098a) (w 0x118c420851d0ec6 0x12d63bf87690ab2 0xe623a7c55f0d02 0x11542cb8b0d0af6))) (q (q (w 0x210636e8453032a 0xd2a4b9c4530db9 0x2dc426182551082 0x15642cb8a9f0afa) (w 0x16bc420c97303d2 0x3e405c893f05d2 0x175c31c85eb119e 0x15640f4855f0d16)) (q (w 0x199c01e8a48927f 0x25cc1fe8841153e 0xe6423c8a6c9083 0x2c9429b8a1893eb) (w 0x15641688b3d0646 0x143c2624a1983d2 0x11741ba82070936 0x3ec3bc84030086)))) (q (q (q (w 0x17dc37b42078a42 0xd4c49b82550372 0x286419182db0696 0x81c05c80c505a2) (w 0xa9c142851f0362 0x2cfc42082e90546 0x15640f488cf12e6 0x1da449f81630b5e)) (q (w 0x18e42f586810efe 0x1c3c2af868b0bae 0xa041f78b828373 0x1c8a103c5af16da) (w 0x165453485ab0372 0x281427689f48373 0x1b740ca84490b5e 0x175c59f88cf0de2))) (q (q (w 0xf3434586390bd6 0x130c33387230abe 0x16540dc85290fae 0x15642d5855d07fa) (w 0x20220dcca6903d2 0x6540ab434b88c6 0xbec308415780c6 0x14b41ae42ed85da)) (q (w 0x3e405c89f314b2 0x157c34585eb0bae 0x1baa17dc82f02c6 0x58c13882fb170a) (w 0xbea1aec5b3105e 0x1d3c38842fb8b62 0x6e41ae81e905f6 0x6e638b85ab14d2))))) (q (q (q (q (w 0x46e21485ed0235 0x282217dc2890545 0x13dc19184cb0a7e 0x1014215876306ea) (w 0x15643b4877f0802 0x6e60dc86c886bb 0x157c27b8aa11241 0xafc063877f1356)) (q (w 0x26ec15fc0c70ed6 0x10a638683270807 0x10040a581310235 0x77c1fa80890c0a) (w 0x11c02582d50c0e 0x29bc07c89af048a 0x175c3b48a9b057a 0x1a0434486290bd6))) (q (q (w 0x31c143855f0d16 0x46e1fa86068113 0x6e40fc80890e1d 0x2d6c2154131896e) (w 0x9165548a010297 0xa1c3df81fd0111 0x2cb437e41fd818e 0x18a42f58a6f03fa)) (q (w 0x12dc098855f0d16 0x81c36e41318372 0x1c8c35988eb12e6 0x1f5406380fb009a) (w 0x1c8a0fec1b90262 0x178c3b582079362 0x7f60dc80c703fa 0x280420083310235)))) (q (q (q (w 0x46e0638769142e 0x1cc416ac1890e45 0x10aa24dc0c701f2 0x1c942318aa9166a) (w 0x1dfc15e89b103ae 0x126c2f1876b0ed2 0x6e414380c703fa 0xa9c10e835a83fb)) (q (w 0x1dfc122449b85e2 0x91623180c70ed2 0x1f540fe8aad0e6d 0x12ba0fec70f0262) (w 0x118c196840107ea 0x76e14382bd03b6 0x1c02257c1310e6d 0x284439944cb965a))) (q (q (w 0x4c43ea870114fe 0x7f42f287f5095e 0x6e426581b9050e 0x2df2098c70f03fa) (w 0x118c340877f0ec6 0x7f601684048373 0x1b22257c0d1057a 0x1a7c37d41318262)) (q (w 0x1b6426f86e68997 0x16560f68b6c8a1f 0x13b422a880f170d 0x1bc40ca8b0d13ea) (w 0x1c8c36e89730f26 0xff438b87370e62 0x12d222ac131013e 0x2bec45244ed8b2a)))))) (q (q (q (q (q (w 0xc2c2cc84ef0432 0x13b4293852d1142 0x1bc43d4848f086e 0x1e4c0c486810d12) (w 0x1cdc39186dd0abe 0x27c22a84630e2e 0xef433a430b8262 0xef6202842b0d1e)) (q (w 0x1d9201ec03d058d 0x1d1a22ac04706f6 0x1cc2276c70509be 0x4ca185c30b0b5e) (w 0xfcc54288070652 0x12441cd83db1346 0x1a243b4877f0f52 0x1c8c2af81890d02))) (q (q (w 0x28418584630e6e 0x8aa099c1310136 0xf44260422b8352 0x10c41d983990796) (w 0x2d454f8141028e 0xc5c4b981a91386 0x2d1c3cc41478dba 0x1e32185c1e906ba)) (q (w 0x9da1aec58309b6 0x123c3788163030e 0xd7450a843713da 0x1cc4231830b0e02) (w 0x1b742ac8317028e 0x1a0434487a90e2e 0x27c04c83fd0abe 0x16c439b81330262)))) (q (q (q (w 0x31422a41338266 0x10041248762818b 0x1c3a0a3c3bd0856 0x18a410341338266) (w 0x61e063855f0d16 0x1cda103c0c71439 0x10a43894187830e 0x1b720c3c133030e)) (q (w 0x101422e8731016a 0x7e4303802d1552 0xaf4340876907fa 0x2a6c1988287018e) (w 0x180205ac68b0c52 0x1b640d9c1b70366 0xa1c17483170542 0xc5c2d9822a836f))) (q (q (w 0xd9c122893c8457 0xc8c198832d036e 0x18a42eb8a9b0cfa 0x157c3458681016a) (w 0x28404f8133096e 0x61c2d881310136 0x7f408d40b58e6e 0x46e3b480c71402)) (q (w 0x230a05ac0b50e1d 0x232405a41318b5a 0x26e43128810816b 0x4ce23183271362) (w 0x51e3b4877f028d 0x10020c3c2870365 0x77a0d9c46d07e6 0x4d4150823d03f6))))) (q (q (q (q (w 0x177c30280a505e6 0x175c31c812b0b82 0xc9c14386810efe 0x157c345862910c6) (w 0x4ac2ef80a4826b 0x223c066868e814b 0x2d605a86c8819b 0x19f2095c3f5155d)) (q (w 0x76442b41b79352 0x1b403e41df8662 0x7f6068892c83f7 0x192a11ec613129d) (w 0x4409a427795b6 0x1a2c2eb89af0542 0x172a09ac2870abe 0x1bc2185c09d0146))) (q (q (w 0xd7605c80dd130a 0xbcc4b987d30e59 0x12aa1dec5af05d2 0x12944f88991089e) (w 0x136c3c687330a96 0xff41ae8b1f0e02 0x1da439880b50b06 0x1cdc2af86810efe)) (q (w 0x3441de813486bb 0x1c5c19389b1123a 0x157c345862906ba 0x1c3c05a80f5096e) (w 0xbb209ac7370e62 0x6dc38b42ed8616 0x16cc577882f0de2 0x298c4558140836f)))) (q (q (q (w 0xbb44b986dd161a 0x2642176c2e90132 0x1e34399830b8a96 0x1efc4fc835d8362) (w 0xd7415043bd8b06 0x1bc41de82ed157e 0xa1c0ef867d03fa 0x18a42eb889f0e2e)) (q (w 0x6dc380855f0d16 0x2d42c181350e46 0x4d638787370e62 0x69c378868d0db9) (w 0x1cdc09a87ff0336 0x4d6398870f016a 0x4d20dbc7af157d 0x1ae05a873100d6))) (q (q (w 0xdac1b6824f1211 0x3e446089ae826b 0x7f613f836483bf 0x1fd43b487790545) (w 0xbb607c85e50bc6 0xd7629985410591 0x33c54d89b50c4d 0x33c43c877a877b)) (q (w 0x6fc15643cb8666 0x7f4522833b0a76 0x29fa1e8c31104fe 0xccc1de44018c2e) (w 0x10a629b88b2877b 0x1dac3b481db142d 0x76e2f285e30fea 0x2cb2218cb4f01fd)))))))) (q (q (q (q (q (q (q (w 0x76e063846303b6 0xc1448489630a2d 0x113e4848b54860b 0xf2a22ac09f135d) (w 0x58454d43cb88e6 0x13be4718b2c82c3 0x248a28bc1ad113d 0xf8c182431b8636)) (q (w 0x139c1e287e90892 0xe642bd834c860b 0x288c28d83e30892 0xd362a584e704fe) (w 0x18421e2c26d1211 0x19ac4084595865a 0x166619980cf0bfa 0x4e04082330025))) (q (q (w 0xd942478323063d 0x9be1378218863f 0x1662095c12b0149 0x324066459988e6) (w 0x1da446f40c98d1e 0x92427e40cd8efe 0x58c1b545ab8b3e 0xcd619a85a48b5b)) (q (w 0x271a2e0c0110149 0x1b6c35586d701ba 0x17de2d889de8bbf 0x1736050809b0b99) (w 0x7f22fec5b107a1 0x7f61888a650b62 0x1b42300c4d90dc5 0xce45a5466789a6)))) (q (q (q (w 0x14743ab466b969a 0x1dfc3b485c308e6 0x19d61798a2e8b87 0xafa05ec3f50179) (w 0xeac2cd42bf864e 0x7a42ac89a68d1b 0x60c0c586aa8db3 0x99c0a282028d57)) (q (w 0x68c03181c5125e 0x10b422b414580ba 0x10b63de85a084cf 0x26ca22bc4ff1215) (w 0x105c43e46eb8352 0x1c162a487de8dfb 0x2932386c0b915b9 0x110442c47118b6e))) (q (q (w 0x19b2389c2f90306 0x10ec052466d83b2 0xb32052c88f1176 0x2dc57d8291144a) (w 0x1ce23a7c7e703ce 0x287c3abc73102b6 0x28fa3b2c691139e 0x56c22086990f52)) (q (w 0x60c3988a1f0e72 0x2ac439a47798e62 0x2a4420d84631642 0x1d923bdc0f50e6e) (w 0x1b743be870f1562 0x2d84089818f0e9e 0x118c06e814f0e6a 0x1e4e0c584908ecb))))) (q (q (q (q (w 0x2ac448f865f0e46 0x1c359829907c2 0x1d9402d805d00aa 0x53c39a855508c6) (w 0x2624003476581ba 0xe323ccc05b00aa 0x1ebe20784110902 0x1acc36e87790e1d)) (q (w 0x63c3a7877d0e46 0x2d840898341032e 0x1cc43b2872f0f32 0x1de20a7c0dd029e) (w 0x1acc1a087230f22 0x1df438786dd032e 0x2d840c781130e9e 0x273c0a7434181ba))) (q (q (w 0x1c14c85d30646 0x53e1a0805b00aa 0x27bc1a0c4cf0e65 0x16dc52e87228e9f) (w 0x10243d1838a8ecb 0x130c26382cd09fe 0x19b445782bc898f 0x19b6143809b0142)) (q (w 0x240a3bcc52715f9 0x1e46486883911aa 0x1cd23ccc24f10fd 0x136439e47ff899e) (w 0x20262e186808e7b 0xd1a407c02701fd 0x5bc356434784aa 0x5b435846ad830a)))) (q (q (q (w 0x2aca0b6c6ad0dde 0x135438046b18a4a 0x20be05a87089023 0x1cda420c04d0d65) (w 0x1c0426d82b50fbe 0x16cc2c1894b03fa 0x16cc52941fd8e66 0xad42668736856b)) (q (w 0x1ccc0fe80b50e6a 0x7f42d9834c83fb 0x20bc1828736856b 0xad615a81fd0b66) (w 0x7c188808b11ed 0x6a40fe82b51256 0x1c0200fc5b3113e 0x16cc32381fd92a2))) (q (q (w 0x7f215ac01f0e5e 0x1cda0fec2b50a8a 0x16cc3978b890c8e 0x7f60fe854b003e) (w 0x10cc15ac72d0e6d 0x1a182c5b3069a 0xc14397434d9526 0x7e28b801f03fa)) (q (w 0x12120fec2650405 0xc162068411085e 0x3e2206c2ff08a9 0xcea006c0fd001a) (w 0xbf45b34315862a 0x10be21c83908823 0x102e29a85410815 0x74a22ac7ff0e65)))))) (q (q (q (q (q (w 0x20c41af81551406 0x25ec3be8a8103ce 0x39416689130a92 0x39456e85550522) (w 0x3d42aa872f1522 0x155425e41558a92 0x41c0858adc83a7 0x136e2db88e8899b)) (q (w 0x1f943f7870d0809 0x18ec32f86a312c2 0xde4231829f0b86 0x1ce453584548a2f) (w 0x1cc426d87230a2e 0x74c2668155144e 0x145e39a85550a92 0x10dc39c86930635))) (q (q (w 0x60c32f848f12c2 0x173c19187ef1562 0x1bc406e85d3131e 0x1cd426d85170e46) (w 0x1cc42318291053e 0x74c2668155144e 0x1df218dc5550a92 0x37416685cf03e2)) (q (w 0x2400345178522 0x2b7406480e101ae 0x258421c87ef1176 0xf743f287a9091e) (w 0x193435186a507b6 0x1ce42b881770c76 0xa7c26d88c90e46 0x554513873108c6)))) (q (q (q (w 0x145c37881d3099a 0x262aa85490636 0x261c064c8c90e71 0x107439880090e1e) (w 0xbcc0c1834a82ab 0x554378891f0e46 0x3d420e8a910e62 0xb2c19180090e1e)) (q (w 0x21f43ab41558aaa 0x2b542eb869b11ae 0x24387891f0e46 0x1ccc4f987010aaa) (w 0xa20e9c15510f6 0x1e0c39c431b85e6 0x11ac18d87230ace 0x21f4398434b8aaa))) (q (q (w 0x5540e986f10696 0xc8c0f888330dba 0x1c3c2aa82cb059a 0x28f20aac0990012) (w 0x13dc349815b0f02 0x1c3c2aa8565008a 0x1cc429f852d0012 0x3d43e8841d1522)) (q (w 0x1c020e9c1550a5a 0x2c8439884b50802 0x15a420d841d1522 0x2438780f50aaa) (w 0x55429682850132 0x74c36e883303e2 0x12d430b82a48697 0x107454881b10e62))))) (q (q (q (q (w 0xd2c399887b1472 0x74c36e883303e2 0x264004870f01ea 0x55429f852d050a) (w 0x1cc418d872282ab 0x1b742b6887d0b6e 0x38408186f11066 0x24387815501ba)) (q (w 0x48609080068207 0x7b43258255088d 0x15c09041558426 0x1acc5af806500a2) (w 0x5dc0c5810f0de2 0x21bc36e412182c6 0x444191818f03a7 0xa437880dd0ba6))) (q (q (w 0x116c296872305ea 0x1c3c08185550ad2 0x232439c85710012 0x97a088c9cf0e62) (w 0x106c58f87010a8e 0x264439942a58222 0x48427084dd045a 0x18e43b983550eca)) (q (w 0x1d7c36e86a70d42 0x40c165832310de 0x3d454884630ae2 0x44420d8b1f0e02) (w 0xbd401486f116be 0x273c39888c90e72 0xa942b280090e1e 0x175c41441038aaa)))) (q (q (q (w 0x13dc2838a3d0d4e 0x40c142853f008a 0x155417a82a50aca 0x2438788c90e72) (w 0x3d454889cf0e62 0x44420d8b1f0e02 0x1b7419187828207 0x9e42968b430596)) (q (w 0x1c8c2db827714a2 0x1c3c2aa81550206 0x118c46487390012 0x1cc407a81111522) (w 0x16dc41b4103939e 0x55617a80288243 0x1b7409082778e46 0x37408386f1130e))) (q (q (w 0x273c39881110206 0x2438788c90e72 0xf7430687a68207 0x2604403876307b6) (w 0x1a940bb832b0c76 0xde423284050caa 0x1bc405c841d0e62 0x1cd4072872f01ba)) (q (w 0x9841ab41118206 0x1c0402b86b302e6 0x394397883d022e 0x35c00380dd0de2) (w 0xbd407086dd1066 0x1c3c08888d70e72 0xa439842618012 0x1ce417a8261034e))))))) (q (q (q (q (q (q (w 0x1c3c36e811111ae 0x44606e86f10012 0x18ec35386390ce9 0xa4398879f0e72) (w 0x1c3c08882f30656 0x1bc4072872f0012 0x2744391411181ba 0x69409041a78222)) (q (w 0x69c2ec87308243 0x2438784730ae2 0x37437880e50e5e 0x44439181210dba) (w 0x235c083889e834f 0x44439181a70e72 0x69e50f87388223 0x40c130c4d70e69))) (q (q (w 0x9d40e08006854b 0x1f9c165885f0532 0xd320e0c1110aaa 0xa5c1618af9151a) (w 0x1dec32f42c38532 0xc8c088855d0922 0x40c39a874f0382 0x1fc0cb89308637)) (q (w 0x83428a822f010a 0xf641f086b300ba 0x1fc231831a80ff 0xb0c16681e703c2) (w 0x1c042aa81110382 0x29c359407f854a 0x5dc0c586dd0de2 0xa437840a78306)))) (q (q (q (w 0x8be004870f1672 0x29c36e80ad000d 0x1fa053c1630306 0xbd411780a704ea) (w 0x79c0d380090e1e 0x4440e082c3059a 0x1fe15287010aaa 0x247c36e89870de1)) (q (w 0xb0c03f87230242 0x155415287010382 0x69c08880090e1e 0x15a203fc9cf0e62) (w 0x1cbc08185550c9e 0x29e07a807f1522 0x53c22d82770de1 0x1cc403f8a91014e))) (q (q (w 0x1c3c07a81a7139e 0x24545a040098012 0x1524587888c80ff 0x2a3a053c73507fa) (w 0x10841a080a7056e 0x241fe8733090e 0x2e404c85ce814f 0x1fa056c0fd01fe)) (q (w 0x1cc41fe84550b6a 0x1fe12f8701014e 0x29e1c983a50cb1 0x29c2081c28702c1) (w 0x178c3fa87690f12 0x44604f88eb0bca 0xc2a090c5b51391 0xe8c2ee414f89ce))))) (q (q (q (q (w 0x69e1e3838c82c3 0x1a0a0e0c27f0409 0xe9c24c422f90c2 0xfcc23681ba84ef) (w 0x27c04d84450b96 0x20120ddc6450142 0x272a152c41901be 0xdb2161c28705ea)) (q (w 0x1a12185c3670fe6 0x66c039431b8a3e 0xea4346407388fe 0x27ea1a5c5290a6e) (w 0x141c4ca4357815e 0xf7421e8492871b 0x10061c18456874f 0x84c11382310791))) (q (q (w 0x8c614384ee844f 0x12aa1e4c5b71115 0xbd442e444589d2 0x11841ed85c6888f) (w 0xdac116833a88ab 0x8b60ce888504fa 0x9f6023802b01f9 0x1a7201dc03b03e5)) (q (w 0x1e921c1c5570706 0x1972112c2250442 0xbfc153447f894a 0x282c28c44db813e) (w 0x14562a389e289df 0x2b5a28bc41b0979 0x27c43945198a8a 0x168228fc28702f6)))) (q (q (q (w 0x1dfc05287bb0782 0x18c4008809d0056 0x111c43989cb0886 0xa1c3e4885906aa) (w 0xbe4193851f0ae2 0x29623e86568057 0x1da28fc46312b9 0xb6c1a7407784ae)) (q (w 0xd3e0b2892684af 0x1416288826d0a09 0xda2288c6610919 0x25417143698606) (w 0x1416282851a812b 0x1d7a2b2c2e90a3d 0x9b418145679576 0x31c2b345c39072))) (q (q (w 0x242441d456788c6 0x155c200426d84da 0x1de1ea80768803 0xf560258047111d) (w 0x1f622e3c17f0f49 0xcac2d245d98eb2 0x16c413645a588d6 0x674037801284db)) (q (w 0x16ac2d1401384d6 0x16ae02881fa84d7 0x177623383db0919 0xb32306c3871381) (w 0x19162ad829901d6 0xa0e14185bb1595 0x11a2074c12901d1 0xc9c1ac412987b6)))))) (q (q (q (q (q (w 0x11a60cc83d286b3 0xdca323c4a51645 0x33200ec01d075a 0x8a412640cd88c6) (w 0x28ac42a422985b6 0x1cba126c1c503d2 0x27c36f407f80fe 0x60c40d464b8d96)) (q (w 0xe4c1e3882a8c9b 0x85e134862f042e 0x19ea1e3c05d15e9 0x14a4523800300aa) (w 0x106c2a8886910ca 0x195e07889f28c9f 0x19662a784a51319 0x7b43ed825505a1))) (q (q (w 0xb6c15742558ab2 0x24447d42d18522 0x23e2a7808f05a2 0x23ea048c0eb0715) (w 0xb7417087f10116 0x12942ac808f0a86 0x1b72047c54f0522 0xaca075c72305f2)) (q (w 0x73425682351472 0xa4425281ed0432 0xb320f6c08f0a9e 0x15640f682910116) (w 0x12b411a82b28117 0x952168c54f039a 0x22c16882190122 0x7b432e84c3079a)))) (q (q (q (w 0x12942ac8005011e 0x28e4478408b8522 0x1972047c54f039e 0x12942ac81f10f46) (w 0x23c04580070522 0x2632045c291094a 0xe1c56c408f8a9e 0x8bc2af40918ab2)) (q (w 0x3ce07988e483db 0x8be35b81730de9 0x9561d983ad1329 0x90c1e084270f2d) (w 0x18e41a985a30b42 0xe8c340877f0d16 0xbd4412857112f2 0x1fca168c6830ee6))) (q (q (w 0x166437842f9852e 0xc442d9849486a7 0x27c0bc43ad8342 0xe4c1ca848282f3) (w 0x27ac533814e8727 0x79445f448389ce 0x29844de83210986 0x12942a781c71472)) (q (w 0x124421c8a8a8643 0xaf2247c39b091e 0xb5a15dc2bb160e 0x2d82124c75f0492) (w 0x2dca24ac19b083a 0x154c28b45458a8a 0x3a614d80e88a2f 0x1112038c19f00e1))))) (q (q (q (q (w 0x156c4a6419f8a8e 0x11162d8844e8537 0x2cca115c4530455 0x64444d444f8a5e) (w 0xf462a683d088a7 0x29a2d1c5bb0f21 0xddc22a40a78756 0xeae2ac84c686ef)) (q (w 0xce456d87cd1465 0x70219cc1e90db2 0x23c0e38a43116e 0x71c469408f894a) (w 0x706252854f15ee 0x19e41c8846d04d5 0x64285820c84d7 0x71c0e08321095a))) (q (q (w 0x23c252854f15ee 0x9ae2bc826a811f 0xbf4413822310a5 0x1a0c3b9868b0bae) (w 0x115613f8b7a8643 0x2772263c21311dd 0x293a285c63b0f7a 0x19cc305843d07ba)) (q (w 0x28f434c87a909fa 0x118c348877f0492 0x2b6c16443f387e6 0x104e17f841289fb) (w 0x16c427384b31165 0xe1422b44b38a96 0x1544252819f0732 0x11f413b8846870b)))) (q (q (q (w 0x45401a80a484ef 0xa9420c819b10e2 0x1e8452b40a581be 0xee416b419b8656) (w 0xc842af42a58776 0x130c27b8ad285af 0xeee2c089ac8773 0x10d222bc5470ca5)) (q (w 0x812092c1250896 0x10d60e38a430f9a 0xd62225c4bb0855 0x7a41d545798c72) (w 0x16061c581f28757 0x28c22e9c33f0ba5 0x16dc449460b962a 0x131401c82588c77))) (q (q (w 0x7a4335403983de 0x8dc1d984f484b3 0x9262318248846f 0x158a137c27b04dd) (w 0x154c43b427b8a8e 0x5dc235899c8767 0x15e435344f58656 0x19762b884f48af3)) (q (w 0x18c431b87a90199 0x15e62bc85d4819b 0x8e22e8c0650ba1 0x341c04631803a) (w 0x12341ce8584801b 0x2f40064381887a 0x11940b8859d0182 0x2f623187b8801b)))))))))) (q (q (q (q (q (w 0x27320b8c03303ed 0xdaa0fbc2950152 0xe762db836711aa 0x1534136831312c5) (w 0x2b32189c27f0622 0xcbc1cd8491043e 0x295c2d28939100e 0x1a2431c877f0f52)) (q (w 0x5dc3e0868b0d02 0x1714387421f8656 0xe6e188870e865f 0x23f21cfc39f0741) (w 0xd521d0c52b0a66 0xaac38744918316 0x23a42a484cc8557 0x2222266c5550b6e))) (q (q (w 0x4043ad454d8b86 0xa441af8361139a 0xdb21afc5550e0a 0x117a2c2c3110626) (w 0x1db4499459d915e 0x260c28e899c8b4b 0x11e409245c388c6 0x24cc3128760824b)) (q (w 0x22c4575843488f3 0xbfc220831a8b8b 0xc6e2af87e30826 0x1c3a312c1e10d61) (w 0xc41634661952a 0x256c387466b8066 0x209c11182a68ce7 0x110436e422385fa)))) (q (q (q (w 0x2de42e287c2854f 0x18b419b45c58e1e 0x120c4be43378422 0x2252227c647089e) (w 0x15444b2462d8b52 0x7c401e899a8c8f 0xa6422389450646 0x6c4045870f050a)) (q (w 0x7c62a88b28807b 0x27fa33ac0e70de1 0x19d41658323085a 0x55401e81f1000e) (w 0x224425680230ae2 0x13dc2a385510a0e 0x1c3c0c484a5008a 0x1b2201ec8950116))) (q (q (w 0x1ce401e81f18012 0x1c8a01ec7170c5a 0xf638b803d0e22 0xe62216c6af01fd) (w 0x115c398437186e2 0x15c43ca403d807a 0x3be077860c8ceb 0x1ce217bc2f70c25)) (q (w 0xc46174831112be 0xeaa19ec33d11f1 0x10121d5c5290a5a 0x1fa306c6a30fca) (w 0x21a233cc87d082e 0x19e438b467b8a52 0x1b6a33cc731007a 0xeac2b6468d8c9a))))) (q (q (q (q (w 0x24a1d5c71714a2 0xeae1d5869d807a 0xf41d585b7112d 0x2cdc29487d08d43) (w 0x19e42438b210842 0x14341a646cb8e2e 0xeac33c80450122 0x2a4a1a6c7170c8a)) (q (w 0x102400387f90a1a 0x14fc3e889f30fba 0x1b2c322834d0a52 0x1c5c35086ff0c32) (w 0x1a8607a83ab0b6e 0x1c5c35080090d8d 0x1a350c3ab0b6e 0x1914148824d01e6))) (q (q (w 0xd32126c71703d2 0x1fa1a6c6570a7e 0x1c5c01e870f049a 0x1c5c01e807e849b) (w 0xf41a686f0807b 0x19e40f4824d02aa 0x1ce434e86a10e2e 0x1b7201ec3ab0b52)) (q (w 0x1ef43af424d95fe 0x99c09f434d93fe 0x75c3bf83b884cf 0x15c4412882d0d22) (w 0x1bc441987208757 0x16d43988155054e 0x1c2c2948a990756 0xf4143872f1522)))) (q (q (w 0xee62a882f50d92 0xf1c31c84910d65 0x122c2ea81d70d4e 0xc9c17a85b50e62) (w 0xee6364803d0772 0x193c39881d70915 0xee444a856d1496 0x85a1dcc6c9007a)) (q (w 0x1b7459582130a02 0x15c4231864d0fde 0x2a441fe85490b06 0x1b242b5873113ce) (w 0x23c2a883b90e1e 0x3241dc870f0b06 0x11f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(4,16711606425),(6,6937277362004290026742704670760985),(9,515044718680813029445344657553),(13,125355601207437),(14,1613965),(15,139103321989303),(20,436884902009806879),(21,4611978782643293782045),(28,8781690615065086386311),(29,74357461319984127709347991),(30,16711999542),(32,59848580340445931772117127),(34,1121527164602957921),(36,129757741613220),(41,6383334645262242160775),(52,7121258456903845126292),(53,1139537711398125655),(56,8301967182756440096913),(57,8301967165713808564359),(58,571993285661066193087746924678),(59,131402243891334),(63,136904500232375),(68,299612320325443395514253123604),(69,127008962437301),(70,62870636653085369849487502),(71,1121523312150192152),(72,1040455773166428295),(73,1867944),(74,9076897086833354563739),(75,63475284052849770200481939),(82,1013428127484076185),(83,1035940627458949294),(86,5679683829273023445862783958327304),(90,1139537711398584407),(91,98966516703367),(94,4612231007314452684855),(98,423386195876323335),(100,16711999612),(102,1445708812538994720),(106,135802303979684),(116,968376734893375635),(117,105563586273341),(119,8523368657784919023751),(121,1040449723704950919),(129,26296424243129542303227924),(136,31133049881308641494245398),(141,1022569303526504009374862876676),(143,1270082716897075218),(144,1121530463137833176),(146,9224385467181551575197),(148,1585320400450224159),(149,6936816843472422781061918690951172),(150,1387176309222187044),(152,139104932913345),(153,3579060199205053571094),(154,9445872482559699771552),(156,703187724824897537175839735820),(161,7564052382712339865754),(162,6678482549341814923397),(163,15237470023728966582276),(165,945889561694426729069674815510),(167,139103724937380),(170,563003284097769503),(171,557121078272726585324201902213),(173,1711436584387518493),(176,4021822604766240948252),(182,864777999537676313),(184,1035927981531652233),(186,711654512695975969),(188,10330415388002196004872),(195,51509349549918677013035279974718914564),(205,4501428928088258117663),(207,1121522216464916676),(211,126457864577158),(217,188022595969046),(219,250083535267882063511752671273),(220,13909885416423077429303),(221,8215222669483448878810430521417749),(224,1040457420152053892),(229,68009604521225754697244822),(233,5755947168027520802878),(237,29319661106850702263787540),(238,3800466176181140906025),(239,18135916674775919785852948),(246,68727597793372),(248,16711606296),(249,74357461319984127709347974),(251,1121499673456222355),(253,62870046294216368882516103),(254,7121231435306550722696),(255,15385147558008749203476),(259,115465033783040500491018265),(264,216057927548972),(271,13909390020464536461343),(273,14020912673427523215380),(274,544995482657988640),(275,140752924811429),(276,12819341489),(277,1139544861244399773),(278,9445602253387179745425),(279,8264852992934283845665),(280,26296165957179615255666708),(283,138554371768461),(286,4095636594410358423596),(290,15238050989730165088281),(292,1720443783642538031),(294,99515802632220),(298,1121523316177870989),(299,860291444891828382),(300,1040437629076971656),(303,1867817),(304,1884201),(307,5111721884058499449252898944483468),(309,15054263595285581774924),(310,139103590424753),(311,12483698833),(312,1139534413736255647),(313,9445746381770133381279),(315,77379554463065167250063519),(317,136904567431383),(318,1261029338288168967),(321,1071986468787331217),(327,123708011634845),(333,7932955736241568268447),(338,210015110176847),(339,85770296369245),(341,103365100077108),(346,2031844),(348,1697908740726382630),(349,767611684168060962188527058950),(351,124830113815955904131424281),(353,37781330218940160975044630),(355,104465886920854),(359,99517413433477),(360,13909408037609878831157),(362,105559626096665),(363,563016477566214189),(364,126035017979635242799349786),(369,9076897086833086128283),(370,1540298698834763846),(374,232759023736076107084845989908),(379,15089999637986056552494),(380,860288146155643045),(381,1387141674538803220),(385,106115557081245),(386,609134207144267341509550129302),(389,9445602263833949544608),(392,58337644480870584932368415),(393,139101174407345),(394,1139516821416157343),(397,4612231007312170688537),(398,1139547608681193629),(399,5192774760215999110610611526664224),(400,1697925782686834733),(407,106115557081140),(410,1720435537103675423),(411,19345137664825822487609374),(412,1040437629077069993),(413,106115691282591),(414,1040437629077045423),(416,1867879),(419,1076465876877131958),(420,105565935550622),(421,1139535514053419196),(422,37782510954681564624494617),(423,10330424396301230874632),(425,10603913271),(427,8301850071023783952520),(428,11806353092075787198481),(430,116011228913830),(431,75263602133745854196228249),(436,77378373754329416970010781),(440,1031444175261311109),(443,436896997912608790),(448,114860939934234693262360653),(449,8523409190731657134287),(450,9187519006129992007815),(454,9482747981601068327108),(456,224306412503116),(457,123160269340877),(461,139101174472756),(462,1121502422839500960),(463,1711436586065436741),(464,7785390790851347792020),(467,1585335794821341216),(469,4990044759105381678589906843525170),(470,1139534413736353951),(472,855784545857036423),(473,136904567357655),(477,623997043955529875444626571442),(478,3209981195944106106905),(479,8377581055865370199753447348756550),(481,1108012517094187174),(482,139101174472881),(484,136905708314817),(485,391851654179627039),(488,9445872482560035332255),(489,74961665921310322167300244),(490,218254735982601),(491,1040449725315408017),(498,123709689569425),(499,4021840617514677665836),(502,7563957791726800871560),(505,115154796463732350423556174),(511,188022327492687),(512,127008962699471),(513,8522940745441641685017),(517,999917878962077875),(518,11363757329598631878681),(520,11363757328498919055401),(521,11363757328498918924313),(532,1153060608197550268),(533,14094852763866106617878),(534,10330933365181732036628),(535,15053106167432971141196),(536,18135842811238431282331656),(537,139104932864215),(538,1031430429688012966),(546,1139544860908855470),(547,37781330218939061262123040),(548,139103322218702),(549,945889556972060246200029601814),(550,1153060607526084765),(551,9445872510600937775273),(553,67102135271649454511538321),(554,125357279027321),(555,136904701681889),(556,138553499295900),(557,16711876801),(559,217709812637772),(564,614085967227522781280963051668),(567,1540281106178498585),(572,4612109387032487518233),(575,1040457421293019302),(577,1139544861647347933),(583,871547570167862391244243435552),(586,9187491959239500570760),(589,96725429056282854917668884),(593,224307217989731),(599,103374594981762691779411975),(601,9335083933376794034340),(602,15238051037014467027031),(606,136905708208309),(607,9003042556543501901988),(610,130857387475110),(611,1135012671898640540),(612,1139536611954204825),(613,136354743959582),(614,9187455935941650587801),(616,1026943867255783465),(621,11363757328497979400217),(630,136354475606112),(631,77380034145971123476807814),(634,549492487027695647),(638,9076667379610442629286),(641,1153051260939264175),(642,9445795941709147390145),(645,4612077867333123825689),(647,136350717411356),(648,37783433305411993916276796),(649,13691822245),(650,1121523316177797284),(651,136903627546777),(652,139104663568484),(655,4612122918174616682528),(657,1896082519909613618),(674,139104932913368),(678,1153027618217648285),(688,136905708208180),(689,136905574064343),(690,6973432263148120498208),(691,4612122915424159850521),(700,37782510923156366763040785),(703,74357940935341591244529842),(704,609136323133382044984095867014),(706,1153060605781254304),(709,1711436585126035516),(710,15385147558008279416877),(714,1819488887765319724),(716,5838921759),(718,29319956349332572229263364),(721,1013416031178457247),(722,4612122897831369629721),(725,62870046294220767264604295),(726,1153027620231053345),(734,2029313002488157380616),(735,1765472083670319150),(736,1365185175439622160390),(737,3579082729298287919126),(738,69521499638481540942135348),(739,4464404832802060869649),(740,124824616366432827151122451),(741,222652312633348),(742,1842001386330562566),(743,74357940741665912788271252),(744,7674624745370176069774),(745,9187347844052699832473),(747,3547445),(748,56826586148181901351099326660969087020),(749,4021840609816753848364),(750,193520556802127),(751,418470887030793752442518601744),(752,153387912511564),(755,4612122917624860950560),(756,3514649),(757,3547417),(758,3219739),(760,3318043),(761,3350811),(762,3514653),(763,1139540462057037993),(764,3547423),(765,3318049),(766,9335151485721131688095),(767,3219749),(768,125354795540508),(769,6247229764068414440926157362839558),(771,30829305680793252013326340),(772,8523404687681248616600),(773,9445602253386777075865),(774,1724930340168450070),(775,63475357754257671850197139),(776,222105241501740),(777,224854020571180),(780,8523260544995784310824),(781,37783433305389451108917273),(783,762589200042650530362150666244),(784,10330415389651463372805),(786,1103486374592766121),(788,3547447),(789,222657145061452),(790,139104932913381),(791,1108012515215138985),(792,8707750515283405938852),(793,9445602264933125587089),(796,3547457),(797,1121519466880442520),(798,3252549),(799,3449161),(800,3514697),(801,1878068121400131634),(802,118209782268051),(803,136904701386933),(804,609138741169542762573115752582),(805,7895909108658213396501),(806,4612235510914549817373),(807,633900564269808413491684753561),(808,1026915284316102793),(809,136905574113505),(810,3514711),(812,127008962420909),(813,73752887527039391577047177),(814,563003285909807135),(816,98966515687445),(817,105565935476894),(818,1121523316177813670),(819,126454038732824),(821,104465886683271),(822,8052884153005523859052699559600149),(823,1121520016703365301),(825,9445872513896452309044),(826,4612172442925433061408),(827,562997785868541983),(829,140754200355043),(830,1396163716932083743),(831,1031423831812767891),(834,563017031751532604),(835,544971293200973856),(838,450657327019078901515644575798),(839,14648255077280829849604),(841,17249017980),(842,9002835366219214913669),(847,125354929758238),(853,702640713217089569),(854,711647910324084761),(855,92368640614409),(856,134702926586022),(863,702645111263600673),(865,92369178107928),(885,75263934305763913476087965),(894,16711950551),(900,15436415097),(901,1121530463137751193),(904,136904567169207),(905,563003284097785885),(909,125356540370998),(915,125357211312192),(918,1867897),(926,125358687854678),(941,1107989974220185750),(942,846776247090651269),(943,210015110283326),(944,1720443783440949279),(947,8449478080004806123673),(948,3383639),(949,3383607),(951,18740379584583234373206036),(952,4612100385331395133472),(953,3416445),(954,7564052382712138514580),(955,123710025072799),(956,9039760383413524357277),(958,99516071190662),(959,3383679),(962,56826191963905616159858828),(963,87421443301508),(965,227056533880894),(966,15905816676),(967,1031424932129906845),(969,12986944728737795022865),(970,37783433354935644885319712),(971,4095636601008770613294),(972,1153027619224346784),(973,3137889),(974,1724931989905735712),(978,544971293066657824),(979,29319919527919614859722784),(980,3514721),(981,29319919527907518889558048),(982,1445708813008764960),(983,609136020532996765649718132870),(984,9445872513898734166197),(985,544988887534764064),(986,1031424932129742981),(987,210015110414398),(989,1720443783441031223),(991,544965795038658580),(994,4058707070319363227680),(995,869283249036443676),(997,135802303979668),(999,4095641104608263618604),(1001,1153060608197492924),(1002,16980549752),(1003,16980549684),(1004,3320765255823988736044),(1008,1098981675319402643),(1010,3449175),(1012,139104932896956),(1013,1950091627557322772),(1014,86321931657268),(1015,84122639171612),(1016,1098981675453816980),(1017,105015844151461),(1018,3416373),(1019,609134207144267343705889005718),(1021,855784546259771542),(1022,869294245496037512),(1023,1884261),(1024,106114214822024),(1025,9445602263833748177041),(1027,210013231210558),(1028,1697913690206511135),(1029,1040428282288341127),(1030,1071980420332527792),(1031,10330320810210863775751),(1032,11275280487),(1033,118207768879236),(1034,100615582834820),(1035,106114214838408),(1036,9445872482559699689625),(1038,11806353092075787296797),(1039,19647258425753689154420768),(1040,2398346975800010735636),(1041,1585320401456848913),(1042,208915598639164),(1048,972869339471618183),(1049,86321931657350),(1050,1720443782971187231),(1052,1153027620096704671),(1054,7969754636151019479173),(1055,554661822473859659052858130574),(1056,9663881225),(1057,711652310518341665),(1058,125906699329705),(1060,1031423832416821381),(1061,139100905971886),(1062,77379554476576516559077533),(1063,68727597662268),(1064,37783433305410893599178784),(1065,1387141674270367780),(1066,1121496924677243028),(1067,1396149973036736550),(1069,2810167),(1074,140754200477877),(1075,609136019573621941037767655577),(1077,945889561694859127416836333655),(1078,1153058409308528856),(1081,19647332235247982129446932),(1082,37783433305411993916112928),(1083,136905708314840),(1088,28412966809694825110355993),(1089,1153027619626934417),(1091,869299744127836317),(1092,1153027619291390109),(1093,140754200477925),(1094,1376357),(1095,218254266122244),(1097,1153058408838643864),(1098,140754200355045),(1100,9445872497404247711892),(1102,117658348167263),(1105,1098981675319574661),(1106,75564874335441879278280861),(1107,103366240837765),(1108,1720435537305329726),(1110,9076653868811292082326),(1111,1787959290313760772),(1112,1031427681043259561),(1113,1153060609606852796),(1114,1108012517093875847),(1115,1040433780048076967),(1116,217707194990636),(1117,217709342736460),(1118,124807187701924),(1119,103915996954781),(1122,124806717800596),(1123,1098977826827509908),(1124,16980582631),(1125,139104933036261),(1126,16980582646),(1128,1040457422433992870),(1132,18740379517029239962648584),(1133,3449113),(1134,19647332235236435579535368),(1136,9076622340863510519943),(1138,1040432131183132807),(1139,1396146124611698710),(1142,222657614962764),(1144,1031423832416747653),(1145,1107986125795221654),(1146,1153052361591742640),(1149,1040435979809628310),(1150,74357940782199410422628500),(1151,6494006103054195196039),(1152,9445602257235940212895),(1153,9445746381770133438623),(1154,85772108734599),(1155,1121500773102297223),(1159,1720443782971244575),(1160,1121499673590669476),(1161,1121500773102297238),(1163,10603716663),(1164,968373436358566035),(1165,4612122919274463871008),(1170,1026918033095172228),(1172,1720435537305067551),(1175,815247201072816281),(1177,1396146124611641369),(1178,3137817),(1181,544953148775759880),(1182,869283245211238428),(1184,14094897806459651350560),(1185,1441220604597854240),(1187,77380587620352029118341288),(1188,1585320401322639391),(1193,3320765255821304053764),(1194,4501428928088392564768),(1195,19647332235236435579551764),(1196,76473561164703735578198173),(1201,12953534641),(1202,136905708019893),(1203,8523395679381877997718),(1204,1153027619625877520),(1205,2398346975800010866710),(1206,1040455223410417817),(1207,7674633752569565028492),(1208,7895918079571503816727),(1209,139103322218524),(1210,7674638256168252850309),(1211,9076667379610442653865),(1212,14020088513050138124341),(1214,1153060609606852828),(1215,15101280465),(1217,29319919527919614859411478),(1220,9187514495383337353363),(1221,972865490711117959),(1224,1099008066954502308),(1225,5903665252851260727429),(1226,1121526065091354820),(1227,52896666541324006669254792),(1228,100615985488004),(1230,4501442454832206561312),(1231,1121527164602982497),(1232,1842020078028251140),(1234,68727597809726),(1238,9224493560170953719986),(1239,1387141674270367764),(1240,1396151622304178198),(1243,1477295581440802824),(1247,544953148775776276),(1250,609134207218058826352623337622),(1251,6235715653377287422097),(1252,1153058410180960472),(1253,19647332235249081641074710),(1254,1121499673456427156),(1255,16711950489),(1256,136904298733721),(1257,16980582615),(1258,139103590695076),(1259,792726454291079303),(1260,7121289985950399848601),(1261,11806208975238779346969),(1262,1441187618913247257),(1264,968373436022988947),(1266,11437373174605322559513),(1267,136904701575349),(1268,4058720597062372016160),(1271,136904567357623),(1275,1031424932129833108),(1278,1031424932129874068),(1279,96718677692073663508422681),(1280,15237433991081509568534),(1283,127005338443912),(1284,1040435979809603750),(1286,3320765255824324354092),(1287,77380587377124659394543656),(1289,711647912471830561),(1293,13909236889828251287559),(1296,1540340480276619286),(1297,139103322087600),(1300,6936791010669057196179),(1302,869295345141883030),(1306,1153058408234393753),(1307,1400686561704026167),(1308,1099004218327728277),(1309,9445746381771072995481),(1310,1720443784515035223),(1312,9076798001593970114583),(1322,8781690628261239111814),(1325,136904298913985),(1327,7969754636150751002757),(1328,135805055443108),(1333,16980582629),(1337,7969961813278951940243),(1338,563003283762044957),(1339,138553901154425),(1340,1720563079982800927),(1341,125359358943328),(1342,126458870571104),(1345,999917878961578119),(1347,10330469432297236119560),(1348,139104932790487),(1352,136903760986136),(1353,96768366002309),(1354,85765463941141),(1355,8781690619463803961513),(1356,1040455773166313607),(1357,11437373172956055117849),(1358,1108016365720846375),(1361,9076766458802244731033),(1362,7969961801733610045587),(1363,15237433991081509568537),(1364,12618009843414642122777),(1365,13691822229),(1368,1860043277261791294),(1370,37782252628212986168188974),(1374,4612109404625479065625),(1376,1387177408666705956),(1377,1720442134777831503),(1378,30829748429675369062522886),(1379,1441256888481579040),(1380,222105711403052),(1383,1072075721353374567144484126761),(1384,13691822217),(1385,1720442135247331383),(1389,106115691372716),(1390,9076897063191639670932),(1391,9335065917328211706009),(1392,1153060608197492932),(1393,1013416031312847008),(1394,117661570228367),(1395,140751448440943),(1396,1013416031178530975),(1398,1099004218327802025),(1400,77378373736312819101728927),(1405,105015642783903),(1408,6678405983748827086872),(1409,6678482547141717557264),(1410,62870599701049876713406600),(1412,824254950418931862),(1413,11363685274753373192237),(1416,14094753691269427855407),(1417,1013416030373142685),(1419,9187491944945446731924),(1420,9076667382909313130665),(1421,136905574064311),(1422,96218610188421),(1427,16980582616),(1429,9002826355171669549204),(1430,10330568524684251570196),(1431,1720442132025958439),(1432,9076838540036319576233),(1437,1035927981732978822),(1442,8523220015354763010198),(1444,1026943871618064480),(1448,136354877866025),(1449,126456723087424),(1451,1026904284836732952),(1452,8264843959344669401113),(1454,945823066051981443245023961132),(1457,609138741169542762573115752581),(1458,10404391531424638009371),(1460,126456051449897),(1461,125354526957592),(1463,1062975419832369284),(1466,125359358795872),(1467,1026913084621398046),(1469,15302197369),(1471,15436906617),(1472,125354527105048),(1476,1376377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2634834,get4 s2634834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2634834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8c36485b70c15 0x28843324217811e 0x116c2db864e8773 0x1f9416081d70772) (w 0xccc35386a30c52 0x85c3788761019e 0x4c439c872f08c6 0x23c39189d10e62)) (q (w 0xf438782870d92 0x1c4198aa4842f 0x1c2c41e85291532 0x275c00342c18836) (w 0x1f843ae81e504ca 0x1524057830f1656 0x1b240d282c1042e 0xfca057c08f0e46))) (q (q (w 0x11425085230bba 0x1dfc3d48a3d09ee 0x56c34886970d32 0x15c4323870f050e) (w 0x1b7401e84b70e5e 0x4c439c80af054e 0x23c39189d10e62 0x106c22d40af8d92)) (q (w 0x23c3648723015e 0x2be2a48652811f 0x1b32098c08f0d85 0x4c4367421788ae) (w 0xa1c5674131842e 0x9740db84e4842f 0x18ac3cb8671041e 0x168421383a30782)))) (q (q (q (w 0x1a9c41285870f76 0xa1c2b882170d36 0x273c39841b785ea 0x5ac4ce41318262) (w 0xf2210bc46b0666 0x23c049425d8aa2 0x99639185510792 0x6da160c1970b55)) (q (w 0x143444a43b9864e 0x192445a806d0106 0xadc2a884a5133e 0x65c098808f007a) (w 0xe320cbc6c90e66 0x4c44cf889506e6 0x57408589cc871b 0x2544d682e105ba))) (q (q (w 0xe4c28082190526 0x15440e884bd07f6 0x12942a38487011e 0x2561ca8131133e) (w 0x73414e83fb0775 0xf415b8095042a 0x2561ca80db000a 0xe3404a84bf0a29)) (q (w 0xf415b85510c92 0x151c3648583011e 0x256098899f094a 0x1544252899f16c6) (w 0x4c4047803d056e 0x5764e6870e81b7 0x36c38385790d71 0x4c4047803d032e))))) (q (q (q (q (w 0x8c04a40db84ca 0x151c2848995095a 0x1ccc098899f094a 0x1fbc4e6402381b6) (w 0xe541fd89ad05ba 0x19340028003071a 0x196410c86490526 0x23c15b8551053e)) (q (w 0x15c44cf85010d92 0xf40988265094a 0x5540db86e8800b 0x227419380050e1e) (w 0x4c4047803d096e 0x166437b400584ca 0x1601e8023000a 0x8e2a884bd1522))) (q (q (w 0x1c3c01e84b70771 0x23c00287030046 0xc9c01e400584ca 0x223204ac2650047) (w 0x1c02002c005011e 0x12dc28b870f036e 0x14132803d011e 0x1b52002c6c9012a)) (q (w 0x25600286cf0c5a 0x4c427f899f0e65 0x106c2a2873881b7 0x1aca0cbc095000a) (w 0x1bc431c82c106b2 0x26542cc86a7074a 0x1cbc38084f11152 0x99419380050e72)))) (q (q (q (w 0x4c44cf84f7012a 0x36c04784a50b02 0x9542a8803d056e 0x1ccc06d81970732) (w 0xdcc273899481b7 0x15442c080030e72 0xf4002808f056e 0x129406d8395072e)) (q (w 0x144c4ca40038e66 0x106c4368507095a 0x151c252899f0006 0x25406d83950e66) (w 0x23c38084dd0262 0x1606389708007 0x1c3a047c3870989 0xdc428a409593ce))) (q (q (w 0x2fc54340db839e 0x1084057870e8263 0x2be04a800301ea 0x2bc04a84170e61) (w 0x14f452088d8815f 0x65e26284c103ae 0x167a0dbc6470e1d 0x64435780ff126a)) (q (w 0x117424281630132 0x10542b781430eea 0x22fc27b854305c6 0x15fc2008399070a) (w 0x196410c85490526 0xec4cf85010e1e 0xc07a8421070e 0xadc0578487012a)))))) (q (q (q (q (q (w 0xee2528551007a 0x1abc0b685bd0de1 0x6dc001813b00fa 0x229417382af007a) (w 0x75c01b803b0a72 0xe64332801d074a 0x10041c38385116a 0x1524149857f117e)) (q (w 0x25400180f50842 0x1c3c32c8219090e 0x1294057899f0a02 0xb8c04b403b8aa2) (w 0x7cc2038409000e 0xa4c2bf80db0076 0xf415b85510432 0x1c3c32c84a50a92))) (q (q (w 0xc07a84210802 0x267c2808487012a 0x1c8a01dc093015e 0x4c43784097836e) (w 0xba41aa863511b6 0x108400389190fc2 0x281c58e8043006a 0x152407a81e50c5e)) (q (w 0x1c3c2a88487012a 0x25c19380030312 0x36e057803b007a 0x23e00381eb011d) (w 0x259c2f1845d0f15 0x82c021803101fe 0xc600381eb070e 0x108404784f70a1a)))) (q (q (q (w 0x2cac04c80b30156 0x2542a480f501b6 0x1c3c2a88865090e 0x25c19380030312) (w 0xee057803b007a 0x2cc055808f0841 0x254387800301ea 0x23a06dc0af090e)) (q (w 0x23140e284211232 0xc07a804501b6 0x1c3c0578487012a 0x2ac0188420808b) (w 0x143459580990166 0xd2402284f70a02 0x2542a480f5056e 0xec19181b7090e))) (q (q (w 0xf42a8870f10ca 0xc05780970312 0xc16a80ae8063 0x23e3ba819e808b) (w 0x10b206dc3f70841 0x23c0a180990322 0x26b406d8399033e 0x121c04a80f5094a)) (q (w 0xadc1a48003015e 0x6dc0188045007a 0xb8416d870f0526 0x17ac049803b05be) (w 0x13fc1a38ad30d4e 0xc401e82b709ee 0x15c404b81b70076 0x23c4cf8092811f))))) (q (q (q (q (w 0x23e39c80af0062 0xf5c24086af032d 0x10841cc860909fe 0x23c2d4831d089a) (w 0x25438780f50aa2 0xc19180af090e 0x11401e82b70692 0xc60db803b0062)) (q (w 0x1a4c39187130db9 0x2bc0db8031007a 0xc62a8870f10ca 0x11e2015c17b0055) (w 0xee39d86f508e6 0x1162b88a371361 0x42f7811f0c35 0x2fc05d80c30016))) (q (q (w 0x3fc07c8139026e 0x110430e85e90bea 0xf4143841305fe 0xc0be8031013e) (w 0x1c8a000c8c90e72 0x1cc43978a5b0056 0xc446480010e72 0x1532000c003007a)) (q (w 0x207a005c1930b6e 0xa1c28384ad0362 0x12942a3803d0062 0xbd40018189112a) (w 0x267c06480310e46 0x111c25486748057 0xc0c4803d050e 0x1ccc011803105ea)))) (q (q (q (w 0x8e06487230056 0x9fc36e88890de1 0xc406485a50b6e 0x974049803d0006) (w 0x2722011c0010046 0x11e2015c4170b72 0x9dc37586f108ba 0x14ac1c1839908a2)) (q (w 0xf40d4884d0056 0x16e420b80310006 0x232439c87310dba 0x10dc0b184988057) (w 0xbd419383ab0586 0x103c05c8723050e 0x11f423c86f0811f 0x14a4295808f08ba))) (q (q (w 0xf42a881210b6a 0x1ce420b80310006 0x8c398802b1192 0x2d92000c72f0002) (w 0x1a3c1fa85c9029a 0x17c411881b5030e 0x1da445c86110cda 0x1dac15e81d91536)) (q (w 0x1a3a011c287018e 0x31c45c866d10b6 0x1044596802b8142 0xc414385e30c2e) (w 0x3240018001007a 0xcc41968463048a 0xc06480010ace 0x216c15d408f807a))))))) (q (q (q (q (q (q (w 0x31c02580470d1e 0x13dc1da8a54812b 0x220451e826b03ae 0x1954012837b0d4a) (w 0x184c45c868f111e 0xcb406383fd096e 0x1a441c085670662 0x91432f84630ae2)) (q (w 0x161a012c0a10136 0x3ea04bc2fd1616 0x31c25b8025012a 0x181445c85e308c6) (w 0x1a4430b80970422 0xcc41438571048a 0x23c012c567065a 0x4001803d0062))) (q (q (w 0x225411b408f8192 0xa041f7851b010a 0x232400187011082 0x58c04ac0430b6a) (w 0x31c59680fb01f2 0x2be0018001007a 0x19840ca804f0129 0x256018829f0006)) (q (w 0x11412d83ef15cd 0xbd40c2896b0d66 0x1c0422b825e8177 0x3f405d87231626) (w 0xa7c0578661012a 0xc01e80c70062 0x2562da80010192 0xa1c20984110045)))) (q (q (q (w 0x1c8c58987008047 0x279419680230dba 0x1fd43b584131536 0xa1c04a85e50bc6) (w 0x324001803d0062 0xe8c41240238002 0x90c3b9879712f2 0x114311846d08e2)) (q (w 0xbd44b589e5157a 0x18ec2b880c70e4a 0xc407a84b70046 0x3240478003007a) (w 0x1302011c00107fa 0x1a9c2d384f70cf6 0x11cc1e5862906ea 0x15c437889330666))) (q (q (w 0x32401185510b6a 0xf400180310002 0x25c01581da811f 0xcc43488617004a) (w 0x118c2b38245065a 0xc401d8571050e 0xf400083fd0006 0x604780230192)) (q (w 0x25d2001c3270585 0xc3c387402384de 0x180c27188ba804b 0x2740518a1b111e) (w 0x26bc2c5851d0ae6 0xa1c17f858d0d0a 0x1a0c3b9868b0bae 0x1a141db82e48057))))) (q (q (q (q (w 0x1a043b482ff0056 0xee451870e8063 0xf602580a101f5 0x23e1b583c506cd) (w 0x186041897500c1 0x176204ac46b043d 0xd6c2908289047e 0xa8c24d843913fe)) (q (w 0x1fd40ff87690c6e 0xbd42f285e30bd2 0x244c387409d8312 0x27421e81fe815f) (w 0x145c387409d8bca 0x2fe14a870e8177 0x16c41e88a790de1 0x5ec04f849a8187))) (q (q (w 0x25e410e812c8193 0x36e178822506b6 0x1b74126806d0119 0x3e618c870e811b) (w 0x1c3a07dc1bf0e1d 0xac438740fd855a 0x47e167870e81ff 0x1c3a090c75b0e1d)) (q (w 0xc04387412d855e 0x4de186870e8263 0x1c3a09cc2b30e1d 0x1d74387413b8f0a) (w 0x2ce059870e8287 0x1c3a055c0ab0e1d 0x2c438740a98152 0x5362a4870e8163)))) (q (q (q (w 0x1c3a0b6c54f0e1d 0xa443874187838a 0x65e149870e8323 0x1c3a0cfc3070e1d) (w 0x71c38741b58612 0x6fe14f81d4836f 0x1c3a0e2c2a90e1d 0x244438741c78ffa)) (q (w 0x73e2e7870e839b 0x1c3a0e8c8bf0e1d 0x229c38741d590aa 0x76e463870e83b3) (w 0x1c3a0f9c84b0e1d 0x23cc38741ff91fa 0x876478870e842b 0x1c3a10fc6330e1d))) (q (q (w 0x23143874225917a 0x8de48c870e8463 0x1c3a12ac67f0e1d 0x1fc4387425d8cb6) (w 0x9964b4870e84bf 0x1c3a135c8830e1d 0x251c387426f920e 0xa463c7870e84ef)) (q (w 0x1c3a149c7b10e1d 0x2124387429593c2 0xaa651a870e853b 0x1c3a156c77d0e1d) (w 0x27dc38742af93fa 0xace3e5870e8563 0x2da15dca730e1d 0x35438740b7853e)))))) (q (q (q (q (q (w 0xb063da870e81ab 0x1c3a161cadf0e1d 0x23ec38742cf95ba 0xb6e58c870e85ab) (w 0x1c3a170c7670e1d 0x28a438742e39602 0xb9e458870e85cb 0x1c3a178cae30e1d)) (q (w 0x2c0c38742fd95d2 0xc1e44c870e8603 0x1c3a034c0690e1d 0x29843874309925e) (w 0xc3e3f0870e861b 0x1c3a18cc4c90e1d 0xa7c035431d908a 0xd1e2fe870e80d7))) (q (q (w 0x1c3a0a2c1450e1d 0x168c38740ad815a 0x2d614f80b48693 0x1c3a14fc3570e1d) (w 0xeb438743578cde 0xd6e4b2870e86b3 0x1c3a19cc3390e1d 0x22c38741c18382)) (q (w 0xe0621a870e8117 0x1c3a1c1c6950e1d 0x1614387435f86be 0xe361ce870e870b) (w 0x1c3a1cac3a10e1d 0xc4c387424d849a 0x7de0fb870e8627 0x1c3a1cbc4cd0e1d)))) (q (q (q (w 0x196438743118622 0x30e061870e873b 0x1cd2046c08d0e1d 0x1cba1d0c7370002) (w 0x1340bc43ab86a6 0x146c1d28048809b 0x135c39f417989d2 0x192c15143a58002)) (q (w 0x1ad218bc2e9062e 0xdac36f819d009a 0xc8c2db827f0016 0x17a41d2870310ae) (w 0x1dac49986f30c3a 0x8b435a43ad8c2e 0x17a40eb804d040a 0x16dc13f861d075a))) (q (q (w 0x22ca116c3a50e06 0x89c21881bf05d2 0x81454980430362 0xc5c1b243ad8416) (w 0x178c3b588570646 0x4d40ce86b5009a 0x1cec0be83ad03ae 0x8b4209874104e2)) (q (w 0x9fc29782870002 0x1b7c1d287030b6e 0x1dba09ac0f50c96 0x1bcc002833302ca) (w 0x3d436f864b026a 0x4d63ea822a800b 0xae220802b0abd 0xac23080310919))))) (q (q (q (q (w 0x11042af86890f52 0x65c0cf81388057 0x4e009832e8063 0xbda0b2c2310961) (w 0x1474326419d85d6 0x1bc417e872283af 0x276a115c333064e 0x8b61a886dd01d6)) (q (w 0x101421584bb0e69 0x1da43bf8a01048a 0x118c063855f0d02 0x52c20242458e5e) (w 0x52e3bf87691402 0xf541cf837b136d 0x22e45068ac5093a 0x26c2dd81a1057a))) (q (q (w 0x1c8c14380890642 0xcb422e847108da 0x52c15f822b0662 0x108c26987350806) (w 0x91426f87310e02 0x1a2431487730c82 0x1bc434586830d02 0x3d406385990abe)) (q (w 0x52e2b8855d0e5e 0x137c2a5844f0e01 0x16cc39a83a10e5a 0x1da43bf80c28457) (w 0x1acc23288230cbe 0x1cc40cc81ab0de2 0x43ff40c38586 0x14ec5558138848b)))) (q (q (q (w 0x1f4c45984b30752 0xaf60b6839b0b62 0x1cb40e082d10abd 0x2cc20e0c735064e) (w 0x6dc0598031073a 0x8b40a585570382 0x1cd4252868b0c72 0xc9c2af82d102da)) (q (w 0x7062698b890e5a 0x8b6292853501fd 0x97c373816b0621 0x97e0c8816d05c2) (w 0x18215fc16b1291 0x25043ec406187de 0x23c18a88388587 0x2a4422d408f8b62))) (q (q (w 0xb0440a42e181ea 0xbf61cb835e85ef 0x28e218ac0bf0259 0x6841a44317844a) (w 0x77e06381de8343 0x2a9c554844b0235 0x1dfc3b48463018e 0x139c2fb411b8142)) (q (w 0xcb619185668643 0xd262c7850303e5 0x5f417f809f03bd 0xdee2d88ae082fb) (w 0x10aa006c46f0019 0xe5e3bf876908c6 0xb0a1d2c3e10f25 0x10f421c82211286)))))))) (q (q (q (q (q (q (q (w 0x25e40c48b110f4a 0x18e42b882f5104a 0x1ea4340877f0d16 0x43a161c55f0d12) (w 0x20821d6c05101c6 0xea413343b585e6 0x23a133c459003a 0x134c115408f8332)) (q (w 0xea64e887368457 0x135c380827106a5 0x10cc39b43538e5e 0xe821a9c3a106a6) (w 0xf8c19043b7899e 0x16cc25384df141e 0x13fc47a432186a6 0x16cc1908b7f08aa))) (q (q (w 0x8ac1db432186a6 0x14642b1874c86a7 0xdca1a9c22b06a6 0xdec2bd8a2306e2) (w 0x139c224859304da 0xc842d983530a96 0xc86535873684db 0x1b7437883bd0009)) (q (w 0x9c409a88cd0d92 0x1cdc136822b13a2 0x8ac19080930456 0x24e26b83a0800b) (w 0xeaa09ac4770731 0x1cb2115c00506b2 0x9b626f8701063a 0x8ac1ab82718e6e)))) (q (q (q (w 0x4b2002c0050736 0x8ae05f87d70736 0x1cb4190c3b70e65 0x1cd42d7844e86a7) (w 0x137c380854b09a6 0x2cbc42b435986a6 0xdc6198876b0efe 0x744187803b000d)) (q (w 0x6440908b090a4a 0x18940e8403b8762 0x266405981430706 0x22c5c0403b8076) (w 0x13e423883be8287 0xa963bf8769054a 0x1c020a1c1430ccd 0xc9c16842e785ce))) (q (q (w 0xcc416b8594861f 0xdce15387388663 0xdee20c81ad14bd 0x12c21d5c20d0e01) (w 0x137c26e874d02da 0x8c400c870106ae 0x137c39b43b1802e 0x10641d88116876f)) (q (w 0x2c4398837b035a 0xaec003437b8e5e 0x1d0a1d8c419035a 0x137c26c870104aa) (w 0xef601282aa8777 0xec400380a90775 0xaea1ddc72f06f6 0x106c15481f706c2))))) (q (q (q (q (w 0xec400383bb0e8e 0x29ea0fbc72f06f6 0x155c1c383050802 0x2ec3a3819914fa) (w 0xaa639781f701c6 0x1364380831d0e85 0x29f43a342bb89be 0x14fc09643058176)) (q (w 0x281c197431d8a52 0xc1426f82bb0e02 0x2ec3a382a9021a 0x1545c442a98e5e) (w 0xdee3a3810f060b 0xaee05d82bb0e8d 0x7bc276805503f9 0xdec15d832f038a))) (q (q (w 0x1d1c53e80e30176 0x6dc38041c58176 0x7dc15481c483df 0x23443a641c58e5e) (w 0x127c1d784dd0a0a 0x20c41ab85bb12fe 0x11ec1cc8701006a 0x45402a8a8308ee)) (q (w 0xd60d6841901c6 0x106407183050229 0x7dc0e28035035a 0x1fb41de40358e5e) (w 0x2a405f80fe838b 0x7de2d88384817f 0x20020fec0a90455 0x85c300422b830e)))) (q (q (q (w 0x1c6c09889d90d3e 0x2dfc12c88b70ae2 0x71c106820b036e 0xd45c4827f054e) (w 0x694409810e838f 0x2e2411581c70fda 0x202c5bf41c78e5e 0xc6413f81fd000e)) (q (w 0x27120c3c1870e72 0x40429785390af6 0x40618382930216 0x93c29d81970ce5) (w 0xd940c3820301fa 0x1ce43eb839b0b62 0x61e5c4827f038e 0xc7a0e3c1fd000d))) (q (q (w 0x15c434f831108d6 0x80e12a800683fb 0x1c1fc87f70529 0x80c0fe83610566) (w 0x41408681c70e72 0x9fc0b181990212 0x41602d8055090e 0xb7c084cb3116fd)) (q (w 0xaac18e836301f6 0x95414a827f0566 0x3ec084410d8152 0x1a63f680688213) (w 0x214426c83e10601 0x41408682e90ae2 0x1cbc01a80070e72 0x2e240c3805b00aa)))))) (q (q (q (q (q (w 0x1b8c0c08300821b 0x1c054825509b2 0x1a602d805500d2 0x49c159831d0211) (w 0xa5412a8025038a 0x1a400381750152 0x17402d8055021a 0x1cbc01a8b89030e)) (q (w 0xd4397810503ee 0x7da034c1871712 0x1f5c2d883470202 0xdcc012826c8203) (w 0x1cbc03484370202 0xd601a84871712 0xd6a034c41b0765 0xd439787370aa6))) (q (q (w 0xd9c0cb87f2806b 0x2a418a410186da 0xe4c3c3815e820b 0xd41fe80130046) (w 0xcbc0378131004a 0x11042b240138332 0x9401a86e70302 0x1442011c39b0eaa)) (q (w 0x8c35e801307b2 0x1b9c19d85710882 0xe6c01281370eaa 0xd4231848705d2) (w 0x8e20f81168027 0x426293853b0259 0x1cc41b981750f65 0x574138410d8b06)))) (q (q (q (w 0x1bd42cc8718824f 0xd41fe841e830f 0x71e0b682b4838b 0x7144c58007020a) (w 0x402082c2ab002e 0x8a080c15d0b6e 0xd41fe8101020a 0x43439b40238556)) (q (w 0x6941fe8187113a 0xd401181ab0332 0x110410b41018322 0x15c438f86fb0dce) (w 0x1bec06785c2820b 0xc8c396871f0e8e 0x165c4598365086e 0x258c08087390b62))) (q (q (w 0x42429681970322 0xd4011819902c6 0x8c0e3812c8047 0x4062ae83208047) (w 0x15c444e83731339 0x8c1e481008213 0x61c01a40238566 0xc2c0cb8126821b)) (q (w 0xaac01181ad0b76 0x27441db87008047 0x1e641c0872c824f 0x6b40118737065e) (w 0x49e09385bb13a2 0x1bd437081670d6d 0x5ac084415d82ea 0xc8c1fe86dd04ca))))) (q (q (q (q (w 0xd4135821f021a 0x8c1cd8739004a 0x1e60d58079024e 0xe32009c0130e8d) (w 0x2bc438041678676 0x4dc0b3801309be 0x66409380230262 0x42448b871682cf)) (q (w 0x59c0ae873107fa 0x1ce4012803500f2 0x1e609380230736 0x412084c1270219) (w 0xe6c39c80250b6e 0x41608480790046 0x213c2cc84410dad 0x1b6c53a86ec821b))) (q (q (w 0xd40848105021a 0xe6c39c802505d2 0x2a5c39a41058046 0x101427b83750972) (w 0x16243488769072e 0xff423482a70172 0x4c409b802505d2 0x118c2b88105024e)) (q (w 0x8c1cd87390aba 0x4a084cb89006a 0x1e409381090b6e 0x49c39881050046) (w 0x1c16084d080f3 0x9bc16d80d70e02 0x17143a38555015e 0xcbc56d833d0e8a)))) (q (q (q (w 0x1e40c88023026e 0x42617e838c820b 0x147a083c10706bd 0x944083807b02ba) (w 0x97427e88670036 0x174c2aa81d5015e 0x9415382e9029a 0xcbc19e813715b6)) (q (w 0xe6c39c80790322 0x2d4408280350046 0x644011832f067a 0x1bea00dc70100f2) (w 0xa9c03c825f0026 0x941cd8739020a 0x2b6c00d81090046 0x4e03c8023026e))) (q (q (w 0x205200dc1f10e6d 0x25dc51685250706 0x644011832f0026 0xce45bf401380f2) (w 0x4c5c48079055e 0x4c0d682f08027 0x134c1d4401380f2 0x1e638487368047)) (q (w 0x158203dc4d30e6d 0xc4c08580c304ee 0xd41cd81f714d6 0x16dc00980090e2e) (w 0xc8c48d40c380f6 0x9940cc8181071a 0xdcc2b882170de2 0x118c2db80c30e72))))))) (q (q (q (q (q (q (w 0x8c39887ef0fda 0x1ec0048717006a 0x7ac3a540238026 0x9fc400820b036e) (w 0x1c38080550046 0x2a405884d909be 0x15438040138026 0x8c00983a0806b)) (q (w 0x406c89888027 0x29ac1a040238836 0x1562ae87390742 0x20d203dc1991201) (w 0x1ec37880cf0c1a 0x135c3808aed04fe 0x14c44e8873108c6 0x91439983c90a8e))) (q (q (w 0x1542db82e106f2 0x2438b855d0742 0x1ee104870080ab 0x1a061c8170e01) (w 0x264c3f68237075a 0x9e411c40cf81be 0x4161e0823c81b3 0xd54064823f0c3d)) (q (w 0x1a2c01386390bae 0x157c49d89bf0f4a 0x1a013c09f05e6 0x1b72064c6d7028a) (w 0x5bc3664107828a 0x1b32084c8430dea 0x1bc2085c6bf16b2 0x1aca086c6dd02d2)))) (q (q (q (w 0x14602886dd02fe 0x1acc036804100f1 0x14424a86dd02fe 0x1cc47280a50712) (w 0x10608680dd0322 0x271c38084df0035 0xab436e817f0d66 0x3d408680dd0082)) (q (w 0xb3429281da8083 0x644335803315f6 0x2bec116812080a3 0x144003811f002e) (w 0x37414f83950c1e 0x1ce02087ed06a2 0xc2433182010ca1 0x85409082cd02da))) (q (q (w 0x1e63f6819103fe 0x29638480f50035 0x17435981730995 0x1fb458b8073055e) (w 0x1e42ac80a50082 0x296039804106a2 0x15c35981730de1 0x1ce03980a5102a)) (q (w 0x1cc08782f70e59 0x1cdc02087ed02c6 0x1fb40398117083a 0x1cc2020c1630082) (w 0x1bda039c04102ee 0x416086f9099e 0x37403986fb000e 0x8ba039c0d701c2))))) (q (q (q (q (w 0x41c5a440a59426 0x1cc160816902ee 0x38406b8007014a 0x2dda083c04101ba) (w 0x41c37a81830192 0x1c16080a500e6 0x10406e80e101ae 0x1adc0bf86e080e7)) (q (w 0x8b410a83090d56 0x2c40878057002e 0x15e039804102c6 0x146028860f000d) (w 0x2c60a68555059d 0x1fba064c0410e61 0x177c28740d78306 0x2c40c58183056e))) (q (q (w 0x41e03980c901ae 0x1bec35e80cf07a5 0x7fc0b68b7a819f 0x43c02e83d30ab6) (w 0x144052410d8162 0x2c408380cf021a 0x62c06b810f072a 0x1041a881630192)) (q (w 0x1cea028c05700e6 0x156c2af87451012 0x2c403c87470ab2 0x5dc37087ed021e) (w 0x1cc028814902d2 0x1060b183510082 0x146378816f0286 0xf9403180171609)))) (q (q (q (w 0x50c0c280070d66 0x39c076804102c6 0x15c3fd881080af 0x8b40ed81d115f6) (w 0x49429281910566 0x156439a85330a5e 0xfac0fd405780a2 0x1c40ac8399027a)) (q (w 0x14bc09282c50066 0x232039c06d0a66 0x3e406a87f307ca 0x1cc1638afb0686) (w 0x9340a181850d66 0x49402b80b31332 0x1040b1852f0a66 0x7ea02bc051025e))) (q (q (w 0x4ec00380ed11c2 0x64408f80f900ca 0x7640ab813e80e7 0x25bc0e8407980c6) (w 0x934003806300f2 0x2bec09080ed01ce 0x1acc1f7812f00e6 0x61402b805102c6)) (q (w 0x1ada028c0410286 0x1b3202bc6a90312 0x1cc2039c1850316 0x10402881430312) (w 0x7343f988fe80a3 0x2ac0e88065000e 0x85457d83430166 0x155405780b1059a)))))) (q (q (q (q (q (w 0x732046c1910e8e 0x19402988ff124a 0x2cc17181d10522 0x2c4166821515f6) (w 0x6243698555015e 0x4bc0b18191011a 0x1cc02b810900a2 0x265c16440538082)) (q (w 0x18c57d81d1002e 0x1960ed812d01fe 0xb8c003814d0aaa 0x23609781910da6) (w 0x5342aa80b300c9 0x2340c487471332 0x15c02980ed01ce 0x58c0c8810900e6))) (q (q (w 0x182029c0510082 0x1bc07681e10496 0x18c12e807c80af 0xf9401d80b3043a) (w 0xd7429781251332 0x1bc02b82c90d62 0x1e202bc191068a 0x53458d40618166)) (q (w 0x744030899880c7 0x5bc369405780ae 0x14c02b80630df6 0x15e020805102c6) (w 0xb8c003821d16d5 0x1b4436080ed01ce 0x1b4c354800102e6 0x14409780410322)))) (q (q (q (w 0x133c35c406180ae 0x1aec059821d00cb 0x3b40738001000e 0x1840c286ad0d7a) (w 0x15e028819100ae 0x1aec57d829100c9 0x1ab435e8001015e 0x18602b8051030a)) (q (w 0x2bec380829116ad 0xb3417186c103ce 0x2bc05881730da2 0x1b4c35480010aaa) (w 0x4bc020819100c2 0x2492030c05700a2 0xfbc2da80831116 0xcc01b81e7039a))) (q (q (w 0x85405982e303a2 0x1b4c2aa80b1059a 0x4bc02081630322 0x18402b805300a2) (w 0x1960318052806f 0x19ac3bb806703f5 0x1b42e88afb08a6 0x19c1cc406d87de)) (q (w 0x14cc0fa812512de 0xb1c038803b0a5e 0x1b41f7812105aa 0x47c17280068077) (w 0xec1a28afb03a2 0x5bc03286fb00da 0x14c02b8061006e 0x1b4a01bc16300a2))))) (q (q (q (q (w 0x1b7201dc6e702f6 0x1040a1803702f6 0xec031810a80a3 0xde020803700a2) (w 0x120a01dc1a31325 0x140401c40418a96 0x1460b681648073 0xd22029c5711621)) (q (w 0xdfc15240578b22 0x18e11083e680c3 0x1c02032c2750e01 0x9fc380406781f6) (w 0x1be140870080db 0x1c02038c2690e01 0x16c380405d80ba 0x16602c870080b7))) (q (q (w 0x1c02039c1e10e01 0x794380407983c6 0x20e0f4870080fb 0x1c02046c1c30e01) (w 0x79c38040a58392 0x2c610287008157 0x7d2064c20b0e01 0xbd404e40cf83f2)) (q (w 0x3560a58738813b 0xb41bc803d0c0d 0x35e3228006805b 0x16c06b4017802e) (w 0x3e62ad8aa281af 0x24ec345800f0fd5 0x27c179855f004e 0x154394400f82f6)))) (q (q (q (w 0x862013c0010da2 0x4d207dc06500e2 0x11f4378410788f6 0x16ec28d41098e5e) (w 0x42e1f484e900da 0xbe042802f0101 0x6f2042c0b50e69 0xa2456082a30022)) (q (w 0x2d62ff821105de 0x3e4064829701f5 0x35e04180d681f3 0x4361d58b3b00f5) (w 0xb1c16682f90191 0x43e03982188193 0xbea08bc1ef0561 0x20c23f411f85de))) (q (q (w 0x326064807a8243 0x49616482290161 0x49e19484fb0f6d 0xeaa096c06d1031) (w 0x1e4019821900ce 0x1e603e83c280cf 0x12ac4ea8a230a25 0x25f416e853701f6)) (q (w 0x4c62a584e70fa6 0x1c8c002801f0e2d 0x15c21489d4800b 0x7bc024401f83de) (w 0x4d60d6836c80af 0x2c209bc1a906d1 0xe4277406780ce 0x4dc252850100fa))))))))) (q (q (q (q (q (q (q (q (w 0x234256403980da 0x1a09bc54b09e6 0x4f601a813b80b6 0x1741d5413f8532) (w 0x4ec1d5414380de 0xc24018807100ce 0x7bc0b680bf0fda 0x15d414682d88063)) (q (w 0x18542f682110232 0x934155411984c6 0x5162758b6e8277 0x4320a4c0710755) (w 0x32201fc07b007e 0x24404180e501ae 0x65c07f40d7894a 0x5b403c8a390432))) (q (q (w 0x396252839d03de 0x15fa0a5c19701f9 0x18c2c3414d832e 0x1c6418d86da80c7) (w 0x21c08e41578d8a 0x4f2043c15302a2 0x3e604180f90c8a 0x35a08ec5b10259)) (q (w 0x1bb434f86f90aae 0x74024412d89a6 0x76275808d01b2 0x256206cc0170161) (w 0x2a7415c4151826e 0x11ac494833309ee 0xd8a0a9c6810efe 0x1b41b14159834a)))) (q (q (q (w 0x5763e382e90646 0x1ce407881371689 0x129404a82c30de2 0x157c34187730106) (w 0x58e2ab80d70d92 0x1c8c03680d90185 0x1294041809102c6 0x1042a5815081b3)) (q (w 0x54625287390f1a 0x1efc003809901d1 0x502052c1b1014a 0x2942588a3904ce) (w 0x128c32183f101de 0x48c0ac8613084a 0x86419d82d30ef2 0x1b4181801d0326))) (q (q (w 0xb5c18783710e46 0x15740a885830ae2 0x1cd42ab84a500f2 0x157c3408683050e) (w 0x214c1798722803b 0x1042a581b1088a 0x1b740ad8739029e 0x175c3b986f1003a)) (q (w 0x157c345868302a6 0x129403c80d90e2e 0x134c26c87350aae 0x1f6200ec4870e5a) (w 0x43a052c7cf066a 0xb2c163821b052e 0x63c06f811481b3 0x3be011813d01d3))))) (q (q (q (q (w 0x21a087c05d01d1 0x1f1435382410bf2 0x21e10784fb014a 0x119c1ed84f913d1) (w 0x34c46d880e814b 0xd544ab828b0c6a 0xa405285e110e6 0x2964e987368053)) (q (w 0x1b24548810f0de1 0x62c0c481770d66 0x2842ce40d387fa 0xc9c4108003069a) (w 0x123a087c18905ea 0x86410d8b5d0f36 0xb2c163829700e6 0xd3419183250652))) (q (q (w 0x36456441158ae2 0x133c1b740d98646 0x223c31f837d071e 0x28404d863507aa) (w 0x18f406c802913fe 0x45424488ed08be 0xff4087871701e2 0x10e421e82f50aa6)) (q (w 0x3ba014c1550de2 0x34c01486c91522 0x5541b983a10de2 0xa639b80a507fa) (w 0x13ac04686310091 0x2bec45640d380ca 0x294014873881df 0x1bf439840298126)))) (q (q (q (w 0x1a45ba40298052 0x1cda052c0010e8a 0xf2419040298052 0x1cdc01487230aa6) (w 0xf6c3ce8ac28053 0x1ea41ee8492821f 0x1eac457863708be 0xc9c0c489cb06aa)) (q (w 0x20403b8282822b 0x2b6c1198235005e 0x6bc401836b067e 0x4c2017c5bb07de) (w 0x2438b40778b5e 0x154c1e487228103 0x1240538ad08247 0x194275808d0756))) (q (q (w 0x48c08040498426 0x5c41d5408d8e6e 0x12c46e40a78162 0xa1c0c48327022a) (w 0x48c05081148247 0xbd439c4115850e 0x45608a82e90fd2 0x3c41ee88ed01b1)) (q (w 0x15c4378885110ea 0xbd40aa87710e2e 0x154c08a89d30e72 0x1b2413d87310312) (w 0x364000826081b3 0x23401487370202 0x1ebc05b81128053 0x1c9a046c0df01d2)))))) (q (q (q (q (q (w 0x154000872900d2 0x1ce40aa86f080d3 0x4f42b4852b011a 0x106c2a98001164e) (w 0x1d4a011c0690046 0x2a245b484d70772 0x1a4011841b0002 0x273c05240098012)) (q (w 0x2639b80290012 0xddc1c885cd05d9 0x20c2614023818a 0xc0c1b14029894a) (w 0x27431040698326 0x8c4d085cd0096 0x43c062843d0722 0x6242b884630a3e))) (q (q (w 0xa011c5e705ea 0x25c08c404b818e 0x90c3fa87730136 0x25ac02286230206) (w 0xa1c06389e5064e 0x161a022c57105ea 0x2362b8882502c2 0x27641f83cf15c9)) (q (w 0x2072052c227037d 0x254a05bc1830f5a 0x3341ee80a30aee 0x207405b83b512aa) (w 0xc9c231818305e6 0x28e09980d10196 0x20c166813f0191 0x75c3d340b78ab2)))) (q (q (q (w 0x512062c1830882 0x5f43a940c982f2 0xa1420940cd8da2 0x1b2402a872281b3) (w 0x1554445807e80ab 0x10844f7807e81bf 0x11b40c2804481d3 0xbd42858abd0006)) (q (w 0x3a438b4003818e 0x3a604086c8808b 0x1cba080c467021d 0x18ec391410f8012) (w 0x44e39b80f50012 0x44c002c0050e71 0x77c19185ac822b 0xcb449e41038206))) (q (q (w 0xba417f836d06ca 0x40c0058a948233 0x1b41e581190de2 0x43c000873506f2) (w 0x1c4403f400b8e6e 0x1fc005871680ff 0x1c8c39b85b50012 0x1cc2005c1150226)) (q (w 0x18a432a86a7040e 0x43c00589e50c4e 0x4444b9407f8e2e 0x41a987350262) (w 0x43c063800b0e6e 0x1cd408880028207 0x400581030e72 0x43c063807f0e6e))))) (q (q (q (q (w 0x1cdc00480df0e2e 0x1c74066800280ff 0x1ce400080f50e8a 0x2c03f85a90b6a) (w 0x8a066c737021e 0x1ce4025871906f2 0x43c03f85a90b6a 0x8e066800b0e6e)) (q (w 0x6240bd80030e31 0x16a400587390046 0x1cdc087807f0b6a 0x3d400480448007) (w 0xc15b807f0b6a 0x1cda001c0930e6e 0x214a005c00300aa 0x185c14382a30b82))) (q (q (w 0x4cc55880cb01a2 0x118c06282f5064e 0x24001872f06f2 0x1bc05283aa8047) (w 0xe94359805d0076 0x1a4c39c865f14d6 0x8c55880b90dba 0x118c19381330146)) (q (w 0xe8400586c901d2 0x24001872f0002 0x135c013400b8e6e 0x8e00580030e6e) (w 0x439a81dd01d1 0x8c00587370003 0x2600480030e5e 0xc005c9cf0d91)))) (q (q (q (w 0xe00487310e6e 0x157c340811b0111 0x156401440098006 0x1b9402686ba8047) (w 0x3e0078002804f 0xe3a014c4df0005 0xee1cf818d07be 0xc398801d0e5d)) (q (w 0x24429f80f2808b 0x1b406180b1002e 0x10409840178106 0xc396804b8b5e) (w 0x13639a80450e72 0x1ce202ec0830969 0xc26f804d010a 0xf601e8146809b))) (q (q (w 0x11203fc4d90bb5 0xcea042c00309be 0x1ccc01c888701a6 0x1b7201cc5bb0de2) (w 0x157c34585d7081a 0xe2048c04d0006 0x157c34586291266 0x136404887230006)) (q (w 0xc2af830f0e6a 0xe638b804d010a 0xa3c00b802f004d 0x17ac397872300da) (w 0x214001855f0d16 0x1641f640178072 0xe1c0e58075000e 0x84c03285410532))))))) (q (q (q (q (q (q (w 0x2d1414d896702be 0x1b7404180f1032a 0xc8c39a86f10212 0xbd44ee82d1001e) (w 0xc2af868b0c72 0x175c111807e80b3 0x1dfc345863900a6 0x15c44bc83a30d02)) (q (w 0x213c2af86830ee6 0x1cba029c00305ea 0x13401c801700b2 0x5e00184df010a) (w 0x28342fd80470075 0x172c13e802d08e2 0x6cc473803d0662 0x2a6c1b880a10136))) (q (q (w 0x103404482d7018e 0x18a42b88009005b 0x1dcc34585d70bd6 0x190434087690d06) (w 0x26001855f0d12 0x274262807d00d1 0xf427b83230172 0x28f403681930ebe)) (q (w 0x1c6438a86ed08c6 0x134004871d02ae 0x1a043bf868b0bd6 0x5c1fe80030abe) (w 0x304239803c8013 0x157c34585eb0d02 0x15c401640398006 0x1a2c2eb85eb0c52)))) (q (q (q (w 0x1a043b486830ee6 0xc2af86890c82 0x1d7a016c4870072 0x47c19b89a5020a) (w 0x1dcc34585d70446 0x157c340877f0d06 0xb438b403b8006 0x5c02680390012)) (q (w 0x1b8402e86e48013 0x1bd402e86f8805b 0x1cc44358734807b 0xf419f806900e6) (w 0x1dfc3b4806d005a 0x1c9430c84b4805b 0x2822023c2b70e52 0x1d14370808301b2))) (q (q (w 0xcfc11d824900d2 0xec04f802c80b3 0x1a2c2eb803d00b2 0x1dfc023806d056e) (w 0x134001855f0d02 0xb600480170072 0x6c413984db0dad 0xbc01380830162)) (q (w 0x1c8c2dd806d051e 0x17ac0268009005a 0xc2af868b0bae 0xc26f80170072) (w 0x1dcc16187308013 0x9e001855f0d06 0x14840d983ff0119 0x2b2406d809701ee))))) (q (q (q (q (w 0x3c19280530376 0x1a2c2eb863905a2 0x213c1d186810ed2 0x1dcc2b8897905ea) (w 0x121c001855f0d06 0x13400b8009004e 0x26364800309a6 0x1c5a002c0050e61)) (q (w 0x10ba007c7330242 0x1b44064017887a 0xc07c873c804f 0xb60018b7f0012) (w 0xbe05b80e10715 0x8c09080d7079a 0xb439a80090ab2 0xe6187855e805b))) (q (q (w 0xa01dc72d0005 0x25b409640398072 0x242af82d10656 0x95c09a403d8006) (w 0x25b403685bb1476 0x2401e8715008f 0x2d423a85be807b 0xdc419987610f6e)) (q (w 0x1a0437785d70efe 0x157c16b896d0d16 0x1e402385710072 0xf400480030aae) (w 0x155c25284a700f2 0xb4397803b008a 0xf602587388073 0x214c17480410b35)))) (q (q (q (w 0x8640d885d70afa 0x139c09b814f0d16 0x1d242af80790a96 0x155c01c803d0e32) (w 0xb400184a50e5e 0x22016c7350076 0x3c01183cd005e 0x1ce2007c4a70e2e)) (q (w 0xc9c2af806b05a2 0xff4001803b001e 0x16c1d54023805a 0x16ec13989030192) (w 0x1c8c33b86f100da 0xec0078023000a 0xb4004873107fa 0x37405b40058e6a))) (q (q (w 0x3d4257812a801f 0x1a043b486290012 0xa1c15182a10022 0xc2af868b0bae) (w 0x118c015875f02ba 0x157c340877f0b32 0x1e5a008c0090006 0x201c21f8129048e)) (q (w 0x24a415f816b10ae 0x18a43bf87a90666 0x1a2c34086890de6 0x243a0855f011e) (w 0x112011c003000a 0x157c39183270372 0xc25b8005090e 0x1cbc00880048057)))))) (q (q (q (q (q (w 0x8a008c4b70056 0x47437886dd0cfa 0x240088739011e 0x157c34586290056) (w 0x1400e8003096e 0x1bc2008c003096e 0x1c8c2af8095001e 0x1400880090e2e)) (q (w 0x2052002c003096e 0x20c05b80c300b6 0x2400280110e2e 0xc2698734800b) (w 0x534001c029000a 0x138411284ac800b 0x2642781ed05d2 0x201c1aa83a71569))) (q (q (w 0x1dfc31b8669024e 0x4042f185e90bd6 0x8a4335400f8ae2 0x4605580b100f6) (w 0x67200ec46b0335 0x5c17585f3010e 0x13d400e843d0872 0x5e2b8846b0656)) (q (w 0x19c00380a90d91 0x7cc0da802100e2 0x275402b82250462 0x7600181ef09ce) (w 0x14f420a845d10e9 0x3f407f82e91472 0x1bc07d86ab032e 0xd407183ab007e)))) (q (q (q (w 0xc3407282a702da 0xc2b8803103de 0x1c02d810c8043 0xc3407280210047) (w 0xc0f7816d017e 0x1cbc00e87390d92 0x4c5a9401d876e 0xc0f7830d01ca)) (q (w 0x7bc18680e50cce 0x8600e84df0006 0x8436980130e55 0x7ca00ec003003a) (w 0x8c11280350292 0x5b405f814f13aa 0x1a32010c00303de 0x1ce423180bd0ae2))) (q (q (w 0xc00e80310042 0x7639b86c909be 0x1b2400180130e45 0xba4343401d803a) (w 0x2aaa014c3270312 0x14fc01481390696 0x1ce43c689d500ae 0x7bc0b684a70382)) (q (w 0x137c00e87170006 0x1104012813a803b 0xcc0048003054e 0xaf405883ab0e72) (w 0xc0b681ef00da 0x2600e872309be 0x5b401283170555 0x1cda00ec00303de))))) (q (q (q (q (w 0x29ac39c40098012 0x31436e40258012 0x41bc84630062 0x1cbc2ae83a100aa) (w 0x2401280030176 0x67c0a540018d92 0x6402840298006 0x19c1d580070166)) (q (w 0x5b411b802901f6 0x1bc200cc00303de 0xa9c2208019002e 0x1bc400c81d28053) (w 0x108408080290cba 0xc3443b8571064e 0x62407a848703de 0x135c001855d0742))) (q (q (w 0x224a00cc55d0742 0xc1ad85b70aa6 0x121c00480f50e46 0x2400080250032) (w 0x135401840018e2e 0x1aca004c0030d92 0xeac12d806f0b8e 0x8c39c803501d6)) (q (w 0x5b40f78021017e 0x1b240098723096e 0x135400180090dba 0x5fc0a186b28013) (w 0x3ac27085710f2a 0xc425687390dba 0x1c8c0b681ef0042 0x137c00186c90026)))) (q (q (q (w 0x241938735094a 0x4c391800b0e6e 0xc00086c90e62 0x2e001816c8013) (w 0x2ba009c0030321 0xc0e740198006 0x8e001832e8043 0x852012c00303e5)) (q (w 0xc10e40298006 0xb600182908057 0xc32017c0030539 0xc05640318006) (w 0xe6001808a806b 0xe7201dc0030499 0xc156403d8006 0x10600181a0807f))) (q (q (w 0xda022c00303dd 0xc17340378006 0x12e0018116808f 0x222a001c003003d) (w 0x1cc200fc5b50062 0xf8c00140018002 0xe2d780770892 0xc3aa84b714ed)) (q (w 0xe62018c00104f6 0x264410c84e9000a 0xf4200855700f2 0xc43a98005894a) (w 0x400180450016 0x240e087368007 0xe001800104f6 0x11400580050ea1)))))))) (q (q (q (q (q (w 0x1cdc26f8002800b 0x352001c00104f6 0x24000803186b2 0x11400f40038006) (w 0xc01ec737003f 0xe00180930002 0x9c05382530161 0x10c1a7402780da)) (q (w 0x1041d586dd0de2 0x114391806d003a 0xc2af868b0bd6 0xaa00ec0090002) (w 0x17c24b840b002a 0xcc3cc83ef034e 0xeac0538107004e 0x1b408584b70162))) (q (q (w 0x7439580050b76 0xc00480f5008a 0x1cdc26f800104f6 0xf2001c00104f6) (w 0x4001803109ae 0xc01883a10012 0x638b80090002 0x1143648011007d)) (q (w 0xe000804b008e 0x9429880730249 0x114009873913aa 0xb2a002c001008e) (w 0x1a2c05c8639158e 0xba4009855f137e 0xdc0258099008e 0x3ba004c0010ab6)))) (q (q (q (w 0xa9c32e86f101e2 0x1cdc13d87310092 0x131c01c855b0012 0x114008803b025e) (w 0xd4400080470096 0x18403140098b06 0x10ec34186810ee6 0x213c2af87a50886)) (q (w 0x1cbc01b84a70ae2 0x5600080390e6a 0xc8c4c180b90031 0xa9c231891b03ae) (w 0x5439b801f0e62 0xec09780090e5e 0xba402580450022 0x140008037008e))) (q (q (w 0x1cc05840038006 0x114391806d0046 0xe0018001008e 0x401c873509aa) (w 0x144658736800b 0x1639c80010ab6 0x1cd400184d50e6d 0x5a004c0010072)) (q (w 0x3a008c65d0882 0x3c401a80190646 0x15c408080110de2 0xdc005827b0e62) (w 0x1401c87350ab6 0x240f88003009e 0x135c00140058002 0x33c0168904801f))))) (q (q (q (w 0x6a008c02915f6 0xc01c873509aa 0x1f9400640158002 0x1a9c351843d0bd6) (w 0x15c44878731133a 0x11cc44586930b6a 0xdc01c87350e5e 0x242aa8015000a)) (q (w 0x82006c32b0002 0x2c00c82cd0022 0x155400180390026 0x1439740038002) (w 0xa9c0eb8982800b 0x1c231802f0dba 0x2e407680e70e62 0x222c00186930b6a))) (q (q (w 0x4c15b80810de2 0x1554002800d006e 0x1ca2001c0010012 0x401c8003001e) (w 0xc38880088007 0x1cdc39680018002 0x91400087328007 0x6)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h42 h44 h52 h58 h59 h63 h64 h92 h100 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2634834 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1018,(R (R Z2193 u44 44) u59 59),Z3491⟩,⟨Z403,(R u120 Z1227 120),Z2426,Z3858⟩,⟨Z592,Z1527,(R u120 Z2839 120),(R (R Z4023 u42 42) u106 106)⟩,⟨Z792,Z1785,(R (R Z3155 u117 117) u127 127),Z792⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1080 21),(R (R Z2271 u100 100) u106 106),Z3572⟩,⟨Z473,(R (R Z1310 u28 28) u58 58),Z2488,Z3882⟩,⟨Z645,Z1550,(R u57 Z2928 57),Z4063⟩,⟨Z813,(R u37 Z1911 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z813⟩⟩,⟨⟨Z139,(R u21 Z1132 21),Z2345,Z3658⟩,⟨Z519,(R Z1367 u59 59),(R Z2641 u116 116),Z3919⟩,⟨Z720,Z1587,(R u121 Z2944 121),Z4131⟩,⟨Z921,(R u37 Z1972 37),Z3319,Z921⟩⟩,⟨⟨(R Z191 u100 100),Z1199,Z2387,Z3759⟩,⟨Z546,(R u85 Z1488 85),Z2753,Z3952⟩,⟨Z776,Z1648,Z3090,Z776⟩,⟨Z967,(R u36 Z2029 36),Z3430,Z967⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1039 u92 92) u116 116),Z2205,Z3510⟩,⟨Z429,(R u57 Z1242 57),Z2437,Z3863⟩,⟨Z602,Z1533,(R u120 Z2888 120),Z4027⟩,⟨Z796,(R (R Z1812 u97 97) u100 100),(R (R Z3181 u58 58) u64 64),Z796⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1104 85),(R u37 Z2291 37),Z3579⟩,⟨Z488,Z1331,(R u52 Z2554 52),Z3895⟩,⟨Z656,(R u63 Z1562 63),(R u121 Z2932 121),Z4072⟩,⟨Z819,(R u101 Z1936 101),(R u120 Z3301 120),Z819⟩⟩,⟨⟨Z155,(R u21 Z1144 21),Z2358,Z3666⟩,⟨Z525,(R Z1389 u92 92),(R Z2645 u116 116),(R (R Z3929 u42 42) u106 106)⟩,⟨Z724,(R Z1602 u127 127),(R u121 Z2976 121),Z4139⟩,⟨Z925,(R u101 Z1987 101),Z3323,Z925⟩⟩,⟨⟨(R Z296 u69 69),(R u120 Z1215 120),Z2391,Z3764⟩,⟨Z551,Z1500,(R u120 Z2791 120),Z3963⟩,⟨Z780,Z1656,(R (R Z3102 u92 92) u116 116),Z780⟩,⟨Z971,(R u120 Z2051 120),Z3437,Z971⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2220,Z3524⟩,⟨(R u65 Z447 65),(R u121 Z1265 121),(R (R Z2460 u44 44) u64 64),Z3873⟩,⟨(R Z614 u92 92),Z1539,(R u120 (R Z2906 u116 116) 120),Z4041⟩,⟨Z805,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3204,Z805⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1109 85),(R u101 Z2317 101),Z3614⟩,⟨Z499,(R Z1338 u92 92),(R Z2591 u116 116),Z3903⟩,⟨Z674,(R u63 Z1571 63),(R u121 Z2936 121),(R (R Z4115 u42 42) u106 106)⟩,⟨Z883,(R u101 Z1940 101),(R u120 Z3305 120),Z883⟩⟩,⟨⟨Z172,(R u85 Z1167 85),Z2370,Z3716⟩,⟨Z532,Z1393,(R u52 Z2651 52),Z3933⟩,⟨Z748,Z1606,(R u121 Z3027 121),Z4151⟩,⟨(R Z930 u81 81),(R u101 Z1998 101),Z3331,(R Z930 u81 81)⟩⟩,⟨⟨Z335,Z1219,(R u63 Z2399 63),Z3816⟩,⟨Z557,Z1511,Z2796,(R (R Z3970 u42 42) u106 106)⟩,⟨Z784,Z1757,(R u63 (R u57 Z3106 57) 63),Z784⟩,⟨Z982,Z2064,Z3447,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2256,Z3564⟩,⟨Z459,(R u121 Z1277 121),Z2484,Z3878⟩,⟨(R Z640 u5 5),Z1543,(R u120 (R Z2910 u116 116) 120),Z4056⟩,⟨Z809,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3208,Z809⟩⟩,⟨⟨(R u65 Z127 65),Z1128,Z2332,Z3619⟩,⟨Z512,(R (R Z1363 u28 28) u59 59),(R u52 Z2600 52),Z3910⟩,⟨Z697,Z1580,(R u121 Z2940 121),(R (R Z4122 u42 42) u106 106)⟩,⟨Z901,(R u37 Z1960 37),Z3309,Z901⟩⟩,⟨⟨Z179,Z1180,(R Z2378 u106 106),Z3746⟩,⟨Z542,Z1470,(R u52 (R u36 Z2661 36) 52),Z3943⟩,⟨Z771,(R (R Z1631 u28 28) u64 64),(R u121 Z3040 121),Z771⟩,⟨Z941,Z2011,Z3341,Z941⟩⟩,⟨⟨Z353,(R u120 Z1223 120),Z2412,Z3825⟩,⟨(R (R Z588 u28 28) u44 44),Z1516,(R u63 Z2823 63),Z3974⟩,⟨Z788,(R u36 Z1773 36),(R u63 (R u57 Z3118 57) 63),Z788⟩,⟨Z989,(R u121 Z2106 121),Z3467,Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1036 u92 92),(R (R Z2194 u44 44) u59 59),Z3495⟩,⟨Z404,(R u120 Z1228 120),(R Z2429 u127 127),Z3859⟩,⟨Z595,Z1529,(R u120 Z2842 120),Z4024⟩,⟨Z793,Z1808,Z3158,Z793⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1083 21),(R (R Z2273 u100 100) u106 106),Z3574⟩,⟨Z476,(R (R Z1311 u28 28) u58 58),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3883⟩,⟨Z647,Z1553,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4068 u42 42) u106 106)⟩,⟨Z814,(R u37 Z1913 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z814⟩⟩,⟨⟨Z141,(R u21 Z1133 21),Z2349,Z3661⟩,⟨Z520,Z1378,(R Z2642 u116 116),Z3922⟩,⟨Z721,Z1591,(R u121 Z2945 121),Z4133⟩,⟨Z922,(R u37 Z1974 37),Z3320,Z922⟩⟩,⟨⟨Z284,(R Z1205 u56 56),(R u63 Z2388 63),Z3760⟩,⟨Z547,(R u85 Z1490 85),Z2770,Z3953⟩,⟨Z777,(R Z1653 u92 92),(R Z3099 u116 116),Z777⟩,⟨Z968,(R u120 Z2045 120),Z3432,Z968⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1040 u92 92) u116 116),Z2217,Z3517⟩,⟨(R u65 Z434 65),(R u57 Z1245 57),Z2439,Z3864⟩,⟨Z604,Z1536,(R u120 Z2889 120),Z4032⟩,⟨Z797,(R (R Z1813 u97 97) u100 100),(R Z3182 u64 64),Z797⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1106 85),(R u37 Z2296 37),Z3591⟩,⟨Z491,(R Z1335 u92 92),(R Z2588 u116 116),Z3896⟩,⟨Z657,(R u63 Z1563 63),(R u121 Z2933 121),Z4076⟩,⟨Z820,(R u101 Z1937 101),Z3302,Z820⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1156 85),Z2359,Z3668⟩,⟨Z528,(R Z1390 u92 92),Z2646,Z3930⟩,⟨Z727,(R Z1603 u127 127),(R u121 Z2977 121),Z4141⟩,⟨Z926,(R u101 Z1995 101),Z3325,Z926⟩⟩,⟨⟨(R Z298 u69 69),Z1216,(R u63 Z2392 63),Z3774⟩,⟨Z554,Z1504,(R u120 Z2792 120),Z3964⟩,⟨Z781,(R Z1657 u92 92),(R (R Z3103 u92 92) u116 116),Z781⟩,⟨Z972,Z2052,Z3439,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1060 85),Z2221,Z3525⟩,⟨(R u65 Z449 65),(R u121 Z1268 121),(R (R Z2461 u44 44) u64 64),Z3874⟩,⟨(R Z615 u92 92),Z1540,(R u120 (R Z2907 u116 116) 120),Z4047⟩,⟨Z806,(R u101 Z1889 101),Z3205,Z806⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1110 85),(R u101 Z2320 101),Z3615⟩,⟨Z502,Z1339,Z2592,(R (R Z3907 u42 42) u106 106)⟩,⟨Z678,(R u63 Z1572 63),(R u121 Z2937 121),(R (R Z4116 u42 42) u106 106)⟩,⟨Z894,(R u101 Z1941 101),Z3306,Z894⟩⟩,⟨⟨Z173,(R u85 Z1168 85),Z2371,Z3719⟩,⟨Z538,Z1447,(R u52 (R u36 Z2655 36) 52),Z3937⟩,⟨Z749,(R (R Z1628 u28 28) u64 64),(R u121 Z3028 121),Z4152⟩,⟨(R Z932 u81 81),(R u101 Z1999 101),Z3333,(R Z932 u81 81)⟩⟩,⟨⟨Z344,Z1220,(R u63 Z2401 63),Z3820⟩,⟨Z558,Z1512,Z2797,Z3971⟩,⟨Z785,(R (R (R Z1760 u97 97) u100 100) u106 106),(R u57 Z3111 57),Z785⟩,⟨(R Z983 u81 81),(R u57 Z2076 57),Z3449,(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1076,Z2259,Z3566⟩,⟨Z462,(R u121 Z1280 121),Z2485,Z3879⟩,⟨(R Z642 u5 5),Z1544,(R u120 (R Z2911 u116 116) 120),Z4057⟩,⟨Z810,(R u37 Z1907 37),Z3209,Z810⟩⟩,⟨⟨(R u65 Z128 65),Z1129,Z2339,Z3620⟩,⟨Z515,(R (R Z1364 u28 28) u59 59),Z2613,Z3911⟩,⟨Z698,Z1582,(R u121 Z2941 121),Z4124⟩,⟨Z903,(R u37 Z1961 37),(R u120 Z3310 120),Z903⟩⟩,⟨⟨Z181,Z1182,(R Z2381 u106 106),Z3747⟩,⟨Z543,(R u85 Z1475 85),(R u52 Z2662 52),Z3945⟩,⟨Z772,(R (R Z1632 u28 28) u64 64),(R u121 Z3041 121),Z772⟩,⟨Z944,(R u36 Z2016 36),Z3401,Z944⟩⟩,⟨⟨Z400,(R u120 Z1224 120),Z2413,Z3835⟩,⟨(R (R Z589 u28 28) u44 44),Z1517,(R u63 Z2824 63),Z3978⟩,⟨Z789,(R u36 Z1774 36),(R u121 Z3137 121),Z789⟩,⟨Z990,(R (R Z2112 u97 97) u106 106),Z3473,Z990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1037 u92 92) u116 116),(R (R Z2195 u44 44) u59 59),Z3500⟩,⟨Z405,Z1235,(R Z2432 u127 127),Z3860⟩,⟨Z596,Z1530,(R (R Z2858 u117 117) u127 127),Z4025⟩,⟨Z794,Z1810,(R (R Z3179 u58 58) u64 64),Z794⟩⟩,⟨⟨Z88,(R u21 Z1085 21),(R (R Z2275 u100 100) u106 106),Z3575⟩,⟨(R Z481 u42 42),(R (R Z1312 u28 28) u58 58),(R u121 Z2516 121),Z3885⟩,⟨Z648,(R u63 Z1557 63),(R u121 Z2930 121),Z4070⟩,⟨Z815,(R u101 Z1932 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z815⟩⟩,⟨⟨Z149,(R u21 Z1140 21),(R Z2351 u42 42),Z3663⟩,⟨Z521,Z1385,(R Z2643 u116 116),Z3924⟩,⟨Z722,Z1596,(R u121 Z2973 121),Z4134⟩,⟨Z923,Z1983,Z3321,Z923⟩⟩,⟨⟨Z287,Z1213,Z2389,Z3762⟩,⟨Z548,(R u85 Z1493 85),(R (R Z2776 u53 53) u56 56),Z3954⟩,⟨Z778,(R Z1654 u92 92),(R (R Z3100 u92 92) u116 116),Z778⟩,⟨Z969,Z2046,Z3433,Z969⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1041 u92 92) u116 116),Z2218,Z3519⟩,⟨(R u65 Z437 65),(R u57 Z1248 57),(R (R Z2456 u44 44) u64 64),Z3866⟩,⟨Z609,Z1537,(R u120 Z2894 120),Z4035⟩,⟨Z801,(R (R Z1814 u97 97) u100 100),(R (R Z3184 u58 58) u64 64),Z801⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1107 85),(R u101 Z2311 101),Z3608⟩,⟨Z496,(R Z1336 u92 92),(R Z2589 u116 116),Z3897⟩,⟨(R Z669 u69 69),(R u63 Z1566 63),(R u121 Z2934 121),Z4077⟩,⟨Z822,(R u101 Z1938 101),Z3303,Z822⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1157 85),Z2365,Z3670⟩,⟨Z530,(R Z1391 u92 92),(R u52 Z2649 52),Z3931⟩,⟨Z740,(R Z1604 u127 127),(R u121 Z2979 121),Z4145⟩,⟨Z927,(R u101 Z1996 101),Z3327,Z927⟩⟩,⟨⟨Z331,(R u120 Z1217 120),(R u63 Z2394 63),Z3810⟩,⟨Z555,Z1506,(R u120 Z2793 120),Z3965⟩,⟨Z782,(R Z1658 u92 92),(R (R Z3104 u92 92) u116 116),Z782⟩,⟨Z980,(R u120 Z2053 120),Z3443,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1062 85),Z2222,Z3546⟩,⟨(R u65 Z450 65),(R u121 Z1271 121),Z2474,Z3875⟩,⟨(R Z616 u92 92),Z1541,(R u120 (R Z2908 u116 116) 120),Z4050⟩,⟨Z807,(R u101 Z1891 101),Z3206,Z807⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1111 85),Z2325,Z3616⟩,⟨(R Z507 u106 106),(R Z1340 u92 92),(R Z2593 u116 116),Z3908⟩,⟨Z683,(R u63 Z1573 63),(R u121 Z2938 121),(R (R Z4117 u42 42) u106 106)⟩,⟨Z897,Z1958,(R u120 Z3307 120),Z897⟩⟩,⟨⟨Z175,(R u85 Z1170 85),Z2375,Z3722⟩,⟨Z539,(R u21 Z1449 21),(R u52 Z2656 52),Z3938⟩,⟨Z760,(R (R Z1629 u28 28) u64 64),(R u121 Z3029 121),Z4165⟩,⟨(R Z934 u81 81),(R u101 Z2000 101),Z3337,(R Z934 u81 81)⟩⟩,⟨⟨(R Z349 u69 69),(R u120 Z1221 120),(R u63 Z2402 63),Z3821⟩,⟨Z565,Z1513,(R Z2804 u117 117),Z3972⟩,⟨Z786,Z1765,(R u57 Z3112 57),Z786⟩,⟨(R Z985 u81 81),(R u57 Z2080 57),Z3456,(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u21 Z1077 21),Z2268,Z3569⟩,⟨Z465,(R Z1282 u81 81),Z2486,Z3880⟩,⟨(R Z643 u5 5),Z1545,(R u57 Z2924 57),Z4058⟩,⟨Z811,(R u37 Z1908 37),Z3210,Z811⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1130 21),Z2343,Z3635⟩,⟨Z516,(R (R Z1365 u28 28) u59 59),Z2636,Z3915⟩,⟨Z702,Z1584,(R u121 Z2942 121),Z4125⟩,⟨(R Z906 u17 17),(R u37 Z1970 37),Z3317,(R Z906 u17 17)⟩⟩,⟨⟨Z184,Z1187,Z2382,Z3756⟩,⟨Z544,(R u85 Z1482 85),(R u52 (R u36 Z2663 36) 52),(R (R Z3950 u42 42) u106 106)⟩,⟨Z773,Z1640,Z3052,Z773⟩,⟨Z945,(R u36 Z2022 36),Z3408,Z945⟩⟩,⟨⟨Z401,Z1225,Z2415,Z3837⟩,⟨(R (R Z590 u28 28) u44 44),Z1518,(R (R Z2829 u53 53) u56 56),Z4017⟩,⟨Z790,(R u36 Z1775 36),(R u121 Z3138 121),Z790⟩,⟨Z992,Z2170,Z3488,Z992⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1038 u116 116),Z2198,Z3505⟩,⟨(R u1 Z417 1),(R u57 Z1239 57),Z2435,Z3861⟩,⟨Z598,Z1532,(R u120 Z2887 120),Z4026⟩,⟨Z795,Z1811,(R (R Z3180 u58 58) u64 64),Z795⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1103 85),(R u37 Z2278 37),Z3578⟩,⟨Z486,(R (R Z1314 u28 28) u58 58),Z2541,Z3886⟩,⟨Z650,(R u63 Z1560 63),(R u121 Z2931 121),Z4071⟩,⟨Z816,(R u101 Z1933 101),(R u63 (R Z3237 u59 59) 63),Z816⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1142 21),(R Z2354 u42 42),Z3665⟩,⟨Z522,(R Z1388 u92 92),(R Z2644 u116 116),Z3925⟩,⟨Z723,(R Z1601 u127 127),(R u121 Z2974 121),Z4138⟩,⟨Z924,(R u101 Z1985 101),Z3322,Z924⟩⟩,⟨⟨Z288,Z1214,(R u63 Z2390 63),Z3763⟩,⟨Z550,Z1496,(R u120 Z2790 120),Z3958⟩,⟨Z779,(R Z1655 u92 92),(R Z3101 u92 92),Z779⟩,⟨Z970,(R u120 Z2047 120),Z3434,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1044 21),Z2219,Z3521⟩,⟨(R u65 Z441 65),(R u57 Z1251 57),(R (R Z2458 u44 44) u64 64),Z3868⟩,⟨(R Z612 u92 92),Z1538,(R u120 Z2895 120),(R (R Z4039 u42 42) u106 106)⟩,⟨Z804,(R (R u36 Z1840 36) u44 44),Z3200,Z804⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1108 85),(R u101 Z2313 101),Z3613⟩,⟨Z497,(R Z1337 u92 92),(R Z2590 u116 116),Z3900⟩,⟨Z671,(R u63 Z1569 63),(R u121 Z2935 121),(R (R Z4114 u42 42) u106 106)⟩,⟨Z823,(R u101 Z1939 101),(R u120 Z3304 120),Z823⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1166 85),Z2369,Z3680⟩,⟨Z531,(R Z1392 u92 92),(R u52 (R u36 Z2650 36) 52),Z3932⟩,⟨Z747,(R Z1605 u127 127),(R u121 Z2981 121),Z4146⟩,⟨Z929,(R u101 Z1997 101),Z3328,Z929⟩⟩,⟨⟨Z334,(R u120 Z1218 120),Z2395,Z3811⟩,⟨Z556,Z1507,(R u120 Z2794 120),Z3966⟩,⟨Z783,(R (R Z1737 u33 33) u42 42),Z3105,Z783⟩,⟨Z981,(R u120 Z2057 120),Z3446,Z981⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1066 85),Z2255,Z3563⟩,⟨Z455,(R u121 Z1274 121),Z2479,Z3876⟩,⟨(R Z617 u92 92),Z1542,(R u120 Z2909 120),(R (R Z4054 u42 42) u106 106)⟩,⟨Z808,(R u101 Z1895 101),Z3207,Z808⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1112 85),Z2329,Z3618⟩,⟨(R Z510 u106 106),Z1341,Z2594,Z3909⟩,⟨Z694,Z1574,(R u121 Z2939 121),(R (R Z4121 u42 42) u106 106)⟩,⟨Z898,(R u37 Z1959 37),(R u120 Z3308 120),Z898⟩⟩,⟨⟨Z178,(R u85 Z1171 85),(R Z2376 u106 106),Z3742⟩,⟨Z541,(R u21 Z1467 21),(R u52 (R u36 Z2657 36) 52),Z3940⟩,⟨Z761,(R Z1630 u64 64),(R u121 Z3039 121),Z761⟩,⟨Z936,Z2009,Z3339,Z936⟩⟩,⟨⟨(R Z352 u69 69),Z1222,Z2409,Z3823⟩,⟨Z566,Z1515,Z2806,Z3973⟩,⟨Z787,(R u36 Z1770 36),(R u63 (R u57 Z3117 57) 63),Z787⟩,⟨(R Z988 u81 81),(R u121 Z2102 121),Z3460,(R Z988 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u21 Z1078 21),(R (R Z2270 u100 100) u106 106),Z3570⟩,⟨Z471,Z1288,Z2487,Z3881⟩,⟨(R Z644 u5 5),Z1546,(R u57 Z2925 57),Z4062⟩,⟨Z812,(R u37 Z1910 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z812⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1131 21),Z2344,Z3654⟩,⟨Z518,(R (R Z1366 u28 28) u59 59),Z2639,Z3918⟩,⟨Z718,Z1585,(R u121 Z2943 121),Z4126⟩,⟨Z920,(R u37 Z1971 37),Z3318,Z920⟩⟩,⟨⟨(R Z189 u100 100),Z1193,(R u63 Z2385 63),Z3758⟩,⟨Z545,(R u85 Z1487 85),(R u52 (R u36 Z2667 36) 52),Z3951⟩,⟨Z775,Z1642,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z775⟩,⟨(R Z959 u17 17),(R u36 Z2024 36),Z3412,(R Z959 u17 17)⟩⟩,⟨⟨Z402,(R u120 Z1226 120),Z2417,Z3854⟩,⟨(R (R Z591 u28 28) u44 44),Z1519,(R u120 Z2838 120),Z4019⟩,⟨Z791,Z1782,(R u121 Z3150 121),Z791⟩,⟨(R Z1010 u28 28),(R (R Z2191 u44 44) u59 59),Z3489,(R Z1010 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
