import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2696278 : Store4 := (node (node (node (node (node (lf 548871) (lf 9076653868811560468630) (lf 128108541542568) (lf 2064612)) (node (lf 14161191059) (lf 14295867589) (lf 8523726910) (lf 14161191059)) (node (lf 319523) (lf 16040714439) (lf 11275624488) (lf 319523)) (node (lf 11879686309) (lf 1826911) (lf 123157516910646) (lf 11879686309))) (node (node (lf 13221568645) (lf 106115557138605) (lf 62129856897103) (lf 13221568645)) (node (lf 1252047976952643590) (lf 14430036103) (lf 3162371) (lf 1252047976952643590)) (node (lf 1368103) (lf 15101206673) (lf 15033720928) (lf 1368103)) (node (lf 12819243183) (lf 15101321423) (lf 16913006656) (lf 12819243183))) (node (node (lf 7305658333200028598407) (lf 140200686117047) (lf 2023651) (lf 7305658333200028598407)) (node (lf 87970997764232) (lf 12175328519692063703106) (lf 3162443) (lf 87970997764232)) (node (lf 1384489) (lf 1761367) (lf 105564391079976) (lf 1384489)) (node (lf 35737416572945) (lf 1013431976714698912) (lf 1597552) (lf 35737416572945))) (node (node (lf 11745239183) (lf 35738154827808) (lf 17114833147) (lf 11745239183)) (node (lf 1318945) (lf 14832771277) (lf 92368640737296) (lf 1318945)) (node (lf 1044931881915941000) (lf 14967070875) (lf 1597620) (lf 1044931881915941000)) (node (lf 103366241173652) (lf 495453140528185382) (lf 126458199326806) (lf 103366241173652)))) (node (node (node (lf 1335429) (lf 16845873339) (lf 1941739) (lf 16913317990)) (node (lf 14161240211) (lf 15369543813) (lf 9445881521099734106334) (lf 14161240211)) (node (lf 1859747) (lf 8781650092566125265038) (lf 12215148598) (lf 1859747)) (node (lf 12684992677) (lf 69825498701911) (lf 16912924726) (lf 12684992677))) (node (node (lf 13221666949) (lf 864795044787683500) (lf 140203773452463) (lf 13221666949)) (node (lf 1237127) (lf 127008023044231) (lf 3350935) (lf 1237127)) (node (lf 100617059377319) (lf 14295916691) (lf 15436374118) (lf 100617059377319)) (node (lf 16040452263) (lf 17114587355) (lf 14362001475) (lf 16040452263))) (node (node (lf 9731907719) (lf 12819325111) (lf 2056403) (lf 9731907719)) (node (lf 10738630792) (lf 1925325) (lf 3178833) (lf 10738630792)) (node (lf 468400752277356552) (lf 5839044630) (lf 117659019165736) (lf 468400752277356552)) (node (lf 106114751783081) (lf 15504023779) (lf 17047249022) (lf 106114751783081))) (node (node (lf 13892706439) (lf 141300197728433) (lf 141304224653533) (lf 13892706439)) (node (lf 53330676293649) (lf 15906611405) (lf 9664225296) (lf 53330676293649)) (node (lf 1532077) (lf 1810525) (lf 1867956) (lf 1532077)) (node (lf 1499191) (lf 8781695141208057757862) (lf 139652339056726) (lf 1499191)))) (node (node (node (lf 1597575) (lf 16845856923) (lf 1941613) (lf 2064619)) (node (lf 117110136283283) (lf 1630279) (lf 9445881518900173848766) (lf 117110136283283)) (node (lf 99517145063557) (lf 53331750395921) (lf 1597475) (lf 99517145063557)) (node (lf 15906349229) (lf 12913288357382577635406) (lf 14228652096) (lf 15906349229))) (node (node (lf 10134560903) (lf 35738356211759) (lf 1076488969238724782) (lf 10134560903)) (node (lf 14429642887) (lf 13356277897) (lf 3178789) (lf 14429642887)) (node (lf 127005875314855) (lf 8043744303020015894674) (lf 917539) (lf 127005875314855)) (node (lf 8781505959783715618958) (lf 17114587343) (lf 1867843) (lf 8781505959783715618958))) (node (node (lf 11342520453) (lf 140200551833775) (lf 1728691) (lf 11342520453)) (node (lf 119859250946194) (lf 1794243) (lf 3309933) (lf 119859250946194)) (node (lf 128104984289447) (lf 1108007568553951382) (lf 11275165736) (lf 128104984289447)) (node (lf 106114751733905) (lf 1062977070778040484) (lf 15436775526) (lf 106114751733905))) (node (node (lf 114910844690577) (lf 9445602264933595480224) (lf 1153060609606910172) (lf 114910844690577)) (node (lf 12953329809) (lf 7449747535) (lf 123154966773776) (lf 12953329809)) (node (lf 1532067) (lf 139103322218715) (lf 1474672) (lf 1532067)) (node (lf 34088551759894) (lf 1908841) (lf 15772418144) (lf 34088551759894)))) (node (node (node (lf 2483101701) (lf 4362575917) (lf 1067481769849749676) (lf 17046683760)) (node (lf 117110136283269) (lf 14430101703) (lf 141304358772929) (lf 117110136283269)) (node (lf 125905692565637) (lf 15101206735) (lf 1736867) (lf 125905692565637)) (node (lf 7449468967) (lf 123710025162959) (lf 126456722931776) (lf 7449468967))) (node (node (lf 13355835527) (lf 12953575611) (lf 508967238281003056) (lf 13355835527)) (node (lf 12282159239) (lf 114362498449544) (lf 3309867) (lf 12282159239)) (node (lf 127005875298439) (lf 120960574963860) (lf 17046683683) (lf 127005875298439)) (node (lf 62126769446959) (lf 53332622934048) (lf 876611) (lf 62126769446959))) (node (node (lf 1384585) (lf 1581121) (lf 17114783927) (lf 1384585)) (node (lf 999903581619568790) (lf 6241787981) (lf 3187075) (lf 999903581619568790)) (node (lf 792726454291169416) (lf 1794139) (lf 139649252048936) (lf 792726454291169416)) (node (lf 12282405043) (lf 1892455) (lf 2064596) (lf 12282405043))) (node (node (lf 7674638256168252850316) (lf 581699) (lf 1153060608667254972) (lf 7674638256168252850316)) (node (lf 15101075617) (lf 14027448519) (lf 9664593936) (lf 15101075617)) (node (lf 4094042157) (lf 139103322218701) (lf 12214362166) (lf 4094042157)) (node (lf 1107989974220161190) (lf 7584161833) (lf 15436906598) (lf 1107989974220161190))))) (node (node (node (node (lf 548883) (lf 4228358203) (lf 1925227) (lf 17047519358)) (node (lf 10403111059) (lf 15369609413) (lf 8523595838) (lf 10403111059)) (node (lf 1351843) (lf 16040845519) (lf 1474595) (lf 1351843)) (node (lf 12685025453) (lf 53332690034775) (lf 15302311990) (lf 12685025453))) (node (node (lf 10000375941) (lf 139101174472885) (lf 62129856897071) (lf 10000375941)) (node (lf 1237139) (lf 15503777927) (lf 3187075) (lf 1237139)) (node (lf 30239321546759) (lf 1008921229322190992) (lf 1867811) (lf 30239321546759)) (node (lf 16040468655) (lf 17114603743) (lf 139650862661696) (lf 16040468655))) (node (node (lf 1122313) (lf 12953575599) (lf 2023635) (lf 1122313)) (node (lf 10738647188) (lf 1695949) (lf 3195211) (lf 10738647188)) (node (lf 468400752277372964) (lf 52232641372183) (lf 11274838056) (lf 468400752277372964)) (node (lf 62126769446953) (lf 1153045214564941984) (lf 2064451) (lf 62126769446953))) (node (node (lf 13892722831) (lf 106115691421873) (lf 16980599003) (lf 13892722831)) (node (lf 4362346513) (lf 15906513101) (lf 12080775184) (lf 4362346513)) (node (lf 385069) (lf 14698569883) (lf 1736884) (lf 385069)) (node (lf 99517749035156) (lf 131407143297191) (lf 15772336214) (lf 99517749035156)))) (node (node (node (lf 1597573) (lf 12819325083) (lf 1958123) (lf 139653412798566)) (node (lf 7748434236364146507923) (lf 125908377247941) (lf 9445881521099734106302) (lf 7748434236364146507923)) (node (lf 1351717) (lf 1712209) (lf 12885426211) (lf 1351717)) (node (lf 11611185293) (lf 69825498701903) (lf 139650191573046) (lf 11611185293))) (node (node (lf 13221798021) (lf 1564735) (lf 131407143362735) (lf 13221798021)) (node (lf 1499287) (lf 8486466157489704943750) (lf 3178761) (lf 1499287)) (node (lf 96218610196615) (lf 14698602707) (lf 876579) (lf 96218610196615)) (node (lf 12819226767) (lf 140202699579599) (lf 14362894422) (lf 12819226767))) (node (node (lf 11342520455) (lf 140200551866551) (lf 2056371) (lf 11342520455)) (node (lf 1269787) (lf 1695939) (lf 3293521) (lf 1269787)) (node (lf 97318121824421) (lf 51682885550102) (lf 123156577386536) (lf 97318121824421)) (node (lf 106114751783057) (lf 128108474179749) (lf 14363033686) (lf 106114751783057))) (node (node (lf 13892968591) (lf 869299194305052832) (lf 141304224653501) (lf 13892968591)) (node (lf 1319057) (lf 14832738445) (lf 13087408144) (lf 1319057)) (node (lf 1925293) (lf 6510321755) (lf 15436513382) (lf 1925293)) (node (lf 4161200166) (lf 9076843046387410583718) (lf 15302656096) (lf 4161200166)))) (node (node (node (lf 1335443) (lf 9224227824150620029082) (lf 1639370194860736556) (lf 17046683755)) (node (lf 12147925125) (lf 56630687948871) (lf 9408965512754617893054) (lf 12147925125)) (node (lf 125906229469349) (lf 62128917192721) (lf 1335363) (lf 125906229469349)) (node (lf 15906218125) (lf 123710025195735) (lf 117660629778496) (lf 15906218125))) (node (node (lf 11208302727) (lf 69823350956087) (lf 1144045712696787118) (lf 11208302727)) (node (lf 14429905047) (lf 15638077639) (lf 3227941) (lf 14429905047)) (node (lf 127004935774343) (lf 117112149942421) (lf 1335408) (lf 127004935774343)) (node (lf 1450033) (lf 9371954918371161194702) (lf 1867971) (lf 1450033))) (node (node (lf 1122437) (lf 17114325175) (lf 1126035161941164210) (lf 1122437)) (node (lf 10805797015) (lf 1925339) (lf 3342701) (lf 10805797015)) (node (lf 97318121808009) (lf 1108003719927611542) (lf 15771959336) (lf 97318121808009)) (node (lf 7084346957107568115856) (lf 1044961022799544484) (lf 1736811) (lf 7084346957107568115856))) (node (node (lf 6493974569610265067656) (lf 1153027620231053472) (lf 1153060609606910140) (lf 6493974569610265067656)) (node (lf 15100813457) (lf 6375989319) (lf 15302000656) (lf 15100813457)) (node (lf 1925307) (lf 139103053766869) (lf 2064564) (lf 1925307)) (node (lf 100617327796375) (lf 7584161895) (lf 15033303136) (lf 100617327796375)))) (node (node (node (lf 9463472261) (lf 106115557187765) (lf 1135037413930401964) (lf 9463472261)) (node (lf 1237015) (lf 15503843527) (lf 141304224555201) (lf 1237015)) (node (lf 125906229436549) (lf 14027448465) (lf 14362001443) (lf 125906229436549)) (node (lf 7449600047) (lf 140202833862871) (lf 12885778496) (lf 7449600047))) (node (node (lf 11208417415) (lf 140200686117051) (lf 508967238012370992) (lf 11208417415)) (node (lf 14429642887) (lf 127556637982856) (lf 3326251) (lf 14429642887)) (node (lf 6715398561535624495238) (lf 117112082825364) (lf 17046986878) (lf 6715398561535624495238)) (node (lf 35737416605737) (lf 53332622835744) (lf 1925187) (lf 35737416605737))) (node (node (lf 112161729912964) (lf 35738289143856) (lf 16577781975) (lf 112161729912964)) (node (lf 999903581619568782) (lf 7315529805) (lf 3219847) (lf 999903581619568782)) (node (lf 1044931881915957412) (lf 6376104027) (lf 12215287862) (lf 1044931881915957412)) (node (lf 12550840499) (lf 60480119693382) (lf 17047388286) (lf 12550840499))) (node (node (lf 7674638256168252850312) (lf 1614019) (lf 2089087) (lf 7674638256168252850312)) (node (lf 123708011454609) (lf 14966989007) (lf 16912613392) (lf 123708011454609)) (node (lf 7315267629) (lf 139103053717709) (lf 13087719478) (lf 7315267629)) (node (lf 1107989974220161174) (lf 15638257893) (lf 1867883) (lf 1107989974220161174))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819341499) (lf 893035) (lf 15772467302)) (node (lf 14161207443) (lf 15369674949) (lf 69826371108926) (lf 14161207443)) (node (lf 1368227) (lf 14966972559) (lf 1474723) (lf 1368227)) (node (lf 11879686285) (lf 69825498701915) (lf 15772074038) (lf 11879686285))) (node (node (lf 11074117765) (lf 139101174472877) (lf 110621361574202983892762670) (lf 11074117765)) (node (lf 12282159251) (lf 127008023109831) (lf 3227907) (lf 12282159251)) (node (lf 56628540153895) (lf 14430150867) (lf 1867939) (lf 56628540153895)) (node (lf 12819226791) (lf 140202699612375) (lf 1736771) (lf 12819226791))) (node (node (lf 1188959098322862084) (lf 140200686117039) (lf 2023603) (lf 1188959098322862084)) (node (lf 10067542152) (lf 1679555) (lf 3244363) (lf 10067542152)) (node (lf 468396903785332744) (lf 6308945990) (lf 13087604776) (lf 468396903785332744)) (node (lf 62125695639569) (lf 1153045214564843680) (lf 2064579) (lf 62125695639569))) (node (node (lf 113811198713999) (lf 106115691323553) (lf 16980598971) (lf 113811198713999)) (node (lf 6509830161) (lf 14832738501) (lf 100065222246416) (lf 6509830161)) (node (lf 10994736881380318609442) (lf 16846119067) (lf 14362771542) (lf 10994736881380318609442)) (node (lf 846776247694688404) (lf 9076870068535266394310) (lf 14362214486) (lf 846776247694688404)))) (node (node (node (lf 1204359) (lf 16845889723) (lf 1925347) (lf 917611)) (node (lf 12147925139) (lf 125907840311429) (lf 9445881521099733975230) (lf 12147925139)) (node (lf 1315075282931302404) (lf 62128917192783) (lf 12886237248) (lf 1315075282931302404)) (node (lf 15906218149) (lf 69825364451415) (lf 12885450816) (lf 15906218149))) (node (node (lf 7231862348606289805445) (lf 35738356244535) (lf 140203773255855) (lf 7231862348606289805445)) (node (lf 1761431) (lf 14027382981) (lf 3211535) (lf 1761431)) (node (lf 127005338443943) (lf 14430134419) (lf 1925155) (lf 127005338443943)) (node (lf 16040583343) (lf 14967038159) (lf 15033172035) (lf 16040583343))) (node (node (lf 1122439) (lf 17114325179) (lf 1859795) (lf 1122439)) (node (lf 14698111123) (lf 1794255) (lf 3211615) (lf 14698111123)) (node (lf 92919941079177) (lf 1108007568553951430) (lf 15302197288) (lf 92919941079177)) (node (lf 106114751766697) (lf 130307497435301) (lf 15034122336) (lf 106114751766697))) (node (node (lf 927837190414786694) (lf 1153027620231151792) (lf 141304224522429) (lf 927837190414786694)) (node (lf 1581217) (lf 1695823) (lf 14228258832) (lf 1581217)) (node (lf 1532079) (lf 6510321741) (lf 1474667) (lf 1532079)) (node (lf 4161200150) (lf 9076870068535266164902) (lf 126458870415456) (lf 4161200150)))) (node (node (node (lf 1597587) (lf 1548349) (lf 139104127590605) (lf 17047576702)) (node (lf 14295408773) (lf 56630687883271) (lf 141304359002337) (lf 14295408773)) (node (lf 125905424130181) (lf 12396644407632502292496) (lf 1597603) (lf 125905424130181)) (node (lf 1433647) (lf 140202833862875) (lf 123158187999296) (lf 1433647))) (node (node (lf 13355786375) (lf 69823350956079) (lf 62129856716849) (lf 13355786375)) (node (lf 12282159251) (lf 15638077637) (lf 3162411) (lf 12282159251)) (node (lf 127005875364007) (lf 121510330671253) (lf 2064419) (lf 127005875364007)) (node (lf 35737416622121) (lf 1843297) (lf 15435874371) (lf 35737416622121))) (node (node (lf 11342585993) (lf 17114325167) (lf 17114783975) (lf 11342585993)) (node (lf 855771900466610318) (lf 1053962173398220994) (lf 3211631) (lf 855771900466610318)) (node (lf 128104984289445) (lf 1108007568553853078) (lf 11275206696) (lf 128104984289445)) (node (lf 864788446912544936) (lf 1062975421309026468) (lf 1925332) (lf 864788446912544936))) (node (node (lf 7674566190327676371080) (lf 1153027620096835744) (lf 1153060609606779068) (lf 7674566190327676371080)) (node (lf 15101075617) (lf 7449731143) (lf 9664552976) (lf 15101075617)) (node (lf 1053944579064430754) (lf 123709890928845) (lf 17047126142) (lf 1053944579064430754)) (node (lf 105015642742935) (lf 62129454243881) (lf 16913268832) (lf 105015642742935)))) (node (node (node (lf 10000343173) (lf 139101174472891) (lf 1957999) (lf 10000343173)) (node (lf 47832446984211) (lf 13893165191) (lf 141304291655872) (lf 47832446984211)) (node (lf 6641602578041397330052) (lf 15101206733) (lf 14362632278) (lf 6641602578041397330052)) (node (lf 4058562945784431820814) (lf 15101321431) (lf 15772155968) (lf 4058562945784431820814))) (node (node (lf 13355901063) (lf 106115691372719) (lf 508966138500743216) (lf 13355901063)) (node (lf 14429905047) (lf 127557309087880) (lf 3227975) (lf 14429905047)) (node (lf 8486285992611741450374) (lf 990909030104334484) (lf 12080971816) (lf 8486285992611741450374)) (node (lf 35737416605713) (lf 53332488618016) (lf 1925315) (lf 35737416605713))) (node (node (lf 1216014781417381894) (lf 35738289143840) (lf 16577781943) (lf 1216014781417381894)) (node (lf 999903581619536014) (lf 7315628109) (lf 9663963152) (lf 999903581619536014)) (node (lf 1044928033423917192) (lf 51683221266458) (lf 12886376512) (lf 1044928033423917192)) (node (lf 12148170899) (lf 60480119693350) (lf 123159664394326) (lf 12148170899))) (node (node (lf 10134659219) (lf 1630403) (lf 69826438225983) (lf 10134659219)) (node (lf 1335331) (lf 16040730831) (lf 139647641436176) (lf 1335331)) (node (lf 4094009381) (lf 1008927827197329612) (lf 14228570166) (lf 4094009381)) (node (lf 1107986125593821334) (lf 15638257833) (lf 1925348) (lf 1107986125593821334))))) (node (node (node (node (lf 1204357) (lf 12685107355) (lf 909419) (lf 15435956326)) (node (lf 12013756563) (lf 14295801989) (lf 140204578824383) (lf 12013756563)) (node (lf 1466531) (lf 16040714383) (lf 12214255651) (lf 1466531)) (node (lf 15906250925) (lf 53332690001999) (lf 12214730806) (lf 15906250925))) (node (node (lf 11074183301) (lf 139100905971885) (lf 140203773452495) (lf 11074183301)) (node (lf 14429642899) (lf 127007486173319) (lf 3252619) (lf 14429642899)) (node (lf 56628540203047) (lf 14698586323) (lf 15435874339) (lf 56628540203047)) (node (lf 11745419407) (lf 14967070935) (lf 1736899) (lf 11745419407))) (node (node (lf 9731907719) (lf 17114341567) (lf 2056419) (lf 9731907719)) (node (lf 10738647176) (lf 1794253) (lf 3293515) (lf 10738647176)) (node (lf 468400752277372936) (lf 6308945942) (lf 14228455464) (lf 468400752277372936)) (node (lf 62126769446929) (lf 1153045214430625952) (lf 17046683715) (lf 62126769446929))) (node (node (lf 11745222791) (lf 106115557105825) (lf 17114816699) (lf 11745222791)) (node (lf 6510092321) (lf 15906480325) (lf 105562780467216) (lf 6510092321)) (node (lf 1433773) (lf 9224371956933029675162) (lf 15033860192) (lf 1433773)) (node (lf 103366241058964) (lf 9076870068535266394278) (lf 16913186902) (lf 103366241058964)))) (node (node (node (lf 1335431) (lf 12550824091) (lf 2056427) (lf 1925232)) (node (lf 14295408787) (lf 125908377182341) (lf 9445881521099197104318) (lf 14295408787)) (node (lf 99517413531813) (lf 62128917192781) (lf 548899) (lf 99517413531813)) (node (lf 12684992653) (lf 69825364418639) (lf 13087801408) (lf 12684992653))) (node (node (lf 4764917767) (lf 69823350956091) (lf 1144045712696983758) (lf 4764917767)) (node (lf 12282159239) (lf 15637995717) (lf 3227927) (lf 12282159239)) (node (lf 100616656707719) (lf 14698569875) (lf 1925283) (lf 100616656707719)) (node (lf 16040452239) (lf 17114587351) (lf 15033983072) (lf 16040452239))) (node (node (lf 9731907717) (lf 12819292335) (lf 1859763) (lf 9731907717)) (node (lf 14698373275) (lf 1925327) (lf 3318163) (lf 14698373275)) (node (lf 128104447402149) (lf 999917328870719638) (lf 126455112319016) (lf 128104447402149)) (node (lf 106114751766673) (lf 1062977070778040516) (lf 1867988) (lf 106114751766673))) (node (node (lf 1187857) (lf 1153027620231151776) (lf 139104127525053) (lf 1187857)) (node (lf 1843361) (lf 5436465223) (lf 117657408552976) (lf 1843361)) (node (lf 1925295) (lf 123709890978005) (lf 1925300) (lf 1925295)) (node (lf 3691298838) (lf 9076870067985174806694) (lf 15033262176) (lf 3691298838)))) (node (node (node (lf 873787397950718084) (lf 4362575931) (lf 139104127590573) (lf 2064496)) (node (lf 14295670933) (lf 12027736546106338197510) (lf 141304359002305) (lf 14295670933)) (node (lf 125906229502117) (lf 12396716465226540220432) (lf 1736739) (lf 125906229502117)) (node (lf 4228259887) (lf 15101321435) (lf 15302393920) (lf 4228259887))) (node (node (lf 11208351879) (lf 106115691405495) (lf 508967238281003088) (lf 11208351879)) (node (lf 14429642899) (lf 127557309087940) (lf 3244331) (lf 14429642899)) (node (lf 127005338427527) (lf 120960574963908) (lf 2064547) (lf 127005338427527)) (node (lf 62125695688745) (lf 53332622934096) (lf 15436636262) (lf 62125695688745))) (node (node (lf 1187977) (lf 9371810785588751548590) (lf 17114783959) (lf 1187977)) (node (lf 999887088542466190) (lf 1679437) (lf 3252619) (lf 999887088542466190)) (node (lf 128104447385737) (lf 9076798001593970114710) (lf 16912810024) (lf 128104447385737)) (node (lf 864788446912544912) (lf 1062977070777794724) (lf 1736816) (lf 864788446912544912))) (node (node (lf 7674638247921714299016) (lf 1597507) (lf 1139548160517701820) (lf 7674638247921714299016)) (node (lf 12953329809) (lf 7449862223) (lf 15771762704) (lf 12953329809)) (node (lf 1417261) (lf 139103322218709) (lf 105565330604086) (lf 1417261)) (node (lf 855784546461073558) (lf 7047274537) (lf 139653010145376) (lf 855784546461073558)))) (node (node (node (lf 11074084997) (lf 139100906021045) (lf 69826572574823) (lf 11074084997)) (node (lf 47832446984199) (lf 15503909063) (lf 141304157438144) (lf 47832446984199)) (node (lf 8412490009117514285188) (lf 14027432081) (lf 15033172003) (lf 8412490009117514285188)) (node (lf 11879702695) (lf 140202833862863) (lf 12885819456) (lf 11879702695))) (node (node (lf 13356032135) (lf 12953575607) (lf 2056439) (lf 13356032135)) (node (lf 87970997764232) (lf 127557309071496) (lf 3293511) (lf 87970997764232)) (node (lf 8486322024707295297670) (lf 120960574849172) (lf 100066832859176) (lf 8486322024707295297670)) (node (lf 62126769446957) (lf 1153045214564942032) (lf 917571) (lf 62126769446957))) (node (node (lf 9731956871) (lf 35738289045536) (lf 16577650871) (lf 9731956871)) (node (lf 999903581216882830) (lf 14027432133) (lf 10939924496) (lf 999903581216882830)) (node (lf 1044931881915957384) (lf 14832853147) (lf 1474627) (lf 1044931881915957384)) (node (lf 103366241173668) (lf 57181517430822) (lf 15302574166) (lf 103366241173668))) (node (node (lf 10403094675) (lf 1728707) (lf 8523726942) (lf 10403094675)) (node (lf 303139) (lf 14966972615) (lf 11274616867) (lf 303139)) (node (lf 7315365933) (lf 1135030266232520908) (lf 117659958689846) (lf 7315365933)) (node (lf 1107989974220062870) (lf 15638241449) (lf 1867888) (lf 1107989974220062870))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4e14983870689 0x7de0fb844503fd 0x5d20ffc1d903f5 0xf9a11dc23b048a) (w 0x1202122c445089e 0x1124244461b883e 0xe5c16a461d8886 0x112419c461f8742)) (q (w 0x1184238462188e2 0x189622b83508c47 0x2a400b4627815a 0x110c1aa46298146) (w 0xe6414c834f869e 0x264143833a86ab 0x18b607780c68c57 0x8e611c824302e9))) (q (q (w 0x11d2317c0ed018d 0xce2318c461092e 0x136c2614633812e 0x18de23084748c6b) (w 0x30231cc2230c61 0xfcc21d463b81de 0x3bc31785948c7b 0x94c0fb463f818e)) (q (w 0x116412981fa8c83 0x191614f83ea8c87 0xcda323c29f06a5 0x118423946498502) (w 0x44c2fe81748c97 0x1936081810f821e 0x120a327c2a1069d 0x125431b46518466)))) (q (q (q (w 0x194e0e681748c6f 0x11da32ac22b04bd 0x15f232bc3690822 0x176a32cc55b012e) (w 0x175a32dc575012e 0x131a32ec571012e 0x59416084b9099e 0x198615080168cbf)) (q (w 0x9ca331c22308e9 0x12ea332c0ed048e 0xce2254c1650952 0x11640fd44bb864a) (w 0x19a609781f68ccf 0x189a335c46502e9 0x135c2574627875e 0xaec16f82bc895f))) (q (q (w 0x19be0c081748cdb 0x5d2338c23304bd 0x3e42ae424b8496 0x9f433046738ace) (w 0x110c22881fc8cc3 0x19de23183668ceb 0x59233cc0ed017d 0xe8c1e244b98972)) (q (w 0x107c242467b81de 0x14742d586288cfb 0x1464314451d815a 0x15c06045ab8b4e) (w 0x19fe02b80c68c53 0x982340c23303d5 0xa141e94683838e 0x1a1e23084888d0b))))) (q (q (q (q (w 0xf3c1e9818d0835 0x87c11381748d13 0x1a361c483448d17 0x782347c415079d) (w 0x82c12b4691842a 0x5d2349c0dd01ae 0x78c0f082490312 0x120a34ac1d903fe)) (q (w 0x119c0ba46978456 0x1a6618983ba88cf 0x129625384a50009 0x77a253c1b304bd) (w 0x12dc0b2469b83b2 0x131626282c0896f 0x124a34ec21b02e9 0x6240f0469f8702))) (q (q (w 0x1a8e20b83d08d43 0x1625184a10009 0x119a250c09b0695 0x3c41354467881e) (w 0x1a96230848a8947 0xf4a353c07f01a1 0x94c24946a9851e 0x15241c485588d57)) (q (w 0x1abe07580c68d5b 0x1332358c32506a1 0xe461c882c10c6a 0x3220d3c1a700d9) (w 0x26c1a444cd80b2 0x1ace0e082608c6b 0x37406d80a301a1 0x1a76110869c81b7)))) (q (q (q (w 0x77a35ac39d0781 0x61c239844b0302 0x1ade20f847e8303 0x1a7611186110d39) (w 0x5a40ed811f03bd 0xf401f81fc82d3 0x1aee18084328d73 0x4f235ec3c907cd)) (q (w 0x114433a81fb034a 0x1b0620f83dc8d7f 0x24c064801f03c5 0x15842b7861e8d87) (w 0x107414883ee8c3f 0x31c00e80c28d8b 0x9d40e782388d8f 0x8dc0ba46c984de))) (q (q (w 0x116412081f8846f 0x7400f81e68d97 0x7d401d813a803b 0x107c2e841f5834a) (w 0x68433746cd8bae 0x1b3e01a83ea8cdf 0x7840f381db0cdd 0x25c19d46d184ea)) (q (w 0x1b5622781de8da7 0x113c0f146d787a2 0x1b6e19286d28db3 0x13f236ec3f90bfd) (w 0x92a36fc619038a 0x46c0f1424b84a2 0x7fc0d281fc8dc3 0x11740ff41a583b2)))))) (q (q (q (q (q (w 0x1b9614883448dc7 0x78a373c2a30579 0x107c21c46a18d42 0x70c0e084f88dd3) (w 0x1bb60cf81f68dd7 0x1a52377c24b03fd 0x116437741a5834a 0xcec142811e8d2b)) (q (w 0xddc19c46ef83c6 0x89410e81748de3 0x8f437682728de7 0x1bd6010833a8ddb) (w 0x190e0ec80ab0c85 0x1bde238844707a9 0x119c0ba824d0919 0x112c20484728df3))) (q (q (w 0x88c13781e10da2 0x123c21f84908da3 0x69e01b81a6891f 0x10ba0fac10503e9) (w 0x9f4155442f8816 0x10c620584308557 0x4ea198c27f0661 0x41409f413b820a)) (q (w 0x4f6082813c827f 0x1062219c40b0865 0x102420d44198812 0x47e081811e8837) (w 0x19ba08ec1030239 0x102c35d44918206 0x104e20284128cdf 0x109214bc279052d)))) (q (q (q (w 0x3fc0864425880e 0x6061138180821b 0x1b220b4c17102d1 0x110c35f417181e2) (w 0x59625a81648d77 0xb0225ac4c10581 0x131c16044c18986 0x59626c81648583)) (q (w 0x130225ac4d90969 0x135c25944c189b6 0x12f626b84bc8967 0x132a25fc4cf097d) (w 0x133c16044c3899e 0x131e2de80168583 0x5a165c2cb002d 0x9ec00b427f84fe))) (q (q (w 0x132e288801684f7 0x5a13bc277002d 0xb1400b427d84fa 0xb461688016858b) (w 0x5a267c545002d 0x169c00b44d78b66 0x136e2c7801689b3 0x5a288c5c5002d)) (q (w 0x170400b45458b92 0x15ee2bd80168b1f 0x5a2d3c5b7002d 0x158400b45af8b5e) (w 0x5e27580168ac3 0xb5200ac01505a9 0x2c16a44eb8a2a 0x4600882d48017))))) (q (q (q (q (w 0x131a16ac52f09d5 0x3f426544c78a5e 0x9de28982768997 0x135a267c501099d) (w 0x146426c44d78a4a 0x136e28684da89b3 0x1512275c5370a21 0x14cc2c745118a76)) (q (w 0x1426284857a8a2b 0x16ba28cc5290b4d 0x14142b045298a42 0x5e26f80168a8b) (w 0xcfc194828704fd 0x47a26fc3770672 0x15860f186a1003e 0x11d22bdc45d07d5))) (q (q (w 0x169e20c858f8322 0xce419f82e70892 0x97a2d7c3770c42 0x4440f145b3838e) (w 0x169e2d384708b6f 0xcfc319832904f5 0xcdc17385a68b7b 0x17061bb862308c2)) (q (w 0x171605780a50a89 0x8da2e4c13107cd 0x9d413781cb039e 0x72c11e8272846f) (w 0x98211bc2370de6 0x6ac039423d842a 0x9c0ef40738342 0x5d40b481db004f)))) (q (q (q (w 0x9d413781810342 0x63420c41698da2 0x11d40c3866a8357 0x1184246462188f2) (w 0x5a611181688cd7 0x1afe0e781cb02e9 0x10f2364c3850905 0x98232bc3bd0cae)) (q (w 0x101c21c46fb8386 0x3fc0a146fd880a 0x134420946ff8202 0xe141dc44d18582) (w 0x1c061d78492870b 0x1e2381c46508e9 0xdac1c2470580c6 0x1c1e10c8260870b))) (q (q (w 0x9da384c12507bd 0xae2385c0910132 0xdec324470d853a 0x4400a84da8c93) (w 0x44288470f8016 0x10da388c6150016 0x91c13847138822 0x2ee05d864e8e2b)) (q (w 0x124a38bc3ad069d 0x8e4138471988ae 0x12d625a84c88e37 0x19aa264c1d903c1) (w 0x3fc0a2471d84a6 0x130c18b40ff8202 0xbcc17b83da828b 0xbde11184c885e7))))))) (q (q (q (q (q (q (w 0x185427e80f10e35 0x88c34d43178a76 0x79422584748987 0x1c7e203847e8e37) (w 0x167a390c22f0905 0x1c8e30b8619092e 0x11fa392c29f07c9 0xe2e1c583bb05e2)) (q (w 0x135a393c02b04f5 0x1ca600580150022 0x14de11185370d39 0xd3a34ec1030e4d) (w 0x167438747278702 0x26c14887268e1f 0xcec172837e8e4f 0x1cb609082008e57))) (q (q (w 0x1312397c01504f9 0x6ec25c4731897a 0x8d412f4733836a 0x24435086ee8e6b) (w 0x1c42377c62b03ba 0x176a388c615002a 0xda41dc4737875e 0x41c08181de8e73)) (q (w 0xa64150872e8e77 0x5400885148e5f 0xa7c1a7473d8c1e 0x1d0602482bc8e7f) (w 0x4ea3a1c23303d9 0x1d161f583e50352 0x1d1e15e8021056d 0x50a013c02703c1)))) (q (q (q (w 0xcd40f24749824a 0xbce17983ba866b 0x1d2e118812703d5 0xbcc17882ef07b5) (w 0x1ec00d807885e3 0xe961d2834c85e7 0x1e403d801b00b5 0xf6e04d81f68037)) (q (w 0xf161d083190789 0x61401182eb00b5 0x322011c07500f6 0x1a920c2c0530126) (w 0xe041a242eb88b2 0x1d3e1bb833e8e9b 0x1b3a3a8c20701a1 0xcc06246cf8066))) (q (q (w 0xd1a3a9c1fd0067 0x125c35247558136 0x1d66189843c8eaf 0x31a3adc04d04fd) (w 0x11e02380eb0152 0xf2e01583cb023d 0xc606180310191 0x1ba208fc6a1023d)) (q (w 0x6cc21c475d87e6 0x1d8619283368ebf 0xcda06fc0d101bd 0x3ec11b4763850a) (w 0x8de08081ea81f7 0x79c0f081dd0d39 0x1d9e03f82768ecb 0x1da624781af01b9))))) (q (q (q (q (w 0x171a3b3c0950ecd 0xa142d8476b8d1a 0xce4385855e8edb 0xd8c3b7c5a50e17) (w 0x9e431a477186be 0x1dd608d81e48ee7 0x83c10385b10abe 0x16fa003c00701a2)) (q (w 0x1a441304777838e 0xa6c1f246918eee 0x1de622a84270eef 0x9dc04386910abd) (w 0x1e2d28767000e 0x22400a837b0e15 0x13c06040878b76 0x374031808704ee))) (q (q (w 0x8ac00384e901d6 0x16943b385c30ee6 0x1e13c874d01ce 0x7840ed81dd01a1) (w 0x1d9c12e82150abe 0x1a4608981e6810f 0x1692385c2790d19 0x16340738007010e)) (q (w 0x12bc25b40078ee2 0xc9431340878142 0x85c04340a18b4a 0x97c0f6874b02f2) (w 0xd3c15285b504ba 0xa3c13b8015075a 0xc9436d876f05ca 0x16ec2d885a50abe)))) (q (q (q (w 0xc00085b90a1e 0x171a000c5a9015a 0x39c00082330142 0x1c2d4858d0b5a) (w 0x63b885790b5a 0xd541e0831d0015 0xf02001c0ad073a 0x9da003c3990632)) (q (w 0x1ad2001c5bb0006 0x1c0018015063a 0xd22001c0ef0b76 0x2542d2400784f2) (w 0x1c04d80530182 0x400185a901de 0x1fc06140878ee2 0x1c04d808704ee))) (q (q (w 0x407780030b52 0x52c1f340038ee2 0x540058276800f 0x21e142833a80ff) (w 0xc2e183770b49 0x46c2d840018002 0x1d9c13b875103ce 0x28607680c28007)) (q (w 0xe3b380030106 0x322041c18d0239 0x16406242a581da 0xd5622d864685cb) (w 0x157a1ccc2790e11 0x1dc400085a50006 0xe1e6833c8003 0x123a1d1c3a3091d)))))) (q (q (q (q (q (w 0x89423944af8762 0x11d22dcc41708c2 0x18a2323c20706f6 0x15405f46b581d6) (w 0x1cac19c470981d6 0x1d2e0e0825e8e57 0x846108820b0919 0xcfc228846d03c1)) (q (w 0x157c14280970da6 0x1d362e185b10b4a 0x19223a8c3ad0021 0xd940684767864a) (w 0xd843a8436588ca 0x16941508767069e 0x42e180b10b76 0x34432380108543))) (q (q (w 0x118400683610762 0xd8c1af83388c8f 0x171c323821086bf 0xf34369870b0886) (w 0x83c10381e508e6 0x342dd836501a2 0x25c1af85b10b86 0xa842d485a50abe)) (q (w 0x2ea107c74d0002 0xd8c31940bb875a 0x81c0c880d10452 0xddc1b2847508e2) (w 0x38c12f421184b2 0x13a41afc1c70543 0xd141c083c10642 0x16fc11980ef04f2)))) (q (q (q (w 0x3410884950b8e 0x16b41bb85790002 0x1dcc06e4211841e 0x90c033836101ea) (w 0x11d410386f301a2 0xddc108858d0936 0x83c2d685bb0a26 0x1694000800d06ca)) (q (w 0x126c07c83c2840f 0x2c41ce864e8423 0x410385a906c3 0x62e1820f0b5a) (w 0x25c103c285067d 0xd9607783c6841f 0xe662da83990a85 0x2340ee832d0115))) (q (q (w 0x4403f408b814e 0xffc1cc407f8b76 0x1c321ccc3f107f6 0xdd4142807f0632) (w 0x1342d2820f06de 0xdd60c9841a86df 0xdd61ba839907ad 0xc641cec399057d)) (q (w 0x13a61cc8578879b 0xdd4223837106cd 0x24c08d802d07a6 0x22c195839304ee) (w 0xdbc1e6807f0002 0xd9a1bac4e90af2 0x118c13b832f072e 0xf4c344811b06e2))))) (q (q (q (q (w 0xaec1ba82ab0792 0x42dd807f09d2 0xcbe2bc836f079a 0x15e4197831d0739) (w 0x3bc3b980c0865f 0x9dc046808b0b52 0xdbc000832f0512 0x22e19480868003)) (q (w 0x14c13b808d0b4a 0xf02000c36f0002 0xe4c33b432f8742 0x600085b086cf) (w 0x96a1b7c49b0cc5 0xbf424743758466 0x42af439385f6 0xcdc22484708003))) (q (q (w 0x9da16fc2df05c6 0xcb41aa4277811e 0xe8602c8560873b 0xb2c02683990575) (w 0xa140438095011e 0x15e428982990b62 0x39c33843cd864a 0xdcc1e6807e89d3)) (q (w 0x9dc04343cd86f6 0x113414e801f0ac3 0xf3c1eb82b7057e 0x13413b458d850a) (w 0x113415d8087003e 0x16341e783d705f2 0x18742b0401f850a 0xbec17e804d00a6)))) (q (q (q (w 0x9de14282b70576 0x164029811d0d09 0x122415f86d30882 0xbfc18082f90c3a) (w 0x105c142846104ee 0x7c234876b003e 0xf342d482790b62 0x16b41bd837300fe)) (q (w 0xe642d840018002 0x16942e185790002 0x16c410785a48003 0x12ea000c55f0002) (w 0xa143b0401f812e 0x9de195835080ff 0x157a15bc0e90b65 0x11341e742ff8db6))) (q (q (w 0xf4c04183ce8733 0x23c0454083889a 0xf3602680c68117 0x11bc1cc43d7815e) (w 0x25c0f086d3067e 0x170c2d2855f03b2 0x2bc3a943998002 0xbfe17f85a48913)) (q (w 0x1b4c062804d0d75 0x4289855f012e 0xbfc2d482790c6a 0x16941cc83fb07fe) (w 0xe66115825a85ff 0x7da289c4590d55 0xbfc2d8455f8482 0x158609881fc85ff)))))))) (q (q (q (q (q (q (q (w 0x1ac22bcc09703c5 0x25c17b458d88be 0x16943b682fe85ef 0x16a60ec81e285ff) (w 0x16a21d0c3a10189 0x5426c45a98226 0x16b62ea80110016 0x16d6046809309b1)) (q (w 0x170e08981db03bd 0xf920e4c1c90ca5 0xcac1b3461d88aa 0x82c068436786e2) (w 0xc6418e80108417 0xbae12582ea8c6b 0x11c40c8820502e9 0x2c39e464788ea))) (q (q (w 0xcac1d2464f8c1e 0x82c06b432b88ae 0x6bc18384308417 0xbbe1778296835f) (w 0x70c26e805509fd 0x24c3704307838e 0x2bc05284cb074b 0x1b04293465383b2)) (q (w 0x16da338c5310cc7 0x92c0fc46778132 0x3f40f186a1029e 0x1aae22c81d90a5a) (w 0x132c09780b903f9 0x1ac60e185308173 0x1aee28583f10dfe 0x1002360c1c30dfd)))) (q (q (q (w 0xff433146e1826a 0x198e29c83f10202 0x14d4261814f0d96 0x7f20a7c53103b2) (w 0x195433340bd817a 0x23404980b88987 0x198c0ec84590d56 0x110c0d240b98a62)) (q (w 0xee41b4833d0156 0xf2c36d851b0712 0x15e428586a101ce 0x3f428b82f7012e) (w 0x2e429a81d90a5a 0x45c09c84008a37 0x132c057869503fa 0x9c0f081df011a))) (q (q (w 0x11640ec852d01fa 0x194c37081f8804f 0x89c34586950496 0x146c29c8459004e) (w 0x14d40ec852d01fa 0x71437f40278172 0x3ec26e8531038b 0x13fc29680fd0936)) (q (w 0x147c29a83f1029e 0x13fa013c6bb004e 0x132a013c0270172 0x124205cc0af014a) (w 0x7dc0af815d0492 0x24c265812f0096 0x9e013852d011a 0x9c2d481d90741))))) (q (q (q (q (w 0x2e404985b6804f 0x132a013c1d9004e 0x1af205cc08d0126 0xfe429840fb826a) (w 0x53e013812f89fe 0x1bfc11f86b10a15 0x7fc01384ff029e 0x11743388538804f)) (q (w 0x53c080802708b2 0x40434040278156 0x1b020a7c0270a0e 0xf7429341f987f2) (w 0x8fe22881e2844f 0x26c28580430c5d 0x13fc0f781f901fe 0x3fe01385070202))) (q (q (w 0x1640f7809b0c59 0x141c080853101fe 0xe861f880ff804e 0x4cc34580b90ec9) (w 0xf240ae83d3025a 0xfcc29380590923 0x3f429181130a62 0x4bc07f83a10a5a)) (q (w 0x4b40ad40ff81fe 0x44c2e181750392 0xfe41f984ff0a4e 0x14b407e84170a62) (w 0x1a8a097c3f10446 0x3b4137415b822e 0x16408984908743 0xfcc27f85270a46)))) (q (q (q (w 0x14b407e83f107f2 0x88c13644918a62 0x1bfc0fc81b30a16 0x141c11b822b0a62) (w 0x1c22248c491004e 0x56426e812b0172 0x9840d98307038e 0x3f410a868b01ce)) (q (w 0x14c407f851f0a5a 0x44c08081ef0136 0x141c24884ff0a46 0x25c28b40b9804e) (w 0x124427f80b90d22 0x170c0e440b98a46 0x2e4285822304da 0x8ac24884ff0a46))) (q (q (w 0x141c29680fd046e 0x85423b40b9804e 0x10f413083690822 0x71c18980e9077a) (w 0x44c1ff86d684db 0x12461e48724860f 0x1bfc26e81b30945 0x25c34841c5838a)) (q (w 0x8ac0e284a389fe 0x88c28b8523046e 0x128a0e2c0270a0e 0x142c28b852303f2) (w 0x10a411341f9838a 0xe42113c101083a 0xef41a1835b06da 0xf7c17884350776)))))) (q (q (q (q (q (w 0x6c4096852707ba 0x7bc1158061044e 0x71c27f84dd04ba 0x11ec13081b30386) (w 0x39c295850f0202 0x7e410a868b093a 0x14b407e81c50a16 0x3fc28f80270a0e)) (q (w 0x14e2013c5310172 0x4bc18340ff829e 0x14c41fc84ff0a46 0x4b412241018446) (w 0x170c0ef81750852 0x11ac089852d01fa 0xf2408983d10d46 0xfcc27f85270a46))) (q (q (w 0x142c07f853107f2 0x2e401383f10202 0x10741c0848e804f 0x3f622a848c8173) (w 0x1bba07fc0970999 0x86c2e141018652 0x9e0138534825f 0x53e09982a307d5)) (q (w 0x3ea0d8c2fb078d 0x29c1ce40fb88ba 0x9e0138502838b 0x16d20fcc4970b71) (w 0xb8416f4227812e 0x4060098100846f 0x16f2122c4950b81 0x101426842df812e)))) (q (q (q (w 0xfa422083ec85e3 0x1c6c2248002860f 0x1a1a001c47508f2 0x4940f7435b892a) (w 0xe7622c871c8723 0x3f6230849701f9 0x114a1efc5fd0e51 0x7ba1f4c46108b2)) (q (w 0x12c4086409d813a 0x29c04680c287db 0x25c08f8578814f 0x11ae228862a823f) (w 0xdfc19e44a38cee 0xb1616282d104f6 0x56219ec0970cf1 0x54c06444b18256))) (q (q (w 0x1640af415384ce 0x5d20a9c09702a6 0xb4c02581c90962 0x11440ee872b058a) (w 0x884111821b020e 0x128c04b81e703c6 0x25c0a682a48437 0x3b4018414d8436)) (q (w 0x11440ee833b04f6 0x40c251809703c2 0x55c15242218436 0x86c0a6822102a6) (w 0x5400b414d812e 0x54e27b80110016 0xbc20abc1b10785 0x5ee21b843b02f6))))) (q (q (q (q (w 0x6c601d803f069d 0xee210dc38d08fd 0x12110c3bb05b2 0x9c2524005804e) (w 0xb1601384b884cf 0x12da16cc0270951 0x9c0b244a5804e 0x12a6013865e82cb)) (q (w 0x1242013c0270e65 0x6f4254449187f6 0x1600284aa837b 0x5400580110a51) (w 0x8b401344ab8be2 0x7ea258c25d04c2 0x12de22884430166 0x8a225cc0b30b19))) (q (q (w 0x124a0b6c16702da 0x11742b044cb8496 0xa1c04a833e89a3 0x13fe09883ee89bb) (w 0x1722281c3f90c1d 0x1144369450788ba 0xc40f087650a17 0x5540034031812e)) (q (w 0xc2003c40d0816 0x98e2b7826304ca 0x99626284bd052d 0x11ca131c2630ba9) (w 0x51a14bc409081e 0x2c41e64147824a 0x31c03e80c88163 0x143e05784c6897b)))) (q (q (q (w 0x10342048285079d 0x15bc11184728a2f 0x146e204840f0c22 0x42c1ea82850ba9) (w 0xfd420684090286 0x15ba28fc5530c1e 0xf2e0b583cb0d36 0x16141e585170ba9)) (q (w 0x143a1e5c553024a 0x5ac08e84c900fa 0x154c092858503ee 0x12d418a450f8242) (w 0x86c1c4838f05b6 0x107c37483470876 0x15ba18ac5bb0806 0xf2c1ea850f0236))) (q (q (w 0x6cc28f840d0812 0x146c13485fd04c6 0xe3e04784c684d3 0xa5a1e5c3770ba9) (w 0x5bc3088537092e 0x143e1ff8516896b 0x18f228bc4b50add 0x146c24d84ab0626)) (q (w 0xb3c0e881530366 0x185420f82c905a6 0x1844134860f0a2e 0x80414884a083a3) (w 0xa5a134c45d07de 0xa5e308816f0a6e 0x7fa250c4550ead 0x1814131845d0156))))))) (q (q (q (q (q (q (w 0x131a131c56f03a2 0x133428bc08d0126 0xe406f451b8546 0x30a28fc00d007a) (w 0x37a291c08d0146 0xde006803b006e 0x14bc0c2852304f9 0x23406840df81da)) (q (w 0x37e06f856e8a47 0xf401a833d0add 0xca01ac5d501be 0xf940a8813b0076) (w 0x10340b7840b07de 0x98c01a81d10c0a 0x782019c56f012e 0x25c01984450a6e))) (q (q (w 0x11da019c16f0ade 0x184414b849b06fa 0x102416982c9081e 0xce01985d4806b) (w 0x5bc0b583fd03a9 0xb4c28f403b8066 0x37e0b7817304ae 0x5bc019816b03a9)) (q (w 0x47e0ec811e8277 0x16720e8c0e70b39 0xf42131c033094e 0x5cc0b785fd0c9a) (w 0x141a164c40d0812 0x97a19ec40d0816 0x13a42c2437d81ce 0x6cc01d8615067a)))) (q (q (q (w 0x4ec019859d0be2 0x124c115837c894f 0x103c2f884a708aa 0xcc2ce81b30816) (w 0x11541ad8610894f 0x362283c4a70816 0x38404d81e70d4e 0xdd412f81f1042a)) (q (w 0x141c30a82570466 0x5cc0b781210296 0x7a409d81b305a6 0x146a0f8c0330b3a) (w 0x1854119825f01c2 0x7c41f3830708aa 0x4ec0d9840d0816 0x124a0f8c0330b3a))) (q (q (w 0x8ac119861508aa 0x15ba283c40b081e 0x37c13e41f183e2 0x1844049808d06b6) (w 0x1c1f7856f03ce 0x129c206852f0816 0x96c10a815103d2 0x141c0d9813b03e2)) (q (w 0x15ba003c0330b3a 0x1c0aa844503be 0x6cc0f8825b042a 0xcc2ce85070276) (w 0x161401d833c800f 0x1852003c13b000e 0x117427f40df8d02 0xc1a0f8c40d0816))))) (q (q (q (q (w 0x37a01dc40b0076 0xec09081510c3a 0x103420581f10b0a 0xee09d80330b3a) (w 0x178a06fc095071d 0xec148829f068a 0x1812003c0070702 0x167411980070c36)) (q (w 0x183a01dc60f0066 0x48600386050c36 0x18141f981b30629 0xb242b741f1800e) (w 0x8cc38086148593 0x28c08884c6862b 0x103c1158314867b 0x115c30a43158816))) (q (q (w 0x57218ac3150466 0x1a021c7c0510222 0x7642b744a7824a 0x6cc18a837c898f) (w 0x11218ac0330b3a 0x27c1a44005800a 0x2740028045852a 0x1bc2dd83150bc6)) (q (w 0x1600c80070c0a 0x5ac01982c903a9 0x140a1409f82de 0x162c28125028e) (w 0x5ac0e981b308b2 0x504003860502de 0x94c00242958066 0x5040e982950916)))) (q (q (q (w 0x5bc205840f02d6 0x1c30280330366 0x17f2002c09f07e2 0x27c002855307fe) (w 0x111434f83b8800b 0x85423b81df06d2 0x8ac24f856f04c2 0x7540aa81d104c6)) (q (w 0x103c0b583b5000a 0x6cc204816f0816 0x1604f80330b3a 0x142f884950c21) (w 0x102c11583a2800f 0x50610a8472813f 0x6cc204840f04b6 0x1c019859d013e))) (q (q (w 0x1630880050be2 0x1852003c0ad069d 0x2f201dc0050076 0xec2c2845f098e) (w 0x7c411583da8077 0x183c0eb806f0242 0x1854019816f02d6 0xee01d85e3000a)) (q (w 0x8cc00281210c29 0x1430a803b0b0a 0xf42002c0330b3a 0x103420481510296) (w 0x1609d85fd000a 0x12a2019c0e10191 0x7c2ea403b8846 0x1be1178480803f)))))) (q (q (q (q (q (w 0x27a05ec45b0921 0xdb41de409f892a 0x8bc1624121861e 0x145c061413b846a) (w 0x52e05580ef07ae 0x546308849b052d 0x96c10a83cb08ed 0x18b20aac409081e)) (q (w 0x26c0f6416b80aa 0x71c2a984f702d6 0x167430881550386 0x52c2c2823302a2) (w 0x52e30781510b3a 0x69c28b87090279 0x7dc06e845d006e 0xb3c0b9816f03fe))) (q (q (w 0x99a01bc0ab05a6 0x12c036413d8032 0xb3c0b78709017e 0xb4c34980d90a46) (w 0x1b60b7817304ae 0x52e2f8814b0add 0xc8427b835f0c1d 0x167424a809f0cf6)) (q (w 0x52c30a85f10c22 0x27c24c8664813f 0x52c30a85f1000a 0xdd40a08610813f) (w 0xda0a0c409081e 0x97c27b822b01d6 0x1614073809f0d32 0x9640e1849d0282)))) (q (q (q (w 0x50604f8615076a 0x184411182f70069 0x1a3439882ee806b 0x1b24187830d0246) (w 0x8ac1db81eb0cfa 0x88c23b826b06d2 0x16ec2048403081e 0x27c0768389000a)) (q (w 0x167401a85850c22 0xb3c1da83b30282 0x18541c4834105a6 0xd62a9860f013e) (w 0xdc13680eb09ed 0x103c33e86110456 0x1344302860f013e 0xed41d981d90156))) (q (q (w 0xe241a082d3059e 0xde01a809f0c2a 0x88412f81bd09ed 0x1a3407080eb05ea) (w 0x1214364806d0332 0x1d0c119809b03d6 0x96439080370b0a 0xed41d985bb0806)) (q (w 0xe241a082d3059e 0xde01a809f0c2a 0xdc2ce814d0ba9 0xd604f83b5006a) (w 0x15ba01bc0e7013d 0x15bc3218035806a 0x18140be874880db 0xe041c185070952))))) (q (q (q (q (w 0x195c1b4830d0772 0x984090821508ee 0x103c1168231006e 0x16142dd84090806) (w 0xdf40e1809f00da 0xef2091c09f0386 0x48c307414181ce 0xc341b584a88247)) (q (w 0x16ec20183bb0772 0x12a20a5c09f0242 0x8b40a583870706 0x98412e8197037e) (w 0x161409085bb0806 0x79a036c09f00da 0x17c28b8709067a 0xda41de830b00f6))) (q (q (w 0xdc036821508ee 0x154c27b80eb00aa 0x1024207812304da 0x184404f856f000a) (w 0x15bc25a859d0c1e 0x25c2ea4005806a 0x13da01bc0a1006b 0x27c07080e90c52)) (q (w 0xee41b4801e80ab 0x15bc01a809f00aa 0x178c05680050bc6 0x2b401b859d000a) (w 0x7e2b780050bc6 0x167201ac0e90e95 0xe0425c8585094e 0x185430280050bc6)))) (q (q (q (w 0xac40604037803e 0x116c01b80ed0676 0x18942a9834f06a2 0x178c1c085d5064a) (w 0x35a02ac01f000a 0x23c06f80d10072 0x116c01b80ed00aa 0xc941a783510c4a)) (q (w 0xb4c0b985530baa 0x7c1c080050bc6 0xe606f82e4806f 0x12c28f862f04ad) (w 0x12e41a786250072 0x5bc01b85d5064a 0x142f182d302e6 0x178c056801f0702))) (q (q (w 0x17f2002c503000a 0x142a985d50a1e 0x7e3968142800b 0x98401bc2190275) (w 0x15612380fc8073 0xe6013803904bd 0x115421482550d49 0x169c171867a80db)) (q (w 0x13aa03dc46108e2 0x70c37e409f809a 0x8ac22782008143 0x35e321858681a3) (w 0xfaa06fc24103f5 0x1a5c13740fd8272 0x17e02f80408247 0x1c1a06fc45901bd))))))))) (q (q (q (q (q (q (q (q (w 0x14dc0f3414b8376 0x5561ce857682a3 0x5ae22c82410919 0x14a20b7c12507c1) (w 0xdc12f4173815e 0x1574230816a806f 0x30a0b5c5750ab6 0x666055817d81de)) (q (w 0x5aa0d3c0ab0185 0x5ae2ba855d092e 0x10f20dec4170239 0x1411d41d18386) (w 0x5d6002817483a7 0x6920ebc0050471 0x1434441a5800a 0x7b6002824a83d7))) (q (q (w 0x1bca0b8c00502e1 0x1434541f1800a 0x8be00286f883f7 0x5a2005c0050015) (w 0x143104169800a 0x8e600286be846b 0x52008c0050021 0x143974015800a)) (q (w 0x92e00286468477 0x72212bc00505d5 0x1431a41c9800a 0x1600284ca84c7) (w 0x15742ba80550ad5 0x5ce052817280ab 0x10dc21281b70879 0x99e05184ea836f)))) (q (q (q (w 0x123c135c1af01b9 0xa5e0058544852b 0xb12158c4c90b01 0x1cec0b442c98462) (w 0x5ac2b941698446 0xb3e04684da82d7 0xa5a169c2e30b4d 0x74a14bc0150022)) (q (w 0xbae1378275039a 0x1994175821d0391 0xbae24b850501da 0xbd60058015099d) (w 0x3720e4c1c904e5 0x1a605480690416 0x82e083810303c5 0x5d422a824d0529))) (q (q (w 0x9543b4424d845e 0xbde12a848e852b 0x19a2126c2950499 0x44c34d4295815e) (w 0x93c1248174862b 0x93e18984e68493 0xcf61d483b10e1d 0xbd21a8c0e90d31)) (q (w 0x6e412f42f58022 0x84c0ba435f8462 0xe8e054863e8427 0xe8413a81cd03ad) (w 0xe8605483cc839b 0x170c36a86a302e9 0x5740b0819f03f6 0xf2e089805907fe))))) (q (q (q (q (w 0xd921e6c0a30a11 0xb8e2d3847105c6 0x43a1b2c0e309e1 0x43e0f081e703b6) (w 0xd6a1edc42d0925 0x99a1f0c42708aa 0x12c26b42678152 0x3740d784928807)) (q (w 0x102e22083d28813 0x9f21e6c0a90799 0x67c09f440d8d72 0x67e189843a827f) (w 0x722164c22d0591 0x734112821d03ae 0x105c32541c981da 0x103e0548510839b))) (q (q (w 0x10de05180a909b5 0x74a21dc1a10469 0xc0c335443d83f2 0xb3a220c4610916) (w 0x10dc06380c3009a 0x6a40fb42cf830a 0x7ec0e6822e8917 0x4720e6c66b04aa)) (q (w 0x6f41e941898312 0x46c1e941bd879e 0x1b742a6422f8512 0x153c1fc86068923) (w 0x15641fc86188933 0x128621484a0893f 0x12820e4c5330391 0x12860f8822503a6)))) (q (q (q (w 0x12d62ff83f30bf1 0x1a92141c2830d1d 0xe041ce44b98862 0xea41d8864e898f) (w 0x110425c43a9873a 0x132e10282288973 0xea169c2d308e1 0x9ac289403b8842)) (q (w 0xcc2135c2530156 0xe92044c08906c6 0x2ac1e6436383b2 0x2861fc80a0874b) (w 0x120a3c3f7028d 0x1cec087400588b2 0x69610581a4821f 0x1a2132c27904c9))) (q (q (w 0x101c01d400d801a 0x36166800c8077 0xb8a034c0ef0789 0xaf213cc46306e2) (w 0x5fc21c42cd809a 0xf161fa814282ff 0xf361d8825507b5 0xa5a1edc1a1091d)) (q (w 0x7ec08744078762 0xfcc1fb8554821f 0x152c1fc85f28843 0xdc41cb83c2899f) (w 0xcbe18c832e872f 0x5d2268c2a304f9 0x11d226bc1fb0e06 0xfcc2b544eb888e)))))) (q (q (q (q (q (w 0xbbc1a243f38ae2 0x8dc30f42ef897e 0xdcc1bd82f4897f 0x126024805e89ef) (w 0x1561c0838900a9 0x17e13881cb0469 0x188a11ac4c70c31 0x122263c4610b1e)) (q (w 0xd1a024c1390546 0x6d439a44ff8712 0xdc41bc85ac8a07 0xf241fd868486f3) (w 0x105414583d48a0f 0x9bc21d82748a13 0x9d60df813a84df 0x4561e481150d51))) (q (q (w 0xb1610b82190589 0x9d612e827504c1 0x9ea1aec38d06b9 0xa2c16a8011002a) (w 0x70c01b428b851e 0xa441a4403784ea 0xa5a1c6c09b0693 0xd1221dc37306f6)) (q (w 0x71c270450f8d8a 0x7c413745138386 0x1212137c49b0dda 0x25429444858a1e) (w 0x3441f7450f811e 0x138c21980e30b66 0x3bc024832f00ce 0x4e4151804d0082)))) (q (q (q (w 0x117404780950a8a 0x18ea020c3770ae2 0x1bc419485450042 0x1bc422884890e9e) (w 0x9ba010c45d0082 0x1414010855d0ce6 0x86055856706ee 0x12c27185130541)) (q (w 0x15142b880c7008e 0x156c119808f012a 0xf1a020c0ef0aea 0x19cc24d8211097e) (w 0x841bb80410aba 0x13742a2402182fa 0x841bb80a30152 0xc9c19b40218ace))) (q (q (w 0x2ac320404186e6 0x35418283b28093 0x3b4126406781b2 0x155409281ef0136) (w 0x17fc0fc8175025e 0x123c22a842d0c0e 0xea41d884410b0e 0x18e41b9837b0c9e)) (q (w 0x34612385710a66 0x1b4206ac33507a9 0x114a06cc0ed012e 0x41c08482d5064e) (w 0x118412a824a825f 0x169c173833e82fb 0xcda0fcc4610c46 0x25c0f042118892))))) (q (q (q (q (w 0x1d3c015857884ab 0xae04b81d9023e 0x9be1b9837b0955 0x1020a8c09702a1) (w 0x188c20a84ab050a 0x12ba182c5f704de 0x88c12a432f883a 0xc1422084450ace)) (q (w 0x16542fb8521087a 0xddc04b81f8860b 0xcd6193876283f3 0xb54008827b066d) (w 0x112404a808f046e 0xb8c2d783c704f2 0x55a11bc37701f2 0xa9c1f7415781f2))) (q (q (w 0x1ea09bc42b026e 0x55c11b407b86ee 0x5b425c415786ee 0xddc31b84c70996) (w 0x9e61cf83e0846f 0x12c20cac1950589 0x6d412f42a7858a 0xe20dac2a70462)) (q (w 0x98201cc3850582 0xca43ad42a7858a 0x30626e83390182 0xcfc05480a304f5) (w 0x47a171c4dd0182 0x3840b4411f89ba 0x8841c5803882d3 0x9e01382a68673)))) (q (q (q (w 0x63e03c818f0035 0xcda03bc05700ed 0xe0417b42a78886 0x15a41118596866f) (w 0x8e4032801a867f 0x74c216848e80cb 0x7c20e9c22503e2 0x196112821d00ca)) (q (w 0xe7e216833d05ed 0x25c1d4c7550d69 0x1c521d9c0e509ce 0x3dc02f43e181c2) (w 0x10ae318860280bf 0x9c20b8c17109f9 0x61c244c24701da 0xdec301864b0832))) (q (q (w 0x5a41dc442b8856 0x139c031807682d3 0x1de1de830b0626 0x13ca215c42b0b2d) (w 0x14942ff869900be 0xe24241822b0712 0x12c407081228963 0x12c619f842b0712)) (q (w 0x12c41b481690ad1 0x165c19f842b0712 0xcfe37282b882d3 0x169c173842b80ae) (w 0x156428984610c46 0xeec18582610aaa 0x12c60e185fe85cf 0x116416082c90a7d))))))) (q (q (q (q (q (q (w 0xe0c2d3848d05ae 0x6fc2308381070e 0x15442aa855905ce 0x8ac13084b10a86) (w 0x39c0b4821504ba 0x8b429f42d782d2 0x6fc187839d0952 0x150c2a885550ab2)) (q (w 0xe0c2588197832e 0xee41de8381070e 0x39c10a826104ba 0xb5e0b482d706d2) (w 0x9d421a821b0581 0xe42aa421b84c2 0xeec110838b0436 0xe24390871f0e16))) (q (q (w 0x5a410a82d701ce 0x9740dc82c48437 0x14fc16082c904be 0xef41ce8383061e) (w 0x5dc07383b10772 0xda427b841905da 0x1184325847505d2 0x9d62aa85510a86)) (q (w 0x4ec177802f0d19 0x4d40ba817709fe 0x10742a7853f04d2 0x11fc35b86510456) (w 0x13ac22584650906 0xee41dd836908ea 0x1ab407385510a02 0xd042aa82750ab2)))) (q (q (q (w 0xdac16082c482ef 0x118421c85c70336 0xc3423c84750822 0xee41dd822106d2) (w 0x70c12f82610142 0x66c160802684d3 0x74421c85c7061e 0x11e423a841108c2)) (q (w 0x10e2013c1c30142 0xbc4254819b8336 0x28410c85b104eb 0xe0c1c382030386) (w 0x9c1b483bd061e 0x80c13483870706 0x17fc0e1826104be 0x9e07381770922))) (q (q (w 0x88401b83850581 0x1c2c19c8176806f 0x9c1c487210e3e 0x9e0b4821b01ce) (w 0x5a62a082230a79 0x5de2cf82230ae1 0x63a10dc2a70d49 0x86c0d7826981e2)) (q (w 0xa1421e84a10472 0x157428284e3043a 0x10541dd83130616 0x15d20d7c20f0c46) (w 0x6bc10dc5a30446 0x9a611c8268835f 0xa9e0b7834303dd 0x10f4092848f083a))))) (q (q (q (q (w 0x1574282805502d6 0xa9a02ac38107f2 0xcdc2cc841d024a 0x14340aa817500da) (w 0x131c02a8223043e 0x6bc10d838107f2 0x156013816902ee 0x88c28281d3052d)) (q (w 0x1c3c1cf81fa80db 0x1b40aac50d0aba 0x9a20b4c3b90702 0x1c4427e821d00c6) (w 0xc4c0b485a30a76 0xdcc1bd83bd0616 0x1560bb805506d2 0x6c1c98335052d))) (q (q (w 0x10f40f8823900c2 0x874111850509c6 0x5a63118415098e 0x5a40b5c20f0ab9) (w 0x9ca0b4c0e101ca 0x39427e823903ae 0x168c29d821d044a 0x7520b4c0e102d2)) (q (w 0x101c03641778306 0xdec1b981550446 0x90c17d80da80db 0x39427e806100ca) (w 0x14ec388821d03e2 0xdcc1bd806d0b46 0x154070802702d2 0x10743af827080ab)))) (q (q (q (w 0xe04270848f01e2 0x1961de83b90626 0xf840d9832f0871 0x11542a7842100ca) (w 0x10441b484f70882 0x156421e864b0c62 0x19628085550a82 0x107421c81b30911)) (q (w 0xe04036c247091e 0x3ac00d40db8772 0x55602b82b88037 0x54c02b827d0571) (w 0x44005828b002a 0xedc18583b105aa 0x1b407283690702 0xdcc32584150822))) (q (q (w 0x167a036c46108ea 0x104406d40d181a2 0x118423a83690c96 0x15403280d107f2) (w 0x110c31540db804e 0x75403b81cd00b6 0x1c3c1dc839f0702 0x105c06d850d0aba)) (q (w 0xdcc1b4864b082a 0x154068846108ea 0xfe40364077804e 0x9c02a806501a2) (w 0x1dd421b406d80ee 0xcf40e6824d088a 0x1b4286855d012e 0x105c20a807701c2)))))) (q (q (q (q (q (w 0x1b602a80270c96 0x186436f875909f9 0x104420b81d700be 0xc2202fc53b08f2) (w 0x104421c841d0692 0x8e404d846508e6 0x75c18b80dd0366 0x13f403180f10a76)) (q (w 0x111c0c583d480ef 0x105c0e7847300f2 0xa14078806300ee 0xc2c189838109fa) (w 0xdec1de83b90e22 0x127c02f836906e6 0x17e2d180650c32 0x17c29d80e502e1))) (q (q (w 0x9c02a806d0b46 0x105408e86f680ab 0x184078818f05e6 0x90c139405f8396) (w 0x17c27140618396 0xeec34c83690616 0x14140f882850772 0x88c11283890ae2)) (q (w 0x7c403084e280bf 0x384111850501ca 0x17e013805500be 0x139c030c2850855) (w 0xeec34c830b00cb 0xecc2ae406d8712 0x17c2cf806d0712 0x11d202fc02700aa)))) (q (q (q (w 0xa141dc83690422 0x142c12a406d8712 0x15402f806c80ef 0xe240914079804e) (w 0x4dc00840d181c2 0x17c068805481b7 0xfec3bb407980f2 0x11fc3878599083a)) (q (w 0x105421f84630d6e 0xda423c847509d6 0x25c04340d18772 0x3c623a84490aba) (w 0x15c03180230751 0x1c3c185831309ce 0xda41b9837b076e 0xe2406880e101e2))) (q (q (w 0x15402f80790b3e 0x83c2b84055804e 0x1e639c802700bf 0x1bac04d80eb0499) (w 0x181c092826103de 0x131c0be848d08aa 0x34623085550a66 0x3c60fd842d05ed)) (q (w 0xdcc1bd864f0ae2 0xe0411a858701a2 0x14cc10a805500f2 0x1e602a80e70c32) (w 0x88409d838b0289 0x6ec0e0825d0776 0x183410a838904c2 0x15403c80e70aaa))))) (q (q (q (q (w 0xeec185806080f3 0x1084389862281a3 0x10741de854f06d2 0x1234247819708aa) (w 0x3441c083870706 0x984289825d0456 0x154013855908c2 0x144a08ec079042a)) (q (w 0x8541c4826101a2 0x15401386fb023a 0x1540738079042a 0x734221808680f3) (w 0xe0429985710cba 0x11d407383690772 0xe208ec61908c2 0x884390860d0b7e))) (q (q (w 0x4742aa83890716 0x39c02a802700f2 0x68c1ed403980aa 0xef4185801b03aa) (w 0x138407383b100c6 0x105c20a836909ee 0x1184325847504da 0xee200dc2590ab2)) (q (w 0x10441b484390172 0x2e6230864b08ea 0xe1c1c1830f04e9 0xc1b483b9077a) (w 0x28410c85750cb6 0x70c11580b90406 0x70c12f86fb05fe 0x154013801b01ce)))) (q (q (q (w 0x13da00dc03900f2 0x126423a83c90ef2 0xfe424f842108c2 0x1e4013801b07e2) (w 0x39c036401b8072 0x9c02a80790036 0x159a013c5eb0037 0x6c0138039841e)) (q (w 0x63c1cc839280ab 0x96410a816d02ee 0x3c42a585f30386 0x38c27880630762) (w 0x38402a837b04de 0x9c18281c3047a 0x17cc2a585210bee 0x88c2b340558036))) (q (q (w 0x6c2b3406d8036 0x38404b81a680f3 0x1e41ba82610b02 0x15403685950386) (w 0x6c2f9854b042a 0x1b611584ae80ab 0x1e62b381510b29 0x384071870509e1)) (q (w 0x111404b81e48173 0x2e412f822b0882 0x1e40e181d10616 0x59c0c3818d0326) (w 0x17cc267854b0832 0x9bc32582e90822 0x159c02a846108ea 0x1b412d40798036)))))))) (q (q (q (q (q (q (q (w 0x12cc00c810c80db 0x4940a384a50286 0xec434340b98846 0x85c05c85ed08aa) (w 0x95c2c0806d0432 0x14842f78439083a 0x1e418284170386 0x10442f984cf0a96)) (q (w 0x118423a826f0c96 0x1b600d80550bee 0x14a409b875d0bd9 0x24404c84d70956) (w 0x105c20a843f08c6 0x11d427580030822 0x362001c52108f2 0x6c2ca85670a42))) (q (q (w 0xa1414d815480f3 0xc2c12f80e309e2 0x70c0e8875d0bda 0xac2048c4110466) (w 0x372048c091012e 0x13c4039806b0146 0x38c02183810596 0x524328813701c2)) (q (w 0x148425385ed04be 0x5cc00f40438466 0x16c02185810492 0x42c08b811b02ea) (w 0x111c225846501aa 0x9bc0488473087e 0x14842b3800306f6 0x70c0368055099e)))) (q (q (q (w 0x6c2a585f300f2 0x8c0644003804e 0x9740df82c88037 0x1d54060401f84c2) (w 0x10e0238544804f 0x138c2828027011e 0x88c018402789ba 0x13cc07b80270063)) (q (w 0xee41b485ff0626 0x15d2013c5970776 0xc42b440558062 0x9e01380e10b2e) (w 0xe2424b80ed00a9 0x165c24b86028063 0xed400180270712 0xc3c1b683b6804f))) (q (q (w 0x16e38f861280ab 0x15c2035c0a10c19 0xb242c1406d81ae 0xdac08f80738582) (w 0x1e62d885fb06d2 0xee41c1864300e5 0x39c2d885fb00f2 0x85410c8657061a)) (q (w 0x39c37d825f0ad2 0xc12c849d08c2 0x9c2ff81c3076a 0x502039c4910a9a) (w 0x1cc18781d105ba 0x153401384910bfe 0x1a6406884e0804f 0xd0424b86ad004e))))) (q (q (q (q (w 0xed400185410aaa 0x83c26e81bc80e7 0xf3c2348079850a 0x13419f40918792) (w 0xa1426e808b0a2a 0xeec18583b906d2 0x18603084fc8133 0xd141a3802f04c9)) (q (w 0x16c03086b7005f 0xc4c1868065092e 0xeec1b5830b0132 0x58c17840618772) (w 0x5aa032c1b7084a 0x1841de83690062 0x144404a80c88063 0x3b40458057008e))) (q (q (w 0x50a04cc49709fa 0x10d404e8147027a 0x15dc0b78045024a 0x3ac15c826b0522) (w 0x139c230828500ae 0xc2c1898099093a 0xe041da83d90062 0xe0c26283890e46)) (q (w 0xc617f8061070e 0xafa032c06502f5 0x1664142805707f6 0xc2c189809909ce) (w 0x130426a803100ca 0xe241c383830e46 0x184a018c2ff00c2 0xe24018859b092e)))) (q (q (q (w 0x9c1da800300c2 0x484391403180e6 0xc01882210712 0xa140484031876a) (w 0xfdc030c3f10932 0xed400180730062 0x11c13f4031804e 0x22c29984dd0ec6)) (q (w 0xc2c031801a80cb 0xda41bd83b70c9e 0x39427c805700ca 0x104391838901c2) (w 0x9c1da8003050a 0xc6c17a401b8062 0xc6c3884065863e 0x26c0624073863e))) (q (q (w 0xa4413e834b012a 0x10403982b9008e 0x13f4142808b00ae 0x19a039c4970a76) (w 0x1b241ae822b0196 0xedc186802f06b2 0x26c02d83b50682 0xfec2b5402f868e)) (q (w 0x13743b1820f0106 0xda4017405b850a 0x15403986b700b6 0x125c013801b01c2) (w 0xc407283b50006 0x6c1c480988037 0xc018802701ca 0x11c26d401b876a)))))) (q (q (q (q (q (w 0x22c1d48095005f 0x22c26e802e80ab 0x9422683d4805f 0x1d401184db010e) (w 0x1c3c18d8063001a 0xe04017837b08d2 0x394273805700aa 0x22c1da800301c2)) (q (w 0x9c00d82850082 0x1084030400d8062 0xe0c1b583b88037 0xbe178819a804b) (w 0x13400b83130a29 0xd1414882b900ae 0xeec1b4830b09ba 0x5e04582850772))) (q (q (w 0xbfc16081b500d9 0x1ad2018c60d0aaa 0x18c01182b9071a 0xc4427c805701d6) (w 0xef4327830b0062 0x9402f836906f6 0x5c1c382850082 0x1272011c027001a)) (q (w 0x49c0ce403184b2 0xb14164803b0372 0x7c02e8219042e 0x9ac2a7853f008a) (w 0x19425682bf07f6 0xb04260805701d6 0xee17f855109c2 0x97c10c802f0589)))) (q (q (q (w 0x1ac0e186fb0582 0x8c090826d0076 0xe041c3803108c2 0x941428041002e) (w 0x3401383b50006 0x6c00680e705fe 0x361da8003004e 0x15a200bc095081d)) (q (w 0x6e00683b5029a 0x14cc2b8865d021d 0x9e00d85968047 0xbe0878195003d) (w 0xc6299865d05c5 0xb0400f835f0589 0x133404b856d003f 0xc617f8031061a))) (q (q (w 0x137416f80a90189 0x14cc02c85710cba 0xb04105802e8077 0xc4c27184f5012e) (w 0xc4075803b061a 0xeec17f800d004a 0x9c1dc83690442 0x1643aa80c4804f)) (q (w 0x171402c86ae805f 0x25c04a865909c6 0x9c2ff8313005e 0x31a013c00d0776) (w 0x1642668095086e 0x34017c0e101ce 0xafa00dc0270036 0x9e02c828507fe))))) (q (q (q (q (w 0x341dd80318616 0x137402140458036 0x10e1b484e30116 0x5340218031076d) (w 0xed402280e5005e 0x31200dc01b001a 0x16426e8097086e 0x1c8c0e4402f8aba)) (q (w 0x53417585748063 0xc6018859e8087 0xef2022c44d0505 0xc407080eb049e) (w 0x157401782cf06d2 0xe2400683b50086 0x111433b402f8036 0x28c05483cd0a2a))) (q (q (w 0xdcc1bd80c50c9e 0x15c401d865d0046 0x3ac266402388c2 0xc62b684f5012e) (w 0xc401dc121003d 0x3402c802304da 0x6c1c1838705fe 0xbc073802f08c2)) (q (w 0x12f400b84cc8047 0x5e02c80ed0c5e 0x168c073803b0c31 0x340118613002e) (w 0xe0c1c3838905fe 0x94c14a40178036 0x25404786590a8a 0x114433b4023812e)))) (q (q (q (w 0x2ac143855b0da6 0x16401180c5074a 0x312011c017001a 0x162c02c80ab0cb6) (w 0x6c1c480170046 0xffc3424017801a 0xa1426882ba8037 0x8e08a80590116)) (q (w 0xbe00b83d907e5 0xc628381030045 0x15ac28280230ad1 0x5c1f8800d005e) (w 0xa8c051827c8047 0xe3c0af81a3060e 0x16408780c5025a 0x3425a8525012e))) (q (q (w 0xf2a00bc01707e2 0x5c089801b0212 0x1922006c023001a 0xbe41558011008a) (w 0x16401380410576 0x2c13f4017850a 0x7e422182368047 0x14f2013c495048a)) (q (w 0x17aa017c54d041e 0x3401c403b801a 0x3403b85668073 0xec142803908da) (w 0x55c2cb40398006 0x10c24d85968087 0x11613182cc8087 0xa04166829d07bd))))))) (q (q (q (q (q (q (w 0xb7c3a7832704c6 0x13742b480970c66 0x100401c83770a4a 0x14240c4847680ab) (w 0xae414e8011082a 0x83c2a2804d04c6 0x1124142804109ba 0xddc3b18329089a)) (q (w 0xe601c80550083 0x165415283a30a1d 0x10c01c8059001a 0x13607780fe8087) (w 0x107c02ac2330901 0x96401385ff0c06 0x100a013c0430076 0x66436380c7011e))) (q (q (w 0x9c2c180ef0156 0x5a013c03b0072 0x9c01c834107fe 0x9e24a807a802f) (w 0x17b401c804d0ad5 0x8200bc00d002e 0xec00b800d004e 0x110c1fe814e801b)) (q (w 0xdbc2cb4021889a 0x341bb86330892 0xa8c02240278076 0x1d1414d812e8073) (w 0x1124221803905be 0x13743198327089a 0x11dc0d581e48073 0x137c06d81fa8087)))) (q (q (q (w 0x98407083c0808b 0x4bc1f781c30606 0x11408285330a02 0xabc15a8043042a) (w 0xc9c01382810072 0x110c2248451089a 0x25c319802b0e9e 0xec0068377002e)) (q (w 0x8410584de804f 0x3401380970de2 0xf52006c03b002e 0xa010c11b051e) (w 0xf3c020807908d2 0xfec01883c9050a 0x10c2001c00d002e 0x2cc1aa400d8602))) (q (q (w 0x9e07486b2802f 0x8f423a402b842a 0x164427685d7038e 0xc61b884630006) (w 0xb4201cc6830bc9 0x9dc20581030236 0xd841a782ad0566 0x164c01c84ee8077)) (q (w 0xc4169803b0073 0x8541df80f301c2 0x33c11480d3019a 0x11c40c883c301ea) (w 0xee231837108ea 0x85401d83670071 0x3d4018846308ea 0xdc41e180f301c2))))) (q (q (q (q (w 0xd3422683ee8063 0x115c1ad403988b6 0xb6426984128077 0x10e00185cc8083) (w 0x116082810907d5 0x1362b280030ac5 0x15e201dc39b0075 0x13642828103020e)) (q (w 0x2600780090026 0xd5a007c12507b9 0x9fc13e851d075e 0x15e00484570682) (w 0xd4c22d86b70a31 0x2b4004827f04fa 0x9f4056834f0702 0x6a4219405b8012))) (q (q (w 0x144202ec3eb07ca 0x136202bc05b00ae 0x2413f827b0da6 0x1254018405b8a8a) (w 0x17e0e183c48063 0x2a030c2fb0645 0xdfa031c23b0532 0xeb414b406585c2)) (q (w 0xa640268007074e 0x1fa033c2c3009a 0x19c2b1804d0876 0x11440f98356809b) (w 0xfec0d483ea80cf 0x10cc22d829f0792 0x1342b4406d885e 0x1ce029875a809b)))) (q (q (q (w 0x15ca03ac0950de9 0x6b4343404d809a 0x1de230848d0496 0x136203cc1ad0865) (w 0x3f203dc0af014a 0x1a6a03fc45d0546 0xf2408b83d10322 0x6b4100408387f6)) (q (w 0x24622e813501f6 0x1b8a04cc2050991 0x2160408099010a 0x834264807d0dc5) (w 0x117404284530412 0x5d2042c1d90792 0x21400981350106 0x114c24380788107))) (q (q (w 0x76403e80810402 0x20c1f3857b0602 0x79203cc45d0792 0x1f608b83d10322) (w 0x1f40ba80b50121 0xf24009808500f2 0x4e4165401383b2 0x8bc20683eb00ba)) (q (w 0x4c0ec83c908ba 0x2061e4807e80f3 0x4e4041c22f04f9 0x11741f383e5020a) (w 0x84a042c0130792 0x10a40f6808903f6 0x56c03c83e908c2 0x1e604281d90792)))))) (q (q (w 0x7ac1e8807f0d39 0x114c19882c70836 0x7641e4845d08ce 0x9ea03cc0790026) (w 0x1f41e9802900fe 0x4c0ec83c9022e 0x9f4165805c80ff 0x4c1e4845d0102)) (w 0xf24117807f00f2 0x15ec01e808280bb 0xf2402e81350122 0x176004801303b2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,16980287575),(2,77078245444448234050519202),(3,14899929286),(4,163),(5,119860593524869),(6,131407076188334),(7,495453140528062505),(8,119860593524871),(9,8560329707621518319763),(10,119860593524883),(11,127008023134391),(13,1031448573777354916),(14,103366240837765),(15,2292174755704676234238833056997408),(16,8707894651364685815941),(17,65894242622850079749456006),(18,53332421566496),(19,436884902009708561),(21,851233660249382929),(23,120960574619688),(24,1148557008301703387),(25,9933226017),(26,436884902143926289),(27,21103786607843360369071319074023481376),(28,8781690632659889864870),(29,1148557009174143191),(32,4021867631414518071340),(33,139103254085719),(34,1108013067185733795),(35,1187975),(36,17114259622),(38,180),(42,69826370871351),(43,968354193227153521),(45,9798992004),(46,70126220964852522586398901),(47,4169428067156857503780),(48,1008928926104912016),(49,981902929958592674),(50,1135030266232520913),(51,74357129229051205103542439),(52,17181712591),(53,7181180969),(54,1144045712361316558),(55,69826370871355),(57,116009349562505),(58,117112082342021),(59,77380661434359819607441570),(61,116560514703492),(62,70126147164347284642439316),(63,70126220964835478075711650),(67,125908377288852),(69,15369674899),(72,70126220964835477874401430),(79,138548264116356),(83,118209648001171),(88,14429716615),(93,14430101639),(94,130857387729111),(111,1148524020133937302),(126,74357498236005667501957255),(128,117110136438931),(144,62128917159968),(159,1035927981732978822),(163,463901001410486280),(165,35737148137504),(178,1751958533056086060),(183,4058752127206894788649),(186,102266259734690),(191,4169459613796068098093),(192,1153060604975915181),(194,12148015237),(204,15100993684),(207,4169459613798484017169),(210,1107986125795016852),(216,122060220457095),(226,15503909011),(246,1148522920622260386),(250,105014636109975),(251,104465886920854),(253,1139514621721690274),(255,1107989974220185750),(259,125908847075476),(263,125908847075509),(275,12147925126),(279,1044961022799421573),(287,116010624778388),(298,117110606307506),(305,123709689569415),(307,16912670852),(310,76473781971626089083576337),(316,1148557008704381135),(317,887298196832829572),(318,896305396087570564),(329,56631359103055),(336,35738289045521),(341,1035945575865442438),(347,508960088569397265),(357,932334193106534532),(370,11342626964),(394,1031427681043259561),(405,140202431144134),(423,122060220711062),(424,508960090515578897),(433,125906363785349),(434,1008885487811174433),(444,1139534415615656142),(446,53330676531248),(453,69825498570784),(456,56628540153878),(459,1153060607929049248),(464,1310855),(491,12282232967),(502,213308208881668),(516,631424986976103888759909777558),(525,138554371571884),(565,117110136529029),(578,609136323133165828765366542398),(581,1076464776828543126),(593,117110136447109),(595,572013781887410217),(603,118211661512887),(605,120960709206164),(609,77075773310486788989911072),(628,572010483352526896),(635,9335047913926496157736),(641,571992889958408224),(650,80273342496880),(654,10134519894),(660,1008886589873487968),(687,1148524020133838998),(701,8560329705973257527462),(725,14228316292),(781,69826572509246),(787,17114521810),(788,87970997764241),(790,15100723336),(798,508967237945262128),(801,17114259637),(802,9076843046387410722982),(816,968383332164452484),(819,1148522370866495638),(822,127557107761288),(823,139654017376430),(826,116010759012502),(829,140754602959056),(831,10738647185),(846,108312969494662),(852,8560320698775009263749),(858,10067542161),(859,69826572509278),(865,99517749002373),(870,126458065313903),(871,9076843046387410083975),(873,117112082825397),(876,124806717800596),(883,1044962121102721159),(884,4685981960860727042096),(893,508942496047636512),(907,118211393142934),(908,9408965508355497582782),(915,118203875909655),(923,122609976639614),(927,127008492937366),(928,1044949476047986823),(931,127557309087877),(947,139102651064525),(956,1148545463832297679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2696278,get4 s2696278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2696278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1e61e986a904f5 0xf9409c827d0236 0x2400983c907ce 0x16a040c45d00ba) (w 0xf4a03cc0790236 0x114c08b807d0666 0x804337848703da 0x4e42bd803d0122)) (q (w 0x4c0ec83c900f2 0x20422e805d0012 0x117415480fc80bb 0xf4410f841a80f3) (w 0xa434e828d03ca 0x1452014c3c904f6 0xa41e9811b00ae 0x11409a807f02ea))) (q (q (w 0x4c0ec845d07d6 0xa7c1e4805d00f2 0xb2a009c3fb00ba 0xde2014c08f012a) (w 0xe54018404586ee 0x10620280408063 0xa8201bc0e7006d 0x2c02d40578382)) (q (w 0xf241fd86448017 0xc2e8405d88b6 0xc2a340798bc2 0xfd4374407d8aae) (w 0x24c07580c880ff 0x176423582548103 0x322041c261042a 0x704041408581de)))) (q (q (q (w 0x15cc2ab808109f6 0xce2b980930066 0x13c00e802b09f5 0x27a00ec5570066) (w 0x128c133402b80a6 0x1b0a019c5d905ca 0x1d6133807508a2 0x1d406140818192)) (q (w 0x17d404b80ef010a 0x25c04080c280eb 0xb94080802a8103 0x72015c097018a) (w 0x1d404b82670066 0xac04080ed0b42 0xa8c3a0401d8bb2 0xd5c1f184928057))) (q (q (w 0x1d611881648067 0x173a040c2230099 0x28c02d40838006 0xc2eb40858742) (w 0x29c058805a8113 0x22430b408f830a 0x10e02185dc8123 0x1b9a04ac0ad0e2d)) (q (w 0x98c01140998d9e 0x2a011c31d0632 0xdec005c0150022 0xc74005401186e6) (w 0x17e092805e802b 0x25203ac22d00e9 0x2dc1a740958532 0x1f404a8548813b))))) (q (q (q (q (w 0xbe2ab802f09ee 0x11203ec1dd0099 0x77c026406980d2 0x27e0f1804c812b) (w 0x132050c1ff0099 0x25c02640a383c2 0x2960f2804c812f 0x132053c1e70099)) (q (w 0x24c026408d811a 0x2a6088804c8127 0x132057c1d90099 0x44c02640b183b6) (w 0x2de08d804c816b 0x13205cc1a50099 0x1b4c02640c18c86 0x3260c0804c818f))) (q (q (w 0x132065c1fb0099 0x61402640cd8db2 0x346107804c819f 0x132069c2270099) (w 0xc5402640d586c6 0x366117804c81af 0x132010c0210099 0x7402640138026)) (q (w 0x36e11f804c803b 0x52026c08f0099 0xebc00340158632 0xe40fa8492800f) (w 0xd3c3bc842707fa 0x116c1a6844d0892 0x34c0614039853e 0x23e06783a1010a)))) (q (q (q (w 0x114404340dd81da 0x179a051c0970146 0x2062c980a30102 0x3ac2ee802709dd) (w 0x20404b80c301de 0x2dc28e80a3042a 0x9c06d8086804f 0x11bc20d4027812e)) (q (w 0x2d4066801a8103 0x6e04b80270a92 0x64c01640278b96 0x292016c11907aa) (w 0xb405b80210102 0xa74014827d040e 0xae422684510586 0xa14045800900e6))) (q (q (w 0xf404b80c48043 0xfec19280210556 0x1cc14282b9057e 0x192010c08b0012) (w 0x8c068801b0006 0x2419383250042 0x6e14280c70116 0x52010c02f0a8d)) (q (w 0x3e424d83c7072e 0x82011c49b00d2 0x9c2ef402981ae 0xbe0b08020805b) (w 0x27a01ec0b50041 0x312032c08d00fa 0x212029c09300a6 0x12c0104069819e)))))) (q (q (q (q (q (w 0x1ce0ae80208097 0x10203ec1c500b5 0x39c294404185b6 0x21607083d68103) (w 0x21604280d30331 0x2fc02780e706c9 0x2ac04280e10126 0x38c31484f0809f)) (q (w 0x21e04280e10156 0x21c04680470101 0x13c04280e309e2 0xc2be404781ce) (w 0x1114033404f8afe 0xe61d5803880cf 0x82019c4550065 0xff4010408187fe))) (q (q (w 0x16602c8020810b 0x82028c0510041 0x4a401040878152 0x23609580208117) (w 0x8204fc12d0041 0x4c401040a38266 0x860ac8020814b 0x1642054c0590575)) (q (w 0xca055c5970036 0x12dc2af80df0896 0x22c0d081f68067 0x8ac2278484816b) (w 0xd1c04d81f703fa 0x16a04dc45d014a 0x1b417e80990e8e 0x116c05e83fb0792)))) (q (q (q (w 0x29433a406d853e 0x1b200bc0b3002e 0x21c053406d838a 0xcb433040878126) (w 0xbc09f80728127 0xd0402185f48133 0x8e01185908087 0x67a022c04500ed)) (q (w 0x5433d4077838e 0x24a00ac4950062 0x2b4003862700a6 0x39c01240078012) (w 0x7c060857c804b 0x39c1498121004a 0x16942e985910b9a 0x17442eb80070b96))) (q (q (w 0x3bc034862c8063 0xc602c803100a7 0xfe039803f0131 0x1f2018c0dd0061) (w 0xa7c04280a90512 0x2a02ec05d0146 0x16419580390cda 0x2e018829f010a)) (q (w 0x11201cc0b10129 0xe6c22a849504f2 0xc40528048808b 0xc341c383ba8063) (w 0x39c0128121003e 0xc4012c57d003f 0x172c2eb85a50ba6 0x1642005c5cd0016))))) (q (q (q (q (w 0x174c00f403181ba 0x2e0058030803f 0x2c024c05900a5 0x94424580048017) (w 0x34033400582ce 0x140fb86670e32 0x2cc1208032800b 0x11c05984c2801b)) (q (w 0x175c0e1857d015e 0x3400240338016 0x2cc06f844b0482 0x1644004847b0e6e) (w 0x1022002c57d0066 0x115c12f822b0e7e 0x3ac056847b0e6e 0xfe4230826d09da))) (q (q (w 0x39c00585d70386 0x3601885cd0bb2 0x11420e800f0ba1 0xfe400485d90076) (w 0x3400580050bae 0x174c0608024800b 0x16442e685cb0b4a 0x542eb800501ba)) (q (w 0x3742bb40058bb2 0x3605980a08017 0x1da007c07507d9 0x561a8803508fa) (w 0x32a012c00902e9 0x2403140338012 0xd60bc817e8013 0x176201dc0790c11)))) (q (q (q (w 0x1c2f040238046 0x1c2c540458c16 0x1c2c940538afe 0x13c2c440638b46) (w 0x180c00385de809f 0x19e00285da800f 0xeb405d809d00b5 0xdcc00882870012)) (q (w 0x2619284bb0676 0x22008c72702dd 0x2cc05c40098ece 0x1d60e184e880d3) (w 0x1a622f809700d1 0x1de02d80510131 0x92030c07100c1 0x32404680330072))) (q (q (w 0x96025802f00e6 0x21c039809f0065 0x9402d807700a2 0x19b4030402580ca) (w 0x1cc01f81b1057a 0x1640268077005e 0xf4032805d0102 0xe61da8027005f)) (q (w 0x181c01fc1c306f9 0x140368233094e 0x3c12f404d8036 0x51c00c80e70296) (w 0x186402281c300be 0x14036806b009a 0x17a2007c0390036 0xe400785e500ea))))))) (q (q (q (q (w 0x19fa007c01b000a 0x139400cc0eb015a 0x9c2c383f9002a 0x3e01c800f00a6) (w 0x164a00ac0dd00c5 0xed4017402781ba 0x1adc0088390805f 0x140368599083e)) (q (w 0x3742cf83f90036 0x9c00a800b005e 0x204012400b801e 0x3e01e801b0bb2) (w 0x8cc2ec803f0111 0x3c2be85db0036 0x96400583b5093a 0xc2002c01b000a))) (q (q (w 0x175a002c0050036 0x6c2e6400b8036 0x1b3402a4005800a 0x4606e80aa801f) (w 0x34a00ac0490009 0x9619086b50056 0x16ac012805709d9 0x3c1e483fb01b2)) (q (w 0x5400280230466 0x1600d80670036 0x15f2007c0ef011d 0x16a002c01b000a) (w 0x1401e80d500ca 0x12c05a8020802b 0x6c06a801500f6 0xcc002808b007a)))) (q (q (q (w 0x6c2ec80050052 0x1fc01a8040802b 0x1bec281806f0c7a 0x141fa81c3008e) (w 0x19c005841f002a 0x14009801b0ba2 0x25c00440058022 0x17942eb8009803a)) (q (w 0x173400485dc8017 0xadc00c84ec8023 0x2c004857d0466 0x13bc075808e8013) (w 0x242bf8233056e 0x2605580110016 0x70c00b401180d2 0x11c30d825f0ba2))) (q (q (w 0x164422f800d0456 0xb4004800b0022 0x2e048800981ba 0x72006c09b0075) (w 0x1642001c0090006 0x7a40008003003e 0x32000c0090016 0xe2c01b83410d6e)) (q (w 0x16442e985a5008e 0xd04000804f0006 0x37400580090712 0x600780090086) (w 0x1400380830c01 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h60 h64 h76 h79 h92 h100 h108 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2696278 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1393,(R (R Z2695 u120 120) u124 124),(R (R Z4146 u50 50) u62 62)⟩,⟨(R u65 Z441 65),(R u100 Z1749 100),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u65 Z441 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1996 101),Z3982,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1103 85),Z2382,Z4056,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1537,Z2812,(R u65 Z65 65)⟩,⟨(R (R Z534 u12 12) u15 15),(R u100 Z1800 100),Z3317,(R (R Z534 u12 12) u15 15)⟩,⟨Z936,(R u100 Z2055 100),Z4000,Z936⟩,⟨(R u85 Z1157 85),(R u79 Z2417 79),(R Z4077 u62 62),(R u85 Z1157 85)⟩⟩,⟨⟨Z139,Z1586,(R u121 Z2936 121),Z139⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 (R Z1888 u5 5) 37),Z3661,(R (R u76 Z613 76) u108 108)⟩,⟨Z989,Z2170,Z4019,Z989⟩,⟨Z1199,(R Z2483 u108 108),(R Z4096 u120 120),Z1199⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z3132 121),(R u79 Z334 79)⟩,⟨Z777,(R u101 Z1933 101),Z3900,Z777⟩,⟨(R Z1041 u92 92),(R u101 Z2317 101),(R Z4037 u26 26),(R Z1041 u92 92)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z2619 u59 59) u179 179),Z4126,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1482 85),(R u101 (R u85 Z2736 85) 101),(R Z4152 u62 62)⟩,⟨(R u65 Z450 65),(R u100 Z1754 100),Z3258,(R u65 Z450 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2009,Z3986,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1107 85),Z2388,(R Z4063 u62 62),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1547 u78 78),Z2850,(R u65 Z70 65)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1811,Z3328,(R u79 (R u76 Z543 76) 79)⟩,⟨Z967,(R u121 Z2100 121),Z4004,Z967⟩,⟨(R u85 Z1168 85),(R u79 Z2424 79),Z4083,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u79 Z1591 79),(R u121 Z2940 121),(R u100 Z174 100)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u101 Z1892 101),Z3689,(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z4024,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1213,(R u121 Z2516 121),Z4102,Z1213⟩⟩,⟨⟨(R u79 Z344 79),Z1647,Z3198,(R u79 Z344 79)⟩,⟨Z797,(R u101 Z1939 101),Z3904,Z797⟩,⟨(R u85 Z1062 85),Z2329,(R (R Z4042 u26 26) u50 50),(R u85 Z1062 85)⟩,⟨Z1341,Z2643,Z4132,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1493 85),Z2753,(R Z4159 u62 62)⟩,⟨Z495,Z1765,Z3262,Z495⟩,⟨Z923,Z2026,Z3990,Z923⟩,⟨(R u85 Z1111 85),(R Z2408 u15 15),(R Z4068 u42 42),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1558,(R Z2855 u120 120),(R u65 Z116 65)⟩,⟨(R u76 Z547 76),(R u100 Z1848 100),Z3488,(R u76 Z547 76)⟩,⟨Z971,Z2112,(R Z4009 u120 120),Z971⟩,⟨Z1180,(R u79 Z2428 79),(R Z4087 u50 50),Z1180⟩⟩,⟨⟨(R u76 Z181 76),Z1597,(R u121 Z2944 121),(R u76 Z181 76)⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1898 101),Z3816,(R (R Z669 u69 69) u78 78)⟩,⟨Z1022,(R Z2219 u108 108),Z4028,Z1022⟩,⟨Z1225,(R Z2589 u122 122),(R Z4117 u42 42),Z1225⟩⟩,⟨⟨Z399,Z1656,(R Z3205 u122 122),Z399⟩,⟨(R u79 Z811 79),(R u37 Z1961 37),Z3909,(R u79 Z811 79)⟩,⟨(R u85 Z1069 85),Z2358,(R (R Z4046 u26 26) u120 120),(R u85 Z1069 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2647,Z4136,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u14 Z1514 14),(R Z2802 u120 120),(R Z4164 u120 120)⟩,⟨Z505,(R u100 Z1796 100),Z3300,Z505⟩,⟨Z928,(R u100 Z2042 100),(R Z3996 u42 42),Z928⟩,⟨(R u21 Z1142 21),Z2413,Z4072,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u79 Z1582 79),(R (R Z2881 u64 64) u184 184),(R u65 Z127 65)⟩,⟨(R u79 Z555 79),(R (R u100 Z1866 100) u108 108),Z3524,(R u79 Z555 79)⟩,⟨Z982,(R (R Z2166 u108 108) u122 122),Z4015,Z982⟩,⟨Z1191,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4091,Z1191⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1606,(R u121 Z3038 121),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u79 Z773 79),(R u37 Z1907 37),Z3866,(R u79 Z773 79)⟩,⟨(R Z1036 u92 92),Z2276,Z4033,(R Z1036 u92 92)⟩,⟨(R u121 Z1265 121),Z2594,(R (R Z4122 u42 42) u62 62),(R u121 Z1265 121)⟩⟩,⟨⟨Z403,(R u37 (R u1 Z1672 1) 37),(R Z3210 u122 122),Z403⟩,⟨(R u76 Z822 76),(R u101 Z1985 101),(R Z3914 u120 120),(R u76 Z822 76)⟩,⟨(R u21 Z1078 21),Z2369,Z4051,(R u21 Z1078 21)⟩,⟨(R Z1389 u92 92),(R u60 Z2665 60),(R Z4141 u50 50),(R Z1389 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u21 Z1449 21),Z2700,(R Z4147 u50 50)⟩,⟨(R u65 Z443 65),(R u100 Z1750 100),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z443 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1998 101),(R Z3983 u26 26),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1104 85),Z2383,(R Z4057 u50 50),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z66 65),Z1539,Z2813,(R u65 Z66 65)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u100 Z1801 100),Z3318,(R u79 (R u76 Z539 76) 79)⟩,⟨Z944,(R Z2061 u120 120),(R Z4001 u50 50),Z944⟩,⟨(R u85 Z1159 85),(R u79 Z2418 79),Z4078,(R u85 Z1159 85)⟩⟩,⟨⟨Z141,(R u79 Z1587 79),(R u121 Z2937 121),Z141⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u101 Z1889 101),Z3663,(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2188,Z4020,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1200,(R Z2484 u108 108),(R Z4099 u62 62),Z1200⟩⟩,⟨⟨(R u79 Z335 79),Z1634,(R u121 Z3137 121),(R u79 Z335 79)⟩,⟨(R u14 Z791 14),(R u101 Z1934 101),(R Z3901 u26 26),(R u14 Z791 14)⟩,⟨(R u21 Z1044 21),(R u101 Z2320 101),(R (R Z4039 u26 26) u42 42),(R u21 Z1044 21)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2639,Z4128,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1487 85),(R u101 (R u85 Z2742 85) 101),Z4153⟩,⟨Z455,Z1755,Z3259,Z455⟩,⟨Z883,Z2011,Z3987,Z883⟩,⟨(R u85 Z1108 85),Z2390,Z4064,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1553,Z2851,(R u65 Z71 65)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1817,Z3351,(R u79 (R u76 Z544 76) 79)⟩,⟨Z968,(R u121 Z2102 121),Z4005,Z968⟩,⟨(R u85 Z1169 85),Z2425,Z4084,(R u85 Z1169 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1592,(R u121 Z2941 121),(R u76 Z175 76)⟩,⟨Z618,(R u101 Z1894 101),Z3694,Z618⟩,⟨Z1016,(R (R (R Z2195 u44 44) u59 59) u171 171),Z4025,Z1016⟩,⟨Z1216,Z2583,(R Z4114 u42 42),Z1216⟩⟩,⟨⟨(R u79 Z346 79),(R Z1653 u92 92),Z3199,(R u79 Z346 79)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 Z1940 101),Z3905,(R u79 (R u76 Z808 76) 79)⟩,⟨(R u85 Z1064 85),(R u14 Z2333 14),(R Z4043 u26 26),(R u85 Z1064 85)⟩,⟨(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2644,(R Z4133 u50 50),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1496,(R (R Z2778 u50 50) u62 62),Z4160⟩,⟨(R u76 Z499 76),Z1782,Z3263,(R u76 Z499 76)⟩,⟨Z924,Z2031,Z3991,Z924⟩,⟨(R u85 Z1112 85),Z2409,Z4069,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1560,(R Z2856 u120 120),(R u65 Z117 65)⟩,⟨(R u76 Z548 76),(R u100 Z1850 100),Z3491,(R u76 Z548 76)⟩,⟨Z972,Z2152,(R Z4010 u120 120),Z972⟩,⟨Z1182,Z2429,(R Z4088 u50 50),Z1182⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u79 Z1598 79),(R (R u121 Z2945 121) u122 122),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u79 Z751 79),(R u101 Z1901 101),Z3817,(R u79 Z751 79)⟩,⟨Z1027,(R Z2220 u108 108),Z4029,Z1027⟩,⟨Z1229,(R Z2591 u122 122),(R Z4118 u42 42),Z1229⟩⟩,⟨⟨Z400,(R Z1657 u92 92),(R Z3206 u122 122),Z400⟩,⟨(R u79 Z812 79),(R u37 Z1969 37),(R Z3910 u50 50),(R u79 Z812 79)⟩,⟨(R u85 Z1073 85),Z2361,(R (R Z4048 u26 26) u62 62),(R u85 Z1073 85)⟩,⟨Z1381,(R u60 Z2652 60),(R Z4137 u120 120),Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1527,(R Z2803 u120 120),(R u65 Z62 65)⟩,⟨Z512,(R u100 Z1797 100),Z3306,Z512⟩,⟨Z929,(R u100 Z2044 100),Z3997,Z929⟩,⟨(R u21 Z1144 21),Z2414,Z4073,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1583,(R (R Z2884 u64 64) u184 184),(R u65 Z128 65)⟩,⟨(R u79 Z556 79),(R (R u100 Z1868 100) u108 108),Z3525,(R u79 Z556 79)⟩,⟨Z983,(R (R Z2167 u108 108) u122 122),Z4016,Z983⟩,⟨Z1193,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4092,Z1193⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z3039 121),(R (R Z298 u69 69) u78 78)⟩,⟨(R u79 Z774 79),(R u37 Z1908 37),Z3868,(R u79 Z774 79)⟩,⟨(R Z1037 u92 92),(R u37 Z2278 37),(R Z4034 u26 26),(R Z1037 u92 92)⟩,⟨(R u121 Z1268 121),(R (R (R Z2615 u49 49) u59 59) u179 179),(R Z4123 u42 42),(R u121 Z1268 121)⟩⟩,⟨⟨Z404,(R u101 (R u65 Z1692 65) 101),Z3211,Z404⟩,⟨Z823,(R u101 Z1986 101),(R Z3916 u62 62),Z823⟩,⟨(R u21 Z1080 21),Z2372,Z4052,(R u21 Z1080 21)⟩,⟨(R Z1390 u92 92),(R u100 Z2676 100),(R Z4142 u50 50),(R Z1390 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1475 85),(R u37 (R u21 Z2710 21) 37),Z4149⟩,⟨(R u65 Z447 65),(R u100 Z1752 100),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z447 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1999 101),(R Z3984 u26 26),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1105 85),Z2385,Z4060,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1541,Z2832,(R u65 Z67 65)⟩,⟨(R u76 Z541 76),Z1808,Z3321,(R u76 Z541 76)⟩,⟨Z945,(R u121 Z2093 121),(R Z4002 u50 50),Z945⟩,⟨(R u85 Z1166 85),Z2420,(R Z4081 u42 42),(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1588,(R u121 Z2938 121),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u101 Z1890 101),Z3665,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z4021,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1201,(R Z2486 u108 108),(R Z4100 u62 62),Z1201⟩⟩,⟨⟨Z336,Z1640,(R u121 Z3138 121),Z336⟩,⟨(R u14 Z792 14),(R u101 Z1936 101),Z3902,(R u14 Z792 14)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2322 101),(R Z4040 u26 26),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1339 u122 122),Z2641,(R Z4129 u120 120),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1488 85),(R u101 (R u85 Z2745 85) 101),(R Z4154 u120 120)⟩,⟨(R u76 Z488 76),Z1757,Z3260,(R u76 Z488 76)⟩,⟨(R (R Z908 u26 26) u50 50),Z2019,Z3988,(R (R Z908 u26 26) u50 50)⟩,⟨(R u85 Z1109 85),Z2394,Z4065,(R u85 Z1109 85)⟩⟩,⟨⟨Z87,Z1554,Z2852,Z87⟩,⟨(R u79 (R u76 Z545 76) 79),(R u100 Z1845 100),Z3384,(R u79 (R u76 Z545 76) 79)⟩,⟨Z969,(R u121 Z2106 121),Z4006,Z969⟩,⟨(R u85 Z1170 85),(R u79 Z2426 79),Z4085,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u79 Z1595 79),(R u121 Z2942 121),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u79 Z657 79),(R u101 Z1895 101),Z3752,(R u79 Z657 79)⟩,⟨Z1018,(R Z2217 u108 108),(R Z4026 u50 50),Z1018⟩,⟨Z1219,Z2586,(R Z4115 u42 42),Z1219⟩⟩,⟨⟨(R Z349 u69 69),(R Z1654 u92 92),Z3200,(R Z349 u69 69)⟩,⟨(R u79 (R u76 Z809 76) 79),Z1958,(R Z3907 u42 42),(R u79 (R u76 Z809 76) 79)⟩,⟨(R u85 Z1066 85),(R u14 Z2344 14),(R Z4044 u26 26),(R u85 Z1066 85)⟩,⟨(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2645,Z4134,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,Z2796,Z4161⟩,⟨(R u76 Z500 76),Z1785,Z3293,(R u76 Z500 76)⟩,⟨Z925,(R Z2033 u36 36),Z3992,Z925⟩,⟨Z1129,Z2411,Z4070,Z1129⟩⟩,⟨⟨(R u65 Z118 65),Z1562,Z2869,(R u65 Z118 65)⟩,⟨(R u79 Z550 79),(R u100 Z1856 100),Z3517,(R u79 Z550 79)⟩,⟨Z980,Z2161,(R Z4013 u62 62),Z980⟩,⟨Z1187,Z2435,Z4089,Z1187⟩⟩,⟨⟨(R u76 Z184 76),(R u79 Z1599 79),(R u121 Z3036 121),(R u76 Z184 76)⟩,⟨(R u79 Z771 79),(R u101 (R Z1904 u69 69) 101),Z3820,(R u79 Z771 79)⟩,⟨Z1028,(R Z2221 u108 108),(R Z4030 u120 120),Z1028⟩,⟨(R Z1230 u120 120),(R Z2592 u122 122),(R Z4119 u42 42),(R Z1230 u120 120)⟩⟩,⟨⟨Z401,(R Z1658 u92 92),(R Z3207 u122 122),Z401⟩,⟨(R u79 Z813 79),(R u37 Z1970 37),Z3912,(R u79 Z813 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2366,(R Z4049 u26 26),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1384,Z2654,(R Z4139 u62 62),Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1530,Z2806,(R u65 Z63 65)⟩,⟨Z528,(R u100 Z1798 100),(R (R Z3315 u120 120) u124 124),Z528⟩,⟨Z930,(R u100 Z2048 100),Z3998,Z930⟩,⟨(R Z1154 u151 151),(R u79 Z2415 79),Z4074,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z129 65),Z1584,(R (R Z2885 u64 64) u184 184),(R u65 Z129 65)⟩,⟨(R u79 Z557 79),(R (R u100 Z1869 100) u108 108),Z3645,(R u79 Z557 79)⟩,⟨Z985,(R Z2168 u122 122),(R Z4017 u26 26),Z985⟩,⟨Z1196,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4094,Z1196⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z3040 121),(R (R Z322 u5 5) u15 15)⟩,⟨(R u79 Z775 79),(R u37 Z1913 37),Z3898,(R u79 Z775 79)⟩,⟨(R Z1039 u92 92),(R (R (R Z2299 u41 41) u61 61) u173 173),(R Z4035 u26 26),(R Z1039 u92 92)⟩,⟨(R u121 Z1271 121),(R (R (R Z2616 u49 49) u59 59) u179 179),Z4124,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 (R u65 Z1698 65) 101),Z3231,(R u65 Z434 65)⟩,⟨Z830,(R u101 Z1987 101),Z3917,Z830⟩,⟨(R u21 Z1081 21),(R Z2377 u78 78),(R Z4054 u42 42),(R u21 Z1081 21)⟩,⟨(R Z1391 u92 92),(R u100 Z2683 100),(R Z4143 u50 50),(R Z1391 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1481 85),(R u37 (R u21 Z2716 21) 37),(R Z4150 u120 120)⟩,⟨(R u65 Z449 65),(R u100 Z1753 100),Z3252,(R u65 Z449 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z2000 101),Z3985,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1106 85),Z2387,(R Z4061 u120 120),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1544,Z2849,(R u65 Z69 65)⟩,⟨(R u76 Z542 76),Z1810,Z3322,(R u76 Z542 76)⟩,⟨Z954,(R u121 Z2096 121),Z4003,Z954⟩,⟨(R u85 Z1167 85),(R u79 Z2421 79),(R Z4082 u42 42),(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 Z172 76),(R u79 Z1589 79),(R u121 Z2939 121),(R u76 Z172 76)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u101 Z1891 101),Z3668,(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R Z4023 u42 42),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1202,(R Z2487 u108 108),Z4101,Z1202⟩⟩,⟨⟨(R u79 Z343 79),Z1646,(R u121 Z3144 121),(R u79 Z343 79)⟩,⟨(R u14 Z793 14),(R u101 Z1937 101),Z3903,(R u14 Z793 14)⟩,⟨(R u85 Z1060 85),Z2325,(R Z4041 u26 26),(R u85 Z1060 85)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2642,(R Z4131 u62 62),(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1490 85),(R u101 (R u85 Z2746 85) 101),(R Z4155 u120 120)⟩,⟨(R u76 Z489 76),Z1758,Z3261,(R u76 Z489 76)⟩,⟨Z920,Z2025,Z3989,Z920⟩,⟨(R u85 Z1110 85),Z2399,Z4066,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1557,(R Z2853 u120 120),(R u1 Z103 1)⟩,⟨(R u76 Z546 76),(R u100 Z1847 100),Z3425,(R u76 Z546 76)⟩,⟨Z970,(R u121 Z2109 121),Z4008,Z970⟩,⟨(R u85 Z1171 85),(R u79 Z2427 79),Z4086,(R u85 Z1171 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u79 Z1596 79),(R u121 Z2943 121),(R u76 Z178 76)⟩,⟨(R u79 Z660 79),(R u101 Z1896 101),Z3756,(R u79 Z660 79)⟩,⟨Z1019,(R Z2218 u108 108),Z4027,Z1019⟩,⟨Z1222,(R Z2588 u122 122),(R (R Z4116 u42 42) u50 50),Z1222⟩⟩,⟨⟨Z353,(R Z1655 u92 92),Z3204,Z353⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 Z1959 37),Z3908,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u85 Z1068 85),Z2356,(R Z4045 u26 26),(R u85 Z1068 85)⟩,⟨(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2646,Z4135,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u14 Z1503 14),Z2797,(R (R Z4163 u62 62) u120 120)⟩,⟨(R u76 Z501 76),(R Z1788 u36 36),Z3294,(R u76 Z501 76)⟩,⟨Z927,(R Z2034 u36 36),(R Z3995 u42 42),Z927⟩,⟨(R u21 Z1131 21),(R u79 Z2412 79),(R Z4071 u50 50),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1580,(R (R Z2880 u64 64) u184 184),(R u65 Z126 65)⟩,⟨(R u79 Z551 79),(R (R u100 Z1865 100) u108 108),Z3521,(R u79 Z551 79)⟩,⟨Z981,(R (R Z2164 u108 108) u122 122),(R Z4014 u62 62),Z981⟩,⟨Z1189,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4090,Z1189⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1601,(R u121 Z3037 121),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u79 Z772 79),Z1905,Z3854,(R u79 Z772 79)⟩,⟨Z1031,Z2222,(R Z4032 u62 62),Z1031⟩,⟨(R Z1232 u120 120),(R Z2593 u122 122),(R (R Z4120 u42 42) u120 120),(R Z1232 u120 120)⟩⟩,⟨⟨Z402,Z1659,(R Z3209 u122 122),Z402⟩,⟨(R u76 Z820 76),(R u37 Z1972 37),Z3913,(R u76 Z820 76)⟩,⟨Z1076,Z2367,Z4050,Z1076⟩,⟨(R Z1388 u92 92),(R u60 Z2656 60),Z4140,(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1533,Z2811,(R u65 Z64 65)⟩,⟨Z532,(R u100 Z1799 100),(R (R Z3316 u120 120) u124 124),Z532⟩,⟨Z932,(R u100 Z2050 100),Z3999,Z932⟩,⟨(R u85 Z1156 85),Z2416,(R Z4075 u120 120),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u79 Z1585 79),(R u121 Z2935 121),(R u65 Z130 65)⟩,⟨(R (R u76 Z612 76) u92 92),(R (R u100 Z1870 100) u108 108),Z3649,(R (R u76 Z612 76) u92 92)⟩,⟨Z988,(R (R Z2169 u108 108) u122 122),Z4018,Z988⟩,⟨Z1197,(R Z2482 u108 108),(R Z4095 u120 120),Z1197⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3041 121),(R u79 Z331 79)⟩,⟨(R u79 Z776 79),(R u101 Z1932 101),Z3899,(R u79 Z776 79)⟩,⟨(R Z1040 u92 92),(R u101 Z2311 101),(R Z4036 u26 26),(R Z1040 u92 92)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R (R Z2618 u49 49) u59 59) u179 179),(R Z4125 u50 50),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z437 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1995 101),Z3981,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1085 21),(R Z2379 u78 78),Z4055,(R u21 Z1085 21)⟩,⟨(R Z1392 u92 92),(R u100 Z2689 100),(R (R Z4144 u50 50) u120 120),(R Z1392 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
