import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2754818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044899) (lf 57349) (lf 57349)) (lf 12148170899) (lf 8255168603) (lf 8523817057)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (lf 8523341883) (lf 15101305049) (lf 3506487)) (node (lf 10551816850382935736334) (lf 12101532526851584983048) (lf 68726792429613) (lf 3342691)) (node (lf 483375) (lf 53331750412361) (lf 16712114357) (lf 10604445726))) (node (node (node (lf 4630585349) (lf 15772057652) (lf 4630585349) (lf 4630585349)) (lf 9002857884217955877012) (lf 68725987057693) (lf 3482023)) (node (node (lf 99516071190675) (lf 16108052592) (lf 99516071190675) (lf 99516071190675)) (lf 1515697) (lf 13208364209916567142438) (lf 3162439)) (node (lf 1286289) (lf 876635) (lf 132507192058063) (lf 3211631)) (node (lf 7315234853) (lf 8265082710607389065360) (lf 2056315) (lf 17046896766))) (node (node (node (lf 10134560903) (lf 16107044931) (lf 10134560903) (lf 10134560903)) (lf 8254890043) (lf 53332690001999) (lf 3490077)) (node (lf 118208171548823) (lf 6778560517) (lf 62129454243913) (lf 3342667)) (node (lf 1351717) (lf 7315497029) (lf 132507192107185) (lf 3187075)) (node (lf 7449485359) (lf 47834326425623) (lf 68727732019261) (lf 139648446742556))) (node (node (node (lf 110511187435657) (lf 138551887888456) (lf 110511187435657) (lf 110511187435657)) (lf 11658900734477227884572) (lf 140202833862815) (lf 3260715)) (node (lf 837756402579759250) (lf 118211393167559) (lf 136904835915977) (lf 3277149)) (node (lf 6912532487) (lf 7449747535) (lf 2056437) (lf 85771570872336)) (node (lf 3288719377) (lf 9076798001593970114710) (lf 69827243532351) (lf 12080930868)))) (node (node (node (node (lf 1106053) (lf 16912449571) (lf 1106053) (lf 1106053)) (lf 33538661720085) (lf 14967087323) (lf 8389533793)) (node (node (lf 10403094675) (lf 876644) (lf 10403094675) (lf 10403094675)) (lf 11732696719070832476190) (lf 1053968771877191842) (lf 3244349)) (node (lf 12819095703) (lf 119311039013063) (lf 139104396091565) (lf 3457381)) (node (lf 1925293) (lf 62127843385361) (lf 16712130775) (lf 1245251))) (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (lf 170428463464486) (lf 105181121531399715726917660) (lf 3178761)) (node (node (lf 810733705035423890) (lf 16913358972) (lf 810733705035423890) (lf 810733705035423890)) (lf 680003) (lf 9076870068535266394310) (lf 3342663)) (node (lf 1843353) (lf 1794253) (lf 132507191861423) (lf 3482023)) (node (lf 90673421238059478307602444) (lf 679955) (lf 8523833435) (lf 98966515908636))) (node (node (node (lf 13355835527) (lf 16912449603) (lf 13355835527) (lf 13355835527)) (lf 94905178124558541550665754) (lf 69825364451415) (lf 3178789)) (node (lf 10268893321) (lf 112163408068740) (lf 7047274569) (lf 3424597)) (node (lf 6778429477) (lf 100344827939109294114897932) (lf 1085498367919587504) (lf 3342715)) (node (lf 7449600047) (lf 1540278906820018198) (lf 14020088513050138345532) (lf 109961766567966))) (node (node (node (lf 17043571204103) (lf 126458199326806) (lf 17043571204103) (lf 17043571204103)) (lf 139100906021045) (lf 140202699579599) (lf 3457325)) (node (lf 33537051025429) (lf 127007083520135) (lf 1925227) (lf 3318163)) (node (lf 95668720124038) (lf 6375989263) (lf 2056439) (lf 13087408144)) (node (lf 7583703057) (lf 136903762043081) (lf 140204310388927) (lf 13423108168)))) (node (node (node (node (lf 1204359) (lf 12080144436) (lf 1204359) (lf 1204359)) (lf 11363464594523139899412) (lf 9224371956933029675162) (lf 3195139)) (node (node (lf 29139004465171) (lf 16912449636) (lf 29139004465171) (lf 29139004465171)) (lf 140200551866527) (lf 13134568226422340206660) (lf 3326271)) (node (lf 10671562897) (lf 8560262138234951729288) (lf 1135037413930401964) (lf 3408231)) (node (lf 1925307) (lf 132506252353743) (lf 2039929) (lf 15033630816))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 11074183301) (lf 11074183301)) (lf 1396149972701069334) (lf 139103322218653) (lf 3244303)) (node (node (lf 47830836371475) (lf 138554572243056) (lf 47830836371475) (lf 47830836371475)) (lf 1728707) (lf 9076870068535266164902) (lf 3457353)) (node (lf 303139) (lf 1925327) (lf 8855513644349823500462) (lf 3539315)) (node (lf 11611185293) (lf 6241804309) (lf 17114833147) (lf 123155772080156))) (node (node (node (lf 7305658333200028598407) (lf 117661166649416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33539064504349) (lf 69825364418591) (lf 3326245)) (node (lf 14563877013) (lf 56630687899719) (lf 66527500738633) (lf 3359063)) (node (lf 99517413499013) (lf 14832738501) (lf 1007715) (lf 3473789)) (node (lf 16040468655) (lf 122609976631495) (lf 1139548161054703804) (lf 126454441230366))) (node (node (node (lf 9961593105864873598982) (lf 136353804124246) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16980091061) (lf 8265145767599913156766) (lf 3391797)) (node (lf 10478164998020038606868) (lf 127008023044231) (lf 1007723) (lf 3440993)) (node (lf 3288653833) (lf 14966972615) (lf 2056419) (lf 9664495632)) (node (lf 16174686353) (lf 123709622395033) (lf 1148555360443547838) (lf 15033720928)))) (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (lf 6936804533563976614036) (lf 6241869853) (lf 3293443)) (node (node (lf 1946329093) (lf 131956831289446) (lf 1946329093) (lf 1946329093)) (lf 1564857) (lf 1892455) (lf 3227973)) (node (lf 1843359) (lf 745549) (lf 69826438291503) (lf 3539303)) (node (lf 4094042157) (lf 132506252353741) (lf 1121531563521802424) (lf 1925272))) (node (node (node (lf 4764803079) (lf 1597540) (lf 4764803079) (lf 4764803079)) (lf 16711622809) (lf 1135030266232520860) (lf 3227925)) (node (node (lf 5838725143) (lf 139654889193596) (lf 5838725143) (lf 5838725143)) (lf 55530505183301) (lf 66527500755045) (lf 3195211)) (node (lf 1351843) (lf 1679437) (lf 7584194609) (lf 3449251)) (node (lf 8707709976289488437388) (lf 186922480205844) (lf 17114816699) (lf 15771861020))) (node (node (node (lf 4899086345) (lf 13422649416) (lf 4899086345) (lf 4899086345)) (lf 68723570810925) (lf 123710025162959) (lf 3522857)) (node (lf 32437673631771) (lf 56630687883271) (lf 7584161865) (lf 3490135)) (node (lf 385063) (lf 8707854109071898083468) (lf 811059) (lf 3408255)) (node (lf 16040583343) (lf 8191327264458147414166) (lf 1139544861982818492) (lf 136350046027806))) (node (node (node (lf 10035389090457605750796) (lf 126458870415456) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 139100905906333) (lf 53332690051153) (lf 3522869)) (node (lf 12684861595) (lf 44535120453701) (lf 2056427) (lf 3162467)) (node (lf 1333122667527847944) (lf 14966972559) (lf 1859763) (lf 136349106503696)) (node (lf 3557187603) (lf 1794139) (lf 8523849849) (lf 15436374118))))) (node (node (node (node (node (lf 155653) (lf 16107462768) (lf 155653) (lf 155653)) (lf 1482805) (lf 6376087579) (lf 8523751521)) (node (node (lf 3422740499) (lf 138553498501216) (lf 3422740499) (lf 3422740499)) (lf 4228243487) (lf 1013431976714764496) (lf 3522871)) (node (lf 10551960982613777399830) (lf 12101532530700077023240) (lf 110016824881924623630434348) (lf 3375461)) (node (lf 10994736881380318609442) (lf 53331750395977) (lf 16980549813) (lf 1245219))) (node (node (node (lf 4630618117) (lf 131953475846196) (lf 4630618117) (lf 4630618117)) (lf 9002857885867424645268) (lf 8389369933) (lf 3514795)) (node (node (lf 99516339658901) (lf 16643981419) (lf 99516339658901) (lf 99516339658901)) (lf 104466222612656) (lf 131407277777095) (lf 3211591)) (node (lf 15100780689) (lf 12175328519692063703106) (lf 132507192058031) (lf 3285391)) (node (lf 4094009357) (lf 1728595) (lf 8523849851) (lf 86871887822876))) (node (node (node (lf 11208302727) (lf 16107724912) (lf 11208302727) (lf 11208302727)) (lf 4228341787) (lf 69825498701911) (lf 3522845)) (node (lf 118207768879239) (lf 97926681079912863791333380) (lf 7584161895) (lf 3490125)) (node (lf 3557138469) (lf 5167947789) (lf 132507192074449) (lf 3219847)) (node (lf 4228243495) (lf 52232641372183) (lf 68727731888189) (lf 10603487262))) (node (node (node (lf 24740957921293) (lf 139651399532616) (lf 24740957921293) (lf 24740957921293)) (lf 11658900734476825231388) (lf 140202699612375) (lf 3309867)) (node (lf 981871590655615122) (lf 127007486189767) (lf 136905372803273) (lf 3342685)) (node (lf 6912598055) (lf 6375989319) (lf 2007267) (lf 9663963152)) (node (lf 7583703087) (lf 123709622509769) (lf 69826438225983) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 16912769148) (lf 1204357) (lf 1204357)) (lf 1387141674136125476) (lf 14832853147) (lf 8121098337)) (node (node (lf 10403111059) (lf 1925220) (lf 10403111059) (lf 10403111059)) (lf 17114325179) (lf 59930162520133) (lf 3277117)) (node (lf 122608365592719) (lf 114912455614601) (lf 132507057627309) (lf 3506533)) (node (lf 1532079) (lf 62128917192721) (lf 17114783975) (lf 1597592))) (node (node (node (lf 10000343173) (lf 13422362691) (lf 10000343173) (lf 10000343173)) (lf 170428463464470) (lf 139103322218715) (lf 3178765)) (node (node (lf 810733705035423876) (lf 17046683755) (lf 810733705035423876) (lf 810733705035423876)) (lf 811075) (lf 9076870068535266394278) (lf 3375433)) (node (lf 1843345) (lf 1925325) (lf 140203773452495) (lf 3359091)) (node (lf 11879686309) (lf 5839151123) (lf 8523833403) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 16913031292) (lf 11208417415) (lf 11208417415)) (lf 12685107355) (lf 52232909938719) (lf 3195173)) (node (lf 12416393367) (lf 1630279) (lf 66528037642341) (lf 3473749)) (node (lf 6778298373) (lf 14027432133) (lf 1085498367919390896) (lf 3391869)) (node (lf 91277957943850287122137102) (lf 1540282755446259734) (lf 139105067180253) (lf 117658348077086))) (node (node (node (lf 25840603766799) (lf 14362173526) (lf 25840603766799) (lf 25840603766799)) (lf 139100906021021) (lf 122609976598687) (lf 3522863)) (node (lf 51129237069845) (lf 127008023109831) (lf 893035) (lf 3342687)) (node (lf 126455045701766) (lf 14027448519) (lf 2023651) (lf 109960827043856)) (node (lf 11216124826914795126800) (lf 119311441666201) (lf 140203773386943) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (lf 1387141674136010772) (lf 1810525) (lf 3227907)) (node (node (lf 1946329107) (lf 17046683748) (lf 1946329107) (lf 1946329107)) (lf 140200551768223) (lf 13134568226422340206628) (lf 3350935)) (node (lf 1302681) (lf 8560262142083443769480) (lf 1957999) (lf 3424615)) (node (lf 1053944579064430754) (lf 132505178595473) (lf 25233924200) (lf 1245284))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 12416622745) (lf 139103053652125) (lf 3522833)) (node (node (lf 5838659603) (lf 139654083887216) (lf 5838659603) (lf 5838659603)) (lf 1859779) (lf 9076870067985174806694) (lf 3490121)) (node (lf 319523) (lf 1794243) (lf 1974385) (lf 3252619)) (node (lf 15906218149) (lf 6241689621) (lf 16980599003) (lf 10469802012))) (node (node (node (lf 1122313) (lf 123158724870216) (lf 1122313) (lf 1122313)) (lf 68723570860085) (lf 105785658228184424664121374) (lf 3375401)) (node (lf 14563877001) (lf 47833655336967) (lf 8121032805) (lf 3408215)) (node (lf 94569074278532) (lf 15906480325) (lf 1007699) (lf 3539325)) (node (lf 12819226791) (lf 122609976631447) (lf 1139548161054572732) (lf 10604077086))) (node (node (node (lf 927828394321764486) (lf 138552827412566) (lf 927828394321764486) (lf 927828394321764486)) (lf 16980091053) (lf 9371954918371161129118) (lf 3424565)) (node (lf 10478164998020038606860) (lf 7896134315035445444742) (lf 1941739) (lf 3473761)) (node (lf 3288637449) (lf 16040714439) (lf 2056403) (lf 126453501706256)) (node (lf 1466419) (lf 136904298930329) (lf 1148555359906676926) (lf 819235)))) (node (node (node (node (lf 873787397950718084) (lf 12080414772) (lf 873787397950718084) (lf 873787397950718084)) (lf 9002857885867424759972) (lf 6510321741) (lf 3326211)) (node (node (lf 3557007381) (lf 136354877866086) (lf 3557007381) (lf 3557007381)) (lf 1564849) (lf 13208364209916567371846) (lf 3260741)) (node (lf 10537345169) (lf 876621) (lf 110621361578709332567638062) (lf 3178861)) (node (lf 7315267629) (lf 132505178579089) (lf 9187586568371679461560) (lf 16107372656))) (node (node (node (lf 2617434119) (lf 15435874371) (lf 2617434119) (lf 2617434119)) (lf 1531963) (lf 1135030266232406172) (lf 3277079)) (node (lf 5838659591) (lf 6778593349) (lf 57731273498697) (lf 3244363)) (node (lf 1368227) (lf 5436448837) (lf 111225344864161882050265136) (lf 3473785)) (node (lf 1433647) (lf 1531274456344330260) (lf 2072701) (lf 131951865233436))) (node (node (node (lf 9740205138888510980100) (lf 15772221512) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 68723570810909) (lf 140202833862871) (lf 3162411)) (node (lf 50029859676187) (lf 98530627489893313900199942) (lf 8121032777) (lf 3539287)) (node (lf 6912598055) (lf 1695823) (lf 679987) (lf 3441023)) (node (lf 16040452239) (lf 9076798002144061571222) (lf 2089087) (lf 138549069316126))) (node (node (node (lf 1204243) (lf 15033262176) (lf 1204243) (lf 1204243)) (lf 9298010295745849426076) (lf 1585320401457348688) (lf 3359031)) (node (lf 14832345237) (lf 40136939708425) (lf 1941613) (lf 3195235)) (node (lf 1333122667527831560) (lf 16040714383) (lf 1728691) (lf 138548129792016)) (node (lf 483379) (lf 6376104027) (lf 8523849841) (lf 1925155))))) (node (node (node (node (node (lf 155655) (lf 16643981347) (lf 155655) (lf 155655)) (lf 33538661834789) (lf 8255135771) (lf 8389599345)) (node (node (lf 82814444134824463330082835) (lf 139653010145376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8523341871) (lf 6913040483) (lf 3359035)) (node (lf 10551960982613777367054) (lf 12101532530700077006856) (lf 110016824868412175078228012) (lf 3391845)) (node (lf 1433773) (lf 62128917192777) (lf 17114800375) (lf 1335448))) (node (node (node (lf 2483200005) (lf 136351522422836) (lf 2483200005) (lf 2483200005)) (lf 3422871575) (lf 6241755165) (lf 3547567)) (node (node (lf 99516071190661) (lf 16644923512) (lf 99516071190661) (lf 99516071190661)) (lf 565315) (lf 128108608413863) (lf 3227975)) (node (lf 1843357) (lf 1695949) (lf 140203907735759) (lf 3342703)) (node (lf 7315365933) (lf 712787) (lf 8389615707) (lf 10469269532))) (node (node (node (lf 13355786375) (lf 16643981379) (lf 13355786375) (lf 13355786375)) (lf 8254906427) (lf 53332690001951) (lf 3440927)) (node (lf 711652314142883974) (lf 112713432342661) (lf 66527500755017) (lf 3375445)) (node (lf 6778363941) (lf 7315628109) (lf 132507192074417) (lf 3277179)) (node (lf 7449468967) (lf 1540282755446358086) (lf 8389501021) (lf 10940039198))) (node (node (node (lf 9887797121271134789636) (lf 123159664394326) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12685107381) (lf 122610245099679) (lf 3326251)) (node (lf 981886983952629915) (lf 127008023060679) (lf 131957033582792) (lf 3211615)) (node (lf 6912532487) (lf 7449731143) (lf 2007251) (lf 10939924496)) (node (lf 3288702993) (lf 136904298930391) (lf 14093884496544365527102) (lf 1597603)))) (node (node (node (node (lf 1335429) (lf 17046683683) (lf 1335429) (lf 1335429)) (lf 1387141674136125460) (lf 14967070931) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 16107044964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17114325167) (lf 55531981545509) (lf 3326269)) (node (lf 10671595673) (lf 8560262142083443769540) (lf 139104127393965) (lf 3539301)) (node (lf 1925295) (lf 123709085573321) (lf 17114783959) (lf 13423018056))) (node (node (node (lf 11074084997) (lf 13423370312) (lf 11074084997) (lf 11074084997)) (lf 170427658059798) (lf 139103053766813) (lf 3244301)) (node (node (lf 1237015) (lf 17047576702) (lf 1237015) (lf 1237015)) (lf 1614019) (lf 8781695141208057757862) (lf 3408201)) (node (lf 1008893188419813520) (lf 1695939) (lf 140203773452463) (lf 3391859)) (node (lf 15906250925) (lf 14698602707) (lf 8255135803) (lf 109961632350236))) (node (node (node (lf 13355901063) (lf 17046683715) (lf 13355901063) (lf 13355901063)) (lf 9224227824150620029082) (lf 69825364418639) (lf 3227941)) (node (lf 14563877015) (lf 47834058006599) (lf 62129454227529) (lf 3490133)) (node (lf 55528894275589) (lf 14832771277) (lf 1085498367650955440) (lf 3416479)) (node (lf 11879702695) (lf 122610110881991) (lf 139104664527069) (lf 123155906297886))) (node (node (node (lf 43432789811215) (lf 15772336214) (lf 43432789811215) (lf 43432789811215)) (lf 12685058221) (lf 140202699579551) (lf 3178801)) (node (lf 51131384569883) (lf 118211393151111) (lf 909419) (lf 3375457)) (node (lf 3288653861) (lf 14966989007) (lf 2023635) (lf 117657408552976)) (node (lf 16174686383) (lf 136903762043033) (lf 1148555360443678942) (lf 14362632278)))) (node (node (node (node (lf 1597575) (lf 109963242962996) (lf 1597575) (lf 1597575)) (lf 103915996995749) (lf 6510321755) (lf 3252619)) (node (node (lf 3556941843) (lf 15435915366) (lf 3556941843) (lf 3556941843)) (lf 1144019321196232862) (lf 13134550210374361710628) (lf 3547567)) (node (lf 15100797081) (lf 8560262142083443753096) (lf 69826572574823) (lf 3457383)) (node (lf 1417261) (lf 123709085556937) (lf 1121531563521933528) (lf 15436284006))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16711622837) (lf 1135030266232520908) (lf 3490067)) (node (node (lf 2080563207) (lf 138555109113976) (lf 2080563207) (lf 2080563207)) (lf 1613893) (lf 1908841) (lf 3539273)) (node (lf 417827) (lf 1925339) (lf 7584211053) (lf 3375481)) (node (lf 15906349229) (lf 186923151409220) (lf 16980598971) (lf 126454307012636))) (node (node (node (lf 1140924423) (lf 13422592072) (lf 1140924423) (lf 1140924423)) (lf 68723570860061) (lf 123710025195735) (lf 3408169)) (node (lf 7969822186296669536392) (lf 56629748359175) (lf 7047258185) (lf 3424599)) (node (lf 98967120789636) (lf 15906611405) (lf 1007667) (lf 3359103)) (node (lf 16040452263) (lf 122609976533143) (lf 1139548160517701820) (lf 15771877406))) (node (node (node (lf 927837191354318991) (lf 139652339056726) (lf 927837191354318991) (lf 927837191354318991)) (lf 16980091037) (lf 9371950412022486253726) (lf 3473717)) (node (lf 10478164998020038557708) (lf 8486430125394151096454) (lf 1958123) (lf 3490145)) (node (lf 1333122667527847972) (lf 13893165199) (lf 2056371) (lf 15771762704)) (node (lf 434227) (lf 136903761928345) (lf 1148553160883421374) (lf 1335396)))) (node (node (node (node (lf 1089541) (lf 126455917625396) (lf 1089541) (lf 1089541)) (lf 9002857885867424759956) (lf 8389402717) (lf 3350935)) (node (node (lf 3556941829) (lf 138553901154406) (lf 3556941829) (lf 3556941829)) (lf 1548473) (lf 13208364209916567371814) (lf 3293509)) (node (lf 1286297) (lf 745551) (lf 110621361574202983892762670) (lf 3244397)) (node (lf 4094009381) (lf 132506252353737) (lf 1121531562716496056) (lf 16644243576))) (node (node (node (lf 4764917767) (lf 15436636262) (lf 4764917767) (lf 4764917767)) (lf 4228358203) (lf 1826911) (lf 3162395)) (node (lf 10256777031044682629126) (lf 4899512325) (lf 7047274597) (lf 3260747)) (node (lf 1466531) (lf 6241787981) (lf 132507192107241) (lf 3506553)) (node (lf 3288719399) (lf 186923151294484) (lf 8389615725) (lf 136349911810076))) (node (node (node (lf 110511187370119) (lf 131954818023496) (lf 110511187370119) (lf 110511187370119)) (lf 68723570745373) (lf 123710025162911) (lf 3195179)) (node (lf 10404368998033204142098) (lf 98531217785703672605851654) (lf 136905372803303) (lf 3391835)) (node (lf 319495) (lf 5436465223) (lf 1666398938913718322) (lf 3539327)) (node (lf 8781505959783715618958) (lf 9076770979996205891734) (lf 8523833455) (lf 139648580960286))) (node (node (node (lf 1543675923) (lf 15772418144) (lf 1543675923) (lf 1543675923)) (lf 1564735) (lf 15101321437) (lf 3408183)) (node (lf 1302559) (lf 12101532530700077023300) (lf 68727060930661) (lf 3228003)) (node (lf 385069) (lf 8781650092566125265038) (lf 9224480056518695862450) (lf 139647641436176)) (node (lf 417811) (lf 8255152219) (lf 8523849825) (lf 1335403))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644333688) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140480991253) (lf 104576584825608357357961242) (lf 8389599329)) (node (node (lf 10134659219) (lf 15435874404) (lf 10134659219) (lf 10134659219)) (lf 8523341855) (lf 106993846205060452603936802) (lf 3178813)) (node (lf 10671579287) (lf 114912455614661) (lf 139104396091597) (lf 3424613)) (node (lf 1532077) (lf 53331750363153) (lf 16712130791) (lf 12080840756))) (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (lf 4228177943) (lf 8389369885) (lf 3383707)) (node (node (lf 702645114753925252) (lf 16912449643) (lf 702645114753925252) (lf 702645114753925252)) (lf 581699) (lf 131407143297191) (lf 3293511)) (node (lf 1253521) (lf 1679555) (lf 140203907735727) (lf 3457393)) (node (lf 7315234829) (lf 745555) (lf 8389615675) (lf 10940022812))) (node (node (node (lf 10134610055) (lf 16644595832) (lf 10134610055) (lf 10134610055)) (lf 8254873627) (lf 69825498701855) (lf 3522847)) (node (lf 10268893333) (lf 109964384813188) (lf 8121032807) (lf 3391829)) (node (lf 3557072901) (lf 6241755149) (lf 1085498367919587536) (lf 3309947)) (node (lf 4228243471) (lf 1540282755446358038) (lf 68726792364093) (lf 98966650126366))) (node (node (node (lf 918820095555379332) (lf 14362116182) (lf 918820095555379332) (lf 918820095555379332)) (lf 16980091067) (lf 140202699612319) (lf 3391789)) (node (lf 1286173) (lf 118210990497927) (lf 136355080093896) (lf 3277151)) (node (lf 127005338427527) (lf 7449862223) (lf 2007219) (lf 98965710602256)) (node (lf 7583703085) (lf 123709622509721) (lf 140204578824415) (lf 13422362659)))) (node (node (node (node (lf 1597573) (lf 17046986878) (lf 1597573) (lf 1597573)) (lf 1387137825643986964) (lf 14967070875) (lf 3187075)) (node (node (lf 1220629) (lf 16643981412) (lf 1220629) (lf 1220629)) (lf 17114325151) (lf 59930162274341) (lf 3277119)) (node (lf 1302685) (lf 7969930299079227113608) (lf 1080994218401956012) (lf 3359079)) (node (lf 1532067) (lf 132505178595529) (lf 16577781975) (lf 14362542166))) (node (node (node (lf 13221568645) (lf 14362001475) (lf 13221568645) (lf 13221568645)) (lf 170428463366166) (lf 139103322218701) (lf 3211535)) (node (node (lf 2080563219) (lf 136355548954736) (lf 2080563219) (lf 2080563219)) (lf 1630403) (lf 9076843046387410583718) (lf 3424585)) (node (lf 1335331) (lf 1794255) (lf 140203773255855) (lf 3506547)) (node (lf 12684992677) (lf 14430134419) (lf 114248139091603012690067514) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 17047249022) (lf 13356032135) (lf 13356032135)) (lf 1548349) (lf 52232641437727) (lf 3309861)) (node (lf 10268876937) (lf 56630151028807) (lf 7584161893) (lf 3539285)) (node (lf 88255274414894044026257412) (lf 15906513101) (lf 1085497268139327664) (lf 3441021)) (node (lf 12819243183) (lf 122610110881943) (lf 1139548161054703836) (lf 10604019742))) (node (node (node (lf 25840603750407) (lf 131955757547606) (lf 25840603750407) (lf 25840603750407)) (lf 12685058205) (lf 140202699514015) (lf 3375413)) (node (lf 33537050976269) (lf 127007486173319) (lf 876643) (lf 3408225)) (node (lf 2617548809) (lf 16040730831) (lf 2023603) (lf 123154966773776)) (node (lf 16174686381) (lf 136904298930377) (lf 1148555360443678910) (lf 15033172003)))) (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 134702859460773) (lf 8389369947) (lf 3260675)) (node (node (lf 29139004465157) (lf 15772467302) (lf 29139004465157) (lf 29139004465157)) (lf 1564861) (lf 13134568226422339960868) (lf 3178821)) (node (lf 1302673) (lf 647245) (lf 69826438291535) (lf 3506535)) (node (lf 3288703013) (lf 132505178579145) (lf 1121531563521933496) (lf 1245291))) (node (node (node (lf 1543577607) (lf 819267) (lf 1543577607) (lf 1543577607)) (lf 136901614280857) (lf 1008927827197264028) (lf 3178773)) (node (node (lf 47830836371463) (lf 139654620758136) (lf 47830836371463) (lf 47830836371463)) (lf 5167980613) (lf 62129454243941) (lf 3162443)) (node (lf 811043) (lf 1053962173398220994) (lf 62129856946225) (lf 3408249)) (node (lf 15906218125) (lf 186923151409172) (lf 17114816731) (lf 10469859356))) (node (node (node (lf 4899020807) (lf 126457259802696) (lf 4899020807) (lf 4899020807)) (lf 33538661785629) (lf 140202833862875) (lf 3457321)) (node (lf 17044376608787) (lf 56630687948871) (lf 8121098345) (lf 3473751)) (node (lf 1368103) (lf 14832738445) (lf 811091) (lf 3383707)) (node (lf 12819226767) (lf 9076798002144061571270) (lf 9335178535360133824700) (lf 131951999451166))) (node (node (node (lf 82209907429028706310520840) (lf 15033204832) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 139100905971885) (lf 1843297) (lf 3506485)) (node (lf 10537361557) (lf 1646665) (lf 1925347) (lf 3514795)) (node (lf 1333122666856742920) (lf 16040845519) (lf 1859795) (lf 131951059927056)) (node (lf 3959857203) (lf 1008925627905540248) (lf 9408965512754617893054) (lf 15435874339)))) (node (node (node (node (lf 1409359877) (lf 12080472116) (lf 1409359877) (lf 1409359877)) (lf 9002839869819446395028) (lf 6510321693) (lf 3416479)) (node (node (lf 10182836931262867980292) (lf 139653412798566) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1548465) (lf 13208337187768711561254) (lf 3342661)) (node (lf 15100780697) (lf 876623) (lf 140203907735783) (lf 3342701)) (node (lf 3020201997) (lf 132506252353681) (lf 1121530463204868280) (lf 16912679036))) (node (node (node (lf 4765048839) (lf 1925187) (lf 4765048839) (lf 4765048839)) (lf 4094124083) (lf 53332690034775) (lf 3277083)) (node (lf 118207768879251) (lf 6778626117) (lf 66528037642343) (lf 3293515)) (node (lf 1859747) (lf 6241755205) (lf 132507192107217) (lf 3539321)) (node (lf 4228259887) (lf 1761367) (lf 8389615677) (lf 138548935098396))) (node (node (node (lf 110511187370117) (lf 136352864600136) (lf 110511187370117) (lf 110511187370117)) (lf 11658900734477227950108) (lf 140202833862863) (lf 3244331)) (node (lf 10404369013426501148690) (lf 98531217821735768159698950) (lf 132506789404873) (lf 3178845)) (node (lf 843815) (lf 6376005711) (lf 2023669) (lf 10201726992)) (node (lf 1450033) (lf 9076798002144061472918) (lf 8523735103) (lf 12080021539))) (node (node (node (lf 3422724115) (lf 131956428636256) (lf 3422724115) (lf 3422724115)) (lf 4228341791) (lf 15101321433) (lf 3473719)) (node (lf 34636696870935) (lf 12101424440460528091144) (lf 68726792429645) (lf 3309923)) (node (lf 483373) (lf 1712209) (lf 16980582645) (lf 10470227996)) (node (lf 12550840499) (lf 6376087635) (lf 8523817073) (lf 1925283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf122d7c4f10b5d 0x11041e248bb85a2 0x159c11148bd85ae 0xe941e342198432) (w 0xa2c1468192917f 0x230e3a687049183 0x17562ec85610ba9 0x176613782330439)) (q (w 0x23162c6846907ad 0x8b2463c7570da1 0x1a04464c49f0ab2 0x1b6431086230e2a) (w 0x13240af83cb0dae 0x1d5c33d462185a2 0x1d2e3a6874a9197 0x60c14281590451))) (q (q (w 0x1c30986150cbe 0x15b42b985ec919b 0x3dc04480e0919f 0x3de2ad83c68113) (w 0x2e4468c1f50455 0x23561d283b691a7 0x1d5246bc58d07b5 0x15b41ef47558eae)) (q (w 0x116417083d987b2 0x16042c188b487bf 0x23662b485ce8adb 0x236e44181190fb5) (w 0x214a46ec4850935 0x217a46fc3f507e6 0x237e46f888107e2 0x1e34470c3ef0f21)))) (q (q (q (w 0x174a471c8df0f3a 0x1d5c36248e58b62 0x138c45948e78da2 0x16642cf858510c6) (w 0x167c2af859c91d3 0x4a408987cc8b3b 0x9c42c188e48b3f 0x23b63ab86ec91d7)) (q (w 0x1cae313872b0ab9 0x64a477c57f0b29 0x13842ca42938526 0x1ce433948f18b0e) (w 0x214c1f588648ce7 0xf9c1f8885091e7 0xb9c02848f391e6 0x1c5439486d691eb))) (q (q (w 0x23e6465866e91ef 0x1b1a47dc5570929 0x1bb423d48fd8e9a 0x11ec47686d091ff) (w 0x1bd637b86f491db 0x37e202824701bd 0x1662123c2e507b9 0x1ce436444058afe)) (q (w 0x24062d885d08d93 0x1e8a481c2e707b1 0x138c2ce4905823a 0x24262b7821c920f) (w 0x242e40a83f51049 0x83a486c67b0451 0x13ec2eb490f83ea 0x162443a45d78826))))) (q (q (q (q (w 0x15fc41349118b0a 0x15d42e849138b02 0x188c32049158ace 0x198c37486be8c83) (w 0x64a48bc1830646 0x166248cc4f50a4e 0x217c428891b8b12 0x160c2bf8824923b)) (q (w 0x217c2c08814923f 0x248e173801a9243 0x24962c182710ba5 0x19960c1861d0cc9) (w 0x1cda493c56507b9 0x1252494c6710e9a 0xd2c189492b8ab2 0x1d34338434b8622))) (q (q (w 0x201c423801a925b 0x24be28385d4908f 0x1bdc33b49318866 0x24d610789338d9a) (w 0xfd443849378772 0xfb4428493987d6 0x1b2a49dc93910be 0xee449ec7090e52)) (q (w 0x156c1dd493f892a 0x1bdc36649418422 0x25162c285969287 0x20624a3c41d0f3d) (w 0xabc49149498252 0x252e09488649247 0x1cda4a6c4fb0ba9 0x1d5c387494f91fa)))) (q (q (q (w 0x10424a9c70312a3 0x10bc24149558b66 0x198e331818292af 0x19f24acc5850b31) (w 0x7d4338822b0c3e 0x19cc3a7495b921e 0x1d3e39c874e8ce7 0x19524aec1f50415)) (q (w 0x832338c6710e9a 0x1ce4357495f8ab6 0x25862d885ec8d5f 0x184a4b1c0590ebd) (w 0x1c32f89658e66 0x9a413b819292cf 0x1c4b286ba92d3 0x1ccc35d49658646))) (q (q (w 0x25b622183c492d7 0x1ab24b7c2bb0f25 0x8a24b8c6c70e9a 0x9e40c9497383ea) (w 0x52424a426b84d6 0x186e30e861a84f3 0xed430ec5570921 0x187e30f86c70e0a)) (q (w 0x1a04382c6f70db1 0x25de0a4817492eb 0x25e620f809b076d 0xa1c4bdc10f0f01) (w 0x55c0fa822912fb 0x26062fe879e92ff 0x1b64311868112fd 0x189c36289790efe)))))) (q (q (q (q (q (w 0xb2c22183c50da2 0x15fc4c04623874a 0x160411a859692ff 0x161c31187871303) (w 0x8d43c34623894a 0x260e25285870b2e 0x15342a4834f0741 0x11dc08b86030f36)) (q (w 0x52426a8496930b 0x152427d87930576 0x2626301879a930f 0x19ec3138703130e) (w 0x26143c082870452 0x4ec0fa8169039a 0xbac253804f02ae 0x188c3c782e50f1a))) (q (q (w 0x188e3d08983094a 0x260e0a484d50929 0x188e3d0897f0c45 0x17bc4bfc1d302d1) (w 0xbca4c3c561130b 0x15341b883cd0612 0x5a40e981cd0bea 0xabc2ca86090f36)) (q (w 0x1294027813b0b0e 0x5a2184c623094e 0x2636027898b8276 0x4ec2c389870611) (w 0xc2631184a7009e 0x13c09d85b11309 0x261c184879e930f 0xc2625385870c46)))) (q (q (q (w 0x208a311c60910dd 0xe941e249878c12 0xf342b08594931f 0x64a1e6c5f50bde) (w 0x25d411649918b72 0x1ace37b86b29327 0x1a4cac2bb0769 0x2432309c6150c26)) (q (w 0xaec44946158c4e 0x25c417f462790c6 0x239c4b642ff877a 0xa8a486c3a5076e) (w 0xeda4cbc1d3039a 0x14424ccc20f0ab6 0x266e2a4854d069e 0x267640a82bb1035))) (q (q (w 0x19624cfc033058d 0x189434146598c4a 0x189631286788d07 0x19e616082bd10a9) (w 0xbf24b3c9670305 0x197c0c149a1870a 0x268e2ac82288cbf 0xc8a4d2c4d51119)) (q (w 0x9940c946bb8d76 0x1c9e3948726934f 0x26a615d84cd05f9 0x19524d5c8c30d59) (w 0x6bc10e49ad9186 0x1ac639486b0835f 0x1a4d7c5870b2d 0x2242306c60f0c1a))))) (q (q (q (q (w 0x107c1db460f8292 0x9bc3df49b18f7e 0x195e39486569367 0x26424dac9930791) (w 0x16c42f7499189f2 0x26e61d2896c936f 0x8b24ddc6031045 0x13540bb49bd83ea)) (q (w 0x1d0431e49bf8292 0xa4614885f68c7b 0x161c4e0c2390b2d 0x244c4e1c309094a) (w 0x271e20f87be938b 0x1f6a4e4c7570ca5 0x4743df49cb8172 0x1d5c3628979139b))) (q (q (w 0xe944dc89cf8da2 0x27444c288b893a3 0xb2c2c3813b10e6 0x271418484a7009e) (w 0x26164e1857f0ac2 0xfb44e1c2390b39 0x261618484a5130a 0xa424e2c3f505e5)) (q (w 0x25d41e442918b72 0x9b44d345b98462 0x269e30488b292eb 0x27142ca49d18bfa) (w 0x17bc2fa856106e2 0x27424e2c2af079a 0xfd4179836b0a9a 0x27144e182af07da)))) (q (q (q (w 0x26340e6804f03a6 0x161c25284a70612 0xfcc4e141cd930a 0x27124c2c8850613) (w 0x13c09d898512fe 0x165447082f292ff 0x17bc2fa856106e2 0x4ec0b481d3079a)) (q (w 0x12942c3804f055e 0x25fc3d081cd094e 0x161c25284a7039a 0xdc632c817485e7) (w 0xf3633d87570e05 0x129610785590925 0x129e14380b90b71 0x19ee2a6834f0a91))) (q (q (w 0x246a470c42711a9 0x6ac10d491b87ca 0x25fe0d685d10aea 0x245a4c6c427076d) (w 0x64a4e2c0d901b6 0x25c418249d18a5a 0x274e2c0891a92e3 0xf5a3a7c74f0e0d)) (q (w 0x49413d49d588b2 0xf8423f83dc93af 0x9c4454897493b3 0x277623085f093b7) (w 0x86a47bc8f70791 0x277e0c381ff02a6 0x245a4f0c74d0e21 0x127a4f1c5170a32))))))) (q (q (q (q (q (q (w 0x13842cd49e58aae 0x17942aa823093cf 0x1ce4394875b0cfe 0x127a389c7130e2a) (w 0x1b642ac86f70e2e 0x96c21389408db3 0x1b642dc475b8136 0x1c4c24e45b98792)) (q (w 0x1c1e39c87068db3 0x5142e4874f0925 0x138c45047138a02 0x24f4248474f90b6) (w 0x27a627d85d09283 0x1c524f5c6d70789 0x278436347158e52 0xe944ce83b88d8f))) (q (q (w 0x57c24f49e185ee 0x1c4e12e871293db 0x2712387c9c90e1d 0x1ac4b349c980d6) (w 0x41406c80d700d2 0x19d43ad406b8206 0x1ca4384475b8d96 0x27c626e859c93df)) (q (w 0x27ce2e985750439 0xed41dc8413011e 0x15d44f4849693eb 0x88e111821d0282) (w 0x8424fbc4810ba5 0x260c37b85590cee 0x1ca41da87090d9a 0xaec3ad84270136)))) (q (q (q (w 0x27941e446cd8292 0xac01682188e13 0x253e4a783b68057 0x27e626d84c710ad) (w 0x5a24fdc2bb111d 0x22a20b4c1d30096 0x26343de41d38ba2 0x12ba4fec08f0146)) (q (w 0x133c44749ff808a 0x235447388be9403 0x280e2b885ee91cf 0xc12502c58b0966) (w 0x163c2594a078712 0x282e0e885ee9413 0x12aa30dc61b000d 0x116c1ec4a0d8b16))) (q (q (w 0x284602c8304941f 0x284e26b84d31119 0x40a2dcc2d10b71 0x19141dc83b501d6) (w 0x1b543ab87390d8a 0xe9415d83c70da2 0x1916242849c81d7 0x127a0d7c1af043d)) (q (w 0x1b5616886d1890a 0x1e6a39cc1b30ba9 0x17ba50ac75f03d2 0x7a44584a179322) (w 0x137c1894a198ef6 0xe243af4a1b873a 0x9cc13381928713 0x287604d898c84cf))))) (q (q (q (q (w 0x62e0c2818b04f5 0x286a13dc6950c8d 0x149c4c8464785d2 0x1a6250dc5f50be2) (w 0x1a66161832312d6 0x25ae26d84d710b9 0x147c14882931435 0x15a42fa42918b16)) (q (w 0x2e43e842938be6 0x218415d88908be7 0x5a609d81688beb 0x14c20b5c13b02d5) (w 0xabc17a453189ea 0x1226159848885eb 0xb1a164c2ad0591 0xf8c1ef42c7855a))) (q (q (w 0x143e279850e87bf 0x54a288c4f30a21 0x4e40aa41538272 0x267e156899e82ab) (w 0x14122ecc0a30bb1 0x13ac281450589d6 0xb0e15282c28a07 0xb7a16dc2a705b5)) (q (w 0xa9c16e42df854e 0x146e276851a85bb 0x121a28ec4ed0a39 0x4c40a7448789de) (w 0x1b5625d86d4829f 0x277a4bfc27712fd 0x13b44f149df831e 0x27d62c189f493c7)))) (q (q (q (w 0x2332111c5830445 0x186400348cd8262 0x184630880068c33 0x212003c617000d) (w 0x196c0c140858c6a 0x18d632e81828c2f 0x6a20c1c6610305 0x19a40d4465b8cce)) (q (w 0x72e33581ca8353 0xc8a124c6850491 0x1ae4191465d8d6e 0x199e35e83228cc3) (w 0xc8a334c6bf0645 0x1b0c1a443238d82 0x101e36e84068693 0x121a335c6fd090d))) (q (q (w 0x1bec24346858e02 0x1ae637f84868d6f 0x1572243c6f9090d 0x1cc42ae46bd8e5a) (w 0x1576397855c8d7f 0x16ba360c7450b5d 0x1d1c2d746c38e92 0x9263ab82488b5f)) (q (w 0x101a32dc74d0cb5 0x1d3435e44078e9a 0x6a639481a88d7b 0xd22042c6f70109) (w 0x1a5432143498dee 0x18ce34a86328c87 0x1a820e5c6950395 0x1d0430b46958e82)))))) (q (q (q (q (q (w 0x19763a0865c8c2f 0x192a243c741090d 0x1d0c308464b8e86 0x18d63a186348c23) (w 0x1ada330c7430cc1 0x1ccc31c46a18e86 0x1936399864c8c73 0x19aa352c7330d49)) (q (w 0x1c8c34d466b8e66 0x1e39180068d37 0x199a0c1c7230305 0x1ba434e46678e46) (w 0x1a9e37486a68d3b 0x19a230cc6e90c31 0x1a4c34846698dd2 0x194634986508d23))) (q (q (w 0x6a346c6930d19 0xac400d432d865a 0xab6156801a8563 0x6a157c2af0035) (w 0xc9c00d42b38566 0xcce199801a864f 0x6a349c8390035 0x212c00d46b7905a)) (q (w 0x1ba6427801a8dbb 0x6a37bc8430035 0x20f400d46f99062 0x1bf63c5801a8df7) (w 0x6a37fc8350035 0x1da400d47019026 0x6600c83368037 0xcda391c7e5066d)))) (q (q (q (w 0x5419b400f801e 0xcde3ff8722802b 0xaca244c13f0911 0x4dc34242b3827e) (w 0x1ae609b86b88d0b 0x1a82243c137090d 0x4dc33546a1826e 0x1a4e3fa86928cd7)) (q (w 0x1b7235bc7e90d6d 0x203c37446dd9016 0x1bde40186f68dd3 0x1bea37cc7ed0df1) (w 0x1e1437e46fb8ff2 0x1bfe3f886fe8dfb 0x6a380c7e10e01 0x160c4bf401b8eca))) (q (q (w 0x1b3612d86cc8e47 0x125a252c1490949 0x24ac10547298292 0x174323472d8292) (w 0x136c26988548c8f 0x6bc01681528e5f 0x230c39641af843e 0x64423472d925a)) (q (w 0x1cc6452800f002a 0x174a399c6830455 0x245a0dac50f036a 0x1254275819b0682) (w 0xb4440e47418926 0x145440e4743902a 0x134444947459046 0x132c44c474790c6))))) (q (q (q (q (w 0x6d42e747498972 0x40c4e48104836b 0x86a3a6c10500da 0x277c0ff87578062) (w 0xea41d389648ecb 0x1e2e1c283048ed3 0x155c10c81410929 0x1f961de83b5011e)) (q (w 0x1f92409c1b30a1d 0x204a416c8fd1186 0x174c10d881386aa 0x20c62b4856f0ba2) (w 0x54a41ac5b10be1 0x86c10e80310366 0xc62ea85d30aea 0x1d960ff87650439))) (q (q (w 0x121428a815f0939 0x20604080dc9073 0x191241ec57307b9 0x10f42f6484382be) (w 0x4c40ba484b8a26 0x1054191484f8266 0x1f3c08b87709257 0x25fe17284b292cb)) (q (w 0x1cea4e4c1fd0455 0x23c1dc49df8cae 0x280626b8a00943f 0x28862c6846d1069) (w 0x2532511c58d1069 0xd542874a258826 0x28a62318730944f 0x16344db8a2306ee)))) (q (q (q (w 0x28b62da85d29457 0x28be236828f1445 0x28ac518c3550ba5 0x8b2515c5b11202) (w 0x145424d4a3382ba 0x4dc24987f2946b 0x13f42484a378262 0xa9415588371092)) (q (w 0xa240c1868e9473 0x11ac1ec468f847a 0xaa415283b488d7 0x28f628489009477) (w 0x13ac32e871b0a05 0x7ac30b866c947f 0x19b6013849683d7 0x140a520c2810451))) (q (q (w 0x7ec5204a438336 0x291627784929483 0x8ba523c559093d 0x8a2524c1bf037a) (w 0xafc30f4a4b837e 0xf424f4a4d89fe 0x7040de8644949f 0x294e138822094a3)) (q (w 0x164c24989ef0e75 0xafc3b44a55890a 0x295e51d83b7077a 0x293a4d9c2711365) (w 0x9f41144a4f8076 0x296e122828894b3 0x124252ec51f0a99 0x52c3364a5f890a)))))))) (q (q (q (q (q (q (q (w 0x160c13889008cdb 0xcfc1a2849694c3 0x8842ba85d294c7 0x1c7a532c58304e2) (w 0x299e2758a430cca 0x29a645388eb1155 0xc8a535c3450921 0xa4a536c4150836)) (q (w 0xb942544a6f8a3e 0x173a538c51f09be 0x140424b4a7389f6 0x29162758a4494eb) (w 0x54a2e3c5c7092d 0x18044494a778a12 0x29ee012817694f3 0x3c00c80150d25))) (q (q (w 0x9c440589da94fb 0x163428f84b093b7 0x2a06300886294ff 0x2a0e27584ef0921) (w 0x164c542c7150e75 0x160c13b8a3c950f 0x28f61aa890084ef 0xaba544c7650325)) (q (w 0x5437c4a8b8032 0x2a364368019001e 0x147c1f085770951 0x17da547c4df05ca) (w 0x2a3c25481690ae2 0xb942c7851f14fe 0x2a3e1d383b494ff 0x286a544c9691511)))) (q (q (q (w 0x230450b4a919182 0xc0250bc1ef03da 0x26b40bb4a938576 0x26b6242815f092a) (w 0xf5a53fc4df14fd 0xd9424f4a95919e 0x57c24284bd1086 0x137c28f867a952f)) (q (w 0x2a6e28f8a171533 0x12bc25481d50325 0x174c28485710b6a 0xb941894a9d8baa) (w 0xe5c3984a9f89be 0x14242e84aa1871e 0x312551c19312d2 0x12aa552c3d7009a))) (q (q (w 0x137428f85ed0ae2 0x17b42b884a8954f 0x1374553851f039a 0x2aa63418718954f) (w 0x269230ac6150ca5 0x104c30f49a589b2 0x16c448085d309f6 0x7bc0f681929557)) (q (w 0x13e42f688ac955b 0x4f409c821a955f 0x2abe27a8aae9563 0x87a559c2771181) (w 0x3ec0534ab58aea 0x2ae655682a2956f 0x2aee2ba88130ba1 0x2ac255ec6ef08f5))))) (q (q (q (q (w 0x2a2a55fc7a704de 0x1bda545c2e105ce 0x2b064508019002a 0x2b0e1a582c90621) (w 0x12bc25481d51315 0x122627b848883ab 0xbe189802f0619 0x14c23abc7570439)) (q (w 0x288c4b08ac583b2 0x28c65188900958f 0x27a2552caa511ad 0xebc15849e9849e) (w 0x2b2e164830e9593 0x1604566c2350b31 0x2b4629385ee959f 0x2ae2569c5850b29))) (q (q (w 0x29dc10d4ab98eca 0x15a42b785d10eae 0xae427f849095ab 0x13fe0b2822c8573) (w 0xd861b0835d0935 0xa9c15282fd1055 0x2b6623183d695af 0x2b6e28f84df0951)) (q (w 0x12aa538c58d14e1 0x16142ed84a905e6 0x2b761b982f485e7 0xfb42cc44a38946) (w 0xca421c4adf8b12 0x250c1dd44398876 0x162c28f8a168777 0x27fe02189fe8877)))) (q (q (q (w 0x99c15185411201 0xac22a0c9b70a4e 0x2e445f4ae180ba 0x2b5656a883095c7) (w 0xb4445d884b0935 0x183434b82c29097 0x27964f288ba95cb 0x2b9e25481cd0955)) (q (w 0x279a574cab30a81 0xaec49f49e787d2 0x2bb61ce854e95d7 0xef2577c9410771) (w 0x12dc2494af18576 0xffc1db4af3890a 0x4d411443ff87f6 0x232c39a4af58266))) (q (q (w 0x2be61f6878895ef 0x20ea57dc41d1475 0xe1442084dd13da 0xa9415384b505fa) (w 0x2bf638a86b10556 0x83257fc6cb15f5 0x149c1494b019266 0x231c39a85929607)) (q (w 0xb8e17184a8960b 0x2c1e2c5851f0bd9 0x38a584c4db0b25 0xf72585c11d0226) (w 0x134c41b4b0d8b1e 0x2c4613a85d4961f 0x20cc3d5841f1475 0x91a3d5c129023a)))))) (q (q (q (q (q (w 0xa9c4f642478b1e 0x23f43d54a3b8556 0x2c3c2c947ab8e6e 0x1cdc2c947ab8f56) (w 0x1eae3d58788961f 0x20ea399c7330db5 0xa9413c4b1389c2 0xdc43864b158556)) (q (w 0x2c66312870c962f 0x87258dc1290f11 0x138c5694b1d846e 0x1cac337820c963f) (w 0x2c8e11a821c9643 0x19f2592c23915bd 0x161c2ca4b278d7a 0x2cae2648a3a9653))) (q (q (w 0x160458e4b2d9076 0x2cbe2678a38963b 0x1652598c1f50d79 0x28ea599c58709ba) (w 0xf6a59aca3912a6 0x2102026c3d7009a 0x54a59ac4e3166a 0xa9c4d04b37830e)) (q (w 0x8e420249a1854a 0x2cee57c85949673 0xf641b683ad0029 0xfa4189834b07ba) (w 0x10e021804b0b12 0x2cf62c483e50b29 0xf7259dc5891675 0x2bf44f54b3f8096)))) (q (q (q (w 0xaa415384e11056 0x2d0611b878893d7 0x16542b189ff1585 0x161c00484e105d2) (w 0x26844d5898285d3 0x12d426e8841106e 0x28e24d5c2ab054a 0x210436584cd13de)) (q (w 0x212441b851f15f6 0x27fe2b1857f05e6 0x263c17e84790769 0x1c2c46386b31286) (w 0xa9c4c184d50e06 0x2b0e15582a50552 0x20cc4d589ff1381 0x161c1fa83f31056))) (q (q (w 0x1b5c38a8b2a9383 0x17b456285f093ff 0x2c8a57dc585158b 0x12d459a4b238b02) (w 0x15a42b9804c966b 0x2d160fa820c9687 0x28410083af0119 0x116c2414b47817e)) (q (w 0x2d2e26985929693 0x25520e7c1cf0a95 0x23f4587495588aa 0x2d3e58083b8969b) (w 0x2d461b6836f0525 0x12c25a9c05f061d 0x11d25aac58f05ca 0xa744724475822a))))) (q (q (q (q (w 0x1374596882a96af 0xeb40264b2d89c6 0x2c4e59a8b1296b3 0x28d259ac29d0ba5) (w 0x161c426883b0982 0x130615582a70b0a 0x12d458d89a11065 0x28ec41d4a358d62)) (q (w 0x1c5451a882b09c2 0xfa42cc4a35896a 0x9c456a4b5b8b12 0x1e241fa8b5d8b32) (w 0x230c58a88111682 0x20dc51d8b130e22 0x28ee25a84e11076 0x258429689691555))) (q (q (w 0x230c21e884d1472 0x20bc35689eb12da 0x161c2cc8af915ae 0xa9c41b84e51682) (w 0xa94154883f0fc6 0x28d436b84b50a66 0x20cc51d882b070a 0x1acc4d047e39636)) (q (w 0x20ac25a8b2b0e2e 0x268658d88331476 0x20444d089ab1075 0x20cc51d882b0fc6) (w 0xfd44e147e39636 0x26ae3f189a18f12 0x16545a089c11021 0x1e24426883b0b2e)))) (q (q (q (w 0x25444b68b2b0982 0x136456b86ab118e 0xa9c4d5882b070a 0x1f8c58d88330552) (w 0x130459d882e8983 0x27bc59744c18fc6 0x2bfc260857f106e 0x2c6c419857f1092)) (q (w 0xebc12344c18982 0x75402184ae8d57 0x10e27082e50b12 0x130442084e31341) (w 0x213422188ba8fc7 0x16045928959105e 0x230c38289831022 0x20dc59687110e2e))) (q (q (w 0x8e42ce84dd1076 0x20cc15582a50552 0x20ac26088411636 0x2b0c41b49a18fc6) (w 0x20cc2c089ab9022 0x20bc3f1882b1636 0x26aa4e0c9a107da 0x1f8c4158597046e)) (q (w 0x2c6c41983ed105e 0x2b5a4d5c9c11342 0x22ec4ca86b308f2 0x20dc36586d70e2e) (w 0x137457e8b2d1076 0x20cc15489ab096a 0x20ac26088411636 0x26841f6882f0fc6))))))) (q (q (q (q (q (q (w 0x20ec4ff896c88f3 0x11e42c28587109a 0xa9c4d083ed105e 0x20ac58d88330552) (w 0x153223cc7890fc6 0xbd41eb44c1871e 0x1f8e5a8854a8f13 0x11e623c87ab1089)) (q (w 0x29ca3d5c3ad07b5 0x165a417c4910826 0xca423948378afe 0x20de26e88369077) (w 0xb220d7c1af01a9 0xb26186802f06a6 0x2b22420c0f70459 0x163c1ec83db05e2))) (q (q (w 0xfd42bf859a908b 0x5bc180459b8b0e 0x12c2426c6d505a2 0x245a4d0c51f0b16) (w 0x2d6a4d5c281050a 0x27430d49c18b02 0x6437e49eb812a 0x27fe3cc800f002a)) (q (w 0x255621583ad12a9 0x28d61c683950029 0x2b0207dc0fb0431 0x2b6251cc8a1001e) (w 0x28ca51dc58d075a 0x28ce33186190176 0x231c116803f0791 0x2ec39f87350d06)))) (q (q (q (w 0x2aae1ae82dc94e7 0x1a063408705117d 0x25621e5c2cb0795 0x23dc24f4ac187de) (w 0x4cc168849e91ef 0x13f42494ac3826e 0x2562564c8c30fe6 0xaec24a4ad787e6)) (q (w 0x4dc09888c315b3 0x2bf628a849c95f3 0x2bfe09b813115b1 0x752589c1e9109d) (w 0x134c3f94b158b1e 0x1f9c27188009637 0x4cc24e8ac30a2a 0x87a28ac4b5026e))) (q (q (w 0x4543e14b2b8af6 0x4a43c14b2d8172 0x1c5c38289b8965f 0x2cee26482d11586) (w 0x1e0a5a0c993117d 0x2cec3f38b5b87ea 0x161c40687eb0fee 0x16742cb85850b12)) (q (w 0x7445444b3b846a 0x1c8c2d885850bde 0x9f414382a3101a 0x9c42c187fb025e) (w 0x1e0c11b81130f86 0x1c8c34082308e47 0x44c3e180b9088a 0x1fbc09a81330f06))))) (q (q (q (q (w 0x2b7c3c14681965e 0x8d434087eb0b06 0x1c8e2c589b68d03 0x8cc3c14a898a3e) (w 0x4bc1388ab896bf 0x2acc5af85830ff6 0x180440687fb025e 0x2cbc3f78681100a)) (q (w 0x2ae430588009573 0x1a044028b2f0fde 0x160411b8ade8d03 0x2d7e1f687829573) (w 0x16242c082350b32 0x4d41d286bc96c3 0x2d6c4ac4b63826e 0x1c0c4a88515101a))) (q (q (w 0x1fcc11a84fd0926 0x138427187f71002 0x1a0440481370262 0x12d45b087eb0b02) (w 0x4c4564867c96b7 0x1e0a564c4b5026e 0x8b405c87c30226 0x2d843f581350266)) (q (w 0x1a044048ac916cb 0x1c643418b649593 0x200426e87f71586 0x12d45b087eb1592) (w 0x1c42561cb5b0fce 0x4cc57e4ac995f2 0x16144c04af9826e 0x2cbc59d87ee95fb)))) (q (q (q (w 0x2352561c5811586 0x162c2f848d5883a 0x2cee4ef8176965f 0x1fba3b1c1270ec5) (w 0x1a0440486070252 0x1a063c18ac3100a 0x28da561c1130f85 0x13025adc7f309fa)) (q (w 0x2be43fb44c18a4a 0x2d862c28587101a 0xc245b2c6090fdd 0x2da628f82f296cf) (w 0x1b542d187f7101a 0x265436289510e56 0x158c1fa87f30fce 0x4d409985970b3a))) (q (q (w 0x8e420e83a5026e 0x20325b3cb671002 0x2d9e5b385850bfa 0x2d9e5b383090fdd) (w 0x1fcc3fb8ac90da9 0x4cc27184dd0fce 0x2cb41164ac9896a 0x20045b281350266)) (q (w 0x82a596cb671592 0x1fba2dfcb630b7e 0x2e43e18607022a 0x4cc5968805045a) (w 0x24b42df47c3826a 0x4c409a87c30cfa 0x16fe3c186810fbe 0x1e923e1c3ef0b29)))))) (q (q (q (q (q (w 0x1894107809b023a 0x4c458d85930e7e 0x1e0c34087df026a 0x93c15147ef900a) (w 0x1f9c57f87f2900b 0x1c0c57c87f709c2 0x1af4395880d0e22 0x4dc09a85a10b62)) (q (w 0x24f44ca4af9896a 0x174c13a87a49637 0x26541dc84130136 0x2bfc15d870b1286) (w 0x15fc3f986810fbe 0x2b244008af9096a 0x16fc40483a50fde 0x9f40ef88048f4b))) (q (q (w 0x189457a884f0416 0x4c409a86830cb2 0x99a098c6810fbe 0x144c2e889b7051a) (w 0x12745b084fb101a 0x1c3438c8a370a2a 0x1f9c27087f70262 0x2b244008af90f4a)) (q (w 0x1fec0978133096a 0x1fbc2bf83a5026e 0x2b0a097c5bf1012 0xfd43f382d1094e) (w 0x16142c3880d0fee 0x4cc09785970b3a 0x1fbc2bf83a5026a 0x8e43c185bf1012)))) (q (q (q (w 0x99a097c7ef0f06 0x158c17941338a4e 0x4d626e851f0b2e 0x2bfa09bc4dd16d1) (w 0x2d7c2ce42f389aa 0x1e0a28ac12f0fd6 0x145628a85bf8472 0xbcc38685bf0261)) (q (w 0x12d427187f30fce 0x2c4c3b141318a2a 0x20245ad870d0cb2 0x1fac2c483ed1672) (w 0x12d40988801025e 0x2892097c5150f06 0x2fc3554131849e 0x14564968b0e85e7))) (q (q (w 0x24c22dfc3eb048d 0x4bc3f7468184ea 0x1aae15586b8825f 0x1a12335c2ab0cd5) (w 0xaac24346858556 0xaae15586a0890f 0x1012350c57f1201 0x162c09a46b98b0a)) (q (w 0xbce1f582f2826b 0x1b42323c3f10c8d 0x162c55346d18972 0x1d8e2c38ae68e33) (w 0x17c23c1c58713cd 0x13842cd47a58b0a 0x1f7e26188388b37 0x28c23f3c4b914a9))))) (q (q (q (q (w 0x157c41847eb8b62 0x1fce2c58a9a8fdf 0x2b523fbc58d158d 0x160c01847fb8abe) (w 0x3ee13780fa8063 0x26b2400c5831545 0x2c0554805897a 0x15ac25840a98152)) (q (w 0x12f442140ab895a 0x12c619587f2895b 0x2ba22b5c4231499 0x134c44347f38b06) (w 0x4455b4809898e 0x24ac1da480d8012 0xe0402b876913d6 0x27417e83010706))) (q (q (w 0x121413c4831825e 0x20e64b1878c84f3 0x1cb44ca81310e51 0x164c39b88fd1186) (w 0x293c4b3413189a2 0x82c0df823d00fa 0x25cc1168175041e 0x7d434186590c4a)) (q (w 0x82a421c12f02be 0x189442181750332 0x210e0af81f50cb2 0x29440e4861502e9) (w 0x1856256815f097a 0x9c527807d0c31 0x232c1078495045a 0x1954329892d1186)))) (q (q (q (w 0x524242847903ea 0x213e097815f097a 0x1894421801f041d 0x1afa421c47903ea) (w 0x290c30c85a50752 0x1d0401083410a6e 0x210c38684950926 0x213c0bb81750072)) (q (w 0x11e433186170e36 0x57c25e849f152e 0x5240fa8615090a 0x185609784ad09da) (w 0x28fc2d387690d7d 0x1afa1a0c12f0682 0x18541a085ad074e 0x125424985370336))) (q (q (w 0x2a5c23c88430e1a 0xe40ba84ad09da 0x57c25e849f02ee 0x1a143954341890a) (w 0x5360a6820e874f 0xaec29bc9710769 0x4bc5724617874a 0xedc49982128e83)) (q (w 0x173c2e88413049e 0x1b1e36386d4909f 0x27bc426c84d0929 0x1b1436589510d62) (w 0x24ae24283a5132a 0x21024b1c3530ba9 0x1252420c8cb118e 0x8a24b3c20f1632))))))))) (q (q (q (q (q (q (q (q (w 0x127211fc23d047e 0x7040df89a39346 0x1214168849a8383 0x26b653c88768937) (w 0x29f24f3c5b1165d 0x1b942294a259116 0xb441e44a318cc2 0x16341d683e0946f)) (q (w 0x2cc0fe822c947f 0x7160e2851c949b 0x4bc3068637013d 0x263c1af83028a3b) (w 0x65c0a74a55859a 0x2a6e58288be94fb 0x2a8e223844510e9 0x2a8c3e584430fb9))) (q (q (w 0x13cc30381d29547 0x181c30588b083a7 0x12cc27a89d0954f 0x6400d49d18b16) (w 0x2ade3ba8015001e 0x2b0e05980bb0a39 0x2b1e2c6845b07c1 0xf624eec28f13b9)) (q (w 0xf62564c04b009e 0x8ba56ac041008a 0xb72572c2870172 0x16244774ae78d52) (w 0x1ae097806a91df 0x278a4e2c12f1389 0x4bc30649e3825e 0x1e09780068c1b)))) (q (q (q (w 0x1da2308c12f0c21 0x4bc30d4769825e 0x184e09786128c37 0x198a30cc12f0c31) (w 0x4bc3a64663825e 0x199609786648e9b 0x18d232fc12f0cbd 0x4bc0c14635825e)) (q (w 0x295e0978a568307 0x7aa48bc12f122d 0x4bc53341eb825e 0x1a3e097868e94cf) (w 0x27aa4d5c12f1355 0x4bc51949eb825e 0x28ce2048470825f 0x198a574c40908e5))) (q (q (w 0xe1c3bd4af58c32 0x18343144af990c2 0x2bfe1f284048c53 0x227a575c48515d5) (w 0x1bfa582c5850b0e 0x21f400c800f002a 0x2cb630d83229627 0x10ce219842d13fd)) (q (w 0x2a5c24f82d914ad 0x10241bb89fe94af 0xd5454889b7165f 0x9c42c1890111d6) (w 0x9dc3cc87851566 0x25440478a5696b7 0x1cdc39a822111fa 0x1f9c2c981410296))))) (q (q (q (q (w 0x16343ce878f02be 0x12145ad856f0b0a 0x2acc5448795097a 0x104c3c287970f32) (w 0x160c48084fb11d6 0x27fa52bc79304e2 0x26dc41a852b0812 0x240447583550b16)) (q (w 0x20d25adc2710b06 0x23ac1aa89b7165e 0x2cbe13885831202 0x12725afc60b0f35) (w 0x1a0c4a8822d0ab2 0x164c0af873f0e6a 0x4643c080b916c3 0x2d7c3c8879b097e))) (q (q (w 0x295c2c6878f0a26 0x1e5459785850f3a 0x182c3c84b5b96b6 0x10244ff845f16c7) (w 0x16143ce8b5b0526 0x24044758355165e 0x295c3cd82710b06 0x2d6e52b8b5e965f)) (q (w 0x884047894f0b25 0x253e1d285830ade 0x10ac4b0845f13fd 0x104c5ad8791129e) (w 0x24040d988eb06aa 0x1e6c26582710b06 0x2cbc460879314ae 0x27fa265c7990f0a)))) (q (q (q (w 0x16344b0840908d2 0x3ec23f8436929f 0x258411a85990812 0x1e3c265879d0b0a) (w 0x6cc4758355129e 0x1e643c28b2f1182 0x11fe13885831202 0x166407d89f7086d)) (q (w 0x3ee1388583046a 0x1e742c98a850959 0x14ac3ca84b701f6 0x23ac1aa85b113fe) (w 0x24040d98a570f36 0x23043c982710b06 0x17a428987990f0a 0x86225bcb2f08fe))) (q (q (w 0x239c3ce808f046a 0x10ac3c8844516b6 0x23ac20980b9096e 0x9c42c189010366) (w 0x2cbc460828f0f02 0x28fa25bc7990f0a 0x80440680c50946 0x3ec4e0821b0432)) (q (w 0xd542d88afd046a 0x9c42c1890111d6 0x2a944fb8b6281f7 0x16c410d857b0402) (w 0x12dc3c780fb0f3a 0x6cc23f85e90bd6 0xa3c13885831202 0x2cbc4608a570f36)))))) (q (q (q (q (q (w 0x2cbc14c87990f0a 0x11fe57b859281f7 0x83a251c35112c5 0x132e0fa84b78292) (w 0x1e32099c133136d 0x23d21c4c79b0712 0x17a60618ac915aa 0x203642282f507b1)) (q (w 0xb4416989eb0d09 0x253e03e851c91eb 0x258e220843f0d75 0x26624fbc2b71659) (w 0x1cfc39b862511fa 0x12ca52bc5931333 0xe742a34a859316 0x222a552c4f309ea))) (q (q (w 0x5240bd4ac989a6 0x1aec35282dc965f 0x2d2c1b8873e96b7 0x13e42c185d086e3) (w 0x2d344704b6389e6 0x2d3604780a30f72 0x22b4557828f08e1 0x5e2557c3350662)) (q (w 0x17424efc59313be 0x57c4b94b658afe 0x164c39f868316cf 0x22b42c28aae96d3) (w 0xfcc1f68b130c06 0x2abe19a83310656 0x104c51281491331 0xcd4198832b0baa)))) (q (q (q (w 0x13e45b24b6b89e6 0x16142f74b6589e6 0x87c5a689da96db 0x52441082330436) (w 0x6340ef83710282 0x1634436815f0f32 0x12f42f7855f0ade 0x13d414d8b6d114a)) (q (w 0x5e25a6c88b09f2 0x18044564b6f82be 0x1e625b9cb4d16e3 0x2dcc5bac87d0252) (w 0x2d9c2ef84ac96e7 0x2dde32988cb12a2 0x2de60af814902ea 0x2ddc4564b7b9042))) (q (q (w 0x5d25bec88b169a 0x77c0a48b7d02be 0x124a5bec88b097a 0x17f44544b17962e) (w 0x13e458984370b9e 0x13cc19a83310656 0x16642b785d90252 0x2dfe5a688ad0b02)) (q (w 0x63445489db16c9 0xcac5bf89fe9703 0x2c4a5bfc3350662 0x2dfc3cc83f30bfa) (w 0xcd4198832b1702 0x22925bfcb4d115a 0x77c5bd8b7f16e6 0x2d34456888b097a))))) (q (q (q (q (w 0x208411989fe969b 0xcc41958b4d16fa 0x276c5b14b4d866a 0x2c4a0c6c18d1152) (w 0x162c2f74b638c06 0x55c16580aa96e7 0x2b9e30d8ae696f7 0xcac198833513fd)) (q (w 0xc243b18b1296fb 0x13e42bf85ce96ff 0x2a9443e4b8189e6 0x216c2ff86011142) (w 0x2dcc25a84db115a 0xa6c27a84f90b26 0x10125c1cb4d112e 0x22a443e8b8587e6))) (q (q (w 0x228411c85fb0c06 0x2dfc26e88ad170f 0x2e0c452858716da 0xcc419584f509f2) (w 0x225c14d84f7066a 0x2e1a5c1cb7d169a 0x13d42c38b7f09ba 0x13dc19a83310656)) (q (w 0x289402c8b2e96ff 0xcac25a84df10b6 0xc0a5c3c3350662 0x136c02c817916f6) (w 0x151c552837f10b6 0x2adc0c68821170e 0x1804450887d03e2 0x2dfc45285f90bfe)))) (q (q (q (w 0x13e40ef8b73115a 0xcd4198832b09ea 0x2d3444b829b09e6 0x1acc39f865916fa) (w 0xc2214dcb830e7a 0x12c4c5433189c2 0x2a9610483bc9317 0x2d3636883c3045d)) (q (w 0x2dee0ce81a50925 0x2de25becb811151 0x1343c44b79897a 0xb6c30d86a88f13) (w 0x2e0615d827896ff 0x16a4f2c2d113c9 0x2ec384405b8c52 0x10745be462985b2))) (q (q (w 0x291c11447098826 0x2cfa523c68312a2 0x25444f24b3f809e 0x132449549e5918e) (w 0x25dc387864496fb 0x2e0e11c87988e1f 0x22b230ac9530c29 0x21f4557860316da)) (q (w 0x152445084f90612 0x167427984f50536 0x10da184c7991706 0x1e6419a832b07e6) (w 0xcd62c3832b8b32 0x173c5b282750655 0xcae2bf84f909e6 0x25444f287df0e9d))))))) (q (q (q (q (q (q (w 0x5240af820b0cde 0x7d418484b50886 0x2abc094887c955f 0x9d41278335112e) (w 0x15fc27c84f30b9e 0x16244368585115a 0x2d9413888210656 0x2282195c88b0f32)) (q (w 0xcd618484dd0c12 0x22b2557c32b1152 0x231c4a8884b1372 0x1c241d289950d8a) (w 0xfd4436885b05a2 0xc2425a84f9164a 0x225c3cc8599090a 0xf345b34709955e))) (q (q (w 0x1d3c15d8279079b 0x9f43048309096a 0x13d427c88ad16da 0x16044108335112e) (w 0x17f419588a90e12 0x1e6219ac32b1152 0xcd443e859907e6 0x1d6c09287b88e13)) (q (w 0xaec27e849713de 0x137442d88a10292 0x22a418484b509c2 0x208419a887d0656) (w 0x20123dcc7090b02 0x5243ba884b80b2 0x1d3c2a582bb073e 0xa6c27984f51142)))) (q (q (q (w 0x275c15149b98612 0x275e14d81910312 0x9f40a483cd15e5 0x225c4dc84fd13ae) (w 0x1c242c088210f72 0xcac454833510fa 0x16142fe88ac866b 0xf3619588a9066a)) (q (w 0x16438b86b30605 0xe7c0af8775093e 0x1d3c2a582d106fe 0xa6c27984f51142) (w 0x17ec2428309096a 0x225c43683cd10fa 0x16142c38589115a 0x222c19588a9066a))) (q (q (w 0xc264a887de8537 0x82a195c8f90415 0x12417a43358292 0xcae0a4832a873f) (w 0x82a14dcb830535 0x105c54743cd83ee 0xb0424a44f38576 0xb6436847098296)) (q (w 0x574309474f82c2 0x16342f747758cbe 0x8623dcc4f509f2 0x2dc45ba47df849e) (w 0x274243ec29b114a 0x6240ab82270796 0x225c27b81910ffe 0x210407b822b02be))))) (q (q (q (q (w 0x1a0c5ba84450172 0x3de39a88c70e7e 0x1e620c4c6070319 0x164c07b87d50226) (w 0x3de43e829b114a 0x12720c6c55f0ba1 0x82a0c8c1c30392 0x22b20e1c97302da)) (q (w 0xa6c45286010f72 0x62445243cb96ea 0x82a0c4cb750536 0x229444581490a2a) (w 0x62441081f50536 0x225c2c7897e8a2b 0x13dc27a815702be 0xaec16588308f33))) (q (q (w 0x1e6444b885b0966 0x25cc5b3888b02ae 0x22a413e855f16d6 0x1acc30383cb03a6) (w 0x1cdc39e868311fa 0x13d427c85930e7e 0x2dd441f84f709d2 0x145412780f710da)) (q (w 0xa6c45281891042 0x1214421817681ef 0xaec41641898292 0xf2e15d88fa83a7) (w 0x3da274c09d0c25 0x3de14d88a51592 0xb7401c803f02f1 0xf1401e894e8537)))) (q (q (q (w 0x1cd446383a51536 0x5ea27ac4790b26 0xed227bc01f0296 0xfec54744f98e82) (w 0x145634f83230586 0x1e6615f8a6b0769 0x191436883650a35 0x1c9452187e702da)) (q (w 0x1caa322ca510e3e 0x1b8421447b987fa 0xc7421446678cce 0x1b9e37384528fab) (w 0x1aa419184f305b9 0x208615f83b48fff 0x2cb2418ca6d0646 0x57c2568a4d09da))) (q (q (w 0x210e1b1865c907f 0xc201fc03f02ed 0xa3c4f3485b84e2 0x16be2d7872a90db) (w 0x57c5b78a7d02ed 0x21f630c8ae70c9e 0x222e0bb8a7d02f1 0x225e3d9810f0f9d)) (q (w 0x1d02450c1c90511 0x1a2a452c02105f6 0xc320c1c2610306 0x1f42345c4df073a) (w 0xe7408a830d09be 0x7ec33143f187e2 0x12b439581450a32 0x22a64a884850fce)))))) (q (q (q (q (q (w 0x17fc4ff85070f35 0x18644548ae706b6 0x16842d984fb0166 0x9c449287a10baa) (w 0x11e43c3879f01f6 0x17436e48a9807a 0x4a442d8882915b 0x2a6c45489490466)) (q (w 0x164c39a88c7078a 0x216e15d82c1074a 0x2b8c454c1190f01 0x4743d848f98f22) (w 0x23e44a7c12911f7 0x1cd4463885b11c2 0x23f41dc83b70826 0x216e1d285930e6e))) (q (q (w 0x1cac041883f15cd 0x13c418f832109de 0x11e416082bb10b6 0xcfc4a8873f0d06) (w 0x1cdc47e83b70772 0x1cd446383c5007a 0xc7e54d83a50b26 0xff439582251115)) (q (w 0x1aaa42dc6850c9e 0xff416e872b0d4e 0xa40bb497f863a 0x2294168815f0e82) (w 0xaf41668b2c9373 0x168449288da93a3 0x25fc5ad83650bca 0xa40bb8227044a)))) (q (q (q (w 0x229420987550e82 0xcfc01e80b31372 0x186c30c885a8eab 0x22941d282bd13a2) (w 0xcfc01e80b31372 0xfc42ff882290b7 0x216c3aa8819102a 0x196457180b31372)) (q (w 0xb2c19f82b50e7e 0x1cd446383c5007a 0xfc654d83a50b26 0x4a444188eb1109) (w 0x104c23c83f11292 0xfc4470894e87e3 0x23f41db83b90f26 0xc7c1d285930e6e))) (q (q (w 0x1caa18fc31f1112 0x3ec3d043f18482 0x27323aac7870f3e 0x216e4d982330062) (w 0x1ea4571810f0f8d 0x23ac3e0485b90b6 0x1d52452c11d0f7e 0x231c209860110b6)) (q (w 0x107c20e85930e6a 0x1cdc47e83b7063e 0x1d5218fc3a50b26 0x4743d9485b914a) (w 0x10642128b2c914b 0x7c53d44198132 0x1dfc091875e884b 0x13bc39541238f22))))) (q (q (q (q (w 0x137c4d0497f89e2 0x279e15b832293af 0x1e420f0c1e10cbd 0x231c47c48a99152) (w 0x21e247cc5930e6a 0x167c47c4a518252 0x164c39a88c715c6 0x29ae2fc888291f3)) (q (w 0x274447a85a90e55 0x2541d282bb056e 0x2a3e4a4878694f7 0x16a557c1250efd) (w 0x2b260bd807980f2 0x68e23c81990346 0x82a098c2bb0261 0x197c03881430346))) (q (q (w 0x2b9c5b382850502 0x29ec16183170676 0x184c31889eb0d3e 0x25fc23c8095013a) (w 0x2332318c3a503ea 0x209a53dc1f50286 0x22ec34c4b658bf2 0x180447c4b6b917a)) (q (w 0x1a6c16682c296e3 0x10a436f86e10cba 0x19a4355465d867e 0x121a34dc2cd05a2) (w 0xb0c34c869705ae 0x19742e1872b0d36 0x19a42d74487867e 0x1eca2d7c2cd0d36)))) (q (q (q (w 0x47e43b8793023e 0x78e0f381e30cbd 0x1aea0f3c3450a09 0x78220bc423082e) (w 0x16c0bb41e183ca 0x184c32f81e1037a 0x94c1e6450588f2 0x169c12a85c8879b)) (q (w 0x1b8618b87d484ab 0x1e623c807902f1 0xcfc4e886ab0f71 0x243c1db83b90292) (w 0xb441d281f512fe 0x25cc0b783048f73 0xee419f87408fab 0x1b8427c4b75876e))) (q (q (w 0x90436144f9862e 0x22125c3c3fd1707 0x1dfa5c4c7a10252 0x243a5c5c59f12f6) (w 0x1f525c6c09d028e 0x10a4361833d048a 0x26c37183b307fa 0x25cc0df817887fb)) (q (w 0xc8c2d6812f02b2 0xff41da82fb056e 0xb340fa83a50286 0x66417d817a87fb) (w 0x9045c38261076a 0x7d41d283fd0416 0x279c1da43fd8136 0x1cac1fe84170b4a)))))))) (q (q (q (q (q (q (q (w 0xe940fa897f11ea 0x13e21fec2cd0d12 0x1c227cc61b0dc6 0x11e456441c7838e) (w 0x1f560df865e8b5b 0x221c3e784610521 0x3dc44987f5111a 0x206447588828523)) (q (w 0x146c2564461910a 0x279e30d872515ce 0x8a4564c2450e55 0x22a62cf88a8971f) (w 0x3ca534ca69103d 0x7ec11f82290486 0x21f40af805b03c2 0x1d0418b834315ce))) (q (q (w 0x8fe23c86130766 0x832121c2630491 0x27440fc85af07e2 0x25fa131c3a50d36) (w 0x98c1dc487d83ea 0x105420d8a6d13d6 0x11ea5c8c2cd074a 0x2e441da8b9385f2)) (q (w 0x1cfc312847910fa 0x1cdc47e873d0dea 0x231c54d83c5007a 0x181c1d285930e6a) (w 0x1cac5b586aa90fb 0x1a34130824112fe 0x83c34f869d0286 0xc0fc82c3041a)))) (q (q (q (w 0x2e343a04b6b918e 0x189423c83b316d6 0x1cdc47e89790e7e 0x1cd446383c5007a) (w 0x21f454d83a50b26 0x221a5b5c41b082a 0x224c446885513ae 0x25cc0f381570a76)) (q (w 0x1cac361824502fe 0xd741b286ab03ea 0x18641658683117a 0xf1401e807d0e3e) (w 0x70a0bfc479118e 0x1cac3618b87048a 0x22f40bf86ab03ea 0x27ac30c888914da))) (q (q (w 0x2dac1dc807d013a 0x18943418479082a 0x23f439d87270e7e 0x231c1e2803d0e6e) (w 0x2a6c1d285930e6a 0xcec23d417f90fa 0xf404e81c38e82 0x21f439a88c7078a)) (q (w 0x11e454d83b700fa 0xe9439b88fd076a 0x5fc2c9873d0dea 0x23e43038b7111f2) (w 0x8cc4fa89cc82ff 0xe9440d89b30eaa 0xecc2c9873711fa 0x107c20e817f063e))))) (q (q (q (q (w 0x206a0f3cb7111f2 0x2e4c1e2435d924a 0x23f41da8735118e 0x1cf437a83a50e6e) (w 0xd9647c81e70b26 0xf41b284790385 0x1bd41da83c5004e 0x1cf403e88fd118e)) (q (w 0x164c54d87370e6a 0x5fc18f88f9074a 0x1a24130417f83ce 0x6940fc81f70c26) (w 0x83c109841d0582 0x11e41db83b9094a 0x140a0e1c14912f2 0x1ca439681a50c16))) (q (q (w 0x27ac38f841b0766 0x2a6c01e81c308f2 0x23f439a88c7078a 0x230c1d2873f0c4a) (w 0x11ea0f3c5930e6e 0x7d41a081f79556 0x1aa439e86f512a2 0x70c04e847913d6)) (q (w 0x231c1e28a9b007a 0x1cfc32c86250e6a 0x79c4ca81491186 0x164c39b88fd11f2) (w 0x23e4303817f074a 0x89c04082428387 0x1c7c31e868d0172 0x6f45218a670e36)))) (q (q (q (w 0x15642a8860b0336 0x13dc384866d02ee 0x107c27a801f004a 0x5fc47c84150836) (w 0x196454d81c3063e 0x1cd439b88c30e7e 0x8cc10c40818b26 0x186c35481f6837b)) (q (w 0xed41608479007a 0xf1404088fd132a 0x1cdc39e86f5118e 0x164c39a831f00fa) (w 0xe9447c817f0386 0x44c3e341e79536 0x8cc4ed821883ef 0x6ec0a0875503ee))) (q (q (w 0x19140af89e706e2 0x2dc405c81e7117a 0x23e44ca8951011e 0xed4160861b057e) (w 0x5fc39b88fd0102 0x1cd446383c5007a 0x1f423c83a50b26 0x182c0e1831f1536)) (q (w 0x20647c860711f2 0x27420bfc2d304c5 0x27aa0e1c2b705a6 0x70c19183c9016e) (w 0x112c04a83a5056e 0xe401f41e7889e 0xec01b8176807f 0x1c7201fc03f0792)))))) (q (q (q (q (q (w 0x2cc30641f78c26 0x10a432e86df0792 0x2cc04241f9867e 0xd9c25086aa8487) (w 0x1ee419181590e56 0x186c53d812f0d82 0x90c003861916ea 0x1a0c39e825101da)) (q (w 0x1cd44bf8b8d12a2 0x7d410683ff14e6 0xe941db83b9067e 0x243c0a1873711fa) (w 0x3b62c9873f0c4a 0x5fc121c0b30791 0x110c4b186990c26 0xcfc07681f90882))) (q (q (w 0x23f41db83b907fe 0x18945c688c70e6e 0x29cc39a897f0e7e 0x3b61d2859303ea) (w 0x8b40bfc15f15cd 0x113c0f383c903f3 0x2540fa83a50172 0x12840e4851a83cf)) (q (w 0x23d4355815f16ce 0xc6420085150e56 0x7d44bf8951063a 0x1b0a131c725074a) (w 0x1284342872b048a 0xc7e0fa895112e6 0x1a141058b830e55 0xc0c18f815f02de)))) (q (q (q (w 0xd8c1af836709f2 0xc7e37581f508a6 0x9f428982931125 0x1aac0af8b670942) (w 0x100428a872b11ea 0x10f418f831d0632 0x18644f5809b12a2 0x7d44bf81e7012a)) (q (w 0x92218ec8c7074a 0x82446682810b56 0x1282124c1f50286 0xd960af8b670bc6) (w 0x9840be80710345 0xd94342872b0482 0xcec124820b02fb 0x113406e8323056e))) (q (q (w 0x79c18e86310892 0x7d44bf8951118e 0x1a1c4f5809b074a 0x18bc003863f0c1a) (w 0x68e23c80950c22 0xf2411683fd02fd 0x231c1d2831f0172 0x184c4f5809b03ea)) (q (w 0x17841d3417f812a 0xc76116822b02be 0xc741e182fd02f9 0x114406e82490416) (w 0x10a4370833d02fe 0x1a0c0d183b507f6 0x1cdc47e86330cb2 0x25fc39e86b312a2))))) (q (q (q (q (w 0x27ac371809b0e6a 0x1c31f860d0d0e 0x3b404a86110c5e 0x1cfc3128b8d0102) (w 0xe942c981f514e6 0xf0c0fc40dd88f2 0x5fe28f8b7282fb 0x5bc0b6807712c9)) (q (w 0x914038820b12e6 0x1cac36181810482 0x146a03bc1f50d0a 0x2d9c25081c90c16) (w 0xd0c0be807702be 0x29b41da82b70676 0x1104221843f12c6 0x1c9431780dd088a))) (q (q (w 0x2544f586110c26 0x1a0c040847901da 0x254439b88fd0c66 0x25fc39f8625171a) (w 0x164c0fa8a730e6a 0x10c443c4077874a 0x157c2c585d30f6a 0x2e2a06ec5b10be2)) (q (w 0x7d44bf88c703ce 0x3b623c809b074a 0x5b653183fb0851 0xe940b680ed0769) (w 0x27ac371809b0292 0x29b441040ed88f2 0x184c076844112c6 0x524487809513d6)))) (q (q (q (w 0x2e344bf8a7300ee 0x20423c83a503ea 0x1cfc31286830e6a 0x164c39b88c311fa) (w 0x114c4f184a080ef 0x19ac37280b102b6 0x1aec33089170c36 0x5bc18140ed8646)) (q (w 0x1a7c34282c30942 0x1cf4359873512a2 0xb4c02b830082b7 0xd9c30d815a82db) (w 0xf2407680b306be 0x94c2e184870e56 0x83420e84230286 0xedc1dc890f07fe))) (q (q (w 0x23f450e8951118e 0x1cfc3128b8d0e6e 0x7d4539873512fe 0x1282076c3a50b26) (w 0x6fc03c415b82be 0x194097815912e6 0x183431581f50286 0x170c105418188f2)) (q (w 0x1a1439585a70302 0xda41b382fd02b6 0x108c20b836306be 0x18cc32c86830766) (w 0x287439e86b312a2 0x1cd44bf873711fa 0x3b404a861313d6 0x11e41d281f514e6))))))) (q (q (q (q (q (q (w 0x164c39f8625171a 0x1a0c30282628303 0x2e3404a861911fa 0x27ac2fc873f0c4a) (w 0x1cd40fa8a7301da 0x68e2c98737074a 0x7e6375860708a5 0x162c2f981170ee5)) (q (w 0x167c3d042458be2 0x4bc0e5827d048a 0x82c0a1817302de 0x1894341843d08f2) (w 0xd9c1b4844103ea 0x25cc0df8174825f 0x82412c866302b2 0x1cac2d085a7025e))) (q (q (w 0xc0c0ad80590d0a 0xd7c1b382c30792 0x68c0fc831706c6 0x17e40c083b503ce) (w 0x2544f586190d3e 0x1a0c040847901da 0x1acc4a888c70cb2 0x1cdc47e80770e7a)) (q (w 0x25fc39f8625171a 0x164c0fa8a730e6a 0x6fc4b940ed874a 0x1864331815912ee) (w 0x82c04a825304b2 0x29cc0768149121e 0x1dc0fa8b8d12fe 0x1cd434186590c4a)))) (q (q (q (w 0x11e41d285930e7e 0x35c058808480ef 0x2c60d0817a810b 0x222c161869d0c9d) (w 0xf2401b803b0606 0xde000836306be 0x15c445803b0791 0x19a434c864f05a6)) (q (w 0x2cb4000c001006e 0x1e8a01dc44b089e 0x24c20c40d7822a 0xec0fe808481db) (w 0x144c0ad403b8d66 0x162c149881d0e86 0x2162d889dd051e 0xb72097c5e10e55))) (q (q (w 0x1a8c00182bd1372 0x433386610076 0x114422783c914d2 0x231c39f86590172) (w 0xffc39e86b30e6a 0xedc1dc833f0826 0x164c39b88fd074a 0x5ce05989c88077)) (q (w 0x5ca0c0c8eb1125 0xf22097c1fd025e 0x840bb82dd044a 0x1cac30d8029057a) (w 0x231c1d286ab025e 0x840bb41a1889a 0x68e526861b0052 0x57c0d085a11249))))) (q (q (q (q (w 0x198419186a30346 0x11e41d280010cd2 0x1f4a000c44d118e 0x6863cb887b022a) (w 0x1a0c54781810002 0x1acc39a873f0cb2 0xcfc20983ff0e7a 0x23f41d283b70772)) (q (w 0x11e401d85930e6e 0x623c803b11b6 0xee01381c315cd 0x1d520c0c01f0609) (w 0x114443b81cb8252 0x7e601c888a83cf 0x7e41e4420982ba 0x192c30880bb02ba))) (q (q (w 0x1a540af82dc83f3 0x194434b82090346 0xc6419085150586 0x156452c8292848b) (w 0x57c0ad849f0a26 0x94e15b82dc8493 0x1e443e681110edd 0x98e2958a388223)) (q (w 0x21da161c1290f29 0x2c429d42918522 0x197c0ca829103c6 0x222c0fd8159038a) (w 0x183434286490e56 0xbe417d861b0c26 0xc84200824505a6 0x7e4372872108a6)))) (q (q (q (w 0x2c64638479074a 0x3742c582711039 0x24c0b9827d106a 0x2e24013843d0162) (w 0x1c12286e68163 0x57c16c8a37149a 0x11e41d283c30162 0x98a058c027118e)) (q (w 0xb0c2c589610a3e 0x3762d8835d085e 0x67c0e2c19d01e5 0x3740f18175029e) (w 0x89444580590222 0x100c3a0872b03f6 0xc8418c83f90802 0x1b94342864908a6))) (q (q (w 0x7e430d86130c1a 0x92403e80bb1586 0x11e41d280b10792 0xecc4a888c7087a) (w 0x1f1a058cb89004e 0x4a44ff4085810a 0x214475842b085e 0xbdc52a80590222)) (q (w 0xdc1e4807d0e82 0x2c41ad831706c6 0x10f423c83a51712 0xde0138951118e) (w 0x64a042c0f71181 0x3dc4cd40b181ee 0x44607b826a81bb 0x99a0a7c0f712e9)))))) (q (q (q (q (w 0x3dc4b4419381ee 0x3e07b800e833f 0x6200ac0f70029 0x3dc54e401981ee) (w 0x92607b8a16848b 0x2a42131c0f71001 0x3dc3f9426781ee 0xa4607b854084d7)) (q (w 0x2aca161c0f71559 0x3dc21d42f981ee 0xc5e07b8a8a8607 0x28d2021c0f70085) (w 0x3dc099431981ee 0x7840cb81ea81ef 0xa6c0fd864d1492 0x70c539803f0412))) (q (q (w 0xe940fc86a30076 0x231c39f86590d06 0x19a2099c0270e6a 0x4bc35586a704a6) (w 0xe940d08133000a 0x1cfc341873508f2 0x94e1e1844d0892 0xa6c0fd864d03c5)) (q (w 0x70c3518a730412 0x19641d281f90076 0x9c39a88c70e7e 0xdc2ff8252863f) (w 0x1cec393800103ce 0x1cdc47e873d0d66 0x1cfc34186590c86 0xd72129c5930e6a)))) (q (q (q (w 0xdc2d883b50826 0x196434183a51712 0x1cdc47e873f0c86 0x1c9c39e86b30e6a) (w 0x40f385930e76 0xde04080770b76 0x47a0c0c33d0301 0x1f405d81a10832)) (q (w 0x1cd446384790792 0x113403b800103ce 0x23f41da8081006e 0xe942dd85930e6e) (w 0xd760fd872a8643 0x3b433381810a39 0x47a0b6c47902da 0x65c32f411f8132))) (q (q (w 0xa6c0fd864d1492 0x1a8c539803f0412 0x5b408f81f915ce 0x1cfc32c868308f2) (w 0x1cf43598735118e 0xed401b844d0892 0xe942c9873711fa 0x79c0d083210786)) (w 0x20403b85bb0002 0x23f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2515318403778075285788882068996116),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(21,846777897163235461),(23,8560262142083443769477),(24,1139531664621764789),(27,76469207215124606335320151),(29,144296673057056455658009582342568604221446),(31,103374078517964625997496327),(33,1121523315976626377),(38,9076798002144061571207),(45,21763099804354644795244548),(53,389300641935207681905832873525591345864708),(59,66527433515061),(60,3300880533879328922245607106272008058622230532),(64,66527433572439),(66,140200551743650),(68,102265185853589),(84,98966516727957),(85,1071984270166769830),(88,102266259734690),(107,1013395688333230108),(110,9298244511517264707756),(111,1270082716897075218),(117,250092300902470025000429789206),(118,32039965665502439871258630),(123,77078356160951919157158050),(125,140204712566936),(136,1139514621251829917),(143,5131749242649214575469320588525586),(145,83569326391312),(151,1022632168886658640546066219027),(152,9334597492382785675317),(153,18932425471256654861276832512991063401705088106207672201814034),(154,1148554810352263352),(155,1148554810352263394),(166,11363649242107861958661),(167,103915996954786),(169,11544076420),(170,12080947332),(173,1612349146718330950),(180,12819161239),(181,15436406918),(185,170430141284371),(190,421965921329176416497683580117384842756100),(191,1148555360108077246),(193,37480611392548597035008028),(196,8783169812913723455503165806780454),(197,1135011022027219100),(198,1139548161256030396),(200,13208337187768711503919),(201,139100905914530),(207,1139514621721690274),(208,7181434910),(209,8296273140182238105265858909880326),(212,128452353101016640017170444),(215,604180027954741832650679566484),(218,9335178535360402260172),(222,846776246755074196),(224,108210298305266000442286118),(225,262470492369504218070599090194),(226,85837127596230560104792076),(227,9961593115210722435078),(229,123703514857524),(230,1121523314164293729),(231,8892402629995650343087),(233,1032498819066746064676133240905),(234,9076843046387410583686),(240,1783483730447704081),(241,1783487581959700529),(243,37480390189266043194998815),(245,33853833920188962826453008),(251,1643850149081956356),(252,534980711300385834153412918386143659180036),(268,846777897163456660),(273,7221164273386175812283920135528516),(287,15569026991003067195855178049282624988421362490581107859308548),(289,1540278906820018195),(290,42041825443648048303734247538453610658),(291,8523368657784919367830),(292,9408947495607328972962),(297,2821213067774799672297773248600169947557568564),(298,14020088505352482938909),(305,76473782548131927001776290),(307,9408947495606255190178),(309,77078356160951918754439330),(315,1148557009375109293),(316,13134550211474074665013),(317,3547423),(328,631425893670531660571934654626),(329,140203706269886),(333,807226369962101599172521680944),(341,216060880781411),(342,887298196832829572),(343,896305396087570564),(344,950348591616016516),(345,124804368744580),(348,107599010100150317097787465),(353,132503634845858),(355,13423386756),(356,8744801644813093511366),(365,12027664488512367419398),(366,12027736546106405347334),(367,12027736550504854511622),(369,74357719601440902302261449),(372,1121523315305422983),(377,1040449724912705683),(378,1035941177416278150),(380,9408979020801566482594),(383,27808245658989524815085576),(385,1148550411634221218),(388,1860056472676524133),(395,65894390187793823386845316),(396,1013429776953188487),(398,8377645419076633698935210775035926),(399,2311087841948097940043001214157613769890359201802265731090),(400,626434233721818941708212682820),(401,15053020595190753755202),(403,923326993851793540),(405,1400675013476393010),(406,932334193106534532),(408,1121523315909402777),(409,986377388634980484),(410,1387164214594281522),(411,119860593524899),(416,886454532439467931273647128580),(420,129661279064764051601522700),(421,8560262140434176327816),(430,1860053722890649659),(432,13208337187768711651407),(434,886458764565293836303510061109),(440,4464580495727516762148),(452,1080973871933423697),(463,1035941177416278159),(477,1932094823180304404),(485,13134550210373355118628),(486,1387177408666705956),(492,999917878962077846),(495,1013428127551529110),(504,15237452002731642806322),(514,1139547611432943800),(515,126035018123768025208995866),(523,14610384314611744227394),(530,1333122666856620037),(537,1139532215585317016),(540,138553499295900),(560,8265132206217455468596),(565,7969961827575153287318),(570,76775091584784699926102169),(572,67),(575,20871848040),(580,1884387),(589,108202919607636520111628361),(593,139101979844796),(594,107605761626497342771732500),(595,38386604875566957466009631),(598,196819964190821),(600,9408924972109419585698),(603,1387164214124494868),(608,9408924972659309617328),(613,169331569106964),(628,14647012061239258005510),(633,1531292599561445449),(639,1396172512689307655),(641,13429788193594314162220),(642,402911936814884170552614693002384475471876),(647,131957301805228),(648,138554371571884),(653,13503584177088541343790),(654,19949194611137382822494212),(664,1080995317645164718),(667,31435465880229075908853768),(686,1927607717301207090),(693,1878069771070382157),(694,134702322122872),(717,9335174024611331768473),(718,136904768684216),(719,10268442654),(726,3300880533879328922245607032485031763784024068),(727,309054800931627886981807926290764667498806395760230450),(732,257522661221316978011508359190),(735,8523364151435908554902),(739,881451090740431394915691765796),(746,139104060407996),(747,9335178535356911689821),(748,1098977826827378841),(756,67103352950436192794558599),(762,138551887888453),(774,1751936540138848260),(775,138546787033125),(777,1787965337157812228),(778,13171439194919468965932),(779,31435797966662247714988040),(780,1823994134176776196),(781,1842008532686258180),(782,13134568226422340083780),(783,15385071003414905454660),(784,463922444504735766),(785,1080981566702493782),(786,3547445),(787,139651399532613),(788,108211478896886720403652615),(793,3547409),(794,1769972931565568044),(796,3252501),(800,3514653),(801,3547421),(803,8892371098750474723463),(811,3481897),(812,3547433),(813,126034501461787381667758092),(815,1783483730447679532),(817,1819512527466643500),(818,1842030525603495980),(819,2515281263158786803703400460992540),(820,14942340130748496445506),(824,2531625),(825,3121461),(828,13422338053),(829,1085498367650930864),(832,139104395829405),(833,3547447),(834,224307217989731),(837,72846304040972138493558980),(838,3350845),(839,38085074311364760144543774),(840,3350847),(841,80273342496868),(844,2150183033198643116711202311913476),(845,2150183035919168982243682177048642),(848,1148557009912430780),(850,3252551),(851,3318087),(853,222108194734179),(855,3449161),(856,3481929),(857,3514697),(859,900800198816596040),(860,1148557009912266936),(861,14610298737421724516418),(862,1878068121400131634),(863,1945622115810689074),(865,15053110685878018850874),(867,12581143384562709635110),(868,3449173),(870,4612140927074628444189),(872,13208413748962578186278),(874,13208332683068834390054),(876,2576138397908276708165766120521750),(878,1134987379439861884),(884,1143994578694602878),(890,3514721),(891,1080944183911415920),(892,963850593599782998),(893,1035908187637710950),(894,83572682702980),(895,1008886589873487968),(896,810728206269186100),(898,3514711),(899,3449189),(900,1603338648727339013),(903,33249297426095924404682790),(905,309521885896220999690804895773),(906,3481959),(908,9408961006405741690977),(913,1148557009174192318),(916,13134568226422339960885),(917,1860053722890649650),(918,15385052987364913676341),(919,13422764137),(920,1117012568181407864),(921,188570405322774),(924,1139531664621674661),(928,247610980104290664207699984388),(930,8855473082259450224692),(931,1144024264971591785),(932,1080990362527146085),(933,3416445),(934,389300641935232441916208542080267184160785),(935,13208413748962578325511),(938,83571340443700),(939,9002857885867424759941),(941,15643401961846073491485),(945,9187550532977523703905),(946,1098981675722277045),(948,32039596730626465721270276),(954,262463237744553761985037221892),(961,9187577554024458166456),(964,609136020754362200886062203080),(965,99136086640987943144554504),(972,107606942200102012205023309),(978,1148555360644874430),(981,9076798003793396162710),(993,9187586568371679535305),(1002,14610298722576975142956),(1007,828761848245551165),(1009,77077913403062605470744752),(1010,7221379674953011468427563125932100),(1011,544994935452770340),(1013,1148557009576632508),(1015,9335165022359006937269),(1019,77078356133924276226678990),(1021,1139546508028739765),(1023,555397317540356105872948068538883087286278),(1026,463926291520061448),(1028,15436030057),(1030,4503229787095005882048728666259588),(1033,131957301944485),(1046,1032498819066746064676133240900),(1047,7221164292126739278796507256168516),(1048,8276064949556856490546619770060866),(1050,1148557009710989502),(1051,9335174032860353716408),(1052,109961364504585),(1053,9371954918370355814558),(1054,9261373529272213880982),(1055,487335859104958825437726186968513146568708),(1056,1860038328989302806),(1057,117571947095157761389420610),(1058,69823657410009289765077124),(1059,1116972980930379896),(1061,3800484182883270164497),(1062,59490174161313986950119928489811976260),(1063,626473226745202335988230422548),(1069,8117382613242311245852),(1078,1148557008704356511),(1093,732948758679150146554211401732),(1099,6711132188),(1104,11732696745459447185438),(1106,10268475420),(1108,786462),(1110,76169742915970285777748092),(1117,12618036868861838114889),(1119,188022797295638),(1121,3416421),(1122,9408812373322977894598),(1123,3383639),(1124,108210298305266001851498518),(1125,3383607),(1126,421971238626495623837598853285389619216388),(1127,140203706269907),(1128,170428463489046),(1129,1396163717401845791),(1130,1531292599292977172),(1131,9408839395470833500310),(1132,1139546511787262172),(1134,13208364209916567396422),(1135,977365239832772680),(1136,1531292598621413396),(1137,119305065463880),(1138,1148557009576755388),(1139,423388948346355732),(1140,75264635254997319425065032),(1141,140204712886453),(1142,1544788004811014224),(1143,1139547610493419735),(1144,1121530463137759433),(1145,977365238222078024),(1147,257522661627167870579594543126),(1149,123155570753564),(1150,3416405),(1151,1855536379099578448),(1152,1148557009576886460),(1153,8191327264457543041159),(1154,86871686496284),(1155,1121528812863561912),(1156,9113790554088039424148),(1157,8006697660043565269044),(1158,4685909894469454970900),(1159,169328347742228),(1160,136905774579798),(1161,136905640345652),(1162,139104060145843),(1163,262470492037476332793191841836),(1164,9408924976506190790818),(1165,1121530462735098040),(1166,73752444890753310780997704),(1167,139104663568436),(1168,1103491867922202676),(1169,7933005284632488460420),(1170,139104999932085),(1171,9076901584935490994326),(1172,3088693),(1173,31435871794173688448360516),(1174,3416373),(1175,1139543211641512124),(1176,1139543210634739869),(1177,2793781),(1178,1535756613347213332),(1179,3025572302003441532948),(1180,977391630326628438),(1181,977365239832690760),(1182,2924885),(1183,31435797993681095894532116),(1184,12581165904211053658180),(1185,3514709),(1186,1148554810553598136),(1187,138548666441821),(1188,98966314942516),(1189,117658012614742),(1190,139102986403949),(1191,10268442652),(1192,3383655),(1193,2941285),(1194,1139534415481462938),(1195,9335065933273479381197),(1196,1148554810553467064),(1197,279252316371206164),(1198,169328817643556),(1199,1387154318989631508),(1200,1148557009711120606),(1201,119687567288493311217205314),(1203,257522057164172478927826354196),(1205,131954818097257),(1206,12618144956902162448454),(1207,10201145413),(1208,12581147876616525348872),(1209,170428463489062),(1211,10920940921526195453990),(1212,1531277205123276829),(1213,10537336862),(1214,86321864368191),(1215,227056332455986),(1216,136905708339381),(1217,13134536697924534435893),(1218,9372067513305284984928),(1219,1080962875004821556),(1220,131951596920929),(1221,11678310551),(1222,1531292598285869076),(1223,188022797295686),(1224,1148555905367113890),(1225,188569599918102),(1226,1531279404817858633),(1227,103366442475687),(1228,1697907640610619412),(1230,109963242938420),(1231,13423386789),(1232,9408924972660920205478),(1233,108210298332288151586324518),(1234,16106987593),(1235,1144046255204180065),(1236,12101573074642065236038),(1237,314468809833471633322033012780),(1238,139653010104420),(1239,1121530463204991160),(1240,102767992528886347564990484),(1242,3210102802481169088534),(1243,1148557009711120574),(1244,402911604487672148127903215923443439648774),(1245,1080962875139039284),(1246,170427859386390),(1247,10920927395334150471688),(1248,1121514518205628597),(1249,136904768684185),(1250,2150128559605231334346751075393563),(1251,1134992876326625373),(1253,1134993975838171159),(1254,138548733771804),(1255,103674686880086520563908661),(1257,1121520016703291573),(1258,74357239914028594649227462),(1259,9408924972109151125670),(1260,9076811512392852226198),(1263,544992732738011144),(1264,12544596665889076969492),(1266,124825428261900238379884582),(1268,1139548161053663293),(1269,1842008535035191302),(1270,1612345848116297798),(1271,3481957),(1272,1121528813870317752),(1273,76473561092628550025388180),(1274,102768029566522674045927492),(1275,2150158270770895451292580360273924),(1276,126457259958377),(1277,136347495505989),(1278,841874186793285181288087486546),(1279,119860593524888),(1280,16643924073),(1281,1148553160883462334),(1282,9408911461310067622054),(1283,99136086640974748669059080),(1284,8781690634858913120422),(1285,9408965512751396298927),(1286,9408911461862038323366),(1287,9408852906269715513494),(1288,12101532530700077006865),(1289,16107118697),(1290,131951597060145),(1292,1135039057157390385),(1293,77078097884006443725979810),(1294,1531292598286065693),(1295,186926976614468),(1296,1148557007630352543),(1297,1148557008100319422),(1298,119860593524836),(1299,131957301944492),(1300,77078171589914098054824056),(1301,631425893744318622573121732728),(1302,1139544860908814523),(1303,140204712845471),(1304,2555846082366163931527589801771038),(1305,8265145769249180598430),(1307,12618036865013211799574),(1308,1080983771162443888),(1309,1148538315999994054),(1310,9408979022452847386812),(1311,9408839397120100843670),(1312,170432825614374),(1313,13429788193594314162225),(1314,1603340298196131876),(1315,130881457452319483045068838),(1316,170427591024662),(1317,1396143375564267558),(1318,170430141087763),(1319,13208337187768711176199),(1320,126454105686112),(1321,9335151479123860553876),(1323,4464580490780049965076),(1324,170437120507942),(1325,11732696752056516853790),(1326,9408924972660920287408),(1327,13134568226422474448964),(1328,140204713017525),(1330,1139531664151838868),(1333,1135030259923492960),(1334,15053020599040051101762),(1335,1148550411634589886),(1336,9408924972110828986569),(1337,1697904893777821703),(1338,107599010100150315084259364),(1339,1139543212782035076),(1340,139646097719393),(1341,51510160965148391581751648219505410052),(1342,10773348927599706152964),(1343,9408924972110560551113),(1344,1144024264635850824),(1345,1603340298196131908),(1346,74357719596934552016502918),(1347,24093073512),(1348,1148557009375518910),(1350,981902380337037398),(1351,12080382004),(1353,12101532542244949114888),(1354,77078097870495646589051078),(1355,196819494412367),(1356,9408924972109419585712),(1359,72846304000439192561197192),(1360,9150670547930928717944),(1361,1144031963700273247),(1362,12544200338675702603813),(1363,138554572218465),(1364,2941239),(1367,15100739612),(1368,1098981675520925859),(1370,9261364504478491115668),(1371,981897982155816976),(1372,136903627546777),(1373,76473561182718684783075493),(1374,1873550777609060432),(1375,1098979476296196124),(1376,9408961008054606307512),(1377,26296571781038489540403204),(1378,77078245480486929828659406),(1379,9408852905719624155286),(1380,15237452002731777024050),(1381,65289669023569476798447748),(1382,1121531563521802421),(1383,136905708208309),(1384,9408965512754818957487),(1385,1148554810553598168),(1386,999917878961578119),(1387,9408961008054606168217),(1388,13134550210374361751588),(1389,77078097884011393944461510),(1390,1076486768202145926),(1391,1121530462063755417),(1392,63778253305456582278062212),(1393,188022797295647),(1394,1396185709312000031),(1396,9371954918371362455710),(1397,31435871794168189950394388),(1398,8892393620598513279152),(1399,32644834507279763241467924),(1400,1531279404817784852),(1401,13134590746619634556964),(1402,262463237744553761983627837444),(1403,3088695),(1404,9298059812248247607377),(1405,77078245493997728710770894),(1406,140204444549301),(1407,9335174032859279843512),(1408,1535760461839351828),(1409,1148550411030347951),(1410,136905774579814),(1411,1148555360108077278),(1412,25233924169),(1413,119857170555026),(1414,8523368657784919343254),(1415,27918278760),(1416,139104060407965),(1417,1008926177124515936),(1418,8560329705974398500998),(1419,32644834507279760959520804),(1420,2924853),(1421,1607840598483157065),(1422,9187325324955051303060),(1423,9408961008055680172233),(1424,36875853429412795251048468),(1425,1121499673456427156),(1426,136905573982361),(1427,1400686560898859058),(1428,1121530463204991192),(1429,9002961468658854166676),(1430,262470492037476332790507159556),(1431,10920940921526195453960),(1432,1878068121400131637),(1433,1121530463808970968),(1434,1139548161054572729),(1435,12550709380),(1436,1139547611432943769),(1437,1697914236673753096),(1438,1121530463204942039),(1439,9076770979996205637767),(1440,423386197084389398),(1441,1130525566757953671),(1442,169328817643540),(1443,968373436022988947),(1444,9408852908468806017232),(1445,25233924197),(1446,7261870197505461475081065125625894),(1447,3025572305851933671444),(1448,140201759989950),(1449,65289669010057028514816133),(1450,8781695141207319584934),(1451,1148557009576755385),(1452,9076798003793396162695),(1453,2150187984958800258232302042628102),(1454,9335174031759163982005),(1455,131951596871777),(1456,544996035031523350),(1457,8265123243004034801777),(1458,1135006070667681844),(1459,170431215026229),(1460,544992736429195317),(1462,1148555360645005502),(1463,1333122671218917384),(1465,1148555359906750654),(1466,6896266878035060950692129249738756),(1467,1337638915230441525),(1468,572013784303312944),(1469,13134550210374361653293),(1470,3800484193329905999940),(1471,212949263467218831024366600196),(1472,13134550211474074705973),(1474,9335174032859279589529),(1479,124833028297934009629294630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754818,get4 s2754818 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754818 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc140b8816f0351 0x1994353825f05ba 0xd1c1a2833d0d1a 0xc740ac82810d56) (w 0x29340b9812f0cce 0x47c002809300fe 0x1cec39a84790342 0x1cf4359873f0d06)) (q (w 0x112403b800103ce 0x23f41da8037089a 0xe942dd85930e6e 0x47e04083210786) (w 0x16c0b88a4103c1 0x3ca097c4790c26 0x16ac06f85050332 0x4bc44582250e56))) (q (q (w 0x1924003863f14fa 0x16b20b6c4790c1a 0x8a40ac816f00e2 0x1964341872b0bc2) (w 0x50452940718c66 0x160c0f9822502ea 0x5ec0e288cc82df 0x1cac03885ab01be)) (q (w 0xadc1a1816d02de 0x1a0c0d083230676 0xecc04786430cb2 0x1f4003863f0c36) (w 0x1a1440d8479004e 0x2b0c0fc861b0c5e 0x94c1e4807d0176 0x11e41d2811f004e)))) (q (q (q (w 0x1cd4463873f0cb2 0x1dc0f380010b26 0xdc22684490b76 0x178c0ad40718102) (w 0x8840f9817d0452 0x4bc0ba814104e2 0x160c0d08323056e 0x1134224808f03ce)) (q (w 0x192444581a3006e 0x231c4a886290c1a 0x1a0c52684790e6a 0x4013807102be) (w 0x1cfc32c808100ee 0x1dc54785bb0b26 0x14740d080ec80fb 0x18a403e83b5084a))) (q (q (w 0x1134038815f149a 0xe9400081e7006e 0x1a0c23c80770102 0x1cdc47e873f0cb2) (w 0x164c39a8951118e 0x7ec5c740018b76 0x7840b7872a806f 0x222c02d80370d86)) (q (w 0x1924309861b0b76 0x3ca038c4790c1a 0x1cac36180df0482 0x186c2dd8071044a) (w 0xd0c23c80070c7e 0x1a1419183c9056e 0x1a0c28e861b0076 0x110c22084450c86))))) (q (q (q (q (w 0x23c0408001087e 0x1cd446380270766 0x1dc2c9873f0cb2 0x4ca01dc3a508f2) (w 0xec05d83c9063e 0x231c23c8077074a 0x10fc22085930e6a 0xee44480810002)) (q (w 0x1f1c414886d1039 0x1f652d872a80e3 0x1a8c35482ab0d22 0x1a6c56485ae81bf) (w 0x56406f82dd056e 0x29340b983c912fe 0xec00280b300fe 0x11e403b83a500e2))) (q (q (w 0x231c39f8683087a 0x11142dd85930e6a 0x421f84430882 0x724114403b8102) (w 0x56c24f851b0ab2 0x71c03c40df82be 0x37c1e1823f045e 0xcec15b83430c16)) (q (w 0x111431986430646 0x421f84430882 0x68c392851d0102 0x18a41d281f90c5e) (w 0x293439a88c712a2 0x57c03b84790d06 0x164c39f8659004e 0x13b44dc815a81bf)))) (q (q (q (w 0x293431480df0636 0x1a0c23c803b02be 0x2544463873f0cb2 0x225a01dc5930e6a) (w 0xec1da80df883e 0x164c39b88fd074a 0xee0408001088a 0xe9401d80df076d)) (q (w 0x11142c9873711fa 0xfc2000c0810002 0x1f40b9403b83f6 0x68c30d815900fe) (w 0x224203ec691004e 0xf22000c0010c0e 0x3a4080407f85ba 0x3a61478a6e81bf))) (q (q (w 0x1e4c076c12910ed 0xd72000c00101e7 0x44c3ed41018b4e 0x4ce0078700823f) (w 0x37c1e481bf0535 0x184c037874f016e 0x1aec51889170d4a 0x2de47d879080df)) (q (w 0xa24245823d0b91 0x1004224869100fa 0x57c5ad87ff0896 0x14526817302b2) (w 0x1964341873508f2 0xedc2b5874b0e7e 0x1cdc47e83b5132a 0xd8c1d280011696)))))) (q (q (q (q (q (w 0x1f540bc407d8102 0xe40fd822f028a 0x18e4539815d007e 0xf2403e809f0a3a) (w 0xedc1da82c11586 0x1a0c23c8077074a 0x1cdc47e873f0cb2 0x45a58735118e)) (q (w 0x245c13f8a3080fb 0x51453a40df9356 0xd8c5ad82bb01be 0x5cc1e4815902be) (w 0xe9400280b3149a 0x230c39f868308f2 0x1cd446387370ad6 0xfec20e80011696))) (q (q (w 0x47406b416d8102 0x5be22788a881af 0xe9401f8613082e 0x1cfc32c808108f2) (w 0x10745a58735118e 0x4160807d02da 0x78406b812282e3 0xda4227815900f2)) (q (w 0x105c32f806506be 0x20423c86130c5a 0x15ac39f86330cb2 0x5b420e80b70e6e) (w 0x51415d82c100fa 0x1cd40b8848d0202 0x1961d280011696 0x17e406f82831461)))) (q (q (q (w 0x5741e4822f06c6 0x5c40a280650176 0x1cfc3418479074a 0x1cd446387370ad6) (w 0xfec20e80011696 0x125a032c08100fa 0x19403e88c30b8a 0x1e60008b4b0e6e)) (q (w 0x27c1e488430c6d 0xee403c80251586 0x1f41fd816d00ca 0x11e403b8081074a) (w 0x231c39b856b11fa 0x960008b4b0e6a 0x141432f815906e1 0x122c280810100cb))) (q (q (w 0x2d2c39f86590e6a 0x19203cc4790c26 0x184c5a5873f0cb2 0x9742e4406588f2) (w 0x95424980650aa2 0x1cfc32c803f00f2 0x231c39b874b1186 0x22a2032cb4b0e6a)) (q (w 0x258c35d80798896 0x11e430980810ad6 0x23f44c680930132 0xe940128b4b0e6e) (w 0x184c4b1816f0002 0x2642b5808108f2 0xe9447e898d0126 0x45a58737004a))))) (q (q (q (q (w 0x1bc225868e80fb 0x17240bc86071492 0x8bc2aa83630072 0x2ec539815d0792) (w 0x123c08085f900fa 0x2640328145091a 0x26344ca83b50126 0x2041d28025084e)) (q (w 0x9ec32c868308f2 0x15ac3a588fd0e7e 0x1cd44a888c70e6e 0x1f7a012c0011696) (w 0x109c4c685c9011e 0x8cc0a0811d0f6e 0x13c43cb881f148a 0x1dc1d2802509d6))) (q (q (w 0x1cdc3a588c311fa 0x1fa012c0011696 0x19600280b3107e 0x51414d81bf0cc5) (w 0x1d3c1e481fb045e 0x2ec539815d007e 0x19a435280650c26 0x1a0c220843f12c6)) (q (w 0x2544463873f0cb2 0x209a032cb4b0e6a 0x1e45ad406f80e2 0x29341e4815f06c6) (w 0x11e41d280050166 0xdc4508b4c800b 0x254424284ad02be 0x113c22586ba80e3)))) (q (q (q (w 0x1f615f84791152 0xa6c0df807901bd 0xf24117814506c6 0x2ec0ae803f0e9e) (w 0x196403e86a50c26 0xb04032800512a2 0x26541da82bf08f2 0x231c1d2873711fa)) (q (w 0x2d2c39f86830e6a 0x1ba002c0810002 0x29b4348807110b6 0x11142208443083e) (w 0x10f423c8077074a 0x2040028413004a 0x2d2c39f86830e6a 0x72c23040018002))) (q (q (w 0x9400284130002 0x4454400580ee 0x6040800508a2 0x1bea002c0190db9) (w 0x960078019002a 0x4a43e9844510f5 0x43cb80810226 0xd8c1af82fc8003)) (q (w 0x6400a813280cb 0x1de04d894e80e3 0x44c48240799292 0x1fe242849280fb) (w 0x17da040c55f1211 0x27e2ba81ff1232 0x1600780150009 0x125205bc1f30d79))))))) (q (q (q (q (q (q (w 0x26c3c340d7890a 0x144c14940df8efe 0x48e27e84968203 0x101a099c3730bd9) (w 0x9c44f9416d8b4a 0xaf44fb416f8b06 0x5ce22287d882e3 0x27820bcc2c5061d)) (q (w 0x12aa0bec81b0d8e 0x111445f41818a46 0x119c39841978172 0x68630989628333) (w 0x120a0d1c2710431 0xc94194834f08ea 0x27d20d4c1b50b9e 0x1a820dfc223127a))) (q (q (w 0xed20e2c7eb0a1e 0xa3c3d241c79282 0x25120e5c7c70393 0x20bc1da41e18afe) (w 0x7e601083b883cf 0x826295858b12c1 0x10da0ccc46f0331 0x8961aa82238812)) (q (w 0x5ca11ec2bb13e9 0x1fbc41a88e7051e 0x5ce475841304e2 0x21fa11fc5c50921) (w 0x71a120c8830bf6 0x149c06e41c78576 0x10f422281ca81bb 0xee410384948397)))) (q (q (q (w 0x81e47e88c30d7a 0x153a129c08f15dd 0x109c3bf4255872e 0xb6416b8b2c84bb) (w 0x2dd401483b884bf 0xa649688fd041e 0x22fa144c4150385 0x1564108429b8e66)) (q (w 0xaae1dc8933127e 0x5960b282d91369 0x1e7216ec9eb14d9 0x60a18dc881022a) (w 0x186c3424183833a 0x2c8415e82bb063b 0x16840f3431f969e 0x79e47e88c3040e))) (q (q (w 0x126c21e851312c1 0x79c3698711131e 0x15fc1d284850576 0xd020f3c2d10b0a) (w 0x19bc160820792a2 0x12145bb820f12ce 0xeda190c1f50292 0x19dc4dc89430836)) (q (w 0x7d41d2820d169e 0xcee0a38a7a8647 0x93c15181df02ea 0x25b413e82810646) (w 0x19f432a86d316ce 0xe9405980bb0052 0xc8e190815f03ea 0x4ba19ec993078d))))) (q (q (q (q (w 0x2ddc0bb83411552 0x57c0fa814916f2 0xd1603e80de8687 0xd0c1a2811d0f25) (w 0x2ec191809b013a 0x57c19e80b30172 0x80c23c83a50886 0x2e42cf432383ea)) (q (w 0xc19f8698868b 0x23f401483b70772 0xcf433e82d70892 0xd140b2822d136a) (w 0x11e41d283210f26 0x592001c15f03ea 0x1e43c941658176 0x27404a81650686))) (q (q (w 0x80c1d283230006 0x177c5b3400383ea 0x1b5c341871502b6 0xb441d2896d0db6) (w 0x25441b283c485af 0x22a2191c8cb118e 0xb4416b815f094e 0xe0fa83a50006)) (q (w 0xb5e0a482bb126d 0x3ca1a2c1290f25 0x3ce0fa83a505ae 0x1e441a3c12501bd) (w 0x3ce10180f300ee 0x16a446381c312d9 0x8345a7831f0cde 0xa241dc431f874a)))) (q (q (q (w 0x231c4a1896d076e 0xa261d2866f0cee 0x1b14341803b0675 0x1c141e2403b8d9e) (w 0x10542d581c30aba 0x25e41db83b904c2 0x183434286870076 0x83c0ce81470c36)) (q (w 0x2cc05d831f0512 0xe940fa82d70886 0x8340c1820e833b 0xa0414286db0c4a) (w 0x239c14d88bf083e 0x60e22181f5033a 0x67605c809b00f9 0x1e54142c5870b31))) (q (q (w 0x11dc0ce828987ee 0x6761df857f05ee 0xa6c18fc28700f9 0x60c04d8289033a) (w 0xbdc07984770886 0x11e42bf85bb077e 0x1e52079c00303ea 0x238c2cc858714a2)) (q (w 0x25e20c1c57f0b22 0xc7401d419d9286 0x1894106820f028e 0x1f201dc1f50d9e) (w 0xc7601d828992f2 0xd763d6859b0f69 0x83c33b89430511 0x7d41d2831d0292)))))) (q (q (q (q (q (w 0xa2605d80b90166 0x1e343ca84e1135d 0xa6c20f831e863b 0x110c0fa828911ce) (w 0x26c08e835c8513 0x3cc0c1831d0512 0xe23c857f0006 0x104c13a82451311)) (q (w 0x25e41db82cb0efe 0x19dc463894312da 0x1e543c283a50cde 0xec0a38b7481e7) (w 0x2ec07984cb041e 0x7d423c83a50166 0x1e34270859511c6 0x8e43ca85870afe))) (q (q (w 0x1e4a01dc5910006 0x1b6c079c6250996 0x238c221803b117e 0x15fc3c684e10b2a) (w 0xc11c87950b0e 0x2e44bd403b8b22 0xa2610180df0307 0xa2418fc97d0535)) (q (w 0x238c221803b01be 0x15fc3c684e10b2a 0x161c2c881f50406 0xee00182390f2a) (w 0xfdc2ca84dd1311 0xbdc2c383bf08ee 0xa2409287908513 0x1e54101857f01be)))) (q (q (q (w 0xa2601d80030472 0xb4e0ae82d31369 0xa241aec2d70f25 0x8e40fa83a50076) (w 0xd0c3c9403b8006 0xe940fa8165013a 0x250c0fc4289812a 0x5d40bb8677025e)) (q (w 0x2d9c140833b041e 0x11e4014867d0caa 0xa6190815f03ea 0xcf422184511151) (w 0x59414480290166 0xa60af83a503ea 0xc8c3818b810f25 0x8e401d802905a2))) (q (q (w 0x1652001c3a50006 0xa62c384e107ea 0x281a01dc14915d5 0xe1c508412f80b2) (w 0xa0626e888683f3 0x9f421e81830535 0x1e5429585ef12c2 0x9d447284330b0a)) (q (w 0x16c42bf820301be 0x1964103428983ea 0x524249870d0e06 0xa24103c1f5090a) (w 0x9d448084fb013a 0x80c06f87930afe 0xc8e13a88e48513 0xedc4bc84130efe))))) (q (q (q (q (w 0xedc2098b568677 0x15fc1d280f30d9e 0x2bcc27d884e81e7 0x5243cd86cb13de) (w 0x238c3c984e30676 0x3cc4ac81e1063a 0x15fc2c883a50f1a 0x7d41ae40f38b62)) (q (w 0x1e8414480f3074a 0x151412442898006 0xcee08e87ac863b 0x1f021a1cb3907ea) (w 0xd7e2c2835d823a 0x26c1ae43438686 0x104c58d872886c7 0xaec48088e509f6))) (q (q (w 0x21429685ee86cb 0x1ed43d383678326 0xda62d8827304ea 0xda42bf83651149) (w 0xda40f388a486d3 0x26c1a183a506c6 0x12920f3c09b06be 0xd7e2bf890109f6)) (q (w 0x21541af827306cd 0x2ce41fa87e910ae 0x14f457d435f8b62 0x10dc19784090bda) (w 0x15fc48087eb11ca 0xa4427243638b62 0x12641b18273010a 0x1b2c31289ef06be)))) (q (q (q (w 0x1fa443189790d9e 0x165c5c283f511be 0x15fc2c883a51672 0xd0e1a180e70472) (w 0x213c16084fb040d 0x224c2428149127e 0xd0c2b48585160a 0xb5a1a1c57f074a)) (q (w 0x189c0a4893f0ab2 0x224a16bc2f71126 0xe9416b403b8076 0x234c3e742d78686) (w 0xa3c34183a506ca 0xedc2f886cf04fa 0x239421b84130812 0x16c42bf83a50fd6))) (q (q (w 0xaec0a482aa86bf 0x221c3fa83668557 0x93c15582730b62 0xe941b480e706be) (w 0xd8a073c239170a 0x2e142bf8597023a 0x214148435f8472 0xe9415584e50fea)) (q (w 0x93c11c857f0b2e 0xbdc24c835f04e6 0x79c1a182d701ce 0x161401d8b0481cf) (w 0xa240f3834301ce 0xda001c003074a 0xddc41a40379196 0x204a01dc5b10bde)))))))) (q (q (q (q (q (q (q (w 0x15d44c085d109c6 0x5bc10c8b230102 0x1e1c3c6823504e2 0x57c11840e78afe) (w 0x1b6c26e868310ae 0xd540d988bf0a1e 0x1f242e882870172 0x2c8c08981f30aea)) (q (w 0x9c40b782190886 0xfd448588df10c6 0x15fc2c88b390b2e 0x44c14a41e78472) (w 0x6140c381ad0546 0xd542ce84e30a1e 0x174c2e888151216 0x8e42bf85911646))) (q (q (w 0x208c3018078830b 0x242c2ce84e31052 0x15bc0c28271102a 0x39c11c81e70ad2) (w 0x1e60018591011e 0x165c47184e31311 0x1e342bf8591080a 0x8d413887fb046a)) (q (w 0x39e2dd87550f0e 0x61659c80d103cd 0x138c36283091045 0x2054485859d076e) (w 0x16443fd881b103a 0x15fc2e984130b0e 0x79e11c83a50ad2 0x8e40f387fb1051)))) (q (q (q (w 0x6a440c41e7830a 0x23f41db8413083e 0x12143a2849d0e22 0x57c2ce881b09c6) (w 0x207440a88291216 0x79c13a82710f52 0x8e40c285690b0e 0xe941df807901ce)) (q (w 0x1e6001857f0b22 0x204202848107ed 0x1e1c11a827102de 0x6164dd881881cf) (w 0x5bc10c8abb1639 0x5be11c857f030a 0x20740c2c2bb037d 0x21320d4c4dd0502))) (q (q (w 0x1b5c46186b10e2a 0x25b40dfc4850da6 0xe9440c881b133a 0x129a0f3c2d105ee) (w 0x44c0c287cf02be 0xb440f38b1d03e6 0x165c1d2816f0352 0x5be11c8b850afe)) (q (w 0x5bc41481851125 0x208a0b7c239074a 0x79c301881d09ba 0x5bc13888291032) (w 0x8e42bf8597170a 0x206c4ce892a82df 0x174c40e841305ee 0x15a411c857f0102))))) (q (q (q (q (w 0x79a0d4c16f0b0e 0x9c4414881d0252 0x39c0b785870352 0xc2073c2f7077e) (w 0x10141fb82710902 0x1fec11a82f7077e 0x5be3c3823504e2 0x20720d4c0d11671)) (q (w 0x1fec40d899d1256 0x15fc2e9841305ee 0x6a42c385690472 0x20740af817c83cf) (w 0x6a42c381e704e2 0x1e4073808f02de 0x3440d140798006 0x9ac48081c50366))) (q (q (w 0x164448587e904e2 0x161459c83f50afe 0x2e407540e78472 0x206440d87a9088a) (w 0x9f4204821900de 0x474151843701a2 0x4d40e281ad0366 0x1fac472835f0932)) (q (w 0x176c2bf85bb1202 0x8e42c28b3907e6 0x23b445d406f81ce 0x14b4411881d070a) (w 0x72c20f85ef0522 0x20643d48193010a 0x9cc13a82710fc2 0x8e41f980e700de)))) (q (q (q (w 0x16c42c287551672 0x16ec1d280790bb6 0x22fa001c0030afe 0x24d44bc406f8166) (w 0x156449f40798136 0x3ae27087c281cf 0xa6a0b7c2a502e1 0x1eda0b8c451050e)) (q (w 0x2bba0bec09b023a 0x21640be88890576 0x13ac1d28b3907ea 0x5f6001879709de) (w 0x22240c282bb04a5 0x61627784eb074a 0x61442c83f50f2d 0x207c11a8271080a))) (q (q (w 0x2ce20bec00302fa 0x89c2f2418587e6 0x1c443ac83c7093a 0x23c1db41a38da6) (w 0x249420982350102 0x23f4598881f04e2 0x13c41d284430346 0x22ac2b484ef09da)) (q (w 0x68e2c388950b0a 0x68c43d81290f2d 0xc7a001c00302fa 0x165c11c80df0886) (w 0x5f625a89810afe 0x5f20d1c4bd0f25 0x7d44c080df0306 0x12d42bf85970472)))))) (q (q (q (q (q (w 0xb2c209824482fb 0x1dfc4b683b704ea 0x1e43cd88c71286 0x524267866f0cee) (w 0x7d43c283a50996 0x12d42bf85970472 0x1e543c9800302fa 0x12d42bf85970472)) (q (w 0x165c11c81a30006 0x5f600184b50afe 0x165c0c1c2390f0d 0x5f425a89810afe) (w 0xc0c260417d8006 0x133c21987950f36 0x9d43c988e5097a 0x1e143d080f301be))) (q (q (w 0x12d42bf85bb0eaa 0x212079c2f70006 0x5f407941a38a12 0x165c2ca823907ee) (w 0x12d42bf83bf1302 0x1e4a079c4770006 0x16542c888e309aa 0x15fc07985970472)) (q (w 0x215a079c003096a 0x8e42ce83f509aa 0x12f42c384b50f2a 0x221a0bec0f30006) (w 0x8e43c941a98b0e 0x1e4c1fa8854835b 0x6b425a859d0992 0x5f407980030352)))) (q (q (q (w 0x2a240d189008007 0x5f608e87bc81e7 0x6a60fa83a500f2 0x411988250292) (w 0x7160948880835b 0xc000879d035a 0x72e30188ae835b 0x223a0b8c0b902e1)) (q (w 0x6b60018001035a 0x1e720f3c1130fb1 0x7d403c87bd023a 0x1e600183a50292) (w 0xc00081a90f39 0x7642a642278292 0x137c16182630546 0x15d41bf838b115e))) (q (q (w 0x23c376821d08f6 0x2e445f88e7118e 0x94e2228271100e 0x49c20987d90ef2) (w 0x9c43b280310226 0x217c113891f104a 0xc000889b0f3a 0x40d44227835a)) (q (w 0x1ac40fc41a98292 0x8f409386cb0ef2 0xaec0d4882504e2 0x43ce83a5044e) (w 0x1e740e281ad0006 0x5c20d4c0030002 0x6a444741ad83ea 0x22ba0d4c0030002))))) (q (q (q (q (w 0x1e444742279402 0x6b43ec40798006 0x1e600180790636 0x147c54481a30a91) (w 0x22dc11381a38606 0x201c0d484b500f2 0x223a03cc0031136 0x136445741ad89aa)) (q (w 0x9c43b28252844f 0x8cc08e87bd083e 0x49c3bc81130fb2 0x226c42f879d038a) (w 0xc03c8825123e 0x1e60d48003035a 0x6a403c84d30f25 0x8f64f586a8835b))) (q (q (w 0x4a4129c4d310ed 0xa0626987f484c7 0x1e40d6860104c5 0x134c44941ad8352) (w 0x12d414081a304c7 0x14b439142819426 0x6b414088088513 0x206a03cc0790352)) (q (w 0x1c241a041a989a6 0x19fc46186570e2a 0x7d40a484850cfa 0x8b405c81e6835b) (w 0xa060fa815f035a 0x223c3ce8233104a 0x223c140879c8537 0x1b4c05b821c8503)))) (q (q (q (w 0x239c45f85dd011e 0xe940af80b90db2 0x1f6455188b704fa 0x9ac20982a31102) (w 0xc416181290226 0x247c41287650ff6 0x223c242829b0502 0x2de403879d077e)) (q (w 0x2e419e84450389 0x74429842ab8f3a 0x1e7430181c483a3 0x5ca16bc0b7115e) (w 0x86420480b9011e 0x6cc44084370fb2 0x47428781290226 0x22dc472890106aa))) (q (q (w 0xa0448f882505ae 0x2de3ce80b70536 0x1e405b84bd111d 0x131c00040b78006) (w 0x2de03c80b702e7 0x1f6433b819d0635 0x57c0fa82ab041a 0x93c03c809b074a)) (q (w 0x9c441282750f7a 0x1e40b98003016e 0x1e626280008007 0x64c13980850511) (w 0x3c00a86b6816f 0x12fc443419d8032 0x14240584281911a 0x137426f885e8513))))))) (q (q (q (q (q (q (w 0xaae29082e28537 0x1fa16bc1ad16cd 0x12f4190407f897a 0x3ae2c380ea85c7) (w 0xfe32a86d3007d 0x6d62e7834f0369 0xb4a105c1430415 0x118c51f42d38176)) (q (w 0xc6e2c48afe8613 0x17a213cc4bd04f1 0x137c155431f87d6 0xc8615487688557) (w 0x2dba1a1c2a50e81 0x13545c04355898e 0x16e23c805a86bf 0x2d6a097c4d9025d))) (q (q (w 0xa9c0e14363854e 0x27e2b7809e8387 0x70212fc2a704bd 0x12f4387416382c6) (w 0x81e25e82068383 0x2df2153c1490681 0x4f404f43418576 0x6b625e81ac813f)) (q (w 0x3aa1b2c587106d 0xaec1dc43678afe 0xdc61fa859c86d3 0x174c2ea85b50511) (w 0x195c15341118222 0xd442e7428992a2 0xe2e554849e86a3 0x12b21d3c27d0e99)))) (q (q (q (w 0x9a43b243b38a26 0x13242dc42698b06 0x26c40a43c382be 0x26c3da43c58f5a) (w 0xfe62bf8ad287e3 0x2c21fdc4c70f29 0xff62c1819f145a 0xffe3fa84b90ff1)) (q (w 0x4fc407851f1419 0x1d2414044018276 0x15c42b185d28503 0x101e26a881a8807) (w 0x198a204c0b711c9 0x22a220cc25104ae 0x133c42a441b88ee 0x11c2214c9a510ba))) (q (q (w 0x14221dc3250652 0xbbe17784b306f6 0x106404880970c31 0x10660fa833486f7) (w 0x532224c2390f41 0x14d458b414d812e 0x70624281490382 0x112e4578603116d)) (q (w 0x112c300860b1165 0x12dc04b82a68897 0x19fc49686570e2a 0x3ca04bc1f50cfa) (w 0xdb42a540f3816e 0x113e3f18470889b 0x3de139808501ed 0x3dc04285090d41))))) (q (q (q (q (w 0x2e41e144538b0a 0x189421284b688c3 0x81c03f870d0cb2 0x57c0fa84bd0292) (w 0x81c4f48334840f 0x14e40e0446783ea 0xe2a0e0c15f040e 0xe2e4da822d0aae)) (q (w 0x2c1a237c23516b9 0x57c36a447188ae 0x1e842ff879a88eb 0x122e19b82b0890f) (w 0x622104c45f0411 0x7020c4c65902be 0x29140c441c1899e 0x2ac43f0445f8292))) (q (q (w 0xe3c1cb800e891b 0x67c39c83fc872f 0x1fd426887e887fb 0xa462298290891f) (w 0xaec4b3855b127d 0x1ae2229c14909aa 0xaec541449587da 0x12762b283d68937)) (q (w 0xeda250c02f0559 0x93416144a592be 0x5643ba44a78546 0x11e430984168957) (w 0x83433985c8897f 0x83612d809b084e 0x8fa275c45115c5 0x223c15d899509aa)))) (q (q (q (w 0xc45a81710ab2 0x1b4c46188fd074a 0x28720b8c7d909d6 0x125a11fc09b1602) (w 0x3e407044ed899e 0x3e6083808b0496 0x6dc0d980890069 0xc1c18582af030e)) (q (w 0x157c1eb804d0a1e 0x41c07c85d30baa 0x63c07040358116 0x1e3a01ac08b006a) (w 0x157c0da40898006 0x120c1ce803507b6 0x2241d68955024a 0x4642d983290252))) (q (q (w 0x4417a40358856 0x92c07c80e107b2 0x41e02682f481f3 0x3e42e9855f0f11) (w 0x13404580c481f3 0x255407c858f0f56 0x464197878f075a 0x4942d980350006)) (q (w 0x175201ac1290856 0x205a045c50904e6 0xb841eb40f98006 0x6d614e85d4831f) (w 0x152a0dbc2bb14bd 0xf8c0c7424b86e6 0xc546418f88b2 0xf5c2bb84b284e7)))))) (q (q (q (q (q (w 0x2bdc4b9429d8b1e 0xc2e2bb83d6860f 0x2012277c58d12c1 0x5417a44f18292) (w 0x15fc59244f586d6 0x13e62af88d889ef 0x1272282c4550069 0x1174062449d8abe)) (q (w 0x147609486fc8a2b 0x2b2a29ac1190189 0x5422c853995aa 0x141418b851d0632) (w 0x14d41ef453b87c6 0x4a429d8013066e 0x256a29ac3e30a0a 0x1e1c3c982870292))) (q (q (w 0x1e8409280df0836 0x10418784a304e2 0xf8c1ca8129015a 0x15cc59a404185ce) (w 0x15fc2c4891b07ba 0xf8c21781290f3a 0x15a441e453b85ce 0x13e449385ce8a83)) (q (w 0x121c29d44f98a82 0x10bc27c85070252 0x1bf402082e707c6 0x312020c1290a6a) (w 0x10602085358012 0x14ee00185fd1169 0xf641ee840d08e5 0x42c1bc807488e7)))) (q (q (q (w 0x163422d88348217 0x151611c882486f3 0xf5a105c2590415 0xf5a12cc56f0af6) (w 0x22e22a4c2af0562 0x155c1b445558e32 0x4fc257455988a6 0x163c172855d8276)) (q (w 0x118c03845978fda 0x166e53f807188d2 0xfac1868b3f0941 0x1286172858f05e6) (w 0x18d21b8c4e306e1 0xb6c19086a3006e 0x1fc0cd817485b7 0x230c39f8659028a))) (q (q (w 0x7ec31a407f8e6e 0x146c5278721045a 0x1a0c39a800105b6 0x20c5bf419b8e7e) (w 0xd5411782290072 0x1a0c0af81630322 0x4ec50440398cb2 0x116c2774083827e)) (q (w 0xb3e16782fc82c7 0x12641ff42db86c2 0xd5604a84e885fb 0x1cd44a881890fe9) (w 0x1ff417e85930e7e 0x1e1408987c485fb 0x146e263859289d3 0x7d411681ad0fe9))))) (q (q (q (q (w 0xd043fa45a182be 0x16922d3c6b70b4b 0x1696001880b083a 0x81a2d4c1290f09) (w 0x2e42d045ab89fa 0xd7c13f86148b43 0x1fa22d6c4c905ae 0x140437b85ad06e2)) (q (w 0x202c349820709fa 0x1be42c483ed080a 0x4c00680170b42 0x13a63c2823909d2) (w 0x3427482fd108d 0xdc217ec013002e 0x181c3f844e98472 0x12322d0c80b0b52))) (q (q (w 0x12363f082710b06 0x202c27485fb1005 0x201c2c08ad7101e 0x1f84119848d0b42) (w 0x1fb42d3878505fa 0x4c00680171572 0x16044058abf084e 0x8cc24685a1100e)) (q (w 0x169e3c282fd0fc2 0x201c55c85a50fd9 0x1e14119848d0b42 0x169c3f882fd0fc2) (w 0x200c2fd880e8b4b 0x1fa41fa84e912b2 0x168440385810b4a 0x1f84119848d1016)))) (q (q (q (w 0x202a17ec78505fa 0x1bf22d0c6090006 0x182440585a589ee 0x182c40385a10df2) (w 0x1686009800d002e 0x12322d3c4e10b39 0x19d22d4c7e10466 0xa260fa866f0512)) (q (w 0x1fc22d6c4d70001 0x3400985a10a3a 0x2534248451d802e 0xef42d0c5570826) (w 0x16e61b4824f0b5f 0x170e2c483e507ad 0x1b722e2c5ff108d 0xf7406284f70bf6))) (q (q (w 0xabc2e183e508ba 0x2d8c2c4851d0562 0x14741938333065a 0x182436e445d8b8a) (w 0x170e22d85c28b8b 0x27fc11c84950b89 0xac415785c31626 0x14741938333065a)) (q (w 0x2c4a24ac45d0dd2 0xccc196845b0c16 0x1174374851d064e 0x3122e1c495108e) (w 0x2c4c36e83e7145e 0xf5c1f0860b0c0a 0x163424a88470b86 0xabc199845d0dd2))))))))) (q (q (q (q (q (q (q (q (w 0x14741588327065a 0x18240948b1288bb 0x2a3400186dd0dfa 0xccc193832d08ba) (w 0xfd44ac445d8a3a 0xb34032898e892b 0xb3622c804c80cb 0x22d2026c4550099)) (q (w 0x15440e345c38006 0x3c22e41c78aa6 0xc6400c85519472 0x96c11f4319872a) (w 0xc20e88b8847f 0x230c1e583b48b8b 0x57c4de43cb91fa 0x119623287aa8bbb))) (q (q (w 0xe2e0af82d10715 0x177e1b9837707b1 0x17862c782eb13a9 0x178e0a4848512cd) (w 0x1a2a22ac4550f55 0x138c47745e985ca 0x15fc44745f387d2 0x184654388dc8c1b)) (q (w 0x3a30ac0bf07b9 0x207218bc31705c2 0x2052314c81b0682 0x1374271881d0682) (w 0x29341d58b268c57 0x13dc3c343ab83fa 0xb7a07cc82701f2 0x13644d4878b00ae)))) (q (q (q (w 0x4a43c342df870a 0x2ccc2b181368c5b 0xb5616a83008c5f 0x1c5c3b386b31421) (w 0xc0628984ad024e 0x7462f781d10545 0x1e1a318c60901f1 0x280c3b14633823a)) (q (w 0x19ec03846358b0a 0x147c38c830309ba 0x18de31688190fc2 0x206231cc3e9163d) (w 0x296231ec62d0c12 0x1ad42f7855b0d06 0x1640fc83010a6e 0x57c0938767070e))) (q (q (w 0x26743c38adf0ac2 0x18dc40e881b080e 0x18cc3d484210b0a 0x18b440c82f701f2) (w 0x18b440c8987104a 0x261a180c82501f2 0xc0440a83e9120e 0x209407c862d1032)) (q (w 0x18a2180c8250306 0x151440c8987026a 0x109c40a87870252 0x18cc3d4882501f2) (w 0x1e1a203c301102e 0x101e412840707ea 0x60c2ce862b1035 0x18cc3d480f90842))))) (q (q (q (q (w 0xc0440b8825080e 0x18c45474183951e 0x60e41281831046 0x20a441285fd01f1) (w 0x169a0c1ca8f0306 0x6a4000430187de 0x2a642cd41a98306 0x66a203c7e10606)) (q (w 0x12b424f8a970072 0x1fc46189510e12 0x164c39f87370e6a 0x204419c881b090a) (w 0x57c17b8533103e 0x20a4203881d098e 0x66e0c181a9102e 0x1b4428982cb1529))) (q (q (w 0x206c0af858d095a 0x131c2c9873512a2 0x1c40c18407103a 0xfac0cd81a9102e) (w 0x1c60d488171052 0xaec0fc81270ecd 0x1cf435989491036 0x20540c184db0b26)) (q (w 0x208c038c78700e2 0xea4255822c8337 0x57c36841a98ab6 0x14de46788c4880f) (w 0x13fa1b5c36f06d6 0x174187436f949e 0x13fe22d87f680bb 0xf44187835306a1)))) (q (q (q (w 0x17c57043518aca 0x18b4305881887a3 0x15162dd80f9104a 0x66a2cdc3251075) (w 0x3e441286010a8a 0x13ba0cdca8f0b76 0x152a277c52508d2 0x3341eb45458bd6)) (q (w 0x163413340cd87c2 0x169e1788b0c84cf 0xda2314c5b71589 0xebc062461d8c3a) (w 0x163422d83d7141e 0xedc19f83428c57 0x117437b433f8772 0x18b628e88028687))) (q (q (w 0x217a318c3a5047d 0x6a113c96b044e 0x1acc5498059024e 0xb2c3f48b4b0e7a) (w 0x147c0418a71096a 0xbf43fc87f50802 0x3400b85db0dfa 0x1474401813f0026)) (q (w 0x200c26f84008037 0x10041ff40838a3a 0x6c3f68001096a 0x21428e88030bb6) (w 0x4fe17a83dc8037 0x274a085c1d70215 0x115c01a43ff846a 0xff609c83fc806b)))))) (q (q (q (q (q (w 0x1852026c3ad0099 0xf8c2f44401875e 0xdae234836a88af 0x14da237c57f08dd) (w 0x7d4153451d88d2 0xa462bf8290854f 0x1fa09dc13b0941 0xaec1e5407f897a)) (q (w 0x128625e85e28797 0x9121c5c4c90715 0x12f422f42458aba 0x62625e818888bf) (w 0x6a21a8c57306a1 0x284c00041a98552 0x1e7c302879a8553 0x11c62db84708a6f))) (q (q (w 0x15763d084c113fd 0x22422f1c8090001 0xc0c52e45e989a6 0x20c25a82630c2b) (w 0x17e42f44263873a 0xaa4000800304c6 0x27e400042638bc6 0x98c39780008bc7)) (q (w 0x18de00188668c67 0x5ba31fca4b02e9 0xed406d806d00d2 0x9ec47e8103020a) (w 0x24c36d86d310a6 0x90447383c709d2 0x49c3b782870172 0x220c21383a510f6)))) (q (q (q (w 0x47409487b10006 0x1bfa034c8a908a2 0x6f2036c0bf0186 0x7c4b340db814a) (w 0x25740bb82890042 0x12140fa815f16ee 0x1c4c3d6401f8292 0x184c2ec8663082e)) (q (w 0x7ec24f82d90c32 0x230c35e87150e12 0x19f433f85170a32 0x2e42288ae50db2) (w 0x4541d587c9050e 0xc1d288610b46 0x57c2b784b5090a 0x166448e859d10aa))) (q (q (w 0xfcc2c8882b10b2 0x8dc2c08ad710c6 0x8dc2cc858710ae 0x40e40a858107e6) (w 0x41644682d71131 0x2d0c1eb839505e9 0x15cc2b483250906 0x5be11b8598822b)) (q (w 0xda2083c1070939 0x13545974237874a 0xeae2ab83ba872b 0x2b320bdca1902f5) (w 0x1e7a07cc0f91226 0x39c49b43bb8252 0x1a0c4a888c881cf 0x57c28d873f0e6a))))) (q (q (q (q (w 0x17a40004417898e 0x28436e449f916a 0x13544484517814a 0x2184274879e8a33) (w 0x22c4448849f09aa 0x176426788908bb3 0x1e7c1d289ce899f 0x1efa2ecc3bb1106)) (q (w 0x5ea086c09b021a 0xc4432b805300c2 0x17d433a84e107ea 0x43449b820f056a) (w 0xb2c4e5853303ea 0x183c2ec898f117e 0x227426783a50f3e 0x4343cf4061893e))) (q (q (w 0x1f6c0fa84b702f7 0x22441dd8883088a 0xb742ac45d980c2 0xd8c12142dd932a) (w 0x24dc16082bf0c36 0x20c40fa83a513d6 0x231c4a1803f05ba 0x17643378677125a)) (q (w 0x110421f88910292 0xe9442488a700c2 0x209c26783bb1106 0x1861608288807f) (w 0x272c0bd8937041e 0x7d40af81ad045a 0x8419f417b874a 0x195c4a18a4d02ee)))) (q (q (q (w 0x19bc33a86771196 0x5940af8937041e 0x16a121c3a503ea 0x16e0bb817503d2) (w 0xb763cf809b1399 0xfc267817b0486 0x44c4e5417b904e 0xe2c1b1c79f067f)) (q (w 0x209c0fa803f02f6 0x209a01fc8270c1e 0x6b4448417b8c1e 0x6844f2443f904e) (w 0xa9a0d0c2bd056e 0x6840bb82430042 0x19bc33a89510cae 0x1e7c0868937041e))) (q (q (w 0x229c21f822d1396 0x5940af84cf1092 0xeec441882703ea 0x90a010c17b074a) (w 0x293404a838b035a 0x57c0bd80210166 0x8641381f5099e 0x110c16589a11171)) (q (w 0x293403783c902ae 0x83c33788cb118e 0x220c1d280b3012a 0x127c26e81f50776) (w 0x10f4221855480df 0x2ce24f83bb1106 0x12bc43085630051 0x1e7c4c782cb0386))))))) (q (q (q (q (q (q (w 0x231c4a183b7082a 0x24dc107866f0cee 0xeec44183a5114e 0x127c26e858703ea) (w 0xa644e806f0166 0x1be413815705ba 0xbec43083f50621 0x195c4c7817700a6)) (q (w 0x19bc33a81cd118e 0x24dc1078029056a 0x1bc19e89cb021a 0xe9424f84dd099e) (w 0x2274059879f03ea 0x209c01f88b10042 0x209c30783bb1106 0xa626e89808043))) (q (q (w 0x127c44e85870042 0x14e20f89cc807f 0x185c02c81270ef5 0x2244430838500a6) (w 0x260407c84e107ee 0x133c1dd8883077e 0x22742c380210406 0x8601f88b1093e)) (q (w 0x124c0ba805b1485 0x8bc0c88663028a 0x7ec34187150c32 0xcf436d86d703fa) (w 0x21244538621117e 0x1b143cc865302be 0x133c3818709074a 0x26c201fc021090a)))) (q (q (q (w 0x22b202dc08f0146 0x6bc06a820100be 0xfc0fe81f680df 0xe944248363067a) (w 0x133c381870902be 0xfe0108891090a 0x2ce16c80bb11ed 0x1e7c01f833f1081)) (q (w 0x57c44884850166 0x861d284cf0042 0x1e7c0108445023d 0x18d2010c3bb1106) (w 0xdec487403f8a3e 0x2fc36e40b392ba 0x158455a40bb8186 0x4362b28b2a81f3))) (q (q (w 0x1acc08fc5f503f1 0xb436e41658e7a 0x64655c88b482f7 0x2b541d7817b0219) (w 0x644439417b87b6 0x101c44e41918042 0x11ec0378af88343 0x8cc06a817b087a)) (q (w 0x4743df841f024e 0x1bd401088730b1a 0x220c2f485930e7a 0x11ea037c1910252) (w 0xf7421e82e715f2 0x145c02d83a311ae 0x4743df841f024e 0x23f401088730b1a))))) (q (q (q (q (w 0x164c39e86f50e6e 0x64409488830bd2 0x2be425881a080b7 0x11ec00282cb154e) (w 0x118c23483dd1122 0x1bc0bd8565087a 0x254437a805b01aa 0x202c2c987350e7a)) (q (w 0x64409382330bd2 0x220c08e87bf083e 0x84439858d0252 0xdfc0bc8af880b7) (w 0x118c234847b000a 0x2a9a002c43d07aa 0xb2c20b889d160e 0x2182037c561093a))) (q (q (w 0x49c3bd85e9023e 0x47e0c881291106 0x15cc10e82970be1 0x5e62c683d704b2) (w 0xb2c17284171139 0x14037811f02f2 0x164c39e86b30dea 0x2b405d80c70192)) (q (w 0x17a4010887300b6 0x107c0c881270466 0x4a4441811d0f7e 0x21840b28592800b) (w 0x84439800507d6 0x644093877b0bd2 0x22e2002c1291106 0x4a444180050c02)))) (q (q (q (w 0x7d425040058322 0x155c4ca405b8136 0x2ee15c842300df 0x209a063c5910305) (w 0x41a08fc63d0336 0x47c41141078aca 0x5961658ac6823f 0x31c412819b16c9)) (q (w 0xcbc314407180e2 0x1c6038811e818f 0xc5a08fc375073d 0x1d941614179866e) (w 0x1bba0bdc2710b06 0x219c23d81410796 0x3441c384c90432 0xd94237885110d2))) (q (q (w 0x104c300887109d2 0x44c55188750062 0xa8c17c812910ca 0x1fb40bd81270eda) (w 0x18fa0c1c23304e2 0x5660ac86830cb2 0x93c0cdc09b1689 0x96c5a241a18f5e)) (q (w 0x53c03841af8136 0x7de18385928387 0x219a0fdc1830f1d 0x1cd4461895108be) (w 0x1c42c9873f0e6e 0x2a2443484c703f6 0x7f6094878e83f7 0x1c419181a111c9)))))) (q (q (q (q (q (w 0x21ac0c441a191d6 0x83c5448868841f 0x3dc2ea8509010a 0x18944a881a10abe) (w 0x1fb42c9873f0e6a 0x686475886700e2 0x12d425c81a310d1 0x21d43f688670342)) (q (w 0x6860fe88650c02 0xa3c2e6844d1465 0x3cc28f8303160e 0x117a079c5b11512) (w 0x1cdc39a88c312a2 0x1c40d1c5930e7e 0x3cc43484b914c2 0x219430088750342))) (q (q (w 0x7ea079c7ed03fa 0x21d40798509010a 0x7f43f688650c02 0x252c3c740f390ce) (w 0x3cc437860b0343 0xe7426f861481e7 0x794031865a83f7 0x230c2808b7b028a)) (q (w 0x21cc30381a080c7 0x9c403840f381e6 0x1341668014828b 0x162c2db85f0809b) (w 0x7962348a288343 0x8e4459837110c5 0x1f5c1b887c883fb 0xecc124420f8472)))) (q (q (q (w 0x5b412f42438b0a 0xd844f68063138a 0x1dac25a81bb090a 0x24c57e814f08f6) (w 0xa8c3d683c5024e 0x215415f8243023a 0x1c5437685fd03fa 0x2e41e386d7118e)) (q (w 0x21643f484790472 0x83c22283b5004e 0x107447e83b70226 0x21741d280030042) (w 0x164446f893b07ea 0x8411f833a8127 0x164449d83a50006 0x53e03881f507ea))) (q (q (w 0x24c2b58063074d 0xf1c36d86d304f6 0x83c3d684450172 0x49c089811d0ed6) (w 0xe9442c88df08f2 0x164449d80030042 0x137442b8485096a 0x217442a814f1302)) (q (w 0x17f40fe406387ea 0xc01080630b0a 0x18e2c888df1276 0x4744b980970f59) (w 0x7c12782a304fa 0x24e0af8b7903be 0x11bc43085fd10a5 0x215c094809300e2))))) (q (q (q (q (w 0x167442a84b513e2 0x19e414440938472 0xf1412d805b0422 0x21840fa81490f5a) (w 0x1ae42c08921023a 0x215404981fd11d2 0x164442e89f110ae 0x62a049c0630472)) (q (w 0xddc0e88531023a 0x41413e8b6d0be2 0x160425a84e100e2 0x1ae44ac859d0ac2) (w 0x13a403182390b0a 0x25c4b9414f8126 0xa8c08e827d0f76 0x7c5bc824f03be))) (q (q (w 0x1384446889902be 0x13a411c859d096a 0x24c031814f03fa 0x101413887ee803f) (w 0x62e2fe887e82db 0x1c40b688b10252 0x13a40318239003e 0x7e0a781fd0126)) (q (w 0x1e42031c02110e5 0x158c0ea40938bfa 0x138417480eb05ca 0x31a075c58907de) (w 0x184250414f88c6 0x722030c1f5096e 0x56435f41bb88da 0x2e419a868f0b82)))) (q (q (q (w 0x140404e822d0512 0x81c03081ad05ae 0x5240af8485097a 0x8320e4c1f5074a) (w 0x15c45b641d589f6 0x4d409b851f0532 0x7f62b18042826f 0x4d43c981c90f29)) (q (w 0x22401085fd0f42 0x241c1f488e30f1e 0x7263c687970b22 0x11143ca815f0679) (w 0x1e443c0803f0172 0x8fc3bf8125021e 0xfe27183a503ea 0x118c27d82550ab9))) (q (q (w 0x1e4c3ca85f1040e 0xfa431c862f0ac2 0x83627187a10b0a 0x1e3c044803f0041) (w 0x1dfa01fc7a1041a 0x24c0928aed03aa 0x168c0fa84e30127 0x7241508299007e)) (q (w 0x1e7a0eac01f0f1a 0x7c1df81d50112 0x1e7c2d1809283ab 0xfc0ea878f0be6) (w 0x724150829903ea 0xfe00f878d09c6 0x238c3d085fd0041 0x241c57e878f0112)))))))) (q (q (q (q (q (q (w 0x16443c684e31382 0x7c01f8071046a 0x10c2b188f0807f 0xfc3cd404387d2) (w 0x2a9c4574093803e 0x1741a141c98126 0x1761f582f305ca 0x28e418b85df0a39)) (q (w 0x118c3d541d58c5a 0xa04082420d8b1a 0x21bc42e82e504fa 0x24c45781c90006) (w 0x22341408610841f 0x83c4db85131132 0x112c2c682cb05ca 0x22bc0e4800310de))) (q (q (w 0x13e2107c85d0126 0xf62108c34d069e 0x10041e8821106a2 0x8340ea820f07ba) (w 0x16343cd83eb0c5a 0xc437885d0896 0x66a0eac0930392 0x93c3dd820f8c4a)) (q (w 0x164c2ea8b110e7e 0xc3c25a834d069e 0x412108c2c50696 0x223413e852b0e92) (w 0x84451c803b0a3a 0x21bc2c683eb1476 0x2b1201dc05f0006 0xec17282e107aa)))) (q (q (q (w 0x75406180bf0686 0x21bc225858d0b62 0x24c45781c90006 0x21ba01dc79b10ba) (w 0x4a43cd41058552 0xee01d887f0393 0x4160498105115d 0x2c400d89910499)) (q (w 0x24941128a6083ab 0xf642a08aa70896 0xd0c1f582e70186 0x1c445780a50142) (w 0x862108c11d10fe 0x23ac10882259026 0x112c2c182711202 0x8cc43f88af154e))) (q (q (w 0x894475421180e2 0x1e6a112c2711202 0xec0e481050422 0xba01dc85d0126) (w 0xdf2017c4df05ca 0x1e3a082c2e108b2 0x137c2cb421184c6 0x926002879e8487)) (q (w 0x21a212ac15101b5 0xc432425f8006 0xa061f2850484c7 0x1e0a15bc3bb1105) (w 0x27bc3ad41fd83fa 0x1eba15cc1490e52 0x1bc56c42bd8006 0x250c33a89ef083a))))) (q (q (q (q (w 0x46c3bd406f8cee 0x155c073411b80b2 0xeac4c140e788a6 0x1d6c10989ef0cee) (w 0x109c0a4825b0136 0x13540a480e68427 0xbac05540e78576 0x160414240ab8a42)) (q (w 0x269c0104285846a 0xa141f988850006 0x161c014428590ea 0xa163d082850053) (w 0xafe0fa84b71125 0xb3600188d50041 0xafc33b8943130a 0xa14038887509c2))) (q (q (w 0x39c44942bf8f42 0xa1403882bf10c6 0x82c0ac865e857f 0x265403783cd0d9e) (w 0x224c0fa84d50292 0x11e443182d306aa 0xe9400180211156 0xafc142807103ea)) (q (w 0xea16cc8750b8a 0x11244f882dd8c12 0xb641fa82f70042 0xb6643a80030f42) (w 0x27c438681231165 0xf3432f844902b2 0x5240fa88ab0416 0x13cc03286ba85c3)))) (q (q (q (w 0x1ac44f789430176 0x19bc33a8677118e 0x189c1aa84d505c2 0xcc443182d31126) (w 0xafc16c888507e6 0xa1403881f50f42 0x21d40018021074a 0xd72032c8ab08f2)) (q (w 0x218c15d87a10426 0x13dc3d040bb9126 0x2ee03280bb1172 0x2ec0388ab900c9) (w 0x10e03280430f42 0x52425b8b190245 0x2ee26681d280cb 0x2ae403882b9129d))) (q (q (w 0x214c43f82bb09fa 0x8e44f881fd10ee 0x74e06183428247 0x270c25a81290245) (w 0x15c1aa81e28247 0xf3425589bf12ee 0x1c3432c86250416 0x1942768095013a)) (q (w 0xaec0fa847909fa 0x2aba032c4d50292 0x1e4c15d81e38426 0xffc07580710f1a) (w 0x1e42075c1230f22 0x3ac1f6812387ca 0x4d4034804281d7 0x49c3b742858472)))))) (q (q (q (q (w 0x109c30f86ad025e 0x13f415d84d5129e 0x21943c8828510fe 0x21dc2c888e301d6) (w 0x1c40328852850b 0x16642ce858109c2 0xa144f8887710fe 0x161c3c8887b0472)) (q (w 0x1e5c032878c850b 0x16642c080710252 0xae614285870602 0x7d41d2823f155d) (w 0x8e411a878f00e2 0x3ae14280eb0572 0x24c15d823903c5 0x78c4f881c883c7))) (q (q (w 0x72456780708393 0x3ae142858701d6 0x2604038834701cd 0x7261f9858709ba) (w 0x1ab4097812b0ebd 0x4943bf84270c3e 0x13540e4879b09fa 0x3ac1f988e30576)) (q (w 0xa12075c2850b22 0x98a075c0eb068a 0x132a0c2c18509ee 0x285406f83950ce2) (w 0x1e3409581251072 0xf94599879300e2 0xd9c2bf808907fe 0x3ac15b81850f22)))) (q (q (q (w 0x16040b740eb8b0e 0x6160e9884482df 0x6160c280bf1089 0x7260fc83cb0d59) (w 0x1c20e9c0c108d5 0x4743dd41e38fca 0x24c44682bb0426 0x161c0b780710c12)) (q (w 0x8e41f689f1050b 0x13dc02942b981d6 0x1e2c08d87be80a7 0xf2c07386ad0136) (w 0x22440a488610bea 0x1464458807100a6 0x27c415c88610322 0x164427b83ed03fa))) (q (w 0x39a029c23901d6 0x49c3b6411b8136 0x107c05d86ad025e 0xaf408d807104e2) (w 0x219c43782bb023a 0x2ce400183651276 0x3ac2c3859100c6 0x31c0530472)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8121024599),(1,2072663),(2,138550613057660),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,140200551743609),(15,136899466231880),(16,16912449623),(18,1035947774888738918),(20,136905372786869),(21,846777897163235461),(23,72846304000439192561197189),(24,1139531664621764789),(26,1148557008301678808),(27,1860040527677186086),(28,39555880058372044848439827320181399053591023837188),(29,16107044936),(31,136905371811912),(32,5152358504997413048686683689771154),(33,139654688727166),(38,74357239914028594649202823),(41,136904701567129),(45,463926291520200733),(46,594281042256102087718092349572),(48,56631627259924),(49,136904701059196),(50,4612194983466175635509),(52,1121480428378390615),(53,389300641935207681905832873525591345864708),(54,8265109703064537825376),(55,93394131719678424227848228),(56,1474612),(59,84119082410005),(60,66527366406217),(62,10267901980),(63,1697913691145871398),(64,1112492474403037332),(65,127007083225214),(66,140200551743650),(68,16980295832),(69,139104395952301),(73,16711024712),(75,1400676115739484189),(79,77077913330979720920457388),(84,98966516727957),(85,8892375605649576943782),(88,102266259734690),(89,762603103169222970812085280774),(91,1148557008704086178),(99,9408947495057036656859),(102,9076798001593970114713),(107,13134550211474074664996),(109,846776246755074181),(110,77078319244940824859238572),(111,98966516727829),(115,55530236583956),(116,1148550411634589855),(117,16711999584),(118,10268475488),(121,14362288214),(123,9408979023553701060770),(124,1130504673687797908),(125,140204712566936),(128,140202632265839),(129,9187491968584946090036),(130,71939388270291888180371598),(131,609140554521360683072675758280),(133,122608365469839),(134,950360688592978068),(136,76473561187221733714968733),(138,621515421257923492424256774349),(143,126457260597391),(145,1121515618656518240),(152,9334597492382785675317),(153,9408965512753544028359),(154,1148554810352263352),(155,140204444623079),(157,574474001627545014367587459225),(159,4990042280206309504228332823298182),(162,16980090932),(166,11363649242107862032389),(167,9408947495057036632279),(169,11544076420),(170,12080947332),(172,1950115816611897380),(173,1612349146718330950),(177,1148557009174143191),(178,9408852905719623761991),(180,12819161239),(181,15436406918),(182,9335174029560140726453),(183,1121531561642467481),(184,9150296699128104280137),(185,8121016407),(188,8043748803320638677191),(189,9335137969974447317154),(190,136349710483484),(191,1148555360108077246),(192,74357830281905344559308966),(193,9335137986467121537110),(194,594281042514392541241344729220),(196,15976492714780099649589),(197,1080987064395079792),(198,1139548161256030396),(199,9076811512392852299977),(201,139100905914530),(203,188022998622239),(204,9408956492908697215096),(205,169328817643549),(206,981897982156275784),(207,1139514621721690274),(208,1148544913472446654),(209,544992736429514805),(212,93695662103708045326598148),(214,170980971159605),(215,169333179719709),(218,139104060407993),(219,13134568226422474448969),(221,1148555360644817055),(222,846776246755074196),(223,103669226418648076113223748),(224,62129320009781),(225,103915527094324),(226,136349710483552),(227,4538385488073689104457),(228,257522057127387088167788380177),(229,1117024657507024993),(230,1121523314164293729),(231,8892402629995650343087),(232,5172633493308612027640250214351032),(233,7969961827575153287321),(234,631406246116890438914400272505),(240,1148557009912398008),(241,7221379674953011121648741946785844),(242,9408956492909435781240),(243,136349710483486),(245,33853833920188962826453008),(251,544992733677658150),(252,12101532540045925842961),(253,9408924972110761762978),(259,59380540940341),(260,1148557008704381135),(261,1387177408264028205),(262,1148538315999994006),(263,238048294379549),(264,1013427577392660601),(265,4612140922126490574877),(268,846777897163456660),(273,1008928926910218396),(274,77078356151944169743884436),(275,136355549610089),(283,1531279404482240532),(286,1472713365590810630),(287,562995036955230237),(288,1135039062526124128),(289,1085494517279514710),(290,5132058769976568396451934513971388),(291,8523368657784919367830),(292,16912916604),(293,8892393607403165769904),(297,123153423343712),(298,846776247359053957),(300,999917878962077875),(302,85772108537949),(303,139103657705574),(305,139103255052384),(307,9408924967162288111778),(308,139100771778741),(309,77078356160951918754439330),(313,1139530566855147724),(315,1148557009375109293),(316,1603338098971279413),(317,3547423),(320,1139547610023682263),(322,75264487748616318157299809),(324,1391668916484743172),(328,77078356174465470240850082),(329,140203706269886),(333,1085495618804056136),(334,71939609662750368669941926),(339,13209201878897367883780),(340,16107118679),(341,9076883578784056991945),(342,887298196832829572),(343,896305396087570564),(344,950348591616016516),(345,124804368744580),(347,16912449632),(353,132503634845858),(355,13423386756),(356,8744801644813093511366),(358,186923486994452),(359,99135754595081671299113028),(362,99135754595077822269685767),(363,468430992873865269),(365,886464203882927368394676707396),(366,131949784735816),(367,54504960172517621447189610783989899332),(369,572013784303312916),(375,609136323133350497794323972231),(377,1040449724912705683),(378,1035941177416278150),(380,9408979020801566482594),(382,1335399),(383,27808245658989524815085576),(385,1148550411634221218),(388,1148538315932745878),(389,9076820523440800456902),(395,8043748802220925706402),(396,8855450585157538005193),(397,1139547610023649464),(398,9408947495606993428642),(399,8191322753158112985223),(400,3911083585281550499844),(401,1148557009576755357),(403,923326993851793540),(405,1400675013476393010),(406,932334193106534532),(409,986377388634980484),(410,1387164214594281522),(411,119860593524899),(416,463926293131092041),(417,131951194325124),(420,129661279064764051601522700),(421,8560262140434176327816),(430,139648245415964),(431,1603338098971320373),(436,1531279404146696212),(437,1148536666665394383),(439,108210298305266003730644999),(444,1148557008301646014),(452,1080973871933423697),(453,463918595274326038),(459,1085487370991116421),(477,16913277052),(481,3800421137436625059862),(485,15385052987366524395556),(488,7785431311701242953865),(492,999917878962077846),(495,1013428127551529110),(504,1035913683047718933),(508,1148557009912398040),(509,126454038732905),(510,1139531664151920805),(511,136904298913973),(513,139103456428220),(516,9408979022453518598306),(524,169331569164341),(525,1843230),(530,1333122666856620037),(532,16107765865),(537,1139532215585317016),(540,138553499295900),(541,1008928926440464542),(549,139654621692001),(551,347128062080528114399027715335780220403870),(554,9076811514592278274198),(555,8892371098751414640836),(558,80273342496881),(560,3800421137436625059871),(562,9076784491345179041942),(563,93096623288861797659746357),(568,1148550411634614491),(569,5152341173534668555024111376777366),(570,1612345298226176073),(572,67),(575,20871848040),(579,139654084100217),(580,1884387),(581,65894242622850078675615876),(582,139100570279988),(583,109962102513769),(586,9408961008052995555481),(589,1603340298196131913),(590,1103503968993730758),(593,139101979844796),(594,12545173129389287055380),(595,619042864433931444763929886874),(597,32038969451238373051219972),(598,196819964190821),(600,9408924972109419585698),(603,1387164214124494868),(607,37782842991578435641458692),(608,9408924972659309617328),(613,169331569106964),(628,136905372541081),(629,188025011888159),(631,1148557009375387855),(632,463926291520200712),(634,8486484173537817460935),(635,139104932782233),(639,77078356133924276428005582),(641,13429788193594314162220),(642,1139534415481471191),(647,131957301805228),(648,138554371571884),(650,68010305569537258440245382),(653,25233924199),(666,711652314142883973),(667,138554572472441),(668,4503229787095079687060865711923332),(669,1116962534630105175),(672,1130522268155822230),(674,77077913394048259457540272),(676,609133602681357510002217107588),(680,8855419053362740609158),(694,134702322122872),(717,1144037465621373086),(718,136904768684216),(719,10268442654),(720,881489779465725582631093559364),(722,9335174015811547349124),(723,8523368657784918950023),(724,139099160911924),(725,563012082741321781),(726,8121098327),(727,7221379694598203264339055108194324),(732,7221379694595104197808478851932180),(735,8523364151435908554902),(737,136347764326487),(739,881451090740431394915691765796),(746,139104060407996),(747,9335178535356911689821),(750,170431214952470),(751,1076479072627450006),(752,8523409190731657134287),(753,126457259958359),(761,1139547611097391305),(774,139104663568484),(780,1823994134176776196),(782,881516070650823149020772859924),(783,15385071003414905454660),(784,463922444504735766),(785,1080981566702493782),(786,3547445),(787,139651399532613),(789,631417430082859085714297127046),(791,1148554810352263384),(792,562997785734299677),(793,15100485719),(795,16980295780),(800,3514653),(803,8892371098750474723463),(812,3547433),(817,1819512527466643500),(829,1085498367650930864),(832,139104395829405),(833,3547447),(838,3350845),(841,80273342496868),(855,3449161),(856,3481929),(857,3514697),(859,900800198816596040),(868,3449173),(870,4612140927074628444189),(874,13208332683068834390054),(878,1134987379439861884),(884,1143994578694602878),(892,963850593599782998),(894,83572682702980),(895,1008886589873487968),(899,3449189),(908,9408961006405741690977),(917,1860053722890649650),(918,15385052987364913676341),(919,13422764137),(920,1117012568181407864),(931,1144024264971591785),(938,83571340443700),(939,9002857885867424759941),(965,99136086640987943144554504),(981,9076798003793396162710),(1011,544994935452770340),(1013,1148557009576632508),(1019,77078356133924276226678990),(1021,1139546508028739765),(1028,15436030057),(1030,4503229787095005882048728666259588),(1046,1032498819066746064676133240900),(1052,109961364504585),(1058,69823657410009289765077124),(1059,1116972980930379896),(1061,3800484182883270164497),(1108,786462),(1117,12618036868861838114889),(1121,3416421),(1123,3383639),(1125,3383607),(1127,140203706269907),(1128,170428463489046),(1129,1396163717401845791),(1134,13208364209916567396422),(1136,1531292598621413396),(1139,423388948346355732),(1141,140204712886453),(1145,977365238222078024),(1150,3416405),(1151,1855536379099578448),(1152,1148557009576886460),(1153,8191327264457543041159),(1158,4685909894469454970900),(1159,169328347742228),(1160,136905774579798),(1162,139104060145843),(1165,1121530462735098040),(1169,7933005284632488460420),(1170,139104999932085),(1172,3088693),(1174,3416373),(1175,1139543211641512124),(1176,1139543210634739869),(1180,977391630326628438),(1181,977365239832690760),(1185,3514709),(1187,138548666441821),(1189,117658012614742),(1191,10268442652),(1192,3383655),(1193,2941285),(1195,9335065933273479381197),(1196,1148554810553467064),(1198,169328817643556),(1200,1148557009711120606),(1205,131954818097257),(1207,10201145413),(1208,12581147876616525348872),(1209,170428463489062),(1211,10920940921526195453990),(1216,136905708339381),(1220,131951596920929),(1221,11678310551),(1226,1531279404817858633),(1227,103366442475687),(1228,1697907640610619412),(1231,13423386789),(1233,108210298332288151586324518),(1238,139653010104420),(1243,1148557009711120574),(1246,170427859386390),(1248,1121514518205628597),(1251,1134992876326625373),(1259,9408924972109151125670),(1260,9076811512392852226198),(1263,544992732738011144),(1270,1612345848116297798),(1271,3481957),(1272,1121528813870317752),(1274,102768029566522674045927492),(1276,126457259958377),(1277,136347495505989),(1278,841874186793285181288087486546),(1279,119860593524888),(1282,9408911461310067622054),(1285,9408965512751396298927),(1288,12101532530700077006865),(1293,77078097884006443725979810),(1295,186926976614468),(1296,1148557007630352543),(1297,1148557008100319422),(1298,119860593524836),(1299,131957301944492),(1301,631425893744318622573121732728),(1303,140204712845471),(1307,12618036865013211799574),(1309,1148538315999994054),(1310,9408979022452847386812),(1315,130881457452319483045068838),(1320,126454105686112),(1323,4464580490780049965076),(1330,1139531664151838868),(1333,1135030259923492960),(1335,1148550411634589886),(1336,9408924972110828986569),(1339,1139543212782035076),(1340,139646097719393),(1344,1144024264635850824),(1346,74357719596934552016502918),(1347,24093073512),(1348,1148557009375518910),(1355,196819494412367),(1359,72846304000439192561197192),(1360,9150670547930928717944),(1361,1144031963700273247),(1362,12544200338675702603813),(1363,138554572218465),(1364,2941239),(1367,15100739612),(1371,981897982155816976),(1372,136903627546777),(1374,1873550777609060432),(1376,9408961008054606307512),(1377,26296571781038489540403204),(1379,9408852905719624155286),(1384,9408965512754818957487),(1387,9408961008054606168217),(1388,13134550210374361751588),(1389,77078097884011393944461510),(1390,1076486768202145926),(1396,9371954918371362455710),(1398,8892393620598513279152),(1400,1531279404817784852),(1402,262463237744553761983627837444),(1406,140204444549301),(1409,1148550411030347951),(1410,136905774579814),(1411,1148555360108077278),(1412,25233924169),(1413,119857170555026),(1415,27918278760),(1416,139104060407965),(1417,1008926177124515936),(1418,8560329705974398500998),(1420,2924853),(1422,9187325324955051303060),(1425,1121499673456427156),(1426,136905573982361),(1428,1121530463204991192),(1435,12550709380),(1436,1139547611432943769),(1437,1697914236673753096),(1438,1121530463204942039),(1439,9076770979996205637767),(1440,423386197084389398),(1441,1130525566757953671),(1443,968373436022988947),(1444,9408852908468806017232),(1445,25233924197),(1448,140201759989950),(1449,65289669010057028514816133),(1450,8781695141207319584934),(1452,9076798003793396162695),(1455,131951596871777),(1456,544996035031523350),(1459,170431215026229),(1460,544992736429195317),(1465,1148555359906750654),(1467,1337638915230441525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754818 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac02980290c45 0x2ee2fe80428053 0x194437811b826a 0x21ac014807110ce) (w 0xa6029823901d6 0x14e11c811b01d5 0x1ac40fc81270eed 0x10a415d83b50d96)) (q (w 0x3ac446841d074a 0x1824029802907ea 0x24a014c06301d6 0x18c07580290c12) (w 0x27c414280ea8053 0xa603180290472 0x10c31786090f35 0xc1fb879f0bfa))) (q (q (w 0xa40758477077e 0x1824075405385ee 0x10a031c0290f36 0x15fc3c284090c06) (w 0x1e6c03180eb0f3e 0x8f416f40658052 0x10cc3c5835b00ae 0x39c1e580df0d5a)) (q (w 0x136423c82030292 0x1d5208dc4130576 0x1e7c032811b0c06 0x14c075849900c6) (w 0xa43c980290f36 0x100c0e6818080c7 0x15fc13a82450222 0x10a032c4dd0b0e)))) (q (q (q (w 0x1943cf85fd026e 0x1e143c980e701be 0x13742c3898100e2 0x10e075802900c6) (w 0x1c6433d84630869 0x137423b851f0606 0x3ac3c2879f0176 0xa403180530f1e)) (q (w 0xe4c2a640538086 0x7e4290875f03e2 0xf2c06f86ad0866 0x13540a480e70576) (w 0x10c20980530f26 0x18c26e898100e2 0x10e01480eb0b0e 0xc59483e90f1d))) (q (q (w 0x10c3c684e10afe 0x18243cf40538052 0x10c049805300c7 0x1c2014c0eb0052) (w 0x3c2454043963a 0x6400a855080a7 0x14ac234896080cb 0x14e00a80528177)) (q (w 0x177a075cafd00e1 0x42627f81630212 0x158424e8133020d 0x82088c45b020f) (w 0x1c208dc00311c2 0x8d4038412f84de 0x4d63ab80708267 0x17ba09bc4df16a9))))) (q (q (q (q (w 0x1c20c0c527039e 0x80403840a38146 0x73611980708323 0x1c20a8c15100e1) (w 0x87c03841cf8436 0x7f610e807083e3 0x1c2100c26500e1 0x884038421b84da)) (q (w 0x86610c8070843b 0x1c2050c0a100e1 0x160403840a5814a 0x8862c18070843f) (w 0x1c210ac21500e1 0x80c0aa41ff83fe 0x85e10b807082ab 0x1c2119c56d00e1))) (q (q (w 0x27d4038402b8056 0x67e0cf8070846b 0x1c211ec9fd00e1 0x9dc0384245905a) (w 0x9b6475807084cb 0x1c2137ca6500e1 0x1fec038426b84d6 0xc6018807084e3)) (q (w 0x1c213bc2f900e1 0x249403842859646 0xaf65a380708573 0x1c215fcab900e1) (w 0x80c05442d39382 0x3ee07d80708153 0x37a04fc09f00e1 0x20403840df8406)))) (q (q (q (w 0x80e13480708103 0x1c2134c3fd00e1 0xffc03841bd837a 0x16002807085b3) (w 0x1c207cc0f900e1 0x36c038410d821a 0x926124807081b7 0x1c20c1c18300e1)) (q (w 0x5ec038425584aa 0x896112807082f7 0x1c20b6c16d00e1 0x2604038416f82de) (w 0x22dc0b8885e80e3 0xa0c331417190e2 0x186431d80bd04fe 0x2429c4007800e))) (q (q (w 0xc94084845b0c56 0xf8c27f8373071a 0xc6205ec37902c6 0x4943de4109871a) (w 0xa3414f81dc84ff 0xa6c550830c83bb 0x2d4c02e428390be 0xd3c2ea405d85ca)) (q (w 0xdac05b8731069a 0x201c304844b116a 0x2dc2ea42df915e 0x17da170c807116a) (w 0xf64295829d02d2 0xb942c783d70ae6 0x11540bc83dc82d3 0xf8c0c7804d018a)))))) (q (q (q (q (q (w 0x10ac217831682f3 0x1cfc5238734831f 0xf7c1d78040853b 0xf8c09482090bc2) (w 0xba649484188083 0x16342db84630bd9 0x15ec0c8817885f3 0xc01041798ade)) (q (w 0x157c2b781f08043 0x8a41b7800685f7 0xc062ad83a9045a 0x56a14ec15f0539) (w 0xa744a8827d0202 0x23c0f841018e6a 0x24b447e84a4860f 0x3fe07f8972861b))) (q (q (w 0x8c06c84ab0352 0x26c07a80f1034e 0xea40cd86770c82 0x57405a822c8047) (w 0x172401183bc81b3 0xc3433e823f0aa6 0x250c0fa84270136 0x66c31287530cee)) (q (w 0x7d407f822c8047 0x230c2e383ca81eb 0x1a3438f40ff8576 0x1e3a0aec50304c2) (w 0x7b415141a78472 0x8b623b894a8353 0x60c5b3809710cd 0x1ebc438802910d2)))) (q (q (q (w 0x2194301886f023a 0x139204bc287045a 0x69c59c81e11272 0x21c443a89110052) (w 0xa420c1c873012e 0x21d44888183034e 0x21c43f68873012e 0x86c14b809e812f)) (q (w 0x87c12281f1087a 0xd7c0a0847b011e 0x230c1e586f315e2 0x284435686b111fa) (w 0x219c26483870576 0xa44348533007e 0x1db420e8623034e 0x21c41168865024e))) (q (q (w 0x17f404b409f812e 0x8b4432809f10ea 0x25c08987ca812f 0x9e401382a6812f) (w 0xc1a013c1f5096e 0x23f41e58af10282 0x60e0798096813f 0x17e444241a78f1e)) (q (w 0x181c45c41e19106 0x170a0f0c1e10c02 0x42424141f18c12 0x120c08a84f48213) (w 0xf2a08ac57307ae 0x422116c8fd154a 0xd61f1845b006a 0xdc01e80af15e9))))) (q (q (q (q (w 0x1fc11780390602 0xb042428a97053a 0x1e543c9828702be 0x1cd434189510f2e) (w 0x115c40485930e7e 0xad417b85ff0076 0x1e3201bc3bf054a 0x106c01b803992de)) (q (w 0x164c494890e806f 0x10bc295806480ff 0xd601a8163017a 0xe74277895713fd) (w 0xf8c22d8505006a 0x4a404440358252 0x1e8201ac035017b 0x1e4a01ac0350252))) (q (q (w 0x4a409280df00c2 0x58e243879c8213 0xd42ed810905b2 0x24ba084c0bd0252) (w 0xf8c2828317031e 0x15cc23e83d6831f 0x9862e885d50ad2 0x2c04381530439)) (q (w 0xf7c0828047018a 0xb244ff81790a7a 0x63c13085090a0e 0xfec16b81450442) (w 0x17cc1ce879d0f26 0x14143c284990212 0x22a4143811907c6 0xd423b80bd0252)))) (q (q (q (w 0x2bb414f84a2808f 0x121c26f84570a0e 0xa4020879d13fe 0x141408c80470f2a) (w 0x176c05e812907c6 0x2c29a4035806a 0x11e14388a88083 0x49406f80370771)) (q (w 0xbac1f040378746 0xdc5b387950b1e 0x11dc02388d1015a 0x1cfc341808908b2) (w 0xde094873711fa 0x8243ca80270f25 0x196409480370f42 0x1cdc461873f0c4a))) (q (q (w 0x66a01bc73512a2 0xaec3bf80df0b72 0xde01b8592808f 0x1e3401b84d10f25) (w 0x13c201bc0350252 0x4ac41c87930576 0x1e343ce80290f2a 0xde0948037006a)) (q (w 0x41601a81290f19 0x2cf4447410989b6 0x41425a84d50c1a 0x135431b41098212) (w 0x1e72082c1050212 0xdc4ff41098252 0x10bc28381b4806f 0x42418d8281006e))))))) (q (q (q (q (q (q (w 0x222201bc0bd0252 0x11a05ec8590936 0xd43c68793024a 0x230c47e873f0c4a) (w 0x11e08285930e6e 0x165201bc129006e 0xa42bf858909ca 0xdc01a879d07ca)) (q (w 0xde0948089008e 0x15a422c85e10229 0x4a40b140478ae6 0x1502082c03704da) (w 0xcdc15785490a2a 0x141c026800f0032 0x15a42b98047020a 0x51401a82b90baa))) (q (q (w 0x141401b82d90252 0x4a422c89fe808f 0x136023842f0a0a 0x6419b80c51019) (w 0x872082c015001e 0xcb4053813d0272 0x4f6273854c822b 0x29dc2e841638bbe)) (q (w 0x172c12583d682f3 0x87415081790ad2 0xebc110814503fa 0xa84138418f8322) (w 0x21c0a283db02c6 0xb641d785e1031e 0x1340828391006e 0x4a42828047085e)))) (q (q (q (w 0x5e410e4087806a 0x4545a182ed04b2 0x8840a28087014e 0x1340828431006e) (w 0x4a42828047085e 0xa840bd4087806a 0xf642ef82eb027a 0xe44043800d0082)) (q (w 0x4a401a804d020a 0x10bc282803705b2 0xc12020c119008e 0x20e43c6838912de) (w 0x1e742c9873d0d66 0xb640948035044e 0x106020812b006e 0xdc09482d90f39))) (q (q (w 0x1362408040808f 0x12441378557143d 0x289400782bb02a6 0xae42d9808b0a0e) (w 0x121c0a285d509f6 0xdc026826d0252 0x164c39b88c311fa 0x2762043c04709b6)) (q (w 0x153406284e705d6 0x14a400580090232 0x143c0a983910586 0x9a40d98139064a) (w 0x4a401a808f04de 0x15a40a285d505b2 0x13415c85b50ae6 0x1872043c087006e))))) (q (q (q (q (w 0x230c04387930072 0x136c2c9873711fa 0x13ec02380350252 0xdc0a2804d0baa) (w 0x22409480350f1a 0x168411a40358252 0x230c47e82bb048a 0x217c49d8902806f)) (q (w 0x174a01cc0c3077e 0x82023c5d1144e 0x3fc396404d8bfa 0x22625d81b6810f) (w 0x271a053c41f0efd 0xa244ae4105883a 0xc941978436822b 0x4f604b878e8257))) (q (q (w 0xc3439b41638b22 0x63e302887e82f3 0x6d62f7819b8a4e 0x220400285f9110a) (w 0x5140e18297057e 0xcc10c80f905f6 0x6de05281cd001a 0x17e4104c2bf1101)) (q (w 0x94c23f822a843b 0x13dc0fe888103e6 0x8740028221028a 0x2b408987cd050e) (w 0x8d605281cd01aa 0x896110826b0449 0x1cda125c397061d 0x214c130c5930796)))) (q (q (q (w 0x99c1ea84630496 0x34129860510fe 0x5460a0815110ee 0x70c14b858d0369) (w 0x22040a8821901f2 0x8940028427057e 0x6dc11a88850b1a 0x73406a894f001a)) (q (w 0x3241ee4151814a 0x17bc297852d05ea 0x1410e8885010a 0xbec0a2821b0386) (w 0xac02f810d01f2 0x340e68151005a 0xf2c43b4151814a 0x149c2f780f90282))) (q (q (w 0x164c39b860510fe 0x220405281cd09b6 0x2140e1858d07da 0x1ec4213800d0436) (w 0x2d2a0dbc005025e 0x109c13042358e6e 0x50443b8253129e 0x29400281b7037a)) (q (w 0x163411283ed1102 0x6de052800d039a 0x230c12285d7092d 0x94c15d8b4b0e6e) (w 0x6f42ba814110ee 0x734110814503fa 0x22040db81e1014a 0x60c0a888f307da)))))) (q (q (q (q (q (w 0x17e400241518252 0x9a62fc86e8836f 0x9be110814503f9 0x163413381a1018d) (w 0xa5c072840f03c2 0x31e3f8821b0402 0x2840c8826f036d 0x54409481cd0dfe)) (q (w 0x54e0a981bc8343 0x94c106826111e5 0x22140a9818701ca 0x6f40a088770342) (w 0x44c4a78427018e 0x1415e806d023a 0x1bfc050819104de 0x7340a881830252))) (q (q (w 0x31e0c181290412 0x2c3a0a8c5f91101 0xde2628877006e 0x15042cd82230571) (w 0xdc43c415387b2 0x5142ed815305e2 0x6862ff887e806f 0xde440803710a5)) (q (w 0x1401b82e702a5 0x30c0e685db043a 0xde089811d057e 0x54e0a28a3d04d9) (w 0x6de1a9834f061d 0x4c0e182970369 0x1cdc5a58876836b 0x7f404783b711fa)))) (q (q (q (w 0x54c0028427036a 0x15942bd83a300a6 0xf642a083dd08d2 0x8342c6894f039a) (w 0x440618037110a 0x63a029c2bf1102 0x140d581d50352 0x15842ba85b1039e)) (q (w 0x7fc161418f839a 0xa8c0c781d1094e 0x66c0ee418f839a 0x66e0a281c3000a) (w 0x164a0a9c22102a5 0x63c13e84c5053a 0x12442988790336 0xb9c17682f1009e))) (q (q (w 0x83458580530596 0x4401b88850b1a 0xafc44080c30026 0x164a01bc183018e) (w 0x1640af80499676 0x8640a081270ede 0xbba027c1cd052e 0x75c06680750aee)) (q (w 0xbc406180510216 0x55c02c804880a7 0x13c43c80530093 0x204093876f0226) (w 0x73414b82190282 0x220426d82bf1102 0x23cc0c180c7057e 0x13e01b80d301a2))))) (q (q (q (q (w 0xaec06b88c30469 0x73410c8141098a 0x3e42f7405390ee 0x21fc0bb85270282) (w 0x277c39f81e90cb2 0x131402c815f0b26 0x142fc88850b1a 0x21e402981450386)) (q (w 0x49c3b78013039a 0x2212029c2bf1102 0x1442fc81db140a 0x5140e1800502ce) (w 0x15e40fe40cd8026 0x76c03a40d78ac6 0x12402882ef0966 0x33410c814101ae))) (q (q (w 0x49c3b78113039a 0x14c2c782f109b6 0x23cc06880d3009e 0xafc44080c3006e) (w 0xde0948183018e 0x1262b2857b03f9 0xda027c2fd0ff1 0x86c12a40518c0e)) (q (w 0x7e420f876080a7 0x1acc39b82bb048a 0x164c53c8a810e7a 0x1440028145039a) (w 0x9ba03ac11d006e 0x31e0e680a10322 0x227a03ac12700e9 0x13ec30088930fce)))) (q (q (q (w 0x4d40a085750ba2 0xc7c09b854901b6 0x2ba44cb81d703b2 0x80c138812b052a) (w 0x8840bd80310546 0x51408e83eb018e 0x7342d4811308ee 0x1d2066c5910896)) (q (w 0x1401b80cd0e5e 0x61203ac18300a2 0x6c112805301a2 0x194111814f1446) (w 0x9b40a9811d0256 0x16a403a858d04d6 0x60c0e68051000a 0x38a028c03708ee))) (q (q (w 0x2af2032c46d08c6 0x13541c382bb048a 0x8c455489ec80eb 0x7cc12c80ad0596) (w 0x12f4242815f01aa 0x226c052805f026a 0x24ec01c81370a92 0x265c0ec807510be)) (q (w 0x8cc1018271052a 0x104c151827d018e 0x4ac57481270ef2 0x44c3ec84470062) (w 0x112c403817b023a 0x17f40028145039a 0x22dc0c1803708ee 0xc6028888f00a2)))))))) (q (q (q (q (q (q (q (w 0x217c49d892307b9 0x1d642380c3100e 0x2fe05f80c3108d 0x31e26a82bb0391) (w 0x336364870703c5 0xc60c182bf0061 0x99c069c609115d 0x1415f88070436)) (q (w 0x149c45740d7828a 0x47c0ee40db8c12 0x15cc2a08b3f1246 0x2fc19380db0bde) (w 0x51400281c30b1a 0x794403821b010a 0x11b407282bd057e 0x35c2318201025e))) (q (q (w 0x17c086813e8217 0x29400480d5005a 0x36e06d85ee821b 0x179c0ee411f81f2) (w 0x8540b584890afa 0x49c039811f042e 0x24052810d07a6 0x35c23684690216)) (q (w 0x140e1858d039a 0x201c10d8085028a 0xb7c1874073857e 0x223c063885f0506) (w 0x2dcc07c81410066 0x2140e681270ef2 0x4bc3de84210436 0x1cc2968145000a)))) (q (q (q (w 0xafc23188070386 0x3261ea80c9014a 0x35401680f916e5 0x2140e680a50192) (w 0x70c039852d0436 0x2dca016c2bf100e 0x2fc19385a70ae6 0x79407282bd005a)) (q (w 0x804097846d08c6 0x1cc296821b010a 0xa4c15f88070386 0x2140e180730a5a) (w 0xb615f88070436 0x11ec377809f111d 0x19ec3bc84b5070e 0x182445782c3024e))) (q (q (w 0x7342b085750bce 0x36c21e8421100e 0x504063888e80e7 0x35c03981e4813f) (w 0x1ef4042802d1276 0x86c10081c3000a 0x163401b8145025e 0x60c01882bf100e)) (q (w 0x27c0de402d80a2 0xaf459b80e480e7 0x1de420e8072813f 0x9ac093800501a2) (w 0xafc403858d039a 0x24040d980468193 0x182400282330b62 0x11c0688218808f))))) (q (q (q (q (w 0x32415f88af039a 0x144018802d1276 0x12023c183006e 0x326209841d04da) (w 0x2143fb80530309 0x9ac515812b03ca 0x14119826d02a6 0xafc403858d039a)) (q (w 0x11c06980d7823a 0x11dc0288031057e 0x36e01680370306 0x39637788fd0479) (w 0x2fc423820d013d 0x27e15f8113023a 0x217c23183d50495 0xcc039826701aa))) (q (q (w 0x6f404f80530056 0x49c3bc80c9039a 0x211a015c2bf100e 0xafc01580a50142) (w 0xce18e85448057 0x79418984a7036e 0xe44918aa10ae6 0x201c2c6885f00ea)) (q (w 0x30c10680090022 0xe8c072847a8073 0x14e1ec83dd087a 0xb2c02c89fb05fd) (w 0x23c061838700a6 0x1d42bd803880a7 0x16340e680cf00a6 0x49c3bc847701ae)))) (q (q (q (w 0x30c10680e30012 0x11c0158011023a 0x44c01b802d0192 0x60c01882bf01b6) (w 0x1241ee403980a2 0x30c01c80d5008a 0xb402380db0056 0xdc02880310b1a)) (q (w 0x2015c1cd0306 0x7f2016c69309a6 0x12018c5610aea 0x94c00040378c0e) (w 0xde01580370073 0x4a4022c1f11101 0xa8a023c0430056 0x12604280b11416))) (q (q (w 0x3ac4ac83f509c9 0x159c02280518052 0x4a40e6802b008e 0x73402840478a66) (w 0x9ec03540518ace 0x65c47386db0132 0xa8c0ca827d0172 0x111445182c30092)) (q (w 0x103c1bb873080a7 0x93450d85ef0876 0x1ef402981870516 0x1074093811d0ef2) (w 0x220408987d9115e 0x11e41378043000a 0xc4040802b077e 0x6f409c8129039a)))))) (q (q (q (q (q (w 0x10840294043808e 0x1408e87790f7a 0x1f64457826b024e 0xac23c88810226) (w 0x4a40e680310102 0x7fc02381bd0272 0xdb41d040538086 0x1662f6854b0876)) (q (w 0x289455b8105018d 0x150c20883591626 0x38402c85eb0a4a 0xa8c21c81b30362) (w 0x49c4cf8113023a 0x138c18e804904d6 0x14c0758051007e 0x10c2bd81ff0322))) (q (q (w 0x20401583bf008e 0x4a40a081cd0062 0xda018c1bd0272 0x4a40e6808104d6) (w 0xde01881bd0272 0xc401b82a90055 0xde010802a8063 0x2212021c18b1165)) (q (w 0x10c023c5fb0c12 0xde09480370062 0x5c400085f90e8d 0x44c018802b077e) (w 0x227a024c02b0042 0x1f7405c83a50786 0x1442fe806880a3 0xa8c13e8003000a)))) (q (q (q (w 0xa1401f81ff0586 0xac08980490052 0xc40de8139039a 0x2212024c0370a66) (w 0x12427485fd02a2 0x22da028c031006e 0x124274805103c2 0x842dd8031006e)) (q (w 0xe82018c1290056 0x149c33d854d16a2 0x12d411381270586 0x231c1c388fe806f) (w 0x11140cb87790093 0xac08987d9024e 0x14440885f083a 0x1460948031028a))) (q (q (w 0x6c24780370385 0x86c01580510002 0xde09480310402 0x1392028c2dd10a5) (w 0x70c075802903da 0x109c1a0887680a7 0xa4015894f10f2 0x111405c862080b3)) (q (w 0x1a430487d680d3 0x1a4304889880d3 0x16dc288844e80d3 0x2c0c2938ad10876) (w 0x1a402c406b8b0a 0xac0148145000a 0x14c089806b00a2 0x514002802b077e))))) (q (q (q (q (w 0x13c04281c30252 0xc410d80370052 0x73410f8494806f 0xac26b804480a7) (w 0x164000804480b3 0xac02982f70076 0xdfc288854a808b 0x65c46386ed08f6)) (q (w 0x44c21e843b0fb2 0x21416185271606 0x2204403841d0386 0x80410d802b077e) (w 0x1140298145000a 0x51406e81c280b3 0x13a034c21b096a 0xb0c034406b8106))) (q (q (w 0x11402c800100d6 0xc4100802b006e 0x221201bc5db0252 0x1409480370bf6) (w 0x143048031028a 0x782022c031028a 0xc40948037028a 0x22042fe88b680b3)) (q (w 0xc40a2800500b2 0x65a02cc0370252 0x17f43be87dd0092 0x1261df8aa3083a) (w 0x21e41d2828708c1 0xfc02488850f9a 0x44c02180590052 0xac01b8045024e)))) (q (q (q (w 0x4a40188145000a 0x5b402380048063 0x4a40e6805307ea 0x182444040378a66) (w 0x130c094802b0002 0xde0158021006e 0x231c01fc19703cd 0x220416680438d8a)) (q (w 0xbdc00f8031011e 0xac0b9802b0252 0x9044424037806e 0x3444ac80510092) (w 0x7342998113024e 0x8401b81290062 0x11610f802b0006 0x11e010841d1219))) (q (q (w 0x231c45d84510b3d 0x11c3d8811b0d8a 0xe9401880a3011e 0x11400f82d10252) (w 0x3444ac40478056 0x4a401881cd110a 0x25645514049843e 0xefc0e6811301a2)) (q (w 0x22ec10f80310056 0x12416686c5118e 0xe94018808f008e 0x116022801f0056) (w 0x126401585e310bd 0x132401bc045006e 0x11c00081e6808f 0x1b1446388bb088a))))))) (q (q (q (q (q (q (w 0xe94018808f059a 0x11e01b80450056 0xdc02380791101 0xde0158129008a) (w 0x18cc12986070041 0xfc44040458056 0x46c36288c70252 0x28c04780450f7a)) (q (w 0x46a01fc02b0062 0x43de808f0086 0xac01880a3007e 0xac01f8001038a) (w 0x13ac08c87d08003 0x87c0e68ad7113e 0x23c08d86c5118e 0x28c00080290f6a))) (q (q (w 0xfe01580370062 0xefc12f85fd0009 0xdc01f88790056 0x5ba002c0010052) (w 0x40028b0501a2 0x221a000c031006e 0x41d280290d9a 0x1408e87b4800b)) (q (w 0x182452840058052 0x160148005003e 0x3b400285ab0001 0xc600f8609003e) (w 0x1f400081f50c61 0x2e40fa838a806f 0xc40028001006e 0x190407a80f0800b)))) (q (q (q (w 0x21dc2d588788063 0x7c01480010c12 0x524063401f8252 0x107400f80011126) (w 0x1ecc12d8022806f 0x2f450882bb0f9e 0x1bbc37888c30d5e 0x423c811d08f6)) (q (w 0x167425a8387083a 0x41c21e85610376 0x1624014823912b2 0x1644002809707da) (w 0x8e01b801f05ee 0xaec08e805b0ec1 0x401187730ee2 0x8e093801f0052))) (q (q (w 0x47415d82130f61 0x1624000811110ee 0x2c94014801f05ee 0x1404b83ed0046) (w 0x52442540058b22 0x227c44986270efa 0x40148127000a 0xa9a002c01f05ee)) (q (w 0x2ddc381809d12a2 0x253a011c35f05c6 0x7c15d80010426 0x1600285fd01da) (w 0xa444e80610001 0x8404b84f71122 0x1efc04d80050b22 0x25c27b8001023a))))) (q (q (q (q (w 0x1600285910042 0x19bc33b88cb0061 0x10640a480fe803f 0xde1a6854a8063) (w 0x6c589850d0116 0x22042c689b709de 0xbe43f883030052 0x1894018403f8a3e)) (q (w 0x136c584873f0e6e 0x12ca018c0291102 0xa342b883e11316 0xbac5378b07119e) (w 0x10e2c5851f08d2 0xefc018802b0f21 0x214c43b803f1106 0xbe40218b130962))) (q (q (w 0x2192015c7f10a3e 0xa4440802b0072 0x29c4172830a8063 0x8b439640398b16) (w 0xaec07387370762 0x134c01fc5930262 0xaac1a58b128087 0x1fc42bb840d07a2)) (q (w 0x7bc0dc404589be 0x12626f8b14808f 0xfac028c0430d6d 0x14e34980030df2) (w 0xf742a0824f0319 0x13ec04e80ad022a 0x6b41038061137a 0x674024802502be)))) (q (q (q (w 0xacc1a180530086 0xac415780030df2 0x5241938333065a 0x90c02740258d26) (w 0x12617b80928087 0xb1c17b845d0125 0x14c016884680a7 0xab41a182c70086)) (q (w 0x211c12180508087 0x1a4c0008005009e 0x1b7401086fd0686 0x27fc01286dc80a3) (w 0x14419683270666 0x942d28730804b 0xc9c36e833304e6 0x142012c051065a))) (q (q (w 0x407d4051802e 0x166000875480a7 0x7c202dc6010a75 0x1dc00040698c16) (w 0x1ce246817a80d7 0x5a203ac58b0175 0xa34568407788d2 0x1761f5805c80f3)) (q (w 0x57203ec55f020d 0x11e40034081834a 0x20e2fc8024800f 0x12ec1d281bf146d) (w 0x9400040858576 0x254c56c40258dfa 0x2b6a04bc4850daa 0x21c39b409f8b16)))))) (q (q (q (q (q (w 0x115c35b82bb1612 0x10c1a18025009e 0x1be4000814909a6 0x1ba2021c693005a) (w 0x9a2027c08308b6 0x10c02785490b1a 0x1be4000802507ce 0x181c37f402d805a)) (q (w 0x2342012c025005a 0x14423402d850e 0x2a12012c6fd004a 0x10e583851f0ae2) (w 0x13e01480050f29 0xb2041c63301e5 0x93c20c402d815a 0x144c043c4a90806))) (q (q (w 0x163c2ed85e503c2 0x21a050c4df05ca 0x21e26f82e50b1e 0x148c29f81930ba9) (w 0x220c043c7f1010e 0x24b43ae80a10b46 0x1a0c21e8ae9050e 0xb41eb88770cfa)) (q (w 0xe3c1cb8473075a 0xfac07e85db005e 0xb60d082e50b1e 0x1b42df80451089) (w 0xb9417981a1005a 0xb61f587f10b1e 0x12fa022c34d0ba9 0x1b64a886b305b6)))) (q (q (q (w 0x22041df826314d5 0x5cc43c40a1800a 0x2202051c0051102 0xc443f80050b5a) (w 0x28605088850146 0x21fc442802b10f1 0x28ec47987908057 0x1e42051c2630006)) (q (w 0x7d443b84b700d6 0x54c2c9873f0c4a 0xbdc17280a31626 0x2214129826300ea) (w 0x21fc30288830bfe 0x1ac2d7836880eb 0x1fc405b88770576 0x1cdc47e88c30f22))) (q (q (w 0x94c03a88530b26 0x181444185ff110a 0x70443b406b90fe 0x2214035887900a6) (w 0x21fc30288830bfe 0x74c01687cc80d7 0xf2c175885311e6 0xc209842d1626)) (q (w 0x21c164402d84c6 0x214c47982e509be 0x175427d84970576 0x9c0a48879005a) (w 0x196413180031262 0x1cdc461873f0c4a 0x164c43b873512a2 0x1ac3c8800104a6))))) (q (q (q (q (w 0x5dc02a81ea804f 0x2cc04884ab12ee 0x12dc0ac825704a2 0x53432c84190292) (w 0x9c3d881f50c4a 0x20cc2c9873f10ee 0x1ac299825310f6 0x21da013c7910002)) (q (w 0x94c013802b0346 0x4131806b0a66 0x163407b40278f22 0x164c107873e8057) (w 0x9d43d8824f0002 0x9e1298791004e 0xb65b380d9000d 0x1c0a3842500fd))) (q (q (w 0x7d40af8b670416 0x1cfc31286590d06 0x1f3405780b50b26 0xc443c887b021e) (w 0x6bc3d84055877e 0x164c39f862500aa 0x164c39f86830bba 0x1e42018c03110f2)) (q (w 0xc644180310002 0x219402ac0a10f21 0x9c0f0803100eb 0x602013c06b04a6) (w 0x1fac2e7819f069a 0xc611085b10a0e 0x142035c1790a35 0x295a028c00d0026)))) (q (q (q (w 0x524269809b083e 0x146c04082e880ff 0x2a2411d87b50fce 0x524023801b0162) (w 0x1e43d9805102aa 0x54c34083390b62 0x20628385d506ae 0x51c102802d16c1)) (q (w 0x95c39f89990d06 0x1f3c443806b0a36 0x20404d807f1112 0x26dc289841300f6) (w 0x11c00d8a891012 0x17541ab815302aa 0x14401580250a0e 0x1e52016ca2f0b1a))) (q (q (w 0x2a404680ad16c2 0x20240238067024e 0x10b4205891502aa 0x144c13b808b0a12) (w 0xbe45118b0704ce 0xac016801908c6 0x13bc2d88025075e 0x20242c9402d80a2)) (q (w 0x9f446888cb0e6a 0x92a033c0ad1446 0x3c06282c500be 0x118c23683d5079e) (w 0x19e00584ef00ce 0x245403280cb094d 0x288c2d8802b0d02 0x118c062800f0a0e))))))))) (q (q (q (q (q (q (q (w 0x8ac13e8a231442 0x27e42c9873f0d06 0x2c277805100ce 0x3cc30380ad03ea) (w 0xa9c3c9400b8006 0x1cd432c89510f2a 0x7440485930e7e 0x159401587ea80cb)) (q (w 0x16343d583db001e 0xe8c098406789de 0x57c1f08857110e 0x19c1f581f705ea) (w 0x288c13e84ef0b1a 0x1ed2033c0511012 0x56c443868100fe 0xcc4db8513150e))) (q (q (w 0x92c18a88090596 0x17c1f58397058a 0x118c00785070b1a 0xfc4073403389de) (w 0x17e42b88870d02 0xf40a180af000d 0x77c0ad8b6102ea 0x19642a3854f0a26)) (q (w 0x2d9c0af873512a2 0x1e2c9873f0d06 0x1f3c003802b0089 0x139c02f82a71112) (w 0x1cfc32c85070b22 0x27e42c9873512a2 0x118c236800f0066 0x13bc005806500ce)))) (q (q (q (w 0x3cc016801d00a2 0x9c30586070006 0x3c2318266800f 0x163400382650062) (w 0x3cc016805109de 0x9c30586070006 0xc0c01b85d4800f 0x3c005c5070056)) (q (w 0xb4003851f05f2 0xc07984ef0c16 0x1e013860700a2 0x147c17c800b0029) (w 0x554023400b89de 0x2454071835703aa 0x141c01886810baa 0x16c403c8a2f0652))) (q (q (w 0x2bc200ec02b0b1a 0x248c46e885707e2 0x8ac05683090596 0x1cd434188fd12a2) (w 0x7d42c9873f0e6e 0x12e41f587948057 0x221a015c02b13f2 0x10b4015880916d2)) (q (w 0x9f413b808b0826 0x288c1338b590a26 0x7400a846305f2 0x2400884ef0b1a) (w 0xc07980070016 0x1e013860700a2 0x1c303811d0f3d 0x1fc1244009804e))))) (q (q (q (q (w 0x181c00487bf1122 0xd72003c027000e 0x1c00089ad00fe 0x1c3d080270c02) (w 0x2c42003c0270c02 0x2d7c013400989f6 0xfc000400b800e 0xec17b888d12d6)) (q (w 0x182c003800b154e 0x57c4d14007804e 0x1cd44a8873f0d06 0x4601a80068017) (w 0x59200ec083000d 0x9e5b08101015a 0x1c09480110a6d 0x1e7c0d78aae8057))) (q (q (w 0x9a016c011000e 0x144c2c685f10ae6 0x9e003845b0526 0x1e545b3803184fa) (w 0x4a42c9873f0d06 0x1c04189f9000e 0x2b44678ac68067 0x2c11782cb0a26)) (q (w 0x1a0c22d815f0202 0x9c3ca400b8e7e 0x9e4fc80010b26 0x9c13e800b0f29) (w 0x400389f90b26 0x9e00380830066 0x6400a800f0049 0x29bc22d8082801f)))) (q (q (q (w 0x56003802b004e 0x10c259804b158d 0x15c428f88cf0b16 0x152a00cc45b160e) (w 0xbac00783990a16 0xa340f7801d0032 0x1c23880150036 0x5601580270a3e)) (q (w 0x5c00680130049 0x1e7c2fc87a0801b 0x4a400340138022 0x5600a80138026) (w 0x37c12d815f003d 0x1e043bf8795005a 0x464094879f024a 0x2d242098011000e))) (q (q (w 0x340fd839d07c6 0x8440158007002a 0x4c0038129002a 0x146c018800a8023) (w 0xe43ca84c7000e 0x5401583e308b6 0x20c0088001000e 0xf5a003c013000e)) (q (w 0xa4c2b98b4315ba 0x3a005c58d0be2 0x43c9400f85f2 0x4e031879a8023) (w 0x223a00ac1490795 0x8c3ca401780c2 0x14cc04987930052 0xa410387948033)))))) (q (q (q (q (q (w 0x9d42ea84fb0f26 0x1e44209841f0efe 0x180c20e88b08037 0x6600c801b0482) (w 0x15fc3d08323014d 0x1e4400c89470826 0x6e0e588808033 0xeea00cc0190f39)) (q (w 0x64092803504ba 0x6420f817c8033 0x4a400c401d9102 0x6600c8005003a) (w 0x12c200ec00d0385 0x34181401f801a 0x9600680b68047 0xf42013c00d0639))) (q (q (w 0x39c447400d801a 0xae42f87bd0136 0x1ef404d80171135 0xd3c1a682e0802f) (w 0x28ec39884a300ba 0x6c45b8077004a 0xfac2dd801705ca 0x22d200dc79d0056)) (q (w 0x424440801b01a6 0x961c082ce8037 0x91c550800d153d 0x163c1f580c108ca) (w 0x2ac239400d85e6 0x8a41158157015a 0x223c265866f1196 0x1ef40fa82870136)))) (q (q (q (w 0x1f642c784df07d6 0x5c17288b7001a 0x363ce801b0056 0x28ec2bb8aa10275) (w 0xb94006809f13ae 0xfac00d801709be 0x211a006c79d0056 0x5c1798647005e)) (q (w 0xac1f5800d073a 0x1e7408e879d0036 0x5e4b883bc801b 0x343d089890245) (w 0xd7c58c84668037 0x16c401487950f26 0x1e443c680130afe 0x6e00683e50036))) (q (q (w 0x26243d084e507f1 0x6c00680130052 0x1042fd82b68027 0x6c3d0879b0f22) (w 0x4c3c8402b8026 0x2c14c891a8027 0x4c014845b00fa 0x14006801b0056)) (q (w 0x7043c9400b801a 0xbdc01d80290f2a 0x34002800d0016 0x1c3438881888017) (w 0x13243c9835f002a 0xa400c87970f2a 0x3400585330126 0x21c2005c00d000a))))) (q (q (q (q (w 0x9fa006c00b0042 0x7d400188b5047e 0x22040058871074a 0x2c03488708007) (w 0x3a445b4013915e 0xcd200ac43d0886 0x223c0a484d500de 0x223a00cc85f03ea)) (q (w 0x177433e892d0832 0x1f6400a801b9136 0x560058871088a 0xa3c00f819914dd) (w 0x21c40af8b408057 0x6a016c1f50016 0x16c45b80190056 0x223a00dc00b10e2))) (q (q (w 0x5fc13e88d30656 0x7c26087310b6e 0xb444d829b0046 0xbdc005887103ea) (w 0x16c45b801b0fb2 0x640058871002a 0x3200ac00d0026 0x16c43840198032)) (q (w 0xf044f6401b8016 0x19bc2de89510e56 0x10641038485097a 0xac44d888f03ea) (w 0x64009801b116e 0x21c405c87d9001a 0x5f2009c0150016 0x4c3ce800d04b6)))) (q (q (q (w 0x143cd40038006 0xc0058162801b 0x5600287968027 0x4a002c0050f25) (w 0xd415b40138042 0x16ac002401988ee 0x182403a401b809e 0xc00d8012803f)) (q (w 0x4c00680028027 0x1c2c0b0806c801b 0x25404e80970e06 0xaec0a4835f090a) (w 0x1324002834101ce 0x840018015009e 0x14cc049800b027a 0xe0038003001a))) (q (q (w 0x4ca002c05705a9 0xc10f400b8006 0x4e0018144801b 0x91200ac0030039) (w 0xc169401b8006 0x8e0018ac2803b 0x14a015c00301d5 0xc02c402d8006)) (q (w 0xc600182d8805f 0x3e2019c0030205 0xc12440358006 0xe60018072806f) (w 0x4ba01ec00300e1 0xc000403f8006 0x10600180cc8003 0x217a001c0030021))))))) (q (q (q (q (q (w 0x1e72008c78d0066 0x1c3ce40338062 0x251a022c0010087 0x6c04484130012) (w 0x1d7c0fc86ad1186 0x1e5409084bd0576 0x24c00580290f26 0xc82004c03f0002)) (q (w 0x250c4ca8af10132 0x152c27d80890e16 0x111c23d837f0706 0x1d7c28981170f02) (w 0x940fc8005095a 0x6c37886ad0e22 0xdc00980390082 0xaec25e87970bfa))) (q (q (w 0x1dfc20f80010f26 0x2c014879b0f2a 0x11400480010126 0x4c00087908027) (w 0xf400e84e48027 0x2c00ec5890052 0x4f402280130a66 0x134009c0450b22)) (q (w 0x18cc009c01300aa 0x1c0008032806f 0x4a003c013034e 0x43cb40198032) (w 0xde01b80068067 0xde01b80010f39 0x52c47e8023046d 0xd0404b8711084e)))) (q (q (q (w 0x44011c475010a 0x12f40af80210092 0x1c0018013009e 0x1e23c80370b22) (w 0x1e00385fb0031 0x1e82008c1410069 0x1e32009c0070002 0x11e401140198002)) (q (w 0x10a011c4bd02be 0x417b85330126 0xd400e81a6806b 0xea00ec0450016) (w 0xefc17b8035003e 0x4c560801d0042 0x36022800b001a 0xe6c1c98543001d))) (q (q (w 0x5400d8710801f 0x562898527095a 0x3bc19083830691 0x265457885c90132) (w 0x250c3a88025000a 0x187c38589ef0d5a 0x135415d8089038e 0x6ec0478010800b)) (q (w 0x1d7c0968017018e 0x152c1bf800f1072 0x1dfc00a800509f6 0x13940d38009004e) (w 0xaec26a86090046 0xac014800b009e 0x1e4400c89470b0a 0x4c017802d0086))))) (q (w 0x400680030066 0x8c0d34005800e 0x10c00c804f0062 0x140068003005e) (w 0x70002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h32 h42 h44 h58 h59 h64 h80 h96 h106 h114
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2754818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4009,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u121 Z1271 121),(R u37 Z2290 37),(R u64 Z3270 64)⟩,⟨⟨(R u1 Z417 1),Z4138,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u27 Z1566 27),(R u80 Z2474 80),Z3578⟩,⟨(R Z745 u16 16),(R Z1842 u44 44),Z2771,Z3774⟩,⟨(R u21 Z1050 21),Z2016,(R u121 Z2976 121),(R Z3919 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4045,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1339,Z2345,Z3335⟩,⟨⟨Z488,Z4155,Z488,Z488⟩,(R u96 (R u80 Z1649 80) 96),(R Z2619 u59 59),Z3642⟩,⟨(R u96 (R u80 Z817 80) 96),(R u37 Z1885 37),Z2838,Z3820⟩,⟨(R u21 Z1083 21),Z2059,Z3105,(R Z3939 u12 12)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4095,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1456 21),Z2387,Z3456⟩,⟨Z545,(R u42 Z1732 42),Z2653,Z3670⟩,⟨Z883,(R u37 Z1911 37),Z2889,Z3866⟩,⟨(R u21 Z1133 21),Z2185,Z3167,Z3960⟩⟩,⟨⟨⟨Z185,Z4112,Z185,Z185⟩,(R Z1524 u32 32),Z2418,Z3522⟩,⟨(R Z665 u69 69),Z1796,Z2681,Z3746⟩,⟨(R u20 Z946 20),(R u37 Z1961 37),(R u121 Z2931 121),Z3896⟩,⟨(R u20 Z1188 20),Z2222,Z3227,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4013,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1305,(R u101 Z2304 101),(R u64 Z3278 64)⟩,⟨⟨(R u65 Z437 65),(R Z4142 u114 114),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1577 u32 32),(R Z2537 u114 114),Z3601⟩,⟨(R u80 Z756 80),Z1849,Z2794,Z3780⟩,⟨(R u85 Z1064 85),Z2030,(R u121 Z3028 121),(R Z3926 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4049,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2353,Z3351⟩,⟨⟨(R Z508 u106 106),Z4159,(R Z508 u106 106),(R Z508 u106 106)⟩,(R u37 (R u1 Z1677 1) 37),Z2641,Z3651⟩,⟨(R u96 (R u80 Z822 80) 96),(R u101 Z1891 101),Z2842,Z3830⟩,⟨Z1102,(R u57 (R u42 Z2074 42) 57),(R u57 Z3117 57),Z3944⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1470,Z2394,Z3488⟩,⟨(R u80 Z596 80),(R (R Z1763 u106 106) u114 114),(R u20 Z2657 20),Z3710⟩,⟨(R u20 Z898 20),Z1931,(R Z2907 u128 128),Z3872⟩,⟨(R u21 Z1144 21),(R (R Z2194 u44 44) u59 59),(R Z3183 u58 58),Z3969⟩⟩,⟨⟨⟨Z305,Z4126,Z305,Z305⟩,Z1533,Z2425,Z3531⟩,⟨Z677,Z1801,Z2700,Z3756⟩,⟨(R (R Z983 u84 84) u91 91),(R u37 Z1973 37),(R u121 Z2935 121),Z3905⟩,⟨(R u20 Z1201 20),Z2257,Z3255,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1313 u58 58),Z2325,Z3319⟩,⟨⟨Z465,(R Z4146 u114 114),Z465,Z465⟩,Z1595,(R Z2562 u58 58),Z3612⟩,⟨(R u80 Z808 80),Z1868,(R Z2804 u114 114),Z3786⟩,⟨(R u85 Z1073 85),Z2045,Z3052,(R Z3931 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u27 Z1367 27) u59 59),Z2371,Z3385⟩,⟨⟨Z525,Z4163,Z525,Z525⟩,(R u101 (R u65 Z1703 65) 101),Z2645,Z3656⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),Z2855,Z3841⟩,⟨(R u85 Z1108 85),(R u42 Z2124 42),(R u121 Z3132 121),Z3952⟩⟩,⟨⟨⟨Z139,Z4104,Z139,Z139⟩,Z1506,Z2401,Z3496⟩,⟨(R u80 Z604 80),Z1773,Z2661,Z3716⟩,⟨Z926,(R u101 Z1936 101),(R u57 Z2923 57),Z3877⟩,⟨(R u85 Z1159 85),Z2207,(R Z3206 u128 128),Z3974⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4130,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u96 Z1539 96),Z2430,Z3564⟩,⟨(R Z694 u16 16),Z1811,(R u37 (R u21 Z2720 21) 37),Z3760⟩,⟨(R u20 Z995 20),(R u101 Z1995 101),(R u121 Z2939 121),(R Z3910 u114 114)⟩,⟨(R u96 Z1228 96),Z2267,(R Z3260 u128 128),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1335,(R u42 Z2336 42),Z3325⟩,⟨⟨(R u42 Z477 42),Z4150,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u96 (R u80 Z1638 80) 96),Z2594,Z3635⟩,⟨(R u96 (R u80 Z813 80) 96),(R u37 Z1875 37),Z2824,Z3792⟩,⟨(R u21 Z1078 21),Z2051,(R Z3101 u128 128),(R Z3935 u12 12)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4088 u114 114),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1439 96),(R Z2378 u106 106),Z3415⟩,⟨⟨(R u27 Z531 27),Z4167,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1724,Z2649,Z3663⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,(R u64 Z2874 64),Z3861⟩,⟨Z1128,(R (R (R u42 Z2141 42) u44 44) u58 58),(R u121 Z3144 121),Z3956⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4108,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1518,Z2413,Z3515⟩,⟨Z621,Z1785,(R u20 Z2666 20),Z3722⟩,⟨(R u27 (R u20 Z941 20) 27),Z1957,(R u57 Z2927 57),Z3882⟩,⟨(R u85 Z1170 85),Z2218,(R Z3210 u128 128),Z3978⟩⟩,⟨⟨⟨(R Z377 u16 16),Z4134,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1546,Z2437,Z3570⟩,⟨(R u80 Z700 80),Z1819,(R u101 (R u85 Z2746 85) 101),Z3765⟩,⟨(R (R u20 Z1014 20) u28 28),(R u101 Z1999 101),(R u121 Z2943 121),Z3915⟩,⟨(R u57 Z1245 57),Z2276,(R u64 Z3265 64),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4010,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1288,(R u37 Z2291 37),(R u64 Z3272 64)⟩,⟨⟨(R u1 Z420 1),Z4139,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u27 Z1570 27),(R Z2482 u128 128),Z3579⟩,⟨(R Z747 u16 16),(R Z1843 u44 44),Z2777,Z3775⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2022,(R u121 Z2979 121),(R Z3920 u12 12)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4046,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1340,(R u42 Z2346 42),Z3337⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,(R (R u96 Z1654 96) u128 128),Z2626,Z3644⟩,⟨(R u80 Z818 80),(R u37 (R Z1888 u5 5) 37),Z2839,Z3823⟩,⟨(R u21 Z1084 21),Z2064,(R u57 Z3106 57),Z3940⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1461 21),Z2388,Z3458⟩,⟨Z547,Z1735,(R u20 Z2654 20),Z3677⟩,⟨(R u20 Z894 20),(R u37 Z1912 37),Z2891,Z3868⟩,⟨(R u21 Z1140 21),Z2188,Z3168,Z3961⟩⟩,⟨⟨⟨Z261,Z4113,Z261,Z261⟩,(R Z1526 u32 32),Z2420,Z3524⟩,⟨(R Z666 u69 69),Z1797,Z2690,Z3749⟩,⟨(R u27 Z954 27),(R u37 Z1969 37),(R u121 Z2932 121),Z3898⟩,⟨(R u20 Z1189 20),Z2254,Z3231,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4014,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2311 101),(R u64 Z3281 64)⟩,⟨⟨(R u65 Z443 65),(R Z4143 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1583 96),Z2547,Z3602⟩,⟨Z770,Z1851,Z2795,Z3782⟩,⟨(R u85 Z1066 85),Z2031,(R u121 Z3036 121),(R Z3927 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4079,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2358,Z3372⟩,⟨⟨(R Z511 u106 106),Z4160,(R Z511 u106 106),(R Z511 u106 106)⟩,(R u37 (R u1 Z1678 1) 37),Z2642,Z3652⟩,⟨(R u96 (R u80 Z823 80) 96),(R u101 Z1892 101),Z2849,Z3833⟩,⟨(R u85 Z1103 85),(R u57 Z2080 57),(R u57 Z3118 57),Z3947⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4100,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1481 85),Z2395,Z3489⟩,⟨(R u80 Z597 80),Z1765,Z2658,Z3712⟩,⟨(R u20 Z899 20),(R u101 Z1932 101),(R Z2909 u128 128),Z3874⟩,⟨Z1154,(R (R Z2195 u44 44) u59 59),Z3192,Z3971⟩⟩,⟨⟨⟨Z308,Z4127,Z308,Z308⟩,Z1536,Z2426,Z3543⟩,⟨Z678,Z1808,(R u37 (R u21 Z2710 21) 37),Z3757⟩,⟨(R (R Z986 u84 84) u91 91),(R u101 Z1985 101),(R u121 Z2936 121),Z3906⟩,⟨(R Z1206 u32 32),Z2258,Z3257,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1314 u28 28) u58 58),Z2329,Z3321⟩,⟨⟨(R u42 Z466 42),(R Z4147 u114 114),(R u42 Z466 42),(R u42 Z466 42)⟩,Z1599,(R Z2563 u58 58),Z3613⟩,⟨(R u96 (R u80 Z809 80) 96),Z1869,Z2806,Z3787⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2047,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R (R Z3932 u12 12) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1432 96),Z2375,Z3399⟩,⟨⟨(R u27 Z528 27),Z4164,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u101 (R u65 Z1704 65) 101),Z2646,Z3658⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),Z2859,Z3854⟩,⟨(R u85 Z1109 85),(R u42 Z2135 42),(R u121 Z3137 121),(R Z3953 u114 114)⟩⟩,⟨⟨⟨Z141,Z4105,Z141,Z141⟩,Z1507,Z2406,Z3508⟩,⟨(R u80 Z609 80),Z1774,(R u20 Z2662 20),Z3718⟩,⟨(R (R Z932 u84 84) u114 114),(R u101 Z1937 101),(R u57 Z2924 57),Z3879⟩,⟨(R u85 Z1166 85),Z2209,(R Z3207 u128 128),Z3975⟩⟩,⟨⟨⟨(R Z348 u69 69),Z4131,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1541 96),Z2432,Z3566⟩,⟨(R Z695 u16 16),Z1813,(R u101 (R u85 Z2736 85) 101),Z3761⟩,⟨(R u20 Z1001 20),(R u101 Z1996 101),(R u121 Z2940 121),Z3911⟩,⟨Z1235,Z2268,(R Z3261 u128 128),(R Z4001 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4042 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1336,(R u42 Z2340 42),Z3327⟩,⟨⟨(R u42 Z478 42),Z4151,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u96 (R u80 Z1640 80) 96),(R Z2615 u59 59),Z3637⟩,⟨(R u80 Z814 80),(R u37 Z1876 37),Z2830,Z3810⟩,⟨(R u21 Z1080 21),Z2053,Z3102,(R Z3936 u12 12)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4089,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1447,(R Z2381 u106 106),Z3427⟩,⟨(R u27 Z532 27),(R u42 Z1726 42),Z2650,Z3665⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1906 37),Z2882,Z3862⟩,⟨Z1129,(R (R u42 Z2142 42) u58 58),Z3158,Z3957⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4109,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1519,Z2414,Z3517⟩,⟨Z622,Z1787,(R u20 Z2667 20),Z3724⟩,⟨(R u20 Z943 20),Z1958,(R u57 Z2928 57),Z3883⟩,⟨(R u85 Z1171 85),Z2219,Z3211,Z3979⟩⟩,⟨⟨⟨Z406,Z4135,Z406,Z406⟩,Z1551,(R (R Z2457 u16 16) u44 44),Z3572⟩,⟨(R u80 Z710 80),Z1822,Z2753,Z3767⟩,⟨(R (R u20 Z1015 20) u28 28),(R u101 Z2000 101),(R u121 Z2944 121),Z3916⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u37 Z2278 37),(R u64 Z3266 64),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4011,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1293,(R u37 Z2296 37),(R u64 Z3275 64)⟩,⟨⟨Z429,Z4140,Z429,Z429⟩,(R u27 Z1571 27),(R u57 Z2490 57),Z3589⟩,⟨(R Z749 u16 16),(R Z1844 u44 44),Z2778,Z3776⟩,⟨(R u85 Z1060 85),Z2028,(R u121 Z3026 121),(R Z3921 u12 12)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4047,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z1355 27),(R u42 Z2347 42),Z3339⟩,⟨⟨Z499,Z4157,Z499,Z499⟩,(R u37 (R u1 Z1666 1) 37),Z2630,Z3645⟩,⟨(R u96 (R u80 Z819 80) 96),(R u101 Z1889 101),Z2840,Z3825⟩,⟨(R u21 Z1085 21),(R u57 (R u42 Z2067 42) 57),(R u57 Z3111 57),Z3941⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4097,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1462 21),Z2389,Z3463⟩,⟨(R Z559 u91 91),Z1751,Z2655,Z3707⟩,⟨(R u20 Z896 20),(R u37 Z1913 37),Z2892,Z3870⟩,⟨(R u21 Z1142 21),(R (R Z2191 u44 44) u59 59),(R u64 Z3172 64),Z3962⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4124,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u96 Z1527 96),Z2421,Z3525⟩,⟨(R Z668 u69 69),Z1799,(R (R Z2696 u84 84) u114 114),Z3752⟩,⟨(R u27 Z956 27),(R u37 Z1970 37),(R u121 Z2933 121),Z3899⟩,⟨(R u20 Z1194 20),Z2255,(R Z3237 u59 59),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4015,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2313 101),Z3317⟩,⟨⟨Z455,(R Z4144 u114 114),Z455,Z455⟩,(R u96 Z1588 96),Z2551,Z3604⟩,⟨(R u80 Z804 80),Z1865,Z2799,Z3783⟩,⟨(R u85 Z1068 85),Z2042,(R u121 Z3037 121),(R Z3928 u12 12)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2365,Z3375⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,(R u101 (R u65 Z1692 65) 101),Z2643,Z3653⟩,⟨(R u80 Z825 80),(R u101 Z1894 101),Z2850,Z3835⟩,⟨(R u85 Z1106 85),(R u121 Z2102 121),(R u57 Z3124 57),Z3949⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4101,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1496,Z2399,Z3491⟩,⟨(R u80 Z598 80),Z1770,Z2659,Z3713⟩,⟨Z903,(R u101 Z1933 101),(R Z2910 u128 128),Z3875⟩,⟨(R u85 Z1156 85),Z2201,Z3201,Z3972⟩⟩,⟨⟨⟨Z309,Z4128,Z309,Z309⟩,(R u96 Z1537 96),Z2427,Z3545⟩,⟨Z681,Z1809,(R u37 (R u21 Z2716 21) 37),Z3758⟩,⟨(R u20 Z990 20),(R u101 Z1986 101),(R u121 Z2937 121),Z3908⟩,⟨(R u96 Z1217 96),Z2259,(R Z3258 u128 128),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4038,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1319,(R u42 Z2330 42),Z3322⟩,⟨⟨(R u42 Z469 42),Z4148,(R u42 Z469 42),(R u42 Z469 42)⟩,(R Z1605 u91 91),(R Z2565 u58 58),Z3620⟩,⟨(R u80 Z810 80),Z1870,Z2811,Z3789⟩,⟨Z1076,Z2048,(R Z3099 u128 128),(R Z3933 u12 12)⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,(R u96 Z1433 96),(R Z2376 u106 106),Z3408⟩,⟨⟨(R u27 Z529 27),Z4165,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1712,Z2647,Z3660⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1901 101),(R u64 Z2861 64),Z3858⟩,⟨(R u85 Z1111 85),(R (R (R u42 Z2138 42) u44 44) u58 58),(R u121 Z3138 121),Z3954⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4106 u114 114),(R u20 Z147 20),(R u20 Z147 20)⟩,Z1510,Z2409,Z3509⟩,⟨Z615,Z1775,(R u20 Z2663 20),Z3719⟩,⟨(R (R Z933 u84 84) u114 114),(R u101 Z1939 101),(R u57 Z2925 57),Z3880⟩,⟨(R u85 Z1168 85),Z2214,(R Z3208 u128 128),Z3976⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4132,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1542 96),Z2434,Z3568⟩,⟨(R Z697 u16 16),Z1814,(R u101 (R u85 Z2742 85) 101),Z3762⟩,⟨(R (R u20 Z1011 20) u28 28),(R u101 Z1997 101),(R u121 Z2941 121),Z3913⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2269,(R Z3262 u128 128),(R Z4002 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4043,Z35,Z35⟩,Z1337,(R u42 Z2341 42),Z3328⟩,⟨⟨(R u42 Z479 42),Z4152,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u96 (R u80 Z1644 80) 96),(R Z2616 u59 59),Z3639⟩,⟨(R u96 (R u80 Z815 80) 96),(R u37 Z1879 37),Z2832,Z3813⟩,⟨(R u21 Z1081 21),Z2054,(R Z3103 u128 128),(R Z3937 u12 12)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4090,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1449 21),Z2382,Z3441⟩,⟨(R Z534 u12 12),(R u42 Z1727 42),(R u20 Z2651 20),Z3666⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1907 37),Z2886,Z3863⟩,⟨(R u21 Z1130 21),(R (R (R u42 Z2143 42) u44 44) u58 58),(R u64 Z3160 64),Z3958⟩⟩,⟨⟨⟨Z176,Z4110,Z176,Z176⟩,Z1520,Z2415,Z3519⟩,⟨(R Z640 u5 5),Z1788,Z2678,Z3735⟩,⟨(R u27 (R u20 Z944 20) 27),(R u37 Z1959 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3886⟩,⟨Z1180,Z2220,(R u64 Z3213 64),Z3980⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1553,(R u80 Z2465 80),Z3574⟩,⟨Z724,(R Z1839 u44 44),Z2764,Z3769⟩,⟨(R u21 Z1044 21),Z2009,(R u121 Z2945 121),Z3917⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u37 Z2284 37),(R u64 Z3267 64),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4012,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1296,Z2299,(R u64 Z3276 64)⟩,⟨⟨(R u65 Z434 65),(R Z4141 u114 114),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u27 Z1572 27),Z2511,Z3598⟩,⟨(R u80 Z751 80),Z1845,Z2793,Z3778⟩,⟨(R u85 Z1062 85),Z2029,(R u121 Z3027 121),(R Z3923 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4048,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1358 27),(R u42 Z2348 42),Z3341⟩,⟨⟨(R Z507 u106 106),Z4158,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u37 (R u1 Z1672 1) 37),Z2639,Z3649⟩,⟨(R u96 (R u80 Z820 80) 96),(R u101 Z1890 101),Z2841,Z3829⟩,⟨(R u21 Z1086 21),(R u57 (R u42 Z2070 42) 57),(R u57 Z3112 57),Z3942⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4098,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1467 21),Z2392,Z3467⟩,⟨(R u80 Z592 80),(R (R Z1762 u106 106) u114 114),(R u20 Z2656 20),Z3708⟩,⟨(R u20 Z897 20),(R u37 Z1914 37),(R Z2906 u128 128),Z3871⟩,⟨(R u21 Z1143 21),(R (R Z2193 u44 44) u59 59),Z3178,Z3964⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4125 u114 114),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1530 96),Z2424,Z3528⟩,⟨Z671,Z1800,(R (R Z2697 u84 84) u114 114),Z3754⟩,⟨Z981,(R u37 Z1972 37),(R u121 Z2934 121),Z3901⟩,⟨(R u20 Z1195 20),Z2256,Z3251,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2317 101),Z3318⟩,⟨⟨Z459,(R Z4145 u114 114),Z459,Z459⟩,(R u96 Z1589 96),Z2560,Z3610⟩,⟨(R u96 (R u80 Z806 80) 96),Z1866,(R Z2802 u114 114),Z3784⟩,⟨(R u85 Z1069 85),Z2043,(R u121 Z3039 121),(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2369,Z3384⟩,⟨⟨(R u27 Z524 27),Z4162,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u101 (R u65 Z1698 65) 101),Z2644,Z3654⟩,⟨Z830,(R u101 Z1895 101),Z2852,Z3840⟩,⟨(R u85 Z1107 85),(R u121 Z2106 121),Z3129,Z3951⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4102,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1500,Z2400,Z3495⟩,⟨(R u80 Z602 80),Z1771,(R u20 Z2660 20),Z3715⟩,⟨Z908,(R u101 Z1934 101),(R Z2911 u128 128),Z3876⟩,⟨(R u85 Z1157 85),Z2203,(R Z3205 u128 128),(R Z3973 u114 114)⟩⟩,⟨⟨⟨Z317,Z4129,Z317,Z317⟩,(R u96 Z1538 96),Z2428,Z3563⟩,⟨Z688,Z1810,(R u37 (R u21 Z2719 21) 37),Z3759⟩,⟨(R u20 Z992 20),(R u101 Z1987 101),(R u121 Z2938 121),Z3909⟩,⟨(R u96 Z1223 96),Z2266,(R Z3259 u128 128),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1332,(R u42 Z2335 42),Z3323⟩,⟨⟨Z476,Z4149,Z476,Z476⟩,(R u96 (R u80 Z1635 80) 96),(R Z2567 u58 58),Z3632⟩,⟨(R u96 (R u80 Z811 80) 96),(R u37 Z1873 37),Z2823,Z3791⟩,⟨(R u21 Z1077 21),Z2049,(R Z3100 u128 128),(R Z3934 u12 12)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4087 u114 114),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1436,(R Z2377 u106 106),Z3412⟩,⟨⟨Z530,Z4166,Z530,Z530⟩,(R u42 Z1723 42),Z2648,Z3661⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),Z2863,Z3859⟩,⟨(R u85 Z1112 85),(R (R (R u42 Z2140 42) u44 44) u58 58),(R u121 Z3143 121),Z3955⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4107,(R u20 Z151 20),(R u20 Z151 20)⟩,Z1517,Z2411,Z3512⟩,⟨Z619,Z1782,(R u20 Z2665 20),Z3721⟩,⟨Z936,(R u101 Z1940 101),(R u57 Z2926 57),Z3881⟩,⟨(R u85 Z1169 85),Z2217,Z3209,Z3977⟩⟩,⟨⟨⟨Z376,(R Z4133 u114 114),Z376,Z376⟩,Z1544,Z2435,Z3569⟩,⟨(R u80 Z698 80),Z1818,(R u101 (R u85 Z2745 85) 101),Z3763⟩,⟨(R (R u20 Z1013 20) u28 28),(R u101 Z1998 101),(R u121 Z2942 121),Z3914⟩,⟨(R u57 Z1242 57),(R Z2271 u106 106),Z3263,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1338,(R u42 Z2342 42),Z3331⟩,⟨⟨(R Z480 u12 12),Z4153,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u96 (R u80 Z1646 80) 96),(R Z2618 u59 59),Z3641⟩,⟨(R u80 Z816 80),(R u37 Z1880 37),Z2837,Z3817⟩,⟨(R u21 Z1082 21),Z2057,(R Z3104 u128 128),(R Z3938 u12 12)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4092,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1452 21),Z2383,Z3446⟩,⟨Z542,(R u42 Z1729 42),Z2652,Z3668⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1910 37),Z2888,Z3864⟩,⟨(R u21 Z1131 21),Z2170,(R u64 Z3162 64),Z3959⟩⟩,⟨⟨⟨Z182,Z4111,Z182,Z182⟩,(R Z1523 u32 32),Z2416,Z3521⟩,⟨(R Z644 u5 5),Z1791,Z2679,Z3742⟩,⟨(R u27 (R u20 Z945 20) 27),(R u37 Z1960 37),(R u121 Z2930 121),(R Z3895 u12 12)⟩,⟨Z1182,Z2221,(R u64 Z3220 64),Z3983⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4137,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u27 Z1565 27),(R u80 Z2468 80),Z3577⟩,⟨Z736,(R Z1840 u44 44),Z2770,Z3773⟩,⟨(R u21 Z1046 21),Z2011,(R u121 Z2973 121),(R Z3918 u12 12)⟩,⟨(R u121 Z1268 121),(R u37 Z2287 37),(R u64 Z3269 64),Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
