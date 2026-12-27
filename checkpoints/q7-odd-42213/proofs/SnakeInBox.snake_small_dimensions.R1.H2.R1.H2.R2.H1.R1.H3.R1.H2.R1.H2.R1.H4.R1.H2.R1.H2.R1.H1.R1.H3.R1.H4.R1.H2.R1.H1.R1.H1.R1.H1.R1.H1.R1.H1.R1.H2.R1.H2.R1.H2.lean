import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2687362 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 125907840344261) (lf 1085498367919390896) (lf 123157382692916)) (node (lf 117108257235091) (lf 7449862223) (lf 3359007) (lf 117108257235091)) (node (lf 95668787273862) (lf 122060220711062) (lf 3473749) (lf 95668787273862)) (node (lf 20804255794) (lf 1603336999258325028) (lf 3539325) (lf 20804255794))) (node (node (lf 13221601413) (lf 12027664488512367419398) (lf 8389615675) (lf 126457259802696)) (node (lf 10805780631) (lf 62128917192777) (lf 3309867) (lf 10805780631)) (node (lf 7315267629) (lf 123709890978005) (lf 3440993) (lf 7315267629)) (node (lf 68723839311931) (lf 1876169) (lf 1245208) (lf 68723839311931))) (node (node (lf 40134925950983) (lf 1477224663142154248) (lf 139104999932092) (lf 131956697071716)) (node (lf 10625756967207516225552) (lf 5839167571) (lf 3375425) (lf 10625756967207516225552)) (node (lf 62125695688745) (lf 6376054863) (lf 3457383) (lf 62125695688745)) (node (lf 4362592315) (lf 13429788193594314162220) (lf 1638472) (lf 4362592315))) (node (node (lf 7674638256168252833928) (lf 7315628109) (lf 3350935) (lf 7674638256168252833928)) (node (lf 55528894275589) (lf 1531274456545656852) (lf 3408201) (lf 55528894275589)) (node (lf 3959857203) (lf 123710025212065) (lf 3506545) (lf 3959857203)) (node (lf 12953559217) (lf 7449927727) (lf 126454441230366) (lf 12953559217)))) (node (node (node (lf 9798992004) (lf 117111747289221) (lf 811091) (lf 109964048269376)) (node (lf 810731505810817156) (lf 14966989007) (lf 3309861) (lf 810731505810817156)) (node (lf 22542605918217) (lf 14967070875) (lf 3408215) (lf 22542605918217)) (node (lf 1581237) (lf 1892455) (lf 3441023) (lf 1581237))) (node (node (lf 1105927) (lf 118210990497927) (lf 16980599003) (lf 125358553464916)) (node (lf 1302559) (lf 101553901350691461298487312) (lf 3391797) (lf 1302559)) (node (lf 12685025453) (lf 139103322218709) (lf 3539297) (lf 12685025453)) (node (lf 68723839311917) (lf 1974441) (lf 105563317338136) (lf 68723839311917))) (node (node (lf 40133852274697) (lf 647245) (lf 210014909087838) (lf 138554572243056)) (node (lf 123705863954577) (lf 5839151123) (lf 3506497) (lf 123705863954577)) (node (lf 62126769446957) (lf 123710025195679) (lf 3309933) (lf 62126769446957)) (node (lf 4362592287) (lf 139104396091565) (lf 1867876) (lf 4362592287))) (node (node (lf 14161191059) (lf 14832738501) (lf 3482023) (lf 14161191059)) (node (lf 810742502202318980) (lf 990909030104334484) (lf 3539273) (lf 810742502202318980)) (node (lf 12148170899) (lf 123709957996704) (lf 3506547) (lf 12148170899)) (node (lf 1613893) (lf 131957436039342) (lf 109962437656616) (lf 1613893)))) (node (node (node (lf 4630585349) (lf 1630279) (lf 2056419) (lf 125357211287616)) (node (lf 118208171532423) (lf 14966972559) (lf 3408169) (lf 118208171532423)) (node (lf 1333091880732491784) (lf 68725987057755) (lf 3539287) (lf 1333091880732491784)) (node (lf 1581209) (lf 1612345298024710182) (lf 1179664) (lf 1581209))) (node (node (lf 4765048839) (lf 127008023044231) (lf 68727732019261) (lf 123159664394326)) (node (lf 18144022437905) (lf 123709085556937) (lf 3522869) (lf 18144022437905)) (node (lf 3288719399) (lf 53332690034775) (lf 3391845) (lf 3288719399)) (node (lf 139100906021045) (lf 68727060930661) (lf 123155503644696) (lf 139100906021045))) (node (node (lf 6198790635083801870468) (lf 1794253) (lf 1720442135247568958) (lf 6198790635083801870468)) (node (lf 123708011454609) (lf 14295916691) (lf 3227973) (lf 123708011454609)) (node (lf 62126769446929) (lf 122610245099679) (lf 3285391) (lf 62126769446929)) (node (lf 1581121) (lf 1080994217999302828) (lf 92369580261406) (lf 1581121))) (node (node (lf 29138736029715) (lf 8707854109071898083468) (lf 3293455) (lf 29138736029715)) (node (lf 2751782919) (lf 1540282755446358086) (lf 3260747) (lf 2751782919)) (node (lf 1387141674136125460) (lf 194620404039779) (lf 3187075) (lf 1387141674136125460)) (node (lf 55531042054213) (lf 62129856946225) (lf 125355600674856) (lf 55531042054213)))) (node (node (node (lf 78582687194285503361908741) (lf 47833655336967) (lf 137454121795762) (lf 116561655005256)) (node (lf 153933775577108) (lf 62128917192783) (lf 3522857) (lf 153933775577108)) (node (lf 1433773) (lf 68725987057741) (lf 3342685) (lf 1433773)) (node (lf 4094124083) (lf 1974503) (lf 109960827043856) (lf 4094124083))) (node (node (lf 11208417415) (lf 40136939708425) (lf 14020088513050138345532) (lf 125359358771296)) (node (lf 53330676293663) (lf 123709085524113) (lf 3473719) (lf 53330676293663)) (node (lf 7449600047) (lf 6510338127) (lf 3539301) (lf 7449600047)) (node (lf 864795044787683500) (lf 68727060930605) (lf 1294366) (lf 864795044787683500))) (node (node (lf 113810124972175) (lf 6241787981) (lf 3252619) (lf 113810124972175)) (node (lf 29139809902597) (lf 51132995510293) (lf 3227975) (lf 29139809902597)) (node (lf 106114751766673) (lf 1585320401457348688) (lf 3408241) (lf 106114751766673)) (node (lf 1441187619047702560) (lf 62129856897071) (lf 116558836432926) (lf 1441187619047702560))) (node (node (lf 46730922074117) (lf 5436465167) (lf 3424537) (lf 46730922074117)) (node (lf 6912598055) (lf 1540282755446358086) (lf 3342673) (lf 6912598055)) (node (lf 12685058197) (lf 55531981545509) (lf 3416479) (lf 12685058197)) (node (lf 55531042021381) (lf 1657386792661942320) (lf 105565196386356) (lf 55531042021381))))) (node (node (node (node (lf 1106053) (lf 125908377215173) (lf 1007715) (lf 125356405981236)) (node (lf 117110136283283) (lf 7449731087) (lf 3293473) (lf 117110136283283)) (node (lf 126455112851590) (lf 6376104027) (lf 3490133) (lf 126455112851590)) (node (lf 20804157478) (lf 1603340847750348836) (lf 3359103) (lf 20804157478))) (node (node (lf 11074183301) (lf 12027736546106405347334) (lf 1007707) (lf 131954818023496)) (node (lf 10805780629) (lf 53331750363153) (lf 3326251) (lf 10805780629)) (node (lf 4094009381) (lf 139103322218715) (lf 3473761) (lf 4094009381)) (node (lf 68723570860085) (lf 1876137) (lf 86871619387416) (lf 68723570860085))) (node (node (lf 22541666164741) (lf 1477224663142137864) (lf 139104060407996) (lf 138553766936676)) (node (lf 88521357598865) (lf 6107603027) (lf 3408193) (lf 88521357598865)) (node (lf 62126769446959) (lf 6376054815) (lf 3506535) (lf 62126769446959)) (node (lf 4362592303) (lf 13429788191944442740780) (lf 1736788) (lf 4362592303))) (node (node (lf 10134659219) (lf 14027432133) (lf 3416479) (lf 10134659219)) (node (lf 10773132750418941878276) (lf 120960574963908) (lf 3424585) (lf 10773132750418941878276)) (node (lf 3557187603) (lf 123710025113761) (lf 3539313) (lf 3557187603)) (node (lf 12953559201) (lf 13503521126143398363182) (lf 131951999451166) (lf 12953559201)))) (node (node (node (lf 1089541) (lf 125908377182341) (lf 811059) (lf 116561118134336)) (node (lf 118208171548823) (lf 16040730831) (lf 3211559) (lf 118208171548823)) (node (lf 1333091880732508196) (lf 9224371956933029675162) (lf 3424599) (lf 1333091880732508196)) (node (lf 1482921) (lf 61029808136231) (lf 3506559) (lf 1482921))) (node (node (lf 2617319431) (lf 127008023109831) (lf 16980598971) (lf 126458065109076)) (node (lf 10551960982613844549646) (lf 123709085573321) (lf 3424565) (lf 10551960982613844549646)) (node (lf 15906250925) (lf 139103322218701) (lf 3309923) (lf 15906250925)) (node (lf 68723570810925) (lf 1646761) (lf 109961363914776) (lf 68723570810925))) (node (node (lf 40134926016521) (lf 745551) (lf 210014909087806) (lf 40134926016521)) (node (lf 123708011454623) (lf 6107586579) (lf 3522881) (lf 123708011454623)) (node (lf 35737416572945) (lf 123710025162959) (lf 3342701) (lf 35737416572945)) (node (lf 516155) (lf 132507057627309) (lf 1884262) (lf 516155))) (node (node (lf 10403111059) (lf 15906480325) (lf 3514795) (lf 10403111059)) (node (lf 1368103) (lf 120960574849172) (lf 3162443) (lf 1368103)) (node (lf 1482805) (lf 123709823778976) (lf 3539315) (lf 1482805)) (node (lf 46734412161093) (lf 131407076245678) (lf 116559507521576) (lf 46734412161093)))) (node (node (node (lf 2483200005) (lf 47834058006599) (lf 2056403) (lf 126456722931776)) (node (lf 711652314142883974) (lf 1712209) (lf 3424553) (lf 711652314142883974)) (node (lf 1384585) (lf 68725718605909) (lf 3178845) (lf 1384585)) (node (lf 1384601) (lf 1612349146650951718) (lf 86871082516496) (lf 1384601))) (node (node (lf 10134560903) (lf 1035941177416278150) (lf 1711436586065690716) (lf 125358687682646)) (node (lf 35736342749209) (lf 132506252353741) (lf 3359031) (lf 35736342749209)) (node (lf 7449485359) (lf 6510338139) (lf 3424613) (lf 7449485359)) (node (lf 139101174472885) (lf 62129722662989) (lf 125354526933016) (lf 139101174472885))) (node (node (lf 7379454317793297612932) (lf 1794255) (lf 3162371) (lf 7379454317793297612932)) (node (lf 864779649745617040) (lf 14698602707) (lf 3260741) (lf 864779649745617040)) (node (lf 91882494649641645491191824) (lf 122609976598687) (lf 3309935) (lf 91882494649641645491191824)) (node (lf 35738356260897) (lf 1957999) (lf 98966650126366) (lf 35738356260897))) (node (node (lf 46730922074131) (lf 5436465223) (lf 3277077) (lf 46730922074131)) (node (lf 6912548903) (lf 188022797295698) (lf 3293515) (lf 6912548903)) (node (lf 1387137825643986964) (lf 15436906723) (lf 3219847) (lf 1387137825643986964)) (node (lf 46734143692805) (lf 62129856716849) (lf 126455112319016) (lf 46734143692805)))) (node (node (node (lf 10000343173) (lf 56629748359175) (lf 2056315) (lf 117661166649416)) (node (lf 153933305774088) (lf 53331750395977) (lf 3162411) (lf 153933305774088)) (node (lf 1532079) (lf 68725718556749) (lf 3318163) (lf 1532079)) (node (lf 12685107355) (lf 1892553) (lf 116557896908816) (lf 12685107355))) (node (node (lf 13355901063) (lf 44535120437257) (lf 1711436585126035516) (lf 126458870415456)) (node (lf 35736342700049) (lf 132506252353681) (lf 3506487) (lf 35736342700049)) (node (lf 8781505959783715618958) (lf 6510338079) (lf 3359079) (lf 8781505959783715618958)) (node (lf 1135012671898730668) (lf 68726792429645) (lf 1376296) (lf 1135012671898730668))) (node (node (lf 927828394321764486) (lf 5436448781) (lf 3260675) (lf 927828394321764486)) (node (lf 55528894308389) (lf 1531274456545771588) (lf 3293511) (lf 55528894308389)) (node (lf 132503030833297) (lf 1585320401457348640) (lf 3441009) (lf 132503030833297)) (node (lf 1441187619047604256) (lf 7584211023) (lf 117658348077086) (lf 1441187619047604256))) (node (node (lf 46732801155093) (lf 6375989319) (lf 3473689) (lf 46732801155093)) (node (lf 6912532487) (lf 122060220809414) (lf 3375445) (lf 6912532487)) (node (lf 846776247694688404) (lf 59930162274341) (lf 3441021) (lf 846776247694688404)) (node (lf 11953868503918762827780) (lf 1657386792527724592) (lf 109963242962996) (lf 11953868503918762827780))))) (node (node (node (node (lf 1204357) (lf 117111478853765) (lf 1007699) (lf 126455917625396)) (node (lf 117108257235077) (lf 100949364644900102929432590) (lf 3178789) (lf 117108257235077)) (node (lf 1384489) (lf 6376087635) (lf 3539285) (lf 1384489)) (node (lf 20804255782) (lf 15906676933) (lf 3383707) (lf 20804255782))) (node (node (lf 13221666949) (lf 12027736550504854511622) (lf 1007675) (lf 117661971955796)) (node (lf 720660063086346376) (lf 62127843385361) (lf 3178801) (lf 720660063086346376)) (node (lf 7315234853) (lf 139103053766869) (lf 3490145) (lf 7315234853)) (node (lf 35738221977645) (lf 15369576617) (lf 92369177608216) (lf 35738221977645))) (node (node (lf 40133852209157) (lf 13490512069) (lf 8255168575) (lf 131956831289446)) (node (lf 106113677910169) (lf 5704933395) (lf 3440961) (lf 106113677910169)) (node (lf 35737416605737) (lf 6375989279) (lf 3539303) (lf 35737416605737)) (node (lf 532543) (lf 139104396091621) (lf 1753174) (lf 532543))) (node (node (lf 10403094675) (lf 14832771277) (lf 3449251) (lf 10403094675)) (node (lf 10773348923201055662084) (lf 120960574963860) (lf 3457353) (lf 10773348923201055662084)) (node (lf 483379) (lf 123709958095056) (lf 3359091) (lf 483379)) (node (lf 12953460897) (lf 131407143362735) (lf 98967321215016) (lf 12953460897)))) (node (node (node (lf 1409359877) (lf 1026932878649892996) (lf 679987) (lf 117660629778496)) (node (lf 118207768879239) (lf 14966972615) (lf 3227943) (lf 118207768879239)) (node (lf 1333088032240467976) (lf 1810525) (lf 3473751) (lf 1333088032240467976)) (node (lf 1482905) (lf 1612349146651181126) (lf 3539327) (lf 1482905))) (node (node (lf 4764803079) (lf 118211393151111) (lf 138555311210682) (lf 131955623329876)) (node (lf 8191210140627843072142) (lf 132506252353743) (lf 3473717) (lf 8191210140627843072142)) (node (lf 12684992677) (lf 139103053717709) (lf 3342691) (lf 12684992677)) (node (lf 11658630518499585720364) (lf 1080990369708572840) (lf 116558433779736) (lf 11658630518499585720364))) (node (node (lf 40134926082057) (lf 181425459019852) (lf 210014908956734) (lf 40134926082057)) (node (lf 123705863905425) (lf 14430150867) (lf 3547567) (lf 123705863905425)) (node (lf 62126769446953) (lf 123710025162911) (lf 3211631) (lf 62126769446953)) (node (lf 516143) (lf 139104127590605) (lf 1966192) (lf 516143))) (node (node (lf 7748434236364146507923) (lf 13758931085) (lf 3547567) (lf 7748434236364146507923)) (node (lf 3154452519) (lf 1761367) (lf 3195211) (lf 3154452519)) (node (lf 29140480991253) (lf 1859683) (lf 3252619) (lf 29140480991253)) (node (lf 55530505183301) (lf 1974385) (lf 117659019165736) (lf 55530505183301)))) (node (node (node (lf 4630683653) (lf 56630151028807) (lf 1859795) (lf 131954281152576)) (node (lf 1253401) (lf 53331750412361) (lf 3457321) (lf 1253401)) (node (lf 385069) (lf 53332555767885) (lf 3277149) (lf 385069)) (node (lf 105565197238424) (lf 1071983720075411622) (lf 92368640737296) (lf 105565197238424))) (node (node (lf 13355786375) (lf 1646665) (lf 1711436586065690684) (lf 126458199326806)) (node (lf 53328528793625) (lf 123709085556881) (lf 3408183) (lf 53328528793625)) (node (lf 4228243495) (lf 53332690001999) (lf 3457381) (lf 4228243495)) (node (lf 139101174472877) (lf 62129722662957) (lf 126454038577176) (lf 139101174472877))) (node (node (lf 112161729912964) (lf 14631420108) (lf 3187075) (lf 112161729912964)) (node (lf 29140078370853) (lf 14430134419) (lf 3293509) (lf 29140078370853)) (node (lf 106114751783057) (lf 1004422578034032798) (lf 3342703) (lf 106114751783057)) (node (lf 11806208975238779502624) (lf 7584211047) (lf 105563719991326) (lf 11806208975238779502624))) (node (node (lf 46732801122323) (lf 6376005711) (lf 3375385) (lf 46732801122323)) (node (lf 56627600613383) (lf 188022327492678) (lf 3342667) (lf 56627600613383)) (node (lf 1387141674136010772) (lf 1876069) (lf 3375485) (lf 1387141674136010772)) (node (lf 55530236715013) (lf 1657386792662171728) (lf 131952670539816) (lf 55530236715013)))) (node (node (node (lf 13221568645) (lf 56630687948871) (lf 1024123) (lf 123158724870216)) (node (lf 153933775577096) (lf 62127843418185) (lf 3195179) (lf 153933775577096)) (node (lf 12483674284) (lf 12839492374438441861196) (lf 3375457) (lf 12483674284)) (node (lf 1548349) (lf 1892521) (lf 125353990062096) (lf 1548349))) (node (node (lf 22541666164743) (lf 1477224663142154308) (lf 139105000063196) (lf 131956428636256)) (node (lf 53328528744465) (lf 8855378520966094717072) (lf 3522871) (lf 53328528744465)) (node (lf 1450033) (lf 6376087639) (lf 3408231) (lf 1450033)) (node (lf 1564735) (lf 68726792429613) (lf 1474612) (lf 1564735))) (node (node (lf 7674566190327676371080) (lf 6241755205) (lf 3293443) (lf 7674566190327676371080)) (node (lf 55528088969221) (lf 1531274456545771540) (lf 3342663) (lf 55528088969221)) (node (lf 7084346957107568115856) (lf 1585320401457250336) (lf 3457393) (lf 7084346957107568115856)) (node (lf 1441187618913386528) (lf 7584210991) (lf 123155906297886) (lf 1441187618913386528))) (node (node (lf 46732801122309) (lf 7449731143) (lf 3490073) (lf 46732801122309)) (node (lf 10847144907794660253702) (lf 122060220809366) (lf 3391829) (lf 10847144907794660253702)) (node (lf 4228276263) (lf 1603340847750594628) (lf 3473789) (lf 4228276263)) (node (lf 11953940561512800755716) (lf 16175177937) (lf 116560312827956) (lf 11953940561512800755716))))) (node (node (node (node (lf 1204359) (lf 125908377247941) (lf 1007667) (lf 131953475846196)) (node (lf 117110136283269) (lf 14027448519) (lf 3227941) (lf 117110136283269)) (node (lf 26940786663461) (lf 16846151899) (lf 3359063) (lf 26940786663461)) (node (lf 170428463464486) (lf 1062975421309026468) (lf 3408255) (lf 170428463464486))) (node (node (lf 13221798021) (lf 118211393167559) (lf 8255135803) (lf 123159530176596)) (node (lf 102265185853586) (lf 62128917192721) (lf 3375413) (lf 102265185853586)) (node (lf 7315365933) (lf 123709890928845) (lf 3514795) (lf 7315365933)) (node (lf 68723839311925) (lf 1974473) (lf 98966247473176) (lf 68723839311925))) (node (node (lf 22541666230281) (lf 936859236700815496) (lf 7449862207) (lf 138553901154406)) (node (lf 123705863954585) (lf 6107619411) (lf 3473729) (lf 123705863954585)) (node (lf 62125695672361) (lf 123710025195735) (lf 3178861) (lf 62125695672361)) (node (lf 4362592303) (lf 139104396091597) (lf 1835104) (lf 4362592303))) (node (node (lf 12013707411) (lf 15906513101) (lf 3457285) (lf 12013707411)) (node (lf 10773348927599370608644) (lf 117112082825364) (lf 3490121) (lf 10773348927599370608644)) (node (lf 417811) (lf 123709958095008) (lf 3391859) (lf 417811)) (node (lf 869299194305052832) (lf 131957436235982) (lf 105564391079976) (lf 869299194305052832)))) (node (node (node (lf 2483101701) (lf 1026937276964839556) (lf 1666398938913718322) (lf 123158187999296)) (node (lf 118208171532435) (lf 13893165199) (lf 3375401) (lf 118208171532435)) (node (lf 1333091880732508168) (lf 53332555817045) (lf 3490135) (lf 1333091880732508168)) (node (lf 1581225) (lf 1612349146651181094) (lf 83572547584016) (lf 1581225))) (node (node (lf 2617368583) (lf 127007486173319) (lf 2072701) (lf 138552693194836)) (node (lf 1318945) (lf 123709085573265) (lf 3506485) (lf 1318945)) (node (lf 15906349229) (lf 1826911) (lf 3375461) (lf 15906349229)) (node (lf 11658900736126696767532) (lf 1941613) (lf 117657945423896) (lf 11658900736126696767532))) (node (node (lf 110511187435657) (lf 1695949) (lf 210014103650366) (lf 110511187435657)) (node (lf 123708011454617) (lf 14698586323) (lf 3178821) (lf 123708011454617)) (node (lf 62125695639569) (lf 123710025097375) (lf 3244399) (lf 62125695639569)) (node (lf 516127) (lf 139104127393965) (lf 2064508) (lf 516127))) (node (node (lf 1220629) (lf 15906611405) (lf 3383707) (lf 1220629)) (node (lf 56628003282983) (lf 52232641470535) (lf 3244363) (lf 56628003282983)) (node (lf 1387141674136125476) (lf 6913040483) (lf 3449251) (lf 1387141674136125476)) (node (lf 42336097181701) (lf 62129856946257) (lf 123156577386536) (lf 42336097181701)))) (node (node (node (lf 4630814725) (lf 56630687899719) (lf 1728691) (lf 138551351017536)) (node (lf 1261025489527668744) (lf 62127843434569) (lf 3506473) (lf 1261025489527668744)) (node (lf 163831125229612) (lf 68725987057749) (lf 3293533) (lf 163831125229612)) (node (lf 4228358203) (lf 1892581) (lf 105562780467216) (lf 4228358203))) (node (node (lf 13355835527) (lf 44535120453701) (lf 1711436586065559612) (lf 131955757547606)) (node (lf 35736342749201) (lf 132506252353737) (lf 3424567) (lf 35736342749201)) (node (lf 7449468967) (lf 6510338135) (lf 3506533) (lf 7449468967)) (node (lf 139100905971885) (lf 68727060930637) (lf 131951596797976) (lf 139100905971885))) (node (node (lf 9961593105863934074886) (lf 5436448837) (lf 3227907) (lf 9961593105863934074886)) (node (lf 55528357437477) (lf 1744981) (lf 3211591) (lf 55528357437477)) (node (lf 132503030849681) (lf 1843297) (lf 3375473) (lf 132503030849681)) (node (lf 1441187619047702576) (lf 62129856897103) (lf 109961766567966) (lf 1441187619047702576))) (node (node (lf 29138736029701) (lf 7449747535) (lf 3408153) (lf 29138736029701)) (node (lf 3154436103) (lf 188022797295686) (lf 3359055) (lf 3154436103)) (node (lf 12148170901) (lf 59930162520101) (lf 3391869) (lf 12148170901)) (node (lf 55531042086981) (lf 1657386792662171696) (lf 138549740404776) (lf 55531042086981)))) (node (node (node (lf 11074117765) (lf 56630687883271) (lf 8389615707) (lf 125357748158536)) (node (lf 1261025489527668744) (lf 62128917192781) (lf 3244331) (lf 1261025489527668744)) (node (lf 4094042157) (lf 12839492372788973043788) (lf 3408225) (lf 4094042157)) (node (lf 35738222026805) (lf 1974501) (lf 131951059927056) (lf 35738222026805))) (node (node (lf 40133852209159) (lf 1477220814650114056) (lf 139105000063164) (lf 126459138850916)) (node (lf 53330676293657) (lf 1728595) (lf 3178813) (lf 53330676293657)) (node (lf 35737416622121) (lf 6376087583) (lf 3424615) (lf 35737416622121)) (node (lf 4362592315) (lf 13429734148748914294828) (lf 1572928) (lf 4362592315))) (node (node (lf 7674638247921714299016) (lf 7315497029) (lf 3326211) (lf 7674638247921714299016)) (node (lf 55528894341157) (lf 1531270608053633044) (lf 3375433) (lf 55528894341157)) (node (lf 434227) (lf 1585320401323032608) (lf 3482023) (lf 434227)) (node (lf 12953575585) (lf 7449927759) (lf 125354929586206) (lf 12953575585))) (node (node (lf 10182981059645083369476) (lf 5302181903) (lf 3522841) (lf 10182981059645083369476)) (node (lf 127005338427527) (lf 118211594469526) (lf 3424597) (lf 127005338427527)) (node (lf 170428463464486) (lf 1603340847750594596) (lf 3506557) (lf 170428463464486)) (node (lf 117111747322053) (lf 16175177905) (lf 117659824472116) (lf 117111747322053))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1482325c21705e1 0x1132326c4790ade 0x19460e7864f883a 0xb6a329c2c105e5) (w 0x113232ac433080a 0x15e42984657880a 0x57c03d81708cb3 0x19762c285068cb7)) (q (w 0x102c0c1465f89be 0x11ac2a084bb0722 0xbdc286850f08d2 0x12ca234c21701e6) (w 0x198e23a86618b0a 0x57c04c86658302 0xcec328466780f6 0x19ae2bc85768cd3))) (q (q (w 0x45c0e680ed02fd 0x1164242849f01ca 0x4229845708aa 0x19be1ea844a8cdb) (w 0xb941e280250419 0xb3c214843d05c6 0x19603280a68ce3 0xbcc053c65d08e9)) (q (w 0x113420381808ce7 0x11ac2c484bb0ceb 0x19de285850f08ca 0xb9233cc40d05e5) (w 0x60233dc43d0826 0xb0416e467d82be 0x1a062c285828cff 0x89c18046838aea)))) (q (q (q (w 0x81417346858696 0x19ac2ac4687810e 0x1a2e1fa84330d13 0x179a346c40308a1) (w 0x160c227468f8326 0xdbc1c6469188de 0x75434884c08d27 0x141c2c284fa83ab)) (q (w 0x1a36346838c8d23 0x1a3a34ac5790985 0x15cc276468f8322 0x33c06285dc89db) (w 0x160c2c2851c818b 0x103a34bc35d0bbb 0x11322b2c46f0aca 0x1a66260846f0b06))) (q (q (w 0x127234dc56f0955 0x157c286469d8ae6 0x1984253469f8a82 0x1a8e20483808d43) (w 0x147c352c57909f9 0x179c1d186108d4f 0x1aae1d085b28d53 0x149c29246ad8b56)) (q (w 0x1abe34a84a88a4b 0x1a3c2d2818f0b51 0x1ac62b784fe8d1f 0x140c23584af02e5) (w 0x1ad620284488d67 0x7fc17146b785e2 0x1aee0e2844c8d73 0x13040ed46bd883a))))) (q (q (q (q (w 0x15d235fc58308de 0x198426046c18b0a 0x1b160c985ba8d87 0x5fa363c1c503b5) (w 0xadc1b546c98966 0x1b360af81728d97 0x110a367c5850aad 0x146c27946d1878a)) (q (w 0x1b4e08b824d0942 0x9fe13f82830d6d 0x128a0d9c1b30881 0xe02141c11708c2) (w 0x10ac08e44a38816 0x1b561ea844e8d6f 0x110a36bc5790951 0x149c25746d9878e))) (q (q (w 0x1acc16f46db8a06 0x14d42af85008d67 0x1b7e1c082df0dbb 0x140a370c22905fd) (w 0xebc22146e38a4e 0x1b9e1a683008dcb 0x14bc374c5850a75 0x1bb6211844c8dd7)) (q (w 0xc2a377c4070899 0x103416f46f18852 0x128625081168de7 0x160e22586cf0b05) (w 0x19ba367c26904a9 0x195c17946bf8d7e 0x1b0e36181d88deb 0x15ea34dc69b0af5)))) (q (q (q (w 0x1a6c21b46f78ade 0x2237dc1750df3 0x29237ec0850102 0x107421b404f809e) (w 0x11bc2598184814b 0x1c060ed84c10dff 0x12cc381c1c502fd 0x1b0c0bf470588de)) (q (w 0x1a542bb46c3838a 0x12a42bc84908d2b 0x124c2b784c48e0f 0xbe423685108e13) (w 0x1c14260470b897a 0xcdc17847058d8e 0x1c3e23785070e1b 0x22388c40d02e1))) (q (q (w 0x13b42a6471380c6 0x71c276c3e3049a 0x16242b7850a8a9b 0x7240ed450b85e2) (w 0x15bc27147158172 0x12da38cc5210e2f 0x1c6e2c484b78ade 0x163a38ec44d02fe)) (q (w 0x15b422b471f8096 0x1c8e0db811c8e43 0x124a392c02301d1 0x1c9e2ad84938ade) (w 0x13ba0d8c1b10e45 0x1c8612680010e42 0x1c8e2318577086d 0x13ba394c15f02dd)))))) (q (q (q (q (q (w 0x15e4270472b8ada 0x11bc364472d89fa 0x1cbe205817e8d93 0xe02398c15f02fd) (w 0x198426f473381b6 0x117e230845e8e6b 0x14c416d840906f9 0x143a230c46309fa)) (q (w 0x1cde25d85318a4e 0x10ca39cc0db0215 0x714398473b883a 0x1cfe06d83828e7b) (w 0x1d0630881f10c11 0x76a3a1c2a106bd 0x1a5421a4745829a 0x1d2639b81828e8f))) (q (q (w 0x125c3a5c52709cd 0x11fe236847e892f 0x134120474d813e 0x1d460f882da8e9f) (w 0x60a3a9c6b10af5 0xb72237c46f0966 0x140c3aac437080a 0x12bc232846b0af6)) (q (w 0x127c08b446b8956 0x422b8459093f 0x116422b80008957 0x11660ce865a88af) (w 0x103423284ff05b9 0x11ac21b81710af6 0x13fe02685c088cb 0x188c05f81c50e89)))) (q (q (q (w 0x8fa3a2c5e90c12 0x7c43014757809a 0x69c23247598bf6 0xa0c2aa475b80f6) (w 0x1d7612f84328aab 0x12f224cc46d0931 0xa8412044bd88da 0x1ec366475f809a)) (q (w 0x11b623684b08d9b 0x1d860fc81f30c3d 0x5c23b1c71906bd 0x1ec235c40708d6) (w 0xb723adc75b034e 0xdf23b2c4330ea6 0x13bc12647678806 0x15762af855c89df))) (q (q (w 0x11da3b4c1f10479 0x3a23b5c4a90af2 0x1964270476d825a 0x1dc60a687388edf) (w 0x5ca3b9c6590921 0x714333477580f6 0x2fc2df4667817e 0x13962af84e48eef)) (q (w 0x1ec2de477988f6 0x1df63bc809e8ef7 0x1aea3bfc72d05bd 0xa9c2cc4781880e) (w 0x13140ed42a78542 0x13402485948f07 0x27c326835e8f0b 0x1bbe37787028f0f))))) (q (q (q (q (w 0x1e260c286630139 0x11da3c5c1c5009a 0x1e3e16f878d8d4a 0x114e22a84530001) (w 0xb7222ac1cf0309 0x13f623b846309fa 0x11ec3c8c55f0929 0x1e5605382f48f27)) (q (w 0x14723cbc2c10132 0x1d2417a47998e1e 0x1dd623687748f37 0x131423cc56f08f1) (w 0xf8c0e085548f3b 0x1556224844d0272 0xb923cfc15f0305 0x9523d0c06f061a))) (q (q (w 0xd723d1c32d064a 0x1e7404e43f387e6 0x1e96026809c8f3b 0x10da3d3c0db0219) (w 0x12a42bb8171080e 0x1de404e446388c6 0x15de19b85ec8953 0xd6c037874d0a51)) (q (w 0x1ea60c685bc8e9b 0xe0a3d5c4df0ed1 0x1cf23d6c5270a6e 0x1dc424a855f0972) (w 0x1ebe2c2848e892b 0x7c07444b38966 0x15cc24e8116803f 0x127618b85c281d3)))) (q (q (q (w 0xbd22b9c3b10865 0x15ca39bc1870e6e 0x46c0dd47b18afe 0x1d4c16d41bb8232) (w 0x43a3d9c1f10876 0xb3417347278e4e 0x1ede2c2852e8f6b 0x5cc3dcc40b06fd)) (q (w 0x15bc25885330f77 0x12c62c0857b099a 0x43a3dec1c50f11 0x160c1fb47bf809a) (w 0x1f06204838c8b07 0x16223e1c3d50891 0x1a7424547c58ade 0x1cb4121448b822e))) (q (q (w 0x1bde37b85328d3b 0xbea3e3c383086a 0xd1c17d47c98696 0x100c21947cb85a6) (w 0x1a4416e47cd86fa 0x11c2cc47cf8ca6 0x149c2a147d1809a 0x1f563a082de8fa7)) (q (w 0xbd2360c6c10a75 0x139a3ebc3930d3e 0x1dbc11f44e78fa6 0xf7c1f086d28edf) (w 0x1f6620483908fa7 0x156a3edc65f047d 0x14fc1fb855b8ade 0xbd23eec3b1071e))))))) (q (q (q (q (q (q (w 0x85c33f86918d22 0xf543ee467f8582 0xd0c32847dd86de 0x61c20682f88fbf) (w 0xe420c3c4b90a1a 0x143c20585270a86 0x61a17cc2f50e6e 0xdaa0c3c1cf0686)) (q (w 0x14ca287c32b0562 0x1b741be45338ade 0x1b761d7843e8a87 0x150239bc7c50a7d) (w 0x1d6416f45418abe 0xda23e2c2350582 0xd2c1b447e1869a 0x1ebc29d47e3855a))) (q (q (w 0x1ebe1d884348a77 0x1f1e0f883b10f8d 0x140a11dc23b0705 0x1bdc21c45038f5a) (w 0x157c29a44398706 0x138e2ad84e28a6b 0x12c152824307f6 0x1bde3ec82f48ab7)) (q (w 0xbd41c087b70a0d 0x141e1b7821703e2 0x1a26219868907f5 0xdaa3d6c1e90485) (w 0x117c00047b784ce 0x1a2620e868888bf 0x7523ecc21705f1 0xdbc1c741d587aa)))) (q (q (q (w 0xd0c0e481d48fcb 0x5340a5859e83ab 0x132e26684ca8fcf 0x133610b836f0721) (w 0x16da3f4c41b087d 0x18b22c7c58f029e 0x16623f5c59b029e 0x14fa2ccc623029e)) (q (w 0xca4172453f8ade 0x1fb619783668adf 0x18523e7c2c10f9d 0x1fc62cb87ef829e) (w 0x1342281c50305b5 0x1cae0fe824d0e56 0x1fce21e8411070d 0x9fa3fac6b70881))) (q (q (w 0x53c2ad427f8682 0x117622e80008ab7 0x62000c45b0001 0x126c08b401988ce) (w 0x116e275824c822f 0x932233c4f10499 0x13d4126449b89e6 0xa1627b8284849b)) (q (w 0xdc2275c52d06e1 0x159c20743718a56 0x13ce2b5840e89e3 0x1202207c569081d) (w 0x161414244818b0a 0x13c62bc84f0850b 0x11f200cc55f0031 0x15c408b447d8a4e))))) (q (q (q (q (w 0x116e2b8845a822f 0x1232243c56d090d 0x15b4268448d8ada 0x13662b684d889a3) (w 0x2269c55109a5 0x154423340018aa2 0x11c628d847088cf 0x1352241c51b0905)) (q (w 0x146c26d44d58a36 0x13d628d851689b7 0x126a22ec51b08b9 0x944338449b8a36) (w 0x145e06d87ba89ef 0x128e06d84a302dd 0x12aa28dc1a70b9d 0x128a293c16302c2))) (q (q (w 0x5ba251c6d70cb2 0x15ec23685330f72 0x36c1d884350b02 0x14b625e81808a57) (w 0x4bc22045518b1a 0x9ac209855f87a2 0xca433d82e505d6 0x15a60e7867c8acf)) (q (w 0xe04090825f0da5 0x86422b456b86fe 0x15b617982f70592 0x15c630383d50c09) (w 0x10f22bcc1a70b79 0x19dc329455f8abe 0x12b429a837e8b0b 0x14ac0b786718806)))) (q (q (q (w 0xba23dcc3b101b6 0x101c3dc47bb83d2 0x2fc3a1452b8a56 0x133e26781fa8f73) (w 0xdfc1be845b01ba 0xc5c18c82a10532 0x10ec1fd8403083e 0x1964335855d0f5e)) (q (w 0xec40ee84c3098e 0xb0c390443b829a 0xa8412147f7858a 0x27c3c682e08ff3) (w 0x1d8e3b182428ff7 0x1b5c35286f302e1 0x110409586b68de7 0x11ac232412b8886))) (q (q (w 0x3bc07a84aa88cb 0x5640aa811c81eb 0xf54079838e88d7 0x1ff631586b786de) (w 0x932376c3330dd9 0xbfa14cc299053e 0x3cc3f2429f8826 0x200623f809c8fff)) (q (w 0x262401c7f705b5 0xf422f480580e6 0x201404e88078086 0xc5419c824c900b) (w 0x202614c835f06ba 0x17741ad480b900a 0xc3c19986ed0bbb 0xecc1ed824c901b)))))) (q (q (q (q (q (w 0x148c2ae83fb07f2 0x203e402880b0532 0x3b414181650301 0x2046088810f01ae) (w 0x2042409c1670301 0x1e44403c813100e 0x11e433085211012 0x2034407847508f6)) (q (w 0xc3c199835a9013 0x10fc13783d0901f 0x5640aa842b0256 0x55620681808257) (w 0x152000c00108e5 0x144c18f405584da 0x7142df415988b6 0xc7e043800884df))) (q (q (w 0x201a239c8070499 0x1ae2408c4bd0932 0x21c1724815865a 0xd4c1a88254902f) (w 0x4441bd83fa9033 0x206e02682a10486 0x90a40ec40702fd 0x60a40fc04d03e2)) (q (w 0xf404e482181e2 0x209623f880a9047 0x147425e86810ce9 0x10743d746758a52) (w 0x45c25f81ac904f 0x1b8604886e0835b 0x10da414c3530601 0xec439d482b8842)))) (q (q (q (w 0x20b623f88228e77 0x20be22d85470781 0x54e0a981170949 0xf02252c0150705) (w 0x89c12a43c18242 0x20ce16682fc9063 0x1f3241ac1a11055 0x1fa3e6c3bb04ae)) (q (w 0x4c43f240018002 0xdbc1be407f8266 0x129606e84a48267 0x70441bc4250899) (w 0x20ee130837c9073 0x112241ec3af0879 0x9de19c835d04ee 0x10d241fc1c103b1))) (q (q (w 0x9e41ae48418ece 0x210e151824284f3 0x442009c0130219 0x182a422c0dd0086) (w 0x1094225431f863e 0x20fe0d0883e908f 0x212609f81450941 0xd74425c7190485)) (q (w 0x20d434a883e909b 0x76c384810e906b 0x10dc40085808e13 0x3b40e18708907f) (w 0x10c2528018909f 0x115c12b825b01ba 0x1494409882306be 0x15fc25e847f0a66))))) (q (q (q (q (w 0x10cc2c0857b0afa 0x51424f86d30776 0xeec1264019827e 0x19ac2498433100e) (w 0x130426184c50cc2 0xce4199801903b6 0x6641a81c5083a 0xb6a12bc8390da5)) (q (w 0x11fc402425b8586 0x95c12681590b1a 0x11ca12bc145027e 0x602239c6610926) (w 0x1e0633086810f02 0x432403c1db0982 0xdbc07983810ee6 0x11c42a983e2906b))) (q (q (w 0x3b4203805708a2 0x11540c0802f01e6 0x120433086810156 0xbe0e7809d08ea) (w 0xe4202bc42904a9 0x3cc1b787ff04fa 0xe4426e822088a3 0x11fc374880508a2)) (q (w 0x3cc1b785290a3a 0x27433184548443 0x14a4416822088e3 0x115438d86688443) (w 0xb9c134820c8cd3 0x14041882d85ca 0x642ee864e9073 0x204a00cc317038a)))) (q (q (q (w 0x93422b88050cc6 0xec04945dd89de 0x20e4402c2fd05f6 0x7a411f4851859a) (w 0x11ec04384e505ce 0x244108809d0012 0xb3441c82fd05f6 0x6a41de843890a7)) (q (w 0x1b3c173443981ae 0x9dc2b546cf85ca 0x102c0b280ed020e 0x61437681db080e) (w 0x11dc32c81c50302 0x131423a86810cc2 0x215604e84790a42 0x214442a88530c3d))) (q (q (w 0x12f42a24855812a 0x1d1e3a381d890af 0x216619c83330935 0x13ba427c13f109d) (w 0x212242dc3390666 0x137c4088681108e 0xf8c112875709d2 0x216c126855309b2)) (q (w 0xccc19c81c510b2 0x204625482428aa7 0x18aa0acc15906b5 0x1ef4079885b8732) (w 0x214c428485590aa 0x2154304860b10bb 0x2aa42ac4ff012a 0x11e4240852104f2)))))))) (q (q (q (q (q (q (q (w 0x1e0a055c09d08ea 0x27401784790296 0x107c21c40ab8156 0x117422f84a1049a) (w 0xa5414d807300f2 0x7c418b87630ff6 0x684210883e84f3 0x9e6427831704f2)) (q (w 0x44221cc6c9091d 0x136c074884901ae 0x8fc14a822509ae 0x11ec3c884e5103e) (w 0x3cc0f881bf013a 0x95a074c0f101da 0xc542a9884d052a 0x177212bc27903e2))) (q (q (w 0x1fec14a829b00f2 0x11ca13cc80d0ec6 0x213426084c5052a 0xc5412b855303b6) (w 0x95e0f8880d04f2 0x3c407680f307da 0x17242e087bd01d2 0x13fc42a80e98b7e)) (q (w 0xb9c186874c84f3 0x8fa239c2cd05c6 0x11ec17f84e50422 0x1bba240c09f0122) (w 0xb9226bc6610d02 0x193c0ac44db859a 0x139434085230dda 0x1634227415989be)))) (q (q (q (w 0x27423f83e30a43 0xf8e11284d90a9e 0xa6c1f181590ead 0x7a40acc84d052a) (w 0xcbc1f684730b82 0x71407680f110b6 0xc7a14dc7bd01e6 0xd4c367806f0902)) (q (w 0xa5401785d506a2 0x11cc0f4884d0546 0xb3441c8609065e 0x13fc1f6829b0c16) (w 0xbe27f80e904f2 0x13943af88530bc5 0xbec108809d08f6 0x1e743a240e9859a))) (q (q (w 0x217213cc4ff020a 0x3cc3c4429b812a 0x95e0e282570547 0x71412b80f10f11) (w 0xa6c3168257909e 0x2a4074429b8c82 0x206a054c09510a2 0x131c24987170aba)) (q (w 0x53431486c7098a 0x90c16c87b881d3 0x11e438b8525013e 0x1b1c15084c50992) (w 0x2a414d814d01d2 0x1d04150881081d3 0x2a407486150c16 0x2a6017827909fe))))) (q (q (q (q (w 0x11d40ac80f309ad 0x1bc004809f0052 0xd4c12a86cf0412 0x71405585e306a2) (w 0xcbc427847303d2 0x95c31682cd1072 0x9e427f86410c2a 0x14a2014c0a9005e)) (q (w 0xa4150835d1002 0x13fc13c80a9065e 0x3cc2e54029805e 0x624014402f88e2) (w 0x2a642583588053 0x2ae18b83b108c1 0xa4074c1890eed 0x130433081808053))) (q (q (w 0x95e166868682b3 0xbea13cc69503b9 0x20c214dc22706a6 0x20cc17f830903fe) (w 0x20c047806d05ce 0x22036c2cd02d2 0xb34370806d04ae 0x5a60e2878080db)) (q (w 0x714184c14d1011 0x71418485cc863f 0xf8e07986688613 0x11862ea86170c26) (w 0x1c22239c1c5100d 0x191a240c1c501e6 0x1a0426b864f01e6 0x135e0e281db0982)))) (q (q (q (w 0x1fba27fc79d03b5 0x20c173454f8296 0x151440788248aa7 0x185430986b70442) (w 0x154c00442218c16 0x95c1668229048a 0x19241f185e2848b 0x91417d42578c8a)) (q (w 0x53426b43e3859a 0xf8c197846104ae 0x1b61d3839b00da 0x190431680190c91) (w 0x18bc07987dc8033 0x640a6831f0c56 0xa41d3839b00da 0x71420e86be84af))) (q (q (w 0x53412b86430c7e 0x1b41d3839b0032 0x1b0421940198052 0xec418b841d0d6e) (w 0x185c30586150c26 0xe9c03680190c22 0x1b7200cc0290736 0xcbc239406d833a)) (q (w 0x95e2e6814d07c6 0x206425e84550ba9 0x3cc35b82fb0a8a 0x184430a8613048a) (w 0x916166881504ae 0x91432083090c59 0xa41d3839b0032 0x202c3fe862884af)))))) (q (q (q (q (q (w 0x1a0423c85250dda 0x130426284c90dd2 0x95c0a681c503b6 0xe9c1cd8019048a) (w 0x88430842578052 0xe6c00c824504ae 0x6240148235074e 0xfa200cc5c501d2)) (q (w 0x137411240298516 0x886024884281d3 0x9160f683bb06f9 0x83212bc21105f5) (w 0xfc112430984d6 0xb6a112c243047a 0x5fa18fc5370dc6 0x60a1ddc1c301f2))) (q (q (w 0xf8e250845d01f6 0xda21f4c32104a9 0x11861a784558556 0x135e1ea841d0d15) (w 0x154e1d8841d0b05 0xbaa2c1c3610881 0xf1421e45dd8652 0x185e2ae83f88bc7)) (q (w 0x161a321c40505e5 0x8ca324c41d0e46 0xbfc334c2fd051a 0x8541c6468785aa) (w 0xec4344468b87ae 0x140e0f885028d2b 0xa1235bc2cd05fd 0x19741ed821304fe)))) (q (q (q (w 0x1a7c1c6427f8d02 0xe4235fc2f7050b 0x7a4171469f8d3e 0x1b2616682e28d83) (w 0x90236ec20305c5 0xca422146e189be 0x1bbe39b844a8ddb 0xb82391c54305bd)) (q (w 0xdbc1bf473783e2 0x1d3615b83688e8b 0x1e06181830505b9 0x6023c1c15f02e1) (w 0x69c2954789838a 0xb8c01282e48f3b 0x12e42a08390804b 0xcdc0e286768f7b))) (q (q (w 0x1b6e36d81708fbb 0x137a3f7c2b706c9 0x14b4288470f8e1e 0x1ff615783688a5b) (w 0xbfa403c46d0a71 0x13a404c2fd051a 0xcb426d404f8186 0xb9413482e6865b)) (q (w 0x20360ac81d89017 0xbf2407c14b03b5 0xc0201dc2fb0076 0xea116c091045a) (w 0x197c17a4819859a 0xe142ee465f847e 0x12f4381481b8cf6 0xb3440a48258a8a))))) (q (q (q (q (w 0x1ede3db8442902b 0xbaa41fc0b303b1 0xd1c37848438406 0x1b6e36d82de8de3) (w 0x212e11582cd0f91 0xb8c426c4130879 0xd52427c26304ce 0x57c3c44851818e)) (q (w 0x214e0a683f88f13 0x113a290c4bd0a41 0x1e3404d46978d2e 0x80e10186c890ab) (w 0x20f242dc2d305f9 0x13c241ec37d061a 0xca4171416d82da 0x217e33c818290bb))) (q (q (w 0x133410b8109047d 0x984181824c90c3 0x72c0e686d290c7 0x1d403e845e90cb) (w 0xc8c16986f090cf 0xaac15882548de3 0x198433c818090d3 0x149c0b8486b8cba)) (q (w 0x21b60d584368a4f 0x1174243882101c9 0x141a410c4a1093e 0x7c41c045078582) (w 0x21c61d7837e90df 0xe3a35ac6b505e5 0x1d2417948738a82 0x21d638d844a8e93)))) (q (q (q (w 0x1b9243bc6810ca1 0xcdc1ac46e5833a 0x21ee236854490f3 0x76243ec28906d5) (w 0x9641fd487f8392 0xcac3db488184c2 0x213e132884e8f6f 0x1a1a27bc32509ed)) (q (w 0xd0413f4687800e 0x20e6168883884ff 0x9fa3e6c2590f99 0xc54126427f852e) (w 0xdbc3994883861e 0x1f4438f85aa8e67 0x5b60b682de8e3f 0x3cc0af84bd0305))) (q (q (w 0x4e421c810a910b 0x1fe3ff80f300fe 0x57c09cc46f091d 0x13ca237c0f30873) (w 0x11740fd841f058a 0x8e412f83f10782 0xe041bf856b0022 0x42c01688850a72)) (q (w 0x13542a3846f021a 0xe4422884a1022e 0x57c03f836f01e6 0x13ca03fc7ff01b6) (w 0x13ca165c4270596 0x134421081fb0fee 0x7ee12f84ef105e 0x13cc22982c3099d))))))) (q (q (q (q (q (q (w 0x1fc0fd84270596 0x8e412f83f10242 0x221429c838106fe 0xb408587ff08a2) (w 0xdbc0798391021a 0x97e275856483f7 0x7c4165c69d05b5 0x3cc0c143c18582)) (q (w 0x109e430838087e3 0x140437484e50a6a 0xdbc160875109f6 0x11be135844288a3) (w 0x133e10b87950135 0x219c44144d1809a 0xe0226ac75105be 0x194a279c173100e))) (q (q (w 0x5fa053c099014e 0xe3a0bfc1970332 0x85c1c645478e5e 0xf240db84428ad7) (w 0x1cbe10e8720836f 0xdf23cac21705e9 0x10240f688078766 0x133442b818283db)) (q (w 0x21860b38182905f 0x1a9418d875d05b5 0x73c37a475d8cd6 0x21f41b348878686) (w 0x57c0ac81d690fb 0xd41804159838a 0x137411148898066 0xd04369488b88be)))) (q (q (q (w 0x132c0eb488d867a 0xabc12a488f8b02 0x9641ad4891856a 0x72441f489386ba) (w 0xe4610d8390907f 0x212244ac2a107f1 0x225e0ec81dd037e 0xa5614a82130479)) (q (w 0xf840e688750e61 0x9a4237487581f2 0x11be06d817284d3 0x14d4399489982be) (w 0x227603d85c29137 0x13aa3b7c76f06f9 0x227e10b821910ce 0x46608c811b0371))) (q (q (w 0x91a450c1eb0e41 0x6e10282eb0036 0x81627784d90445 0x61226cc0f30e61) (w 0x107433748a381e6 0x193c19f87d28cdf 0x1ec04d433f8896 0x229e23f809a914b)) (q (w 0x15aa1dcc3b90da5 0x49c03f48a98816 0x57c26c816f0396 0x123c37486610dae) (w 0x36c248865906fe 0x7c422848ab86de 0x22be455810a915b 0xfda3d6c04d0f59))))) (q (q (q (q (w 0x2fc23948b18762 0x1f7417b4473866e 0xb3401248b3866e 0x49c1bf48b58652) (w 0x69414148b78246 0x1abc0eb48b9833e 0x3cc06d88ae8d5f 0x5840b180f4915f)) (q (w 0x22f60f887329177 0x76a37bc21f0ded 0xc4c21948bf817e 0x134088441f883e) (w 0x230e1ec86d29183 0x14ee39c853b0fc9 0x36c3a286eb00fd 0xec429581ab0346))) (q (q (w 0x19e42a8844e8dd7 0x1f9619b81c50fba 0x19bc2c684bd0cf9 0xe2c38e48c5838a) (w 0xcdc3ee88b30cf2 0x21e21c5c1c50fca 0xecc36948798542 0x19e42a843b3876a)) (q (w 0x71435e86770aa3 0x10cc3a987508cf3 0x142e28587c28ea7 0x15aa463c29d07f5) (w 0x142c2c484090a7e 0x142e10b83d50f86 0x19ba2b5c0db02dd 0x223c3d748c98e36)))) (q (q (q (w 0xde01b82329197 0x1bca466c1f105bd 0x96a379c07b03e2 0x44212dc1f10626) (w 0xe02467c0d7028a 0x93206ec0dd03f2 0xf6c1fc48d18682 0x134121427584ea)) (q (w 0x127c078845691a7 0x235e0a681d691ab 0xd6c1ae83110531 0x6a40a481d68623) (w 0x119c28a831c86b7 0x236624580fc88cf 0x71e0e381c10941 0xe3a3aec2c10eb9))) (q (q (w 0xf543e188db8806 0x45c25f81ae91bb 0x12fe07d86f6835f 0x75c398810702dd) (w 0x41e26584bd08da 0x1a8a37bc12707f5 0xf404d46a383e2 0x117c10f82f491bf)) (q (w 0x7dc41d82da91c3 0x92e125831c9077 0x1374126825b0445 0xef421a422388be) (w 0x238e2118564877b 0x1122472c0470221 0x108421a48e78836 0x23a60e2844a8843)))))) (q (q (q (q (q (w 0x9ec00882390e55 0x194c3c082f50136 0xb0416e82df04ba 0x10743ae824c8473) (w 0x5d2395c33d0682 0xef23c0c1a501be 0x84c39043bd8352 0x34009472183e6)) (q (w 0x9cc13e83f48027 0x1c8444f88e291d7 0x1d416081f103d6 0x238e1918254913f) (w 0x19b241bc1cb106d 0x19b606d815f01aa 0x13ae22f822309d5 0x109621281970899))) (q (q (w 0xab4476c2b304a9 0x134c10981fc91df 0xc74289851508b6 0x50424f41fd84ba) (w 0xc4c277445b828e 0x92412544d38636 0x7ac10c87208493 0x144e06385b88497)) (q (w 0x9d4181888108cd 0x1364223839284eb 0x111412f444781e6 0x97e0c1818101e6) (w 0x145610c8041047d 0x59c40984450ac9 0x39e09280e6888b 0x168a092c30308cd)))) (q (q (q (w 0x31606285b10196 0x16e2390c14d07f5 0x1282440c5c70196 0x1802478c19f034a) (w 0xbd2479c5b100f6 0xae41b448f58432 0x23de3bd85a08573 0x5ba289c5130b8d)) (q (w 0x95247cc1a501be 0xf641fc48fb856a 0x23f609a80fc87f3 0x117a450c1f31141) (w 0x8e247fc07300f2 0x112a480c2df03e2 0xdbc41d490387ba 0x23da41dc6590d4a))) (q (q (w 0x1f425548f782d6 0x1f6c17844ab80ea 0x23ac4454905842e 0x242609180e4920f) (w 0x14c42a0858b11b9 0x1a7c17a490b8a1a 0x24360fb84668d3f 0x243e19b87dd0ca5)) (q (w 0x1a9423e85310471 0x1b82488c4b50976 0x15ca370c27f0426 0xcbc48247678ece) (w 0xdac4288364920b 0x10f4127825104ce 0x132c2b148518abe 0xc7e18f83809227))))) (q (q (q (q (w 0xe063a886a710f1 0xb7a3ccc79910f1 0xb040f882170d22 0x245647f824c8d23) (w 0x144248bc4b50301 0xedc1dc48a7914e 0x150e2a182da8773 0x150c37184030f61)) (q (w 0x76a2a1c3b105b6 0x137c14a47b19226 0x20f416d491384fe 0xb7c0078854907b) (w 0x246e09b844a9233 0x1f6e47a82190fb5 0x16f233cc32f0cf1 0x162c34648f58316))) (q (q (w 0xbc428685310a82 0xf7e10e834107be 0x12f42a088a90301 0x1a363ca85110a1a) (w 0xc8c454c32b04a9 0x1424352816c923b 0x7c416087950a0e 0xb4102416d86de)) (q (w 0x26c32982f50682 0xb616084770a12 0x23ac10c807509d5 0x157417a82df06fa) (w 0x15f432e86b10a66 0x5b407085750af6 0xc6c0f887c70f5e 0x81616083b10f66)))) (q (q (q (w 0xbd447582190445 0x197437185590f2a 0x1f429785370cb2 0x100c391837d00ea) (w 0x7c43d9831b040a 0x241a102c3b10582 0xdbc018807500fa 0x15740c1817105ea)) (q (w 0x12f4236865d0aca 0x1ebc2c085750afa 0x88e0af83b10582 0x2342275c03f0135) (w 0xb04016865311c2 0xd0410e86be8a0f 0xdc425f8866843b 0x1504298849b02e2))) (q (q (w 0x1b5c39584f10eba 0x12e425d8341067a 0x7140c08585096a 0x57c0d382c1083a) (w 0x11f4371823886e3 0x8e625384af0cba 0xddc21a44bf8cb6 0x1b5c33584f102de)) (q (w 0x1ac6270876886ef 0x8643ed802b0f35 0x196c11182388057 0x219433e422380f6) (w 0xc6c18984bd04fe 0x1d940d5850509f6 0xdd41d882050faa 0x8d420e807b0582))))))))) (q (q (q (q (q (q (q (q (w 0xc6c18986d2840b 0xdbc3b2821d0d7f 0xf5420e82c10762 0xb7a10ec41d10ea) (w 0x1a9427886cd06f2 0xc6c189802d0dae 0xb041d8821d0eca 0x6ac0d1815f00f6)) (q (w 0x246210ec41d0446 0x45c24280e5002e 0x7c42a140e5839a 0x192c2018284822f) (w 0x12d2111c50b042e 0xb041b8818106ee 0x7140af841d034e 0xb743538358850b))) (q (q (w 0xdde159836a86e3 0x6ac36680e50301 0x39611c89110346 0x196c36d81f10471) (w 0x13c60af807b0582 0x16822a1c0b30131 0xa1447a46a78326 0x173c082868f050b)) (q (w 0x12fe03d84be8e47 0xa1430a82050439 0x81647a83a90e46 0x57c10280e5097d) (w 0x1c8c03d81050582 0x41434740e591ea 0x63c07285ce840b 0x87610f872e81cb)))) (q (q (q (w 0x1a32142c77f0ff1 0x12fe0e282c107aa 0xb72391c3cd04a9 0x1cae35282df121a) (w 0xb7417a801703f9 0x1a94298817305be 0x60425a84bb0dae 0x194a00bc15f0582)) (q (w 0x1cac48b41fd8a5a 0xb041a0833d038a 0x87c3cd452d82be 0x71400b421f81f6) (w 0x11b432d4017867a 0x194c0fe81d30a22 0x29e0af807b014e 0x65c0e9c123035d))) (q (q (w 0x5e29680168e57 0x119a296c0a70d4d 0x8f416d872f853a 0x88a3aec4fb09be) (w 0x1ec353422387aa 0x5c053476591ea 0x1d9421788f50d4e 0xcdc296401781ca)) (q (w 0x20f200bc8f5002e 0x142420d86a50cb2 0x7c4160879502da 0x1f4c47340a786de) (w 0x1b340ce81230882 0x14c4236858b0cb6 0xc3418783150a22 0x7f43e782f30396))))) (q (q (q (q (w 0x57c03d82c1066e 0x1104236845881cb 0x1f3c179830d0a22 0x184a0b6c07b0582) (w 0x11142834459873a 0x7dc0fc86610cba 0x196c36d84a70dae 0xcf40af807b0582)) (q (w 0x1ec34886a8888b 0x81408283ab0c12 0x63c22c88f5031e 0x116637481fa840b) (w 0x5cc27984a703f2 0x57c06d836f1156 0x14b606c866c8a0f 0x1974374844705e1))) (q (q (w 0x7c435942f18cc2 0x6442d0444781b6 0x1162336c5bf0b17 0xdfc29c852f0932) (w 0xdfe0af836f01b6 0x109a1c0c2c10701 0x143432c84e50a82 0x1d64386836f0a12)) (q (w 0xb042f286010c06 0x181a213c217046a 0x109c1c086050732 0x11aa1c0c6010c06) (w 0x17c2095c1e70256 0x1b3416f810906f2 0x11fc23686a50136 0x14442848531081e)))) (q (q (q (w 0x5b432987490836 0x5b603d82c102be 0x1f6c14288ff1105 0x1d6402683811226) (w 0x5b42f286070bf6 0xe6c0c483970732 0xd5c33682050582 0x11ac0f34285866e)) (q (w 0xa1407285ca83cf 0xe9c2fd40e58cda 0x62430285e508d2 0x102c439850c86f3) (w 0x15c407987490ca6 0x6241c0c2c10c0a 0x17921bcc33706f2 0x3941bc840f8312))) (q (q (w 0x1b7a072c205050a 0xde622382858816 0x1b8c01681f705bd 0xb636684af0dae) (w 0x244436b80db0d99 0x109e03d867d096a 0xb0406d84470059 0x97a016c15f00f6)) (q (w 0x26c06a84750506 0x244411c804d0d9a 0x72c0e6802d0c3e 0x1ec160815f084e) (w 0x37c2454447867a 0x1b340e581cd01fa 0x12f4236867d0306 0x7c416f802b0a0a)))))) (q (q (q (q (q (w 0xae0af807b0582 0x1b3423f81090135 0x194c11c87490a22 0x3f603d82c102be) (w 0x11d222cc8a70ca5 0x424141809b04be 0x7340c186cd01aa 0x109c48882390396)) (q (w 0x42603d82c102be 0xe6c1cb844702d9 0xe5c2f842398712 0xe6c2f4802b04bf) (w 0xde2015c3890472 0x3f211cc0db03e2 0xe840b640fd8212 0x424283802c86f3))) (q (q (w 0xb603d8379067a 0x3f411c85070c41 0xac03d82c1005a 0x1edc4718366805b) (w 0x17440ce80cb08c2 0xcbc1a1836f088a 0x8d41d0816d0be2 0x10ac0de81e681fb)) (q (w 0x1104057867d0b2a 0x1e5c0ce89110092 0x13c405384cf061a 0x3f42f4867f042e) (w 0xb0401685f30bde 0x872015c02b00f6 0x196441d886101ba 0xdbc2a2853d097a)))) (q (q (q (w 0x3cc3ff87d7067a 0x18142b883810c06 0xe6c0c483a70742 0x1dea016c02b0582) (w 0x21543e240a78312 0x6241ba85fb009a 0x6241cb860281fb 0x17ea07ec0a701fa)) (q (w 0x29c0c4860509a2 0xac160802d01fa 0x814072802b081e 0x2bc1b4402b8cda) (w 0x29e0c485bc805b 0x3961a181cf03f9 0x5d2015c02b0b7d 0x15c2af40fd88da))) (q (q (w 0x5d4372851680af 0x5b629681728213 0x1d220f3c76b0135 0x57c07241fd81e2) (w 0x81628f835881cb 0x1e442a080dd03f5 0xdbc25a84b90cb2 0x237206ec15f01b6)) (q (w 0x106c38e43798b1a 0x1ba434088dc8703 0x109e1e38254881f 0x111636689090cb5) (w 0x1362223c39b0b81 0x16d4230c1c501ba 0x122e35084d888d7 0x172401584610b95))))) (q (q (q (q (w 0x16ec1cf85bd088e 0x172c45685c8899f 0x13c606d850289a3 0x5ba268c30d09a1) (w 0x220c236831f0816 0x145426a845f0a0a 0x7c425184e1052a 0x1d403e82c101b6)) (q (w 0x192c14a8554863f 0x1974340874b0836 0xc3429785370882 0xcdc16084f10706) (w 0xa560f880db0056 0x1d4427d86810d75 0x110c21f830d0836 0xc7c0d28295075e))) (q (q (w 0xcdc1f682c10472 0x8e214ac5c90056 0x6742e482c1063e 0xa5626785bd052a) (w 0x92402582590551 0x85c228823f047a 0xdac0728512847b 0x11ac268844307fa)) (q (w 0x8e403d85c70732 0x172a072c2c10056 0x13e428c8399047a 0x128c270851510ce) (w 0x8e40f880e5033a 0xa541f6842f0582 0xe7c2de85c9099e 0x67407e40e58b76)))) (q (q (q (w 0x57c06e83f081fb 0x17042e4839b0b96 0x8f61a7836481bb 0x3742dd42498556) (w 0x171c487802a81bb 0x1dc42598730852b 0x194a18fc1c301da 0x23c40b784a70cba)) (q (w 0x36c16081fd08ba 0xcdc0fec31f02be 0x75a1c1c07d00ea 0x23c40fb84a30986) (w 0x1f4433845d049a 0x3c424a43f180ea 0x5340e2831f07e2 0x5660a6815887e3))) (q (q (w 0x37606e83a10b81 0x114626c871b0da9 0x157a06ec0dd0b79 0x22843ae426784ce) (w 0x99e133843c88d7 0x8e424ac3970b91 0xe5c31c42398582 0x4b609683868967)) (q (w 0x8e42e684bf0b95 0x57c44f42398056 0x147410c86a505b6 0xb0443c87990a3e) (w 0x8643878514897f 0xc3c489824d10ce 0xb0425f82d9062a 0xa5c13f87aa85b3))))))) (q (q (q (q (q (q (w 0xe0c2e4430f8426 0x8e41cb85c70b9a 0x87c23543158056 0xd0419e815f05e2) (w 0x18ec10fc2170446 0xb0418a85cd05b2 0xb6611c8075085e 0xac03a807d03f9)) (q (w 0x7f419e83f083fb 0xe5c2e685c9061e 0x172a0fec2390056 0xd5c0fe85cd043e) (w 0xb0411c807505b2 0x23c20fec5bb085e 0x125c3fc421f8286 0x7f60fe85bc8473))) (q (q (w 0x19742b082750ca5 0x207c1e084df0e96 0x37216cc04d029a 0x230a06ec0e503fa) (w 0x3540b740e587ae 0xbc624c87be83fb 0x1b8202ac02100a9 0x36c0fd430f852e)) (q (w 0xc56026809a83f7 0x14c416e81250ca5 0x12d425d86a51076 0x18e4079818507be) (w 0x243c0e282c10c76 0xd0605787ec824b 0x2ec19782b90b21 0x14c404c8653015e)))) (q (q (q (w 0x3cc0c284bb08fa 0x71421781250b96 0x17041cd83a10056 0xae60c685a0824b) (w 0x4962dd80dd024a 0x13a21c1c6a51199 0x92c16f42f185e2 0x198432e881305ea)) (q (w 0x11dc23a833d0d4a 0x1340e2831508b2 0x16ec15c802b0582 0xaa092c0dd024a) (w 0x7ea092c125002e 0x222a1e0c6e90f22 0x5ca1ebc3db07aa 0x2fc2d043df81b2))) (q (q (w 0x87419e82f287e3 0x12d425d883b0a62 0x87607982f9030a 0xbe634f840b0f35) (w 0x116602380bb09fd 0x1f6a11cc2390221 0xa7416c446b8082 0x161447f833d049a)) (q (w 0x17340f8830f08d6 0xb04217804d0b92 0xd5c1cc802b038a 0x16ec1cd85c10b42) (w 0x8742e542d9831a 0xb0403c80730b92 0x7142dd82d90b42 0xac14a8125031a))))) (q (q (q (q (w 0x3cc3ec40dd81ba 0x4941cb85ca824b 0x71416083a10b82 0x37606e85bb0056) (w 0x12e2092c3b306f9 0x14841dd421d8aba 0x37214ac1c507c2 0xd9a00bc02b002e)) (q (w 0x1fd2015c3230692 0x19cc2a140dd8362 0x112413b854c8363 0x14a42c688930cae) (w 0x19640844277880a 0x170a084c0db0dae 0x38429342d9802e 0xf5a1a4c78102ea))) (q (q (w 0xbdc17986b50592 0x21f442782548777 0x952015c02b06d6 0x10a42af43d78f6e) (w 0x11261cd85e887c3 0x222a011c02305d5 0x87c0ed446b84fa 0x9da10fc1c703b2)) (q (w 0xbcc1ae82c70542 0x11fc32e8529066e 0xa1c1ca427788ea 0x5240e340298052) (w 0xd264788348892f 0x125e0ec849703b9 0x15b416381ed09dd 0x197419b827f05e6)))) (q (q (q (w 0x12fe131820c84ff 0x87c24b811511e1 0x125e0b08170843f 0x5b2267c39d0329) (w 0xcdc0e582f30592 0x5b60af818301e2 0xdac43e82b500ad 0x165419483970732)) (q (w 0xc5402480af0bd6 0x15e00b809b0132 0xca4268c0cb0055 0x177a26ac5eb0ba2) (w 0xca41cb810909a2 0x11bc1cb862889e3 0x5c44384d509e2 0x197423b86d7099e))) (q (q (w 0x57c1ce84750d02 0x14242c383ba89ab 0x188c1b38109065e 0xe5c1cc83290c3e) (w 0x112430c88df0086 0x26c04c8057015e 0xe6c1ce801709aa 0x19f40b684b280af)) (q (w 0x1b5c330865d08de 0x16ec18a847708ea 0x111c02b815f073a 0x221c26885d280af) (w 0x5b600b85fd0652 0x181c3fc81f504fd 0x18041cb86030732 0x197434084e502da)))))) (q (q (q (q (q (w 0x11dc23a847b0cb2 0xe6c2fd8315009a 0xe7402b85e5099e 0x31401540578b42) (w 0x15a419483570b46 0x16940ca8109096a 0xca41cb839d0b66 0xae00b85ad0b4e)) (q (w 0x952062c28704a9 0xa743d6416d840e 0xafc16384ef05d2 0x11aa103c2f30ada) (w 0xbdc35a804d007a 0x354410403d813a 0x6740b785bb01b6 0xe5c2b342c782be))) (q (q (w 0x15c03785c705ef 0x1f7438d86f48777 0x112619b81c50f12 0x11ae224818f0b7d) (w 0x72c296845b0221 0x115c2888677097a 0x16fa22dc219040e 0x11b416344b38892)) (q (w 0x7340e584e90256 0x21ac1038397037a 0xc3c19b86610cba 0x164405785bb009a) (w 0x116c3af412b817a 0xc3c19b848f09be 0x1de401e42c7809a 0x1974340812b040e)))) (q (q (q (w 0xc3c19b8389058e 0x125201ec5bb009a 0x147c28e865904fe 0x1bc01e830d10f2) (w 0x12cc235807100ee 0x15c1dd84470b9a 0xf600b85c30732 0x16f202bc39905ed)) (q (w 0x7402e403d807a 0xf42d0412b8042 0x9fe16482f2840f 0xb1e0e680ed0e61) (w 0x5460a681510b29 0xbce0a887e70be9 0x23b2020c04108b9 0x1b2c1b5887d09ee))) (q (q (w 0x1eea187c32905ef 0xeee08484a300de 0x104c22dc20d10b9 0xe5c1b58851109e) (w 0xca41cd80850146 0x15aa042c39900ae 0xb3c171446b8d5e 0xf2409484008947)) (q (w 0x11b4009846e8793 0xdfc3a285390932 0x4e079815f01b6 0x1504086804303f5) (w 0x172425c88ab01b6 0xdfe0af80f30306 0x16841bf83990b95 0xdfe1cf81910b76))))) (q (q (q (q (w 0x57c009806d0ad5 0x12a6254824080db 0x1e6c0c184090f79 0x16fa17cc2f9081a) (w 0x33c18744b38312 0xba40f4873e819f 0x10f2268c413075e 0x15ac209840b10e2)) (q (w 0x36c32c83290776 0x1bb426884408777 0x42403783bb033a 0xbda1ddc6590652) (w 0xb8a17bc32903c6 0x1c9417444d18826 0x1b5c1dd42e9870e 0xeee07984cc870f))) (q (q (w 0x109e27b84270cf5 0x116e194802508b5 0xbe2266c70b0f11 0xe5217cc0f3042e) (w 0x3fe1f280ff045e 0x8be1b280cb06a9 0x2221aac2ab06c9 0x57c41743e580c6)) (q (w 0x13560c885ab0b4e 0x18241c3853d0775 0x1a3c07984d50bf2 0x16d4067861289ab) (w 0x13bc25984d489df 0x62401544d58732 0x159c03780850b52 0xae17684d5075a)))) (q (q (q (w 0xf1c26ac41308b5 0xca417b86ed0882 0x13be0f1836a85ef 0x9a2278c44104ce) (w 0x116c171884f09de 0xca417b84f10826 0x13be209885c85ef 0x21c37684410612)) (q (w 0x15040c3417982f2 0x17942e980f30776 0x17ea0c3c217099a 0x172c0c385e90026) (w 0xab41d78365065e 0x15bc213867b057e 0x65418780c70146 0x61e1cc81d10652))) (q (q (w 0xb8c25681e91135 0x12402f8594861f 0x1dbc00e80210522 0xffc0f4830906ca) (w 0x19ec2ee82ad075e 0x1262f48329084e 0xcbc1a781b10ba1 0x116c12a8365057e)) (q (w 0x13dc19483c707fa 0x4a41f584008363 0x116c0dc824f109e 0x10f4209842b0232) (w 0x12403781b10dda 0x74419485e9042e 0x22ec086404986de 0x11b438f816f119e)))))))) (q (q (q (q (q (q (q (w 0x674148853900be 0x1d14005801d0042 0xffc184844106ca 0x177420982ad075e) (w 0xca42b784270cf6 0x2e1c3849101b6 0x14e420980fd0b05 0x1d1422d836506d6)) (q (w 0xca41d783c707fa 0xc3c0ba40fd81b6 0x1bb421e819d0826 0x36c005806f01fa) (w 0xe6404a83290092 0xd92005c3990b96 0xafc15681e9120a 0xca42b784270bba))) (q (q (w 0x3f6156823c8093 0x34c00e829100bd 0xffc184805506ca 0x1774156887d01fa) (w 0x15619484270cf6 0x152069c32902f1 0x213c26a4055836e 0x206a07ec32904ce)) (q (w 0xe1427741298652 0x5be19486ed0882 0x5b4391884d10b9 0x122c03641b18652) (w 0x19dc2a886f480db 0x2e42dc41b7839e 0x55e0ab811c8173 0x6e628584050445)))) (q (q (q (w 0x103a111c4d10881 0xd0c0db423d81e6 0xafc360823e836f 0xe32187c64b042e) (w 0x16d2177c40905de 0x4b417443bb840e 0xba60a788e4825b 0x17a42fd81c500d9)) (q (w 0x17d2036c6210c3e 0x17bc2f985770372 0xcdc1c043ff85da 0x1b4079815f038a) (w 0x188430e85e90bf6 0x179c1bf83fe80db 0xbe42e5437f8bd2 0xdfe1bf85c10703))) (q (q (w 0x18142fd82f90bc9 0x17ba1bfc37f07ff 0x1b4224863b05f2 0x1842036c3ff06fe) (w 0x61c2e4402b8056 0xeb42d080cf0056 0xbdc2f3402b80da 0xc3a005c5f10016)) (q (w 0x1384284809f0682 0x1241c3806f08ee 0x2c02683290b92 0x2e1d6802b00da) (w 0x184c015c1870759 0x1b4005863f05ee 0xbdc01586088017 0x2e036800b0c3e))))) (q (q (q (q (w 0x180c17b802b0bf1 0x17ba005c06d0016 0xbe425982171166 0x215c0c0402b8016) (w 0x172a024c40d05de 0x1f74321402b8056 0x1702036c3370716 0x1542b3402b8056)) (q (w 0x2c0c6818901a6 0x272005c02b0652 0xe64005402b84ee 0x1c841bd811080ab) (w 0x1e44150814d0ff2 0x16f2067c55d09ca 0x13401541118892 0x61e0a684728057))) (q (q (w 0x16840c3802b0c45 0x4440c685bb07e2 0x171c00580550712 0xac25982068057) (w 0x6442df40558016 0xae01580550223 0x15c0698085040d 0x2e015800b05da)) (q (w 0x1b7a015c1f10155 0x36c0f884f3081a 0x15e38882dc80ab 0x1e22042c0ed11a9) (w 0x34e26080ab8cc2 0xbf417f83530465 0x1b8c298890081db 0xaf20c3c2c108fa)))) (q (q (q (w 0x81e128825309ee 0x81c15b86dd04cd 0x81e16783230852 0x94412983fd0579) (w 0x85e2148323087a 0x9de15b83a104cd 0x85e2148323042e 0xc8c1b380c906ca)) (q (w 0xbbe00b85c4856f 0x216c01d806b0125 0x1ae15b82d30de2 0x20fa10bc2bb042d) (w 0xf541fa85630996 0x3441cb860d0c6a 0x85c15e83d10c6e 0x10f40ce83af025e))) (q (q (w 0x1ac2ed85af0882 0xd9c214825104a6 0xadc19183650526 0xd942148277002e) (w 0x10a413b412f8646 0x17fa10bc32306ca 0x18d41d78013031a 0x64c1cc843d0bda)) (q (w 0x216a0c9c5e30c66 0x85c15e81930142 0x94c00b812f019a 0xd941b3842904a2) (w 0x81c2e1412f8646 0xd9c1b2806b019a 0x192035c12f0646 0xb3c2b7830b0336)))))) (q (q (q (q (q (w 0x752032c3230852 0xe8c31585eb029a 0x99c316860b072e 0x2bc1b283fd03c6) (w 0x11040ce843d06ce 0x110403285d90c4a 0xadc191842900d6 0x2cc2c94065825e)) (q (w 0x2c42cb406b8176 0x110a035c06b0baa 0xa3400d40b1836a 0x4be11382fa8037) (w 0x7a0c9c1e30885 0x9c422187f3036a 0x7e1588201079a 0x4ca0cdc3cd0885))) (q (q (w 0xd2c097413383e2 0x1e1438f85e8825f 0x7e195801e836b 0x20d20eac34b08a9) (w 0xd2c3fe420181b6 0x85e1a38064840f 0x4bc12a427184aa 0xe841074277842e)) (q (w 0x9541a58889048e 0x9dc166800910d2 0x9a213bc2171062 0xac4019824703c6) (w 0x13c2146c2290a1e 0x7c1d382ff0826 0x6cc11483ab0656 0x7e1958229053e)))) (q (q (q (w 0x7a0d9c29f0879 0x7e13b8009051a 0x113a049c0030125 0xb8213bc33907b6) (w 0x11fc03c809f0022 0xa3628f86a50a52 0xade04e800d0131 0xaee0d481a11119)) (q (w 0x11e440982b708bd 0xade26084c50cc2 0x1b4a0fec1ab03f9 0xfec08582590246) (w 0x51c0a681ac8217 0x1074465410b8216 0x152c1e141ad838a 0x642f642598506))) (q (q (w 0x15420488cc857b 0xc3e0a681ac8617 0x95a1a0c2c505b9 0xa1c1194257865e) (w 0xdfe3d8889486f7 0xa8418b802b0409 0xe1e0e58846840b 0x1952185c07b0615)) (q (w 0x12b21c5c1eb076e 0xf060af84a70782 0x11421e1c0cb0fc1 0x9941b343d1839e) (w 0xffe044856687fb 0x1b9a213c1cf0301 0x6a40e344498116 0x11561db8432838f))))) (q (q (q (q (w 0xe2a22dc23706f9 0x1e422e438b8636 0x15041bc445f80e6 0x22921bcc4b9097a) (w 0x1e34466448b809a 0x1ac2259c2c1062a 0xea015c2a10056 0x19f4000403b868e)) (q (w 0x4a42b344cd9026 0x196435182da8253 0xc641af44d18d4a 0xd7e079879e8633) (w 0x312011c0270045 0xd9c1b48321064e 0x31601f809c804f 0xdda26ac22b0f91))) (q (q (w 0x1a1c1ff4377864e 0x22d40ca83a9073a 0xa5c39743ff85ee 0xab6156836489df) (w 0xb92278c35102d9 0x203a041c2d10106 0x19343d240b7816e 0x1af227fc35d09ef)) (q (w 0x42a281c5790c92 0x16342b986bd0606 0x12f433587910aba 0x10740c284b50972) (w 0xf740d681a10762 0x7140a6855307b6 0x142637787fe8217 0x107432886830ae5)))) (q (q (q (w 0xdf420487528a17 0x14362b9857b0a66 0xf6c0d081a90d7d 0x7140a68553035a) (w 0x146637f848e8a2f 0x12f4079881d0a11 0x217a284c7ff0a8a 0x1486079890b06f2)) (q (w 0x151a296c0030111 0x4a229fc4bd0a7e 0xffe45a83ff07ca 0xd9c1b5834711dd) (w 0x138e27187208a87 0x150c3f1837707d1 0x14cc22d869286ef 0xdbc2ba857b0dd2))) (q (q (w 0x116e022824287d3 0xe4e3af84e70725 0x1622273c1650109 0x14ce225858d0a7e) (w 0x19c17e83070831 0x854450406380c6 0x22c42d40678436 0xc1e16682fa8437)) (q (w 0x13a29fc3b10e41 0x2d41ae404f8116 0xd0c28545438676 0x142e03c88028687) (w 0x20ca118c23105fd 0x95217fc8190e26 0x1c2964547864e 0x9417f84da8a5b))))))) (q (q (q (q (q (q (w 0x19ac420454b859a 0xa5c369454d8cb2 0x1efc46983f7026e 0x6d404d43f7829a) (w 0x154620484f2836b 0x16ba2aac0b30b71 0x170a2b5c5ad002e 0x5c2f6456d85de)) (q (w 0x1f9c3f845718bd6 0xf743e682ba8ae7 0x14fe20e853f0f5e 0x2c22bbc0d1040d) (w 0x23f40c140b1879e 0xb1446643cf8302 0x1214244845308be 0xb82229c03f008a))) (q (q (w 0x9641fa44858a16 0x75c090843484b3 0xd4410d41218352 0xee169803a8437) (w 0x13420fdc15f03f5 0x52c22c42d383e2 0x6d604a81b486a3 0x116631980170c51)) (q (w 0x6660cc81970301 0xf04008800d09e5 0x3cc4558729021a 0x3606d836f02be) (w 0x212444b81c703b5 0x132c411809908be 0x1e404d401188fe 0x48404241c78086)))) (q (q (q (w 0x59c0b2840702fa 0xd341fe87e08243 0xf0628b873a82fb 0x7260e4869910fd) (w 0x7140c081210309 0x2fc27b87b88243 0xd9c132836887fb 0x13463c6848a84cb)) (q (w 0x1260e280490d19 0x21ba271c4e3103d 0x233c06b84910cb2 0x6142058165010a) (w 0x233c04240d78302 0x142227bc14d108a 0x14643df450987aa 0x10c2a081fa8a17))) (q (q (w 0x22ac0c1810d0972 0x1dc0fd451981b6 0x1e4425a86d708de 0x1dd22bcc4b90a82) (w 0xc2c02a85050816 0x4aa185c07b01b6 0xa14359405980b2 0xb3c19086dc8257)) (q (w 0x14ee079853a850b 0x14822c1c31f11e1 0xb144504521866e 0x161617082dd0586) (w 0xec41c5842107ed 0x19642ac874b03e2 0x1b8c12d85350afa 0x23fc074425b8a6e))))) (q (q (q (q (w 0x93414c831881d3 0xa6618883350662 0x6840e0888f0841 0x68435f82da8383) (w 0xdf429b825b0dc6 0x4dc1ca87f706da 0x3ac108803107a6 0x1efc46787571162)) (q (w 0x12442708559108a 0xc6026814d0762 0x96e1ec80ef071d 0x5960d081651019) (w 0x3dc29282b70531 0x50c45f87010992 0x82417540f7817e 0xf6c35f84548413))) (q (q (w 0x112c32781a10576 0x16241ad81d71206 0x75e20e84c50af6 0xef20abc15b02ad) (w 0x5160d4814504f2 0x7741fd81230475 0x38a091c149076a 0xa3c01b40e388a6)) (q (w 0x56e1938208806f 0x139a046c08d0461 0x11c0a9416782ce 0x5fc093810d058e) (w 0x3445588af0af2 0xb642e740478026 0x49e0798518821b 0x11a0a9c3a70b99)))) (q (q (q (w 0x11e079815f01b6 0x17020bfc4b10865 0x1a6c43641dd82a6 0xe9c2e0420983fa) (w 0x49e0af81268477 0x9e62b4871b0ca1 0x6040cc813503a5 0x5520ccc15f0306)) (q (w 0x1dec2e14155897a 0xade1a387ee851f 0x45a15dc72d05c1 0x87a188c3170582) (w 0xafc17d421f90b2 0x81408b8211065e 0x1e92015c3170056 0x33e05f80cf08f6))) (q (q (w 0xad41b54205809a 0x8c218cc2550656 0x1e742df40918122 0xc2c30d42318b92) (w 0x15c4319856b0c4a 0x182c18586088663 0x95c25443358c22 0x11ba12bc04d09fe)) (q (w 0xa3e24886d7051e 0x17121b6c0190b79 0x102409543bd8016 0x8142e0405580aa) (w 0x17242df85a10257 0xcd619a85a8840b 0xf4e2e8830b0bad 0x23fc27c87cd0551)))))) (q (q (q (q (q (w 0x1d5c40f85150426 0x1b8c27285350afe 0x15205dc0bb0a02 0x245202ac1f101b6) (w 0x138c32f82970432 0xc4c18d83b1009a 0x5c2e782c1022e 0xf660a688b08553)) (q (w 0xfde0af80db09e5 0xec432c866b0ecd 0xa0c0e180f68843 0x59207bc0bf0532) (w 0x5e40ca4165837e 0xe6c1948129072e 0xf741e041798732 0x6fe0a681c50aa6))) (q (q (w 0x59e0c081670309 0x108c1ee83db0249 0x1aec22788370806 0x130c32c84c10d02) (w 0x6162c5826e824b 0xefa083c15f020d 0x152408a813f08d6 0x984140849b09da)) (q (w 0x10d435e844b0606 0x41c2c0858d014a 0x1b4c1d988c6814b 0x108c1ee83db116e) (w 0x20dc226844f0806 0x11bc07884aa822b 0x67c0d28739063e 0x11ac2e1814d02be)))) (q (q (q (w 0x124c2e485bb02be 0x76c26184c50dae 0x33405181510252 0x3f41b540cd815e) (w 0x6741eb40fd8652 0x10a435d858d020e 0xdac19782670836 0x2da083c87d06ce)) (q (w 0x11242c885b901a6 0x9542b6822b040e 0x1b1408383230656 0xe6c2e680cd01fa) (w 0x2de3d483970732 0x69c0af841d0149 0x3361cc85cc814b 0x97a069c1a702b1))) (q (q (w 0x6342de81a7104e 0x12f43c441078b9e 0x16f406981070b02 0x2dc2e780cd031a) (w 0x1a9c2d081850b8e 0x143205bc58b0b7e 0x41e20e81f10762 0x94040808d0011)) (q (w 0x20a2040c2cd09b6 0xd4c183413f8116 0xfc405b41518456 0x71405241598cda) (w 0xec42f841c38b7a 0x16ec1cb8230840f 0x16f433681d10d4e 0x8c40c681588463))))) (q (q (q (q (w 0x63405285bc82b3 0x5642db85f5038a 0x56633686a70712 0x17d433683890385) (w 0x81c3a341c38d4e 0x71420e839701a6 0x6342de81c3034e 0x16840ac866d0d4e)) (q (w 0xe2405285ba81a7 0x61415c85bd07da 0x173c353866d01a6 0x1f40208582814b) (w 0x154235823900ea 0x1060e2815f01b6 0x1562f481f10bd5 0x1ea42e181f10081))) (q (q (w 0x33433680b7029a 0x170435385bb092a 0x1d638a85b88083 0x1d409e805f05e5) (w 0xa2414881690982 0x8ac09f8307065e 0x841928255003a 0x1ed4040832d105a)) (q (w 0x19b405b8041059a 0xe6424a83750d4e 0x23437e405f814a 0x10602f8041059a) (w 0x1042b683750779 0x168405284950d4e 0x19d41f940418736 0x1d629480f680bf)))) (q (q (q (w 0x1c02040c8450109 0x1722046c1c505e6 0x17342c3866b0e76 0x1842052c41d11d2) (w 0x175430a860d0686 0x179c1028614816f 0x25410285cc81a7 0x62c02081890b76)) (q (w 0x3de2e383970732 0x5343df81a10101 0x16ec2e4835b104e 0x204c0e285c10b9a) (w 0x132c25e84990cd6 0x2060e2858d0b0e 0xcbc1b2413f8d7a 0xe642df80810d7a))) (q (q (w 0x6240bc85cf072e 0x3dc0c58041012a 0x16420acc5bd0736 0x71415a85bb06a2) (w 0xabc075808c830b 0x61412a80ff0052 0x128c20a8367015e 0x1af419781e905c6)) (q (w 0x2540bc85cf0102 0x234a014c3990082 0x16ec046c3150ef2 0xa402082930b82) (w 0x12fc175806f0b7e 0x6241cb800302b2 0x16f41cd80f70316 0xe540dd81008053)))))))))) (q (q (q (w 0x6240c582870516 0x19e41b240eb8b7a 0xc3c31b40ff8b9e 0x62c07f85ed0c66) (w 0x3fe0ce85cf0732 0x17542cb80c900b1 0x18341d881b70ab6 0x179c30886090c2a)) (q (w 0x7a412a80eb01fe 0xb34175815b02f6 0x8c20b8415059e 0xa40048817010e) (w 0x173c1cb83990106 0x10404a818902f2 0x16f41cd80f70316 0xec42a786888047))) (q (w 0xa630886150b2e 0x173202cc3510b39 0x7143f380590d2a 0x20e14982af0052) (w 0xa2043c13f016d 0x182430a8597054a 0x53 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3099287203109908037636),(5,9335079439123485098071),(6,463926290983329833),(8,1072093856089241533619342934041),(9,486445391383273513),(11,16979255381),(12,8412530502476195242009),(13,67405731970289092424966277),(15,76472860093842898354847876),(17,127008358703156),(18,120960574963845),(19,1013431976244863136),(20,4868342865987690214195529505046569),(21,64984374999267035268685897),(22,123709957996577),(23,8485686939085382557704),(24,38001618476833867014912190046830863237457297874969),(27,126457260597391),(29,123709756727431),(30,9335092931777203462169),(32,1892376),(35,33853723433387551353020441),(36,4058747619210361905217),(39,7933005262641651941521),(42,7822320299544079278120),(43,102770058275970783923052564),(44,68914084830722792335155225),(47,34156250018198482768502816),(49,8338914727846705537171),(50,139103322226907),(51,31133160651856074234175506),(53,864777999537676313),(54,56631359103041),(58,8762310467943076432526416776888345),(63,108202661339683947062591529),(64,948334614054394278227607035929),(65,39881464820073300458283666230548439065),(66,2140020493476518051844),(67,326708959582911684259027163618820603215897),(70,2951807851952473317396),(72,1040449725516734599),(73,711652314142883973),(82,8855464044822484713537),(83,1581108),(84,29319919527915765965029384),(85,27716493365),(88,1139531665762689197),(91,594280135524771807360489062464),(92,86867928686625),(93,255177913095397871120517893192976561483702707205382165),(98,1261048029985841159),(102,1892464),(103,279804977834438360323194036232),(105,594280135008262978795991736384),(107,51509633570507330866813931273867821060),(110,1139531664151920812),(113,462800802240108666146871676859985887830020),(114,34156250045217882449068076),(115,10773389486384832880644),(116,252565763055637102942576877574),(118,69521167673658756234920070),(122,31131979875570177766735876),(126,76473413554725100279365792),(131,4612194980716792684617),(132,126039851738173835412054036),(133,37783101282017120050552870),(134,14228095063),(136,1253440),(138,63478101606911340598133350109859520560),(139,37783101282031965672456265),(140,105565801316527),(144,114859760175781554034122756),(145,61151709136240811171864640603254161417),(146,97020466443149893603696702),(147,463926290513469465),(148,1139542662221308052),(149,60450460399809010134753305),(150,39216871107069651019518920144669016232),(151,1013428127752904905),(153,13134568225872584286281),(156,19931742246),(159,594280135008154868761542271001),(162,37783433323410446352719904),(168,1040449725718454431),(169,1646704),(170,29058818110),(171,132503634845841),(178,68723839295520),(179,1396149972298440708),(180,27716730945),(182,1031444175731146949),(183,1139536614907355324),(190,1013428127416975519),(191,309521886043794948979329105940),(195,15827698275144519852052),(201,1139540462862344353),(204,11437539807242182107173),(205,1139536614571745468),(214,4612194980714980540464),(215,4575080794195117850668),(216,9335083949321390563534),(217,9335115471769801638038),(218,10331077493571463618580),(220,508963389050642505),(223,114852565058370487919845417),(224,563009331411771440),(227,1261054627659587589),(228,4501428928088258117663),(233,4575080794195117850661),(234,1013428127551529120),(235,1039907416100938408636520579120),(238,917576),(243,169876224376840),(246,13134590742770001485897),(253,108209781791927237704228868),(254,11363757328498919055401),(256,3800484180133484503048),(257,1031445275377049801),(260,37783433282871452972195881),(267,139103322202327),(269,120410952949913),(270,3023159),(271,792315780876143723259682529312),(272,12101501001654058819601),(273,1139531666299584700),(274,6653437517734143567478510691319833),(278,999917328669073543),(279,557139516642244229129871827105),(285,1974344),(286,1860048775423967273),(290,13134644785966536564809),(292,1013430876330598559),(293,27204041057644087159070738),(294,224306412503116),(299,532377689077271964643064283161),(300,61147003104704680988952183158996320300),(301,13208377720165357707305),(306,123709957972128),(308,139101979844796),(312,1139534415212953804),(314,111225750706035704868872240),(315,1720437186572705854),(316,68725785403423),(319,188022797295635),(321,224854020571180),(322,1031448024424554697),(326,13023815693936053395461),(327,735400463045238217874556133401),(330,463922443028152367),(333,968389382498754719),(335,138003139313814),(337,3800308524903200661512),(339,900799097895395409),(340,18777394179259164726332987374385176597),(342,1085491220154384591),(347,8892344074405139898569),(349,1481734860644581396),(350,68916667739741308687400985),(355,170427859460137),(357,27808430166968156451012616),(361,15385039471619370197028),(364,16980279383),(372,10920981420936351916049),(375,16980295765),(376,12138286389664713850905),(379,9335079445721427542209),(380,56630687899689),(383,999917329071644804),(387,122060220833990),(388,1067478469435760772),(389,3726625148993387438105),(392,37783101282034714585768009),(394,1261048030589820948),(396,9335065931073784643729),(408,5132014195067140420346216924758069),(410,564564738362135384879714967593),(415,7748189990480797316849609201778719),(416,1531274456545263635),(420,1000348642757232654570198564870),(426,1013431976714690761),(431,170431214952489),(438,8412152194057900466201),(440,29319919527918515348176916),(443,1085491219684565152),(444,1400681613432176678),(445,1035942826683719814),(447,279807697917532493240246599712),(448,126449676263465),(449,15385039467770878173204),(451,25636487227),(453,114860497212371975625351241),(456,13208332681418627137543),(457,2292184663154700393794776561139737),(476,37783101318059662709833774),(477,9334863232799689334808),(481,1013428127618572447),(484,9335137999663073304749),(487,11438305440068817715206),(488,4169428083100581437471),(489,495226796428201961972371275801),(492,111225787599531549271793705),(495,11363433067675876753413),(496,9335133490566693347532),(497,767553956336838364962102591492),(498,810731505945059460),(500,115154243088435036375621705),(507,3726683693039764185108),(508,13577312601638340788271),(510,34155733486834876093374489),(511,5132043909859803321048669707731096),(519,1860048775423967270),(527,1711436585126027349),(528,15385147569556373078084),(530,210013029638203),(531,20804157471),(540,19931766822),(541,309519165702428369790305640480),(546,762659319474357767117593583620),(547,1892424),(552,4169428083101185515561),(555,218254266122244),(556,1139536064413335652),(557,12101424440460393521157),(558,222652312633348),(559,1824004580007124998),(560,3800484189480138743849),(561,15385147558008749203476),(562,4612100396326377136148),(563,4575224926977527496780),(564,463922444504735785),(566,3547445),(567,11363649242107862130708),(568,171154380106702856),(569,436896996973215769),(572,3449113),(574,3514649),(575,3547417),(576,3800322039550977507336),(577,3318049),(578,841827035144207538489986850822),(579,3252517),(581,10330559527381406916633),(582,3252519),(586,1892452),(587,1387141674538803220),(588,3547433),(590,116556621946973),(591,217707194990636),(592,222105241501740),(593,120960977641668),(594,13134568224769045602309),(601,30528587061584315375886356),(603,3449143),(606,3547447),(607,1026935627428962436),(613,3547457),(614,11437359662154890919940),(615,127006479384728),(616,12581062304373972213785),(617,1783494178157273166),(618,1040455223410835663),(619,4612194984565821636688),(620,1396172513494868009),(621,120960709206164),(625,2292179710789637652135441617723417),(626,3481929),(629,1261048029516038151),(631,37480869804610860333277257),(632,69219231389185426411004063),(633,30528992813381748808515604),(634,3318109),(635,49183728006410635056421302100664926216),(638,1265562078530912276),(641,810716658712412225),(643,3800484189479333339156),(644,508963389520199721),(645,2693503884329522348057),(647,1139534414541824160),(649,88520954478622),(650,12101455965657785245703),(651,309519165702410366387248021545),(653,138542827675701),(656,508963389251969065),(658,3514721),(659,762589200042650530362150666244),(661,4612194980714644938793),(662,98966248267911),(664,3514711),(665,549499634591449126),(666,3481957),(669,4058747622506614882345),(671,517290349428479908660549030628439527792681),(672,3481959),(673,1585320400517324825),(675,1013431426824708302),(677,122060556394709),(678,15385147566807593812028),(680,30528439411059537521967124),(681,4612194985665198800944),(682,86865780940825),(686,3481969),(687,9335178533160573698252),(690,1860053722890649650),(691,9335133490567028842644),(692,20804182047),(693,1139528367697231896),(694,16980295892),(695,1139534415078768788),(696,1139528367697362984),(697,1080969473349263401),(699,1013428127551463569),(706,102762089251001896586608646),(709,1581080),(711,8855121781692070961176),(716,8855337954475728314409),(753,1139548160853319900),(779,1914091971422060592),(809,188022797295701),(811,210013029818430),(812,3416421),(813,1387155418501259289),(815,3210102804131778953224),(816,3383607),(817,2547993),(818,18858098738),(819,436895897461628953),(820,69521167673658758919274630),(821,3416445),(823,1720443784716410942),(824,1391679912071176228),(826,23690199102),(830,20804255797),(832,3383679),(834,1013428127551529110),(837,13208377720165357969481),(839,4295295000),(843,4058720597062372016160),(846,1535771458297954312),(850,3416405),(853,110511119958040),(854,83569595187224),(857,25692699239112873404039188),(859,118211795796118),(860,990909030104408265),(861,210014908956737),(865,292766964483670048),(866,1253416),(867,175926222913568),(868,120960709206212),(870,1387155418031357977),(871,981901830849675412),(872,1139543212245614780),(873,3320765255823988736044),(874,1720437186975481918),(875,3416373),(876,1139543211641512124),(878,1031445275242807497),(881,3514709),(884,3383655),(885,4612194981816908029993),(889,126034243319974085320417305),(891,13577312588992682000429),(892,1391681012522254396),(893,37783433282875301464145940),(897,170428664791078),(898,292761466791313440),(899,2531625),(900,19647332181198188725927944),(907,3449161),(908,2892105),(910,549490835746865190),(911,900803498021822473),(915,1661854653530554376),(917,4575080795294830805029),(920,170428463489062),(921,13134545706772720951337),(922,2695479),(923,12544240884268099248148),(925,1711436585461653596),(926,170428664815654),(928,8412616123095850721344),(929,12987016787981905764384),(933,3514697),(934,1085491220154228896),(935,12101424440460527869977),(936,12544240884268099321929),(938,114860497212360430753120276),(939,12101392913613734617113),(941,4612100396326712680473),(943,99136086609449551411879961),(944,1026930671908069381),(945,29319845686892426971840520),(950,851279296895164548),(953,2924841),(955,105559626096665),(958,1481701871268823048),(961,169328817643540),(963,29319845686869884097691656),(964,20804280373),(965,2693517391279912386585),(966,2793753),(967,1265558230038773780),(968,3481897),(969,2433305),(975,20804182054),(976,117112081981461),(977,139103053717710),(978,1261048030589878297),(979,10920927384338228887560),(980,1253428),(986,118211795779732),(987,1139534414541717664),(988,106389641527147772022104089),(991,10920801280799883444249),(992,1612349146651058246),(993,1720442135448969310),(997,123709756727494),(1000,900799093062967305),(1007,210015110225951),(1008,1013428127618302111),(1009,1085491219684516000),(1010,60479649800257),(1011,1080943079768596521),(1012,139104060145787),(1013,8855391997672062066729),(1017,9335115476717939490980),(1019,3136320334185749331972),(1020,12101573072442572177416),(1021,27808430103891370167140360),(1023,1612349146651205673),(1024,238046415101960),(1026,8191322758106250936466),(1027,13134590742771008118852),(1028,118211594543254),(1029,117112082899092),(1032,2951807851951869337608),(1033,20804255763),(1034,1139528917520589001),(1036,122060220833927),(1039,99135643833552435346219033),(1042,197366699671590),(1045,1711436584052031547),(1046,8412674679794329354372),(1049,122060220833942),(1052,1026937826452086931),(1057,1031445275242733716),(1058,10920927381589449711621),(1059,210014103388219),(1061,1040455223410860239),(1063,139102516814029),(1065,13577312605486631624745),(1068,222657614962764),(1073,1837528577726980174),(1076,123709689569481),(1082,67077121941551),(1083,227057540513823),(1085,2941237),(1086,123709823770784),(1088,106113677393950),(1090,238051180060713),(1096,123709689569425),(1098,13577312605487772540976),(1100,1387164214124421140),(1102,116551789518869),(1105,170431215026217),(1108,1139534415615705294),(1109,1337625720956297257),(1114,1139534415213011077),(1116,1842007985816510510),(1118,107598198429891477224464425),(1120,10920801280799883427865),(1122,563012082741026869),(1124,1400688211173105726),(1126,12544240880419607224340),(1127,10920927390935567114248),(1129,12101424440460393652249),(1131,11806425149670295044137),(1132,30829748429675369062522886),(1133,1612356293946564646),(1135,1261030437329993735),(1143,132506252427473),(1145,8264952076524132671509),(1146,1384500),(1147,83568588398613),(1148,11363649248705133297709),(1149,1013429776953229457),(1151,1842018978516606982),(1153,1720442135448633391),(1160,11474325221644538421268),(1163,27917795378),(1165,1720442132025958439),(1166,139103322218702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687362,get4 s2687362 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687362 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15742e6853f0b89 0x130c26386590cd6 0x4fc3f380590d8e 0xa601481c5014a) (w 0x2042e287df0b71 0x2bc01480c9016e 0x1042dd808306d2 0xe5c2e783990316)) (q (w 0xcbc1a780868053 0x62c18680410052 0xe5c19485cf0732 0xc9c19082551096) (w 0xaf431840298312 0x20600c85ba80b3 0x187c2f4812b0c45 0x1732041c61d0c12))) (q (q (w 0x171c04a80d307fa 0x20e2dd80410106 0x20a043c16908e9 0x62c0c48029061a) (w 0xe6c0118399072e 0xcbc18340238b7a 0x18e408b85ce8053 0x20e313861d0c7a)) (q (w 0x17c42fb802b0be9 0xbb400c85e90bd6 0x124427b87028057 0x108420682c5096a) (w 0x187402681f10106 0x18e41d881c10082 0x5342e78627072e 0xf7428b40838c7a)))) (q (q (q (w 0x5340e285530106 0x18f431c860f0b9e 0x10401586270bde 0x1092015c3970316) (w 0x204c3df84f704ea 0x12442ac858711ae 0x53402684c3096a 0x9d408a4083838a)) (q (w 0x132c340856111ae 0x53427484df0e96 0x102c38e40a5838a 0xdf4211830301e2) (w 0x1d5c1f784ef01d2 0x7140f880a5103e 0x2de1ed80830cb2 0xb7c16181ed08cd))) (q (q (w 0x1a940f883db016e 0x35a05bc0830cb2 0x163403c8073097a 0x108c161844b119a) (w 0x207a069c1c5009a 0x20c32c80a509de 0x20c35280b701a6 0x187431e86390c1e)) (q (w 0xe2404086270bde 0xbb41cb818b0082 0x38a015c02b085e 0x1964169855d0246) (w 0xa343b184cb0d4a 0xa84294851f0a46 0x17d402a80bf0f72 0x17bc2f385e90bd6))))) (q (q (q (q (w 0xb2c0aa84e88103 0x71402681f1103e 0x1214078850a8107 0x233c4228166814b) (w 0x13428284bd0932 0xa5c05281c5029a 0x5340e28083053a 0x187431e860f03e2)) (q (w 0x16f404080190c4e 0x642f8408185da 0xac04040198c72 0xbb400c80230736) (w 0x1042de818b072e 0x3c414b80e88033 0x26c3df881f0eae 0x140423f849909ca))) (q (q (w 0x53402681f10a0a 0x15c418885ce8057 0x17a42f585f10bea 0xff430840818bde) (w 0x272041c3170622 0x190405f87510f1a 0xb0418b80830c2a 0x20e02680170b9e)) (q (w 0x182c31680cf0c51 0x1d2041c04d0106 0x10ec0b281a90022 0x186405f80170b9e) (w 0x20c304861f0c46 0x12cc0f882a88023 0x187431e86390c1e 0x16404080110c4e)))) (q (q (q (w 0x16f40c580410032 0x461cb80230736 0x86422b84d3022d 0x1e4039865f0426) (w 0xb0402684b303e2 0x2304073841e8033 0xa7424c857f049a 0xb6c16585050dc6)) (q (w 0x117c22b848909a6 0x13403c807311fe 0x1643c7831480b3 0x13432f82130432) (w 0x15fc09040598582 0x1040c389110992 0x132425d812080eb 0xbd419e824a8103))) (q (q (w 0x20e16085310ca6 0x1cc041857f0101 0x53402c876100ea 0x1041cd80190c22) (w 0x661cb80170b9e 0x1d4428280bb1001 0x84c10c845709a6 0x7c403c80730cbe)) (q (w 0x6430a86410966 0xe5c00b85cf0582 0x104026801106ae 0x145407882f08033) (w 0x12f40e284cc80b3 0x9fc29f83d880e7 0x144429c85630b02 0x53402c800100e6)))))) (q (q (q (q (q (w 0x1dcc42240598082 0x5340208059094a 0x7140b340598762 0x19843c881a9108a) (w 0x11dc23a847b0a9a 0x5340208059062a 0x19ac04040598762 0xfea03ac47708fa)) (q (w 0x14442b182f5046e 0x53400080730592 0x42a000c1f50762 0x1d418a800101e2) (w 0x18a4020805903ea 0x64305862d021a 0x2112000c3970046 0x59a00cc1c70f26))) (q (q (w 0x6b40eb81a9096e 0x5c2e78019038a 0x187c3118619029a 0x8c1cd80010c12) (w 0x3a2000c3970082 0x90404f885304fa 0x3c438b84790aba 0x76c38484c5098e)) (q (w 0xa4c057814d009a 0xdaa00cc36506ce 0x1b1c057806b11f6 0xcbc1a68347024a) (w 0x5340f881c50032 0x6fc335803080b3 0x154c27183db053a 0x5340f881c50762)))) (q (q (q (w 0x641a580588063 0xac16d4019838a 0xc3445484d5057e 0xc42e782170032) (w 0x17340f880410712 0x170c2e085c50b92 0xe6c00085bf072e 0x62c2dd80110046)) (q (w 0xe642de81890b7a 0x4c409b837e8003 0x137412e82248023 0x1d0c1ae821f04ee) (w 0x1494260858d0506 0x67c0d2814309ca 0x12e425d8661097a 0x57c39e86c30e0a))) (q (q (w 0x660e280bf0542 0x3140ec819f11b1 0x1b5c23e84c111f2 0x8e25a84bb0cc2) (w 0x12d2015c30b0bdd 0x115c1e782c50706 0x15443594031891a 0xc423b84ea80b3)) (q (w 0x7340e9849f0de6 0x37c03d815f0396 0x19f439a82428063 0x7b43fb403f807e) (w 0x19642c688cd04ee 0x60425a84bd0d4a 0x1641508031007e 0x164070815f00f6))))) (q (q (q (q (w 0x18443a086150063 0xcd403d823502be 0xfe11a80950cce 0xc202cc0e100b1) (w 0x57c2fa85f100aa 0x8d401f81d100f6 0x12ec23e809a8063 0x44011878880ab)) (q (w 0x57c09c87a68023 0x79c2374023809a 0x10404a84ce80d7 0x1e8a039c00102d6) (w 0x1ac03782e502a2 0x16ec1cd85c1009a 0x17142dc818f059a 0xf40af80b50eee))) (q (q (w 0x10404a800102d6 0x1d4153835c80eb 0x784030854b065e 0x2540488053097e) (w 0x78c106826d031e 0x6740b884af0a4a 0x9436483090886 0x1041ba839b059a)) (q (w 0x1e8c26d806f02be 0x77203cc00102a2 0x139403c859f0442 0x7840b88061095a) (w 0x110c136819d03c6 0x12fc1848053041a 0x1b24012806f03d2 0x2440a887a309b6)))) (q (q (q (w 0xe64020815f012a 0xe6c0c7800106ea 0x19d42a14053859a 0x95c2e8833b039e) (w 0x14c2e685c10542 0x1d41cc8041059a 0xf42e2839b031e 0x10404a800102d6)) (q (w 0x6412b801080a7 0x111c0e2815f0542 0xb3403a83890b9a 0x5ac01e83990b8a) (w 0x16fc0208001012a 0xc62008c5c300a6 0xba200cc0d10aee 0x36c00c859b051e))) (q (q (w 0x85c1ce80730bd6 0x57c312862d0c4e 0x254000816b007a 0x6600883990082) (w 0xdd41cd82f70b8d 0x1254008801900e6 0x10400086670023 0x63c1cd83308033)) (q (w 0x254000816b007a 0x14e00882d70082 0x60c030c6630915 0x1e60af808500eb) (w 0x206257847d0915 0x19840cc40838d9a 0x20e041848b08ea 0xc404180810cb5))))))) (q (q (q (q (q (q (w 0xe242e0803f031e 0xb5c1cc842f0002 0x641cb80410022 0xac30e40198736) (w 0x13f40da402b8c72 0x104c15f855f061a 0x1ec12a84d50aee 0x32c0be4031842e)) (q (w 0x67405787b6807f 0x1b5c23e865b0132 0xf4c2b484b50976 0x1842b4408180f6) (w 0x177c30f85f100c3 0xac018803f0102 0x40c7839700a6 0x6400883990082))) (q (q (w 0x1aa008c39b00e6 0x1aa00cc0770086 0x6ac24f402b809a 0x7f438388c08063) (w 0x16ea021c14701aa 0x1c40424053873a 0x10c00c802b0346 0x1254029852b0046)) (q (w 0x111c000804102be 0x606680110b9e 0xc8425140118b96 0xb5404782fc8033) (w 0xae1d585c08047 0x1062b481cf1191 0xb8a01cc0390205 0x9c183404382da)))) (q (q (q (w 0x14e166812e804f 0x13ca035c25107c1 0x1aa038c1f901c2 0xd2c156406b864a) (w 0x14142c0875480e7 0x20e0b580888103 0x652042c1770b79 0x20e42de408982d6)) (q (w 0x2960b581188123 0xf205bc16b11e5 0x3742de403d82d6 0x3160b583ba8177) (w 0xf92066c16b0259 0x5ac28140cf82d6 0x35e0b5876c81a7 0x14b206ec16b07fd))) (q (q (w 0x431540df82d6 0x38e3be87f881c3 0x39e16e8409071d 0xf7a02ac0550305) (w 0x19843cf40eb80ee 0x50c38240f7894e 0x7bc07140ff81f2 0xf8c3698077008a)) (q (w 0x19843408813070e 0x1a5c199833902be 0x218a022c3d50542 0x7643dc83f51172) (w 0x114260851d0aae 0xdfc34b81490672 0x7141ea80bf01fe 0x10a022c15f0542))))) (q (q (q (q (w 0x8f428e4043859a 0x9541a3854a81c7 0x3fe16686b900a6 0x952080c41d067d) (w 0x3fc193832100a6 0x3fe0a5848080a7 0xb4a085c2d90c49 0x1a9402b410d81b6)) (q (w 0x71428440578dae 0x101c41288da822b 0x14cc2a088da822f 0x1cf41ea81198972) (w 0x7142994121838a 0x540fd412381e6 0x560af846f0e66 0x466079811909b1))) (q (q (w 0x364205825b0a4d 0x4960ba817101aa 0x171a095c14107f1 0xec119412d80a6) (w 0xee00082530f96 0xbea097c32b0db1 0x10fc221841306c2 0xcc02d813a8263)) (q (w 0x10ac14f811d0072 0x78c0f281df0882 0xfc123811301a2 0xac4195826b0162) (w 0xf1c12783e70a1e 0x8d401540338002 0x12d408485c88057 0xe60af81cf0302)))) (q (q (q (w 0xe42f080130bbd 0x77c09d4039913a 0x40c01c80bb03ca 0x8a402d802b0b76) (w 0x34400083e70066 0x143c05883c7079a 0x162c127803f0656 0x142019c3af00a6)) (q (w 0x83c00382470226 0xaac1138577003e 0x24a01cc05304e2 0xe141234005800a) (w 0xe400383a500a2 0x15dc1e18005003e 0x9c411382ab0d0a 0x1e2c580950066))) (q (q (w 0x89c0ea81e30261 0x64c287401f800e 0x1c00f82710656 0x6c200fc56d000f) (w 0x8bc1b54033850a 0xe6194806b10d2 0x164a028c2350475 0x12d4248856905d2)) (q (w 0x18fa02dc0db0212 0x177c01e81cf08a2 0xcbc068805b0c66 0xd5443e824900de) (w 0x1442e680390ace 0xca4003858b012a 0xac2dd80a7003e 0xd5400d8082800f)))))) (q (q (q (q (q (w 0x210c01982d110d2 0x29c00386dd050a 0x162c04a801f0652 0x21f40f1816e800f) (w 0x6e003832905ee 0xe7c2c78139021d 0x1c7c00085b501e6 0x80200fc0070aee)) (q (w 0x1c7c00f85b303e2 0x42da85770d1e 0x7442d5856b0b5a 0x64400d815f000e) (w 0x16ec17c8618803f 0x1c2e2818f002e 0x4e43df402b8036 0xce079815f0fd6))) (q (q (w 0xbec15f84d105b9 0xf0c1b38287061a 0xe603d834b0196 0x15dc0af80750065) (w 0x10e4087403381e6 0x1c7c07980330b32 0xe7c0c785770b76 0x7c04a801b000e)) (q (w 0x1842ef402b8056 0x187c0c785bb0072 0x1c01584590c52 0x1782015c01f0036) (w 0x63c2dd80610072 0x1c00086350c42 0xac0708017003e 0x63c2dd40178036)))) (q (q (q (w 0xaa019c30b0057 0x170401980e1024e 0x7c00d8007002e 0x10a40b680cc802f) (w 0x1b442f184110826 0x247416c800b078a 0x63c00b80070b8a 0x6e00b82548017)) (q (w 0xcac1e3819306d5 0x2c10b88ef0036 0xca413482228017 0x78c0d880fc8037) (w 0x9440058017000e 0x2342e0401b8036 0x16ac23480c4803f 0x16ec0f48293003e))) (q (q (w 0x78c00c836b065e 0x4a4032806f031e 0x6c12a84290882 0x2c00b80070b8a) (w 0x6c417b40198652 0x5c0038019042e 0x78c0cd83ac8033 0x1c1958001031e)) (q (w 0xec12a401b8016 0x5c003801b003f 0x1411981b28037 0x98c3f980d70006) (w 0xcac3db83cd06d6 0x85c0c78255075a 0x2c00b80070002 0xfc12a40058036))))) (q (q (q (q (w 0x1600b8005042e 0x64002810b05de 0x6e2002c0a70322 0x1cc2003c3d50092) (w 0x73433086811236 0x5e3d084368017 0x36409280f50721 0x5d4205816102c6)) (q (w 0x12742e7401b82e2 0x1f437481fa8067 0x22f428388ab0a5e 0x19ac00b87828073) (w 0x65c42340178dae 0xfe2aa85a0807b 0x18a024c3530459 0x1f4038405b80d2))) (q (q (w 0x14e02980dc80c3 0x16ea031c3a90b75 0xeac2dd40658746 0x1ae47a85ba80d3) (w 0xeb2038c10502b9 0x4140444075820a 0x26c007817280fb 0xd0422e400f80ee)) (q (w 0x644309407788be 0x7a044c0010b6a 0x7e13287e30e9a 0xee40af83050ac9) (w 0xe3c1c6813504f6 0x1ba41ea866f0f86 0x23621881a30d02 0x1ed2049c6690d6d)))) (q (q (q (w 0x84401440b18416 0xc0401b80ac8053 0x2ee247810e815b 0x1ada049c2cd0125) (w 0x416680ed006a 0x2ee20780ba806b 0x482062c1a3092d 0x1c420040cd81e6)) (q (w 0x1002038c3eb0792 0x1bda068c2b30796 0x7dc40340d7823e 0x376072825881b3) (w 0x2252076c1a31055 0x5ca07ec3dd0282 0x162081c1710e56 0x199c2d0405983f2))) (q (q (w 0x16a082c6c50b86 0x80c02dc25506e6 0x20c0498809102a 0x42616680cf01be) (w 0xb3426d80250d8a 0x4161868001020a 0xcbc35d80170b0d 0x10740d382cd0a96)) (q (w 0x173c082830d0066 0xd4c2784105820a 0x43e06685cc8217 0x422089c011020a) (w 0x416684db004a 0x47e1cf85c88213 0x136c0f4806f07ed 0x47c2e1836f0d92)))))))) (q (q (q (q (q (q (q (w 0x44c0088105061a 0x494230811e824b 0x41608280110226 0x1172089c2b70075) (w 0x16341a484bd1026 0xa5436a80fb094e 0x71409080ab00c2 0xc72030c36f02be)) (q (w 0x14bc1a480d909ea 0x2ac07d80f9094e 0x16a07cc36f0242 0x24c404820303fe) (w 0x9406f80cf0106 0x416686c909b6 0x342041c5c300b7 0x10ac08e83eb02ae))) (q (q (w 0x4bc21e80a500e2 0x1cc12a83c70566 0x1f2049c2170002 0xc0c07c40cf83a2) (w 0x17342e585c900c2 0x4031806511ee 0x23142e64061819e 0x33c03085cb00c6)) (q (w 0x4082830d0106 0x2bc0e4851280c3 0x10741b2836b065e 0x9542e7851b0566) (w 0xc3403981130126 0x172c08785c703a2 0x41403086c50002 0x1ce186808280c3)))) (q (q (q (w 0x418580390b69 0x18c039c0730b92 0x20e1cf83ed03ba 0x171a049c30d00b5) (w 0x3cc07b40338066 0x37e186810881a3 0x34408c81cd0205 0xdec02e40f782be)) (q (w 0xf5407b40f9806e 0x10bc00085cd0b96 0x20c06f85c300f6 0x1842df802b00c2) (w 0x400985b48107 0x20c2d040138b66 0x3140d586d28107 0x24c01940df8f06))) (q (q (w 0x1bac31440338106 0xd2c02140838c5e 0x240c06f4043868e 0x12d425e86d70b1a) (w 0x9e42b481cf068a 0x7cc22d4093883a 0x3de01585be81bf 0x3ee07080410c59)) (q (w 0xc4c18d80930b99 0x24e2dc889d01f6 0x16c2d083670196 0xcc18680050b9e) (w 0x3ec1a6809281f7 0x142e7805b0b42 0x1842df8033061a 0xac03981dc8067))))) (q (q (q (q (w 0x16fc019839f07da 0xcec1e8403380c2 0x64403085be80e7 0x40c32b40338066) (w 0x1474005846d0d02 0xdc41ac84050a52 0xb0c033406182be 0x1be43c14067858a)) (q (w 0xc60d180308127 0x37a07dc4770915 0x1da06fc1f30576 0x1b8c25082e103e6) (w 0x1ec25384af0016 0x30424184888017 0x1ec0078099088a 0x1ec275800b02be))) (q (q (w 0x10cc204808c801f 0x11d4352866b05ba 0x11fc040841d08ee 0xb74162807880ef) (w 0x11dc36b86a501d6 0x68c245815f00f6 0x1e603d84650356 0xf5407987271129)) (q (w 0x23607183588103 0x266163821d01f9 0x202060c87b08dd 0x19f2025c04b029e) (w 0x1b4a040c10d096a 0x1a9433580ed0716 0x5fc338889881c7 0x13ac00540db81b6)))) (q (q (q (w 0xc2005c07b088a 0x10740058875090e 0x3bc393400b8346 0x462018c12b0282) (w 0xc40af80d10206 0x1e432340d187aa 0x1ec06880eb8002 0x372068c04d0542)) (q (w 0xb7401e80d70586 0x1a9402b86810aba 0x7ac23b847508f6 0xf5403d87fb013e) (w 0x15e34e82e0807b 0x1a9437487c105b9 0x27c11b847708ea 0x19c3a7409f8ff6))) (q (q (w 0x11ec35284e505ba 0x19e026805708ee 0xac00880450b7d 0xd62022c5a10b9a) (w 0x1394294875f0052 0xa6150847b08fe 0x42c01180490011 0xb9c26d85b90f46)) (q (w 0xa404d806f0162 0xa840268257016a 0x199446f4023859a 0x1b5c35281030b0a) (w 0x57c03080fb0672 0x1e1c05f862b0132 0x152024c2a1009a 0x156026815f01e6)))))) (q (q (q (q (q (w 0x122030c32f0119 0x1ec217800100aa 0x403a80230b86 0x1c641ac40238b9a) (w 0x20cc108832f0ebe 0x1782024c2a10d6e 0x2064004808f06be 0x2a4274832f097a)) (q (w 0x2c417381e911a6 0x2d4024809b00de 0x134000802904ae 0x26a004c2cd0542) (w 0xe4a014c04d0052 0x38c07a80e5042a 0x35416282c3018a 0x1a9416e840d02e6))) (q (q (w 0xc4068807b0dae 0x1e1c0f580bf01d6 0x3ec03d80df00ae 0xa84011804d0b86) (w 0xc1c07c85908047 0x8400180a9065e 0xb9c41681e9003a 0x95c03780af017a)) (q (w 0x8c16680090052 0x173402680010542 0x170401980450b42 0x19402985c68007) (w 0xebc3f485648013 0x36409987f7033a 0x14d4275865b0d16 0x140423f846d0dd2)))) (q (q (q (w 0xb8402c850509f6 0x18443a0807b06de 0x170a00ec15f0c16 0x13ec2e4889d0e6e) (w 0x44015801d0156 0xcc2d0800900ca 0x245a004c5cd0006 0x57c20e81c5002e)) (q (w 0x5e16685bf034e 0xfa426b401d8056 0x184c1ea83b10e76 0x742e740218c22) (w 0xac46285a8803b 0x2400e40238b6a 0x18fc083862a803b 0x184c3ad862a8053))) (q (q (w 0x3c15280de8063 0x24c0d181ab0016 0x2314305807b00ee 0xdd4018841d0082) (w 0x2314014400b8002 0x4015800b0042 0x401980230b9e 0x7400180090b9e)) (q (w 0xbfa004c5c10b9a 0x15bc45a83290086 0x9a005c2cd0b8e 0x151c021400f9102) (w 0x1042e6401d8696 0x5c00e8011001e 0x354236801a801f 0x10dc37d853d0b02))))) (q (q (q (q (w 0x3a00bc41d08c6 0x2c2e785c70076 0x400480750006 0x14142a280e68017) (w 0x2dc007c88501e6 0x18ec31e862707aa 0x1403e401b8002 0xa4c016809e803b)) (q (w 0x84033848a8043 0x27c01e4021809a 0xd3405d80ef007e 0x1342e18021065e) (w 0x53400883d5085e 0xcc00285bf113a 0x403a83750b9a 0xc004800b0036))) (q (q (w 0x1e431540218066 0x1fac30b84b88047 0x1f84149889106be 0x9e1ea85d90196) (w 0x9c014c07b001d 0x401183d50082 0x227400b40238076 0x5e018860b034e)) (q (w 0x400b875b0b7d 0x1ec02a40178046 0x173c00b86450c5a 0xc019801b0042) (w 0x168400580010012 0x2636280038b82 0x22c06180610159 0x12c2ea81bd0b2e)))) (q (q (q (w 0xf5415080730232 0x2e0c880010c26 0x2c00bc0cd0021 0x31c056400b8b8e) (w 0x73c2ea808b069a 0xf543098119037a 0x5c0c880010c26 0x2400580030012)) (q (w 0x2e2e680330006 0x182400080cd0c41 0x2400586230322 0x1e8c02d40038006) (w 0xa004c2cd0536 0x3043ff400b80d2 0x172c03985b8802f 0x262e680010012))) (q (q (w 0xf5400b800f0c51 0x3e2e6801102be 0x1ec31481270c55 0x41d08009001e) (w 0x3e0af80168013 0x173a00bc66106bd 0xed40d740098012 0x72c0e68013001a)) (q (w 0xf5408c83a10d5a 0x401980090b6a 0x2c00182350b9a 0x18ec09386388013) (w 0x173c1d0801d0b62 0x2c00180010012 0x1e7c42c83788013 0x72c21984a1076e))))))) (q (q (q (q (q (q (w 0x46410488750aea 0x57c1ea841d002e 0x173400085cb01e6 0x36004800b0066) (w 0xe8431f83b101b5 0x4e000862b00f6 0xa200bc3a10105 0x4b4009801707aa)) (q (w 0x1aaa009c42f0b9a 0x3400985b50dd6 0x2c00080330012 0x2a004c0030b9a) (w 0x1752004c009019e 0x15cc0e7806f009e 0xf5429d8119001e 0x2241d086110b9a))) (q (q (w 0x2e0c886c5012a 0x1b14006c10f0021 0xe00180090016 0x17242d083ed008d) (w 0xe7c00880f70006 0x33c03140098006 0x1b3a004c0090006 0x174038400b9012)) (q (w 0xb8c221826d014a 0x1e8c1e3884f0146 0x3e40581910002 0x95400780d30b9d) (w 0xd4404832f006e 0x416688330d6e 0x86c04586c50222 0x18fc040862a801f)))) (q (q (q (w 0x542e440138c42 0x1b5c32c87910a82 0x5626c84b50972 0xe7c00081c50026) (w 0x3e00786c50222 0x67c2a0807f0b91 0x136436184b9034a 0x172c0af81c501e6)) (q (w 0x444000839f0172 0x2a007c00f0d8a 0xec1bb80a10146 0x1842005c5c7059a) (w 0x184c305839f0072 0x4e0c880010c12 0x441cf81c50029 0x1b14007800b0026))) (q (q (w 0xcc001800900a2 0x429085ca8007 0x172a004c5bf0056 0x1734004800100da) (w 0x262e380030b8a 0x1722005c0190ad9 0xbe437585c10742 0x173c00085cb0056)) (q (w 0xc2e281910016 0x172c00385c48017 0x1a42e040078002 0xc00685cd000e) (w 0x242e6800b0b7e 0xe00185c4800f 0xa004c063000d 0x77400480010702))))) (q (q (q (q (w 0x1ea4001c00707da 0x1aa004c5a1000f 0x1b430e400b8006 0x21c3d2400d8c42) (w 0x461ea8122801f 0x4e00180a70b7d 0xf5400880f3022d 0x56079878a8023)) (q (w 0x173200bc003014d 0xc0424019873e 0x7600180908037 0x172a001c00306d9) (w 0x400580190022 0x8600b860a8033 0x172400cc0190025 0xe00185a08047))) (q (q (w 0xa013c0e91199 0xe0058019000e 0x171a014c0f308e1 0x4542da40038006) (w 0x1c00c85a90b66 0xcdc007800c800f 0x240a980bf0006 0x5c2df80010016)) (q (w 0x11cc02f87e4801b 0x340018337017e 0x1c006400f838a 0x184a003c00b0002) (w 0x2c003800f0a42 0x5c000800d0006 0x7440240038b8e 0xba003c019059a)))) (q (q (q (w 0xe9c2e08001009a 0x172a006c00b0166 0x2bc06487d10546 0x16e41a68001003e) (w 0x714005800d074e 0x142df80030012 0x162e280030b9e 0xd9423a832f10ed)) (q (w 0x9403784bf012e 0xc16686c905ca 0x9cc013400d8032 0x1394213823f081a) (w 0x11d423d86a50cc2 0xa440880f108ee 0x7c40268471013a 0x16341228100801f))) (q (q (w 0x59425a84bd0cb2 0x7140a2836f1146 0x107401080e10bb2 0x175400a85e0803b) (w 0x8c0ee801d001e 0x3e00b80010012 0x342ea84810bc1 0x100409e85c1009a)) (q (w 0x1064216811b07d6 0x1b3c364826b0036 0xd2c1b1836104aa 0x3c1668377000e) (w 0x142178009012a 0xe9c01d800b002e 0x6400083730006 0x1401f85be800b)))))) (q (q (w 0x1600b8009012a 0x1f442e580ff0b21 0x7c05780c90b7e 0xe9c0058005069a) (w 0x240018001002e 0xe02001c5cd0b8a 0x2c00181dd0002 0x400585cb0022)) (w 0x26 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h11 h14 h27 h28 h44 h52 h58 h59 h63 h64 h78 h92 h116 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u124 := (R (R (R Z3958 u14 14) u60 60) u78 78)
  have u123 := (R u124 (R u116 (R u92 Z3087 92) 116) 124)
  have u122 := (R u124 (R u116 (R u92 Z3093 92) 116) 124)
  have u128 := (R u124 (R u116 (R u92 Z3096 92) 116) 124)
  have u108 := (R u124 (R u116 (R u92 Z3098 92) 116) 124)
  have good : Claims4 f s2687362 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1750,(R Z2909 u128 128),Z4041⟩,⟨Z489,(R u37 Z1972 37),Z3460,Z489⟩,⟨(R (R Z983 u81 81) u91 91),(R (R Z2221 u108 108) u123 123),Z3712,(R (R Z983 u81 81) u91 91)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R (R Z2565 u52 52) u58 58),Z3879,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1787 u33 33),(R u57 Z3112 57),Z4107⟩,⟨(R u92 Z597 92),Z2028,Z3524,(R u92 Z597 92)⟩,⟨(R u21 Z1080 21),Z2356,Z3760,(R u21 Z1080 21)⟩,⟨Z1504,(R u124 (R u116 Z2687 116) 124),(R (R Z3918 u14 14) u78 78),Z1504⟩⟩,⟨⟨Z151,(R (R Z1843 u44 44) u52 52),(R (R Z3207 u122 122) u128 128),Z4144⟩,⟨(R Z801 u14 14),(R u57 Z2067 57),Z3614,(R Z801 u14 14)⟩,⟨Z1189,(R u63 Z2399 63),Z3789,Z1189⟩,⟨(R u63 Z1557 63),(R Z2777 u53 53),(R (R Z3949 u14 14) u78 78),(R u63 Z1557 63)⟩⟩,⟨⟨Z405,(R u37 Z1913 37),Z3328,Z405⟩,⟨Z903,(R (R Z2143 u44 44) u58 58),Z3653,Z903⟩,⟨(R u57 Z1242 57),Z2465,Z3831,(R u57 Z1242 57)⟩,⟨(R u92 Z1643 92),(R u63 Z2824 63),Z3974,(R u92 Z1643 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1756,(R u57 Z2926 57),Z4067⟩,⟨(R Z506 u78 78),(R u101 Z1986 101),Z3495,(R Z506 u78 78)⟩,⟨Z992,(R u101 Z2317 101),Z3718,Z992⟩,⟨(R u124 (R u92 Z1433 92) 124),Z2594,Z3883,(R u124 (R u92 Z1433 92) 124)⟩⟩,⟨⟨Z88,Z1800,(R u121 Z3137 121),Z4116⟩,⟨Z724,Z2035,Z3564,Z724⟩,⟨(R u85 Z1104 85),Z2367,Z3764,(R u85 Z1104 85)⟩,⟨Z1515,(R u124 (R u116 Z2691 116) 124),Z3925,Z1515⟩⟩,⟨⟨Z159,(R u37 Z1873 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4163⟩,⟨Z812,(R u57 Z2080 57),Z3618,Z812⟩,⟨Z1197,Z2412,Z3816,Z1197⟩,⟨(R u63 Z1563 63),Z2794,(R (R Z3953 u14 14) u78 78),(R u63 Z1563 63)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1936 101),Z3335,(R u65 Z441 65)⟩,⟨(R Z930 u81 81),(R Z2168 u122 122),Z3660,(R Z930 u81 81)⟩,⟨(R u121 Z1271 121),(R (R Z2486 u108 108) u128 128),Z3840,(R u121 Z1271 121)⟩,⟨Z1712,(R (R Z2856 u117 117) u127 127),Z4022,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1765,(R u121 Z2939 121),Z4071⟩,⟨Z556,(R u101 Z1999 101),Z3509,Z556⟩,⟨(R (R Z1015 u28 28) u52 52),Z2332,Z3724,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u124 (R u92 Z1439 92) 124),(R (R Z2618 u52 52) u59 59),(R (R Z3896 u14 14) u78 78),(R u124 (R u92 Z1439 92) 124)⟩⟩,⟨⟨(R u1 Z104 1),Z1811,Z3167,Z4124⟩,⟨Z782,Z2048,Z3570,Z782⟩,⟨(R u21 Z1130 21),Z2383,Z3776,(R u21 Z1130 21)⟩,⟨Z1533,Z2764,Z3931,Z1533⟩⟩,⟨⟨Z188,(R u101 Z1891 101),(R u63 (R Z3237 u59 59) 63),Z188⟩,⟨Z823,(R u121 Z2100 121),Z3635,Z823⟩,⟨Z1202,Z2421,Z3823,Z1202⟩,⟨Z1606,(R Z2802 u117 117),Z3963,Z1606⟩⟩,⟨⟨Z462,Z1957,Z3388,Z462⟩,⟨(R u27 Z944 27),(R (R Z2191 u44 44) u59 59),Z3666,(R u27 Z944 27)⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3866,(R (R Z1311 u28 28) u58 58)⟩,⟨Z1726,Z2863,Z4026,Z1726⟩⟩⟩,⟨⟨⟨Z61,Z1774,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4103⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z2019,Z3515,(R (R (R Z588 u11 11) u28 28) u44 44)⟩,⟨(R u85 Z1060 85),Z2343,Z3749,(R u85 Z1060 85)⟩,⟨(R u21 Z1452 21),(R u124 (R u116 Z2678 116) 124),Z3906,(R u21 Z1452 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1822,(R Z3183 u58 58),Z4133⟩,⟨Z787,Z2055,Z3577,Z787⟩,⟨(R u21 Z1144 21),(R u63 Z2390 63),Z3783,(R u21 Z1144 21)⟩,⟨(R Z1547 u78 78),Z2768,(R (R Z3940 u14 14) u78 78),(R Z1547 u78 78)⟩⟩,⟨⟨Z335,(R u37 Z1907 37),Z3322,Z335⟩,⟨Z897,Z2135,Z3645,Z897⟩,⟨Z1222,(R (R Z2456 u44 44) u64 64),Z3827,Z1222⟩,⟨(R (R Z1629 u28 28) u64 64),Z2813,Z3970,(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨Z474,(R u37 Z1962 37),Z3434,Z474⟩,⟨(R u27 Z954 27),(R (R Z2196 u11 11) u59 59),Z3696,(R u27 Z954 27)⟩,⟨(R u92 Z1326 92),Z2551,Z3875,(R u92 Z1326 92)⟩,⟨Z1732,(R (R Z2884 u52 52) u64 64),Z4035,Z1732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1752,(R u57 Z2923 57),Z4042⟩,⟨Z495,(R u37 Z1974 37),Z3473,Z495⟩,⟨(R (R Z986 u81 81) u91 91),(R u37 Z2278 37),Z3713,(R (R Z986 u81 81) u91 91)⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R Z2567 u52 52) u58 58),Z3880,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1788 u33 33),(R u63 (R u57 Z3117 57) 63),Z4110⟩,⟨(R u92 Z603 92),Z2029,Z3525,(R u92 Z603 92)⟩,⟨(R u21 Z1081 21),Z2358,Z3761,(R u21 Z1081 21)⟩,⟨Z1507,(R u124 (R u116 Z2688 116) 124),Z3919,Z1507⟩⟩,⟨⟨Z155,(R (R Z1844 u44 44) u52 52),(R (R Z3210 u122 122) u128 128),Z4146⟩,⟨Z808,(R u57 Z2070 57),Z3615,Z808⟩,⟨Z1191,(R u63 Z2401 63),Z3791,Z1191⟩,⟨(R u27 Z1558 27),(R Z2778 u53 53),(R (R Z3950 u14 14) u78 78),(R u27 Z1558 27)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1932 101),Z3331,(R u65 Z434 65)⟩,⟨(R Z904 u17 17),(R (R Z2164 u108 108) u122 122),Z3654,(R Z904 u17 17)⟩,⟨(R u57 Z1245 57),Z2470,Z3832,(R u57 Z1245 57)⟩,⟨(R u92 Z1644 92),(R Z2829 u53 53),Z3977,(R u92 Z1644 92)⟩⟩⟩,⟨⟨⟨Z35,Z1758,(R u57 Z2927 57),Z4068⟩,⟨Z545,(R u101 Z1987 101),Z3500,Z545⟩,⟨(R (R Z1011 u28 28) u52 52),Z2325,Z3719,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u124 (R u92 Z1435 92) 124),Z2613,Z3885,(R u124 (R u92 Z1435 92) 124)⟩⟩,⟨⟨(R u1 Z91 1),Z1808,(R u121 Z3138 121),Z4117⟩,⟨(R Z749 u11 11),Z2042,Z3566,(R Z749 u11 11)⟩,⟨(R u85 Z1106 85),Z2369,Z3773,(R u85 Z1106 85)⟩,⟨Z1518,(R u124 (R u116 Z2693 116) 124),Z3928,Z1518⟩⟩,⟨⟨Z160,(R u37 Z1879 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z160⟩,⟨Z813,(R u57 Z2083 57),Z3619,Z813⟩,⟨Z1199,Z2413,Z3817,Z1199⟩,⟨(R u63 (R u27 Z1566 27) 63),Z2795,(R (R Z3954 u14 14) u78 78),(R u63 (R u27 Z1566 27) 63)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1937 101),Z3337,(R u65 Z443 65)⟩,⟨Z936,(R (R Z2169 u108 108) u122 122),Z3661,Z936⟩,⟨Z1288,(R (R Z2487 u108 108) u128 128),Z3841,Z1288⟩,⟨Z1723,(R (R Z2858 u117 117) u127 127),Z4023,Z1723⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1770,(R u121 Z2940 121),Z4072⟩,⟨(R Z559 u91 91),Z2011,Z3510,(R Z559 u91 91)⟩,⟨(R u116 (R u92 Z1035 92) 116),Z2335,Z3742,(R u116 (R u92 Z1035 92) 116)⟩,⟨(R u124 (R u92 Z1440 92) 124),(R (R Z2619 u52 52) u59 59),Z3897,(R u124 (R u92 Z1440 92) 124)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1814 u97 97),(R (R Z3179 u58 58) u64 64),Z4125⟩,⟨Z783,Z2051,Z3572,Z783⟩,⟨(R u21 Z1133 21),(R u63 Z2385 63),Z3778,(R u21 Z1133 21)⟩,⟨Z1539,Z2765,Z3932,Z1539⟩⟩,⟨⟨Z191,(R u101 Z1895 101),Z3317,Z191⟩,⟨(R Z824 u78 78),(R u121 Z2102 121),Z3637,(R Z824 u78 78)⟩,⟨Z1206,Z2426,Z3824,Z1206⟩,⟨Z1609,Z2806,Z3964,Z1609⟩⟩,⟨⟨Z463,(R u37 Z1959 37),Z3417,Z463⟩,⟨(R u27 Z945 27),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3668,(R u27 Z945 27)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3868,(R (R Z1312 u28 28) u58 58)⟩,⟨Z1727,Z2869,Z4027,Z1727⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1775,Z3105,Z4104⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z2022,Z3517,(R (R (R Z589 u11 11) u28 28) u44 44)⟩,⟨(R u85 Z1066 85),Z2346,Z3756,(R u85 Z1066 85)⟩,⟨(R u85 Z1481 85),(R u124 (R u116 Z2681 116) 124),Z3907,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1831,(R (R Z3184 u58 58) u64 64),Z4134⟩,⟨Z794,Z2057,Z3578,Z794⟩,⟨Z1180,(R u63 Z2392 63),Z3784,Z1180⟩,⟨(R Z1550 u78 78),Z2770,(R (R Z3943 u14 14) u78 78),(R Z1550 u78 78)⟩⟩,⟨⟨(R Z348 u69 69),(R u37 Z1909 37),Z3323,(R Z348 u69 69)⟩,⟨Z898,(R (R Z2138 u44 44) u58 58),Z3649,Z898⟩,⟨Z1224,(R (R Z2458 u44 44) u64 64),Z3828,Z1224⟩,⟨(R (R Z1631 u28 28) u64 64),(R u63 Z2814 63),Z3971,(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨Z475,(R u37 Z1969 37),Z3436,Z475⟩,⟨(R u27 Z956 27),(R (R Z2217 u108 108) u123 123),Z3707,(R u27 Z956 27)⟩,⟨(R Z1339 u122 122),Z2560,Z3876,(R Z1339 u122 122)⟩,⟨(R Z1734 u33 33),(R (R Z2885 u52 52) u64 64),Z4038,(R Z1734 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1753,(R u57 Z2924 57),Z4043⟩,⟨Z500,Z1983,Z3488,Z500⟩,⟨Z989,(R u37 Z2287 37),Z3715,Z989⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R u116 Z2579 116),Z3881,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1791 u33 33),(R u63 (R u57 Z3118 57) 63),Z4114⟩,⟨(R Z613 u108 108),Z2030,Z3545,(R Z613 u108 108)⟩,⟨(R u21 Z1083 21),Z2361,Z3762,(R u21 Z1083 21)⟩,⟨Z1511,(R u116 Z2689 116),Z3922,Z1511⟩⟩,⟨⟨Z156,(R u116 Z1847 116),(R u63 Z3227 63),Z4150⟩,⟨Z809,(R u57 Z2074 57),Z3616,Z809⟩,⟨Z1193,(R u63 Z2402 63),Z3792,Z1193⟩,⟨(R u63 (R u27 Z1560 27) 63),Z2790,(R (R Z3951 u14 14) u78 78),(R u63 (R u27 Z1560 27) 63)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1933 101),Z3333,(R u65 Z437 65)⟩,⟨(R Z906 u17 17),(R (R Z2166 u108 108) u122 122),Z3656,(R Z906 u17 17)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2482 u108 108) u128 128),Z3833,(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u92 Z1649 92),Z2851,Z4017,(R u92 Z1649 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1761 u97 97),(R u57 Z2928 57),Z4069⟩,⟨Z547,(R u101 Z1995 101),Z3501,Z547⟩,⟨(R (R Z1013 u28 28) u52 52),Z2329,Z3721,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u124 (R u92 Z1436 92) 124),(R (R Z2615 u52 52) u59 59),Z3886,(R u124 (R u92 Z1436 92) 124)⟩⟩,⟨⟨(R u1 Z92 1),Z1809,(R (R Z3155 u117 117) u127 127),Z4120⟩,⟨Z775,Z2045,Z3568,Z775⟩,⟨(R u85 Z1107 85),Z2372,Z3774,(R u85 Z1107 85)⟩,⟨(R Z1521 u14 14),(R u116 Z2696 116),Z3929,(R Z1521 u14 14)⟩⟩,⟨⟨Z161,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z161⟩,⟨Z821,(R u121 Z2093 121),Z3620,Z821⟩,⟨Z1200,Z2415,Z3820,Z1200⟩,⟨(R u63 (R u27 Z1571 27) 63),Z2796,(R (R Z3957 u14 14) u78 78),(R u63 (R u27 Z1571 27) 63)⟩⟩,⟨⟨Z455,(R u101 Z1938 101),Z3339,Z455⟩,⟨(R u27 Z941 27),Z2170,Z3663,(R u27 Z941 27)⟩,⟨Z1296,Z2488,Z3854,Z1296⟩,⟨Z1724,Z2859,Z4024,Z1724⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1771,(R u121 Z2942 121),Z4075⟩,⟨Z565,Z2016,Z3512,Z565⟩,⟨(R u21 Z1044 21),Z2340,Z3746,(R u21 Z1044 21)⟩,⟨(R u92 (R Z1441 u91 91) 92),(R Z2646 u123 123),Z3900,(R u92 (R Z1441 u91 91) 92)⟩⟩,⟨⟨(R u65 Z118 65),Z1818,(R (R Z3180 u58 58) u64 64),Z4126⟩,⟨Z784,Z2052,Z3574,Z784⟩,⟨(R u21 Z1140 21),Z2387,Z3780,(R u21 Z1140 21)⟩,⟨Z1541,Z2766,Z3933,Z1541⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3318,(R (R Z298 u69 69) u78 78)⟩,⟨Z894,(R u121 Z2106 121),Z3639,Z894⟩,⟨Z1216,(R Z2434 u127 127),Z3825,Z1216⟩,⟨(R Z1627 u28 28),(R u63 Z2811 63),Z3966,(R Z1627 u28 28)⟩⟩,⟨⟨Z469,(R u37 Z1960 37),Z3432,Z469⟩,⟨Z946,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3670,Z946⟩,⟨(R (R Z1314 u28 28) u58 58),Z2541,Z3873,(R (R Z1314 u28 28) u58 58)⟩,⟨Z1728,(R (R Z2880 u52 52) u64 64),Z4030,Z1728⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1782,(R u63 (R u57 Z3106 57) 63),Z4105⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z2023,Z3519,(R (R (R Z590 u11 11) u28 28) u44 44)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2353 u14 14),Z3758,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1500,(R u124 (R u116 Z2682 116) 124),Z3910,Z1500⟩⟩,⟨⟨Z149,(R (R Z1839 u44 44) u52 52),(R (R Z3205 u122 122) u128 128),Z4137⟩,⟨Z795,Z2060,Z3579,Z795⟩,⟨Z1182,(R u63 Z2394 63),Z3786,Z1182⟩,⟨Z1553,Z2771,(R (R Z3944 u14 14) u78 78),Z1553⟩⟩,⟨⟨Z401,(R u37 Z1910 37),Z3325,Z401⟩,⟨Z899,(R (R Z2140 u44 44) u58 58),Z3651,Z899⟩,⟨Z1229,(R (R Z2460 u44 44) u64 64),Z3829,Z1229⟩,⟨(R (R Z1632 u28 28) u64 64),(R u63 Z2815 63),Z3972,(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨Z479,(R u37 Z1970 37),Z3437,Z479⟩,⟨(R Z959 u17 17),(R (R Z2219 u108 108) u123 123),Z3708,(R Z959 u17 17)⟩,⟨(R u27 Z1352 27),(R (R Z2562 u52 52) u58 58),Z3877,(R u27 Z1352 27)⟩,⟨(R Z1735 u33 33),(R u116 Z2897 116),Z4039,(R Z1735 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1755,(R u57 Z2925 57),Z4046⟩,⟨Z505,(R u101 Z1985 101),Z3491,Z505⟩,⟨Z990,(R u101 Z2316 101),Z3716,Z990⟩,⟨(R (R u27 (R Z1367 u11 11) 27) u59 59),(R Z2592 u122 122),Z3882,(R (R u27 (R Z1367 u11 11) 27) u59 59)⟩⟩,⟨⟨(R u65 Z71 65),Z1796,(R u57 Z3124 57),Z4115⟩,⟨(R (R Z665 u69 69) u78 78),Z2031,Z3563,(R (R Z665 u69 69) u78 78)⟩,⟨(R u21 Z1085 21),Z2366,Z3763,(R u21 Z1085 21)⟩,⟨Z1513,(R u124 (R u116 Z2690 116) 124),Z3923,Z1513⟩⟩,⟨⟨Z158,(R Z1866 u108 108),(R u63 Z3231 63),Z4152⟩,⟨Z810,(R u57 Z2076 57),Z3617,Z810⟩,⟨Z1195,Z2409,Z3810,Z1195⟩,⟨(R u63 Z1562 63),Z2793,(R (R Z3952 u14 14) u78 78),(R u63 Z1562 63)⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1934 101),Z3334,(R u65 Z440 65)⟩,⟨(R Z908 u17 17),(R (R Z2167 u108 108) u122 122),Z3658,(R Z908 u17 17)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2484 u108 108) u128 128),Z3835,(R u57 (R u27 Z1251 27) 57)⟩,⟨(R Z1656 u128 128),(R (R Z2853 u117 117) u127 127),Z4019,(R Z1656 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1763 u97 97),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4070⟩,⟨Z551,(R u101 Z1997 101),Z3508,Z551⟩,⟨(R (R Z1014 u28 28) u52 52),Z2330,Z3722,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u124 (R u92 Z1438 92) 124),(R (R Z2616 u52 52) u59 59),Z3895,(R u124 (R u92 Z1438 92) 124)⟩⟩,⟨⟨(R u1 Z100 1),Z1810,Z3158,Z4122⟩,⟨Z777,Z2046,Z3569,Z777⟩,⟨(R u85 Z1111 85),Z2382,Z3775,(R u85 Z1111 85)⟩,⟨(R Z1524 u14 14),Z2753,Z3930,(R Z1524 u14 14)⟩⟩,⟨⟨Z185,(R u101 Z1889 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z185⟩,⟨Z822,(R u121 Z2096 121),Z3632,Z822⟩,⟨Z1201,Z2417,Z3821,Z1201⟩,⟨(R u63 (R u27 Z1572 27) 63),Z2799,(R (R Z3959 u14 14) u78 78),(R u63 (R u27 Z1572 27) 63)⟩⟩,⟨⟨Z459,(R u101 Z1939 101),Z3341,Z459⟩,⟨Z943,Z2181,Z3665,Z943⟩,⟨(R (R Z1310 u28 28) u58 58),(R u57 Z2490 57),Z3861,(R (R Z1310 u28 28) u58 58)⟩,⟨Z1725,Z2862,Z4025,Z1725⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1773,(R u121 Z2944 121),Z4077⟩,⟨(R (R Z586 u11 11) u28 28),Z2017,Z3514,(R (R Z586 u11 11) u28 28)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2341,Z3747,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u21 Z1449 21),(R u124 (R u116 Z2675 116) 124),Z3903,(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1819,(R (R Z3181 u58 58) u64 64),Z4129⟩,⟨Z785,Z2054,Z3575,Z785⟩,⟨(R u21 Z1142 21),(R u63 Z2388 63),Z3782,(R u21 Z1142 21)⟩,⟨Z1544,Z2767,Z3936,Z1544⟩⟩,⟨⟨(R Z323 u5 5),(R u37 Z1906 37),Z3321,(R Z323 u5 5)⟩,⟨Z896,Z2117,Z3644,Z896⟩,⟨Z1218,Z2435,Z3826,Z1218⟩,⟨(R (R Z1628 u28 28) u64 64),Z2812,Z3969,(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨Z473,(R u37 Z1961 37),Z3433,Z473⟩,⟨(R u27 Z953 27),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3680,(R u27 Z953 27)⟩,⟨(R u92 Z1317 92),Z2548,Z3874,(R u92 Z1317 92)⟩,⟨Z1729,(R (R Z2881 u52 52) u64 64),Z4032,Z1729⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1785,(R u57 Z3111 57),Z4106⟩,⟨(R (R Z591 u28 28) u44 44),Z2025,Z3521,(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1078 21),(R Z2354 u14 14),Z3759,(R u21 Z1078 21)⟩,⟨Z1501,(R u124 (R u116 Z2684 116) 124),Z3914,Z1501⟩⟩,⟨⟨Z150,(R (R Z1842 u44 44) u52 52),(R (R Z3206 u122 122) u128 128),Z4141⟩,⟨Z796,Z2064,Z3598,Z796⟩,⟨Z1187,(R u63 Z2398 63),Z3787,Z1187⟩,⟨(R u27 Z1554 27),(R Z2776 u53 53),(R (R Z3946 u14 14) u78 78),(R u27 Z1554 27)⟩⟩,⟨⟨Z402,(R u37 Z1911 37),Z3327,Z402⟩,⟨Z901,(R (R Z2141 u44 44) u58 58),Z3652,Z901⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z2461 u44 44) u64 64),Z3830,(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u92 Z1638 92),(R u63 Z2823 63),Z3973,(R u92 Z1638 92)⟩⟩,⟨⟨(R Z484 u14 14),(R u37 Z1971 37),Z3439,(R Z484 u14 14)⟩,⟨Z981,(R (R Z2220 u108 108) u123 123),Z3710,Z981⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z2563 u52 52) u58 58),Z3878,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z1749,(R u116 Z2898 116),Z4040,Z1749⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
