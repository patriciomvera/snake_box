import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2753176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98965710602256) (lf 57349) (lf 57349)) (lf 10920940892388331929636) (lf 6376005711) (lf 7449927727)) (node (node (lf 24740957921293) (lf 15435874339) (lf 24740957921293) (lf 24740957921293)) (lf 8781505959783715618958) (lf 8120967253) (lf 17114833147)) (node (node (lf 1302663) (lf 16912449603) (lf 1302663) (lf 1302663)) (lf 4094124061) (lf 69825364418639) (lf 3457297)) (node (lf 2214830097) (lf 15369609413) (lf 56631493189671) (lf 3359063))) (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 6789194545579406164104) (lf 6510223439) (lf 1657385143260479568)) (node (node (lf 113809185431687) (lf 117659019165736) (lf 113809185431687) (lf 113809185431687)) (lf 97318457409680) (lf 68725987057755) (lf 141304224653501)) (node (node (lf 1319049) (lf 14362173526) (lf 1319049) (lf 1319049)) (lf 139100906021045) (lf 122609976598687) (lf 3408169)) (node (lf 303139) (lf 13893165191) (lf 7047274597) (lf 3457381))) (node (node (node (lf 7231862348606289805445) (lf 92369580261406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064430754) (lf 6107619411) (lf 2056403)) (node (node (lf 1269907) (lf 126455917625396) (lf 1269907) (lf 1269907)) (lf 1387141674136010772) (lf 123709890978005) (lf 141304358887647)) (node (node (lf 981886983952621714) (lf 138553766936676) (lf 981886983952621714) (lf 981886983952621714)) (lf 11732696719070832476190) (lf 141302345474257) (lf 3506485)) (node (lf 88255274378863047984037892) (lf 127556637982856) (lf 16712016101) (lf 3539313))) (node (node (node (lf 1188959098322862084) (lf 12080021539) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 15906218125) (lf 121510330785941) (lf 2039929)) (node (node (lf 117108525670547) (lf 16912924796) (lf 117108525670547) (lf 117108525670547)) (lf 12416639145) (lf 9298167940976811344076) (lf 3187075)) (node (lf 1302559) (lf 175925887369248) (lf 13134550210374361710628) (lf 3342661)) (node (lf 56627600613383) (lf 7315529805) (lf 7315693645) (lf 3441021)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657408552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331913224) (lf 7449731087) (lf 69826438291503)) (node (node (lf 95117487743109) (lf 1925283) (lf 95117487743109) (lf 95117487743109)) (lf 3288719401) (lf 6376104027) (lf 17114816699)) (node (node (lf 1761415) (lf 117661971955796) (lf 1761415) (lf 1761415)) (lf 4094074925) (lf 123710025195735) (lf 3293467)) (node (lf 10805829789) (lf 15369543813) (lf 13208337187768711561254) (lf 3391835))) (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123400) (lf 6510223377) (lf 1657384043480219696)) (node (node (lf 927837191354310790) (lf 11275165736) (lf 927837191354310790) (lf 927837191354310790)) (lf 12282405043) (lf 68725718605853) (lf 9445872513900345131196)) (node (node (lf 12416360585) (lf 139652339056726) (lf 12416360585) (lf 12416360585)) (lf 139100905971869) (lf 9371954918371161194654) (lf 3162411)) (node (lf 1351843) (lf 127008023109831) (lf 7047274537) (lf 3408231))) (node (node (node (lf 4764852231) (lf 13087522846) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 14295916691) (lf 1728691)) (node (node (lf 14161240211) (lf 138550545711156) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424759956) (lf 121510733455517) (lf 1153061709118423230)) (node (node (lf 85837127663781805736230924) (lf 136354877866086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551833759) (lf 1013431976714698912) (lf 3211583)) (node (lf 99517145063557) (lf 1695949) (lf 1117020816129425576) (lf 3375481))) (node (node (node (lf 1122439) (lf 548899) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 1098999269653364884) (lf 140754200461544)) (node (node (lf 14295474325) (lf 14362001475) (lf 14295474325) (lf 14295474325)) (lf 16711622837) (lf 1826911) (lf 3326211)) (node (lf 10551960982613844549646) (lf 680003) (lf 130307497681061) (lf 3244363)) (node (lf 127005338443943) (lf 7315628109) (lf 68726792429645) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 15771762704) (lf 1597573) (lf 1597573)) (lf 97318121824393) (lf 14966972615) (lf 1144045712696983758)) (node (node (lf 112711552966797) (lf 16912769148) (lf 112711552966797) (lf 112711552966797)) (lf 401453) (lf 16846135515) (lf 1711436586065690716)) (node (node (lf 12282224775) (lf 14227955796) (lf 12282224775) (lf 12282224775)) (lf 8389107757) (lf 140202833862871) (lf 3490077)) (node (lf 15100813471) (lf 125908377182341) (lf 127008828350631) (lf 3408225))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 1417379) (lf 123709085573265) (lf 811059)) (node (node (lf 7674566190327676371080) (lf 139649252048936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282388627) (lf 68725987057741) (lf 9445872510601273245884)) (node (node (lf 32437673631771) (lf 15772418144) (lf 32437673631771) (lf 32437673631771)) (lf 1135011022429847708) (lf 53332690051153) (lf 3309867)) (node (lf 1351717) (lf 14027382981) (lf 66527500738601) (lf 3309933))) (node (node (node (lf 13355786375) (lf 125354929586206) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 8043744303020015894674) (lf 16712114389)) (node (node (lf 29139004465157) (lf 14228570196) (lf 29139004465157) (lf 29139004465157)) (lf 12819308727) (lf 123709890928797) (lf 141304359002337)) (node (node (lf 121506840682637) (lf 16644923512) (lf 121506840682637) (lf 121506840682637)) (lf 1144019320927797406) (lf 1859683) (lf 3440961)) (node (lf 125905692565637) (lf 1794255) (lf 876643) (lf 3473785))) (node (node (node (lf 11342520453) (lf 14227767331) (lf 11342520453) (lf 11342520453)) (lf 12819243183) (lf 1761367) (lf 140754200363192)) (node (node (lf 99516339626117) (lf 15301640259) (lf 99516339626117) (lf 99516339626117)) (lf 94905178124558541550665754) (lf 53332690001999) (lf 3514795)) (node (lf 14966579355) (lf 1728707) (lf 130307497435301) (lf 3211601)) (node (lf 127005875364007) (lf 14832738501) (lf 139104127590573) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 86871887822876) (lf 1335443) (lf 1335443)) (lf 101716168319113) (lf 14966972559) (lf 7449976881)) (node (node (lf 43432789811215) (lf 12215189544) (lf 43432789811215) (lf 43432789811215)) (lf 401425) (lf 14698569883) (lf 1711436585126035516)) (node (node (lf 963870386419810438) (lf 139652204838996) (lf 963870386419810438) (lf 963870386419810438)) (lf 68723570810909) (lf 140202833862815) (lf 3227941)) (node (lf 123705863938193) (lf 56630687883271) (lf 1044962122311188646) (lf 3539297))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (lf 1532079) (lf 15101206673) (lf 2007267)) (node (node (lf 7674638256168252833928) (lf 116560312827956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136125476) (lf 51132995575837) (lf 1720444884832075838)) (node (node (lf 87421711769747) (lf 126459138850916) (lf 87421711769747) (lf 87421711769747)) (lf 4228243487) (lf 123710025212065) (lf 3375413)) (node (lf 55528894308389) (lf 15637979273) (lf 128108608659625) (lf 3408241))) (node (node (node (lf 1630343) (lf 138549069316126) (lf 1630343) (lf 1630343)) (lf 12684992677) (lf 5704818709) (lf 16980549813)) (node (node (lf 10537312403) (lf 15436529766) (lf 10537312403) (lf 10537312403)) (lf 855785096552530086) (lf 139103053717709) (lf 141304291885280)) (node (node (lf 8117288054694580748428) (lf 138555109113976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 175926021685296) (lf 1876069) (lf 3547567)) (node (lf 8412526037914533249156) (lf 1053962173398220994) (lf 1925347) (lf 3219847))) (node (node (node (lf 1187977) (lf 15033172003) (lf 1187977) (lf 1187977)) (lf 11745419407) (lf 122060220809414) (lf 8389615707)) (node (node (lf 7822230220957683957892) (lf 1925187) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824091) (lf 53332689936415) (lf 3211529)) (node (lf 2214846493) (lf 55531042021381) (lf 9003056068993060733092) (lf 3391829)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 1135037413930401964) (lf 86871082516496))))) (node (node (node (node (node (lf 286725) (lf 12214992912) (lf 286725) (lf 286725)) (lf 89464347790445215167578120) (lf 7449747535) (lf 8523735119)) (node (node (lf 42333143965709) (lf 15436374118) (lf 42333143965709) (lf 42333143965709)) (lf 1450033) (lf 189122443133012) (lf 16980599003)) (node (node (lf 1499295) (lf 16913031292) (lf 1499295) (lf 1499295)) (lf 8389107771) (lf 69825364418591) (lf 3522833)) (node (lf 53328528777233) (lf 13758931077) (lf 61029808136231) (lf 3424599))) (node (node (node (lf 4630585349) (lf 12215091228) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 5436465169) (lf 1657385143260479536)) (node (node (lf 113810124972175) (lf 123156577386536) (lf 113810124972175) (lf 113810124972175)) (lf 1466419) (lf 53332555816989) (lf 141304224522429)) (node (node (lf 1515681) (lf 15772336214) (lf 1515681) (lf 1515681)) (lf 139100906021021) (lf 140202699579551) (lf 3424553)) (node (lf 319523) (lf 15503909063) (lf 66527500755045) (lf 3506533))) (node (node (node (lf 1105927) (lf 98966650126366) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 5839151123) (lf 2056371)) (node (node (lf 1466515) (lf 12080472116) (lf 1466515) (lf 1466515)) (lf 103915996995749) (lf 139103322218715) (lf 141304358887615)) (node (node (lf 1286173) (lf 139653278580836) (lf 1286173) (lf 1286173)) (lf 140200551866551) (lf 141302345474209) (lf 3522869)) (node (lf 99517413531813) (lf 127557309087880) (lf 136904835899561) (lf 3359091))) (node (node (node (lf 9731907719) (lf 12080930868) (lf 9731907719) (lf 9731907719)) (lf 3288719399) (lf 121510330671253) (lf 25233924200)) (node (node (lf 117110136283283) (lf 17047142526) (lf 117110136283283) (lf 117110136283283)) (lf 136901614297257) (lf 9298167940976811344028) (lf 3227907)) (node (lf 52229017165851) (lf 1597507) (lf 13134568226422339960868) (lf 3227975)) (node (lf 10846892702916925472774) (lf 6241755205) (lf 7315693613) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 123154966773776) (lf 1106053) (lf 1106053)) (lf 101716168335525) (lf 14027448519) (lf 140203773452495)) (node (node (lf 95118293082253) (lf 16643981347) (lf 95118293082253) (lf 95118293082253)) (lf 3288719377) (lf 104576584825608357357961242) (lf 9372081034554964132026)) (node (node (lf 1761463) (lf 123159530176596) (lf 1761463) (lf 1761463)) (lf 4094074909) (lf 140202833862875) (lf 3326235)) (node (lf 88521357631633) (lf 125908377247941) (lf 13208364209916567142438) (lf 3178845))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034107016) (lf 12396644407632502292496) (lf 1007715)) (node (node (lf 1187857) (lf 15771959336) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 53332555767885) (lf 9445872513900345000124)) (node (node (lf 12416458889) (lf 125359358771296) (lf 12416458889) (lf 12416458889)) (lf 139100905906333) (lf 9371954918370892693662) (lf 3195179)) (node (lf 1368227) (lf 127007486173319) (lf 66527500754985) (lf 3424615))) (node (node (node (lf 4765048839) (lf 116558836432926) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 14698602707) (lf 1126034062429536434)) (node (node (lf 1220629) (lf 139650057355316) (lf 1220629) (lf 1220629)) (lf 9002839869819446395028) (lf 139103053766813) (lf 1153061708313116862)) (node (node (lf 88521223397525) (lf 138553901154406) (lf 88521223397525) (lf 88521223397525)) (lf 860289795624386718) (lf 1153045214564941984) (lf 3350935)) (node (lf 125906229469349) (lf 1679555) (lf 1925227) (lf 3408249))) (node (node (node (lf 11342520455) (lf 1597475) (lf 11342520455) (lf 11342520455)) (lf 7449600047) (lf 1098995421161226388) (lf 1153058410180968632)) (node (node (lf 12147925125) (lf 14362894422) (lf 12147925125) (lf 12147925125)) (lf 16711622825) (lf 53332690034775) (lf 3350935)) (node (lf 10805829787) (lf 811075) (lf 130307766132933) (lf 3293515)) (node (lf 100616656707719) (lf 14027432133) (lf 68726792429613) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 128104984289447) (lf 16040714439) (lf 1144045712696983726)) (node (node (lf 918828892453707908) (lf 17046683683) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288670225) (lf 14832853147) (lf 1711436586065690684)) (node (node (lf 14429708423) (lf 15772319828) (lf 14429708423) (lf 14429708423)) (lf 8389107741) (lf 123710025162911) (lf 3522845)) (node (lf 123705863954577) (lf 8412670172895966150788) (lf 131407143297191) (lf 3473761))) (node (node (node (lf 13221568645) (lf 10469859356) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 15101206733) (lf 679987)) (node (node (lf 7674638247921714299016) (lf 12215287860) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 53332555702301) (lf 2089087)) (node (node (lf 50029859676187) (lf 136354475212896) (lf 50029859676187) (lf 50029859676187)) (lf 1564735) (lf 6510321745) (lf 3326251)) (node (lf 29140078370853) (lf 15637995717) (lf 8121032745) (lf 3342701))) (node (node (node (lf 1171591) (lf 126454441230366) (lf 1171591) (lf 1171591)) (lf 12685025453) (lf 1744981) (lf 16712114357)) (node (node (lf 46732801187861) (lf 14362787926) (lf 46732801187861) (lf 46732801187861)) (lf 12416639143) (lf 139103322218701) (lf 141304358969569)) (node (node (lf 121508719763613) (lf 16912449643) (lf 121508719763613) (lf 121508719763613)) (lf 4228358193) (lf 6913040483) (lf 3473729)) (node (lf 125906229436549) (lf 1925327) (lf 1007723) (lf 3506553))) (node (node (node (lf 1122437) (lf 14228414548) (lf 1122437) (lf 1122437)) (lf 11879702671) (lf 6376054855) (lf 1153058410180968632)) (node (node (lf 117108525670533) (lf 15302418532) (lf 117108525670533) (lf 117108525670533)) (lf 12819341499) (lf 69825498701911) (lf 3547567)) (node (lf 14966579343) (lf 1859779) (lf 9003074085041039229124) (lf 3293521)) (node (lf 127005338427527) (lf 15906480325) (lf 130307497500845) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 10469269532) (lf 1597587) (lf 1597587)) (lf 128105521160357) (lf 16040714383) (lf 7449944145)) (node (node (lf 9961593105863934074886) (lf 11274838056) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318524493969) (lf 9224371956933029675162) (lf 141304224768221)) (node (node (lf 1319061) (lf 123159664394326) (lf 1319061) (lf 1319061)) (lf 68723570745373) (lf 140202699612375) (lf 3211559)) (node (lf 15100813457) (lf 12027664488512300269574) (lf 1071984270166769830) (lf 3375461))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (lf 1925295) (lf 1008921229322190992) (lf 2007251)) (node (node (lf 1812111379) (lf 117659824472116) (lf 1812111379) (lf 1812111379)) (lf 1387141674136125460) (lf 68725718556701) (lf 1720444884831944766)) (node (node (lf 120407194837147) (lf 15301697636) (lf 120407194837147) (lf 120407194837147)) (lf 8523341871) (lf 141302345490641) (lf 3391797)) (node (lf 55528088969221) (lf 127557309087940) (lf 16712016103) (lf 3441009))) (node (node (node (lf 13356032135) (lf 139648580960286) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 51132995510293) (lf 16443547861)) (node (node (lf 12147925139) (lf 1491051) (lf 12147925139) (lf 12147925139)) (lf 101717107974313) (lf 121510330736797) (lf 141304291852512)) (node (node (lf 8117414157133615939732) (lf 139654620758136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 175926021685280) (lf 59930162274341) (lf 3178821)) (node (lf 8412526040113556504708) (lf 1679437) (lf 2056427) (lf 3375485))) (node (node (node (lf 11342585993) (lf 15033720928) (lf 11342585993) (lf 11342585993)) (lf 16040452263) (lf 6510272597) (lf 8389615675)) (node (node (lf 1302675) (lf 1925315) (lf 1302675) (lf 1302675)) (lf 16845856923) (lf 69825498701855) (lf 3178765)) (node (lf 2214846481) (lf 11953868503918561476612) (lf 9003074083391570215076) (lf 3424597)) (node (lf 8486322024707295297670) (lf 8707854109071898083468) (lf 1957999) (lf 9663963152))))) (node (node (node (node (node (lf 155655) (lf 13087408144) (lf 155655) (lf 155655)) (lf 10920940888539839889416) (lf 6375989319) (lf 8523735087)) (node (node (lf 9887797121271134789636) (lf 876579) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288719401) (lf 189124053745748) (lf 16980598971)) (node (node (lf 1761439) (lf 17046683715) (lf 1761439) (lf 1761439)) (lf 68723570860085) (lf 69825364353055) (lf 3178773)) (node (lf 6509830173) (lf 15369674949) (lf 13208364209916567371846) (lf 3178841))) (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (lf 8560081976655523119240) (lf 6510223437) (lf 1657385143260282928)) (node (node (lf 113811198713999) (lf 125355600674856) (lf 113811198713999) (lf 113811198713999)) (lf 3959857203) (lf 68725718605909) (lf 139104127525053)) (node (node (lf 1515657) (lf 136353804124246) (lf 1515657) (lf 1515657)) (lf 103915996946589) (lf 140202699514015) (lf 3457321)) (node (lf 417827) (lf 14430036103) (lf 57731273498665) (lf 3539301))) (node (node (node (lf 2617319431) (lf 12215107614) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 14430150867) (lf 1859795)) (node (node (lf 1728659) (lf 15772057652) (lf 1728659) (lf 1728659)) (lf 6936804533563976614036) (lf 123709890977949) (lf 1153061709118554334)) (node (node (lf 51129237069845) (lf 15435915366) (lf 51129237069845) (lf 51129237069845)) (lf 105015642808479) (lf 141302345375905) (lf 3522875)) (node (lf 95119098552453) (lf 127557309071496) (lf 15638241449) (lf 3391859))) (node (node (node (lf 9731907719) (lf 1490979) (lf 9731907719) (lf 9731907719)) (lf 4228259887) (lf 1098999269653364932) (lf 141303956283577)) (node (node (lf 10537312389) (lf 14227767363) (lf 10537312389) (lf 10537312389)) (lf 16711622839) (lf 9298167940976811278492) (lf 3252619)) (node (lf 52231030448159) (lf 565315) (lf 130307766132963) (lf 3162443)) (node (lf 10847144907794593103878) (lf 7315497029) (lf 8389501005) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 125353990062096) (lf 1204357) (lf 1204357)) (lf 128104447402149) (lf 14966989007) (lf 140203773452463)) (node (node (lf 112710479126669) (lf 16644333688) (lf 112710479126669) (lf 112710479126669)) (lf 401455) (lf 14967087323) (lf 2072701)) (node (node (lf 12282224787) (lf 125358553464916) (lf 12282224787) (lf 12282224787)) (lf 8389107765) (lf 123710025195679) (lf 3391773)) (node (lf 123705863954589) (lf 117111747289221) (lf 131407277777095) (lf 3211615))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609442) (lf 15101206735) (lf 1007699)) (node (node (lf 82208726765350394861289480) (lf 136350717116456) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12148170899) (lf 68725987057749) (lf 9445872513899808129212)) (node (node (lf 101165808386184) (lf 126458870415456) (lf 101165808386184) (lf 101165808386184)) (lf 851282596235411612) (lf 9371950412022486253726) (lf 3244331)) (node (lf 1466531) (lf 127008023044231) (lf 8121032805) (lf 3457383))) (node (node (node (lf 1122439) (lf 117658348077086) (lf 1122439) (lf 1122439)) (lf 7315365933) (lf 14430134419) (lf 16980582645)) (node (node (lf 29139004465171) (lf 1491011) (lf 29139004465171) (lf 29139004465171)) (lf 9002857884217955877012) (lf 123709890928845) (lf 1148555359906676926)) (node (node (lf 103914654638235) (lf 139653412798566) (lf 103914654638235) (lf 103914654638235)) (lf 1144019321196298398) (lf 1153045214564843680) (lf 3375425)) (node (lf 125905424130181) (lf 1794253) (lf 893035) (lf 3424633))) (node (node (node (lf 9731907717) (lf 1335363) (lf 9731907717) (lf 9731907717)) (lf 7449468943) (lf 9003002017000365523092) (lf 140754200461496)) (node (node (lf 14295408773) (lf 15033172035) (lf 14295408773) (lf 14295408773)) (lf 1116994424628740264) (lf 69825498701915) (lf 3416479)) (node (lf 12819112095) (lf 1614019) (lf 130307766132901) (lf 3342667)) (node (lf 127005875314855) (lf 14832771277) (lf 110016824868412175078228012) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 138548129792016) (lf 1335431) (lf 1335431)) (lf 101716705222821) (lf 13893165199) (lf 1076488969238724782)) (node (node (lf 17043571204103) (lf 17046986878) (lf 17043571204103) (lf 17043571204103)) (lf 401449) (lf 16846151899) (lf 1711436586065559612)) (node (node (lf 14429905055) (lf 136353669906516) (lf 14429905055) (lf 14429905055)) (lf 33538661785629) (lf 140202833862863) (lf 3359007)) (node (lf 10805813393) (lf 1630279) (lf 1071984270166999238) (lf 3490145))) (node (node (node (lf 10000375941) (lf 15771861020) (lf 10000375941) (lf 10000375941)) (lf 1925293) (lf 14027432081) (lf 1666398938913718322)) (node (node (lf 7674638256168252850316) (lf 12080144436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 68725987057693) (lf 69826438225983)) (node (node (lf 10404224882845128286226) (lf 138553498501216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228341791) (lf 12986944728738600452128) (lf 3440941)) (node (lf 55528357437477) (lf 14027382921) (lf 136904835916005) (lf 3285391))) (node (node (node (lf 13355835527) (lf 15771877406) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 6241820741) (lf 16980549861)) (node (node (lf 46732801122309) (lf 15033876576) (lf 46732801122309) (lf 46732801122309)) (lf 12819292339) (lf 123709890863261) (lf 141304224751841)) (node (node (lf 121506572181645) (lf 16913358972) (lf 121506572181645) (lf 121506572181645)) (lf 4228358177) (lf 15504023779) (lf 3506497)) (node (lf 6641602578041397330052) (lf 1794243) (lf 1941739) (lf 3539321))) (node (node (node (lf 11342520453) (lf 14362001443) (lf 11342520453) (lf 11342520453)) (lf 16040468655) (lf 1540282755446358086) (lf 2056315)) (node (node (lf 117110136348821) (lf 15435874371) (lf 117110136348821) (lf 117110136348821)) (lf 12685107355) (lf 53332690001951) (lf 3383707)) (node (lf 1318945) (lf 1613893) (lf 9003074085041039229092) (lf 3342673)) (node (lf 127005875298439) (lf 15906611405) (lf 139104127393965) (lf 3539327)))) (node (node (node (node (lf 873787397950718084) (lf 10940022812) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521225897) (lf 8781650092566125265038) (lf 7449747505)) (node (node (lf 9961593105864873598982) (lf 13087604776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 97318390276241) (lf 1810525) (lf 141304224768189)) (node (node (lf 1220745) (lf 125358687682646) (lf 1220745) (lf 1220745)) (lf 95509714816837451367415836) (lf 122610245099679) (lf 3227943)) (node (lf 1008894837821505680) (lf 14430101703) (lf 1071983720075411622) (lf 3391845))) (node (node (node (lf 13221666949) (lf 10603487262) (lf 13221666949) (lf 13221666949)) (lf 1532067) (lf 5839167571) (lf 2007219)) (node (node (lf 1220755) (lf 123157382692916) (lf 1220755) (lf 1220755)) (lf 1387137825643986964) (lf 68725718491165) (lf 1720444884026638398)) (node (node (lf 120407060603027) (lf 15772450916) (lf 120407060603027) (lf 120407060603027)) (lf 8523341855) (lf 123710025113761) (lf 3424565)) (node (lf 55528894341157) (lf 114362498449544) (lf 136904835915945) (lf 3457393))) (node (node (node (lf 1122313) (lf 11274616867) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 12544200348022960848916) (lf 16443547829)) (node (node (lf 14295408787) (lf 1925302) (lf 14295408787) (lf 14295408787)) (lf 12416639157) (lf 139103053717661) (lf 141304157634784)) (node (node (lf 8117414157133615939724) (lf 139654889193596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1441185969645944864) (lf 13134568226422340206660) (lf 3195205)) (node (lf 1368103) (lf 5436448837) (lf 1941613) (lf 3391869))) (node (node (node (lf 1384585) (lf 15301640227) (lf 1384585) (lf 1384585)) (lf 16040583343) (lf 8120885333) (lf 8523833435)) (node (node (lf 1499283) (lf 16643981379) (lf 1499283) (lf 1499283)) (lf 1548349) (lf 69825364451415) (lf 3244303)) (node (lf 53328528793617) (lf 11953940561512599404548) (lf 9003074085041038983332) (lf 3490133)) (node (lf 1384489) (lf 1695823) (lf 8523735143) (lf 10939924496))))) (node (node (node (node (node (lf 286727) (lf 116557896908816) (lf 286727) (lf 286727)) (lf 10920940892388331929608) (lf 7449862223) (lf 69826438291535)) (node (node (lf 86321394720901) (lf 1925155) (lf 86321394720901) (lf 86321394720901)) (lf 26941189333009) (lf 1794139) (lf 17114816731)) (node (node (lf 1499271) (lf 17047249022) (lf 1499271) (lf 1499271)) (lf 68723570860061) (lf 105784551419033653416149022) (lf 3162395)) (node (lf 6509830161) (lf 14295801989) (lf 13208364209916567371814) (lf 3359067))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 8560118005452542083208) (lf 53331750395921) (lf 1657385142991847472)) (node (node (lf 783713206245908614) (lf 126455112319016) (lf 783713206245908614) (lf 783713206245908614)) (lf 3557187603) (lf 51133398294557) (lf 9445872513900345131228)) (node (node (lf 12416458901) (lf 138552827412566) (lf 12416458901) (lf 12416458901)) (lf 139100905971885) (lf 8265145767599913156766) (lf 3522857)) (node (lf 811043) (lf 15503777927) (lf 8121032807) (lf 3359079))) (node (node (node (lf 4764803079) (lf 10603749406) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 14698586323) (lf 1859763)) (node (node (lf 12013756563) (lf 136351522422836) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759972) (lf 139103053766869) (lf 1153061709118554302)) (node (node (lf 85837127663781805736280084) (lf 15772467302) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551833775) (lf 1153045214564942032) (lf 3277117)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 16712016041) (lf 3252619))) (node (node (node (lf 11342520455) (lf 1491107) (lf 11342520455) (lf 11342520455)) (lf 7449485359) (lf 990909030104334484) (lf 141303956185273)) (node (node (lf 12147990677) (lf 14228676692) (lf 12147990677) (lf 12147990677)) (lf 12416622761) (lf 9298167940976408625308) (lf 3293443)) (node (lf 10551960982613844549658) (lf 581699) (lf 130307497681093) (lf 3195211)) (node (lf 100617059377319) (lf 5167947789) (lf 8389500973) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 126453501706256) (lf 1335429) (lf 1335429)) (lf 101716705222823) (lf 16040730831) (lf 131407143362735)) (node (node (lf 112710479093893) (lf 16912449571) (lf 112710479093893) (lf 112710479093893)) (lf 26941055115281) (lf 14832853203) (lf 68727732019261)) (node (node (lf 14429905043) (lf 126458065109076) (lf 14429905043) (lf 14429905043)) (lf 4094009373) (lf 123710025162959) (lf 3440925)) (node (lf 10805829777) (lf 125907840311429) (lf 128108608413863) (lf 3318163))) (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 14027448465) (lf 1007667)) (node (node (lf 6493974569610265067656) (lf 138549740404776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550856883) (lf 53332555767837) (lf 9335178535360133824700)) (node (node (lf 17044376608787) (lf 15033262176) (lf 17044376608787) (lf 17044376608787)) (lf 1135011022429913260) (lf 1843297) (lf 3260715)) (node (lf 1859747) (lf 8486466157489704943750) (lf 7047258153) (lf 3539303))) (node (node (node (lf 11208302727) (lf 123155906297886) (lf 11208302727) (lf 11208302727)) (lf 90673421238059478307602444) (lf 14698569875) (lf 16712114405)) (node (node (lf 46732801122323) (lf 1597622) (lf 46732801122323) (lf 46732801122323)) (lf 9002857885867424645268) (lf 139103322218709) (lf 141304359002361)) (node (node (lf 103914654638229) (lf 16643981419) (lf 103914654638229) (lf 103914654638229)) (lf 1144019321196232862) (lf 1153045214430625952) (lf 3408193)) (node (lf 125906229502117) (lf 1695939) (lf 909419) (lf 3449251))) (node (node (node (lf 9731907717) (lf 1597603) (lf 9731907717) (lf 9731907717)) (lf 11879702695) (lf 1098999269653250196) (lf 136905574121656)) (node (node (lf 14295670933) (lf 15033983072) (lf 14295670933) (lf 14295670933)) (lf 4228358203) (lf 53332690034719) (lf 3449251)) (node (lf 14966595743) (lf 1630403) (lf 128108474179749) (lf 3178833)) (node (lf 127004935774343) (lf 15906513101) (lf 139104127590605) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 139647641436176) (lf 1597575) (lf 1597575)) (lf 128104984289445) (lf 16040845519) (lf 1144045712696787118)) (node (node (lf 25840603766799) (lf 98967321215016) (lf 25840603766799) (lf 25840603766799)) (lf 3288670225) (lf 14967070875) (lf 14020088513050138345532)) (node (node (lf 14429905031) (lf 138552693194836) (lf 14429905031) (lf 14429905031)) (lf 68723570810925) (lf 123710025097375) (lf 3522847)) (node (lf 15100813469) (lf 56630687948871) (lf 1071984270166999206) (lf 3514795))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (lf 1433763) (lf 123709085556881) (lf 2056437)) (node (node (lf 7674638256168252850312) (lf 13087703092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33538661720085) (lf 68725718556749) (lf 1720444884832075870)) (node (node (lf 10404369013426366930962) (lf 139653010145376) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8523341883) (lf 141302345490653) (lf 3457325)) (node (lf 29139809902597) (lf 15638077637) (lf 15638257893) (lf 3375473))) (node (node (node (lf 1368199) (lf 136350046027806) (lf 1368199) (lf 1368199)) (lf 15906250925) (lf 6241820693) (lf 16980549845)) (node (node (lf 10182981046450943836164) (lf 15302312036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12819292327) (lf 139103322218653) (lf 141304291885304)) (node (node (lf 6936696433977169445004) (lf 17047576702) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1441185969645944864) (lf 8634112179769926238370) (lf 3522881)) (node (lf 8412490009117514285188) (lf 1925339) (lf 1958123) (lf 3187075))) (node (node (node (lf 11342585993) (lf 14362632278) (lf 11342585993) (lf 11342585993)) (lf 12819226791) (lf 14967038151) (lf 8523849851)) (node (node (lf 117110136283269) (lf 15436636262) (lf 117110136283269) (lf 117110136283269)) (lf 16845873339) (lf 69825498701903) (lf 3178761)) (node (lf 18144022470673) (lf 55531042086981) (lf 8707908163813707907236) (lf 3375445)) (node (lf 6715398561535624495238) (lf 14832738445) (lf 1067481769849749676) (lf 85771570872336)))) (node (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (lf 128104984289417) (lf 1712209) (lf 7315529777)) (node (node (lf 87420906365063) (lf 116559507521576) (lf 87420906365063) (lf 87420906365063)) (lf 97318457409704) (lf 53332555817045) (lf 141304224653533)) (node (node (lf 1515669) (lf 126458199326806) (lf 1515669) (lf 1515669)) (lf 103916399665309) (lf 140202699579599) (lf 3375401)) (node (lf 1335331) (lf 15503843527) (lf 1908841) (lf 3424613))) (node (node (node (lf 13221798021) (lf 10940039198) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 6107603027) (lf 2056419)) (node (node (lf 10403094675) (lf 125356405981236) (lf 10403094675) (lf 10403094675)) (lf 11363464594523139899412) (lf 105180088500219139439820828) (lf 141304358985951)) (node (node (lf 837756402579759250) (lf 136354743648356) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216705567) (lf 141302345490593) (lf 3473717)) (node (lf 55528894275589) (lf 1044949476048404616) (lf 15638257833) (lf 3482023))) (node (node (node (lf 22541129293831) (lf 11275624488) (lf 22541129293831) (lf 22541129293831)) (lf 15906349229) (lf 121510330785989) (lf 16443416757)) (node (node (lf 99516339626131) (lf 16644489336) (lf 99516339626131) (lf 99516339626131)) (lf 136901614297269) (lf 139103053652125) (lf 3162371)) (node (lf 8117414157133615890572) (lf 175926021586976) (lf 13134568226422340206628) (lf 3227973)) (node (lf 56628003282983) (lf 6241787981) (lf 8389501029) (lf 3416479))) (node (node (node (lf 1155085) (lf 15302156388) (lf 1155085) (lf 1155085)) (lf 16040452239) (lf 8120967255) (lf 8523833403)) (node (node (lf 1761427) (lf 16644595832) (lf 1761427) (lf 1761427)) (lf 4094124085) (lf 69825364451359) (lf 3293455)) (node (lf 6509830175) (lf 14295867589) (lf 1892455) (lf 3539285)) (node (lf 26940786663461) (lf 5436465223) (lf 7449927759) (lf 92368640737296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x257e469847f11a9 0x242a4b0c5a711b1 0x246a4b1c90908fe 0x258c4b2c48108fa) (w 0x1abc26e883692c7 0xb3a4b3c2fd0616 0x1aea162c2c50c7a 0x18b435d42cf8cee)) (q (w 0x25a62df83be8c5b 0x25ae03480730039 0x1ee43cec7df0f39 0x1ac431b86ac92db) (w 0x1ac628f84788d5b 0x1f724b7c7eb0f01 0x18e42be49718fbe 0x191c2cb45778aee))) (q (q (w 0x25ce2fe86b88afb 0x4fa4bac6410d89 0x5020a5c14b017e 0x25de0ac815f05ea) (w 0x119e237863b08cd 0x1a9c237c64108d1 0x1a0435349798cae 0x1fa24bec65712f7)) (q (w 0x26063ed897f8fd6 0x19dc28186950d76 0x3ec080801c9307 0x261e1c3846a930b) (w 0x190431b898981ee 0x26364b887b89317 0x25ea4c7c6210d22 0x25624bdc64d0d9e)))) (q (q (q (w 0x16124c8c6530cb2 0x1f7c38649938aa6 0x1fa43f587c88e1b 0x265e0778468932b) (w 0xbac2e3864d0ce5 0x225c46486738daa 0x1d3a4ccc8c7117a 0x1f643b3499b8fbe)) (q (w 0x267e34086aa933b 0x1bd637a87c30c69 0x19c23e1c6510cd1 0xba445649a18d9e) (w 0x1b3c33449a385ce 0x269e3e7873c934b 0x19c24d4c5a70c4d 0x226446f89ab8b8e))) (q (q (w 0x1de63ef8778935b 0x16624d7c5c50ae5 0x1e5c3ca49b18746 0x1cea4d9c7550f2b) (w 0x1e5429a49b59336 0x1e4429a47f38fe6 0x1bb439d82bc936f 0x26ee326866c9373)) (q (w 0x1c3c3bdc7cf0ef5 0x1192387c14908ba 0xbac46349bd86fe 0x1aa24d1c9a3112e) (w 0x197c4cb49bf8d02 0x27063f5874c932f 0x24aa4e1c6d1133d 0x1fac3ed49c58b46))))) (q (q (q (q (w 0x1d444d382c0938f 0x70c12049c986ae 0x208407788289397 0x273e1bf8466939b) (w 0x18bc15286b70681 0x274607788968683 0x1fac3db49d3913e 0x23224ebc7a713ab)) (q (w 0x14d24ecc6530c9a 0x3bc46849db89d2 0x171c33749dd9166 0x231c077891493bf) (w 0x1c46378871093c3 0x278e32686571229 0x279648b80ef1191 0x24624f3c6571171))) (q (q (w 0x279a4f4c8cb01de 0x1e3c3b549e78cb2 0x27ae11683c70e62 0x27b632c864d118d) (w 0x38c4f7c2ad0591 0x8b4375873293e3 0x27ce22284688e67 0x1aaa4fac6310ac1)) (q (w 0x22e24fbc3290cb2 0x27364e680e701d2 0x27e626e865708d1 0x22ca4fdc1891081) (w 0x22624fec89705c2 0x27f64fe82e705ba 0x27fe1e083eb0785 0x72500c7df0e75)))) (q (q (q (w 0x237a47fc88d11fe 0x2262501c2e105d6 0x18ec3554a0585ca 0x282619482c8940f) (w 0x1fa21a1c3430481 0x28361af8a0b9382 0x1df2507c9b506c1 0x14fc35547978f2e)) (q (w 0x6a40d582269423 0x28562ee86ac9427 0x1d4450bc7cf0f99 0xd7c50dc6631433) (w 0x287e3f587a6943b 0x126a510c67d0d75 0x1cc41164a238d06 0x64428c854c8e63))) (q (q (w 0x228c1758932944b 0x27564ea87e8944f 0x1ae2514c4930a95 0x7bc1144a2b93aa) (w 0x4f424d4a2d8b7e 0x282c4b9413d889e 0x20fc424801c889f 0x41408480ff1093)) (q (w 0x23ac4c2884c945f 0x5224c2ca2f10ee 0x19645044a31896a 0x3f400e4a098552) (w 0x241c4718a33820e 0x28de3e787e0946b 0x6e414a8a0f0581 0x28ee2ef86989473)))))) (q (q (q (q (q (w 0x273a51ec4b50d29 0xfb42334a3f89b6 0xf644b5837f078a 0x1b62520c4470892) (w 0x123426384910d9a 0x11ac234837f07b2 0x72520c36f1482 0xdbc52080ed01ba)) (q (w 0x290e14a83609483 0x19bc522c2e511a5 0xd82523c3a30b1e 0x4b41418a4982ea) (w 0x6e4450807d0456 0xaec15c80cb0362 0x11642d785609497 0x7b445081b90582))) (q (q (w 0x1e7c525863111a6 0x1bb4377874f0e7a 0xc3451d87dd0fc2 0x242448e84ad148a) (w 0x194432789271176 0xe8c523864d0ca6 0x1ee431446ef8b1e 0x28ee4c086928e7b)) (q (w 0x291e17282e91165 0x192a525c2e511a1 0x266c3ee469b8d36 0x19c2526c35b1337) (w 0x1f7c3904a4f9496 0x16bc15c82010e76 0xd82528c1b9052a 0x11ec4684a538532)))) (q (q (q (w 0x295e072812c94ab 0x296607e8a3312d6 0x1cec20f86ed136d 0x32c01e82c1078a) (w 0x212c4b584f5025a 0x61408180fd1466 0xc3452c8829096a 0x1c8c3e7875092d7)) (q (w 0xa541008361136f 0xc344b581750b5e 0x29540f6889f0372 0x193c33288b9121a) (w 0x7740d5836f0ca6 0x163c377847b149e 0x28ce525866e92d7 0x1bbc23d891712d6))) (q (q (w 0x1934519496b8b1e 0x1bbc23d858f12d6 0x6ac1cf8a408ddf 0x9dc2c9858f00b6) (w 0xb9417581f70476 0x19bc02d81ab0a5e 0x163c37786510cd2 0x25ae1c285788ddf)) (q (w 0x1e0a519c6330575 0xcf41af47838f9e 0x1a043624a4182fe 0x1cb43e386e29497) (w 0x9742fc4a4f8012 0x90252cc5730af2 0x1f3c3914a5b864e 0x296e1908a5a8e47))))) (q (q (q (q (w 0x1da24e5c9cb0595 0x18ac2af4a5d8f8e 0x298615482ca94bf 0x902531c5ef0ae5) (w 0x1582191c3230656 0x1bac3744a658372 0x37e06f89ee8dd3 0x16bc375c1b90401)) (q (w 0x299e33b869093df 0xd6a534c5df11ad 0x29b615d8a6b936a 0x29be36386370cd1) (w 0x1a4a538c6890481 0x29ce18683611336 0xc3453ac5e70d25 0x29e6141836094ef))) (q (q (w 0x29ce14a85df14e5 0x1b8e37286e30011 0x752372c64f0ae5 0xf943484a7b807e) (w 0x29fe15482c694fb 0x902393c6f30e4d 0x1bcc3a14a8183d2 0x293e527822c9507)) (q (w 0x8b2530c2df14c1 0x18ac2ae472d8e5a 0x1da63b483c6950b 0xc7e192831f0481) (w 0x272a543c99b0d31 0x272e2ed864305ee 0x1e4c3dec7bf0f79 0x2a2e32182cc9513)))) (q (q (q (w 0x27ba546c29d0481 0x1e743904a8f852a 0x18a437987c09523 0xec16446f38eae) (w 0x2a5612c82c89527 0x57a063c0c70565 0xb7c53f42b3810e 0x2a662f88574952f)) (q (w 0x2254dc62f0d75 0x250236fc6e10dbe 0x1b8632789d90372 0x1c9254ec74f06c1) (w 0x176c5384a9f8f7e 0x2a8634086c694e3 0x1e02551c4af1045 0xe442bc47819382))) (q (q (w 0x1bc637887e49383 0x56a552c30d0d25 0x18bc34a41398272 0x1f74554c2bb154f) (w 0x1c1a376c6ed0e76 0x13cc45847078fae 0xac4325473b9142 0x18bc15d42b18892)) (q (w 0x1f943a08aa88fbb 0x2ab603680b09557 0x1c7a557c6510cdd 0x13742344ab18fd6) (w 0x2ad614988149567 0x19c255bc2eb115d 0x29ac15c4ab985d6 0x2aee19e86ba94d7))))))) (q (q (q (q (q (q (w 0x2aba55ec5df0d21 0xbe43254abf85d6 0x26743c642fb85f6 0x21c556478d878e) (w 0x2b0617a832e933b 0xbac561c07d0259 0x2b1e1498360958b 0x1c9434987bf0fc5)) (q (w 0xc345288a8f0c5e 0x194c33747258bbe 0xcc2565c2e91593 0x27543114acd84b2) (w 0xb944714acf8d6e 0x7da569c67115a3 0x9dc33882e505d6 0x16c0d58ad314de))) (q (q (w 0x19aa2c9c58f0b26 0x752335c65305be 0x1b942bc80310be6 0x193c2198381078a) (w 0x29be33782eb056a 0x17e452c8a7b0ae9 0x1c944a18a6f14f7 0xbac0fb88b1045e)) (q (w 0x6ac0ee866f05ca 0x1b544ae895700b6 0x7b44714a6f856a 0x193c4a187251162) (w 0x16442c781dd14de 0x1bbc49b86d512ba 0xdd42334a6f8b26 0x29bc56588ca95a7)))) (q (q (q (w 0x163c5654a6f8b1e 0x2b5e327866e95ab 0x2b5445e87251256 0x24d42c781dd05ca) (w 0x29bc36986ef0d9e 0x1cc1e24ad58b26 0x15e437281d507de 0x193c53d864f0702)) (q (w 0x77445e87251256 0x7f449a89310356 0x2b540fb822f1596 0x16442c7805b0356) (w 0x1b4c37781fd0d9e 0x11aa2c7c59314de 0x1fac3cd4591888a 0x228c0f688d48e4b))) (q (q (w 0x164c53786d30b1e 0x140c55d458f8dde 0x29be318855e8b27 0x1d0c3cf8a7b857a) (w 0x1f9c3f087590f9e 0x28ae51586228e87 0x27aa55dc5fd0d6d 0x1fa256ac1310266)) (q (w 0x275431347258e4a 0x27563e787ee8fd3 0x166256cc6510cd9 0x2b762da8adb8aaa) (w 0x1e7a56fc60d0481 0x143c23c4ae1946e 0xaa45498a9695c7 0x112c28484789527))))) (q (q (q (q (w 0x2b9e28c86c895cb 0x161c34989c70f4d 0x1d724e3c5530bbe 0x75c163475d8fb2) (w 0xb12574c2330556 0x104c30b4aeb8362 0x2bbe12d815e95db 0x181e303860913d5)) (q (w 0x275e31189d70b09 0x19ba578c5550b2d 0x1f3c3dd4af38b76 0x161c3d5862315eb) (w 0x19dc2fe89c695ef 0x17f42ef8af6938f 0xc41654af98aa6 0x11d257dc0eb025a))) (q (q (w 0x25b43114afd8c66 0x2c06315858495ff 0x2c0e26984330a9d 0x1eaa3cfc7cf0f3d) (w 0x1efc3d649d593aa 0x1e9e55887a68f5b 0x6ac137810703f1 0x1cc52b4ab185b2)) (q (w 0x2c1e04b8ad4960b 0x4bc04a8097149d 0x5dc0b381690262 0x4c62ef8692812b) (w 0x249c4ae850310b1 0x1e863df87a09613 0x2b5a585c49d08cd 0xbcc5664b0d8b6a)))) (q (q (q (w 0xb12566c2cb0592 0x7c416c4b0f81ce 0x28de51b87cc9623 0x7da589c3950b11) (w 0x2c5613b82d700ae 0x243a58bc6a912a9 0x1442cc4b198bfa 0x2c76077846a9637)) (q (w 0x2c7e348898d0c51 0x2c8631c8647058d 0x2c8e31c86470595 0x2c9632f84451639) (w 0x22593c3ef0a9d 0x20456a46e98dd2 0x2ca60bb81470292 0x2da58fc677163d))) (q (q (w 0xcf44c14b2b813e 0xd0e1a383429307 0xcc2596c4bb0d29 0x12ec34c4b2f8472) (w 0x24fc48a85df1663 0x19740e982ca9667 0x197432f8b32966b 0x2cde13d82d89667)) (q (w 0x2ce634083470d8e 0xd7459dca0b0d79 0x154c2c34b3d8bfa 0x2d061d383c2967f) (w 0x1f3254aca950595 0x2c08c47cd95ea 0xa5459e4af5801a 0x140c19e8b3c9687)))))) (q (q (q (q (q (w 0x2d1e2fe8622968b 0x1b32575c2fd15d5 0x12ec4c14b498bf6 0x150c0964b4b8626) (w 0x1d5e3ac8756969b 0xd725a7c7f506ba 0xccc16c4b51867a 0x2d5601b815e96a7)) (q (w 0x1a525abc5530b11 0x28c20e4b598cee 0xaa459c8a5a96b7 0x11ac1c281d696bb) (w 0x15c16c4b5f8596 0x1eae3e787aa96c3 0x11aa3e7c4cf08d1 0x2a1c1ae4b638066))) (q (q (w 0x2d3c2c94b658bbe 0x1a625b3c33d0cee 0x1c5a378c77d0de2 0x28ec16747178eb2) (w 0x28ee2c686c48efb 0x164a5b4c6770d71 0xc4c4114b6b8cee 0xc4c4184b6d91c2)) (q (w 0xccc3644b6f9296 0xf1c52e875e96e3 0x1d5c1af437d86fa 0x2dac19e8a0c94bb) (w 0xaa41568118941b 0x2dce28182ce8233 0x2dd601b825b03ad 0x2dd258ac1ab1629)))) (q (q (q (w 0x176c3454b758352 0x18462eb86108d17 0x18521d7c36f075d 0x175c30946158bae) (w 0x155e1b985568c27 0xe4a228c37108a1 0x6ac0fb439386da 0x7ee0d581fa83ef)) (q (w 0x185a0fcc1ab03f1 0x17542fb46178bae 0x17e62ea85f88bef 0x7520ebc1a903ad) (w 0x6a40ec41d58352 0x76e0d481da83b3 0x1b8254bc653152d 0x194c53046e18c9a))) (q (q (w 0x31e17c80c694c3 0x17b217cc5d715d9 0x68c0f145ed8b9a 0x7960d181e483c7) (w 0xdea1cdc3670735 0x6840e0437b86ca 0x28b60358a2c8383 0x25aa51ac8951469)) (q (w 0x195454c496b8cb6 0x2a4e16f8a929533 0x27024cec1951339 0x197c58e49c18cb6) (w 0x272e31b89ca95db 0x2be2574c23d15d1 0x16844e34af98b42 0x259e32b8966938f))))) (q (q (q (q (w 0x181a58ec6531665 0x1b9c00446078b9e 0x1b9e394822c8013 0x8b2394c72b0459) (w 0x1cdc127422d8e5e 0x93e39a824e8e57 0xf1a178c74505e1 0x1d9c1e3472f8eca)) (q (w 0x1cde3b583c68e6b 0x122a1e3c76d078d 0x1e2424547458f0e 0x18d63e286348917) (w 0x1d1238ac7eb0e29 0x1f7c24547458fd6 0x18d63ef86348917 0x1caa380c7bf0e01))) (q (q (w 0x1d64389472b8f7e 0x1c0e3ac87028e27 0x1b9a178c75905e1 0x1f5c39746e78fae) (w 0x1ca63ec87288e5f 0x1c6239ac7d90e69 0x1f1c38e47198f8e 0x1d663e3875e8e3b)) (q (w 0x8b23afc7c70ec5 0x1e3c37f422d8f6a 0x1c263c787088dff 0x223b1c78f0ee5) (w 0x1e3c39b40098f1e 0x1c2e3a5870a8e6f 0x723a5c8fb0039 0xdc400e43cf879e)))) (q (q (q (w 0xdb61b6801c86e3 0x723b2c86b0039 0xdbc00e436386c6 0xdce1b9801c86df) (w 0x721e5c3cb0039 0x227400e43d587aa 0x1dae479801c8ecf 0x723b6c8e70039)) (q (w 0x241c00e47739206 0x1e26475801c8f0f 0x723c7c8cf0039 0x23bc00e47b591ee) (w 0x1f1645b801c8f7f 0x723e3c8050039 0x6c1ec401d904e 0x1f5e43783d88037))) (q (q (w 0xf62008c01107b1 0x22243eb4017802e 0x1d2e444874a87b3 0x31a2abc1af0aad) (w 0x67c3b240c7835a 0xd8e43683628ecb 0x2a4a1b9c1af06e5 0x217c3b347d78ca6)) (q (w 0x1dae43f876a8ecf 0x1dca3b6c8730ed9 0x22543c347739122 0x1e2643b87888f0f) (w 0x1ed23c7c8670f1d 0x21ec3df47b59106 0x1f1643187c48f7f 0x723e3c7fd0f8d)))))))) (q (q (q (q (q (q (q (w 0x2c744c8401d903a 0x1f7e0dc8a7a8fb3 0x191434c85dd0af5 0x196c233846b093a) (w 0x1ff650d83608fd7 0xae2402c1b90ac5 0x287240ec1b913ea 0xe1c1b84827867a)) (q (w 0x133c23484670892 0xc3441c486b8cae 0xa94527486f8616 0xaec0db889d854e) (w 0xc40eb48b78582 0x2072467c2cb152a 0x23fa40eca010f3a 0x254400880170036))) (q (q (w 0x1d3c3ce855e91cf 0x177c53983610c56 0xdb2475c5af0372 0x1d3a477c10701fa) (w 0x12ec1b088f38dda 0x23fa47bc0d30616 0xae247dc10701fa 0x1f84541879f14de)) (q (w 0x16bc2ef86930fce 0x7b42cc49038372 0x264612f86aa920f 0xfcc32089f58bee) (w 0x25e432b846908ce 0xcc41644a73899e 0x1a263218689152a 0x1ff250cca1906b5)))) (q (q (q (w 0x28643314a7b8616 0x1d9a549c33d1433 0xd2a58ec0dd01da 0x1a0452586c904fa) (w 0x2dde2fe88c09667 0x28725bcc33d11c5 0xdbc1e04b7b8532 0x2df607e810711de)) (q (w 0xaa45bfc1c90595 0x16b445f4b818cb2 0x2e162d689429707 0x25025c3c5ad11ad) (w 0x18dc3444b898b5a 0x2e2e2d6890c8d13 0x2e3618683131041 0xdb24fac9f50d4d))) (q (q (w 0x119c4cb8b8f8892 0x59c58381689723 0x1d9a04cc1690132 0x1f12583c10701fa) (w 0x18a25c9c10701fa 0x7b42cb4b958f9a 0x1cfc3d0855e972f 0x240c15c862b1733)) (q (w 0x2e6e2ef81b90b5e 0x11b2507ca0f0571 0xc344754b9d86ea 0x18bc5cd48eb852a) (w 0xec16349039206 0x2ba657482ab1737 0x6ec3adc75b06f5 0x10842af855d0e5e))))) (q (q (q (q (w 0x18ac33c84ad0962 0x1ef409886990c52 0x1d3c3a9879d12e2 0xa542ef85af06c2) (w 0x157c3158690973f 0x17da5d0c79d12e2 0x7845274ba384ba 0x1a043644a4f83be)) (q (w 0xec12e81d6974b 0x1aac32182c70592 0x7741004ba78d5a 0xaac57482c89753) (w 0x2eae2768a2095d3 0x2eb62108425078d 0x2ebe2e685cf0c45 0x2ec60d181a10401))) (q (q (w 0x2ece39b87b10bd9 0x24fa5daca9f0fa1 0x17da5dbc5b30b5e 0x146c4734bb987ea) (w 0x2ef605180b49777 0x8b618e822d0e8d 0x11a218ec3a10779 0x196426e874781ea)) (q (w 0x2f061fa86aa977f 0x26f25e1c39d0d61 0x3dc23449bd89b2 0x2f1e2fe8584978b) (w 0x5c3c34bc98aa6 0x2e25e5c9570022 0x2caa5e6c08700de 0xcfc35d4b2b80ca)))) (q (q (q (w 0x69c2af887c979f 0x177c2ae4bd18342 0xdac478890117a7 0x19dc0984bd586ca) (w 0x2f6648b890d17af 0x2f6e2ef84ad1741 0x1a525eec5d30d21 0x2f861838bdf8cf6)) (q (w 0x1ae24c4c65f1311 0x11e25f1c26504ce 0x1ba43b04be58746 0xa61b2802906f6) (w 0x157a5f3c3491749 0x9ec52d45d18ba2 0x2f725f4c1ab0bae 0x91c34c4bdd8b9a))) (q (q (w 0x2f7e1818bde97d7 0xf745f6ca850d21 0x98c59f45e98bd2 0x1e843e84bef84ce) (w 0x2fce1ee837a97e3 0x158a5fac5530ab9 0x1aaa5fbc3e307d2 0x1ada5fcc2cd0c86)) (q (w 0x2fe25fdc5d30b9e 0x197c48b4bf98cb2 0x2ffe1d1859497fb 0x1a9a600c5231089) (w 0x17342e84c038bba 0x17ac12386928ba3 0x2a165428692980b 0xdb2600cc0111c5)))))) (q (q (q (q (q (w 0xcd41ad4c07807e 0x297c6024c098606 0x5c3b545eb8bd6 0x2faa602c0110036) (w 0x1b743644beb8492 0x2ff632c8bfc9817 0x301a5dacbb50411 0x2740564c078352)) (q (w 0x303633a86cc813b 0x1ae2607c33906bd 0xfc42724c118cfe 0x1eb43e84c1388d6) (w 0x305e00d836e982b 0x1e2260cc3330d8d 0x248c00d8011002e 0x38c54a8b5e9837))) (q (q (w 0x2d7e4c4865f055a 0xd6a60ec75706b5 0x2cec1af4c1f8ea2 0x30864ea86bc9677) (w 0x239a611c97f0d75 0x2b842ae4c258d06 0x2f92614c691184f 0xe8c1e14be5888a)) (q (w 0x30b617b8ae89857 0x75a526ca4d16b1 0xb7c3298a7f0fae 0x13dc2768736985f) (w 0x255c00d8bca89db 0x2464291884a89ef 0x30c636789be9797 0x30ce0d681a9058d)))) (q (q (q (w 0x305a61ac4ad11c1 0xdba60bc39d074a 0x2a2429a4c3781c6 0x262261cc6291513) (w 0x2a1c1b04c3b888a 0xf0a61ec3110bce 0xe4c1e04c3f80ca 0x9ec0fb4c4193fe)) (q (w 0x10ea621c5990b2a 0xf0a622c3c313fe 0x155a622cc45081a 0xcc1dd45578bb2) (w 0xe4c1dd4c478786 0x2e7e17e8b9e9893 0x18525cdcb9b0591 0x2f046184c4b84fa))) (q (q (w 0x313602683bc9783 0x1bc1c184350779 0x19dc227835e989f 0x1246248868a889f) (w 0x157c59f81ff0c45 0xe4c1de4c518f7a 0x315633b86b698a7 0x315e16f8b5d185d)) (q (w 0xb2262cc3451621 0x2a5a62dc0f5063e 0x2d7462b86a904ba 0xb7c32986cf0d02) (w 0x317619e8b3a98af 0x103c30b4c5f89f6 0xa2e1458c0e98c3 0xe6a5f7cbef06bd))))) (q (q (q (q (w 0xffc2c2439b8096 0xb405a4c0f8806 0x146c23c40b5816e 0x16542c7859698c7) (w 0x314228458f8d66 0x139c1e684e298cb 0x139e1c281d689c7 0x145c633c42d0a99)) (q (w 0x17f433b898e98d3 0x17f433b8ace931f 0x26ee36a89ba959f 0xd361a6823906a1) (w 0x2a21a8c6d30cd9 0x24a635c41900a6 0x95401a83f702aa 0xeba0aac0b1016e))) (q (q (w 0x19442354c6d8822 0x177c33b8a2a98df 0x1cc075812c9457 0x3ec080876698e3) (w 0x284629c8a1098e7 0x27d263ac4cf08cd 0x177c5424c778ad6 0x2c6e0278b1a98f3)) (q (w 0x270263dc64f06a1 0xc3463c4c7d8062 0x177c613869898f3 0x42c44c4c27861a) (w 0x32062d688a498ff 0x394641c06d0259 0x321e0368b06990b 0xdc2644c4290c51)))) (q (q (q (w 0x170456b4c8b80d2 0x323e2fe86bc991b 0x2ca648c33d09f6 0x15bc0eb4c93885e) (w 0x2b8434c4c95807e 0x3266026812c992f 0x75a273c38709cd 0x32761658c9b952a)) (q (w 0x165a64fc65f0591 0x2cda377c5950dde 0x139c2334b3784fa 0x2d861548b609943) (w 0x2f4a651c05703f1 0x11142324bd38aa6 0x329e1c28464994b 0x2ba654cca10595))) (q (q (w 0x16842af40af84a6 0x5c40ac4cab8aa6 0x2fac1b0416f82de 0xe1c23241718622) (w 0x32b6186890297d7 0x2c12657c65117d5 0x295a658c825032e 0xab46034cb380e2)) (q (w 0x152a65ac2c50592 0x25fc4b94cb78322 0xe1c2334cb98fb6 0x157265ec0f31977) (w 0xd942d6866317e2 0x10e42a44bf186d6 0x198a660c199197f 0x177c5f84cc38b4e))))))) (q (q (q (q (q (q (w 0x11f44724cc591e2 0x332623f88e8998f 0x332e305839f0b29 0x25da666c41f0a91) (w 0x10b42a44ccf811e 0x15545ff4cd18a1e 0x11f44e788e499a7 0x6c008836299ab)) (q (w 0x33661c483bc99af 0x11aa66dc2ed0259 0x34c15d4cdd870a 0x33863e5866299bf) (w 0x226a671c25d03a9 0xe143f54ce58b66 0x339e305859c8fd7 0x1b2a674c57108d9))) (q (q (w 0x13743574ceb8a4a 0x311c6244ced8cae 0x33be2aa896a9893 0x32ea3e7c6570f9d) (w 0x277a678c0ed09ba 0x16ec47a4cf385d6 0xdac1b28a6499eb 0x33e6218854c99ef)) (q (w 0xb2267dca830f49 0x1b3c5d24cfd85d2 0x34062dd866899ff 0x340e23483f108d5) (w 0x261a609cc1308d1 0xa4c1af4d058ca2 0x33f63298cfc9a0f 0x19a2684c5fb0b09)))) (q (q (q (w 0x1612685c64f0b82 0xc340984d0d93aa 0x17f46868aba9a1f 0x344633b836b06ce) (w 0x19a2689c7570f49 0xe242bc4d158b6a 0x1b4c3344d1783a6 0x346e02c84789a33)) (q (w 0x1a3c2ae4d1d888a 0x347e02b85988d1f 0x65c2a54d21875a 0x15744b686209a47) (w 0x107c27485469a4b 0x31d42b586689a4f 0x312c364456b92f2 0x34ae6348d298d8a))) (q (q (w 0x277a696c64d0cd1 0x34c61758d2f8ca2 0x119c32486a30591 0x34d60778d3395da) (w 0x337269bc47f11f9 0x195c4de4cdd8cb6 0x2aca69cc445137b 0x1114559c65701d2)) (q (w 0x281e3208a069a77 0x28a269ec3a70781 0x10cc2a44497892e 0x34fe1c284669453) (w 0x11146534d4181de 0x351622289969a87 0x335a6a3c44908d1 0x4b266bc8f9002e))))) (q (q (q (q (w 0x352603e80ef05ce 0x33726a5c2610bf1 0x353e6638d4d8892 0x288a6a8c5170a91) (w 0x103c3654a238a12 0xe7c1dd46cb881a 0x355603e83c29aa7 0x19b26abc1910a59)) (q (w 0x356e1748d598ca6 0x346a53ac31114e9 0x3741b14d5d8896 0x13042238beb08d2) (w 0x35862de866e9abf 0x189a6b1c2e90cd9 0xc3434c4d65852a 0x35a618682b89acf))) (q (q (w 0xe8c68fcd1f1885 0x35b62aa8d6b8b76 0xf0a6b7c3850775 0x6141ad4d71873e) (w 0x35d62d186629ae7 0x2b5a6bbc65713e5 0x5ec4134d7985ca 0x35f608588cc9af7)) (q (w 0x15ca6bfc65b08c9 0x18ec322857919c6 0x1a46a7836299c7 0xb9447e812900e6) (w 0x4a66be88e9119a 0x23b46a7c18514f5 0x16ac2c484cf03fe 0x155434b88f51202)))) (q (q (q (w 0x6c42bb85790bba 0x287c15d82c10c5e 0x1f2c3e48a8312e2 0x196c1b583670faa) (w 0x198a34bc30b093a 0x32c412869719ca 0x196c23580e908ca 0xb8444d847d11ca)) (q (w 0xb7445a82e511fa 0x1a5e6be88e9119a 0x23b4672c42d0789 0xfd466b8d8188fe) (w 0x338c2b980ed08ce 0x196c34b8645088e 0x23f4094847d11ca 0x233416e82e505c2))) (q (q (w 0x3322094cd7d11d2 0x191463e46979afa 0x13407e846b06c6 0x31f632d88cd023a) (w 0x89a34bc69711d9 0x31f46c04cc983da 0x35f4474847d11ca 0x353606e8d4c98fb)) (q (w 0x335c07684cd19a9 0x35340838d5f06c6 0x11f4472865b18fa 0x35f447488cd0d2e) (w 0x1a5c56b88fc8d2f 0x1a5e2e081298252 0x23b448285430d89 0x11fc27485030bf6)))))) (q (q (q (q (q (w 0x25bc50f84750b0a 0x4b432086630f92 0x3b40398cdd08ce 0x41c0818363108e) (w 0xdac1b483671a9a 0x35f4474859f119a 0x23f409485b711ea 0x35f44748cc70d2e)) (q (w 0xd6234bc69711fa 0x14445254c7d852a 0x5e43fe4cc78da2 0xc34412829519ab) (w 0x31d4233890109a2 0x11fc23e88ed11ca 0x42c08188e9108e 0x22d447e889b023e))) (q (q (w 0x1a5c16e82e505c2 0x4a646681290b3e 0x1a5e32686cf0cd9 0xd2442384f508e9) (w 0x23341b4836705b2 0x22d424e8c2699af 0x335c32482a908ca 0x25bc50f858903ba)) (q (w 0x2f542dd879b11ea 0xd941b386971202 0x19442cf88f106d6 0x33dc45a436b919a) (w 0x24043ce889b1a6a 0x2f2468887a919e6 0x194433688f106ce 0xdac48284f30b3e)))) (q (q (q (w 0x4a423d88e5155e 0x11ec4728aaf19ea 0xb9469b436b9a6e 0x33821b5c8cd06d6) (w 0x42c4744cd78f3a 0x211a1b5c8cd06d6 0x33d64bf8b6b0206 0x167c4828bd50f36)) (q (w 0x2404094866f06a2 0xb941b588ed1376 0x33de6be88e9119a 0x1172688c59f17a9) (w 0xd941b480d30976 0x3f41b18cb106d3 0x34443d18797020e 0xdac47689bb1202))) (q (q (w 0x22d409488cd05ca 0x33dc32888e50ca6 0x4c467a87da8f47 0x1b4c482830d0cee) (w 0x194c45a87a30ce2 0x24046be88e919ee 0x23c446682e51376 0x1e8e1b588ed0252)) (q (w 0x3312658c07d0789 0x4a63d188fd0252 0x1192662c30b1525 0x21aa67ac4cf0cae) (w 0xd8c23e88e501da 0x35f4474810701fa 0xdac47688cd10da 0x4a448087a311fa))))) (q (q (q (q (w 0x3bc32f82ca8253 0x1e8e1498a7a86d7 0x33de472838711dd 0x21b46be88e908fa) (w 0x33da688c129119a 0x21b46be88e908f6 0x33de47688cd0252 0x2e3425d86f106d1)) (q (w 0x22d42ef8197104a 0xf453088f1025a 0x23bc60380330712 0x21b4472810701fa) (w 0x33dc4dd89010252 0x233468888fd05ca 0x2dac3928bd486d3 0x40c47788470722))) (q (q (w 0x26ec480812910da 0x2abc2cf8d7d11d2 0xda43288351120a 0x23f467b88cd05ca) (w 0xccc52e41299a22 0x1bc61728aae86d3 0xb2a392c5c11af1 0x1b12412c2a90cba)) (q (w 0x1c740f248478a22 0x23a612d81d490db 0x23c616d81cb1049 0x1d62df8075044d) (w 0x1db2037c06f0779 0x244c00b80110036 0x36c075876c920b 0x364072876c94bb)))) (q (q (q (w 0x344613a861699ef 0x34de0e582ab058d 0xe4a6afc64d0cdd 0x752231c03d08c6) (w 0xb8c4d54d7d807e 0x360e2aa89069b03 0x1fe25adc42f16b5 0x288a6c2c18702fe)) (q (w 0x5a511c4c30896 0x9026c3c42d0866 0x1aac353825f05e6 0xec01782209b13) (w 0x227644e82ba805f 0x318a6a1c65b1a85 0xc6451e4c638896 0x3ac54a4a3d8cee))) (q (q (w 0x360e2dc8d829b17 0x9fe13f841b0c29 0x36361178239065d 0x35a60d081a51ad1) (w 0x1d926c7c10310c9 0x13443280fd00e6 0x21d408588649b23 0x36562dd88809b27)) (q (w 0x2ec26cbc2e510c9 0x217414a835f136e 0x224c2cf833d19e6 0x26de32686cf0cde) (w 0x12d434c861f0a69 0xa643fd81951036 0x224c369887909ea 0x1d3c3f38b6b06c2))))))))) (q (q (q (q (q (q (q (q (w 0x2804541897f0f2a 0x35a418687390e82 0x42c43a89b7111e 0x3644096817510ca) (w 0x365e6c7883d1b2e 0x1b5443c817f136d 0x21841748d8f107a 0x2e7c42e49b79b2e)) (q (w 0x74c0e48cfd10fa 0x3f453082a90eca 0x22144348865020e 0x223c6cb886102ea) (w 0x28346c94b9f936e 0x66c44987fb0532 0x5d45cf88790da6 0x26dc4478d8f107a))) (q (q (w 0x365c43082e9025a 0x2ec24dbc0cb1b22 0x363e3938b9f852a 0x1d926c8c1ed05b1) (w 0x296c3eb82c9017a 0x67c5b082d903ce 0xb7c32982a9110e 0xbe0178b809b2f)) (q (w 0x366602685c70451 0x36646cdc0fd0ec9 0x3652017c2df005e 0x30ba6cac2fd1686) (w 0x5fc27d8d950b82 0x194c33789bb10f2 0x2cd26cac85d05be 0x41c07e876501d6)))) (q (q (q (w 0xbc6ca4d9d8552 0x9c41a3883d1126 0xccc117834504ee 0x366410b866e805f) (w 0xb5c163834f15d2 0xb2405e87650222 0x1f5c32982df0552 0x67c443802f14b6)) (q (w 0xd0c0e18c56868b 0x221c0178a5b058e 0xb7c1548653033e 0x3672017c725068a) (w 0x362c6ca434585be 0x3f441e8765067a 0xb7c5b086530206 0xd1462b88930552))) (q (q (w 0xbc6cb8887033e 0xd1616f8d58805f 0x1cd422086790de9 0x109421480610df2) (w 0x1c9c3dc82030c52 0x1e943cd879d0bfe 0x177c14a8bd115ee 0x16ec43e885d1102)) (q (w 0x42c43a872519e6 0x6940d1866f0b3e 0x69c0d080070006 0xb7c329888510d2) (w 0x21e2001c02f111e 0xb7c329800306a2 0x2dac081883c8007 0x17f42c387ad0fe2))))) (q (q (q (q (w 0x2f42003c1a70346 0xa542ef8bb11522 0x16f42da885d10fa 0x42c43a42038b3e) (w 0x167c1018881000e 0x223c00188931596 0x17f42c34003805e 0x197c07b8b7e800f)) (q (w 0x8341a182d8805f 0x221c0cf82cb152a 0x1f520cfc2db0552 0x167c101c6631b1e) (w 0x2f4237cc0031116 0x171443e85df19ae 0x222c2cf86f910ba 0x41c3b2483d8006))) (q (q (w 0x19640cf80db01d6 0x161a0cfc83d111e 0x22042fe8663182a 0x167c0d381a30b7e) (w 0x1be442e819f1126 0x2e020cfc0031116 0x366a37cc2db01d6 0x11f4438483d820e)) (q (w 0x42c41e8875005e 0xc44582db0552 0x21a603e822a907b 0xd6a442cba10f95) (w 0x7c45784a9182f2 0x2e062228cdc95e3 0x1d940398ce50021 0x13345768449020e)))) (q (q (q (w 0x2a5465484e70982 0xb7432f80ef06d6 0x11fc23e887910e2 0xaa4443810b10ea) (w 0x20f40cf80031116 0x67e14c835e8007 0x1a41ec5b3173d 0x1e2cf81a70346)) (q (w 0x1aba43ac6490595 0x161a5cfc5dd05fa 0x171c5654bd19842 0xe0018864982b) (w 0x222a610c2e9155d 0x16cc3314c5788fa 0x177c44286629953 0x2d7e2248b5e910b))) (q (q (w 0xc4308a011ad1 0x35661d3859899cb 0x20f44454d6983de 0x219417082e510ba) (w 0x21e241ecce50e42 0xfbc1e24d8b88fe 0x155403e8a590ae6 0x21f4440865b070a)) (q (w 0x167c2d685a710ba 0x1a3444386631952 0x221e67287cb10e2 0x170442e8a8f10f9) (w 0xc43081a319e6 0x20f46728721155e 0x21c4443888b0ca2 0x221e23d8878907b)))))) (q (q (q (q (q (w 0x21f2672c47d1079 0x171c327885d14a2 0x6940d186710cda 0xb940018861061a) (w 0x68e4328ce51116 0x19dc37a87db0261 0x69c0d286d31126 0x2184186843d110e)) (q (w 0x20f4672888b0006 0x1c9443e41a38346 0x2194672888b0346 0x69e171866e8347) (w 0x17da37ac2fd1429 0x26ea41ec3f904c2 0x21e4432887d85ca 0x68c4478c5708f6))) (q (q (w 0x221e0658ad290f3 0x21e443886f110c9 0xaf454187ae942b 0x6942de8881000e) (w 0x285400188610342 0x2ec44dc8720800f 0x26dc003885d052a 0xb9434b866d1126)) (q (w 0xc43081a1034a 0x223c43c88710cae 0x219450a859f0346 0x68e206854e800f) (w 0x1d923d7c33d06b5 0x2b0c08380ed01ba 0x16cc101476585c2 0x21e43b288708407)))) (q (q (q (w 0xc2c14c8a0e8ecb 0x65c0cd881b0ff6 0x80c42e876502ea 0x1c44581a1034a) (w 0x362c432800310c2 0x19ba001c0071116 0x14442a5400785d6 0x69603983c08343)) (q (w 0x11e2001c0031b25 0x1a2c32542038a22 0x31e17d80c70276 0x2f3217dc9d51575) (w 0x31aa3b2c1990872 0xfe46a5417382e6 0xfc61f8846287f3 0x27ca231c64d1861))) (q (q (w 0xb7c5b047fb8ca2 0x21760778a5c9037 0x2cfa430c5a316ad 0x196c65348658b46) (w 0x21e632f8bc490e3 0x34da440c5bb1abd 0x16845e4488b8cba 0x1a263408688911f)) (q (w 0x2f02449c01916bd 0x5ec14549b78d02 0x26e60778b908517 0x316a4f9c5cd1765) (w 0x19645d34a0f8cbe 0x29460bf8c5e942b 0x17aa52ec65f1a69 0xa4461e45eb848a))))) (q (q (q (q (w 0x14a41e8852a96af 0x14ae36789b68a53 0x31022f4c3df0bd1 0xf1a4dbc3c1007a) (w 0x29925afc49f0956 0x19046744a658aa6 0x2d8635586ad17f2 0x137407a846f13ed)) (q (w 0x20f40af49f78cae 0x292a5c8c6ad107b 0x1d8c3d84ba78da2 0x1ec621c854e8ec7) (w 0x89c115826f1519 0x3012445c1cb1116 0x1a043254a8d927a 0x19c0f582269763))) (q (q (w 0x42407f87869767 0x4c00580f89783 0x11a407b8c36978b 0x2fe60758c829793) (w 0x3bc32f8c9b06d5 0x297e52f8130980b 0x2b7a618cc971955 0x68c2a54adf8bae)) (q (w 0x30de26b86ae8347 0x198a61ec79d0fbd 0x1fa435e4995932a 0xf942f189ea8fd3) (w 0x315e00185610abe 0x1ba572c3a315c9 0x13f435b406f870e 0x14044f54c5b8cfa)))) (q (q (q (w 0xd6227ec00309fa 0x2f9a62fc7e70eae 0x17c43534be78da2 0xc04a4c6b93ea) (w 0x2b560018ad4812b 0x181a594c0031651 0xc45b46078006 0x293e0018a4e916f)) (q (w 0x1ba236fc0030dbd 0xc37146e98006 0x2600180088dc7 0x262398c0030e61) (w 0xc39940998006 0x1cb6001872c8e67 0x1ca2373c0030dcd 0xc4f547298006))) (q (q (w 0x8b6001822c93d7 0x2272014c0030051 0x2d7c29a40038006 0xa4430e86030e66) (w 0x27d244ec2670b9e 0x12741ed82290b72 0x14d44f5807703da 0x180c36d88131292)) (q (w 0xa4414c8c910c3a 0x237c44e89150cae 0x5fc29786b312b2 0x19d45d582cf0b9e) (w 0xa0c09486bb0cfe 0x13ec19e86bd04ce 0x2cf42df894884cf 0x36407288fe913b))))))) (q (q (q (q (q (q (w 0x332403888fa96bf 0x2a6c0bf8a6c9907 0x2522536c33d09f6 0x320e6418c978bfa) (w 0x1af464182671139 0xd6c3aa87950362 0x237c19e84fb02fe 0x35dc46842679406)) (q (w 0x320e170889d92be 0x326e46b85a311b1 0x320c24e861b0a69 0x2382641c4810a5e) (w 0x258a641cc8305c2 0x284c0858b7d1976 0x14d424e889d00fa 0x167c240852f0c36))) (q (q (w 0x238408589268c37 0x11fc641861b113b 0xb3c35e82670cc6 0x1d4450b80cb09f6) (w 0x29b41ad87550f2a 0x59a133c17f067a 0x269c15c461b826e 0xcf427d8a9b04ce)) (q (w 0x99e19e817f183e 0x11fc60fcc7f1141 0x33bc48f4c83915a 0x334c4864cbb923a) (w 0x1204297890f12c6 0x33940858cba99cb 0x23445c088d69977 0x167c65d495f92be)))) (q (q (q (w 0x16ac297848112be 0x6e40d8866308fe 0x32ee2db8cd292bf 0x325a669c5fb192e) (w 0x3374322896b0b6e 0x249264bc47b122a 0x257c49f8c9719a6 0x1af42fd8c830372)) (q (w 0x285c065833d09f6 0x280415c81b10ea2 0x5fc133835b0e9e 0x29b419e84fb1536) (w 0x257e2e381a684cf 0x1c1205dc0bb02cd 0x4de06b81370e0e 0x2eac2e784250e5d))) (q (q (w 0x1af40bf81690812 0x1212383c4fb067a 0x109c04d44858cc2 0x12437186fd0ed2) (w 0x1c1c3c2848508ea 0x102409b81450a6a 0x18b40b3816904da 0x2ec4b780270b9e)) (q (w 0x1af45d5871502fe 0xcf427d86bb0cfe 0xf1c385861a8137 0x34c29a8403084a) (w 0x19fc2e7809b08ae 0x2ec35e8bab0d76 0xcf427d817f0e2a 0x1d343aa87950252))))) (q (q (q (q (w 0x29b419e817f06b6 0x2a6c0bf8a6b04ce 0xdba04dc33d09f6 0xb9444040bb81da) (w 0x7b42dc8596826f 0x1c9449c41458aaa 0x9b62e3886884cf 0x1fd2204c1dd0441)) (q (w 0xcf404d8427983a 0x16845e8409b82fe 0x1bda242c5530bfa 0x1c740f1461b8dbe) (w 0x170c6bc41e38e5a 0x4400b87be8c5b 0xf1a36fc9310036 0x6e415e46fd8dd2))) (q (q (w 0x1c2e1f683bc8e0f 0x1d56130825f02bd 0x12fa434c1ab1501 0x15da25fc72f0f16) (w 0x1004310478b83a2 0x1f244bf86030d6e 0xcb2535c7d10f7a 0x29fa536c22f0472)) (q (w 0x13ac3b44a8185b6 0x34c55444eb89e2 0x13c64b88a010976 0x2aa607582dd1669) (w 0x15225d5c3430d99 0x337a5e8c3f507de 0x3b42334c1d8616 0xb6c0174c83870e)))) (q (q (q (w 0x32d43248aec805f 0x197c0778c990592 0x165c02d8594992f 0x4b2669c5d90bae) (w 0x41c3a54cdf817a 0x19dc4b94ce581fa 0x33be154864a99d3 0x17541c2865b0ae5)) (q (w 0x17f45154d358bb2 0x352e267897c9a6f 0x19c26bbc5e713d5 0x7e416c4d8b8b82) (w 0x328e65182d89b1f 0x206e40d82a91b1d 0x4b26c7c5c51a69 0x3bc5614d9381da))) (q (q (w 0x255467688349b2b 0x366648188c49b2f 0x35f62ba8d7d0ae5 0x366e2ec85d5046a) (w 0xa7a31ac4430c69 0x248c5ff8d9d8b7e 0x8ec2eb823508fa 0x8d46ce4d9f8bb2)) (q (w 0x5e44134d9d8476 0x2b0c66f80ba9b43 0x248c23f89310336 0x83c15088890746) (w 0x244c11d82350422 0x165466985971b3e 0x2ee2ec85d71b3a 0xa7a444ca170cc5)))))) (q (q (q (q (q (w 0x2ee11d82350176 0x8ec669c235053d 0x2ee05d89509b3b 0x16f42cb81ed11b9) (w 0xa7c05d85d90bae 0xdba05dc23b046a 0x301205fc03d017e 0x1a9a602c2a905ba)) (q (w 0x367e2ea85db0cae 0x2e5e2ec85d7172d 0xc2c4aa8c371069 0x2c5a6d1c8c5061a) (w 0x17542ed86db19d2 0x1acc05d89470cc2 0xc2c1868d96962f 0x365e2ea85db05fa))) (q (q (w 0x1d2a6d2c059075d 0x18a26d3c10901fe 0x1b326d4c283083e 0x36ae2eb85db0a22) (w 0x244c6ca819b0541 0x248c23f847d1262 0xb9c11381c91b4e 0x369e11d823500fa)) (q (w 0x8540ed803b0259 0x89c17088dc9b5b 0x168c3fe81751b5a 0x244c6cb8d35127a) (w 0x8d4491847d00fa 0x231405d89470506 0x42c46e4d359b4e 0x330a69acd351b2f)))) (q (q (q (w 0x211a661c751142e 0x2692423c5d70bb6 0xb8c1a549a58c9a 0x1b1c36286710a32) (w 0x8ec2eb85db0da6 0x1ef46d44da7847e 0xdd43f1807d078a 0x154c2568c270d32)) (q (w 0x244c2d085df061a 0x193c32888c5127a 0x24c4175866f0ca6 0x255405d89471b4e) (w 0x36a669a8951134a 0x34da6d6c9b506b1 0x7241134d378b42 0x39c1984daf80e2))) (q (q (w 0x1a6d8c2c70596 0xa0c69b89550c9a 0x36a44ab80bb128e 0xb626d4cd3512a2) (w 0xb8c0d38db38c7a 0x19ba6dac33311ba 0x24f43278575042a 0x34d44a88db51b52)) (q (w 0x293a69ac5d90baa 0x244a6d4c2a5054e 0x42c2934db788fa 0x36e61eb83d30206) (w 0xa7a30dc61b00c1 0x34d611d82351a6a 0xa7a6ddc1fd053d 0x8ec11a8dbd8b8e))))) (q (q (q (q (w 0x36fc50e89509b7f 0x287669a859f0506 0x337c0808cb30e95 0x5fc0c28855106a) (w 0x36e43664dc182ea 0x175c2ed88dd1b73 0x370450e83330a5e 0x8ec14f821f043a)) (q (w 0x1a4210fcd35046a 0x2fcc50ec679094a 0x10ac3b8875d0e6a 0x18a401583dd181e) (w 0x287c3de855f0aba 0x1f243e8879d12e2 0xa0c47c85cb0f96 0x177c05d89470aa6))) (q (q (w 0x167c2e2893d0cc6 0x1b32015c9550156 0xac14f45cb8a32 0x1b4c36889510542) (w 0x24c469a823b046a 0x176c60c4735843e 0xac150475d8bae 0x8d423e89131a96)) (q (w 0x211c49185d50476 0x1cd469a8d9d1262 0x36f44a8421f843e 0x34d411d8235043e) (w 0x1cd66df8d34843f 0xcf442a811511b9 0xaa46d18b168ee3 0x25442ea85db0c7a)))) (q (q (q (w 0xbf410f89570e6a 0xb6408a834e908f 0x8743b88359108e 0x1f243ab897f1b3a) (w 0xa0c11f823b0faa 0x237410f89571a6a 0x254469a859f0cc6 0x3bc6db421f8e6a)) (q (w 0x211e52782008ee3 0x1aba47cc47d12a1 0x195c0748b17865a 0xac561836b099e) (w 0x11f449889130336 0xa7c10b821d08fe 0x8ec2ed82350542 0x254469a85d5047e))) (q (q (w 0x2fce10f89230e6a 0x133c5598d95162d 0x244c150802b0336 0x87423f847d1262) (w 0x2fcc31e86491b3a 0x1cd44a8821f1246 0x8ec2ed82351a6a 0xeba015c5d5047e)) (q (w 0x24c421c83c300ae 0x2ec1e9847108fe 0xa7c10882130542 0x876015823b046a) (w 0x87e02b810b03f5 0x175601580bb0476 0xd2a10ec21d1246 0x8fc11d8dab0216)))))))) (q (q (q (q (q (q (q (w 0x8440fc4735820a 0x6c415c404f809e 0x2c5e30089ea8423 0xac109820f1591) (w 0x4b2564c21d12a2 0xf4c1d7862d136e 0x7ac11d80bb009e 0x84c10788dd155e)) (q (w 0x5d410e89510056 0xac11d80bb043e 0x255c6d38db8809f 0x40c16b885516ce) (w 0x69c3268955061a 0x84c14185d70bb6 0x237456488c50056 0x248c027821d12a2))) (q (q (w 0xae11d8cd30baa 0x13e37587a7167d 0x19a43268cad12a9 0xb8c455866b118a) (w 0x24f43278d9a8177 0x2ee33582e30176 0x175c2ed85190d89 0x2ee05d88dc841f)) (q (w 0x19c2109c6770d25 0xb9446e40bb8176 0x1d0a10fcd5f043b 0x22ac22c826d0362) (w 0x154c4818699184e 0x193c49e85df0b42 0x1bbc4a3802b0cde 0x244c25685d90bae)))) (q (q (q (w 0x2b2c462830d155e 0xf4e10e821f12aa 0x36d22eacb9711b9 0x251c4e38ce903ba) (w 0x4c43ed897f0baa 0xc3436989570cee 0xf4c4988acb118a 0x2ee05d821f12aa)) (q (w 0xc3405d89031155 0x87c4aa8acb118a 0x193c0038d9a8177 0x1e56580bb127a) (w 0x1f8c50f879f18a1 0x2ee2a987db0fc2 0x4c4311835312e5 0x1eb44b887b70fe2))) (q (q (w 0x17f42ef87a9143e 0x3a4272421f8cee 0x1c2e388aa87a7 0xc3461788c48bab) (w 0x17540fe823505fa 0x2c1466f874a8dd7 0x215441a80790202 0x61c0bf81851022)) (q (w 0x206c462474b82ea 0x12745b247a791ba 0x301417e83331906 0x23ac4628c2f1036) (w 0x7f411d823511ba 0x24f42dd85d5052a 0x11ec48980070b82 0x40c42a474b8e96))))) (q (q (q (q (w 0x17f452888dd0f5b 0x1d2c4aa869712ae 0x16ec4a385d5052a 0x365c491474b800e) (w 0x17844f5474b8e96 0x23ac462481b8bc6 0xd4434b865312aa 0x2b263a589310baa)) (q (w 0x2e5e3a589bb1261 0x34dc47583330f4d 0x8ec4a38b9712aa 0x255c2ea829503fa) (w 0x1b4c10747a79592 0x23ae2dd8006841f 0xd2c32986eb1b31 0x83c1a8893d12aa))) (q (q (w 0x1b4c63d86970d8e 0x8fc11d85d70bb6 0x83e3a589310baa 0x34dc05d83550261) (w 0x23ac4a387a70bfa 0x26ec4aa85df0cee 0xa54003859f127a 0x255c3a589310baa)) (q (w 0x1e00385c1041e 0xae2107c3751615 0x87400345d58372 0x8765058358800f) (w 0x6c42bd46eb99d2 0x1e9e01d81d48e97 0x1582475c2a50571 0x21821bcc1bb06f2)))) (q (q (q (w 0x3042430c1e10732 0xa543144ac9866e 0x172e1a485ca972f 0x122633c84890d21) (w 0x2fce33d83050d25 0x27aa608c4cf1b3d 0x176c2e54247848e 0x19dc55d45cb8bae)) (q (w 0x30be4ca82ce9833 0x27aa628c29106b1 0xf7c3104cd3851a 0x1f2c4b885e50d22) (w 0x8821efc7d10f7a 0x1b7436242118422 0xcec19b87309a6b 0x352e58089729a6f))) (q (q (w 0x244c2678c8319c9 0x357e003895108fa 0x357c6cac10b1245 0x30466088db69abf) (w 0x357e4aa8d5f11b9 0x1f244bf8b6b0f59 0x1c4a88d5f0cc6 0x25423d6c8dd1b2a)) (q (w 0x23e23b8c0070ee2 0x1eb449848f9800e 0x357e019812c8f5b 0x30426cbc03308cd) (w 0x304600389510da2 0xb2457d81970661 0x339447c89130cbe 0x30443b8823f046a)))))) (q (q (q (q (q (w 0x24c446e82a905ba 0x24f23b8c7ad12ae 0x56c65681411a9a 0x1b3441a853701d2) (w 0x1d740ba81791226 0xd641b088f90666 0x8fc2eb85db052a 0x1d5c186885507ae)) (q (w 0x1c4a886630faa 0x65c6598ce487af 0x2d440848f985c2 0x14ec14c8ce502e6) (w 0xccc3ae86cd0a7e 0x20d40bc835b06c2 0x1d5c1eb88ab11f2 0xcbc18686630faa))) (q (q (w 0x172c42a8c1112aa 0x8ec2eb85db046a 0x2544462802b047e 0x255c49888dd000e) (w 0x248a015c7710f5a 0x1eb44ab802b0e6a 0x16cc4a8402b9262 0x254205ac02b000e)) (q (w 0x5ce01580070b4e 0x16b449e8d8f1b6d 0x2d4455800712a2 0x2ffc49140b58056) (w 0x251c2ec85d7016a 0xae015859f02e6 0x2aec05ac62b0b0d 0x11fc01541738bfa)))) (q (q (q (w 0x161a003c00712a2 0x3652015c26904d6 0x341a003c8dd000e 0x6d43984235830e) (w 0x189a11fc7370477 0x2f9a197c4070802 0x1b445d243d78a32 0x172e17e87fc8803)) (q (w 0xb022ebc67b0d25 0xb022ecc1b90616 0x2cfa2edc309037a 0x40c427473583fe) (w 0x39c16e8a088ebb 0x1eb63ae88d48ee3 0x2eba408c3030bad 0x77c4f54835852a))) (q (q (w 0x7d42cc4855872e 0x8401382089157 0x9e16e88e08043 0xb02143c2870e59) (w 0x2f3a462c1b30612 0x181435e467f8cfe 0x23e62f8857a91bb 0x211a143c28f050d)) (q (w 0x812147c30905fe 0x1cb414382630c36 0x23aa102c1290dc6 0xce43964263860a) (w 0x8141004287866a 0x1a42102c129149e 0xdc47446918c5e 0x23a65278586908f))))) (q (q (q (q (w 0x23ae0d681ab05b1 0x244e0d983150581 0x1ff2102c2a50409 0x41c3b949238302) (w 0x2cd449ec0fd1263 0x250447080270552 0x17c40ea49479192 0x906003824092a3)) (q (w 0xc7a191c0070645 0x1c52c431f800e 0xd0e003834292ab 0x2d724abc00714b5) (w 0x1c0084a09800e 0x5e00380168023 0x283a00dc0070035 0x1c60b4a0f800e))) (q (q (w 0x296e0038d8894b3 0x222a59ac0071b0d 0x1c5d5488b800e 0x1e003886896bb) (w 0x1f12434c0fb0ee5 0xb741644bab8022 0x24ac46a865d0552 0x4400d878e979f)) (q (w 0x1dca5ffcb3517cf 0x2cd40088c118036 0x8ea60bc433085a 0x10b427b40098012) (w 0x5c3da423b8866 0x2eaa672c0110036 0x361e00d8bab802e 0x3626008801b0ecd)))) (q (q (q (w 0x2cca6c7c5530abd 0x18bc15c4b338556 0x4400b8c109b2b 0x3666189881e9823) (w 0x1a526cdc1971585 0x6a41654d959b2a 0x1dc0964d9d835a 0x27ee4fd881e9b3f)) (q (w 0x368e3c7808f17cd 0x1ffa6d3c5df0ac5 0x72c5404dab997e 0x104c3624a818cba) (w 0x36de1d784111b6b 0x2e9455084170a4d 0x1642df83ae9b73 0x145429e83bd078a))) (q (q (w 0x36fe33c848a9b7b 0x292a6e0c93111c1 0x16fc216853d0c2a 0x1fda6e1c3c1077a) (w 0x36226e2c1970336 0x5c5f34d89802e 0x371e257883a97cf 0x29ea6e4c6010c4d)) (q (w 0x181435c4dcb8532 0x2e412d81da9b9b 0x512112c225179a 0xae26c1cd8305f2) (w 0x18641ac4dcf8496 0x10e411246198d72 0x2f8c1ac422580f6 0x374e30286229ba3))))))) (q (q (q (q (q (q (w 0x366a6eac25d0481 0x43447f4d9b81ce 0xbe42cb410d8222 0x65c6598b928223) (w 0x15dc1fc80409baf 0x88412983429bb3 0x25c43ec4ddb85b2 0x154c2fd85870f52)) (q (w 0x7b416b89490d9a 0xb2c1628ddb03ba 0xaa447d80710392 0x1dca478c8f1127e) (w 0x377608380fd10fa 0x12e41bb80830e1d 0x1c3e0e488fa8973 0x26aa6efc0eb11f5))) (q (q (w 0x1b3c4cf4de18da6 0x1be637c88fa933f 0x40c42b8b4b12b2 0x378e23e8d9b106e) (w 0x36f4285838311cd 0x2b0c47d88f10a2a 0x20dc03e888d08e2 0x1a2416282fd1b36)) (q (w 0x378c4ad870f1bbe 0x11f44998d9b08fa 0xe0c32989de8707 0x375c410438388f6) (w 0x378442188cb1696 0x231c45e89990206 0x7f423e847b0706 0xb8c16d88c68707)))) (q (q (q (w 0x4c21c1c47d0706 0x40447f470f931a 0x64463888f181f6 0x24cc36885469333) (w 0x2c062fe8b009b7b 0x902587c329161d 0xa645b24dd78be2 0x256c3688aa096cb)) (q (w 0x9c413a8949168a 0xa6411382210b7e 0x66c08c881300ae 0x2b0c16582fd12ae) (w 0x1f44468471058a 0x215c6cd883702f2 0x378e1ca84749bbf 0x1d342df896f1882))) (q (q (w 0x379659e835d1292 0x184420783c918a5 0x310410b85bf0502 0x90402b805900a6) (w 0xbf416482ab0232 0x66c40982991bca 0x1f444684711586 0x70c6cd883702f2)) (q (w 0x215c28186b30392 0x85e23e88de8233 0x2c844458a990541 0x89c115826f12ae) (w 0xe0c10b42818b8a 0x72c03e8280842f 0xa8607d878e8503 0xfbc2a78d570a8d))))) (q (q (q (q (w 0x27d435383c9079a 0x14ac2fb84629117 0x85e60a82169533 0x25a2620cbe31ba5) (w 0x344463083c90726 0x28b41d3859b04ea 0x902035c06b03de 0xb2416282ab0386)) (q (w 0x25a62f28d768727 0x1f12516c6d51355 0x135400d4c5381f6 0x18ac62b4d57898a) (w 0x2c1466f87c49aef 0x107c3f44d9b832e 0xe0c10b88b29bcb 0x18a42018622842f))) (q (q (w 0x379e3058ba68707 0x1a9c4fa83ef1b79 0x11545944dbd8d02 0x142c28a88e69bd3) (w 0x13146ab8baa9bd7 0x374619d8dd09757 0xeba434c10110d1 0x37b61e083c50816)) (q (w 0x9fc3664def86ea 0xe246648dec9be3 0xb8447d8107039a 0xa826f9c07d0b8a) (w 0x3ec3c342a18202 0x9bc0fd4df58202 0x9be115822703f7 0x27aa6fbc57d05b1)))) (q (q (q (w 0x10541de4df98c06 0x12dc25289ea9bf7 0x2b5e2e18ad69bfb 0x1daa6ffc50b11cd) (w 0x34aa700ccdf020e 0xbac4d54d2b8a32 0x380e0d882be9357 0x1bf61cc83970df9)) (q (w 0x1aea702c2f9120d 0x2b7c2be4e078c56 0x67a2bec2d9055e 0x1bcc1ac419f830e) (w 0x130c26988e695bf 0x31a426188e69c13 0x24ca705cb030a96 0x16fc6644e0d9606))) (q (q (w 0x31a428688e69c1f 0x384e14c8c889c23 0x382a70ac60b1495 0x323a705c9330322) (w 0xa6459e4e17867a 0x382c7068e109c33 0x24b2705c9330322 0x1aaa708c8d910fa)) (q (w 0x340446c4e1b8646 0x387e2e088d69c3b 0x1a0436384171749 0x388e21c88029c43) (w 0x153463484c317fd 0x14345f34bff8a96 0x14ac2468be69c4b 0x389e340864d0d56)))))) (q (q (q (q (q (w 0x1f7a714c913116d 0x2a2a37ac2c10dea 0x2d4c54d47df96ea 0x9640ea4a8b8546) (w 0xdc34f815e96a7 0x35da715c5790ae6 0x1af435d86050c06 0x3947154d778cfe)) (q (w 0x15e2715c6550712 0x254632a857312a2 0x23fa716c06911fd 0x1ae07580db00d6) (w 0x38be45185b11255 0x22c2640c5b31901 0x16b44954e318b66 0x284e03e8a129c67))) (q (q (w 0x225a71ac60d0b2d 0x229a71bc8bf0b62 0x25fc0b94e398b66 0x20c5944173943e) (w 0x4442cc40838292 0x2ca61cf859a8223 0x38d271dc5a71271 0x298a003c241000e)) (q (w 0x1cc7164a638702 0x38d654d82bc9c5b 0x1e846c7c5a51b1d 0x162271ec73f0bba) (w 0xcdc30345898732 0x2142303c6bb0d6e 0x135c4e14e3f8206 0x390e172866c9c83)))) (q (q (q (w 0x2a82722c7b90c45 0x2c9c4fa4e478c2a 0x39260cb8b278d4e 0x34aa57fcaff1955) (w 0x2c1451a4d2b8322 0xaf415382049c97 0x37e2102c71f0e72 0x1d3c1ac42bd8c0a)) (q (w 0x1a146eb4df9903a 0x17bc26f86a68d0b 0x21140c88bfe9baf 0x2ffe46a8b0311aa) (w 0x39360ca8b051725 0x2da727c3ef13e9 0x65c2a74e518332 0x1aac34286ac9ca7))) (q (q (w 0x388472343238646 0x391e179832c8d0b 0x2e5a727ce4f0d4d 0x135c191496d92da) (w 0x18363068af08647 0x1a86350832b1af9 0x21b619c886d050d 0xef258bc5ff162d)) (q (w 0x239c21983c50b1a 0x2e947108aa10a16 0x37fc2a5458d8da2 0x204c26b87b09cab) (w 0x5d40bc817b106e 0x11443647b19266 0xd7c54782090612 0xa543ab872706c2))))) (q (q (q (q (w 0xae272bc5af0372 0xadc1474e598366 0xace07282b2851f 0x383435581a31849) (w 0xade499819709ae 0x1f042748ccd1ac9 0x293c38f872702e6 0xa5418482ff051e)) (q (w 0x37fa0b9c5fd0b52 0x296c147c6c91c42 0x270c3538a6d0bde 0x1b443408655111a) (w 0x32424c8450984b 0x33363de8b968193 0x25fc5008a9b0575 0x2a6e1ac874d0e9e))) (q (q (w 0x33da295c64d0a55 0xaa40174cf781d2 0x2aa61548aa8805f 0x3452150c1030541) (w 0xb845d94d158c9e 0x29962d28a649767 0x36ba136c2eb04d9 0x16cc41a4daf85ce)) (q (w 0x37fe0cd8cbe906b 0x375a68bc65d1a2d 0x169c5a34dd78caa 0x39763288d629cb7) (w 0x186a10fc5a1043d 0x193454c461b8252 0xa0617382809533 0xc8a1c9cc330725)))) (q (q (q (w 0x197c5e443238caa 0xd961b2837c9793 0x26621bec2a91665 0x17344b4499985ce) (w 0x206e2e6881a92d3 0x2c5a37ec3670df9 0x16940274b178b9e 0x2bfe2d08afe809f)) (q (w 0x215205dc5a90175 0x664112436786ce 0x2660bb8098844b 0x37a42ac5d118ad) (w 0x11a2599c6590652 0x196426e82c90c92 0x2b62619c32901ea 0xc642784c578daa))) (q (q (w 0x370e3688dc289e3 0x397e32686d51a01 0x2d12730c2e91101 0xbf4081884f02f2) (w 0x399623d88a29cc7 0x2352733c4311b11 0xb9446a4e69834e 0x24dc736c6971cd7)) (q (w 0x1a9c71e82c09cdf 0x6e472084d705fa 0x29b47134e3d8d02 0xccc67f8e210d0a) (w 0x211418581791392 0x38f46958823052a 0x387472f86810372 0x193444c88e31166)))))))))) (q (q (q (q (q (q (w 0x34b2695c87d0daa 0x17044a14d2d8daa 0x21f470f8d2c9c3b 0x34ae23d8e6f1a56) (w 0x2354713c2e50cdd 0x81271ec47b0c9a 0x1fb44bf879d06f2 0x385a102c5530372)) (q (w 0x39be3ae8e418a06 0x2bfc0f085e3040a 0x17f414a88d5009e 0x38f42cf85bb125a) (w 0x38f623d892f0372 0x23526f1cde30b29 0x39ce4958e718e4a 0x11ec45188bd1c7a))) (q (q (w 0x34b66958d2d1c7b 0x2ffa73ace5f1c21 0x6446348b031c4a 0x814720884517ff) (w 0x2bfc02785e303c2 0x6e446d85fd052a 0x222a102c87d0daa 0x2262445c6830986)) (q (w 0x39d4459887d040a 0x21f423d8d2d0b3e 0x2ffa102cd2b1c7a 0x1b543344bff82c2) (w 0x21f470f8d2c98d3 0x8166958e3d040a 0x34ae3b88e631059 0xb2406d81070f7d)))) (q (q (q (w 0x19341548d2b0fae 0x24b41748697126e 0x11ec14a88d51cc2 0x26ec3ebc47b1146) (w 0x39a2102c20505d2 0x8143268d2b8b8e 0x8141758a2d08f6 0x163601f858c840b)) (q (w 0x8a4128834303b6 0x16844a481ed1992 0x76e2cf888d0ab2 0x1f40ed8df3127d) (w 0xf0a0edc8df1406 0x1ac4a44d2d80d2 0x10cc216801080d7 0x14943058b5a9c3f))) (q (q (w 0x1b3419982348a4b 0x26fc5748dd496b7 0xb7459c8a09058e 0x2ba655488fa858f) (w 0x134c4a48e1511cd 0x24fc6de85a10986 0x1b4432c888d0502 0xfcc1e24dbd9266)) (q (w 0x280471a4dd58d4e 0xde400488549c2b 0x1e0423a40098b5e 0xef4149839506ae) (w 0xbf40cd803f1026 0x3ac5cd8afb0596 0xb7415488ad00e6 0x1d3c4bf8e1486f3))))) (q (q (q (q (w 0xacc47d47818e9a 0x5d40bd84d71026 0xbf4185835f106e 0x215c19e8a9b0f02) (w 0x11ec49988df0206 0x231c0dc829512b6 0x215a3c0c205115a 0x38962818e158206)) (q (w 0x8143c088df12b6 0x12431580088f03 0x164c33f812f0266 0x1e740b3816908ea) (w 0x1d3c38a896f12fe 0xd7c30186050e9a 0x5e4281833d1676 0x1dc4081883710ae))) (q (q (w 0x256c47e894f087a 0x1e0410288ad052a 0x10aa004c20511be 0xe5c1f085ed0ec6) (w 0x1e0c3de84750c46 0x1fa43f787f102f6 0x17f42d48e171676 0x23ea024c33d052a)) (q (w 0x4be2aa85b71c56 0x65c15b80491292 0xbf4184830b106e 0x40c42b833d1536) (w 0x11ec499843d0d1a 0x1954456829512b6 0x8144638009127e 0x126102895b1c4a)))) (q (q (q (w 0x237a0b4c8f110ad 0x237a024c2050092 0x1e0610287638206 0x25bc2aa85b71bc5) (w 0x17ec2fe874d1292 0x20dc0bc8b3b06be 0x237c4ad833d0ee2 0x81421e878110ae)) (q (w 0x1e0e3b188568f03 0x24fc02487810a06 0x256c45682950012 0xfc41de4009840a) (w 0x269c1274049825a 0x244c18a85e30102 0x2cd2127c1b9052e 0x153c2a58b5f0a16))) (q (q (w 0xc2c41b84d71722 0xa3a18ac6d105fa 0xa5418a89c90666 0x215c3408e0d0f62) (w 0x156449986d11c16 0x37a4532428f8372 0x25242d28993072e 0x21b218ac8fd129e)) (q (w 0x93c4f7820900be 0x17ec18a857f0b5e 0x2a7c3d087110d8e 0x1d041998339143e) (w 0xb044e487390e7e 0x204c18582930972 0x5d40cb819b106e 0x1a044a7843d051e)))))) (w 0x243688e0b10ae 0x22b40dc847b1266 0x24f840a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51177427936563469212387987540404125700),(3,631419546256495266526410383522),(4,76776124354700963562037268),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,10920940892388331790341),(19,138550881722492),(20,3099395315889445421062),(21,13208337187768711503919),(23,959367338091946117),(36,68916926115772029073621128),(39,33249260523574189116170278),(53,345768095565626404055807947569584153755750),(55,959381083127947397),(58,8523224517305122979973),(65,3166850113202627106908418604445470220431294481),(74,47522051017481406482645614444041871364),(76,47522051017484428944849675546907615249),(77,572010483016966175),(78,370272078236985594391291418254612587675654),(87,57128128270896396512624776),(90,13208422760010325221414),(93,14056914439506230026281),(95,7342691439533838475398),(99,42208100637574250414168774627279741083),(100,117661972979867),(111,9002857885867424587923),(134,1116993323573215352),(136,9371990951566763212966),(140,102033536854306567039785771524722726675988492253235482089619079230),(148,67),(151,42706581428308229690738984755859267704),(152,1711436586065633340),(155,139104932913335),(156,66497856775239681491239059),(158,9224371956933029240979),(162,1071983720276615337),(165,837758051981418645),(170,66800826099900788803485832),(180,136348301197342),(183,8228238736214193242252),(184,14020966716625668907040),(185,20554820074739479129809042629821436383824267329540),(207,175928370511889),(208,9445881507354093740192),(209,1153045214430617760),(210,127556637982853),(211,1121530463204597929),(224,10773348923201055662084),(234,810742502202318980),(235,1026915284316102788),(236,1026919682362613892),(237,5172640921552757175335113810968681),(241,32038674249289998237229062),(242,1324114368627269638),(251,819750800968704134),(252,1035923583082487942),(253,1035927981732978822),(257,1148541614467727558),(258,1139547600761561108),(263,117107921231941),(264,6247437773058143320729822750482482),(265,1711437685778645052),(267,761165517469425716),(270,210560637960240),(271,1616862093603823717),(274,4706083596713820645676997105918097),(278,307041168527758110209454997532),(282,1441205211233591313),(285,1144038015041675390),(287,17614319690372888063741565640026431525),(288,102266259734690),(291,2150158270771006118243477641109550),(295,626448439190499722611411820564),(305,1387177408666705956),(307,1121522763334205540),(310,136901010202788),(311,574473698252265855907775185030),(319,16040902799),(320,1139536611954204834),(323,1783483730783207455),(325,175925014814737),(336,1302660),(344,9224471039422963835027),(345,8117414157133615865989),(347,633901773822889368277297856608),(350,314470321581096005162735452204),(354,846777897163456660),(355,42540468506037651874818399817776300194),(359,1720444885033271358),(376,130870721258093759498174490),(380,139654017376430),(381,1616862093402497118),(398,936862535100989575),(399,851279847053607069),(401,77380587539285585618550941),(407,1657381843852976176),(416,7748667831708851914846762539794462),(417,1148522920622260386),(418,140754199961781),(422,139650796011678),(424,1148554810553540792),(433,80273342496835),(434,32040223973969267557703684),(435,17614360255194815450199064448174727207),(436,238057085599776),(437,959367887847833764),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(444,185597922310815005385068951443317465419448976207757344),(445,1459212463857246212),(446,77380661434346622716108958),(449,1657384043480211504),(457,73751411801025943365296276),(461,1468220762757849127),(471,1035945575865442438),(483,15053020595190753755202),(485,923326993851793540),(487,932334193106534532),(489,76170591772482038597779605),(490,986377388634980484),(491,1148557008301383839),(492,119860593524899),(495,13909408048608015351885),(508,16913375373),(512,1148557008301703358),(516,6789194545579271716903),(531,210560637960224),(551,4686036001304657395744),(552,981902380739747986),(561,1148557009912430780),(563,120960574849172),(567,1130537661654278292),(578,4685936921015491215398),(580,1711436585126060123),(581,126035018123768025208995866),(584,1144052860663341242),(587,1153045214363123867),(604,2048733844561317598386226358026257),(607,2150173130585465956269840052797468),(625,1135030266232471708),(627,959375034069352613),(629,119687567288493311217205314),(630,122408425186410819356295234),(632,1878069769794920477),(635,1144034165945630846),(638,2576128491667288936085707345477676),(658,9408879922918536241297),(660,1144037465621446814),(661,1148557009912176828),(683,15436906723),(693,5192923331459341344516256164389012),(699,1062977070777794724),(702,5172588922931881048809895034667170),(708,108202698242201286250643463),(710,42374274429362000574948077703152050296),(711,9408961004756541432034),(712,1098996520874180756),(713,1720444884831887391),(741,851246857006219296),(744,1603340298196131876),(746,11363649245956354228265),(747,1711436585125773371),(748,11363649242107258052628),(749,1387164214124453908),(756,114861087508177387602452557),(757,114861087508177387602190381),(758,13429788191944442740780),(763,130307430383788),(764,138554371571884),(771,7748194942240954539450896461873196),(774,9408884439714383716527),(776,139654017630414),(777,139654017630382),(778,131407076245678),(779,139654017433774),(780,115464222261428490498195516),(781,81073589989720068),(790,136904567087273),(794,15385134050510213890067),(821,1153058409375260853),(825,139104932864169),(831,1720444882952609823),(834,9445881522747927412910),(836,9408969982265559056532),(837,1144052860663316666),(839,881451091441421184915596673085),(840,1711436585126035507),(843,140204713124024),(845,77682819061743790233108658),(848,42706581418405011608081986299677180061),(854,1153060608667254972),(856,1148536116574019782),(869,1153061706366836926),(879,1008926177124515936),(880,1121531005711491109),(881,1787965337157812228),(882,9187541525778134745284),(883,1751958533056086060),(884,1842008532686258180),(885,4686036001304657494064),(886,15385147558008749203476),(887,9187550532977523703905),(888,136904768659639),(889,1445714860993806384),(890,484613270966177413922415724968892382347284),(892,9335169494622083031160),(894,262474421489161483201370275844),(895,3318031),(896,3481873),(897,3547409),(899,11363649242107862130708),(900,3318043),(901,995408230879887496),(902,3416349),(903,1661896990164557884),(904,3514653),(905,3547421),(906,3383583),(907,3547423),(908,3252517),(910,3252519),(913,3449129),(914,16711983287),(915,3547433),(916,1769972931565568044),(917,128452353101016640017170444),(918,1783483730447679532),(919,14352044320389790793794),(920,1819512527466643500),(921,1842030525603495980),(922,886398317425758372751909134373),(923,14942340130748496445506),(925,9371909852130196578344),(926,1873556825594003504),(929,115154169283443240294711316),(930,124826092304153396034289690),(931,9003002017000365400221),(933,9003074083391570214949),(938,8744747577974843482260),(939,3547457),(940,3252549),(941,1747442840008957956),(942,123157584019486),(943,3252551),(945,16644300920),(946,1013406683718885509),(947,756685010740740136),(948,14610298737421724516418),(949,1026900988382969956),(950,954843394345042004),(952,139100503318685),(953,1134987379439861884),(956,3416405),(957,3449173),(958,38388007008281438160666684),(961,16643981342),(963,1143994578694602878),(964,963850593599782998),(965,8707908163811694452869),(966,12950091770787864870978),(967,100065357119620),(970,3514721),(971,3514709),(974,3416421),(975,3449189),(976,3481957),(977,36573843204823186508324881),(979,810742502202318997),(981,3449191),(982,15033171998),(983,1441221703773716511),(986,1035908187637710950),(990,3481969),(991,1008886589873487968),(993,140754200363221),(994,810728206269186100),(995,657604719426961424),(998,3088753),(999,1139534415078768788),(1003,76473745578079836265177173),(1004,14020628977441820868637),(1006,1387176309222187028),(1007,621519652608819464237596442765),(1012,38387453524886736060530736),(1013,114856402431532421088256060),(1017,14130642861308592652320),(1021,1121517267924459668),(1022,544992733543399456),(1026,107598382910851808959569961),(1032,208915598770235),(1037,32946955232168386186657838),(1038,126034354072493372836585513),(1042,8449437548707872800916),(1043,4686017987454964072479),(1050,202318260559913),(1054,71637267518359673010102420),(1059,98967322140813),(1060,711649014467035166),(1066,59152755433121046056936128967443071012),(1070,99515802632276),(1072,108203325431501441642864647),(1074,13208413752811003355174),(1076,138549136490620),(1077,9335065928322052685958),(1078,32040297639329678275895302),(1079,138548934582325),(1080,125908847075538),(1082,9002961468658854166676),(1084,990909030104211589),(1086,139104932864183),(1088,139104932913336),(1090,4612231011163683127332),(1091,120960573808661),(1092,28253823080),(1093,633902076238811734666483818710),(1095,1612358492500041798),(1097,959367887847751827),(1102,16912449622),(1109,8560329705973257527431),(1115,51177427936563469212387987541813526534),(1122,1387137825308483604),(1127,604183654732200676539210301577),(1134,1720444882952634415),(1139,1117012568181407864),(1140,3991983132392807325053001755931206494487461892),(1141,104465954168995),(1143,108314177585284),(1144,136350113235064),(1145,11843372695856515293204),(1147,4612068853535994019869),(1148,76473561133181838197891236),(1149,136351723847800),(1151,1116972980930379896),(1153,563005482785480745),(1154,981901280825409620),(1155,8560329705973257527465),(1161,11363433064927097757716),(1169,4464580473187528318993),(1176,1135007721210282108),(1182,138550747103356),(1187,1134988478280138804),(1192,626467786025566774630070681732),(1194,76171329691790631067287748),(1195,1139514621721690274),(1199,136905573720233),(1200,126456051998825),(1201,123159665344633),(1202,123159664599125),(1203,626473226892776360600414953525),(1204,37782953658532082238308398),(1205,1044961022799683748),(1206,1607844447579144233),(1207,3383639),(1208,3416445),(1209,1720444884832018494),(1210,1153061708313116883),(1211,544759509646406076895413289100),(1212,9445872506202152935572),(1213,1148557009912430812),(1214,9445881522748330311893),(1215,3383679),(1216,3137917),(1217,4686035995259021262879),(1218,8859074590),(1219,1098995421160833157),(1220,117112082702469),(1221,138003004956805),(1222,3121521),(1223,38388006945228844958449744),(1224,77380587633871627382128813),(1225,13208364209916567396422),(1226,25703686248),(1227,120960574963893),(1228,9150598469993240977528),(1229,3121473),(1230,936835043887792261),(1231,9408979025203170083004),(1232,1148557009912398008),(1233,101712879058984),(1234,140204713124072),(1236,13577348634285194215472),(1237,17181909161),(1238,1153022671891398696),(1239,9003074083391570215081),(1240,1044962122311327910),(1241,2892097),(1242,2629941),(1243,8560316187477793742984),(1244,8117526758669507674244),(1245,139104932864184),(1246,139102516822221),(1247,9445881522748867313852),(1248,8560320698775009263749),(1249,9408979022453115945148),(1250,8412724170455587283040),(1251,4686036001307274739750),(1252,18740564052032768300023828),(1253,621503028255454755554388623508),(1254,81919253839900),(1255,120960574922900),(1256,959359089606295592),(1257,756686656652083240),(1258,3137895),(1259,33249445004553216240173104),(1260,136905640345652),(1261,12987512183940916576288),(1262,100065558036532),(1263,136905573728425),(1264,1116974629257904180),(1265,139104663568468),(1266,1134989028035821620),(1267,139104663273524),(1268,1143996227424780340),(1269,262470492037476332793191841836),(1270,139104663568436),(1271,10920927384338698674214),(1272,9002970478057333629075),(1273,307042076661112988414421516332),(1274,77380587633871626778149068),(1275,1153060607123431581),(1276,1139527817807241364),(1277,756693250768879644),(1278,12415565864),(1279,127557107761288),(1280,3416373),(1281,12416524408),(1282,136901614174248),(1283,1153060607593439420),(1284,633902378470018916152197423266),(1285,3137857),(1286,4686035992507624718367),(1287,64382089111547529435299997),(1288,76473782561664169179316385),(1289,127555698237603),(1290,633901773084911518939671339176),(1291,3449209),(1292,544992733677715488),(1293,21542936680),(1294,1711436585126027349),(1295,3383655),(1296,1720444882952871998),(1297,1139534415481462938),(1298,1153061707440586911),(1299,1008908029410410536),(1300,1013431976714674336),(1301,38388006954236044078727216),(1302,1139547610023395497),(1303,14429487134),(1304,703187724824897537175839735820),(1305,1387154318989631508),(1306,17046732926),(1307,3121529),(1308,3726512548006781517844),(1309,77380661420841874503745735),(1310,14020097521897922011165),(1311,117111746961556),(1312,1441221706256875551),(1313,175925887311904),(1314,136903560470614),(1315,16711622708),(1316,175932665462832),(1317,1153061709319880926),(1318,4686035995257343541280),(1319,2150190453584585897409895756611588),(1320,572017632325533727),(1321,175925887238161),(1322,116560447152215),(1323,828750302903599237),(1324,8043748802220791185540),(1325,633901773896676362166604251298),(1326,9482765981703577469109),(1327,940942028867007175288410308644),(1328,1121496924677243028),(1329,9335151507164830122189),(1330,13134545706772720951337),(1331,1711437685778645084),(1332,125356540403821),(1333,13909417055807135875151),(1334,103915929854108),(1335,13134568226422339821604),(1336,1148555905367113890),(1337,9445872501804441968788),(1338,208915598884909),(1339,1711436586065240109),(1340,175933739204640),(1341,4464580469339237646365),(1342,14020088513049064480837),(1343,9002857885867559002276),(1344,1031427681043259561),(1345,3547445),(1346,940942028867007175288410374204),(1347,1445724207111176252),(1348,13614134027244725207072),(1349,115459204999266211096936499),(1350,1026940575633997924),(1351,1333121018595975206),(1352,1441185969645805597),(1353,4686017987455769378847),(1354,9002839869819446468756),(1355,1121499673590669476),(1356,9408979025202096079020),(1357,38386863039906499495591956),(1358,228702445502496),(1359,3481897),(1360,1153061709319880894),(1361,819740900598718549),(1362,1711436586065690677),(1363,1711436584052031539),(1364,125906363785349),(1365,15790975927630359339028),(1366,7674566190327676371077),(1367,136904768659640),(1368,69520245219352135872159912),(1369,139102516822173),(1370,1134986279256465449),(1371,1135044007711178792),(1372,140754200363177),(1373,1720444884832018526),(1374,1711436586065633372),(1375,136904768659625),(1376,1135011022027194523),(1377,101166412464276),(1378,136900540366996),(1379,1441184868859117585),(1380,210015244632123),(1381,16712007861),(1382,623995531322313148935049543828),(1383,38388006945228844958466096),(1384,139654688350334),(1385,120960574455877),(1386,2150128559605231334346751075393563),(1387,136904567095465),(1388,140754200207544),(1389,1044962122512515238),(1390,1121523316177813670),(1391,3984965138267136032816),(1392,3121509),(1393,1013428127752904902),(1394,127008694296791),(1395,9445881521098324426911),(1396,1117018613951668344),(1397,828761847171096613),(1398,117112082825397),(1399,66497856833789775383339156),(1400,8781695141208258961583),(1401,136905574113464),(1402,117659959279749),(1403,33249445004553216239992870),(1404,4686036001307274641446),(1405,9002839869819446362245),(1406,1540282755446259763),(1407,4058770141607484588068),(1408,13208440781555660283974),(1409,1153060607928934560),(1410,101165808459909),(1411,100616589312040),(1412,9372081014208897974367),(1413,117111142907997),(1414,136904701681848),(1415,1139511872942538909),(1416,8523251547150365376687),(1417,13208765030283403345958),(1418,12819169447),(1419,33551491928950896100589612),(1420,1035944471051493460),(1421,1044962122310688903),(1422,959359089606967336),(1423,38388006945228844220153904),(1424,1022420481855627428),(1425,1022418282630906004),(1426,118211795779765),(1427,633901773896676366566932840608),(1428,1071984270166843558),(1429,7674638256169192398983),(1430,14020088513048594579485),(1431,1135011021691650204),(1432,14020088505352013185053),(1433,1139511872942481555),(1434,123709689569415),(1435,1076461478293684399),(1436,77380661434325732129390767),(1437,4685968442362444513312),(1438,38387195225416114324766752),(1439,13208364209916567396390),(1440,1044962121102721159),(1441,38387195225416114324709408),(1442,38387195193889816616108063),(1443,13577375654783514107952),(1444,1148555358832672879),(1445,4686035992510107738141),(1446,9482639885311252005000),(1447,1724912746170286112),(1448,11806488197315359408159),(1449,851279296895164548),(1450,66497856797758229383905413),(1451,68725651120160),(1452,1711437685778513980),(1453,792358703388087824163717586961),(1454,77078245444448234050519202),(1455,1116979029250982008),(1456,5192923329947630627136762545610900),(1457,9002970490149545255045),(1458,37782658519625305644335121),(1459,38388006850629059836379167),(1460,1720444885033402430),(1461,1720444885033213983),(1462,138550680191037),(1463,1135033560404377661),(1464,1153061709118423103),(1465,14093884498192089202719),(1466,125355601207437),(1467,1035926878865449012),(1468,139650191056927),(1469,544992733677486097),(1470,1044935729736646788),(1471,73751264213560905203613829),(1472,125908511531156),(1473,1026919679208005684),(1474,1144039658134380649),(1475,125356540371049),(1476,1135032458745421929),(1477,1026937271394050132),(1478,98966516506685),(1479,7859263343234412232836),(1481,100617394618420),(1482,1697916440126554160),(1483,1657384043480219689),(1484,11400574283493642354724),(1485,9002857885867424759941),(1486,9003002017000365129797),(1487,9335178535359059173437),(1488,126035128867289459990429732),(1489,130307430383781),(1490,1153061709319749822),(1491,1148557009174143198),(1492,10921224649951651635236),(1493,68010231742057156204273716),(1494,15053020599039849799746),(1495,202317321011248),(1496,9408979022453182972082),(1497,1044935730206638215),(1498,13909313432329279275016),(1499,136354743525417),(1500,130307430523052),(1501,77078171589914098054824056),(1502,62871780364728738858016908),(1503,1139527817807437981),(1504,139652406214782),(1505,140202162667727),(1506,954862087519248519),(1507,13208440771110232670278),(1508,66498779337645340180627590),(1509,8228216247351033626654),(1510,7674638256169058181253),(1511,8264988121267560022112),(1512,1067476821644779680),(1513,13134644787616139747396),(1514,1603420021110669379),(1515,1711437685778587708),(1516,114857251049340193007632444),(1517,126035128849273411945013284),(1518,208915598762076),(1519,208915598639163),(1520,1711436584052023325),(1521,1720444884831576111),(1522,127008492937429),(1523,119860593524918),(1524,1139542110049312935),(1525,1098999269653364869),(1526,940942028867007175288410570820),(1527,886461786031288140784453672992),(1528,66527702065219),(1529,1711436585125765173),(1530,13134568226422474448964),(1531,13134550210374026240036),(1532,828761847977091205),(1533,210015244607582),(1534,134702322122836),(1535,9445872500152288403552),(1536,1004420926618451998),(1537,9445872513900345000045),(1538,8412674664949647474820),(1539,108312969494662),(1540,1441220604194979871),(1541,77078319285482020820205758),(1542,1148548761762906235),(1543,13208337187768711651407),(1544,1135026966690889852),(1545,623995532539951397781544075412),(1546,16711590057),(1547,1135030815786934396),(1548,1720444885033345118),(1549,981902380337037398),(1550,1387155418031472669),(1551,11274993704),(1552,136904768659637),(1553,1860056473280430142),(1554,5172640921552904798849290359505016),(1555,37782769240641937905057845),(1556,309521886043808464729033900100),(1557,1044962121573073032),(1558,75869098218849482701185192),(1559,4686036011203080994878),(1560,37782916823603376103587876),(1561,1139527816062607517),(1562,1135007168165814357),(1563,76473782561670216627486877),(1564,267426484136043858984283013152),(1565,118211795656837),(1566,1032535084037082625523725967380),(1567,1044949476047986823),(1568,115465993148859566548385839),(1569,70126220951332925597876358),(1570,8560298179126598172808),(1571,127557309087877),(1572,8560316187478465282246),(1573,131407076245695),(1574,114362498449543),(1575,112713230590085),(1576,175926021685293),(1577,810735353094766644),(1578,1720444885033402462),(1579,1139547610023633080),(1580,8523224525002509770911),(1581,1720444884026613847),(1582,4685968442361504858143),(1583,209461126332464),(1584,139654017458350),(1585,140202431144134),(1586,119861130461395),(1587,1153045214564835488),(1588,1139547611298857185),(1589,77380587633871626241147053),(1590,1035950524204638342),(1591,1121513419298078868),(1592,101167217770629),(1593,92369648123944),(1594,1139534415078654100),(1595,5192923331761572835453108523466949),(1596,114861087508177387602346037),(1597,1148554809546907832),(1598,175926021685289),(1599,14429782056),(1600,125355600846953),(1601,14765695109),(1602,828750302903672965),(1603,824251100517441576),(1604,13577290084191100600337),(1605,950348591616041092),(1606,16711983288),(1607,1720444883556876350),(1608,1720444883556900895),(1609,7637744759774295195784),(1610,1049447026616762533),(1611,959370087072440480),(1612,101165808386183),(1613,1035953270835585129),(1614,604183654732200676539210301572),(1615,7859159753297432559764),(1616,8117526753722108256404),(1617,69520245219352135872135336),(1618,1098999269787607236),(1619,1099004217925476562),(1620,25233924137),(1621,1603340847884836900),(1622,68726255165481),(1623,1121517267790217349),(1624,127557309071529),(1625,828755250907422853),(1626,73751743860435318383739014),(1627,1153045214564941983),(1628,1715941285204647998),(1629,130857387729111),(1630,120960574529669),(1631,1013431976714305681),(1632,1013431976714281105),(1633,21542936679),(1634,38387859353233814460817437),(1635,1148557009174143191),(1636,70126220762173494038659208),(1637,1148545463832297679),(1638,1914089222240337961),(1639,4462669916623847844076646281920645),(1640,1013430876867518624),(1641,262470492037476332793191866412),(1642,4464580473187528335389),(1643,23958855784),(1644,1031438677165801605),(1645,74960116241690141750624392),(1646,125908377288852),(1647,101165808377992),(1648,27918278760),(1649,70126147096801536703266948),(1650,1035947774888738918),(1651,9408879933364501004454),(1652,1720444885033345086),(1653,9445881514500046700703),(1654,9335178530960543547549),(1655,9224471039422762508469),(1656,139102516387973),(1657,16712106153),(1658,1139534415078768836),(1659,86321663098964),(1660,9445746397715132317841),(1661,2924853),(1662,1121499673456427156),(1663,1148557009912316094),(1664,140754200461543),(1665,1098995421161300116),(1666,1121513419297685637),(1667,1441185968370745361),(1668,13208945174268498165830),(1669,17181909221),(1670,14130701413602044952646),(1671,1711436586065633333),(1672,139654017433777),(1673,2924865),(1674,140754200355045),(1675,1044961022799421573),(1676,1148554810553598177),(1677,122060220809351),(1678,122060220833927),(1679,8560329705973257519272),(1680,1044962122311327879),(1681,1153045214564941981),(1682,33249445004552116728627268),(1683,1153045214429700177),(1684,9445881521098660233422),(1685,1121530462667612256),(1686,127557309087879),(1687,136903493353641),(1688,16711852201),(1689,636377653753746569048830156948),(1690,77078319285482021759746270),(1691,1819524075560099884),(1692,139102651064525),(1693,139102651064477),(1694,1044962120297414791),(1695,125908847075476),(1696,125908847075509),(1697,125908847091925),(1698,120960709206197),(1699,1098999269652856979),(1700,117110136447136),(1701,945894393560854487196821405758),(1702,15369674899),(1703,4464580493528829132829),(1704,8302025739450421870751),(1705,1044962121103302852),(1706,127557309087913),(1707,1013431426018943123),(1708,1044962122310926471),(1709,17181909173),(1710,122060489285767),(1711,887310292400373893),(1712,1121530463137497257),(1713,140754200461493),(1714,1657385142991847465),(1715,1711436585126035509),(1716,1044962122310951047),(1717,9187519004480523124904),(1718,9187519006129790566568),(1719,1044961021927227590),(1720,1044962121103302792),(1721,1441205211233746973),(1722,206716307038309),(1723,4259926916113489062430877611627308053745139743),(1724,136904768790711),(1725,4686017987454964064273),(1726,604186074354943536044875022504),(1727,1031445275242807492),(1728,140754199961769),(1729,9371986446864738533545),(1730,86871083065377),(1731,981897982156111924),(1732,981897982156013608),(1733,140754200338616),(1734,138551150149807),(1735,13134568225872583925796),(1736,8523251547150365376681),(1737,959367886438203525),(1738,114859316620739711664037924),(1739,990909025943101573),(1740,756690507694317608),(1741,68008866565876269909590068),(1742,1098979476296196244),(1743,828755250907349137),(1744,4686017987454964064285),(1745,65894058047297112000012422),(1746,126458200178887),(1747,13134644787616005259300),(1748,2150190453584401461496005454520324),(1749,68010268698575905854128144),(1750,169878707732528),(1751,1044934630695026821),(1752,623995531137845708197954158756),(1753,1103486374659940518),(1754,9445881521098123239623),(1755,77380661420840224095264902),(1756,633902378470176560832933511326),(1757,97318457409577),(1758,5172640921552646346245833248022624),(1759,126035128804232467466305562),(1760,138548264075388),(1761,5172640914600437507302923913404552),(1762,123705862881296),(1763,9371648620262064889941),(1764,13577272069241694453807),(1765,4464580469338163879953),(1766,1720444884831682607),(1767,11363685274753373192237),(1768,14094753694022032130095),(1769,13577375654783513657391),(1770,5192923331761572812927962755735688),(1771,9445872513899338244253),(1772,623991905946860888497117528197),(1773,42372976196676532995588376372647837832),(1774,1121520014555381884),(1775,2821381868268127267577424364607770771764215895),(1776,1148554809278136489),(1778,63171060043312236528648240),(1779,9408979015306290381007),(1781,9408956494009484279928),(1782,8560325195776425787526),(1783,8560325195772399239237),(1784,9408965503957450866831),(1785,9150616502534631923832),(1786,139648648118398),(1787,71939646596756617003720870),(1788,257522056057340816755981156393),(1789,936862535101046920),(1790,2535563671855448907461402672087084),(1791,123709958094993),(1792,68915560944099689940156516),(1793,11363937476332505939988),(1794,628945781835024859714194620585),(1795,1720444883288440894),(1796,9335169517714511872120),(1797,9445872512795128299616),(1798,77380587624842982482444384),(1799,8523224525001905701000),(1800,1139547610358268000),(1801,1657384043480358929),(1802,136351723749406),(1803,1720444883556876319),(1804,38387195225416114324635665),(1805,633901773896676362165463302301),(1806,1144051210187161700),(1807,123709689569413),(1808,1153061709319626942),(1809,123709085368336),(1811,136905574121655),(1812,51177427936563469212387985891740778502),(1814,136349240860792),(1815,8412724196295184293984),(1816,1144006672785547369),(1817,1026943868463816800),(1819,8412526037911579992116),(1820,1035920281392980070),(1821,1035953266741813348),(1823,125356607307806),(1824,1720444883556818975),(1825,140754200461495),(1826,1873557925374263344),(1827,860291444757594268),(1828,633901773896676366566932840605),(1829,1144015471160565886),(1830,6789226076823507574836),(1831,77380587633871626778149073),(1832,68009751991577410062631048),(1833,1153045214430625949),(1834,5192928282916566014316054423273592),(1835,1072088114318949789474694103071),(1836,11363464594523139973161),(1837,13577375661930608123952),(1838,140754200207541),(1839,139104932913377),(1840,139104932913333),(1842,1008898681346891816),(1843,68010121075103512023670824),(1845,136904231559264),(1846,1148557009912332384),(1847,115460680738770665773727831),(1848,136904567423072),(1849,136904230862944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753176,get4 s2753176 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753176 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x319a147c1a31ca9 0xa3c70483158a2a 0xa3e49986d11c1a 0x11741f3813306c9) (w 0x1c343bc8149028e 0x27241ab81b70e9e 0x38241fe8e210666 0x24fc1858c25093a)) (q (w 0x253c21e88c7049e 0x5d43688e0b10ae 0x204c1498197106e 0x24cc004828f0336) (w 0x93e10288ad08f6 0x237c32c82a9058d 0x1b444468559058f 0x81423d89330012))) (q (q (w 0x2ba446f4009849e 0x93c004893f06af 0xa0c2044009840a 0x383c4a48b45090a) (w 0x2a2c701424f8616 0x7b4664897f1402 0x25243a6874f0b7e 0xd9614c8b4506ba)) (q (w 0x20dc01d8179049d 0x4b466f8b5f01f2 0xb84463807d020e 0x40c42b833d0a06) (w 0x204c1858364849f 0x5d40cb819b106e 0x215c281833d049e 0x231c03e810305c2)))) (q (q (q (w 0x11ec499845311be 0x93e102895b0012 0x93c49f8df311bd 0x93e10284710012) (w 0x196421e81191bbd 0x266442b834d067a 0x93c229828105ce 0x24446847b1266)) (q (w 0x1aa08cc20512b6 0xb9c22981190b42 0x167c4468281127e 0x81400482b5042e) (w 0x81412786f9049e 0xd0c2c6406b8012 0x3324114825111f6 0x1f444685bf03da))) (q (q (w 0x1b2416b82268233 0xf0c1e0853d180e 0x1f4006800b1b6e 0xb545d8424f91f6) (w 0x284426186c918ca 0xd3636886811386 0x161423983330131 0x1ddc2fd8717143e)) (q (w 0x14e422e841d0efe 0x95c356849d1c12 0xedc60382430442 0x29c1a182d706ea) (w 0x18f459c86851b86 0x1f447e894f069a 0x204c0ba84b903b6 0x25242a98557087a))))) (q (q (q (q (w 0x34229824f127e 0x464340800b1b6e 0x237c501819b08e2 0x215c0cb88370616) (w 0xa3c46386d11c16 0x11ec499800900d6 0x376a04cc205111a 0x370c16b82d5180e)) (q (w 0x36dc04c8a6d0d0a 0x1a0403e800d0016 0x280c238888d0232 0xa3c368819711be) (w 0x11ec499800900d6 0x81446f88fb040a 0x2423888df1be6 0x37544734099840a))) (q (q (w 0x145428585390a7a 0x196410b859f1b7a 0x1b441478099056a 0x2403e806b0d02) (w 0x26102847b1266 0x1e6c3ae897f1c81 0x24ac70888bd14ca 0x11643eb88a3126e)) (q (w 0x24392813708f6 0x1ac23d88d480d7 0x1ac23d893280d7 0x16d4305858e80d7) (w 0x39b449940998aaa 0x26ea035c06b08f6 0x222c29640a785d2 0x68c2a5852f17fe)))) (q (q (q (w 0x1b5423884d7032e 0x208a08cc87d0c9a 0x21f40edc8b301a6 0x1ac0048119040b) (w 0x1b5426b8e488233 0x464102864d0d02 0x1ac053800900d6 0x46636a8d0a814f)) (q (w 0x1582053c06b014e 0x1c7c3ce897f1c0e 0x181459d42058e42 0x186c371817b0e5a) (w 0x8145478209008a 0xcf46fc82ff0612 0x81614a81b90a06 0xbb4121cb0511e1))) (q (q (w 0x81442b824f8206 0x1164147895b176e 0x33c06a8837032e 0x14bc00488c701a6) (w 0x22b447e894f00d6 0x30da102c0a7127e 0x196441e815f0fbe 0x32c0cb832909ae)) (q (w 0xb56102806b0012 0xb2c54a837903ad 0x5e419e82dd0552 0xd36281865911be) (w 0x1572163c88d058d 0x19fc315867d1036 0x18144bf879d0d76 0x2cec3a6874f0c06)))))) (q (q (q (q (q (w 0x256c281833d06be 0x5e45db8295058e 0x14bc22c8e0b10ae 0x24fc45688fd00d6) (w 0x29c16a8837040a 0x151409642c78012 0x215c467834d06cb 0x237c08182dd0552)) (q (w 0x20dc16386d112b6 0x10f4102865905aa 0x29c03580090196 0x1ac2978e0a840b) (w 0x16dc57842c7814e 0x2cec70c85fb1292 0xcf414a817b11be 0x13a417e895b1026))) (q (q (w 0x152c15b828f0872 0x135c19181970a9e 0x2446380d3106e 0x22b4446806b0a5e) (w 0xb1c42b82050caa 0x23ec46f42b7814e 0x15542db8d17058f 0xb5659d85fd1292)) (q (w 0x8140538357056d 0x93e0cb824e856f 0x15542db86a1025d 0x5cc10e412f8caa) (w 0x5ce19e82951c82 0x5cc4a4812f11bd 0x135c0cb824f10ae 0x34c06780d5106e)))) (q (q (q (w 0x23f44a78009118e 0x22b4368895b040a 0x4be053806b056e 0x237a0b9c0b512e5) (w 0x5e416a421d8ee2 0x140c19e821d106e 0xa54097876310ae 0x81415b86d112b6)) (q (w 0x1ae03580a7115a 0x11ec4d586d51a55 0xe4a053c64d00d6 0x280c035412f92ae) (w 0x377c0e482c6840b 0x20dc06988c713da 0x81456181970322 0x1ac053847b1266))) (q (q (w 0x228a004c0090196 0xd543ee406b8b66 0x8162168d50814f 0xdba10ec47d0011) (w 0x2714496424f874e 0x4be32c812e856f 0xb5643f85a31105 0x1a191c5ad1c75)) (q (w 0xd0c16c8647055e 0x16b443f400783da 0xd362d388c0855f 0x1bd21aac10118a5) (w 0xd5e0dc8a010f3a 0x176c16081bf0005 0xde65008c3c837f 0x7921c9c5af1c8a))))) (q (q (q (q (w 0x1ca438d83f1808a 0x9a617f830904d2 0x31d2204c68313e9 0xe144b589510076) (w 0x152225cc5550b6e 0x11244fc45398862 0xec233453d81c2 0x16361c889c10abb)) (q (w 0x195c340899112f9 0xde62d883788bb7 0x57a323c33b1b99 0x20ba350c08701e6) (w 0x134c48246bb8972 0x16dc4b546f58986 0xe2c2bd46f98aaa 0x239a386c6570bde))) (q (q (w 0x90238dc4c709b2 0x10cc1e2427184e2 0x15540e689c08e3f 0x133c26b88288e83) (w 0x1de670285968eef 0x1dfe1b9836f120d 0x7b40d782370ef1 0xe1421c83c48ef3)) (q (w 0x4e607081388f03 0x2aba3d8c4311209 0x137470d47d78b76 0x6c1b647df8cae) (w 0xe441c583d9002e 0x233e2238d868fe3 0x6a4b9c4470fe1 0xf342934991827a)))) (q (q (q (w 0x332c46745278792 0xe401980b0919f 0x269e14a8d4e9333 0x153c2ee841f172d) (w 0x18bc32349c58d4e 0x27b615d8e290c8f 0x25de01c810312ed 0x27e614a82990ffd)) (q (w 0x280e0ba819b14f6 0x284606e80ed0f7d 0x5a04fc09f0161 0x17521f5c3eb081e) (w 0x2e72537c1b914de 0xd5c40e8a8b8196 0x221c1604af18cae 0x38bc0dc8887903a))) (q (q (w 0x35825afc8a31256 0x36b42ea4b9185d6 0x2ffe1538028973b 0x111c2324c258582) (w 0x23ba61bc657098e 0x131c2238c3717d6 0x2a2c4024c3d8cae 0xf64223864a9517)) (q (w 0x208a629c1ad035e 0x8cc1a54c658616 0xfcc2334cc9845e 0x1a0432b897d13ea) (w 0x353e32084649a57 0x11b267dccfb0581 0xdaa236c57b0f4e 0xb746028c75007e))))))) (q (q (q (q (q (q (w 0x1b7a6a8c0ef0552 0x34aa6b0c4c709b2 0x391a6d6c4cf01de 0x103c3658975132e) (w 0x14540d18547032e 0x7cc1d5859c8d97 0x46c2a741f38c1e 0x195c3408e4f1a56)) (q (w 0x195c2b54db7899e 0xf641b8456b899e 0x391c536868487b3 0x195c4e185db029e) (w 0x14546f345db899e 0xa16142835e9b7b 0x119c08080fb06d9 0x7fc4324dc39906))) (q (q (w 0x13746e141ff9b1e 0xcec142486581d2 0xfc61f88200850b 0x1e7472d85fd03fd) (w 0x1ef43e48a1f0f96 0x2a2c1ab41ff8fa2 0xef2545c79d0cae 0x1e41e24dcd80f2)) (q (w 0x376e33a8c029bab 0x353e32b8d4f0d55 0x2d820f9c1f3002d 0x17ec5504b618cae) (w 0xa544be85dd0c46 0x25f47108d6092fb 0x1d5c3de83590666 0xa5433187d50fa2)))) (q (q (q (w 0xbf423f806b1146 0x396a4bec47f126e 0x1f244bf8abb1bb6 0x11b26edc7d10f7a) (w 0x1a9c31f8641070a 0x11b632b8e5b0bba 0x18fe64181d50df1 0x33406881e10dd1)) (q (w 0x27cc0d989130402 0x316c31383e1078e 0x2a0c39385fd1cb6 0x1ef43e4897f0faa) (w 0x1eb2374c6630fa2 0x228c14a87fd02f2 0x376c28086e89bbf 0x377a6f1c6630d1a))) (q (q (w 0x11fc6efc06b05fa 0x29bc3208c029bcf 0x2bc63ce865715e2 0x24ac31f846d1259) (w 0x1f4454187bd15e2 0x22f433187d50f96 0x379c41689f70656 0xa544be82fd00d6)) (q (w 0x20b2195c47f1146 0x11fc19584dd1bbe 0x11b619e875c8657 0x17ec1998ceb109d) (w 0x29ec311835902f2 0x1d5c3de82950616 0x228c33187d50fa2 0x35844df85dd00d6))))) (q (q (q (q (w 0x1a0435584dd105a 0x11fc1958657126e 0x202c5de884e92fb 0x2bc60ba818102f2) (w 0x2bc41af83331c41 0x1ef414a8b97083e 0x198c3ea87d10eae 0x228c2fb825704c2)) (q (w 0x26fc1fa85dd00d6 0x1aac26e882d1ac2 0x11fc19586570d02 0x1a41d083c095e3) (w 0xb342b681d30f7e 0x35340778aed0c92 0x25f445e8af1070a 0x1a043558d61137e))) (q (q (w 0x11fc1958657126e 0xb042f08bfe92fb 0x87453785d5103a 0x1143e5879d1506) (w 0x1f54393820913de 0x25424f7c1b90cc6 0xe142db839f034a 0x3bc5b041a58aaa)) (q (w 0x17743208a8a95e3 0x20b426e86ad0d56 0xcac32b89ef0616 0x198c3e588a3052a) (w 0x23524f7c47f00d6 0x22f41958a1505ba 0x285623f892b13de 0x17dc12e82dd14fd)))) (q (q (q (w 0x19d42c9875c9517 0x136446a8a8b0d52 0x25fc4f788bd142a 0x195c49586630f92) (w 0x11fc4be832b00d6 0x18fc0d28d6093df 0x17742f88e5b125a 0x27bc451829512fa)) (q (w 0x198c3e887bd056a 0x24b22f8c47f00d6 0x35841fe81a50dd2 0x1a3415a85f10d5a) (w 0xcac035892f11da 0x11fc451829512fa 0x354a0d2c9ef0ab2 0x107c49683850b6e))) (q (q (w 0x18fe14a8b971cb6 0x18fc3ddc8890f75 0x3bc5e7463f8bba 0x19040778cdc942b) (w 0x2bc46b0863f0d52 0x1ac32b81a5117a 0x11fc451897d0656 0x17c445e406b93de)) (q (w 0x20b426e89f70d5a 0x1ae195847f00d6 0x62c5e68b2b0ecd 0x1754612881c8317) (w 0x20f467641a58372 0xe5c4c9432b89ba 0x320c4a845f18bfe 0x119a31fc3851a82)))))) (q (q (q (q (q (w 0x10bc6c4497d81d2 0x13744be4435886a 0x316a4f7c83b070a 0x320c70049f78bfa) (w 0x2bc606e87869517 0x3a4595c8ef08cd 0x17141e24b619906 0x18825dec38500fa)) (q (w 0x35c22e7c5cd0b9e 0x19145314bcd885e 0x2ffe2e2896a979f 0x35341c2824f0781) (w 0x1be40d4874100fa 0xe9c07d836e849f 0x9d414d859b033a 0x4bc0f48daf0452))) (q (q (w 0xb9c03e8ac31866 0x2f3c4de412f81de 0xf0420583af002e 0x195c03e8bbd186e) (w 0x167c19181e9870a 0x300e0088370979f 0xdac52e8a9509cd 0xaa432b82dd01de)) (q (w 0x30960778a7294bb 0x270c4e282fd1491 0x22c2524c2950d02 0xd9a675c8a5111e) (w 0x3b46714d539592 0x393c2ed854e9bbf 0x1a043688d2b1b5a 0xaea695c4cf0cae)))) (q (q (q (w 0xc2c323c1bf0c8e 0x207c06589d31b5b 0xe6442088651b86 0x34ac4588ceb1c82) (w 0x1f245418a1f12fe 0x87445286630faa 0x22a442f889b0b4e 0x33ae23f88a3099e)) (q (w 0x2cd403480590779 0x353461b8de786e2 0x320c675838510e2 0x11fc45184cf10be) (w 0x2d7c5cf8d8e99d7 0x1e7449586570372 0x22f452e88d496bf 0x1f545418b5f1bd3))) (q (q (w 0x33ac2d386630f96 0x198423f86db0d02 0xf940d24b5f80d6 0x6e4532830b1b1e) (w 0x13744168de90f3a 0x2a0c50f886116be 0x198c3ea87cb0f92 0x1ac2d3821d1256)) (q (w 0x2aea1f2c47f19d6 0x189c2808c0f0c56 0x1f244bf8a1f0dd2 0x17f433187d10f7a) (w 0x2186318802a8dd3 0xc2c15d83591c52 0x1d5c5418a1f052a 0x10c33187d50f92))))) (q (q (q (q (w 0x1efc45e80cb105a 0x320c6a08d3f12fa 0x353423f892f11da 0x55466d4b5f870a) (w 0x28c03c842f0206 0x5e40c0884f1016 0x198445e8a7b02ea 0x1a8c4168295142a)) (q (w 0x15645af84dd1ac2 0x1ac67585a707ca 0x2cd4696415588fe 0x223c3e2839507cb) (w 0x30944f480dd1116 0x195c10e84711906 0x1ef45248a73099e 0x1f443ab8357143e))) (q (q (w 0x198c3ea87cb0f92 0x133c53980cb0cae 0x250c6f1882e9117 0x309469580e9117e) (w 0x29cc14a888b1276 0x172426785a70cae 0x33ac0aa81290cc2 0x10b459a83ae9117)) (q (w 0x17461b83c50782 0x6e4532820906ea 0x178c2f08d5280bb 0x396c4478b3f18b6) (w 0x20d414a88cb16ee 0x22546e1885a942b 0x2cfc62d83669493 0x29242fe888f066e)))) (q (q (q (w 0x1abc17e835916f2 0x2fd42ee85e30bc2 0x265c63a864106ea 0x133c32b8a5d01de) (w 0x17450a82950da2 0x287c4bf87bd106a 0x1f443ab87270f3a 0x198c3ea87cb0f92)) (q (w 0x55436885a708e2 0x235a02ecceb052a 0x1ba4417897d11de 0x320c49d887f052a) (w 0x34b41d08a8c86cf 0x31d42238b3506fe 0x22fc07789971372 0x21fc4a18c8306ce))) (q (q (w 0x4a444586d100ba 0x133c67585a70d1a 0x17633085c902aa 0x1ef46ed8d270c4d) (w 0xeea1b3c5fd0fa2 0x198a028c3c500a2 0x1f344e2436786ce 0x195c15a85db0cc6)) (q (w 0x1b2c6c345db899e 0x30dc69f85db1a82 0x17bc1c28d4f04be 0x21c432086570d4e) (w 0x280c2a745db899e 0x176c11d89e913de 0x169c10e829506ce 0x33ac1c28c371a7e)))))))) (q (q (q (q (q (q (q (w 0x1740aa84cf0cae 0xaec43088b68477 0x1e1c185804306b2 0x23140948c8313de) (w 0x1abc12c87a686cf 0xd9c72d85dd0af6 0x2a0c50f87bd106a 0x1f543e487d10eae)) (q (w 0x169c32b82b50cc6 0xd9e14a80cb070a 0x17bc3868b530d5d 0x2cd41de83a1002e) (w 0x320c6a087c500d2 0x19041c28c370cae 0x133c43884490c8a 0x190469f83670bb7))) (q (q (w 0x133c43884490c8a 0x55402e823b0da2 0xe84672405d99d6 0x111c1bf8b351a5a) (w 0x220c3e78c7510d6 0x176407788c082ab 0x55406580e91062 0x24e433187d51506)) (q (w 0x229c71c86610b92 0x55623f805d125a 0x30dc4418c831bcd 0x133c4388449070a) (w 0x11fc02e892d02aa 0x5561858a9080bb 0xccc1a387df105a 0x30f4081884f1b72)))) (q (q (q (w 0x8ee43d84710d02 0x25fc11d8e6f126d 0x198c3ea87c90eae 0xf3c6b0423b88fe) (w 0xbc595810701fa 0x2c4a017c87b01de 0xb641b3c3bd03ba 0x11ac0ce8649085e)) (q (w 0xe1c08184dd1ac2 0x28443df8ac31906 0xb8403e8657020e 0x20b426e8b608d97) (w 0xccc1a4884f02aa 0x1d5c50f82b10d96 0x1b6c3ea87c90d02 0xbc45e823b0cc6))) (q (q (w 0xadc495855311aa 0x11fc330865710f6 0x323a017c55700ba 0x287c4bf888f08e6) (w 0xd2633187c90477 0x41c6418af110d5 0x133c695889511c6 0x91472d46cb805e)) (q (w 0xe6440d885503c6 0x223c2f88b3f18b6 0x1e742a988db0bfa 0x1f244bf8a1f0f96) (w 0x2caa374c7d10f7a 0x40c41f884901ba 0xcf464186e9020e 0x198c0fe83370676))))) (q (q (q (q (w 0x22fa1a4c349099e 0x3bc417880d1b96 0x2cac0ba81970336 0x21fc03e8c831516) (w 0x133c1a488d705c2 0xbc094805d0d96 0x17140f4402f8646 0x174017847103d3)) (q (w 0x4b40768a34805f 0x238c17080770336 0xc246e78e5a8693 0x1b446db46cb8522) (w 0x11fc496894d0dd3 0x32cc3da470d805e 0x20c408381970a7a 0xcf40aa453d85c2))) (q (q (w 0x2364081853d10a6 0x1c3433187d50eae 0xbc02e847f125a 0x214c17e8a928a7b) (w 0x19240ba81910592 0x3bc4cb82e71a92 0x195c386853d1182 0xbc49684cf00ba)) (q (w 0x11c402e81e908fe 0x1742388bce805f 0x178c436402f805e 0xcac17e8a6f06b2) (w 0x5d40bc882d01d2 0x2a0c3ab892f1cae 0xa540dc8209008a 0x1d744958727151e)))) (q (q (q (w 0x172a02ec8d50d02 0xb7441682c902f2 0x1eb407787710552 0x195c46a805d117a) (w 0x1f2c3ce87d50afe 0x24dc14a802f0cc6 0x1b6a02ec47f1146 0x1984035805d0d66)) (q (w 0xa8c038821080bb 0x41c16c82830f7e 0x5540bc833314f6 0x7b407e8103109e) (w 0x17418588d505c2 0x198c3ea8a830eae 0x7a623f88bd005e 0x3f40838c830f7d))) (q (q (w 0x7a441684dd11aa 0x16fc09741e988fe 0x7a423f887b005e 0x17623f8e3300ba) (w 0x1ba42678c831469 0x20745cf8804825f 0x1f3c63a864106ea 0x7a63ce84cf0cae)) (q (w 0x8463b381071131 0x7a43b5810711ad 0x320c3e784490422 0x10c6d641e9899e) (w 0x22a44528b1d103e 0xcae07480cb0252 0x176400e81071045 0x14f633187d51506)))))) (q (q (q (q (q (w 0xc2c714833b06b1 0x1dac35d82950086 0x3a419588350a7a 0x4a40f480cb01ba) (w 0x1f443de897f0eae 0x2a0c3e48c83025e 0x133c33187cb0faa 0x22ca097c02f00ba)) (q (w 0x320c09781e99726 0x2df2097c05d099e 0x172195c07d0b7e 0xcac471453d8dd2) (w 0x16fc6b445cb912a 0x1de43c746bb8c8a 0x1f3c22486bb10d6 0x10c323470d8b7e))) (q (q (w 0x236c46b878f18ca 0x16fc3bc832a8c8f 0x2a0c4bf86468657 0x22cc33187d50f92) (w 0x32c06e80e90656 0x320c29e85cb0e1a 0x133c0178129025e 0xe9c1f2412f80ba)) (q (w 0x310c1cf8c5287cb 0x191432083e51372 0xf966418997088e 0x14f63578ba30599) (w 0x7ce43581f312ad 0x105c3fe81750a91 0x217c629859d052a 0x14f417e81f30356)))) (q (q (q (w 0xdfc1f283b3076e 0x19043248645088e 0x3bc4cb8d5118ea 0x4bc267802f0cae) (w 0xb9c6ce41f380ba 0x195c3e786bb10d6 0xbc09781f301de 0xcac5c3412f80ba)) (q (w 0xbc6418c810dd2 0x17602e812f099e 0x4be0e983910af5 0x1ae31f869f00d5) (w 0x195c1c285730972 0xbc2db824f0aaa 0x176c03541f380ba 0x155432b83850ae6))) (q (q (w 0x17401785b7049e 0x32aa017c1f3056a 0x1e0a02ec5a512da 0x1752035c95b067a) (w 0x6141858361136a 0x93e5108d7683e7 0x192467683f30a79 0xca45df84670c82)) (q (w 0xcae32b84dd01ea 0x18521f2c81d1539 0x42c49044178826 0x28dc33144b991b6) (w 0x11e41a384168a7b 0x18dc31d86c90d8a 0x105e28886d306a2 0x118c295856d1745))))) (q (q (q (q (w 0x118e3358a09152e 0x14ae2e685d31549 0x11e22e5c44508f1 0xa5452845d38c76) (w 0xa542d489d68bb7 0x18fe2dd85948c2b 0x119227cc4f90a69 0x14e2323c4671bbe)) (q (w 0xe1432345178a2e 0x36a42d485888a73 0x155408288d911a6 0x6dc22e83750af2) (w 0x231431886330362 0xcec60e82c11c52 0x1f9c1ac87971506 0x2d643a787a91556))) (q (q (w 0x4a425d84f103b6 0x235c14a882311b6 0xfe42bb41db995a 0xa840588391006e) (w 0x60440180a3024a 0x2f9c3f3875706c2 0x1304266854116b2 0x76c4688539093a)) (q (w 0xa54411886f0322 0x22644708cad11ae 0x374690878e83b7 0x12743fd855501da) (w 0x293446988d111b2 0x2de450688f70dd6 0x235c0ed884502f2 0x1b4c4718295195a)))) (q (q (q (w 0x226441188e111aa 0xb94333866505d6 0x76e523886f05d2 0x7ca1c8cb1711d1) (w 0x26045ec4539852a 0x188a2c4c68d16d6 0x7da319c5df0b5e 0x19ae2cb859500b6)) (q (w 0x30417a814d027d 0x52c02046bb82d6 0xdbc119826104ba 0x346c2fb83b1076a) (w 0x1aac356865508f2 0x5ae060816b0d76 0x130c34188711c9d 0x24544f183b5888e))) (q (q (w 0x19346858e4e8bef 0xed632b83b48d77 0x4fa386c4c3196d 0x288c060816b047a) (w 0x1c3434183cd0896 0x130c2a581970a8e 0xebc09583c082d7 0x15942b485671646)) (q (w 0x31ac325832d0aaa 0xf4435586a71c9e 0x29ea095c683079a 0x196448e88bb0b5a) (w 0x4aa225c21d0caa 0x52c09f82ad0026 0x1aac63582f5065a 0x112c24c8683079a))))))) (q (q (q (q (q (q (w 0x65c41581750986 0x360c450412b843a 0x234c2d385b3123e 0xbcc5d28929104e) (w 0x1bca09fc21d0472 0xa0445083610b66 0xbf42ee813f065a 0x1aac3538e4f18d6)) (q (w 0xa64095849b0c76 0x65c0b58877109a 0x152c0ba8683079a 0x151c10e870d083e) (w 0x5ac404412b8986 0x130c2a384390256 0x5ac492412b843a 0x8742a386830d76))) (q (q (w 0x3332095c4c30256 0xd8444f87530b66 0x514487413f8502 0x169c4688c61113e) (w 0x391c53d8ba50b66 0x4fc41488b914da 0x342c2fb81970532 0x393c63582fd0bba)) (q (w 0x1a0c1e686ab0d4e 0x201c20f854b02ea 0x151c21c83b510e6 0x20a209fc12b0986) (w 0x152c0ba814d1b96 0x18ec24d89e7100e 0x278c32a8b8b0d06 0x151c21c83b5027e)))) (q (q (q (w 0x1b220a2c12b0986 0x18a448c87c106d2 0x1ab42ee8299104e 0x19544f18b8b028a) (w 0xed4403884b027e 0x107c386812b0872 0x1a0c2a5854702ea 0x6043d1412b8986)) (q (w 0x22e410e88ba827f 0x249400489e2828b 0xbc10e876c8013 0x5361ce84788297) (w 0x1c1a0b5c79d17e9 0x143c0a642819732 0xbd62878c66829b 0xcb643b821d10e5))) (q (q (w 0xda660d821d1209 0x1672196c10b0659 0x26a21dac4790c8a 0x33e2225c7d10f7a) (w 0x142409544998a1e 0xc4418184fc8acb 0x5c45ef872c8acf 0x1006288840082e3)) (q (w 0x1e743d587350abd 0x17f456787ed0fde 0x15a62ef85531832 0x119c235848f09c9) (w 0x1e4400448f8cbe 0xc5e18b8e588bef 0x1aee31e86491a05 0x1bce1b7837108f1))))) (q (q (q (q (w 0x22243f08cd71509 0x234c10e88d08e1b 0x1ccc3d985ec8e6b 0xc4c4e682c88bdb) (w 0x212a3aec2b505fa 0x2c342c487718206 0x245c3ae83511232 0xb94154865310fa)) (q (w 0x227c2ef80ba8ef3 0x1704679890d17b2 0x2b2c3bc890f1632 0x245c3ae83511232) (w 0xb94154865310fa 0x1e9e08589088ef3 0x2cc40347798ef2 0x17413c841f0852))) (q (q (w 0x16ec4878ab103f2 0xc444f890d0bbe 0x1db41068aa9006e 0xd0c48b80fd05b2) (w 0x1de448588730d9e 0x41c54a83451596 0xb9432982cb0362 0x4dc487420d8552)) (q (w 0x5d419e86d91686 0x1db40e48afb113e 0x13cc08180fd1096 0x41c17e820d1232) (w 0xaa417282cb19fa 0x1e9c3bc890b0ca6 0x41c42e4137868a 0x308c3a64137826e)))) (q (q (q (w 0x9e6185809a841b 0x15e23bcccad122d 0x1a5c3bc47b38b6a 0x243409b88b91232) (w 0x16f444f82e5161a 0x1b0c6c8889e8ef3 0x18e431e858f195a 0x24343378671122e)) (q (w 0x22e458687790d2e 0x163e1728919026e 0xc3448b864d1c4d 0x163c09b88b90136) (w 0x1de6081884b0b76 0x212c18685890f4d 0x21f40818917161a 0x22e417287791216))) (q (q (w 0x26a2c7c58f026e 0x19e44b44779861a 0x12d45f086950f4f 0x19ee33d87a68f9b) (w 0x31723d3c30d06b1 0x227c58c87df852a 0x193434b8cf31232 0x1e74141873c907f)) (q (w 0x309c5fa822b0a66 0x171c6f68375007e 0x245c2ef8cad113e 0x24342a985a1107e) (w 0x13d40bf872500e6 0x243c09b88b905ca 0x212c08589090b1e 0x3f4083876d0206)))))) (q (q (q (q (q (w 0x24646f0889e8a67 0x32344868589195a 0xa543754589861a 0x21f42c489168b1f) (w 0x242442585331216 0x4dc45c810b0206 0x36cc336413785ca 0x2ecc038877e8a67)) (q (w 0x3f417081ed044e 0x874017890a8b13 0x19143a582c08cdb 0x177469f8ca70196) (w 0x196c34a8693093a 0x6bc2cc473d870a 0x21dc1d1874b8356 0x22ec01781448eff))) (q (q (w 0x6bc0d5859c907f 0x8c43298db090ab 0x8c611e81a9035a 0x64430c10b0f1d) (w 0xd3a436c015001e 0x1e3c17288eb0542 0x8dc00a800f0032 0x87442e4237847a)) (q (w 0x194c17482cb0462 0x21dc0d48015035a 0x1acc11b423190da 0x2b641964237911a) (w 0x284a11ec2e50d9e 0x1dac656885f0b8e 0xb9411e88910e4a 0x1f1411b87870f1e)))) (q (q (q (w 0x3c00a888d0462 0x265435c42318032 0x197c16642378cee 0xc341898863139a) (w 0x1db40d481ad05fa 0x8f600a8019001e 0x18ca196c78d0a0d 0x1dac3b382950f76)) (q (w 0x3c00c85b70b7e 0x32c442f434f802a 0x18841ba8295083e 0x1ef42ef870d0c46) (w 0x1be4331876b0fa2 0x1dfc23e876d047a 0x540078019069e 0x1be4157434f8352))) (q (q (w 0x5400780190eda 0x1dfc23e834f0352 0xabe441834f0b3e 0x22440a588610f11) (w 0x3c00c85fb055e 0xe8c42a42af802a 0x141e098876a869f 0x1a62386c47d10e5)) (q (w 0x25c43bfc467093a 0x32a443187cb10ba 0x1db411e8cad0bbe 0xecc23e876b0ece) (w 0x165c2ce85b70b7e 0xd3c43b814b1122 0x6bc0d58883055e 0x6ae00a800f0032))))) (q (q (q (q (w 0xaec317873d0a0d 0x6406580ef0f8a 0x1e3a157c015001e 0x6a40d6836b05ba) (w 0x6b60078019002a 0x177c63c820f0d31 0x6b43e287eb0ed6 0x2a0c3ce8971055e)) (q (w 0x1db411e87d50f96 0x6a42cf847d0cc6 0x3c00c814b1122 0x17543e2420f802a) (w 0x1d9c34a862f035a 0x37b4233807d093a 0x1dac229823d08e2 0x1f2c4b887d51506))) (q (q (w 0x6a44b582d50cc6 0x22440d5857f035e 0x3c00c80150296 0x1e3c1708a12835b) (w 0x3c00c81b910be 0xdd45e942af802a 0x198c3e5879d035a 0x6a44b5876b05aa)) (q (w 0x22440d5857f035e 0x5400780190296 0xb020d6c70d041e 0x198c3ea8a83055e) (w 0x25ac3e2876b05aa 0x11f43b6823d10ba 0x6a410781ad0196 0x22440d5857f035e)))) (q (q (q (w 0x5400780190296 0x156c3bf41a98462 0x21b43c441ab86ea 0x5400c800f0352) (w 0x5626a8a28801f 0x29420d4c5a50ad1 0x1b6c4fa41ad8bfa 0x161c1cd8584835f)) (q (w 0x8c62688466841f 0x2b742cb8d1905f1 0x188a11ec64f0b6a 0x16842fe86770e1e) (w 0x17f411b42af8bbe 0x129434a42d58b4e 0xaa432c8bb0869f 0x165413d86168737))) (q (q (w 0x255454645078b32 0x2a322adc59f0b5a 0x156e2d6855b0cba 0x7418c87dd0e79) (w 0x1db466e80cb19ee 0x2e840658b0a8b2b 0x1dac2ef81b906f2 0x1db454189710b2a)) (q (w 0x32a423e87d50f96 0x306c1b8836d0b66 0xf541e583cf10c2 0x193c4aa4379801e) (w 0x32b454685958b82 0xf541b9837911ce 0x3c1e583cf06da 0x32b43b543798d1a))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc67a83688b3b 0x21841b8836d06f2 0x3c1ea83cb079e 0x10a414b862886f3) (w 0x1dcc2ca859c8b4b 0x21841b6837306d2 0x3c1ea83cb079e 0x1a4431582808b3b)) (q (w 0x16bc0dc8743157a 0x1a342ca876b0bbe 0x31bc06583cb06e6 0xdc43288465093a) (w 0xa062ce800f06da 0xa8c3c7869b1c85 0x17044a8469186e6 0x743488539151a))) (q (q (w 0x1194140877309ba 0xdb41b9859d0ca2 0x1b7c0fe82b506e2 0xf541e583cf06f2) (w 0x11fc47f4281801e 0x306c1bc86df0502 0xf2c1e783d510c2 0x12f458b4281801e)) (q (w 0x1a6431081bd0cf2 0x1ef46558bf30262 0x1f2c3e8879d12e2 0xde633183190bbe) (w 0x7420f85bf0f6a 0x1f44be83bd0782 0x195c47f87730b5a 0x35fc3b584650ca2)))) (q (q (q (w 0xdc41b7836d06c6 0x14e61408767001e 0x7418c853d0d31 0x1b7a2cec49d09a2) (w 0x16b42ef859d08fe 0x195c47f876b0ee6 0x218460d86510cb6 0x3c1e583cf07aa)) (q (w 0x1ec21d459d8a72 0xf4a03dc3bb0782 0x1ec2e388ff0296 0x218460d836f06da) (w 0x3c1e583cf07aa 0x1ee29c82810ece 0x171c3b5837911fd 0xf0420f859f0b8a))) (q (q (w 0x1dcc00e807d077a 0x11ac03d8cf509a2 0xdc41b7836d06c6 0x167429c82810ece) (w 0x1f41e0407b801e 0x1ec3da85bf06c7 0x1d9c007836f06da 0x11f460d407b8502)) (q (w 0xf2c1e783d510c2 0x1ee03d876d001e 0x1ec47385c706c5 0xdbc1b682810ece) (w 0x3c1e583cf07aa 0xdbc1b6836280f7 0x1db2140c00f0b8e 0x156c10b836395da))))) (q (q (q (q (w 0xdcc14088ff0296 0x218460d837106da 0x3c1e583cf07aa 0xd8a0a5c07b0f8a) (w 0x306c03d87c508fa 0xf3c1e5837110c2 0xa0600783d506da 0x2e5c3e3841f1b99)) (q (w 0xd4436f87671c26 0xdb42ca8c2d0d16 0xb7c154864b0296 0xf3c1ea807b0f8a) (w 0x3c1b783710796 0x2af43f187bd06e6 0x1e3c154864b0cea 0x239c2ca876b0bbe))) (q (q (w 0xdc41b683730502 0x3c1e583cf07aa 0xa06346807b0f8a 0xba461683510d15) (w 0x1a342ca807b0f8a 0xf540a5836d06e6 0x1e3a1b1c00f0796 0x12b436f836319de)) (q (w 0xdb41b984650eda 0xf2c1e783d506e2 0x127403d87c5001e 0x11943b643638502) (w 0x12741b188ff08fa 0x306c1b8836d0502 0xf2c1e783d510c2 0x2bb41b44281801e)))) (q (q (q (w 0xdc41b682810ee6 0xf2c1e783d510c2 0xa0603d87c5001e 0x197c47f847d0ed9) (w 0x218460d82810ca6 0x3c1ea83cb079e 0x141a140c07b0f8a 0x1ed42ca8c430736)) (q (w 0x16bc2d488e7151a 0x1d9c140859f0b66 0xdcc03d87c50296 0xf3c1b7836d07aa) (w 0x1ee00783710796 0x2bba0a5c5f90af5 0x31044f5428184b2 0x12f425483070636))) (q (q (w 0xd8e0bd8a0c860f 0xefa095c6d10255 0x9741f781d50062 0x31521b9c9550ae6) (w 0x1892197c32f0c06 0xde62ef8abd131a 0x4c21dfc0ed08d5 0x19dc5338a6b060e)) (q (w 0x25fc3e589710bbe 0xc1e3e887bd0f92 0xf4e06d80eb0f11 0x12a607e81070f11) (w 0x2fba25ec0ef193d 0x1ea29cc5530056 0x2cd400d855b8022 0x153c285859d8866)))))) (q (q (q (q (q (w 0x1886369854b0346 0x290a032c065013d 0x312204fc6991336 0x3652348c5bb073e) (w 0x2a9c2ea469b92e2 0x2b1a2eaca0112e2 0x280434d470d830e 0xa4c0bd83608d37)) (q (w 0x10c421b84f68e1f 0x15ae2b58a728e7b 0x19041f98c770cd1 0x195c234846712f2) (w 0x190c34e82c887e7 0x14a420e469d8cb2 0x184c5e08df500a6 0xedc1d984c7002e))) (q (q (w 0x1abc65a86bb1cc2 0x8bc193825d152a 0x2b2c6998c95007e 0x315c60a8e5d0d3a) (w 0x1b621d9c2e90ca2 0x19244cb83b78a86 0xecc1748c97097a 0xedc57d441d9cba)) (q (w 0xecc1748651193a 0xb0e20e82c31cba 0x11243c383b71931 0xba416181d319ba) (w 0x19ba161ce5d0766 0x9641618467192a 0xb0e1748651083a 0x27a416185c71841)))) (q (q (q (w 0x3872161c8cb1232 0xb0c4ad43b38ab2 0xede186869a8587 0x338a20ec03f0ab9) (w 0x2ac30d455d870a 0x238a055c52f033a 0x33402280ab0206 0x1c8c16082010412)) (q (w 0x290c3a787511402 0x1b6426e883b0616 0x5d400f852f052a 0x4b45578ad90b3e) (w 0x6c40768031083a 0x8062ae8cdc8157 0x22c405583b303b1 0x2ae5688aaf056a))) (q (q (w 0x3b40188b4d0839 0x390c1728a3503b3 0x2ac49b865111c6 0xece14a87a68157) (w 0x4b2055c0ab12b5 0x6446fa80ed0062 0x2ac698895a8abb 0x184e31781308157)) (q (w 0x1e8454187e30572 0x186e2ef8cab0f4a 0xf1234ec44518dd 0x2ac161474387da) (w 0x2e1433140ab9232 0x73465488b08587 0x127434d87cb0586 0x238a3b5c1b1083a))))) (q (q (q (q (w 0x35343c3877f822e 0x1e3648c8b810076 0x238c08b80bd0f0d 0x136c26480108f0f) (w 0x198c1db87ca8f1f 0xea61d48ae2876f 0x107426684c10021 0xfe01f8bc08f4f)) (q (w 0x127432b888512b9 0xec20e87b588d6 0x119a3ddc4450362 0x6c43dd87870f6a) (w 0xfc5c28943088a 0xfe48c80ab0f1a 0x1e1e05e80c102ad 0x1a620a0c4930281))) (q (q (w 0x328218dc31b0bce 0x294c40b449389a2 0x73416143498692 0xd243a88a17146a) (w 0x11fc49b80ab1232 0x24a4017895d0626 0xb0e0558919007e 0x38c41a4c2950ff9)) (q (w 0x11fc49b478d9162 0x2574189878c8f6b 0xfc49482c3005e 0x198a161c0ab1232) (w 0xccc6d9478d976a 0x1ed626887b48f77 0x23bc47147c79252 0x1f1e3e3889512fa)))) (q (q (q (w 0x724465830d0ed5 0x24a4017895d0f8e 0x20ec0558919007e 0x65c140476b8586) (w 0x11fc49b84d10926 0x20ec3b5828181d2 0x246401f89290586 0xa0449442c38156)) (q (w 0xa060558919007e 0x2c412880370125 0x13dc39e80a3016e 0x37d2249c4cd0982) (w 0x1e4249c493083a 0x61440b885b126e 0xa0441d818102f2 0xa0616181751232))) (q (q (w 0x216c49b80770925 0x6040bc8185102e 0x205a249c1751076 0x34fc112885b02f6) (w 0x82c10a82e71bea 0x11fc09689370436 0x82e24980e902ea 0x5660ac8ac102bd)) (q (w 0x82c01b81c9038a 0x124c0748175005e 0x216a105c4930f6a 0x61c0bd89370aba) (w 0x82c10c8077102e 0x2ac48c82c30502 0xd8201fc03f1252 0x1eca055c3130302))))))) (q (q (q (q (q (q (w 0x19ba105c64f0aaa 0x14743f8421585be 0x1f8c30982be8433 0x32ac3d287a11506) (w 0x2c5c57b421b8bbe 0x1a645f98679096e 0x16842a985df0262 0x89c02b826e844b)) (q (w 0xafe1c383be8503 0x11a2161c0e91075 0x1d3c38642e78992 0x18ac34743bf8d36) (w 0x337432285788927 0x8c227bc3850b82 0x13442a4423181d2 0x112407184688a3b))) (q (q (w 0xd4448c455d8cbe 0xd4449a468f9216 0x315c4ae470d8d2e 0x1a3e347870d126e) (w 0x2fac23585431abd 0x3b406e89308e7b 0xcc5c7476b98ae 0x8c464c812d08d2)) (q (w 0x252a019c19709a2 0x42c4938b4515e6 0x1a3c43788af052a 0x21640bc852f08a6) (w 0x1dac01988390206 0x33cc62b889111c2 0x150c1dc812c8d1f 0x119a1dcc46915da)))) (q (q (q (w 0xdac64c8c950a86 0x19242248371152a 0x21d439e43b98772 0x397455783b903b2) (w 0x1a3c46489e519e6 0x76662b889108a6 0x20e443780d31535 0x1a3e0bd8d068773)) (q (w 0xd4431b8a3b0ba5 0x1cf628886d3082e 0x13923b5cb8d013d 0x35ba3d9c3c907a2) (w 0xe7400847b58b82 0x103c348439d94b2 0x18fe31f85070792 0x123420683ed1b0d))) (q (q (w 0x1fae36086d88f8f 0x127425a89cd08d1 0x40c421485588a6 0x22fc2b488c090db) (w 0x13a446585c10b76 0x225c0c8854d144a 0x2324338859f042e 0x21de08288bb043a)) (q (w 0x20045bb829706f1 0x170421c85bb117e 0x85c44b8677083e 0x87446486710b3e) (w 0xde643b81051176 0xa542628b8d15bd 0x2b9c20783331b0e 0x18dc1f685df0d8a))))) (q (q (q (q (w 0x31ec1a8854b117e 0x107c1bc88cb0a32 0x87444b88c910ee 0x19c42cf8191042e) (w 0x22e210bc1051176 0x85e523821715b2 0x333a1bcc7251165 0x22ca43bc3cd09aa)) (q (w 0x125c6c3487f9c4e 0x23c09686650346 0x65c0af815b005a 0x107c348402d81ca) (w 0x13542628b1f1b0e 0xbf45c6802d093a 0xa544ec85df0ca2 0xb61bc88bf0b5e))) (q (q (w 0x25fc45d8b6b1085 0x22cc3ed810b0206 0x177c016808f8d26 0x276433b8379117e) (w 0x56e08588b2805b 0x66c09644979176 0xa6411588010076 0x23a332c0710506)) (q (w 0x32ca047c6770bbe 0x268c0478b8d032e 0x22fc330802d112e 0xb643f89d906f2) (w 0x23e3698a470ce1 0x2d9a016c02d1196 0x1eec71346918532 0x77414a88b31456)))) (q (q (q (w 0x22fc2d0821f167e 0x6c457f47bb86f2 0x225c0388665044e 0x87c59f81dd0f76) (w 0x291c5bb85df0b42 0xde445f808f1196 0x31a2016c02d1182 0xb601688c913b2)) (q (w 0x23e464887d1165 0x2eaa17ac12305e9 0x199600680e510ee 0x29323ddca870155) (w 0x5d43b5487f867a 0x1b4c10b88429107 0xabc04f88cb02f2 0x22fc2ef8295171a))) (q (q (w 0x366c442c82106f2 0x225c039849d0016 0xb42dd88c10b8e 0xbd457a4889811e) (w 0x221410b81970cca 0x230444482e50cce 0x12742e385bb112e 0x220a10bc08f005a)) (q (w 0x19960cb88210976 0x152c41086671609 0x15a455e84e90976 0x232c33b8b770176) (w 0x22e42ef86650c42 0x16ec64188971182 0x23c016859f0b8e 0x7a410b8379117e)))))) (q (q (q (q (q (w 0x23e3018dfc805b 0x312a10bc29306c5 0x1f121bcc40f0b76 0x223a2b4c10901fe) (w 0x34140f44665843e 0xe343a18c828ccf 0x347c37784131b0e 0x4943338645088e)) (q (w 0xb445e8aaf1c4e 0x7a60f486511722 0x199e20a899d0f65 0xeba0f4c5bb03d1) (w 0x10a41de88010cce 0x1cc00588bd083e 0x10bc6fd899c8ccf 0x291c096474380e6))) (q (q (w 0x6c402081511107 0xa5c31487b91742 0x16843d987431002 0x12742ef802d0d1a) (w 0xebc385415180e6 0x199c0a88d870e17 0x2304016800b00e6 0x5f461c41518d1a)) (q (w 0x361c2178801052e 0x13d41de841f07da 0x1ec4218059009a 0x127422f815106aa) (w 0x7a446085a11176 0x11242ef802d117a 0x23bc4594151888e 0x225c0a884671906)))) (q (q (q (w 0x546328886319e6 0x2e340ca85f71105 0x1f8c70986991002 0x2fd43ce87a10f72) (w 0x544637885506ea 0x7a446085a10ca2 0x5462ef802d117a 0x1a5a0b3cad502cd)) (q (w 0x225a1aac8c9148e 0x27645bb85db19e6 0x22ca2edc3551196 0x29442fd859b05a6) (w 0x199c14a89a28ccf 0x176c2dd83a315e6 0x114c0a289d90cc2 0x176e1aa88cb1192))) (q (q (w 0x114c46481050289 0x22f20a2c5db1086 0x5160a285db805a 0x2e4a333c33d10d9) (w 0x1eac447839500de 0x10a44008c8f0fde 0x22fc33387e9083e 0x22cc4ec866f0b82)) (q (w 0x23042fe85a909e6 0x291c62b88bd0fae 0xa540a288b91192 0x199e1aa88cb112e) (w 0xa5408a8a511085 0x199c45d88b3112e 0x315c3eb88bd16ee 0xd5446588c9148e))))) (q (q (q (q (w 0x33ca08ac1451172 0x1f1208ac11513b2 0x1f120a2c117021e 0xcf42274355988e) (w 0x396c1228caa8ccf 0x16845fa42458bc6 0x1f163288d008f57 0x19ba3f7c5151b0d)) (q (w 0x19c2441c6ef0c72 0x32406348858b76 0x20845c68922818f 0x22265a782ce8193) (w 0x2f941d187c70775 0x167c1c28d43069a 0x222e64185688f8f 0x299a3e3c7c71705))) (q (q (w 0x2dac465488d8a7a 0x239e23e88ba912b 0x23a62168ae51b0d 0xfb4260842d1b0d) (w 0x248e23f849691d7 0x23ae49188eb1179 0x22e4498c47d092d 0x25d435848eb91d6)) (q (w 0x254601688c69277 0x23ac4b5c5db118d 0x103c205893a92db 0x22fc2ef8b969277) (w 0x45420f859f0b82 0x22fa4bac8eb118e 0x1384074872502a2 0x1a341f683d10f66)))) (q (q (q (w 0x11c44b6852f022a 0x54647588c71166 0x225c3f187bd12e9 0x2e343788d2f0d32) (w 0x22fc2ef8e4d09c6 0xfb424e843b0e4a 0x4544b6852f0d1a 0x291c0a888eb118e)) (q (w 0x54647588c71166 0x33741c286450b29 0x5460a8849689c3 0x352a271c2991af5) (w 0x16562fe8a1f12fe 0x1f32475c53d16b1 0x1a64421861f09f2 0xa344b88795020a))) (q (q (w 0x198c3fe87cb0fa6 0x12d40c2847f1176 0x210a30fc313116a 0x1b9c082828d19aa) (w 0x25c4461831b17be 0xc4c3e386630f96 0xc6c24e888a8637 0x114c30f84830f0a)) (q (w 0x232a18dc7c708e2 0x136c5338d871786 0x177c445849d0992 0x20844e68b81117e) (w 0x25c422284530636 0xc6e3e386630f96 0x1662241c2831b41 0xe8c2aa85b704f6)))))))) (q (q (q (q (q (q (w 0x20fa308c6110c2e 0x1a3408a88c70216 0x1cc645461f9166 0x1f1e1ce83bc8f0b) (w 0x365a3e6c0ed16c5 0x5ac3dc488b81da 0x231c1c3869c82d7 0x232418d856901da)) (q (w 0x187c464431b8c3e 0x347405e836e8ad3 0x13346c345cb8b96 0x119405f849a8d3b) (w 0x25b63438d28817f 0x292a4bac65108c9 0x1a043648a5b04fa 0x32bc2e587fa92f3))) (q (q (w 0x6642a445cb888a 0x1a76260869c8333 0x2cc05b81950125 0x1e744b88a84931b) (w 0x185e13e8616932b 0x17f42d0816b0c45 0x34072887682d7 0x27544474877832e)) (q (w 0xfa439b49a99c2e 0x1a4c34a85011a6e 0x1f9c62d8c550d72 0x19dc39c8a8312fe) (w 0x41c07e876c8e6f 0xbcc12982708e73 0x29d4317831684a7 0x1f2c4b887d51506)))) (q (q (q (w 0x8e011837a84e3 0x251c47085591809 0x2e6a18bc0ef056a 0xc5c47080270552) (w 0x197c50d8a4305fa 0xcd43734317915e 0xbc47246e78672 0xe9c45549479202)) (q (w 0x271630b8596936b 0xb4e15482d30591 0x3143258a710221 0x6432e85550552) (w 0xb4a4eac2330472 0x192c17b89d5017a 0x19741548555018a 0xbde189882885a7))) (q (q (w 0x15d412f80db0599 0x15540f88241039e 0xb4c00c865d0552 0x15d412f82cc93ab) (w 0x6a4ebc65d039e 0x24924f2ca630d06 0x258c48a893308f6 0x2f244aa83b10a8e)) (q (w 0x1a2c24883cd092a 0x31432589e50dae 0x183459b82df021e 0x104c05e89d70482) (w 0xb4c4ea85990b2e 0xaa42aa80130032 0x15544da40198cba 0x1db410e8788818b))))) (q (q (q (q (w 0x2492169c019018a 0x345c16942df92c6 0x345c1b742d38aaa 0x15d44da8c068763) (w 0x11441e685f912aa 0xaa42aa8a710c96 0xb4e16980190cba 0x15e401e89b506d9)) (q (w 0xaa42aa81cf13ae 0x141a228c0190cba 0x1554062836f079e 0x345c22882d30032) (w 0x1641d840c58aaa 0x155406281f10b32 0xdb2062c00f0032 0x1ea169c5791382))) (q (q (w 0x26d432e82d303a6 0x31400780190aaa 0xb4e1d688aa818b 0xb342ba83210bf1) (w 0xdb401e8c07071e 0x2182190c65d0aaa 0x904190857903a6 0x16643a581f108a2)) (q (w 0xb4c00c865d0552 0x3141d18555018a 0x31621b8e508033 0x22c200cc5b70031) (w 0x136435741f196d6 0xc860bc8a4285a7 0x22821b6c5031675 0x23e21c7c89f043a)))) (q (q (q (w 0x213a0e7c65d039e 0x15ca1d6c80b02f6 0x239c46343b18fe2 0x196c1d844519172) (w 0x245410e89248763 0x7d41d58ce68923 0xeae369834483eb 0x125621f84a51b7d)) (q (w 0x25fc3ea87570c31 0xc3433b8aa50f92 0x1bc2283c7cb12e2 0x3b41e745998b76) (w 0x13346c443cf81ba 0x11fc451460d8982 0x1a2e656893e8c33 0x1d2e06e80ed00f5))) (q (q (w 0x191c2b983f512a9 0x3424366476d870a 0x1a4a3f8c6750c56 0x92618883590492) (w 0x38e2004c64d0011 0x133c37a46938b4e 0x22ae2678d608deb 0x390a3a0c5b90e81)) (q (w 0x42c25448e78ca2 0x23e632f89f08953 0xaca095c50b0255 0x195453142b3832a) (w 0x4be32e812e9383 0x15aa0ecc65103b1 0x194427b456b8daa 0x24ee28f893a89ef)))))) (q (q (q (q (w 0x118a169c65705a5 0x17342f644638d9e 0x23a621988e88bdb 0x191a11ec5550479) (w 0xc4c3dd46478cb6 0x25de01e89768f77 0x20a183c5ad060d 0x28040d2408382ee)) (q (w 0x5c65ee8170834b 0x2a2127c5d1049d 0x275605c80b104e6 0x7b45be8daf1705) (w 0x25024ebc07d0b3e 0x22ba4f2c94b0b46 0x9640af49e78b66 0x56212cc84702b2))) (q (q (w 0xd0a3aac3f90eaa 0x8bc5974847801e 0x183c63083ba93df 0x183e2dd86ef073e) (w 0x1bbe26b832902bd 0x1efa4f8c6771579 0x26c2501c0ff0212 0x348a4d8c5550b6e)) (q (w 0x1b5c0d14a13898a 0x28560708d468347 0x288610e802f121d 0xa7a511c10b11b1) (w 0xdb211cc2330472 0xbc44f429f867a 0x27646b1436d915e 0x239c4704a29822a)))) (q (w 0xb9439e86709457 0x238239ec6d311c2 0xe544d44a358216 0x25746aa88591612) (w 0x2b146f085450322 0x250451a8ab71572 0x28de45785c70c9e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51177427936563469212387987540404125700),(3,631419546256306113692793381026),(4,139104664338552),(7,163),(8,119860593524869),(10,1013431975707672733),(11,119860593524871),(12,127008962437301),(13,119860593524883),(14,702641815212294172),(16,10920940892388331790341),(17,1459212463857246217),(19,138550881722492),(20,3099395315889445421062),(21,13208337187768711503919),(22,136904298627124),(23,139102516093015),(25,73752776990693435527897236),(31,139649050722388),(36,68916926115772029073621128),(39,33249260523574189116170278),(40,127557309071495),(46,3984960646213588557860),(50,7674566198024459092103),(53,139654620708927),(55,959381083127947397),(58,8523224517305122979973),(61,9798992004),(65,386578382959305066761281567924922548912145),(71,21104030009140724628202379155176013868),(74,47522051017481406482645614444041871364),(76,1148554809681158351),(77,572010483016966175),(78,370272078236985594391291418254612587675654),(79,4612172457768705663008),(83,11363748326797423681556),(85,1441220603456757777),(87,57128128270896396512624776),(90,13208422760010325221414),(93,14056914439506230026281),(95,340322912878049595222002457726033773895814),(98,68009641311112967805321352),(99,345768760423008260602903235024471647821979),(100,445705566861932880661892694033),(111,9002857885867424587923),(134,1116993323573215352),(136,9371990951566763212966),(138,136901278269492),(140,139104932896993),(148,67),(149,140204712927451),(151,8707894651364685815941),(152,1711436586065633340),(155,136903426236500),(156,66498779238544706425299091),(158,9224371956933029240979),(159,4464580469338767859729),(160,995397782834733202),(162,968374537279275060),(165,623995532724454862366916837540),(166,123709488251087),(168,121510062096436),(170,1441185969176043549),(172,623988277361513036796581281932),(173,14429880372),(179,3189150858733464753756798055739965689267740701),(180,136348301197342),(181,4685959440113609506864),(183,8228238736214193242252),(184,119697677108564913964826656),(185,945894393560854487196821340198),(197,515036255277603405470345863208),(204,8302034753246813462673),(207,175928370511889),(208,9445881507354093740192),(209,76776087821558519619510432),(210,8458022326779394266463513256206342),(211,1121530463204597929),(212,4686036001307275018281),(213,940898810617582739228304310309),(214,572013784034836511),(215,5152358512554417100080252578398412),(223,6247244631740855176926266120110086),(224,10773348923201055662084),(231,9335083949869669720237),(234,810742502202318980),(235,1026915284316102788),(236,1121520016569073788),(237,9482761497894420971616),(241,32038674249289998237229062),(242,1324114368627269638),(244,9187518997331348455476),(248,115461787475859993350438943),(249,30528955852337957577236509),(250,9408879933364500881543),(251,819750800968704134),(252,1035923583082487942),(253,1035927981732978822),(255,113945944516668457394937897),(256,70126147105799939059515524),(257,1148541614467727558),(258,1013430876330262687),(261,1121523316177797284),(262,1445725307562344510),(263,886463599641382996314285588558),(264,92368775708712),(265,1711437685778645052),(266,1121530463204597941),(267,4686035992507154948113),(268,69219231389185426411004063),(269,37782732347132897147518996),(270,16979255381),(271,1616862093603823717),(274,517249968996598882531010133037418612621350),(278,307041168527758110209454997532),(280,123709353918621),(282,1441205211233591313),(283,4686036011203483729982),(284,12550807720),(285,15237582618668393226302),(286,9187519006130461589670),(287,17614319690372888063741565640026431525),(288,102266259734690),(289,9150413810862975590520),(290,111234310058350045316292653),(291,2150158270771006118243477641109550),(292,14020966716627682312237),(295,63477857651016838702289960075111202847),(297,105016045478050),(300,623988277361495025147052269716),(305,1387177408666705956),(307,1121522763334205540),(308,32040297639339025064321033),(310,136901010202788),(311,574473698252265855907775185030),(312,1697925782552551465),(316,572010482547023901),(319,16040902799),(320,70126183868684796863742088),(322,1441221702901375008),(323,1783483730783207455),(325,175925014814737),(327,9408979024647776305248),(335,4685968438513214160927),(336,1302660),(343,4686036001307274739760),(344,9224471039422963835027),(345,990895282651799685),(347,8486529217774857560160),(350,314470321581096005162735452204),(351,134154714497157),(353,1144031413340717084),(354,846777897163456660),(355,16644079736),(359,1720444885033271358),(361,9335178530960543686844),(362,572025880273805374),(367,1117015867253227606),(371,9002997513400737833108),(376,130870721258093759498174490),(378,1153045214095073465),(379,954848891298807869),(380,139654017376430),(381,1616862093402497118),(387,933445177628180504013431128093),(394,1153061707440578720),(395,623986161778204165150809587744),(397,118211795648564),(398,936862535100989575),(399,851279847053607069),(400,1441184868859109405),(401,126459139006569),(405,1139536064345972893),(406,2150173131189928875084353894891550),(407,115465993148861215547187248),(416,7748667831708851914846762539794462),(417,1148522920622260386),(418,140754199961781),(420,544992733543342112),(422,1035926878462746676),(423,14020088513048997437500),(424,1148554810553540792),(426,70125372274994847371280436),(427,8458398706495535807934369781587988),(433,4686035992507624710161),(434,9482639878714182238344),(435,886427939502828090350543626338),(436,9335034403677772824780),(437,959367887847833764),(438,6198664521646495924264),(439,896305396087570564),(440,950348591616016516),(441,41875631349641538574462892408747393189),(444,1121527714492850367),(445,1459212463857246212),(446,77380661434346622716108958),(449,1657384043480211504),(455,1139528367697362984),(456,32702281216349055355289074454683630260444836544516),(457,33249444991014926211686420),(461,9408979012556504359093),(462,981902929958592674),(468,1040455223410835663),(469,1148554809278128309),(470,1008893187614048289),(471,1035945575865442438),(472,71335183677961896652873934),(473,1441220604396478505),(474,8781690632659889864870),(475,4612231011163078828068),(476,5111553495800447974160330494746672),(479,309514329666941878162277302289),(483,15053020595190753755202),(485,923326993851793540),(487,959380530956247174),(489,963869836059918422),(490,986377388634980484),(491,1148557008301383839),(492,65894242622850078675615876),(495,13909408048608015351885),(498,257522056057331805708100116512),(501,1076480171736342663),(504,6004321182859828911059495989575689),(505,9445872513348978516116),(508,16913375373),(512,1148557008301646014),(516,77380587606841232384024780),(523,77078208514932941027475639),(526,120960574595205),(531,210560637960224),(538,981899629007347752),(549,13909390027611966144560),(551,4686036001304657395744),(552,1117010369560608820),(561,77078356174431381488050338),(563,120960574849172),(566,1008906930368544831),(567,1130537661654278292),(577,6530719425773290381341),(578,4685936921015491215398),(580,1711436585126060123),(581,126035018123768025208995866),(583,623989487504961895271482228884),(584,1139547059529613432),(585,107599010185720359486521405),(586,15385147559110341468186),(587,12080300084),(588,9445746393866841620625),(596,12282003542),(604,876630),(606,959370087072440498),(607,2150173130585465956269840052797468),(624,9298280535365206507668),(625,572023680109109265),(627,959375034069352613),(629,119687567288493311217205314),(630,122408425186410819356295234),(632,1878069769794920477),(635,1121522215592165524),(636,106389051208812818512216095),(638,2576128491667288936085707345477676),(643,1697926886896156725),(651,8302025738897511932049),(654,8302034749398522790045),(658,9408879922918536241297),(659,1008928926440464542),(660,1144037465621446814),(661,208915598762037),(665,9445854466512459849894),(668,108210667240147478122979360),(670,25569468520),(683,15436906723),(685,981897982155833478),(686,120960574726291),(690,1153060607929049303),(691,2576175536713622981926657091674158),(692,12080611380),(693,1139547610023633044),(699,1062977070777794724),(702,5172588922931881048809895034667170),(708,8560329682331811217570),(710,8560320698775479427205),(711,4686036001304657494057),(712,1098996520874180756),(713,1720444884831887391),(714,15237582619218283118654),(716,136904701550775),(718,123709689569486),(722,13577290084191100542993),(741,9187478468785342161058),(743,202317321011280),(744,1603340298196131876),(745,134705074331846),(746,126035128835757662777286697),(747,1711436585125773371),(748,11363649242107258052628),(749,136901278040116),(756,114861087508177387602452557),(757,114861087508177387602190381),(758,37480722248663321169739820),(760,13208337187768913027151),(763,98965240840208),(764,138554371571884),(771,7748194942240954539450896461873196),(774,8302030245798761267240),(775,76775977064533432580210785),(776,1144045712361316558),(777,1711436584656011315),(778,4058770141607283441705),(779,139654017433791),(780,1008898683628609576),(781,4612149944718371233828),(783,16980017204),(784,1148554809278431392),(790,136904567087273),(793,13577366648683569217577),(794,15385134050510213890067),(799,628948804149573897389529006278),(803,70126147137343280272277672),(818,572025879065829446),(819,4686036001303717740575),(821,71939646596776408078729384),(822,1139533859148005463),(825,139104932864169),(829,4612240021110173220910),(831,1720444882952609823),(834,9445881522747927412910),(836,9408969982265559056532),(837,9150611950002508308521),(839,1441185968370737169),(840,38388006850629058762629137),(841,126455112474729),(843,140204713124024),(845,15385147558008749203492),(846,8302030245798761365556),(848,66498779238544706290983045),(854,1153060608667254972),(856,1148536116574019782),(861,117111747141780),(869,911216960888168195677751754797),(879,1008926177124515936),(880,1121531005711491109),(881,1787965337157812228),(882,9187541525778134745284),(883,1751958533391613983),(884,1148557008503054549),(885,4686036001304657494064),(886,15385147558008749203476),(887,76472859940697968619978892),(888,136904768659639),(889,8191322731717166416004),(890,1139534415615606868),(892,127008962683044),(894,262474421489161483201370275844),(895,3318031),(896,3481873),(897,3547409),(899,11363649242107862130708),(900,3318043),(901,569519219118942952499522371718),(902,9408961008051854213216),(903,1441184868859109393),(904,3514653),(905,3547421),(906,3383583),(907,3547423),(908,3252517),(909,9335169515514951745656),(910,3252519),(911,1044958822367002760),(913,3449129),(914,16711983287),(915,3547433),(916,1769972931565568044),(917,128452353101016640017170444),(918,1783483730447679532),(919,14352044320389790793794),(920,1819512527466643500),(921,1842030525603495980),(922,139102583947446),(923,6267579042081335271672296522612780),(924,116560514547796),(925,9371909852130196578344),(926,9408974521602267603068),(928,1040457422299537541),(929,932352885542494341),(930,124826092304153396034289690),(931,9003002017000365400221),(933,14295408774),(938,76171071383303461140668564),(939,3547457),(940,3252549),(941,1747442840008957956),(942,73751264213560902250299453),(943,3252551),(945,16644300920),(946,1013406683718885509),(947,756685010740740136),(948,14610298737421724516418),(949,54407417829818643465445408),(950,623995532835148849703825080488),(952,116560514154526),(953,1134987379439861884),(955,1139534415614607388),(956,572025878662783007),(957,3449173),(958,38388007008281438160666684),(959,139652406239358),(960,8560320698225253294216),(961,16643981342),(962,116009349562505),(963,846764701413171340),(964,963850593599782998),(965,8707908163811694452869),(966,4464580466589988847624),(967,995412629462950021),(970,3514721),(971,3514709),(974,3416421),(975,3449189),(976,3481957),(977,36573843204823186508324881),(979,1013427027972497541),(981,1603340847884836932),(982,15033171998),(983,1441221703773716511),(984,68010121088617062100770900),(985,1135030266232430748),(986,1121522215592526022),(989,4612172457767900258321),(990,3481969),(991,1008886589873487968),(993,140754200363221),(994,140754200355029),(995,65894390205809870962442376),(998,1098995421160743045),(999,1139534415078768788),(1003,136904701550776),(1004,14020628977441820868637),(1006,1387176309222187028),(1007,4685968442361035096095),(1012,38387453524886736060530736),(1013,1157563658740170975),(1015,77077323039688356548476980),(1016,886442145340542829720847048774),(1017,14130642861308592652320),(1021,1121517267924459668),(1022,544992733543399456),(1026,107598382910851808959569961),(1032,208915598770235),(1037,32946955232168386186657838),(1038,126034354072493372836585513),(1042,8449437548707872800916),(1043,4686017987454964072479),(1050,202318260559913),(1054,71637267518359673010102420),(1055,1139528365549494324),(1059,140200551833772),(1060,711649014467035166),(1066,73752334255292427660927028),(1070,99515802632276),(1072,118207298977924),(1074,1139527814586032285),(1076,138549136490620),(1077,9335065928322052685958),(1078,100617393963038),(1079,138548934582325),(1080,125908847075538),(1082,9002961468658854166676),(1083,1013422626704695429),(1084,990909030104211589),(1086,139104932864183),(1087,4686035995257209094175),(1088,139104932913336),(1089,9187550532977523359841),(1090,140754200355000),(1091,69292256807204661012440982612533911588),(1092,38388006882155357545037856),(1093,120960574365829),(1094,4686036011203349512284),(1095,1612358492500041798),(1097,959367887847751827),(1098,115461787529903188878983199),(1102,16912449622),(1109,1139532216055480416),(1115,51177427936563469212387987541813526534),(1122,1387137825308483604),(1127,5172588922933209345002986626514996),(1134,1720444882952634415),(1139,140754200207543),(1140,8523409190181498421300),(1141,4686036011203080978492),(1143,108314177585284),(1144,136350113235064),(1145,11843372695856515293204),(1147,4612068853535994019869),(1148,959370087072440467),(1149,136351723847800),(1151,1116972980930379896),(1153,563005482785480745),(1154,981901280825409620),(1155,8560329705973257527465),(1161,11363433064927097757716),(1169,98964167467060),(1176,98964167368756),(1181,1153061706769506511),(1182,138550747103356),(1187,558512880086581315),(1192,123707138703412),(1194,76171329691790631067287748),(1195,1139514621721690274),(1199,136905573720233),(1200,126456051998825),(1201,123159665344633),(1202,123159664599125),(1203,626473226892776360600414953525),(1204,37782953658532082238308398),(1205,98964100350004),(1206,9445881510103007060174),(1207,3383639),(1208,3416445),(1209,1031441426817859781),(1210,1121517267790217412),(1211,544759511011577729990475792517),(1212,77380661434358720095813794),(1213,1148557009912430812),(1214,120960574849181),(1215,3383679),(1216,3137917),(1217,4686035995259021262879),(1218,8859074590),(1219,1098995421160833157),(1220,117112082702469),(1221,138003004956805),(1222,515044718053547153251739172996),(1223,38388006945228844958449744),(1224,75566055071188231870718099),(1225,13208364209916567396422),(1226,126035128867289459990233148),(1227,120960574963893),(1228,7674732831760427630725),(1229,3121473),(1230,936835043887792261),(1231,9408979025203170083004),(1232,1148557009912398008),(1233,101712879058984),(1234,140204713124072),(1235,4464580493528829075485),(1236,4685936921015491280927),(1237,17181909161),(1238,1153022671891398696),(1239,9003074083391570215081),(1240,127008962699430),(1241,2892097),(1242,1044962122311065735),(1243,8560316187477793742984),(1244,8117526758669507674244),(1245,139104932864184),(1246,139102516822221),(1247,9445881522748867313852),(1248,1139538264443338957),(1249,9408979022453115945148),(1250,76775349875234926388306086),(1251,4686036001307274739750),(1252,18740564052032768300023828),(1253,621503028255454755554388623508),(1254,81919253839900),(1255,120960574922900),(1256,959359089606295592),(1257,756686656652083240),(1258,515045321926098099812703469702),(1259,571997213673833249249638031412),(1260,136905640345652),(1261,12987512183940916576288),(1262,100065558036532),(1263,136905573728425),(1264,1116974629257904180),(1265,139104663568468),(1266,9298194966416557285481),(1267,1134999473396588649),(1268,1143996227424780340),(1269,262470492037476332793191841836),(1270,520002634509160174334723712830690862202886),(1271,138551150108828),(1272,1711437685778587740),(1273,307042076661112988414421516332),(1274,77380587633871626778149068),(1275,1720444883556851799),(1276,11275468849),(1277,756693250768879644),(1278,12415565864),(1279,127557107761288),(1280,3416373),(1281,123159731798112),(1282,136901614174248),(1283,1153060607593439420),(1284,633902378470018916152197423266),(1285,3137857),(1286,4686035992507624718367),(1287,64382089111547529435299997),(1288,1008923424519667808),(1289,1153045214564933789),(1290,1098999269652930707),(1291,3449209),(1292,544992733677715488),(1293,21542936680),(1294,1711436585126027349),(1295,3383655),(1296,1139537157682937943),(1297,15436800102),(1298,1153061707440586911),(1299,1008908029410410536),(1300,140754199478324),(1301,1153060059783798908),(1302,1139547610023395497),(1303,14429487134),(1304,703187724824897537175839735820),(1305,1387154318989631508),(1306,16913195132),(1307,623997044472020656621305520168),(1308,3726512548006781517844),(1310,14020097521897922011165),(1311,117111746961556),(1312,1441221706256875551),(1313,175925887311904),(1314,136903560470614),(1315,16711622708),(1317,1153061709319880926),(1319,2150190453584585897409895756611588),(1320,572017632325533727),(1322,116560447152215),(1323,828750302903599237),(1327,940942028867007175288410308644),(1328,1121496924677243028),(1330,13134545706772720951337),(1332,125356540403821),(1333,13909417055807135875151),(1334,103915929854108),(1337,9445872501804441968788),(1338,208915598884909),(1339,1711436586065240109),(1340,175933739204640),(1341,4464580469339237646365),(1342,14020088513049064480837),(1343,9002857885867559002276),(1344,1031427681043259561),(1345,3547445),(1348,13614134027244725207072),(1351,1333121018595975206),(1353,4686017987455769378847),(1354,9002839869819446468756),(1356,9408979025202096079020),(1357,38386863039906499495591956),(1359,3481897),(1360,1153061709319880894),(1361,819740900598718549),(1362,1711436586065690677),(1364,125906363785349),(1365,15790975927630359339028),(1366,7674566190327676371077),(1367,136904768659640),(1369,139102516822173),(1370,1134986279256465449),(1371,1135044007711178792),(1372,140754200363177),(1373,1720444884832018526),(1374,1711436586065633372),(1375,136904768659625),(1377,101166412464276),(1378,136900540366996),(1380,210015244632123),(1381,16712007861),(1382,623995531322313148935049543828),(1383,38388006945228844958466096),(1385,120960574455877),(1386,2150128559605231334346751075393563),(1387,136904567095465),(1389,1044962122512515238),(1392,3121509),(1394,127008694296791),(1396,1117018613951668344),(1397,828761847171096613),(1398,117112082825397),(1401,136905574113464),(1402,117659959279749),(1403,33249445004553216239992870),(1404,4686036001307274641446),(1405,9002839869819446362245),(1406,1540282755446259763),(1407,4058770141607484588068),(1408,13208440781555660283974),(1409,1153060607928934560),(1410,101165808459909),(1411,100616589312040),(1412,9372081014208897974367),(1414,136904701681848),(1415,1139511872942538909),(1416,8523251547150365376687),(1418,12819169447),(1419,33551491928950896100589612),(1420,1035944471051493460),(1421,1044962122310688903),(1422,959359089606967336),(1424,1022420481855627428),(1425,1022418282630906004),(1426,118211795779765),(1427,633901773896676366566932840608),(1428,1071984270166843558),(1429,8117526759769019416708),(1430,14020088513048594579485),(1432,14020088505352013185053),(1433,1139511872942481555),(1434,123709689569415),(1435,1076461478293684399),(1436,77380661434325732129390767),(1438,38387195225416114324766752),(1440,1044962121102721159),(1442,38387195193889816616108063),(1443,13577375654783514107952),(1444,1148555358832672879),(1445,4686035992510107738141),(1448,11806488197315359408159),(1449,851279296895164548),(1450,66497856797758229383905413),(1451,68725651120160),(1452,1711437685778513980),(1453,792358703388087824163717586961),(1454,77078245444448234050519202),(1458,37782658519625305644335121),(1460,1720444885033402430),(1461,1720444885033213983),(1462,138550680191037),(1463,1135033560404377661),(1464,1153061709118423103),(1465,14093884498192089202719),(1466,125355601207437),(1468,139650191056927),(1469,544992733677486097),(1470,1044935729736646788),(1471,73751264213560905203613829),(1474,1144039658134380649),(1475,125356540371049),(1476,1135032458745421929),(1477,1026937271394050132),(1478,98966516506685),(1480,136905574113449),(1481,100617394618420),(1482,1697916440126554160),(1483,1657384043480219689),(1485,9002857885867424759941),(1486,30527664611779644701933609),(1488,126035128867289459990429732),(1490,1153061709319749822),(1491,1148557009174143198),(1492,10921224649951651635236),(1494,15053020599039849799746),(1495,202317321011248),(1499,136354743525417),(1500,130307430523052),(1501,77078171589914098054824056),(1502,125908377272489),(1505,140202162667727),(1506,954862087519248519),(1507,13208440771110232670278),(1509,8228216247351033626654),(1510,1044962121035686024),(1512,1067476821644779680),(1513,13134644787616139747396),(1514,1603420021110669379),(1515,1711437685778587708),(1516,114857251049340193007632444),(1517,126035128849273411945013284),(1518,208915598762076),(1519,208915598639163),(1520,1711436584052023325),(1521,1720444884831576111),(1522,127008492937429),(1523,119860593524918),(1524,1139542110049312935),(1525,1098999269653364869),(1526,940942028867007175288410570820),(1528,66527702065219),(1530,13134568226422474448964),(1531,13134550210374026240036),(1532,828761847977091205),(1533,210015244607582),(1534,134702322122836),(1535,1031448573777354916),(1536,1004420926618451998),(1537,65894242622850079749456006),(1539,108312969494662),(1540,1441220604194979871),(1541,77078319285482020820205758),(1542,1148548761762906235),(1544,1135026966690889852),(1545,623995532539951397781544075412),(1546,16711590057),(1547,1135030815786934396),(1548,1720444885033345118),(1549,981902380337037398),(1550,1387155418031472669),(1551,11274993704),(1555,37782769240641937905057845),(1556,309521886043808464729033900100),(1557,1044962121573073032),(1559,4686036011203080994878),(1560,37782916823603376103587876),(1561,1139527816062607517),(1562,1135007168165814357),(1563,139102919499972),(1564,267426484136043858984283013152),(1565,118211795656837),(1567,1044949476047986823),(1568,115465993148859566548385839),(1570,8560298179126598172808),(1571,127557309087877),(1574,114362498449543),(1575,112713230590085),(1576,175926021685293),(1578,1720444885033402462),(1579,1139547610023633080),(1580,8523224525002509770911),(1583,209461126332464),(1584,139654017458350),(1585,140202431144134),(1586,100066027610165),(1590,1035950524204638342),(1591,1121513419298078868),(1592,101167217770629),(1593,92369648123944),(1594,1139534415078654100),(1597,1148554809546907832),(1598,175926021685289),(1599,14429782056),(1600,125355600846953),(1601,14765695109),(1602,828750302903672965),(1603,824251100517441576),(1604,13577290084191100600337),(1606,16711983288),(1608,1720444883556900895),(1609,7637744759774295195784),(1610,1049447026616762533),(1612,101165808386183),(1613,1035953270835585129),(1614,604183654732200676539210301572),(1617,69520245219352135872135336),(1618,1098999269787607236),(1620,25233924137),(1621,1603340847884836900),(1622,68726255165481),(1623,1121517267790217349),(1624,127557309071529),(1626,73751743860435318383739014),(1628,1715941285204647998),(1629,130857387729111),(1630,120960574529669),(1631,1013431976714305681),(1632,1013431976714281105),(1633,21542936679),(1634,38387859353233814460817437),(1635,1148557009174143191),(1636,105015575683230),(1637,1148545463832297679),(1640,1013430876867518624),(1641,262470492037476332793191866412),(1644,1031438677165801605),(1646,125908377288852),(1647,101165808377992),(1648,27918278760),(1649,70126147096801536703266948),(1652,1720444885033345086),(1656,139102516387973),(1657,16712106153),(1659,86321663098964),(1661,1607818055877165076),(1662,1121499673456427156),(1663,1148557009912316094),(1665,1098995421161300116),(1669,17181909221),(1670,14130701413602044952646),(1671,1711436586065633333),(1672,139654017433777),(1673,2924865),(1674,140754200355045),(1676,1148554810553598177),(1677,122060220809351),(1682,33249445004552116728627268),(1684,9445881521098660233422),(1686,127557309087879),(1687,136903493353641),(1688,16711852201),(1690,77078319285482021759746270),(1691,1819524075560099884),(1692,139102651064525),(1693,139102651064477),(1694,1044962120297414791),(1695,125908847075476),(1696,125908847075509),(1697,125908847091925),(1698,120960709206197),(1700,117110136447136),(1702,15369674899),(1706,127557309087913),(1707,1013431426018943123),(1708,1044962122310926471),(1709,17181909173),(1710,122060489285767),(1714,1657385142991847465),(1715,1711436585126035509),(1717,9187519004480523124904),(1718,9187519006129790566568),(1720,1044962121103302792),(1721,1441205211233746973),(1722,206716307038309),(1724,136904768790711),(1725,4686017987454964064273),(1726,604186074354943536044875022504),(1728,140754199961769),(1730,86871083065377),(1732,981897982156013608),(1733,140754200338616),(1734,138551150149807),(1735,13134568225872583925796),(1736,8523251547150365376681),(1737,959367886438203525),(1740,756690507694317608),(1743,828755250907349137),(1744,4686017987454964064285),(1745,65894058047297112000012422),(1746,126458200178887),(1747,13134644787616005259300),(1749,68010268698575905854128144),(1753,1103486374659940518),(1754,9445881521098123239623),(1757,97318457409577),(1758,1148557008704381135),(1760,138548264075388),(1762,123705862881296),(1763,9371648620262064889941),(1764,13577272069241694453807),(1765,4464580469338163879953),(1768,14094753694022032130095),(1769,13577375654783513657391),(1770,127557309071505),(1771,9445872513899338244253),(1772,623991905946860888497117528197),(1774,1121520014555381884),(1776,1148554809278136489),(1778,63171060043312236528648240),(1781,9408956494009484279928),(1782,8560325195776425787526),(1783,8560325195772399239237),(1784,9408965503957450866831),(1787,71939646596756617003720870),(1790,2535563671855448907461402672087084),(1791,123709958094993),(1792,68915560944099689940156516),(1801,1657384043480358929),(1802,136351723749406),(1803,1720444883556876319),(1806,1144051210187161700),(1807,123709689569413),(1808,1153061709319626942),(1809,123709085368336),(1811,136905574121655),(1812,51177427936563469212387985891740778502),(1814,136349240860792),(1817,1026943868463816800),(1819,8412526037911579992116),(1823,125356607307806),(1824,1720444883556818975),(1825,140754200461495),(1827,860291444757594268),(1829,1144015471160565886),(1830,6789226076823507574836),(1833,1153045214430625949),(1837,13577375661930608123952),(1839,139104932913377),(1842,1008898681346891816),(1843,68010121075103512023670824),(1845,136904231559264),(1848,136904567423072),(1849,136904230862944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753176 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec6f6810b04dd 0x26dc02c8773007a 0x193c55b811d017a 0x15fc45785c70ca2) (w 0x1b4c4e2411d946e 0x360417181ed1b22 0x18e44708907073e 0x4744a585c70c7a)) (q (w 0x277c457411d915e 0x66c6cf411d823a 0x47655b811c938b 0x1224efc2e511c1) (w 0x37744428073075e 0x31ec39e88e1020e 0x1cf628a854f13be 0xccc54f8ba905b1))) (q (q (w 0x17644e4873f11c2 0x2054069829310de 0x5d40cb819b1072 0x28dc60b873c946f) (w 0x18f437089410b3e 0x277c1a88c7b0ce2 0x245c514811d0a16 0x19c41bc854c8e7b)) (q (w 0xd4431b86c90d8a 0x1b844a0859f146e 0xd4463d86710c7a 0x27221bcca29023a) (w 0x21bc19980d30302 0x2ad40dc86c91072 0x25043438a13102a 0x15346858c170872)))) (q (q (q (w 0x28a408e83790246 0x245a1bcc4530e7a 0x23821bcc3791456 0x31b402446c98206) (w 0x11dc2088da48dc3 0x1e42a6854f0092 0x22146c5819b0872 0x1534370854e8093)) (q (w 0xccc6f288851b16 0x42c0ee8b090a66 0x31c446488e1009e 0x167c3648cdf0ee6) (w 0x17f46c589410ce2 0x22144a5837912ba 0x14ce08e8049156a 0x14cc0ba829f1139))) (q (q (w 0x25742fe86c910b2 0x2ad4442894b06f2 0x37021bcc11d0092 0x4e1bc80130016) (w 0x4c0398ddd11c1 0xaa457d401393be 0x276417488e11bba 0x2043954379822a)) (q (w 0x2544a082fd0bc6 0x7c5548b9b0362 0x37741548a611612 0x1d4c38a88e10216) (w 0x205419e868f0e9a 0x66c08d883910b2 0xba41bc81970322 0x24044a9811513b2))))) (q (q (q (q (w 0x4c14a86d312ba 0x42c5844115823a 0x216419e88e10772 0x1b4c4ae81970322) (w 0x45408e8013052a 0xcf458283b886f3 0x42c6ee88591612 0x1b4c4ae810305ca)) (q (w 0x45408e8013052a 0x762009c8e106f2 0x4e009891713be 0x32f208ac5a9168d) (w 0xb6c5bf411d89a2 0x131424d41d98552 0x1304438413b8276 0x6440964379888e))) (q (q (w 0x245c61d89268773 0x2562299c48108fe 0x24d2364c01308fa 0x24f2364c6c908f6) (w 0x2ff40ecc8e103b2 0x192457d46e18d92 0x1cae43487158f9a 0x1dca39ec93d11c1)) (q (w 0x224e4498c711932 0x155437c838506e5 0x3fc3b943738cb6 0x11fc49a47738212) (w 0x111c26089969203 0x133407789ce927b 0x2a5437084e69393 0x3bc233865f06d6)))) (q (q (q (w 0x351449389970c92 0x5e418b44e7804e 0x4c4ac89e71072 0xc5e49a84e709a2) (w 0x3bc0c8872b0771 0xee601389350cbe 0xc5e1dc831710b1 0x1a3a395c0ef1125)) (q (w 0x1eba347c33d1436 0x1ac23d7c94b1986 0x272c3d7895d1b6a 0x2564448854313de) (w 0x20540bb83a90026 0x249c2878839138a 0x32d456182fd0dc2 0x249c59284450212))) (q (q (w 0xee442c83170dc2 0x304427384d1004e 0x3bc49a893d1392 0x352439540278cbe) (w 0x249c61d8772862f 0xc5c174895908fe 0x14cc4ac4317804e 0xfb411c80b28753)) (q (w 0x27bc198848f0152 0x10740a987b3033a 0xdac54a8c0716ea 0x3f40838aa91736) (w 0x23840ec873d0552 0x9c297865f01de 0x2a618b81210246 0x2bcc3d9870b091d)))))) (q (q (q (q (q (w 0x14bc32f8c83070e 0x4840918101004e 0x624077810510d2 0x21a41d483170152) (w 0x21d2013c0a9004e 0x197c07787cd0062 0x4860ba87fc8153 0x2272091c63b10e9)) (q (w 0x9e01389170d92 0xb2c17e81b11861 0xd620ecc5df0592 0x1d5c3de862704d6) (w 0x3243ea87d10856 0x2ef43b788971952 0x19ec45f872f051a 0x1a6433c85df0bca))) (q (q (w 0x231c45a88c30d2a 0xff429e88bd005a 0x50c24e81510d3a 0xb446389311172) (w 0xa6405540c9917a 0xcdc62f85d68157 0x2ea42cb41518606 0x17ec33188c70b76)) (q (w 0x23042af86330aa2 0x1c9c50b879f0f7a 0x1f9c3f087e3055e 0x16bc53a81b50622) (w 0x231a11cc6770bbe 0x248c45e43179246 0x124c397875a8663 0x2af434c81bb0cf2)))) (q (q (q (w 0x1e742ef85af1742 0x8fc2af41bb92e2 0xd64315867904d6 0x1f543ab85d70262) (w 0x17a414a86330806 0x177c3e887bd172e 0x16bc3e5879d12e2 0x28fc3f78548847f)) (q (w 0x12fc24389cd032e 0x100c20f81bb093a 0x2e5c49188bd0bd2 0xa543e887bd0c66) (w 0xc4c3e5879d12e2 0x22e4331823f171a 0x230c45a85af0bbe 0x153a0ddc9310ad2))) (q (q (w 0x30bc19e8843031a 0x27ac2508489117a 0x374c24e841f0bd2 0x1ef441089f1172e) (w 0xc1c535879d12e2 0x54465487cb0fa2 0x232c36b86770472 0x22d446186610376)) (q (w 0x15a42ef868d0b5e 0x12d42ed4151852a 0x1b643e241bb9042 0x23042b4868d12a2) (w 0x8e645c8151118e 0x16ec51f8645119d 0x22e432889cd10aa 0x25ac2b484b51042))))) (q (q (q (q (w 0x54446388c10472 0x50c4e681e88473 0x6143b541e99172 0xe9c61f423f9042) (w 0x22f40f4823e84d7 0x15a42ef823912a2 0x7a64608151118e 0xb445e847b092d)) (q (w 0x7a60a888c703d2 0x22e20ddc1bb047d 0x8e624e84ad12fa 0x6ec4598a471c99) (w 0x15a42ef8e131002 0x231c01688bd0b5e 0x12d411f41bb82a2 0x16403d423f9042))) (q (q (w 0xe9e5828cdf060f 0x8fc4008e4d1165 0x231c01688bd0bbe 0x83a1d4c56902a2) (w 0x1fc42fd840508e6 0x5c4274875f0d9a 0x61c199802b1872 0x19d41d48429033e)) (q (w 0x8e44f88abd1196 0x22f411f82950aa6 0x1d5c0a888c7005a 0x1edc50f89710f82) (w 0x1ee43ce8bf506ea 0x15a42ef81e90376 0x5444638a470b5e 0x18040ef85868057)))) (q (q (q (w 0x5c66898a4282a3 0x67e2e0802b117d 0x328a0ddc38d08cd 0x67c44b41e9966e) (w 0x22e4328866f19e6 0x22f40ad88bb08f6 0x1d2016ca47005a 0x43c1aa4075838a)) (q (w 0x17dc3c0410f91d2 0x85c61788010b3e 0x11f445c8503067a 0x232c436802d118e) (w 0x56c45d861f1192 0x225445d415b917a 0x1f244bf886d0636 0x7f40ad8e370cc6))) (q (q (w 0xb4463861f1192 0x67e085845082b7 0x231c491802d02b6 0xb418b415b805a) (w 0x25c42f58094838b 0x1fb444487170f3a 0xcf44108b8d0fea 0x20040ba819716d6)) (q (w 0x22fc4e2812d0a06 0x1c43a080ed1086 0x23245c98103003e 0x42c45d883f08a2) (w 0x22d446181c5117a 0x225c01688c71196 0x275a00fc15b13fa 0xb44638b93039a))))))) (q (q (q (q (q (q (w 0x218c00f859f0b12 0x2e4a00fc15b112e 0x218c2df800700ea 0x7f44fe81ed003e) (w 0x1c0158896800f 0x114432d876c803f 0x16dc01688c7107e 0x7c45f8555000e)) (q (w 0x1d62f983b0803f 0x22fc2db810f0661 0xb446383a30056 0x7c0058007112e) (w 0x67a003c01f028a 0x231a00fc02d08a6 0x1aba015c02d0662 0x2e3406440958c7a))) (q (q (w 0x2e4a064c4d11042 0x32400f88b91906 0xac2978007069a 0x22e418d883f1192) (w 0x1e01688c7003e 0x66200fc5b706e5 0x1c459402b89a2 0xb61e8896c800f)) (q (w 0x29f2064c7151371 0x145460d410f87c6 0x12bc48b41458a16 0xbc23e890c82b7) (w 0x67e23f893e8333 0x2aea0e2c51f1775 0x13340dd420f9602 0x8fe34480068473)))) (q (q (q (w 0xc5e15482dd06d5 0x245a18dc0fb00f5 0xb2198c9270d92 0x38403d434d8a36) (w 0x3cc4c3435581e6 0xdce33b877c81e7 0x4ea1c6c6391ad5 0x13344e7413b8a1a)) (q (w 0xec6084807a8753 0xf8e63883b981fe 0x100e32f8cb50b21 0x2752202c2a70c69) (w 0x14f41094451810e 0x124e23e89188427 0x11f441444979252 0x11f448244bf9056))) (q (q (w 0x11f448744e79836 0x12d4414450f923e 0x288448f4533895a 0x15a6336891a8a7b) (w 0x17e20ccc1991239 0x193c10585750716 0x2c32105c5b50aaa 0x754105458985d6)) (q (w 0x164652a88d28417 0x255203ac07517cd 0x155403a83cd070a 0x17e41fa858c80eb) (w 0x164403a8d7d0416 0x345432786d90132 0x23542da85550b12 0x1d5412c857480eb))))) (q (q (q (q (w 0x2660cb84d101d2 0xbe46308d2d03ed 0x16d42aa866b047a 0x5720fbcd150da6) (w 0xfd45e8852d018e 0xfe42fc83c9079a 0x7dc1178d8d1afa 0x1b4c0ed81970132)) (q (w 0x155432780750a5e 0x16245868d150b6a 0x1d415a8a4680eb 0x1d62c48d6d161a) (w 0x16242298d6d0e69 0x30dc5f3409980ea 0x15541c289c10c1e 0x1b5446a85b5134a))) (q (q (w 0x2644688d1500ea 0x1d42da8d7880eb 0x26636a856480eb 0x24d2063c62f1549) (w 0x87448d415d8026 0x185c361867083ef 0x36cc48385970826 0x7b417185bd0c72)) (q (w 0x174a0d3c5bd034e 0x2e444d588830fd6 0x23542de83a305d6 0x11ec469420b834e) (w 0x82e0d388d50416 0x82e105864d1721 0x16f41058abf11a1 0x6045b2420b834e)))) (q (q (q (w 0x10e431288030d6a 0xf1425d8283083e 0xec01e882304da 0xa8456183a708ea) (w 0x1ef45b588450322 0x1f6c3f1896f12fe 0xc344698bd7087a 0x1c47183950746)) (q (w 0x378431c88d10c7e 0x2e4455f8acb00fa 0x397c47085df05d6 0x69c03a88d70b7a) (w 0x285403d41a78416 0x2194422420b997a 0x8be1b08a4118ca 0x25fc4668b79049d))) (q (q (w 0x8f63a7879d0e9a 0x69431885e10abd 0x21944118c6503e6 0x824022823d108a) (w 0x1d443ce8723151e 0x6e422985af0e9e 0x238c65688e1052a 0x614432882283e7)) (q (w 0x7cc520822f108a 0x269446a88e309e6 0xa5400785bb1cbe 0x69c44c8cad11c2) (w 0x1ea0f9c07511ae 0x42409283c1070e 0x234c2dd83a301fe 0x1ab20f9ca4703e6)))))) (q (q (q (q (q (w 0x1d5c520422f89ae 0x4142b088450f4a 0x1e42a883c106ea 0x6e42d78d6b0746) (w 0x23544d288e3052a 0x238432686690daa 0x235c5238899195a 0x494622423d80ea)) (q (w 0x35ac1d1864508f2 0x16ec33486d5047a 0x291c65688e10c9a 0x1d446b81a71132) (w 0x32b4523423d91a6 0x234411e821d0d92 0x226403a88d703e6 0xe3457941f3834e))) (q (q (w 0x9666568006847b 0x1d446b821d0d92 0xbe63298af284db 0x69c44c81f304da) (w 0xe36082884484db 0x69c136823d11a5 0x1f5c468423d83e6 0xca0f9c1f3047a)) (q (w 0x321c096403381d2 0x42c0f9423d85ca 0xfe6081884084db 0x2f5c3ed897f16d6) (w 0x22c436988848a5b 0x69c13688a10a5a 0xc3465681f305ca 0x14b6188873284db)))) (q (q (q (w 0x9b40038a4705f1 0x15460bc88f684db 0x158608380fd00f5 0xb942b2c197160a) (w 0x20bc5a58e3e8aeb 0x221436989430aea 0x1626172810b123a 0x4da2c6c59903e5)) (q (w 0x1d4136858d0b12 0x31c15d426d83e6 0x1626656882e818f 0x1646414821d1055) (w 0x9b61368e5f0025 0x16660dc8a01110d 0x16d62cc849d0ba9 0xe4a2dec3471621))) (q (q (w 0xb940f943938bba 0x2a3c13482088bab 0x1d3c3908a4306be 0x9a614a85af0372) (w 0x1b042dd83a30c7d 0x220c31c85d30ce2 0x1f5c2dd8af30746 0x2e722ddc0750baa)) (q (w 0x175e15282ff066e 0x1ea2edccad124d 0x4b464c80fd00da 0x17ae07481950bd3) (w 0x1f5c48e847b1219 0x32b444083308bef 0x17542dd85f70fae 0x11ec44f45f780ea))))) (q (q (q (q (w 0x17dc450858d0c1f 0x1a2c6c5bb034e 0x16362ea858d05f2 0x177c3ce897114bd) (w 0x24ac17c82588b77 0x220449a42599146 0x9b403a81a704b2 0x5040ab40758b1a)) (q (w 0x7cc1728074834f 0x7ce329821480eb 0x11ec09b4215800e 0x9b614a863284b3) (w 0x2be0ac80a3015d 0x1944174812308d1 0x1e744b88bec85f3 0x1944652458d8bbe))) (q (q (w 0x443c781ba8bab 0x166c1f583c28377 0x1b4c55c43eb8782 0x7de0fb890a8b37) (w 0x1a2fbcd5b000d 0x21841b446179596 0x133c00880170036 0x100c003436989a6)) (q (w 0xb9e22382e68807 0x16ea292c39f0a49 0x25c42ef89950356 0x187e58d8b408357) (w 0x1a62319ccfd000d 0x2fe418d46358fce 0x1a6218dc18f0202 0x177c4b88bdb15d6)))) (q (q (q (w 0x32644304639895a 0xba407f80e717f2 0x18ee367897885d3 0xba60ca82e9000d) (w 0x311a31ec4dd1055 0x2cd4601463f9c3e 0xf62335c433085a 0x366445743d98022)) (q (w 0x13402b83ea8d13 0x3dc20e887487d7 0xc4c415469d90f2 0x2c412a80928d6b) (w 0x5c2ad4255816e 0x13546ab84c50ab7 0x156e00d855a8d83 0xf62361c7e30261))) (q (q (w 0x13642ad4017802e 0xf7431443d9898e 0xa0c05c43dd900a 0x188418a86c089b3) (w 0x171c2cd43158da6 0x21c432289ae8b37 0x127425d88d1070a 0x25c455286950bba)) (q (w 0x238c33b8abb0fda 0x1c46c882318ca 0x1d43278c150c5a 0x235c1898bd68c43) (w 0xc645968bd88dc3 0xb8c0f98aaf000e 0x1b862e386770dc2 0x1c6b384bb1231)))))))) (q (q (q (q (q (q (q (w 0xb8c0f985df155e 0x171c37088e31286 0x1eac1ba8cb08dc3 0x250c6c085df0a76) (w 0x171c03a894d11c6 0x104408583ae8e17 0x14ec03e83c300b2 0x1c2c60c88d91b02)) (q (w 0x1f6c3f0897f0f3e 0x4c31085c70dc2 0x1b8603a859b09d2 0x3064385c98117ad) (w 0x20ec0f98b8d0e2b 0x1b844118831105e 0x13a42cd80750c42 0x35520f9c0130b8e))) (q (q (w 0x26ac0cb83a70a76 0x7cc2e3807d05d6 0xaec22d869883e7 0x116e5008971132a) (w 0x7ca29dc9bd13e9 0xdd469241f38ce6 0x1f46aa83c1083e 0x177c2d08665072a)) (q (w 0x1b5455c46218aa6 0x18862fe86208ce7 0x20bc0cb8b051c01 0x2144085891d1696) (w 0xbac46b890d0206 0x171c3108c8d00fa 0x1a310c2eb0026 0x32344db46e1982a)))) (q (q (q (w 0x171c0cb83a7158a 0x37b2390c2eb00fa 0x3e401e88d90216 0x1d45628cdf178a) (w 0xad403e82eb0b8e 0x214c14c8b5081f3 0x5d40cd8191101e 0x2d643f3875701f2)) (q (w 0xc3439088310976 0x4c310890f0dc2 0x171c03a8d310ce6 0x9bc01d86f281f3) (w 0x171c03a810b0212 0xbac03e8cdf158a 0x1bc401f82808077 0xbac2e3807508a6))) (q (q (w 0x32344a1426f80fa 0x28b40098b7916ca 0x154c2d08c268503 0x2b2c4a180070c43) (w 0x12ec1ba82810c5a 0x20ec42d83c50626 0x65c0c88545102e 0x25342e381750336)) (q (w 0x4c4d5807d00ea 0x9bc48c82eb145a 0x2df401e8dec84df 0x1f42e38075020e) (w 0x9bc562803b11c6 0x7cc2cd800f01f2 0x25c4309845a8077 0x6f457f403d8bbe))))) (q (q (q (q (w 0x80207cc2910bc6 0x1e145658ded0016 0xe142e0807518de 0x1641e041f39a9a) (w 0x7cc58e806900b3 0x227c42f85c1070a 0xe1c6f6420188e2 0xa0612b878a84df)) (q (w 0x131c32b80bf08d1 0xf3420440bf8d06 0x1d4285802c8813 0x15162d08bd288b7) (w 0x10222cdc98113e1 0x104c5254409898e 0x3132263c51f0d62 0x1a1c6094613874a))) (q (q (w 0x3a451f462d8c82 0x2de6f880b68ce7 0x1a341c78f1905 0x190423546b19736) (w 0xde46c446e18c6e 0x22b46408433085a 0x1d9c2ae81d48de3 0x255401885f3099a)) (q (w 0x1be42aa83c50ae6 0x1a4c378865b070a 0x1576456859f1902 0x1bce44f847d1141) (w 0x4e635081390ecd 0x22b21b6c47d06d9 0x399a350c8a700ea 0xe1432346f985ce)))) (q (q (q (w 0x1c860d58ce08c8f 0x1a395c997000d 0x1a2418680f581ea 0x1b4c6ad473d8d1a) (w 0x17f403a88a68e83 0x1a3adc8b10dae 0x328c44c475f83b2 0x119c26d8acd13de)) (q (w 0xdac54a8acb192a 0x19844d186bb097a 0x2744003865100ea 0x62e21a818a86d7) (w 0xebc02a80b313f1 0x11243c283ed077a 0x1d442f8d0308ce 0xa0c1bf86510792))) (q (q (w 0x2a0c2ef863480ab 0x2c7402181bf837e 0x28c4132807f00aa 0x1d3c388835b06c2) (w 0x22a444d86ed1556 0x114c10088a5061a 0x2284339881f096a 0x167c0d5874e875f)) (q (w 0xfb402a83c506c2 0x119c224878507ee 0x22941d780cb1a06 0x114c42f820106fe) (w 0x156450830d0ca2 0x207c07481bb18e5 0x1540bf81851082 0xf341e488af06d6)))))) (q (q (q (q (q (w 0x11ec450405598fe 0x39e07380068377 0x31fc45080550c1d 0xd8413281be80ab) (w 0x614376874f06b6 0x10c40f88a5096a 0x1cf458e80e90402 0x226c23d889f13a6)) (q (w 0x307c06588af1152 0x167c2ef8c28837f 0x229c2a986bf0f86 0x14a2132c67500ea) (w 0x192a1b5c52f18e6 0x30c235837504ca 0x2262061c6510892 0x192c00383af8552))) (q (q (w 0xdd422f8265184e 0x1d9c2d0804d077a 0x1274328836b0186 0x1ed445285530aae) (w 0x1d4453840d0822 0xe1c3c283bc8187 0x217c061800d01e6 0x30e20684110ca2)) (q (w 0x22ba079c2ad000d 0x139463f81bf0186 0x1542468d890a5e 0x3264064812c8187) (w 0x198442f81751346 0x3272064c0070ca2 0x119c324866f0ade 0x99617c869d132e)))) (q (q (q (w 0x1c32886611346 0x9963288264855b 0x11a42248c830421 0x183c0df80c30ca2) (w 0x762061cc7f1142 0x127410088a5075e 0x229c33089a3055a 0x227c003865300ea)) (q (w 0x7a436641d988f6 0xd6c32086490666 0xb941ba874f08d6 0x168444c8c270356) (w 0x5fc10088a50aa6 0x1de44588651061a 0x21040ec847b113e 0x1d9a0ecc075114e))) (q (q (w 0x112444c8107197a 0x127425a8469103e 0x11ec44f865103b2 0xa4440889ea83b3) (w 0x1e841b085390fc6 0x6ac5fa874f0f52 0x22941fe85a10bbe 0xb9c1ba83851b12)) (q (w 0x154454889b08ce 0x12740df8075114e 0x12d440f84b10942 0x22bc256889f0ca2) (w 0x7a418682ac83d3 0x12b444f849d037e 0xe405741e9915e 0x1d9c09c8d891116))))) (q (q (q (q (w 0x3ec080846705ce 0x61c06487ff056a 0x207c32881e902ea 0x127425684b5113e) (w 0x228406181d900aa 0x2be45781bf18fe 0xf4463984351339 0x228406181d90146)) (q (w 0x61440f88af18fe 0x28e0c387ff037e 0xb9a064c60f1141 0x3266c480c90ca2) (w 0x1540c2881f0146 0x6ea051cc7f037e 0x2a4639413998fe 0x6ee00389a3025a))) (q (q (w 0xa0c4fc84490315 0x1d3c1ba836108d6 0x154c2d081ab184e 0x6ec1868201114a) (w 0x1d4453866113f6 0xf440a181611142 0x32409c889f0ca2 0x228406181d900aa)) (q (w 0x2bc45781bf18fe 0x260451e40558146 0x326458873b1832 0x4e62ef82011149) (w 0x62e4b884f11ace 0x63c03c862d016d 0x27e444f841f0ca2 0x11ec29a83330506)))) (q (q (q (w 0x1d3c3c8835b06c2 0x22840ec852f0316 0x2bc05186890192 0x15440f81bf0186) (w 0x22bc03a88a718fe 0x63c11e8898816f 0xd844fc88a103b2 0x28c02a86890e9e)) (q (w 0x22bc0df8c7f0186 0x70438c84ea8193 0x359c06885df0bca 0x3244b886ed0d36) (w 0x22a444d8b57016e 0x154344881f1142 0x22bc63f80af0146 0x27e409c87ba8147))) (q (q (w 0x268c23d831b0ffe 0x28c00388a10cc2 0x7640578055103e 0x6fc63f88a10186) (w 0x5ec3334055915e 0x2be07682388147 0x2de4a9802f1221 0x5ba061c4370f61)) (q (w 0x156c046806519ee 0x64c0a187770a2e 0x1ddc65f850d0186 0x1a032c1430326) (w 0x70c00340c3864a 0x4e616580068193 0x1a0b7c2c9000d 0xb3400340ef81de))))))) (q (q (q (q (q (q (w 0x6ee16280068317 0x1a078c0f1000d 0x38c00340db81b6 0x3ae075800681c7) (w 0x1a07bc0f7000d 0x196400341bf8ca6 0x70e32f80068383 0x1a0ecc65d000d)) (q (w 0xb6c00341c98392 0x80616e800683d3 0x1a108c2a9000d 0x72c00342398556) (w 0x74e0e980068397 0xbb211ec98b000d 0xad40ea42a9856a 0xaae194800683ab))) (q (q (w 0x1a162c327000d 0xc7c00342c994fe 0xb3653080068597 0x1a16dcaed000d) (w 0x2b3400342dd952a 0xbe64ab800685db 0x1a18fc7d9000d 0x2bec00343259412)) (q (w 0xca65908006864f 0x1a1b5cb23000d 0x262400343af97fa 0xfde5f48006879b) (w 0x1a21aca0f000d 0x3504003445f98e2 0x123642e800688d7 0x1a250c2b519c5)))) (q (q (q (w 0x209400344b19876 0x13ae6a2800689b7 0x1a286cbf9000d 0xad4536456f9552) (w 0xdf61be80068c1f 0x1a316ca81000d 0x37c0034635961e 0x194e619800681bf)) (q (w 0x1a32ccb33000d 0xad4723465d95d2 0x4be09780068cbf 0x1a333c75d000d) (w 0xd14003446388c6 0x123e2478006868b 0x1a195c32b000d 0xad40ac44bd897a))) (q (q (w 0x19d615a8b5282b3 0x1daa35fc8f9000d 0xe6c0034711856a 0xeae1d580068737) (w 0x1a0e7c1cf000d 0xad43aa40198032 0x1d5649e80068e33 0x1a377c6ef000d)) (q (w 0xad400f4027804e 0x48e0918006803f 0x1a18bc317000d 0xf4c00343e387c6) (w 0x2a6054800687a7 0x1a3aec9c9000d 0x18e4003431b8636 0x1a7634e80068c73))))) (q (q (q (q (w 0x191a3a3c747000d 0x1d0400342b5856a 0x1e13280068c8f 0x99648a8075121d) (w 0xcb23a0c1b10315 0x19dc35c82cf080e 0x1f244bf832e865b 0x91a197c7d10f7a)) (q (w 0x188c24482ef17c6 0x1f2c4b8821314d6 0x315411b87d10f7a 0x198c1ef87c912fe) (w 0x87442542378cee 0x11cc4c94247805e 0x27a177c7150bfa 0x87442644078626))) (q (q (w 0x87448f44899096 0x2ac40646b984ca 0x1dae4798a428ecf 0x16322cec42d0b39) (w 0x28746fe89eb06ee 0xb23b6c5df12e2 0x14442a6859d15ca 0xcf414c8888805b)) (q (w 0x14b6181852c8edf 0x16fc1da8b150d99 0x19143208ccb0c16 0x2f0a1dac3a308f2) (w 0x19d42bd4773888a 0x1194233864501da 0x28044b880c688cb 0x37400783ca818f)))) (q (q (q (w 0xdfc1d486131906 0x320c1d843cb8866 0x126a33ac0dd0c27 0x184c00d85090182) (w 0x19d42348637029a 0x1f2a00dc4450796 0x156a060c6630dda 0x13342608445029a)) (q (w 0x134c1ce401b8036 0x117c150414d8986 0x126e10e86c88797 0x20da260c19b0a19) (w 0x69c0af44d3897e 0x1426326899e834f 0xc34185863d124d 0x1a7c1fa84e08c27))) (q (q (w 0x119c32286690dca 0xe142e0865119ba 0xfd648480ef1212 0x176c05183ab1251) (w 0x249c1498075123e 0x213457a880910fa 0x228409681910336 0x8bc49342938076)) (q (w 0xbf4185830d1056 0xa4e5228292845f 0x28a270c87d11a5 0x66c4948809052a) (w 0x40c0968c7b109a 0x138449388d305ca 0x1d448f8293123a 0x2132149c03b1142)))))) (q (q (q (q (q (w 0x21f408189270aa2 0x2424415829511a6 0xa4c07280ed07a6 0x1cc005803b1142) (w 0xf4e25488d28527 0x33a2149c9250526 0xdd431044e18e16 0x24244938ded095a)) (q (w 0x247410a8009020e 0x171c6798d2f00fa 0x246c03a891f0e4a 0x249446982eb0526) (w 0x10a414b87e88aa3 0x1f7a31ec5a90bfa 0x17f42a888a109f6 0x246c4928075123e))) (q (q (w 0x19d60ba86698526 0x1b3c0048e4311a5 0x249449386751252 0x19d62ed891c8013) (w 0x2d234fc1bf0c9e 0x323448e40b5962e 0x2434685db0d93 0x1b9649285511142)) (q (w 0x2492385c56f0951 0x234a1fac45307ea 0xfd448e875f0422 0x247c0778007093a) (w 0x2284346869f00ea 0x1d7a003c9250aa2 0x247c46982110236 0x2284346869f00ea)))) (q (q (q (w 0x1c48484ad0aa2 0x246c00489250dca 0x291449286c90526 0x40c4264007924a) (w 0x1e46980070013 0x221fac6690011 0xa4c48d83f502fe 0xa4c34b89288527)) (q (w 0xa4e469892505ca 0x154414986751141 0x249439288d28527 0x117c1e942938526) (w 0x24941498a47000e 0xa4e0918cdc800f 0xa4a1e9c6a50bf1 0x41c469429381de))) (q (q (w 0xfd40e9878887eb 0x5ba149c2931a9a 0x39c09643f581e6 0x19a638588d28aa3) (w 0x19d61e4843104a9 0x4b234fc0e919b9 0x1a9657a816d0552 0x7442bd82610081)) (q (w 0x1b345ae86a48083 0x237c01788d283a3 0x2bd40c881890f66 0xdbc69f82a9025a) (w 0xf142e083a1079e 0x1e145de8385077a 0x98600784451a9a 0x22c41b6830d11d5))))) (q (q (q (q (w 0x18c45e346a59142 0x6c434d82b91296 0x196c01785f90af6 0x287c3ea8a830f96) (w 0x17b2364c6630f92 0x396c19d83e10d96 0x23ac6b28ac90c62 0x17f42c2829518fa)) (q (w 0x1d5c2ac86c9123e 0x25fc50f87d51506 0x198c3e887bd0f92 0x21bc268893487c3) (w 0x184c017847f061a 0x52a1f0c49d07c2 0xf84494803f005e 0x127432d84530d4a))) (q (q (w 0xc344c18e148297 0x38521f0c49d12b2 0x24cc41b85ed84f2 0x256c1f0886b09ba) (w 0xe542cf814b124a 0x1040e88d3f0792 0xf3c1b7865b0c8a 0x16dc20983a10822)) (q (w 0xe141de83c50b82 0x11146a68785177a 0x52e130800f0c82 0x74c09783d30315) (w 0xdbc69f80410296 0x196c1e483a1079e 0x1e141de86450c92 0x36941c28d4d001e)))) (q (q (q (w 0xef41e285b7088a 0x35340078785070a 0x52e0c2876a825f 0x52a0e9c3ed09c9) (w 0x20dc0a5c4b50632 0x170445689591266 0x74c69f80cb056a 0x3534223812f0cd6)) (q (w 0xfbc2fc41d3801e 0x196c5ff89af038e 0x71e0978645070a 0x98618683bf1159) (w 0x17744c78d3512b5 0x252413081b10af6 0x102c2068813003e 0x2564499840f085e))) (q (q (w 0x28fc0f9849d002e 0x196c0e980e912fa 0x107c3228641070a 0x111c007812f0cd6) (w 0x74e0e384451a9a 0xfb4008c40b0021 0x167c15a83c10942 0x111c1c281c703a6)) (q (w 0x4bc6a6800f0f0a 0x6c42cf83b6838f 0x986480892683a7 0x1042fc857b03a6) (w 0x19ac230849d0f0a 0xe143228955001e 0x353422383ed0cb6 0x74e0e38445025e))))))))) (q (q (q (q (q (q (q (q (w 0x15ec4f581b104c5 0x179c2f2860109de 0x18a431385350bba 0x247c426829702fa) (w 0x2a0c094847f1142 0x1ef43e987950faa 0x1f2c4b88bdd0fa2 0x11fc404417d8cc6)) (q (w 0x34d401f417d82fa 0x189c2ee85fd0af6 0x32a43e887bd0c52 0x228c496880b052e) (w 0xdc4080826102fa 0x255400f859f03a6 0x103c217840b081a 0x12741f6801707fa))) (q (q (w 0x19041c2865b08a6 0x19ac20f84450c8a 0x3534223800f025e 0x54200fc1c70cc2) (w 0x244c15d88b70c62 0x1f543e48a83143e 0x20b44978ca90632 0xa080c8a3125a)) (q (w 0x6cc0db863102a2 0x3722001c2c10576 0x11fc415417d8512 0x1f5454180030632) (w 0x6ce33187c9143e 0x74e18c84b50dd9 0x74c41881b3103d 0x1f2c3e887bd0b9e)))) (q (q (q (w 0x98420f81010cc6 0x32c2cf85b70086 0x34fc15a897d06e2 0x4a41c2801f1906) (w 0x3c097866b088a 0x7e0e38d4d088e 0xf041f7840b002d 0xe1432d85c5135e)) (q (w 0x3c3c284470c8a 0x420d9c12f1a9a 0x19141e084a11382 0xfbc23282d28023) (w 0x190432d801707b2 0x119435741c7888e 0x60c3d142618cb6 0x15a4450882b1012))) (q (q (w 0x41c46f4263805e 0x2a24313428986e2 0x256a15ac5fd09e6 0xa2402082b503a2) (w 0x204c41b8183052e 0x1c45689331292 0x191432d844504c6 0x98426e8461093a)) (q (w 0xa5c15a40418c82 0x252440988370306 0x74600388ad1266 0x202433182971729) (w 0x215a130c02f1142 0x25fc46f81031922 0x98c5ad895a84c7 0x18a43e087b70eae))))) (q (q (q (q (w 0x24cc4a48813052e 0x1042ee8261115a 0x71c207842f081a 0x442cf85c10b6e) (w 0x11143208385003e 0x4bc335841f0f0a 0x6cc6a68447001e 0x256c5ae88de8023)) (q (w 0x12740e784dd03a2 0x1b1415a895a803f 0x107c00f86dd030e 0x25244998007093a) (w 0x7e4568813052e 0xa5433185fd0895 0x11fc451892d126e 0x8044694041883e))) (q (q (w 0x234a020c0410526 0x1b740e7802f16ba 0x16dc00f80410d8a 0x102c20683c10b3e) (w 0x7cc00b840f085e 0x4423580ef07da 0x1e14097866b0366 0x19043228447088a)) (q (w 0x466a68385001e 0x14f445086130005 0x173c21d87b3005e 0x1f54541841f07da) (w 0x1f443de87c9143e 0x74c49340038cc6 0x24d200fc91b1056 0xf6400f847f0202)))) (q (q (q (w 0xc1de83a1003f 0xe33187cb0086 0x133459a831d0ab5 0x1a4438838506f2) (w 0x4415f8d4d00f6 0x10bc18e40418cb6 0xc33187cb003e 0x1a402180cb0252)) (q (w 0x7e2db8d3c8007 0xe08486930005 0xc02cc5c500b1 0x1a400f8cdd05b6) (w 0xafc6a6807b0082 0x4434f88710cb6 0x1a402c4003870a 0x196c15f8d4d00f6))) (q (q (w 0xc1a02cc3850022 0x4432d82bf1a9a 0xf640a589588203 0x4be45688371266) (w 0x1ef40be830b0105 0x14d43cc87930e26 0x5a40c1894f09ea 0x4bc1fe842f1026)) (q (w 0x24cc4a48837115a 0x4041e0859f0b82 0x32c16d8129083e 0x1a400f849d19ba) (w 0x1040848003000e 0x196c15f8d4d00f6 0xe14008869f10e2 0xe84097401f80b2)))))) (q (q (q (q (q (w 0x7c1e283bd0b82 0x1a4020800300b2 0xe1416d8d4d00f6 0x32c32d82bf0d3e) (w 0xe008887119ba 0xf141dd806906dd 0x7e26785688023 0x5e2248447002d)) (q (w 0x38a202cc9f30c51 0x162c54181e103be 0x1bb434a87a90fce 0x40618c85fd0cee) (w 0x228c02a847f1159 0x40c44c412f9142 0x5a652384628297 0x5f667f833302aa))) (q (q (w 0x8441ad82fd0979 0x22c413c833d148e 0x22b40c2885f02fa 0x5f64208899005e) (w 0x3b403180a104a9 0x217c1e7819b01d2 0x1722031c4310792 0xc0378dd5073e)) (q (w 0x10c433086751332 0x2c1c44c40a18336 0x28603c80a08307 0xc2c3528c0d0d29) (w 0x1b409682d113fa 0x152424e88990306 0x207c05084190836 0xdb433187cb12e2)))) (q (q (q (w 0x18c218801b1142 0x7c442040638336 0x134401585170a2a 0x1f244bf819b00c6) (w 0x6c450836d0cc6 0x2ac40f402b8862 0xdb433187d50eae 0xac3ff801b1142)) (q (w 0x21040c681a28057 0x18e35986770b26 0x14540cb859d0a91 0xac26880631162) (w 0x198433187c912fe 0x6c450836d005e 0xe14028402b87a2 0x19842ae8c810de2))) (q (q (w 0x167c00d88a1005e 0x320c0c1402b8056 0xae30c802b0c1a 0x307a028c0031149) (w 0x35741ea402b8056 0x132428d8687027a 0x2863f98e1680c7 0x2a0c39b87e714ed)) (q (w 0x3bc156413d8cee 0x68e2ce85468307 0x22bc36986911161 0xc2c44c887d11ce) (w 0x60c0cb87ff103e 0x31fc45081750336 0x52c420802b115a 0x1a2421b86f88307))))) (q (q (q (q (w 0xa7c1ad89f90e7a 0x1fd43ab833d0ca2 0x22bc63f88a116d6 0x36aa0d9c02b115a) (w 0x1d6c45881b302f6 0x15242a586d50da6 0x210401588ad0306 0xcf421341838296)) (q (w 0x28141a841b396d6 0x22c401588ad0ca2 0x5e463f88a10366 0x134440f8689115e) (w 0x52c4208183099e 0x15450286968307 0xac45681831146 0x1d340a5817c838f))) (q (q (w 0x228401588ad00aa 0x52e0c188a318fe 0x52c4bf8e4107f1 0x22b44508075114e) (w 0x71c4588c7f0056 0x2194420414b9132 0x121417f81e282fb 0x294419e809b051a)) (q (w 0xcac0be85fd01f2 0x10c39d88a9114a 0x31fc03a88a70416 0x207c26e863b1162) (w 0x60c45180550296 0xac456885f0ca2 0x854250897482fb 0x33c40be85c1070a)))) (q (q (q (w 0x52c40f84dd1132 0x22b40c188a300aa 0x239c456414b8056 0x40c294417d8056) (w 0x52c63f817d0d9e 0x14bc01588ad1132 0x5f443e88a282fb 0x5f601588ad1132)) (q (w 0xac45688e71131 0x151439e8ad28307 0x1fb43ce85370e2a 0x1b4c458875b18aa) (w 0x13a402a88a30306 0x229c0be88af0296 0x14401588ad00ea 0x22b439288988057))) (q (q (w 0xae4125862280a3 0x78a02ac3090522 0x9341ac414b8096 0x342a0bec2910c46) (w 0xcec46e41838da6 0x13fc28283c6838f 0xac63f86f2839f 0x2d2c24d405180a2)) (q (w 0x74e2e0861683a3 0x229464085a10d41 0xd4c36141e180a2 0x5ac3cd87a10476) (w 0x78e33b85df0a8a 0xef4567807913f1 0x7841ca847306ea 0x177c458866503c6))))))) (q (q (q (q (q (q (w 0x22946c4842d062a 0x1d4453849b00a2 0x22840cb847d115a 0x7c6015889f18fe) (w 0x78c62a84550b35 0x13a4369875b1162 0x135421980150a9e 0x126c1c78051114a)) (q (w 0x11f44568075114e 0x227c63f88a1032e 0x334c56741f38056 0x11cc1bb83110606) (w 0x19940f182ef0be2 0xc542ef88b1043e 0x229444d88a903c2 0x1d4453849b00a2))) (q (q (w 0x22840cb847d115a 0x121c015889f18fe 0x1db20f0c1f303e2 0x1fb414682910606) (w 0x22840f08e6483c7 0x786015889f18fe 0x22c43698a050091 0x10e41de83950cca)) (q (w 0x15143ff837500f2 0x1f843ab879f0156 0x4bc34486990fce 0x1bcc4568075114e) (w 0x87424d84bb0bbe 0x227c02888a508e2 0x307c0f0881f0056 0x1b4409581a28057)))) (q (q (q (w 0x130c1b440498a22 0x4be3688a7280a3 0xc5c077841d1655 0x1a1430786aa83c3) (w 0xbec44741f18d02 0x1aa45dc86aa83e7 0x2f5c4c08b6a842b 0x2b2419d84fc8497)) (q (w 0x17f46748c1907be 0x25c453a87c912fe 0x5ca126c6770f96 0x9562fe8a1f12fe) (w 0xd3a130c62d0055 0x30d446842638cf2 0x14cc0ad88388513 0xa3655188d082b7))) (q (q (w 0xa4e48c821d1251 0xab6468847d11a5 0x2022101c3a30405 0x1a10ec807043a) (w 0x1b4435342b98cc2 0x35d429e42d38d02 0x8ae115802a85df 0x4e20e5c1cb0055)) (q (w 0xfd217dc0db01e6 0x1434409430781b6 0x3fc08488fe863b 0xda62ee83fa869f) (w 0x1ea1b6cad70055 0xdbe64c812d0062 0xaa1bcc1371229 0xc46b406780ce))))) (q (q (q (q (w 0xec481802a871f 0xc6425a86988077 0x89e113802a873f 0xe721d0c0ff00f5) (w 0xe942228d39017e 0xe961f8878c817f 0x30c0458787034d 0xc7447f408b8466)) (q (w 0x23bc11887388187 0x69e07e8107003a 0x2024409847d100d 0x6140bf88188467) (w 0x740bc8848863b 0x213206dc0eb01b6 0x1fe21dbc84b08fa 0x2064424818100da))) (q (q (w 0x7403687f68777 0x3f41dd817902f6 0x760ba8c99025a 0x80400e810701b5) (w 0x5ec061401d8206 0x1ea061c17510ae 0x80410881bf064e 0x12a423e81a681b7)) (q (w 0x8cc0bd83b6834f 0x30c0d3806d0152 0x42c08380fd01b6 0x50c007820102ea) (w 0x39c0968103003a 0x761008175003a 0x1b63df817f1091 0x1434054cd850759)))) (q (q (q (w 0x40c08380fd00da 0x7600e820102ea 0x1b6415802f097d 0xaa061c25d0591) (w 0x2fc23c40db92be 0xbc39a40bf888a 0x147c2ad43ad91a6 0x219439a43b78a36)) (q (w 0x2f9a1ddc10510ce 0x251a1dfc4df0996 0x126c05b43c78936 0x5162888144816f) (w 0x1ae21e7c6d308b5 0x16842f843d18a7a 0xf5603a841687a7 0x10221efc1c30e8d))) (q (q (w 0x64c28b43e18cae 0xfb60e1869c8327 0x18ea1dac51f0769 0x16a40a843ef8c9a) (w 0xfc617285ea82a3 0x1aa1fac0751815 0xc34333406b80ea 0x28e14c80a287f3)) (q (w 0x31a204c1791989 0x344bb40c7861a 0x102e33b8dd0801b 0x14ea206c17b0edd) (w 0x17841ee44178cae 0xbae175802a87bb 0xa7401544198ce2 0x326064802a853b)))))) (q (q (q (q (q (w 0xaa20dc5c30055 0x16e4015441d8b8e 0x10c62e2802a884f 0xaa21bc5bf0055) (w 0xa6c01542e385c6 0x1de03b802a8537 0xaa03ec07d0055 0x724015407180e2)) (q (w 0xb86170802a8393 0xaa0f4c1e90055 0x7bc01541e783ce 0x7b60f6802a83df) (w 0xaa0e6c1cd0055 0x88c01541eb83d6 0x886110802a8447 0x7e2015c2290055))) (q (q (w 0x7f40eb41f983fa 0x7560fe81d483af 0xaa2114c1fd0b91 0x16a408041fd83fa) (w 0x15cc12e81d48203 0xbac33741d58af2 0xf0221dc64f0553 0xc342da43c180fa)) (q (w 0x12f2223c6630f96 0xaa225c2110402 0x1f4113445580fa 0x108427c445b85c2) (w 0x7341c48dd888c3 0x2e005826e88c7 0x24a2137c1eb05b1 0x1ea232c9270426)))) (q (q (q (w 0x11e666f846b820e 0x11e4243c06700f5 0xeb45b588e08943 0x13261848c508987) (w 0x103c30f8c4700f5 0x32ec2db85550c22 0x1a0c031440f8746 0x1dcc36f40638ee6)) (q (w 0x1c82031c87b00c6 0x24ac074830d1c66 0x132e2b489350006 0x132a223c5b1088d) (w 0x132e0748a3f00c6 0xdd40c5864905b5 0x70c5d0858d0362 0xb6e0d582fd0bbe))) (q (q (w 0xdd432487410ac5 0xb6c24e897d07be 0x1f2c3ce81ab05fa 0x70c71985df0cc6) (w 0x18c2b489350996 0xc074892b147e 0xb6e08588d480c7 0x18e03184cb92c6)) (q (w 0x121a20dc41b0875 0x107c1b3443b80e2 0x301c03982d90f52 0xbf41a185bb00ba) (w 0xb740d880fd00f6 0x84416681070c66 0x167c20e85df11aa 0x291c07381bf0c2e))))) (q (q (q (q (w 0x1d4496855310f6 0x18821b3c0631266 0x37ba243c45908ae 0x1e7c46a854503d6) (w 0x77414182250fc2 0x6c40de82270456 0x2abc48584870436 0x32b4175807d083a)) (q (w 0xc3403a892d11da 0x24cc16d8367037b 0x18c4998e7300c6 0x3a451f89f4844b) (w 0x1a0436784dd0b82 0x57432689a503ee 0xb6c0318933044a 0x1f0c0ed8aae80c7))) (q (q (w 0x32b44954225934a 0xc223892a86cf 0x13362b48487926a 0x280a26ac0031255) (w 0x195c3b988ab17d6 0x121e2668445090e 0x1352224c44908d5 0x2354172870d195a)) (q (w 0x121e24389330ca2 0xbb44f781f905b1 0x7e6108844b020e 0x17dc52386cf11aa) (w 0xbb60e180ef00ea 0x70c077820103f1 0x24ac2d8872083f3 0x15a449a80030626)))) (q (q (q (w 0x3bc176893305b6 0xbb6031882d090e 0xbb403a84cb1265 0x13361858348890f) (w 0xc2c06984bb0181 0x132e17684ca8183 0x323468589a503b5 0x177c49a41db8b82)) (q (w 0xb943d086971b1e 0x6e42ec88d50e7e 0x20b406981db1256 0x24b4176890b00c6) (w 0x13562658933090e 0x1eb40bc8ad5028d 0xddc22c81b50c02 0x15142af826d0706))) (q (q (w 0x1f8c389879f0f7a 0x177c34c87e70fc2 0xa540ed892b0aa6 0x1c342cf84bb0626) (w 0x135452381bf0c2e 0x121c49684cb1266 0x24bc47682ed1216 0x3ba0dac063105a)) (q (w 0x6ac09880cb0fba 0x1074112413192e2 0x211c10882d883b7 0xac141825114f6) (w 0x23540f682e108b6 0x38cc21b807d02f2 0x882112c003105a 0x7ac53d81b10506)))))))) (q (q (q (q (q (q (w 0x32c50880ef0436 0xc4c001892b00fa 0x72418b421b85c2 0x235410d872084db) (w 0xc4c112892d056e 0x20b40bc8569126a 0x86e16d80031256 0x6d410d81db1265)) (q (w 0x185a031c0630f5a 0x6f449541db883a 0x126c499841b03b6 0x242c16d891b12c6) (w 0x84a031c1b500c6 0x19b449a830d0bbe 0x24ac7198063126e 0x6d4085891a836b))) (q (q (w 0x258c136807a836b 0x6f608580fd020e 0x15a44278b6b1269 0x24dc08581031236) (w 0x198c3e4897f00c6 0x24ac0da81bd0b62 0x6f62d38408836b 0x6d4085800312c5)) (q (w 0x86e07f840e836b 0x24da0dac1b511a9 0x11e2112c06308da 0xd7c0ba82b79b26) (w 0x7dc112823b0e9a 0x2354172810b1236 0x24dc14a8e711256 0x24cc03a892d00c6)))) (q (q (q (w 0x19ba0fbc935036a 0x19340fb8a27083a 0x7de0da8933126a 0x1b64112c41d0831) (w 0x6d449980630d1a 0x1b64721423b83ee 0x24cc03183670c9e 0x8ec0fb868d036a)) (q (w 0x8ec36c85f68477 0x1a340da893300c6 0x6ea0dac8d503ee 0x7520fbc0eb0392) (w 0x3f43df41d58c8a 0x23540da806900e6 0x36e32880da80d3 0x6d611581fb044d))) (q (q (w 0x136a09ec5fd0279 0x109c56d41fb8396 0x1074557423b83da 0xb64129822285db) (w 0xcec3048b688447 0xe140ea897486cf 0x27920eac6510b82 0xbcc10a43778006)) (q (w 0x1ea179c34b1992 0x1134084878519b2 0x9f4340810b05e6 0x331c02884c71276) (w 0x5340b685110ba6 0xb4200800f0092 0x53628a855a8093 0x8aa0b6c07100f5))))) (q (q (q (q (w 0xb2212bc25704ba 0xc9c250425d8192 0x97213ec21113fa 0x9760e081e9058a) (w 0xc9412e82610429 0x7a400786810382 0x3f408d827c83d3 0x7ee17081d903f6)) (q (w 0x4b201ec03d11ad 0x39c0cb810902da 0x42c468416d93fa 0x9f6240806284bb) (w 0x118a024c6d10091 0x424218886101ca 0xf603e8823007a 0x3382179c0491469))) (q (q (w 0xf60a1810b007a 0xf4193c0c11045 0x3fc179810b061a 0x47c12b403d8092) (w 0xf142bb84330bf2 0x1ec2318389039a 0xf42cf83230212 0x9f403e80ff0092)) (q (w 0x95e4b1803d84ba 0xb841a5cb0508f1 0x1a12200c19700fa 0x55415183331672) (w 0xb8420084d3183a 0x213454187570cc2 0x1b44095859d144a 0x198c3ea82ad08fa)))) (q (q (q (w 0x12fc20082ac8547 0x169c15183310182 0xa8e01e82570a1e 0x153c0cd82990439) (w 0x1ff41998e210dea 0x134c185817902aa 0x289442588d10802 0x1984368812b0b3a)) (q (w 0x103e33187d50eae 0x11e453d803509b1 0x10e40cd85e902f2 0x2ac08188071096) (w 0x1f433187d50eae 0x198420084d305c2 0x95c468840f122e 0x243c2d382a3007a))) (q (q (w 0x2cc441140358546 0x3fc0b6810b16da 0x72c08481b4807b 0x27f403e843103f6) (w 0xe0c22c808284af 0x1c4c3cf87bd0a8a 0x1f9c3f087e30672 0x12ec14c803d16ca)) (q (w 0x208c40188d714d2 0x42c46c884516da 0x5b40ba819b04ae 0x3fc4fe83e3020a) (w 0x11f425c80270252 0xf601a827d0092 0x5b636881e90559 0x198426986b51661)))))) (q (q (q (q (q (w 0x103e0cb85508547 0x5b419885df0545 0x103c23e8669123a 0x1f2c4b8807d13fa) (w 0xd413e803d0cc6 0xd412b8322807b 0x169c29e416d807a 0x168c334891c84af)) (q (w 0xf40b6847d0a1e 0x5b612e803d806a 0x27f420742a392c6 0xd4151840f80fa) (w 0xf2e0c883ca8833 0x7a2219c03d11a1 0x72439c41e98da2 0xb5c129822088c7))) (q (q (w 0x1b1c29f86cc85af 0xb640ee8af70bf6 0x8fc119829905ae 0x12340fb845f0982) (w 0x177c23181070e72 0x24342a981e9122e 0xa8c219821103f6 0xd4330807d13fa)) (q (w 0x243c2d3816d10e6 0x6d201ac419007a 0xe8201ec22700b6 0xe8c21b83c10712) (w 0x156a02dc9b103de 0x1f463183b513fe 0x15f20b6c3a3086e 0x116c0158251108e)))) (q (q (q (w 0x7b421b807d05c2 0x11341f5837083d3 0x2b941d182030c7e 0x80e2ce854e83f7) (w 0x7a41564251832e 0x3c01a843703f6 0x3ec21d41fb84fa 0x3c0f440fb825a)) (q (w 0x7a60fd88d1006a 0x29ea0fdc477189d 0x41442942a382f2 0x31f42ee822e86e3) (w 0x2e942fd83330c46 0xed63688295174e 0x1c3c09280c50465 0x1ab41178db30c1e))) (q (q (w 0x9fc31185dd05a6 0x2a8413d82750bf6 0x1b4414a86610d0a 0x1440a283d70912) (w 0x143c2d583b50a2a 0x17d411740c583d2 0x314199834318fa 0x3c36883b5028a)) (q (w 0x3160f4850f0b56 0xc9c0848b0500f5 0x5d4085866103fa 0x3fc2d9830d1486) (w 0x1d5c13e81e905e6 0x7a42d986630faa 0x359c1fe8968824b 0x8cc6ff849d0d82))))) (q (q (q (w 0x198419c83350e1e 0x25c400483b3061a 0x198c3ea87570f96 0x2341b4422f8b56) (w 0x1c3c58b82330c46 0x16741ed8381066a 0x142c0a286c1109a 0x98c11785150a32)) (q (w 0x9c41d9891d097e 0xcc42ed84f1061a 0x4a433082ad018a 0x1f543ab847d052a) (w 0x1f443de87cb12e2 0x9f428785ab0cc6 0x200a062c1e9024a 0x8be0fe8823190a))) (q (w 0x9d632a85ef05a5 0x164413480d306ad 0x9d40ba8197123a 0x4ac2ce84e70a9e) (w 0x14436889210b66 0x15fc6de81e908fa 0x4d3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1876181),(3,14362280022),(4,117660025798686),(5,8560325195777566638213),(6,66498963746530484617977989),(7,163),(8,8560226106686737367172),(9,138555177050236),(10,1013431975707672733),(11,117112150016204),(12,127008962437172),(13,15101255893),(14,12281348129),(15,9335047914476721348704),(16,10920940892388331790341),(17,1459212463857246217),(19,16912449588),(20,3099395315889445421062),(21,8560118009300832550952),(22,1153061707440644256),(23,139102516093015),(25,9003024534996757266589),(26,1148544363044741160),(29,9187491927349770289205),(30,574473698805677192465142054952),(31,139649050722388),(32,15369773269),(36,140204712927447),(39,33249260523574189116170278),(40,139103322218702),(42,111232539094348426329341997),(44,500916249251174298405531002997997876674604),(45,127008962699304),(46,3984960646213588557860),(49,17114595424),(50,76472860080309007312625748),(51,9195020328),(52,1835104),(53,139653479858239),(54,1139528363938881564),(55,959381083127947397),(56,9195003944),(58,2040039),(59,9731907624),(61,9798992004),(62,1122344),(65,386578382959305066761281567924922548912145),(69,52291945368091361583177780),(71,21104030009140724628202379155176013868),(74,9335178530961013309619),(76,1139547610023682263),(77,572010483016966175),(78,370272078236985594391291418254612587675654),(79,4612172457768705663008),(80,314467903397433405773155926047),(81,572025879065255953),(83,11363748326797423681556),(84,123155906691105),(85,175930249289745),(87,123709353992325),(90,59485447805278895799877928466895962150),(91,68177841971287),(93,14056914439506230026281),(95,1139532765945569442),(96,4612231011162609066013),(97,73753219599961215282290740),(98,9408875422062519951413),(99,1878069771338424340),(100,95118829191208),(109,136903493345320),(111,9002857885865813893172),(113,117107988783156),(115,10537312308),(117,10000310324),(119,14295408692),(120,86321663090740),(121,12013690932),(122,117108525670452),(123,117107988668468),(124,495452590638014509),(125,828750303037915176),(128,172884213733461340192954968409198559469588),(134,1116993323573215352),(135,1711436586065436741),(136,9371990951566763212966),(138,13577375654783446548521),(140,139104932896993),(142,123709353599109),(144,725146067439943728),(145,950360687451996212),(146,9408807868068109393973),(148,67),(149,140204712927451),(151,9408979013657022865556),(152,126041880848509943633715260),(155,136903426236500),(156,9002839868169239298100),(157,9224385467181551575197),(158,6267579042081187684208907964088373),(159,4464580469338767859729),(160,995397782834733202),(162,1148541615004549206),(165,32039153918680209994088487),(166,1148541615004664012),(168,1612345298024521769),(170,1441185969176043549),(172,623988277066311086771828523061),(173,1135023664799686749),(174,138555176222816),(179,3189150858733464753756798055739965689267740701),(180,9408979025199075967028),(181,4685959440113609506864),(182,140203236450344),(183,9002857885867223187508),(184,196266852425760),(185,945894393560854487196821340198),(190,13578244850611107905581),(193,140204444524769),(197,9002857882567748780084),(201,1013430876330254481),(204,1139536064412590180),(207,1117018058625130583),(208,9445881507354093740192),(209,1153045214564942042),(210,8458022326779394266463513256206342),(211,8301859080970408239132),(212,4686036001307275018281),(213,126038375674401963039825980),(214,572013784034836511),(215,5152358512554417100080252578398412),(217,4686035992508430024735),(218,574473698252265853157117050920),(221,846777896022474804),(222,4686017986905543794717),(223,16712114228),(224,16980549684),(225,16443416628),(226,9408956492909435781240),(227,210015244501039),(228,90718635196456),(229,125905154768936),(230,125905155432488),(231,123315119551120690450546719),(232,572004987136368669),(233,16711983156),(234,75264081870705449968771113),(235,1026915284114505769),(236,16443547700),(237,16710533160),(240,990909028292116532),(241,63639325861878028000508506797528031281),(242,1324114368627269638),(243,100617059360808),(244,140201960611880),(245,100616522227752),(246,127005875298344),(247,127004801294376),(248,5192928284428424310152833770160181),(249,4686022490508392906822),(250,9408879933364500881543),(251,846777893941313576),(252,76170813097362880813498409),(253,1004420928162111621),(254,1116994424627699753),(255,113945944516668457394937897),(256,12416639028),(257,1153045214430707872),(258,1013430876330262687),(261,1098999269652930694),(262,1445725307562344510),(263,115465624213968196417077318),(264,12282388532),(265,4686036011203349512252),(266,77380587633871626777886892),(267,4686035992507154948113),(268,69219231389185426411004063),(269,139653480751319),(270,1139528367697166352),(271,1616862093603823717),(272,6789194543930004275240),(273,4705987024999377424435598043922472),(274,17181909032),(275,8560118003803140194344),(276,1117020816129425449),(277,8560118009300698333224),(278,307041168527758110209454997532),(279,614073271513898193454721368080),(280,123709353918621),(281,1117010369560313872),(282,1441205211233591313),(283,314474553374957068163551658050),(284,12550823988),(285,1040457421293019176),(286,138003004563508),(287,9408969982263881269300),(288,102266259734690),(289,9150413810862975590520),(290,111234310058350045316292653),(291,1139497575264215070),(292,14020966716627682312237),(293,4686036000206823587871),(294,933445177628112948919643332674),(295,63477857651016838702289960075111202847),(296,1153045214430707869),(297,105016045478050),(298,15237582619218283053094),(299,1139537163924217961),(300,1121512867729514583),(302,14430142548),(304,1031427681042202664),(305,1711436583985127484),(306,116556286443604),(307,1121522763334205540),(308,5172640916414822441990528782999605),(309,1044962121102794887),(310,959367334869762088),(311,7010591510958326210600),(312,1697925782552551465),(316,572010482547023901),(318,140202765918293),(320,8560320682279919001733),(322,1441221702901375008),(323,1783483730783207455),(324,1135023666544517213),(325,175925014814737),(326,954863187030450269),(327,9408979024647776305248),(329,1144053407936053374),(333,97318524297256),(334,97318390079528),(335,4685968438513214160927),(336,1302660),(337,4464580469339237638173),(340,136905574121512),(341,139100905775156),(342,117661972742265),(343,4686036001307274739760),(344,9224471039422963835027),(345,990895282651799685),(346,2576123542325352440744480675856416),(347,959367887981904008),(348,16711860310),(350,314470321581096005162735452204),(351,134154714497157),(353,1144031413340717084),(354,139100905906228),(355,16644079736),(356,9002857885867558862900),(357,851275997957562420),(358,1121496923536261172),(359,1720444885033271358),(361,9408979022453854183644),(362,572025880273805374),(363,472950223541218124267720343592),(365,15034146912),(366,9002839868169843277876),(367,1117015867253227606),(368,12416639016),(369,136901614297128),(371,1098998719897116820),(372,1121514515252518964),(373,16711622696),(374,136903493353512),(375,13873091080593507033189),(376,130870721258093759498174490),(377,140202833797244),(378,1153045214095073465),(379,954848891298807869),(380,1139514621251829812),(381,1098979475155214388),(387,1098981675520647220),(394,1148554809277939869),(395,117110270623796),(397,101165741252660),(398,86871888371745),(399,14020628943902689624093),(400,1441184868859109405),(401,126459139006569),(402,633902378470018916152197267508),(404,1022420481855488052),(405,1139536064345776180),(406,519972560685190730473846523740230540312606),(407,13909417057456134676528),(408,138552828133500),(416,7748667831708851914846762539794462),(418,140754199961652),(420,544992733543342112),(421,828762947488817288),(422,1153061707776221399),(423,136353871331448),(424,1148554810553540792),(426,117108525670534),(433,4686035992507624710161),(434,9482639878714182238344),(435,1720444885033345071),(437,1022418281489924148),(438,136904567095336),(439,828753051884093586),(440,126458266435614),(441,4686036004055584063548),(443,9298194958170220077161),(444,116560514449492),(445,1459212463857246212),(446,77380661434346622581719092),(449,1657384043480211504),(454,14429896734),(455,14295679076),(456,32702281216349055355289074454683630260444836544516),(457,71632913550755697346813972),(461,9408979012556504358964),(462,981902929958592674),(463,14020088505352818434077),(464,14429503620),(466,6004321187997837674593444545503268),(467,896317491655188616),(468,123709353992340),(469,1148554809278128180),(470,139102583701625),(471,134698496589876),(472,14429601924),(473,1441220604396478505),(475,140202699579596),(476,1761412),(477,139100436029597),(479,1139532215585521821),(480,127556637982760),(483,68177841807427),(485,123707407458356),(486,117112082309172),(487,140204444491995),(488,1139537163924963430),(489,1612345298226176079),(490,9408960997608574615735),(491,1148557008301383839),(492,139103053717710),(494,911231467149363257551010267177),(495,990909030104014900),(496,1153060608130375893),(497,118209849327668),(498,257522056057331805708100116512),(502,990909028358987828),(503,9408979025201693687970),(504,1121513417485820049),(505,9445872513348978516116),(506,77078319285472674971369662),(507,1139542110049198132),(508,9002839868166621528125),(512,123707340333096),(513,64987621964039613358063668),(514,15385134050510213914643),(515,4612172457767430520861),(516,4686017987455299608605),(517,14094753694022233456687),(518,4686035996356720713745),(519,123705594642472),(523,77380587633862830148198610),(525,16711983144),(526,16712015912),(531,128108608659496),(536,15638241320),(538,64382089098034530724585524),(539,15638257704),(541,9799016488),(547,7858875991880922210345),(548,117112149827716),(549,117110606323764),(551,4686036001304657395744),(552,4219251277218595687711611131314309),(554,1044936280432230440),(557,1044935730005311528),(559,101165808263220),(560,12986944727638216015903),(562,628949710179360359769969442876),(563,120960574849172),(565,12282118276),(567,1130537661654278292),(577,6530719425773290381341),(578,4685936921015491215398),(580,1139528367697281054),(581,126035018123768025208995866),(583,623989487504961895269804441652),(584,1139547059529613432),(585,1144030862041358423),(586,15385147559110341468186),(587,1144031967324389497),(588,9445746393866841620625),(589,8322211925),(596,12282003542),(600,118211795263540),(604,876630),(606,959370087072415796),(607,963886878959804444),(608,1013411080959991860),(609,115460311799385593163210783),(612,175926021627949),(614,4464580469338767884317),(617,1117010369560412188),(624,4686036001307274756156),(625,572023680109109265),(629,120960709206068),(630,122408425186410819356295234),(632,1878069769794920477),(635,1121522215592165524),(638,2576128491667288936085707345477676),(643,1697926886896156725),(644,1148557009912299708),(646,828750302098268212),(647,1035945576267456614),(654,8302034749398522790045),(658,1148544912465322129),(659,1008928926440464542),(661,208915598762037),(662,1842040974185308206),(668,108210667240147478122979360),(670,1139537163924217958),(674,1603350193733673028),(683,15436906723),(685,14631420108),(688,1499268),(690,123707407655069),(691,2576175536713622981926657091674158),(692,1139533865389334624),(693,1139547610023633044),(695,125906363392052),(698,136904298651805),(699,1062977070777794724),(708,8412417927876459175964),(711,4686036001304657494057),(712,1139528367697264668),(714,15237582619218283118654),(716,1032508491542867359161358131241),(718,15101280465),(722,13577290084191100542993),(730,1032506372676056076587421311017),(734,9408879910273146044591),(741,9187478468785342161058),(744,1603340298196131876),(745,134705074331846),(746,1121517267924459716),(747,4685927890723740713001),(748,11363649242107258052628),(749,9298122839000980299817),(758,74960152896461116411387933),(763,17181909044),(764,138554371571884),(771,7748194942240954539450896461873196),(778,4058770141607283441705),(779,16712007732),(781,4612149944718371233828),(784,4612149944720518840373),(794,1139511871801630772),(796,8458220411392071066916766610006068),(798,38387195238944505527083025),(803,140204444491828),(809,1139527816062410804),(812,1139511871331786804),(814,1117018613951168564),(815,860291444220592181),(818,572025879065829446),(820,125908443381812),(825,14295867549),(829,4612240021110173220910),(831,1720444882952609823),(837,9150611950002508308521),(839,4686017987454494302225),(843,140204713124024),(845,15385147558008749203492),(856,9002857885867223064628),(858,963856090553565245),(861,117111747141780),(863,959370087072161844),(864,123709890871453),(880,138003005079700),(881,1787965337157812228),(883,1751958533391613983),(884,1148557008503054549),(885,4686036001304657494064),(887,76472859846120726573711412),(894,262474421489161483201370275844),(895,3318031),(896,3481873),(897,3547409),(899,11363649242107862130708),(900,3318043),(903,1441184868859109393),(904,47152719137428306049441824),(905,3547421),(906,4686036001307275018300),(907,3547423),(908,76171071383292465822990389),(909,9335169515514951745656),(910,3252519),(911,1044958822367002760),(913,3449129),(914,16711983287),(915,3547433),(916,1769972931565568044),(917,120960574963764),(918,1783483730447679532),(919,14352044320389790793794),(920,1819512527466643500),(921,1842030525603495980),(922,139102583947446),(924,116560514547796),(929,932352885542494341),(930,124826092304153396034289690),(933,14295408774),(938,123709756710964),(939,3547457),(940,3252549),(942,123709353992244),(943,4949363559028124375487693542096948),(945,16644300920),(946,1013406683718885509),(947,11806943107062380134429),(948,14610298737421724516418),(949,37782326334111841719156756),(950,567611759361752436411184634296069907660844),(952,116560514154526),(953,140202162692303),(955,1139534415614607388),(956,572025878662783007),(957,3449173),(959,139652406239358),(961,16643981342),(962,116009349562505),(965,8707908163811694452869),(966,4464580466589988847624),(970,3514721),(971,3514709),(974,3416421),(975,3449189),(979,1013427027972497541),(990,3481969),(993,140754200363221),(995,65894390205809870962442376),(999,1139534415078768788),(1012,38387453524886736060530736),(1021,1121517267924459668),(1022,544992733543399456),(1026,107598382910851808959569961),(1037,32946955232168386186657838),(1038,126034354072493372836585513),(1043,4686017987454964072479),(1050,202318260559913),(1054,71637267518359673010102420),(1059,140200551833772),(1074,1139527814586032285),(1079,138548934582325),(1083,1013422626704695429),(1086,139104932864183),(1087,4686035995257209094175),(1094,4686036011203349512284),(1115,51177427936563469212387987541813526534),(1122,1387137825308483604),(1139,140754200207543),(1141,4686036011203080978492),(1144,136350113235064),(1147,4612068853535994019869),(1149,136351723847800),(1153,563005482785480745),(1161,11363433064927097757716),(1200,126456051998825),(1201,123159665344633),(1202,123159664599125),(1203,626473226892776360600414953525),(1204,37782953658532082238308398),(1207,3383639),(1208,3416445),(1209,1031441426817859781),(1213,1148557009912430812),(1214,120960574849181),(1215,3383679),(1218,8859074590),(1222,515044718053547153251739172996),(1224,75566055071188231870718099),(1229,3121473),(1230,936835043887792261),(1232,1148557009912398008),(1234,140204713124072),(1235,4464580493528829075485),(1236,4685936921015491280927),(1238,1153022671891398696),(1241,2892097),(1242,1044962122311065735),(1245,139104932864184),(1247,9445881522748867313852),(1249,9408979022453115945148),(1251,4686036001307274739750),(1254,81919253839900),(1258,515045321926098099812703469702),(1261,12987512183940916576288),(1262,100065558036532),(1264,1116974629257904180),(1265,139104663568468),(1268,1143996227424780340),(1269,262470492037476332793191841836),(1270,520002634509160174334723712830690862202886),(1272,1711437685778587740),(1275,1720444883556851799),(1278,12415565864),(1280,3416373),(1283,1153060607593439420),(1285,3137857),(1286,4686035992507624718367),(1292,544992733677715488),(1295,3383655),(1297,15436800102),(1298,1153061707440586911),(1303,14429487134),(1305,1387154318989631508),(1306,16913195132),(1308,3726512548006781517844),(1313,175925887311904),(1315,16711622708),(1319,2150190453584585897409895756611588),(1320,572017632325533727),(1323,828750302903599237),(1330,13134545706772720951337),(1332,125356540403821),(1333,13909417055807135875151),(1337,9445872501804441968788),(1340,175933739204640),(1341,4464580469339237646365),(1345,3547445),(1351,1333121018595975206),(1353,4686017987455769378847),(1356,9408979025202096079020),(1357,38386863039906499495591956),(1362,1711436586065690677),(1365,15790975927630359339028),(1366,7674566190327676371077),(1369,139102516822173),(1371,1135044007711178792),(1373,1720444884832018526),(1380,210015244632123),(1383,38388006945228844958466096),(1386,2150128559605231334346751075393563),(1392,3121509),(1394,127008694296791),(1402,117659959279749),(1403,33249445004553216239992870),(1404,4686036001307274641446),(1406,1540282755446259763),(1409,1153060607928934560),(1410,101165808459909),(1419,33551491928950896100589612),(1420,1035944471051493460),(1427,633901773896676366566932840608),(1428,1071984270166843558),(1429,8117526759769019416708),(1438,38387195225416114324766752),(1442,38387195193889816616108063),(1444,1148555358832672879),(1450,66497856797758229383905413),(1451,68725651120160),(1452,1711437685778513980),(1454,77078245444448234050519202),(1458,37782658519625305644335121),(1460,1720444885033402430),(1461,1720444885033213983),(1462,138550680191037),(1463,1135033560404377661),(1464,1153061709118423103),(1465,14093884498192089202719),(1469,544992733677486097),(1470,1044935729736646788),(1474,1144039658134380649),(1475,125356540371049),(1476,1135032458745421929),(1477,1026937271394050132),(1486,30527664611779644701933609),(1494,15053020599039849799746),(1495,202317321011248),(1499,136354743525417),(1509,8228216247351033626654),(1510,1044962121035686024),(1514,1603420021110669379),(1515,1711437685778587708),(1519,208915598639163),(1520,1711436584052023325),(1522,127008492937429),(1528,66527702065219),(1530,13134568226422474448964),(1531,13134550210374026240036),(1533,210015244607582),(1536,1004420926618451998),(1539,108312969494662),(1540,1441220604194979871),(1548,1720444885033345118),(1557,1044962121573073032),(1559,4686036011203080994878),(1568,115465993148859566548385839),(1579,1139547610023633080),(1580,8523224525002509770911),(1586,100066027610165),(1594,1139534415078654100),(1597,1148554809546907832),(1598,175926021685289),(1601,14765695109),(1604,13577290084191100600337),(1606,16711983288),(1608,1720444883556900895),(1609,7637744759774295195784),(1612,101165808386183),(1613,1035953270835585129),(1620,25233924137),(1621,1603340847884836900),(1622,68726255165481),(1623,1121517267790217349),(1628,1715941285204647998),(1630,120960574529669),(1632,1013431976714281105),(1636,105015575683230),(1637,1148545463832297679),(1640,1013430876867518624),(1647,101165808377992),(1648,27918278760),(1656,139102516387973),(1661,1607818055877165076),(1665,1098995421161300116),(1669,17181909221),(1670,14130701413602044952646),(1671,1711436586065633333),(1672,139654017433777),(1676,1148554810553598177),(1677,122060220809351),(1684,9445881521098660233422),(1691,1819524075560099884),(1692,139102651064525),(1693,139102651064477),(1697,125908847091925),(1708,1044962122310926471),(1714,1657385142991847465),(1715,1711436585126035509),(1720,1044962121103302792),(1721,1441205211233746973),(1725,4686017987454964064273),(1744,4686017987454964064285),(1745,65894058047297112000012422),(1747,13134644787616005259300),(1753,1103486374659940518),(1757,97318457409577),(1762,123705862881296),(1763,9371648620262064889941),(1765,4464580469338163879953),(1771,9445872513899338244253),(1772,623991905946860888497117528197),(1781,9408956494009484279928),(1787,71939646596756617003720870),(1801,1657384043480358929),(1802,136351723749406),(1803,1720444883556876319),(1806,1144051210187161700),(1808,1153061709319626942),(1809,123709085368336),(1811,136905574121655),(1814,136349240860792),(1817,1026943868463816800),(1823,125356607307806),(1824,1720444883556818975),(1829,1144015471160565886),(1833,1153045214430625949),(1845,136904231559264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753176 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e40a2808d13a9 0x1b0411984391982 0x1ff425f817502f6 0x16dc66589b50182) (w 0xa542d9866102c2 0x24742aa8331061a 0x11f413e82690bb6 0x24062812503d2)) (q (w 0x494156812508fa 0x3160bf8c008183 0x3c60788b550315 0x22c4ea80a51b75) (w 0x10e44ce80870eca 0xc8441140879006 0x301c0c5408b96da 0xe7411c85d3077a))) (q (q (w 0x55c26285410282 0x2d246b2412582be 0x15246d1841f0d0e 0x1f1a0a0c51119a2) (w 0xe40a084c50a82 0x1c3c19982fd024a 0x16cc007817b16f6 0x42408580ff03d2)) (q (w 0x58443b851101ce 0x1cc0438073005a 0x58407f810900f6 0x22c07387d10f7a) (w 0x1a3465487d50eae 0x7a413e810b05e6 0x1d5c04581970182 0xbcc3468ca90faa)))) (q (q (q (w 0xe3413e81e90216 0x9cc6dd402d8216 0x2c140d340398162 0x1ce1008143032e) (w 0xc944df80c30429 0x21e36886810382 0x1ad42ef84bb013d 0x1cc41580870662)) (q (w 0x741008669123a 0x9f4060800f11a6 0xb601681e908fa 0x2c0c2ce81450a99) (w 0x972039c6d10256 0x2c64b1808b805a 0x30641487771ca5 0x1aa42b685710021))) (q (q (w 0x3f419282c90d62 0x1b441088201010e 0x2344095859d0d02 0x212c06082a3075e) (w 0xa54095859d144a 0x16cc00789170da2 0x460f480b1005a 0x160c202867b0c45)) (q (w 0x79423a8581072e 0x2bf2043c0050886 0x35c37182bb0096 0x401088b68097) (w 0x1c74043804a8043 0x35c51984748097 0x81c0308005008e 0x1c3c0b280210096))))) (q (q (q (q (w 0x16cc18682a31486 0x2a0c39387570f96 0x1ef43e4896f0faa 0xa1c19c8ca90fa2) (w 0x1637387050dee 0x1ce417b819708bd 0x14100801d1486 0x1f543ab88e51222)) (q (w 0x2c40f488d11952 0xb404589090022 0xc4400e8a42800b 0x863ea875704e2) (w 0x234401080050ee1 0x7a401680111952 0xecc00e835e800b 0x234414a8005008f))) (q (q (w 0x4465487d50eae 0x100a002c02d03d2 0x13ac07786a30212 0x34e41db80be8023) (w 0xc34098402d801e 0x1b82025c38f11c2 0x34a407f807b01da 0x156c1bf84451a36)) (q (w 0x1b740028773069a 0x1400d802d0cc2 0x10c40e6822a80c3 0x1d3c53c408780e2) (w 0x145f280608117 0x2c60778d0280c3 0x28d205fc1c3088a 0x146c2ad80051a72)))) (q (q (q (w 0x12a060c0610a3e 0x198c3ea87cb1506 0x30434680050216 0x5b400183228183) (w 0xd22060c0c1000a 0xc4a0886f0b62 0x146c2ad86731a72 0x30e00280610a3e)) (q (w 0x16cc061830d0691 0x19cc18e40c18182 0x156c29180050182 0x306030851f0a36) (w 0x111406081c30161 0x147c28d855b000a 0x184288806300c2 0x18e6e3891880c3))) (q (q (w 0x1af2058c3bb11c1 0xaa2053c6b7014e 0x42c46f864d083a 0x25632180948183) (w 0xec2061c10b11bd 0x148c1f740d781ba 0x17d432f40dd801e 0x142436783b703e2)) (q (w 0x193403a897b07de 0xbac17640ed801e 0x20dc65e834e824b 0x256425684b5122a) (w 0x1b620a0c0c1093a 0x10743e1837f076e 0x14bc24e85cb0baa 0xde41444157801e)))))) (q (q (q (q (q (w 0x5040ab84ad02bf 0x3060608a350182 0x2114070811300f5 0xc34540e19046) (w 0x33ec5324113922a 0x3a441841418372 0x596074882e82af 0x20620b6c5210431)) (q (w 0xb0c3bc816d01d2 0x5040b2838b076e 0x1fec1ba80cb02ae 0x1d418685cb0baa) (w 0x12d4089815f001e 0x30424e868d095a 0x1ef446280588227 0xa543a787531402))) (q (q (w 0x204c3dc8e1280b3 0x20f440281950f3a 0x5062d785590bba 0xbfc3578b170725) (w 0xa5451c82fd0612 0x1ef42ff8d6482bf 0x1662d4875300b2 0xfbc3678dd7076d)) (q (w 0x55a0b2c00f0d02 0xf920abc0750286 0x55c418830b030a 0x350c1ba89390b5e) (w 0x1d414a85d50ff6 0x24e40bf8a3882af 0x3740b282fd10a6 0xaf206ec0750a12)))) (q (q (q (w 0x26c528830905fe 0x25341b888f5128a 0x12ac418845701ba 0x55c132849f095e) (w 0x252c060849d052a 0x37606180750226 0x5fc0dc81711955 0x17745e582fd121a)) (q (w 0x25ec1f7850902ca 0x23420abc00f1232 0xde4468416d826e 0x30c24e80cb0ff6) (w 0xd5408b88e082e3 0x105a0f2c9170ff6 0x111434086cf02ca 0x55c3fd83550efe))) (q (q (w 0x6b408b80e082af 0x1fec6578355052a 0x7940ab8143088a 0x2502070c16d093a) (w 0x17540c28a39070a 0x127448b883910de 0xe144a1411781c2 0xc2c0c285d51472)) (q (w 0x18e24e883b00c6 0x111465780d70ff5 0x27aa0abc49d01af 0x14c40e38ac91226) (w 0x1644bf8a010842 0xd8451c874d0e9e 0x12cc251830b030a 0x239458c8829052a))))) (q (q (q (q (w 0x3b403181571222 0x12740b880e1022e 0x30c03a81130182 0x3140af405981ba) (w 0x42c471868107de 0x127451a864d0252 0x3c22b84ab093e 0x2504392828880c7)) (q (w 0x3872062c06308a6 0x19341728e270d2e 0x235c0b288e281c3 0x127403180c501c2) (w 0x25fc1a0870680c7 0x35943e087b71506 0xa542768bad0fd2 0x1ccc39487490252))) (q (q (w 0x3e402781df0e62 0x6b42fe85a90bae 0x2c4422404f852a 0x18c14a81ad0216) (w 0x20bc392828c80c7 0x20cc076883b009e 0x12ac22b806302b6 0x164229849f095e)) (q (w 0x30c08980c1093a 0xc4a0404f81ba 0x18e00d806880b3 0x1b4c1e785110345) (w 0x30636981a08163 0x942062c04f05b5 0x31406ec6d50132 0x8341ad40e1893a)))) (q (q (q (w 0x3e619e884481db 0x236418681138b1e 0x45e0858075020a 0x42c08b80c111c5) (w 0x3840ae849d032e 0x1ea060c0c5009e 0x1f4582810919be 0x314060819705d6)) (q (w 0x31606b816c8183 0x13a428980f91535 0x34c18582950346 0x1b5404c887d1046) (w 0x12ec08588228133 0xb6c24e809902ba 0x57443e88e281af 0x2c406b883b0976))) (q (q (w 0x20ba058c49d05b6 0x21bc25d80d78076 0xbac20d89bb02ba 0x30406282db0162) (w 0x13e061804f093a 0x17e2047c605011d 0x10c404385770502 0x2c60078240810f)) (q (w 0xbe2060c00f0595 0x3c5be40c5801e 0x3e6007843481c3 0x219208bc00f16b9) (w 0x3c5954157801e 0x57e007816882b7 0x94a0b2c00f0f09 0x3c0194169801e))))))) (q (q (q (q (q (q (w 0x5c600781a68067 0xb5a0d0c00f03c1 0x3c11141a3801e 0x69e4cd8d66801f) (w 0x2860bf84fb0141 0xdb20f0cac90295 0x135c06e41e585c6 0x2114392885081bb)) (q (w 0x37606e80c283d3 0x1a541318a4f0169 0x179450f897117be 0x1d343a780cf01aa) (w 0xf9422c8a38816b 0x2d6419e8cb8840f 0x24e44a188510cee 0x85618680750076))) (q (q (w 0xdd40d8803d0781 0x1f42a28cab007b 0x193447042198bbe 0x42c175841d0cde) (w 0x1e7c10c88d88447 0x235c2ef8d670fc2 0xbac20e810b0446 0x236210cc0750836)) (q (w 0xe32111c72500ea 0xa5439288e3035a 0x57408c88d48457 0x44a08cc7250456) (w 0xc3439288e3020a 0x46610c82230232 0x1dac1b08b570169 0x23840bf830d013e)))) (q (q (q (w 0x16a425c88d103d2 0x23642ac8471052a 0x342c08c86cf020a 0x4a410c80030e4a) (w 0x4640c182db00ea 0x288a05ac04f0186 0x6b4422411980ea 0xa54082810b11c6)) (q (w 0x26208cc2190232 0x1b5406e82f500a2 0x6c009816d1376 0x238c46b88d5195a) (w 0x30c05a81190432 0x2362028c10b009e 0x32b44a5869705ca 0x81a04cc0751272))) (q (q (w 0x3760bf85a9052a 0x2a641df8cc91c41 0x37417e8c650a12 0x1b3c0b68105108a) (w 0x235c65688e1005a 0x26610c810b0132 0x235c49582e507a9 0x1a5c0248e6a81bb)) (q (w 0x26406e8cad02ba 0x13c05a80510432 0x14040f9404f8186 0x562028c677072e) (w 0x18dc2374037806e 0x2442f983fa8133 0x7b421385968123 0x320c47d40b58aaa))))) (q (q (q (q (w 0xa5410680468187 0x33c40ad40478cee 0x256a06ec4dd01d2 0x281a08cc8df0bda) (w 0xbf426e8ab30db6 0x215c3bc809b12b2 0x245408c88370206 0x24944ad88df08f6)) (q (w 0x245204dc52f009e 0x13d43c1411988f6 0x2ca0acc04f124a 0x104408b829d0112) (w 0x23ec0378413082a 0x1f4061871b085e 0x3740ce406f8d02 0xb8415b810300de))) (q (q (w 0x11043a2406f80fa 0x10945d68ad50cf2 0x118429a83390e66 0x1d5c3ca81551812) (w 0x2d5c3f387db0fca 0x69a044c4b5073e 0xa646418361093a 0x20dc0ca881311f6)) (q (w 0x24944a788fd0112 0x40c42b8159009e 0x1f417082b702ea 0x1bc4ac85df061a) (w 0x24fc297809b11be 0x1140d2406f8006 0x1ef41ee8a8f0412 0x1d443a9879d0e46)))) (q (q (q (w 0x6141858a430e9e 0x2260dc85af052a 0xf9417e814112cd 0x215c4be817f06ea) (w 0x20dc074815709ba 0x16bc4ac86810112 0x24fc0378295195a 0x46404d84530006)) (q (w 0x2ca2037c04f124a 0x3f421d409b8c16 0x30e26780c28167 0x45e42b824b12b2) (w 0x150c3708b7116c9 0x320c1c38deb093a 0x256447d811b015e 0x204c08b895b0186))) (q (q (w 0x24fc0ba819b0616 0x24940208103056e 0x20dc03e82e1009e 0x237c03789330802) (w 0x73438f8086815f 0x37da043c4310712 0x25242cf85fb03da 0x108c1e983830c4a)) (q (w 0x204199833915aa 0x253c47e829916ca 0x2ab2040c5df02f2 0xef40cd89d5082a) (w 0xdd404088130872 0x51c22e807f07ce 0x287c3bd87bd0292 0x1f6c3f087e30e26)))))) (q (q (q (q (q (w 0x24fc2ef8d670fce 0x5e447d8107010e 0x12ec18c810310ae 0x124421e849b01a6) (w 0x100441b80af122a 0x24cc027892500fa 0x1fe46f82e100de 0x1242040c1790365)) (q (w 0x282c5b440af899e 0x10448a411786b2 0x2e7449f4119927e 0x3b448a862f0082) (w 0x5dc18581d1067a 0x237c08188570a06 0x24944ad806f1266 0x1fc4098297009e))) (q (q (w 0x7f412140ed906e 0x1bc499819700fe 0x278c0fe80328283 0x24944ac849b0922) (w 0x1fc0378933009e 0x124467888fa828f 0x52410b89588293 0x3b446f810310ae)) (q (w 0x256c03f804f124a 0x320c16340ed9026 0x24cc0278491015e 0x4044a440af80de) (w 0xef41e283950b6e 0x2aac3cb845d06ea 0x245421e80d30976 0xc64481893f0082)))) (q (q (q (w 0x23f441b80af12b2 0x24944ad807f129e 0x1bc4998439009e 0x51a057c0ed00f2) (w 0x3b602789590292 0x140c46f833d008d 0x2bc076876310ae 0x13c492895b00fe)) (q (w 0x2be47b8118808f 0x25640c08119995a 0x1bc4998191051e 0x51e03f8297008e) (w 0x30e49980c30921 0x25640bb81191265 0x51c42b88df0186 0x13c037807f052e))) (q (q (w 0x2ba061c8371026 0x215c14a8cad02f2 0x66c14789590ec6 0x24cc03f88370186) (w 0x502057c04700de 0xd2a061c0af0206 0x65c46f8e2d023e 0x4660378933015e)) (q (w 0x167c6ec878b006d 0xe2436685fb0c4e 0x46438c88fb05a2 0x1a1c4c88e2d0696) (w 0x152420f859d085a 0x1ef414b8cad127e 0x237c186870f0ea6 0x215c03f80ed1026))))) (q (q (q (q (w 0x54023828f0186 0x1bc49980af032e 0x21402f80ac802b 0x27ac37d86e3012e) (w 0x3542f2872f0ed2 0x2d5c5ef83fd019e 0x1274360876b013e 0x1c040bd82970286)) (q (w 0x1d3c4b882630ea6 0x23ea01bc30d0e1e 0xdc00a8deb10ee 0x204c061885711be) (w 0x10448a894f11fa 0x3b40238cad127e 0x1bc499807f015e 0x23ec1c48742802b))) (q (q (w 0xe405c40378d82 0x37ac04683810122 0x1e446f80371982 0x32b449f80150872) (w 0x1fc057819701da 0x56023806f1266 0x1a01bc8e7026d 0x2c1504039809e)) (q (w 0x224422841d00fa 0x238c468838f04f2 0xe424d8075009e 0x2adc1764047802a) (w 0x17e20e89a50662 0x17c4688089071d 0x11c24d8015009e 0x1c944a140478072)))) (q (q (q (w 0x1be001893880bf 0xe5c212805513d5 0x83c31383370c5e 0x2cf42fe89f71576) (w 0x2fec0e3806f0b52 0x28043de805f09e6 0x1d3c3a98a1f12fe 0x22414a8a430e9a)) (q (w 0x36c185812900ea 0x15600a849b026e 0xb8c06d89a1122d 0x1b3c01b407f883a) (w 0x1fc044813700b2 0x61424d801500aa 0x186a023c039008e 0x1f44868621007a))) (q (q (w 0x494487841b05d6 0x107425a831900ea 0x29a201ec47b002a 0x1a6c0d888d109ee) (w 0x290c47b80cb0e9e 0xc6414a876b0e22 0xe402384b5007a 0xe4201ec185002a)) (q (w 0x1a545f0862b0cf2 0x1d3c2d48a1f12e2 0x17342f2806f0e9a 0x290c5ab80cd01a2) (w 0x36c3b58711195a 0xc6403a847b026e 0xe400a8129096a 0xf60c2803d008e)))))))) (q (q (q (q (q (q (q (w 0x17f414f81031031 0x1a5c06d883b052a 0x20c424d88391052 0x962023c2e500ea) (w 0x1c94023858901b6 0x13c41580151046 0x40c4114047807a 0x1a401e8047063a)) (q (w 0x11e2808968807b 0x1560cd8077056d 0x80a037c6d50449 0x1f0c2e0812707c2) (w 0x1b542678c570ad6 0x14bc0ae804f0e6a 0x5203bc015007a 0x57403b803d10fa))) (q (q (w 0x1de01e80150a5e 0xf401d804111ad 0x1fe03b80150632 0x21c0e882a11089) (w 0x238c46882eb00fa 0x1074346864f1a32 0x1fc01c803b11ae 0x1dc18c803d002a)) (q (w 0x12ec0818214810b 0x1b4c0f280db026e 0x5420e82e30ce2 0x21603b803d010a) (w 0x4f423987ed014d 0x13c447b85fd0202 0x234447180d30976 0x233418c88d911b6)))) (q (q (q (w 0x342c46b4087852a 0x32b401c80870da6 0xf403f801500ea 0x38fa03fc08500ee) (w 0xc6402f80810e4a 0x1b4c01b4087995a 0x542298039010e 0x21403b807f007a)) (q (w 0x21e03a8266806f 0x4f40808473014d 0x2142044c3190bfa 0xf3c685859d144a) (w 0x2ebc044805f0da6 0x23dc3dc87ed02f2 0x4dc06984bb09e2 0xe404385a90252))) (q (q (w 0x1dc14a8cad006e 0x5403f803d010a 0x1fe3ac8022806f 0x208c1718c8d01ad) (w 0xf403b830d002a 0xc2c4403d806e 0x16243928822810b 0x5401b8077007a)) (q (w 0xf60928014806f 0x75203bc18901f5 0x112446c4087997a 0x54559807519e2) (w 0x55c01b4089806e 0x2462248ab2811b 0x6b4678808d108a 0x2240348295006e))))) (q (q (q (q (w 0x1b3c1f94089807a 0x244471408d81d2 0x13740448cf1011a 0x1122044c015006e) (w 0x3a43288469197a 0x299403f8286811b 0x1c9c3ce82350412 0x14d43cc87910eae)) (q (w 0x1274081885909ea 0x1742f085e3011a 0xfc440a81870852 0xa5402782b90936) (w 0x1d44a585a912a6 0x16447081b9002a 0xdc01e80690112 0x5415c849b02da))) (q (q (w 0x3a42b5405d809e 0x126c02e816d0026 0xdc00a804f0572 0x1763dc8c888027) (w 0x32b40018e3f071d 0x1a427a803d0026 0x14d203fc04f000e 0x2a4214870f1366)) (q (w 0x40c406849d10a2 0xe3c00183f1011a 0xf41868cad00fe 0x1a40098037002a) (w 0x1944175803280ff 0x21c04688d68113 0x4c186803b007a 0xdc03f84d1002a)))) (q (q (q (w 0xec0b680148077 0x13c034800708f6 0x1dc07282a0807b 0xf0a03bc84505d6) (w 0x140c1d3840d1c46 0x1dc0cb82eb00fa 0x1de200841d061a 0x65c17583151c95)) (q (w 0xdc00a803900ee 0x236201cc013007a 0x32b403a89390e4a 0x6dc37e8d0c80ef) (w 0x18c415384fd0c0e 0x4f415d88c50582 0xcec2fe85a90cee 0xc3414a86eb066e))) (q (q (w 0x1fc27e849480ff 0x161409a85e50f52 0x34dc1cc87090c2a 0x231431882a7116e) (w 0xcf42fe85a90576 0xa5437583370676 0x45203fc30d027a 0x1ef460c89f7008e)) (q (w 0x11e3ed87e312fe 0x2d64295845700fd 0x1bac19d8337008e 0xa54186816d00ee) (w 0x17c47140478252 0x1c0238197062a 0x540278039195a 0xec00980370286)))))) (q (q (q (q (q (w 0x14f44a54013807a 0x20e4017882a802b 0x212c0328806806f 0x58c17840399052) (w 0xc14152867f067e 0x19dc3e4897f0faa 0x16140a585868077 0x11e0f382d8807b)) (q (w 0x234c027c06111c5 0x2534030891e80bf 0x2134030885a80ef 0x21e1d688e080ff) (w 0x30aa01cc02f0071 0x246572808d8b3a 0x25e4a180611239 0x29e486823b11a1))) (q (q (w 0x5ca054c0050525 0x16ac30481df0676 0x24dc00d8918815b 0x197c0f840af80c2) (w 0x151c0a283a9029e 0x1b44039825f0b3a 0x24a416989c30256 0x15a40178657003e)) (q (w 0x1ce00980af0152 0x2be41d80611055 0x156a05cc0051231 0x81404c80170276) (w 0x2342061c4d10752 0x30a00dc8d30036 0x32c06340c3831a 0x31e18685df0356)))) (q (q (q (w 0x2472067c47f0025 0x34600985ad0216 0x1f40028d110055 0x8ec20980690082) (w 0xb8400981ed016a 0x104085891e8083 0x242068c59f01a2 0x167c719891d00fa)) (q (w 0x234a048c0130b5a 0x246048805b01a2 0x24604880d111b1 0x482068c4091099) (w 0x10dc04640d38506 0x19dc687408d80fa 0x35e204800881ab 0x1c452b40db8026))) (q (q (w 0x20ac0cb82e10952 0x36e469806901b6 0x4c076c0c719c1 0x195c08d8b268203) (w 0x1b443408a73003e 0x1448e8101124e 0x1a400980db1252 0x2b94046401f8122)) (q (w 0x7c048ca23011b 0x109c020401f80d2 0x24400f891f11a6 0xa641b1401f80d2) (w 0x154081880d10a2 0x4c5c385ad05c2 0x29a419e8e3e8083 0x198c10985070bbe))))) (q (q (q (q (w 0x7c034830d0082 0x138c42c40418026 0xb8402a8103102a 0xbc0208b8911c2) (w 0x106009801f00d2 0xac4258483097d 0xb840f681030802 0x21c21b807d0026)) (q (w 0x198c3e5897101aa 0x7c034847d08e2 0x1044868b8b0026 0x106009801f08fa) (w 0x26c22d87a701c1 0x2460f6859f00fa 0x21c46b8b8701d9 0x2e1206ac01308e2))) (q (q (w 0x34a048c0130122 0x100415b802b10de 0xb84009807d086e 0x2e4017809103da) (w 0x2e406a801308fa 0x1a4009847d0082 0x2460018041803e 0x1152069c1ef1ab1)) (q (w 0x7b405a84131a22 0x156415680a705c2 0x1040098005084e 0x7c23e809108e2) (w 0xa643fe40418026 0xadc40781750646 0x1a428782e100aa 0x11c40208015061a)))) (q (q (q (w 0x236403e8013003e 0x10428780030082 0x10600f84710026 0xe32048c00911a5) (w 0x22a048c0910216 0x7b401585ad018e 0x5fc04b805f05c2 0x4c18680910ef2)) (q (w 0x2132045c43700fa 0x5d41418103104e 0x7b415b802b0b5a 0x4c469891d05c2) (w 0xe82015c43700fa 0xe8c08483c1070e 0xf646414091886e 0x7b4494809b0952))) (q (q (w 0x24446989270056 0x10400184370116 0x15fc020847f0afe 0x14bc4b1402b8026) (w 0x4c015857f0082 0x26e24088d08117 0x104015808b0216 0xada015c0130afe)) (q (w 0xc06a40418166 0x29e14c8dc48117 0x1d5c05380c70ecd 0x198c3fe87d50f96) (w 0x1040ba830d0006 0x33c03482e100aa 0xac191808b0026 0x382045c0030026))))))) (q (q (q (q (q (q (w 0x2ce03e80a78016 0x15441c8dcb1029 0x5d406780690802 0xddc04382e10082) (w 0x4c017802b0116 0x12744ed86cc80ab 0xf464185fb0c3a 0x63c42683350952)) (q (w 0xa6414883331012 0x20ac1858a7b1ae6 0x249c039868101ba 0x31c50f87950a72) (w 0x1f2c3e487d30eae 0x5d42a986630faa 0x2cc02080970b3e 0x1dc49084530006))) (q (q (w 0xb8449480130056 0x22039c05511a6 0x24740ba85a31526 0x234c17080030082) (w 0x247c0398013061a 0x1ca004c02b00aa 0x249c06e882b01ae 0x24742d18009010e)) (q (w 0x15448f80130006 0xd424940098056 0x106009802b0012 0x15600980090559) (w 0x212a039c48100d1 0x100408184bf0102 0x33c034847d061a 0x10402a80090026)))) (q (q (q (w 0x12fc0de848880ef 0x33c2b484010206 0x4c03b8331002a 0x10402a80090056) (w 0xec12487328083 0x4a419e8a93039e 0x1d5c18680130cee 0xee3e589710faa)) (q (w 0x213425d817910fd 0x246c2008103097e 0x24a4484830d0902 0x4c0158009006a) (w 0x12fa02ac04111a6 0x100412b810301a2 0xd4494808712c6 0xcc402080130056))) (q (q (w 0x4a004c00900aa 0x12a01ac009009e 0x1f2c3ea8a830d1a 0x28ba020c0130cc6) (w 0x34ec15f882304f2 0x111402088e10cae 0x30ba01ac0350012 0x1a541f4833d0076)) (q (w 0x4c33b8aa5061a 0x18a01dc7cb12e2 0x4c04d8009006a 0x33041458802806b) (w 0x132456484e90296 0x17f470b859504aa 0x102419e882309ae 0x25fc25c87d50eae))))) (q (q (q (q (w 0x2423886630f92 0x11c400f838d0026 0xd4470800911aa 0x4c004847100be) (w 0xd9c01d838c8083 0x4c33187c912fe 0xd40048471003e 0x1f2c4b880410a56)) (q (w 0x11c402f80130cc6 0x258200fc0130012 0x7e00f80130056 0x7a015c4090025) (w 0x2382004c0090216 0x1de4468882319e2 0x4c42284810056 0x3fc084807b020a))) (q (q (w 0x1a4009847100be 0x1a3c422401f8216 0x4c0048661045e 0x3fc082807b00be) (w 0x2433081fd1932 0x65c0a1801308e2 0xec200fc10b003e 0x7e00f80d901ca)) (q (w 0xd6422802b1045 0x106004813f0025 0xd600f810b0069 0x1fc0bc84cd0011) (w 0xd4057801308e2 0x41400f801308e2 0x7e00480130b66 0x4c426802f10b1)))) (q (q (q (w 0x7c0434035803e 0xc48e404b8026 0x24223838e809f 0x2142025c04b0026) (w 0x12c15640558006 0x6ba025c013003e 0x3a426e86730132 0x4c00186570cc2)) (q (w 0x18c4d3882a80c7 0x7c03489270012 0x2992031c0130d66 0xbbc00a87cb0f3a) (w 0x5c1ba819903ea 0x82c23380030c8a 0x4c0048ab30ce6 0x13740748657003e))) (q (q (w 0x18c494804b006e 0x4c00f89271212 0x4c0048069134e 0xb9c00684a880c7) (w 0x12c0cb80e90462 0x242449384cf0cae 0x1f3a006c063003e 0x27b203bcc7512e6)) (q (w 0x1dc065874b0086 0x2a0c2cc897f0332 0x1f2c3e488090326 0x198c02080350faa) (w 0x4c00481290056 0x242449384cf1242 0x18c006882b0616 0xa8c01a4041803e)))))) (q (q (q (q (q (w 0x20ac020892907ae 0x24240318295001a 0x249c02580130012 0x7c4b2800d803e) (w 0xacc25440358026 0x35ec63e821d05fa 0x1d5c054804b067a 0x4c14a86630faa)) (q (w 0x114c2c884d70012 0x7c4938035001a 0x106081804a806b 0x114c01a80438912) (w 0xd600f8927001a 0xae01581030911 0x3422980a9006a 0x7c0258013124e))) (q (q (w 0xd62408908801b 0x340048cad009d 0x1a401a804f803e 0x25a201ac01f0026) (w 0xcb419b8295065e 0x1d5c4bf840b0076 0x129425b87d50f92 0x125c23288eb0cc6)) (q (w 0xc3402780051212 0x2409480350a5e 0x1a3400f89210026 0x11fc034400d801a) (w 0x5c201ac013001a 0xdc025803b823a 0xde01a8013003e 0xd4025803b0025)))) (q (q (q (w 0xde0048037010a 0x1e3402280cd0051 0x2a3c2ec881d07ba 0x1c9c23e830b052a) (w 0x1f2c3ce87d51506 0x3433187d10f7a 0x16400481b90026 0xdc009800d005e)) (q (w 0xa8c08180548053 0xc642da804b052a 0x198c3e580370052 0x212a014c0130012) (w 0x1448c80411af6 0x4c006847d0052 0x114201bc009052a 0x41c39c85b7179a))) (q (q (w 0x1e40328e4107a2 0xdc10e80390872 0x25fc025806d032e 0x1448c86630f92) (w 0x11f40148917003e 0xac01a8013001a 0x1448c804b003e 0x3423e8029122e)) (q (w 0xcf4127402b8026 0x1f2c3ce81290a06 0x246433187c912fe 0xac48681b9000a) (w 0xa4009800d08fa 0x245c00f80430012 0x4c006847d0052 0x7c5b58770803f))))) (q (q (q (q (w 0x198c3e4897f0096 0x11f401480051232 0x4c2d98013001a 0x291c00840098012) (w 0x4e2006c0090bee 0x4e00480f301c6 0x44a00fc0090cd1 0x13441ef402996da)) (q (w 0x244fe402b8012 0x1ec03881b4806b 0xdc02b8226806f 0xbec02d843100fa) (w 0xd400481cb03b2 0x237c001809a806f 0x3264286807a8073 0xee00480e7032a))) (q (q (w 0xe4020c00903a5 0x18d4073836e8073 0x126c15c40438012 0x12e0048138808b) (w 0x62a027c00902dd 0x240dd40558012 0x16600480f480af 0x3da02dc00901d5)) (q (w 0x2407940638012 0x1b600481be80cb 0x70a03bc0090381 0x240ec40798012) (w 0x216004821080ff 0x8f2045c0090471 0x2415540978012 0x26e00482c48133)))) (q (q (q (w 0x1caa057c0091399 0x244ee40b38012 0x31e00489e0816b 0x291a065c0090591) (w 0x2406040cd8012 0x33e00482cc8183 0xb72068c0090c2d 0x2406240d58012)) (q (w 0x35e004831e818b 0xdaa06cc0090651 0x2411f40db8012 0x38600483ae81bb) (w 0xf32071c0090459 0x241fb40e58012 0x3ae00480f881d3 0x17da076c0090d61))) (q (q (w 0x2425840f38012 0x3de004856e81eb 0x37a07cc00906f9 0x2432c40df8012) (w 0x456004865c8203 0x57a08cc00913d1 0x241a2411b8012 0x47e004848e823b)) (q (w 0x12f2090c0090655 0x2435f41278012 0x4d6004839a8257 0x3ba09bc0090755) (w 0x2400c40ef8012 0x4e600486ee8033 0x9a09dc0090ebd 0x2409140278012))))))))) (q (q (q (q (q (q (q (q (w 0x4f600483168247 0x1d7209fc00907c5 0x2432941418012 0x51600486388287) (w 0xba20a3c0090ea9 0x2410041498012 0x5560048646829f 0x39a0abc0090635)) (q (w 0x241f640e78012 0x56e00484c082b3 0xc1a0afc0090395 0x240e441638012) (w 0x76004801c82df 0x3220b8c0090341 0x2417d40c98012 0x5de004826082e7))) (q (q (w 0x7da0bdc0090895 0x24207417f8012 0x60e00481da8303 0xf2a0c3c00903f1) (w 0x2413641898012 0x3c600480f08317 0x2fa008c0090021 0xacc1dc40098012)) (q (w 0x5760ae8958817f 0x129c21f81330915 0x622099c67d09fe 0x12420c6c857006a) (w 0x24520c7c331008a 0x1449440b98172 0x2b40714193924a 0x368416a8c7d02fa)))) (q (q (q (w 0x17f42d98295067a 0x25fc3de8ac9071a 0x1f442fe8757143e 0x198c46c87d50f92) (w 0x1402f85b30436 0x236c001804111be 0x126201bc03708e2 0x2fc36084d70dae)) (q (w 0x200c3ab8c7d05fa 0x35ec3ea81751046 0x237c33188271b42 0x238c19e829511aa) (w 0x2db40a488028083 0x17f447081170146 0x1d406688d91376 0xa5446a833d0082))) (q (q (w 0x78412a404191c6 0x28e4bf85fd0b2a 0xdc156841b11bd 0x37c01d40ad8006) (w 0x44c411880305fa 0x31ec47181d1042e 0x63c469807f019a 0x237c03a88d911a2)) (q (w 0x2b40018037055a 0x2b6422803911aa 0xab446f80cd0311 0xe446a8003006e) (w 0x5cc03d4037815a 0xb840af807f01ee 0x11ec0344039806e 0x2b64b1891480ff))))) (q (q (q (q (w 0x7ac13781690441 0x57c042803900ce 0xe601b817705c2 0x11c4033c0f70951) (w 0x126c58c40bf806e 0x640018a0d053e 0xdc05f801f003a 0x45200cc039052a)) (q (w 0x7c00180b908fa 0x1c9400c8037017e 0x2a40c74019806e 0x19c01b401f8662) (w 0x19e23e8e148073 0x2a600180bf12c5 0x212c054814f0311 0x6401b8003122a))) (q (q (w 0x6403380368007 0xdc39280390006 0x18c0b7804a8007 0x3d403d401980f2) (w 0x234401bc10901fe 0x19e085803991a6 0x290c054c18b0951 0x1d5c00e817b05fa)) (q (w 0x24742d686630faa 0x242449280bf8006 0x1cc01cc03900ce 0x114c16f810b11be) (w 0x5bc02b40398072 0x18e095807b00c6 0x200a033c1830071 0x13ec19e81950c7a)))) (q (q (q (w 0x42c422813f11b2 0xe40668075020a 0x42c46b40df80ce 0x4cc4f540e38006) (w 0x1094187830103be 0x2cf424287ed07fe 0xcf464889a90142 0x208c146884509f6)) (q (w 0x5d425c8105052a 0x340b680e30216 0x1acc07986d9027e 0x19c066812901be) (w 0xe403a8a230072 0xe4330800700d2 0xe6001819e801b 0x2452033c47b02d9))) (q (q (w 0x54c0ac40a188fe 0x3540eb40df960a 0x11a4324812301c7 0x1a8c07ac0031906) (w 0x75c351815881ef 0x1b406780d5009e 0xc08e80cd010a 0x3fe04388de819f)) (q (w 0xb8404280190ac1 0x3423880ff0213 0x24fc0cc89408227 0x8a400541158006) (w 0x2e00184710afe 0x1d3c4bf879d049d 0x31641ae88570e9a 0xc4005894900d6)))))) (q (q (q (q (q (w 0xbf406281b103ae 0x4f40a7802f01aa 0x4a401380ef02f6 0x126c07084f30d66) (w 0x742388115010a 0x44c0018295176e 0x284006847101fe 0x237a005c00d0936)) (q (w 0xc6006847f0212 0x21403583f906e5 0x1acc46f8949029e 0x177c23f807908a6) (w 0xc427980390352 0x2b2005c00b001a 0x34005847108f6 0x107403e83c28017))) (q (q (w 0x239c07780f68063 0x33403688d702f6 0x1c5c0b340398006 0x12143fa830f03be) (w 0x211419e8c91168a 0x1094214880302ae 0x12741ec82b507fa 0x208c14a818501ea)) (q (w 0x3bc06788db11b2 0x484036807509e6 0x33409480030b5e 0x3401381250072) (w 0x3cc00540398016 0x1acc01c868d0db2 0x1a4006800b00ce 0x21440c880fa8017)))) (q (q (q (w 0xcc41783130102 0x3bc0058079006a 0x65c021400d8006 0xe60c4884c8067) (w 0x2112021c1810015 0x3ea033c4710986 0x20da035c19101de 0xbf4189804f00b2)) (q (w 0x96c0eb408180f2 0xc071804a8143 0x21400c810c815b 0x3c40508054819f) (w 0x65c09c883d012a 0x26403b803501ce 0xc013800b09ae 0x1acc02088d280ab))) (q (q (w 0x2a020c00b0a5e 0x9c02a81010066 0x2edc02040339046 0x256001803500ab) (w 0xc48e808d1271 0x25245bd880e8143 0x2c09f808d0336 0x58c135807a81c7)) (q (w 0x202417e815b0872 0x247c5bd8a93086e 0x2c19e80e3000e 0x1c046894881c7) (w 0x2c05080e30b5a 0x2dec0cd88028143 0x234c46f8c9b027e 0xcf400580a10afe))))) (q (q (q (q (w 0x25402a800302f2 0xc01380770066 0x4144694033908a 0xc443b640338066) (w 0x181430187cb0606 0x16b411b86630426 0x235c46f8a690036 0x4a4001800b0972)) (q (w 0x14e4051401b8066 0x213419e80a1048a 0x53c25c801d0206 0x1e743ea87570036) (w 0x1ef43e48a1f0f96 0x24742d686630fa2 0x209c01c40338006 0x24742d68033052a))) (q (q (w 0x1dc00e800b0216 0x1c001801b029e 0x23a019c01b0216 0x223411b83030622) (w 0x177c2d6890908ca 0x1acc48e8007017e 0x9c00d84b90252 0x6c08580030066)) (q (w 0xce00188d68037 0x4fc0c880411089 0x167c00580cd0306 0x6c330800701a2) (w 0x6c33080070216 0x914564803c8037 0x1e742fe85530a72 0x1f244bf8a1f0f96)))) (q (q (q (w 0xe633187d10f7a 0x27dc564881b03fd 0x25fc29c803907a6 0x1f543e48757143e) (w 0x2dc1e3801d0cc6 0x17f433081150b5a 0xe600d8471010e 0x13c07680bd08d5)) (q (w 0x741998a1905fa 0x38417081ed05b2 0x198408a85ad08fa 0xe400a8087010a) (w 0x91a00ac01b08e2 0xa5441380270206 0x4542d68087003a 0x54330801b08e2))) (q (q (w 0x11f4006890c802b 0x3600180150036 0x25fc02c80c300cd 0x198c10987c916da) (w 0x2c5c38a69055a 0x54346801b08e2 0x2bc02b40398006 0x4012809c807b)) (q (w 0x18a4215837b0046 0x1dd437f82cf06a6 0x14b439885670ec2 0x14bc6d385d117ee) (w 0xc44181800b08fa 0x177c33b8c4116d6 0x62d6801b002a 0x1ef400081b10079))))))) (q (q (q (q (q (q (w 0xc4c381879d12fe 0x1f243e88a6b05fa 0x198c10987d50f96 0x177c2d6888d17e2) (w 0x6c23e82e1001a 0xe400e80150cee 0x6c40a7803c8003 0x934396871d074a)) (q (w 0xc0c1428bd5106a 0x1e743de82fd0626 0x843fe87570e4e 0xa543ea87cb0fa2) (w 0x7400085b31952 0x1a3400d847d0072 0x237a000c003002a 0x2c000803518ae))) (q (q (w 0x1f41b28030801b 0xe5446f89ad016a 0x57401984530cca 0xd4005852f001a) (w 0x92c42940158002 0x1d4044806b16de 0x2c297815d0036 0x237a010c001006a)) (q (w 0x5401040238002 0x3600680330046 0xbf46d38ae117ad 0x19bc02781b10b3e) (w 0x119c324812306ea 0x1e426880590056 0xa446c40158016 0x315c0ae80150312)))) (q (q (q (w 0x14bc0118075019a 0xcc006800b0002 0x5440878566801b 0x5ac0d482af0176) (w 0x23642fe8553043e 0x1bc48a401591b6 0x2c297849b02ba 0x632010c0010036)) (q (w 0x245402184d303a2 0x400d84710016 0xa440a54025801a 0xabc4e3833b066e) (w 0x23645b6866509c2 0x1d4021803311b6 0x34010868d004a 0xa5446680148043))) (q (q (w 0x234424d85df0cee 0x84019801b001a 0x5c4006c02300ea 0x57424d8915099e) (w 0x6c000800b0a5e 0x92c0678856802b 0x449f801b0102 0x341708085002a)) (q (w 0x78c56740218006 0x253c28187151576 0x1442ef867711fa 0x24fc2d080150036) (w 0x2c0c680030002 0x8e0008021122a 0x27c425d818109a5 0x2c5b987ed12e2))))) (q (q (q (q (w 0x5449f801b08e2 0xb641998021122a 0x252404282e103da 0xc00680010046) (w 0x5bc00780d88043 0x215c62c810d0222 0x25240f684370042 0x21400086b30046)) (q (w 0x2832007c00d05c2 0x3400d801d052a 0x32007c00f002a 0x3c42b80158206) (w 0x26ec0ae400f8002 0x334000800b0a5e 0x60c0074001801e 0x77457c8e3e8017))) (q (q (w 0x214227833305b2 0xa54506800f019a 0x74000801b0016 0x214a010c003001a) (w 0x3c03a8021002a 0x6c0058295141a 0x6006801d0002 0x4407c400b80be)) (q (w 0x2434081c50c96 0x2c003895b088a 0x1dc2bf8557006a 0x324a004c0030002) (w 0x2c404983d90536 0x22c35d80c90166 0x49c02b80530c92 0x1f401a814300c6)))) (q (q (q (w 0x119c1bf8016801b 0x114c063871b0166 0x10bc052898c801f 0x26c14d800f0792) (w 0x67457a800d018a 0x31c238807d025a 0x50c004802f08a6 0x31c4ad812f006a)) (q (w 0x114c0138009005e 0x392004c0010006 0x2614006c16f0246 0x3e01a816101de) (w 0x31c01a800d11e1 0x24007802f08a6 0x126c02f4009804e 0x3600080090172))) (q (q (w 0x9dc36681fb0389 0x67414d822101d2 0x5fc0b780c50132 0x256c3408035069e) (w 0x4fc024800100fa 0x414000895b006a 0x2405c801f001a 0x237a004c001004e)) (q (w 0x604034400d8016 0x6aa007c00d08fe 0x1f2c05a800f16da 0x2e4004868d0cc6) (w 0x3401985a308fa 0x2fd2004c8df0002 0x42c0c9400d8f3e 0xac2007c0010152)))))) (q (q (q (q (q (w 0x2e2008c07b01ba 0x3e007810908fa 0x11a00ac0010012 0x5e1708085068e) (w 0x4603c874b0021 0x211c06481a30195 0x440f582d9009a 0x21403c801901d6)) (q (w 0x22008c01705c2 0x256c00881930216 0x15fc2ab8009002a 0x20a00cc0030002) (w 0x1f9c57b87130bfe 0x2d9406b82990672 0x3200dc5530bbe 0x35c00d87e108b2))) (q (q (w 0x66c11985a10bbe 0x7423d812d00d2 0x11c449f88fd129e 0x12ec17e810310ae) (w 0x126c00b80c1106e 0x15fc2ab80110172 0x256c0d18db303ba 0x16c025817f00e2)) (q (w 0x6447d816f05c2 0x40048085002a 0x23403940098006 0x253404880010172) (w 0x3600089290012 0x10dc07280d300f5 0x1e4009812301b6 0x253405c803f0232)))) (q (q (q (w 0x11f400080350012 0x184469400d801a 0x16746b84011801a 0x1a40a081470ab6) (w 0x236421b807d08fe 0x3400280110012 0x4007800d91be 0x1c40d1817e801f)) (q (w 0x211c06482e10ac2 0x25240f682d912b6 0x3c00682e1010a 0x260c180010012) (w 0x32ac17e81b100ad 0x362ef879d0356 0x5ec0c380df0159 0x16740a6851c801f))) (q (q (w 0x460cb81470282 0x4e00081550171 0x448c803f0279 0x5e00088e2802b) (w 0x2e034847f0015 0xec0ba8b6d013d 0x169403d88031932 0x192403287b901ca)) (q (w 0x12742ef813b001a 0x1a5c07a88d9004e 0x3342d780ef00ea 0x1a403c88d711be) (w 0x5c00580030012 0x16a403a89388017 0xc0048bb70b5e 0xac40b280a6801b))))) (q (q (q (q (w 0x1ff417e817a802f 0x4d411480168033 0x1e408d8681005a 0x5e00480030aae) (w 0x1e4077814f001d 0x5c007c009010a 0x47c29383f4802f 0x37c04b8847018a)) (q (w 0x2b406a85bd180e 0x3f40bd8107006e 0x3bc09e814f0206 0x2c0428015002e) (w 0x2e2005c00900f2 0x2e000800b02da 0x56000801511c5 0x4c200bc0030dd1))) (q (q (w 0x34008803316da 0x32a43e587d51506 0x5e0048017004e 0x3400b801d0031) (w 0x2400a800b052a 0xc3748026802f 0x55400788de8033 0x5400c857f0d1a)) (q (w 0x215a007c00b002e 0x2ac0bc88130a4a 0xc4c0d5874f1486 0x24fc41b89490ab6) (w 0x51c0aa81410022 0xc004800d01de 0x5c00a8019001e 0x4c48c400d8016)))) (q (q (q (w 0x2e000800b001a 0x11f402f400d88a6 0x42c005800112b6 0x44ad847d0326) (w 0x237a007c00b001a 0x3c008c00d000a 0x4c08589248027 0x11ec006800f000a)) (q (w 0x3400780051266 0x42c00940158016 0x440a785648027 0x6625d8406802f) (w 0x742ef801709a6 0x24fc009818f0022 0x2400a800f000a 0x16001800d0016))) (q (q (w 0x3e000810b11c5 0x6540a2805d1005 0xa54203882301ce 0xcc46a8a690512) (w 0x3c34b80270b3e 0x334068813f02ea 0x34004800b000a 0x3c0aa810b0006)) (q (w 0x1fc003400d800a 0x2c00680050cc2 0x235c09b8942800f 0xc0008007000a) (w 0x3400c80448007 0x260058009000a 0x7400485751075 0x3402288e30bbe)))))))) (q (w 0x400280070006 0x3341a840018016 0x1c002806d0002 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h44 h56 h58 h59 h64 h75 h76 h100 h120 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3901,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1011 u28 28),(R u37 Z1960 37),(R u56 Z2813 56)⟩,⟨⟨Z261,Z4003,Z261,Z261⟩,Z1180,(R u44 Z2235 44),(R u121 Z3132 121)⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z4099,(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,(R u32 Z1503 32),Z2399,Z3395⟩,⟨(R u32 Z791 32),(R u100 Z1750 100),Z2610,Z3716⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1036,(R u56 Z2019 56),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,(R (R Z1232 u96 96) u120 120),Z2332,Z3199⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z4127,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,Z1533,Z2426,Z3509⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1798 100),(R u56 Z2648 56),Z3780⟩⟩,⟨⟨⟨Z87,Z3963,Z87,Z87⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4043,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R (R Z1314 u28 28) u58 58),Z2356,Z3245⟩,⟨⟨(R Z670 u69 69),Z4146,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1579 u27 27),Z2475,Z3569⟩,⟨Z906,(R (R u100 Z1868 100) u108 108),(R u100 Z2687 100),Z3832⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3983,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1112 85),Z2150,Z3052⟩,⟨⟨Z492,(R Z4063 u27 27),Z492,Z492⟩,(R u76 Z1428 76),Z2376,Z3318⟩,⟨Z724,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2565 u58 58),Z3641⟩,⟨Z946,(R u37 Z1908 37),(R u56 Z2765 56),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1015 u28 28),(R u37 Z1974 37),Z2824⟩,⟨⟨Z285,Z4008,Z285,Z285⟩,(R u56 Z1189 56),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨(R u76 (R u75 Z547 75) 76),Z4114,(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,(R u32 Z1511 32),Z2409,Z3447⟩,⟨(R u76 Z804 76),(R u100 Z1754 100),(R Z2618 u59 59),Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3950,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1040,(R u56 Z2031 56),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4028,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1265 121),Z2339,Z3206⟩,⟨⟨(R u76 Z605 76),Z4132,(R u76 Z605 76),(R u76 Z605 76)⟩,Z1545,Z2431,Z3517⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,(R u56 Z2654 56),Z3786⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3968,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1080 21),(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z450 65),Z4048,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1337,Z2362,(R Z3260 u123 123)⟩,⟨⟨Z697,Z4151,Z697,Z697⟩,Z1598,(R Z2483 u108 108),Z3608⟩,⟨Z923,(R u101 Z1889 101),(R Z2695 u120 120),Z3858⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3989,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u21 Z1140 21),(R Z2166 u108 108),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u76 Z498 76),Z4083,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u76 Z1436 76),Z2382,Z3327⟩,⟨(R Z749 u11 11),(R u37 (R u1 Z1677 1) 37),Z2574,Z3665⟩,⟨Z969,(R u37 Z1913 37),Z2770,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3913,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1021,(R u101 Z1995 101),(R Z2853 u120 120)⟩,⟨⟨Z293,Z4014,Z293,Z293⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2310 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u75 Z555 75),Z4118,(R u75 Z555 75),(R u75 Z555 75)⟩,(R u32 Z1515 32),Z2414,Z3456⟩,⟨(R u76 Z810 76),Z1758,Z2636,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1061 85),Z2046,(R u57 Z2927 57)⟩,⟨⟨Z401,Z4033,Z401,Z401⟩,(R u121 Z1277 121),Z2343,Z3210⟩,⟨⟨Z621,Z4136,Z621,Z621⟩,(R Z1550 u96 96),Z2437,Z3524⟩,⟨Z883,(R u100 Z1845 100),Z2662,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3973,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),Z2112,(R u121 Z2975 121)⟩,⟨⟨Z476,(R Z4054 u27 27),Z476,Z476⟩,(R u75 Z1373 75),Z2368,Z3293⟩,⟨⟨Z712,Z4157,Z712,Z712⟩,(R Z1604 u96 96),Z2488,Z3616⟩,⟨Z928,(R u101 Z1895 101),(R u37 (R u21 Z2719 21) 37),Z3862⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3995,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1157 85),Z2170,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z502,Z4087,Z502,Z502⟩,Z1470,Z2387,Z3337⟩,⟨(R u75 Z763 75),(R u101 (R u65 Z1703 65) 101),Z2586,Z3690⟩,⟨Z980,(R u101 Z1936 101),Z2797,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1029,(R u101 Z1999 101),(R u56 Z2863 56)⟩,⟨⟨Z309,(R Z4018 u27 27),Z309,Z309⟩,(R u56 (R u32 Z1202 32) 56),(R u101 Z2320 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u75 Z564 75),Z4123,(R u75 Z564 75),(R u75 Z564 75)⟩,Z1519,Z2418,Z3491⟩,⟨Z818,Z1785,(R Z2644 u123 123),Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3959,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1066 85),(R u100 Z2055 100),(R u121 Z2932 121)⟩,⟨⟨Z405,Z4039,Z405,Z405⟩,(R (R Z1310 u28 28) u58 58),Z2347,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z645,Z4141,Z645,Z645⟩,(R u32 Z1561 32),Z2465,Z3563⟩,⟨Z898,(R u100 Z1860 100),Z2677,Z3827⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3979,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 Z1107 85),(R u44 Z2132 44),(R u121 Z2979 121)⟩,⟨⟨(R u76 Z486 76),(R Z4058 u27 27),(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1389 u123 123),Z2372,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z719,Z4165,Z719,Z719⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2541,Z3620⟩,⟨Z933,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2745 85) 101),Z3868⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3999,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1167 85),(R (R Z2217 u108 108) u123 123),(R u57 Z3111 57)⟩,⟨⟨Z510,Z4092,Z510,Z510⟩,(R u85 Z1490 85),Z2391,Z3352⟩,⟨(R u32 Z780 32),Z1732,Z2591,Z3708⟩,⟨Z985,(R u101 Z1941 101),(R Z2803 u120 120),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3902 u27 27),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1012,(R u37 Z1961 37),(R u56 Z2814 56)⟩,⟨⟨Z262,Z4004,Z262,Z262⟩,Z1182,(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u121 Z3137 121)⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z4100,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,(R u32 Z1504 32),Z2401,Z3399⟩,⟨Z792,(R u100 Z1751 100),Z2613,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3945 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1037,(R u56 Z2021 56),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z335,Z4025,Z335,Z335⟩,Z1235,Z2333,Z3200⟩,⟨⟨(R u76 (R u75 Z597 75) 76),Z4128,(R u76 (R u75 Z597 75) 76),(R u76 (R u75 Z597 75) 76)⟩,Z1536,Z2427,Z3510⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1799 100),Z2649,Z3782⟩⟩,⟨⟨⟨Z88,Z3964,Z88,Z88⟩,Z1076,(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4044,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1319,Z2358,Z3246⟩,⟨⟨Z671,Z4147,Z671,Z671⟩,Z1592,Z2477,Z3570⟩,⟨Z920,(R (R u100 Z1869 100) u108 108),Z2688,Z3833⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3984,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1130 21),Z2161,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z495,(R Z4064 u27 27),Z495,Z495⟩,Z1429,Z2378,Z3321⟩,⟨Z728,Z1659,(R Z2567 u58 58),Z3645⟩,⟨(R Z957 u27 27),(R u37 Z1910 37),(R u56 Z2766 56),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1017,(R u101 Z1985 101),Z2849⟩,⟨⟨Z287,Z4011,Z287,Z287⟩,(R u32 Z1190 32),Z2299,Z3155⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z4115,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,(R u32 Z1512 32),Z2411,Z3449⟩,⟨Z805,Z1755,(R Z2619 u59 59),Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1041,(R Z2033 u36 36),(R u57 Z2923 57)⟩,⟨⟨Z353,Z4029,Z353,Z353⟩,(R u121 Z1268 121),Z2340,Z3207⟩,⟨⟨(R u76 Z608 76),Z4133,(R u76 Z608 76),(R u76 Z608 76)⟩,Z1546,Z2433,Z3519⟩,⟨(R u85 (R u65 Z868 65) 85),Z1810,Z2656,Z3787⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3970,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),(R u121 Z2102 121),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z459,Z4049,Z459,Z459⟩,Z1338,Z2365,(R Z3262 u123 123)⟩,⟨⟨Z698,Z4152,Z698,Z698⟩,(R Z1600 u96 96),(R Z2484 u108 108),Z3613⟩,⟨Z924,(R u101 Z1890 101),Z2700,Z3859⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3990,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1144 21),(R Z2167 u108 108),(R Z3100 u123 123)⟩,⟨⟨(R u76 Z499 76),Z4084,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u76 Z1440 76),Z2383,Z3328⟩,⟨(R u75 Z751 75),(R u37 (R u1 Z1678 1) 37),Z2579,Z3668⟩,⟨Z970,(R u101 Z1932 101),Z2771,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1022,(R u101 Z1996 101),(R Z2854 u120 120)⟩,⟨⟨(R Z298 u69 69),Z4015,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1199 32),(R u101 Z2311 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u75 Z556 75),Z4119,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u32 Z1516 32),Z2415,Z3458⟩,⟨Z812,Z1763,Z2639,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3955,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),(R u100 Z2048 100),(R u57 Z2928 57)⟩,⟨⟨Z402,(R Z4034 u27 27),Z402,Z402⟩,Z1282,Z2344,Z3211⟩,⟨⟨Z622,Z4138,Z622,Z622⟩,Z1553,(R u44 Z2446 44),Z3525⟩,⟨Z894,(R u100 Z1847 100),(R u56 Z2665 56),Z3817⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3974,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u85 Z1104 85),Z2117,(R u121 Z2976 121)⟩,⟨⟨Z478,(R Z4055 u27 27),Z478,Z478⟩,(R u75 Z1375 75),Z2369,Z3296⟩,⟨⟨Z713,Z4158,Z713,Z713⟩,(R u32 Z1608 32),(R u57 Z2490 57),Z3617⟩,⟨Z929,(R u101 Z1896 101),(R u37 (R u21 Z2720 21) 37),Z3863⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3996,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1158 85),(R u44 Z2175 44),(R Z3104 u108 108)⟩,⟨⟨Z503,Z4088,Z503,Z503⟩,(R u85 Z1475 85),Z2388,Z3339⟩,⟨(R u75 Z768 75),(R u101 (R u65 Z1704 65) 101),Z2588,Z3694⟩,⟨Z981,(R u101 Z1937 101),Z2798,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1030,(R u101 Z2000 101),(R u56 Z2865 56)⟩,⟨⟨(R Z323 u5 5),Z4020,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1214,Z2325,Z3187⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z4124,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,Z1520,Z2420,Z3500⟩,⟨(R u76 Z821 76),(R Z1787 u36 36),(R Z2645 u123 123),Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3960,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1068 85),(R Z2061 u120 120),(R u121 Z2933 121)⟩,⟨⟨(R u1 Z411 1),Z4040,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1311 u28 28) u58 58),Z2348,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z648,Z4142,Z648,Z648⟩,(R u32 Z1562 32),Z2469,Z3564⟩,⟨Z899,(R (R u100 Z1865 100) u108 108),(R u100 Z2681 100),Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),Z2135,(R u121 Z2980 121)⟩,⟨⟨(R u76 Z488 76),(R Z4059 u27 27),(R u76 Z488 76),(R u76 Z488 76)⟩,Z1422,Z2373,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z720,Z4166,Z720,Z720⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2560,Z3632⟩,⟨Z934,Z1905,(R u101 (R u85 Z2746 85) 101),Z3873⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4000,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1168 85),(R u44 Z2224 44),(R u57 Z3112 57)⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z4094,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,(R u85 Z1493 85),Z2392,Z3372⟩,⟨(R u32 Z785 32),(R Z1734 u36 36),Z2592,Z3710⟩,⟨Z988,Z1957,Z2806,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3905,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1013 u28 28),(R u37 Z1969 37),(R u56 Z2815 56)⟩,⟨⟨(R Z272 u5 5),Z4005,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u32 Z1187 32),(R u44 (R (R Z2247 u12 12) u36 36) 44),(R u121 Z3138 121)⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z4101,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,Z1507,Z2402,Z3412⟩,⟨(R u32 Z793 32),(R u100 Z1752 100),(R Z2615 u59 59),Z3725⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1038,(R u56 Z2025 56),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z336,Z4026,Z336,Z336⟩,(R u57 Z1242 57),Z2335,Z3204⟩,⟨⟨(R u76 (R u75 Z599 75) 76),Z4130,(R u76 (R u75 Z599 75) 76),(R u76 (R u75 Z599 75) 76)⟩,Z1543,Z2428,Z3512⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1800 100),Z2651,Z3783⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3965 u27 27),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4045,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1335,Z2359,(R Z3258 u123 123)⟩,⟨⟨Z678,Z4148,Z678,Z678⟩,Z1596,Z2481,Z3596⟩,⟨Z921,(R (R u100 Z1870 100) u108 108),(R u100 Z2689 100),Z3835⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z3985 u27 27),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1131 21),(R Z2164 u108 108),Z3091⟩,⟨⟨(R u76 Z496 76),Z4081,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u76 Z1430 76),Z2379,Z3322⟩,⟨Z734,(R u37 (R u1 Z1666 1) 37),Z2568,Z3661⟩,⟨(R Z962 u27 27),(R u37 Z1911 37),(R u56 Z2767 56),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1019,(R u101 Z1986 101),Z2850⟩,⟨⟨Z288,Z4012,Z288,Z288⟩,(R u56 (R u32 Z1191 32) 56),(R u101 Z2304 101),Z3158⟩,⟨⟨(R u75 Z550 75),Z4116,(R u75 Z550 75),(R u75 Z550 75)⟩,(R u32 Z1513 32),Z2412,Z3452⟩,⟨Z807,Z1756,Z2626,Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3952,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z2042 100),(R u57 Z2924 57)⟩,⟨⟨Z374,Z4031,Z374,Z374⟩,(R u121 Z1271 121),Z2341,Z3208⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4134,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,(R Z1547 u96 96),Z2434,Z3521⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,(R u56 Z2658 56),Z3789⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3971,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u21 Z1085 21),(R u121 Z2106 121),(R u121 Z2973 121)⟩,⟨⟨Z465,(R Z4051 u27 27),Z465,Z465⟩,Z1339,Z2366,(R Z3263 u123 123)⟩,⟨⟨Z700,Z4153,Z700,Z700⟩,(R Z1602 u96 96),(R Z2486 u108 108),Z3614⟩,⟨Z925,(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37),Z3860⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3991,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1145 21),Z2168,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u76 Z500 76),Z4085,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1442 u96 96),Z2385,Z3331⟩,⟨(R u75 Z756 75),(R u101 (R u65 Z1692 65) 101),Z2580,Z3670⟩,⟨Z971,(R u101 Z1933 101),Z2778,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1026,(R u101 Z1997 101),(R Z2855 u120 120)⟩,⟨⟨Z305,Z4016,Z305,Z305⟩,(R u56 (R u32 Z1200 32) 56),(R u101 Z2316 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u75 Z557 75),Z4121,(R u75 Z557 75),(R u75 Z557 75)⟩,Z1517,Z2416,Z3460⟩,⟨(R u76 Z814 76),Z1765,(R Z2641 u123 123),Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3956,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1064 85),(R u100 Z2050 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z403,Z4036,Z403,Z403⟩,Z1288,Z2345,Z3231⟩,⟨⟨(R Z639 u5 5),Z4139,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u32 Z1556 32),(R Z2459 u64 64),Z3530⟩,⟨Z896,(R u100 Z1851 100),Z2675,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1105 85),(R u44 Z2128 44),(R u121 Z2977 121)⟩,⟨⟨Z479,(R Z4056 u27 27),Z479,Z479⟩,(R u75 Z1379 75),Z2370,Z3302⟩,⟨⟨Z715,Z4159,Z715,Z715⟩,(R u32 Z1609 32),(R u121 Z2516 121),Z3618⟩,⟨Z930,(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),Z3864⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3997,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1159 85),(R (R Z2196 u11 11) u59 59),Z3105⟩,⟨⟨Z504,Z4089,Z504,Z504⟩,(R u85 Z1481 85),Z2389,Z3341⟩,⟨Z777,Z1712,Z2589,Z3696⟩,⟨Z982,(R u101 Z1939 101),Z2799,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1033,Z2009,(R u56 Z2869 56)⟩,⟨⟨(R Z326 u5 5),Z4021,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1220,Z2329,Z3188⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z4125,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,Z1525,Z2421,Z3501⟩,⟨(R Z827 u96 96),(R u100 Z1796 100),(R Z2646 u123 123),Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3961,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1069 85),(R u57 Z2067 57),(R u121 Z2934 121)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4041,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R (R Z1312 u28 28) u58 58),Z2349,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z651,Z4143,Z651,Z651⟩,(R u32 Z1563 32),Z2470,Z3566⟩,⟨Z901,(R (R u100 Z1866 100) u108 108),Z2682,Z3829⟩⟩,⟨⟨⟨Z141,Z3981,Z141,Z141⟩,(R u85 Z1109 85),(R Z2142 u58 58),(R u121 Z2981 121)⟩,⟨⟨(R u76 Z489 76),(R Z4060 u27 27),(R u76 Z489 76),(R u76 Z489 76)⟩,(R u76 Z1423 76),Z2374,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z721,Z4167,Z721,Z721⟩,(R (R u32 Z1630 32) u64 64),(R Z2562 u58 58),Z3633⟩,⟨Z936,(R u37 Z1906 37),Z2753,Z3874⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4001,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u85 Z1170 85),(R u44 Z2226 44),(R u57 Z3117 57)⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z4097,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,Z1500,Z2394,Z3385⟩,⟨Z786,(R Z1735 u36 36),Z2593,Z3713⟩,⟨Z989,Z1958,(R u56 Z2811 56),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3907,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1014 u28 28),(R u37 Z1972 37),Z2823⟩,⟨⟨Z284,Z4006,Z284,Z284⟩,Z1188,Z2276,(R u121 Z3143 121)⟩,⟨⟨(R u76 (R u75 Z546 75) 76),Z4102,(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,Z1510,Z2404,Z3441⟩,⟨(R u32 Z797 32),(R u100 Z1753 100),(R Z2616 u59 59),Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1039,Z2026,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z347 u69 69),Z4027,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u57 Z1245 57),Z2336,Z3205⟩,⟨⟨(R u76 Z603 76),Z4131,(R u76 Z603 76),(R u76 Z603 76)⟩,Z1544,Z2430,Z3515⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1801 100),(R u56 Z2652 56),Z3784⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3967,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z449 65),Z4047,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1336,Z2361,(R Z3259 u123 123)⟩,⟨⟨Z694,Z4149,Z694,Z694⟩,Z1597,(R Z2482 u108 108),Z3602⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),(R u100 Z2693 100),Z3854⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z3986 u27 27),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1133 21),(R Z2165 u108 108),Z3096⟩,⟨⟨(R u76 Z497 76),Z4082,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u76 Z1434 76),Z2381,Z3325⟩,⟨(R Z747 u11 11),(R u37 (R u1 Z1672 1) 37),Z2573,Z3663⟩,⟨Z967,(R u37 Z1912 37),(R u56 Z2768 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3911,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1020,(R u101 Z1987 101),Z2851⟩,⟨⟨Z291,Z4013,Z291,Z291⟩,Z1194,(R u101 Z2307 101),Z3167⟩,⟨⟨(R u75 Z554 75),Z4117,(R u75 Z554 75),(R u75 Z554 75)⟩,(R u32 Z1514 32),Z2413,Z3454⟩,⟨(R u76 Z808 76),Z1757,Z2630,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3953,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R u100 Z2044 100),(R u57 Z2925 57)⟩,⟨⟨Z400,Z4032,Z400,Z400⟩,(R u121 Z1274 121),Z2342,Z3209⟩,⟨⟨Z619,Z4135,Z619,Z619⟩,(R Z1548 u96 96),Z2435,Z3522⟩,⟨(R u85 (R u65 Z875 65) 85),Z1817,(R u56 Z2660 56),Z3792⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3972,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1102,(R u121 Z2109 121),(R u121 Z2974 121)⟩,⟨⟨Z469,(R Z4052 u27 27),Z469,Z469⟩,Z1340,Z2367,Z3291⟩,⟨⟨Z709,Z4156,Z709,Z709⟩,(R Z1603 u96 96),(R Z2487 u108 108),Z3615⟩,⟨Z927,(R u101 Z1894 101),(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3992,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1156 85),(R Z2169 u108 108),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u76 Z501 76),Z4086,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u21 Z1449 21),Z2386,Z3333⟩,⟨(R u75 Z757 75),(R u101 (R u65 Z1698 65) 101),Z2583,Z3689⟩,⟨Z972,(R u101 Z1934 101),Z2796,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3917,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1028,(R u101 Z1998 101),(R Z2856 u120 120)⟩,⟨⟨Z308,Z4017,Z308,Z308⟩,(R u56 Z1201 56),(R u101 Z2317 101),(R Z3183 u58 58)⟩,⟨⟨(R u75 Z558 75),Z4122,(R u75 Z558 75),(R u75 Z558 75)⟩,Z1518,Z2417,Z3467⟩,⟨(R u76 Z816 76),Z1782,(R Z2642 u123 123),Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3958,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1065 85),Z2052,(R u121 Z2931 121)⟩,⟨⟨Z404,Z4037,Z404,Z404⟩,Z1305,Z2346,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4140,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1557 32),Z2464,Z3531⟩,⟨Z897,(R u100 Z1856 100),(R u100 Z2676 100),Z3826⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3978,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1106 85),(R u44 Z2130 44),(R u121 Z2978 121)⟩,⟨⟨(R Z481 u12 12),(R Z4057 u27 27),(R Z481 u12 12),(R Z481 u12 12)⟩,(R u75 Z1384 75),Z2371,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z718,Z4161,Z718,Z718⟩,(R u32 (R Z1627 u28 28) 32),Z2537,Z3619⟩,⟨Z932,(R u101 Z1901 101),(R u101 (R u85 Z2742 85) 101),Z3866⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3998,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1166 85),(R u75 Z2214 75),(R u57 Z3106 57)⟩,⟨⟨Z505,Z4090,Z505,Z505⟩,(R u85 Z1482 85),Z2390,Z3351⟩,⟨Z779,Z1729,Z2590,Z3707⟩,⟨Z983,(R u101 Z1940 101),(R Z2802 u120 120),Z3896⟩⟩⟩,⟨⟨⟨⟨Z35,Z3943,Z35,Z35⟩,Z1034,Z2011,(R u56 Z2875 56)⟩,⟨⟨Z331,Z4023,Z331,Z331⟩,(R (R Z1230 u96 96) u120 120),Z2330,Z3198⟩,⟨⟨(R u76 (R u75 Z594 75) 76),Z4126,(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,Z1532,Z2425,Z3508⟩,⟨Z830,(R u100 Z1797 100),Z2647,Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3962,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z437 65),Z4042,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1313 u58 58),Z2351,Z3240⟩,⟨⟨(R Z665 u69 69),Z4145,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1569,Z2471,Z3568⟩,⟨Z903,(R u100 Z1867 100),(R u100 Z2683 100),Z3830⟩⟩,⟨⟨⟨Z147,Z3982,Z147,Z147⟩,(R u85 Z1111 85),Z2148,(R u121 Z2982 121)⟩,⟨⟨Z491,(R Z4062 u27 27),Z491,Z491⟩,Z1424,Z2375,Z3317⟩,⟨Z723,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2563 u58 58),Z3635⟩,⟨Z943,(R u37 Z1907 37),(R u56 Z2764 56),Z3875⟩⟩,⟨⟨⟨Z247,Z4002,Z247,Z247⟩,(R u85 Z1171 85),(R u44 Z2229 44),(R u57 Z3118 57)⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z4098,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,(R u32 Z1501 32),Z2398,Z3388⟩,⟨(R u32 Z787 32),(R u100 Z1749 100),Z2594,Z3715⟩,⟨Z990,(R u37 Z1959 37),(R u56 Z2812 56),Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
