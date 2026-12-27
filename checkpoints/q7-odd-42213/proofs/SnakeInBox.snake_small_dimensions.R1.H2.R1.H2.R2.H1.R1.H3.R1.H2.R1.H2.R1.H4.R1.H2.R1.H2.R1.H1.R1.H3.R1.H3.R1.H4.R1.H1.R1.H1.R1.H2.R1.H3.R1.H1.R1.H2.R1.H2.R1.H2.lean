import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469212184) (lf 57349) (lf 57349)) (lf 127005338427527) (lf 13356277897) (lf 62129722695729)) (node (node (lf 42333143965709) (lf 15033720928) (lf 42333143965709) (lf 42333143965709)) (lf 16040452239) (lf 15101206733) (lf 14020088509751603462204)) (node (node (lf 47832446984199) (lf 1925187) (lf 47832446984199) (lf 47832446984199)) (lf 1396146124410372118) (lf 6510338127) (lf 3244331)) (node (lf 35736342749201) (lf 9298023808193998979228) (lf 7584161895) (lf 3424613))) (node (node (node (lf 1089541) (lf 16643981336) (lf 1089541) (lf 1089541)) (lf 128105521160359) (lf 1925325) (lf 1007733)) (node (node (lf 113810124955783) (lf 13087604776) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783081) (lf 1728659) (lf 141303956119745)) (node (node (lf 1677910025) (lf 126458870415456) (lf 1677910025) (lf 1677910025)) (lf 136901614280873) (lf 1008928926708973774) (lf 3178813)) (node (lf 123705863954577) (lf 4362575905) (lf 16712081641) (lf 3482023))) (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 15906513101) (lf 1728691)) (node (node (lf 3422773267) (lf 12080472116) (lf 3422773267) (lf 3422773267)) (lf 8855301943827363070096) (lf 52232641470535) (lf 3514795)) (node (node (lf 837756402579759250) (lf 16913358972) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504349) (lf 140752589668560) (lf 3211591)) (node (lf 1351717) (lf 565315) (lf 7584194637) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 136350046027806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992677) (lf 16040714439) (lf 2056315)) (node (node (lf 10537312403) (lf 12885450816) (lf 10537312403) (lf 10537312403)) (lf 11363716799950764785700) (lf 104576584825608357357961242) (lf 3440925)) (node (lf 88521357582479) (lf 139101174472891) (lf 13134604257418583506980) (lf 3490135)) (node (lf 30239321546759) (lf 56630687883271) (lf 62129856897071) (lf 9663873040)))) (node (node (node (node (lf 286727) (lf 11274616856) (lf 286727) (lf 286727)) (lf 8486285992611741450374) (lf 127557309087940) (lf 13577312605488242360368)) (node (node (lf 95118293049477) (lf 1335403) (lf 95118293049477) (lf 95118293049477)) (lf 62125695688745) (lf 123709085556881) (lf 139105000063164)) (node (node (lf 118209782145171) (lf 16107724912) (lf 118209782145171) (lf 118209782145171)) (lf 101167352135830) (lf 6376087583) (lf 3391789)) (node (lf 35736342732825) (lf 4362526751) (lf 62129454243881) (lf 3408231))) (node (node (node (lf 2483200005) (lf 10940022812) (lf 2483200005) (lf 2483200005)) (lf 128105521225897) (lf 1794243) (lf 1007715)) (node (node (lf 82208726765350394861289480) (lf 11275165736) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132504104607919) (lf 14161584277) (lf 1157561459784024256)) (node (node (lf 10330320810210796666888) (lf 136354475212896) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1116998273120780456) (lf 1004422578034032798) (lf 3375425)) (node (lf 123708011454621) (lf 141300197728441) (lf 1117024664621465768) (lf 3424627))) (node (node (node (lf 2617434119) (lf 92369580261406) (lf 2617434119) (lf 2617434119)) (lf 1532067) (lf 1062963875027648652) (lf 8121131061)) (node (node (lf 14161191059) (lf 138550545711156) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 118211594469526) (lf 3293455)) (node (lf 1286173) (lf 35738221977629) (lf 1153045214564843680) (lf 3195211)) (node (lf 3557105701) (lf 1614019) (lf 8389501005) (lf 3416479))) (node (node (node (lf 13745036271621) (lf 12080021539) (lf 13745036271621) (lf 13745036271621)) (lf 15906218125) (lf 62128917192783) (lf 1007707)) (node (node (lf 12147990677) (lf 126456722931776) (lf 12147990677) (lf 12147990677)) (lf 11363716799950764670996) (lf 16846119067) (lf 3522847)) (node (lf 122606218043535) (lf 106115557138605) (lf 13208337187768711561254) (lf 3178845)) (node (lf 56628540137479) (lf 15503843527) (lf 7449927727) (lf 92368640737296)))) (node (node (node (node (lf 1335429) (lf 548888) (lf 1335429) (lf 1335429)) (lf 10920940892388331929636) (lf 127557309071496) (lf 141303419347153)) (node (node (lf 918820095555379332) (lf 16643981347) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695672361) (lf 132506252353681) (lf 141304224751857)) (node (node (lf 118209782145159) (lf 16913031292) (lf 118209782145159) (lf 118209782145159)) (lf 106115288719541) (lf 105784551419033653416149022) (lf 3424565)) (node (lf 35736342700049) (lf 483383) (lf 8121032745) (lf 3539303))) (node (node (node (lf 10000343173) (lf 105563585773596) (lf 10000343173) (lf 10000343173)) (lf 8560118005452542083208) (lf 5436448837) (lf 811059)) (node (node (lf 7674566190327676371080) (lf 138549740404776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607917) (lf 14094467220) (lf 3227907)) (node (node (lf 10404224882845128286226) (lf 131956831289446) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685107355) (lf 6510321745) (lf 3506497)) (node (lf 303139) (lf 141300197695665) (lf 876643) (lf 3252619))) (node (node (node (lf 10134560903) (lf 10603749406) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 7449747535) (lf 2039929)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 6510272537) (lf 3293463)) (node (lf 85837127663781805736230924) (lf 33538661785629) (lf 1053968771877191842) (lf 3342667)) (node (lf 88253503491431971867082756) (lf 1613893) (lf 139104396091565) (lf 3539325))) (node (node (node (lf 9731907719) (lf 12885426211) (lf 9731907719) (lf 9731907719)) (lf 401455) (lf 62128917192721) (lf 16846119099)) (node (node (lf 30238247673875) (lf 136352327729216) (lf 30238247673875) (lf 30238247673875)) (lf 101716973625493) (lf 68725987057741) (lf 3375401)) (node (lf 999887088878010510) (lf 139101174472877) (lf 127008828350631) (lf 3211615)) (node (lf 100617059377319) (lf 15503777927) (lf 132507191861423) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 15435874328) (lf 1597575) (lf 1597575)) (lf 101716705222823) (lf 12175328519692063703106) (lf 8892402629997261095088)) (node (node (lf 87420906365063) (lf 98967321215016) (lf 87420906365063) (lf 87420906365063)) (lf 62125695639569) (lf 6107586579) (lf 141304224686273)) (node (node (lf 963870386419851398) (lf 15772336214) (lf 963870386419851398) (lf 963870386419851398)) (lf 136902151184567) (lf 123710025162911) (lf 3359031)) (node (lf 88521357631633) (lf 385055) (lf 132506789404841) (lf 3375473))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 7315497029) (lf 2056403)) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7084346957107568115856) (lf 5839151175) (lf 3326211)) (node (node (lf 102815008792731) (lf 16108052592) (lf 102815008792731) (lf 102815008792731)) (lf 1126003273486450842) (lf 141302345490641) (lf 3195205)) (node (lf 1351843) (lf 1153027620096901280) (lf 1925347) (lf 3449251))) (node (node (node (lf 11208351879) (lf 126454441230366) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 14966989007) (lf 140754200363192)) (node (node (lf 29138736029701) (lf 15772074038) (lf 29138736029701) (lf 29138736029701)) (lf 33538661834789) (lf 1794139) (lf 3490073)) (node (lf 846764701413228692) (lf 95507501207548606221221916) (lf 13134604257418583752740) (lf 3227987)) (node (lf 810740302977712260) (lf 1613957) (lf 1135037413930401964) (lf 3441023))) (node (node (node (lf 11342520453) (lf 1597603) (lf 11342520453) (lf 11342520453)) (lf 11879702695) (lf 16174948559) (lf 14020088513050675347548)) (node (node (lf 30238247673863) (lf 15033172035) (lf 30238247673863) (lf 30238247673863)) (lf 846776247694688404) (lf 12839366271999406604316) (lf 3506473)) (node (lf 35736342749213) (lf 139100905971869) (lf 1044962122311188646) (lf 3514795)) (node (lf 127005875314855) (lf 127008023044231) (lf 1974385) (lf 15771762704))))) (node (node (node (node (node (lf 155653) (lf 10603446296) (lf 155653) (lf 155653)) (lf 127005875298439) (lf 15638077637) (lf 13577312605488510992464)) (node (node (lf 9887797121270329483268) (lf 15435874339) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1071953480082833550) (lf 16174948557) (lf 140754468946156)) (node (node (lf 84023517546408279781031942) (lf 1597547) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107957927) (lf 6510338079) (lf 3260715)) (node (lf 53328528793617) (lf 4362559543) (lf 8121032807) (lf 3457381))) (node (node (node (lf 1409359877) (lf 16912449560) (lf 1409359877) (lf 1409359877)) (lf 97318121808009) (lf 1695939) (lf 958563)) (node (node (lf 113811198697607) (lf 117659019165736) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 14698602707) (lf 141303419248833)) (node (node (lf 2214797333) (lf 15033262176) (lf 2214797333) (lf 2214797333)) (lf 136902151184553) (lf 1008928926708973726) (lf 3277117)) (node (lf 123708011454623) (lf 1441187618913386528) (lf 136905372803241) (lf 3539313))) (node (node (node (lf 2617319431) (lf 138548935098396) (lf 2617319431) (lf 2617319431)) (lf 1433763) (lf 15906480325) (lf 137454121795762)) (node (node (lf 10134659219) (lf 15772057652) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 981871590655615122) (lf 136355548954736) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860085) (lf 123709957996704) (lf 3227975)) (node (lf 29140078370853) (lf 581699) (lf 7584194605) (lf 3219847))) (node (node (node (lf 1122313) (lf 138549069316126) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 16040845519) (lf 1024123)) (node (node (lf 12147925139) (lf 13087801408) (lf 12147925139) (lf 12147925139)) (lf 11363716799950764785684) (lf 16846151899) (lf 3490077)) (node (lf 122606352326807) (lf 103916399665309) (lf 1892455) (lf 3227993)) (node (lf 56628540153895) (lf 12027664488512300269574) (lf 7584211023) (lf 86871082516496)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080021528) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 114362498449544) (lf 13577312604388730732592)) (node (node (lf 112710479093893) (lf 1925283) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446959) (lf 16175079633) (lf 140754468831420)) (node (node (lf 100615985488007) (lf 16643981379) (lf 100615985488007) (lf 100615985488007)) (lf 828762948696850582) (lf 6376054863) (lf 3178801)) (node (lf 53328528777241) (lf 532535) (lf 66527500754985) (lf 3424615))) (node (node (node (lf 4630683653) (lf 92369446043676) (lf 4630683653) (lf 4630683653)) (lf 6789194545579406164104) (lf 1925339) (lf 1007699)) (node (node (lf 82209907429036952849072136) (lf 15771959336) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030849681) (lf 1720516) (lf 3162371)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 1116998273120764072) (lf 1843297) (lf 3408193)) (node (lf 123708011454609) (lf 106115557105825) (lf 1925227) (lf 3473779))) (node (node (node (lf 4764917767) (lf 98966650126366) (lf 4764917767) (lf 4764917767)) (lf 1925307) (lf 1695823) (lf 1024117)) (node (node (lf 10403111059) (lf 105565330604086) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 122060220711062) (lf 3457297)) (node (lf 51131384569869) (lf 68723839311925) (lf 140752589553824) (lf 3244363)) (node (lf 2751766533) (lf 1630403) (lf 8389500973) (lf 3441021))) (node (node (node (lf 22541666164741) (lf 12080930868) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488437388) (lf 53331750412305) (lf 8255135803)) (node (node (lf 12147925125) (lf 12885778496) (lf 12147925125) (lf 12147925125)) (lf 101716973740181) (lf 1126021967331868826) (lf 3178789)) (node (lf 720663361889681550) (lf 106115557138589) (lf 13208364209916567142438) (lf 3277149)) (node (lf 88858040197222780681601030) (lf 13893165191) (lf 110620845065368920025317422) (lf 98965710602256)))) (node (node (node (node (lf 1597573) (lf 1597464) (lf 1597573) (lf 1597573)) (lf 10920940888539839889416) (lf 647245) (lf 141303419347121)) (node (node (lf 918828891648401540) (lf 16644333688) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446957) (lf 1728595) (lf 141304224751841)) (node (node (lf 819742003734659206) (lf 123159664394326) (lf 819742003734659206) (lf 819742003734659206)) (lf 101717107974313) (lf 123710025195735) (lf 3473717)) (node (lf 53328528744465) (lf 483359) (lf 66528037642281) (lf 3342701))) (node (node (node (lf 11074084997) (lf 10469531676) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123400) (lf 6241787981) (lf 679987)) (node (node (lf 7674638247921714299016) (lf 100067638165556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 1605780) (lf 3252619)) (node (node (lf 10404369013426366930962) (lf 136354877866086) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16845873339) (lf 6510321697) (lf 3522881)) (node (lf 319523) (lf 141300197695649) (lf 1007723) (lf 3375481))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 6375989319) (lf 206716307144808)) (node (node (lf 29138736029715) (lf 123157516910646) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 8120885273) (lf 3375385)) (node (lf 103914386186381) (lf 68723570810925) (lf 7315726435) (lf 3490125)) (node (lf 99517413531813) (lf 1459208065340948484) (lf 139104127393965) (lf 3359103))) (node (node (node (lf 11342520455) (lf 12886237248) (lf 11342520455) (lf 11342520455)) (lf 385063) (lf 12396644407632502292496) (lf 1135045110511911098)) (node (node (lf 47830433718291) (lf 138551351017536) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163571364) (lf 68725987057693) (lf 3408169)) (node (lf 1318945) (lf 139101174472861) (lf 131407143297191) (lf 3318163)) (node (lf 96218610196615) (lf 127008023109831) (lf 131407143362735) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 876568) (lf 1335443) (lf 1335443)) (lf 97318121824393) (lf 1695949) (lf 9445818464107209818288)) (node (node (lf 96217938927759) (lf 100066832859176) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446929) (lf 12470404365078690807826) (lf 141304224555201)) (node (node (lf 13745439023113) (lf 131955757547606) (lf 13745439023113) (lf 13745439023113)) (lf 136901614297257) (lf 123710025097375) (lf 3408183)) (node (lf 106113677910173) (lf 11732417493144888000542) (lf 16712016103) (lf 3408241))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 7315628109) (lf 2056371)) (node (node (lf 1204243) (lf 117659824472116) (lf 1204243) (lf 1204243)) (lf 8855301943827497320616) (lf 6376054855) (lf 3350935)) (node (node (lf 120407194837147) (lf 16643981419) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 123710025113761) (lf 3227973)) (node (lf 1368227) (lf 1153027620096835744) (lf 2056427) (lf 3473785))) (node (node (node (lf 11208417415) (lf 10604077086) (lf 11208417415) (lf 11208417415)) (lf 90673421238059478307602444) (lf 16040730831) (lf 17181909176)) (node (node (lf 29139004465157) (lf 131953610063926) (lf 29139004465157) (lf 29139004465157)) (lf 33538661834773) (lf 6376104027) (lf 3522841)) (node (lf 846764701413179532) (lf 95509714830349899919622172) (lf 13134568226422138634276) (lf 3277139)) (node (lf 810742502000967812) (lf 1630279) (lf 1957999) (lf 3473791))) (node (node (node (lf 11342585993) (lf 14362001443) (lf 11342585993) (lf 11342585993)) (lf 16040468655) (lf 14027448465) (lf 14020088513050675347516)) (node (node (lf 47830433718279) (lf 15033983072) (lf 47830433718279) (lf 47830433718279)) (lf 846777897163456660) (lf 1826911) (lf 3522857)) (node (lf 18144022437905) (lf 139100905906333) (lf 1071984270166769830) (lf 3539297)) (node (lf 127004935774343) (lf 8486466157489704943750) (lf 62129856946281) (lf 131951059927056))))) (node (node (node (node (node (lf 286725) (lf 286744) (lf 286725) (lf 286725)) (lf 6715398561535624495238) (lf 14027366537) (lf 13577312605488510992432)) (node (node (lf 86321394720901) (lf 15436374118) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 14027432081) (lf 1153060609606910140)) (node (node (lf 100615985488019) (lf 1925315) (lf 100615985488019) (lf 100615985488019)) (lf 101717107859607) (lf 6376087639) (lf 3309867)) (node (lf 53330676293663) (lf 532539) (lf 7047274537) (lf 3539301))) (node (node (node (lf 4630585349) (lf 86871887822876) (lf 4630585349) (lf 4630585349)) (lf 101716168319113) (lf 1794255) (lf 958547)) (node (node (lf 927828394321764486) (lf 123156577386536) (lf 927828394321764486) (lf 927828394321764486)) (lf 132503030849705) (lf 14430134419) (lf 1157563659344281792)) (node (node (lf 1677893641) (lf 15772418144) (lf 1677893641) (lf 1677893641)) (lf 864792845495992488) (lf 1008928926708908190) (lf 3211583)) (node (lf 106113677893777) (lf 106115557171377) (lf 16175145129) (lf 3359091))) (node (node (node (lf 4764803079) (lf 10603487262) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 13758931085) (lf 8389599349)) (node (node (lf 10403094675) (lf 131953475846196) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 122060220809414) (lf 3383707)) (node (node (lf 981886983818403986) (lf 138554572243056) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860061) (lf 140752589668512) (lf 3293511)) (node (lf 3020234789) (lf 680003) (lf 68727060930637) (lf 3375485))) (node (node (node (lf 13745036271623) (lf 11274616867) (lf 13745036271623) (lf 13745036271623)) (lf 15906218149) (lf 14966972559) (lf 8389615707)) (node (node (lf 99516339626117) (lf 117660629778496) (lf 99516339626117) (lf 99516339626117)) (lf 11363716796102272647188) (lf 14967070875) (lf 3522845)) (node (lf 87421577519247) (lf 139100906021045) (lf 13208364209916567371846) (lf 3359067)) (node (lf 56627600613383) (lf 12027736546106338197510) (lf 7584210991) (lf 9663963152)))) (node (node (node (node (lf 1106053) (lf 12214255640) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 127556637982856) (lf 141303419363537)) (node (node (lf 112711552966797) (lf 16107044899) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605737) (lf 15101206673) (lf 909407)) (node (node (lf 118208171532423) (lf 16644595832) (lf 118208171532423) (lf 118208171532423)) (lf 101167352037526) (lf 6376054815) (lf 3375413)) (node (lf 35736342732817) (lf 532527) (lf 8121098345) (lf 3457383))) (node (node (node (lf 4630814725) (lf 98966515908636) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123428) (lf 1053962173398220994) (lf 1007667)) (node (node (lf 82209907429036952849055752) (lf 131952670539816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766697) (lf 1720468) (lf 3187075)) (node (node (lf 32437673631771) (lf 15435915366) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 6510338141) (lf 3440961)) (node (lf 1008894837821505680) (lf 141300197728433) (lf 893035) (lf 3506547))) (node (node (node (lf 4765048839) (lf 100066161770526) (lf 4765048839) (lf 4765048839)) (lf 1053944579064430754) (lf 5436465223) (lf 8389566517)) (node (node (lf 14161240211) (lf 12214362166) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 999917328870719638) (lf 3522833)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 1859683) (lf 3260747)) (node (lf 3557138469) (lf 1728707) (lf 110016824881924623630434348) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 12214255651) (lf 22541666230281) (lf 22541666230281)) (lf 1433647) (lf 62128917192781) (lf 16980599003)) (node (node (lf 810733704834072708) (lf 15772155968) (lf 810733704834072708) (lf 810733704834072708)) (lf 103915996995733) (lf 68725987057755) (lf 3211559)) (node (lf 999887088878043286) (lf 139101174472885) (lf 13208364209366475784230) (lf 3293533)) (node (lf 88859811084653856798556166) (lf 15503909063) (lf 132507192058063) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 14362001432) (lf 1204359) (lf 1204359)) (lf 10920940892388331929608) (lf 745549) (lf 141303419314353)) (node (node (lf 17043571204103) (lf 16912449571) (lf 17043571204103) (lf 17043571204103)) (lf 35737416572945) (lf 6107619411) (lf 141304224751809)) (node (node (lf 963857191810515078) (lf 126458199326806) (lf 963857191810515078) (lf 963857191810515078)) (lf 136901614297269) (lf 123710025195679) (lf 3506485)) (node (lf 53330676293657) (lf 450607) (lf 136905372803303) (lf 3285391))) (node (node (node (lf 13221568645) (lf 13087506460) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034107016) (lf 5436448781) (lf 13651140117477859147826)) (node (node (lf 7674638256168252850316) (lf 105565196386356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607913) (lf 1761367) (lf 3293443)) (node (node (lf 10404369013426501148690) (lf 138553901154406) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550824091) (lf 6510223393) (lf 3547567)) (node (lf 417827) (lf 869298094524989600) (lf 1941739) (lf 3408249))) (node (node (node (lf 13355786375) (lf 117658348077086) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 7449731143) (lf 141303956185273)) (node (node (lf 29139004465171) (lf 126456051843126) (lf 29139004465171) (lf 29139004465171)) (lf 6863008549520194945170) (lf 8120967193) (lf 3408153)) (node (lf 103914654638229) (lf 68723570810909) (lf 7315431461) (lf 3178833)) (node (lf 99517145063557) (lf 1679557) (lf 1135039063399415980) (lf 3383707))) (node (node (node (lf 92918464454789) (lf 1597475) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 12396716465226540220432) (lf 2072701)) (node (node (lf 30238650343447) (lf 14362001475) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571348) (lf 68725718491165) (lf 3424553)) (node (lf 18144022470681) (lf 103915996946589) (lf 1071984270166999238) (lf 3408225)) (node (lf 127005338443943) (lf 118211393151111) (lf 1080995317913600174) (lf 123154966773776)))) (node (node (node (node (lf 1597587) (lf 1925144) (lf 1597587) (lf 1597587)) (lf 128104984289447) (lf 1679555) (lf 9445818464106941382832)) (node (node (lf 113810124972175) (lf 105564391079976) (lf 113810124972175) (lf 113810124972175)) (lf 91882494582086001678942224) (lf 1761491) (lf 141303956250849)) (node (node (lf 1677910037) (lf 136353804124246) (lf 1677910037) (lf 1677910037)) (lf 106115288703145) (lf 122610245099679) (lf 3473719)) (node (lf 123705863954589) (lf 1581121) (lf 136904835915945) (lf 3441009))) (node (node (node (lf 13221666949) (lf 15771861020) (lf 13221666949) (lf 13221666949)) (lf 1417379) (lf 100344827939109294114897932) (lf 1859795)) (node (node (lf 1543675923) (lf 123157382692916) (lf 1543675923) (lf 1543675923)) (lf 8855234388183685070992) (lf 6376054807) (lf 3416479)) (node (node (lf 120407060603027) (lf 16644923512) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 141302345490593) (lf 3293509)) (node (lf 1466531) (lf 1153027619828400288) (lf 1941613) (lf 3506553))) (node (node (node (lf 13355901063) (lf 15771877406) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 14027448463) (lf 16712007864)) (node (node (lf 10182728842672787832836) (lf 136351656640566) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 33538661720085) (lf 6241869907) (lf 3277083)) (node (lf 1302559) (lf 106115557187765) (lf 13134604255219157598244) (lf 3359063)) (node (lf 1368103) (lf 56630687948871) (lf 7584211047) (lf 3506559))) (node (node (node (lf 756683911430455428) (lf 14362632278) (lf 756683911430455428) (lf 756683911430455428)) (lf 11745419407) (lf 132506252353743) (lf 14020088513050675216444)) (node (node (lf 47832447000599) (lf 15435874371) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 6510338139) (lf 3162411)) (node (lf 35736342749209) (lf 7084401006900703232156) (lf 1071983720075411622) (lf 3375461)) (node (lf 100617059360903) (lf 14027382981) (lf 62129856946225) (lf 136349106503696))))) (node (node (node (node (node (lf 155655) (lf 1335320) (lf 155655) (lf 155655)) (lf 8486322024707362447522) (lf 15637979273) (lf 13577312605488510795824)) (node (node (lf 112710479126669) (lf 1925155) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 132506252353741) (lf 140754468946108)) (node (node (lf 118208171532435) (lf 16107044931) (lf 118208171532435) (lf 118208171532435)) (lf 101167352135846) (lf 52232909938719) (lf 3326251)) (node (lf 18143888220177) (lf 4362526767) (lf 66528037642343) (lf 3359079))) (node (node (node (lf 4630618117) (lf 10469269532) (lf 4630618117) (lf 4630618117)) (lf 101716705222793) (lf 1925327) (lf 958515)) (node (node (lf 1187857) (lf 126455112319016) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 14698569875) (lf 1157563658807279808)) (node (node (lf 2214797321) (lf 131956428636256) (lf 2214797321) (lf 2214797321)) (lf 1116998273120780468) (lf 1008928926440472734) (lf 3309887)) (node (lf 123705863938193) (lf 106115557171361) (lf 16712016041) (lf 3391859))) (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (lf 1925295) (lf 15906480269) (lf 991349)) (node (node (lf 12013707411) (lf 136351522422836) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 122060220809366) (lf 3178765)) (node (node (lf 981886983952621714) (lf 138555109113976) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221977645) (lf 1153045214564843680) (lf 3162443)) (node (lf 29139809902597) (lf 811075) (lf 68727060930605) (lf 3391869))) (node (node (node (lf 22541666164743) (lf 11275624488) (lf 22541666164743) (lf 22541666164743)) (lf 15906349229) (lf 1712209) (lf 8389615675)) (node (node (lf 10537312389) (lf 123158187999296) (lf 10537312389) (lf 10537312389)) (lf 93091568025196665124454420) (lf 14698569883) (lf 3408159)) (node (lf 122606218076311) (lf 139100906021021) (lf 13208364209916567371814) (lf 3391835)) (node (lf 56628540203047) (lf 14430101703) (lf 7449927759) (lf 10939924496)))) (node (node (node (node (lf 1204357) (lf 12885426200) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 127557309087880) (lf 141303419363505)) (node (node (lf 774704907479523460) (lf 16107462768) (lf 774704907479523460) (lf 774704907479523460)) (lf 26941055115281) (lf 16174948497) (lf 210014909087838)) (node (node (lf 118209782210711) (lf 16912449603) (lf 118209782210711) (lf 118209782210711)) (lf 100617260679318) (lf 6375989279) (lf 3391797)) (node (lf 53330676293661) (lf 532511) (lf 7584161833) (lf 3506535))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 1679437) (lf 811091)) (node (node (lf 6493974569610265067656) (lf 136350717116456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 14094467220) (lf 3195139)) (node (node (lf 50029859676187) (lf 15772467302) (lf 50029859676187) (lf 50029859676187)) (lf 499771) (lf 53332690051153) (lf 3473729)) (node (lf 1335331) (lf 106115288670369) (lf 909419) (lf 3539315))) (node (node (node (lf 9597689991) (lf 105563719991326) (lf 9597689991) (lf 9597689991)) (lf 3288703013) (lf 6376005711) (lf 958517)) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 8120967255) (lf 3178773)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 843875) (lf 3293515)) (node (lf 3557072901) (lf 1859779) (lf 139104396091597) (lf 3506557))) (node (node (node (lf 92918464454791) (lf 12215148598) (lf 92918464454791) (lf 92918464454791)) (lf 3288719399) (lf 62127843418129) (lf 16980598971)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 68725718605853) (lf 3227943)) (node (lf 999887088878043278) (lf 106115557073053) (lf 128108608413863) (lf 3342685)) (node (lf 88859811120685952352403462) (lf 14430036103) (lf 132507192058031) (lf 105562780467216)))) (node (node (node (node (lf 1335431) (lf 15033171992) (lf 1335431) (lf 1335431)) (lf 10920940892388331913224) (lf 745551) (lf 9445818464107210014928)) (node (node (lf 9961593105864873598982) (lf 16912769148) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62126769446953) (lf 5839151123) (lf 141304224686305)) (node (node (lf 963870386419851410) (lf 14362173526) (lf 963870386419851410) (lf 963870386419851410)) (lf 106115288719529) (lf 123710025162959) (lf 3522869)) (node (lf 53330676293649) (lf 450591) (lf 16175145191) (lf 3342703))) (node (node (node (lf 11074117765) (lf 117658213859356) (lf 11074117765) (lf 11074117765)) (lf 385069) (lf 6241755205) (lf 2056419)) (node (node (lf 7674638256168252850312) (lf 12080144436) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607889) (lf 6376054867) (lf 3318163)) (node (node (lf 87421711769747) (lf 16107044971) (lf 87421711769747) (lf 87421711769747)) (lf 16845856923) (lf 12986944728738600452128) (lf 3178821)) (node (lf 811043) (lf 1153027620096901296) (lf 1958123) (lf 3424633))) (node (node (node (lf 10134610055) (lf 123155906297886) (lf 10134610055) (lf 10134610055)) (lf 7315234853) (lf 7449731087) (lf 17181909224)) (node (node (lf 29139004497941) (lf 12214689846) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 189124053827670) (lf 3473689)) (node (lf 720662262378037388) (lf 68723570745373) (lf 13134604257418583752772) (lf 3342673)) (node (lf 774711505958748292) (lf 13758931077) (lf 1080994218401956012) (lf 3408255))) (node (node (node (lf 9731907717) (lf 1335363) (lf 9731907717) (lf 9731907717)) (lf 909359) (lf 15101206735) (lf 68726792364093)) (node (node (lf 47830836387863) (lf 14362894422) (lf 47830836387863) (lf 47830836387863)) (lf 828761849185206420) (lf 12839492374438441861196) (lf 3457321)) (node (lf 18144022470673) (lf 139100905971885) (lf 1071984270166999206) (lf 3490145)) (node (lf 100616656707719) (lf 127007486173319) (lf 1076488969238724782) (lf 126453501706256)))) (node (node (node (node (lf 873787397950718084) (lf 16107044888) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335497) (lf 1794253) (lf 9445818463007429755056)) (node (node (lf 96217938911367) (lf 11274838056) (lf 96217938911367) (lf 96217938911367)) (lf 91882494649641645491191824) (lf 1794259) (lf 141303956250817)) (node (node (lf 2214797335) (lf 138552827412566) (lf 2214797335) (lf 2214797335)) (lf 136902151184565) (lf 122609976598687) (lf 3522871)) (node (lf 106113677910161) (lf 4362575921) (lf 15638257833) (lf 3457393))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 14027432133) (lf 1859763)) (node (node (lf 5570207763) (lf 126455917625396) (lf 5570207763) (lf 5570207763)) (lf 8855301943827497287824) (lf 5839052823) (lf 3449251)) (node (node (lf 102815008776339) (lf 16912449643) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311931) (lf 141302345375905) (lf 3342661)) (node (lf 1859747) (lf 1597507) (lf 8389533805) (lf 3539321))) (node (node (node (lf 13356032135) (lf 131951999451166) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 14966972615) (lf 140754200363192)) (node (node (lf 99516339626131) (lf 138550679928886) (lf 99516339626131) (lf 99516339626131)) (lf 11363464594523139899412) (lf 6376087635) (lf 3293467)) (node (lf 86441664234464075638292494) (lf 106115557187741) (lf 13134604257418180853796) (lf 3408215)) (node (lf 56628003282983) (lf 47834057990151) (lf 62129856897103) (lf 3539327))) (node (node (node (lf 24740957921293) (lf 15033172003) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 123709085573265) (lf 14020088513050138345532)) (node (node (lf 47832446984211) (lf 15436636262) (lf 47832446984211) (lf 47832446984211)) (lf 3691405351) (lf 6510338135) (lf 3195179)) (node (lf 53328528793625) (lf 9298023808194401632412) (lf 1908841) (lf 3391845)) (node (lf 127005875364007) (lf 15637995717) (lf 62129856716849) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc224a4c33b0d11 0x1f243bf494b8596 0x24a4a6c79b0eff 0x1f543ae4445888a) (w 0x1c663ea8718929f 0x1dd44a8c7c90f8d 0x255631f857692a7 0x12b401e80e1003d)) (q (w 0x18e425649578956 0x1f4a4adc68312b3 0x257e3e2895d8faa 0x258628b83e70995) (w 0x3ac4b1c3d9095d 0x1e6a4b3c63912cb 0x180c33c896992a2 0x25b606b82e292d7))) (q (q (w 0x25be31986250692 0x25c634a869311cd 0x25c449586a111e5 0x25ce2a7856492e3) (w 0x25d63e987d50f65 0x24a443081a311e1 0x1c443dc86e092ef 0x25e63e4872a8dc3)) (q (w 0x15024bdc7c30e91 0x1e9431a497d8916 0x166c32e46c58d8a 0x25fe3dc87108f4b) (w 0x1824c0c5870c11 0x169c32f498387de 0x202418b880e930b 0x7e42bc4987901a)))) (q (q (q (w 0x1dde3bc87769313 0xb924c5c9790e1d 0x13224c6c6bd0e1e 0xc8c410498f87da) (w 0x203a4c8c809101e 0x12aa4c9c809063a 0xfbc265499587aa 0x26661908984932f)) (q (w 0x1f124cdc7d50e51 0x168432f499d8faa 0x2686156824c933f 0x152a4d1c3d50965) (w 0xb1417249a58916 0xba431382de934f 0xba63ea879885bf 0x169c32e49a98f0e))) (q (q (w 0x1ade35b86d09357 0x1e6a368c6c10dc5 0x1dcc3a749ad8f92 0x26be11c84190e0a) (w 0xbd24d8c1f70615 0x7a4d9c0e3059e 0xad41db49b581c6 0x26e61f7801e936f)) (q (w 0x1a1a4ddc36d0d0d 0x1aec38349bd8676 0x1f243da47078472 0x127425649bf8e1e) (w 0x270e318855c9383 0x9324e2c3790d0d 0x10fc20749c78cde 0x1f2438749c9881a))))) (q (q (q (q (w 0x224c486801e9397 0x27363bc8714921b 0x12ca4e7c3ef0991 0x207a4e8c3d501c2) (w 0xde417a49d38b1a 0x275e0f8830c93ab 0x26e24c5c98b0745 0x6ec11849b98796)) (q (w 0x16f434542318372 0x276e3dc87b693b3 0x265a4eec6530e5a 0x1f543c349df8a26) (w 0xc2a4f1c77d13c3 0x19b427549e58c82 0x27a6161830a93cf 0x1f4a382c7050471))) (q (q (w 0x7ec11942e985d2 0x214c00f49eb8b3e 0xc2c4374853908e 0x27524f6c1bb037a) (w 0x25fc3e549d58596 0xd5433e82e312ff 0x27be32680d709e6 0x19f24f8c7b90f95)) (q (w 0x27d616f89f392fe 0xb7a4dac0eb1369 0x262e0e482971316 0x23444fbc38b11c9) (w 0x19f24fcc1f90646 0x247c33189fb89e6 0x27f24ffc69113fb 0x246c4c588e50d2a)))) (q (q (q (w 0x1c4435f87cb13fe 0x27e445181c905be 0x1a5447249f98c9e 0x27f61aa8349123e) (w 0x27e24ffc03b0965 0x197445d80d713fa 0x10b24fcc18b0cae 0x26d4256849f1346)) (q (w 0x24640dd89f913fb 0x280607384b293f3 0x1284216801f07aa 0x20dc501c957093e) (w 0xfa41f6891913f2 0x15bc02f81bb0796 0x131a4fcc3ed102a 0x138c3394a05893a))) (q (q (w 0x2032503c247048a 0x1f1a504c80b062a 0x1f24379497992f2 0xb841088a0b8e1e) (w 0x28360e482970b1e 0x5ac22f84e50a41 0x1f0437e452182e2 0x28461c5880c941f)) (q (w 0x10b2509c9f909a2 0x127c30c87e1090a 0xe8c4ab8285052a 0x16f427985331002) (w 0x1cac3e5867b0cfa 0x1c3c38886bd0d7e 0x1a444118663103a 0x14cc506881e8a67)))))) (q (q (q (q (q (w 0x110c50046bf85c2 0x1284344842d003e 0x20043378957093e 0xcec1a583491046) (w 0x63c4c54711903a 0x12cc06880e71002 0x28361ea8691103e 0x20c11c8a0f0d8d)) (q (w 0x53c1438295051a 0x1b0439586e30746 0x1f1c3e7812b0d7a 0x63c1c0867d0672) (w 0xcb41ce814909e6 0x20c50088008107 0x7c0108a0d1046 0x206c40286390942))) (q (q (w 0x20e1ea842f05ae 0x1a9c0a7c53305bd 0x190c257866f01a2 0x195c29583d50106) (w 0x1c4432781c9073a 0x127c33886428107 0x1afc3168083085a 0x9340e4864f0e22)) (q (w 0xc6c0ff83031012 0x7740dd83cb1426 0x195c2b8857300be 0xfa440e856f0cba) (w 0x53a041c9f909a2 0x12b4353864d01a2 0x127c321866d1046 0x7241ce86570a56)))) (q (q (q (w 0x63c4c5881e829f 0x39c16f88010a66 0x7c25981c901a2 0x193c1ea84ab0942) (w 0x814181814f085a 0x197432b81bb041a 0x12b20a7c23b103a 0xc0e32182d5018e)) (q (w 0x53c40481f91421 0x1a242e9842c829f 0x20044ab8639093e 0xcec1a583491046) (w 0x6ec1e58083029e 0x15c42b9856f00be 0x27e426883e9103a 0x20c4fe880a8107))) (q (q (w 0x207402f81bb0796 0x20e4fc84d107d2 0xd5427989f305c1 0x280c400414f8c9a) (w 0x7241628663029e 0x1a54405880d1046 0x2644407831f0632 0x195c40e83e90106)) (q (w 0x19444fc84d10cba 0x15bc02f81bb0796 0x6160c288028107 0x2c38087b10d61) (w 0xe061bb824c865b 0x1e74299c7b90de9 0xd961b283808adf 0xbda1c0c2c505c1))))) (q (q (q (q (w 0x4ec27545718596 0xd9c1bd824c8ae7 0xdee0e4855c86cf 0x33a338c6bb0d71) (w 0x1de43b046b9859e 0x1afe03b84108d77 0x163c360c1c90421 0x1b8e168824c8d8f)) (q (w 0x190a37ac0e513a9 0x198c33e47118cda 0x255e2df88da8ec3 0x176430e825f0c2d) (w 0x86410249f98c2e 0x25e433d49fd84f2 0x28061a5864d0746 0x1b6a501c5c70cf5))) (q (q (w 0x1ac400546db8d86 0x9e41db46b18d66 0x283609c816c8d67 0x1862507c7070f2d) (w 0x10e433c4a138b7a 0x7fc3718308942b 0xb2c17946e38376 0x1bee36186fa942f)) (q (w 0x1c5a38fc6c30e3d 0xcb411c46c38d86 0x15c618a8570865b 0x155a380c7010471) (w 0x1d2c20c4a198c52 0x286e1ae824c8e97 0xd8e1ba83630499 0x1e7a50ec9790d01)))) (q (q (q (w 0xa5c363479f8f42 0x28863bf86f2943f 0xbd2511c03b05e9 0xc5450b4a2584c2) (w 0x28a618a894a944f 0x1aae35686ab0015 0x1bda356c72b0745 0xb4419c46f78f42)) (q (w 0x27f60dd89fc9457 0x28b6472831911a1 0xdf2517c0f71099 0xe145074a3184ce) (w 0x283e34782770bd6 0xc023aec99b0eb9 0x344256499b858a 0x28d6190865c9467))) (q (q (w 0x19f251bc13702b1 0x1f1c51cc2e30c5a 0x284a35ec6bd0e1e 0x2734171470f850a) (w 0xb4c32149cd8db2 0x4dc0674a138942 0x12841698a3b81c2 0x1f3c38a8a38947b)) (q (w 0x1f5437847cf8c9a 0x28fe09d81589473 0x190a520c5bf0cf1 0x19ea19ac337066a) (w 0x1dc219bc5c706a6 0xe8a3b8c41912f6 0xda450d497b852a 0x1a3c17486049437))))))) (q (q (q (q (q (q (w 0x29162f282891487 0x2812523c5190a85 0xf442594a498a32 0x2936192865c9497) (w 0xe8a527c49d095d 0x1df2528c34f0312 0x18c42ac4a538faa 0x1e0452bc2e514ab)) (q (w 0x1f2c39a87b90e2e 0x5c08a47178fa2 0xa9c50d4a598036 0x2da52dc3bd0772) (w 0x17743474a5d8136 0x4b409789ae94bf 0x1f4e52987d2825b 0x102c206848b0b51))) (q (q (w 0x29863dc87d894a7 0x452531c6a10cb5 0x45a007c00f001a 0x98417a82cf0596) (w 0x3c52c81d903ae 0x9864f8878083b3 0x145c2624a658cf6 0xb2c5118a2694cf)) (q (w 0x128c28984c49447 0x29a625284c8944f 0x12742644a6b8212 0x29be084890c94db) (w 0xd7e1af836f0499 0x19ec4cec99d0f0d 0x29c62a785bf0ace 0x29c239cc7c30e71)))) (q (q (q (w 0x17c1854a718c96 0x11842fa4a7380ba 0x179c2f489ae94eb 0x26d61e589b48bd3) (w 0x29de30289a90ac9 0x1e2c30287b90f39 0x29ee2df8a798ace 0x29c633185dd14e1)) (q (w 0x29ee2a785dd14f5 0xee253ec94d0c09 0x29fe1de82a906be 0x152a540c6290ac9) (w 0x1ee43c04a838902 0x2a162d089388f03 0x1e32530ca610f15 0x14642a4478d8f42))) (q (q (w 0x11f428b8548950f 0x1e1e51c87869513 0x1e0a51cc5bf0cf5 0x165432f47838f42) (w 0x2a3607783089517 0x1eda547c1ff060d 0x27c633e87b793e2 0x157219cc1390671)) (q (w 0x1542bc4a9187a2 0x19e44b4860a9527 0x19c6338800a952b 0x5340a8807f0259) (w 0x198c54a412d82ee 0x2a5e19d83b8952b 0xc2a54cc2a91435 0x26c0b84a9b8406))))) (q (q (q (q (w 0x2a7e04c80b6953b 0x1522550c24506fd 0x9fc1834aa388ce 0x2a9e2a78566954b) (w 0xbda554c3f1081d 0x7741864a25944a 0x2ab62ee86049557 0x1f1e3e389ad0c09)) (q (w 0x26b614b82950ff5 0x56a399c7350e65 0x153c2b44aaf806e 0x2ace14a87fc9563) (w 0x2ad63f08299103d 0x157255bc1d705ed 0x165c2074ab993c6 0x5408b4abb8916))) (q (q (w 0x68c1de41178232 0x2af602d83068233 0x9323c5c7b90f15 0x1ba255fc37106c2) (w 0xfc455d46e98e6a 0x237c1a7882e9583 0xef454c83b89587 0xdc13181d69533)) (q (w 0x111601c8444806f 0x81a01bc1b9006d 0x6f416a42078376 0x19ce2dd867285ab) (w 0xfea2fbc5b70bed 0xf3c2a843fb8796 0x8160dd82048aa3 0x822105c1bb0415)))) (q (q (q (w 0x16dc2fa42098376 0x175e2da85d68beb 0x17622eac5b50ba9 0x6e40eb45d98b6a) (w 0x76e0dc81da83af 0x267a53ac5b714e9 0x16b42e6499f8d3a 0x7ae0d981ea8b9b)) (q (w 0x7b20f7c1b303dd 0xf1424d41ed8366 0xf8e1e183e28937 0x7421f2c3c307c9) (w 0xf041e941d18362 0x17ae2d785ea87a7 0x27aa4d3c649134d 0xc5451149eb80e6))) (q (q (w 0x2b1618f8a629447 0x1c5a563c31b1355 0x160453d47178c9e 0x29c62c08a7094f7) (w 0x2a2f4c5af0bd1 0x1abc00546b58d6a 0x1abe37e82388017 0x8e237ec6ff0471)) (q (w 0x1c2412d42398e06 0x1bfe3a3841884b7 0x1062381c7490831 0x1d3c20c47098e9a) (w 0x10663a884188e8f 0x126a21ec7530879 0x1d6c24d47498eb2 0x1d363b284e08937)))))) (q (q (q (q (q (w 0x18d2270c76709c1 0x1ea431a474f8f4e 0x1d4e3d786348ea3 0x18d23acc7ad0c69) (w 0x1f543a646358f56 0x96e3e4825a8e9b 0x1d3a270c7c909c1 0x1e84365474f8f92)) (q (w 0x1d463dc87508d97 0x10f236cc7790db1 0x1cd4372443d8ef2 0x1b3639a86cc8dcb) (w 0x1bfa357c7c10d5d 0x1f0c00546ff8f82 0x1bf63e186fc8017 0x1bba381c7c30e05))) (q (q (w 0x1ec439d46ef8f62 0x1cee3d887428e6b 0x1d223a1c7b10ec5 0x1e5411c47498f62) (w 0x1c263ca87088473 0x1b7a364c7730d91 0x1dcc39e46df8ee6 0x1d163b987448e7b)) (q (w 0x1ad23adc7730ed9 0x1dcc3a346b58ee6 0x1d8e482801e8e8f 0x7a211c423003d) (w 0xf2400f43cd879a 0x1d9643a801e8793 0x7a3b3c903003d 0xf2c00f43bf877e)))) (q (q (q (w 0xf3e1e7801e8797 0x7a20ec41d003d 0x228400f44298852 0x1dce471801e8edb) (w 0x7a3bcc911003d 0x23dc00f47959212 0x1e9e467801e8f43 0x7a3d4c8ff003d)) (q (w 0x23ec00f47ab9026 0x1ebe45c801e8f5b 0x7a3d8c7f1003d 0x74216401f906a) (w 0x1ee643c842c803b 0x10b2009c0130859 0x222c3dc40198032 0x1d8e4458762885b))) (q (q (w 0x1d922a8c1bf0aa1 0x22243b34765835e 0xefe43b83be8ecf 0x1db21e7c1bf079d) (w 0x21cc3b9476d90ce 0x1de644b87788ee7 0x1e823cac88f0f29 0x21bc3d347a190fa)) (q (w 0x1ea644287a88f4f 0x1eb23d5c8070f55 0x21ac3d747ad9102 0x1ec63f387b08f5f) (w 0xc3200fc829003d 0x72452b46e38dc6 0x1f064ee83a28f73 0xb823e1c1c90ac1))))) (q (q (q (q (w 0xf323e4c1c91386 0x12b425984a107b2 0xd241a588428fab 0xb24163832c8fcf) (w 0x272c3bf87c88fe3 0x7448647c98c9e 0x204e49e80130032 0x1b0c3c08a5505c1)) (q (w 0x16fc33d87d10f96 0x20d632681c90b1e 0x1a1a43ac64b1471 0x18e443cc5d704ce) (w 0x256c25684b30886 0x194c4df82e29143 0xf4425748b9858a 0x238e1a487c0919f))) (q (q (w 0x23de24585a5081d 0x23ee46285dd117d 0x236a47fc1d505ed 0x163449849038b1a) (w 0xd3c41649058b06 0x7dc1e649098696 0x21e4341491193ca 0x256e255844310f3)) (q (w 0x182a4dfc1f90aed 0x11c410b856f8ade 0x15624e1c29900da 0xb8431487130f06) (w 0x724327858f106a 0xcec34549dd8b7e 0x2afc15383bc93cb 0xe2c4784a398772)))) (q (q (q (w 0x295e24e88ce94ab 0xe8c068872b0f92 0x18b44ee4ac99316 0xe2c46e4835906a) (w 0x2b2e165830693bb 0x1322566c0c30991 0x16f43414acf81de 0x2b4e01d82f295a3)) (q (w 0x1bfc0e5873707a5 0x11a42ac855715ab 0x182c314866509e2 0x25443cf88750d02) (w 0xe8c395872f0efe 0xa5c2df864b0b1e 0x1564314867895af 0x2b66325877f12a2))) (q (q (w 0x237256dc2850779 0x19e256ec861072e 0x9942eb4adf8cc6 0x1a1c12f89c695c3) (w 0x79419649c78d16 0x9940eb4ae383be 0x18ec17982f50076 0x842572c68b0d0e)) (q (w 0xa9c1264ae783ba 0x3c43584ae9855e 0x17740f1856681e3 0x11b420c4aeb8a9e) (w 0x19a43474aed88d2 0x2bc62e0860295df 0x2bba579c6390991 0x17fe2ff8aed09fa)))))))) (q (q (q (q (q (q (q (w 0xe8a577c1e3154d 0x16bc3024af5852e 0x6c41084af78b5a 0x128c2b94af98366) (w 0x1ff257dc66d0a3a 0x2ba6449893d15d2 0xc4457ec10f0611 0xc4450b4aff8596)) (q (w 0x2c0e33786869603 0x15a2582c10f098d 0x3ac1df4b0783c6 0x3a42564b0981c6) (w 0x147c28e88129617 0x265408784c7161b 0x147c2624b0f893a 0xe5c4304b1187ce))) (q (q (w 0x41c4b283ca9627 0x224c26284c707de 0x2c5e2ee8564962b 0x743b94b198a9e) (w 0xc0258dc0130032 0x1dc05c41e183c2 0x1c454f4b1d810a 0x2c7e18883b4953f)) (q (w 0x1562590c3110611 0x3c2591c1b1036e 0xe4438340f181f2 0x4344cb40f98bfe) (w 0x265e24e8b148bff 0x243c58ac5bf0aad 0x21d2592c3c1078e 0x1c841ac4b278cc6)))) (q (q (q (w 0x1c8624e8b0a86b3 0x19f2594c10d139d 0x2432595c3450cce 0x12aa596cb1d153e) (w 0x270448e4b2f87a2 0x192c2df8ade9663 0x41c086890c9667 0x29be0888a6e966b)) (q (w 0x1c2a59bc3f50031 0x1d5259cc29f0d5e 0x131223ac4750dfe 0x94c2e6475587da) (w 0xf4c338873e8b9b 0x2cf61e0802b1677 0x2cfe165831105e9 0x84a5a0c5b10ab1))) (q (q (w 0x19e25a1c1b30362 0x2d162e484311432 0x1eea025c04b0ad1 0x1240254b478f06) (w 0x12e21883d28093 0x285a5a4c54f0aad 0x15825a5c31106da 0xf4a5a6c4370876)) (q (w 0x1c1c3c947398e72 0x1a3a2e6c5ad0b9a 0x15d23c9c5b30b5e 0x153c0244b4f87da) (w 0x2d062d68b4096a3 0x2d4e2e582510cf5 0x2c8250cca190cf5 0xfc1e44b218596))))) (q (q (q (q (w 0x2d5e014821296ab 0x72e0e5806b042d 0xc3a5aac1b916a9 0x23b458d4b59821e) (w 0x25e04b80a89637 0x1eea054c0f50601 0x7741874b5b8f1a 0x2d7e00e83ca96bb)) (q (w 0x1c125b0c7970bd5 0x15da143c287051a 0x1e825b1c5ef03fe 0x246400e80130032) (w 0x2cb60cc8b2c96cb 0x2ada5b3ca6f098d 0x259416780e3144a 0x2da61f784c4956f))) (q (q (w 0x2dae1f781110991 0x24345b6c0e30959 0x2dbe24e896516d6 0x1a225b8c385135d) (w 0x2dbc46e4b738cde 0x2cd458684ca96df 0x2dde31c84aa96eb 0x78c2ae8a210425)) (q (w 0x3a459f4b798a9e 0x9842ab4b3f86d6 0x1724218867916f7 0x11542b44b7d8c96) (w 0x78c2a7858515de 0x2e061ea84ae96ff 0x1a3a5c1c49d0ea9 0x265c5894b858bb6)))) (q (q (q (w 0x265e26a891d16de 0x2e1e2cb83ed081d 0x2e2623c84831025 0x2c4c24e89951619) (w 0x2e3659a8b129717 0x24744cb8b8b16dd 0x6ec183499789aa 0x2e2e2f7857a96df)) (q (w 0x1d1a5c7c5950cb9 0x1d2a5c8c50109fa 0x15ea5c9c50109fa 0x15725cac5ed07d2) (w 0x6c40db8b431442 0x2e5e06889c09443 0x2c6a567c3db159d 0x4a25ccc51d0a3e))) (q (q (w 0x2d542574b9b8db2 0x67e0cf8a5a973b 0x296e15882a90499 0x2e7e0de81b905e5) (w 0x7a5d0c69f0cb5 0x2d7a5d1c0e901d6 0x13125afc3e707de 0xe2c4264ba58a4a)) (q (w 0x2d25d3c315109e 0x643ca4ba98556 0x232a5d5c939003a 0x10c42ab4bad871e) (w 0xc541cb8bac975f 0x25925d3c997174e 0x199433c4bb1893a 0x171c50e83a29767)))))) (q (q (q (q (q (w 0x25e41d14a1d869a 0x13941ea8b5e976b 0x33c2578a050992 0x127416780e3020e) (w 0x2ca43d34bb79762 0x236424e8bb1176e 0x1c42074bb790de 0x265c18a8bb69773)) (q (w 0x38c5d14bbb974e 0x1dca5dec9c11747 0x38c4e04bbf8716 0x12745948bb1177e) (w 0x6f4388842c977f 0x103a5e0c3cf0796 0x8125e1c48f00ee 0x2f162bc857504fe))) (q (q (w 0x2f1e038848f081d 0x2e9e5d38bbf1775 0x15425d6cbad1099 0xd42044bbb8b72) (w 0xe5c4274bc9881e 0x2efe5df8bb69797 0x10a41e584231749 0xb2c5b58b6f156e)) (q (w 0x21325d2cbb1093a 0x2e945d64bcd871e 0x2e965d3820d0a56 0x13244f68ab70795) (w 0x2e945df8b29021e 0x2ec424e8ba7041a 0x2e9e1c58bca974b 0x2e9a5d6c0e3095d)))) (q (q (q (w 0x2e965d282fd177e 0x21e2569cad305e9 0x2eb41e54bbf932a 0x2ec424e83ef07fe) (w 0x2f461cb885e979f 0x1745e7801b0225 0x2f4e24e8a05098a 0x1e524cec99d0cf1)) (q (w 0x2adc3ca4bd59652 0x127446d888f16d6 0xffc2554bd79762 0x9242114bd9893a) (w 0x131427185250ce6 0x2dac3218bd914d6 0x2ec424e82cb15fe 0x2a9c107860495ff))) (q (q (w 0x2f763cf8bdb8ab2 0x1f643ed877f0f16 0x2134281868f0fae 0x16fc2ee854f0cc6) (w 0x235446f8bb70c96 0x8342958bd715fe 0x132a57fcbbb0afe 0x2bfa5dbc3ef0222)) (q (w 0x166c32d86950d3e 0x265c5d2831f0cba 0x2f4455b8bd495ff 0x2ec424e820d111e) (w 0x2f561cb885897a3 0x218c5ebc6630d1d 0x2bac3c683970fb6 0x2f4c27d8bd50bba))))) (q (q (q (q (w 0x26725e9c2fd0afe 0x198c32585bf09e6 0x41c3d4877915d6 0x2ca45de8bd90992) (w 0x12745d88bd117a6 0x15fc32d86950d3e 0x267618f865d0b36 0x2bfa07cc0f90c05)) (q (w 0x26764cb8ba5133a 0x2bfe155809b0169 0x2e96074836305e9 0x7640858b550965) (w 0x12b42b8894b0942 0x42c42a41d9862a 0x38c3d0838f1452 0x83446881d901d6))) (q (q (w 0xe2c4ce88e5132e 0x195a0ecc99d11ca 0xc7c32f4bbd8d22 0x1a7c2d0899703b2) (w 0x21525e8c99703b2 0xc7c32e4bd381ea 0x13cc59f883697b3 0x153c2ee8bda97bf)) (q (w 0x1e043cf859b122a 0x1f143e587cd13c2 0x163c3318bd90cf2 0x2f4448d85bf0c96) (w 0x265c4ce81d917be 0x2f6e34a865a97b3 0xc7c5ec8bdf923e 0x2f664ce899703b2)))) (q (q (q (w 0xa443cc87db01f1 0x29ec4f0878d0512 0x163c0f185dd15d6 0xc7c3d240f98b7e) (w 0x3e448a899703b2 0x2f4448d8bd911a2 0x267443d88f5122e 0x2f4622d85f481f3)) (q (w 0x76418f80f917bd 0x131207cc997133a 0xf8a5ecc49d179e 0x13544784bdf809a) (w 0x7a60f4830097c3 0x1c1438086b501e2 0x1144226856497c7 0x2dc01780b497cb))) (q (q (w 0x2d60f88306805f 0x15225f3c34b0cf5 0x2fae28d8be988ee 0x2fb62ee866312d5) (w 0x290e2ee86631485 0x21d25f7c6930cb5 0x117c1fd4bf192a2 0x2fd634b868297e7)) (q (w 0xee41b08a5b0779 0x2a4e0298a9297ef 0x1a024a9c9530a6d 0x193c1a585bf16f6) (w 0x2fe624e8b6a96f7 0x22b25fdc5bd0aad 0x1a645fb4bfd8b1a 0x2ffe348865a97ef))))))) (q (q (q (q (q (q (w 0x75a600c03f03ad 0xc1a601c2f7144a 0x20c2bb495592aa 0x9e40574c058aea) (w 0x300425940af8136 0xb2c55e8a289803 0x301e02d8208957b 0xc1c061805b0ed9)) (q (w 0x192c58a4c098612 0xfb42044b158a9e 0x297c17486029817 0x12742554c0d8bba) (w 0x304660082f6981f 0x28e2609c48b0c3d 0x4445364a398356 0x153c2c08558982b))) (q (q (w 0x42424e8b9c982f 0x30661ec84aa973b 0x151260dc34b1069 0xe2c4704c1d8d42) (w 0x12b406283be983f 0x12ca273c4e71832 0x23e2610c0e707b2 0x13544084c2389aa)) (q (w 0x309e5a38556984b 0x194a614c69712f9 0x191c2c68c27984e 0x150a615c3c70782) (w 0x30aa616c1a7091a 0xfa42ba4c2f8b7e 0x145c23b85429863 0x7400983be9867)))) (q (q (q (w 0x30de1a78760986b 0x1a2a61cc7b50ca5 0xf0c5834c3b86e6 0xdcc3434b07878e) (w 0x1a8c6178906987b 0x310606684ac987f 0x310e06280e7077d 0x3102622c4d311e9)) (q (w 0x127460c4c41818a 0xefc26988f5188f 0xb8a624cc411022 0x2c440a14c4b8d86) (w 0x12bc4ca80e70026 0x134447a83d9093a 0x1f52626c3bf1202 0x1a1c19881451886))) (q (q (w 0x21dc3498c190c72 0x31344084c4f877e 0x23f2626cc4f11f2 0xf041bd4c4f8b36) (w 0x139c626437b878e 0x1522626cc491216 0x1b0c3c2454988fe 0x314e2af82e518a3)) (q (w 0x132262ac4d111e9 0x134447a8c5787ce 0xb8c370814c98b3 0x1b1438682e28dc3) (w 0x3176268881098b7 0x195a62fc31f05e9 0x134447c4c618b36 0x31066208c4c98c7))))) (q (q (q (q (w 0x19341aa80d70dc1 0x270462a46e1858a 0x62c37088b71612 0x243c41988f909e6) (w 0x258a370c8110256 0x310437083bf1886 0xa141174c4d919a 0x3152632c1dd0382)) (q (w 0x23e44088c4d093a 0x32c62c8810989b 0x3345c0801d019a 0x24043708c43189a) (w 0x23e462084e7119a 0xfb42cd89c8819b 0x1b86530856489cf 0x310e487864b1649))) (q (q (w 0xf0c2ee86e114bd 0x1d3a370c663078e 0xc7c45b82c50c9a 0xf143c4838b11c2) (w 0x307a626c663078e 0x3134583889f0646 0x313634e85a10cbe 0x23f462ac5950cad)) (q (w 0x2c92626c69d189a 0xb1432686c50efa 0xf1c1e2831f116e 0x2a8a62cc90f0cc6) (w 0x316460f4aa382e6 0x319e07e84c298b3 0x31641c58a6311c1 0x31244858c4d120e)))) (q (q (q (w 0x310448788cd019a 0x31362bf865c9883 0x195a634c58f113d 0xe2c4708c6b8d42) (w 0x319a637c57f18db 0x2142633c3c50786 0x23d428c8c71872e 0x19343ac86bb18ce)) (q (w 0x198c1e383c5058a 0x1a7432b475989f6 0x3346378c4098cf 0x336624890b119a) (w 0x310659289e3160d 0x51a624c49d0989 0x166c5948551066a 0x12745b484e5002a))) (q (q (w 0x175a19ac0cd1202 0xfd426545518886 0x12745b443f5821a 0x241c2c486e098df) (w 0xc8c44f86570d3e 0x13ec1c588e10cba 0x1a5460f46e198de 0x243c466865718e7)) (q (w 0xcd406688cd0dc2 0x272422c80188dc3 0x163c44f8073081e 0x241c1fc890109ca) (w 0x31d431e8b6898eb 0x31a263ac3f90af2 0x31a64838c7503f6 0x132c22c84a30031)))))) (q (q (q (q (q (w 0x16c20789c90992 0xfe44808c7580a6 0x13940b3852498ef 0x17b46338c6f0992) (w 0x31dc2bc857b0c7a 0x1492634c3f918d2 0x16c272857b08c6 0xfe42648b69021a)) (q (w 0x1a4c62c4c778c7a 0x319c32b865d120e 0x16c5364c5998ee 0xfe46348c590af2) (w 0x233419a86e111fa 0x16c2644335819a 0x31660ce85448dc3 0x155e2ab894d0c05))) (q (q (w 0xcd619a8c5d11e9 0x196a62ec6a1183d 0x139460e4c69863e 0x68c5f58a830032) (w 0x31746388901183e 0x307e46680cd11f2 0x241c44f864b1881 0x243c2bf85a10b4e)) (q (w 0xcd619a8c1e9883 0x307e162864d05c5 0xb8a63bc0d10965 0x12744ca4c798692) (w 0x19bc274814498f7 0xcd4612890a98fb 0x31fe2698810984b 0x242a640c1a30a89)))) (q (q (q (w 0x2cda641c33518fe 0x4342a384cd0882 0x19bc27481470a32 0x1a2c34380150c72) (w 0x1a6c48081a906e6 0x139428c8142828f 0x13a634d8c80899b 0x13a40a083310d0d)) (q (w 0x542668c7d0d36 0x2d6c2b24141828e 0x31bc47a41478ca6 0x13a631c8b688663) (w 0x151e0668c830661 0x146459bc38910a1 0x3340a088e10a8e 0x23d461288f9119a))) (q (q (w 0x14642ff41419906 0x134c47a8b370a8f 0x309447c890b1022 0x2cde46680cd066a) (w 0x15125adc2c505c5 0x50c63ecc3f09ca 0x23e459b88e1002a 0x242c0a0890f184a)) (q (w 0x3112641c0cd066a 0x204464181670bfe 0x59e06683351216 0x30bc61f897d120d) (w 0x59c0d18117099a 0x243c59b88e1002a 0x33461288f90282 0x31120b3c3351216))))) (q (q (q (q (w 0x13342ff4c8393be 0x320c0a184d311ea 0x23e4408801502ce 0x33419a890b184a) (w 0x59e2a38c448287 0x132c3ac8721116d 0x204426988f507de 0x320e2408542899b)) (q (w 0x30cc45b80190eb2 0x243c0d489010e42 0x6a4408811718fa 0x2cdc4708143099a) (w 0x309447c8141121e 0x33446683351216 0x309447c881102ce 0x33606683351216))) (q (q (w 0x5064f087b30ca5 0x50e47e889f160e 0x59e4b089df0031 0x2aec47b857f0285) (w 0xfbc0b38051081e 0x12b42558b0907aa 0x134c47a848b093a 0x191c46689011022)) (q (w 0x59e25084ac8287 0x30d219ac49d131d 0x23d2266c9010032 0x303c622475998fe) (w 0x277e28d854291ef 0x1d66256849d0eb1 0x23f259bc51313cd 0x6428b8b831632)))) (q (q (q (w 0x243c3d989e1166e 0x134c617865311ea 0x204447b83d50952 0x24041e187591612) (w 0x241c2c68647019a 0x1a6c4dd41438286 0x1d6623b84cc8953 0x30640618331077d)) (q (w 0x23d424e8961095a 0x31c2198c81109a6 0x1332198c3310a36 0x31fc47a851318f6) (w 0x1a0a47bc8cd0662 0x10fc22084ab0c72 0x133424f89e69613 0x23d259bcb0913cf))) (q (q (w 0x204421484d309d2 0xb8c1aa883301c2 0x306436280d10e1a 0x127c2758661095a) (w 0x19241e383c510ee 0x150461f88e09067 0x30bc48384870716 0xcc447b8833099a)) (q (w 0x23340a188b7058a 0x31ec47a4143819a 0x50c48789e718fe 0x2334066833111ee) (w 0xcc61c588cc8287 0xcc447081a318e1 0x50c4858c5d0a96 0xd345014331919a))))))))) (q (q (q (q (q (q (q (q (w 0x21de0ce85429067 0x31c247bcbf10e55 0x168432b49e78a2a 0x31b46208c4e9407) (w 0x19d40a1890b119a 0x1d642128b3697e3 0x243c3498331019a 0x3360a1890b17e2)) (q (w 0x33422c89e70999 0x195a066c331119a 0x19720a1c69d0b46 0x120406644cd8b3a) (w 0x193c1bd40cd8662 0xdee26880f88663 0x22dc06688f91022 0x2c1c3c4877f0662))) (q (q (w 0x169c2cd889f11fa 0x318a198c57f119a 0x18223acc811019a 0xcc432b49e7852e) (w 0x2c1e1a582e08663 0x1b143be858f1649 0x22dc33182c50c9a 0xf14191831f113e)) (q (w 0x2cde33a88cd078e 0x15e24cec99d113d 0x166c1f68bc518ea 0x2334639833097e3) (w 0x30be5cb8c4a984b 0x2cdc32e857f1649 0xf1433186c50efa 0x1934353890f078e)))) (q (q (q (w 0x17e40668c25121e 0xcc646682c50662 0x2674592c5a71469 0x23d406688f91022) (w 0xcc445b8759133b 0x267625a899c8663 0xd2c3268c2f0ea5 0x1a44470890f0cc6)) (q (w 0x22dc16286570d3e 0x23341e383c5133a 0xcc619889070b42 0xcc6198875911e9) (w 0xcc448580cd1845 0xcc622c840a819b 0x131a066c0cd1021 0x122c20843c58946))) (q (q (w 0x23360ee85688eb3 0xc22470c5a10cb9 0x107c292499d8c82 0x308e27d8542966f) (w 0xf1e1e383c3162d 0x4f6253813d019d 0x102a58bc31305e9 0x9ec2fa4c2580ee)) (q (w 0x268615089a0985f 0x1044230805507f5 0xe544d74c358812 0x9d40f54c3f8722) (w 0xbda620c5650ad2 0x3116165831501d2 0x2dca0c2c1950309 0x1eaa5b9c24d06ce))))) (q (q (q (q (w 0x20740098019003a 0x128407186b89897 0x11dc24080188d73 0x24e40098baa989f) (w 0x31c17582d49757 0x1fc63f882e285d7 0x27ee331835513f5 0x21c262ec63d1329)) (q (w 0x21b418f8c638716 0x6d45834c6d862a 0x2232583c64d0362 0x30c3b24c7194e2) (w 0x7c41b28a2305ea 0x6bc5148abd060e 0x31ce18a82cb110e 0x201263ac0eb0ec9))) (q (q (w 0x2194349887f06f6 0x31ce18a865b18e6 0x31d455ec3151579 0x4445ce4c758186) (w 0x6cc34e8c70973b 0x31c4268887e98e3 0x2e7443d859b1106 0xbd419d865b0cba)) (q (w 0x31cc63a8571112a 0x21125cec2cb062a 0x2e745144c71821e 0x31ce18a865a973b) (w 0x223263ac5bf0ab1 0x2e744024c7d8b42 0x31fe2ee8566973b 0x2ec45358c150ec9)))) (q (q (q (w 0x2f3e269887b179e 0x26c2642c0eb11fd 0x134c40249b18222 0x3226269887a990f) (w 0x2012645cb6b0ec9 0x1eec3294c8d89aa 0x2f3c4024c8f8dee 0x2f3e5ce8891035e)) (q (w 0x2242648cc850ec9 0x32565ce8c93990e 0x324264bc4d31121 0xb2c18989b10212) (w 0x32124d8cc9510f6 0x252a642c3130596 0x21ea4d8c3131362 0x2ec43b24c91990e))) (q (q (w 0x134c43d81110212 0x224264acb9d1122 0x26c44328b9d0b22 0x326e646887e9933) (w 0x6c43128a910821 0x144c5af4625836e 0xfb45588882993b 0x2ae464fc1b307b6)) (q (w 0x6c4208840f07a2 0x326a55cc647036e 0x2e744488ab9091a 0x2d0a650cc99179e) (w 0x1d945358c9f0f0e 0x3284031807100ee 0x2d0e64c89b110ca 0x2ec424e8b6b00f9)))))) (q (q (q (q (q (w 0x32742064c9f9362 0xf442408bb1140a 0x32540368a2110fe 0x327c55c880509aa) (w 0x6bc3238b430fca 0x2f3c5ce8891110e 0x324464c89b110ca 0x159a4d8cb9d1122)) (q (w 0x31f255cc71d0f1a 0x6dc0d985670bba 0x190417b4b438afe 0x6400e8764973b) (w 0x13ec5c14bcf8026 0x21b434d8c6298fb 0x1cc5604c919362 0x2194441888d0eca))) (q (q (w 0x16442c1858d01c6 0x322424e8bb1095a 0xe2c4364c89900a 0x211264cc9b1192b) (w 0x150428d871f0152 0x156c62780190f0a 0x265407183d10eca 0x19b44b384ad0956)) (q (w 0x1a2c4dd85bd0c72 0x6c444381b50366 0x21b44028c91036e 0x3264438836d1362) (w 0x31a463140a99912 0x21b405488911922 0x3f418040a99362 0x259e26888048ab7)))) (q (q (q (w 0x32460548c8990fe 0x196c18f81d91009 0x21fc4cc88651922 0x2a464d41d98152) (w 0x22420ecc1d91122 0x1a546314999991a 0x26c4436899918c7 0x2a60ec80a910fe)) (q (w 0x2d0a0ecc3210999 0x16fc2ac877d13c2 0x1684441888d0c96 0x22540db81b10b36) (w 0x156a5a1c57f0152 0x31fa646c1b50366 0x1a3a63fc1b70366 0x1972648c66309fe))) (q (q (w 0x2e825a1cb4318da 0x2d0c6494c6d863e 0x327626a887e9937 0x2e2a64fc5831105) (w 0x68c64e4b8b83ea 0x21c41cb83b5108a 0x2d0c44888051932 0x2e2c50d89b110da)) (q (w 0xfb444381af056a 0x167c64c8871063a 0x194c5a38b22908b 0x19142c685bf1363) (w 0x2d0c44880a9112a 0x21164228c99911a 0x2aec1e880631441 0x164443f848b0812))))) (q (q (q (q (w 0x219464c8597132e 0x12d440283ed108a 0x22545a188910c8a 0x2d0c64b48458152) (w 0x211464d887a932f 0x28862508ab6908b 0x1d0255bc5bf1645 0x172422a83e30e72)) (q (w 0x2c8c2ae85670ad2 0x1ed43d9877f13c2 0x2400281b30ca6 0x225432281b70362) (w 0x220c2c189970152 0x20145a18891108a 0x145838868800b 0x21a43268ab68013))) (q (q (w 0x1ce62c680a9800a 0x12ba422c319192d 0x19340db81b11522 0x195a4cbc00510d2) (w 0x163c4468ab78d3e 0x2aee2bf85911122 0x325c591c3230cb9 0x265c2bf8abb10ca)) (q (w 0x2443882e501a2 0x6d43a78493100a 0x21a432681b70362 0x265e3bf89cb000a) (w 0x15e255dc58d1119 0x265a5a1c1fb07e2 0x168431249978cc6 0x18c3f2888d091e)))) (q (q (q (w 0x2be41098295052e 0x1e0c37981b10366 0x1b1426988910e26 0x198c38681b7036a) (w 0x14434864d160e 0x1a742fd888c8c4b 0x12dc32b887f0d1e 0x19ec312857f09a2)) (q (w 0x6dc0da86630d8a 0x1c341a587d70c9a 0x224458386c30fa2 0x14434899709a6) (w 0x134c448831b10ca 0x21b22fdc84510e2 0x6d40d985fb0ab6 0x194a2adc9970e36))) (q (q (w 0x156c40245fb8b26 0x321c44888e10ab7 0x22442ad865c8c4b 0x31fc441455b990e) (w 0x1894446855b0b36 0x321c44889970f12 0x18942bf855a8c4b 0x189616883068ab7)) (q (w 0x27623f2c31b0cb9 0x9a42eb48458676 0x1a4c32b48e1888e 0x32242ad8895132f) (w 0x2c1e31c84b093b3 0x1e4263fc0d11495 0x26343794c878d86 0x22344508a1f01a2))))))) (q (q (q (q (q (q (w 0x193c0d881b50366 0x1a4c2d0800510d2 0x156c44a896710fe 0x169c4ec41b393b2) (w 0x156442282e092cf 0x322618c8bda931b 0x259c43281b310e2 0x26320d9c55b112a)) (q (w 0x323438d89cb0efe 0x6c40da864f100a 0x318c0028869036e 0x156c44a81b310da) (w 0x29720d9c9d90afe 0x16f42af42a38546 0x11642a5455b87a2 0x6ce0d98c928abf))) (q (q (w 0x270460c80e11915 0xe2c0a7886d104e 0x1a7444a887f0cc6 0x12740d881b50d22) (w 0x1443481b310f6 0x344257414f9406 0x263634f8a0292cf 0x21ea0a7c14f10e2)) (q (w 0xb924ecc1b3172e 0x6c40da89d90c9e 0x2bba52ec00510d2 0x220c3278c170bfa) (w 0x195c18c859b10da 0x21a40d8869517b6 0x223414b8871000a 0x2a444a45fd829e)))) (q (q (q (w 0x53c4468af90bfa 0x1e0c37b870d13c2 0x22342c78a5d0e26 0x1f9464a40a9829e) (w 0x219432e832310e2 0x2a443285a70152 0x53e06888ce8153 0x258a2fec887179d)) (q (w 0xfb45c548cf893a 0x1644446888310ca 0x1ed4329858d0b06 0xcec1b382e11396) (w 0x6c444381af036a 0x224432481b310f6 0x219600288690152 0x2a444886491361))) (q (q (w 0x314a4d8c00510d2 0x12b425580d107a2 0x219434585bd093a 0x21ec0db81b1036a) (w 0x2a444886490366 0x3b2432c00510d2 0x12b44ca8b5f159a 0x21ec44381af1832)) (q (w 0x18e400288650366 0x156c34141af8cda 0x21ec0db849d0956 0xb9438987830366) (w 0x6d405488910c92 0x209c06b81af0362 0x2014002886910ca 0x127454884aa835f))))) (q (q (q (q (w 0x6d417287130f06 0x6cc43d81b70362 0x21a405488910c92 0x2e5c0d7857f000a) (w 0xb820d7c1b310f6 0x22520dbc6c30676 0x2a44cc41af835e 0x19242c186528ab7)) (q (w 0x272c3da800510d2 0x6bc05488910012 0xe3c63883348013 0x6cc43d838b10da) (w 0x17f2004c0091106 0x15142a58513090e 0x21fc0d9887b1512 0x16f430b45fd8ab6))) (q (q (w 0x1a3c33d857f0bb6 0x122c27d86630ca6 0x272c3da870d12ba 0xd5417086c30fa2) (w 0x21fc2fe81a9104e 0x6bc00488710ab6 0x2a444886490362 0x260da800510d2)) (q (w 0x15022fec3e70989 0x156c43f848b0012 0x1ed43bf87388013 0x22340d780a91122) (w 0x163432941af8012 0x223400288690c92 0x2605488910012 0x222adc5170bf9)))) (q (q (q (w 0x298452f4009835e 0x22342df89b0835f 0x1a6c3518abb112a 0x224400484d510fe) (w 0x1d92004c8050152 0x12745b581091832 0x327a2fec1b310f6 0x1ed432985fd066a)) (q (w 0xb941c5886d1396 0x21a40da81b10c92 0x21ec0548891000a 0x2443889d90366) (w 0x262c18ab0800b 0x2baa054c583154d 0x160458c41b18b12 0x6d632787c28367))) (q (q (w 0x2d4a2fec01b1441 0x19344fd47398c96 0x1f0e1888a988ecb 0x28e2402c43316f9) (w 0x192447148278d36 0x1ee632787b890cb 0x2de2434c64b1431 0x192c5a2486d8b0a)) (q (w 0x21ee1498a1c90e3 0xb0243fca251821 0x149a15fc2bf0476 0x2bba160c523084a) (w 0x192445c45238b0a 0x21c621988708a4f 0x220e457807b0ff9 0x221e45780731219)))))) (q (q (q (q (q (w 0x2442446c0c314d1 0x224653584c913da 0x157244ac1d31695 0x22e62a781c90c9e) (w 0x238e07489591389 0x1a2c488c8e102b5 0x2f4024832c9333 0xb941708271065e)) (q (w 0x1bec36183010422 0x140f182c50e3e 0x84412882e0865b 0xb1437d86c3065a) (w 0x9dc291432d83c6 0x12405e86b49363 0xb942ae83010056 0x1bc44e5877f0e32))) (q (q (w 0x334162864f0de6 0x16140e4854f05fa 0xb9205ec00503c6 0xb14361832d0046) (w 0xf4a196c2fd019a 0x156401289c58872 0x84c19687850aba 0x193c382873d017a)) (q (w 0x26c42a781e30b0a 0x1429185af0392 0x19ac24c875293b3 0x1d2c39a83d28cd7) (w 0x2cea50cc43913f7 0x94c4ec8a190cd6 0x1e142ae85590872 0xbf4066864f065a)))) (q (q (q (w 0x84429185af16fe 0x16142b48213008a 0xcb6002854f03c6 0x84a291c1cf05c9) (w 0x1962335c1e500ce 0x110c3454a198636 0x288626888e4943b 0x152a51cc6911405)) (q (w 0x31442ae4a5d891a 0x2f42530c64f05ca 0xddc345427b84f6 0x6a42a543778ba2) (w 0x12b2534c6a30916 0x16fc5f64a89936a 0x4c00e87b09523 0x151254cc7f90032))) (q (q (w 0x1dfc3dc455f8abe 0x126e26f849a9563 0x194a26fc2cb162d 0x170c4d7497592ea) (w 0x142ae85590872 0x2b361f68a269577 0x1a3a575c3d91849 0x26ba577c6690a0a)) (q (w 0x2be600285050a16 0x283a58bc63d0961 0x140964a0f800a 0x17a600285e8825b) (w 0x1aaa571c00515c5 0x1400546ab800a 0x19c600286708017 0x1ad2358c0050d61))))) (q (q (q (q (w 0x1438246b5800a 0x1c1e00287068e0b 0x1aba380c0050e01 0x1437e46af800a) (w 0x8e600282388dfb 0x26ba58cc00516e1 0x1414349af800a 0x2ce60028b38850f)) (q (w 0x173259dc0051679 0x1407845cd800a 0x2cf60028be281e3 0x1fc25a2c005187d) (w 0x13444514005800a 0x2d2e1ec840c8fe3 0x2cc25a9c9c11029 0x1c243b54b3189a2))) (q (q (w 0x1dae26a8b308e13 0x15ea598c59d0fc9 0x2dc619a83ed060a 0x1e925bcc1c91145) (w 0x1f825b8c59b16e2 0x17dc30c4b7d80f6 0x1c0437781ea96ff 0x4c00c87ac83d7)) (q (w 0x159a5c5c925003a 0x1c7c4f083010c62 0x129408484c6979f 0x2fb60e482e497c7) (w 0x304611980330459 0x56a612c63b0d05 0x13e261fc26904ce 0x180a629c6ff0ed2)))) (q (q (q (w 0x178c3478c63889e 0x1eec3cf87b312ba 0x8ec122837c98e3 0x322e1898a1686fb) (w 0x12cc646c0310815 0xad44554c9387b2 0x16ec3424c959272 0x17c2ba4c978b6a)) (q (w 0x32662dc85b70aee 0x325264dcc971281 0x2e2a64ac5870b16 0x27c43294c9d89aa) (w 0x135440e49f18cc6 0x32866478216993f 0x7740f1830711b1 0x134c6254ca38596))) (q (q (w 0x10ac2138421194b 0x2e2a654c919194f 0x19144a0869b193e 0x10ac21384210ca6) (w 0x16d42dd86829957 0x32be2e389ae995b 0x2cea658c1e30429 0xf6c0d94cb381a6)) (q (w 0x123449c85a9081e 0x18c03687f9056e 0x236265ac8ab0ac6 0x7244618ca31962) (w 0x8562c28217042a 0x19442c281411969 0x207465ac8ab0c8e 0x32dc6478214996f)))))))) (q (q (q (q (q (q (q (w 0x16141428c9f124a 0x230a10ac6471156 0x85c46c81c90622 0x194c3df86fb1962) (w 0x22ac2c28285196a 0x109c2158c9d0c8e 0x85640e82150842 0x26c412c83430e09)) (q (w 0x27841708559017a 0x1bcc37889cb0efe 0x250432781c90422 0x325c46181e3058a) (w 0xc641d2831f11b2 0x153c2d582850762 0x276205ec8ab0b0a 0xb14170839104b2))) (q (q (w 0x156437889e11396 0x153c0e486f30efe 0x1a5464b49b18b0a 0x16fc5d08938991f) (w 0x323e19d8c8f1282 0x301e1838c070611 0x236464782e10586 0x272c3bf85591362)) (q (w 0x153c2b182470de6 0x85449e80bd0b0a 0x290a647c8ab0392 0x25045c585bf0a06) (w 0x196c49c86950d42 0x217403687f9056e 0x2364186810f1896 0x85c10881dd03c6)))) (q (q (q (w 0x161414281c9191e 0x109c2158b651156 0x85449e80bd0842 0x78c65188d8856f) (w 0x24e453d8940991f 0x323c32d869f0d2a 0x230c32782b6991f 0x2f44558285191e)) (q (w 0x24f215bc215127a 0x13fc5214c8f842a 0x1a8449c8b8b0b7e 0x10ac21384210d3e) (w 0x2f6c32d8941193b 0x16141428215127a 0x84210ac8ab056e 0x2f464742b79362))) (q (q (w 0x16fc64d40bd842a 0x194c3dd879f155a 0x230c49e8c950c92 0xec418e83a50646) (w 0x2f415a8939050a 0xe966568940842b 0x26043ce89db1955 0xe9434d8b8b08e2)) (q (w 0xacc54c8285192a 0x1774210842b084e 0x250405e82b51272 0x1a5410a8984874b) (w 0x2f44a083a5127a 0x1e7c2df8aac874b 0x1274321479d8f76 0x2a6616585b90b76))))) (q (q (q (q (w 0xa14322879d0ca5 0x26ac49e479d9272 0x8541d285810f3a 0x2f605e82b51272) (w 0x1a845c5859b1809 0x10ac21384210b6e 0x4243b142158b72 0x167c02d8c93040a)) (q (w 0x2e0c5a7857d0a72 0x2d94492833507da 0x85449e84d309aa 0x109c21082470b6e) (w 0x1d8a10ac5b90856 0x814246810915d6 0x167c2cb805b057a 0xcd41f68b4f0afa))) (q (q (w 0x134c26a8b65124a 0x108412385b70482 0xaf62dc842b084e 0x24f405e8c61125d) (w 0x2f44978215057a 0xe960d5854a817b 0x1e7628c839710b9 0x312a575c6891281)) (q (w 0x10ac2138421017a 0x108624b874e817b 0xaf649e82bd1039 0x15dc10cc2190cb9) (w 0xaf42dc85b70b3a 0x1a742488616884f 0xaec2ca8c05124a 0x90415e84270572)))) (q (q (q (w 0x16e42da82470b6e 0x3141e542bd817a 0xe3c42e4427807a 0x10ae05e88ed0a32) (w 0x125e2dc85b7137d 0x16d42dd834b15d5 0x9642ac49bf8676 0xe2c4764aeb84aa)) (q (w 0x1ec3fc4b4f817a 0xbca647c81d0322 0x1e419d8763059e 0x88c64787c100e6) (w 0x2f44768285044e 0x12bc1f789b48447 0x2362113c49d081a 0xcec64582cf8716))) (q (q (w 0x2f447682850f82 0x322e390883c936b 0x15740e089b50312 0x1ed43bf822707a2) (w 0x222c26989190ca6 0x88c2a780bd11da 0x191c15e892f0b06 0x2d2c3b14223903a)) (q (w 0x21742158b04844f 0x236426a817d124a 0x160c3e08b4f103a 0x24bc142849d137e) (w 0x88c4618649057a 0x88e65480bd11da 0xc32215c7e511b1 0xe2c21549b5821e)))))) (q (q (q (q (q (w 0x2f44768223127a 0x72432782b68447 0x207215bc58503c6 0xb24571442b89a2) (w 0x72c1088b05858e 0x172c4e5853305c2 0xe8c500872b0e5a 0xd2c32685850392)) (q (w 0x24944a081950cc6 0x24042d5869d0d22 0xaf449788ed050a 0x2f412082bb1156) (w 0x195c299c8c3048e 0x2d3c46c8315103a 0xf222d5c2230cba 0x10245e18a6b178e))) (q (q (w 0x424169830e8e5b 0xfbc1ec87629787 0xfbc5e187630d7e 0xe2c46c888b0e5a) (w 0x90415d82b90922 0x23b41118925048e 0x16ac49e8ca9017a 0x24f426789188573)) (q (w 0xcaa15cc2b90b56 0xc3c186872d8596 0x21741c588d9021e 0x16ac11182b9071e) (w 0x194a111c0bd11da 0x135449e42b98c8e 0xaec2fc8a848b57 0x88c05e82470482)))) (q (q (q (w 0x2362445c2230b4e 0xe3c1c5885d136a 0x43c396830e936b 0x1cb61c789b510ba) (w 0x236405e88ed1116 0x8a44da4b4f969e 0x2f44768223169e 0x8a6653893c8447)) (q (w 0x88e11189191116 0x822445cae30421 0x305210dc0530436 0x2d3e104820700be) (w 0x89a370c05f0dc1 0x504004422794d6 0x1b84105822707b6 0x2d3c10e86470b06))) (q (q (w 0x86c0ee892f093a 0x32a412382bd0446 0x86e2f089ae8283 0x24f4111821d0431) (w 0x185432e42198282 0x24f412382410576 0x87605e82190282 0x207410e83150a65)) (q (w 0x8641038141127a 0x87615e8223048e 0x8740a086571279 0x90415d85f9150a) (w 0x24f41238219017a 0x1e1c55340bd8282 0x326410241418d82 0x278c4ec42058aee))))) (q (q (q (q (w 0x81210cc1c9182e 0x8162dc82470b6e 0x20d41a983430431 0x24bc10cc64d0b7e) (w 0xc8c46188ab040a 0x19ea102c8d9063e 0x10ac492421d8cc6 0x24e418c82048447)) (q (w 0x195c34a89410d3e 0x1a4c11142058cba 0x3e445542238cae 0x207434989250642) (w 0x89e32b865d0446 0x90612582eb0959 0x1d8c4c583d912cd 0x90418d8a131156))) (q (q (w 0x65434889391652 0x246424e8643103a 0x19742dc85bb0446 0x23b44df838f10ba) (w 0x249411388c3040a 0x22aa111c6570d26 0x197440e832106f6 0x92e27685e8844f)) (q (w 0x14dc1d187390b92 0x1cac3e885650ab2 0xe144f087830eee 0x1c4c38a89cb0d86) (w 0x13ec1ed82e10e1a 0x281426485850392 0x90418d810f1156 0x246424e86430586)))) (q (q (q (w 0xd2c1c7885d0856 0x192c2a782271186 0x198c32e89010b76 0x207447681951282) (w 0x119c2dc8c05125e 0x88c29586a70c32 0x16dc05e82050cae 0xc5416742278b6a)) (q (w 0x90632e820511da 0x22ac15ec31b059d 0x904461834b106a 0x250432e820511da) (w 0x249434e89390446 0x166c102c657044e 0x305c10785668447 0x1f64455877f0f16))) (q (q (w 0x327464885a70fae 0x153c32582050afe 0x1a7c49c85dd0b7e 0x27843c08bdc844f) (w 0x153c3e287cb0f9a 0x6960d283b48483 0xcec4e1883d0ff2 0x230c43a81c90eca)) (q (w 0x169c45580f90482 0x16fc2ee881d044e 0x196c34f89390cc6 0x15fc05e8223125e) (w 0x2f6c4a0864b040a 0xbae2d388aa844f 0x89e1138a631249 0xc02299ca850409))))))) (q (q (q (q (q (q (w 0x18560f1856b159e 0x18123c3c33b0769 0x25443cc8875073e 0x17742df878913c2) (w 0x7744da49018cc6 0xbae175820492cf 0x3e446189670281 0xa5c2bf85dd096a)) (q (w 0x14cc11388ed05d6 0x2464102859b125e 0x26ba215c81d0856 0x24ba4dac5c30b82) (w 0x15fc52189bf8b36 0x89c4768297040a 0x250429985bf05d6 0x2766215892517de))) (q (q (w 0x166c49789010365 0x23b4102857f0976 0x29ea542c533044e 0x2464111892f12ce) (w 0x2fbc4a089d9150a 0x89c4768533052e 0x89e215892505d6 0xb94175cc7f0369)) (q (w 0x272c32681c90b7e 0x1954656442b8efe 0x23624b3c205044e 0x193c17049d9862a) (w 0x26fc1024a858392 0x1e440db8c96937f 0x195410c81b11282 0xc6446c82c5040a)))) (q (q (q (w 0x193c19188ab0392 0x26fc113831f1186 0xaf411341b78a66 0x230a15ec1b711da) (w 0x240460d81b113b2 0x14cc11382050afe 0x259c4a081b711da 0x88c49782bd1156)) (q (w 0x153c0e48c74836f 0x6dc2d542058c9a 0x88c24589248447 0x34c59e42278c36) (w 0x14ce26a8924857b 0x89a2d5c0f10e01 0x24e405e85b50b6e 0xb1c1704227903a))) (q (q (w 0x14042f3868e92cf 0x276606c83d2937f 0x23b411386a30a65 0x24e440e81b7127a) (w 0x18642458532844f 0x2f42da85b70b4a 0x1cb2299c1b7127a 0x6dc1ce8247169e)) (q (w 0xb4c0828a3a848f 0x91c167472d8942 0x18642cb84d31232 0x14cc11189250916) (w 0x24e405e85b50b6e 0x6dc49e8227103a 0x16ec1bc86888447 0xb6c21542278b6a))))) (q (q (q (q (w 0x230a123c77f0f72 0x6243e4883d044e 0xa5c32987c10f6a 0x1a6c19d88ed0c8e) (w 0x303c656868907a2 0x20742c985b50b76 0x89e0db893d0446 0x21d4461834f1915)) (q (w 0x1ed44a886631836 0x24f445586450bf6 0x1e7446c42db836e 0x24bc4618b831532) (w 0x16fc43a8aad048e 0x1efc36186630b26 0x1eec3cf87b512a2 0x89c4a086450bf6))) (q (q (w 0x88c49284d31232 0x6dc49e881d1156 0x85452f892e848f 0x12342a1854b09f6) (w 0x91c14c87f90356 0x1ecc4ae82db11da 0x250432285fb0cc6 0x24942698919044e)) (q (w 0x24f4111881d1156 0x24f440e84d5036e 0x136c33c4215836e 0xd0c33d42278cca) (w 0x167c24b42478cce 0x6dc11442db925e 0x161c24b892e8453 0x1a6c656442b8afe)))) (q (q (q (w 0x10ac49e449791da 0x10ae10a8223036e 0x2174299c10f1491 0x125c1c588d9071e) (w 0x249411489191282 0x16de12889ae892f 0xb6a3cec66314bd 0x194c3d9895d14be)) (q (w 0x125c32282150cc6 0x10ac0db893d0446 0x161c4ba879c85b7 0x217428c8b83125e) (w 0x125c3228925072e 0x236411489190446 0x13540db893d05b6 0xb6e40e81b7127a))) (q (q (w 0x1d8a215c3170779 0x190a24bcbe316d2 0x236429388c305da 0x12b419d80d1092e) (w 0x246424e8689188e 0x16e42da85bb0452 0xb6c27d81b7127a 0x6dc49e858d1282)) (q (w 0x1bf437642298446 0x19e4219860285db 0x1e7c3da89510b8a 0x32a449e44978f76) (w 0x2a6416745b5836e 0xed419d8874859f 0x2f41cb885d0346 0x254411486630446)))))) (q (q (q (q (q (w 0x236410a831d0f6a 0x194c16788ed1532 0x6dc49e82290c8a 0x180a05ec5b5124a) (w 0xbb40f642158b7e 0x88c43a8228859f 0xb6c34682148b6b 0x150c23382230452)) (q (w 0xd54476883d0352 0x25443cf85b50696 0x198c32987b50f76 0x8a432282db09f6) (w 0x230c49281b7127a 0xe1438240bd817a 0x135405e4229871a 0x16340db893d103a))) (q (q (w 0x2f60db893d0446 0x159a0dbc69b1875 0x88e2ee8a5f0c52 0x37216dc1010d61) (w 0x159a06ec6ab0d9e 0x2d722dac27304ee 0x76c11745b98586 0x1a360d0854a8b77)) (q (w 0x7ba355c5cb0cf5 0x1b3e109821704de 0x84a3b1c06d042d 0x1a6c57247f9809a) (w 0x1984347481d86da 0x199c33d483d8d12 0x7241a482de8ccf 0xd6c11c872290bb)))) (q (q (q (w 0xd1c0e682de86b7 0x1aae1a686aa8e47 0x2a9a455c6971349 0x122c20448c3841e) (w 0x12045d548d98b2e 0x246610187ac91db 0x2bda333c33f0ccd 0x77c4d74925852e)) (q (w 0x80c2bc492f87ba 0x24f60118b569273 0x25060118029042d 0x115622684550c05) (w 0x25d60e1834705bd 0x18251dc253042d 0xa243804a498132 0xcf44454a998522))) (q (q (w 0xd0c4b3488b868e 0x1a5c34c88e692cf 0x2b965718566959f 0xb7a5a7c1bd16dd) (w 0x15aa5abc1c306a2 0x95c10b456b83c6 0x93605e824c96df 0xd9a371c0bd0dc5)) (q (w 0x2f41b14367817a 0x286e05e8a1a86c7 0x27e21afc0bd06bd 0x2f43e149f9817a) (w 0x2afe05e8abe8f87 0x4a1b2c0bd06c9 0x2f44e34013817a 0x6605e8018938f))))) (q (q (q (q (w 0x2e9200ec0bd0039 0x2f40cf4ba5817a 0x296e05e8a5a833f 0x29fa5e1c0bd17ed) (w 0x2f45af4a7f817a 0x209e05e882696bf 0x26825e3c0bd17e1 0x2f462749a1817a)) (q (w 0x2f605e8b7297bb 0x200a5b9c3111019 0x1f0a5f8c8170346 0x4c3d74bf78d46) (w 0x31d6085830c989f 0x1c12645c2970c15 0x1abc1ac4c8f870e 0x4c00e87a686b3))) (q (q (w 0x325e00e8778992b 0x120423b8bdd0026 0x7400c87a89933 0x646274c9b8026) (w 0xd844d04c4f803a 0x4c00e876c993b 0xd844d083bc993f 0x153c2ac4ca38772)) (q (w 0x32a61a58680994f 0x325a655c62d05c1 0x1c1264bc0130032 0x20aa656c33d068e) (w 0x153c2ae4cb1869e 0x32de2d28c12996b 0xc2a65cc5bf0ac1 0x213a52cc1bb14b2)))) (q (q (q (w 0x213265dc19d0352 0x153c6204cbd8346 0x10ae64e842a997f 0x32760f9809f00c1) (w 0x200406f80e50f55 0x138633284e09983 0x330e24585a50c39 0x325264fc019193d)) (q (w 0x9cc0f64c958032 0x33162de855883db 0x234a663c05702d9 0x7dc63a4cbd997a) (w 0x68c21583b89993 0x42c3d6442b8d36 0x146c6274ccb820a 0x183c1174ccd8a2a))) (q (q (w 0x29fe3518a7e8c1f 0x1812506ca0d0499 0xe8416f4ccf8bca 0x30440ed822c99a3) (w 0x335628a8c4a99a7 0xeea66bc3910e01 0xa841af4cd994b6 0x24321dec3b9077a)) (q (w 0x7a66dc10b020a 0xf5c2054cdd820a 0x1a4c3434cdf8902 0x19662ce865899c3) (w 0x204a4b4c96910e9 0x17c430d4ce38a36 0x2a062ee8a808c37 0x130a672c41f0a51)))))))))) (q (q (q (w 0x17c1054ce787b6 0x33a639987a28417 0x159a675c271199d 0x32ba0f3c5e103ce) (w 0x6a41de4caf8b8a 0x33b61458cce877b 0x204a677c1371219 0x7aa678c4770902)) (q (w 0x70460b4cf3871a 0x29ce53983ca99eb 0x33de082810b0ef1 0x152a67cc2d31219) (w 0xc5c1de4487890e 0x55e09d8156877b 0x2da67dc4710c11 0xe0c6474cfd813a))) (q (q (w 0x95612a835a991f 0xe141c6829303d5 0x33fe1b3868686b7 0xcb25c2cb851809) (w 0x18c42b24d0193c2 0x1df437d8d009a07 0x153c0e485590f0a 0x2a0c2eb4d01858a)) (w 0x85c3778a989a0b 0x333460e4d078d9e 0x30760d186951506 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,419247152002633912475140212974032112369668),(4,1612355193964904486),(5,1769950938648330244),(7,117658348609669),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,7674638256168252850309),(27,11275640973),(36,13208337187768711176199),(37,178126320082948),(65,1121523314164293729),(75,370272078236985594391291418254612587675654),(84,1612355194434936870),(87,52896666541324006669254792),(90,828762948696924329),(94,9335115446478148223133),(102,1491011),(110,19948309149407446254534660),(120,14647012062339038109700),(124,815204864639705113),(139,117659959279767),(140,9445746381770670342303),(150,3166850113202627131669033295454382120826470417),(158,8080475631340185878675),(160,33249297426069535790014502),(161,136905372737705),(163,36574286183420773679251526),(167,14093426709),(171,8080394567646874599564),(179,1212563),(194,86867928686625),(207,77378373727310567179542673),(210,7121289990348714778769),(215,1616859344019447902),(216,1612350795918270505),(217,196820165517382),(218,13134568226420125245481),(219,1139540463197888669),(229,10920940892388331823109),(232,10773132750418941878276),(235,94569275629700),(236,136904701288617),(237,98967590576260),(240,11437229051169969717255),(243,108203030288100962167349295),(244,11437445226701466550279),(245,262460819745340580137078677510),(246,1324114368224616454),(247,10847144912193109417990),(258,107599010140684363346911273),(259,1035927981531660455),(260,1035923583082487942),(261,1035937327917416615),(266,13577366650333441097808),(268,4612194981813821022249),(269,18777597050402363529304283675741339692),(270,1711436585663037500),(273,115465624150917801633890342),(275,14020088509751603486811),(276,222108462882860),(280,1044936279962443912),(284,1806001728584532012),(288,943345372953688209717176623145),(291,14020088509751603191861),(293,2535576054278599099717986134999084),(294,102266259734690),(298,307041168638452088749129244700),(301,126034501461787381667758092),(304,3121509),(317,131957436063921),(323,14905446628855839596585),(337,62870599741582824055120008),(347,463901001746087977),(348,25233924200),(350,28317776302989068642130713966038496449290116964356),(351,1080969475564830864),(352,123160269340830),(359,262474118076930293647676858374),(362,837769598330101906),(365,119989097627488584571437060),(367,1387141674136010772),(372,3137905),(373,13134568226419118514197),(374,1328620168083259436),(385,75566202600093828680941730),(406,7261835529742424192538936334385156),(408,1004416529646256264),(410,15503909014),(411,114852565098911132782338093),(412,9224218816401005338781),(428,262462633392378466706752110620),(429,279806487811035680703171059718),(431,869298643609600157),(433,851279847053607069),(434,1139514621721690274),(435,1139514621251829917),(443,1153060609002479789),(445,99512312209433),(446,864795044384989340),(448,11363716799950899028004),(466,1153045213625196689),(478,77379554359464781218594973),(479,80273342496835),(482,122060489285782),(483,1612350795985772611),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(489,178125984538628),(497,1468220762757849094),(498,1468229558850871302),(506,999917328669073543),(509,1035945575865442438),(524,15053020595190753755202),(526,923326993851793540),(528,126035018222850515277332499),(529,932334193106534532),(531,7342691439533838475398),(532,986377388634980484),(533,626465669077027717390013841567),(534,119860593524899),(542,129661279064764051601522700),(546,108313439240333),(554,13577312604388730724423),(570,277330608654923736974124138512),(579,1153054010859167904),(587,933444573054567718107344601165),(589,1801492083522560018),(596,1139548159779283125),(614,136904701313193),(623,846777347407683732),(624,126035128804232467466305562),(627,1121523315238346888),(628,138003609215111),(656,67707742001187078920126606),(657,11363716796102272516101),(659,4464580473187998277652),(665,123709488029855),(675,123709487833223),(676,9445746397715132317841),(680,131957301747884),(683,287236245327382479207821606980),(685,123709488251087),(687,140752589545632),(693,108202919607636518030991401),(695,10957874945921974403120),(696,1121496924677243028),(697,9224371956382669463709),(725,2150098843603716468584700197396484),(730,1612345848116297775),(731,2150158270771006118243477641109550),(732,100615380688935),(733,574458586384327731867599044740),(742,307042983687456031321362907180),(746,138554573168812),(747,131957301805228),(748,138554371571884),(756,33551491928950896100589612),(757,13503521126143398363182),(762,131957436039342),(763,131407076245678),(765,1693419988130340905),(766,101167217836179),(767,122060220391559),(775,636374026791905837972515487880),(778,59489240890729806887272203039627690025),(781,77380144848943670346776751),(786,102816686727334),(794,15643388477438490722354),(812,1153058409308160169),(819,14020088509751603241019),(821,89464348038143194538647559),(824,1842008532686258180),(825,138555311210682),(838,1153045213624918161),(853,14020088513050674995245),(854,1873533183140954144),(855,1751958533056086060),(856,1787965337157812228),(857,9445602263833815408807),(858,1823994134176776196),(859,3318039),(860,99516138307731),(861,3514711),(862,126035128903311657187844116),(863,1044949475913769093),(864,10920940895137580785702),(865,3547445),(866,15237560107816880586802),(867,10920981427534227120166),(868,3318031),(869,3481873),(870,3547409),(871,6004321182859828938078344638955526),(872,3514653),(876,3514649),(877,3547417),(879,3318043),(880,118211594215559),(881,1040432681274671254),(882,3547421),(884,3547423),(887,3252519),(890,9334881264245931221125),(891,3481897),(893,3547433),(894,1769972931565568044),(895,14352044320389790793794),(896,1783483730447679532),(897,14499618272979467206722),(898,1819512527466643500),(899,1842030525603495980),(900,12876304794493026664514),(903,8892402627796626415665),(904,1139534965237235890),(907,14056905430104596054036),(908,3383607),(911,3547447),(912,14429888669),(913,1387144422915153940),(918,100615985537171),(921,3547457),(922,3252549),(924,1711436586065207341),(925,3252551),(926,3318085),(929,3252569),(930,3318087),(931,14942340130748496445506),(932,1787978535861379090),(933,14610298737421724516418),(934,124826092304153396034289690),(935,15385134060406556999730),(936,15532708012996233412658),(937,15938536382617843548210),(938,127008492937426),(940,1085495068646211720),(941,3318109),(942,2810177),(944,1711436585662906428),(945,89464347790445215033270289),(946,1711436584387518493),(947,80273342496875),(949,136349374750745),(950,756685010740740136),(952,12950091770787864870978),(953,864771401797632064),(955,3514721),(956,1134987379439861884),(959,3416421),(960,3449189),(961,3481957),(963,869295894964731965),(965,3449191),(966,3481959),(969,25636462686),(970,1080944183911415920),(974,1720443784716410974),(975,3481969),(976,963850593599782998),(978,16711999672),(979,819735405523927094),(980,1035908187637710950),(981,80273342496792),(982,1008886589873487968),(983,810728206269186100),(984,657604719426961424),(987,3121529),(988,107605761626497339550408724),(992,36574286156377732552196128),(993,77380144655275140729553056),(995,14056927951404959334448),(996,15385052969222434889769),(999,15790975927630359339028),(1001,3137893),(1002,10872848518),(1010,136904768413865),(1011,1134992872366907445),(1016,963862685743906841),(1020,89464347894028006462652423),(1026,4612235514763109081165),(1033,1117012568181407864),(1038,9335065917328413073576),(1043,9335065917328412917905),(1049,114852565098911132782436397),(1050,563012079855247401),(1054,14094452012774811615326),(1058,140754467790909),(1065,711649014467035166),(1070,11363487112520672714772),(1074,36573843258872980180303901),(1076,114861087508179586826928188),(1078,35062649104378444216827912),(1080,14021128846213059846221),(1082,1711436586065731644),(1083,1013431975908991133),(1084,1153060609606942924),(1085,37783212016539602115731488),(1087,828761849185239188),(1089,1116968032187777040),(1091,9150242661430939549736),(1093,27038962371691805898150786875138827040799370395652),(1094,118210788761747),(1096,532374065510010513126495125558),(1098,9334921796642577686697),(1104,140754468864148),(1109,139104395993248),(1116,13134550211471859949609),(1121,108202919607636516621590565),(1126,13208620915095327490118),(1127,14429618309),(1132,1085494518890414276),(1136,16108069005),(1137,140754468380829),(1142,8855450585157538005104),(1147,1445724208050872380),(1149,1080990366486618164),(1151,6789217068525546537093),(1152,13245325257006266507329),(1153,1080963974248079414),(1154,131956831363177),(1156,810733703222796349),(1158,1116972980930379896),(1160,8855504611857103298708),(1164,69823731048340407547101280),(1170,13577312603838974795817),(1175,144296839210555928168030771995941166981159),(1180,8560329705973257527431),(1182,10920940888539839766533),(1184,10920940892388331790341),(1188,139105000063037),(1189,101167352160406),(1190,3023205),(1191,3383639),(1192,3416445),(1193,14056855885013754445856),(1194,8781695141205239062694),(1195,1080963974516547638),(1196,2056340),(1197,9445872513900076703954),(1198,3383679),(1199,3137917),(1200,123709488226454),(1201,14094073989),(1202,14094344325),(1203,11363757363134139375652),(1204,1661896990164656188),(1205,2535603292889062664220725840937040),(1206,93091568025196665124397081),(1207,11363568183911840456729),(1208,1157562001754161216),(1209,1612349146718330950),(1210,11363487112520941248532),(1211,9150310206077084893214),(1212,3121473),(1213,11806208974137992675345),(1214,140753663434974),(1215,3121461),(1216,111225640025578959729721392),(1217,7932847631706153353351),(1218,140754199969961),(1219,833201119059836952),(1220,8560329705973257527465),(1221,34154552751087973879250964),(1222,16712081601),(1223,127008023134358),(1224,833231906056503320),(1225,833265441161150488),(1226,1720525),(1227,139104932921569),(1228,77380587588804839614947476),(1229,1396146124611698710),(1230,116010826260630),(1231,136905372737720),(1232,869296994543542434),(1233,1679508),(1234,140753663434912),(1235,11363739315200122454036),(1236,3023207),(1237,16711614633),(1238,1080943079768596521),(1239,262470492037476332793191841836),(1240,10957888453968788889641),(1241,103366442524819),(1242,279807396018195551250484248622),(1243,9445818439364976771241),(1244,968383332164452484),(1245,1153060609606557877),(1246,140754468945981),(1247,1720442134777831503),(1248,1761428),(1249,279807093712985176152765308945),(1250,178128199131140),(1251,9445872479810987868322),(1252,127557107761288),(1253,3416373),(1254,10367592619970448998420),(1255,118211594076295),(1256,13758603411),(1257,131949516365848),(1258,9334881264245931221140),(1259,828762948495548566),(1260,11953832471272177737749),(1261,3449209),(1262,136351656640577),(1263,1013424279260496031),(1264,3383655),(1265,2941285),(1266,140754468831293),(1267,111225344864159681416273961),(1268,828762947891413043),(1269,1040432680804884615),(1270,101166009729078),(1271,37783433305389451108917273),(1272,4612231017760954220604),(1273,11400650854583918886972),(1274,309521886338902304169849552916),(1275,117660629778487),(1276,77380550699847784446165196),(1277,32039854985043497856811012),(1278,833265998501306502),(1279,13154689157),(1280,37783433354935644281241632),(1281,17181909233),(1282,14899929238),(1283,138555311251631),(1284,1121498015665127448),(1285,2531625),(1286,549697972062271710891632468118),(1287,7748182559818357853107012967604268),(1288,12214345752),(1289,137454121574547),(1290,114852565098911131373248581),(1291,846777897297813668),(1292,1153058409375260841),(1293,869298644079460514),(1294,1153060606586691772),(1295,10920981434131632431142),(1296,963875879883636761),(1297,1121499673590669445),(1298,828761849185280148),(1299,123709756727494),(1300,136901480063126),(1301,1126003273486491802),(1302,9187442420738211446838),(1303,6715326459403781218327),(1304,8744621485983115149468),(1305,1720341),(1306,136904768397481),(1307,6936696435076882399379),(1308,16980582641),(1309,89464532510089730620424200),(1310,824246153520529555),(1311,8080520668986331078804),(1312,14020088513050675388508),(1313,37783101313563761341874224),(1314,36876406948852788856479785),(1315,1013428127618302111),(1316,59847953106111429574983815),(1317,1212485),(1318,9187523489386238214312),(1319,14430011540),(1320,11806479192864883712025),(1321,74961887331799696189751432),(1322,136352327729207),(1323,14429618245),(1324,7896035226496384917662),(1325,1085473625552068770),(1326,140752589160593),(1327,1720442135448969310),(1328,31435687178092720689545236),(1329,136904298733752),(1330,13171538285660035973180),(1331,1013428127752904902),(1332,132506252222621),(1333,118210789040275),(1334,14430027926),(1335,9150553435095270719608),(1336,563012082740985894),(1337,60150848751903525773131908),(1338,131957435981998),(1339,279807698323500495343442247728),(1340,279807698323500495343442067494),(1341,563012082740887590),(1342,13171484235866900856880),(1343,72846082535910471099482269),(1344,13208422761659592663110),(1345,140752589529248),(1346,1387141674136125481),(1347,9445746393866908729503),(1348,945865335302799494),(1349,1153058409979633848),(1350,101167352135703),(1351,1040432681274720431),(1352,37783212016546201736020048),(1353,1044962122310688903),(1354,309520072839564499569741529136),(1355,1153027619828269117),(1356,14610330271413866733609),(1357,8523224525002509566087),(1358,8191142586633432514705),(1359,7674638256169192398983),(1360,9298023808193663434908),(1361,1153045214563803169),(1362,1076461478293684399),(1363,1612349146718330918),(1364,1044962121102721159),(1365,101167351906343),(1366,13577312604388730921008),(1367,6936718953624775065733),(1368,126041880375620434464677908),(1369,9150233644881339097129),(1370,1080943078694789144),(1371,136905372795073),(1372,11474370266987869519910),(1373,3969690555134197868041478814885375743839551524),(1374,136901480063111),(1375,1139516821281816738),(1376,1085494518889906311),(1377,9297978754048064987190),(1378,136904298733749),(1379,16711606441),(1380,4360997870668457294045844934565920),(1381,101167352160422),(1382,127008694296791),(1383,1157564208629153856),(1384,140754468946029),(1385,846777897163571333),(1386,262470492037476334442996113445),(1387,2535581006945450484346819956776992),(1388,15385147566807795335204),(1389,1153027619828269105),(1390,136351656951928),(1391,1711436585663037532),(1392,131957301805221),(1393,2150190453584585897409895756611588),(1394,3991983132392807325053001755931206494487461892),(1395,10921224649951651635236),(1396,9150454357554480742416),(1397,13134604255219157540909),(1398,123314603042287727034376258),(1399,210014103625815),(1400,13577312605488242360397),(1401,138003139313814),(1402,11806425149670160670752),(1403,1657386792460812336),(1404,262472003526792244406432153644),(1405,1139531116677685405),(1406,968375087236792479),(1407,72845455265533977341075596),(1408,869298094457921700),(1409,140754468438203),(1410,2150190453584401461496005454520324),(1411,16845930644),(1412,140754468610253),(1413,14094344349),(1414,9150589481488032718968),(1415,1117010917370093688),(1416,118211594543263),(1417,136350046027831),(1418,13134644792564009197636),(1419,15235317908),(1420,262470492037476332793661603884),(1421,981897982156210240),(1422,7674638256169058181253),(1423,7121289989799294664864),(1424,106115154485398),(1425,136904768495785),(1426,16711590057),(1427,208915598811196),(1428,118211594150023),(1429,14020088509750529450013),(1430,614081130122138649675026276472),(1431,1720389),(1432,136904701305001),(1433,208915598811228),(1434,9150553421901131186296),(1435,1008928925903593630),(1436,277330607695589446404865884176),(1437,342311506240749574),(1438,3456759802610970293228846808983953707041439748),(1439,106115154485405),(1440,1603345246199808036),(1441,1044962122310951047),(1442,32039854985043497655394348),(1443,3088741),(1444,13134604257418583793732),(1445,127556637491333),(1446,13134604255218822127652),(1447,12349530275),(1448,1612345848115683335),(1449,9932816408),(1450,108312969494662),(1451,11363433064927097757716),(1452,968374537145335967),(1453,11363716799950899027988),(1454,100617260548135),(1455,8043748802220791185540),(1456,15053047628335000698926),(1457,8892375605650314944687),(1458,981902380337037398),(1459,74961592138865116760277112),(1460,122060220809351),(1461,118211594346631),(1462,14094344339),(1463,89464532510091380156342280),(1464,1121527164602867895),(1465,869296445055221784),(1466,74961333834901890245099640),(1467,2056388),(1468,963862685005815845),(1469,309519165813113352676134363189),(1470,92917926658064),(1471,596758434119235748101247860910),(1472,14094540948),(1473,15503966423),(1474,945861454206631246657212915806),(1475,1085494518219407496),(1476,1117025213370474616),(1477,1008926177124515936),(1478,9150553417501809508407),(1479,136905372786872),(1480,14942340134597927993410),(1481,14610298741271156064322),(1482,1085495069048955046),(1483,1761301),(1484,8228216242957416915008),(1485,15827450544176243048456),(1486,950360688592978068),(1487,103366442524835),(1488,136905372475576),(1489,99515802632220),(1490,6789217068525882196125),(1491,12886196279),(1492,72845455265533976401526924),(1493,1080983771162443888),(1494,115461875736723),(1495,107598678076773038102814797),(1496,14429888645),(1497,14020088509751603462235),(1498,1715907196182986784),(1499,122060220588167),(1500,1044949476047986823),(1501,1884387),(1502,139104932995304),(1503,1153060609606942930),(1504,626461136084909589234153734276),(1505,9335137974922450845856),(1506,70126220951332925597876358),(1507,9187519004480523124904),(1508,127557309087877),(1509,105563719991351),(1510,100066161860662),(1511,1072180899670766655730818007062),(1512,131957436063918),(1513,7895918079571503816727),(1514,126454441230391),(1515,210015110414430),(1516,1049460773397897378),(1517,139104932602040),(1518,123709689569415),(1519,1468220762757849127),(1520,1116998267214233625),(1521,122060220588179),(1522,13208337187768711651407),(1523,114852565098911132446892085),(1524,1153045214564835488),(1525,1153045213557817503),(1526,11363716796102272688148),(1527,139104932864184),(1528,869283245211238424),(1529,1035950524204638342),(1530,1139548160853377249),(1531,72846082535909922618753184),(1532,14429905031),(1533,13135149197371542093892),(1534,1080956277666684968),(1535,139104932995256),(1536,94569275629716),(1537,6789217068525479428228),(1538,9187550532977523703905),(1539,8486331036855090659496),(1540,55617340012337022381359144),(1541,1044962121573073092),(1542,36876406948852789460844624),(1543,1761476),(1544,8560118009301034123397),(1545,9445818463007429894320),(1546,118210789040263),(1547,13134604260167631298596),(1548,1720453),(1549,563012080190791721),(1550,76473745582590033768210484),(1551,11363757332347545362452),(1552,1286277),(1553,123709018079327),(1554,140754468831411),(1555,4464634542775094493252),(1556,139104395993310),(1557,66528037666883),(1558,123709957578897),(1559,131957436039345),(1560,1071984270166999247),(1561,123709488226464),(1562,8818588628804915822788),(1563,14020088509750529499165),(1564,228706539700328),(1565,1153060608667033757),(1566,1153060609606557853),(1567,1067448230181314708),(1568,7261830578286269596025549368918022),(1569,1603420013393150019),(1570,1121496924677243037),(1571,1761413),(1572,14899929286),(1573,119860593524760),(1574,16711614569),(1575,981897982156111924),(1576,2924853),(1577,262472305979671133941301526556),(1578,140754200436967),(1579,118211594543254),(1580,1153045214564442269),(1581,302092432050332777926875299860),(1582,1859789),(1583,9187347846801680384148),(1584,17181909223),(1585,111225344864161882050388047),(1586,8560050433308336906277),(1587,136905372795105),(1588,140754200043701),(1589,136904768757953),(1590,136905372475573),(1591,14899929223),(1592,13909394532861196697679),(1593,140754199961781),(1594,828762947891486855),(1595,1605653),(1596,93091568047714663261249556),(1597,1761485),(1598,15503908959),(1599,565269),(1600,1153045214564720799),(1601,123709957972128),(1602,100617462030469),(1603,2941237),(1604,139104932602039),(1605,111225344855152482161532969),(1606,936857587298771077),(1607,1819512527936479276),(1608,1720443784515035223),(1609,13960265861),(1610,981897982156128310),(1611,1135026966690889852),(1612,1135030815786934396),(1613,1035947774888738918),(1614,59848285192545700758487175),(1615,981897982156013608),(1616,36574286156368385428193288),(1617,77380587377133458709299360),(1618,981897982155628631),(1619,13134604257418583793700),(1620,114852565071885135562416181),(1621,11363748355934951743524),(1622,14905446628856040955950),(1623,2535581007852476998544656895000622),(1624,6198808639032118452264),(1625,2804215876716876439558),(1626,13134604255219493142564),(1627,9445818463006959730857),(1628,107599010154200110098579492),(1629,1013398437381013534),(1630,7121262956101197283358),(1631,886453928013460628651850924038),(1632,815233455163146264),(1633,9445818464106471358633),(1634,13135149197371542093860),(1635,8191075032088930541703),(1636,828762948092813447),(1637,8264965591174996852832),(1638,8302039248048468779060),(1639,13577312604388730470447),(1640,11363487112520337203220),(1641,70124486750212318741995686),(1642,8302039249149591019544),(1643,1783483730246352940),(1644,77380144655277889844166816),(1645,9150409306713055330424),(1646,55314223014629288371585052),(1647,1013422629388877957),(1648,1139548161390158012),(1649,74961702855362755492569208),(1650,1004420378473898142),(1651,12618469214426065682454),(1652,3023169),(1653,1657386792527921199),(1654,13577312604388730609711),(1655,74959267587872811111186552),(1656,1117016417277452408),(1657,262462935513134887124829790214),(1658,13134824938198975479911),(1659,9297983259302731743356),(1660,9150409317707030757496),(1661,111225344864159682556985361),(1662,62871780364728738858016904),(1663,9445872513895646904477),(1664,287234733948724487097646653444),(1665,13208364209916567142451),(1666,9445813959957088141472),(1667,402913099930024543022337191212044221743110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ace18386b3180d 0x342618f83191165 0x342e16f88450f71 0x187219cc3390499) (w 0x16c2bc4d0d8bda 0x344615083b69a1f 0x8ca5fec59117f9 0x249a118c2311342)) (q (w 0x164c40f4d138b1a 0x164c4984d159012 0x25741114d17914e 0x2040964d1993c2) (w 0x7fc19c412d82a2 0x2ae41804339861e 0x10aa311c6270c46 0x7c4669442b862e))) (q (q (w 0x11e46864ab9862e 0x17462e8824c99a7 0x18dc3378b630d16 0x17b46184d0d8d0e) (w 0x329e2c28ca69863 0x1a3a68dc66d0d11 0xe142f44d1d92ba 0x2e12690c68f1a3f)) (q (w 0x1812691c6370cc2 0x29f460b4d258f36 0x349e28d854094fb 0x2a0c6664d2988ee) (w 0x110443c4ccd8a8a 0x7fc18744418d06 0x1e4c1748af69a57 0x86e2ef821a95ef)))) (q (q (q (w 0x222a696c1c305c1 0x6244c542dd85ba 0x34be2cb8b949117 0x2b7a45cc5851171) (w 0x164c4924adf8c8a 0x291e0ce8a46924b 0x30c25adc64916b5 0x94c2e64c318b2e)) (q (w 0x17ee32285fa8b9b 0x2ab2291c64f0a45 0x16044804d318b0e 0xcde32683369203) (w 0x2962102c5810409 0x192c65c4a59837a 0x29fe0d48a7e9973 0x32a25f3c64d17cd))) (q (q (w 0x192c5204ca98c9a 0x328e18b8ca29483 0x32ba448c2fd1121 0x16b44da4caf8b5a) (w 0x86e2d7821a936b 0xc220a0c5850281 0x16146804d338c76 0x29f62c08a7c9a03)) (q (w 0x902196c1c90659 0xf0c49742418b12 0x24be3c98a0e8787 0xb72507cb411575) (w 0x190425642dd9282 0x26c632789b09283 0x318255dc64f1a01 0x14542a04d018d26))))) (q (q (q (q (w 0x1a2c33785d09a6b 0xd9e1b385d18d0e 0x34de23c85f10c39 0x335269cc31b1019) (w 0x67462c855f1506 0x278437b832c98b3 0x34ee18c8bee99ab 0x338a69ec63b061d)) (q (w 0x11742fa4ce38a2a 0x18464e840f0af6 0x29f222ec3f103f6 0x2a745064c9d8bba) (w 0x71e0e382e4941b 0x2a760c781951001 0x315269fc54f1265 0x175c05e4d418d22))) (q (q (w 0x16442c188a6817b 0x35162c888089a87 0x351e2c3858b1159 0x277a6a4c5150a89) (w 0xfc41e549df88ee 0x35362c189209a97 0x27526a7c5831031 0x9324eac8011982)) (q (w 0xf3a581c3651606 0x354600c801d0026 0x223a6a9c6370d0d 0x1b43fe4d558b1a) (w 0x356619e85cc9aaf 0x7244e5877f1a15 0x356e1a382289a17 0x1c8c16f81cf0009)))) (q (q (q (w 0x272c5584d5d8c9e 0x23e435a8d5a9563 0x33426afc98b1246 0x334610b86f31396) (w 0x34962c78ab11a49 0x35864a18997124d 0x2a3c59685d30575 0x21c32084a10892)) (q (w 0x210467183d5132a 0x5f40c4854310c2 0xaee246839d02e6 0x85c0f7c04303dd) (w 0x1bb40f745d3943e 0x170c1764b2d8dfa 0x1e7c50f8c8b03de 0x1c4c1c2838d0dee))) (q (q (w 0xd1c1398b2c85db 0x21e2596c98b067a 0x6845594d638cda 0xe3c39588610746) (w 0x343419d82df1396 0x24a434b88930392 0x122c2a588dd02e6 0x165c6a089290d2e)) (q (w 0x1bdc5968a1e9567 0x357c16482e50e26 0x724327806700d6 0x18e45974b2d9246) (w 0x16f431886890aba 0x272c3bf8ab105ca 0xcec59682170de6 0x72432782971316)))))) (q (q (q (q (q (w 0x49c6684b2d8b1e 0x7242c78693165a 0x158c6b08657052e 0x2cb62cd84d11566) (w 0xaee0c882bb0ff9 0x12cc20580e71a95 0x1ad467180bb07aa 0x150c1c78d5b10c2)) (q (w 0x1ac3fe848d034e 0x24ec031806700da 0xd2442088931216 0xb0c5464b2f9316) (w 0x272c36c82e50252 0x2cbc10b86f30df2 0x193c0e482970576 0xcac4a1858f1252))) (q (q (w 0x1344559839d165a 0xaec59688dc8577 0x22bc68088a48577 0x231c68088bc8df3) (w 0xaee26886f90576 0x25742de8d230d11 0x174c37986f11562 0xd1c1c686fd0dda)) (q (w 0x158c4c5833b067a 0x163c14b81c91036 0xe8417682de8ba7 0x163c0e4881b0ac6) (w 0x13fc2e9853519a2 0x163c14b81c90b36 0x205a176cd41103e 0x202c40482ed1a02)))) (q (q (q (w 0x150a15dc2bb1042 0x3840b342ed88fe 0x42c0388a488743 0x196a23fc20307e2) (w 0x34ec45e45358632 0x31822e9c8b3116a 0x19d426886f992e2 0x32244074a8d8576)) (q (w 0xaec546880d1567 0x2cb62f7861c951b 0x2cbe54684d11041 0x343455f83ab1659) (w 0x1a6c24589a50b2e 0x1512691c89319a3 0x25dc4308a8319c6 0x357e47889290d36))) (q (q (w 0x1ff46b0c1ab14b9 0x357c07b812900da 0x23c4494869b115e 0x359e2c78d0a9acb) (w 0xa9e1dd82a7138d 0x250c6b28d670da9 0x1a6c45788c71a46 0x1ff24e3c8f11252)) (q (w 0x357c2a5817b091a 0x5cc47889290d36 0x208446e8b2f138e 0x10b215dc2bb151a) (w 0x165c6868c310b9e 0x1a1c336868b1aa6 0x6f40dd830a938f 0x2cbe26782ba951b))))) (q (q (q (q (w 0x27a2346c48d0d19 0x72450f82e503ba 0x56a4f4c6c30df6 0x5c2686c08501ce) (w 0x12b2691c51b013a 0x284c60c8d6781da 0xaea6b4c66d093e 0x35143294d6b89a6)) (q (w 0x35be0e482de9adb 0x19246b64d718676 0xe3c4014d6d9016 0x16f468a87b89ae7) (w 0x20244e3c68b138e 0x1efc3618d6e9a2b 0x202440582bb1ada 0x27a44054d6f9ad6))) (q (q (w 0x7fc14149e99012 0x312c15f824d0be6 0x594042808b0112 0x5640ad813b0272) (w 0x42c08287ab01ce 0x207c407880713d2 0x1a5c1c78803033a 0xcec1a48d151002)) (q (w 0x1944407832b1ade 0x1b0c4058649101a 0x35b43da877f0f7e 0xaec6b58b2f102e) (w 0x20244e3880a8113 0x2246b888170d36 0x1efc3da86c30efe 0x202c404880d1ada)))) (q (q (q (w 0x22615d8b2f1ad6 0x76a045c59d1431 0x4e61168c1104ca 0x2242688b311251) (w 0x59426888d282cb 0xaee349808a82cb 0x18e433689951025 0x26940b1897c938f)) (q (w 0x28661c7886093d3 0xb4c4c48c191a95 0x16ea597c63f0c82 0x2c1a2ddcc2f0476) (w 0x24440ad86890072 0x33c2488c19d01ce 0x1e460c8411093e 0x12f40944cf187b2))) (q (q (w 0x33c466d830e897b 0x224c0fc859f165e 0xaec4788a190576 0x23742ce89968577) (w 0x59604481650576 0x24a2045c6950115 0x33c604582bb89a2 0x15dc4c48aa514e9)) (q (w 0x7e43438d530c76 0x30440288cf8954b 0xeac11889d7060e 0x33445528361157e) (w 0x1a6c65181f9062e 0x33c42cf808b1126 0xc8c34a86588117 0x59404588dd0cb3))))))) (q (q (q (q (q (q (w 0xa4c114408b8112 0xf3c1e5898882cb 0x19044ad8c24954b 0x5941d1495b8c76) (w 0xd041a8870482cb 0x265431c8bf49823 0x8dc6564c258b9e 0x22a11bc22902ca)) (q (w 0x1cc22e408b89a6 0x28f222ec59f0216 0xd2455288010186 0x18cc24982e31832) (w 0xe845524493900e 0xd244008911147b 0x28f2488c8070676 0x13ec6734a3d81ce))) (q (q (w 0x123403d8543081e 0x28f4400818d0fc2 0x274c32987b3129e 0x201c22e87d50926) (w 0x124e2cf81730c92 0x103c1ec83f10791 0x123403d83a10822 0x6040bc87e11002)) (q (w 0x30e251ec59f100e 0x200c24989cb13a6 0x22ac324880d147a 0x2df4117449382e6) (w 0xb7c142829b0382 0x117448889d30f82 0x167c40f864903f2 0x194c3df86c31ae6)))) (q (q (q (w 0x124c324880d13a6 0x1176044808b1016 0xe3c18789e91005 0x117434b8599165e) (w 0x22c40681f9100e 0x1176045880f0112 0x201c2cf8b2f061d 0x22c044880d03f2)) (q (w 0xb8a22ec45d01de 0x133c40b4493858e 0x1176045845d1157 0x201c2cf8b2f060d) (w 0x203422e831703f2 0x208222ec0890116 0x22c406845d1662 0x3843d740898112))) (q (q (w 0x11760708a368117 0xe8a488c0e11219 0x27a61a382df049e 0x22251bc3d519c5) (w 0x28f626988f10716 0x167432b838b12e1 0x13440448675147a 0x2a961cb8d5e947b)) (q (w 0x134451e839d0cb2 0x22f232cc4d30112 0x2cbe4cb8a3d89a2 0x29525bec64f17d9) (w 0x22417e83250f4a 0x2a9232cc65909a6 0xaec5f6c39d0a56 0x334632c808909a6))))) (q (q (q (q (w 0x3344673c69518c1 0xe2c40746598cb2 0x33c632c808919a3 0x2fac6a48a831895) (w 0x33e6295880317e2 0x352e1cb8d158d36 0x22ac67886590112 0x33c2044c6591042)) (q (w 0x20c2044c08919ce 0x34445046599976 0x339620d8ce499e3 0xd9a6a9c4d31081) (w 0x224c2cb863d16c6 0x354c26984ad11ba 0x22406b80d119e2 0xfc431e898886cf))) (q (q (w 0x224c2cf87d5095a 0x22406884d311ba 0x354e32083069313 0x1f546afc4ad0406) (w 0xcac26988dd1126 0x262604480d11312 0xee24ccc1a91331 0xa9c2224d6b8352)) (q (w 0xa9e1b9815b187e 0x21041b989590d0d 0x134c15d444589a6 0xd9e4c483670d36) (w 0x6dc34382a7160d 0x6de1b9869b0352 0xd9c153c4d3118d 0x262624f857286cf)))) (q (q (q (w 0xd9e1b384d314a9 0xaec1b9869b1331 0xdcc34d8d6a9333 0x134c4cc8840960f) (w 0x22406b836701a2 0x266434c84449333 0xd9c04480d101ae 0x1a4c45042a7854e)) (q (w 0x127c21683ca86cf 0xfc41ec83d50942 0x103c20884ad07d2 0x6ec1e644458b36) (w 0x18f425085791526 0x12b425980350802 0x15e2200c59b088a 0x18f41fe83d91232))) (q (q (w 0x12b432a84010966 0x234c41c8c610742 0x350426883670f4a 0x22406b82a701a2) (w 0x15e40fd87ac888b 0x18f419283d907fa 0x12b434a84b30802 0x20e463086550742)) (q (w 0x350426883670f4a 0x34406b844505fa 0xd9a222c2a70112 0xe1414349199a82) (w 0x246451e49998746 0x22406882a7088a 0x111607e8a2e854f 0x18dc2be82210ae9)))))) (q (q (q (q (q (w 0x37640880dc8443 0x15e42cf832b060d 0x203c50883f10406 0x312c61888a10d36) (w 0x190431e849f07aa 0x205c3ea84ad0966 0x2240688821099e 0x312a48cc2a7100e)) (q (w 0x10fc1fe857508b6 0x1004259863d093e 0x34448c859b095a 0x1fa2044c2a70112) (w 0x28c21fec2970536 0xc3c343868305a2 0x26405849199a7a 0x10fc22d80188163))) (q (q (w 0x40608081e0945f 0x1f220f0c3c90955 0xb7a0a7cd0b029e 0x2d82518c7c918fe) (w 0x36c35a4b618e0e 0x16e43634c3f81aa 0x30fc60845b9950a 0x304624f84ac8d8f)) (q (w 0x148a61fc5bd1575 0xb2459d4c7f81b6 0x127c2554b3b85be 0x35b668586d49ad7) (w 0x35be15a831d076d 0x35c618e81d305e5 0x1bec361893d16f9 0x72455d8ca70f0a)))) (q (q (q (w 0x78c162864f0b0a 0x2aee1e881b4927b 0x35d631c85bd0962 0x18e43188cc517e9) (w 0x7243bf814f150a 0x1a2c6ba8686829f 0x342c068814f0676 0x134c404414f8efe)) (q (w 0x1ed4361814e97eb 0x314416f414f8f7e 0x2afc52d861a998b 0x134c40b436186c2) (w 0x35d6029840e8c37 0x134c40e8d4b16e5 0x12b4320887e9aef 0x174655f85d09af3))) (q (q (w 0xc0e336849f0605 0xc0a6bdc0d716b5 0x330c29485ef1776 0x134c67c815d12fa) (w 0x91415a84b505fa 0x169455c43038ba2 0x20326bec23b056a 0x17446be830309a6)) (q (w 0x35fe26987aa8607 0x17cc10083f70af9 0xfde269881e8403 0x17ce2a081a30a51) (w 0x3b26c0c4770a81 0x175c3454d838186 0x21e431d836d1ae2 0x35c624085408c77))))) (q (q (q (q (w 0x261240ec3111039 0x11f469349858646 0x349e21683cc88fb 0x152c43c840316ed) (w 0x1dfc67a44039506 0x36161bb8b0299eb 0x2a26c3c5bd194d 0x83e3238ca7041e)) (q (w 0x186a669c59719a5 0x62440b4d89899e 0x234c665830e9b17 0x7bc1084d8d8716) (w 0x83a6c8c2171b1f 0x1ed43bf8d310bba 0x1eec3cf87b313c2 0x364e5778746841f))) (q (q (w 0xc1a568c66115a1 0x2ddc3434d958406 0x80610080189b2f 0x21aa6ccc1e31a31) (w 0x362c41c4d9b973e 0x297c5688d309b17 0x1eec3cf87b312ba 0x2a1459d87c895a3)) (q (w 0xf744b94b3b8392 0x249449b45df8bbe 0x1a3c13b85ea9b3b 0x80c2bd45eb8c56) (w 0x36862ee8aee9b3f 0xb6a06ec02901b9 0x11ec67e40ff81fe 0x33f616c8c1685b7)))) (q (q (q (w 0x130631784c10ac9 0x35be1b686991add 0x207a6d1c0891031 0x2cb26d2c8190b0e) (w 0xf32596cd85054a 0x18941184da78026 0x20240a7880a8463 0x134c56786470ca6)) (q (w 0x14a20a7c4cf1b12 0xaa40d1866d1a6e 0x35dc40746259376 0x350c0a78d7789a6) (w 0x34d4625414f9b12 0xe3c401847d1a6b 0x30942698da98d2e 0x53e6c4848b029e))) (q (q (w 0x2b426d5c3850785 0x2ad2568ccf90a1a 0x194c4078ad11ac2 0x2b4640f8d470c8e) (w 0x2b46568869b101d 0x191c67ccd0b1871 0x170c2e08daa9b5b 0x34c40d98aa715de)) (q (w 0x25743cf8d9d0bba 0x194c3d987bb13c2 0xa5c0a78d470c8e 0x2fd4568881f17ea) (w 0x10220a7c14f1b12 0x53a02ac41100aa 0x42c187414f89a6 0x53c269881895a3)))))))) (q (q (q (q (q (q (q (w 0x7ac0e68a0e829f 0x2bbc1c983e104e6 0x17741cb81b3154e 0x1ed43bf854f0c8e) (w 0x36763d9895d13c2 0x2d632080b5157d 0x25f43128d370605 0x174415a85a5134a)) (q (w 0x12d45678807101e 0xc0e455814f099e 0x1ecc6ce89e10bbd 0x306405a8d968c4b) (w 0x189432940b5807a 0x191c40d8811041a 0x365a312cd15103e 0x202c31d836d07aa))) (q (q (w 0x2414407869b0c4a 0x134c0a788ab0606 0x1ad407f81e88607 0x3fe1c18c8f0e02) (w 0x30942458d291a69 0x323e07587aa8c4b 0x189268ac38b0605 0x22ac1818d730d2e)) (q (w 0x26d41498d308c4b 0x2a9c57783e103d6 0x25743cf81b30bbe 0x17743d987bb13c2) (w 0x834329838d070a 0x191c40f881b1022 0xc0c0a78d150c4a 0x36435a414f9a9e)))) (q (q (q (w 0x18961e389068607 0x134c40c84d3029d 0x22ae14c8762829f 0x342a68ac089029d) (w 0x167c5a14cf199e2 0x2b8417c4b438c7a 0x8041b24ae18d12 0x3452100cae10faa)) (q (w 0x36a469acd891aee 0x134c6c48c250916 0x127c1ea82009a6f 0x12cc31c86410c7a) (w 0x80c5684201895a 0xe2c40682cb15a3 0x3ac3d5838f1006 0x134c403820101c6))) (q (q (w 0x34d468a814f1a6e 0x1a5c2458b2c8403 0xc4c5654b2d8b3e 0xf643d54acb83f2) (w 0x12b425984a11686 0x27ac178822e9a6b 0x103c2bd8477185e 0x2cb41f881fb00e6)) (q (w 0x38c07588070f56 0x804269859f1a6a 0x53e6c4814f1a2a 0x806348869911e1) (w 0x27ae14e86af0e15 0x2b82596c38b1135 0x18e432086890886 0x3a41bc8b0b0966))))) (q (q (q (q (w 0x1ab63e486ac86f3 0x15e2570ca1d0bad 0x194a617c3ed0b3e 0x30643b347b78f6e) (w 0x2f8c24e8bb71a2b 0x4c00e87669a6b 0x26742634d378032 0x51e2c58146933b)) (q (w 0x245a6bbc31914c5 0x34da69ac8d71a6a 0x34d428b851318f6 0x4443b34d35922e) (w 0x2bf442d4d378212 0x24ea6c4c7930a06 0x2b1c4544d9d89aa 0x248c40d8d9d01f2))) (q (q (w 0x248c26a881a9b3b 0x190460c4da99a6a 0x36263c687db1b12 0x16bc6c48c4d12e5) (w 0x31361f6892d07b6 0x7244b989e31681 0x36262d7864f0b0a 0x29de14b858914ed)) (q (w 0x313418d8d891151 0x31361f6892d07b6 0x1f643c58b5d0ad9 0xb4c5f184fb0f26) (w 0x24b46268d370ece 0x16bc1ed83ed07de 0x2dac68a456d8b62 0x24ec24e856d14d6)))) (q (q (q (w 0x248c6ce88c11b52 0x15b646b89171a6a 0x25122d8c59b0ae9 0x150a5aec92b0d3a) (w 0x146c1764c4d8a2a 0x2b9610d8ae485db 0x34562df858f0c09 0xee408c835d14b5)) (q (w 0xd762c785608233 0xee6336848b0881 0x33a430344418a82 0x181e0a788e48ac3) (w 0x33a60de81bf0c85 0x34d60c8817d0fc5 0x34d4427817b0fdd 0x362602f830e9a6f))) (q (q (w 0x1a6c6cec5130881 0x36ae0ed822a9b53 0xb4c6d580730229 0x7c44eb8307001e) (w 0x3e1b883ab157e 0x27324ebc9bb0d0e 0x3bc18381290586 0x35a2371c6e303fe)) (q (w 0x1b437189cd9776 0x247445180d70c92 0x22ec41b87f3102a 0x34ec0d581731376) (w 0xcec6d481a313ae 0x1a6c3438abf06e2 0x2244e646e38cda 0x1a6c33689bb0dc6)))))) (q (q (q (q (q (w 0x27360a7887c8dc7 0x36a469d86e31126 0x1b8c1d386868dc7 0x152a371c69b0cda) (w 0x30f4371869b0772 0x231a1dcc69b0cda 0x34122e9c5d3029e 0x1a1c34189a506e2)) (q (w 0x157c4e343718d36 0x1a6c1b8814f1a76 0x53c69d889286e3 0x35bc6be85d08dc7) (w 0x34cc43c49d78d36 0x3b425080c3132a 0xc5c4eb88a1016a 0x16146b640b58d36))) (q (q (w 0x35c05a88af1aca 0x1a6c04485d31266 0xe740d4884105fa 0xdc40b988210a56) (w 0x2d669d814f0dc6 0xdc633789a1076d 0x12a4188881d06da 0x2d6371869b016a)) (q (w 0x12a616981090611 0x4a410980ef1555 0x61c68586d50de6 0x20dc2e9c59101ae) (w 0x34ec0368b07123a 0x205445187f316f2 0x2d434d84a91176 0x359a371c827103a)))) (q (q (q (w 0x174a4ebc49d188e 0x247441b8b7900da 0x22ec40a88a30fe6 0x1b8c69d8b0713ae) (w 0x207405a869b104e 0x28742af842c8ba7 0x303c4eb83730352 0x1b8e34d801b10fa)) (q (w 0x2dac5af8a6b0791 0x12746078c4718f6 0x6dc41b48278772 0x164467c80d101ae) (w 0x2054451891d0c9e 0xc6434d88271176 0x2d440e86e30ba6 0x145c6c041b78772))) (q (q (w 0xc5c1b886868ba7 0x2d40db887d0d36 0x328c2158317001e 0x2d40db887d0d36) (w 0x22546888b02801f 0x1a6c43e800f06da 0x3e0db8317016a 0xdb46b78a1d0c75)) (q (w 0x12a44eb43718d36 0x303c1b886e3077a 0x2d41dc869b001e 0x2d22007c1b7062e) (w 0x2f241e640b58efe 0xf9c2ad8bb717c6 0x2fa20dbc51708ee 0x164448e43718a2e))))) (q (q (q (q (w 0xf2460743b99146 0x131428c8112877b 0x174c00c442b931e 0x18ee34d8d9d03c2) (w 0xdc44b081a30225 0x18ea371c017085a 0x367400786e3093a 0x4c31dcc7b0d36)) (q (w 0x1b8e34d8d9d003a 0x1b8e371869b0ba5 0x19fe33f86210d01 0x1a0608881090791) (w 0x2be240ec3551af5 0x1a2a413c34d067e 0x6ac05b46a98d52 0x1e2c4618558912b))) (q (q (w 0x290c3eb87d90efe 0x192c2a7879d0bba 0xd4c69648c38b7e 0x2c0e3208b8093af) (w 0x106209fc13f06fd 0x4240674b0789da 0x194a067c4a505a6 0x30e2252c64713b6)) (q (w 0x1f2c32388690efe 0x145422044a5894a 0x2bc62368af09703 0x180a5dbc2d114b5) (w 0x30c08a421b8436 0x2fa62d187e4822b 0x25ea651c69f0a69 0x10fc5bf4cf98322)))) (q (q (q (w 0x6fc2bc4b7f8836 0x21f41f68d058376 0x34b60a788ba9a23 0x1c02699c69d18a9) (w 0x115412783e30e76 0x15f222acc171a62 0x14422bec1bf0376 0xfb42be45118ee2)) (q (w 0x6c1f38bc08afb 0x35623b8c0170022 0x114c4d74bc1852e 0x147428f842c9a77) (w 0x35964bf87649ab3 0x230a6b6c6a31349 0xdb46cd4d6f8b0a 0x3a41bf4d7b90d6))) (q (q (w 0xbda1bfcd9b05ee 0x6e400b81bd1746 0x1e9c5ac88469afb 0x6f400d838b071e) (w 0x366e0dd80170022 0x28726d4c3551069 0xbe26d5c69506e6 0x1e826d7c86b1746)) (q (w 0x6c40384d1181e 0x201a6d8c0170022 0x36d64868db389aa 0x16045a489e30365) (w 0x2e0c26287a907b6 0x4400d867309c6 0x192c24e8249002e 0x127467488970b7e))))))) (q (q (q (q (q (q (w 0xf4440384d10f42 0x5c008801b1b62 0x36c61c7877293c7 0x356442981131912) (w 0x12743b884c9098a 0x201c26887a118f6 0x278c00b80110036 0x5c008801b1b6a)) (q (w 0x159c5ef85648ee3 0x2f7e39f83d293c7 0x2eca6acc4f10e0e 0xc7c6bd4bb389da) (w 0x1a544c24d7b85ae 0x282e50582129b6b 0xb143868cd50e25 0x35c61d882899ab))) (q (q (w 0x34426dbc2c505ca 0x36da6dcc59b0112 0x30fc32781c919aa 0x36e43d48db50eda) (w 0x6c6bd86950f5e 0x219a61fc0170022 0x15fc2c7865f0646 0x35ee3b888810d42)) (q (w 0x22026dac6a11309 0x282a6dcc77118d6 0x16f461f8db700d6 0x86449e81e3112e) (w 0x193c6dc859b0f52 0xc643d787a70392 0x35ec40386a1063e 0x6c00b80110eda)))) (q (q (q (w 0x282e3b888811b6a 0x1db449e8b4f0f4d 0x2fbc44b85bf1b6a 0x282c32f859b0f52) (w 0x6c3b888810d42 0x21aa505c0170022 0x1dc44408a0b158a 0x2a1e0d18a869417)) (q (w 0x17e42bb8a750af1 0x30fe12181bf0376 0x287650e81550a95 0x312261fc59b187d) (w 0x8f41bf4d7b8a2e 0x21ac12481b9037a 0xa5c0f18a7a8493 0xc8418a876d0f4e))) (q (q (w 0x1dcc61f87a90492 0x5c008801b1416 0x1812124c2d7112e 0x16042ee866312d2) (w 0xc6c5a7437f8b7e 0x306c433838b0f4e 0x4400d8a0b0ee6 0x169c32b4969802e)) (q (w 0x9244b487ae9b6f 0x5c008801b112e 0xd2c1a78dae8493 0x6e400b81bd0676) (w 0x1bcc45587b092d3 0x3b467881c9034e 0x160445088070f5e 0x443b68c3f0f52))))) (q (q (q (q (w 0x265c201801b002e 0x220412486930bf2 0x2b846cb44038ee2 0xe2c3d34ae18d16) (w 0x2b8417784030636 0x1dcc11e85f91142 0x5c008801b1416 0x2204124869317de)) (q (w 0x366c3d042498ee2 0x44124890d029e 0x21ca201c0170036 0x1dc444084030c76) (w 0x924486814f0f42 0x100e00b801b0022 0x191433087b710e9 0x24342fc8d55112e))) (q (q (w 0x5c00d80110492 0x100c19d849d19d2 0x9246bf890c9417 0x2b8600b801b0022) (w 0x6c2215c3ed0855 0x191432987b313c2 0x1ea42018d55112e 0xc743b6849d0856)) (q (w 0x24345cf83110f4e 0x17e43b888810492 0x4457087a11416 0x1292215c01b002e) (w 0x243425583d10b7e 0x5c00d80110492 0xd3c2fc8d55093a 0x9244868403112e)))) (q (q (q (w 0x2b843d0842b0ee6 0x4400d8017003e 0xa6c0c883a28807 0x221461788668857) (w 0x6fc0dd85870b26 0x6c0088249121a 0x1c8420141bf802e 0x1296269887c8807)) (q (w 0x92448688070806 0x100e00b801b0022 0x2e0c3d485dd0429 0x20744148a4708ce) (w 0x14643dd879f0d86 0x194c3df8397108e 0x100c3d78649100e 0x2204124890d037e))) (q (q (w 0x4457087a10ee2 0x225a10ac0170036 0x1dc444082150c76 0x6c0088ae10f42) (w 0x13422a4215802e 0x17740d98aa70732 0x30cc2fa857d0f52 0x27843bf88890486)) (q (w 0x214c3dd879f0f66 0x91c0de81bb16b2 0xd5441481a90b7e 0x194c3da895110ea) (w 0x2b843d081bf0c92 0x17e4124890d0cc6 0x3c44b84030f5e 0x5c00882150f4e)))))) (q (q (q (q (q (w 0x6ee3b888810036 0x1e840dd8d9b0ee5 0x6c008801715c2 0x1eaa0dec3bd0377) (w 0x7820dfcb8b09aa 0x19e20f0c1bb079a 0x9fc2fa42158b8a 0x2432121c5790aea)) (q (w 0x16246cc424989aa 0x100e19189aa877b 0x1c7c3c687df0445 0x73465544558e3a) (w 0x15f6327833706a6 0x26ba31dc245180d 0x13bc1a2835719d6 0x145c5b4476d89ea))) (q (q (w 0x20a62898b688ee3 0x19ea444c5e317ad 0x282e3838caf06ae 0xe9635184910749) (w 0xd5c1478b6f0cf5 0x31c43b6887495c3 0x25442df866315be 0x1db63dd879f0f6a)) (q (w 0x16d2005c0d30015 0x4c0f04b698a9e 0x2f7400e8b6f9756 0x1c40584b9f8902) (w 0x19fc4bc8af49867 0x25ee0cb897a987f 0x13bc655c4f5135d 0x27fa674c34506ae)))) (q (q (q (w 0x14741e249ff807e 0xb84316887499e3 0x1e143c186c30f9a 0x355632685bf182e) (w 0x127401f803b095d 0xc24168824c8077 0x12be51982de807f 0x299a687cd0f1789)) (q (w 0x153c5304a6787e6 0x35c1aa82de9aff 0x2eb62508bac9b33 0x6361a7818d0745) (w 0xf126bfc1c91afd 0xc5432e43c58a26 0x36e602f840e9b5f 0xb7a5b6c4a116d9))) (q (q (w 0xf12128c251049e 0x128c2568c191b06 0x24264848c3e9b77 0x22ea61fc4d31015) (w 0xf9c0094dbd89a2 0x2a5c1bf4b5f96be 0x24040d94a9795b6 0x36fe268880a95b7)) (q (w 0x23245ed83971a11 0x2e4c3348a5e9b83 0x1c0e3a0873b0e06 0xdf4187800d0411) (w 0x12846cb816301da 0x313c4ca83d51ae2 0x34a44ad819d1ad2 0x23243498ccd1142))))) (q (q (q (q (w 0x43c6de41639776 0x256e6de880a86fb 0x2d7c2644b93917a 0x127463d8a050a3a) (w 0x22f41be8b93199b 0xc94405886b02c6 0x2e4e0878ccc82c7 0x21ac0b182a71176)) (q (w 0x23241928a391016 0x36f61c7884a82c7 0x6f20b1c8b502c6 0x333459481071832) (w 0x28e46e088c51096 0x3336464886b093a 0x22ec4648c1d1479 0x28f60b1880b199a))) (q (q (w 0x342451e83971095 0x2f6c464416382c6 0x11a46c94a3d82c6 0x170c30487db0452) (w 0x29e43cc878d0b82 0x177427f8d19154e 0xdf440544698a9e 0x7741c7830d1096)) (q (w 0x16241c588b308d2 0x226446088b7052e 0x28f445a87a5117e 0x23240b18bef117a) (w 0x21ac5c98dbc86fb 0x1f6e1c588b288d3 0x23141be88bb08d2 0x58c51e88b517fe)))) (q (q (q (w 0x2b1c3ed41639192 0x333445a816306fb 0x169c597880a947b 0x28f445d88c902c6) (w 0x28f600680ec82c7 0x2cbe1cb8d771165 0x13ec5978c811095 0x58c2c486a11186)) (q (w 0x2312597c899117e 0x195c1918b2f0b42 0x83a597c6a114c6 0xaa42fb420f8b7e) (w 0x93c60b46178c2e 0x93e32385c31a62 0x1dd63ba89511481 0x1dd25ffc3f91829))) (q (q (w 0x2d223bac1630cc6 0x230c44c4c1d8b02 0x26ac45f857f118a 0x58c3d2865d1742) (w 0x169c12088989903 0x1e9432e88bf11f6 0x58c46285bf0c96 0x1f445e787c4999b)) (q (w 0x2ede5db83b6979f 0xd661c8839506b1 0x5a4083802f0f5d 0x5a626484c5021a) (w 0x231230bc6170c3d 0x346645f81631ade 0xec41cb81691095 0x31841f687eb0766))))))))) (q (q (q (q (q (q (q (q (w 0x34242338d1908e2 0x231424e83231132 0x231c6df88bb131a 0x5a42428c4e88e3) (w 0x2e0c1f683b10a3a 0x5a624e8b1118c2 0x2f3c2e383590cf9 0x78c2c48c0d0c46)) (q (w 0x1fac0b488bf11f6 0x5fc0c581931096 0x11c429b8173023e 0x23044c688c50eea) (w 0x22640b18663073a 0x22ec684880b0646 0x212a0b4c8c71b7e 0x1ebc24e83971652))) (q (q (w 0x12744e08c1901c2 0x5fe0b184f3105a 0x22ec0bf8c7d02d1 0x64e4638d091b7e) (w 0x19e42e585c91689 0x192c331878912a2 0x15a41ed8c4888e3 0x22dc2c2854f08e2)) (q (w 0x22fc0f181631182 0x13ec27e85010326 0x36fc45d817f02d2 0x231c68483231132) (w 0x188c0778a0482d3 0x32bc66686788327 0x13ec27e85010326 0x198c1ca8391116e)))) (q (q (q (w 0x18520c9c8c502c6 0x1e2c2b38631093a 0x64c5eb84550fb2 0x5fc46281e302c6) (w 0x2e840b488c712b6 0x23ea0bfc169118e 0x231c2b1817f1742 0x5a43d2417f82d2)) (q (w 0x1a7c5454193918e 0x5fc0c988be88e3 0x212c087899c82ff 0x231a0c9c4fb0a06) (w 0x5fc45981931902 0x230c45f419382d2 0x19742cd84ff02c6 0x231c0b481931176))) (q (q (w 0x64c65188c48327 0x5fe463817f1166 0x197c34f858f1189 0x5a4463817f0afe) (w 0x64e38189e282ff 0x197227ec9e112ba 0x231c2d388c702d2 0x5ba0b4c17f1132)) (q (w 0x4ec627417f8276 0x15dc02f89fc8a03 0x1a8463045758aea 0x5a445e8b2f0c2b) (w 0x138c3214169918e 0x30c06384c70c47 0x1c0e26a880a818f 0x1edc56f4775917a))))) (q (q (q (q (w 0x101620284b29187 0x293a1acc38b06b1 0x19144f8499d81a2 0x7a602481e893e3) (w 0x27f628e851f189d 0x58c46384691a59 0x34b2234c7db0cea 0x19d40b188c718f6)) (q (w 0x58c4638d2d0dc6 0x1dd423488b50cea 0x19d4234c163118e 0x1dd620d8b368dc7) (w 0x17a2381c703118d 0xfe426447db8726 0xb4c084830a9517 0x174634c85d0965f))) (q (q (w 0x22ca4e7c49d139d 0x4344258b6b072e 0x1e6a4e7c49d139e 0x26a430140b5816a) (w 0x22e073808a9353 0x22d463d89fd1b79 0x360a4fec65102d2 0x28144e0808b1832)) (q (w 0x27f624e89fd18de 0x31bc50280c30795 0x27f43814b379892 0x26bc1a6839a8e07) (w 0x1c9c5eb8277065e 0x77400447278e8e 0x20b44e7808a9743 0x273e00a8a3c8117)))) (q (q (q (w 0x109e255842709d5 0x11dc6c1803d1919 0x21ac6278b5f12c2 0x31ec38188bd1382) (w 0x5246dd403d8292 0x22c38188bd007a 0x2aac111403d9382 0x876322821c8117)) (q (w 0x127460c8b371381 0x1dfc4a888688447 0x160405a86048e07 0x1a0419a40b58bba) (w 0x10ec3a3486987b2 0x19ec33e850b0452 0x25743e88aef17ae 0x21ae331870d0d86))) (q (q (w 0x275a005c0d90015 0x1b0c32688330c5a 0x28f63da89510f7e 0x20da555c4851865) (w 0x22ec59bc81501ae 0x2ece3258bb2989f 0x325a637c02507a5 0x2972640c9df0a2a)) (q (w 0x53c4874a5d834e 0x33361f88938991b 0x24e23cac1e10f29 0x6ec44743f987f2) (w 0x1c4625187108377 0x22b44778cf90ff5 0x203c26888e6911f 0x34660be88249273)))))) (q (q (q (q (q (w 0x301254dc1111535 0x183403e8031162e 0x165c204840d091e 0x282650487a4962f) (w 0x632647c0e3191d 0x165c206418d852a 0x34b61e583c90f2a 0x34c61ea84830821)) (q (w 0x2f5a0f6c1ed0601 0x351c68b427784ee 0x348e0d08d229a2f 0x20a2123c64d048d) (w 0x19344eb48298946 0x18ee168863a93af 0xcb25b0c5af16c1 0x664506432d858a))) (q (q (w 0x2ae611d8ab8941b 0x4621b0c69906c1 0x110c5bf41198d46 0x2dfe2c28d7e8887) (w 0x4b23b6c58d0ed9 0x272c59d412d82ee 0x1c9e3c9872682ef 0x2cee15a83170459)) (q (w 0x4f2640cc810a85 0x95c1c0413d85a6 0x1b0c3228353043a 0x351e3da89510f7e) (w 0x32bc50584f915bd 0x1da420c86630c8a 0x8ec55046ff8dfe 0x282e45c89208ed3)))) (q (q (q (w 0x25b2550c311060d 0x2aaa4b6c64d06aa 0x8c5304aab810e 0xe041098cd5004a) (w 0x153c16281e31362 0x2b6c46540238392 0x12445d44adf91be 0x33561c788e89753)) (q (w 0x19b428a8c3d10b2 0x1a4c2af85451936 0x35fe48a814f1266 0x11046c9c4771935) (w 0x1a4c5848d7f0a76 0x14ee48a814f1266 0x67442c81a919a9 0x24cc349853b0a96))) (q (q (w 0x287229dc915029e 0x270428b8c9b1612 0x36744428c0f0446 0x1a6c66a48858a76) (w 0x364c2a14a1d910a 0x287442c819d15f6 0x144c64d4afb8a76 0x2bee29d8afb0a2e)) (q (w 0x14ec28c838f10b1 0x2216442869b11d2 0x216443b843f181d 0x14ec57d8885143a) (w 0x85621b8214887f 0x113e228844f17ad 0x319a29dc21f081d 0x2e6c38a48858b42))))) (q (q (q (q (w 0x704142822c943b 0x26d64da8a0f0c0a 0x237a507c9ab1161 0x23cc18d8afb8716) (w 0x283e4588a0f0646 0x1004256849f1931 0x25145ae8a029613 0x32e065816e9737)) (q (w 0x272c5be80d90659 0x1c743c686f70e36 0x1c766348162865b 0xb14634c32d0601) (w 0x25c447988230e3a 0x283c0f1852b0716 0xf1464c8a869937 0x3f407a891f10c6))) (q (q (w 0x23cc4118c9b01de 0x2a1e295838b12e2 0x24d4295838b0df1 0x25c429a46f9950e) (w 0x14ac5cd4a8791e6 0x320455587789737 0x210c19d872d1a1a 0x283c0e4885d05be)) (q (w 0x14ac37c88df150e 0x33da64dc1a1091a 0x2bd43f3830f1842 0x14ac37c88df150e) (w 0x218a3f3ca0f1736 0x49c3f38cd5871e 0x1bcc50f821703ba 0x7242c788230e56)))) (q (q (q (w 0x1be446f8a87052e 0x49e5078b9b0a56 0x237c3f3c38f150d 0x287e431852b0df2) (w 0xce44ae8a5f1269 0x13ec455808d0de2 0x33dc2a187ff0892 0x287c0ce8c9b1902)) (q (w 0x35ac2558c990c72 0xcec2ae83d11842 0x16f431686311086 0x2ac45be885d05be) (w 0x225c09389cb0efe 0x7245cd858f1046 0x237c543864f141e 0x3202046c52b0df2))) (q (q (w 0x2a1c1c788630342 0x123429586f911be 0x1c4c37b88ab0ffe 0xb0c32082e5132a) (w 0x163c0e4864f011a 0x2365cd8823141e 0x252a093c5891559 0xce618a8a2319ee)) (q (w 0xce450fc769180d 0x218c1658ac5041a 0x14ac54387a5071e 0x237c0468163062a) (w 0x3112556ca0f0df2 0xce41ba80e91802 0x2a1c1c78863041a 0x283c37c88df0a56))))))) (q (q (q (q (q (q (w 0x2360468163155a 0x232406b8c211085 0x15c20b1c08d1046 0x1be446f816313fe) (w 0x218a0b1c08d01a2 0x14ac0b18cf70fce 0x16e20b1c6f911be 0x1e1437d86c305ba)) (q (w 0x12cc14b83d11172 0x24fc46480d3150e 0x237c411852b121e 0x162404680d10df2) (w 0x58c5148b9b141e 0x1e920b1c6f911be 0x34458442dd862a 0x58c49a408d811a))) (q (q (w 0xc4c47f408d811a 0x78c0a041638596 0x3fe1c380fe8673 0xc2a2dcc4d11045) (w 0x7f414146f98596 0x160c2a78c268fcf 0x7e411848ff8c8e 0x9a422385d88463)) (q (w 0x111e61f88ba84d3 0x1dfc2e58aeb0439 0x20cc114490f92a2 0x1d1c0b2872b12a2) (w 0x13bc27a834f0cc6 0x226447b8af482cb 0x6241c588b3158e 0x2324331880b069e)))) (q (q (q (w 0x10ac3f548b38dc6 0x1f4445f873308fe 0x1b8c4648b2706fe 0x23ec1f88d9e8fd7) (w 0x14040b648f78bb6 0x2f5c27c84fb085e 0x25743ad8b3315de 0x1e6c3cc822912a2)) (q (w 0x1fac1a688f71a2a 0x30843d789df0216 0x2304416872d033a 0xa5c1c7884b0a56) (w 0x226432b869d118a 0x202c37188c9158e 0x22d446389fd1176 0x1a7446288b302d2))) (q (q (w 0x231c0b488b50cae 0x166c57385768a03 0x15342ed8653118e 0x1e7c45f85591a2a) (w 0xdfc37d89db0f02 0xd343e887cb0f9a 0x192c2c78833038a 0x23222bbc6630b7e)) (q (w 0x6742a5446988d2 0x13b445e838f1096 0x333c2338871135e 0x1e7c4168b331916) (w 0x1db4638877f12a2 0xe142fd87b50f76 0x194435286630aee 0x163c2fc88b71182))))) (q (q (q (q (w 0x11a41ce85bf0cea 0x140419246e3852e 0x140646387a50b36 0x256a3d7c6a718c1) (w 0x140445e47eb807a 0xe7445f820d0fd6 0xfc45dc45018dc6 0x20b62cd8c0a8dc7)) (q (w 0x5a401e84d31175 0x14064058501116a 0x12e382873d0095 0x202e2f081df0acd) (w 0x89c22982150e8d 0x23ec6b782410452 0x230433185770366 0x16fc32585f9116e))) (q (q (w 0xa5c23485010ac6 0x114e3f588bc842b 0x15de2df8bb315d9 0x192c05a89010429) (w 0xa5c28084690b7e 0x5a410785fa842b 0x22d2107c4690a02 0x83e44c820f042a)) (q (w 0x19440b4837d1169 0x22144624169841e 0x1e4208416982d2 0x5a60b48452841f) (w 0x1aaa10ac031149d 0x192c1a6828d176a 0x1a8c0d189a4851b 0x231c01e844686fb)))) (q (q (q (w 0x2be4690403d82d2 0x111e34c8cd882d3 0x1a12229c42d16bd 0x286c01e446986c2) (w 0x18742f689148a03 0x2d6a342c57f0b06 0x1fae3c286c31466 0x714147807f04b5)) (q (w 0x1fe3bf85cb15d6 0x28520e2c36d0079 0x1344495425b886e 0x1dc400c428f811a) (w 0x134c48f436d9052 0x5bc0a98afe8ee3 0x10320a9c09b0332 0x2a2c3ca416f90d2))) (q (q (w 0x21c65408a5e9097 0x22665b68c190ee5 0x161401182850f0d 0x246a3c3c64d056e) (w 0x3e445648b389a2 0x22d645984b5164a 0x22d445bca63124d 0x22d618f8c6d103e)) (q (w 0x78c63448bb807a 0x22fe07e88bd858a 0x22fc460cc611261 0x14d446d48bf903e) (w 0x22b435088bb117e 0x144c47648bf9b6a 0x246c1b885450a96 0x2ce21b8c6a1117e)))))) (q (q (q (q (q (w 0x84c1ca88bf80da 0x26c415b832f04b2 0x236c0f1893d0046 0x24dc1ce85850a6a) (w 0x230445681c90c9e 0x1e5212cc81f130a 0x12745948c1908ba 0x27bc41f839710be)) (q (w 0x134448d8663058a 0x25141d4831911b6 0x3843ca43a98d2a 0x2dac52788c181ce) (w 0x1e1c45c88db07a2 0x246c3d2849d1262 0x1f443b2883f09a2 0x251438986c30f06))) (q (q (w 0x9641d488ad0d2a 0x22ec40f8371124e 0x30841d08428918b 0x233a31dc63b0ce6) (w 0x18ec509879501ce 0x236c41f863b96d6 0x2eec0e487871b32 0x246c3d2849d1262)) (q (w 0x22b44a281bb09a2 0x6ec24e863a8f0f 0x258a31dc7a51776 0x23143c348c781ce) (w 0x1a54493881f0752 0x100c45d837104b2 0xe5419788be84b3 0x8c10985ad04a6)))) (q (q (q (w 0x161449e82b71362 0x19e2129c1e30392 0x263412c42b78e2e 0x5ee0bd812884b3) (w 0x207a1b8c4d11459 0x263445b898d09a2 0x35946cc43a98632 0x249c31d883f0e2f)) (q (w 0x251445681c91aee 0x246c4d583191912 0x263440f83190752 0x249a1d4c8b5007a) (w 0xecc630463b89a2 0x24c23c3c59b0cba 0x22b4327878704a6 0xf41d488db0806))) (q (q (w 0x9644c6881f116a 0x13544934259873a 0x11742a387948753 0xe5c0d48c2110be) (w 0x149c19d8355107e 0x135449384d31236 0x31ec2e98baa8f0f 0x2cf22e9c69b1b3a)) (q (w 0x351c38f88b58722 0x194c06980d90f7e 0x192448389370f0e 0x174c4a28395058a) (w 0x134c48d84d5124e 0x2eaa2e9c931120a 0x14542b9478793be 0x22de0838a048ae7))))) (q (q (q (q (w 0x17fc45b88c70f29 0x174c4a148b7893a 0x6a42a245d384b2 0x22fe269891a9177) (w 0x23161cb885f0a32 0x23164628b83117d 0xc04197827304a9 0x174c46283a884ab)) (q (w 0x12ca1d4c2591286 0x207a2e9c6771576 0xfdc4a148c58752 0x1e52464c25907ef) (w 0x232448d8b6d1762 0xdb2462c8c5007a 0x231445f849d132a 0x231612c8943103e))) (q (q (w 0x1e52464c3eb0811 0x135440f48cf96da 0x250c462892711db 0x23b44a148c584b2) (w 0xf2476c92704b2 0x11940b548f7990a 0xc4401e48fb82da 0x1086164842092b7)) (q (w 0x17e02f80530815 0x2e824b1c4d31285 0x194c3d9830f13c2 0x263c1ed89311a2e) (w 0x1914169810914d6 0x30e24c2c49d128a 0x2ff40e48d991396 0x8344a189450c8a)))) (q (q (q (w 0x308441f8bb1007a 0x12745b589850f2a 0x2616106800f1286 0x26c608881090f29) (w 0x236c4b189851235 0x1e54169830892c7 0xc5c4d8889107de 0x8aa448c8ad117e)) (q (w 0xc1c16889a113fe 0x6ec1ed800903ba 0x1ecc4f08079062e 0x337c6bd8baa930b) (w 0xae44c28079144e 0x8c2482c931120a 0x22fa118c3170b3e 0x224403c8231120a))) (q (q (w 0x236c4a18963115a 0x96446288ed103e 0x1ace5db86b28463 0x2f223dbc7b70439) (w 0x2002448c59707da 0xd543db48bf86aa 0x31ec00948c58c92 0x23b6351897d0a26)) (q (w 0x23b647683e71af5 0xfec01885970eb1 0x342458c930966 0xfa446c490587b2) (w 0x1a8c5f9897c91b3 0xf6448288d9001a 0x8c4476848b1926 0x1f0e3e1803c91b3)))))))) (q (q (q (q (q (q (q (w 0x14c476c0510619 0x27e42f68d42920b 0x13bc2e589ae8bdb 0x1ed44a8867d09ea) (w 0x1edc32983990726 0x198c322881b1022 0x2d842b186b292c7 0x257401e8bd70622)) (q (w 0x1ecc19d835706aa 0x194c4b18399065e 0x200428686451a8a 0x14ac5f888071046) (w 0x112c53486a3001e 0x17b62bf85ec8d67 0x1ace35186b31349 0x16f440c83d111fd))) (q (q (w 0x330c65b8cd3186a 0x134c35982b50b4a 0x1ace24586a3194a 0x9942fb81f91675) (w 0x330c65b85d90476 0x1a8c00782b50b4a 0x545808d6692c7 0x23124c2c40f00fa)) (q (w 0x134c41188011a8a 0x26141f88a89007a 0x176411e826504ce 0x3c24f8a690b7a) (w 0x122c1d2842512c6 0x28ac52c8a5a847b 0x8f460983ab075e 0x138c1be848b0a96)))) (q (q (q (w 0x8f6351897d09ca 0x17dc30b823b0bb1 0x1a8c00789f9047a 0x10f211ec4250916) (w 0x96c2e488050102 0x2f5c133c5e909ea 0x1ef44a8890f12ba 0x194c1c987b50f66)) (q (w 0x1f8440c86630a9e 0x204440188231002 0x8f42bf859709a6 0xdf41d2864709f6) (w 0x3c35984d912fa 0x99a11eca690d46 0x27e42cb89150a9e 0x25745708bd70bb6))) (q (q (w 0x1ecc3de86fb12a2 0x194c1c987bf0f6a 0x1fcc45183b900da 0x258c33184fb10aa) (w 0x20544be837d074a 0x122c351842509b2 0x1914534883711ea 0x2b52133c00f123e)) (q (w 0x329c5a484f509de 0x102a1dcc6451186 0x1e841f5805f11da 0x366401e83110bfa) (w 0x247c24583d10aaa 0x10f65348837001e 0xeac2f880a30fcd 0x17f450b87a11436))))) (q (q (q (q (w 0xf40e0831117ee 0x228c43e88b9196a 0x1a8c15a86848147 0x122c35185ed0916) (w 0x122c23089f889c7 0x34bc051891488c3 0x103c1e8807d00a6 0x1a8c00784610812)) (q (w 0x118c4be44618916 0x1dfc23082b51986 0x1a8c27186530f6a 0x6ac007891f0c8a) (w 0x10f41dc44619ada 0x1ed4361877f0146 0x194c45189150f7e 0x11842bf85a50b2e))) (q (q (w 0x20dc47a82fd0ada 0x3c48f864514d2 0x99c5b288150896 0x23641188259047a) (w 0x1a041e584088147 0x102211ec1110212 0x2d7c00c801d0792 0x6de0db823d078a)) (q (w 0x42453583c516bd 0x20a44b08018847b 0x358403e42678222 0x16942cb83cb14a6) (w 0x1a8c0db823d0792 0x25f20dbc2670916 0x12742ad842d0a26 0x1a8c12c80a3036e)))) (q (q (q (w 0x3442051c8d90462 0xdf429441b78b2e 0x106c20f8c7b1ae2 0x28e11886a30146) (w 0xf2133c247135d 0xc5c4db43b9967e 0x10f612b82de885b 0x11861c98399135d)) (q (w 0x12745b58ba30959 0x2db44ff83cc89c7 0x4244a54513895a 0x12745d88b6b0f56) (w 0xf418884cf102a 0x2ec43d6431189aa 0x16c30d89130212 0x244a2aac2cb1542))) (q (q (w 0x155401e45ed89a6 0xf405183111642 0x155626a88148623 0x36cc44045f19226) (w 0x20240e48ca68bfb 0x17462e882308c2f 0x1552342c14f1229 0x53c48946b3829e)) (q (w 0x32ca359c6b30fcf 0x15543f348298872 0x15c24780a48aab 0xa0c30e830f02c2) (w 0x17bc0ff8cd30c7e 0xae2052c59716c6 0x58640c8617168e 0x2dac5af888d0f59)))))) (q (q (q (q (q (w 0x12746b489c11832 0x28c26a814f1226 0x2945dd831105ae 0x17441548245088e) (w 0x8c434c868b0b9e 0x350c32481608b9f 0xe845b587ac82c3 0x1acc26a849d1832)) (q (w 0x1a2c2de81610b9e 0x9141548447014a 0xc44051842d0ba2 0xd82052c2310d32) (w 0x16f46b58b8b08f2 0x1e0c5058ca707a2 0x35c16f871318f6 0x248448988390392))) (q (q (w 0x192426a814f114a 0x15521b0c3730676 0x7fc044857b07da 0xd840ffc5970bde) (w 0x7fa1b0cabf05ae 0x2afc0b081ff85ae 0x17340f2821082c3 0x2a1421c82c702ee)) (q (w 0x1ed437d86c30f92 0x20640e482b90f7e 0x7fc0b08d431012 0xcec33a80a306c2) (w 0x8c40528abf04da 0x169455c41618622 0x29455f82a902c2 0x17f4118831105ae)))) (q (q (q (w 0x13c412540a58146 0x1bf4392839a82c3 0x92e34f85f483ff 0xe8a154c4d11019) (w 0x32b44cc43618ac2 0x1474625442d871a 0xc1618284c8888f 0x24aa2aac62d17cd)) (q (w 0x16745914561811a 0x6f45948bcc8b9b 0x12744e08c19111a 0x14745e641bd87da) (w 0x2240de88d08b9f 0xc842e688cb11b6 0x195c3538b31099a 0xf2a0dec5cd0b3a))) (q (q (w 0x104405c80390942 0x2d0c03d848d081e 0x103c53a85748073 0x1ec24680390546) (w 0x1ccc21587ed0342 0x2f9c1c787d1109a 0x237c33185bf0696 0xc8469c8693007a)) (q (w 0x6ec31e84cd0cae 0x173446588db0b3a 0x325201cc1bd1662 0x103c1f48995189a) (w 0x1fb40d0807b091a 0x1f4442687330856 0xe42ce8b27071e 0xc8401e834b11b6))))) (q (q (q (q (w 0x340446f85cd1196 0x20343d28b31037a 0x25e452840399662 0x2e6561882f10ea) (w 0x6f614c856f1155 0x2b6455880d10ba5 0x26ba151c1c90efe 0xe840f0456f948a)) (q (w 0x34c5be45759842 0x1e1435886c30592 0xf4430581b51532 0x341c206846700d6) (w 0x1041f880710dc6 0x20bc379879b0aea 0xd541a182a30fda 0x158c0e488351386))) (q (q (w 0x226c2c788d7019a 0xd722cec59b0b7e 0x119c1e88c8b129a 0x1fb403886e3081a) (w 0x15d41f8858f1386 0x3a44a082f90382 0x65456b833b1586 0x167401e8d091196)) (q (w 0xe444d88d7019a 0x192c46d85bf0cea 0xdec192435d8b36 0x100424f8bdc8b3b) (w 0x2e40748575095a 0x232c19282970cc6 0x31841ae88d30d42 0xe444d88db0cea)))) (q (q (q (w 0x234c34a859c8173 0xe444d8d0118c2 0x2e640680b911be 0x343a1aec4890a95) (w 0x145c53384cb0c7a 0x43454543f387e6 0x2e605c87a48913 0x203a28bc2d71411)) (q (w 0x203a2cec65b0d42 0x16762ce85d18632 0xf42ce8c1b1011 0x145e01c80b90a2e) (w 0xb8a2cec34d0e0d 0x123437145558aaa 0x1fa42cd85750ba7 0x2c9c3e887330856))) (q (q (w 0x174a2f7c34b1836 0x1fbc68681e10b36 0xcec15186f31156 0x7242c785bf106a) (w 0xe428b85ef0742 0x1dfc1758ab08ba7 0x69c3f788ab0de6 0x163c2df85ef0ba6)) (q (w 0x35dc01c85170392 0x35dc44e42eb8172 0x2e401c85ef05d6 0x27fc60142eb8a2e) (w 0xb2c18a8c4501d2 0xe405c82eb007a 0x174e16e80b885d7 0x10441f483d5193d))))))) (q (q (q (q (w 0x3ec0948063081e 0x12346ae88a3189a 0x14cc0d086db0d86 0x21243e883fd0516) (w 0x198c1c78b271402 0xc6444e81890b36 0x16fc06b83550f4a 0xa2e454889f1056)) (q (w 0x20c22f7cda90079 0xf42f78c1b1aee 0x17f660d88308bdf 0xe405c85ef0515) (w 0x174c01e82eb0a2e 0xa2c680808c8517 0x68462687868517 0x272c395888f091a))) (q (q (w 0x265425680d105be 0x1cac246888e85d7 0x366401889cb0822 0x30841ec883f0966) (w 0x18f42508ccd0f2a 0x207c1c7885f05d6 0x35dc477834b0b36 0x7244e58a3085d7)) (q (w 0x3404175808c8a2f 0xb74456803d0392 0xa2e05c80390516 0x3064175c9b11095) (w 0x26c44c745d38742 0x33322f7c49d188e 0x17bc45946178c7a 0xa2c05c8927103e)))) (q (q (w 0x1e1e268891e8d67 0x205460d80891045 0x1fc440447c98ba2 0x185c256484b8072) (w 0x166c2688c4f0aea 0x349230bc31501a2 0x18dc2ed86890b7a 0x80c1f88ccd0af6)) (q (w 0xcec1a488370aea 0x134460d898b123e 0x1acc14b81950c2e 0x166c05c8315007a) (w 0x212c3e483711096 0x2e418a803d0d66 0x407 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,419247152002633912475140212974032112369668),(4,1612355193964904486),(5,14499438108649850052614),(7,139103321989303),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,35062686155495328312631337),(23,7674638256168252850309),(27,11275640973),(28,1121528264114118710),(29,14429757573),(30,1474612),(31,6789226073525979463830),(36,13208337187768711176199),(37,32039522903107877290213380),(42,127557309071495),(47,114362363994247),(63,8458074324795254044823811466174481),(65,1121523314164293729),(68,139103724535895),(69,7748766889280406320430670989287518),(70,138555177050236),(75,370272078236985594391291418254612587675654),(81,1013416031312355440),(82,1139516820878729328),(84,1612355194434936870),(87,52896666541324006669254792),(88,62870046294216368882516103),(90,4280153591239049510960),(92,1121528264114225206),(94,76473413446610668924190877),(99,8338914727846705537171),(101,8191075032088729247886),(102,1491011),(103,968374535534575763),(110,1365185175439622160390),(120,14647012062339038109700),(124,815204864639705113),(127,421967749342211455522532546589774500216836),(128,11437373169107428777991),(138,963857191810539654),(139,117659959279767),(140,596755108134178589692453453983),(147,13577312604388663361577),(150,386578382959305066761281567924922548912145),(156,71637414930178279128506534),(158,8080498149338322731155),(159,623979815212817127169307402387),(160,4058747596118000214054),(161,136905372737705),(163,36574286183420223587663913),(167,16979533911),(169,596754201993238715631259590801),(171,8080394567646874599564),(176,309518561313305554164122075180),(177,824258248953725061),(178,20771540473459822952052607767518904349),(179,1212563),(180,4259608408328766693198307767060814049797586988),(183,70126220901793329763860616),(187,126034353959898983635951622),(189,84625951183758698876117000),(191,8191340745017036873870),(194,86867928686625),(198,11806479192864413949969),(201,34897343578491753037054479002074088904417111277634),(207,77378373727310567179542673),(210,7121289990348714778769),(215,1616859344019447902),(216,1612350795918270505),(217,196820165517382),(218,13134568226420125245481),(219,132506654629974),(221,1966243),(222,279807093712908614959100010513),(223,554663031657996733410490482809),(226,139101174472756),(227,93091567993669817861308421),(229,10920940892388331823109),(232,10773132750418941878276),(235,94569275629700),(236,136904701288617),(237,98967590576260),(240,80273342496881),(243,108203030288100962167349295),(244,886458763716739102561779728391),(245,262460819745340580137078677510),(246,767611684168060962188527058950),(247,10847144912193109417993),(255,32038895664267576241127454),(256,1157564208629350464),(257,75264487748615220792926262),(258,13134644792563941679145),(259,1035927981531660455),(260,1035923583082487942),(261,1035937327917416615),(263,1044949475913965701),(266,118210654445701),(268,4612194981813821022249),(269,500914421643819640010504582637496452988972),(270,1711436585998581820),(272,9261337508720391168169),(273,14899929250),(275,14020088509751603486811),(276,222108462882860),(280,16107708528),(283,122113314206249757130006560),(284,1806001728584532012),(286,8302003219251651166355),(288,115154464471885767787733033),(289,8855482117502896029894),(291,1711436585125765173),(292,9150242659781671919641),(293,9482747981599390310574),(294,102266259734690),(295,13578406986245611511853),(296,1387137825576951828),(297,287235942837474973193934807065),(298,51510100117918976274520047852777078806),(300,16711688304),(301,14020088513050675093573),(304,3121509),(307,517249969098023311461261407400700556984364),(308,16913375373),(315,210015110283311),(317,131957436063921),(323,14905446628855839596585),(325,1121528264114577462),(326,4612235493319075242016),(327,1135044003617234969),(337,126035128867289457305755689),(339,1139537711398051865),(340,100062068400182),(347,2535603292888878169749591465164820),(348,25233924200),(349,1117015860943970329),(350,28317776302989068642130713966038496449290116964356),(351,1080969475564830864),(352,123160269340830),(359,262474118076930293647676858374),(362,837769598330101906),(365,7637744768021773295752),(366,136904701305013),(367,1387141674136010772),(372,3137905),(373,72544072541029185182908548),(374,1013423726350557329),(385,122406174444903459155230726),(386,7933045816480922788007),(392,869295341517537332),(406,93997782752043722420330521),(408,1004416529646256264),(410,15503909014),(411,14020088513050473570349),(412,4058747597217847443497),(428,3910984493443754328092),(429,279806487811035680703171059718),(430,1153045213423599761),(431,869298643609600157),(432,279807698323392388059114111008),(433,851279847053607069),(434,1139514621721690274),(435,1139547611030364308),(438,1013428127752880263),(443,1153060609002479789),(444,139104328523933),(445,99512312209433),(446,132506252222623),(447,563012082740985904),(448,11363716799950899028004),(464,1286291),(466,132506252222609),(468,8855306411685009858585),(476,106115154288692),(478,15237519568273140015145),(479,80273342496835),(481,17614360255194815450199064448174727207),(482,123709756727446),(483,1612350795985772611),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(489,178125984538628),(497,1468220762757849094),(498,1468229558850871302),(505,70126220946838673497178280),(506,999917328669073543),(507,136355548889175),(508,8560329705974398378119),(509,1035945575865442438),(510,756683909819277361),(512,136904701509780),(513,16711688361),(514,14026965129),(524,15053020595190753755202),(526,923326993851793540),(528,126035018222850515277357075),(529,932334193106534532),(531,619037123106298518987569537158),(532,986377388634980484),(533,11806425149670160539665),(534,122113314174702018944639008),(542,11363685274753373151252),(543,1139537164662710374),(544,1153060607929073883),(545,72846340956972236466946222),(546,819741999438700567),(547,8228216244057733849112),(551,210015110176847),(553,981902930092851399),(554,11474383777786751598630),(558,846764701547470995),(560,32039854985043497655304223),(564,5192923331761462150471321870934178),(568,1121528813870129336),(570,277330608654923736974124138512),(574,1153054010859184287),(575,1040432129908023431),(579,1153054010859167904),(580,1040449725516734599),(585,11363716799951167463444),(587,933444573054567718107344601165),(589,1801492083522560018),(594,117658683908121),(596,118209849516179),(599,1387224137977995300),(606,84628312646228808489402376),(608,108202919607636519708975187),(614,136904701313193),(623,846777347407683732),(624,126035128804232467466305562),(625,118209782390812),(627,1121523315238346888),(628,138003609215111),(638,4605257709405457077895853225329640073136275522),(640,869298643609600052),(648,2150173131189928875084353894891550),(649,815242253136199814),(651,1878058223245107241),(656,67707742001187078920126606),(657,1387137825643855877),(659,4464580473187998277652),(665,123709488029855),(666,140754200043703),(669,8560226107787792687271),(675,123709487833223),(676,9445746397715132317841),(680,131957301747884),(682,7708078258235046549356053585633300),(683,287236245327382479207821606980),(685,123709488251087),(687,140752589545632),(688,138555176222816),(693,108202919607636518030991401),(694,7181353014),(695,11145210123771448621903518679906219808083902038057),(696,1121496924677243028),(697,9224385467181551575197),(698,10537189489),(699,1010273924621928677555189719106),(702,14020912673431549812781),(718,123617277219031559224901678),(725,2150098843603716468584700197396484),(728,1121527164602958022),(730,1612345848116297775),(731,2150158270771006118243477641109550),(732,138546787393623),(733,39881687943909193486088225547260854404),(742,136904701386921),(743,8228234263402568491062),(744,1121498024322269208),(745,8855477605106101706909),(746,138554573168812),(747,131957301805228),(748,138554371571884),(751,13208377720715449393231),(756,33551491928950896100589612),(757,115465919294318281243648078),(758,1008923972396122137),(759,131956899242167),(760,123159664599126),(761,633893310235212324460085911713),(762,131957436039342),(763,131407076245678),(765,1693422187489140777),(766,58034195288665277151387676),(767,122060220391559),(771,1139528366354800704),(775,636374026791905837972515487880),(778,136904701649089),(781,123153423269975),(785,1017936126030790834),(786,1612420614974136387),(794,15643388477438490722354),(797,1080987063388135449),(812,8301899612812734611484),(819,14020088509751603241019),(821,89464348038143194538647559),(824,1842008532686258180),(825,138555311210682),(831,1711436585126035516),(832,7932987261437885997188),(834,1139537163924217958),(838,140752589152401),(852,76473708756679523212722364),(853,14020088513050674995245),(854,257512082308639520575151480864),(855,1751958533056086060),(856,1787965337157812228),(857,1121528264113651766),(858,1823994134176776196),(859,3318039),(860,99516138307731),(861,3514711),(862,126035128903311657187844116),(863,1044949475913769093),(864,10920940895137580785702),(865,3547445),(866,15237560107816880586802),(867,262463237855265752723526688774),(868,3318031),(869,3481873),(870,3547409),(871,6004321182859828938078344638955526),(872,3514653),(876,3514649),(877,3547417),(879,3318043),(880,118211594215559),(881,1044962121102794887),(882,3547421),(884,3547423),(887,3252519),(890,9334881264245931221125),(891,3481897),(892,828762948898177174),(893,3547433),(894,1769972931565568044),(895,4237311749011144477127889244471517599710527534),(896,1783483730447679532),(897,15385147566807795138620),(898,1819512527466643500),(899,1842030525603495980),(900,12876304794493026664514),(903,8892402627796626415665),(904,1139534965237276850),(907,4612122896730717134873),(908,3383607),(910,1153058406757531700),(911,3547447),(912,14429888669),(913,1387144422915153940),(915,63473172332690120484586986730611458078),(918,100615985537171),(921,3547457),(922,3252549),(924,1711436586065207341),(925,3252551),(926,3318085),(929,3252569),(930,3318087),(931,14942340130748496445506),(932,1787978535861379090),(933,14610298737421724516418),(934,124826092304153396034289690),(935,15385134060406556999730),(936,15532708012996233412658),(937,15938536382617843548210),(938,127008492937426),(940,1085495068646211720),(941,3318109),(942,2810177),(944,1711436585662906428),(945,89464347790445215033270289),(946,1711436584387518493),(947,80273342496875),(948,1135012671898640540),(949,136349374750745),(950,113945870729694911536840733),(952,1135024762164027417),(953,864771401797632064),(954,123160269267102),(955,3514721),(956,1134987379439861884),(959,3416421),(960,3449189),(961,3481957),(963,1135024762163830809),(965,3449191),(966,3481959),(969,25636462686),(970,131951194325124),(974,1720443784716410974),(975,3481969),(976,963850593599782998),(978,16711999672),(979,819735405523927094),(980,1035908187637710950),(981,80273342496792),(982,1008886589873487968),(983,9298280541413728583872),(984,657604719426961424),(987,4612231017761222754364),(988,107605761626497339550408724),(992,36574286156377732552196128),(993,77380144655275139454468148),(995,14056927951404959334448),(999,15790975927630359339028),(1001,3137893),(1002,10872848518),(1005,33551491928950896100474911),(1010,136904768413865),(1011,1139533865389334624),(1013,13171921091074848120885),(1016,963862685743906841),(1020,89464347894028006462652423),(1026,4612235514763109081165),(1029,108203030288100962167283753),(1033,1117012568181407864),(1038,93091900341310668878880793),(1043,2535563672459985595237813312790574),(1044,4021700985581706846214),(1046,1121523315238371524),(1049,114852565098911132782436397),(1050,563012079855247401),(1054,14094452012774811615326),(1058,140754467790909),(1065,711649014467035166),(1070,11363487112520672714772),(1074,36573843258872980180303901),(1076,1040449724644516002),(1077,51343966925628170535061760270892761132),(1078,35062649104378444216827912),(1080,115465624150917801633890374),(1082,1711436586065731644),(1083,1013431975908991133),(1084,1153060609606942924),(1085,37783212016539602115731488),(1087,828761849185239188),(1089,1116968032187777040),(1090,16712081633),(1091,9150242661430939549736),(1092,1720443784716337231),(1093,279794096136912682018622611476),(1094,118210788761747),(1096,1085494518219407493),(1098,68009752068149049088393352),(1100,945861487011872832),(1104,140754468864148),(1109,89464680084040120937947153),(1113,1080981565830078489),(1114,421967749342159458715783113820090763722756),(1115,1080985970789310621),(1116,1603338096756564009),(1117,1153045214564720797),(1118,3800277006303482814486),(1119,702630265440608280),(1120,131951932645510),(1121,4612231017761222754396),(1122,4612231013362907389981),(1123,14094147717),(1124,1044949476652384391),(1126,13208620915095327490118),(1127,131953543135364),(1136,16108069005),(1137,140754468380829),(1147,100616656429108),(1149,932333094467485846),(1151,66527702081604),(1152,1616860993286889537),(1153,1080963974248079414),(1154,101167351799943),(1156,3651220003732659028513435479777312),(1158,1116972980930379896),(1159,126035128925842852417388589),(1160,9150292207624044707960),(1164,633901771756579308047116238998),(1170,13577348635934729969705),(1175,945823066384058867567972327468),(1180,123158187925568),(1182,486445388296265769),(1188,139105000063037),(1189,101167352160406),(1191,3383639),(1192,3416445),(1193,14056855885013754445856),(1194,8781695141205239062694),(1195,1080963974516547638),(1196,2056340),(1197,106115288719412),(1198,3383679),(1199,3137917),(1200,123709488226454),(1202,14094344325),(1203,11363757363134139375652),(1204,89618586804285),(1205,2535603292889062664220725840937040),(1206,11363757328498918924313),(1207,11363568183911840456729),(1208,1157562001754161216),(1209,1612349146718330950),(1210,11363487112520941248532),(1211,9150310206077084893214),(1212,3121473),(1213,11806353092076122742801),(1214,140753663434974),(1215,3121461),(1216,111225640025578959729721392),(1217,7932847631706153353351),(1219,833201119059836952),(1220,1126021967331451037),(1221,34154552751087973879250964),(1222,16712081601),(1223,127008023134358),(1224,833231906056503320),(1225,833265441161150488),(1226,1720525),(1227,139104932921569),(1229,1396146124611698710),(1230,14430011413),(1231,136905372737720),(1232,869296994543542434),(1233,1679508),(1234,140753663434912),(1235,11363739315200122454036),(1236,13245271212161739063376),(1237,16711614633),(1238,1080943079768596521),(1239,262470492037476332793191841836),(1240,1080982120351064196),(1241,103366442524819),(1242,18481969956248400836649080011127155658475007676624231540932654),(1244,968383332164452484),(1245,1153060609606557877),(1246,140754468945981),(1247,1720442134777831503),(1248,1761428),(1250,178128199131140),(1251,1139548711078707320),(1252,127557107761288),(1253,3416373),(1254,139102583545977),(1255,98966516703367),(1256,13758603411),(1257,131949516365848),(1258,76471347316702667019091992),(1259,11363757328498919055401),(1260,11953832471272177737749),(1261,3449209),(1262,136351656640577),(1263,123708950970527),(1264,3383655),(1265,886463599641382996314285588558),(1266,140754468831293),(1267,111225344864159681416273961),(1268,96725429056282854917668884),(1269,277330607474187983474303238160),(1270,101166009729078),(1271,37783433305389451108917273),(1272,563016480854868028),(1273,11400650854583918886972),(1274,309521886338902304169849552916),(1275,117660629778487),(1277,32039854985043497856811012),(1279,1351813),(1280,37783433354935644281241632),(1281,17181909233),(1282,14899929238),(1283,138555311251631),(1285,107602884456835000595554345),(1286,67101729398243836627697809),(1288,12214345752),(1289,137454121574547),(1291,846777897297813668),(1292,136350046027841),(1294,11400231966485950660616),(1295,5111736730573705261286172214493340),(1296,963875879883636761),(1297,1121499673590669445),(1298,828761849185280148),(1300,136901480063126),(1302,9187442420738211446838),(1303,1076480171736342663),(1305,1720341),(1306,136904768397481),(1307,9150598493084864209016),(1308,16980582641),(1309,89464532510089730620424200),(1310,113945870693639722681868329),(1311,8080520668986331078804),(1312,1711436586065731676),(1313,37783101313563761341874224),(1314,36876406948852788856479785),(1315,1013428127618293917),(1316,59847953106111429574983815),(1317,1212485),(1318,9187523489386238214312),(1319,14430011540),(1320,11806479192864883712025),(1322,136352327729207),(1323,14429618245),(1325,1085473625552068770),(1326,140752589136017),(1327,1720442135448969310),(1328,31435687178092720689545236),(1330,13171538285660035973180),(1332,132506252222621),(1333,118210789040275),(1334,14430027926),(1335,9150553435095270719608),(1336,563012082740985894),(1337,60150848751903525773131908),(1338,131957435981998),(1339,279807698323495988993156718633),(1340,279807698323500495343442067494),(1341,563012082740887590),(1342,35063018228440243976405028),(1343,8892344059559383679133),(1345,140752589529248),(1346,1387141674136125481),(1348,945865335302799494),(1350,101167352012950),(1351,1040432681274720431),(1352,37783212016546201736020048),(1353,1044962122310688903),(1354,309520072839564499569741529136),(1355,77378373727299019824046183),(1356,14610330271413866733609),(1357,8523364137141049639047),(1358,85768417058849),(1359,7674638256169192398983),(1360,869295345544609958),(1361,1153045214563803169),(1362,9335169459981761642551),(1363,1612349146718330918),(1364,1044962121102721159),(1365,7563885733583007129735),(1367,6936718953624775065733),(1368,15385071003411683811348),(1369,1139547607203840024),(1370,1080943078694789144),(1371,136905372795073),(1374,136901480063111),(1375,1139516821281816738),(1376,1085494518889906311),(1377,9297978754048064987190),(1379,16711606441),(1380,4360997870668457294045844934565920),(1381,127005875413161),(1382,127008694296791),(1383,1157564208629153856),(1384,1040432131183206535),(1385,846777897163571333),(1389,563012082741067841),(1390,136351656951928),(1391,76169411005163203975495734),(1393,2150190453584585897409895756611588),(1394,267897727153599900899482910248017527917375774766809092),(1396,9150454357554480742416),(1400,13577312605488242499661),(1401,138003139313814),(1402,11806425149670160670752),(1403,508965588745044016),(1404,262472003526792244406432153644),(1405,138550679928897),(1406,968375087236792479),(1407,72845455265533977341075596),(1409,13758783636),(1410,2150190453584401461496005454520324),(1411,1010196854899879905402200621122),(1413,14094344349),(1414,9150589481488032718968),(1415,1117010917370093688),(1416,118211594543263),(1417,136350046027831),(1418,13134644792564009197636),(1419,5213195835124347337695294567530593),(1420,262470492037476332793661603884),(1421,981897982156210240),(1422,7674638256169058181253),(1423,7121289989799294664864),(1426,16711590057),(1427,208915598811196),(1428,118211594150023),(1429,14020088509750529450013),(1430,100066832949288),(1431,968375087236694163),(1432,136904701305001),(1433,208915598811228),(1434,9150553421901131186296),(1435,963856087936049173),(1440,1603345246199808036),(1442,32039854985043497655394348),(1444,13134604257418583793732),(1445,127556637491333),(1446,13134604255218822127652),(1447,12349530275),(1448,1612345848115683335),(1449,9932816408),(1450,108312969494662),(1451,11363433064927097757716),(1452,968374537145335967),(1453,11363739317949035880468),(1454,9482761497890326970464),(1455,981902929958592674),(1456,33854018585804027250196524),(1458,981902380337037398),(1459,74961592138865116760277112),(1460,196819561537583),(1461,118211594346631),(1462,1482899),(1463,8855419053362740609158),(1464,1121527164602867895),(1465,869296445055221784),(1466,74961333834901890245099640),(1467,2056388),(1468,963862685005815845),(1469,309519165813113352676134363189),(1470,1387137825644027924),(1471,3800335553099242741780),(1472,1153060607929049247),(1473,15503966423),(1474,945861454206631246657212915806),(1475,1085494518219407496),(1476,1117025213370474616),(1477,1008926177124515936),(1478,9150553417501809508407),(1479,136905372786872),(1480,14942340134597927993410),(1481,118209782235295),(1482,1085495069048955046),(1483,1761301),(1484,8228216242957416915008),(1486,950360688592978068),(1487,1080987620258488526),(1489,99515802632220),(1490,6789217068525882196125),(1491,12886196279),(1492,72846082454832482526281868),(1494,13154820243),(1495,107598678076773038102814797),(1496,14429888645),(1501,1884387),(1502,139104932995304),(1503,1153060609606942930),(1504,2515288684753360269625641346121769),(1505,9335137974922450845856),(1506,70126220951332925597876358),(1507,9187519004480523124904),(1508,127557309087877),(1509,105563719991351),(1510,100066161860662),(1511,115154243070420634778779670),(1512,131957436063918),(1513,7895918079571503816727),(1514,126454441230391),(1515,210015110414430),(1516,1049460773397897378),(1517,139104932602040),(1518,123709689569415),(1519,224305472905220),(1520,1116998267214233625),(1521,122060220588179),(1522,13208337187768711651407),(1523,14020088513050138124341),(1524,136905372393641),(1525,1153045213557817503),(1526,9335169517712632119351),(1527,139104932864184),(1528,869283245211238424),(1529,1035950524204638342),(1530,92367097618472),(1532,14429905031),(1533,13135149197371542093892),(1535,127008022913159),(1537,6789217068525479428228),(1538,9187550532977523703905),(1540,55617340012337022381359144),(1542,36876406948852789460844624),(1543,1761476),(1544,1794196),(1545,9445818463007429894320),(1546,118210789040263),(1547,13134604260167631298596),(1548,1720453),(1549,563012080190791721),(1550,13134604260167631298628),(1551,11363757332347545362452),(1552,1286277),(1553,123709018079327),(1554,139104395993293),(1556,139104395993310),(1557,66528037666883),(1558,123709957578897),(1559,1040455773166313638),(1560,132506655146191),(1561,7674566198024459092103),(1562,8818588628804915822788),(1563,14020088509750529499165),(1564,228706539700328),(1565,1153060608667033757),(1566,1153060609606557853),(1568,7261830578286269596025549368918022),(1569,1603420013393150019),(1571,1761413),(1572,14899929286),(1573,119860593524760),(1574,1013430326641557663),(1576,2924853),(1577,262472305979671133941301526556),(1578,140754200436967),(1579,118211594543254),(1580,1153045210336567320),(1581,302092432050332777926875299860),(1582,1859789),(1583,9187347846801680384148),(1584,17181909223),(1585,111225344864161882050388047),(1586,8560050433308336906277),(1587,136905372795105),(1589,136904768757953),(1591,178125984538633),(1592,13909394532861196697679),(1593,140754199961781),(1594,828762947891486855),(1595,1605653),(1596,93091568047714663261249556),(1597,1761485),(1598,15503908959),(1599,1387137825643929605),(1601,123709957972128),(1603,2941237),(1604,139104932602039),(1605,111225344855152482161532969),(1606,68177841807427),(1607,99515802632216),(1608,1720443784515035223),(1609,13960265861),(1610,981897982156128310),(1611,1135026966690889852),(1614,4280153591239049347108),(1615,981897982156013608),(1616,36574286156368385428193288),(1617,136905372475575),(1619,13134604257418516176932),(1620,14020088505352482988085),(1621,20771337599841348607198328976205774877),(1623,309519165997544756919495245870),(1624,6198808639032118452264),(1625,2804215876716876439558),(1626,13134604255219493142564),(1627,9445818463006959730857),(1628,13134644792564008910884),(1629,1013398437381013534),(1630,7121262956101197283358),(1631,886453928013460628651850924038),(1632,815233455163146264),(1633,9445818464106471358633),(1634,1607818055877165076),(1635,8191075032088930541703),(1636,828762948092813447),(1637,8264965591174996852832),(1638,1044962122311065735),(1640,12885352472),(1641,1153054011261837488),(1642,138549069316161),(1643,1783483730246352940),(1645,9150409306713055330424),(1646,55314223014629288371585052),(1648,1139548161390158012),(1649,9150598493085333971064),(1650,122609909473438),(1651,139104932913345),(1652,309517049787010571166800003101),(1653,1657386792527921199),(1654,13577312604388730609711),(1655,74959267587872811111186552),(1656,120410952949910),(1657,262462935513134887124829790214),(1658,15385327715191540777063),(1660,11806208974137992618001),(1661,111225344864159682556985361),(1662,881448370989410186021300510771),(1663,9445872513895646904477),(1664,139104932913377),(1665,13208364209916567142451),(1666,127558852591779),(1669,126039962567258714640031764),(1673,1080987063992262752),(1674,13577366650333440639017),(1676,5829873724570430832665),(1677,139104060399804),(1678,227057339318366),(1679,33551491928950896100646956),(1680,7748182557097831983063236356874284),(1681,1013423726283374737),(1682,34156213174227390322515988),(1683,65894242622850078675615876),(1684,140752589545631),(1685,1040432131183337622),(1686,8523125425466923597956),(1687,132506654990502),(1688,132506722082952),(1689,136905372786913),(1690,711647910324084761),(1691,864777999537676313),(1693,2150170653798176453410861072367660),(1694,138000991568022),(1695,136354877866083),(1696,139104932995303),(1698,92367097765912),(1699,13909408048054568132653),(1700,1153045214363123871),(1701,1139534413735321624),(1702,1035951067718557792),(1703,126451958226968),(1704,124809201172684),(1705,116010826260646),(1706,4612194981814156566564),(1707,9150233644879728287753),(1708,2535563673064669834444415701450756),(1709,1819512527936528437),(1710,6247244621162717361810113422327814),(1711,1040432681274474631),(1713,1153060608935682252),(1715,945854888264482948),(1717,1794244),(1718,132506252222624),(1719,563012082741264425),(1720,140752589668557),(1721,10603733016),(1722,1044949476048167047),(1723,136904298733751),(1724,101167217836180),(1726,101167217795100),(1728,140752589668559),(1729,810733704968315012),(1730,9445872508948314439842),(1731,13135149197371474518052),(1732,896316943107276935),(1733,1008892084880941089),(1734,67706413686994432560988225),(1735,49187399129987718660769329979488239625),(1736,6004321182859828938082193601011748),(1738,1040432681274720391),(1739,140754468503740),(1740,11363757328497979400217),(1741,14429741121),(1744,1720437186975457367),(1745,1139509668617052184),(1746,1080990362527146008),(1747,65894242622850079749456006),(1748,563012079385387037),(1749,9335174010317412245661),(1750,77380587052830297287893012),(1751,136904768413877),(1752,864771401797632031),(1754,136904298733737),(1755,17181909161),(1756,1044949473967538311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80a1b8c49d0ba5 0x80e3d280b90bde 0x247a2e9c0f90079 0x20222f7c8e51836) (w 0x35c445461789a2 0x163c56447c98692 0x263a425c297007a 0xdc441c487d8c7a)) (q (w 0x239c40b818906e3 0xc5404489130632 0x22442589129117 0x212e01e8c1b1256) (w 0x222c425834906e1 0x306c49580891226 0xc5418c803d11ce 0x1acc10188a50f4a))) (q (q (w 0xe601c80b90516 0x21a45b8860d1059 0x220401c85950cae 0x272c25740b991a6) (w 0x6441a583a30e56 0x28e424f881716ba 0x2e2c14a85f91406 0x11e424784830fea)) (q (w 0x2f9c2ed870e8407 0x1cac3e8886b14a2 0x6244e586c3051a 0xd2c32780d710ba) (w 0xf6435f428b8cc6 0x10021b8c6e30f5a 0x1cac4e582df01a2 0x1cb41b887f519f2)))) (q (q (q (w 0xe3c42b828b1072 0x28e440b8b5d0696 0x16542fc82031406 0x248c47c88d30072) (w 0x2e605c89130392 0x2e4473831908e1 0x234a05cc8d30072 0x2e605c88a51662)) (q (w 0x2e401e85951b5d 0x1654633803911a6 0x3e440640b98072 0x11e42418c948407) (w 0x226c10183248517 0xf5464a8d2f043e 0x2e4145882d170e 0x165432e85f904b2))) (q (q (w 0x2e0c2e788d10072 0x23442fc82591196 0x80e05c82a90072 0x7ec207860d0af5) (w 0x20c182428b80e6 0xe2041c2030172 0xf5c41642a998aa 0x30c458d860d0ee6)) (q (w 0x18f42518c0507f2 0xaa434f80b90b2a 0x80c1f68a6b0072 0x1974041857a860b) (w 0x2dac3b98bc90c1a 0x16541f68a6b060a 0xe4154869f0406 0xaa434f80b91442))))) (q (q (q (q (w 0x17445c740838072 0x20e01c82030106 0x80a182cdaf0079 0x21a458b42dd85ba) (w 0x12d41f68bff036e 0x197418d82a90172 0x6de10180390b2a 0x1e84666863f15a1)) (q (w 0x1c5c41b872d1842 0x20545bc838f10aa 0xaa434880b9123e 0xc6c16e803d0106) (w 0x80c01c85950cba 0x134405c41b7836e 0x30841e74319836e 0x2004602847f0e5a))) (q (q (w 0x25ec3b285db0fc2 0x257439587d117ae 0x13fc38689cb0d86 0x197418d8809036e) (w 0x208c1c788030696 0xf404182a90d22 0xe42ca80b905ba 0xb7a05cc3190406)) (q (w 0x208c1a580b918ee 0x72404182a90d22 0x197418d83191012 0xf410180390b2a) (w 0x59c3d541b785ba 0xb0c56881b707b2 0x2e416f8a8501a2 0x7241c7834b1006)))) (q (q (q (w 0xc6c18c88231012 0x165416e803d0cba 0xe415486910406 0x223425640398106) (w 0x2e62ca8ab68107 0x7245be8c511971 0x6de1a58c1e82cf 0x10342bd8a2f081d)) (q (w 0xfc403981fb0407 0x173435342a98aea 0xe2c01c42dd98c2 0x83432889910633) (w 0xe8407381e086e3 0xdc426643cf9382 0x99e19b826686e3 0x11c62cd8c6b102d))) (q (q (w 0x11c62388319101d 0x18a42a6895d1709 0x3445be8a610e1a 0xb1425584ad07a2) (w 0x195a23fc1c90072 0x128e2cd880f0d2a 0x127427d858f08fd 0x166c1b888091706)) (q (w 0xc7c01e847104b2 0x11fa257c80f0f4a 0x32442ed8c050c7a 0x16fc41a82a30fae) (w 0x11fe27f859b0b1e 0xc7c01e84af102a 0x96425188230f4a 0x11c41b88809101e)))))) (q (q (q (q (q (w 0x16fc525870286e3 0x128e35c803c88e3 0xdc2257ca931551 0x15dc64543718632) (w 0x2f1a266c5bf0b1e 0x15de01c82fd10fa 0x165624084771635 0x14641b6801d0225)) (q (w 0x2e0c56683f318ba 0xbf45e3849d0aee 0x2f4a1f9c59b0072 0x1b6c094857781fa) (w 0x15ec2ed8bd70fbe 0x313403180531a6e 0xfc43718019081e 0x2db4256879501a2))) (q (q (w 0x265427d85390a7a 0x14fc0b8453992ca 0x16c0298059081e 0x192c2ab453d87e2) (w 0x227447785bf0b1e 0x34522e7c4670716 0x227447787ef0532 0x174636b879f0716)) (q (w 0x1ace09480fd13ed 0x103c0b980630ba2 0x176c2e785430dc6 0x3445d3853d0af6) (w 0x35ac2a684ad07a2 0x26541f880190486 0x2340ec83f30a72 0x197418f8d331a02)))) (q (q (q (w 0xdc401e859b18c2 0x259469988cf0072 0x25445994539807a 0x34cc467453d8fae) (w 0x3440b986b28a9b 0x118c2e884ad0a86 0x1b8c029857b0bb6 0xfa420780630a9a)) (q (w 0xdc44b2853908ee 0x3404046865d063e 0xfcc01c859b1a66 0xf321f9c03d03b2) (w 0x166c257840101d6 0x369a200c4a10c7a 0x14e6240847717ba 0xfcc24f84a10802))) (q (q (w 0xfce01e8d330376 0x249a200c7870ac1 0x2a4c206454d9166 0x4c69345cf87e2) (w 0x1eb426887a08ba3 0x1ae626883708d67 0x239a35fccb11161 0x166c32e831f0632)) (q (w 0x14402d82028daf 0x1b8e1c788568407 0x7641b8837b1139 0xdee2cd865d063e) (w 0x2cb41b886b901f1 0x76401c82fd06f6 0x3e601e83f30dae 0x2e720ecc29714a1))))) (q (q (q (q (w 0xdee4b280eb13fe 0x20da1f9c6bf1139 0x2dba35cc8e5069e 0xd7235fc01d0032) (w 0x33a4599435d834e 0x19f236bc66310ea 0x3a401e470389da 0x174600c85d081d3)) (q (w 0x213c11189951731 0x27dc24e8319072e 0xb5c153803919ce 0x3e46a081bb06e2) (w 0x20b626889f68e1f 0x20b4425c38b11cd 0xdc401c83ed10fb 0x1834207488b8172))) (q (q (w 0x222c2d88579043e 0xe417e80b9064a 0x197463080f905ae 0x166c121488b8b36) (w 0x1c3c353488d9116 0x59c0688c10911f 0xb142b088a50b1e 0x22ce387803901f2)) (q (w 0x233e1cb84d110a9 0xdc406180c502d6 0x29d414084ad0072 0xecc1d488b3180a) (w 0x22341f6888f0b9a 0xe407c83d11116 0x31842cd865d06e2 0x12aa1d4c01d094e)))) (q (q (q (w 0xea600e83a9094e 0xf2c253c49f1831 0x6ec35f824307e2 0x90e1d4859b0172) (w 0xfc435984a70025 0x129e1b883a907da 0x7ec10f8b4b1a59 0xc942538d050af2)) (q (w 0xe417e83a90486 0x166c32e80f905ae 0x116c2578bc48487 0xfa435385b10b9a) (w 0xbf463082431862 0x90e2cd870f0072 0x218a1d4c39710ad 0xe428e845b872e))) (q (q (w 0x116a253c4c50e1e 0xe42538c971622 0x44a22dc3ed0e1e 0x109458882030106) (w 0x263c2cd803905fa 0x163c0b3408387da 0x173412c884902cf 0x3441e88319109e)) (q (w 0x14744e08c0f072e 0x131422d80831aa2 0xe407c82c507da 0x22a416740838c7a) (w 0xc042be8b7d048e 0x1c7c36189510b7e 0x9b412c87df0fae 0x2f4435382dd17ae))))))) (q (q (q (q (q (q (w 0x103c2bd860d0bb6 0x158c077805100b6 0x166c3878039058a 0x13ec1f8804118c2) (w 0x90c31e84ad01a2 0xa040b5426d81f2 0x183a125c3b30496 0x92c19286a700e6)) (q (w 0x1f7c36182e50382 0xbf42bd85db17ae 0x166c38782c505ae 0xe41f880f90c9a) (w 0xc941d9816a8497 0xb0412581fb00b2 0xe407c82d705fa 0x12b4068826d09f6))) (q (q (w 0x1974630863d09ca 0x90c6a880830b36 0xc9414586a68497 0x5c4467426d87e2) (w 0xfc42bd85f50502 0x215423f88488503 0x1641cb81710517 0x9641d988b30502)) (q (w 0xbf413680b90b9a 0x166c32e870f0072 0x35ac1e8808318c2 0x3e416b8d5106e2) (w 0x359a02cc24b0486 0x92c02c81171312 0xb5c17e8015001a 0x18f431b803901f2)))) (q (q (q (w 0x1661218d510106 0x306427580c50791 0x21f401c40b98956 0x11fc41b424b86e2) (w 0x3e416289ef1056 0x9b633183710072 0x2294140cda91071 0x9642e680f904da)) (q (w 0x15d412180830496 0x20c02c824b04b2 0xe5c14540598486 0x20c07c80390752) (w 0x35d42bd424b8486 0x2840b8846308b2 0x1a9c2e683b30496 0x1c3c2fc85750406))) (q (q (w 0x10942cd865d18c2 0x14ea145c05907d2 0x15341f48d2f08f2 0xe417e8259064a) (w 0x197407c82d706e2 0x16412180830b36 0xb042fc87ae8583 0x23ec12542dd8e1e)) (q (w 0x31416e85cd0766 0x12b460c80ed0186 0xb5c02c82c10516 0x1974630863d01f2) (w 0x20c200859b0486 0x16638783710486 0x15841b88c7b0f0d 0x139a041c0590e1e))))) (q (q (q (q (w 0xe2062cc2f043e 0x1e940628371105a 0x162062c0590b9a 0x212c062863d132a) (w 0x2932062c5cd0072 0x3e416b803905fa 0x173a10fc0c50b36 0xf5425585750c7a)) (q (w 0x166c07c82810487 0x314452808300b2 0x9b210fc21f04b2 0x31402c859b0486) (w 0x31ec041821f04b2 0xbf40628a4d00b2 0x166c01c80f905ae 0x15ec2dd85f480b3))) (q (q (w 0xfc40fd8073084a 0x20e61085750552 0xd5436187d110e9 0x23bc041883112da) (w 0x1e941928d33058a 0x3e416b803905fa 0x2342cd866306e2 0x2c9a041c70f00b2)) (q (w 0xe2c04140c592a2 0xe602c86150072 0x1660da84310c15 0x193433d897f183d) (w 0xf2041c0d706aa 0x1f9446d40f98642 0x90e4af8b26843f 0x2f9436b424b8f3a)))) (q (q (q (w 0xe5460689510f16 0x153c2df87d70fb2 0x23ac418879d0b02 0x198c17e80cd11d2) (w 0xd2c592803c84db 0x169c1c5821e8503 0x7aa10fc25911de 0x2352145c04d04de)) (q (w 0xe44d5831b0496 0xaa6046821f09f6 0xaa2160cac71019 0x290a140c08d0502) (w 0x91c0d98aa70516 0xf42df8581066e 0x1f646d789510f16 0x198c2ee879d0fae))) (q (q (w 0x36d447488eb1196 0x83401c82810b4e 0xa0610f808d09f6 0x307412381cf0095) (w 0x16fc60b8395181a 0x198c19b864d0efe 0x16043ce87d712a2 0x87c04684fb0097)) (q (w 0x23ac01c88e90502 0x28d401e421f9b6a 0xa041c585a7043e 0x87c3498db6843f) (w 0xf442ab41438286 0x91e1c889b4843f 0x36d44078ac71421 0xa2e34e897c8503)))))) (q (q (q (q (q (w 0xaa62a7858116f5 0xb8a16ec6930881 0x20a18cc9cb0c9e 0x6ec11143718b7e) (w 0xdc441843b398ce 0xd6a1b8c8cb11de 0x29c41bf835b87c2 0x235c46d867515be)) (q (w 0x19d446a88d11586 0x36d410680390716 0x1e7c0ee824687d3 0x1f2c3e68bcf0f02) (w 0xf41ca83210dae 0x153c2c0850b0a0a 0xdc407e85dd0c96 0x232c477883104da))) (q (q (w 0xfa447488eb11ca 0xecc56380cd0072 0x91e6da86630b4e 0x16542ab83d11ad5) (w 0xe5c32c854308ce 0x192c2df854f0b02 0x23a446588ef0bba 0x3552136c1490072)) (q (w 0x2354538837f18ca 0x9b41a5838b11b6 0x1e540398b25007a 0xe41238c210742) (w 0x169c56382811b6a 0x91e2d38c670286 0x35c46c0897d0d7d 0x91c2b0869305ba)))) (q (q (q (w 0x14da0a1c1430a56 0x4343b942478306 0x11b427e426d820e 0x1604520896b0f8a) (w 0x198c2a785dd0b7e 0x14bc4d481928643 0x1e744df832109e2 0x16fc33185810a9e)) (q (w 0x73453e41938bba 0x12b2190c2930b86 0xf21b8c66d084e 0xc7c01e436b86d6) (w 0xcce1998672863f 0x327a1d9c7890365 0x68c5f58d491506 0xe5c42443e98d42))) (q (q (w 0xfa66bb889b07d2 0x2c52200c41f1ac5 0x303c1e884278b02 0x1f5c3bf8039114e) (w 0x192c29e81928863 0x192c21881928883 0x22a444f84d11146 0xfa44528039114e)) (q (w 0x64e404898d115a 0x327c1cb8b111091 0x263424e8c7b0802 0x22c434a8c891136) (w 0x185c45241938326 0x64e0c988a307d2 0xf21f4c4d51011 0x2fd4451443195a6))))) (q (q (q (q (w 0xfa61f488a488b7 0x1c9a23fc9930079 0xdbc04944a7968a 0x107c0cd8a3f02ae) (w 0x55e22583e28127 0x3a21b7c7210079 0x227433a83f30696 0x177401c88a6895f)) (q (w 0x1af2273c8ad0d4a 0x31ec3f844eb8c9a 0xe3c42444fd9012 0x315c64f851d0a77) (w 0x12740c9889d140a 0x21240878b2c8af3 0x64c44e8579071e 0x28a401e44fd89fa))) (q (q (w 0x202427e87f08af3 0x1e744af876489fb 0x166e511803c8b2b 0x228c2698a03115d) (w 0x22741c788490a66 0x24fa2d8c1930d3a 0x35c4f445bb829e 0xdd401e45c38312)) (q (w 0x74e0e9803c86eb 0xf216ac2d705a9 0xbdc01e42f385e6 0x17364a5803c85ef) (w 0xf217ac2f50079 0xda401e4315862a 0xbe617c803c86d3 0x3b217dc2fb0079)))) (q (q (q (w 0x39401e40ed85ae 0x37e06f803c81cb 0xf2071c0e30079 0x3ac01e42ef85de) (w 0xbc6178803c81d7 0xf218ec31d0079 0xc4c01e41d583aa 0xb2e165803c8627)) (q (w 0xcaa166c2cd0079 0xb5c192432b85ae 0xc9e16b8326864b 0xf20edc2d703b5) (w 0x1bd401e45cf942e 0xd8e1b1803c8c1b 0xf22b8c5710079 0xd9401e460f944a))) (q (q (w 0x1856585803c86cb 0xf230bcb1f0079 0x2e8c01e4637974a 0x67e0cf803c8c7b) (w 0xf232ccabd0079 0x21fc01e46b397b2 0x1bd662f803c8d7b 0xf2387c9bb0079)) (q (w 0xddc01e47219762 0x1c9e544803c86ef 0xf226fc4df0079 0x2dcc01e477391c6) (w 0x1e96660803c8f0f 0x2462153c2d7054d 0x275401e47af85ae 0x4e616b8138905b)))))))) (q (q (q (q (q (q (q (w 0x368a425cacb0079 0x361401e487585ae 0x46608c803c90fb 0xf243fcc730079) (w 0xb5c044488b9afa 0x223616b8d828113 0xf21bcc3790079 0x300c01e488f96da)) (q (w 0x233e5d6803c9167 0x242246cc9b30079 0x323c01e48e385ae 0xb5e16b89ce91db) (w 0xf247dcaa10079 0x2e7401e46f98df2 0x58e0b1803c9213 0xf244cc8990079))) (q (q (w 0x144c01e44e389c6 0xdee1bd803c8a27 0x278a01ecd790079 0x118248cc54f0bba) (w 0x1e82230c50f0a12 0x16aa49fc10b020a 0x16ae1628301072a 0x28b44a0c2c516f9)) (q (w 0xc8c451831f073a 0x1a2c2de893c9297 0x228c1ce8a2d063e 0x1a5401c89150646) (w 0x1ac2d5494d86e6 0x16ae10882130522 0x28b418f82c50659 0x245419188a3073a)))) (q (q (q (w 0x2cdc4a5432d8072 0x16aa4a5c31f129a 0x1c4c37b82590b12 0xcb41c881c91296) (w 0x78c18f88f5122e 0xc8c451839d145a 0x962196c039122a 0x1e0c196891f040a)) (q (w 0xc8c451831f0e26 0x71a2d5c039122a 0x178419c41c781b2 0x245c0788a990e02) (w 0x245412c89d711ea 0xc8c45181c70072 0xcb448f864d12ce 0x28b418f82c50b56))) (q (q (w 0xe448a88bd073a 0x228c1ce8a2d063e 0xc7c1918b790646 0x16ae33189ee865b) (w 0x16da2f0c32d0cb5 0x1814113832f04e2 0x1ed44a887b718e2 0x25745eb87bb0f3e)) (q (w 0x191432984970f66 0xe6437f432f8cc6 0x142428785110726 0x143e12086788a13) (w 0x144657a84eb0e55 0x13aa2dbcc511b31 0x2e7a32dc67507e6 0xcfc2ce46f788ee))))) (q (q (q (q (w 0xd4c0e68d548b3b 0x1c4e268891c8dff 0x1d924a5c05114d9 0x24424a6c4f312a6) (w 0x25442aa49119842 0x83a2aac64d1396 0x38420e420f87b2 0x30640f049539842)) (q (w 0x3064486495f8146 0x2dac4af8d77093a 0x31ec11e495f893a 0x257e4af823d8036) (w 0x14cc6238db110a5 0x8f44af849d16d6 0x257e60c888c847b 0x44c1e284530991))) (q (q (w 0x1274089c55b06da 0x72229cc7b047a 0x31ec0618961078a 0xdf46cd8898878b) (w 0x151c39087270f2a 0x151e28c8c49093a 0x114c2a38c1901d9 0x291a1e2c49d078a)) (q (w 0xdb408987950916 0x12741e28c2101c2 0x12742568c7b047a 0x1a8c15a8cb68227) (w 0x353c4f88822847b 0x8c611888ee86db 0x237a1e2c14f1045 0x24ac431891f0a66)))) (q (q (q (w 0x213c299860688a7 0x44c4684547801e 0x2e4a2a3c5470ab7 0x244c42b88d31102) (w 0xf12229c4530a8e 0xe54229854789a6 0x239a229c38d0732 0x70c51d46078226)) (q (w 0x234420189f68387 0x2052201c5a70fca 0xe2c468432d865a 0xcb447283050e4f) (w 0x17bc48d47e58cba 0x262a44cc6930d3a 0x12ac06886391292 0x34f434449618966))) (q (q (w 0xf64356893f0676 0x21542de896107a2 0x5041c78a7d03ba 0x193c14b85ef0bba) (w 0xe448a858516f2 0x22644898195064a 0x239432b87e51146 0x17be40a865d065a)) (q (w 0x1e8430c82691865 0x6644f18b1d0bb6 0xa143f98745091e 0xe8c67c842d137e) (w 0x1cac3c487d70e5a 0x1c5c42a8517106e 0x247c331838f0696 0x6542f7891b0d22)))))) (q (q (q (q (q (w 0x239448b8815064a 0x24542c28b790a9e 0x228c44c89130072 0x195c32e832d0fca) (w 0xd2c345891e84d3 0x20a465a442d8676 0x160c3238559134e 0x121c5b245ef8a9e)) (q (w 0x121e0d18d4917d6 0x121c348c39710a9 0x96448e84d51226 0x462243c8d11236) (w 0x18b433d41198346 0x186e30d89128fcb 0x20a600c84791191 0x20a6414848300a9))) (q (q (w 0x1116222857711a1 0x15de250849f0ba1 0x150a02ec05d1b11 0x1fa423385d18342) (w 0x116e089845a9133 0x23264d185770959 0x31e21f4c45b07d1 0xe3c44e445b8c92)) (q (w 0x21241f488af0326 0x13f408988a49093 0x4d24b0c3e9115e 0x53436f82e30182) (w 0x8a443583851b42 0x1f3c43d87d70da2 0x227444f88a90cb6 0x17744b088a30326)))) (q (q (q (w 0xfa44578039114e 0x340a060c64d1056 0x1e2c1d182e30c02 0x1f6439986c30aaa) (w 0xf7452f87df0fae 0x19342ee86630a16 0x35c0608165026b 0xe2c44d83050c9a)) (q (w 0x227c454882b0312 0x25844518193113a 0xfa44578039114e 0x280461683fc8183) (w 0xfa44578193113a 0x368462941658cc6 0x22a40b285c50486 0x4d40a4852b113e))) (q (q (w 0x64c44e89611146 0xfa44578039114e 0x21ac3e8833687fb 0x180632686630d86) (w 0xe340b28da1195d 0xb8c27582c70fae 0x1804326813507fa 0x228c01c88a70bba)) (q (w 0x22bc0c9889d12c2 0x4d6454889f07d2 0x219c2568c110a71 0x30b43f441658742) (w 0x59406881350322 0x150c0c9889d060a 0x22bc0ae80c1033a 0x64c44e8b2d07d2))))) (q (q (q (q (w 0x30640483e9115e 0x22bc0c98b2d1139 0xdec604413587d2 0xfa44578315007a) (w 0x2264301403d8596 0x1f34399879f0856 0x32bc33d88090fa2 0xe146d0850b071a)) (q (w 0x64c44e889f14be 0x177433189611146 0xfa44578039114e 0x15fc09a803d0c9a) (w 0x22ba01ec2430182 0x22ba060c3e90516 0xf445683e9110a 0x185429c8542807b))) (q (q (w 0xd2c60883a1033a 0x219c01e84af07e6 0xfa44578193113a 0x1bdc2a0403d8cea) (w 0x23434982dd0182 0x21241f488af007a 0x3064b087f0807b 0xf6404803d114a)) (q (w 0xf32060c0c11011 0x26545f984a11926 0x34a40ce8c9f05ae 0xf44b0803910ce) (w 0xfa445786930a96 0xc5420086f70a76 0x22945f7869306ce 0x64c44e81350182)))) (q (q (q (w 0x3062fc83e9115e 0x22bc0608a391159 0x16c445640c187d2 0x4d443f834b0496) (w 0x227401c88a71012 0x22c401e84fb0326 0x22bc06084fd114a 0x12bc525413587d2)) (q (w 0x1dfc456824b084e 0x64c2738bd70fae 0x13f445281350d3a 0x304458803d09f6) (w 0xfa44578039114e 0xb8412b8604807b 0x7aa060c3470526 0xcf4249404d809a))) (q (q (w 0x214072815a826b 0x286050806082cb 0x19843148bfb0d11 0x19d438e8bec8327) (w 0x34a434841eb8d36 0x44c0f5814f16ca 0x365c1ea870f0cda 0x330a0f5c69b038a)) (q (w 0x23fc3424243856a 0x16f41db8221154a 0x117c0a1852b0d16 0x19bc4d0839d0226) (w 0x18e425583d10376 0x3604231824310f2 0x1c6a110c69b0836 0xa0c0ee83010632))))))) (q (q (q (q (q (q (w 0x2684110833b157e 0x228443c80d10cde 0x119420d81eb058a 0x44c17e8d29088a) (w 0x118c12181bb1a96 0x152a110c69b1b02 0x1a6c20086f70be6 0x2afc13f813884af)) (q (w 0x3b4343801b074e 0x15dc107866d095a 0x8f415a82430a52 0x29a44d28c250b4a) (w 0x95c4be837d0916 0x7ac089869b0442 0xa9c45e89328273 0x9642438445029e))) (q (q (w 0x1a6c17e85f906fa 0xf40f581131a96 0x22ac3f1420f8272 0x72468586f3072e) (w 0x1f4207857f0443 0x6a40d58c9305ae 0x157c69480d108be 0x95c4508d8108ee)) (q (w 0x1a6c1ce820f0462 0xf40f581131a96 0x146c2a441398272 0x83e3388bde83d7) (w 0x15742ac80250b82 0x8f60d781b2804b 0x125c1c2838d15f1 0x1ecc4ae85dd0f3a)))) (q (q (q (w 0x198c3da89511066 0x13340ce88168487 0x137c01b803d02b6 0x167440080e905f2) (w 0x2c9c3b68ced0676 0x1e7c1c788030b7e 0x194c3da87bb12a2 0x206c40885f913a6)) (q (w 0xde32282cb101e 0xf4377839f1b21 0xbe426f87010382 0xb2c17e833b067e) (w 0x254435587bf0df6 0x198c32286530f6a 0x105c26784f884af 0x8a457c875b125e))) (q (q (w 0x27c43db85c9070a 0x20440a480e904ae 0x254435585631036 0x1ecc4ae86630f6a) (w 0x95e40786450ca6 0x9fe4d18c4d1895 0x6343f084910342 0x2b44225803d11da)) (q (w 0x8a440b87471096 0x27c427984ef09ea 0x204412b8801069e 0x1ccc40f82cb1036) (w 0x1ed44a886ab0f7e 0x194c1c788030cc6 0x203c1c6880f0c8a 0x95c4258d4484af))))) (q (q (q (q (w 0x77c2ce873e84af 0xe7c10b821118de 0x70401e8cb504b6 0x200407482f909be) (w 0xb2c40d833b069e 0x1dfc3df86fb0cc6 0x9fa108c7b512a2 0x200424580e913be)) (q (w 0x34840b084ef102e 0x5cc1c28af917ae 0x200c40d88110746 0x198c407838d071e) (w 0x2c7454f87aa84ff 0x308a145c72d0332 0x13bc40b8d210342 0x123c145880109e6))) (q (q (w 0x5a2145c6631022 0x5a633184ef070a 0x20043968cc90f55 0xf418988f702d2) (w 0xa1414587e1052a 0x1edc1c685c904fe 0xe3c401821106da 0x1ecc399890f12ba)) (q (w 0x153c32987bf0f6a 0x203c40d88111a9e 0x207c40c88230c8a 0x208c01b882304ae) (w 0x23b44e04037829e 0x20545fc8037102a 0x133c4104169806e 0x95e160803c8423)))) (q (q (q (w 0x205213fc5631a9d 0x13e2145c03706de 0x33ea153c7070ede 0xb0640f87e1156a) (w 0xb7616280d708b5 0xc6601e85a31779 0x17821a3c98d11c9 0x23421b6c8150d2a)) (q (w 0x2dfa1f4c139001e 0x8457180d307a6 0xc34183893f0586 0x77c2e086af0e6e) (w 0x50453e885503ba 0x17741c783850642 0x193c14b88f5122e 0xe448a85d316f2))) (q (q (w 0x205451c891b007a 0x262a1f9c36d11ca 0x29f406885bd13ca 0x2de432a864f1142) (w 0xe448a85dd04d2 0x28e448d803d052e 0xdb44728815032a 0x3492134c3f3062a)) (q (w 0xa5c01c89150bba 0xf41b688e51236 0x244c51c836701a2 0x10b44c543f384d2) (w 0xd9c06883f30b7a 0xdb44728a391236 0x9a44898693007a 0x244c18a8bee87e7)))))) (q (q (q (q (q (w 0x1afa1f9c3f304d2 0x21540f5840106ba 0x6240be87f3106e 0x1a4c1f981730322) (w 0x239440a82691226 0x27da0f5ca3906da 0x7ae0f588d106da 0x15e43ca81050229)) (q (w 0x100c0f541158cb2 0x9a61f489f683d7 0x8d401e435d91a2 0xdb62858b44846b) (w 0xfce3268a3305cd 0xa0614088350079 0xff61aa84f30cfd 0x2e2a201c9b914d9))) (q (q (w 0x2d7a20dc51f0a3a 0xfbc24e8c7b06e2 0x5b404c8cee86e3 0x271c343442d82e2) (w 0x1b040f78ca0888b 0x32820f7c6490392 0xe448a445f9b1e 0xc1c0f8836288ef)) (q (w 0x121e18982cb169e 0x12be1658a1f0861 0x200a266c4d310a9 0x20020bcc18902f2) (w 0x205a0bcc1791a32 0x6160c2885702fa 0x20da26fca9d1b15 0x5f414544e789a6)))) (q (q (q (w 0xdbc266428b873a 0xa2e1458803099b 0x2c201bc0371029 0x42c28940b180a6) (w 0x3a444582f70b9a 0xa2e14581490596 0x13e63f081950fe9 0x65e0c88197102d)) (q (w 0x208227ec5791251 0xa2c27e81950af2 0xcc057830689fb 0xbd417b808506c6) (w 0x201c3d287ab010b 0x212057c1490596 0x6544408ccb01ca 0x13f40858105015e))) (q (q (w 0xb2c0c2819709f2 0x1234017408582e6 0x1e52057c09b005f 0x9e40578cdb133e) (w 0xb2c18381050216 0x65e1658636830b 0x65c0dd899f1125 0x5f44234185830a)) (q (w 0x5f44104197900e 0x3a417a44f990c2 0x30c45944fd8596 0x9f401782cb10a6) (w 0x1964183848704f2 0xb2c0be84fd06c6 0x2140c284f9032e 0x207a017c28b02e6))))) (q (q (q (q (w 0xbc6b94197933e 0x5cc1458085030a 0x77453d8196805f 0x58c01e8307052a) (w 0x1e9441687ab011a 0x2064401810b020a 0x20843f080390302 0x21414581490596)) (q (w 0x267c3fd4163805e 0xcec18381dd14e2 0x1fdc3068431011a 0x42c08280390f62) (w 0x58c0c88d350ffa 0x21414582cb005e 0x624410402f8b9a 0x14cc01b40859082))) (q (q (w 0x5e408585cc806f 0x18f435e4163805e 0x7a0c0c2cb041a 0x7e2e6810511ee) (w 0x5e400f81810079 0xdc017818902c6 0xbc26f8179073a 0xe45f784ae803f)) (q (w 0x173408287ab11ee 0x58c26f8179073a 0x606017801f010a 0x337401c839d095d) (w 0x6245f781430b9a 0x58c00f80850302 0x7e017817909be 0x23fa017c53309bd)))) (q (q (q (w 0x50e32285c904b6 0x2140c4802f09cd 0x21401b801f062a 0x7c18a839d09be) (w 0xe740b48820805f 0x1dca01bc01f062a 0x58e01783790d2e 0x5920b4c36f005d)) (q (w 0x6062168a0d06ea 0xd8c0b280b11219 0x604671808715fe 0x336c24882cb061e) (w 0x21c67140b182ca 0xd8c0a9809b1752 0x37c0ac41818922 0x60405880df826e))) (q (q (w 0x3a40ac40b18ffa 0x42c69180188303 0xf241e684b0830b 0x3a40ad8087030a) (w 0x37c0b281810276 0x741e6864281bf 0x21c00c8d510666 0x2ea4057851b0a2a)) (q (w 0xd8c15581530136 0x58c06f84910596 0x1fca043c173005e 0x5cc058808709a6) (w 0x644017801f062a 0x224a043c169006e 0xc540b48087094a 0x24ca043c037003e))))))))) (q (q (q (q (q (q (q (q (w 0x26e4a189471ade 0x58c3528a5d005d 0x21c00f8315073a 0x1afc07489a2815f) (w 0xbc0b985450a2a 0x21c1ce81630d4a 0x322a058c01f062a 0x2c428d8aa30b7e)) (q (w 0x191432987bb0f3e 0x1ff43fd87ff0b26 0x58c04386a5015e 0xc4c01e8315073a) (w 0x21e01b8191003e 0x52426984e31225 0x7c18a8929005e 0xbe01b8195010e))) (q (q (w 0xdc0be84cd02f1 0x7c18a802f09f2 0xbe25a85d2803f 0xbc01bcac70079) (w 0x44c42b84d510c2 0x2fbc2688856805f 0x21540a78861062a 0x1312017c863005e)) (q (w 0x1eb2043c49d06e2 0x24343d584d50226 0x21b2057c7951472 0xb1445e8b7f0236) (w 0x2c62e9864b0392 0x37e00781390f4d 0x1e8426988851125 0x1e541e488070226)))) (q (q (q (w 0x54e51c88928237 0x58e08d84d50f59 0x195c34f838b10e5 0x1e545f485a30f4e) (w 0xc0c14341658792 0xfcc35682df0592 0x19ac4b3819512d2 0x328c37d86c310e6)) (q (w 0x22e40e4886f0f0a 0x59401e85d30162 0xefc3b387950c96 0x1ea408d87ad07a2) (w 0x58c449849d0072 0x225a058c3c90f42 0x224c3ca80b11472 0xf2058c3c902c6))) (q (q (w 0x1ea4058858502ca 0xf240b188930072 0xf22058c3c9100e 0x1eb405884d1100e) (w 0x13443d640b18236 0x1e544e681528237 0x922057c779015e 0x37c3d681e104b2)) (q (w 0x10a42118c4b0ef2 0xf2057c0af083a 0x122c37b40df8b4a 0x58e28f83f482a7) (w 0x106a0b2c10f127d 0x16042ef41698a32 0x5f60cc8aaa82f3 0xbb20c0c64d12cd))))) (q (q (q (q (w 0x192c35541858342 0x78616588fa832f 0x144a124c5891015 0x2a3401f41b98372) (w 0x31e06480c6807f 0x27ea13cc647121d 0x193c190427d8782 0xa2e1a58554850f)) (q (w 0x11a2011c5850045 0x192c03f42ab8d32 0x64e310819280ff 0x2e202cc5c100b1) (w 0x160448c40b9893e 0xa8e151851685db 0xf215bc64b056d 0xab401e43218b46))) (q (q (w 0x74e0e9803c855b 0xf2150c2a10079 0xad401e42b38566 0xcce2d3803c856b) (w 0xf21b1c5990079 0xc6c01e43758b3e 0xc8e191803c8637 0xf218bc3170079)) (q (w 0xa9401e431d863a 0x1ee03d803c854b 0xf203ac0750079 0x1cc01e406f80de) (w 0x7560ea803c80e7 0xf2189c3130079 0x7cc01e41f183e2 0x7d60fa803c83e7)))) (q (q (q (w 0xf20fdc1fb0079 0x1e401e41f983f2 0x896112803c80f3 0xf20fbc1f70079) (w 0x8b401e40f981f2 0x8ae115803c845b 0xf2119c2330079 0x834103403d845e)) (q (w 0x8261068208840f 0xafa0ebc20d03ad 0x834194422f841a 0xca610685a8857f) (w 0xcaa03ec20d00f9 0x834192432b841a 0xc963c984a6841b 0x8ca1dfc1530811))) (q (q (w 0xefc0df43c1856a 0xf2c3ca80b101be 0x6fe2118429083a 0x303a1dfc9e10b69) (w 0x7c41af40b18162 0x27b418683b506bf 0xf2617e8317021e 0x1e5426988851219)) (q (w 0x46c05887a10f56 0x46e05887a10f56 0x27aa1e5c0f90cb9 0x2cbc08d43cd84e2) (w 0xf02019c033044a 0xc5c1834225862e 0x96451c88f28783 0x361c15543f38462)))))) (q (q (q (q (q (w 0x224c19a8af31266 0xc402880ae8557 0xf44527840b0186 0x7244a382ab1172) (w 0xaae3368c3c815f 0x25ca1fac31d076d 0xe440c441b8bce 0x1f743c78870883b)) (q (w 0x1f442df8ca88847 0x2442214c1b70d86 0x10b624e84ad16d6 0x38408d446991ba) (w 0xa8a073c0e7090f 0x15b428444918b7e 0x17743ce8497072e 0x1ecc4ae87b512a2))) (q (q (w 0x203224fc6630ca6 0x13ec26344a5801e 0x127419a892114be 0x297c27d8086894f) (w 0x21e3f385f90376 0xe5c46988690955 0x6ec24e80871242 0x20e2043c7e70bf2)) (q (w 0x344c329876d1842 0x17e41cb88d31362 0x21c495892311f2 0x21e30d8649094e) (w 0x84c5828cb316f9 0x10e420580630386 0x19ac5058ca707a2 0x1ed437d86c30efe)))) (q (q (q (w 0x191c49188f90f7e 0x194c0e48d4d1242 0x22445e48d4d01be 0x29ac088811b0042) (w 0xea446941bb8c8e 0x129e1c582528387 0x1efc3618b97134d 0x7242c886470ca6)) (q (w 0x2df43168086895f 0x27045c980d110ae 0x1efc36188d31102 0x249c32987b312ba) (w 0x21e2f685910c8e 0x83e2c881cb041d 0x12745b584870965 0x34c16482e4890f))) (q (q (w 0x8ac0fd89208963 0x175c19388ff04be 0xf4460a80730b7a 0x26e425585750d52) (w 0x24ac1d08c7b1842 0xe741a4834b1072 0x244c24e88810ca2 0x1354493833b09a6)) (q (w 0x215c0b484ca864f 0x1c7c12a839701de 0x305446986530f7e 0x248c32481490aea) (w 0x1354269891318f6 0xe5c0b4885684ab 0x306444684cb099b 0x244c63d849d1382))))) (q (q (q (q (w 0x46a26fc4d509a6 0x234c5b58a6b1832 0x244c24e825509be 0xc9c689892709a6) (w 0x15d212ac4d50382 0x12441ba857b03f6 0x176c2ee87b51242 0x23e4324832f0ca6)) (q (w 0x344c26a85bf1246 0x12ca193c4d50bf2 0x1cc03c87ad0186 0x5a40e140c3881a) (w 0x22041ec83d50d02 0x70e24e8755066a 0x14403e80310965 0x102420680c3091e))) (q (q (w 0x165c19a83ed0386 0x134c623891280fb 0x233c3d640c389aa 0x188c5af41c38e42) (w 0x1eb45368bbb05a6 0xf543408869098e 0x12745b5888107b2 0x248c47c88b489bf)) (q (w 0x138c24c8b4489c7 0x351c3a781430836 0x248c47c8663072a 0x17bc0e7895109aa) (w 0xb143d989e103d2 0x1efc361854f0e3e 0x191c32987b50efe 0xd2c28b8c388837)))) (q (q (q (w 0x17ea24cc5910c8e 0x138e2c884910f6a 0x15ea273c3330cb9 0x1ed227cc3f103f6) (w 0x149c15c80d108e2 0xdd41f6816e88e3 0x13f61f7894a82df 0x1b5a1e5c3330795)) (q (w 0x142c41c8a7d0512 0xbcc48980e90382 0x2c9c19d82230dea 0x23e46b7824109f6) (w 0x177418f89231102 0x139c2df86270586 0x13ec6b74509863e 0x197435983330a27))) (q (q (w 0x1f5c25c874e8a73 0x192c331879d047a 0x1e340d944b98a9e 0x14ee25b84bb0c6a) (w 0x153c29c89130972 0x142433188810c96 0x2f6c49544b9863e 0x964473831f0972)) (q (w 0x2ca41d444b991ce 0x142444787ac8a13 0x134c4898721093a 0x132c08387ac8a13) (w 0x137c0e145398bfe 0x142446981c396d6 0x24a42698913093a 0x17e44d844b98972))))))) (q (q (q (q (q (q (w 0xf5426643118622 0xc444698b83181e 0x244c4738721066a 0x248401c892909a6) (w 0x13345c143118972 0x215c3ed8bd68973 0x4245f18cf109f6 0x23e426c80c30f5a)) (q (w 0x153c13c849d16d6 0x25440a187b312ba 0x24846a682b90f6a 0x6ec62b41438cc6) (w 0x22045c58b5f08f2 0xf6c4668b588377 0x2f8c53582d30eea 0x50c0dd80c30f5a))) (q (q (w 0x24ac15c87b313c2 0x353424e8b6b014a 0x153c2fc82591252 0x14e41d441439242) (w 0x11e45e481bb899a 0x37c4408b8b16be 0x50c4698c7b095e 0x17e412c892900fa)) (q (w 0x2d2213cc31111ce 0x1a1c2de833b0fd6 0x35ac33683d10d06 0x6ea1d4c64f159e) (w 0x24ac20d83db0186 0x234c63d82790752 0x1f44908d4d0286 0x239c2fc82591252)))) (q (q (q (w 0x20e203ec49d0622 0x1efc45b86c3103a 0x127c32984cd10ae 0x192425a88f90b0e) (w 0x12e449040c3924e 0x16fc46240c38186 0xfb419388391a26 0x43c6784143924e)) (q (w 0x24842c3849f10ae 0x23e406188d30286 0x192420f8927096a 0x9540b483708187) (w 0x1b0c1cb82e510ae 0x1efc16284af0a4e 0x344c26f82b911a6 0x30c4958b971ad6))) (q (q (w 0x30e20f88810c92 0x50e49589710801 0x5a619983230cb9 0x20d453e83431531) (w 0x6ee32685bf0392 0x24842ee814302d2 0x24a426b80390e86 0xc4447389230186)) (q (w 0x30e03e8927096a 0x5a42ee87430375 0xe4328892109ae 0x24820a1c4b51246) (w 0x20e42ee832707da 0x344c2df88c5065e 0x6ee493892311f2 0x249c0dd81431251))))) (q (q (q (q (w 0x234c07788bc8287 0x32240b4892118ae 0x6ee49588e70072 0x137c4d880790815) (w 0x11641cb88d3010e 0x2c4462b84c510ae 0x2d7c0dd8929093a 0x30c0a18c7b1716)) (q (w 0x239c440849d00fa 0x14ec025407d8622 0xc8c32f89710cc6 0x193c2a788bd0666) (w 0x21e07e82c504b2 0x35bc24884bb0765 0x21c4698c891256 0x96449081690b12))) (q (q (w 0x244c26989290072 0xc44473892300fa 0x93416883c080fb 0x7e411982ad0542) (w 0x1f440b408786ea 0x29cc60a811a8187 0x3ac01d85708287 0x15e41bd8cca8377)) (q (w 0x30c18a838f10ae 0x9e61c588d284ab 0xc4606182d184aa 0x244c13c849d0385) (w 0x205c188892909a6 0xe2c06141c38186 0x127426f84aa8623 0x2c12193c31111a6)))) (q (q (q (w 0xb7c542819701b2 0x1e143c186c30f9a 0xf441ed88b90ad2 0x1fd42478411081e) (w 0x145c395878919f2 0xd2c2a781c90b0a 0x168451c892b0cc6 0x30c0e1892311f2)) (q (w 0x24a401b80391242 0x205c193891309a6 0x2642908a488753 0xcec41e43b38332) (w 0x1bcc378851712ba 0xf4c0928b7e8783 0xf040e58217160a 0x17043578af90e6e))) (q (q (w 0x24ac53e81df0b7a 0x7241438141070a 0x248c47c864f1836 0x30c14b85dd0386) (w 0xdc1d489270b12 0x134c49480391242 0x9e440b83271226 0x39c4e041c38186)) (q (w 0xd601a821481cf 0x30c0e5c7c91071 0x33e428b872a842b 0xe449085890186) (w 0xc9c48984d31252 0x16f40688d248753 0x34f43208689095a 0x215c1d4833b1b1a)))))) (q (q (q (q (q (w 0x14c03887f5071e 0x8541d0811b00a2 0x177406182970386 0x24844958a39124e) (w 0x244c26989290072 0x30840e54053864e 0x30c51c892700a6 0xc9c48984d31252)) (q (w 0xb4406182791256 0x244c26989290186 0xb4c6c64053864e 0x77403880770f5a) (w 0x1bcc67c82130fea 0x16140e485170e56 0xe449081c300c6 0x9541a5838f10ae))) (q (q (w 0x134c494831111a6 0x30c02983271226 0xdc4944053902e 0xc9c489881709a6) (w 0x14e18888d300a6 0x8ca061c5dd0c01 0x1b020e1c1f906c6 0x9d436041cb8b22)) (q (w 0x124a10ac2891a2a 0x308408d42558686 0x34ea168c09904eb 0x17a44b98bd70b6a) (w 0x7342ac43118a9e 0x29941d4c64d0b96 0x106e32683530b96 0x78628081f103c1)))) (q (q (q (w 0xf5c06f80790821 0x37c0fb822487af 0x23c224441180e6 0x64009811a811f) (w 0x3b45814013803a 0x146c009401985a6 0x44437c401d9a92 0x1f8a224c31303ee)) (q (w 0x208a0d3c1a7033a 0x19dc10d4493894a 0x69210dc4ed09e2 0xd7c11941a58566) (w 0xc5c159807b034a 0x416082830e8567 0x3960728aaf05f1 0x28f41a6801f15e9))) (q (q (w 0x46a1afc7bf0e66 0x5c08d449f80e2 0xc9a008c01b0022 0x3c44cd401789aa) (w 0xc9e623811a8037 0x1e420289531119 0xcd420684090406 0x80e00883d507da)) (q (w 0x15b2202c4d90025 0x43c401440d8716 0xab41508183007e 0x20340d283b50fc2) (w 0x60e4078173130e 0xc3a0d2c1f1157d 0x12408144a58586 0x40e21689dc8093))))) (q (q (q (q (w 0x91405e43198632 0x1afc38882d5047e 0xfbc5dd840f08b2 0x13f463d80370666) (w 0xe411180e70742 0x2f600881030632 0x3064586837116e9 0xe3c430824598f6)) (q (w 0x24ca16ac011093a 0x2eec06343198b02 0x3b462b8c7b0026 0x236a063c49d111a) (w 0x306406343718716 0xfbe01c849d1382 0x46a05ec0bd05aa 0x23745b582d58e5a))) (q (q (w 0xe3c4308c210716 0x251c24e84f31082 0xa415e44af817a 0xe040db83830526) (w 0x1c7c36183a3070e 0xb14326834b0e66 0x38459480b08053 0x6de24e882f109a)) (q (w 0x270460c80370716 0x12bc279838f093a 0xaf601b8afa8527 0x2f605e84af0526) (w 0x8c46e872d0805 0x218459a83351266 0xd2c4208c21071e 0x22e2149c0110c9a)))) (q (q (q (w 0x46a1c1c1c9198a 0x1f4c690438796d6 0x214433188b9051a 0x1474009440390b2) (w 0xe3c2018b11095f 0x303c27d83d107aa 0x4401c849d0446 0x13c42768293032a)) (q (w 0x2062201c0bd09e6 0x27041e880d10706 0x100c01c834b181e 0xa4e05e84f30526) (w 0xcd2201c1031081 0x12e624e89c112be 0xf441c144c58292 0x35c26289330956))) (q (q (w 0x2f424e84030692 0xe2c46a44039042 0xe41e78b6b098b 0x63c35644cd893a) (w 0x163c266883b0692 0x24c414b8c0f07a2 0x28e420180bd0072 0x100c01c8293126a)) (q (w 0x135e1628b7e899b 0xe2c1c78b6b036d 0x270460c88c1093a 0x100c1f78149093a) (w 0x44437084a4836f 0xf4405888df16fe 0x303c60c83a1094e 0x28e43278823093a)))))))) (q (q (q (q (q (q (w 0x100c0db8b970bf2 0xfbc26680bd0526 0x10fc49040bd8806 0xa4e0898052836f) (w 0xba452f40bd817a 0x257c2564127824e 0xfbc1d0838685d3 0x213a1c3c49d1832)) (q (w 0x100e46583971652 0x2c41c38259093a 0x127460c83ef0742 0x197a1c3c0bd0bf2) (w 0x2dac201443f8646 0x14c46064403893a 0x133411088d4899b 0x2ad42ee83388443))) (q (q (w 0x2cc1108819101a 0x1194029825f07e6 0x23842a8851f08b2 0x16f4330857f0026) (w 0x36ac19186570556 0x322434a8c3b187a 0x34427e840317b6 0x27041f780e709f6)) (q (w 0xe405e8223181e 0x2ce0088675070e 0x193c49e88450045 0x1f5c3bf84268047) (w 0x303c27d83d114be 0x23bc47486630446 0x4401c80bd11e6 0x8866b788de81cf)))) (q (q (q (w 0x12744e08b6b1181 0x236c32684a684bf 0x882155c9451262 0xb140b3422189ae) (w 0xaac110893511aa 0x88c27d803904be 0x27040688c0f07a2 0x207a0b3c01107de)) (q (w 0x59c40c88231ade 0x13ec1c380b30072 0x39c0b480110446 0xc42059c3870166) (w 0x1f1a073c9e112ba 0x59e2e3833704a2 0x12ac60c8869018d 0x31e008849d1382))) (q (q (w 0x1dac4888b291625 0x24a424e842d11ba 0x4424e82448443 0x94606388dc848b) (w 0x97e1228861072e 0x88605988210442 0x21c5978079110d 0x5b2155c01103f2)) (q (w 0x2cd44c74137826e 0xe5c02588611266 0xc64606416d9276 0x237418b82ab1266) (w 0x14b461085bf02da 0x210405e88f10a62 0x251c331849d09e6 0x41c09b43399286))))) (q (q (q (q (w 0x21a424341078336 0x35bc0b6893311ba 0x250c19c852d1842 0x251c24e84f31082) (w 0x4405989290442 0x41c4dc84ca826f 0x34c2083c0111842 0x41c58689d1110e)) (q (w 0x5b661080df166a 0x204a19cc19b0791 0x24441ea8c57027a 0x2dac2438a6f0162) (w 0x5b4430839711ba 0x210405e88f11842 0x24a44a3849d09e6 0x4f609e8b5e870f))) (q (q (w 0xf54129848711b9 0x41c19a8b0d1266 0x2f605e88f1166a 0x2c448883d50279) (w 0x2dac2438a6f0992 0x2f4430839711ba 0x4dc2fc83871842 0x13cc420864d1042)) (q (w 0x24a41108947093a 0x57a058c0110166 0x3c46e40b38256 0x44c05840bd8272) (w 0x41e23381bc8163 0x204a09bc0110445 0x4f662b84c709ca 0x6f61cb824510c1)))) (q (q (q (w 0x24ec05884b50881 0x8864a189331216 0x24a425c825f128e 0x9160de84688447) (w 0x43c15682a1007d 0x88a01fc3170672 0x14741014245848a 0x97e5c18375161a)) (q (w 0x251c110839710c2 0x88219cc929048a 0xce446e83170556 0x8864948245128e) (w 0xb140de85ab128d 0x6941db42459082 0xc5c08781a5861a 0xc5c0d242ab8022))) (q (q (w 0xe7410082b50022 0x7c401d822a834b 0x1d418b82b5157e 0xedc00881a514de) (w 0xe741008317056a 0xe7410082ab035a 0x4418b8bc3056a 0x2e241eb89b88077)) (q (w 0x33c453682d31026 0xc5c0878afd1622 0x11d203ac011093a 0x26fc0978435025a) (w 0x25741cc814d02a2 0x1f443e2894d0dca 0xd543b286630a06 0xec4a3807510c2)))))) (q (q (q (q (w 0x2c4499824511ba 0x8842fc890b1276 0x210406b89290316 0x1d612f803b9042) (w 0x8b40d6806f0065 0xc5c0fc81c31786 0x1be0088363056a 0x1d403781bd11b9)) (q (w 0x2a6a037c2210076 0x70401982e70586 0xc5c0fc81c3045a 0x1f443618c1f11ba) (w 0x251c32683550eca 0x35c01d836300de 0xad449488211082 0x27cc60f403b8442))) (q (q (w 0xd4c380406f8c9a 0x5b411040758686 0x2d9a096cb130076 0x53624e87751842) (w 0x46c09e80e1019d 0x12740a68c2114de 0x4b446e803f0822 0x237201dc2210076)) (q (w 0xe3c1c58861161e 0xee01d88f1025b 0x21844998b0d1705 0x1c344f083970362) (w 0x237406882c516fa 0x250c2168c7b095a 0x5b601d8223093a 0x23745c182531265)))) (q (q (q (w 0x31ec3278b0f161a 0x2d841f380ae834b 0x1a3c1cc8445015f 0xb1c19d846708d6) (w 0x2df416f85370c5a 0x1dfc4ae877b16ae 0x1b5436986db1396 0x72432785f90162)) (q (w 0x9420d6c5030cea 0x2ba0dec82101ea 0x1a3c1cc844508a2 0x123c31682c70676) (w 0x2d5c5be82df0a6e 0x1dfc4ae877b0ffa 0x1b4c36d81ad1396 0x193c2fc80b10daa))) (q (w 0x2be28186750392 0x2e1c49988bd04a1 0x18c03687fd091e 0x21840de80af0252) (w 0xec4788201034a 0x35c494818b0bf2 0x4b40b688411042 0x15f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,419247152002633912475140212974032112369668),(4,1612355193964904486),(5,14499438108649850052614),(7,139103321989303),(8,163),(9,14631420108),(11,123159731707929),(12,7563989327369485713461),(13,983018085378830016879719030788),(14,9445746398264686805151),(15,100609676443681),(17,9445872433073555415081),(18,59152998851748664503653610364264849414),(20,589389830986674317662321318640104247656473),(23,6752219967892031258649),(25,64986515060305552884154408),(26,14429528197),(27,16711606312),(28,2040039),(29,9150593985082022076456),(30,8560081975006121230376),(31,7932969247039175237672),(36,59488591578767462103986574867522838546),(37,37783101304556011727020085),(38,262464748901864310168371920935),(41,1835104),(42,127557309071495),(44,911231467481418161676664307753),(46,109413689344135),(47,114362363994247),(55,37783433282875301598502932),(57,9195020328),(58,14610384314609596538926),(60,9195003944),(61,9731907624),(62,123151745286169),(63,1032479775533234251264411541521),(65,37783433354930146722947097),(66,1116978477548445729),(67,69822587354720234349068328),(68,139103723774005),(69,7748766889280406320430670989287518),(70,138555177050236),(71,584370570249367320785822285956),(73,66195809783272061550067844),(75,370272078236985594391291418254612587675654),(77,76171477301772560404037673),(80,62569216823395208158838919),(81,1013416031312355440),(82,1139516820878729328),(84,1612355194434936870),(87,76473708684610379738710069),(88,118205553811509),(89,86443915016464795191918606),(90,4280153591239049510960),(92,9224371956379448156294),(94,1139547060267655288),(96,61150735075500300195430143892107182125),(97,51343966918199321262849399550065999925),(98,229256563925052),(99,118209782186037),(101,8191075032088729247886),(102,1491011),(103,968374535534575763),(110,1365185175439622160390),(111,16175145000),(113,10000425012),(114,6936777500419930759220),(115,68623930846071462597707276467042730028),(116,10537312308),(117,10000310324),(118,702643465285042229),(120,14647012062339038109700),(124,136901613223976),(127,421967749342211455522532546589774500216836),(128,11437373169107428777991),(129,1117010915624943681),(130,824256599485046931),(131,517493092560658185006933549073),(137,1843415),(138,75264487672036982281764916),(139,117659959279767),(140,72846082535910471099473972),(141,9798992004),(147,36876406948852239100674089),(154,11363716802699946532884),(155,1818839),(156,139103321989175),(158,74961333861926786275917944),(159,623979815212817127169307402387),(160,4058747596118000214054),(161,64986552030362042471956612),(163,36574286183420223587663913),(166,614085967264470325818385735800),(167,16979533911),(169,15101280465),(171,1468287283748200454),(176,309518561313305554164122075180),(177,118211392823431),(178,824246153117728854),(179,6247291679810942793504463536889876),(180,16711688232),(182,9150666047630238220341),(183,8523364136589884194856),(187,126034353959898983635951622),(188,1612350795918532687),(189,84625951183758698876117000),(190,923325345322639495),(191,8191340745017036873870),(192,1387177408666705956),(193,4361183577693797820616581507719192),(194,123708950962321),(198,11806479192864413949969),(201,13135221294549273739332),(203,1711436586065338413),(207,77378373727300121617637428),(211,1013398437380734992),(215,1616859344019447902),(216,1612350795918270505),(217,196820165517382),(218,13134568226420125245481),(219,1139537160098857056),(220,90719642501172),(221,1121514516997251124),(223,5977402679103629238312),(226,139101174472756),(227,93091567993669817861349381),(229,10921017456331246084134),(232,10773132750418941878276),(233,95118829191208),(234,90718635196456),(235,94569074032681),(236,96718677764131256136867865),(237,94569074032693),(240,7121294493397645951016),(243,108203030288100962167349295),(244,886458763716739102561779728391),(245,139104932773974),(246,767611684168060962188527058950),(247,49187399172078286230296523163287535657),(248,100617059360808),(249,96218475716648),(250,127005338427432),(251,100616522227752),(252,127005875298344),(253,127004801294376),(255,32038895664267576241127454),(257,70126220915313475970310184),(258,13134644792563941679145),(259,1035927981531652137),(260,1035923583015108649),(261,1035937327917416615),(262,864792845494951977),(263,49183890203791671526514726039149756422),(264,136345952116760),(266,911213334036886347248126255145),(268,4612194981813821022249),(269,4103507276490550193379988303330092996650025004),(270,1711436585998581820),(271,487783438496668268554298867792),(274,72846340790326953545629736),(275,14020088509751603486811),(276,222108462882860),(277,6789194543930004275240),(278,8560118009300832780328),(279,1080969475564634153),(280,16107044928),(281,8560118009300832550952),(282,8560118009300698333224),(283,122113314206249757130006560),(284,1806001728584532012),(286,549501283859152966),(288,115154464471885767787733033),(289,62642404889800862149185412791263576129),(291,106389051217826614903824401),(292,13208377720165357707305),(293,563012082741264444),(294,102266259734690),(295,13578406986245611511853),(297,287235942837474973193934807065),(298,11363757363134139375636),(299,136892821864472),(300,16711688304),(301,14020088513050675093573),(304,3121509),(307,4237311749177297981555786200275051154778791982),(308,1139534415144861751),(310,7932964730244871258176),(314,10537287814),(315,210015110283311),(316,123157516910657),(317,131957436063921),(318,3911115110478942609412),(319,66527500754968),(320,75263933868855915278934040),(323,4169459613246580760621),(325,15385147566805177770004),(326,4612235493319075242016),(327,1135044003617234969),(329,1761376),(336,106114751782952),(337,15385147566807795015721),(338,132503030849576),(339,2150173130585465920230045904109596),(340,37783101291039163786207285),(342,106114751766568),(345,70124818805108746807812136),(346,132504104607784),(347,309521886043808459778211217428),(348,25233924200),(349,1117015860943970329),(350,1135044003617054760),(351,1116998273120780329),(352,911196409776374506444713959448),(357,12282388532),(358,12550823988),(359,262474118076930293647676858374),(360,716158662213771407),(362,824246153520398468),(363,85771907293237),(365,7637744768021773295752),(366,93091752515156500069720089),(367,1387141674136010772),(372,115459191136309),(373,72544072541029185182908548),(374,13209336992383881625678),(375,103916265185332),(376,101715899752500),(377,846777896962129972),(378,846777896961998900),(379,828760198978109492),(380,846774597487591476),(381,846777896022474804),(385,122406174444903459155230726),(386,136904768413748),(392,520010942143569022338007893758669442465836),(393,101717106917416),(394,136901614297140),(395,106115288719400),(396,1117019159479066729),(397,136901614297128),(398,106115287646248),(399,136902151184436),(400,136905372803112),(401,136902151184424),(402,63473172332690120484586986730611376158),(403,14429601926),(404,1117024664621465641),(405,1116998273119723561),(406,1121513967912951894),(407,309521583996848027255427629122),(408,1004416529646256264),(409,16712015912),(410,15503909014),(411,14020088513050473570349),(419,1121528812728401984),(428,3910984493443754328092),(429,18777495630921868630926590081503658023),(430,1139534415145648214),(431,113948010570021857602674729),(432,279807698323392388059114111008),(433,132506789404712),(434,1139514621251829812),(435,1139547611030364308),(436,106115557072948),(437,106115556941876),(438,262472003637522253942685622316),(439,14429691956),(440,131953610063937),(442,15638257704),(443,1153060609002414132),(444,139104328327220),(445,12349120564),(446,132506252222623),(447,563012082740985904),(448,11363716799950899028004),(449,3800335556947734765588),(464,1286291),(466,132506252222609),(468,13134644787615803809837),(473,4543789639731076603492006102106247),(476,106115154288692),(478,15237519568273140015145),(479,1860043827621675055),(480,735412856600965164516212383785),(481,17614360255194815450199064448174727207),(482,68177841807384),(483,1612350795985772611),(485,16710533160),(486,33853833920188962692202512),(487,118208037175409),(489,178125984538628),(497,1468220762757849094),(498,1468229558850871302),(500,1139534415145738326),(503,136903627341877),(505,136897520074816),(506,9445602263833277530152),(507,136355548889175),(508,8560329705974398378119),(509,1035945575865442438),(510,14020088505352818434077),(512,140754468864219),(514,13826097243),(518,7181353025),(520,1085473625350397992),(524,15053020595190753755202),(525,4612235514763108851757),(526,16710942744),(528,126035018222850515277357075),(529,15790921891034786676806),(531,1603350194404778052),(532,37783101241484723605643284),(533,11806425149670160539665),(536,846777896961876020),(542,11363685274753373151252),(543,1153058409375342632),(544,309519165886922849719499276354),(545,72846340956972236466946222),(547,8228216244057733849112),(548,968374534258720808),(551,210015110176847),(553,68177841881135),(554,11474383777786751598630),(557,93091752515155400356765716),(558,846764701547470995),(559,402943174017695031965765768622239402762276),(560,3911137627376896540703),(568,37783396483986935945551925),(571,136903559790678),(574,1153054010859184287),(575,833201118925619224),(580,1040449725516734599),(584,15385147569556574085161),(585,1013416027352383512),(587,933444573054567718107344601165),(588,563016478237302825),(589,1801492083522560018),(591,80274080735364),(593,84672462872628),(594,100616455241779),(596,118209849516179),(599,1004420928229703839),(600,11363716796101333032979),(606,84628312646228808489402376),(608,108202919607636519708975187),(610,126456051843137),(614,302091525725002051263440601181),(623,1008924527252922464),(624,126035128804232467466305562),(625,563016481458528297),(627,16711614504),(628,138003609215111),(629,15385147558008749203476),(636,1071984270166253608),(640,869298643609600052),(647,2535603292889062664220725773828137),(648,2535581002713029497046704324870164),(649,1004371443964502057),(651,1878058223245107241),(657,1387137825643855877),(659,4464580473187998277652),(665,123709488029855),(666,140754200043703),(670,210564866252892),(675,8322490455),(678,1080987070233444377),(680,131957301747884),(683,287236245327382479207821606980),(685,123707272642614),(688,138555176222816),(693,108202919607636518030991401),(694,7181353014),(695,11145210123771448621903518679906219808083902038057),(696,1121496923536261172),(697,9224385467181551575197),(698,10537189489),(699,14161658060),(700,136901479809076),(702,14020912673431549812781),(714,37783101291041914310008861),(717,1121499673590276148),(718,15089999660526313381934),(725,4612122896731656658969),(731,13171538247721515458585),(732,138546787393623),(733,68177841971287),(737,96725429056282854917644313),(742,101167351906356),(743,846777897297674292),(744,1013431975908991121),(745,436896446344929305),(746,138554573168812),(747,131957301805228),(748,138554371571884),(756,33551491928950896100589612),(757,115465919294318281243648078),(760,123159664599126),(762,131957436039342),(763,131407076245678),(765,1693422187489140777),(766,58034195288665277151387676),(767,122060220391559),(771,118210385674304),(775,828760199582089268),(778,14094147636),(779,7121289989798958989364),(786,1612420614974136387),(795,6789203555527171481652),(797,1080987063388135449),(812,136901479686196),(819,14020088509751603241019),(821,89464348038143194538647559),(824,1842008532686258180),(825,138555311210682),(834,1139537163924217958),(838,140752589152401),(840,117658348077111),(855,1751958533056086060),(856,1787965337157812228),(858,1823994134176776196),(859,3318039),(860,7896071240446439505981),(861,3514711),(863,131956026753228),(865,3547445),(866,15237560107816880586802),(867,262463237855265752723526688774),(868,3318031),(869,3481873),(870,3547409),(871,6004321182859828938078344638955526),(872,3514653),(876,3514649),(877,3547417),(879,3318043),(881,123155906297921),(884,3547423),(887,3252519),(893,3547433),(894,1769972931565568044),(895,563012082740928557),(896,1783483730447679532),(897,114852565098911131708907580),(898,1819512527466643500),(899,1842030525603495980),(900,12876304794493026664514),(903,1153060609606557748),(905,1117010363385913369),(907,4612122896730717134873),(908,3383607),(911,3547447),(913,1387144422915153940),(915,117659958689857),(918,100615985537171),(921,3547457),(922,3252549),(924,1711436586065207341),(925,3252551),(926,3318085),(930,3318087),(931,14942340130748496445506),(932,1787978535861379090),(933,14610298737421724516418),(934,124826092304153396034289690),(935,15385134060406556999730),(936,15532708012996233412658),(937,15938536382617843548210),(940,1085495068646211720),(941,3318109),(942,2810177),(944,1711436585662906428),(945,89464347790445215033270289),(946,1711436584387518493),(948,1135012671898640540),(950,113945870729694911536840733),(952,1135024762164027417),(955,3514721),(959,3416421),(960,3449189),(963,869296436532379672),(965,3449191),(969,25636462686),(974,1720443784716410974),(975,3481969),(983,633901771756579300349863706677),(987,4612231017761222754364),(988,107605761626497339550408724),(992,36574286156377732552196128),(993,77380144655275139454468148),(996,4169256923773947584537),(999,15790975927630359339028),(1002,10872848518),(1010,14020088509751603200051),(1020,89464347894028006462652423),(1026,4612235514763109081165),(1033,1117012568181407864),(1038,93091900341310668878880793),(1043,2535563672459985595237813312790574),(1044,1085495068176449671),(1050,563012079855247401),(1070,11363487112520672714772),(1074,36573843258872980180303901),(1076,1040449724644516002),(1077,51343966925628170535061760270892761132),(1080,115465624150917801633890374),(1082,1139466786656657432),(1083,1013431975908991133),(1085,37783212016539602115731488),(1086,9445872508947844579380),(1087,140754199961652),(1089,1116968032187777040),(1090,16712081633),(1091,9150242661430939549736),(1092,1720443784716337231),(1095,1204276),(1098,68009752068149049088393352),(1109,89464680084040120937947153),(1115,1080985970789310621),(1116,1603338096756564009),(1117,1153045214564720797),(1119,702630265440608280),(1120,131951932645510),(1121,4612231017761222754396),(1122,4612231013362907389981),(1123,14094147717),(1124,1687700),(1132,103366442246196),(1137,3164365417335621246404594833367072),(1142,81922609283096),(1152,1616860993286889537),(1153,1080963974248079414),(1154,101167351799943),(1156,950360687451996212),(1158,1116972980930379896),(1160,1116979029250982008),(1170,13577348635934729969705),(1180,123158187925568),(1184,1387138925356982292),(1188,139105000063037),(1191,3383639),(1192,3416445),(1194,8781695141205239062694),(1195,1080963974516547638),(1196,2056340),(1197,106115288719412),(1198,3383679),(1206,11363757328498918924313),(1207,11363568183911840456729),(1208,1157562001754161216),(1209,1612349146718330950),(1210,11363487112520941248532),(1211,9150310206077084893214),(1212,3121473),(1213,11806353092076122742801),(1214,140753663434974),(1215,3121461),(1216,111225640025578959729721392),(1217,7932847631706153353351),(1219,833201119059836952),(1221,34154552751087973879250964),(1224,833231906056503320),(1226,1720525),(1227,139104932921569),(1229,1396146124611698710),(1230,14430011413),(1233,1679508),(1235,11363739315200122454036),(1238,1080943079768596521),(1239,262470492037476332793191841836),(1244,968383332164452484),(1246,140754468945981),(1247,1720442134777831503),(1248,1761428),(1250,178128199131140),(1251,1139548711078707320),(1252,127557107761288),(1253,3416373),(1256,13758603411),(1257,131949516365848),(1260,11953832471272177737749),(1261,3449209),(1262,136351656640577),(1263,123708950970527),(1264,3383655),(1265,886463599641382996314285588558),(1267,111225344864159681416273961),(1272,563016480854868028),(1274,309521886338902304169849552916),(1275,117660629778487),(1282,14899929238),(1283,138555311251631),(1288,12214345752),(1289,137454121574547),(1292,136350046027841),(1294,11400231966485950660616),(1305,1720341),(1307,9150598493084864209016),(1308,16980582641),(1311,8080520668986331078804),(1312,1711436586065731676),(1314,36876406948852788856479785),(1320,11806479192864883712025),(1322,136352327729207),(1323,14429618245),(1325,1085473625552068770),(1326,140752589136017),(1327,1720442135448969310),(1332,132506252222621),(1333,118210789040275),(1334,14430027926),(1335,9150553435095270719608),(1336,563012082740985894),(1339,279807698323495988993156718633),(1340,279807698323500495343442067494),(1341,563012082740887590),(1342,35063018228440243976405028),(1343,8892344059559383679133),(1345,140752589529248),(1351,1040432681274720431),(1352,37783212016546201736020048),(1354,309520072839564499569741529136),(1355,77378373727299019824046183),(1356,14610330271413866733609),(1357,8523364137141049639047),(1363,1612349146718330918),(1368,15385071003411683811348),(1369,1139547607203840024),(1376,1085494518889906311),(1377,9297978754048064987190),(1384,1040432131183206535),(1389,563012082741067841),(1390,136351656951928),(1391,76169411005163203975495734),(1394,267897727153599900899482910248017527917375774766809092),(1396,9150454357554480742416),(1400,13577312605488242499661),(1402,11806425149670160670752),(1403,508965588745044016),(1404,262472003526792244406432153644),(1411,1010196854899879905402200621122),(1416,118211594543263),(1420,262470492037476332793661603884),(1422,7674638256169058181253),(1427,208915598811196),(1428,118211594150023),(1429,14020088509750529450013),(1431,968375087236694163),(1433,208915598811228),(1434,9150553421901131186296),(1440,1603345246199808036),(1442,32039854985043497655394348),(1444,13134604257418583793732),(1446,13134604255218822127652),(1448,1612345848115683335),(1449,9932816408),(1450,108312969494662),(1453,11363739317949035880468),(1455,981902929958592674),(1456,33854018585804027250196524),(1460,196819561537583),(1461,118211594346631),(1466,74961333834901890245099640),(1467,2056388),(1470,1387137825644027924),(1471,3800335553099242741780),(1472,1153060607929049247),(1473,15503966423),(1478,9150553417501809508407),(1480,14942340134597927993410),(1481,118209782235295),(1482,1085495069048955046),(1483,1761301),(1484,8228216242957416915008),(1495,107598678076773038102814797),(1501,1884387),(1503,1153060609606942930),(1504,2515288684753360269625641346121769),(1509,105563719991351),(1510,100066161860662),(1514,126454441230391),(1515,210015110414430),(1517,139104932602040),(1520,1116998267214233625),(1523,14020088513050138124341),(1527,139104932864184),(1528,869283245211238424),(1529,1035950524204638342),(1542,36876406948852789460844624),(1543,1761476),(1545,9445818463007429894320),(1547,13134604260167631298596),(1549,563012080190791721),(1551,11363757332347545362452),(1552,1286277),(1554,139104395993293),(1556,139104395993310),(1557,66528037666883),(1558,123709957578897),(1562,8818588628804915822788),(1563,14020088509750529499165),(1568,7261830578286269596025549368918022),(1569,1603420013393150019),(1571,1761413),(1573,119860593524760),(1574,1013430326641557663),(1577,262472305979671133941301526556),(1580,1153045210336567320),(1581,302092432050332777926875299860),(1585,111225344864161882050388047),(1587,136905372795105),(1591,178125984538633),(1592,13909394532861196697679),(1594,828762947891486855),(1597,1761485),(1598,15503908959),(1599,1387137825643929605),(1601,123709957972128),(1603,2941237),(1604,139104932602039),(1606,68177841807427),(1608,1720443784515035223),(1609,13960265861),(1614,4280153591239049347108),(1619,13134604257418516176932),(1620,14020088505352482988085),(1621,20771337599841348607198328976205774877),(1623,309519165997544756919495245870),(1626,13134604255219493142564),(1628,13134644792564008910884),(1629,1013398437381013534),(1630,7121262956101197283358),(1631,886453928013460628651850924038),(1635,8191075032088930541703),(1638,1044962122311065735),(1640,12885352472),(1641,1153054011261837488),(1642,138549069316161),(1643,1783483730246352940),(1645,9150409306713055330424),(1648,1139548161390158012),(1649,9150598493085333971064),(1650,122609909473438),(1653,1657386792527921199),(1656,120410952949910),(1657,262462935513134887124829790214),(1658,15385327715191540777063),(1660,11806208974137992618001),(1662,881448370989410186021300510771),(1663,9445872513895646904477),(1669,126039962567258714640031764),(1677,139104060399804),(1678,227057339318366),(1679,33551491928950896100646956),(1681,1013423726283374737),(1682,34156213174227390322515988),(1684,140752589545631),(1685,1040432131183337622),(1687,132506654990502),(1688,132506722082952),(1694,138000991568022),(1695,136354877866083),(1699,13909408048054568132653),(1703,126451958226968),(1705,116010826260646),(1706,4612194981814156566564),(1707,9150233644879728287753),(1708,2535563673064669834444415701450756),(1709,1819512527936528437),(1710,6247244621162717361810113422327814),(1711,1040432681274474631),(1717,1794244),(1718,132506252222624),(1719,563012082741264425),(1721,10603733016),(1723,136904298733751),(1738,1040432681274720391),(1739,140754468503740),(1740,11363757328497979400217),(1744,1720437186975457367),(1746,1080990362527146008),(1748,563012079385387037),(1750,77380587052830297287893012),(1756,1044949473967538311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7240578717128d 0xec49488211082 0x1cb45b58274815f 0x308459a412d893a) (w 0x23741298933066a 0x46a0d2c64f025a 0x4f46108911019e 0x4f624e8b6b029a)) (q (w 0x237409e8c2114dd 0x20840d28861072e 0x2bc0b685f90076 0x307a01dc0af0206) (w 0x2be1aa80d7143a 0x1402081c0110499 0x443e1413d8022 0x5b60088364829b))) (q (q (w 0x18da0d2c0110fa9 0x4452d41ad8022 0x70e0088b5e837b 0x33fa100c01114fd) (w 0x4443e42218022 0x91600888688447 0x2e2126c0111725 0x440cf40b98022)) (q (w 0x4660088118833f 0xaca128c0111371 0x440a142538022 0x5be008816e8287) (w 0x6fa043c011010d 0x440f041bf8022 0x5ee036817a8023 0x1d62057c0f5015d)))) (q (q (q (w 0x46c03c823516aa 0x44c01d40f581be 0x6c46438b7c8077 0x9444e48b7483c3) (w 0x97e1918bda846b 0x9d617e81390419 0x4da155c38f10bd 0x213c24e89951732)) (q (w 0x1a9a159c25f072e 0x5a6199865702d2 0x5a2173c5811521 0xdc46542b38566) (w 0x44c159816904be 0x97e01d838b02d3 0x2ca4159c3cf07dd 0xd965e68339893a))) (q (q (w 0x5a412f803b006e 0xdc46d41698076 0x5a601d816904be 0x78212fc03917a9) (w 0xce45cb825f058a 0xce440141e18462 0x5a40f0803a84bf 0x34452b8cb883c3)) (q (w 0x16fc3e582b70f02 0x198c0e4858f1666 0x23a446a8c89126a 0x34743be43878072) (w 0xf445bf88b90c5a 0xf264268503181e 0xce41e48b6b0565 0x2e5c24e82310bba))))) (q (q (q (q (w 0xada159c231070e 0x198c2c481c90b7e 0xe1e08988d2856f 0x25c41c385350c0d) (w 0x44c49043878566 0x255c28743c98072 0x137c4ce43d78c9a 0x17741eb8113056e)) (q (w 0xe1c33182310792 0xec05881e10566 0xd9446d41e182d2 0xce41e788248567) (w 0xe3c3e4849d16d6 0xe2c159838f04be 0x97c12682aa84bf 0xec0b4838b0566))) (q (q (w 0x44c40b416983c2 0x97e4ca801283c3 0x9e2155c3231795 0xc8432e8c670636) (w 0x2354299885884f3 0x27445cc42b39242 0x3084136811b140a 0xaac2d58b291062)) (q (w 0x127427388cb058a 0x17e412c83f3006e 0x46a136c03b02d2 0x1c5c41888c70742) (w 0x197410681c916d6 0xfcc12c85a1093a 0xec0b4826d0bf2 0x5a42fc82590c0e)))) (q (q (q (w 0x28e415e426d8076 0x70c22184aa8557 0x28145368cf1140e 0x194321812901de) (w 0xf3417180050586 0x1f440e781cd0d86 0x1d841c2840d13ea 0xe8c13882850cc6)) (q (w 0x12d4275872b0daa 0x3340ca85a10bf2 0xe401b8a391776 0x1274155834b0c9a) (w 0xe2c5e641c3972e 0x70e13c80370386 0x284c5038209061d 0x34c401880ed0032))) (q (q (w 0x28146788013095a 0x28e40878b11025a 0x8345b580391776 0x17e412c85a10cba) (w 0x12c41814031893a 0x1bec36189f50cd6 0x1f440e485850452 0x1d844288859051a)) (q (w 0x19340ca838f0cc6 0x15b40188cd50696 0x12d432e820d05fa 0x9642d08a390072) (w 0x1b8a087c1c30bf2 0x70c08781130062 0xec0b480b104da 0x43e01b8a108163)))))) (q (q (q (q (q (w 0x203c1c788030062 0x5a405885f904b2 0x25fc59340318076 0x15ba01dc35512da) (w 0x198c27f84ed09e2 0x251c05e82ba8163 0x23c4018891d1042 0x5a60188712825b)) (q (w 0x1b0c12a8167135d 0x59e32682670fa2 0x59c538826f06fd 0x198c62980d706aa) (w 0x59e2c085bf0bba 0x70e21b84330aad 0x70c49d890b02cd 0x17742df85810a9e))) (q (q (w 0x142c11e41678c9a 0x1d3a136c66307ba 0x92c3eb877f19fa 0x59c28284dd1b42) (w 0x24742df854f04da 0x59e331864d0062 0x220c07781870251 0x1b6c043830b00c6)) (q (w 0x23743e8831703f2 0xec0418b270586 0x16fc33180d706aa 0x5fc663891081df) (w 0x204c61680930276 0xe5c43089df19c6 0x15d2049cc210352 0x237418b808700e6)))) (q (q (q (w 0x242c629842f0126 0x210449489431276 0x221c16983068277 0xc5c0fc808700f2) (w 0x25442be82a682ff 0x1f5c1ca83910d86 0x178c2858bd70fbe 0x5fc46e813b0826)) (q (w 0xc448e893b01de 0x23c40b481671266 0x4ee4108943025a 0xf544d180551221) (w 0x21040bf88dd0126 0x4ec26c84ef02a6 0x24a40b3893306ea 0x4b4478882102d2))) (q (q (w 0xa24133413b9286 0x136c12081c314fa 0x16fc2a7826d0392 0x24cc2c485dd0136) (w 0xc448e893b1216 0x198c4a1864d0cea 0xf9403387f88137 0x84c023815e80cf)) (q (w 0x71c09281230d6a 0x4cc261863316fa 0xe6c36180f70962 0x10bc5a680930f0a) (w 0x247449d890b0e8e 0x72432688f10062 0x3ec36740479082 0x1374261812101fa))))) (q (q (q (q (w 0x1b7427d8067008e 0x30b437687250e82 0x1ff437e82390e0a 0x1d7c3cd88ab042a) (w 0x72424886e70de6 0x2c44948da91082 0x16fc41a834306a6 0x242c49d8031123a)) (q (w 0x2ac44ec81b4808f 0x1abc3eb87370efe 0x178c2858a4517ae 0xd0c1a980470826) (w 0x158c2c785bf106a 0x4b4331813b0136 0x24744a188211276 0x1c2427b40478062))) (q (q (w 0x2c621d81c28137 0x26e26d84ff0135 0x2c407ec7470451 0x33cc55341218c9e) (w 0xf843a7878b058e 0x368411e87d70fb2 0xe2c090866909ba 0x153c05882870136)) (q (w 0x13da04dc5dd0c9e 0x105c11484d10eb6 0x10840128216824b 0x1f5c0f286fb0efe) (w 0x19a46d081410fbe 0x26c09082970392 0x153c14380b1024a 0x24cc18c85dd0c9e)))) (q (q (q (w 0x24ec48589470112 0x964108031123a 0x26e268868d1251 0x1f44399842b0ffa) (w 0xd2c1c78861164e 0x19d43528031123a 0x11c0128821073a 0x11bc1b040259286)) (q (w 0x1742023c1910536 0x724679412199c6 0x193c14d8a7d14f2 0x4962ee82870a9e) (w 0x1ff424681211431 0x3f209dc1250267 0x57e49d890b0a16 0x1b0c261811d05c5))) (q (q (w 0x1e4435d862d0c56 0xf740bc8423047a 0x24ec485815f01fa 0x1774143864f0632) (w 0x247404489331042 0x11c09940fd8062 0x177407e842f0b82 0x134402980891266)) (q (w 0x11e018891d1042 0x1d1c4a4844b138d 0x242c0928d5b0b7a 0x48207ec33d1276) (w 0x12341c7886102fa 0xd2442080fd0ffa 0x170409d40fd8082 0x15d402080fd085e))))))) (q (q (q (q (q (q (w 0x11c19e83491082 0x24ec268838b00a6 0x251c04489330632 0x4b44a18031123a) (w 0x5dc67940479042 0xf445bb894881fb 0xb6460b8cb50b7a 0x1d3c1f082c701fa)) (q (w 0x153c143823d154e 0x1f643bf878b0c9e 0x12546d0838b0fae 0x11c20a86690a0a) (w 0x24cc18c85dd025a 0x250c49d89470112 0xdb2023c031123a 0x268c04940fd86a6))) (q (q (w 0x1bc26880d11252 0x1be3318031123a 0x2104037817f11b9 0x1be41a882101de) (w 0xe5c07e88890649 0x1cd403a40fd86a6 0x6d410a80d907a6 0x23740bf858f0f72)) (q (w 0x1e043cf806f01fa 0x1f3437d86c312ba 0x29043e887c50f96 0x208449d890b0b7e) (w 0x943318031123a 0x3f649980471286 0x237426880931251 0x2474077884102fe)))) (q (q (q (w 0x11c4a188210062 0x250c41a842f0127 0x13ec61640ef808e 0x3ec26184d100fa) (w 0x1ff439d86b100ce 0x22ac54c80d90c5e 0x1643dc85590962 0x2104049858f0392)) (q (w 0x242c07783550686 0xc448e88211276 0x1bec21784131266 0x1f144a787d10d86) (w 0x1f343cf87cb0f02 0x23c407e85c50cf2 0x11c331864d1286 0x1bc4784059804a))) (q (q (w 0x3dc079813080cf 0x244402083e50986 0x1c140ac873b0dbe 0x9dc09581a900ea) (w 0x25743a684d100fa 0x24ec52087c5129e 0x141420b88f10cc6 0xcec018891d092a)) (q (w 0xd5442083530686 0x2084499805900ce 0x1664a18047004a 0x305c402802d04f9) (w 0x16fc2a782e7084e 0x158c331893b0632 0x25743c0879d0a16 0xc448e87c50f96))))) (q (q (q (q (w 0x11c02c8b330c9a 0x3682033c943004a 0x247402c80670a7a 0x250c02380250062) (w 0xc404d891c80b3 0x2184399842b0ffa 0x1d84352838f0fa2 0x193402c839d0696)) (q (w 0x208401280470cea 0x5a441040259286 0x11c1be8928808f 0x103a02cc8f1004a) (w 0x2bc031803d0416 0x284a033c17511ba 0x3d42fb84250ce6 0x99403383170822))) (q (q (w 0xf542ec823b047e 0x1644308c351776 0x29a442080bd128e 0x122c15a861d1826) (w 0x23c402389290d46 0x2084018802501be 0xc5c0fc822c80cf 0x1764132839711ba)) (q (w 0x334c4be8529083e 0x37c15a8c1300ce 0x94351805910c2 0x11c49480bd0062) (w 0xe943fe406791e2 0x366438a86d902f6 0x210406b80670392 0x24a405e894714d2)))) (q (q (q (w 0x16443080f7008e 0x2084018891d11e2 0x170c6554059804a 0x14142858761071a) (w 0x1b6439889510696 0x272c32680d704aa 0x1b440a840678daa 0x142c3a584f50f9e)) (q (w 0x1064040834b0a0a 0x4843fe406f8d62 0x1414338806e80fb 0x2b0469f406f8a16) (w 0x2ec164890d18b6 0x35c02c8349004a 0x1a403740819042 0x35c03384bd00ca))) (q (q (w 0xf541ec808100fa 0x143443084b70eb2 0x18c331864d0916 0x30a44a38067097a) (w 0x9427d84ff1252 0x210406b890b1276 0x24744108059010a 0x10dc13e406f8062)) (q (w 0x1ac0e4838313ea 0x1bc2cb80df1266 0x19343318067097a 0x142c4948c29128e) (w 0x24ec48584ff0a0a 0x13ec0128031123a 0x35c02c8349010a 0x21da033c8211082)))))) (q (q (q (q (q (w 0x143449488610916 0x19c27d891d09fe 0x2862033c031004a 0x946148c2519c6) (w 0x1ae023892900b2 0x3ec4d783df0985 0x170c6ae85c909de 0x13ac4a7873112de)) (q (w 0x1b4c36c89cb0516 0x1be06b83490daa 0x18642f485971265 0xa1427a84ef0b7a) (w 0x1d840cb8be70bb6 0x1cac3e88bd714a2 0x1c344e586c312ba 0x11c494848b1216))) (q (q (w 0x19341c28663004a 0x1641a4806b128e 0x1f603388211082 0xa74261875d14a1) (w 0x1c2c0948065008a 0x21746ae86af01f6 0x1bc03e896f0e46 0x24ec485838d070a)) (q (w 0xd2404280670bf2 0x251c42080d700b2 0x2084018891d00d6 0x1ad41144045804a) (w 0xcac186406780d2 0xf54414805f01be 0x313466d890d19c6 0x2374610872d0a86)))) (q (q (q (w 0x94245839d0716 0x11402c8a19033a 0xb52012c0471252 0xfac05040459842) (w 0x1660328066808f 0x8ca02fcce30a85 0x1382032c40f04f6 0x23c2033c507025e)) (q (w 0xb92034c947017a 0x246a035c2e10d8e 0x245448b88f50882 0x7ac48f84f30072) (w 0x24d2037c0250062 0x1f6012803910ea 0x264432f8695101d 0x2061c580250666))) (q (q (w 0x1ac2b58621035d 0xc0408081c9097e 0xef422a870d072a 0xb14066881b0bba) (w 0x208a042c1e30b12 0x134403e80850102 0x1344406806f09fe 0xdc4118407d80de)) (q (w 0xdc012407d80fa 0x27844ae808a8103 0x22e5598822810b 0x26ba049c02509a2) (w 0x18841ee846d0182 0x21c430483850c5a 0x16242ee8da114be 0x13fc3c9838d1032))))) (q (q (q (q (w 0x27844ae89cb0f3e 0x2bd4394872b0e5e 0xd244088039052e 0x1344049881f006e) (w 0x63c0454093804a 0x9403e80930316 0x13fc2ca407d80de 0x24e4c884e68117)) (q (w 0x9411884d1106a 0x35407f409b86aa 0xb43e884290e3e 0x16fc1548d5507fa) (w 0x203440d8819058a 0xd54326803910f6 0x207c01280cd09e6 0x1bc03e809b09a2))) (q (q (w 0x20d404980248143 0x2840c5818f0462 0x2b92050c07d06aa 0x19f459586290cca) (w 0x1cac2c489e112a2 0x16b42e288190e52 0x2bd443d80d501b6 0xe401b851111c6)) (q (w 0x204427983550c9a 0x94268809b103e 0x26e050807d00de 0x63c118808b0839) (w 0x1bc03e809b0316 0xccc21f406f804a 0x20dc268880080fb 0x1be029806f0062)))) (q (q (q (w 0x2a5a045cd7711a1 0x124a04dc50d197a 0x28629585610272 0xe4433d850b195d) (w 0x25743e8879d1b42 0xe54171870d0d86 0x2be33182c50c9a 0x17742de82991a49)) (q (w 0x6ac46a868b0fda 0xe41068139074e 0x297a060cbef0d26 0x3c4748d0b0fae) (w 0x3245df86610182 0xb5c5f98c9301da 0x54c2a5854109f6 0x3442bf83330802))) (q (q (w 0xe411883670cae 0x14ac2b086930062 0x195a060c06f004a 0x94064c6930666) (w 0x3bc1068bee81df 0x94037852b0ac2 0x262a077c0c1073a 0x3440a9854b02e6)) (q (w 0xdc34983670802 0x3bc079c06f004a 0x1bc012852b0ac2 0x3b2077c0c10692) (w 0x12ac5f984a11926 0x54c1e8854105ae 0x34419984010706 0x3bc49883670cae)))))))) (q (q (q (q (q (q (q (w 0x158434980c10692 0x9429580390062 0x1a8403e40c180de 0xd5406b80ae81db) (w 0xe4474880f019a 0xc407688e51196 0x812057c231004a 0x2ba077c1c90b6e)) (q (w 0x23a2057c2311b52 0x35dc407803901de 0x8c40578081004a 0x1c9a040c0c100de) (w 0xf8400240af8062 0xe2c46b8adf0186 0xa2c0e7878916d2 0x16042df8d550dfe))) (q (q (w 0x193433a80d7098a 0xa04066839d06aa 0xd540378039015e 0xdc404080c1004a) (w 0x1601280370102 0x140608c1b0101 0x13bc27a8d1e815f 0x217414689f510d6)) (q (w 0xd5432686630392 0x24dc48380391262 0x246c40f818901ae 0x3040408005015e) (w 0x20ba002c0250062 0x3b2040c139001e 0x20ec6bb882f0432 0x9404088430072)))) (q (q (q (w 0x14ac06485608103 0x7242de8c9c815f 0x3cc19d868b0c9e 0x2fbc0578297041a) (w 0x20ec29585610d26 0x20441880250072 0x2be002806f107e 0x9401b838b105d)) (q (w 0x20fc03780811062 0x2042fe40c1800a 0x20fc06080af00de 0x7ac48f4005800a) (w 0x2484268841c80df 0x16e2040c06f0072 0x24e403e89710d2a 0x1f6018802500de))) (q (q (w 0x20601280310101 0x3224268802311a5 0x20414780250d2a 0xc4012806f00fa) (w 0x3224011880c815f 0x20405788230d2a 0x1ba011c02500fa 0xc4473807d89a2)) (q (w 0x8c4078023004a 0x20626880528047 0x14c012803100f9 0x2be23d801280fb) (w 0x8c03e810f0049 0x30e20e80248183 0x1dfc3cd83b30581 0x85c63780631172))))) (q (q (q (q (w 0x170438083c10e6a 0x29f40ee81df0b7a 0x7241c282870282 0x1774406810b0c9e) (w 0x14c2ba858915ee 0x141c582970062 0x14c27f838f1006 0x1bc01180c10186)) (q (w 0x208c03e8031004a 0x18ec037402380fa 0x207c01280230062 0x6a43f740238046) (w 0x54c379854b1156 0x297420081c91a16 0x14ac0db80c90b12 0x34434980050072))) (q (q (w 0x94011808d06ce 0x19842de812680c7 0x13ec0aa8ce10d16 0x10040a985410a96) (w 0x14ac0db8063052e 0x3241b386930072 0x940028023011a 0x1fec4d6876280c7)) (q (w 0x7246858a5d0de6 0x3c4cb88ef0afe 0x32413a806311b6 0x145f7836701a2) (w 0x8c012808d0d26 0x203c62c8d7280c7 0x18c04686930142 0x8e00280250046)))) (q (q (q (w 0xc4472832d09cd 0x1f60408063804a 0x23603c80730235 0x3562050c10b0235) (w 0x32a40e7842703ce 0x1e143c887d10cce 0x16042df8d550dfe 0x245446880290a9e)) (q (w 0x9401c8031122e 0x3340ca834b0c9a 0x1f4012803709a2 0xc42a680530046) (w 0x1e6c297821a8053 0x124422086ff0686 0x245c47a8023106a 0x9401c89150b12))) (q (q (w 0x24540118d6f0062 0x134401280310072 0xc42a680530052 0x205427f80528053) (w 0x24a03ec0310052 0x92a049c0250052 0x24c20e807d0696 0x1f601180250052)) (q (w 0x9427f8d6f0839 0xa40298023102a 0xa440f807d0062 0xe341c2804c8053) (w 0x23a46bb88d480fb 0x35dc40640938072 0x119c10f84aa8183 0x320c2a189df0aee)))))) (q (q (q (q (q (w 0xe5c27d8cbb109e 0x16042df85dd0096 0x232c47488eb0a9e 0xe2c025c64d0072) (w 0x14014803701da 0x1f2061c023004a 0x235c56f8a710dfe 0x12c1a580c311aa)) (q (w 0x1401c803701da 0x9401480230cea 0x152c08387f68097 0x16fc0e4858f14ba) (w 0xe447481a90d42 0xa402580230432 0x22ea03ec025000a 0x30b2061c6a10a26))) (q (q (w 0x1bec45587ef0a26 0x30c0e482050f0a 0x8c03e80930b12 0x9400280290096) (w 0x12e011804b1836 0x203a03ec0ed101d 0x107403e82190182 0x12c01480250046)) (q (w 0x1f41a5828080fb 0xa401280230096 0x1f601b83708097 0x313400940938462) (w 0x277c246817d0183 0x33e442f87fb034e 0x308408d8231071e 0x145c395881f0742)))) (q (q (q (w 0x8c41a580930b0a 0xe4014804b1262 0x160118005004a 0x941c5803711a1) (w 0x12011c03100c6 0xa60128031068e 0x66458e849f016d 0x1fcc142848f05a2)) (q (w 0x145c395897b0746 0x161438b88370e5a 0xe3c46888550392 0xe448a80050716) (w 0x1bc0ca834b0046 0x8e0148031004a 0x1401188851225 0xf2011c031004a))) (q (q (w 0x8ec15281f303b6 0xe84110808d0236 0x11f400940299842 0x234c5f785608097) (w 0x8c442808080c7 0xe02011c005004a 0x24e16282e301ba 0x140118a391045)) (q (w 0x96440740b7804a 0x8c01280050bf2 0x8c012810f0187 0x329c01589c481bb) (w 0x27d43e587811172 0x8a40b0873d0ec2 0x106c3eb8c91070a 0x7242a785850a2e))))) (q (q (q (q (w 0x2dc32686630696 0x37401888151022 0x9401c88190186 0x14a011c0231036) (w 0x140128023110a 0x102402a83fa800b 0x1c04167801a8047 0x24d200dc2fd019a)) (q (w 0xfa447240258d0a 0x159402685668063 0xc6018891e809b 0x1432487e505c5) (w 0x124c09c8822816f 0x18c4229804c8187 0x117408d40dd8bba 0xfe431f8a9a81df))) (q (q (w 0xc5c112822d0066 0xce0fc8363056a 0x1d2424d84170bd5 0xd4c2e5821c81e7) (w 0x10f405b40f5800a 0x192409a40b786a6 0x13b458c40fb800a 0x194a07ec663137e)) (q (w 0x3fe00286491a8e 0x72a080c54f0835 0x1efc37d827104e6 0x41e00286490ca6) (w 0x1924163834105c5 0xc4489410f800a 0x17045d78602823b 0x1ed43bf80050c92)))) (q (q (q (w 0x472092c7bb0f3e 0x1426a80530226 0x4b608980248257 0xdd40fc807b0079) (w 0x70408988d10fe6 0x219421582df050a 0x1ccc26a80530692 0x192432987bf0d86)) (q (w 0x34ac2fa407b800a 0x42c27c80470c7e 0x1140fc8ccd00e6 0x20dc42a88d106ea) (w 0x1ea023c0530226 0x13542fc80470312 0x247a023c38f000a 0xe2c023407b8226))) (q (q (w 0x1ad402081a4808f 0x3640698123046e 0x1efc399804701a2 0x4b400286490ca6) (w 0x1426a80530256 0x34e26a8292808f 0xba43d740d9800a 0x15dc009866d0052)) (q (w 0x30941ae81f9172a 0x36448d80df0d2e 0xe7400284d500a6 0x14c095812d00f6) (w 0xa6002804709aa 0x1ecc4ae8c7d0d1d 0x16bc49689170ca6 0x1432480290b66))))))) (q (q (q (q (q (q (w 0x29ac046816e8053 0x33447e88f507da 0x21c597808c808f 0x1474101801280f7) (w 0x12043cb830a3e 0x2e0442a412389aa 0x30945ca8013071e 0x234448d81f90d2e)) (q (w 0x474489838b0b1a 0xa42bf80050246 0x36448f8915008e 0x2ba014c00509a6) (w 0x1bbc0f740af890a 0x3ec4ba838d0e02 0x194c3df86fb0d86 0x245c3248593052e))) (q (q (w 0x16446d6412d800a 0x14096891b0d2e 0x357c0d2412d84d2 0x9a4468812d01a2) (w 0x14c09583e90656 0x224014865109aa 0x1dc400280d9004a 0x6fa012c00501b2)) (q (w 0x12744638b6b0742 0x2262dd89168053 0x14149814f0239 0x1640248128823b) (w 0x37411483cd0d6e 0x43c43286310592 0xb742e1845b071e 0x1b6c39980d70312)))) (q (q (q (w 0x10344f087bf0d86 0x1432486530f66 0x1662f383e28093 0x1c143a2804d1882) (w 0x1c8c06ec6fd0dda 0x27843df86c301f6 0x1432486530f66 0x55c65f40fb8a9e)) (q (w 0x268c37687410aee 0x3ec068800b095a 0xe84610811b0082 0x1ecc4f08049106e) (w 0xe2c04486490ca6 0x140a7811d000a 0x48c06c811d071a 0x940028583004a))) (q (q (w 0x12608988f48017 0x2260028c8d11f2 0x10e40bb8bc1041d 0x22e433584b1194e) (w 0x1bec044811d0392 0x1ed43bf87bf0d86 0x19242c5865308a6 0x48c044800b000a)) (q (w 0x2a0c00e400b804a 0x44c3b8401d8a8a 0x2c091892b000a 0x961ba80868017) (w 0x226412883b106e 0x2c1a06cc51f095d 0x1b0c05b40fb89e2 0x2de3da89510f7e))))) (q (q (q (q (w 0x2392087c1a30039 0x1c00d411d94d2 0xb1401d40038006 0x245428c88b6800f) (w 0x4a201dc83b10b2 0x6c078899b0086 0x179438f86db0e02 0x148c15c832f0f7e)) (q (w 0x2d6c1a985bf0b1a 0xb14023864904aa 0x1634002401b800a 0x215461080ee8087) (w 0xdd42bd83ed106e 0x774020832f0bb6 0x47c4cd81ed0b7e 0x1c0400d86ef02e6))) (q (q (w 0xd0c38f86c3072a 0x149c07f87bf0676 0x1c01d80430ca6 0x2c0238649058a) (w 0x17e40918053000a 0x6e1598914800f 0x2dc2f2834303fd 0x163415c832f0f6e)) (q (w 0x11c32480070b7e 0x3ca003c0050016 0x8e43a987970006 0x172c2a987070e02) (w 0x1c644ae83950722 0x20c293870d0d86 0x143248355103a 0x222001c2c50cc6)))) (q (q (q (w 0x48c0298113023a 0x239405188d08077 0x8c401d800301a6 0x48c0058053000e) (w 0x944894003800a 0x4a003c92110ae 0x277c4ac85770ae6 0x215465d803b9346)) (q (w 0x35c0038113106e 0xe091800301a2 0xf1c003c5bf065d 0x194c3d989e10bba) (w 0x10e00286490b0e 0x44c472837d10a9 0x48c021823100a6 0x1426980030016))) (q (q (w 0x10e08989168007 0x14001892309a6 0xc5c03d40038246 0x239c48988d303f2) (w 0x1634462407b9242 0x15d2041c0050b7e 0x245441b837509f2 0x20c19785db0226)) (q (w 0x1ec00285bf0b1a 0xc091800b072e 0x44c4724047808e 0x224051855a8113) (w 0x11c1cb807b0113 0x11e0018123000a 0xcdc312846114bd 0x125c4a889e112ba)))))) (q (q (q (q (q (w 0x161c32987b50f66 0x1432485f90bba 0xe5c044407b8cc6 0x14023807b00a6) (w 0xe00181230016 0x48c00180431245 0xea001c00509a6 0x134c002403b833a)) (q (w 0x122c69880c08087 0x277c04686a501be 0xec0ce80e1003a 0x1944089883710aa) (w 0x141c7839d0cea 0xba469e80b8808f 0xb5c0fc80130aee 0xc02180470292))) (q (q (w 0x64187407b8016 0x66698807902ca 0x34bc464837500f6 0x7e40a480831236) (w 0xe3c08988550036 0xc023838b0ab6 0x1e6021800b0246 0x1e428a80190025)) (q (w 0x7e4041891b1a5e 0x156c0a4801b06ea 0xe3c08988550716 0xc0218123008e) (w 0xe1407340198016 0x40427784f50f66 0x19242c189f10ca6 0x6433180050696)))) (q (q (q (w 0x11c1c5856d0092 0x14c021800b0006 0x126400240038246 0x1a8c27182308033) (w 0x1442a81a3003a 0x2c001801911ca 0x138c044401b8226 0xc00c8005072e)) (q (w 0x14a001c01b0016 0x6040ff400b89aa 0x1efc36181c9020e 0x2a00cc0050b22) (w 0x1426980050006 0x25741df80fc8007 0x194c08084f10f66 0x20646a7854f13e2))) (q (q (w 0x20443248d73010e 0x198c40f80df1036 0xc0898817000a 0x21c6a786528037) (w 0xc06f80050c92 0x1d943e589db0087 0x24a023c0031002 0x27840f486c5017e)) (q (w 0x153c293871f0d86 0x20646a787bf0f66 0x203416280870086 0x19240238149007e) (w 0x14331881f01be 0x6c4078113102e 0xe5c40640478006 0xc40180330093))))) (q (q (q (q (w 0x257438183108067 0x17241c9895113c2 0x4043db87b50f66 0xcc40c8d4f0ca6) (w 0x198c40d88110c92 0xc00288171006 0x6c4078113103e 0x101200dc0470006)) (q (w 0x1864188848308f2 0x19e42ed85bd0b92 0x26fc39d80fb13c6 0x27844ae80750e0e) (w 0x1ecc1ca854f12a2 0x203440c8d4f0f6a 0x192401f80870086 0x198c06f881b1022))) (q (q (w 0xd0c1a98005102a 0x203c15a83551002 0x33a01fc0030696 0x2d4404a80e10166) (w 0x94c06e811b0fc2 0xe6437489e10822 0x1efc3d9880d0306 0x353c2a78653072e)) (q (w 0x206c32480331032 0x140c610880f01be 0x1440a88171006 0xcec40b803f0006) (w 0x20041a5834306a6 0x44c00d800306aa 0x6e001881f102a 0x200c001824d1421)))) (q (q (q (w 0xc40a8003071e 0x1ac40e68cd68067 0x3540f48381072a 0x1c7c36189e101b6) (w 0x1efc3d9854f0a4e 0x21c02188191a9e 0x205440d88110c92 0xb1400180df000a)) (q (w 0x294406881f1002 0x6c4118033101e 0xeea01fc0050006 0xad401f83730336) (w 0x208c019880f0d32 0xfe001881f0036 0xfc023c3971005 0xcc40780a5101a))) (q (q (w 0xc00d8823000a 0x2a402c80088067 0x2ec046803d03ba 0x1c040e087410d62) (w 0x31fc1ca806b0dfa 0x1c7c36189e103d2 0x353c3df87b30a9e 0x192404380431032)) (q (w 0x1440a881b1022 0xb1400182b501be 0x203440f83510682 0x20041a4880f014a) (w 0xc00d88230066 0x2944068047000a 0x144008349101e 0xcc001801b1046))))))))) (q (q (q (q (q (q (q (q (w 0x346c30889bc8013 0x103c23c80130cda 0x30841d0808d04a2 0xc41180df18f6) (w 0x6c01980090676 0x260018815103e 0x6e2bf80871b49 0x20344e080d10a4e)) (q (w 0x17e40028815049a 0x12019c0030012 0x17e400188150036 0x64c4df401b8012) (w 0x153c09282ed07a6 0x1dfc3df86c318fe 0x1ecc4ae89e10f6a 0x177400286490ca6))) (q (q (w 0x1abc37e87370e82 0x6c0128819072a 0x206c126880d058a 0x205c4118009102a) (w 0xd44001880f0186 0xcec1aa83410692 0x6e00188010066 0x12400180c71029)) (q (w 0x6e001801b1006 0x22dc28f851d04bd 0x242fc801b093a 0x203a004c003102a) (w 0xa44064025871e 0x6c0028815072e 0x2600180091006 0x198c2df84cd0881)))) (q (q (q (w 0xa616981048037 0x1d6456083d90235 0xa2019c0df011a 0xcc508802983f2) (w 0x2fc46b6403d8006 0xfc01e880e807f 0xf6001881702ba 0xe5c40680a30049)) (q (w 0x1440b803d1006 0x1426780030bf2 0xe1418840258012 0xc40d881109de) (w 0x1040688d5c807b 0xf440080450076 0x1d845f388030b92 0x203c1c7834b071a))) (q (q (w 0x1b0c40d88110146 0x25744f089510f7e 0x1ed43bf83a90f66 0x198c2a786490ca6) (w 0xf60028003078a 0x20341cb803f19a1 0x205c13f85f9007a 0x206400480050006)) (q (w 0x242678003004a 0x261c4aa4025800a 0x1edc197834b0bb6 0x204432489d30b7e) (w 0x241e282fd1036 0xdd4012881f000a 0x1a01ec1f90006 0x207c40d88110bba))))) (q (q (q (q (w 0xf46d28819078a 0x140048003004a 0xec27c88c0800f 0xe5c19788030bb6) (w 0x16fc23883551002 0x206c408837513a6 0x141e28025103e 0xc003880d0012)) (q (w 0x351c24b836c807b 0x198c2ee879d1b42 0xc1e2881b1022 0x192432987b312ba) (w 0x20640028da5000a 0x205c003880d007a 0xc0048025103e 0x1e0028009099e))) (q (q (w 0x145a004c00303c1 0x203c3da8a69117e 0x19242c884990ca6 0x2440a83c5000e) (w 0x960018817000a 0xf1401284e3103d 0x1c0018009102a 0x91c14f4009800a)) (q (w 0x1bec5b0845f089e 0x1abc38587bd0eee 0x3d408386fd0dda 0x1b0c0c087b512a2) (w 0xc40d81c90f7e 0x2574004850317ae 0x19242c886530f66 0x1292012c005000e)))) (q (q (q (w 0x46c5be81dd0212 0x31bc010802b0426 0x19dc01288b907a6 0xa8c5b580190b92) (w 0x1bec24e84990a2e 0x41c383873f0efe 0x1efc36181811036 0x1ed44a880f50392)) (q (w 0x1c32485910ca6 0x6617e80050006 0x268c51f8b110025 0x203c401819b093a) (w 0xe2c1cb80d10676 0x6440689a70702 0x72400487651002 0x1ed44a887bf0d86))) (q (q (w 0x1c32485910ca6 0x660028003102a 0x934010cd73101d 0x960018005014a) (w 0x944068a33134d 0x1efc36181c9093a 0x1c32485910ca6 0x6441180050006)) (q (w 0x2200cc003102a 0x660028019099e 0x35ac29280350661 0x2e0c1268a6b05d6) (w 0x14ac1f6849d048a 0x9600c85f90012 0xb046b580af0811 0x6cc2ee83d107b6)))))) (q (q (q (q (q (w 0x9440c83291172 0x1dfc2fc80090ca2 0x1e7c3d989e10f6a 0x164c32486530f76) (w 0xc00380050032 0x2d4a012c003102a 0x1b0c4a080d10006 0x164c32486530f7e)) (q (w 0x203400380050032 0x242678003004a 0x1b340564003800a 0x1e2548142800b) (w 0x2624a84ef00cd 0xdba00cc1131235 0xc30a40258006 0xd60b288548057))) (q (q (w 0xc18a82cb000d 0xe3c01a8578800f 0x1dc08d40358006 0xc179403d80e2) (w 0x10600182f6807f 0xc7a021c00305e9 0xc4ad40458006 0x16600183688093)) (q (w 0xbea033c00305f1 0xc074406b8006 0x1de00180e280eb 0x3aa03cc00305dd) (w 0xc178407b8006 0x21e00181d08107 0xb32044c0030595 0xc0e240938006)))) (q (q (q (w 0x296001847e812b 0x15c2054c0030b9d 0xc2cd40ad8006 0x2ce001813c815f) (w 0x183a05bc0030299 0xc0b640b98006 0x2fe00186168177 0x6b2060c0030ba5)) (q (w 0xc32c40c38006 0x33e0018430818f 0x128a069c0030e1d 0xc1bb40d58006) (w 0x36e00185cc81af 0x88a06ec0030f0d 0xc43f40e18006 0x39e001837881c7))) (q (q (w 0xd62074c003111d 0xc46c40eb8006 0x3c600188ec81df 0xc12079c0031211) (w 0xc0dc40f58006 0x3f600183b881f7 0x67a07fc0030629 0xc1bd41018006)) (q (w 0x41e001836a820b 0x3e208cc0030231 0xc18e40f98006 0x4560018114823b) (w 0x752017c003005d 0xc00f411f8006 0x48e0018312803f 0xfd2092c00303a5))))) (q (q (q (q (w 0xc1e541298006 0x4b600184488257 0x6ea008c0030021 0xc072412f8006) (w 0x396039840e8007 0x10a098c11d0231 0x15844a34133820e 0xa441448704826b)) (q (w 0x4f623b891c8277 0x203a0a0c7690411 0x192c61b41499422 0x23741c48860829b) (w 0x135448e4017802e 0x14c0108be1002e 0x311c2ff811a802f 0x840b184468043))) (q (q (w 0x270463d807701e2 0x3640104151902a 0x3664e08c7b00ee 0x2c48e4155802e) (w 0x5e00b815102aa 0x2dac0a8c0f10959 0x33c08d4155893a 0x2c0aa415781de)) (q (w 0x1dc03d811a82ab 0x1ec08f804082b3 0x57453780da82bb 0x55441080c10246) (w 0x55a00bc0170112 0xc340f881f70176 0x24720aac1230112 0x5e02980170be2)))) (q (q (q (w 0x175a0afc0df103d 0x25406986890d32 0x3bc1288a6c81a7 0x586623811d012a) (w 0x40c23182a10505 0x19b433784e90a4a 0x49411540d381a6 0x34a092c11d055a)) (q (w 0x16c092805701b2 0x234623811b02c2 0x16e08e809501de 0x2034069c0d9008d) (w 0x1ae08f806a81b3 0x3c607780f10236 0x254078812d01b1 0x272204ac11d1046))) (q (q (w 0x353c009801b02be 0x58c27d851d1032 0x23412880210912 0x206c40880ef01e2) (w 0x54200dcc47093a 0x27c4c14021893a 0x84039810d03e6 0x25408e801b0166)) (q (w 0x4b400881568037 0x11a010c11d0112 0x6e010880d0036 0x11e08d807b00d5) (w 0x2e00b800b0035 0x11a00dc0750265 0x2c029404781de 0x1ae06080d28017))))))) (q (q (q (q (q (q (w 0xc240888109064d 0x1ac40680dd0112 0x14c00580170182 0x221c11a400b8be2) (w 0x1dc256406b988e 0x37c1cb886100d6 0x8446e849d1286 0x24cc5c6833480d7)) (q (w 0x9442084f30882 0x242c01088dd00d6 0x5c62389471276 0x304005891d1252) (w 0x8600588211252 0x24a40608c7b00b5 0x840058821123a 0x5e095800b802e))) (q (q (w 0x311c00380c10291 0x964003c00b002e 0x4bc0a140218016 0x9740eb40258112) (w 0x86010805280b7 0x4ea012c4a90049 0x208c6b78a7b1722 0xb041c881010d2a)) (q (w 0xe5c3cc880315e2 0x6c42ee81e313c2 0x33420e881b0b0a 0x1142fc82fd0182) (w 0x1de0228bda80d7 0x237c6b784fb026d 0x1dc0358045004a 0x2c00b8021000e)))) (q (q (q (w 0x1dc01288d480ef 0xe4003804500d6 0x14c01080170016 0x29ec14880ea800f) (w 0x16fc1208b2703c6 0x2052005c64b0bba 0x1c48980170182 0x208c0a78820800f)) (q (w 0x1a010c007002f 0x9600384d10422 0x1ae09181f10619 0x1de09181f718e9) (w 0x1a2403986130465 0x37c05d80e1008e 0x23204ac1030cde 0x254152823301d2))) (q (q (w 0x534400408d81be 0x27e07a880c812b 0x8600380810041 0x75a060c0b903ad) (w 0x22405680b9020a 0x168440f40ad81fe 0x204012838b013e 0x27e0038939000e)) (q (w 0x27e04f82590049 0x34e003808119a1 0x2034056807b0229 0x2042fc8257096a) (w 0x9404f800701a6 0x1145ed882280f7 0x1ec00380210102 0xccc07280468043))))) (q (q (q (q (w 0x303419d83db08ce 0x35bc1258581047a 0x198c27f841d0b7e 0x8401280450102) (w 0x14c03d809f000e 0xea010c113000f 0x284035402580ea 0x2240ae80c30e5a)) (q (w 0x16602c812880a7 0xca03dc0a31019 0x844fb403381d2 0x27e05980468103) (w 0x204351810f0d21 0x692040c021000e 0x2b603b80a182b2 0x1a5c5c08c250095))) (q (q (w 0x1c48f838f10aa 0x30e0fc83068097 0x8402540d38246 0x215405688d08097) (w 0x3660128006815b 0x376010838f10aa 0xf4072c5971a61 0x3a46268013122a)) (q (w 0x13bc0d081850622 0x6344f887f309ea 0x2b406e88370d72 0x27844ae8385032e) (w 0x1ecc42a873312a2 0x194c1c787bf0f6a 0x20448b88f50c8e 0x84472804b0cc6)))) (q (q (q (w 0x2452009c0070916 0x4c2c1859101a6 0x8404088d10112 0x8404088d10146) (w 0x640034013800e 0xfa009c0130033 0x802025c0cf03ae 0x221448e40818092)) (q (w 0x6400380210026 0x2940918a108027 0xce0198d4e8033 0x2961c780d91005) (w 0x46c18880291031 0x2240ae838500ee 0x13d4277838b101a 0x200c0528801012a))) (q (q (w 0x206c331838f032e 0x254400c8811078a 0x1ecc4ae89e10f6a 0x6600986470ca6) (w 0x4c4401839700f5 0xcc0038019101e 0x4a00cc821000e 0x6600c802989a6)) (q (w 0x48c46e811d14a9 0x7cc04640338032 0x1a5c06b80e10142 0x23666d815480f7) (w 0x1c295807b0269 0x2960fb830c80f7 0x46c05c813f01a9 0x2b60ae804702b2)))))) (q (q (q (q (q (w 0xe3c4308cdb01b5 0xe2c46e808902ba 0x25f205cc0190066 0x37c30f85d919ca) (w 0x12d402c80070916 0xad4351807b0cea 0x2e447880070262 0x6600980190066)) (q (w 0x4c26983c50025 0x31340728c4a8067 0x6840c2803d1032 0x13bc3f080e90622) (w 0x200404a818d09ea 0x1ccc003848b004a 0x198c0cb89e10f7e 0x206c40887b512a2))) (q (q (w 0x2574019838f1006 0x191c2c886530f66 0xce0148019070a 0x203a02cc37d057d) (w 0xe5c40180590232 0xcc00c8007101a 0x1c051880e80b3 0x75a019c03300b2)) (q (w 0x56c001806704c6 0x12408c400380ea 0xa6014803280b3 0xa44ee40339042) (w 0x12e049804a80f7 0x6f415883ab075e 0xdf40148adc8127 0x1c014807b11e2)))) (q (q (q (w 0x25650c88f080f7 0x25ca020c0c10081 0x176c2e485670786 0x15c1e882831692) (w 0x1dfc00489e10956 0x1b4c6a9830d00fe 0x7f42a785850daa 0x344059893302f6)) (q (w 0x46c02083b71b2a 0x24ec07481050126 0x2dc02480f70112 0x2f44a383930c96) (w 0x1a8c05b81ab0ffa 0x6404a80811082 0x2184019800700f6 0x30a2004c0290026))) (q (q (w 0x2aa02bcc2519c6 0x2be4347845108ae 0x19f427784f50832 0x1cbc4ae89510d96) (w 0xa540c687290e56 0x1c1c1a7866300da 0x102c02e815880ff 0x48401e89a307aa)) (q (w 0x1fc3fe808901d2 0x192c146838d070a 0x210402b89470cc6 0x64009848b004a) (w 0x7c019890b1276 0x1c004805911e2 0x1c442807b0052 0x336c05280ac8013))))) (q (q (q (q (w 0x66044815d00a6 0x4e00483f70025 0x4c34980e306e1 0x1f2014c009000e) (w 0x10a019c0130012 0x5040ab405380ea 0x22401c80c7060e 0x217c012805781fe)) (q (w 0x1c014839d071e 0x241c588db0026 0x2600482310066 0x2da412783850099) (w 0x1ed43bf85dd0a9e 0x1eec3cf87b313c2 0x1c9a009c0090572 0x30c48a40298042))) (q (q (w 0x1bc48e858d0026 0xbf401089170012 0x4e01481230112 0x1edc19d80530d71) (w 0x48c044839d0b1a 0x4c2df864b0052 0xc1a019c0210012 0x16044808aa703ba)) (q (w 0x4c019813d0bba 0x22401080090246 0x1d144f140138052 0x2604127844d0452) (w 0x245c2ee854f028e 0x1ecc4f087b50efe 0x163c32987bb0f3e 0x84037891d0c8e)))) (q (q (q (w 0xce0048013052e 0xcc48a8ad10141 0xa4044838f10aa 0x67400140338042) (w 0x1f0442a833b0d72 0x2241ce8007071e 0x192c014801f0b1e 0x2400982970042)) (q (w 0xcec057404d8066 0x247409e803506fe 0x4c14b8033009a 0x4e00480210052) (w 0x1c00981130061 0x1abc37580868053 0x13d46318b448063 0x278459987390f32))) (q (q (w 0x2c1208a7b044e 0x17740f18d6f0362 0x163c2df864b0cc6 0xdd427c400b8012) (w 0xaa019c11d008e 0xe00180358c82 0x245441b81a90066 0xcec2ed85dd0eda)) (q (w 0x16343db832f0ca6 0x239448b88f5000e 0x842df864b0026 0x22a019c0290012) (w 0x247409e80ed0016 0x23d448b88e50066 0x4c00380290042 0x8601680308027)))))))) (q (q (q (q (q (w 0x2f32014c5470025 0x1edc56180750076 0x1c1c5890312ae 0x19d400485f90c8a) (w 0x9c04b402d8052 0x11cc1e98c6f0002 0x1d5c364839f0c16 0x2d342ce87050e7e)) (q (w 0x1c2958cb91682 0xe3c1a6833f0c8a 0x163401485bf19d6 0x70405440018012) (w 0x1b343bf879f0002 0x1ed43dd8c710676 0x230c32987b70f7e 0x2409185bf0b1a))) (q (q (w 0x7c01486450cc6 0x1d40334001805a 0x1bbc22f81c11002 0x2494121870109a6) (w 0xd3c19f838d1886 0x1bec3bf879f0676 0x1ed43dd835f0f82 0x164c2fd82970f7e)) (q (w 0xbf4044801f0002 0x19d40098009005a 0x2002000c0290c8a 0x1db41cb8803004a) (w 0xa4003881b101a 0x4a013c009019a 0x194c013802d89a6 0xa432280090b1a)))) (q (q (q (w 0x203c07e8800804f 0x9c000881b0eda 0x163432985bf1856 0xb401486450012) (w 0xfc02d80be8003 0x9e0248089019e 0x277200dc0350035 0xb607c80298002)) (q (w 0x7ec1f8806509f1 0x1cc00485f906ea 0xb45f780288063 0x9845934033800e) (w 0x7042bf833b1972 0x3cc1e8865d0086 0x1d401584b30c82 0xd6c56d402b8012))) (q (q (w 0x235c46a8a7106fe 0xe4015838b1586 0xcc09a802d0052 0x4c00480070a56) (w 0x45c03040298002 0x8ec2328d29040e 0x150435f83ff080e 0x54c1ea86570aa2)) (q (w 0x564200868b1b2e 0xe41b3869300f2 0x12d400485f9057e 0x2772016c0070026) (w 0xe74000802d17de 0x209a019c029000e 0xdfc120824904b6 0x153c48080b51ade))))) (q (q (w 0xe2c46b88d50bba 0x192c33180cd0072 0x401981350b7e 0x4c00482970a56) (w 0x2102014c0070052 0xa44ee4025804a 0x32403440298002 0x4003852b026a)) (w 0x2d40108a7c8067 0x10c0090bba 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,103364831715369),(2,130869171668525777130979336),(3,224),(4,112),(5,4612163456617167642665),(7,139103321989303),(8,106115557154856),(9,86),(11,136347764056088),(12,623996740285026252809879617576),(13,12953518237),(14,140752589160607),(15,12281454625),(16,2353026941112413921619286411280424),(17,8560325195777231667396),(18,1117016413317300252),(19,869298094457749545),(20,1491009),(21,136901546975357),(22,1139516271257632809),(23,824245601549139993),(24,127005942145064),(25,8322023464),(27,16711606312),(28,2040039),(30,9799082121),(32,828760197904236585),(33,103366442500244),(34,16711688377),(35,103366442139688),(36,12953526455),(37,846779546632290345),(42,127557309071495),(43,9298280515022227734569),(47,74961702787801061547827320),(49,9187307311102673289270),(52,1117016410968490048),(53,100617059221544),(59,100615985356840),(60,12685090965),(65,12416491669),(66,1022594089789610313059901694046),(68,1499315),(70,76473708499932007080329256),(71,584370570249367320785822285956),(77,348481215084853312711237929823182051270710),(79,869295894830301224),(80,134),(84,103366442541220),(87,136901815623813),(88,35063018228438044617973837),(89,12953559214),(90,4280153591239049510960),(93,16980091054),(98,229256563925052),(101,8191075032088729247886),(102,1491011),(115,16980508829),(125,11074175110),(127,16711622839),(129,12483674284),(131,12953559197),(135,140752589430943),(138,9187559530277951938692),(142,12953526312),(145,12416639016),(147,36876406948852239100674089),(149,2039848),(154,138546787582048),(156,139103321989175),(169,15101280465),(171,103366442500230),(172,1220742),(174,101167016222760),(201,13135221294549273739332),(236,96718677764131256136867865),(250,127005338427432),(278,8560118009300832780328),(279,1080969475564634153),(288,115154464471885767787733033),(293,563012082741264444),(310,563012082741207119),(365,7637744768021773295752),(404,1117024664621465641),(442,15638257704),(512,140754468864219),(606,84628312646228808489402376),(608,108202919607636519708975187),(699,14161658060),(746,138554573168812),(863,131956026753228),(877,3547417),(936,15532708012996233412658),(959,3416421),(1098,68009752068149049088393352),(1154,101167351799943),(1196,2056340),(1198,3383679),(1211,9150310206077084893214),(1212,3121473),(1233,1679508),(1263,123708950970527),(1264,3383655),(1267,111225344864159681416273961),(1307,9150598493084864209016),(1327,1720442135448969310),(1336,563012082740985894),(1339,279807698323495988993156718633),(1351,1040432681274720431),(1354,309520072839564499569741529136),(1384,1040432131183206535),(1396,9150454357554480742416),(1427,208915598811196),(1433,208915598811228),(1527,139104932864184),(1574,1013430326641557663),(1577,262472305979671133941301526556),(1645,9150409306713055330424),(1649,9150598493085333971064),(1658,15385327715191540777063),(1681,1013423726283374737),(1684,140752589545631),(1694,138000991568022),(1707,9150233644879728287753),(1717,1794244),(1719,563012082741264425),(1723,136904298733751),(1738,1040432681274720391),(1756,1044949473967538311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x25dc01082850769 0xcec1cb834506ae 0x47449d80070a56 0xe542df864b11e2) (w 0x237401480330012 0x13043a840218002 0x1f143e582ff13c2 0x84593824b14e2)) (q (w 0x242ee85810a9e 0x192c46e86630026 0x8601480330002 0x5641ba80fb0459) (w 0x11c05983ad03ea 0x25dc430801d0062 0x21040108933072e 0x2374003852b0036))) (q (q (w 0xa400088f1023a 0xb45f7401b8256 0x14ac09a80690272 0x6c0148001000e) (w 0x41c0d480028043 0x26403888948007 0x32c01e402d891a 0x1afc16d8d23013a)) (q (w 0xb40ac89a319c6 0x242fc848d189a 0x12016c0070002 0x182c54a87a30296) (w 0xf5402f40058012 0x23a019c0070002 0x514671823f0baa 0x13c028816b02e2)))) (q (q (q (w 0x17e462680330816 0x2400080070cea 0x1e6a00ac00d002a 0x192c3058005018a) (w 0x52002c0090b7e 0x268c02f401587e2 0x14233801502b2 0x61c0368299000b)) (q (w 0x741d8802d0ffa 0xe5c43080090b1e 0x400380031082 0xa6401687fc802b) (w 0xce0008009050a 0x1ff40c3806d0009 0xe5c43080090b1e 0x1600380011082))) (q (q (w 0xabc57483ad0095 0xcc00280a7005a 0x25dc430801d002a 0x23c42958003072e) (w 0x6c49d800b1266 0x208401080cd000e 0x23a2001c0010052 0xa406688eb0016)) (q (w 0xc01c80210036 0x216c0058858800b 0x6c066810f072e 0x1435080390042) (w 0x35ba001c0070006 0x1a8446a80630136 0x23744658039008a 0x14ac014801b0006))))) (q (q (q (q (w 0x40098009000e 0x21841c780688007 0x48c044815d011a 0x1c29581350006) (w 0xf5401140058002 0x100469481530d7e 0x4c25a80090bf2 0x12f452f400b800e)) (q (w 0x257406880790326 0x12b41e886db0efe 0x35ac3d1879b0f32 0x12040a989e70aee) (w 0xc00f801308ce 0x5600485dd000e 0x2842a18a3700a9 0xe3c01785f90652))) (q (q (w 0x1a40018009000a 0x4c0008007002e 0x12346ab80148037 0xe3c01789df0036) (w 0x24002858f1266 0x4d400b80690006 0x4c00080070a56 0x188425d8126802b)) (q (w 0xa5c00980b514ee 0x6e2a780090bba 0x19bc69e81fd0205 0x20c03c868904d6) (w 0x2ec0fe830e803b 0x22400e89590d12 0x6c2de80a10006 0x1541ea809107a2)))) (q (q (q (w 0x540d0853f045e 0x42c006800f01ce 0xe3c017800b0142 0x5c03480031266) (w 0x242fc80050652 0x14ac00081350026 0x12f4042400b800e 0x1e8c3cc806d0db6)) (q (w 0x119c24689e70ffa 0xbc08585dd003e 0x242c78933071e 0x104068801700d2) (w 0x3400180890016 0x1c00080130142 0x24146dc400d800a 0x42c005800d061a))) (q (q (w 0x17e4194838f005e 0x1403480170006 0x400980a10012 0x2b440174005800e) (w 0x2240508005071e 0x1a400980170006 0x2182002c0070002 0x41ce838f0032)) (q (w 0xc09180050cea 0x1f5c67a80a88017 0xc1258a5f0676 0x142df864b0cc6) (w 0x44023400d8012 0x3e00181230062 0x336c03b806b013d 0x24cc006850d10c2)))))) (q (q (q (q (w 0x4c00588f1001e 0x48c044815d0002 0x25dc013400b8006 0x2c4629834f11e2) (w 0x14345938b330676 0x9b42a782410a0a 0x1c29585dd1ade 0x242c49d80030026)) (q (w 0x400285bf0c96 0x36004800b0b1e 0x2a3c0598d9502ad 0x2241c788f10092) (w 0x400689330006 0x7644bc8b26801f 0x2c0048005069e 0x2a3c0598026800b))) (q (q (w 0x14ac47889770092 0x2c0018089000e 0x4007800d1266 0x2c00280248017) (w 0x4410800f10c2 0x2fbc09a4005800e 0x3fc00080070a56 0x12000c003000a)) (q (w 0x15a005c003006e 0x2c33a80ff0056 0x40028003073a 0x146bb8006801b) (w 0x45402140078006 0x904593833b015e 0x4c25a85f90bba 0xc00280ff0112)))) (q (w 0x242df864b0016 0x3400388e90002 0x50072 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h44 h50 h59 h63 h64 h76 h100 h106 h110 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3918 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,Z981,(R u100 Z1848 100),Z2872⟩,⟨⟨Z262,Z4000,Z262,Z262⟩,(R u85 Z1171 85),(R u100 Z2048 100),(R Z3184 u64 64)⟩,⟨⟨Z532,Z4092,Z532,Z532⟩,(R (R Z1365 u28 28) u59 59),(R u63 Z2390 63),Z3521⟩,⟨Z785,Z1552,(R u50 Z2648 50),Z3778⟩⟩,⟨⟨⟨Z35,(R Z3937 u76 76),Z35,Z35⟩,Z1024,(R u101 Z1892 101),(R u57 Z2915 57)⟩,⟨⟨Z344,Z4021,Z344,Z344⟩,Z1213,(R u121 (R u106 Z2100 106) 121),Z3309⟩,⟨⟨(R u44 Z574 44),Z4134,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1435,(R Z2429 u127 127),Z3598⟩,⟨Z812,(R u31 Z1609 31),(R u100 Z2690 100),Z3830⟩⟩,⟨⟨⟨Z88,Z3958,Z88,Z88⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z423 1),Z4044,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1234,Z2181,Z3337⟩,⟨⟨(R Z665 u69 69),Z4159,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1506,(R (R Z2482 u108 108) u110 110),Z3644⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),(R u50 Z2765 50),Z3866⟩⟩,⟨⟨⟨Z139,Z3978,Z139,Z139⟩,(R u85 Z1107 85),(R u101 Z1996 101),Z3105⟩,⟨⟨(R u106 Z492 106),Z4065,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1310 u28 28),Z2299,Z3454⟩,⟨Z755,Z1530,(R u50 Z2567 50),Z3722⟩,⟨Z944,Z1785,Z2813,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3922 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,Z985,(R (R u100 Z1865 100) u108 108),(R Z2884 u64 64)⟩,⟨⟨Z290,Z4007,Z290,Z290⟩,Z1189,Z2052,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z554,Z4096,Z554,Z554⟩,(R (R Z1390 u95 95) u123 123),(R u63 Z2398 63),Z3528⟩,⟨Z789,(R u31 Z1559 31),Z2654,Z3786⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3942,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1033,(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨Z374,Z4028,Z374,Z374⟩,Z1217,(R u106 Z2152 106),(R Z3315 u127 127)⟩,⟨⟨(R Z586 u28 28),Z4138,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1445 u76 76),(R Z2434 u127 127),Z3614⟩,⟨Z819,Z1645,(R Z2695 u114 114),Z3837⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3963,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1069 85),(R Z1957 u110 110),(R u57 Z2950 57)⟩,⟨⟨(R u65 Z441 65),Z4048,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1245 57),(R (R Z2220 u108 108) u123 123),Z3388⟩,⟨Z671,Z1512,(R Z2486 u108 108),Z3663⟩,⟨(R u50 Z898 50),(R u101 (R u65 Z1692 65) 101),(R u50 Z2770 50),Z3875⟩⟩,⟨⟨⟨Z152,Z3983,Z152,Z152⟩,(R u85 Z1112 85),Z2019,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u106 Z504 106),Z4072,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1314 u28 28),(R u101 Z2322 101),Z3467⟩,⟨Z768,Z1537,(R Z2618 u59 59),Z3742⟩,⟨Z956,(R u100 Z1797 100),(R u63 Z2824 63),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3926 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1011 u28 28),(R (R u100 Z1870 100) u108 108),Z2899⟩,⟨⟨(R Z295 u69 69),Z4011,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1195,Z2057,Z3301⟩,⟨⟨Z558,Z4100,Z558,Z558⟩,Z1421,Z2404,Z3566⟩,⟨Z794,(R u63 (R u31 Z1566 31) 63),(R u50 Z2662 50),Z3792⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3946,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1039,(R u37 Z1906 37),(R u57 Z2927 57)⟩,⟨⟨Z401,Z4032,Z401,Z401⟩,Z1223,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3321⟩,⟨⟨(R Z639 u5 5),Z4150,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u85 Z1481 85),(R u44 Z2446 44),Z3618⟩,⟨(R u21 (R u1 Z836 1) 21),Z1650,(R u37 (R u21 Z2719 21) 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3967,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R u37 Z1961 37),Z3052⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,(R u121 Z1274 121),(R u44 Z2230 44),Z3428⟩,⟨Z697,Z1517,(R Z2537 u114 114),Z3670⟩,⟨Z904,Z1712,Z2794,Z3879⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3987,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u31 (R u21 Z1131 21) 31),Z2031,(R u121 Z3150 121)⟩,⟨⟨Z515,Z4076,Z515,Z515⟩,Z1328,Z2343,Z3508⟩,⟨(R Z775 u95 95),Z1541,Z2636,Z3752⟩,⟨Z967,(R u100 Z1801 100),Z2842,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3933 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1020,(R u37 (R Z1888 u5 5) 37),Z2908⟩,⟨⟨Z331,Z4017,Z331,Z331⟩,Z1201,(R u57 Z2083 57),Z3305⟩,⟨⟨(R Z563 u76 76),Z4128,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1427,Z2415,Z3572⟩,⟨Z805,(R u63 (R u31 Z1573 31) 63),Z2680,Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3952,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨⟨Z405,Z4037,Z405,Z405⟩,Z1229,(R u44 Z2172 44),Z3327⟩,⟨⟨Z647,Z4155,Z647,Z647⟩,(R Z1496 u95 95),Z2469,Z3633⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1655 u95 95),(R u101 (R u85 Z2745 85) 101),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3974,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1085 21),(R u101 Z1986 101),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z473,Z4060,Z473,Z473⟩,Z1293,Z2276,Z3437⟩,⟨(R Z720 u110 110),Z1521,(R u50 Z2563 50),Z3701⟩,⟨(R Z933 u114 114),(R u106 (R u100 Z1753 100) 106),(R Z2804 u114 114),Z3883⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3992,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1156 85),(R u100 Z2043 100),(R Z3179 u64 64)⟩,⟨⟨Z520,Z4085,Z520,Z520⟩,(R Z1339 u122 122),(R Z2351 u42 42),Z3514⟩,⟨Z780,Z1545,(R Z2644 u123 123),Z3763⟩,⟨Z971,Z1811,Z2859,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3919 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,Z982,(R u100 Z1856 100),(R Z2880 u64 64)⟩,⟨⟨(R Z270 u5 5),Z4003,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1180 u95 95),(R u100 Z2049 100),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z538,Z4093,Z538,Z538⟩,Z1369,(R u63 Z2392 63),Z3522⟩,⟨Z786,(R u31 Z1554 31),(R u50 Z2649 50),Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3938 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1027,(R u101 Z1894 101),(R u57 Z2916 57)⟩,⟨⟨Z345,Z4024,Z345,Z345⟩,Z1214,(R u121 Z2102 121),Z3310⟩,⟨⟨(R u44 Z578 44),Z4135,(R u44 Z578 44),(R u44 Z578 44)⟩,Z1438,(R Z2431 u127 127),Z3602⟩,⟨Z813,(R (R Z1632 u28 28) u64 64),Z2691,Z3832⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3959,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1065 85),(R u101 Z1937 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z434 65),Z4045,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R Z2196 u59 59),Z3339⟩,⟨⟨(R Z666 u69 69),Z4162,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1507,(R (R Z2483 u108 108) u110 110),Z3645⟩,⟨Z894,(R u37 (R u1 Z1672 1) 37),(R u50 Z2766 50),Z3868⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,(R u85 Z1108 85),(R u101 Z1998 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u106 Z495 106),Z4066,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1311 u28 28),(R u101 Z2316 101),Z3456⟩,⟨Z757,Z1532,Z2594,Z3727⟩,⟨Z945,(R Z1787 u36 36),(R u63 Z2814 63),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3923 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z988,(R (R u100 Z1866 100) u108 108),(R Z2885 u64 64)⟩,⟨⟨Z291,Z4008,Z291,Z291⟩,Z1191,(R u100 Z2054 100),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z555,Z4097,Z555,Z555⟩,(R Z1391 u123 123),(R u63 Z2399 63),Z3545⟩,⟨Z790,(R u63 (R u31 Z1560 31) 63),Z2656,Z3787⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3943,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1036,(R u101 Z1901 101),(R u57 Z2924 57)⟩,⟨⟨Z378,Z4029,Z378,Z378⟩,Z1218,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3317⟩,⟨⟨Z618,Z4139,Z618,Z618⟩,(R Z1446 u76 76),Z2435,Z3615⟩,⟨Z823,Z1646,Z2700,Z3839⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3964,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1073 85),Z1958,(R u57 (R u50 Z2951 50) 57)⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1265 121),(R (R Z2221 u108 108) u123 123),Z3395⟩,⟨Z691,Z1513,(R (R Z2487 u108 108) u110 110),Z3665⟩,⟨(R u50 Z899 50),(R u101 (R u65 Z1698 65) 101),(R u50 Z2771 50),Z3876⟩⟩,⟨⟨⟨Z155,Z3984,Z155,Z155⟩,Z1128,Z2020,(R u57 Z3124 57)⟩,⟨⟨(R u106 Z505 106),Z4073,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1317,(R Z2325 u110 110),Z3488⟩,⟨(R Z771 u95 95),Z1538,(R Z2619 u59 59),Z3746⟩,⟨Z957,(R u100 Z1798 100),Z2829,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3927 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1013 u28 28),(R u37 Z1873 37),Z2900⟩,⟨⟨(R Z296 u69 69),Z4012,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1197,Z2064,Z3302⟩,⟨⟨(R Z559 u76 76),Z4124,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1422,Z2409,Z3568⟩,⟨Z795,(R u63 (R u31 Z1569 31) 63),Z2665,Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3947,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1040,(R u37 Z1907 37),(R u57 Z2928 57)⟩,⟨⟨Z402,Z4034,Z402,Z402⟩,Z1225,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3322⟩,⟨⟨(R Z643 u5 5),Z4151,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1482 85),(R u44 Z2448 44),Z3619⟩,⟨(R u21 (R u1 Z842 1) 21),Z1651,(R u37 (R u21 Z2720 21) 37),Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3968,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R u37 Z1969 37),(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨Z462,Z4056,Z462,Z462⟩,(R u121 Z1277 121),(R u44 Z2233 44),Z3432⟩,⟨Z705,Z1518,(R u50 Z2542 50),Z3677⟩,⟨Z920,(R (R Z1734 u36 36) u42 42),Z2799,Z3880⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3988,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u31 (R u21 Z1140 21) 31),(R Z2033 u36 36),(R Z3155 u127 127)⟩,⟨⟨Z516,Z4077,Z516,Z516⟩,(R Z1336 u122 122),Z2345,Z3509⟩,⟨Z777,Z1542,Z2639,Z3756⟩,⟨Z968,Z1808,Z2851,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3934 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,(R u101 Z1889 101),Z2909⟩,⟨⟨Z334,Z4018,Z334,Z334⟩,Z1202,(R Z2086 u42 42),Z3306⟩,⟨⟨Z567,Z4129,Z567,Z567⟩,Z1429,Z2417,Z3574⟩,⟨Z806,(R u31 Z1574 31),(R u100 Z2681 100),Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3954,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨⟨Z406,Z4040,Z406,Z406⟩,Z1230,(R u44 Z2175 44),Z3328⟩,⟨⟨Z648,Z4156,Z648,Z648⟩,Z1500,Z2470,Z3635⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1656 u95 95),(R u101 (R u85 Z2746 85) 101),Z3862⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3975,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1102,(R u101 Z1987 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z476,Z4061,Z476,Z476⟩,Z1294,(R u37 Z2278 37),Z3439⟩,⟨(R Z723 u110 110),Z1524,(R u50 Z2564 50),Z3703⟩,⟨(R Z934 u114 114),Z1765,Z2806,Z3884⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3997,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1159 85),(R u100 Z2044 100),(R Z3180 u64 64)⟩,⟨⟨Z521,Z4086,Z521,Z521⟩,(R Z1340 u122 122),Z2382,Z3515⟩,⟨Z782,Z1546,(R Z2645 u123 123),Z3764⟩,⟨Z972,Z1817,Z2860,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3920 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,Z983,(R u100 Z1857 100),(R Z2881 u64 64)⟩,⟨⟨Z284,Z4004,Z284,Z284⟩,Z1182,(R u100 Z2050 100),(R Z3206 u122 122)⟩,⟨⟨Z550,Z4094,Z550,Z550⟩,Z1375,(R u63 Z2394 63),Z3524⟩,⟨Z787,(R u63 (R u31 Z1557 31) 63),(R u50 Z2651 50),Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3940,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1029,(R u101 Z1895 101),(R u57 Z2917 57)⟩,⟨⟨(R Z348 u69 69),Z4025,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1215,(R u121 Z2106 121),(R Z3312 u127 127)⟩,⟨⟨(R u44 Z580 44),Z4136,(R u44 Z580 44),(R u44 Z580 44)⟩,(R Z1441 u76 76),(R Z2432 u127 127),Z3608⟩,⟨Z817,Z1643,(R u100 Z2692 100),Z3833⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3961,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z437 65),Z4046,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1239 57),(R (R Z2217 u108 108) u123 123),Z3341⟩,⟨⟨(R Z669 u69 69),Z4163,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1510,(R (R Z2484 u108 108) u110 110),Z3649⟩,⟨(R u50 Z896 50),(R u37 (R u1 Z1677 1) 37),Z2767,Z3873⟩⟩,⟨⟨⟨Z146,Z3981,Z146,Z146⟩,(R u85 Z1109 85),(R u101 Z1999 101),(R u57 Z3111 57)⟩,⟨⟨Z502,Z4069,Z502,Z502⟩,(R Z1312 u28 28),(R u101 Z2317 101),Z3458⟩,⟨Z761,Z1533,(R Z2615 u59 59),Z3733⟩,⟨Z946,(R Z1788 u36 36),(R u63 Z2815 63),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3924 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,(R (R u100 Z1868 100) u108 108),Z2893⟩,⟨⟨Z293,Z4009,Z293,Z293⟩,Z1193,(R u100 Z2055 100),(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨Z556,Z4098,Z556,Z556⟩,(R (R Z1392 u95 95) u123 123),(R u63 Z2401 63),Z3563⟩,⟨Z791,(R u63 (R u31 Z1562 31) 63),(R u50 Z2658 50),Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1037,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨⟨Z379,Z4030,Z379,Z379⟩,Z1219,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3318⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,Z1447,(R u44 Z2436 44),Z3616⟩,⟨(R Z825 u76 76),Z1647,(R u37 (R u21 Z2710 21) 37),Z3840⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3965,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),(R u57 Z2953 57)⟩,⟨⟨(R u65 Z450 65),Z4051,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),(R Z2222 u123 123),Z3399⟩,⟨Z694,Z1515,Z2488,Z3666⟩,⟨(R u50 Z901 50),(R u101 (R u65 Z1703 65) 101),Z2777,Z3877⟩⟩,⟨⟨⟨Z158,Z3985,Z158,Z158⟩,Z1129,Z2025,(R u121 Z3137 121)⟩,⟨⟨(R Z506 u76 76),Z4074,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1320,Z2332,Z3500⟩,⟨(R Z773 u95 95),Z1539,(R Z2620 u59 59),Z3747⟩,⟨Z959,(R u100 Z1799 100),Z2838,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3930 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1014 u28 28),(R u37 Z1875 37),Z2903⟩,⟨⟨Z305,Z4013,Z305,Z305⟩,Z1199,(R u57 Z2076 57),Z3303⟩,⟨⟨(R Z560 u76 76),Z4126,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1424,Z2412,Z3569⟩,⟨Z796,(R u63 (R u31 Z1571 31) 63),Z2678,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3948,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1041,(R u37 Z1909 37),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z403,Z4035,Z403,Z403⟩,Z1226,Z2170,Z3325⟩,⟨⟨(R Z644 u5 5),Z4152,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1490 85),(R u44 Z2453 44),Z3620⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1653 u95 95),(R u101 (R u85 Z2736 85) 101),Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3971,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u37 Z1970 37),Z3096⟩,⟨⟨Z465,Z4058,Z465,Z465⟩,Z1282,(R u44 Z2242 44),Z3433⟩,⟨Z709,Z1519,(R u50 Z2560 50),Z3689⟩,⟨Z923,(R u106 (R u100 Z1749 100) 106),(R Z2801 u114 114),Z3881⟩⟩,⟨⟨⟨Z179,Z3990,Z179,Z179⟩,(R u21 Z1142 21),(R Z2034 u36 36),Z3158⟩,⟨⟨Z518,Z4083,Z518,Z518⟩,(R Z1337 u122 122),Z2349,Z3510⟩,⟨Z778,Z1543,(R Z2641 u123 123),Z3759⟩,⟨Z969,Z1809,(R Z2856 u127 127),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3935 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,(R u101 Z1890 101),Z2910⟩,⟨⟨Z335,Z4019,Z335,Z335⟩,Z1205,(R u121 (R u106 Z2093 106) 121),Z3307⟩,⟨⟨(R u44 Z569 44),Z4130,(R u44 Z569 44),(R u44 Z569 44)⟩,Z1431,Z2421,Z3577⟩,⟨Z807,Z1606,Z2682,Z3828⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3956,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1061 85),Z1931,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z408 1),Z4041,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1231,(R u44 Z2177 44),Z3331⟩,⟨⟨Z651,Z4157,Z651,Z651⟩,Z1501,Z2471,Z3639⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1657 u95 95),Z2753,Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3976,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R u101 Z1988 101),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z481 u42 42),Z4062,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1305,(R u37 Z2281 37),Z3446⟩,⟨Z724,Z1527,(R u50 Z2565 50),Z3716⟩,⟨Z936,Z1782,(R u63 Z2811 63),Z3885⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3998,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1167 85),Z2045,(R Z3181 u64 64)⟩,⟨⟨Z522,Z4089,Z522,Z522⟩,Z1341,(R u63 Z2385 63),Z3517⟩,⟨Z783,Z1547,(R Z2646 u123 123),Z3775⟩,⟨Z979,(R u100 Z1845 100),Z2863,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3921 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,Z984,(R u100 Z1860 100),(R Z2883 u64 64)⟩,⟨⟨Z288,Z4006,Z288,Z288⟩,Z1187,Z2051,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z551,Z4095,Z551,Z551⟩,(R (R Z1389 u95 95) u123 123),Z2395,Z3525⟩,⟨Z788,(R u31 Z1558 31),Z2652,Z3784⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3941,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1032,(R u101 Z1896 101),(R u57 Z2918 57)⟩,⟨⟨Z353,Z4027,Z353,Z353⟩,Z1216,(R u121 Z2109 121),(R Z3314 u127 127)⟩,⟨⟨(R u44 Z583 44),Z4137,(R u44 Z583 44),(R u44 Z583 44)⟩,(R Z1443 u76 76),(R Z2433 u127 127),Z3611⟩,⟨Z818,Z1644,(R u100 Z2693 100),Z3835⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3962,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1068 85),(R u101 Z1941 101),(R u57 (R u50 Z2948 50) 57)⟩,⟨⟨(R u65 Z440 65),Z4047,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1242 57),(R (R Z2219 u108 108) u123 123),Z3372⟩,⟨⟨(R Z670 u69 69),Z4165,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1511,(R Z2485 u110 110),Z3661⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),Z2768,Z3874⟩⟩,⟨⟨⟨Z149,Z3982,Z149,Z149⟩,(R u85 Z1111 85),Z2011,(R u57 Z3112 57)⟩,⟨⟨(R u106 Z503 106),Z4070,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1313,(R u101 Z2320 101),Z3462⟩,⟨Z763,Z1536,(R Z2616 u59 59),Z3735⟩,⟨Z954,(R u100 Z1796 100),(R u63 Z2823 63),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3925 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,(R (R u100 Z1869 100) u108 108),Z2894⟩,⟨⟨(R Z294 u69 69),Z4010,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1194,(R u100 Z2056 100),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z557,Z4099,Z557,Z557⟩,(R (R Z1393 u95 95) u123 123),(R u63 Z2402 63),Z3564⟩,⟨Z793,(R u63 (R u31 Z1563 31) 63),(R u50 Z2660 50),Z3791⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3945,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1038,Z1905,(R u57 Z2926 57)⟩,⟨⟨Z400,Z4031,Z400,Z400⟩,Z1222,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3319⟩,⟨⟨Z622,Z4149,Z622,Z622⟩,(R u31 (R u21 Z1449 21) 31),Z2437,Z3617⟩,⟨Z830,Z1649,(R u37 (R u21 Z2716 21) 37),Z3841⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3966,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1077 21),(R u37 Z1960 37),(R u57 (R u50 Z2955 50) 57)⟩,⟨⟨Z455,Z4052,Z455,Z455⟩,(R u121 Z1271 121),(R u44 Z2229 44),Z3412⟩,⟨Z695,Z1516,(R u57 (R u50 Z2490 50) 57),Z3668⟩,⟨(R u50 Z903 50),(R u101 (R u65 Z1704 65) 101),Z2793,Z3878⟩⟩,⟨⟨⟨Z173,Z3986,Z173,Z173⟩,(R u21 Z1130 21),Z2027,(R u121 Z3138 121)⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,Z1326,Z2339,Z3501⟩,⟨(R Z774 u95 95),Z1540,Z2630,Z3749⟩,⟨Z962,(R u100 Z1800 100),Z2839,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3931 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1015 u28 28),(R u37 Z1879 37),Z2906⟩,⟨⟨(R Z326 u5 5),Z4014,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1200,(R u57 Z2080 57),Z3304⟩,⟨⟨(R Z561 u76 76),Z4127,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1425,Z2413,Z3570⟩,⟨Z797,(R u63 (R u31 Z1572 31) 63),(R u100 Z2679 100),Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3951,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1044 21),(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨⟨Z404,Z4036,Z404,Z404⟩,Z1228,(R u44 Z2171 44),Z3326⟩,⟨⟨Z645,Z4154,Z645,Z645⟩,(R u85 Z1493 85),(R Z2459 u64 64),Z3632⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1654 u95 95),(R u101 (R u85 Z2742 85) 101),Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3972,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1083 21),(R u37 Z1974 37),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z471,Z4059,Z471,Z471⟩,Z1288,(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3436⟩,⟨(R Z719 u110 110),Z1520,(R u50 Z2562 50),Z3696⟩,⟨(R Z932 u114 114),(R u100 Z1751 100),(R Z2802 u114 114),Z3882⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3991,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u31 (R u21 Z1144 21) 31),(R u100 Z2042 100),Z3178⟩,⟨⟨Z519,Z4084,Z519,Z519⟩,(R Z1338 u122 122),(R Z2350 u42 42),Z3512⟩,⟨Z779,Z1544,(R Z2642 u123 123),Z3762⟩,⟨Z970,Z1810,(R Z2858 u127 127),Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3936 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1023,(R u101 Z1891 101),Z2911⟩,⟨⟨Z343,Z4020,Z343,Z343⟩,Z1206,(R u121 (R u106 Z2096 106) 121),Z3308⟩,⟨⟨(R u44 Z572 44),Z4131,(R u44 Z572 44),(R u44 Z572 44)⟩,Z1433,Z2426,Z3579⟩,⟨Z811,(R u31 Z1608 31),(R u100 Z2683 100),Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3957,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z415 1),Z4043,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1233,(R u44 Z2179 44),Z3333⟩,⟨⟨Z656,Z4158,Z656,Z656⟩,Z1504,Z2481,Z3641⟩,⟨(R u85 (R u65 Z875 65) 85),Z1659,(R u50 Z2764 50),Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3977,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R u101 Z1995 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z491,Z4063,Z491,Z491⟩,(R Z1309 u28 28),(R u37 Z2287 37),Z3447⟩,⟨Z746,Z1529,(R u50 Z2566 50),Z3718⟩,⟨Z943,Z1783,Z2812,Z3886⟩⟩,⟨⟨⟨Z261,Z3999,Z261,Z261⟩,(R u85 Z1168 85),Z2046,(R Z3182 u64 64)⟩,⟨⟨Z528,Z4090,Z528,Z528⟩,(R u31 Z1352 31),(R u63 Z2388 63),Z3519⟩,⟨Z784,Z1550,Z2647,Z3776⟩,⟨Z980,(R u100 Z1847 100),Z2869,Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
